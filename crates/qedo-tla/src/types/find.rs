//! Follows the values through a model, as when it runs.
//!
//! All variables start with no values. The start and the steps are looked at with the types that
//! are known so far, and what they put into a variable is joined to its type, until nothing
//! changes. Definitions are looked at for each different list of arguments: such a case has one
//! result, which is joined in the same way.

use super::kind::*;
use super::*;
use crate::flat::{cycles, row, FlatBody, Given};
use crate::ops::Op;
use scope::{self, seen, Scope};
use std::collections::{BTreeMap, BinaryHeap, HashMap, HashSet};

/// The terms to look at, each as often as needed.
const MAX_WORK: usize = 2_000_000;
/// A case that stands for whoever asks. It is always open, so that nothing looks at it.
const ASKER: usize = 0;

/// How many definitions may stand for each other until one is a variable.
const MAX_USES: usize = 100;

/// What a name means in a case.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Meaning {
    Value(TypeId),
    /// An operator, or an argument that is not read yet: the action that has it may give values
    /// to variables in it.
    Term(TermId),
}

/// A place in [`Find::terms`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TermId(usize);

/// What names mean, in the order of the names.
pub type Names = Rc<[(LocalId, Meaning)]>;

/// A term from another place, with what the names in it mean.
#[derive(Clone)]
struct Outer<'a> {
    term: &'a Term,
    names: Names,
    place: Location,
}

/// Where the terms of a case come from.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Location {
    pub file: FileId,
    pub ring: Option<Ring>,
}

/// A definition that uses itself, maybe through others, is entered with some arguments. For all
/// uses inside of it there is one case for each entry, whose arguments grow. With a new case for
/// each list of arguments this might never end.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Ring {
    ring: usize,
    entry: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum What {
    Def(DefId),
    Term(TermId),
    Root(usize),
}

/// What a case is looked at for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Mode {
    Value,
    /// Also what it gives to variables: `x = 1` in a start, `x' = 1` in a step.
    Start,
    Step,
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum Key {
    Case(What, Mode, Names),
    /// A use inside of a ring, with the case that entered it.
    Inner(DefId, Mode, usize),
}

struct Case {
    what: What,
    mode: Mode,
    names: Names,
    ring: Option<Ring>,
    found: TypeId,
    used_by: HashSet<usize>,
    /// Whether it has to be looked at, for the first time or again.
    is_waiting: bool,
    /// Whether it waits for others that it needs.
    is_open: bool,
}

pub struct Find<'a> {
    spec: &'a Spec,
    pub kinds: Kinds,
    roots: Vec<&'a Part>,
    pub variables: HashMap<SymbolId, TypeId>,
    /// The cases that read each variable.
    readers: HashMap<SymbolId, HashSet<usize>>,
    constants: HashMap<SymbolId, Rc<Given>>,
    scope: Scope,
    places: HashSet<(LocalId, bool)>,
    /// The names around a term that it uses, also through the definitions of a `LET`.
    free: HashMap<*const TermKind, Rc<HashSet<LocalId>>>,
    /// For each definition that uses itself, the number of its ring.
    rings: Vec<Option<usize>>,
    terms: Vec<Outer<'a>>,
    term_ids: HashMap<(*const TermKind, Names, Location), TermId>,
    ids: HashMap<Key, usize>,
    cases: Vec<Case>,
    /// The newest first, as older ones mostly need newer ones.
    waiting: BinaryHeap<usize>,
    left: usize,
    // Of the case that is looked at:
    case: usize,
    names: Vec<(LocalId, Meaning)>,
    place: Location,
    /// The cases that have to be finished first.
    needs: Vec<usize>,
    /// Where each definition is used first.
    used: HashMap<DefId, Place>,
    /// The first operator whose value Qedo has no form for, as `ToString`.
    pub unclear: Option<(&'a str, Place)>,
}

/// Something that ends the work.
pub type Out<T> = std::result::Result<T, Box<Problem>>;

impl<'a> Find<'a> {
    pub fn new(spec: &'a Spec) -> Find<'a> {
        let mut rings = vec![None; spec.defs.len()];
        let all = cycles::rings_of(&spec.defs);
        for (ring, defs) in all.iter().enumerate() {
            for &def in defs {
                rings[def] = spec.defs[def].recursive.then_some(ring);
            }
        }
        let asker = Case {
            what: What::Root(0),
            mode: Mode::Value,
            names: Rc::new([]),
            ring: None,
            found: NOTHING,
            used_by: HashSet::new(),
            is_waiting: false,
            is_open: true,
        };
        Find {
            spec,
            kinds: Kinds::default(),
            roots: Vec::new(),
            variables: spec.variables.iter().map(|id| (*id, NOTHING)).collect(),
            readers: HashMap::new(),
            constants: spec.constants.iter().cloned().collect(),
            scope: Scope::new(spec, &all),
            places: HashSet::new(),
            free: HashMap::new(),
            rings,
            terms: Vec::new(),
            term_ids: HashMap::new(),
            ids: HashMap::new(),
            cases: vec![asker],
            waiting: BinaryHeap::new(),
            left: MAX_WORK,
            case: 0,
            names: Vec::new(),
            place: Location::default(),
            needs: Vec::new(),
            used: HashMap::new(),
            unclear: None,
        }
    }

    pub fn run(&mut self, starts: &'a [Part], steps: &'a [Part]) -> Out<()> {
        self.places = scope::places(self.spec, starts.iter().chain(steps));
        for (parts, mode) in [(starts, Mode::Start), (steps, Mode::Step)] {
            for part in parts {
                let root = What::Root(self.roots.len());
                self.roots.push(part);
                self.id(Key::Case(root, mode, Rc::new([])), None);
            }
            self.work()?;
        }
        Ok(())
    }

    // --- cases ---

    fn id(&mut self, key: Key, args: Option<Names>) -> usize {
        if let Some(id) = self.ids.get(&key) {
            return *id;
        }
        let id = self.cases.len();
        self.ids.insert(key.clone(), id);
        let (what, mode, names, entry) = match key {
            Key::Case(what, mode, names) => (what, mode, names, id),
            Key::Inner(def, mode, entry) => (What::Def(def), mode, args.unwrap_or_default(), entry),
        };
        let ring = match what {
            What::Def(def) => self.rings[def.at()].map(|ring| Ring { ring, entry }),
            What::Term(term) => self.terms[term.0].place.ring,
            What::Root(_) => None,
        };
        self.cases.push(Case {
            what,
            mode,
            names,
            ring,
            found: NOTHING,
            used_by: HashSet::new(),
            is_waiting: true,
            is_open: false,
        });
        self.waiting.push(id);
        id
    }

    fn wait(&mut self, id: usize) {
        let case = &mut self.cases[id];
        // One that is open is looked at again anyway.
        if !case.is_open && !std::mem::replace(&mut case.is_waiting, true) {
            self.waiting.push(id);
        }
    }

    fn work(&mut self) -> Out<()> {
        while let Some(id) = self.waiting.pop() {
            let mut stack = vec![id];
            while let Some(id) = stack.last().copied() {
                if !self.cases[id].is_waiting && !self.cases[id].is_open {
                    stack.pop();
                    continue;
                }
                self.cases[id].is_waiting = false;
                self.cases[id].is_open = false;
                let found = self.look(id)?;
                if !self.needs.is_empty() {
                    self.cases[id].is_open = true;
                    stack.append(&mut self.needs);
                    continue;
                }
                stack.pop();
                let all = self.kinds.join(self.cases[id].found, found);
                if all != self.cases[id].found {
                    self.cases[id].found = all;
                    self.wait_all(&self.cases[id].used_by.clone());
                }
            }
        }
        Ok(())
    }

    /// In a fixed order, so that a problem is always the same one.
    fn wait_all(&mut self, ids: &HashSet<usize>) {
        let mut ids: Vec<_> = ids.iter().copied().collect();
        ids.sort_unstable();
        for id in ids {
            self.wait(id);
        }
    }

    /// The type of a case with what is known now. `needs` has what it could not do without.
    fn look(&mut self, id: usize) -> Out<TypeId> {
        let Case {
            what, mode, ring, ..
        } = self.cases[id];
        self.case = id;
        self.needs.clear();
        self.names = self.cases[id].names.to_vec();
        let (body, file) = match what {
            What::Root(at) => (&self.roots[at].term, self.roots[at].file),
            What::Def(def) => {
                let flat = &self.spec.defs[def.at()];
                let FlatBody::Term(body) = &flat.body else {
                    unreachable!("only a term has cases");
                };
                (body, flat.place.expect("a term has a place").file)
            }
            What::Term(term) => {
                let outer = self.terms[term.0].clone();
                self.names.extend(outer.names.iter().copied());
                match &*outer.term.kind {
                    TermKind::Lambda(_, body) => (body, outer.place.file),
                    _ => (outer.term, outer.place.file),
                }
            }
        };
        self.place = Location { file, ring };
        let found = self.type_of(body)?;
        if mode != Mode::Value {
            self.assign(body, mode)?;
        }
        let message = if self.left == 0 {
            "this model is too large for Qedo"
        } else if self.kinds.is_too_deep {
            "Qedo finds values inside of values here, without an end"
        } else {
            return Ok(found);
        };
        let help = match self.left {
            0 => "very many ways to use its definitions would have to be looked at",
            _ => {
                "maybe a value holds an older one, as in `x' = {x}`. Qedo does not look at tests \
                 such as `m.type = \"a\"`, so it can help to name the fields of each kind of \
                 record differently"
            }
        };
        Err(self.problem(body, message, help))
    }

    pub fn problem(&self, term: &Term, message: &str, help: &str) -> Box<Problem> {
        let file = &self.spec.files[self.place.file.at()];
        Box::new(Problem {
            file: format!("{}.tla", file.name),
            text: file.text.clone(),
            diagnostic: Diagnostic::error(term.span, message).with_help(help),
        })
    }

    /// The same problem at a place that people know: for one inside of a module that comes with
    /// Qedo, this is where the model uses that.
    pub fn in_model(&self, problem: Problem) -> Problem {
        let of_file = |file: &File| problem.file == format!("{}.tla", file.name);
        let Some(file) = self.spec.files.iter().position(of_file) else {
            return problem;
        };
        let (file, span) = (FileId(file as u32), problem.diagnostic.span);
        let mut place = Place { file, span };
        let mut inside = None;
        let mut seen = HashSet::new();
        loop {
            let file = &self.spec.files[place.file.at()];
            if !library::is_own(&file.name, &file.text) {
                break;
            }
            let around = self.spec.defs.iter().zip(0..).filter_map(|(def, at)| {
                let (FlatBody::Term(body), Some(own)) = (&def.body, def.place) else {
                    return None;
                };
                let (own, all) = (own.file, body.span.range());
                let is_around = own == place.file
                    && all.start <= place.span.range().start
                    && place.span.range().end <= all.end;
                is_around.then_some((all.len(), DefId(at)))
            });
            let around = around.filter(|(_, def)| !seen.contains(def)).min();
            let Some((_, def)) = around else {
                return problem;
            };
            seen.insert(def);
            let Some(used) = self.used.get(&def) else {
                return problem;
            };
            inside = Some((def, library::shown(&file.name)));
            place = *used;
        }
        let Some((def, module)) = inside else {
            return problem;
        };
        let name = &self.spec.defs[def.at()].name;
        let name = name.rsplit('!').next().unwrap_or(name);
        let (help, message) = (problem.diagnostic.help, problem.diagnostic.message);
        let message = format!(
            "{message}, inside of `{name}` of the module `{module}`, which comes with Qedo"
        );
        let file = &self.spec.files[place.file.at()];
        Problem {
            file: format!("{}.tla", file.name),
            text: file.text.clone(),
            diagnostic: Diagnostic {
                help,
                ..Diagnostic::error(place.span, message)
            },
        }
    }

    /// The type of another case, as far as it is known.
    fn one(&mut self, key: Key) -> TypeId {
        let id = self.id(key, None);
        self.result(id)
    }

    fn result(&mut self, id: usize) -> TypeId {
        if self.cases[id].is_waiting && id != self.case {
            self.needs.push(id);
        }
        let case = &mut self.cases[id];
        case.used_by.insert(self.case);
        case.found
    }

    // --- questions ---

    /// Answers a question about a term in the finished model, such as its type. `names` are those
    /// around it.
    pub fn ask<T>(
        &mut self,
        names: &[(LocalId, Meaning)],
        place: Location,
        term: &Term,
        question: impl Fn(&mut Self) -> Out<T>,
    ) -> Out<T> {
        self.left = MAX_WORK;
        loop {
            self.case = ASKER;
            self.needs.clear();
            self.names = names.to_vec();
            self.place = place;
            let answer = question(self)?;
            self.place = place;
            if self.left == 0 {
                let help = "very many ways to use its definitions would have to be looked at";
                return Err(self.problem(term, "this model is too large for Qedo", help));
            }
            if self.needs.is_empty() {
                return Ok(answer);
            }
            self.needs.clear();
            self.work()?;
        }
    }

    /// The case of a use of a definition with a text, with what its arguments are.
    pub fn case_of(&mut self, term: &'a Term, def: DefId, args: &[Meaning]) -> Out<usize> {
        let (names, place) = (self.names.clone(), self.place);
        let id = self.case_for(term, def, args, &names, place, Mode::Value)?;
        self.result(id);
        Ok(id)
    }

    /// The names in a case with what they are, where it stands, and its type.
    pub fn case(&self, id: usize) -> (Names, Location, TypeId) {
        let case = &self.cases[id];
        let file = match case.what {
            What::Def(def) => self.spec.defs[def.at()].place.expect("it has a text").file,
            _ => unreachable!("this is no definition"),
        };
        let ring = case.ring;
        (case.names.clone(), Location { file, ring }, case.found)
    }

    /// An operator or an argument that is not read, from another place.
    pub fn term(
        &mut self,
        term: &'a Term,
        names: &[(LocalId, Meaning)],
        place: Location,
    ) -> TermId {
        let names = seen(&self.free(term), names).into();
        self.intern(Outer { term, names, place })
    }

    /// The names around a term that it uses.
    pub fn names_around(&mut self, term: &'a Term) -> Vec<LocalId> {
        self.free(term).iter().copied().collect()
    }

    /// The names around a definition of a `LET` that it uses.
    pub fn names_around_def(&self, def: DefId) -> Vec<LocalId> {
        let names = self.scope.around.get(&def);
        names.into_iter().flatten().copied().collect()
    }

    /// The definition of a case.
    pub fn def_of(&self, case: usize) -> DefId {
        match self.cases[case].what {
            What::Def(def) => def,
            _ => unreachable!("this is no definition"),
        }
    }

    pub fn names_of(&self, term: TermId) -> Names {
        self.terms[term.0].names.clone()
    }

    // --- names ---

    fn meaning_of(&self, id: LocalId) -> Option<Meaning> {
        let found = self.names.iter().rev().find(|(name, _)| *name == id);
        found.map(|(_, meaning)| *meaning)
    }

    fn free(&mut self, term: &'a Term) -> Rc<HashSet<LocalId>> {
        let key = Rc::as_ptr(&term.kind);
        if let Some(free) = self.free.get(&key) {
            return free.clone();
        }
        let free = Rc::new(self.scope.free(term));
        self.free.insert(key, free.clone());
        free
    }

    fn outer(&mut self, term: &'a Term) -> TermId {
        let names = std::mem::take(&mut self.names);
        let seen = seen(&self.free(term), &names).into();
        self.names = names;
        self.intern(Outer {
            term,
            names: seen,
            place: self.place,
        })
    }

    fn intern(&mut self, outer: Outer<'a>) -> TermId {
        let kind = Rc::as_ptr(&outer.term.kind);
        let key = (kind, outer.names.clone(), outer.place);
        let next = TermId(self.terms.len());
        let id = *self.term_ids.entry(key).or_insert(next);
        if id == next {
            self.terms.push(outer);
        }
        id
    }

    /// What the argument `term` is. It is not read if `is_term`.
    fn meaning(&mut self, term: &'a Term, is_term: bool) -> Out<Meaning> {
        if !is_term {
            return Ok(Meaning::Value(self.type_of(term)?));
        }
        if let TermKind::Local(id, args) = &*term.kind {
            if let (true, Some(Meaning::Term(outer))) = (args.is_empty(), self.meaning_of(*id)) {
                return Ok(Meaning::Term(outer));
            }
        }
        Ok(Meaning::Term(self.outer(term)))
    }

    /// Whether `param` with the argument `arg` is an operator, or a variable may get a value in it.
    /// `uses` is as in [`Find::may_give`].
    fn is_term(&self, param: LocalId, arg: &Term, mode: Mode, uses: usize) -> bool {
        if self.spec.locals[param.at()].args > 0 {
            return true;
        }
        // The variable has its `'` in the argument, or where the parameter stands.
        let is_place = |is_next| self.places.contains(&(param, is_next));
        match (&*arg.kind, mode) {
            (_, Mode::Value) => false,
            (TermKind::Symbol(id, _), _) => {
                self.spec.symbols[id.at()].variable && is_place(mode == Mode::Step)
            }
            _ => (is_place(false) || is_place(true)) && self.may_give(arg, uses),
        }
    }

    /// Whether `term` may be an action or a variable. This must not be `false` for one that is. If it
    /// is `true` for a value, a definition that uses itself may be refused. `uses` counts the
    /// definitions around `term`, and is 1 at least for a term from another place.
    fn may_give(&self, term: &Term, uses: usize) -> bool {
        let may = |term: &Term| self.may_give(term, uses);
        match &*term.kind {
            TermKind::Symbol(id, _) => self.spec.symbols[id.at()].variable,
            // What a parameter of another definition is, is not looked up.
            TermKind::Local(id, _) => {
                uses > 0 || matches!(self.meaning_of(*id), Some(Meaning::Term(_)))
            }
            TermKind::Use { def, .. } => match &self.spec.defs[def.at()].body {
                FlatBody::Term(body) => uses == 2 || self.may_give(body, uses + 1),
                _ => false,
            },
            TermKind::Op(op, args) => match (op.name, &**args) {
                ("'", _) => true,
                ("/\\" | "\\/", args) => args.iter().any(may),
                ("=>", [_, then]) => may(then),
                ("=" | "\\in" | "\\subseteq", [left, _]) => may(left),
                _ => false,
            },
            TermKind::List { items, .. } => items.iter().any(may),
            TermKind::If([_, yes, no]) => may(yes) || may(no),
            TermKind::Case { arms, other } => {
                arms.iter().map(|(_, value)| value).chain(other).any(may)
            }
            TermKind::Let { body, .. }
            | TermKind::Function { value: body, .. }
            | TermKind::Index(body, _)
            | TermKind::Quantified { body, .. }
            | TermKind::Action { action: body, .. } => may(body),
            _ => false,
        }
    }

    /// Gives `names` the members of a set.
    fn bind(&mut self, names: &Binder, member: TypeId) {
        match names {
            Binder::Each(names) => {
                let names = names.iter().map(|name| (*name, Meaning::Value(member)));
                self.names.extend(names);
            }
            Binder::Tuple(names) => {
                for (name, place) in names.iter().zip(1..) {
                    let place = self.kinds.int(Plain::One(place));
                    let part = self.kinds.apply(member, place);
                    self.names.push((*name, Meaning::Value(part)));
                }
            }
        }
    }

    /// Binds the names, and gives the type of the members, or of tuples if there are several.
    fn bounds(&mut self, bounds: &'a [Bound]) -> Out<Vec<TypeId>> {
        let mut sets = Vec::new();
        for bound in bounds {
            let set = self.type_of(&bound.set)?;
            let count = match &bound.names {
                Binder::Each(names) => names.len(),
                Binder::Tuple(_) => 1,
            };
            sets.extend(std::iter::repeat_n(set, count));
        }
        let mut at = 0;
        for bound in bounds {
            let member = self.kinds.member(sets[at]);
            self.bind(&bound.names, member);
            at += match &bound.names {
                Binder::Each(names) => names.len(),
                Binder::Tuple(_) => 1,
            };
        }
        Ok(sets)
    }

    // --- values ---

    pub fn type_of(&mut self, term: &'a Term) -> Out<TypeId> {
        let mut done = Vec::new();
        for part in row(term).into_iter().rev() {
            if self.left == 0 {
                return Ok(NOTHING);
            }
            self.left -= 1;
            let found = match &*part.kind {
                TermKind::Op(op, args) => {
                    let args = done.split_off(done.len() - args.len());
                    self.kinds.operator(op.name, &args)
                }
                TermKind::Index(_, args) => {
                    let base = done.pop().expect("a row has the base first");
                    let mut keys = Vec::new();
                    for arg in args {
                        keys.push(self.type_of(arg)?);
                    }
                    let key = self.key(&keys);
                    self.kinds.apply(base, key)
                }
                TermKind::Field(_, name) => {
                    let base = done.pop().expect("a row has the base first");
                    let key = self.kinds.name(Name::String(name.clone()));
                    self.kinds.apply(base, key)
                }
                TermKind::Free { .. } => done.pop().expect("a row has the body first"),
                _ => self.other(part)?,
            };
            done.push(found);
        }
        Ok(done.pop().expect("a row has a term"))
    }

    fn types_of(&mut self, terms: impl IntoIterator<Item = &'a Term>) -> Out<Vec<TypeId>> {
        terms.into_iter().map(|term| self.type_of(term)).collect()
    }

    /// `f[a, b]` is `f[<<a, b>>]`.
    fn key(&mut self, keys: &[TypeId]) -> TypeId {
        match keys {
            [key] => *key,
            _ => self.kinds.tuple(keys),
        }
    }

    /// The type of a term that is no row.
    fn other(&mut self, term: &'a Term) -> Out<TypeId> {
        let names = self.names.len();
        let found = match &*term.kind {
            TermKind::Number(text) => match number(text) {
                Some(number) => self.kinds.int(Plain::One(number)),
                None => NOTHING,
            },
            TermKind::String(text) => self.kinds.name(Name::String(text.clone())),
            TermKind::Word(word) => match *word {
                "TRUE" | "FALSE" => self.kinds.bool(Plain::One(*word == "TRUE")),
                "BOOLEAN" => {
                    let both = [false, true].map(Constant::Bool);
                    self.kinds.exact(both.into())
                }
                // `STRING`
                _ => self.kinds.unknown(),
            },
            TermKind::Symbol(id, args) => {
                let args = self.types_of(args)?;
                self.symbol(*id, &args)
            }
            TermKind::Local(id, args) => {
                let Some(meaning) = self.meaning_of(*id) else {
                    // A parameter of an instance that nothing gives a value.
                    self.types_of(args)?;
                    return Ok(NOTHING);
                };
                match meaning {
                    Meaning::Value(found) => found,
                    Meaning::Term(outer) => {
                        let args = self.types_of(args)?;
                        let args: Vec<_> = args.into_iter().map(Meaning::Value).collect();
                        self.apply(outer, &args, Mode::Value)?
                    }
                }
            }
            TermKind::Use { def, args, .. } => self.call(term, *def, args, Mode::Value)?,
            TermKind::Lambda(..) => unreachable!("only an argument is a `LAMBDA`"),
            TermKind::Op(..)
            | TermKind::Index(..)
            | TermKind::Field(..)
            | TermKind::Free { .. } => unreachable!("this is a row"),
            TermKind::Product(sets) => {
                let sets = self.types_of(sets)?;
                self.kinds.operator("\\X", &sets)
            }
            TermKind::List { items, .. } => {
                self.types_of(items)?;
                self.kinds.truth()
            }
            TermKind::If([test, yes, no]) => {
                self.type_of(test)?;
                let both = [self.type_of(yes)?, self.type_of(no)?];
                self.kinds.all(&both)
            }
            TermKind::Case { arms, other } => {
                let mut all = NOTHING;
                for (test, value) in arms {
                    self.type_of(test)?;
                    let value = self.type_of(value)?;
                    all = self.kinds.join(all, value);
                }
                if let Some(other) = other {
                    let value = self.type_of(other)?;
                    all = self.kinds.join(all, value);
                }
                all
            }
            TermKind::Let { body, .. } => self.type_of(body)?,
            TermKind::Quantified { bounds, body, .. } => {
                self.bounds(bounds)?;
                self.type_of(body)?;
                self.kinds.truth()
            }
            // TLC cannot compute these two.
            TermKind::Unbounded { .. } | TermKind::Choose { set: None, .. } => NOTHING,
            TermKind::Choose {
                names,
                set: Some(set),
                body,
            } => {
                let set = self.type_of(set)?;
                let member = self.kinds.member(set);
                self.bind(names, member);
                self.type_of(body)?;
                member
            }
            TermKind::Set(items) => {
                let items = self.types_of(items)?;
                self.kinds.literal(&items)
            }
            TermKind::Filter { names, set, test } => {
                let set = self.type_of(set)?;
                let member = self.kinds.member(set);
                self.bind(names, member);
                self.type_of(test)?;
                let found = match self.kinds.set_in(set) {
                    Some(_) => self.kinds.set(member),
                    None => NOTHING,
                };
                self.kinds.pass(found, &[set])
            }
            TermKind::Each { value, bounds } => {
                self.bounds(bounds)?;
                let value = self.type_of(value)?;
                self.kinds.set(value)
            }
            TermKind::Tuple(items) => {
                let items = self.types_of(items)?;
                self.kinds.tuple(&items)
            }
            TermKind::Function {
                itself,
                bounds,
                value,
            } => {
                let sets = self.bounds(bounds)?;
                let from = match &*sets {
                    [set] => *set,
                    _ => self.kinds.operator("\\X", &sets),
                };
                let found = match self.kinds.set_in(from) {
                    None => {
                        self.type_of(value)?;
                        NOTHING
                    }
                    Some(from) => {
                        let mut found = self.kinds.function(&from, NOTHING);
                        loop {
                            let names = self.names.len();
                            let own = itself.map(|name| (name, Meaning::Value(found)));
                            self.names.extend(own);
                            let value = self.type_of(value)?;
                            self.names.truncate(names);
                            let next = self.kinds.function(&from, value);
                            let next = self.kinds.join(found, next);
                            if next == found || itself.is_none() {
                                break next;
                            }
                            found = next;
                        }
                    }
                };
                self.kinds.pass(found, &[from])
            }
            TermKind::Functions(from, into) => {
                let (from, into) = (self.type_of(from)?, self.type_of(into)?);
                self.kinds.functions(from, into)
            }
            TermKind::Record(fields) => {
                let mut all = BTreeMap::new();
                for (name, value) in fields {
                    all.insert(name.clone(), self.type_of(value)?);
                }
                self.kinds.record(&all)
            }
            TermKind::Records(fields) => {
                let mut all = Vec::new();
                for (name, set) in fields {
                    all.push((name.clone(), self.type_of(set)?));
                }
                self.kinds.records(&all)
            }
            TermKind::Except { base, changes } => {
                let mut found = self.type_of(base)?;
                for change in changes {
                    let mut path = Vec::new();
                    let mut old = found;
                    for step in &change.path {
                        let key = match step {
                            Step::Index(args) => {
                                let keys = self.types_of(args)?;
                                self.key(&keys)
                            }
                            Step::Field(name) => self.kinds.name(Name::String(name.clone())),
                        };
                        path.push(key);
                        old = self.kinds.apply(old, key);
                    }
                    self.names.push((change.old, Meaning::Value(old)));
                    let value = self.type_of(&change.value)?;
                    self.names.truncate(names);
                    found = self.kinds.except(found, &path, value);
                }
                found
            }
            TermKind::Action { action, sub, .. } | TermKind::Fair { action, sub, .. } => {
                self.types_of([action, sub])?;
                self.kinds.truth()
            }
        };
        self.names.truncate(names);
        Ok(found)
    }

    fn symbol(&mut self, id: SymbolId, args: &[TypeId]) -> TypeId {
        if self.spec.symbols[id.at()].variable {
            self.readers.entry(id).or_default().insert(self.case);
            return self.variables.get(&id).copied().unwrap_or_default();
        }
        match self.constants.get(&id).cloned() {
            Some(given) => self.given(&given, args),
            None => NOTHING,
        }
    }

    /// What the `.cfg` file gives.
    fn given(&mut self, given: &Given, args: &[TypeId]) -> TypeId {
        let lines = match given {
            Given::Value(value) => return self.kinds.constant(&constant(value)),
            Given::Table(lines) => lines,
        };
        let known: Option<Vec<_>> = args.iter().map(|arg| self.kinds.known(*arg)).collect();
        let mut all = NOTHING;
        for (args, value) in lines {
            let args = args.iter().map(constant);
            if known
                .as_ref()
                .is_none_or(|known| args.eq(known.iter().cloned()))
            {
                let value = self.kinds.constant(&constant(value));
                all = self.kinds.join(all, value);
            }
        }
        all
    }

    // --- uses ---

    /// `term` is the use.
    fn call(&mut self, term: &'a Term, def: DefId, args: &'a [Term], mode: Mode) -> Out<TypeId> {
        let before = self.unclear;
        let found = self.call_of(term, def, args, mode);
        // Qedo needs no value for what these show.
        if ["Print", "PrintT", "Assert"].contains(&&*self.spec.defs[def.at()].name) {
            self.unclear = before;
        }
        found
    }

    fn call_of(&mut self, term: &'a Term, def: DefId, args: &'a [Term], mode: Mode) -> Out<TypeId> {
        let flat = &self.spec.defs[def.at()];
        let before = self.needs.len();
        let mut meanings = Vec::new();
        for (at, arg) in args.iter().enumerate() {
            let is_term = match &flat.body {
                FlatBody::Term(_) => self.is_term(flat.params[at], arg, mode, 0),
                FlatBody::Standard(takes) => takes[at] > 0,
                FlatBody::Given(_) => false,
            };
            meanings.push(self.meaning(arg, is_term)?);
        }
        // What is not finished would only make cases that nothing needs later.
        if self.needs.len() > before {
            return Ok(NOTHING);
        }
        let names = self.names.clone();
        self.call_with(term, def, &meanings, &names, self.place, mode)
    }

    /// `names` and `place` are those where the use `term` stands.
    fn call_with(
        &mut self,
        term: &'a Term,
        def: DefId,
        args: &[Meaning],
        names: &[(LocalId, Meaning)],
        place: Location,
        mode: Mode,
    ) -> Out<TypeId> {
        let flat = &self.spec.defs[def.at()];
        match &flat.body {
            FlatBody::Term(_) => {}
            FlatBody::Given(given) => {
                let args = self.values(args)?;
                return Ok(self.given(given, &args));
            }
            FlatBody::Standard(_) => {
                let found = self.standard(&flat.name, args)?;
                if self.kinds.get(found).is_unknown {
                    let (file, span) = (place.file, term.span);
                    self.unclear
                        .get_or_insert((&flat.name, Place { file, span }));
                }
                return Ok(found);
            }
        }
        let id = self.case_for(term, def, args, names, place, mode)?;
        Ok(self.result(id))
    }

    /// `term`, which is in this file, uses the definition.
    pub fn uses(&mut self, def: DefId, term: &Term, file: FileId) {
        let span = term.span;
        self.used.entry(def).or_insert(Place { file, span });
    }

    /// The case of a definition with a text, for these arguments.
    fn case_for(
        &mut self,
        term: &'a Term,
        def: DefId,
        args: &[Meaning],
        names: &[(LocalId, Meaning)],
        place: Location,
        mode: Mode,
    ) -> Out<usize> {
        self.uses(def, term, place.file);
        let flat = &self.spec.defs[def.at()];
        let mut own: Vec<_> = flat
            .params
            .iter()
            .copied()
            .zip(args.iter().copied())
            .collect();
        if self.scope.around.contains_key(&def) {
            own.extend(seen(&self.scope.around[&def], names));
        }
        // Not each argument has to be a term here: an operator that is an argument gets all of its
        // own ones unread, and what is one in a step may only be read here.
        for (name, meaning) in &mut own {
            if let Meaning::Term(id) = *meaning {
                if !self.is_term(*name, self.terms[id.0].term, mode, 1) {
                    *meaning = Meaning::Value(self.apply(id, &[], Mode::Value)?);
                }
            }
        }
        own.sort_unstable_by_key(|(name, _)| *name);
        let ring = self.rings[def.at()];
        let inside = place.ring.filter(|own| Some(own.ring) == ring);
        let Some(Ring { entry, .. }) = inside else {
            return Ok(self.id(Key::Case(What::Def(def), mode, own.into()), None));
        };
        let own: Names = own.into();
        let id = self.id(Key::Inner(def, mode, entry), Some(own.clone()));
        let old = self.cases[id].names.clone();
        if old != own {
            let Some(all) = self.join_names(&old, &own) else {
                self.place.file = place.file;
                let message =
                    "this passes another action or operator to a definition that uses itself";
                let help = "Qedo can only follow the same one again";
                return Err(self.problem(term, message, help));
            };
            if all != old {
                self.cases[id].names = all;
                self.wait(id);
            }
        }
        Ok(id)
    }

    fn join_names(&mut self, a: &Names, b: &Names) -> Option<Names> {
        if a == b {
            return Some(a.clone());
        }
        let mut all = Vec::new();
        for ((name, a), (_, b)) in a.iter().zip(&**b) {
            let both = match (a, b) {
                (Meaning::Value(a), Meaning::Value(b)) => Meaning::Value(self.kinds.join(*a, *b)),
                (Meaning::Term(a), Meaning::Term(b)) => {
                    let (a, b) = (self.terms[a.0].clone(), self.terms[b.0].clone());
                    if !Rc::ptr_eq(&a.term.kind, &b.term.kind) {
                        return None;
                    }
                    let names = self.join_names(&a.names, &b.names)?;
                    Meaning::Term(self.intern(Outer { names, ..a }))
                }
                _ => return None,
            };
            all.push((*name, both));
        }
        Some(all.into())
    }

    fn values(&mut self, args: &[Meaning]) -> Out<Vec<TypeId>> {
        let value = |arg: &Meaning| match arg {
            Meaning::Value(found) => Ok(*found),
            Meaning::Term(term) => self.apply(*term, &[], Mode::Value),
        };
        args.iter().map(value).collect()
    }

    /// The operator `outer` with these arguments, or an argument that was not read.
    fn apply(&mut self, outer: TermId, args: &[Meaning], mode: Mode) -> Out<TypeId> {
        let Outer { term, names, place } = self.terms[outer.0].clone();
        match &*term.kind {
            TermKind::Lambda(params, _) => {
                let mut own: Vec<_> = params.iter().copied().zip(args.iter().copied()).collect();
                own.sort_unstable_by_key(|(name, _)| *name);
                Ok(self.one(Key::Case(What::Term(outer), mode, own.into())))
            }
            _ if args.is_empty() => Ok(self.one(Key::Case(What::Term(outer), mode, Rc::new([])))),
            TermKind::Use { def, .. } => self.call_with(term, *def, args, &names, place, mode),
            TermKind::Op(op, _) => {
                let types = self.values(args)?;
                if mode != Mode::Value {
                    self.assign_with(op.name, args, &types, mode)?;
                }
                Ok(self.kinds.operator(op.name, &types))
            }
            TermKind::Symbol(id, _) => {
                let args = self.values(args)?;
                Ok(self.symbol(*id, &args))
            }
            _ => unreachable!("this is no operator"),
        }
    }

    /// An operator of a standard module.
    fn standard(&mut self, name: &str, args: &[Meaning]) -> Out<TypeId> {
        match (name, args) {
            ("SelectSeq", [list, _]) => {
                let list = self.values(&[*list])?[0];
                let found = match self.kinds.function_in(list) {
                    Some(of) => self.kinds.list(of.value),
                    None => NOTHING,
                };
                let found = self.kinds.pass_text(found, &[list]);
                Ok(self.kinds.pass(found, &[list]))
            }
            _ => {
                let args = self.values(args)?;
                Ok(self.kinds.operator(name, &args))
            }
        }
    }

    // --- variables ---

    /// Finds the values that a formula gives to variables. TLC takes the first `x' = 1` on its way
    /// so, and later ones as a test. Here all count, as that depends on the way.
    fn assign(&mut self, formula: &'a Term, mode: Mode) -> Out<()> {
        let mut waiting = vec![formula];
        while let Some(term) = waiting.pop() {
            match &*term.kind {
                TermKind::Op(Op { name, .. }, args) => match (*name, &**args) {
                    ("/\\" | "\\/", args) => waiting.extend(args),
                    ("=>", [_, then]) => waiting.push(then),
                    ("=" | "\\in" | "\\subseteq", [left, right]) => {
                        let names = self.names.clone();
                        let found = self.variable(left, &names, mode == Mode::Step, 0)?;
                        if let Some(variable) = found {
                            let before = self.needs.len();
                            let right = self.type_of(right)?;
                            if self.needs.len() == before {
                                self.gives(variable, name, right);
                            }
                        }
                    }
                    _ => {}
                },
                TermKind::List { items, .. } => waiting.extend(items),
                TermKind::If([_, yes, no]) => waiting.extend([yes, no]),
                TermKind::Case { arms, other } => {
                    waiting.extend(arms.iter().map(|(_, value)| value).chain(other));
                }
                TermKind::Let { body, .. } => waiting.push(body),
                TermKind::Action { action, .. } => waiting.push(action),
                TermKind::Quantified { bounds, body, .. } => {
                    let names = self.names.len();
                    self.bounds(bounds)?;
                    self.assign(body, mode)?;
                    self.names.truncate(names);
                }
                // `Step[p]` with `Step[p \in S] == x' = p`. The function stands in the place of the
                // formula then, also through definitions.
                TermKind::Index(function, _) => waiting.push(function),
                TermKind::Function {
                    itself,
                    bounds,
                    value,
                } => {
                    let names = self.names.len();
                    self.bounds(bounds)?;
                    let own = Meaning::Value(self.kinds.unknown());
                    self.names.extend(itself.map(|name| (name, own)));
                    self.assign(value, mode)?;
                    self.names.truncate(names);
                }
                TermKind::Use { def, args, .. } => {
                    self.call(term, *def, args, mode)?;
                }
                TermKind::Local(id, args) => {
                    if let Some(Meaning::Term(outer)) = self.meaning_of(*id) {
                        let before = self.needs.len();
                        let mut meanings = Vec::new();
                        for arg in args {
                            meanings.push(self.meaning(arg, true)?);
                        }
                        if self.needs.len() == before {
                            self.apply(outer, &meanings, mode)?;
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// As [`Find::assign`], for an operator that is an argument: `Op(x', 1)` where `Op` is `=`.
    fn assign_with(&mut self, op: &str, args: &[Meaning], types: &[TypeId], mode: Mode) -> Out<()> {
        let formulas = match (op, args) {
            ("/\\" | "\\/", args) => args,
            ("=>", [_, then]) => &[*then],
            ("=" | "\\in" | "\\subseteq", [Meaning::Term(left), _]) => {
                let left = self.terms[left.0].clone();
                let is_next = mode == Mode::Step;
                if let Some(variable) = self.variable(left.term, &left.names, is_next, 0)? {
                    self.gives(variable, op, types[1]);
                }
                &[]
            }
            _ => &[],
        };
        for formula in formulas {
            if let Meaning::Term(formula) = formula {
                self.apply(*formula, &[], mode)?;
            }
        }
        Ok(())
    }

    /// `variable = right`, or with `\in` or `\subseteq`.
    fn gives(&mut self, variable: SymbolId, op: &str, right: TypeId) {
        let found = match op {
            "=" => right,
            "\\in" => self.kinds.member(right),
            _ => {
                let member = self.kinds.member(right);
                self.kinds.set(member)
            }
        };
        let old = self.variables.get(&variable).copied().unwrap_or_default();
        let all = self.kinds.join(old, found);
        if all != old {
            self.variables.insert(variable, all);
            if let Some(readers) = self.readers.get(&variable).cloned() {
                self.wait_all(&readers);
            }
        }
    }

    /// The variable that `term` is, maybe through arguments and definitions, with a `'` if
    /// `is_next`. `uses` counts the definitions on the way.
    fn variable(
        &mut self,
        term: &'a Term,
        names: &[(LocalId, Meaning)],
        is_next: bool,
        uses: usize,
    ) -> Out<Option<SymbolId>> {
        match &*term.kind {
            TermKind::Op(Op { name: "'", .. }, args) => self.variable(&args[0], names, false, uses),
            TermKind::Symbol(id, _) => {
                let is_variable = !is_next && self.spec.symbols[id.at()].variable;
                Ok(is_variable.then_some(*id))
            }
            TermKind::Local(id, _) => {
                let found = names.iter().rev().find(|(name, _)| name == id);
                let Some((_, Meaning::Term(outer))) = found else {
                    return Ok(None);
                };
                let outer = self.terms[outer.0].clone();
                self.variable(outer.term, &outer.names, is_next, uses)
            }
            TermKind::Let { body, .. } => self.variable(body, names, is_next, uses),
            TermKind::Use { def, args, .. } => {
                let flat = &self.spec.defs[def.at()];
                let FlatBody::Term(body) = &flat.body else {
                    return Ok(None);
                };
                if uses == MAX_USES {
                    self.place.file = flat.place.expect("a term has a place").file;
                    let help = "write the variable itself";
                    return Err(self.problem(body, "Qedo cannot find what this stands for", help));
                }
                let own = std::mem::replace(&mut self.names, names.to_vec());
                let mut inner = names.to_vec();
                for (param, arg) in flat.params.iter().zip(args) {
                    inner.push((*param, Meaning::Term(self.outer(arg))));
                }
                self.names = own;
                self.variable(body, &inner, is_next, uses + 1)
            }
            _ => Ok(None),
        }
    }
}

pub fn constant(value: &Value) -> Constant {
    match value {
        Value::Bool(value) => Constant::Bool(*value),
        Value::Int(value) => Constant::Int((*value).into()),
        Value::String(text) => Constant::Name(Name::String(text.as_str().into())),
        Value::Model(name) => Constant::Name(Name::Model(name.as_str().into())),
        Value::Set(items) => Constant::Set(Rc::new(items.iter().map(constant).collect())),
    }
}

/// `12`, `\b11`, `\o17` or `\hff`. Not `1.5`.
pub fn number(text: &str) -> Option<i64> {
    let radix = match text.as_bytes() {
        [b'\\', b'b' | b'B', ..] => 2,
        [b'\\', b'o' | b'O', ..] => 8,
        [b'\\', b'h' | b'H', ..] => 16,
        _ => return text.parse().ok(),
    };
    i64::from_str_radix(&text[2..], radix).ok()
}
