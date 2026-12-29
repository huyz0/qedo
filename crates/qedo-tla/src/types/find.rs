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
use std::collections::{BTreeMap, BinaryHeap, HashMap, HashSet};

/// The terms to look at, each as often as needed.
const MAX_WORK: usize = 2_000_000;

/// How many definitions may stand for each other until one is a variable.
const MAX_USES: usize = 100;

/// What a name means in a case.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Meaning {
    Value(TypeId),
    /// An operator, or an argument that is not read yet: the action that has it may give values
    /// to variables in it.
    Term(TermId),
}

/// A place in [`Find::terms`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct TermId(usize);

/// What names mean, in the order of the names.
type Names = Rc<[(LocalId, Meaning)]>;

/// A term from another place, with what the names in it mean.
#[derive(Clone)]
struct Outer<'a> {
    term: &'a Term,
    names: Names,
    place: Location,
}

/// Where the terms of a case come from.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
struct Location {
    file: FileId,
    ring: Option<Ring>,
}

/// A definition that uses itself, maybe through others, is entered with some arguments. For all
/// uses inside of it there is one case for each entry, whose arguments grow. With a new case for
/// each list of arguments this might never end.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Ring {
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

pub(super) struct Find<'a> {
    spec: &'a Spec,
    pub kinds: Kinds,
    roots: Vec<&'a Part>,
    pub variables: HashMap<SymbolId, TypeId>,
    /// The cases that read each variable.
    readers: HashMap<SymbolId, HashSet<usize>>,
    constants: HashMap<SymbolId, Rc<Given>>,
    in_let: HashSet<DefId>,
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
}

/// Something that ends the work.
type Out<T> = std::result::Result<T, Box<Problem>>;

impl<'a> Find<'a> {
    pub fn new(spec: &'a Spec) -> Find<'a> {
        let mut rings = vec![None; spec.defs.len()];
        for (ring, defs) in cycles::rings_of(&spec.defs).into_iter().enumerate() {
            for def in defs {
                rings[def] = spec.defs[def].recursive.then_some(ring);
            }
        }
        let mut in_let = HashSet::new();
        for def in &spec.defs {
            let mut waiting = Vec::new();
            if let FlatBody::Term(term) = &def.body {
                waiting.push(term);
            }
            while let Some(term) = waiting.pop() {
                if let TermKind::Let { defs, .. } = &*term.kind {
                    in_let.extend(defs.iter().copied());
                }
                waiting.extend(term.kind.inside());
            }
        }
        Find {
            spec,
            kinds: Kinds::default(),
            roots: Vec::new(),
            variables: spec.variables.iter().map(|id| (*id, NOTHING)).collect(),
            readers: HashMap::new(),
            constants: spec.constants.iter().cloned().collect(),
            in_let,
            free: HashMap::new(),
            rings,
            terms: Vec::new(),
            term_ids: HashMap::new(),
            ids: HashMap::new(),
            cases: Vec::new(),
            waiting: BinaryHeap::new(),
            left: MAX_WORK,
            case: 0,
            names: Vec::new(),
            place: Location::default(),
            needs: Vec::new(),
        }
    }

    pub fn run(&mut self, starts: &'a [Part], steps: &'a [Part]) -> Out<()> {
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
            "the values here get deeper and deeper"
        } else {
            return Ok(found);
        };
        let help = match self.left {
            0 => "very many ways to use its definitions would have to be looked at",
            _ => "a value holds an older one, as in `x' = {x}`, again and again",
        };
        Err(self.problem(body, message, help))
    }

    fn problem(&self, term: &Term, message: &str, help: &str) -> Box<Problem> {
        let file = &self.spec.files[self.place.file.at()];
        Box::new(Problem {
            file: format!("{}.tla", file.name),
            text: file.text.clone(),
            diagnostic: Diagnostic::error(term.span, message).with_help(help),
        })
    }

    /// The type of another case, as far as it is known.
    fn one(&mut self, key: Key) -> TypeId {
        let id = self.id(key, None);
        self.result(id)
    }

    fn result(&mut self, id: usize) -> TypeId {
        self.left = self.left.saturating_sub(1);
        if self.cases[id].is_waiting && id != self.case {
            self.needs.push(id);
        }
        let case = &mut self.cases[id];
        case.used_by.insert(self.case);
        case.found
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
        let mut names = HashSet::new();
        let mut done = HashSet::new();
        let mut waiting = vec![term];
        while let Some(term) = waiting.pop() {
            match &*term.kind {
                TermKind::Local(id, _) => {
                    names.insert(*id);
                }
                TermKind::Use { def, .. } if self.in_let.contains(def) && done.insert(*def) => {
                    if let FlatBody::Term(body) = &self.spec.defs[def.at()].body {
                        waiting.push(body);
                    }
                }
                _ => {}
            }
            self.left = self.left.saturating_sub(1);
            waiting.extend(term.kind.inside());
        }
        let free = Rc::new(names);
        self.free.insert(key, free.clone());
        free
    }

    /// Those of `names` that `term` uses.
    fn seen(&mut self, term: &'a Term, names: &[(LocalId, Meaning)]) -> Vec<(LocalId, Meaning)> {
        if names.is_empty() {
            return Vec::new();
        }
        let free = self.free(term);
        let used = names.iter().filter(|(name, _)| free.contains(name));
        let used: BTreeMap<_, _> = used.copied().collect();
        used.into_iter().collect()
    }

    fn outer(&mut self, term: &'a Term) -> TermId {
        let names = std::mem::take(&mut self.names);
        let seen: Names = self.seen(term, &names).into();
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

    /// What the argument `term` for a parameter with `takes` arguments is.
    fn meaning(&mut self, term: &'a Term, takes: usize, mode: Mode) -> Out<Meaning> {
        if let TermKind::Local(id, args) = &*term.kind {
            if let (true, Some(Meaning::Term(outer))) = (args.is_empty(), self.meaning_of(*id)) {
                return Ok(Meaning::Term(outer));
            }
        }
        if takes > 0 || mode != Mode::Value && self.may_assign(term) {
            return Ok(Meaning::Term(self.outer(term)));
        }
        Ok(Meaning::Value(self.type_of(term)?))
    }

    /// Whether a variable may get a value in `term`, or `term` may be that variable. It is enough
    /// to be right if this is `false`.
    fn may_assign(&self, term: &'a Term) -> bool {
        let mut waiting = vec![term];
        while let Some(term) = waiting.pop() {
            let found = match &*term.kind {
                TermKind::Symbol(id, _) => self.spec.symbols[id.at()].variable,
                TermKind::Use { def, .. } => {
                    self.spec.defs[def.at()].level > Level::Constant || self.in_let.contains(def)
                }
                TermKind::Local(id, _) => matches!(self.meaning_of(*id), Some(Meaning::Term(_))),
                _ => false,
            };
            if found {
                return true;
            }
            waiting.extend(term.kind.inside());
        }
        false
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

    fn type_of(&mut self, term: &'a Term) -> Out<TypeId> {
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
                _ => self.kinds.set(NOTHING),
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
            TermKind::Use { def, args, .. } => self.call(*def, args, Mode::Value)?,
            TermKind::Lambda(..) => unreachable!("only an argument is a `LAMBDA`"),
            TermKind::Op(..)
            | TermKind::Index(..)
            | TermKind::Field(..)
            | TermKind::Free { .. } => unreachable!("this is a row"),
            TermKind::Product(sets) => {
                let sets = self.types_of(sets)?;
                self.kinds.product(&sets)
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
                match self.kinds.set_in(set) {
                    Some(_) => self.kinds.set(member),
                    None => NOTHING,
                }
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
                    _ => self.kinds.product(&sets),
                };
                match self.kinds.set_in(from) {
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
                }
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
                let mut all = BTreeMap::new();
                for (name, set) in fields {
                    let set = self.type_of(set)?;
                    all.insert(name.clone(), self.kinds.member(set));
                }
                let record = self.kinds.record(&all);
                self.kinds.set(record)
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

    fn call(&mut self, def: DefId, args: &'a [Term], mode: Mode) -> Out<TypeId> {
        let flat = &self.spec.defs[def.at()];
        let before = self.needs.len();
        let mut meanings = Vec::new();
        for (at, arg) in args.iter().enumerate() {
            let takes = match &flat.body {
                FlatBody::Term(_) => self.spec.locals[flat.params[at].at()].args,
                FlatBody::Standard(takes) => takes[at],
                FlatBody::Given(_) => 0,
            };
            meanings.push(self.meaning(arg, takes, mode)?);
        }
        // What is not finished would only make cases that nothing needs later.
        if self.needs.len() > before {
            return Ok(NOTHING);
        }
        let names = self.names.clone();
        self.call_with(def, &meanings, &names, self.place, mode)
    }

    /// `names` and `place` are those where the use stands.
    fn call_with(
        &mut self,
        def: DefId,
        args: &[Meaning],
        names: &[(LocalId, Meaning)],
        place: Location,
        mode: Mode,
    ) -> Out<TypeId> {
        let flat = &self.spec.defs[def.at()];
        let body = match &flat.body {
            FlatBody::Term(body) => body,
            FlatBody::Given(given) => {
                let args = self.values(args)?;
                return Ok(self.given(given, &args));
            }
            FlatBody::Standard(_) => return self.standard(&flat.name, args),
        };
        let mut own: Vec<_> = flat
            .params
            .iter()
            .copied()
            .zip(args.iter().copied())
            .collect();
        if self.in_let.contains(&def) {
            // Not the parameters of a use of the same definition around this one.
            let seen = self.seen(body, names);
            own.extend(
                seen.into_iter()
                    .filter(|(name, _)| !flat.params.contains(name)),
            );
        }
        own.sort_unstable_by_key(|(name, _)| *name);
        let ring = self.rings[def.at()];
        let inside = place.ring.filter(|own| Some(own.ring) == ring);
        let Some(Ring { entry, .. }) = inside else {
            return Ok(self.one(Key::Case(What::Def(def), mode, own.into())));
        };
        let own: Names = own.into();
        let id = self.id(Key::Inner(def, mode, entry), Some(own.clone()));
        let old = self.cases[id].names.clone();
        if old != own {
            let Some(all) = self.join_names(&old, &own) else {
                self.place.file = flat.place.expect("a term has a place").file;
                let message = "this uses itself with another action or operator as an argument";
                let help = "Qedo can only follow the same one again";
                return Err(self.problem(body, message, help));
            };
            if all != old {
                self.cases[id].names = all;
                self.wait(id);
            }
        }
        Ok(self.result(id))
    }

    fn join_names(&mut self, a: &Names, b: &Names) -> Option<Names> {
        let mut all = Vec::new();
        for ((name, a), (_, b)) in a.iter().zip(&**b) {
            let both = match (a, b) {
                (Meaning::Value(a), Meaning::Value(b)) => Meaning::Value(self.kinds.join(*a, *b)),
                (Meaning::Term(a), Meaning::Term(b)) if a == b => Meaning::Term(*a),
                (Meaning::Term(a), Meaning::Term(b)) => {
                    let (a, b) = (self.terms[a.0].clone(), self.terms[b.0].clone());
                    if !Rc::ptr_eq(&a.term.kind, &b.term.kind) || a.place != b.place {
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
            TermKind::Use { def, .. } => self.call_with(*def, args, &names, place, mode),
            TermKind::Op(op, _) => {
                let args = self.values(args)?;
                Ok(self.kinds.operator(op.name, &args))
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
            ("SelectSeq" | "SortSeq", [list, _]) => {
                let list = self.values(&[*list])?[0];
                Ok(match self.kinds.function_in(list) {
                    Some(of) => self.kinds.list(of.value),
                    None => NOTHING,
                })
            }
            ("BagOfAll", [Meaning::Term(each), bag]) => {
                let bag = self.values(&[*bag])?[0];
                let Some(of) = self.kinds.function_in(bag) else {
                    return Ok(NOTHING);
                };
                let key = self.apply(*each, &[Meaning::Value(of.key)], Mode::Value)?;
                let from = SetOf {
                    of: key,
                    exact: None,
                    is_from_one: false,
                };
                let count = self.kinds.number();
                Ok(self.kinds.function(&from, count))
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
                            self.gives(variable, name, right)?;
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
                TermKind::Use { def, args, .. } => {
                    self.call(*def, args, mode)?;
                }
                TermKind::Local(id, args) => {
                    if let Some(Meaning::Term(outer)) = self.meaning_of(*id) {
                        let before = self.needs.len();
                        let mut meanings = Vec::new();
                        for arg in args {
                            meanings.push(self.meaning(arg, 0, mode)?);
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

    /// `variable = right`, or with `\in` or `\subseteq`.
    fn gives(&mut self, variable: SymbolId, op: &str, right: &'a Term) -> Out<()> {
        let before = self.needs.len();
        let right = self.type_of(right)?;
        if self.needs.len() > before {
            return Ok(());
        }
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
        Ok(())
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

fn constant(value: &Value) -> Constant {
    match value {
        Value::Bool(value) => Constant::Bool(*value),
        Value::Int(value) => Constant::Int((*value).into()),
        Value::String(text) => Constant::Name(Name::String(text.as_str().into())),
        Value::Model(name) => Constant::Name(Name::Model(name.as_str().into())),
        Value::Set(items) => Constant::Set(Rc::new(items.iter().map(constant).collect())),
    }
}

/// `12`, `\b11`, `\o17` or `\hff`. Not `1.5`.
fn number(text: &str) -> Option<i64> {
    let radix = match text.as_bytes() {
        [b'\\', b'b' | b'B', ..] => 2,
        [b'\\', b'o' | b'O', ..] => 8,
        [b'\\', b'h' | b'H', ..] => 16,
        _ => return text.parse().ok(),
    };
    i64::from_str_radix(&text[2..], radix).ok()
}
