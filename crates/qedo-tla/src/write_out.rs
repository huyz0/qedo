//! Writes out the definitions that speak of time, or of a step, so that what is in them can be taken
//! apart.

use crate::flat::{Flat, FlatBody, Level, Source, Spec};
use crate::names::*;
use qedo_core::diagnostic::Diagnostic;
use qedo_core::span::Span;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// How many terms and formulas this may make.
const MAX_MADE: usize = 1_000_000;
/// How many formulas may be inside each other.
pub const MAX_DEPTH: usize = 100;

/// The mistake is in a box, so that the functions that call themselves need little stack.
pub type Result<T> = std::result::Result<T, Box<Problem>>;

/// A term about one state or one step. It has the `LET`s that it needs around it. So one definition
/// may be in the `LET`s of several parts.
#[derive(Clone, Debug)]
pub struct Part {
    /// The file with the spans in `term`.
    pub file: FileId,
    pub term: Term,
}

impl Part {
    pub fn place(&self) -> Place {
        Place {
            file: self.file,
            span: self.term.span,
        }
    }
}

/// `x \in S, <<y, z>> \in T`
#[derive(Clone, Debug)]
pub struct Bounds {
    pub file: FileId,
    pub span: Span,
    pub bounds: Rc<[Bound]>,
}

pub fn problem<T>(
    spec: &Spec,
    place: Place,
    message: impl Into<String>,
    help: impl Into<String>,
) -> Result<T> {
    Err(Box::new(problem_at(spec, place, message, help)))
}

pub fn problem_at(
    spec: &Spec,
    place: Place,
    message: impl Into<String>,
    help: impl Into<String>,
) -> Problem {
    let file = &spec.files[place.file.at()];
    Problem {
        file: format!("{}.tla", file.name),
        text: file.text.clone(),
        diagnostic: Diagnostic::error(place.span, message).with_help(help),
    }
}

/// What is taken apart.
#[derive(Clone, Copy, PartialEq)]
pub enum Goal {
    /// `[]`, `<>`, `~>`, `WF`, `SF`
    Time,
    /// `'`, `UNCHANGED`, `[A]_v`
    Steps,
}

impl Goal {
    fn is_sign(self, term: &Term) -> bool {
        match (self, &*term.kind) {
            (Goal::Time, TermKind::Op(op, _)) => ["[]", "<>", "~>", "-+->"].contains(&op.name),
            (Goal::Time, TermKind::Fair { .. }) => true,
            (Goal::Time, TermKind::Unbounded { temporal, .. }) => *temporal,
            (Goal::Steps, TermKind::Op(op, _)) => ["'", "UNCHANGED"].contains(&op.name),
            (Goal::Steps, TermKind::Action { .. }) => true,
            _ => false,
        }
    }

    /// The operators whose definitions are written out.
    fn signs(self) -> &'static str {
        match self {
            Goal::Time => "`[]`, `<>`, `~>`, `WF` or `SF`",
            Goal::Steps => "steps",
        }
    }
}

pub struct Writer<'a> {
    pub spec: &'a mut Spec,
    goal: Goal,
    /// For each definition, whether it has something that is looked for.
    marked: Vec<bool>,
    /// The file of the terms that are read.
    pub file: FileId,
    /// The definitions of each `LET` around, and those made for arguments.
    pub lets: Vec<Rc<[DefId]>>,
    left: usize,
    pub depth: usize,
}

/// Which definitions something uses.
#[derive(Default)]
pub struct Uses {
    names: HashSet<DefId>,
    /// The definitions whose bodies are in it.
    read: HashSet<DefId>,
}

impl Uses {
    pub fn has(&self, def: DefId) -> bool {
        self.names.contains(&def)
    }
}

impl<'a> Writer<'a> {
    pub fn new(spec: &'a mut Spec, goal: Goal) -> Self {
        let mut marked = vec![false; spec.defs.len()];
        mark(goal, &spec.defs, 0..spec.defs.len(), &mut marked);
        Writer {
            spec,
            goal,
            marked,
            file: FileId(0),
            lets: Vec::new(),
            left: MAX_MADE,
            depth: 0,
        }
    }

    // --- limits and messages ---

    pub fn problem<T>(&self, span: Span, message: impl Into<String>, help: &str) -> Result<T> {
        problem(self.spec, self.place(span), message, help)
    }

    pub fn place(&self, span: Span) -> Place {
        Place {
            file: self.file,
            span,
        }
    }

    pub fn spend(&mut self, count: usize, span: Span) -> Result<()> {
        match self.left.checked_sub(count) {
            Some(left) => self.left = left,
            None => {
                let help = format!(
                    "definitions with {} are written out where they are used{}, and here that \
                     makes too much",
                    self.goal.signs(),
                    match self.goal {
                        Goal::Time => "",
                        Goal::Steps => ", and an `IF` in front of a condition is read for each arm",
                    }
                );
                return self.problem(span, "this formula is too large for Qedo", &help);
            }
        }
        Ok(())
    }

    /// Whether `term` has something that is looked for.
    pub fn is_marked(&mut self, term: &Term) -> Result<bool> {
        let mut count = 0;
        let marked = all_inside(term)
            .inspect(|_| count += 1)
            .any(|term| is_mark(self.goal, term, &self.marked));
        self.spend(count, term.span)?;
        Ok(marked)
    }

    // --- parts ---

    /// `term` with the `LET`s that it needs.
    pub fn part(&mut self, term: &Term) -> Result<Part> {
        let mut part = term.clone();
        if !self.lets.is_empty() {
            let mut uses = Uses::default();
            self.uses(term, &mut uses)?;
            for at in (0..self.lets.len()).rev() {
                let defs = self.lets[at].clone();
                self.spend(defs.len(), term.span)?;
                if !defs.iter().any(|def| uses.has(*def)) {
                    continue;
                }
                for def in defs.iter() {
                    self.uses_of(*def, &mut uses)?;
                }
                let kind = TermKind::Let {
                    defs,
                    instances: Rc::from([]),
                    body: part,
                };
                part = Term::new(kind, term.span);
            }
        }
        Ok(Part {
            file: self.file,
            term: part,
        })
    }

    /// Adds the definitions that `term` names, also in the `LET`s in it.
    pub fn uses(&mut self, term: &Term, uses: &mut Uses) -> Result<()> {
        let mut waiting = vec![term.clone()];
        while let Some(term) = waiting.pop() {
            self.spend(1, term.span)?;
            match &*term.kind {
                TermKind::Use { def, .. } => drop(uses.names.insert(*def)),
                TermKind::Let { defs, .. } => {
                    for def in defs.iter().filter(|def| uses.read.insert(**def)) {
                        if let FlatBody::Term(body) = &self.spec.defs[def.at()].body {
                            waiting.push(body.clone());
                        }
                    }
                }
                _ => {}
            }
            waiting.extend(term.kind.inside().into_iter().cloned());
        }
        Ok(())
    }

    /// The same for the text of a definition. Nothing asks twice for one.
    pub fn uses_of(&mut self, def: DefId, uses: &mut Uses) -> Result<()> {
        match &self.spec.defs[def.at()].body {
            FlatBody::Term(body) => {
                let body = body.clone();
                self.uses(&body, uses)
            }
            _ => Ok(()),
        }
    }

    // --- definitions ---

    /// The name of the definition that `term` is, if it has no arguments.
    pub fn name_of(&self, term: &Term) -> Option<String> {
        match &*term.kind {
            TermKind::Use { def, args, .. } if args.is_empty() && !self.is_argument(*def) => {
                Some(self.spec.defs[def.at()].name.clone())
            }
            _ => None,
        }
    }

    /// The definition of the model that `def` is a copy of, or itself.
    pub fn origin(&self, def: DefId) -> DefId {
        match self.spec.defs[def.at()].source {
            Source::Copy(origin) => origin,
            _ => def,
        }
    }

    /// Whether `def` stands for an argument.
    pub fn is_argument(&self, def: DefId) -> bool {
        self.spec.defs[def.at()].source == Source::Argument
    }

    /// Calls `read` with the body of `def`, in which the arguments are in the place of the
    /// parameters.
    pub fn inside<T>(
        &mut self,
        def: DefId,
        args: &[Term],
        span: Span,
        read: impl FnOnce(&mut Self, &Term) -> Result<T>,
    ) -> Result<T> {
        let flat = &self.spec.defs[def.at()];
        let FlatBody::Term(body) = &flat.body else {
            unreachable!("only a term speaks of time or is a step");
        };
        if flat.recursive {
            let message = format!("Qedo cannot check `{}`, which uses itself", flat.name);
            let help = "a definition with `[]`, `<>`, `~>`, `WF` or `SF` may not use itself";
            return self.problem(span, message, help);
        }
        let mut body = body.clone();
        let place = flat.place.expect("a term has a place");
        let open = self.lets.len();
        let file = self.file;
        // A step can use one definition twice, as in `D /\ D`, and then its names must differ.
        if !flat.params.is_empty() || self.goal == Goal::Steps {
            let params = flat.params.clone();
            let mut copier = Copier::new(self, &params, args, place.file);
            body = copier.term(&body)?;
            let (made, copies) = (copier.made, copier.defs);
            let copies = copies.into_values().map(DefId::at);
            mark(self.goal, &self.spec.defs, copies, &mut self.marked);
            if !made.is_empty() {
                self.lets.push(made.into());
            }
        }
        self.file = place.file;
        let result = read(self, &body)?;
        self.file = file;
        self.lets.truncate(open);
        Ok(result)
    }

    /// Whether `def` has an `ENABLED` that cannot be copied, because it is in an instance with
    /// parameters.
    pub fn has_fixed(&mut self, def: DefId, span: Span) -> Result<bool> {
        let mut waiting = vec![def];
        let mut count = 0;
        let mut found = false;
        while let Some(def) = waiting.pop() {
            let FlatBody::Term(body) = &self.spec.defs[def.at()].body else {
                continue;
            };
            let mut terms = vec![body];
            while let Some(term) = terms.pop() {
                count += 1;
                match &*term.kind {
                    TermKind::Let { defs, .. } => waiting.extend(defs.iter()),
                    TermKind::Free { defs, .. } => found |= self.has_params(defs),
                    _ => {}
                }
                terms.extend(term.kind.inside());
            }
        }
        self.spend(count, span)?;
        Ok(found)
    }

    fn has_params(&self, defs: &[DefId]) -> bool {
        let has_params = |def: &DefId| !self.spec.defs[def.at()].params.is_empty();
        defs.iter().any(has_params)
    }

    /// A copy of `def`, in which all names are new.
    pub fn copy(&mut self, def: DefId, span: Span) -> Result<DefId> {
        let file = place_of(self.spec, def).file;
        let copies = Copier::new(self, &[], &[], file).let_defs(&[def], span)?;
        Ok(copies[0])
    }

    pub fn is_marked_def(&self, def: DefId) -> bool {
        self.marked[def.at()]
    }

    pub fn add_def(&mut self, def: Flat) -> DefId {
        let id = DefId(self.spec.defs.len() as u32);
        self.marked.push(false);
        self.spec.defs.push(def);
        id
    }
}

/// What a name means in a copy.
enum Meaning {
    /// This, with the arguments of the name.
    Term(Term),
    /// An argument that has not been used yet, and the name of its parameter.
    Argument(Term, Rc<str>),
}

/// Copies the body of a definition with arguments. Each name that it binds gets a new one, because
/// a definition can be written out inside its own argument.
struct Copier<'w, 'a> {
    writer: &'w mut Writer<'a>,
    /// The file of the body.
    file: FileId,
    names: HashMap<LocalId, Meaning>,
    /// The copies of `LET` definitions.
    defs: HashMap<DefId, DefId>,
    /// The definitions for arguments.
    made: Vec<DefId>,
}

impl<'w, 'a> Copier<'w, 'a> {
    fn new(writer: &'w mut Writer<'a>, params: &[LocalId], args: &[Term], file: FileId) -> Self {
        let meaning = |(param, arg): (&LocalId, &Term)| {
            let name = writer.spec.locals[param.at()].name.clone();
            (*param, Meaning::Argument(arg.clone(), name))
        };
        let names = params.iter().zip(args).map(meaning).collect();
        Copier {
            writer,
            file,
            names,
            defs: HashMap::new(),
            made: Vec::new(),
        }
    }

    /// What `name` stands for, if it is not itself.
    fn meaning(&mut self, name: LocalId) -> Option<Term> {
        let (arg, param) = match self.names.get(&name)? {
            Meaning::Term(term) => return Some(term.clone()),
            Meaning::Argument(arg, param) => (arg.clone(), param.clone()),
        };
        // Anything longer gets a name, so that it is there only once and its file is known.
        let term = match is_name(&arg) {
            true => arg,
            false => {
                let (params, body) = match &*arg.kind {
                    TermKind::Lambda(params, body) => (params.clone(), body.clone()),
                    _ => (Vec::new(), arg.clone()),
                };
                let def = self.writer.add_def(Flat {
                    name: param.to_string(),
                    params,
                    body: FlatBody::Term(body),
                    recursive: false,
                    // `sort` finds it.
                    level: Level::Constant,
                    place: Some(self.writer.place(arg.span)),
                    source: Source::Argument,
                });
                // It uses only what was there before the copy.
                mark(
                    self.writer.goal,
                    &self.writer.spec.defs,
                    [def.at()],
                    &mut self.writer.marked,
                );
                self.made.push(def);
                let kind = TermKind::Use {
                    path: Vec::new(),
                    def,
                    args: Vec::new(),
                };
                Term::new(kind, arg.span)
            }
        };
        self.names.insert(name, Meaning::Term(term.clone()));
        Some(term)
    }

    fn problem<T>(&self, span: Span, message: &str, help: &str) -> Result<T> {
        let file = self.file;
        problem(self.writer.spec, Place { file, span }, message, help)
    }

    fn all(&mut self, terms: &[Term]) -> Result<Vec<Term>> {
        terms.iter().map(|term| self.term(term)).collect()
    }

    /// Copies a term that is no row.
    fn other(&mut self, term: &Term) -> Result<Term> {
        let kind = match &*term.kind {
            TermKind::Local(name, args) => {
                let args = self.all(args)?;
                match self.meaning(*name) {
                    Some(meaning) => with_args(&meaning, args, term.span),
                    None => TermKind::Local(*name, args),
                }
            }
            TermKind::Use { def, args, .. } => TermKind::Use {
                path: Vec::new(),
                def: *self.defs.get(def).unwrap_or(def),
                args: self.all(args)?,
            },
            TermKind::Let { defs, body, .. } => {
                let defs = self.let_defs(defs, term.span)?;
                TermKind::Let {
                    defs,
                    instances: Rc::from([]),
                    body: self.term(body)?,
                }
            }
            TermKind::Free { defs, body } => {
                if self.writer.has_params(defs) {
                    let message = "Qedo cannot check this in an instance with parameters";
                    let help = "a variable of the instance stands for something that depends on \
                                its parameters. Make an instance without parameters for each value";
                    return self.problem(term.span, message, help);
                }
                let copy = |def| *self.defs.get(def).unwrap_or(def);
                TermKind::Free {
                    defs: defs.iter().map(copy).collect(),
                    body: self.term(body)?,
                }
            }
            kind => kind.map(self)?,
        };
        Ok(Term::new(kind, term.span))
    }

    fn let_defs(&mut self, defs: &[DefId], span: Span) -> Result<Rc<[DefId]>> {
        let mut copies = Vec::new();
        // The definitions of an instance with parameters all have the same ones, so each body needs
        // its own copies of them.
        let mut own = Vec::new();
        for def in defs {
            self.writer.spend(1, span)?;
            let flat = &self.writer.spec.defs[def.at()];
            // An argument stays one, and a copy of a copy is one of the first.
            let source = match flat.source {
                Source::Model => Source::Copy(*def),
                source => source,
            };
            let copy = Flat {
                name: flat.name.clone(),
                params: Vec::new(),
                body: match &flat.body {
                    FlatBody::Term(body) => FlatBody::Term(body.clone()),
                    FlatBody::Standard(args) => FlatBody::Standard(args),
                    FlatBody::Given(given) => FlatBody::Given(given.clone()),
                },
                recursive: flat.recursive,
                level: flat.level,
                place: flat.place,
                source,
            };
            let params = flat.params.clone();
            let id = self.writer.add_def(copy);
            self.defs.insert(*def, id);
            copies.push(id);
            let mut meanings = Vec::new();
            for name in params {
                let before = self.names.remove(&name);
                let copy = self.bind(name)?;
                self.writer.spec.defs[id.at()].params.push(copy);
                let meaning = self.names.remove(&name).expect("it was bound");
                self.names.extend(before.map(|before| (name, before)));
                meanings.push((name, meaning));
            }
            own.push(meanings);
        }
        for (id, meanings) in copies.iter().zip(own) {
            let flat = &self.writer.spec.defs[id.at()];
            if let FlatBody::Term(body) = &flat.body {
                let (body, place) = (body.clone(), flat.place);
                let place = place.expect("a term has a place");
                let file = std::mem::replace(&mut self.file, place.file);
                let swap = |(name, meaning)| (name, self.names.insert(name, meaning));
                let before: Vec<_> = meanings.into_iter().map(swap).collect();
                let body = self.term(&body)?;
                for (name, before) in before {
                    self.names.remove(&name);
                    self.names.extend(before.map(|before| (name, before)));
                }
                self.file = file;
                self.writer.spec.defs[id.at()].body = FlatBody::Term(body);
            }
        }
        Ok(copies.into())
    }
}

impl Change for Copier<'_, '_> {
    type Error = Box<Problem>;

    fn term(&mut self, term: &Term) -> Result<Term> {
        let mut done = Vec::new();
        for part in term.row().into_iter().rev() {
            self.writer.spend(1, term.span)?;
            let kind = match &*part.kind {
                TermKind::Op(op, operands) => {
                    TermKind::Op(op, done.split_off(done.len() - operands.len()))
                }
                TermKind::Index(_, args) => {
                    let base = done.pop().expect("a row has the base first");
                    TermKind::Index(base, self.all(args)?)
                }
                TermKind::Field(_, name) => {
                    let base = done.pop().expect("a row has the base first");
                    TermKind::Field(base, name.clone())
                }
                _ => {
                    done.push(self.other(part)?);
                    continue;
                }
            };
            done.push(Term::new(kind, part.span));
        }
        Ok(done.pop().expect("a row has a term"))
    }

    fn bind(&mut self, name: LocalId) -> Result<LocalId> {
        let locals = &mut self.writer.spec.locals;
        let id = LocalId(locals.len() as u32);
        let local = locals[name.at()].clone();
        let span = local.place.span;
        locals.push(local);
        let term = Term::new(TermKind::Local(id, Vec::new()), span);
        self.names.insert(name, Meaning::Term(term));
        self.writer.spend(1, span)?;
        Ok(id)
    }
}

/// Where a definition is that the `.cfg` file names.
pub fn place_of(spec: &Spec, def: DefId) -> Place {
    // An operator of a standard module has no place.
    spec.defs[def.at()].place.unwrap_or(Place {
        file: FileId(0),
        span: Span::at(0),
    })
}

/// Whether `term` is so short that it can be in many places.
fn is_name(term: &Term) -> bool {
    match &*term.kind {
        TermKind::Number(_) | TermKind::String(_) | TermKind::Word(_) => true,
        TermKind::Symbol(_, args) | TermKind::Local(_, args) | TermKind::Use { args, .. } => {
            args.is_empty()
        }
        // `x'` is so short too, and an assignment to it is easy to see then.
        TermKind::Op(op, args) => {
            args.is_empty() || op.name == "'" && matches!(&*args[0].kind, TermKind::Symbol(..))
        }
        _ => false,
    }
}

/// `name` with `args`, which it does not have yet. It stands at `span` then, maybe in another file.
fn with_args(name: &Term, args: Vec<Term>, span: Span) -> TermKind {
    match &*name.kind {
        TermKind::Symbol(id, _) => TermKind::Symbol(*id, args),
        TermKind::Local(id, _) => TermKind::Local(*id, args),
        TermKind::Use { def, .. } => TermKind::Use {
            path: Vec::new(),
            def: *def,
            args,
        },
        TermKind::Op(op, operands) if operands.is_empty() => TermKind::Op(op, args),
        TermKind::Op(op, operands) => {
            let operands = operands.iter();
            let operands = operands.map(|operand| match &*operand.kind {
                TermKind::Symbol(id, args) => Term::new(TermKind::Symbol(*id, args.clone()), span),
                _ => operand.clone(),
            });
            TermKind::Op(op, operands.collect())
        }
        TermKind::Number(text) => TermKind::Number(text.clone()),
        TermKind::String(text) => TermKind::String(text.clone()),
        TermKind::Word(word) => TermKind::Word(word),
        _ => unreachable!("other arguments are definitions"),
    }
}

/// Finds which of the definitions `new` have a sign of `goal`, maybe through others. The others that
/// they use are known in `marked`.
fn mark(goal: Goal, defs: &[Flat], new: impl IntoIterator<Item = usize>, marked: &mut [bool]) {
    let mut used_by: HashMap<DefId, Vec<usize>> = HashMap::new();
    let mut waiting = Vec::new();
    for at in new {
        let FlatBody::Term(body) = &defs[at].body else {
            continue;
        };
        for term in all_inside(body) {
            if is_mark(goal, term, marked) {
                waiting.push(at);
            } else if let TermKind::Use { def, .. } = &*term.kind {
                used_by.entry(*def).or_default().push(at);
            }
        }
    }
    while let Some(at) = waiting.pop() {
        if !std::mem::replace(&mut marked[at], true) {
            waiting.extend(used_by.remove(&DefId(at as u32)).unwrap_or_default());
        }
    }
}

fn is_mark(goal: Goal, term: &Term, marked: &[bool]) -> bool {
    goal.is_sign(term) || matches!(&*term.kind, TermKind::Use { def, .. } if marked[def.at()])
}

/// `term` and all terms inside, but for those in `ENABLED`, which is about one state.
fn all_inside(term: &Term) -> impl Iterator<Item = &Term> {
    let mut waiting = vec![term];
    std::iter::from_fn(move || {
        let term = waiting.pop()?;
        if !matches!(&*term.kind, TermKind::Op(op, _) if op.name == "ENABLED") {
            waiting.extend(term.kind.inside());
        }
        Some(term)
    })
}
