//! Writes out the definitions that speak of time, so that each part that is left is about one state
//! or one step.

use super::*;
use crate::flat::{Behavior, Flat, FlatBody, Level};
use std::collections::{HashMap, HashSet};

/// How many terms and formulas this may make.
const MAX_MADE: usize = 1_000_000;
/// How many formulas may be inside each other.
const MAX_DEPTH: usize = 100;
/// How many names in a row may stand for a step in `<<A>>_v`.
const MAX_NAMES: usize = 1000;

/// The formulas that the `.cfg` file names. [`FormulaKind::Steps`] and [`FormulaKind::Once`] may be
/// anywhere in them.
pub struct Written {
    pub behavior: Option<Formula>,
    pub properties: Vec<Formula>,
}

pub fn rules(spec: &mut Spec) -> Result<Written> {
    let mut has_time = vec![false; spec.defs.len()];
    mark_time(&spec.defs, 0..spec.defs.len(), &mut has_time);
    let specification = match &spec.behavior {
        Behavior::Specification(rule) => Some(rule.def),
        _ => None,
    };
    let properties: Vec<_> = spec.properties.iter().map(|rule| rule.def).collect();
    let mut writer = Writer {
        spec,
        specification,
        has_time,
        arguments: HashSet::new(),
        file: FileId(0),
        lets: Vec::new(),
        left: MAX_MADE,
        depth: 0,
    };
    let behavior = specification.map(|def| writer.rule(def)).transpose()?;
    let properties = properties.into_iter().map(|def| writer.rule(def));
    let properties = properties.collect::<Result<_>>()?;
    Ok(Written {
        behavior,
        properties,
    })
}

struct Writer<'a> {
    spec: &'a mut Spec,
    /// The definition after `SPECIFICATION`.
    specification: Option<DefId>,
    /// For each definition, whether it speaks of time.
    has_time: Vec<bool>,
    /// The definitions made for arguments, which have the names of parameters.
    arguments: HashSet<DefId>,
    /// The file of the terms that are read.
    file: FileId,
    /// The definitions of each `LET` around, and those made for arguments.
    lets: Vec<Rc<[DefId]>>,
    left: usize,
    depth: usize,
}

impl Writer<'_> {
    fn rule(&mut self, def: DefId) -> Result<Formula> {
        let place = place_of(self.spec, def);
        self.file = place.file;
        let kind = TermKind::Use {
            path: Vec::new(),
            def,
            args: Vec::new(),
        };
        self.formula(&Term::new(kind, place.span), true)
    }

    // --- limits and messages ---

    fn problem<T>(&self, span: Span, message: impl Into<String>, help: &str) -> Result<T> {
        problem(self.spec, self.place(span), message, help)
    }

    fn place(&self, span: Span) -> Place {
        Place {
            file: self.file,
            span,
        }
    }

    fn spend(&mut self, count: usize, span: Span) -> Result<()> {
        match self.left.checked_sub(count) {
            Some(left) => self.left = left,
            None => {
                let help = "definitions with `[]`, `<>`, `~>`, `WF` or `SF` are written out where \
                            they are used, and here that makes too much";
                return self.problem(span, "this formula is too large for Qedo", help);
            }
        }
        Ok(())
    }

    // --- formulas ---

    /// `top`: only `/\` and `\A` are around it.
    fn formula(&mut self, term: &Term, top: bool) -> Result<Formula> {
        self.spend(1, term.span)?;
        if self.depth == MAX_DEPTH {
            let message = "this is too deep inside other formulas";
            return self.problem(term.span, message, "make the formula simpler");
        }
        self.depth += 1;
        let formula = self.any_formula(term, top)?;
        self.depth -= 1;
        Ok(formula)
    }

    fn any_formula(&mut self, term: &Term, top: bool) -> Result<Formula> {
        let place = self.place(term.span);
        if !self.speaks_of_time(term)? {
            let part = self.part(term)?;
            return Ok(Formula {
                name: self.name_of(term),
                kind: FormulaKind::State(part),
                place,
            });
        }
        let kind = match &*term.kind {
            TermKind::Use { def, args, .. } => {
                // `Assert(P, "no")` and the like
                if !matches!(self.spec.defs[def.at()].body, FlatBody::Term(_)) {
                    return self.not_here(term);
                }
                let mut formula = self.inside(*def, args, term.span, |writer, body| {
                    writer.formula(body, top)
                })?;
                formula.name = formula.name.or_else(|| self.name_of(term));
                return Ok(formula);
            }
            TermKind::Let { defs, body, .. } => {
                self.lets.push(defs.clone());
                let formula = self.formula(body, top)?;
                self.lets.pop();
                return Ok(formula);
            }
            TermKind::List { and, .. } => self.joined(term, *and, top)?,
            TermKind::Op(op, operands) => match (op.name, &operands[..]) {
                ("=>", [a, b]) if top && self.is_specification(a) => return self.formula(b, true),
                _ => self.operator(term, op.name, operands, top)?,
            },
            TermKind::If([test, then, other]) => {
                let test = self.formula(test, false)?;
                let then = self.formula(then, false)?;
                FormulaKind::If(Box::new([test, then, self.formula(other, false)?]))
            }
            TermKind::Quantified { all, bounds, body } => {
                let bounds = self.bounds(bounds, term.span)?;
                FormulaKind::Each {
                    all: *all,
                    bounds,
                    body: Box::new(self.formula(body, top && *all)?),
                }
            }
            TermKind::Fair {
                strong,
                sub,
                action,
            } => self.fair(*strong, action, sub, &[], place)?,
            TermKind::Free { defs, body } => match &*body.kind {
                TermKind::Fair {
                    strong,
                    sub,
                    action,
                } => self.fair(*strong, action, sub, defs, place)?,
                _ => return self.not_here(term),
            },
            TermKind::Unbounded { temporal: true, .. } => {
                let help = "TLC cannot check it either";
                let message = "Qedo cannot check hidden variables, `\\EE` and `\\AA`";
                return self.problem(term.span, message, help);
            }
            TermKind::Unbounded { .. } => {
                let message = "Qedo cannot go through all values here";
                let help = "say from which set they are, as in `\\A x \\in S : …`";
                return self.problem(term.span, message, help);
            }
            _ => return self.not_here(term),
        };
        Ok(Formula {
            kind,
            place,
            name: None,
        })
    }

    /// The operators have a function of their own, so that [`Self::any_formula`] needs less stack.
    fn operator(
        &mut self,
        term: &Term,
        name: &str,
        operands: &[Term],
        top: bool,
    ) -> Result<FormulaKind> {
        Ok(match (name, operands) {
            ("/\\", _) => self.joined(term, true, top)?,
            ("\\/", _) => self.joined(term, false, top)?,
            ("~", [a]) => FormulaKind::Not(Box::new(self.formula(a, false)?)),
            ("=>", [a, b]) => FormulaKind::Implies(self.both(a, b)?),
            ("~>", [a, b]) => FormulaKind::LeadsTo(self.both(a, b)?),
            ("[]", [a]) => match self.act(a, false)? {
                Some(act) => FormulaKind::Steps(act),
                None => always(self.formula(a, false)?),
            },
            ("<>", [a]) => match self.act(a, true)? {
                Some(act) => FormulaKind::Once(act),
                None => eventually(self.formula(a, false)?),
            },
            ("<=>" | "-+->", _) => {
                let message = format!("Qedo cannot check `{name}` between formulas");
                let help = match name {
                    "<=>" => "write it as `(A => B) /\\ (B => A)`",
                    _ => "TLC cannot check it either",
                };
                return self.problem(term.span, message, help);
            }
            _ => return self.not_here(term),
        })
    }

    fn not_here<T>(&self, term: &Term) -> Result<T> {
        let message = "Qedo cannot check a formula about time inside this";
        let help = "`[]`, `<>`, `~>`, `WF` and `SF` can be inside `/\\`, `\\/`, `~`, `=>`, \
                    `IF`, `LET`, and `\\A` and `\\E` with a set";
        self.problem(term.span, message, help)
    }

    fn both(&mut self, a: &Term, b: &Term) -> Result<Box<[Formula; 2]>> {
        let a = self.formula(a, false)?;
        Ok(Box::new([a, self.formula(b, false)?]))
    }

    fn speaks_of_time(&mut self, term: &Term) -> Result<bool> {
        let mut count = 0;
        let has_time = all_inside(term)
            .inspect(|_| count += 1)
            .any(|term| is_time_here(term, &self.has_time));
        self.spend(count, term.span)?;
        Ok(has_time)
    }

    /// All parts of `a /\ b /\ c`, which may be a longer row than the stack is deep.
    fn joined(&mut self, term: &Term, and: bool, top: bool) -> Result<FormulaKind> {
        let mut waiting = vec![term];
        let mut parts = Vec::new();
        while let Some(term) = waiting.pop() {
            match &*term.kind {
                TermKind::List { and: this, items } if *this == and => {
                    waiting.extend(items.iter().rev());
                }
                TermKind::Op(op, operands) if op.name == ["\\/", "/\\"][usize::from(and)] => {
                    waiting.extend(operands.iter().rev());
                }
                _ => parts.push(self.formula(term, and && top)?),
            }
        }
        Ok(match and {
            true => FormulaKind::And(parts),
            false => FormulaKind::Or(parts),
        })
    }

    fn is_specification(&self, term: &Term) -> bool {
        matches!(&*term.kind, TermKind::Use { def, .. } if Some(*def) == self.specification)
    }

    fn fair(
        &mut self,
        strong: bool,
        action: &Term,
        sub: &Term,
        free: &[DefId],
        place: Place,
    ) -> Result<FormulaKind> {
        Ok(FormulaKind::Fair(Fair {
            strong,
            act: self.parts(action, sub)?,
            free: free.to_vec(),
            place,
        }))
    }

    fn parts(&mut self, action: &Term, sub: &Term) -> Result<Act> {
        Ok(Act {
            action: self.part(action)?,
            sub: self.part(sub)?,
        })
    }

    /// `[A]_v`, or `<<A>>_v` with `changes`, if `term` is one or a name for one.
    fn act(&mut self, term: &Term, changes: bool) -> Result<Option<Act>> {
        if !self.is_act(term, changes) {
            return Ok(None);
        }
        self.spend(1, term.span)?;
        match &*term.kind {
            TermKind::Action { action, sub, .. } => self.parts(action, sub).map(Some),
            TermKind::Let { defs, body, .. } => {
                self.lets.push(defs.clone());
                let act = self.act(body, changes)?;
                self.lets.pop();
                Ok(act)
            }
            TermKind::Use { def, args, .. } => {
                self.inside(*def, args, term.span, |writer, body| {
                    writer.act(body, changes)
                })
            }
            _ => Ok(None),
        }
    }

    /// Whether [`Self::act`] finds something. If not, `term` can still be read as a formula.
    fn is_act(&self, term: &Term, changes: bool) -> bool {
        let mut term = term;
        // The parameters of the definitions around `term`, with their arguments.
        let mut given: Vec<Given> = Vec::new();
        // The last one in `given` whose names `term` can use.
        let mut around = None;
        // What `term` is used with, if it is the argument for an operator, and the `around` of that.
        let mut applied: (&[Term], Option<usize>) = (&[], None);
        for _ in 0..MAX_NAMES {
            let (params, (args, names), body) = match &*term.kind {
                TermKind::Action { changes: this, .. } => return *this == changes,
                TermKind::Let { body, .. } => {
                    term = body;
                    continue;
                }
                TermKind::Use { def, args, .. } => {
                    let flat = &self.spec.defs[def.at()];
                    let FlatBody::Term(body) = &flat.body else {
                        return false;
                    };
                    // An operator without arguments here gets those that it is used with.
                    let args = match args.is_empty() && !flat.params.is_empty() {
                        true => applied,
                        false => (&args[..], around),
                    };
                    (&flat.params, args, body)
                }
                TermKind::Lambda(params, body) => (params, applied, body),
                TermKind::Local(id, args) => {
                    // An operator may be handed on by its name alone.
                    if !args.is_empty() {
                        applied = (args, around);
                    }
                    let mut found = None;
                    while let (Some(at), None) = (around, found) {
                        let one = &given[at];
                        around = one.around;
                        found = one.params.iter().position(|param| param == id);
                        if let Some(place) = found {
                            let Some(value) = one.args.get(place) else {
                                return false;
                            };
                            term = value;
                            around = one.names;
                        }
                    }
                    if found.is_none() {
                        return false;
                    }
                    continue;
                }
                _ => return false,
            };
            term = body;
            if !params.is_empty() {
                given.push(Given {
                    params,
                    args,
                    names,
                    around,
                });
                around = Some(given.len() - 1);
            }
        }
        false
    }

    fn bounds(&mut self, bounds: &[Bound], span: Span) -> Result<Bounds> {
        let mut read = Vec::new();
        for bound in bounds {
            if self.speaks_of_time(&bound.set)? {
                return self.not_here(&bound.set);
            }
            read.push(Bound {
                names: bound.names.clone(),
                set: self.part(&bound.set)?.term,
            });
        }
        Ok(Bounds {
            file: self.file,
            span,
            bounds: read.into(),
        })
    }

    // --- parts ---

    /// `term` with the `LET`s that it needs.
    fn part(&mut self, term: &Term) -> Result<Part> {
        let mut part = term.clone();
        if !self.lets.is_empty() {
            let mut uses = HashSet::new();
            self.uses(term, &mut uses)?;
            for at in (0..self.lets.len()).rev() {
                let defs = self.lets[at].clone();
                self.spend(defs.len(), term.span)?;
                if !defs.iter().any(|def| uses.contains(def)) {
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
    fn uses(&mut self, term: &Term, uses: &mut HashSet<DefId>) -> Result<()> {
        let mut waiting = vec![term.clone()];
        let mut count = 0;
        while let Some(term) = waiting.pop() {
            count += 1;
            match &*term.kind {
                TermKind::Use { def, .. } => drop(uses.insert(*def)),
                TermKind::Let { defs, .. } => {
                    for def in defs.iter() {
                        if let FlatBody::Term(body) = &self.spec.defs[def.at()].body {
                            waiting.push(body.clone());
                        }
                    }
                }
                _ => {}
            }
            waiting.extend(term.kind.inside().into_iter().cloned());
        }
        self.spend(count, term.span)
    }

    fn uses_of(&mut self, def: DefId, uses: &mut HashSet<DefId>) -> Result<()> {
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
    fn name_of(&self, term: &Term) -> Option<String> {
        match &*term.kind {
            TermKind::Use { def, args, .. } if args.is_empty() && !self.arguments.contains(def) => {
                Some(self.spec.defs[def.at()].name.clone())
            }
            _ => None,
        }
    }

    /// Calls `read` with the body of `def`, in which the arguments are in the place of the
    /// parameters.
    fn inside<T>(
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
        if !flat.params.is_empty() {
            let params = flat.params.clone();
            let mut copier = Copier::new(self, &params, args, place.file);
            body = copier.term(&body)?;
            let (made, copies) = (copier.made, copier.defs);
            let copies = copies.into_values().map(DefId::at);
            mark_time(&self.spec.defs, copies, &mut self.has_time);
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

    fn add_def(&mut self, def: Flat) -> DefId {
        let id = DefId(self.spec.defs.len() as u32);
        self.has_time.push(false);
        self.spec.defs.push(def);
        id
    }
}

/// A definition with arguments, for `is_act`. The numbers are places in the list of these.
struct Given<'t> {
    params: &'t [LocalId],
    args: &'t [Term],
    /// The one whose names `args` can use, with those around it.
    names: Option<usize>,
    /// The next one whose names the body can use.
    around: Option<usize>,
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
                });
                // It uses only what was there before the copy.
                mark_time(
                    &self.writer.spec.defs,
                    [def.at()],
                    &mut self.writer.has_time,
                );
                self.writer.arguments.insert(def);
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
                    Some(meaning) => with_args(&meaning, args),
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
                let has_params = |def: &DefId| !self.writer.spec.defs[def.at()].params.is_empty();
                if defs.iter().any(has_params) {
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
        TermKind::Symbol(_, args)
        | TermKind::Local(_, args)
        | TermKind::Use { args, .. }
        | TermKind::Op(_, args) => args.is_empty(),
        _ => false,
    }
}

/// `name` with `args`, which it does not have yet.
fn with_args(name: &Term, args: Vec<Term>) -> TermKind {
    match &*name.kind {
        TermKind::Symbol(id, _) => TermKind::Symbol(*id, args),
        TermKind::Local(id, _) => TermKind::Local(*id, args),
        TermKind::Use { def, .. } => TermKind::Use {
            path: Vec::new(),
            def: *def,
            args,
        },
        TermKind::Op(op, _) => TermKind::Op(op, args),
        TermKind::Number(text) => TermKind::Number(text.clone()),
        TermKind::String(text) => TermKind::String(text.clone()),
        TermKind::Word(word) => TermKind::Word(word),
        _ => unreachable!("other arguments are definitions"),
    }
}

fn always(body: Formula) -> FormulaKind {
    match body.kind {
        FormulaKind::Once(act) => FormulaKind::Often(act),
        kind @ FormulaKind::Steps(_) => kind,
        kind if is_same_later(&kind) => kind,
        kind => FormulaKind::Always(Box::new(Formula { kind, ..body })),
    }
}

fn eventually(body: Formula) -> FormulaKind {
    match body.kind {
        FormulaKind::Steps(act) => FormulaKind::AtLast(act),
        kind @ FormulaKind::Once(_) => kind,
        kind if is_same_later(&kind) => kind,
        kind => FormulaKind::Eventually(Box::new(Formula { kind, ..body })),
    }
}

/// Whether it is true at one time of a behaviour just if it is true at all times.
fn is_same_later(kind: &FormulaKind) -> bool {
    use FormulaKind::*;
    matches!(kind, Often(_) | AtLast(_) | Fair(_))
}

/// Finds which of the definitions `new` speak of time, maybe through others. The others that they
/// use are known in `has_time`.
fn mark_time(defs: &[Flat], new: impl IntoIterator<Item = usize>, has_time: &mut [bool]) {
    let mut used_by: HashMap<DefId, Vec<usize>> = HashMap::new();
    let mut waiting = Vec::new();
    for at in new {
        let FlatBody::Term(body) = &defs[at].body else {
            continue;
        };
        for term in all_inside(body) {
            if is_time_here(term, has_time) {
                waiting.push(at);
            } else if let TermKind::Use { def, .. } = &*term.kind {
                used_by.entry(*def).or_default().push(at);
            }
        }
    }
    while let Some(at) = waiting.pop() {
        if !std::mem::replace(&mut has_time[at], true) {
            waiting.extend(used_by.remove(&DefId(at as u32)).unwrap_or_default());
        }
    }
}

fn is_time_here(term: &Term, defs: &[bool]) -> bool {
    is_time(term) || matches!(&*term.kind, TermKind::Use { def, .. } if defs[def.at()])
}

/// `term` and all terms inside.
fn all_inside(term: &Term) -> impl Iterator<Item = &Term> {
    let mut waiting = vec![term];
    std::iter::from_fn(move || {
        let term = waiting.pop()?;
        waiting.extend(term.kind.inside());
        Some(term)
    })
}

fn is_time(term: &Term) -> bool {
    match &*term.kind {
        TermKind::Op(op, _) => ["[]", "<>", "~>", "-+->"].contains(&op.name),
        TermKind::Fair { .. } => true,
        TermKind::Unbounded { temporal, .. } => *temporal,
        _ => false,
    }
}
