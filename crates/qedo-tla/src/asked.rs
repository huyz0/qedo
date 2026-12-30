//! Writes definitions out where a parameter takes part in what `ENABLED` or fairness asks.
//!
//! With `Can(w) == ENABLED (x' = 1 /\ UNCHANGED w)`, `Can(y)` asks for a new `y`. A name for a value
//! cannot say so, so `Can(y)` becomes `ENABLED (x' = 1 /\ UNCHANGED y)`. So does `Can(A)` with a step
//! `A`. What is constant can stay an argument, as its new value is the old one.

use crate::flat::cycles::rings_of;
use crate::flat::{Flat, FlatBody, Level, Source, Spec};
use crate::names::*;
use crate::types::scope::Scope;
use crate::write_out::{problem, Goal, Writer};
use std::collections::{HashMap, HashSet};

type Result<T> = std::result::Result<T, Box<Problem>>;

/// Goes through all definitions of `spec`, before anything is taken apart.
pub fn write_out(spec: &mut Spec) -> Result<()> {
    let variables = spec.variables.iter().copied().collect();
    let scope = Scope::new(spec, &rings_of(&spec.defs));
    let mut asked = Asked {
        writer: Writer::new(spec, Goal::Steps),
        variables,
        free: HashSet::new(),
        scope,
        asks: Asks::default(),
        instance: String::new(),
    };
    asked.asks = asked.find()?;
    if asked.asks.any.is_empty() {
        return Ok(());
    }
    let new = asked.writer.spec.defs.len();
    // This makes more definitions, which can need it too.
    let mut at = 0;
    while let Some(flat) = asked.writer.spec.defs.get(at) {
        if let (FlatBody::Term(body), Some(place)) = (&flat.body, flat.place) {
            let body = body.clone();
            asked.writer.file = place.file;
            asked.instance = instance_of(&flat.name);
            let body = asked.term(&body)?;
            asked.writer.spec.defs[at].body = FlatBody::Term(body);
        }
        at += 1;
    }
    crate::branches::set_levels(spec, new);
    Ok(())
}

/// `I!J` in `I!J!F`
fn instance_of(name: &str) -> String {
    let end = name.rfind('!').unwrap_or(0);
    name[..end].to_string()
}

/// The names that are asked about.
#[derive(Default)]
struct Asks {
    /// Those whose new value is needed.
    new: HashSet<LocalId>,
    /// All. One can stand for a step.
    any: HashSet<LocalId>,
}

/// What a term speaks of.
#[derive(Default)]
struct Depends {
    variables: HashSet<SymbolId>,
    /// Whether it can have a new value. A variable of an instance can even if it stands for 0.
    varies: bool,
    is_step: bool,
    /// The definitions for variables of instances that some `ENABLED` in it knows.
    free: HashSet<DefId>,
}

struct Asked<'a> {
    writer: Writer<'a>,
    variables: HashSet<SymbolId>,
    /// All definitions that stand for a variable of an instance in some [`TermKind::Free`].
    free: HashSet<DefId>,
    /// What `ENABLED` and fairness ask about.
    asks: Asks,
    /// The instance of the term that is read, as in [`instance_of`].
    instance: String,
    /// The names around each definition of a `LET` that it uses.
    scope: Scope,
}

impl Asked<'_> {
    // --- which parameters ---

    fn find(&mut self) -> Result<Asks> {
        let mut asks = Asks::default();
        // For each parameter, what stands for it somewhere.
        let mut given: HashMap<LocalId, Vec<Term>> = HashMap::new();
        for at in 0..self.writer.spec.defs.len() {
            let FlatBody::Term(body) = &self.writer.spec.defs[at].body else {
                continue;
            };
            let mut waiting = vec![body.clone()];
            while let Some(term) = waiting.pop() {
                match &*term.kind {
                    TermKind::Op(op, args) if op.name == "ENABLED" => {
                        self.names(&args[0], false, &mut asks)?;
                    }
                    TermKind::Free { defs, .. } => self.free.extend(defs.iter()),
                    TermKind::Fair { sub, action, .. } => {
                        self.names(sub, true, &mut asks)?;
                        self.names(action, false, &mut asks)?;
                    }
                    TermKind::Use { def, args, .. } => {
                        let params = &self.writer.spec.defs[def.at()].params;
                        for (param, arg) in params.iter().zip(args) {
                            given.entry(*param).or_default().push(arg.clone());
                        }
                    }
                    _ => {}
                }
                waiting.extend(term.kind.inside().into_iter().cloned());
            }
        }
        // `F(k) == Can(k)` asks about its parameter too.
        loop {
            let count = (asks.new.len(), asks.any.len());
            for (param, args) in &given {
                if asks.any.contains(param) {
                    let is_new = asks.new.contains(param);
                    for arg in args {
                        self.names(arg, is_new, &mut asks)?;
                    }
                }
            }
            if count == (asks.new.len(), asks.any.len()) {
                return Ok(asks);
            }
        }
    }

    /// Adds the names in `term`, which is in an `ENABLED`. With `is_new`, it is read after the step.
    fn names(&mut self, term: &Term, is_new: bool, asks: &mut Asks) -> Result<()> {
        let mut waiting = vec![(term.clone(), is_new)];
        // The parameters of a `LAMBDA` in it are no names from outside.
        let mut own = HashSet::new();
        while let Some((term, is_new)) = waiting.pop() {
            self.writer.spend(1, term.span)?;
            let mut inside_is_new = is_new;
            match &*term.kind {
                TermKind::Lambda(params, _) => own.extend(params.iter().copied()),
                TermKind::Local(name, _) if !own.contains(name) => {
                    asks.any.insert(*name);
                    if is_new {
                        asks.new.insert(*name);
                    }
                }
                TermKind::Op(op, _) if ["'", "UNCHANGED"].contains(&op.name) => {
                    inside_is_new = true;
                }
                TermKind::Action { .. } => inside_is_new = true,
                TermKind::Use { def, .. } => {
                    inside_is_new |= self.writer.is_marked_def(*def);
                    let names = self.scope.around.get(def).into_iter().flatten();
                    for name in names.filter(|name| !own.contains(name)) {
                        asks.any.insert(*name);
                        if inside_is_new {
                            asks.new.insert(*name);
                        }
                    }
                }
                _ => {}
            }
            let inside = term.kind.inside().into_iter().cloned();
            waiting.extend(inside.map(|term| (term, inside_is_new)));
        }
        Ok(())
    }

    // --- writing out ---

    /// What `term` speaks of, without what is behind the definitions in `skip`.
    fn depends(&mut self, term: &Term, skip: &HashSet<DefId>) -> Result<Depends> {
        let mut found = Depends::default();
        let mut seen = skip.clone();
        let mut waiting = vec![term.clone()];
        while let Some(term) = waiting.pop() {
            self.writer.spend(1, term.span)?;
            match &*term.kind {
                TermKind::Symbol(id, _) if self.variables.contains(id) => {
                    found.variables.insert(*id);
                }
                TermKind::Op(op, _) => {
                    found.is_step |= ["'", "UNCHANGED"].contains(&op.name);
                }
                TermKind::Action { .. } => found.is_step = true,
                TermKind::Free { defs, .. } => found.free.extend(defs.iter()),
                TermKind::Use { def, .. } if seen.insert(*def) => {
                    found.varies |= self.free.contains(&self.writer.origin(*def));
                    if let FlatBody::Term(body) = &self.writer.spec.defs[def.at()].body {
                        waiting.push(body.clone());
                    }
                }
                _ => {}
            }
            waiting.extend(term.kind.inside().into_iter().cloned());
        }
        found.varies |= !found.variables.is_empty();
        Ok(found)
    }

    /// The parameters of `def`, as they are in the model.
    fn params(&self, def: DefId) -> &[LocalId] {
        &self.writer.spec.defs[self.writer.origin(def).at()].params
    }

    fn is_asked(&mut self, term: &Term, def: DefId, args: &[Term]) -> Result<bool> {
        let mut is_asked = false;
        for (param, arg) in self.params(def).to_vec().iter().zip(args) {
            if !self.asks.any.contains(param) {
                continue;
            }
            let found = self.depends(arg, &HashSet::new())?;
            if found.is_step || found.varies && self.asks.new.contains(param) {
                self.is_clear(term, def, &found.variables)?;
                is_asked = true;
            }
        }
        Ok(is_asked)
    }

    /// With `I == INSTANCE S WITH n <- x`, `I!Can(x)` is not clear: `ENABLED` in `S` asks for a new
    /// `n`, and TLC takes the new `x` as another one. In [`Spec`], both are `x`.
    fn is_clear(&mut self, term: &Term, def: DefId, reads: &HashSet<SymbolId>) -> Result<()> {
        let flat = &self.writer.spec.defs[def.at()];
        let is_outside = flat
            .place
            .is_some_and(|place| place.file != self.writer.file);
        if !is_outside || instance_of(&flat.name) == self.instance {
            return Ok(());
        }
        let FlatBody::Term(body) = &flat.body else {
            return Ok(());
        };
        let body = body.clone();
        // What stands for a variable of the instance gets a new value of its own.
        let free = self.depends(&body, &HashSet::new())?.free;
        let own = self.depends(&body, &free)?.variables;
        let Some(id) = own.iter().filter(|id| reads.contains(id)).min() else {
            return Ok(());
        };
        let name = &self.writer.spec.symbols[id.at()].name;
        let message = format!("it is not clear which new `{name}` this asks for");
        let help = format!(
            "the instance has a variable that stands for `{name}`, and `ENABLED` and fairness \
             choose a new value for it. Write the definition without this argument in the module of \
             the instance"
        );
        self.writer.problem(term.span, message, &help)
    }

    /// The body of `def` with `args`, as a term of this file.
    fn call(&mut self, term: &Term, def: DefId, args: &[Term]) -> Result<Term> {
        let flat = &self.writer.spec.defs[def.at()];
        let name = flat.name.clone();
        if flat.recursive {
            let message = format!("Qedo cannot import `ENABLED` in `{name}`, which uses itself");
            let help = "it asks for the new value of a parameter; write it in the place where it \
                        is used";
            return self.writer.problem(term.span, message, help);
        }
        let file = self.writer.file;
        // The `LET`s around stay where they are.
        let lets = std::mem::take(&mut self.writer.lets);
        let (body, inner_file, inner) =
            self.writer.inside(def, args, term.span, |writer, body| {
                Ok((body.clone(), writer.file, writer.lets.clone()))
            })?;
        self.writer.file = inner_file;
        let instance = std::mem::replace(&mut self.instance, instance_of(&name));
        let body = self.term(&body)?;
        self.instance = instance;
        self.writer.lets = inner;
        let found = self.writer.part(&body)?;
        self.writer.lets = lets;
        self.writer.file = file;
        if found.file == file {
            return Ok(found.term);
        }
        let place = Some(found.place());
        let def = self.writer.add_def(Flat {
            name,
            params: Vec::new(),
            body: FlatBody::Term(found.term),
            recursive: false,
            level: Level::Constant,
            place,
            source: Source::Copy(self.writer.origin(def)),
        });
        let body = crate::steps::name_of(def, Vec::new(), term.span);
        Ok(crate::steps::let_in(vec![def], body))
    }

    /// An operator that asks about its parameter can be used with anything where it is an argument.
    fn is_no_argument(&self, params: &[LocalId], term: &Term) -> Result<()> {
        if !params.iter().any(|param| self.asks.new.contains(param)) {
            return Ok(());
        }
        let message = "Qedo cannot import this as an argument";
        let help =
            "it has an `ENABLED` that asks for the new value of its parameter. Write what it \
                    does in the place where it is used";
        problem(
            self.writer.spec,
            self.writer.place(term.span),
            message,
            help,
        )
    }
}

impl Change for Asked<'_> {
    type Error = Box<Problem>;

    fn term(&mut self, term: &Term) -> Result<Term> {
        let mut done: Vec<Term> = Vec::new();
        for part in term.row().into_iter().rev() {
            let kind = match &*part.kind {
                TermKind::Op(op, operands) => {
                    TermKind::Op(op, done.split_off(done.len() - operands.len()))
                }
                TermKind::Index(_, args) => {
                    let base = done.pop().expect("a row has the base first");
                    let args = args.iter().map(|arg| self.term(arg));
                    TermKind::Index(base, args.collect::<Result<_>>()?)
                }
                TermKind::Field(_, name) => {
                    let base = done.pop().expect("a row has the base first");
                    TermKind::Field(base, name.clone())
                }
                TermKind::Use { def, .. } => {
                    let TermKind::Use { args, path, .. } = part.kind.map(self)? else {
                        unreachable!("`map` keeps the kind");
                    };
                    if args.is_empty() {
                        self.is_no_argument(self.params(*def), part)?;
                    }
                    if self.is_asked(part, *def, &args)? {
                        done.push(self.call(part, *def, &args)?);
                        continue;
                    }
                    let def = *def;
                    TermKind::Use { path, def, args }
                }
                kind => {
                    if let TermKind::Lambda(params, _) = kind {
                        self.is_no_argument(params, part)?;
                    }
                    kind.map(self)?
                }
            };
            done.push(Term::new(kind, part.span));
        }
        Ok(done.pop().expect("a row has a term"))
    }

    fn bind(&mut self, name: LocalId) -> Result<LocalId> {
        Ok(name)
    }
}
