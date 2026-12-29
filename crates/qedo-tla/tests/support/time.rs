//! Puts the parts that [`qedo_tla::time::read`] finds together again to a flat model, which
//! `support/flat.rs` can print. TLC must find the same with it as with the model before.

use qedo_tla::flat::*;
use qedo_tla::names::*;
use qedo_tla::ops::OPS;
use qedo_tla::time::*;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// The model with a property for each one in `time`.
pub fn rebuild(mut spec: Spec, time: &Time) -> Spec {
    if let Behavior::Specification(rule) = &spec.behavior {
        let mut items: Vec<_> = time.init.iter().map(|part| part.term.clone()).collect();
        let next = time.next.as_ref().expect("a specification has steps");
        let sub = next.sub.as_ref().expect("and a subscript");
        items.push(op("[]", vec![action(false, &next.action, sub)]));
        for promise in &time.promises {
            let around = |body: Term, scope: &Scope| match scope {
                Scope::Each(bounds) => each(true, bounds, body),
                Scope::When(test) => op("=>", vec![test.term.clone(), body]),
            };
            items.push(promise.scope.iter().rev().fold(fair(&promise.fair), around));
        }
        items.extend(time.assumed.iter().map(term));
        let rule = rule.clone();
        spec.behavior = Behavior::Specification(add(&mut spec, &rule, list(true, items)));
    }
    if let (Behavior::InitNext(init, next), Some(steps)) = (&spec.behavior, &time.next) {
        let (init, next) = (init.clone(), next.clone());
        let start = time.init.iter().map(|part| part.term.clone()).collect();
        let init = add(&mut spec, &init, list(true, start));
        let next = add(&mut spec, &next, steps.action.term.clone());
        spec.behavior = Behavior::InitNext(init, next);
    }
    let rules = std::mem::take(&mut spec.properties);
    for (at, property) in time.properties.iter().enumerate() {
        let body = match &property.kind {
            Kind::Start(part) => part.term.clone(),
            Kind::Always(part) => op("[]", vec![part.term.clone()]),
            Kind::Steps(act) => op("[]", vec![step(false, act)]),
            Kind::Time(formula) => term(formula),
        };
        let around = |body, bounds: &Bounds| each(true, bounds, body);
        let body = property.scope.iter().rev().fold(body, around);
        let mut rule = add(&mut spec, &rules[property.rule], body);
        // The printed names come from here.
        rule.span.start = at as u32;
        spec.properties.push(rule);
    }
    check_names(&spec);
    spec
}

/// Fails if a term uses a bound name or a definition of a `LET` where it is not known.
fn check_names(spec: &Spec) {
    let mut names = Names {
        spec,
        locals: HashSet::new(),
        lets: HashMap::new(),
    };
    let behavior = match &spec.behavior {
        Behavior::Specification(rule) => vec![rule],
        Behavior::InitNext(init, next) => vec![init, next],
        Behavior::None => Vec::new(),
    };
    let mut waiting: Vec<_> = spec.properties.iter().chain(behavior).collect();
    while let Some(rule) = waiting.pop() {
        names.def(rule.def);
    }
}

struct Names<'a> {
    spec: &'a Spec,
    locals: HashSet<LocalId>,
    /// The definitions that were read, and for one in a `LET` whether that is around.
    lets: HashMap<DefId, bool>,
}

impl Names<'_> {
    fn def(&mut self, def: DefId) {
        let flat = &self.spec.defs[def.at()];
        let FlatBody::Term(body) = &flat.body else {
            return;
        };
        let new = |name: &&LocalId| !self.locals.contains(name);
        let new: Vec<_> = flat.params.iter().filter(new).copied().collect();
        self.locals.extend(&new);
        self.term(body).unwrap();
        self.locals.retain(|name| !new.contains(name));
    }
}

impl Change for Names<'_> {
    type Error = std::convert::Infallible;

    fn term(&mut self, term: &Term) -> Result<Term, Self::Error> {
        for part in term.row().into_iter().rev() {
            match &*part.kind {
                TermKind::Op(..) | TermKind::Field(..) => {}
                TermKind::Index(_, args) => args.iter().for_each(|arg| drop(self.term(arg))),
                TermKind::Let { defs, body, .. } => {
                    self.lets.extend(defs.iter().map(|def| (*def, true)));
                    defs.iter().for_each(|def| self.def(*def));
                    self.term(body)?;
                    self.lets.extend(defs.iter().map(|def| (*def, false)));
                }
                kind => {
                    if let TermKind::Local(name, _) = kind {
                        let text = &self.spec.locals[name.at()].name;
                        assert!(self.locals.contains(name), "`{text}` is not bound");
                    }
                    if let TermKind::Use { def, .. } = kind {
                        let known = self.lets.get(def).copied();
                        let name = &self.spec.defs[def.at()].name;
                        assert!(known != Some(false), "the `LET` with `{name}` is not there");
                        if known.is_none() {
                            // It is no `LET`, so read it once.
                            self.lets.insert(*def, true);
                            let locals = std::mem::take(&mut self.locals);
                            self.def(*def);
                            self.locals = locals;
                        }
                    }
                    kind.map(self)?;
                }
            }
        }
        Ok(term.clone())
    }

    fn bind(&mut self, name: LocalId) -> Result<LocalId, Self::Error> {
        self.locals.insert(name);
        Ok(name)
    }
}

fn add(spec: &mut Spec, rule: &Rule, body: Term) -> Rule {
    let place = spec.defs[rule.def.at()].place;
    let def = DefId(spec.defs.len() as u32);
    spec.defs.push(Flat {
        name: rule.name.clone(),
        params: Vec::new(),
        body: FlatBody::Term(body),
        recursive: false,
        level: Level::Behavior,
        place,
        source: Source::Model,
    });
    Rule {
        def,
        ..rule.clone()
    }
}

fn new(kind: TermKind) -> Term {
    Term::new(kind, qedo_core::span::Span::at(0))
}

fn op(name: &str, operands: Vec<Term>) -> Term {
    let op = OPS.iter().find(|op| op.name == name).unwrap();
    new(TermKind::Op(op, operands))
}

fn list(and: bool, items: Vec<Term>) -> Term {
    new(TermKind::List { and, items })
}

fn each(all: bool, bounds: &Bounds, body: Term) -> Term {
    let copy = |bound: &Bound| Bound {
        names: bound.names.clone(),
        set: bound.set.clone(),
    };
    let bounds = bounds.bounds.iter().map(copy).collect();
    new(TermKind::Quantified { all, bounds, body })
}

fn action(changes: bool, action: &Part, sub: &Part) -> Term {
    new(TermKind::Action {
        changes,
        action: action.term.clone(),
        sub: sub.term.clone(),
    })
}

fn step(changes: bool, act: &Act) -> Term {
    action(changes, &act.action, &act.sub)
}

fn fair(fair: &Fair) -> Term {
    let body = new(TermKind::Fair {
        strong: fair.strong,
        sub: fair.act.sub.term.clone(),
        action: fair.act.action.term.clone(),
    });
    match &fair.free[..] {
        [] => body,
        free => {
            let defs = Rc::from(free);
            new(TermKind::Free { defs, body })
        }
    }
}

fn term(formula: &Formula) -> Term {
    let all = |parts: &[Formula]| parts.iter().map(term).collect::<Vec<_>>();
    match &formula.kind {
        FormulaKind::State(part) => part.term.clone(),
        FormulaKind::Not(body) => op("~", vec![term(body)]),
        FormulaKind::And(parts) => list(true, all(parts)),
        FormulaKind::Or(parts) => list(false, all(parts)),
        FormulaKind::Implies(parts) => op("=>", all(&parts[..])),
        FormulaKind::LeadsTo(parts) => op("~>", all(&parts[..])),
        FormulaKind::If(parts) => {
            let [test, then, other] = &**parts;
            new(TermKind::If([term(test), term(then), term(other)]))
        }
        FormulaKind::Each {
            all: kind,
            bounds,
            body,
        } => each(*kind, bounds, term(body)),
        FormulaKind::Always(body) => op("[]", vec![term(body)]),
        FormulaKind::Eventually(body) => op("<>", vec![term(body)]),
        FormulaKind::Often(act) => op("[]", vec![op("<>", vec![step(true, act)])]),
        FormulaKind::AtLast(act) => op("<>", vec![op("[]", vec![step(false, act)])]),
        FormulaKind::Fair(one) => fair(one),
        FormulaKind::Steps(_) | FormulaKind::Once(_) => panic!("this is never in the result"),
    }
}
