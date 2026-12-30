//! Finds all `ENABLED A` of a model, and makes the branches of each `A` plain.
//!
//! A step is possible if the conditions of one of its branches hold. So `ENABLED (x < 3 /\ x' = x + 1)`
//! is `x < 3`, and with a promise about `<<A>>_x` in it, `x < 3 /\ x + 1 # x`.

use crate::flat::{FlatBody, Spec};
use crate::names::*;
use crate::steps::{self, Body, Item, New, Plain};
use crate::time::{Fair, Formula, FormulaKind, Kind, Time};
use crate::write_out::Part;
use std::collections::HashMap;
use std::rc::Rc;

/// How many of them there may be. One inside of a definition that uses itself may lead to more
/// without end.
const MAX_COUNT: usize = 1000;

/// The branches of each step that something asks about.
#[derive(Default)]
pub struct Enabled {
    /// By the place in memory of the step, which stays alive here.
    found: HashMap<*const TermKind, (Term, Result<Vec<Plain>, Problem>)>,
    /// The branches of the action of each promise in the specification.
    pub promised: Vec<Result<Vec<Plain>, Problem>>,
}

impl Enabled {
    /// Those of `action` in `ENABLED action`. A mistake is one only if something uses it.
    /// `None` is one of too many.
    pub fn get(&self, action: &Term) -> Option<Result<&[Plain], &Problem>> {
        let (_, found) = self.found.get(&Rc::as_ptr(&action.kind))?;
        Some(found.as_ref().map(|all| &all[..]))
    }

    /// Whether `action` has been looked at.
    pub fn has(&self, action: &Term) -> bool {
        self.found.contains_key(&Rc::as_ptr(&action.kind))
    }

    /// Finds the branches of the `A` in `asked`, if that is `ENABLED A` and nobody has looked at it.
    /// For `free`, see [`steps::possible`].
    fn look(&mut self, spec: &mut Spec, asked: &Part, free: &[DefId], waiting: &mut Vec<Part>) {
        let TermKind::Op(op, args) = &*asked.term.kind else {
            return;
        };
        if op.name != "ENABLED" || self.has(&args[0]) || self.found.len() == MAX_COUNT {
            return;
        }
        let (file, term) = (asked.file, args[0].clone());
        let found = steps::possible(spec, &Part { file, term }, free);
        for plain in found.iter().flatten() {
            parts_of(&plain.body, waiting);
        }
        let kept = (args[0].clone(), found);
        self.found.insert(Rc::as_ptr(&args[0].kind), kept);
    }
}

/// All that `starts`, `steps`, `time` and the definitions of `spec` ask. This adds definitions and
/// names to `spec`, as [`steps::plain`] does.
pub fn find(spec: &mut Spec, starts: &[Plain], steps: &[Plain], time: &Time) -> Enabled {
    let mut all = Enabled::default();
    let mut waiting: Vec<Part> = Vec::new();
    for plain in starts.iter().chain(steps) {
        parts_of(&plain.body, &mut waiting);
    }
    let mut fair = Vec::new();
    of_time(time, &mut waiting, &mut fair);
    // These come first, as the others know nothing of `free`.
    for fair in fair {
        all.look(spec, &fair.enabled, &fair.free, &mut waiting);
    }
    for promise in &time.promises {
        let found = steps::plain(spec, &promise.fair.act.action);
        for plain in found.iter().flatten() {
            parts_of(&plain.body, &mut waiting);
        }
        all.promised.push(found);
    }
    let mut defs = 0;
    loop {
        while let Some(def) = spec.defs.get(defs) {
            defs += 1;
            if let (FlatBody::Term(term), Some(place)) = (&def.body, def.place) {
                let (file, term) = (place.file, term.clone());
                waiting.push(Part { file, term });
            }
        }
        let Some(Part { file, term }) = waiting.pop() else {
            return all;
        };
        let mut terms = vec![&term];
        while let Some(term) = terms.pop() {
            terms.extend(term.kind.inside());
            // `Free` comes before the `ENABLED` in it, which is then known.
            let (term, free) = match &*term.kind {
                TermKind::Free { defs, body } => (body.clone(), &defs[..]),
                _ => (term.clone(), &[][..]),
            };
            all.look(spec, &Part { file, term }, free, &mut waiting);
        }
    }
}

/// The sets and conditions around promises and properties are constant, so nothing in them asks.
fn of_time<'a>(time: &'a Time, waiting: &mut Vec<Part>, fair: &mut Vec<&'a Fair>) {
    for promise in &time.promises {
        waiting.push(promise.fair.enabled.clone());
        fair.push(&promise.fair);
    }
    for formula in &time.assumed {
        of_formula(formula, waiting, fair);
    }
    for property in &time.properties {
        match &property.kind {
            Kind::Start(part) | Kind::Always(part) => waiting.push(part.clone()),
            Kind::Steps(act) => waiting.extend([act.action.clone(), act.sub.clone()]),
            Kind::Time(formula) => of_formula(formula, waiting, fair),
        }
    }
}

fn of_formula<'a>(formula: &'a Formula, waiting: &mut Vec<Part>, fair: &mut Vec<&'a Fair>) {
    match &formula.kind {
        FormulaKind::State(part) => waiting.push(part.clone()),
        FormulaKind::Not(one) | FormulaKind::Always(one) | FormulaKind::Eventually(one) => {
            of_formula(one, waiting, fair);
        }
        FormulaKind::And(all) | FormulaKind::Or(all) => {
            all.iter().for_each(|one| of_formula(one, waiting, fair));
        }
        FormulaKind::Implies(all) | FormulaKind::LeadsTo(all) => {
            all.iter().for_each(|one| of_formula(one, waiting, fair));
        }
        FormulaKind::If(all) => all.iter().for_each(|one| of_formula(one, waiting, fair)),
        FormulaKind::Each { body, .. } => of_formula(body, waiting, fair),
        FormulaKind::Often(act) | FormulaKind::AtLast(act) | FormulaKind::Steps(act) => {
            waiting.extend([act.action.clone(), act.sub.clone()]);
        }
        FormulaKind::Fair(one) => {
            waiting.push(one.enabled.clone());
            fair.push(one);
        }
        FormulaKind::Once(_) => {}
    }
}

/// All terms in the branch.
fn parts_of(body: &Body, all: &mut Vec<Part>) {
    for item in &body.items {
        match item {
            Item::Some(bounds) => all.extend(bounds.bounds.iter().map(|bound| Part {
                file: bounds.file,
                term: bound.set.clone(),
            })),
            Item::When(part) => all.push(part.clone()),
            Item::Fail(..) => {}
        }
    }
    for change in &body.changes {
        match change {
            New::Value(_, part) => all.push(part.clone()),
            New::If(one) => {
                all.push(one.test.clone());
                parts_of(&one.then, all);
                parts_of(&one.other, all);
            }
        }
    }
}
