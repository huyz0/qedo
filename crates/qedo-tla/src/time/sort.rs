//! Sorts the parts of the written out formulas, and checks that each may stand where it is.

use super::write_out::Written;
use super::*;
use crate::flat::{Behavior, FlatBody, Level, Levels};
use crate::ops::OPS;
use std::collections::{HashMap, HashSet};

/// Also gives the levels of the definitions from the place `new` on, which are not in `spec` yet.
pub fn sort<'a>(spec: &'a Spec, written: &'a Written, new: usize) -> Result<(Time, Vec<Level>)> {
    let mut sorter = Sorter {
        spec,
        levels: Levels::new(spec),
        time: Time::default(),
    };
    match &spec.behavior {
        Behavior::None => {}
        Behavior::Specification(_) => {
            let formula = written.behavior.as_ref().expect("it was written out");
            sorter.behavior(formula, &mut Vec::new())?;
            if sorter.time.next.is_none() {
                let message = "this specification does not say which steps there are";
                let help = "it needs a part `[][Next]_vars`";
                return problem(spec, formula.place, message, help);
            }
        }
        Behavior::InitNext(init, next) => {
            sorter.time.init.push(whole(spec, init.def));
            sorter.time.next = Some(Next {
                action: whole(spec, next.def),
                sub: None,
            });
        }
    }
    for (rule, formula) in written.properties.iter().enumerate() {
        sorter.property(rule, formula, &mut Vec::new())?;
    }
    let levels = spec.defs[new..].iter().map(|def| match &def.body {
        // Only an argument that is never used right has none.
        FlatBody::Term(body) => sorter.levels.level(body).unwrap_or(Level::Behavior),
        _ => def.level,
    });
    let levels = levels.collect();
    let mut time = sorter.time;
    unique_names(&mut time.properties);
    time.notes.extend(missing_variables(spec, &time));
    Ok((time, levels))
}

struct Sorter<'a> {
    spec: &'a Spec,
    levels: Levels<'a>,
    time: Time,
}

impl<'a> Sorter<'a> {
    // --- the specification ---

    fn behavior(&mut self, formula: &'a Formula, scope: &mut Vec<Scope>) -> Result<()> {
        match &formula.kind {
            FormulaKind::And(parts) => {
                for part in parts {
                    self.behavior(part, scope)?;
                }
            }
            FormulaKind::State(part) => {
                self.state(part)?;
                // `TRUE` asks for nothing, as in `IF p = 0 THEN TRUE ELSE WF_v(A(p))`.
                if !scope.is_empty() && is_true(self.spec, &part.term) {
                    return Ok(());
                }
                if !scope.is_empty() {
                    let (message, help) = match self.is_constant(formula) {
                        true => (
                            "a condition with only constants cannot be here",
                            "write it in front of a promise, as in `i > 1 => WF_v(A(i))`",
                        ),
                        false => (
                            "a condition on the first state cannot be here",
                            "write it in front of the `\\A` or `IF` with the promises",
                        ),
                    };
                    return problem(self.spec, formula.place, message, help);
                }
                self.time.init.push(part.clone());
            }
            FormulaKind::Steps(act) => {
                if !scope.is_empty() {
                    let message = "the steps of the specification cannot depend on a condition";
                    let help = "write one `[][Next]_vars` that nothing is around";
                    return problem(self.spec, formula.place, message, help);
                }
                if self.time.next.is_some() {
                    let message = "this specification says twice which steps there are";
                    let help = "join both parts to one `[][Next]_vars`";
                    return problem(self.spec, formula.place, message, help);
                }
                self.time.next = Some(Next {
                    action: act.action.clone(),
                    sub: Some(act.sub.clone()),
                });
            }
            FormulaKind::Fair(fair) => {
                self.time.promises.push(Promise {
                    scope: scope.clone(),
                    fair: fair.clone(),
                });
            }
            FormulaKind::Each {
                all: true,
                bounds,
                body,
            } => {
                self.constant(bounds)?;
                scope.push(Scope::Each(bounds.clone()));
                self.behavior(body, scope)?;
                scope.pop();
            }
            FormulaKind::Implies(parts) if self.is_constant(&parts[0]) => {
                let [test, then] = &**parts;
                self.under(test, false, then, scope)?;
            }
            FormulaKind::If(parts) if self.is_constant(&parts[0]) => {
                let [test, then, other] = &**parts;
                self.under(test, false, then, scope)?;
                self.under(test, true, other, scope)?;
            }
            _ => {
                self.check(formula)?;
                // TLC does not use such a part when it checks invariants. So if it ruled out some
                // states, TLC would still report them.
                if !can_wait(self.spec, formula, true) {
                    let message = "the specification can only promise here what may still happen";
                    let help = "TLC would not use this for the invariants. Write a condition on \
                                the first state next to `Init`, and one on all states in `Next` or \
                                as a `CONSTRAINT` in the `.cfg` file. Fairness that depends on a \
                                constant can be `C => WF_v(A)`";
                    return problem(self.spec, formula.place, message, help);
                }
                let assumed = scope.iter().rev().fold(formula.clone(), with_scope);
                self.time.assumed.push(assumed);
            }
        }
        Ok(())
    }

    /// `formula` where the constant condition `test` is true, or false if `not`.
    fn under(
        &mut self,
        test: &'a Formula,
        not: bool,
        formula: &'a Formula,
        scope: &mut Vec<Scope>,
    ) -> Result<()> {
        let FormulaKind::State(test) = &test.kind else {
            unreachable!("a constant condition is no formula about time");
        };
        let mut test = test.clone();
        if not {
            let op = OPS.iter().find(|op| op.name == "~").expect("it is there");
            let span = test.term.span;
            test.term = Term::new(TermKind::Op(op, vec![test.term]), span);
        }
        scope.push(Scope::When(test));
        self.behavior(formula, scope)?;
        scope.pop();
        Ok(())
    }

    fn is_constant(&mut self, formula: &'a Formula) -> bool {
        match &formula.kind {
            FormulaKind::State(part) => self.levels.level(&part.term) == Some(Level::Constant),
            _ => false,
        }
    }

    // --- properties ---

    fn property(
        &mut self,
        rule: usize,
        formula: &'a Formula,
        scope: &mut Vec<Bounds>,
    ) -> Result<()> {
        let kind = match &formula.kind {
            FormulaKind::And(parts) => {
                for part in parts {
                    self.property(rule, part, scope)?;
                }
                return Ok(());
            }
            FormulaKind::Each {
                all: true,
                bounds,
                body,
            } => {
                self.constant(bounds)?;
                scope.push(bounds.clone());
                self.property(rule, body, scope)?;
                scope.pop();
                return Ok(());
            }
            FormulaKind::State(part) => {
                self.state(part)?;
                Kind::Start(part.clone())
            }
            FormulaKind::Steps(act) => Kind::Steps(act.clone()),
            FormulaKind::Always(body) if matches!(body.kind, FormulaKind::State(_)) => {
                self.check(body)?;
                match &body.kind {
                    FormulaKind::State(part) => Kind::Always(part.clone()),
                    _ => unreachable!("it is a state"),
                }
            }
            _ => {
                self.check(formula)?;
                Kind::Time(formula.clone())
            }
        };
        let name = formula.name.as_ref();
        self.time.properties.push(Property {
            name: name.unwrap_or(&self.spec.properties[rule].name).clone(),
            rule,
            scope: scope.clone(),
            kind,
            place: formula.place,
        });
        Ok(())
    }

    // --- checks ---

    /// Checks the parts of a formula about time.
    fn check(&mut self, formula: &'a Formula) -> Result<()> {
        match &formula.kind {
            FormulaKind::State(part) => self.state(part),
            FormulaKind::Not(body) | FormulaKind::Always(body) | FormulaKind::Eventually(body) => {
                self.check(body)
            }
            FormulaKind::And(parts) | FormulaKind::Or(parts) => {
                parts.iter().try_for_each(|part| self.check(part))
            }
            FormulaKind::Implies(parts) if says_steps(&parts[0]) => {
                let message = "Qedo cannot check what follows from a whole specification";
                let help = "write only the part after `=>`. It is checked for the behaviours that \
                            the `.cfg` file names";
                problem(self.spec, formula.place, message, help)
            }
            FormulaKind::Implies(parts) | FormulaKind::LeadsTo(parts) => {
                parts.iter().try_for_each(|part| self.check(part))
            }
            FormulaKind::If(parts) => parts.iter().try_for_each(|part| self.check(part)),
            FormulaKind::Each { bounds, body, .. } => {
                self.constant(bounds)?;
                self.check(body)
            }
            // [`Levels`] has made sure that the parts of `[A]_v` and `WF_v(A)` are right.
            FormulaKind::Often(_) | FormulaKind::AtLast(_) | FormulaKind::Fair(_) => Ok(()),
            FormulaKind::Steps(_) => {
                let message = "Qedo cannot check `[][A]_v` inside another formula";
                let help = "it can stand alone, between `/\\`, or as `<>[][A]_v`. TLC cannot \
                            check it here either";
                problem(self.spec, formula.place, message, help)
            }
            FormulaKind::Once(_) => {
                let message = "Qedo cannot check `<><<A>>_v`";
                let help = "`[]<><<A>>_v` says that such steps come again and again. TLC cannot \
                            check it without `[]` either";
                problem(self.spec, formula.place, message, help)
            }
        }
    }

    fn state(&mut self, part: &'a Part) -> Result<()> {
        self.at_most(Level::State, part.file, &part.term)
    }

    fn constant(&mut self, bounds: &'a Bounds) -> Result<()> {
        let mut bounds = bounds.bounds.iter().map(|bound| (bounds.file, &bound.set));
        bounds.try_for_each(|(file, set)| self.at_most(Level::Constant, file, set))
    }

    fn at_most(&mut self, highest: Level, file: FileId, term: &'a Term) -> Result<()> {
        if self
            .levels
            .level(term)
            .is_some_and(|level| level <= highest)
        {
            return Ok(());
        }
        let (message, help) = match highest {
            Level::Constant => (
                "Qedo cannot go through a set that may change",
                "around a formula about time, a set can have only constants in it, as for TLC",
            ),
            _ => (
                "this is about a step, but only something about one state can be here",
                "steps can be in `[][A]_v`, `[]<><<A>>_v`, `<>[][A]_v`, `WF_v(A)` and `SF_v(A)`",
            ),
        };
        let span = term.span;
        problem(self.spec, Place { file, span }, message, help)
    }
}

/// Whether `formula`, or its opposite if not `holds`, can still become true after any number of
/// steps, wherever it begins.
fn can_wait(spec: &Spec, formula: &Formula, holds: bool) -> bool {
    let any = |parts: &[Formula]| parts.iter().any(|part| can_wait(spec, part, holds));
    let all = |parts: &[Formula]| parts.iter().all(|part| can_wait(spec, part, holds));
    match &formula.kind {
        FormulaKind::State(part) => holds && is_true(spec, &part.term),
        FormulaKind::Often(_) | FormulaKind::AtLast(_) | FormulaKind::Fair(_) => true,
        FormulaKind::LeadsTo(_) => true,
        FormulaKind::Not(body) => can_wait(spec, body, !holds),
        FormulaKind::And(parts) if holds => all(parts),
        FormulaKind::And(parts) => any(parts),
        FormulaKind::Or(parts) if holds => any(parts),
        FormulaKind::Or(parts) => all(parts),
        FormulaKind::Implies(parts) => {
            let (test, then) = (
                can_wait(spec, &parts[0], !holds),
                can_wait(spec, &parts[1], holds),
            );
            match holds {
                true => test || then,
                false => test && then,
            }
        }
        FormulaKind::If(parts) => all(&parts[1..]),
        FormulaKind::Each { body, .. } => can_wait(spec, body, holds),
        FormulaKind::Always(body) => !holds || can_wait(spec, body, true),
        FormulaKind::Eventually(body) => holds || can_wait(spec, body, false),
        FormulaKind::Steps(_) | FormulaKind::Once(_) => false,
    }
}

/// Whether `formula` has a part `[][A]_v`, as a specification does.
fn says_steps(formula: &Formula) -> bool {
    match &formula.kind {
        FormulaKind::And(parts) => parts.iter().any(says_steps),
        kind => matches!(kind, FormulaKind::Steps(_)),
    }
}

fn with_scope(body: Formula, scope: &Scope) -> Formula {
    let place = body.place;
    let kind = match scope {
        Scope::Each(bounds) => FormulaKind::Each {
            all: true,
            bounds: bounds.clone(),
            body: Box::new(body),
        },
        Scope::When(test) => {
            let test = Formula {
                kind: FormulaKind::State(test.clone()),
                place: test.place(),
                name: None,
            };
            FormulaKind::Implies(Box::new([test, body]))
        }
    };
    let name = None;
    Formula { kind, place, name }
}

/// Whether `term` is `TRUE`, maybe behind names or as `TRUE /\ TRUE`.
fn is_true(spec: &Spec, term: &Term) -> bool {
    let mut waiting = vec![term];
    // A definition may use itself.
    for _ in 0..1000 {
        let Some(term) = waiting.pop() else {
            return true;
        };
        match &*term.kind {
            TermKind::Word("TRUE") => {}
            TermKind::List { and: true, items } => waiting.extend(items),
            TermKind::Op(op, operands) if op.name == "/\\" => waiting.extend(operands),
            TermKind::Use { def, .. } => match &spec.defs[def.at()].body {
                FlatBody::Term(body) => waiting.push(body),
                _ => return false,
            },
            TermKind::Let { body, .. } => waiting.push(body),
            _ => return false,
        }
    }
    false
}

/// The definition that the `.cfg` file names.
fn whole(spec: &Spec, def: DefId) -> Part {
    let place = write_out::place_of(spec, def);
    let kind = TermKind::Use {
        path: Vec::new(),
        def,
        args: Vec::new(),
    };
    Part {
        file: place.file,
        term: Term::new(kind, place.span),
    }
}

/// Puts a number behind a name that is there already.
fn unique_names(properties: &mut [Property]) {
    let mut names: HashSet<_> = properties.iter().map(|p| p.name.clone()).collect();
    // The number to try next for each name.
    let mut numbers = HashMap::new();
    for property in properties {
        let Some(number) = numbers.get_mut(&property.name) else {
            numbers.insert(property.name.clone(), 2);
            continue;
        };
        let first = property.name.clone();
        while !names.insert(property.name.clone()) {
            property.name = format!("{first} {number}");
            *number += 1;
        }
    }
}

/// A note if a variable is not in the `v` of `[][Next]_v`.
fn missing_variables(spec: &Spec, time: &Time) -> Option<Problem> {
    let sub = time.next.as_ref()?.sub.as_ref()?;
    let mut waiting = vec![&sub.term];
    let mut variables = HashSet::new();
    let mut defs = HashSet::new();
    while let Some(term) = waiting.pop() {
        match &*term.kind {
            TermKind::Symbol(id, _) => drop(variables.insert(*id)),
            TermKind::Use { def, args, .. } => {
                waiting.extend(args);
                if let (true, FlatBody::Term(body)) = (defs.insert(*def), &spec.defs[def.at()].body)
                {
                    waiting.push(body);
                }
            }
            kind => waiting.extend(kind.inside()),
        }
    }
    let missing = spec.variables.iter().filter(|id| !variables.contains(id));
    let missing: Vec<_> = missing
        .map(|id| format!("`{}`", spec.symbols[id.at()].name))
        .collect();
    if missing.is_empty() {
        return None;
    }
    let message = format!("the steps do not name {}", missing.join(", "));
    let help =
        "so TLA+ lets it change at any time. Like TLC, Qedo changes it only as the step says";
    let mut note = problem_at(spec, sub.place(), message, help);
    note.diagnostic.severity = Severity::Warning;
    Some(note)
}
