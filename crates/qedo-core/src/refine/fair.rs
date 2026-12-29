//! The `fair` lines of the simpler model, for `(progress)`.
//!
//! `fair: Take or Give` promises: if a step of one of them that changes
//! something stays possible, some such step happens. So in the detailed model,
//! again and again, no such step is possible or one was taken:
//!
//! ```text
//! always eventually (not possible or taken)
//! ```
//!
//! Steps count only if they change a variable of the simpler model, as in
//! `WF_vars` of TLA+.

use super::possible::Asks;
use super::{Env, Part, Path, Res, Simple};
use crate::ast::*;
use std::collections::BTreeSet;

/// The actions that `fair` lines name, with their actors.
pub(super) type Named = BTreeSet<(Option<String>, String)>;

/// What is around an action in a `fair` line.
#[derive(Clone)]
struct Around {
    /// Has the names of the line, which the steps do not see.
    env: Env,
    /// Chooses the values of the names of `some`, and the copy.
    path: Path,
    when: Vec<Expr>,
}

impl Simple<'_> {
    /// The rule for a `fair` line. Notes in `named` which actions it names.
    pub(super) fn promise(
        &mut self,
        strongly: bool,
        steps: &FairSteps,
        named: &mut Named,
    ) -> Res<Expr> {
        let now = self.state(|_, meaning| meaning);
        let before = self.before();
        self.for_each(strongly, steps, now, before, named)
    }

    /// One promise for each value of the names of `for each`.
    fn for_each(
        &mut self,
        strongly: bool,
        steps: &FairSteps,
        mut now: Env,
        mut before: Env,
        named: &mut Named,
    ) -> Res<Expr> {
        let FairSteps::Bind {
            each: true,
            names,
            domain,
            filter,
            steps,
        } = steps
        else {
            let possible = self.promised(steps, &now, now.clone().starts(), false, named)?;
            let taken = self.promised(steps, &before, before.clone().starts(), true, named)?;
            return Ok(self.kept(strongly, possible, taken));
        };
        // Each of the names has every value, and the last one those that fit.
        let mut around = vec![];
        let of = self.item(domain, &now);
        let set = self.expr(domain, &now)?;
        for (i, name) in names.iter().enumerate() {
            let mut all = set.clone();
            if let (Some(filter), true) = (filter, i + 1 == names.len()) {
                let one = self.new_name(&name.name);
                let mut env = now.clone();
                env.local(&name.name, self.name(&one.name), of.clone());
                let filter = self.expr(filter, &env)?;
                all = self.mk(ExprKind::Comprehension {
                    kind: CollectionKind::Set,
                    element: Box::new(self.name(&one.name)),
                    value: None,
                    names: vec![one],
                    domain: Box::new(all),
                    filter: Some(Box::new(filter)),
                });
            }
            let new = self.new_name(&name.name);
            for env in [&mut now, &mut before] {
                env.local(&name.name, self.name(&new.name), of.clone());
            }
            around.push((new, all));
        }
        let rule = self.for_each(strongly, steps, now, before, named)?;
        let around = around.into_iter().rev();
        Ok(around.fold(rule, |rule, (name, all)| {
            self.over(QuantKind::ForEach, name, all, rule)
        }))
    }

    /// What a run owes for a step that may be `possible` and that was `taken`.
    pub(super) fn kept(&self, strongly: bool, possible: Expr, taken: Expr) -> Expr {
        let not = self.unary(UnaryOp::Not, possible);
        if strongly {
            let stops = self.unary(UnaryOp::Always, not);
            let stops = self.unary(UnaryOp::Eventually, stops);
            let again = self.unary(UnaryOp::Eventually, taken);
            let again = self.unary(UnaryOp::Always, again);
            return self.binary(BinaryOp::Or, stops, again);
        }
        let either = self.binary(BinaryOp::Or, not, taken);
        let again = self.unary(UnaryOp::Eventually, either);
        self.unary(UnaryOp::Always, again)
    }

    /// Whether one of these steps that changes something is possible in the
    /// state of `env`, or with `taken`, whether one led from there to here.
    fn promised(
        &mut self,
        steps: &FairSteps,
        env: &Env,
        starts: Env,
        taken: bool,
        named: &mut Named,
    ) -> Res<Expr> {
        let path = Path::from(Env {
            locals: vec![],
            ..starts
        });
        let mut all = vec![];
        let around = Around {
            env: env.clone(),
            path,
            when: vec![],
        };
        self.alternatives(steps, around, taken, named, &mut all)?;
        Ok(self.any_of(all))
    }

    fn alternatives(
        &mut self,
        steps: &FairSteps,
        mut around: Around,
        taken: bool,
        named: &mut Named,
        all: &mut Vec<Expr>,
    ) -> Res<()> {
        let Around { env, path, when } = &mut around;
        match steps {
            FairSteps::Bind {
                each: true, domain, ..
            } => self.unsupported(
                domain.span,
                "`for each` after another part of a `fair` line",
            ),
            FairSteps::Bind {
                each: false,
                names,
                domain,
                filter,
                steps,
            } => {
                let of = self.item(domain, env);
                let set = self.expr(domain, env)?;
                for name in names {
                    let new = self.new_name(&name.name);
                    env.local(&name.name, self.name(&new.name), of.clone());
                    path.parts.push(Part::Some(new, set.clone()));
                }
                if let Some(filter) = filter {
                    path.parts.push(Part::Holds(self.expr(filter, env)?));
                }
                self.alternatives(steps, around, taken, named, all)
            }
            FairSteps::Or(parts) => {
                for part in parts {
                    self.alternatives(part, around.clone(), taken, named, all)?;
                }
                Ok(())
            }
            FairSteps::When(steps, condition) => {
                when.push(self.expr(condition, env)?);
                self.alternatives(steps, around, taken, named, all)
            }
            FairSteps::Action(e) => {
                let (step, args) = match &e.kind {
                    ExprKind::Call { callee, args } => (&**callee, Some(&args[..])),
                    _ => (e, None),
                };
                let (actor, name) = match &step.kind {
                    ExprKind::Name(n) => (None, n),
                    ExprKind::Field { base, field } => (Some(self.whose(base, env, path)?), field),
                    _ => return self.unsupported(e.span, "this step in a `fair` line"),
                };
                named.insert((actor.clone(), name.name.clone()));
                let before = Env {
                    vars: env.vars.clone(),
                    ..Env::default()
                };
                let end = |s: &Simple<'_>, new: &Env| {
                    let here = s.becomes(new);
                    if taken {
                        let same = s.becomes(&before);
                        let changes = s.unary(UnaryOp::Not, same);
                        return s.binary(BinaryOp::And, here, changes);
                    }
                    s.unary(UnaryOp::Not, here)
                };
                let asks = Asks { end: &end, when };
                let ways =
                    self.ways(actor.as_deref(), name, args, env, path.clone(), Some(asks))?;
                all.extend(ways);
                Ok(())
            }
        }
    }
}
