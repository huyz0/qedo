//! `refines "simple.qed" (progress)`: what must happen in the simpler model
//! happens in the detailed one too.
//!
//! In the simpler model, an action that stays possible happens at some point.
//! So in the detailed model, again and again, the action is not possible or a
//! step is a step of it. Then every run is one of the simpler model.

use super::fair::Named;
use super::{Env, Not, Path, Res, Simple};
use crate::ast::*;

/// Whether a formula is about what happens later.
pub(super) fn temporal(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Unary { op, operand } => {
            let later = matches!(op, UnaryOp::Eventually | UnaryOp::Next);
            later || temporal(operand)
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let later = matches!(op, BinaryOp::Until | BinaryOp::LeadsTo);
            later || temporal(lhs) || temporal(rhs)
        }
        _ => false,
    }
}

#[derive(PartialEq)]
enum Fair {
    No,
    Weakly,
    Strongly,
}

fn fair(modifiers: &[Modifier]) -> Fair {
    let last = modifiers
        .iter()
        .rev()
        .find_map(|m| match m.text().as_str() {
            "unfair" => Some(Fair::No),
            "strongly fair" => Some(Fair::Strongly),
            "weakly fair" | "fair" => Some(Fair::Weakly),
            _ => None,
        });
    last.unwrap_or(Fair::Weakly)
}

impl Simple<'_> {
    /// One rule for each fair action and process.
    pub(super) fn progress(&mut self, model: &Model) -> Res<Vec<(String, Expr)>> {
        // An action that a `fair` line names owes nothing by itself.
        let mut named = Named::new();
        let mut promises = vec![];
        for item in &model.items {
            if let ItemKind::Fair { strongly, steps } = &item.kind {
                let (line, _) = self.lines.line_col(self.source, item.span.start);
                let name = format!("`fair` in line {line}{}", ends(self.file));
                promises.push((name, self.promise(*strongly, steps, &mut named)?));
            }
        }
        let owes = |actor: Option<&str>, item: &ActorItem| match item {
            ActorItem::Action(a) => {
                !named.contains(&(actor.map(str::to_owned), a.name.name.clone()))
            }
            _ => true,
        };
        let mut all = vec![];
        for item in &model.items {
            match &item.kind {
                ItemKind::Action(a) => {
                    let unit = ActorItem::Action(a.clone());
                    if owes(None, &unit) {
                        all.extend(self.happens(None, &unit)?);
                    }
                }
                ItemKind::Actor(a) => {
                    if a.modifiers.iter().any(|m| m.text() == "may crash") {
                        return self.unsupported(a.span, "progress of an actor that can crash");
                    }
                    if a.modifiers.iter().any(|m| m.text() == "may pause") {
                        continue;
                    }
                    let own = a.items.iter();
                    for unit in own.filter(|unit| owes(Some(&a.name.name), unit)) {
                        all.extend(self.happens(Some(&a.name.name), unit)?);
                    }
                }
                _ => {}
            }
        }
        all.extend(promises);
        Ok(all)
    }

    fn happens(&mut self, actor: Option<&str>, unit: &ActorItem) -> Res<Option<(String, Expr)>> {
        let (name, modifiers) = match (unit, actor) {
            (ActorItem::Action(a), Some(actor)) => {
                (format!("{actor}.{}", a.name.name), &a.modifiers)
            }
            (ActorItem::Action(a), None) => (a.name.name.clone(), &a.modifiers),
            (ActorItem::Process { modifiers, .. }, Some(actor)) => (actor.to_owned(), modifiers),
            _ => return Ok(None),
        };
        let fair = fair(modifiers);
        if fair == Fair::No {
            return Ok(None);
        }
        let now = self.state(|_, meaning| meaning);
        let (copy, now) = match actor {
            Some(actor) => self.copy(actor, &now),
            None => (None, now),
        };
        let before = Env {
            me: now.me.clone(),
            ..self.before()
        };
        let possible = self.any_way(actor, unit, now.starts().into(), false)?;
        let before = before.starts();
        let step = self.any_way(actor, unit, before.into(), true)?;
        let formula = self.kept(fair == Fair::Strongly, possible, step);
        let formula = match copy {
            Some((me, set)) => self.over(QuantKind::ForEach, me, set, formula),
            None => formula,
        };
        let name = name.to_string() + &ends(self.file);
        Ok(Some((name, formula)))
    }

    pub(super) fn any_way(
        &mut self,
        actor: Option<&str>,
        unit: &ActorItem,
        path: Path,
        step: bool,
    ) -> Res<Expr> {
        let ways = match (unit, actor) {
            (ActorItem::Action(a), None) => self.action(a, path, step)?,
            (_, actor) => self.unit(actor.unwrap_or_default(), unit, &path, step)?,
        };
        Ok(self.any_of(ways))
    }

    /// A rule about what happens later. `next` and `was` are left out: a step
    /// that changes nothing in the simpler model can come between.
    pub(super) fn formula(&mut self, e: &Expr, env: &Env) -> Res<Expr> {
        let formula = self.later(e, env)?;
        match self.detailed.finds(&formula, Not::Steps) {
            Some(what) => self.unsupported(e.span, &what),
            None => Ok(formula),
        }
    }

    fn later(&mut self, e: &Expr, env: &Env) -> Res<Expr> {
        if !temporal(e) {
            return match &e.kind {
                ExprKind::Unary {
                    op: op @ (UnaryOp::Always | UnaryOp::Never),
                    operand,
                } => {
                    let operand = self.expr(operand, env)?;
                    Ok(self.unary(*op, operand))
                }
                _ => self.expr(e, env),
            };
        }
        match &e.kind {
            ExprKind::Unary { op, operand } if *op != UnaryOp::Next => {
                let operand = self.later(operand, env)?;
                Ok(self.unary(*op, operand))
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let (lhs, rhs) = (self.later(lhs, env)?, self.later(rhs, env)?);
                Ok(self.binary(*op, lhs, rhs))
            }
            _ => self.unsupported(e.span, "this rule"),
        }
    }
}

/// How the names of the rules about progress end.
pub(super) fn ends(file: &StrLit) -> String {
    format!(" happens as in {}", file.value)
}
