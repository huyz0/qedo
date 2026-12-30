//! Writes `ENABLED A` as the conditions of the branches of `A`.

use super::action::{Known, Line};
use super::code::*;
use super::expr::{Env, Writer};
use crate::names::Term;
use crate::steps::{Body, New};
use crate::types::find::Out;

impl<'a> Writer<'a> {
    /// `action` is what stands behind `ENABLED`.
    pub fn enabled(&mut self, action: &Term, env: &Env<'a>) -> Out<Code> {
        let Some(branches) = self.enabled.get(action) else {
            let help = "write what has to be true for the step instead";
            return Err(self.problem(action, env, "this has too many `ENABLED`s", help));
        };
        let branches = branches.map_err(|problem| Box::new(problem.clone()))?;
        // The branches say all that is about the step, so nothing in them is.
        let in_step = std::mem::replace(&mut self.in_step, false);
        let mut all = Vec::new();
        for branch in branches {
            let mut env = env.clone();
            env.place.file = branch.place.file;
            match self.possible(&branch.body, env) {
                Ok(code) => all.push(code),
                Err(problem) => {
                    self.in_step = in_step;
                    return Err(problem);
                }
            }
        }
        self.in_step = in_step;
        Ok(join(Op::Or, all))
    }

    /// Whether the conditions of a branch can hold.
    fn possible(&mut self, body: &'a Body, mut env: Env<'a>) -> Out<Code> {
        let lines = self.items(body, &mut env, &mut Known::new())?;
        let mut all = Vec::new();
        for change in &body.changes {
            if let New::If(one) = change {
                env.place.file = one.test.file;
                let test = self.condition(&one.test.term, &env)?;
                let then = self.possible(&one.then, env.clone())?;
                let other = self.possible(&one.other, env.clone())?;
                if then != other {
                    all.push(choice(test, then, other));
                } else {
                    all.push(then);
                }
            }
        }
        let mut code = join(Op::And, all);
        for line in lines.into_iter().rev() {
            code = match line {
                Line::When(test) => join(Op::And, vec![test, code]),
                Line::Pick(name, set) => find("some", vec![over(&name, set)], code),
                Line::Let(name, value) => with_value(&name, value, code),
                // TLC stops there, as it does in the step itself.
                Line::Assert(test, _) => {
                    join(Op::And, vec![choice(test, truth(true), no_value()), code])
                }
                Line::Fail(_) => no_value(),
                Line::Set { .. } | Line::If(..) => unreachable!("these are no items"),
            };
        }
        Ok(code)
    }
}
