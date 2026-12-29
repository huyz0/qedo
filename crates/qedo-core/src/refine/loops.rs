//! A `for` in a step of the simpler model.
//!
//! What it does becomes one value: the set of all ways it can end, each as
//! `(stopped, a, b, …)` with the new values of the variables that it changes.
//! Each pass goes on from every way so far:
//!
//! ```text
//! for x in S:          some l in (fold all from {(false, was a)} for x in S:
//!     when a < x           {new for t in all for new in
//!     a += x                   ({(false, t[1] + x)} if t[1] < x else {})}): …
//! ```

use super::{Env, Part, Path, Res, Simple};
use crate::ast::*;
use crate::Span;

impl Simple<'_> {
    /// The paths on from a `for`: one after its last pass, and one if a `stop`
    /// in it can end the step.
    pub(super) fn passes(
        &mut self,
        span: Span,
        names: &[Ident],
        domain: &Expr,
        body: &[Stmt],
        mut path: Path,
    ) -> Res<Vec<Path>> {
        let of = self.item(domain, &path.env);
        let domain = self.expr(domain, &path.env)?;
        let keys = self.may_change(body, &path.env);
        let [all, item, way, last] = ["all", "x", "t", "l"].map(|like| self.new_name(like));

        let mut pass = Path::from(path.env.clone());
        pass.env.names = true;
        for (key, i) in keys.iter().zip(1..) {
            let value = self.part(&way, i);
            pass.env.vars.insert(key.clone(), value);
        }
        self.names_for(names, self.name(&item.name), of, &mut pass.env);
        let ways = self.block(body, vec![pass])?;
        // The next pass could read what may have to turn into an id.
        let new = |way: &Path| !way.env.unclear.is_subset(&path.env.unclear);
        if ways.iter().any(new) {
            let what = "a `for` that gives a variable a copy of an actor";
            return self.unsupported(span, what);
        }
        let stops = ways.iter().any(|way| way.ended);

        let ends = ways.into_iter().map(|way| {
            let end = self.outcome(way.ended, &keys, &way.env);
            way.parts
                .into_iter()
                .rev()
                .fold(end, |rest, part| match part {
                    Part::Holds(e) => self.cond(e, rest, self.mk(ExprKind::EmptyBraces)),
                    Part::Some(name, domain) => self.joined(rest, name, domain),
                })
        });
        let union = |a, b| self.binary(BinaryOp::Union, a, b);
        let ends = ends.reduce(union);
        let mut next = ends.unwrap_or_else(|| self.mk(ExprKind::EmptyBraces));
        if stops {
            let same = self.mk(ExprKind::Set(vec![self.name(&way.name)]));
            next = self.cond(self.part(&way, 0), same, next);
        }
        let fold = self.mk(ExprKind::Fold {
            first: Box::new(self.outcome(false, &keys, &path.env)),
            names: vec![item],
            domain: Box::new(domain),
            filter: None,
            body: Box::new(self.joined(next, way, self.name(&all.name))),
            result: all,
        });
        self.small(&fold, span)?;

        for (key, i) in keys.into_iter().zip(1..) {
            path.env.vars.insert(key, self.part(&last, i));
        }
        let stopped = self.part(&last, 0);
        path.parts.push(Part::Some(last, fold));
        if !stops {
            return Ok(vec![path]);
        }
        let mut end = path.clone();
        end.ended = true;
        end.parts.push(Part::Holds(stopped.clone()));
        path.parts
            .push(Part::Holds(self.unary(UnaryOp::Not, stopped)));
        Ok(vec![end, path])
    }

    /// `{x for name in domain for x in each}`
    fn joined(&self, each: Expr, name: Ident, domain: Expr) -> Expr {
        let all = Box::new(self.each(each, name, domain));
        self.mk(ExprKind::Joined(CollectionKind::Set, all))
    }

    fn part(&self, of: &Ident, i: i64) -> Expr {
        self.index(self.name(&of.name), self.mk(ExprKind::Int(i)))
    }

    /// A set of one way to end: whether it is by `stop`, and the variables.
    fn outcome(&self, stopped: bool, keys: &[String], env: &Env) -> Expr {
        let mut parts = vec![self.mk(ExprKind::Bool(stopped))];
        parts.extend(keys.iter().map(|key| env.vars[key].clone()));
        // A tuple has at least two parts.
        if keys.is_empty() {
            parts.push(self.mk(ExprKind::Bool(true)));
        }
        let end = self.mk(ExprKind::Tuple(parts));
        self.mk(ExprKind::Set(vec![end]))
    }

    /// The variables that statements may change. This goes by their names
    /// alone, so it can be too many.
    fn may_change(&self, body: &[Stmt], env: &Env) -> Vec<String> {
        let mut targets = vec![];
        changed(body, &mut targets);
        let is = |key: &str, target: &Target| match (target, &env.me) {
            (Target::Name(name), _) if key == *name => true,
            (Target::Name(name), Some(me)) => key == format!("{}.{name}", me.actor),
            (Target::Name(_), None) => false,
            (Target::Field(name), _) => key.ends_with(&format!(".{name}")),
        };
        let keys = env.vars.keys();
        let keys = keys.filter(|key| targets.iter().any(|t| is(key, t)));
        keys.cloned().collect()
    }
}

/// What an assignment names on the way from a variable to the part that it
/// changes. A field can be the variable of a copy.
enum Target<'a> {
    Name(&'a str),
    Field(&'a str),
}

fn changed<'a>(body: &'a [Stmt], out: &mut Vec<Target<'a>>) {
    for s in body {
        match &s.kind {
            StmtKind::Assign { target, .. } => {
                let mut e = target;
                loop {
                    e = match &e.kind {
                        ExprKind::Field { base, field } => {
                            out.push(Target::Field(&field.name));
                            base
                        }
                        ExprKind::Index { base, .. } => base,
                        ExprKind::Name(n) => {
                            out.push(Target::Name(&n.name));
                            break;
                        }
                        _ => break,
                    };
                }
            }
            StmtKind::If {
                branches,
                otherwise,
            } => {
                branches.iter().for_each(|(_, body)| changed(body, out));
                changed(otherwise.as_deref().unwrap_or_default(), out);
            }
            StmtKind::Match { cases, .. } => cases.iter().for_each(|c| changed(&c.body, out)),
            StmtKind::For { body, .. } => changed(body, out),
            _ => {}
        }
    }
}
