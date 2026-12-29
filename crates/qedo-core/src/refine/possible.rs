//! `enabled` in the simpler model: whether one of its steps is possible. That
//! is the condition of the step without what it changes.

use super::{Env, Ids, Kind, Me, Of, Part, Path, Res, Simple, NAME};
use crate::ast::*;
use crate::Span;
use std::cell::RefCell;
use std::collections::BTreeSet;

/// What else a `fair` line asks of a path.
pub(super) struct Asks<'e> {
    /// What has to be true at the end, given what the path leaves behind.
    pub end: &'e dyn Fn(&Simple<'_>, &Env) -> Expr,
    /// The conditions after `when`, about the state before the step.
    pub when: &'e [Expr],
}

impl Simple<'_> {
    /// `enabled event`
    pub(super) fn possible(&mut self, event: &Expr, env: &Env) -> Res<Expr> {
        let (step, args) = match &event.kind {
            ExprKind::Call { callee, args } => (&**callee, Some(&args[..])),
            _ => (event, None),
        };
        // In a step, this is about the state where it starts.
        let vars = env.first.as_deref().unwrap_or(&env.vars).clone();
        let here = Env {
            vars: vars.clone(),
            unclear: Default::default(),
            ..env.clone()
        };
        let there = Env {
            vars,
            ..Env::default()
        };
        let mut path = Path::from(there.starts());
        let (actor, name) = match &step.kind {
            ExprKind::Name(n) => (None, n),
            ExprKind::Field { base, field } => (Some(self.whose(base, &here, &mut path)?), field),
            _ => return self.unsupported(event.span, "`enabled` with this"),
        };
        if actor.as_ref().is_some_and(|a| self.actors[a].crashes) {
            let what = "`enabled` for an actor that can crash";
            return self.unsupported(event.span, what);
        }
        let shown = match &actor {
            Some(actor) => format!("enabled {actor}.{}", name.name),
            None => format!("enabled {}", name.name),
        };
        if self.busy.contains(&shown) {
            return self.unsupported(event.span, "a step that asks if it is possible itself");
        }
        self.busy.push(shown);
        let ways = self.deeper(NAME, event.span, |s| {
            s.ways(actor.as_deref(), name, args, &here, path, None)
        });
        self.busy.pop();
        let any = self.any_of(ways?);
        self.small(&any, event.span)?;
        Ok(any)
    }

    /// The actor that a step is of. Its copy becomes the one of the path.
    pub(super) fn whose(&mut self, copy: &Expr, env: &Env, path: &mut Path) -> Res<String> {
        // `enabled Client.Take`: any copy.
        if let Some((actor, _)) = self.all_copies(copy, env) {
            let actor = actor.name.clone();
            let (any, env) = self.copy(&actor, &path.env);
            path.env = env;
            path.parts
                .extend(any.map(|(name, set)| Part::Some(name, set)));
            return Ok(actor);
        }
        let ty = self.ty_of(copy, env).and_then(|ty| self.present(&ty));
        let actor = match ty.map(|ty| ty.kind) {
            Some(TypeKind::Named(n)) if self.actors.contains_key(&n.name) => n.name,
            _ => return self.unsupported(copy.span, "a step here: its actor is not clear"),
        };
        let copy = self.expr(copy, env)?;
        // It can be `none`, and that has no steps.
        let copies = self.actors[&actor].clone();
        let known = match copies.set {
            Some(set) => self.one_of(copy.clone(), set, None),
            None => self.eq(self.maybe(copy.clone()), copies.one),
        };
        path.parts.push(Part::Holds(known));
        path.env.me = Some(Me {
            actor: actor.clone(),
            copy,
        });
        Ok(actor)
    }

    /// The conditions of all steps of this name, with these values. `enabled`
    /// works the values out in every state. A `fair` line does so only where the
    /// action is possible, after its conditions, so there those that can be an
    /// error come last.
    pub(super) fn ways(
        &mut self,
        actor: Option<&str>,
        name: &Ident,
        args: Option<&[Arg]>,
        env: &Env,
        path: Path,
        line: Option<Asks<'_>>,
    ) -> Res<Vec<Expr>> {
        let units = self.units.clone();
        let mut ways = vec![];
        let mut known = false;
        for unit in units.get(&actor.map(str::to_owned)).into_iter().flatten() {
            match unit {
                ActorItem::Action(a) if a.name.name == name.name => {
                    if args.is_some_and(|args| args.len() != a.params.len()) {
                        let what = format!("the wrong number of values for `{}`", name.name);
                        return self.stop(name.span, &what);
                    }
                    if let Some(name) = args
                        .iter()
                        .flat_map(|args| *args)
                        .find_map(|a| a.name.as_ref())
                    {
                        return self.stop(name.span, "the values for a step have no names here");
                    }
                    known = true;
                    let mut path = path.clone();
                    let mut given = vec![];
                    for (i, p) in a.params.iter().enumerate() {
                        let domain = self.values(&p.ty)?;
                        self.choose(&mut path, &p.name.name, domain, p.ty.clone().into());
                        if let Some(arg) = args.map(|args| &args[i].value).filter(|e| !any(e)) {
                            let own = path.env.locals.last().expect("the parameter");
                            let own = own.value.clone();
                            let same = match line {
                                Some(_) => self.equal_value(own, arg, p, env)?,
                                None => self.given_value(own, arg, p, env)?,
                            };
                            if line.is_some() && !self.always_known(arg, env) {
                                given.push(same);
                            } else {
                                // Few values are left for what comes next.
                                path.parts.push(Part::Holds(same));
                            }
                        }
                    }
                    let paths = self.block(&a.body, vec![path])?;
                    ways.extend(paths.into_iter().map(|p| {
                        let mut last = vec![];
                        if let Some(line) = &line {
                            last.push((line.end)(self, &p.env));
                            last.extend(line.when.iter().chain(&given).cloned());
                        }
                        let last = self.all_of(last);
                        self.holds(p.parts, last)
                    }));
                }
                ActorItem::Process { .. } if line.is_none() => {
                    let actor = actor.expect("a process is of an actor");
                    let labels = &self.actors[actor]
                        .process
                        .as_ref()
                        .expect("this one")
                        .labels;
                    // With values, only an action counts.
                    let values = args.is_some_and(|args| !args.is_empty());
                    if labels.contains(&name.name) && !values {
                        known = true;
                        ways.extend(self.process(actor, &path, false, Some(&name.name))?);
                    }
                }
                _ => {}
            }
        }
        match known {
            true => Ok(ways),
            false => self.undeclared(name),
        }
    }

    /// The parameter, which is `own`, has the value of `arg`, as a variable
    /// would take it.
    fn given_value(&mut self, own: Expr, arg: &Expr, p: &Param, env: &Env) -> Res<Expr> {
        let kind = self.kind(arg, env);
        let kinds = [self.kind_of(&Of::from(p.ty.clone())), kind.clone()];
        let Some(ids) = self.copies_inside(&kinds, arg.span)? else {
            return self.equal_value(own, arg, p, env);
        };
        let value = self.expr(arg, env)?;
        let (own, value) = self.comparable(own, value);
        if !matches!(ids, Ids::Field) {
            return Ok(self.looked(self.eq(own, value)));
        }
        // Also inside a collection, a copy is its id, as in a variable. The
        // export needs the ids themselves where they are clear.
        let ids = match &kind {
            Some(kind) if !self.own.mixed(kind) => self.stored(&p.ty, Some(kind), &value),
            _ => None,
        };
        Ok(self.settled(own, ids.unwrap_or(value)))
    }

    /// Whether this value of a `fair` line is never an error.
    fn always_known(&self, e: &Expr, env: &Env) -> bool {
        let known = |e: &Expr| self.always_known(e, env);
        match &e.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::None => true,
            ExprKind::Name(n) => {
                env.locals.iter().any(|l| l.name == n.name) || self.def(&n.name, env).is_none()
            }
            ExprKind::Set(all) | ExprKind::List(all) | ExprKind::Tuple(all) => {
                all.iter().all(known)
            }
            ExprKind::MapLit(all) => all.iter().all(|(k, v)| known(k) && known(v)),
            ExprKind::Record { fields, .. } => fields.iter().all(|(_, e)| known(e)),
            // The id of a copy.
            ExprKind::Field { base, .. } => {
                let ty = self.ty_of(base, env).map(|ty| ty.kind);
                let copy = |n: &Ident| self.actors.contains_key(&n.name);
                known(base) && matches!(ty, Some(TypeKind::Named(n)) if copy(&n))
            }
            _ => false,
        }
    }

    /// The same as `==`, which finds no copy equal to its id inside a
    /// collection. So do the `fair` lines of a model.
    fn equal_value(&mut self, own: Expr, arg: &Expr, p: &Param, env: &Env) -> Res<Expr> {
        let value = self.expr(arg, env)?;
        let (own, value) = self.comparable(own, value);
        let kinds = [self.kind_of(&Of::from(p.ty.clone())), self.kind(arg, env)];
        let odd = self.odd_kinds(false, kinds, arg.span)?;
        let same = self.eq(own, value);
        Ok(if odd { same } else { self.looked(same) })
    }

    /// Refuses values of these kinds that may be equal in only one of the two
    /// models, also inside collections.
    fn no_confusion(&self, a: Option<&Kind>, b: Option<&Kind>, span: Span) -> Res<()> {
        let (Some(a), Some(b)) = (a, b) else {
            return self
                .odd_kinds(false, [a.cloned(), b.cloned()], span)
                .map(|_| ());
        };
        for a in &a.clone().parts() {
            for b in &b.clone().parts() {
                let inside: Vec<(&Kind, &Kind)> = match (a, b) {
                    (Kind::Set(a), Kind::Set(b)) | (Kind::List(a), Kind::List(b)) => vec![(a, b)],
                    (Kind::Map(a), Kind::Map(b)) => vec![(&a.0, &b.0), (&a.1, &b.1)],
                    (Kind::Tuple(a), Kind::Tuple(b)) => a.iter().zip(b).collect(),
                    _ => {
                        self.odd_kinds(false, [Some(a.clone()), Some(b.clone())], span)?;
                        continue;
                    }
                };
                for (a, b) in inside {
                    self.no_confusion(Some(a), Some(b), span)?;
                }
            }
        }
        Ok(())
    }

    /// Where the ids of the copies are, if a collection of this type can get
    /// copies for ids, or the other way round.
    fn copies_inside(&self, kinds: &[Option<Kind>; 2], span: Span) -> Res<Option<Ids>> {
        let [to, from] = kinds;
        let plain = |to: &Kind| {
            let same = |from: &Kind| !self.own.mixed(from) && from.fits(to);
            !to.holds_others() || from.as_ref().is_some_and(same)
        };
        if self.own.members.is_empty() || to.as_ref().is_some_and(plain) {
            return Ok(None);
        }
        self.no_confusion(to.as_ref(), from.as_ref(), span)?;
        // The actors that this is about, or all.
        let about = RefCell::new(BTreeSet::new());
        for kind in kinds {
            let known = kind.clone().filter(|kind| !self.own.mixed(kind));
            match known {
                Some(kind) => {
                    kind.copies(&|actor| {
                        about.borrow_mut().insert(actor.to_owned());
                        Some(Kind::Any)
                    });
                }
                None => about.borrow_mut().extend(self.actors.keys().cloned()),
            }
        }
        let about = about.into_inner();
        let ids = about.iter().map(|actor| &self.actors[actor].ids);
        let (own, other): (Vec<_>, Vec<_>) = ids.partition(|ids| matches!(ids, Ids::Own));
        let field = other.iter().all(|ids| matches!(ids, Ids::Field));
        match (own.is_empty(), other.is_empty()) {
            (_, true) => Ok(Some(Ids::Own)),
            (true, false) if field && !self.strict => Ok(Some(Ids::Field)),
            _ => {
                let what = "copies of an actor inside a value for a step, with this detailed model";
                self.unsupported(span, what)
            }
        }
    }
}

/// `_` in `enabled Take(_, 1)`: any value.
fn any(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Name(n) if n.name == "_")
}
