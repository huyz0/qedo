//! `enabled`: whether a step can happen in a state.
//!
//! TLA+ has `ENABLED`, but it answers another question: it knows nothing of
//! the types, and it takes a step for impossible where a monitor or the bound
//! for `int` stops a search. So each step that a rule asks about is written a
//! second time, as a condition on one state (see [`Asks`]). A rule about a
//! message hands over a test, which each message of the step may pass.

use super::expr::{element_text, sure, Cx, AND, COMPARE, OPEN, OPERATOR, TIGHT, X};
use super::step::{print, Asks};
use super::types;
use super::{Changes, Reads, Src, View, Why, Writer, R};
use crate::ir::*;
use crate::ty::Ty;
use qedo_core::ast::AssignOp;
use qedo_core::Span;
use std::collections::HashSet;
use std::rc::Rc;

/// Which steps a pattern is about, or what of them.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Kind {
    Step,
    Send,
    Receive,
}

/// A part of a unit: an action, a handler, or the step at a place of a process.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Part {
    unit: usize,
    at: Option<usize>,
}

/// What has been written about a part, for one of the states in view.
#[derive(Clone, Debug)]
pub(super) struct Asked {
    part: Part,
    kind: Kind,
    src: Src,
    /// The types of the values that the first parameters are given.
    given: Vec<Option<Ty>>,
    /// `None`: the step has no such message.
    pub name: Option<String>,
    /// What it says.
    text: String,
    /// How many definitions there are with it.
    pub definitions: usize,
}

/// A pattern of `enabled` as far as it says which steps to look at. The actor
/// is not known (`None`) where the copy is worked out from other values.
fn about(pat: &EventPat) -> Option<(Kind, Option<Option<u32>>)> {
    let (kind, who) = match pat {
        EventPat::Step { who, .. } => (Kind::Step, who),
        EventPat::Send { who, .. } => (Kind::Send, who),
        EventPat::Receive { who, .. } => (Kind::Receive, who),
        EventPat::State(_) | EventPat::Progress => return None,
    };
    let actor = match who {
        Who::Top => Some(None),
        Who::AnyCopy(a) | Who::Bind(a, _) => Some(Some(*a)),
        Who::Expr(_) => None,
    };
    Some((kind, actor))
}

impl Writer<'_> {
    /// The parts that `pat` may be about. The copies of an actor share theirs.
    fn parts(&self, pat: &EventPat, actor: Option<Option<u32>>) -> Vec<Part> {
        let m = self.m;
        let mut seen = HashSet::new();
        let mut out = vec![];
        for (unit, u) in m.units.iter().enumerate() {
            let owner = u.owner.map(|o| o.0);
            if actor.is_some_and(|a| a != owner) {
                continue;
            }
            if !m.asks_about(pat, 0, u) {
                continue;
            }
            match (&u.kind, owner) {
                (UnitKind::Program { prog, .. }, _) => {
                    if seen.insert((owner, Some(*prog))) {
                        out.push(Part { unit, at: None });
                    }
                }
                (UnitKind::Process, Some(a)) if seen.insert((owner, None)) => {
                    let labels = &m.actors[a as usize].process.as_ref().expect("a process");
                    let mut at: Vec<usize> = (labels.label_at.iter())
                        .filter(|(_, l)| match pat {
                            EventPat::Step { name, .. } => *l == name,
                            _ => true,
                        })
                        .map(|(at, _)| *at)
                        .collect();
                    at.sort();
                    out.extend(at.into_iter().map(|at| Part { unit, at: Some(at) }));
                }
                _ => {}
            }
        }
        out
    }

    /// Every expression in the steps that `pat` may be about, apart from those
    /// of the programs in `seen`.
    pub(super) fn asked_about(
        &self,
        pat: &EventPat,
        seen: &mut HashSet<u32>,
        f: &mut dyn FnMut(&E),
    ) {
        for ins in self.programs(pat, seen).into_iter().flatten() {
            crate::visit::instruction(&ins.i, &mut |e, _| f(e));
        }
    }

    /// The code of these steps. One can also ask about others, or, as far as is
    /// known here, about itself.
    fn programs(&self, pat: &EventPat, seen: &mut HashSet<u32>) -> Vec<&[Ins]> {
        let Some((_, actor)) = about(pat) else {
            return vec![];
        };
        let parts = self.parts(pat, actor);
        let programs = parts.iter().filter_map(|p| {
            let prog = self.m.program(&self.m.units[p.unit])?;
            let code = &self.m.programs[prog as usize].code;
            seen.insert(prog).then_some(code.as_slice())
        });
        programs.collect()
    }

    /// The variables that decide whether a step like `pat` is possible.
    pub(super) fn asked_reads(&self, pat: &EventPat, out: &mut Reads) {
        let Some((_, actor)) = about(pat) else {
            return;
        };
        let mut reads = Reads {
            asked: std::mem::take(&mut out.asked),
            ..Reads::default()
        };
        let programs = self.programs(pat, &mut reads.asked);
        for ins in programs.iter().copied().flatten() {
            crate::visit::instruction(&ins.i, &mut |e, _| {
                self.reads_of(e, &mut HashSet::new(), &mut reads);
            });
        }
        // A field may be one of a copy of any actor.
        let field = |f: u32, reads: &mut Reads| {
            for (a, actor) in self.m.actors.iter().enumerate() {
                if let Some(var) = actor.var_index.get(&f) {
                    reads.vars.insert(self.actor_var(a as u32, *var));
                }
            }
        };
        let chan = |c: u32| self.slots[self.m.channels[c as usize].base as usize].0;
        for ins in programs.into_iter().flatten() {
            match &ins.i {
                I::Assign { target, op, .. } if *op != AssignOp::Set || !target.path.is_empty() => {
                    // The place itself decides, not what was there before a
                    // whole new value.
                    match &target.root {
                        Root::Global(s) => {
                            reads.vars.insert(self.slots[*s as usize].0);
                        }
                        Root::Own { actor, var } => {
                            reads.vars.insert(self.actor_var(*actor, *var));
                        }
                        Root::ActorVar(_, f) => field(*f, &mut reads),
                        Root::Local(_) => {}
                    }
                    for step in &target.path {
                        if let PathStep::Field(f) = step {
                            field(*f, &mut reads);
                        }
                    }
                }
                I::Send { chan: c, .. } | I::Receive { chan: c, .. } => {
                    reads.vars.insert(chan(c.chan));
                }
                I::Spawn { actor: a, .. } => {
                    let alive = self.m.actors[*a as usize].alive.expect("a pool");
                    reads.vars.insert(self.actor_var(*a, alive));
                }
                _ => {}
            }
        }
        for part in self.parts(pat, actor) {
            let Some((a, _)) = self.m.units[part.unit].owner else {
                continue;
            };
            let actor = &self.m.actors[a as usize];
            let own = [actor.alive, actor.crashed, actor.pc];
            let own = own.iter().flatten().map(|var| self.actor_var(a, *var));
            reads.vars.extend(own);
            reads
                .vars
                .extend(self.frames[a as usize].iter().map(|f| f.1));
        }
        out.vars.extend(reads.vars);
        out.asked = reads.asked;
    }

    /// Whether a step that fits `pat` can happen, with these values of its
    /// parameters.
    pub(super) fn enabled(
        &mut self,
        pat: &EventPat,
        values: &[Option<E>],
        cx: &mut Cx,
        span: Span,
    ) -> R<X> {
        let refuse = |why: &str| Err(Why::new(span, why));
        let (Some((kind, mut actor)), false) = (about(pat), self.watching) else {
            return refuse("a monitor that asks what is `enabled` has no translation");
        };
        if !self.settled {
            return Ok(X::tight(UNKNOWN, Ty::Bool));
        }
        // A step that is asked about starts from the state in question.
        let src = match &self.asks {
            Some(asks) => asks.src,
            None => cx.view.cur,
        };
        let depth = cx.bound.len();
        let locals = cx.locals.clone();
        // Computed even if the step is not possible, as TLC would not do.
        let mut before = String::new();
        let mut given = vec![];
        for value in values {
            let value = value.as_ref().map(|e| self.computed(e, cx, &mut before));
            given.push(value.transpose()?);
        }
        let types: Vec<Option<Ty>> = given.iter().map(|x| Some(x.as_ref()?.ty.clone())).collect();
        let mut who = None;
        // Whether there is such a copy, which else matters only once some copy
        // can take the step.
        let mut known = false;
        if let EventPat::Step { who: w, .. }
        | EventPat::Send { who: w, .. }
        | EventPat::Receive { who: w, .. } = pat
        {
            if let Who::Expr(e) = w {
                let written = before.len();
                let x = self.computed(e, cx, &mut before)?;
                let x = self.with_copies(x);
                let Some((Ty::Actor { actor: a, .. }, _)) = types::main(self.m, &x.ty) else {
                    return refuse("it is not clear which actor this is");
                };
                actor = Some(Some(a));
                known = before.len() == written && self.there(&x).is_none();
                who = Some(x);
            }
        }
        let mut test = None;
        let mut any = vec![];
        for part in self.parts(pat, actor) {
            let unit = &self.m.units[part.unit];
            if !values.is_empty() && !self.m.takes(unit, values.len()) {
                continue;
            }
            let Some(name) = self.asked(part, kind, src, &types)? else {
                continue;
            };
            let each = self.whose(&self.m.units[part.unit]).1;
            let mut args = vec![];
            let mut some = String::new();
            let mut is = String::new();
            match (each, &who) {
                (Some(_), Some(x)) if known => args.push(x.s.clone()),
                (Some(a), who) => {
                    let (c, copies) = (self.binder(cx, "c"), self.copies(a));
                    some = format!("\\E {c} \\in {copies}: ");
                    if let (Some(x), Kind::Step) = (who, kind) {
                        is = format!(" /\\ {c} = {}", x.at(OPERATOR));
                    }
                    args.push(c);
                }
                (None, Some(x)) if !known && kind == Kind::Step => {
                    is = format!(" /\\ {} = 1", x.at(OPERATOR));
                }
                (None, _) => {}
            }
            args.extend(given.iter().flatten().map(|x| x.s.clone()));
            if kind != Kind::Step {
                if test.is_none() {
                    let e = self.binder(cx, "e");
                    let fits = self.event(pat, &e, cx)?;
                    test = Some(format!("LAMBDA {e}: {}", fits.s));
                }
                args.extend(test.clone());
            }
            let args = match args.is_empty() {
                true => String::new(),
                false => format!("({})", args.join(", ")),
            };
            let level = match (some.is_empty(), is.is_empty()) {
                (false, _) => OPEN,
                (true, false) => AND,
                (true, true) => TIGHT,
            };
            let s = format!("{some}{name}{args}{is}");
            any.push(X::new(s, level, Ty::Bool));
        }
        cx.locals = locals;
        cx.bound.truncate(depth);
        let any = match any.len() {
            0 => X::tight("FALSE", Ty::Bool),
            1 => any.remove(0),
            _ => {
                let any: Vec<String> = any.iter().map(|x| x.at(COMPARE)).collect();
                X::tight(format!("({})", any.join(" \\/ ")), Ty::Bool)
            }
        };
        Ok(match before.is_empty() {
            true => any,
            false => X::new(format!("{before}{}", any.s), OPEN, Ty::Bool),
        })
    }

    /// The value of `e`. If it may go wrong, `before` makes TLC compute it, also
    /// where nothing uses it.
    fn computed(&mut self, e: &E, cx: &mut Cx, before: &mut String) -> R<X> {
        let x = self.expr(e, cx, None)?;
        if sure(e, &x.s) {
            return Ok(x);
        }
        let v = self.binder(cx, "v");
        *before += &format!("\\E {v} \\in {{{}}}: ", element_text(&x.s));
        Ok(X::tight(v, x.ty))
    }

    /// The definition that says whether `part` is possible in the state `src`,
    /// written on first use. `None`: it never is.
    fn asked(
        &mut self,
        part: Part,
        kind: Kind,
        src: Src,
        given: &[Option<Ty>],
    ) -> R<Option<String>> {
        // Nothing is known about what a process keeps at any other place.
        let owner = self.m.units[part.unit].owner.map(|o| o.0);
        if let (Some(a), Some(at)) = (owner, part.at) {
            if !self.places.contains(&(a, at)) {
                return Ok(None);
            }
        }
        let same = |a: &&Asked| (a.part, a.kind, a.src) == (part, kind, src) && a.given == given;
        if let Some(a) = self.asked.iter().find(same) {
            return Ok(a.name.clone());
        }
        let mut state = Changes::default();
        if src != Src::Now {
            let state = Rc::make_mut(&mut state);
            for var in 0..self.vars.len() {
                let there = src == Src::Next || self.was.contains_key(&var);
                let name = match there {
                    true => self.read(var, None, src, &Changes::default()).s,
                    false => FORGOTTEN.into(),
                };
                state.insert(var, super::step::Val::new(&name));
            }
        }
        let unit = &self.m.units[part.unit];
        let mut cx = Cx::new(View::now(), None, &["self".into()]);
        let names = match &unit.kind {
            UnitKind::Program { prog, .. } => &self.m.programs[*prog as usize].names[..],
            _ => &[],
        };
        // Parameters are the first locals.
        let values = given.iter().zip(names).map(|(ty, name)| {
            let ty = ty.clone()?;
            Some(X::tight(self.binder(&mut cx, name), ty))
        });
        let values: Vec<Option<X>> = values.collect();
        let mut params = vec![];
        params.extend(self.whose(unit).1.map(|_| "self".to_string()));
        params.extend(values.iter().flatten().map(|x| x.s.clone()));
        let asks = Asks {
            kind,
            src,
            state,
            given: values,
        };
        let items = self.possible(unit, part.at, asks)?;
        let mut says = String::new();
        let mut definitions = None;
        let name = match items {
            None => None,
            Some(items) => {
                let mut text = String::new();
                print(&items, 4, &mut text);
                if super::step::mentions(&text, FORGOTTEN) {
                    let why = "`was enabled` needs a variable that is not remembered";
                    return Err(Why::new(Span::default(), why));
                }
                if kind != Kind::Step {
                    params.push("Fits(_)".into());
                }
                let params = match params.is_empty() {
                    true => String::new(),
                    false => format!("({})", params.join(", ")),
                };
                says = format!("{params} ==\n    {text}");
                // Values of other types often make no difference.
                let same = |a: &&Asked| (a.part, a.kind, a.src) == (part, kind, src);
                let same = |a: &&Asked| same(a) && a.text == says;
                if let Some(a) = self.asked.iter().find(same) {
                    definitions = Some(a.definitions);
                    a.name.clone()
                } else {
                    let name = self.asked_name(part, kind, src);
                    if text.contains("\\/") || self.splits.iter().any(|n| text.contains(n)) {
                        self.splits.push(name.clone());
                    }
                    self.definitions.push(format!("{name}{says}"));
                    Some(name)
                }
            }
        };
        self.asked.push(Asked {
            part,
            kind,
            src,
            given: given.to_vec(),
            name: name.clone(),
            text: says,
            definitions: definitions.unwrap_or(self.definitions.len()),
        });
        Ok(name)
    }

    fn asked_name(&mut self, part: Part, kind: Kind, src: Src) -> String {
        let unit = &self.m.units[part.unit];
        let actor = unit.owner.map(|o| &self.m.actors[o.0 as usize]);
        let step = match (&unit.kind, part.at) {
            (UnitKind::Program { event: Some(e), .. }, _) => self.m.syms.name(*e).to_string(),
            (_, Some(at)) => {
                let a = unit.owner.expect("a process belongs to a copy").0;
                self.steps[&(a, at)].clone()
            }
            _ => "On".into(),
        };
        let verb = match kind {
            Kind::Step => "Can",
            Kind::Send => "Sends",
            Kind::Receive => "Receives",
        };
        let when = match src {
            Src::Now => "",
            Src::Next => "Next_",
            Src::Before => "Was_",
        };
        let of = actor.map_or(String::new(), |a| format!("{}_", a.name));
        self.global(&format!("{when}{verb}_{of}{step}"), None)
    }
}

/// Stands for a variable whose value before the last step nobody remembers.
const FORGOTTEN: &str = "forgotten__";

/// Stands for the answer while the steps are written for the first time.
const UNKNOWN: &str = "unknown__";
