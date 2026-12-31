//! Walking every expression of a compiled model, for analyses that need to
//! know what a model reads or names (`ignore`, symmetry).

use crate::eval::eval_const;
use crate::ir::*;
use crate::sorted::SortedSet;
use crate::ty::Ty;
use crate::value::{Sym, Value};
use qedo_core::ast::{AssignOp, QuantKind};

/// Every subexpression of `e`, `e` first.
pub fn walk(e: &E, f: &mut dyn FnMut(&E)) {
    parts(e, &mut |x| {
        f(x);
        true
    });
}

/// `e` and its subexpressions, except those inside of one for which `f` says no.
pub fn parts(e: &E, f: &mut dyn FnMut(&E) -> bool) {
    if !f(e) {
        return;
    }
    match &e.k {
        K::Lit(_) | K::Global(_) | K::Own { .. } | K::Local(_) | K::Me => {}
        K::Field(a, _)
        | K::Neg(a)
        | K::Not(a)
        | K::IsAt(a, _)
        | K::IsDone(a)
        | K::Expired(a)
        | K::Was(a)
        | K::ActorIndex(_, a) => parts(a, f),
        K::Index(a, b) | K::Binary(_, a, b) => {
            parts(a, f);
            parts(b, f);
        }
        K::Queue(_, copy) => {
            if let Some(copy) = copy {
                parts(copy, f);
            }
        }
        K::Cond(a, b, c) => {
            parts(a, f);
            parts(b, f);
            parts(c, f);
        }
        K::Call(_, xs) | K::Builtin(_, xs) | K::Tuple(xs) | K::List(xs) | K::Set(xs) => {
            xs.iter().for_each(|x| parts(x, f))
        }
        K::Variant(_, xs) => xs.iter().for_each(|(x, _)| parts(x, f)),
        K::Record(xs) => xs.iter().for_each(|(_, x, _)| parts(x, f)),
        K::MapLit(kvs) => kvs.iter().for_each(|(k, v)| {
            parts(k, f);
            parts(v, f);
        }),
        K::Comprehension {
            element,
            value,
            domain,
            filter,
            ..
        } => {
            parts(element, f);
            if let Some(v) = value {
                parts(v, f);
            }
            parts(domain, f);
            if let Some(x) = filter {
                parts(x, f);
            }
        }
        K::Quant {
            domain,
            filter,
            body,
            ..
        } => {
            parts(domain, f);
            if let Some(x) = filter {
                parts(x, f);
            }
            parts(body, f);
        }
        K::Fold {
            first,
            domain,
            filter,
            body,
            ..
        } => {
            parts(first, f);
            parts(domain, f);
            if let Some(x) = filter {
                parts(x, f);
            }
            parts(body, f);
        }
        K::LastStep(p) => event_pat(p, &mut |x| parts(x, f)),
        K::Enabled(p, values) => {
            event_pat(p, &mut |x| parts(x, f));
            values.iter().flatten().for_each(|x| parts(x, f));
        }
    }
}

/// The expressions in an event pattern.
pub fn event_pat(p: &EventPat, f: &mut dyn FnMut(&E)) {
    let who = |w: &Who, f: &mut dyn FnMut(&E)| {
        if let Who::Expr(e) = w {
            f(e)
        }
    };
    match p {
        EventPat::Step { who: w, .. } => who(w, f),
        EventPat::Send { who: w, pat } | EventPat::Receive { who: w, pat } => {
            who(w, f);
            pattern(pat, f);
        }
        EventPat::State(e) => f(e),
        EventPat::Progress => {}
    }
}

pub fn pattern(p: &Pat, f: &mut dyn FnMut(&E)) {
    match p {
        Pat::Any | Pat::Bind(_) => {}
        Pat::Eq(e) => f(e),
        Pat::Variant(_, fields) => fields.iter().for_each(|(_, sub)| pattern(sub, f)),
    }
}

fn lval(l: &LVal, f: &mut dyn FnMut(&E)) {
    // The path may lead on through a copy that the variable holds.
    if let (Root::Global(s), true) = (&l.root, l.open) {
        f(&E::new(K::Global(*s), l.span));
    }
    if let Root::ActorVar(e, _) = &l.root {
        f(e);
    }
    for step in &l.path {
        if let PathStep::Index(e) = step {
            f(e);
        }
    }
}

/// The global slot that an assignment starts with, if any.
fn target_slot(l: &LVal) -> Option<Slot> {
    match l.root {
        Root::Global(s) => Some(s),
        _ => None,
    }
}

/// The top-level expressions of one instruction, each with the variable that
/// the instruction assigns when the expression only feeds that variable
/// (the value of `x = …` or `x += …`), so analyses can tell a variable that
/// is only read to update itself from one that steers the model.
pub fn instruction(i: &I, f: &mut dyn FnMut(&E, Option<&Root>)) {
    match i {
        I::Assign { target, value, .. } => {
            lval(target, &mut |e| f(e, None));
            f(value, Some(&target.root));
        }
        I::Let(_, e)
        | I::LetTuple(_, e)
        | I::When(e)
        // The weights are fixed, and only a simulation looks at them.
        | I::Pick(_, e, _)
        | I::JumpIfNot(e, _)
        | I::ForInit(_, e)
        | I::Assert(e, _) => f(e, None),
        I::Match { value, pat, .. } => {
            f(value, None);
            pattern(pat, &mut |e| f(e, None));
        }
        I::Send { chan, msg, .. } => {
            if let Some(e) = &chan.index {
                f(e, None);
            }
            f(msg, None);
        }
        I::Receive { chan, pat } => {
            if let Some(e) = &chan.index {
                f(e, None);
            }
            pattern(pat, &mut |e| f(e, None));
        }
        I::Spawn { args, .. } => args.iter().for_each(|(_, e)| f(e, None)),
        I::StartTimer { target, duration } => {
            lval(target, &mut |e| f(e, None));
            f(duration, None);
        }
        I::Jump(_) | I::ForNext { .. } | I::Then { .. } | I::Stop | I::Fail(_) | I::End => {}
    }
}

fn formula(x: &Formula, f: &mut dyn FnMut(&E)) {
    match x {
        Formula::Atom(e) => f(e),
        Formula::Not(a) | Formula::Always(a) | Formula::Eventually(a) | Formula::Next(a) => {
            formula(a, f)
        }
        Formula::And(a, b) | Formula::Or(a, b) | Formula::Until(a, b) => {
            formula(a, f);
            formula(b, f);
        }
    }
}

/// The expressions of a property check.
pub fn check(c: &Check, f: &mut dyn FnMut(&E)) {
    match c {
        Check::Invariant(e)
        | Check::Start(e)
        | Check::Possible(e)
        | Check::AlwaysPossible(e)
        | Check::Conserved(e) => f(e),
        Check::Never(p) | Check::Witness(p) => {
            for ev in &p.events {
                event_pat(ev, f);
            }
            for l in &p.links {
                if let Link::Without(ev, _) = l {
                    event_pat(ev, f);
                }
            }
        }
        Check::Ltl(x) => formula(x, f),
    }
}

/// Every top-level expression of the model (walk each one with [`walk`] to
/// see all of it), with the variable it only feeds, as in [`instruction`].
pub fn model(m: &Model, f: &mut dyn FnMut(&E, Option<&Root>)) {
    for p in &m.programs {
        for ins in &p.code {
            instruction(&ins.i, f);
        }
    }
    for d in &m.defs {
        f(&d.body, None);
    }
    for slot in &m.slots {
        if let SlotInit::Var(Init::Value(e) | Init::AnyOf(e), _) = &slot.init {
            f(e, None);
        }
    }
    for e in m
        .assumes
        .iter()
        .chain(&m.done_when)
        .chain(&m.pauses)
        .chain(&m.settings.constraint)
        .chain(&m.settings.step_limits)
        .chain(&m.settings.all_but)
    {
        f(e, None);
    }
    for only in &m.narrowed {
        let values = only.values.iter().map(|(_, e)| e);
        for e in only.conditions.iter().chain(values) {
            f(e, None);
        }
    }
    for mon in &m.monitors {
        for h in &mon.handlers {
            event_pat(&h.event, &mut |e| f(e, None));
        }
    }
    for p in &m.properties {
        for inst in &p.instances {
            check(&inst.check, &mut |e| f(e, None));
        }
    }
}

/// Whether a step reads global slot `s`, so that its value may decide
/// whether the step can happen, and something asks that.
pub fn asked(m: &Model, s: Slot) -> bool {
    let (mut read, mut asked) = (false, false);
    model(m, &mut |e, _| {
        walk(e, &mut |x| {
            read |= matches!(x.k, K::Global(g) if g == s);
            asked |= matches!(x.k, K::Enabled(..));
        });
    });
    // `x += 1` and `x[i] = 1` read `x` without an expression for it.
    let mut code = m.programs.iter().flat_map(|p| &p.code);
    let changes = |i: &I| match i {
        I::Assign { target, op, .. } => {
            let part = *op != AssignOp::Set || !target.path.is_empty();
            part && target_slot(target) == Some(s)
        }
        _ => false,
    };
    asked && (read || code.any(|ins| changes(&ins.i)))
}

/// Whether anything in the model reads global slot `s` other than to
/// compute a new value of `s` itself.
pub fn steers(m: &Model, s: Slot) -> bool {
    let mut found = false;
    model(m, &mut |e, feeds| {
        if matches!(feeds, Some(Root::Global(g)) if *g == s) {
            return;
        }
        walk(e, &mut |x| found |= matches!(x.k, K::Global(g) if g == s));
    });
    found
}

/// A variable of the model or of each copy of an actor, by its number there.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Variable {
    Shared(Slot),
    Own(u32, u32),
}

/// The names of the variables whose value `ignore all but` does not say for
/// sure, while a step or rule reads them for more than their own next value, so
/// that states may behave differently that it treats as the same.
pub fn loose(m: &Model) -> Vec<String> {
    let Some(kept) = &m.settings.all_but else {
        return vec![];
    };
    let owners = crate::symmetry::owners(m);
    let w = &Reads { m, owners };
    let mut in_kept = vec![];
    crate::explore::parts(&m.defs, kept, &mut |x, _| reads(w, &x.k, &mut in_kept));
    // Those that something reads, and those that only their own steps read.
    let (mut read, mut own, mut asks) = (vec![], vec![], false);
    // A first value that reads a variable is only looked at before all steps.
    let starts = m.slots.iter().filter_map(|slot| match &slot.init {
        SlotInit::Var(Init::Value(e) | Init::AnyOf(e), _) => Some(e),
        _ => None,
    });
    // So is an `assume`. A definition counts where it is used.
    let defs = m.defs.iter().map(|d| &d.body);
    let aside: Vec<*const E> = starts
        .chain(&m.assumes)
        .chain(defs)
        .chain([kept])
        .map(|e| e as _)
        .collect();
    model(m, &mut |e, feeds| {
        if aside.contains(&(e as *const E)) {
            return;
        }
        let mut fed = vec![];
        if let Some(target) = feeds {
            root(w, target, &mut fed);
        }
        crate::explore::parts(&m.defs, e, &mut |x, _| {
            asks |= matches!(x.k, K::Enabled(..));
            let mut now = vec![];
            reads(w, &x.k, &mut now);
            for v in now {
                match fed == [v] {
                    true => own.push(v),
                    false => read.push(v),
                }
            }
        });
    });
    // `x += 1` and `x[i] = 1` read `x` without an expression for it.
    for ins in m.programs.iter().flat_map(|p| &p.code) {
        if let I::Assign { target, op, .. } = &ins.i {
            if *op != AssignOp::Set || !target.path.is_empty() {
                root(w, &target.root, &mut own);
            }
            through_copies(w, target, *op, &mut read, &mut own);
        }
    }
    let mut told = Told {
        m,
        all: vec![],
        left: MOST_PARTS,
    };
    told.by(kept, &Scope::default(), m.defs.len());
    let mut out = vec![];
    let mut check = |v: Variable, name: String| {
        let matters = asks || in_kept.contains(&v);
        if (read.contains(&v) || matters && own.contains(&v)) && !told.whole(v) {
            out.push(format!("`{name}`"));
        }
    };
    for (s, slot) in (0..).zip(&m.slots).filter(|(_, slot)| slot.is_shared()) {
        check(Variable::Shared(s), slot.name.clone());
    }
    for (a, actor) in (0..).zip(&m.actors) {
        let vars = (0..).zip(&actor.vars);
        for (v, var) in vars.filter(|(v, _)| !actor.timers.contains(v)) {
            let name = format!("{}.{}", actor.name, m.syms.name(var.name));
            check(Variable::Own(a, v), name);
        }
    }
    out
}

/// What it takes to say which variables an expression reads.
struct Reads<'a> {
    m: &'a Model,
    owners: crate::symmetry::Owners,
}

/// The variables that an expression reads by itself, or may read where a field
/// can be that of a record or of a copy.
fn reads(w: &Reads, k: &K, out: &mut Vec<Variable>) {
    match k {
        K::Global(s) => out.push(Variable::Shared(*s)),
        K::Own { actor, var } => out.push(Variable::Own(*actor, *var)),
        K::Field(q, name) => fields(w, q, *name, out),
        _ => {}
    }
}

fn root(w: &Reads, r: &Root, out: &mut Vec<Variable>) {
    match r {
        Root::Global(s) => out.push(Variable::Shared(*s)),
        Root::Own { actor, var } => out.push(Variable::Own(*actor, *var)),
        Root::ActorVar(q, name) => fields(w, q, *name, out),
        Root::Local(_) => {}
    }
}

/// The variables that the path of a target may lead through, if a value on the
/// way is a copy: `c.who.n += 1` reads and changes `n` of that copy.
fn through_copies(
    w: &Reads,
    l: &LVal,
    op: AssignOp,
    read: &mut Vec<Variable>,
    own: &mut Vec<Variable>,
) {
    let m = w.m;
    let mut roots = vec![];
    root(w, &l.root, &mut roots);
    let has_none = |v: &Variable| match v {
        Variable::Own(a, var) => {
            let ty = &m.actors[*a as usize].vars[*var as usize].ty;
            !crate::symmetry::may_have_copies(ty)
        }
        Variable::Shared(_) => false,
    };
    let known = match l.root {
        Root::Global(_) | Root::Own { .. } => !l.open,
        _ => !roots.is_empty() && roots.iter().all(has_none),
    };
    let is_field = |step: &PathStep| matches!(step, PathStep::Field(_));
    let Some(last) = l.path.iter().rposition(is_field).filter(|_| !known) else {
        return;
    };
    read.extend(roots);
    for (i, step) in l.path.iter().enumerate() {
        let PathStep::Field(name) = step else {
            continue;
        };
        let actors = (0..).zip(&m.actors);
        let found = actors.filter_map(|(a, x)| Some(Variable::Own(a, *x.var_index.get(name)?)));
        if i < last {
            read.extend(found);
        } else if op != AssignOp::Set || i + 1 < l.path.len() {
            own.extend(found);
        }
    }
}

/// The variables that `q.name` may be, by what is known of `q`.
fn fields(w: &Reads, q: &E, name: Sym, out: &mut Vec<Variable>) {
    let m = w.m;
    let plain = || vec![crate::infer::wide_ty_of(m, q, &|_| None)];
    let types = w.owners.get(&(q as *const E)).cloned();
    let types = types.filter(|all| !all.is_empty()).unwrap_or_else(plain);
    let may_be = |a: u32| types.iter().any(|t| may_be_copy(m, t.as_ref(), a));
    let actors = (0..).zip(&m.actors).filter(|(a, _)| may_be(*a));
    out.extend(actors.filter_map(|(a, x)| Some(Variable::Own(a, *x.var_index.get(&name)?))));
}

/// Whether a value of type `t`, if that is known, may stand for a copy of `a`.
fn may_be_copy(m: &Model, t: Option<&Ty>, a: u32) -> bool {
    let is = |v: &Value| match v {
        Value::Actor(b, _) => *b == a,
        // A member of `S` stands for its copy of an `actor A in S`.
        v => m.actors[a as usize]
            .keys
            .as_ref()
            .is_some_and(|keys| keys.contains(v)),
    };
    match t {
        Some(Ty::Optional(t)) => may_be_copy(m, Some(t), a),
        Some(Ty::Either(e)) => e.types.iter().any(|t| may_be_copy(m, Some(t), a)),
        Some(Ty::Actor { actor, .. }) => *actor == a,
        Some(Ty::OneOf(all)) => all.iter().any(is),
        Some(t) => {
            let keys = m.actors[a as usize].keys.iter().flatten();
            let fits = |k: &Value| t.check(k, crate::ty::Reach::ALL).is_ok();
            keys.into_iter().any(fits)
        }
        None => true,
    }
}

/// What a value says for sure.
struct Told<'a> {
    m: &'a Model,
    all: Vec<(Variable, Copies)>,
    /// How many more parts are looked at.
    left: usize,
}

/// The most parts that [`Told`] looks at. A definition that uses another twice,
/// and so on, would take forever.
const MOST_PARTS: usize = 5000;

/// The copies whose variable a value says.
#[derive(Clone, Copy, PartialEq)]
enum Copies {
    All,
    One(u32),
}

/// What the local names stand for in a part of an expression.
#[derive(Clone, Copy, Default)]
struct Scope<'a> {
    /// The arguments of the definition that this is the body of, if any, and
    /// what the names in them stand for.
    call: Option<(&'a [E], &'a Scope<'a>)>,
    /// A name that goes through all members of a set.
    each: Option<(Local, &'a SortedSet<Value>, &'a Scope<'a>)>,
}

impl<'a> Scope<'a> {
    /// The set that `l` goes through.
    fn through(&self, l: Local) -> Option<&'a SortedSet<Value>> {
        match self.each {
            Some((bind, all, _)) if bind == l => Some(all),
            Some((_, _, outer)) => outer.through(l),
            None => None,
        }
    }
}

impl Told<'_> {
    /// Notes the variables of which the value of `e` says the value. Only looks
    /// into what keeps all its parts, so it may miss some.
    fn by(&mut self, e: &E, scope: &Scope, calls: usize) {
        let Some(left) = self.left.checked_sub(1) else {
            return;
        };
        self.left = left;
        let mut parts = |all: &[E]| all.iter().for_each(|e| self.by(e, scope, calls));
        match &e.k {
            K::Tuple(all) | K::List(all) => parts(all),
            // A set does not say which of its members is which.
            K::Set(all) if all.len() == 1 => parts(all),
            K::Record(all) => all.iter().for_each(|(_, e, _)| self.by(e, scope, calls)),
            K::Variant(_, all) => all.iter().for_each(|(e, _)| self.by(e, scope, calls)),
            K::Global(s) => self.all.push((Variable::Shared(*s), Copies::All)),
            K::Field(q, name) => {
                if let Some((a, copies)) = self.copies(q, scope) {
                    let var = self.m.actors[a as usize].var_index.get(name);
                    self.all
                        .extend(var.map(|var| (Variable::Own(a, *var), copies)));
                }
            }
            K::Local(l) => {
                if let Some((arg, outer)) = argument(scope, *l) {
                    self.by(arg, outer, calls);
                }
            }
            K::Call(id, args) => {
                let Some(calls) = calls.checked_sub(1) else {
                    return;
                };
                let inner = Scope {
                    call: Some((args, scope)),
                    each: None,
                };
                self.by(&self.m.defs[*id as usize].body, &inner, calls);
            }
            // `map p in P: …`, also written `{p: … for p in P}`, and a list.
            K::Quant {
                kind: QuantKind::Map,
                binds,
                domain,
                filter: None,
                body,
            } => self.each(binds, domain, body, scope, calls),
            K::Comprehension {
                kind: Comp::Map,
                element,
                value: Some(value),
                binds,
                domain,
                filter: None,
            } if matches!((&element.k, &binds[..]), (K::Local(l), [bind]) if l == bind) => {
                self.each(binds, domain, value, scope, calls)
            }
            K::Comprehension {
                kind: Comp::List,
                element,
                value: None,
                binds,
                domain,
                filter: None,
            } => self.each(binds, domain, element, scope, calls),
            _ => {}
        }
    }

    /// The value says `body` for every member of `domain`.
    fn each(&mut self, binds: &[Local], domain: &E, body: &E, scope: &Scope, calls: usize) {
        let (K::Lit(Value::Set(all)), [bind]) = (&domain.k, binds) else {
            return;
        };
        if all.is_empty() {
            return;
        }
        let inner = Scope {
            call: scope.call,
            each: Some((*bind, all, scope)),
        };
        self.by(body, &inner, calls);
    }

    /// The copies that `q` stands for: one, or each in turn.
    fn copies(&self, q: &E, scope: &Scope) -> Option<(u32, Copies)> {
        if let K::Local(l) = q.k {
            if let Some(all) = scope.through(l) {
                let Value::Actor(a, _) = all.iter().next()? else {
                    return None;
                };
                return self.everyone(*a, all, |c| Value::Actor(*a, c));
            }
            let (arg, outer) = argument(scope, l)?;
            return self.copies(arg, outer);
        }
        let written = match &q.k {
            K::Lit(_) => true,
            K::ActorIndex(a, i) => match i.k {
                // `A[s]` for `s` in `S`, with an `actor A in S`.
                K::Local(l) => {
                    let keys = self.m.actors[*a as usize].keys.as_ref()?;
                    return self.everyone(*a, scope.through(l)?, |c| keys[c as usize].clone());
                }
                _ => matches!(i.k, K::Lit(_)),
            },
            _ => false,
        };
        match eval_const(self.m, q, &mut Vec::new()) {
            Ok(Value::Actor(a, c)) if written => Some((a, Copies::One(c))),
            _ => None,
        }
    }

    /// All copies of actor `a`, if `all` has what stands for each.
    fn everyone(
        &self,
        a: u32,
        all: &SortedSet<Value>,
        of: impl Fn(u32) -> Value,
    ) -> Option<(u32, Copies)> {
        let mut copies = 0..self.m.actors[a as usize].copies;
        copies
            .all(|c| all.contains(&of(c)))
            .then_some((a, Copies::All))
    }

    /// Whether the value of the variable is said, for all copies.
    fn whole(&self, v: Variable) -> bool {
        let said = |copies| self.all.contains(&(v, copies));
        said(Copies::All)
            || match v {
                Variable::Shared(_) => false,
                Variable::Own(a, _) => {
                    let mut copies = 0..self.m.actors[a as usize].copies;
                    copies.all(|c| said(Copies::One(c)))
                }
            }
    }
}

/// What local `l` of a definition's body stands for: an argument.
fn argument<'a>(scope: &Scope<'a>, l: Local) -> Option<(&'a E, &'a Scope<'a>)> {
    let (args, outer) = scope.call?;
    Some((args.get(l as usize)?, outer))
}
