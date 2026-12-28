//! Steps that ask whether others are possible: `when not enabled Enter(e)`.
//!
//! The question is about the state in which the step starts. So it has to come
//! before the first change, and no step may ask about itself, also not through
//! others.

use super::Compiler;
use crate::infer;
use crate::ir::*;
use crate::ty::Ty;
use qedo_core::Span;
use std::collections::{HashMap, HashSet, VecDeque};

/// What is known about the arguments of a definition: of which actor they are
/// a copy.
type Copies = Vec<Option<u32>>;

/// The questions in the code of one step or process.
struct Questions<'m> {
    m: &'m Model,
    /// The actor that takes the step.
    actor: Option<u32>,
    seen: HashSet<(u32, Copies)>,
    /// The programs they are about.
    about: Vec<u32>,
}

impl Questions<'_> {
    /// Looks at `e` and the definitions that it uses. `types` holds what is
    /// known about the names around it.
    fn expr(&mut self, e: &E, types: &mut HashMap<Local, Ty>) {
        let m = self.m;
        let mut calls = vec![];
        crate::visit::walk(e, &mut |x| {
            let ty = |e: &E| infer::wide_ty_of(m, e, &|l| types.get(&l).cloned());
            let copy = |e: &E| match &e.k {
                K::Me => self.actor,
                _ => infer::copies_of(infer::present(ty(e)?)),
            };
            match &x.k {
                K::Quant { binds, domain, .. }
                | K::Comprehension { binds, domain, .. }
                | K::Fold { binds, domain, .. } => {
                    let item = ty(domain).and_then(infer::element_ty);
                    know(types, binds, item);
                }
                K::Call(def, args) => calls.push((*def, args.iter().map(copy).collect::<Copies>())),
                K::Enabled(pat, values) => {
                    // Without a type it can be a copy of any actor.
                    let whose = match pat.who() {
                        Some(Who::AnyCopy(a) | Who::Bind(a, _)) => Some(Some(*a)),
                        Some(Who::Expr(e)) => copy(e).map(Some),
                        Some(Who::Top) | None => Some(None),
                    };
                    for unit in &m.units {
                        let of = unit.owner.map(|(a, _)| a);
                        if whose.is_none_or(|a| a == of) && m.asks_about(pat, values.len(), unit) {
                            self.about.extend(m.program(unit));
                        }
                    }
                }
                _ => {}
            }
        });
        for (def, args) in calls {
            if self.seen.insert((def, args.clone())) {
                let copies = |a: u32| m.actors[a as usize].copies;
                let ty = |a: u32| Ty::Actor {
                    actor: a,
                    copies: copies(a),
                };
                let args = (0..).zip(args).filter_map(|(l, a)| Some((l, ty(a?))));
                self.expr(&m.defs[def as usize].body, &mut args.collect());
            }
        }
    }
}

/// Notes the type of `names`, which take the parts of a value of type `ty`.
fn know(types: &mut HashMap<Local, Ty>, names: &[Local], ty: Option<Ty>) {
    match names {
        [name] => types.extend(ty.map(|ty| (*name, ty))),
        _ => {
            let parts = ty.and_then(infer::part_types).unwrap_or_default();
            types.extend(names.iter().copied().zip(parts));
        }
    }
}

/// Whether `e` asks what is `enabled` in the present state, and not only in the
/// one before.
fn asks_now(defs: &[Def], e: &E) -> bool {
    let (mut found, mut seen, mut todo) = (false, HashSet::new(), vec![e]);
    while let Some(e) = todo.pop() {
        crate::visit::parts(e, &mut |x| {
            match &x.k {
                K::Enabled(..) => found = true,
                K::Call(def, _) if seen.insert(*def) => todo.push(&defs[*def as usize].body),
                _ => {}
            }
            !matches!(x.k, K::Was(_))
        });
    }
    found
}

/// For each instruction, whether the step may have changed something before it.
/// The first one begins at `start`.
fn changed(code: &[Ins], start: usize) -> Vec<bool> {
    let mut after = vec![None; code.len()];
    let mut todo = vec![(start, false)];
    while let Some((at, changed)) = todo.pop() {
        if after[at].is_some_and(|before| before || !changed) {
            continue;
        }
        after[at] = Some(changed);
        let mut go = |to: usize, changed: bool| todo.push((to, changed));
        match &code[at].i {
            I::Let(..)
            | I::LetTuple(..)
            | I::When(_)
            | I::Pick(..)
            | I::ForInit(..)
            | I::Assert(..) => go(at + 1, changed),
            I::Assign { .. }
            | I::Send { .. }
            | I::Receive { .. }
            | I::Spawn { .. }
            | I::StartTimer { .. } => go(at + 1, true),
            I::Jump(to) => go(*to, changed),
            I::JumpIfNot(_, to) | I::Match { otherwise: to, .. } | I::ForNext { exit: to, .. } => {
                go(at + 1, changed);
                go(*to, changed);
            }
            // The next step starts anew.
            I::Then { next, .. } => go(*next, false),
            I::Stop | I::Fail(_) | I::End => {}
        }
    }
    after.into_iter().map(|c| c == Some(true)).collect()
}

/// The questions of each program: where they are, and which programs they are
/// about.
type Asks = HashMap<u32, Vec<(Span, Vec<u32>)>>;

/// The shortest way from a program back to itself, through what each asks
/// about, and where it starts.
fn circle(asks: &Asks, start: u32) -> Option<(Span, Vec<u32>)> {
    let mut before: HashMap<u32, (u32, Span)> = HashMap::new();
    let mut todo = VecDeque::from([start]);
    while let Some(at) = todo.pop_front() {
        for (span, about) in &asks[&at] {
            for &to in about {
                before.entry(to).or_insert_with(|| {
                    todo.push_back(to);
                    (at, *span)
                });
            }
        }
        if before.contains_key(&start) {
            break;
        }
    }
    let mut way = vec![start];
    loop {
        let (at, span) = *before.get(way.last()?)?;
        if at == start {
            way.reverse();
            return Some((span, way));
        }
        way.push(at);
    }
}

impl Compiler<'_> {
    /// Reports questions in steps that have no clear answer.
    pub(super) fn questions_in_steps(&mut self) {
        let m = &self.m;
        let mut errors: Vec<(Span, String, String)> = vec![];
        for h in m.monitors.iter().flat_map(|mon| &mon.handlers) {
            for ins in &m.programs[h.prog as usize].code {
                crate::visit::instruction(&ins.i, &mut |e, _| {
                    if crate::explore::asks_enabled(&m.defs, e) {
                        let what = "a step of a monitor cannot ask what is `enabled`";
                        errors.push((e.span, what.into(), String::new()));
                    }
                });
            }
        }
        let mut asks = Asks::new();
        let mut order = vec![];
        for unit in &m.units {
            let Some(prog) = m.program(unit).filter(|prog| !asks.contains_key(prog)) else {
                continue;
            };
            let code = &m.programs[prog as usize].code;
            order.push((prog, unit));
            let mut any = false;
            for ins in code {
                crate::visit::instruction(&ins.i, &mut |e, _| {
                    any |= crate::explore::asks_enabled(&m.defs, e);
                });
            }
            if !any {
                asks.insert(prog, vec![]);
                continue;
            }
            let start = match (&unit.kind, unit.owner) {
                (UnitKind::Process, Some((a, _))) => {
                    m.actors[a as usize].process.as_ref().map_or(0, |p| p.entry)
                }
                _ => 0,
            };
            let changed = changed(code, start);
            let mut types = HashMap::new();
            let mut questions = vec![];
            for (ins, changed) in code.iter().zip(changed) {
                crate::visit::instruction(&ins.i, &mut |e, _| {
                    if changed && asks_now(&m.defs, e) {
                        let what = "this step has already changed something or taken a message, so `enabled` cannot say what was possible when it started";
                        let help = "ask before the first change, or write `was enabled …`";
                        errors.push((e.span, what.into(), help.into()));
                    }
                    let mut asked = Questions {
                        m,
                        actor: unit.owner.map(|(a, _)| a),
                        seen: HashSet::new(),
                        about: vec![],
                    };
                    asked.expr(e, &mut types);
                    if !asked.about.is_empty() {
                        questions.push((e.span, asked.about));
                    }
                });
                let ty = |e: &E| infer::wide_ty_of(m, e, &|l| types.get(&l).cloned());
                let (names, ty) = match &ins.i {
                    I::Let(l, e) => (&[*l][..], ty(e)),
                    I::LetTuple(all, e) => (&all[..], ty(e)),
                    I::Pick(l, e, _) | I::ForInit(l, e) => {
                        (&[*l][..], ty(e).and_then(infer::element_ty))
                    }
                    I::ForNext { iter, vars, .. } => (&vars[..], types.get(iter).cloned()),
                    _ => continue,
                };
                know(&mut types, names, ty);
            }
            asks.insert(prog, questions);
        }
        let name = |prog: u32| {
            let unit = order
                .iter()
                .find(|(p, _)| *p == prog)
                .expect("it has one")
                .1;
            let actor = unit.owner.map(|(a, _)| m.actors[a as usize].name.as_str());
            let of = |step: &str| match actor {
                Some(actor) => format!("`{actor}.{step}`"),
                None => format!("`{step}`"),
            };
            match &unit.kind {
                UnitKind::Program { event: Some(e), .. } => of(self.syms.name(*e)),
                UnitKind::Program { .. } => {
                    let message = unit.name.rsplit("on ").next().unwrap_or_default();
                    format!("`on {message}` of `{}`", actor.unwrap_or_default())
                }
                _ => format!("the process of `{}`", actor.unwrap_or_default()),
            }
        };
        let mut told = HashSet::new();
        for (prog, _) in &order {
            if told.contains(prog) {
                continue;
            }
            let Some((span, way)) = circle(&asks, *prog) else {
                continue;
            };
            let what = match &way[..] {
                [_] => format!("{} asks whether it is possible itself", name(*prog)),
                way => {
                    let mut way: Vec<String> = way.iter().map(|p| name(*p)).collect();
                    way.insert(0, name(*prog));
                    let rest = way.split_off(2).join(", which asks about ");
                    format!("whether {} is possible would depend on itself: it asks about {}, which asks about {rest}", way[0], way[1])
                }
            };
            told.extend(way);
            errors.push((
                span,
                what,
                "a step can only ask about steps that do not ask about it, also not through others"
                    .into(),
            ));
        }
        errors.sort_by_key(|(span, ..)| span.start);
        for (span, what, help) in errors {
            match help.is_empty() {
                true => self.error(span, what),
                false => self.error_help(span, what, help),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::compile::compile;

    /// What is wrong with a model, without the help.
    fn errors(src: &str) -> Vec<String> {
        let parsed = qedo_core::parse(src);
        assert!(
            parsed.diagnostics.is_empty(),
            "{:?}\n{src}",
            parsed.diagnostics
        );
        let errors = compile(src, &parsed.model).err().unwrap_or_default();
        errors.into_iter().map(|e| e.message).collect()
    }

    /// Two actors whose steps have the same names. Those of `B` ask nothing.
    const TWO: &str = "var x: 0..1 = 0\nvar one: B or none = none\n\
        type Pair = { left: B, n: 0..1 }\nvar pair: Pair = Pair { left: B[1], n: 0 }\n\
        def free(k: B) = enabled k.Go\ndef both(n: 0..1, k: B) = free(k) and n == 0\n\
        def some_can() = some k in B: free(k)\ndef odd(k: B) = k if x == 0 else me_too()\ndef me_too() = A[1]\n\
        actor B count 2:\n    action Go:\n        x = 0\n";

    /// The copy decides whose step it is, wherever it comes from.
    #[test]
    fn steps_of_other_actors_are_no_circle() {
        for when in [
            "when enabled B.Go",
            "when enabled B[1].Go",
            "when enabled (B sends _) or x == 0",
            "when some k in B: enabled k.Go",
            "when all k in {B[1], B[2]}: enabled k.Go",
            "when len({k for k in B if enabled k.Go}) == 1",
            "when len({1 for k, n in {(B[1], 1)} if enabled k.Go}) == 1",
            "when fold t from false for k in B: t or enabled k.Go",
            "when enabled (choose k in B: true).Go",
            "when one != none and enabled one.Go",
            "when enabled mine.Go",
            "when enabled b.Go",
            "when enabled pair.left.Go",
            "when free(b)",
            "when both(0, b) and some_can()",
            "pick k from B\n        when enabled k.Go",
            "let k = b\n        when enabled k.Go",
            "let (n, k) = (1, b)\n        when enabled k.Go",
            "for k in B:\n            when enabled k.Go",
            "for k, n in {(B[1], 1)}:\n            when enabled k.Go",
        ] {
            let src = format!(
                "{TWO}actor A count 2:\n    var mine: B = B[1]\n    action Go(b: B):\n        {when}\n        x = 1\n"
            );
            assert_eq!(errors(&src), [""; 0], "{when}");
        }
    }

    #[test]
    fn a_step_that_may_ask_about_itself() {
        let itself = "`A.Go` asks whether it is possible itself";
        for when in [
            "enabled me.Go",
            "enabled A.Go",
            "enabled a.Go",
            "enabled (A sends _)",
            "enabled (a receives _)",
            "some k in A: enabled k.Go",
            "free(a)",
            "both(0, me)",
            // It is not clear whose copy it is.
            "enabled odd(B[1]).Go",
        ] {
            let src = format!(
                "{TWO}actor A count 2:\n    action Go(a: A):\n        when {when}\n        x = 1\n"
            );
            assert_eq!(errors(&src), [itself], "{when}");
        }
        // With values, only actions with so many parameters count.
        let src = format!(
            "{TWO}actor A:\n    action Go(a: A):\n        when enabled odd(B[1]).Go(1, 2)\n        x = 1\n"
        );
        assert_ne!(errors(&src), [itself]);
    }

    /// Each circle is told once, by the shortest way round.
    #[test]
    fn circles() {
        let step = |name: &str, asks: &str| format!("action {name}:\n    when {asks}\n    x = 1\n");
        let src = [
            "var x: 0..1 = 0\n".to_string(),
            step("Start", "enabled One"),
            step("One", "enabled Two or enabled End"),
            step("Two", "enabled Three or enabled End"),
            step("Three", "enabled One and enabled Two"),
            step("End", "x == 0"),
            step("Alone", "x == 0 and enabled End and not enabled Alone"),
        ];
        let about = "is possible would depend on itself: it asks about";
        assert_eq!(
            errors(&src.concat()),
            [
                &format!(
                    "whether `One` {about} `Two`, which asks about `Three`, which asks about `One`"
                ),
                "`Alone` asks whether it is possible itself",
            ]
        );
    }

    /// Whether `ask` is an error after `before` in a process that goes round.
    fn too_late(before: &str, ask: &str) -> bool {
        let src = format!(
            "type M = Hi | Ho\nchannel net: M max 1\nvar x: 0..1 = 0\nvar m: map 0..1 to 0..1 = {{0: 0, 1: 0}}\n\
             action Go:\n    x = 0\ndef can() = enabled Go\ndef could() = was can()\n\
             actor W pool 2:\n    var a: 0..1 = 0\n    process:\n        a = 1\n        stop\n\
             actor P:\n    timer t: 0..1\n    process:\n        loop:\n            {before}\n            \
             let y = {ask}\n            x = 1\n            then\n"
        );
        match &errors(&src)[..] {
            [] => false,
            [one] => {
                assert!(one.starts_with("this step has already changed"), "{one}");
                true
            }
            more => panic!("{more:?}"),
        }
    }

    #[test]
    fn questions_come_before_changes() {
        for change in [
            "x = 1",
            "x += 1",
            "m[0] = 1",
            "send Hi on net",
            "receive Hi from net",
            "spawn W()",
            "start t for 1",
            "if x == 0:\n                x = 1",
            "for i in 0..1:\n                x = i",
            "match x:\n                case 0:\n                    x = 1\n                case _:\n                    x = 0",
        ] {
            assert!(too_late(change, "enabled Go"), "{change}");
            assert!(too_late(change, "can()"), "{change}");
            assert!(!too_late(change, "was enabled Go"), "{change}");
            assert!(!too_late(change, "was can() or could()"), "{change}");
            assert!(!too_late(&format!("{change}\n            then later"), "can()"), "{change}");
        }
        for calm in [
            "when x == 0",
            "pick n from 0..1",
            "let (n, k) = (1, 2)",
            "assert x == 0",
            "for i in 0..1:\n                assert m[i] == 0",
            "if x == 0:\n                x = 1\n                then later",
            "match x:\n                case 0:\n                    x = 1\n                    stop\n                case _:\n                    when true",
        ] {
            assert!(!too_late(calm, "enabled Go"), "{calm}");
        }
        // The change of one round comes before the question of the next.
        let round = "for i in 0..1:\n                assert can()\n                m[i] = 1";
        assert!(too_late(round, "1"));
    }
}
