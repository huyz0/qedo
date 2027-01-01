//! Symmetry reduction: one state per class, the same verdicts, real traces,
//! and no reduction where the model tells copies apart.

use qedo_checker::explore::{self, Options};
use qedo_checker::ir::Model;
use qedo_checker::symmetry::{detect, Of, Symmetry};
use qedo_checker::value::Value;
use qedo_checker::{render, Verdict};
use std::collections::HashSet;
use std::sync::Arc;

const RING: &str = include_str!("../cases/ring_rotation.qed");
const CASE: &str = include_str!("../cases/symmetry.qed");
const NAMES: &str = include_str!("../cases/names_alike.qed");
const LOCALS: &str = include_str!("../cases/locals_hidden.qed");
const READERS: &str = include_str!("../../../qedo-core/tests/scenarios/readers_writers.qed");

const LOCK: &str = "model \"Broken lock\"

var holder: Client or none = none
var inside: set of Client = {}

actor Client count 4:
    var visits: 0..2 = 0
    process:
        loop:
            when holder == none or visits == 1
            holder = me
            inside = inside | {me}
            then enter
            inside = inside - {me}
            visits = (visits + 1) mod 2
            holder = none
            then leave

expect \"one inside\": always len(inside) <= 1
expect \"two can be inside\": possible len(inside) == 2
";

/// Copies that point at each other: alike one by one, told apart only by
/// how they are linked, so the order of look-alike copies matters.
const FRIENDS: &str = "model \"Friends\"

actor Client count 4:
    var friend: Client or none = none
    action Befriend:
        pick c from Client
        when friend == none and c != me
        friend = c
    action Stuck:
        when friend == me
        friend = none

expect \"no one befriends themselves\": always (all c in Client: c.friend != c)
";

/// Names in every kind of value, in a local of a process, and next to copies.
const PLACES: &str = "model \"Places\"

type Colour = red | green | blue
type Paint = Mix(a: Colour, b: Colour) | One(c: Colour) | nothing
type Pot = { inside: Colour or none, full: bool }

var pot: Pot = Pot { inside: none, full: false }
var can: Paint = nothing
var next: map Colour to (Colour or none) = map c in Colour: none
var row: list of Colour max 2 = []
var pair: (Colour, bool) = any

action Fill(c: Colour):
    when not pot.full
    pot = Pot { inside: c, full: true }
    can = One(c: c)

action Link(c: Colour, d: Colour):
    when c != d and next[c] == none and len(row) == 0
    next[c] = d

action Pour(c: Colour):
    when can == One(c: c) and c != pair[0]
    can = Mix(a: c, b: pair[0])
    row = [c, pair[0]]

actor Hand count 2:
    var holds: Colour or none = none
    process:
        pick c from Colour
        when pot.full
        then taken
        holds = pot.inside

expect \"never mixed\": always can == nothing or (some c in Colour: can == One(c: c))
expect \"a pair of links\": possible (count c in Colour: next[c] != none) == 2
expect \"both hold it\": possible (all h in Hand: h.holds != none and h.holds == pair[0])
";

fn model(src: &str) -> Model {
    let parsed = qedo_core::parse(src);
    assert!(!parsed.has_errors(), "{:?}", parsed.diagnostics);
    qedo_checker::compile::compile(src, &parsed.model)
        .expect("model compiles")
        .remove(0)
}

fn symmetry_of(m: &Model) -> Option<Symmetry> {
    let init = explore::initial_states(m).expect("initial states");
    detect(m, &init).symmetry
}

fn states(m: &Model) -> Vec<Vec<Value>> {
    let init = explore::initial_states(m).expect("initial states");
    let (ex, _) = explore::explore(m, init);
    (0..ex.graph.states.len() as u32)
        .map(|i| ex.graph.state(i).to_vec())
        .collect()
}

/// The reduced search keeps exactly one state of each class of the full one.
#[test]
fn one_state_is_kept_per_class() {
    for src in [CASE, READERS, LOCK, LOCALS, FRIENDS] {
        let mut m = model(src);
        let sym = symmetry_of(&m).expect("copies are interchangeable");
        let full = states(&m);
        let classes: HashSet<Vec<Value>> = full.iter().map(|s| sym.canon(&m, s.clone())).collect();
        m.symmetry = Some(Arc::new(sym));
        let reduced: HashSet<Vec<Value>> = states(&m).into_iter().collect();
        assert!(reduced.len() < full.len());
        assert_eq!(reduced, classes);
    }
}

/// With several groups, the states kept still stand for all states, and for no
/// others.
#[test]
fn the_states_kept_stand_for_all() {
    for (src, groups) in [(NAMES, 3), (PLACES, 2)] {
        let mut m = model(src);
        let sym = symmetry_of(&m).expect("something is interchangeable");
        assert_eq!(sym.groups.len(), groups);
        let full: HashSet<Vec<Value>> = states(&m).into_iter().collect();
        m.symmetry = Some(Arc::new(sym.clone()));
        let reduced = states(&m);
        // All states that are the same as this one, with other names.
        let same = |s: &Vec<Value>| {
            let mut all = vec![s.clone()];
            for (gi, group) in sym.groups.iter().enumerate() {
                let orders = orders(group.size);
                let of = |s: &Vec<Value>| orders.iter().map(|p| sym.permute(gi, s, p)).collect();
                all = all.iter().flat_map(|s| -> Vec<_> { of(s) }).collect();
            }
            all
        };
        let mut found = HashSet::new();
        for s in &reduced {
            // One state of each class here, though that is not so in every
            // model with several groups.
            assert!(!found.contains(s));
            found.extend(same(s));
        }
        assert!(found == full);
    }
}

/// Every order of `0..n`.
fn orders(n: u32) -> Vec<Vec<u32>> {
    if n == 0 {
        return vec![vec![]];
    }
    let mut out = Vec::new();
    for o in orders(n - 1) {
        for i in 0..n as usize {
            let mut x = o.clone();
            x.insert(i, n - 1);
            out.push(x);
        }
    }
    out
}

/// Every arrangement of a state has the same form, renaming copies is
/// undone by the inverse renaming, and a form is its own form.
#[test]
fn the_form_of_a_state_does_not_depend_on_its_arrangement() {
    for src in [CASE, LOCK, LOCALS, FRIENDS, NAMES, PLACES] {
        let m = model(src);
        let mut sym = symmetry_of(&m).expect("something is interchangeable");
        // With several groups, a form may have another form.
        sym.groups.truncate(1);
        let n = sym.groups[0].size;
        let all = orders(n);
        assert_eq!(all.len(), (1..=n as usize).product::<usize>());
        for s in states(&m) {
            let c = sym.canon(&m, s.clone());
            assert_eq!(sym.canon(&m, c.clone()), c);
            for p in &all {
                let t = sym.permute(0, &s, p);
                assert_eq!(sym.canon(&m, t.clone()), c);
                let mut inv = vec![0; p.len()];
                for (i, &x) in p.iter().enumerate() {
                    inv[x as usize] = i as u32;
                }
                assert_eq!(sym.permute(0, &t, &inv), s);
            }
        }
    }
}

/// Counts of steps are shared out between the copies, and add up to the
/// number of steps.
#[test]
fn fired_counts_add_up() {
    for src in [CASE, LOCK] {
        let r = &qedo_checker::check(src).unwrap()[0];
        let total: u64 = r.fired.iter().map(|(_, n)| n).sum();
        assert_eq!(total, r.steps as u64, "{:?}", r.fired);
        let client: Vec<u64> = r
            .fired
            .iter()
            .filter(|(u, _)| u.starts_with("Client["))
            .map(|(_, n)| *n)
            .collect();
        assert!(client.iter().all(|&n| n > 0));
        assert!(client.iter().max().unwrap() - client.iter().min().unwrap() <= 1);
    }
    // A step no copy takes stays at zero for every copy.
    let r = &qedo_checker::check(FRIENDS).unwrap()[0];
    let stuck: Vec<u64> = r
        .fired
        .iter()
        .filter(|(u, _)| u.ends_with(".Stuck"))
        .map(|(_, n)| *n)
        .collect();
    assert_eq!(stuck, vec![0; 4]);
    assert!(
        render(r).contains("Never happened: Client[1].Stuck"),
        "{}",
        render(r)
    );
}

#[test]
fn verdicts_are_the_same_with_and_without_symmetry() {
    for src in [CASE, READERS, LOCK, LOCALS, NAMES, PLACES, RING] {
        let with = &qedo_checker::check(src).unwrap()[0];
        let off = Options {
            symmetry: Some(false),
            ..Options::default()
        };
        let without = &qedo_checker::check_with(src, &off).unwrap()[0];
        assert!(with.states < without.states);
        let verdict = |r: &qedo_checker::Report| -> Vec<(String, u8, usize)> {
            r.results
                .iter()
                .map(|p| match &p.verdict {
                    Verdict::Holds => (p.name.clone(), 0, 0),
                    Verdict::Witnessed(t) => (p.name.clone(), 1, t.steps.len()),
                    Verdict::Fails(t) => (p.name.clone(), 2, t.steps.len()),
                    Verdict::Unknown(_) => (p.name.clone(), 3, 0),
                })
                .collect()
        };
        assert_eq!(verdict(with), verdict(without));
        assert!(render(with).contains("Note: symmetry: the "));
        assert!(!render(without).contains("Note: symmetry"));
    }
}

/// Traces found in the reduced space are replayed into real runs.
#[test]
fn traces_are_real_runs() {
    // An ignored variable may differ between the stored state and the run.
    let ticking = LOCK
        .replace(
            "            then enter\n",
            "            ticks = (ticks + 1) mod 4\n            then enter\n",
        )
        .replace("var inside", "var ticks: 0..3 = 0\nvar inside")
        + "\ncheck:\n    ignore ticks\n";
    for src in [LOCK.to_string(), ticking, NAMES.into(), PLACES.into()] {
        traces_replay(&src, 8);
    }
}

fn traces_replay(src: &str, min_steps: usize) {
    let r = &qedo_checker::check(src).unwrap()[0];
    assert!(r.model.symmetry.is_some());
    let m = &r.model;
    let mut checked = 0;
    for p in &r.results {
        let (Verdict::Fails(t) | Verdict::Witnessed(t)) = &p.verdict else {
            continue;
        };
        for w in t.steps.windows(2) {
            let u = w[1].unit.expect("a step") as usize;
            let next = qedo_checker::exec::successors(m, &w[0].state, u);
            assert!(next.iter().any(|o| matches!(
                o,
                qedo_checker::exec::Outcome::Next { state, events, .. }
                    if state.as_slice() == &*w[1].state && *events == w[1].events
            )));
            checked += 1;
        }
    }
    assert!(checked >= min_steps, "{checked}");
}

#[test]
fn reports_do_not_depend_on_the_number_of_workers() {
    for src in [CASE, LOCK, RING] {
        let one = render(&qedo_checker::check(src).unwrap()[0]);
        let four = Options {
            workers: 4,
            ..Options::default()
        };
        let many = render(&qedo_checker::check_with(src, &four).unwrap()[0]);
        assert_eq!(one, many);
    }
}

/// With many alike copies only sorting is used: still one state per
/// arrangement it reaches, and the same verdicts.
#[test]
fn many_copies_are_sorted() {
    let src = LOCK.replace("count 4", "count 7");
    let with = &qedo_checker::check(&src).unwrap()[0];
    let off = Options {
        symmetry: Some(false),
        ..Options::default()
    };
    let without = &qedo_checker::check_with(&src, &off).unwrap()[0];
    assert!(with.states * 100 < without.states);
    assert_eq!(
        with.results
            .iter()
            .map(|p| matches!(p.verdict, Verdict::Holds | Verdict::Witnessed(_)))
            .collect::<Vec<_>>(),
        without
            .results
            .iter()
            .map(|p| matches!(p.verdict, Verdict::Holds | Verdict::Witnessed(_)))
            .collect::<Vec<_>>()
    );
}

/// Things that tell copies apart turn the reduction off.
#[test]
fn copies_told_apart_are_not_reduced() {
    let base = "var holder: Client or none = none
var order: list of Client max 3 = []
var n: 0..3 = 0
var votes: map Client to 0..3 = map c in Client: 0
type Pt = { x: 0..3, y: 0..3 }
var pt: Pt = Pt { x: 0, y: 0 }
var inside: set of Client = {}

actor Client count 3:
    var v: 0..3 = 0
    action Go:
        when holder == none
        holder = me
";
    let cases = [
        "expect \"x\": always (Client[1].v == 0 or true)\n",
        "expect \"x\": always (all c in Client: c.id >= 1)\n",
        "expect \"x\": always (all c in Client: all d in Client: c < d or c == d or d < c)\n",
        "expect \"x\": always (holder == none or min(Client) == min(Client))\n",
        "expect \"x\": always len([c for c in Client]) == 3\n",
        "expect \"x\": always (holder == none or first(Client) != holder or true)\n",
        "expect \"x\": for each c in Client: always c.v <= 3\n",
        "expect \"x\": always (holder == none or holder != Client[2])\n",
        "action Line:\n    when len(order) == 0\n    for c in Client:\n        order = append(order, c)\n",
        "monitor \"m\":\n    var seen: 0..3 = 0\n    on Client[k].Go:\n        seen = 1\n",
        "expect \"x\": always (holder == none or max(holder, holder) == holder)\n",
        "expect \"x\": always len([c for c in inside]) <= 3\n",
        "expect \"x\": always (order[0] < order[0] or true)\n",
        "expect \"x\": always {0: c for c in Client}[0].v <= 3\n",
        "expect \"x\": always {c.v: c for c in Client}[0].v <= 3\n",
        "expect \"x\": always ((holder if n > 1 else none) < holder or true)\n",
        "expect \"x\": always (map c, d in Client: d) != {}\n",
        "actor Q count 2:\n    var w: 0..1 = 0\ndef low(q: Q or none) = q < holder\nexpect \"x\": always low(Q[1] if n == 0 else none) or true\n",
        "def low(p: Client or none) = p < holder\nexpect \"x\": always low(holder) or true\n",
    ];
    for extra in cases {
        let src = format!("{base}{extra}");
        let parsed = qedo_core::parse(&src);
        if parsed.has_errors() {
            panic!("{extra}: {:?}", parsed.diagnostics);
        }
        let ms = match qedo_checker::compile::compile(&src, &parsed.model) {
            Ok(ms) => ms,
            Err(d) => panic!("{extra}: {d:?}"),
        };
        assert!(symmetry_of(&ms[0]).is_none(), "{extra}");
    }
    // Comparing with numbers, or over numbers, is fine.
    let fine = [
        "expect \"x\": always (all c in Client: c.v < 3 or c.v == 3)\n",
        "expect \"x\": always (all i in 1..3: i < 4)\n",
        "expect \"x\": always {c: c.v for c in Client} != votes or n == 0\n",
        "expect \"x\": always {i mod 2: i for i in 1..3}[1] == 3\n",
        "expect \"x\": always max(n, 1) >= 1\n",
        "expect \"x\": always (holder == none or holder in Client)\n",
        "expect \"x\": always (all i in 1..3: all j in 1..3: i < j or i >= j)\n",
        "expect \"x\": always (all c in Client: c.v + 1 > 0 and c.v * 2 >= 0 and 3 - c.v >= 0 and -c.v <= 0)\n",
        "expect \"x\": always (len(order) < 4 and abs(n) < 4 and votes[holder] < 4 or holder == none)\n",
        "expect \"x\": always (pt.x <= pt.y or pt.x > pt.y)\n",
        "expect \"x\": always ((n if n > 1 else 0) < 4)\n",
        "expect \"x\": always (was n < 4 and (not (n > 3)) < true)\n",
        "expect \"x\": always (n + 0 < 4)\n",
        "monitor \"m\":\n    var seen: 0..3 = 0\n    on Client sends x:\n        seen = 1\n",
    ];
    for extra in fine {
        let m = model(&format!("{base}{extra}"));
        assert!(symmetry_of(&m).is_some(), "{extra}");
    }
}

/// Initial states that single out a copy turn the reduction off.
#[test]
fn initial_states_must_be_alike_for_every_copy() {
    let m = model(LOCK);
    let init = explore::initial_states(&m).expect("initial states");
    let holder = m
        .slots
        .iter()
        .position(|s| s.name == "holder")
        .expect("a holder slot");
    // Copy 2 is moved by swapping copies 1 and 2; copy 3 only by rotating.
    for c in [1, 2] {
        let mut init = init.clone();
        init[0][holder] = Value::Actor(0, c);
        assert!(detect(&m, &init).symmetry.is_none());
    }
    assert!(detect(&m, &init).symmetry.is_some());
}

/// Liveness keeps every state, and says why.
#[test]
fn properties_about_runs_turn_it_off() {
    let src = format!("{LOCK}expect \"someone enters\": eventually len(inside) == 1\n");
    let r = &qedo_checker::check(&src).unwrap()[0];
    let text = render(r);
    assert!(text.contains("symmetry reduction was not used"), "{text}");
    let off = Options {
        symmetry: Some(false),
        ..Options::default()
    };
    assert_eq!(
        r.states,
        qedo_checker::check_with(&src, &off).unwrap()[0].states
    );
}

/// A runtime error is reported for a copy that hits it in the real run.
#[test]
fn runtime_errors_name_a_copy_that_hits_them() {
    let src = "model \"Crash\"

actor Client count 3:
    var friend: Client or none = none
    var v: 0..3 = 0
    action Befriend:
        pick c from Client
        when friend == none and c != me
        friend = c
    action Divide:
        when friend != none and friend.friend != none
        v = 3 / (v - v)
";
    let r = &qedo_checker::check(src).unwrap()[0];
    assert!(render(r).contains("Note: symmetry: the copies"));
    let p = r.result("no runtime errors").expect("a result");
    let Verdict::Fails(t) = &p.verdict else {
        panic!("{:?}", p.verdict)
    };
    let failure = t.failure.as_deref().expect("a message");
    let unit = r
        .model
        .units
        .iter()
        .position(|u| failure.starts_with(&format!("{} tried", u.name)))
        .expect("a unit named");
    let last = &t.steps.last().unwrap().state;
    assert!(qedo_checker::exec::successors(&r.model, last, unit)
        .iter()
        .any(|o| matches!(o, qedo_checker::exec::Outcome::Error(_))));
    traces_replay(src, 2);
}

/// A copy taken out of a message is as good a name for a queue as `me`.
#[test]
fn queues_of_copies_from_messages() {
    let src = |act: &str| {
        format!(
            "type Note = Num(n: 0..3) | Tell(who: Client)\nchannel net: Note max 1\n\
             channel box per Client: Note max 1\nvar got: Note or none = none\n\
             var last: Note = Num(n: 0)\nvar mix: bool or Note or none = true\nactor Client count 3:\n    action Ask:\n\
             \x20       when got == none\n        got = Tell(who: me)\n        last = Tell(who: me)\n        mix = last\n\
             action Answer:\n    match {act}\n        case _:\n            got = none\n\
             expect \"x\": always len(net) == 0\n"
        )
    };
    for act in [
        "last:\n        case Tell(who: c):\n            send Num(n: 1) on box[c]",
        "got:\n        case Tell(who: c):\n            send Num(n: 1) on box[c]",
        "mix:\n        case Tell(who: c):\n            send Num(n: 1) on box[c]",
    ] {
        assert!(symmetry_of(&model(&src(act))).is_some(), "{act}");
    }
    for of in ["last", "mix"] {
        let act =
            format!("{of}:\n        case Num(n: i):\n            send Num(n: 1) on box[i + 1]");
        assert!(symmetry_of(&model(&src(&act))).is_none(), "{of}");
    }
}

/// Two real steps can be one step of the reduced graph, here `Give` to the
/// holder and to another client. A rule can fail at one of them only.
#[test]
fn rules_about_steps_look_at_every_real_step() {
    let head = "var holder: Client or none = none
var times: 0..2 = 0
actor Client count 3
action Give(to: Client):
    when times < 2
    times += 1
    holder = to
done when true
";
    let first = "    0. initial state: holder = none, times = 0\n    \
                 1. Give: holder = Client[1], times = 1\n    ";
    let (same, other) = (
        "2. Give: times = 2\n",
        "2. Give: holder = Client[2], times = 2\n",
    );
    let long = "times == 0 or was holder == none";
    let error = "1 / (times - 2) == 0";
    for (rule, last, why) in [
        (
            format!("always ({long} or holder == was holder)"),
            other,
            None,
        ),
        (
            format!("always ({long} or holder != was holder)"),
            same,
            None,
        ),
        (
            "possible was holder != none and holder != was holder".into(),
            other,
            None,
        ),
        (
            "possible times == 2 and holder == was holder".into(),
            same,
            None,
        ),
        (
            format!("always ({long} or holder == was holder or {error})"),
            other,
            Some("zero"),
        ),
        (
            format!("always ({long} or holder != was holder or {error})"),
            same,
            Some("zero"),
        ),
        (
            format!("always ({long} or (holder != was holder and {error}))"),
            same,
            None,
        ),
        (
            format!("always ({long} or (holder == was holder and {error}))"),
            same,
            Some("zero"),
        ),
    ] {
        let src = format!("{head}expect \"rule\": {rule}\n");
        let [on, off] = ["", "check:\n    symmetry off\n"].map(|check| {
            let src = format!("{src}{check}");
            render(&qedo_checker::check(&src).unwrap()[0])
        });
        assert!(on.contains("were checked once"), "{on}");
        assert!(on.contains(&format!("{first}{last}")), "{rule}: {on}");
        assert!(why.is_none_or(|why| on.contains(why)), "{rule}: {on}");
        let result = |text: &str| text.lines().nth(1).unwrap().to_string();
        assert_eq!(result(&on), result(&off), "{rule}");
    }
}

/// At the last step, some choices of `to` break the rule, and the others make
/// an error in it. The run shows a step that does what was found.
#[test]
fn the_last_step_does_what_was_found() {
    let model = |to: &str, broken: &str| {
        format!(
            "var holder: Client or none = none
var times: 0..3 = 0
actor Client count 3
action Give(to: Client):
    when times < 3 and (times != 1 or to != holder)
    times += 1
    holder = to
done when true
expect \"rule\": always (times < 3 or (holder {to} was holder and {broken}))
"
        )
    };
    let error = "1 / (times - 3) == 0";
    for to in ["!=", "=="] {
        let src = model(to, error);
        let text = render(&qedo_checker::check(&src).unwrap()[0]);
        let run = "1. Give: holder = Client[1], times = 1\n    \
                     2. Give: holder = Client[2], times = 2\n    \
                     3. Give: times = 3\n";
        assert!(text.contains(run), "{text}");
        assert_eq!(text.contains("zero"), to == "==", "{text}");
    }
}

/// Where the state of the graph depends on the names of the copies, a run must
/// still take real steps.
#[test]
fn runs_through_states_with_other_names() {
    let holds = "expect \"rule\": never ";
    // Two groups that refer to each other.
    let servers = format!(
        "actor Server count 3
actor Client count 2:
    var now: Server or none = none
    var before: Server or none = none
    action Move(to: Server):
        before = now
        now = to
done when true
{holds}(some c, d in Client where c != d: c.before != none and c.before == d.before and c.now != d.now)
"
    );
    // More orders of the copies than are tried.
    let peers = format!(
        "var n: 0..2 = 0
actor P count 8:
    var peer: P or none = none
    action Join(q: P):
        when n < 2 and peer == none and q != me
        n += 1
        peer = q
done when true
{holds}(some p, q in P where p != q: p.peer != none and q.peer != none and p.peer != q.peer and p.peer.peer == none and q.peer.peer == none)
"
    );
    // The same where a limit on steps lets nothing follow the last step.
    let limited = |src: &str, step: &str| {
        let (_, rule) = src.split_once(holds).unwrap();
        let limit = format!(
            "explore only where not (last step is {step} and {})",
            rule.trim()
        );
        format!("{src}check:\n    {limit}\n")
    };
    let few = limited(&servers, "Client.Move");
    let many = limited(&peers, "P.Join");
    for (src, steps) in [(servers, 4), (peers, 2), (few, 4), (many, 2)] {
        traces_replay(&src, steps);
        let result = |src: &str| {
            let text = render(&qedo_checker::check(src).unwrap()[0]);
            text.lines().nth(1).unwrap().to_string()
        };
        assert_eq!(
            result(&src),
            result(&match src.contains("check:\n") {
                true => format!("{src}    symmetry off\n"),
                false => format!("{src}check:\n    symmetry off\n"),
            })
        );
    }
    // Where a rule does not say which step is the last one.
    let stuck = "actor Server count 3
actor Client count 2:
    var now: Server or none = none
    var before: Server or none = none
    action Move(to: Server):
        when not over()
        before = now
        now = to
def over() = (some c, d in Client where c != d: c.before != none and c.before == d.before and c.now != d.now)
done when not over()
";
    traces_replay(stuck, 4);
    let results = &qedo_checker::check(stuck).unwrap()[0];
    let stuck = results.results.iter().find(|r| r.name == "no deadlock");
    let Verdict::Fails(t) = &stuck.unwrap().verdict else {
        panic!("a deadlock")
    };
    let m = &results.model;
    let last = &t.steps.last().unwrap().state;
    let next = (0..m.units.len()).map(|u| qedo_checker::exec::successors(m, last, u));
    assert_eq!(next.flatten().count(), 0);
}

/// Copies that are keys of a map look the same whatever their numbers are.
#[test]
fn keys_of_maps() {
    let src = "var state: map Worker to 0..1 = map w in Worker: 0
var last: Worker or none = none
actor Worker count 3:
    action Work:
        when state[me] == 0
        state[me] = 1
        last = me
done when true
expect \"one at a time\": always (count w in Worker: state[w] == 1) <= 1
";
    traces_replay(src, 2);
    let text = render(&qedo_checker::check(src).unwrap()[0]);
    assert!(text.contains("4 reachable states"), "{text}");
}

/// `ignore` leaves the values of a variable out of the states of the graph, but
/// a run shows those that it really has.
#[test]
fn runs_show_ignored_variables() {
    let src = "var n: 0..2 = 0
var history: list of 0..2 max 3 = []
action Up:
    when n < 2
    n += 1
    history = append(history, n)
action Reset:
    when n == 2
    n = 0
    history = [0]
done when true
expect \"no reset\": never (n < was n)
check:
    ignore history
";
    let text = render(&qedo_checker::check(src).unwrap()[0]);
    let run = "2. Up: n = 2, history = [1, 2]\n    3. Reset: n = 0, history = [0]\n";
    assert!(text.contains(run), "{text}");
}

/// Two actions can lead to the same state. The run shows the one that the rule
/// is about, and the real values in a run that repeats forever too.
#[test]
fn runs_with_ignored_variables_keep_their_actions() {
    let src = "var stock: 0..2 = 2
var history: list of 0..2 max 3 = []
actor Client count 2:
    action Buy:
        when stock > 0
        stock -= 1
        history = append(history, 1)
    action Steal:
        when stock > 0
        stock -= 1
        history = append(history, 2)
done when true
scenario \"steal then buy\": Client[2].Steal then Client[1].Buy
expect \"never steal twice\": never (Client[1].Steal then Client[2].Steal)
check:
    ignore history
";
    let text = render(&qedo_checker::check(src).unwrap()[0]);
    let runs = [
        "1. Client[2].Steal: stock = 1, history = [2]\n    \
         2. Client[1].Buy: stock = 0, history = [2, 1]\n",
        "1. Client[1].Steal: stock = 1, history = [2]\n    \
         2. Client[2].Steal: stock = 0, history = [2, 2]\n    the pattern is complete here\n",
    ];
    for run in runs {
        assert!(text.contains(run), "{run}\n{text}");
    }
    let src = "var n: 0..3 = 0
var history: list of 0..3 max 2 = []
action One:
    when n == 0
    n = 1
    history = append(history, 1)
action Two:
    when n == 0
    n = 2
    history = append(history, 2)
action Three:
    when n == 1 or n == 2
    n = 3
    history = append(history, 3)
done when true
expect \"back\": n == 2 leads to n == 0
check:
    ignore history
";
    let report = &qedo_checker::check(src).unwrap()[0];
    let text = render(report);
    let run = "1. Two: n = 2, history = [2]\n    2. Three: n = 3, history = [2, 3]\n    \
               3. nothing more happens (the run stays here) (back to step 2";
    assert!(text.contains(run), "{text}");
    let Verdict::Fails(t) = &report.results[0].verdict else {
        panic!("{text}");
    };
    assert_eq!(t.steps[2].state, t.steps[3].state);
}

/// What an ignored variable holds does not make states different, also if it
/// holds copies.
#[test]
fn copies_in_ignored_variables() {
    let src = "var log: map A to (A or none) = map i in A: none
var h: A or none = none
actor A count 3:
    action Go:
        h = me
    action Note(a: A):
        log[a] = me
done when true
check:
    ignore log
";
    let text = render(&qedo_checker::check(src).unwrap()[0]);
    assert!(text.contains("2 reachable states"), "{text}");
}

/// With its real values, an ignored variable can make a step an error.
#[test]
fn runs_that_ignored_variables_do_not_allow() {
    let src = "var n: 0..1 = 0
var h: list of 0..1 max 3 = []
action Up:
    when n == 0
    n = 1
    h = append(h, 1)
action Down:
    when n == 1
    n = 0
    h = append(h, 0)
expect \"rule\": never (Up then Down then Up then Down)
check:
    ignore h
";
    let text = render(&qedo_checker::check(src).unwrap()[0]);
    let note = "Note: `ignore`: the run shown for \"rule\" leaves out what happens to the ignored \
                variables, and step 4 is not possible with their values: `h` would become \
                [1, 0, 1, 0]; its type is list of 0..1 max 3. Without `ignore`, the result may be \
                another one.\n";
    assert!(text.contains(note), "{text}");
    // `int in` ends only the search.
    let src = "var n: 0..1 = 0
var h: int = 0
action Go:
    n = 1 - n
    h += 1
expect \"rule\": never (Go then Go then Go)
check:
    ignore h
    int in 0..2
";
    let text = render(&qedo_checker::check(src).unwrap()[0]);
    assert!(text.contains("    3. Go: n = 1, h = 3\n"), "{text}");
    assert!(!text.contains("Note: `ignore`"), "{text}");
}

/// A run that is shown to repeat forever can do so with its real values.
#[test]
fn runs_that_repeat_with_ignored_variables() {
    let model = |var: &str, step: &str, more: &str| {
        let src = format!(
            "var n: 0..1 = 0
var done: bool = false
{var}
action Up:
    when n == 0
    n = 1
    {step}
action Down:
    when n == 1
    n = 0
action Win:
    when n == 1
    done = true
expect \"wins\": eventually done
check:
    ignore h
{more}"
        );
        render(&qedo_checker::check(&src).unwrap()[0])
    };
    let run = "\"wins\" fails after 2 steps (a run that repeats forever)";
    let note = "the run shown for \"wins\" leaves out what happens to the ignored variables, and \
                it cannot repeat forever with their values";
    let text = model("var h: list of 0..1 max 2 = []", "h = append(h, 1)", "");
    let why = format!("{note}: `h` would become [1, 1, 1]; its type is list of 0..1 max 2. ");
    assert!(text.contains(run) && text.contains(&why), "{text}");
    // Each round leads to 2, but no run is at 2 more than once.
    let text = model("var h: 0..3 = 0", "pick p from 1..2\n    h += p", "");
    assert!(text.contains(run) && text.contains(note), "{text}");
    // Only a run that stops counting can go on.
    let text = model("var h: 0..3 = 0", "pick p from 0..1\n    h += 1 - p", "");
    assert!(text.contains(run) && !text.contains(note), "{text}");
    // Only the second choice can go on, which takes three rounds to tell.
    let step = "pick p from 0..1\n    h = 2 if h in {1, 2} else h + (9 if p == 0 else 1)";
    let text = model("var h: 0..9 = 0", step, "");
    assert!(
        text.contains("    1. Up: n = 1, h = 1\n") && !text.contains(note),
        "{text}"
    );
    // `int in` ends only the search, so this has no end.
    let text = model("var h: int = 0", "h += 1", "    int in 0..5\n");
    assert!(text.contains(run) && !text.contains(note), "{text}");
    // Round and round, or the same from some round on.
    for step in ["h = (h + 1) mod 6", "h = max(h, 3)", "h = min(h + 2, 5)"] {
        let text = model("var h: 0..9 = 0", step, "");
        assert!(
            text.contains(run) && !text.contains("Note: `ignore`"),
            "{text}"
        );
    }
}

/// Which step was taken shows only later, if it changed no other variable.
#[test]
fn runs_that_need_another_choice() {
    let model = |choice: &str| {
        let src = format!(
            "var busy: bool = false
var log: list of 0..1 max 3 = []
action Start(quiet: bool):
    when not busy
    busy = true
    if {choice}:
        log = append(log, 1)
action Stop:
    when busy
    busy = false
    log = append(log, 0)
expect \"rule\": never (Start then Stop then Start then Stop)
check:
    ignore log
"
        );
        render(&qedo_checker::check(&src).unwrap()[0])
    };
    let runs = [
        ("quiet", ["", "[0]", "", "[0, 0]"]),
        ("not quiet", ["[1]", "[1, 0]", "", "[1, 0, 0]"]),
    ];
    for (choice, logs) in runs {
        let text = model(choice);
        for (i, log) in logs.iter().enumerate() {
            let (name, busy) = [("Start", true), ("Stop", false)][i % 2];
            let log = if log.is_empty() {
                "".into()
            } else {
                format!(", log = {log}")
            };
            let step = format!("    {}. {name}: busy = {busy}{log}\n", i + 1);
            assert!(text.contains(&step), "{text}");
        }
        assert!(!text.contains("Note: `ignore`"), "{text}");
    }
    let text = model("true");
    assert!(
        text.contains("step 4 is not possible with their values: `log` would"),
        "{text}"
    );
}

/// The reason is about the step that is shown.
#[test]
fn reasons_with_several_choices() {
    let src = "var n: 0..3 = 0
var h: list of 0..9 max 1 = []
action Up(p: 1..3):
    when n == 0
    n = p
    h = append(h, p)
action Down:
    when n > 0
    n = 0
expect \"rule\": never ([n == 1] then Down then [n == 3])
check:
    ignore h
";
    let text = render(&qedo_checker::check(src).unwrap()[0]);
    assert!(
        text.contains("step 3 is not possible with their values. "),
        "{text}"
    );
    let text = render(&qedo_checker::check(&src.replace("max 1", "max 3")).unwrap()[0]);
    assert!(text.contains("    3. Up: n = 3, h = [1, 3]\n"), "{text}");
}

/// There can be too many real runs to try all.
#[test]
fn runs_with_very_many_choices() {
    let src = "var n: 0..1 = 0
var h: 0..9999 = 0
action Go(p: 1..9):
    n = 1 - n
    h = 10 * h + p
expect \"rule\": never (Go then Go then Go then Go then Go)
check:
    ignore h
";
    let text = render(&qedo_checker::check(src).unwrap()[0]);
    let note = "step 5 is not possible with those of their values that were tried. ";
    assert!(text.contains(note), "{text}");
}

/// The last step breaks the rule, also where the rule reads what is ignored.
#[test]
fn last_steps_with_ignored_variables() {
    let src = "var n: 0..1 = 0
var h: 0..1 = 0
action Go(p: 0..1):
    n = 1
    h = p
expect \"rule\": always h == was h
check:
    ignore h
";
    let text = render(&qedo_checker::check(src).unwrap()[0]);
    assert!(text.contains("    1. Go: n = 1, h = 1\n"), "{text}");
}

/// The search takes initial states that differ only in ignored variables for
/// one, but a real run can need another one of them.
#[test]
fn runs_from_other_initial_states() {
    let src = "var n: 0..1 = 0
var budget: 0..3 = any of [1, 3]
action Up:
    when n == 0
    n = 1
action Down:
    when n == 1
    n = 0
    budget -= 1
expect \"rule\": never (Down then Down)
check:
    ignore budget
";
    let text = render(&qedo_checker::check(src).unwrap()[0]);
    assert!(
        text.contains("    0. initial state: n = 0, budget = 3\n"),
        "{text}"
    );
    assert!(text.contains("    4. Down: n = 0, budget = 1\n"), "{text}");
    assert!(!text.contains("Note: `ignore`"), "{text}");
}

/// Values that grow without end take neither all memory nor much time.
#[test]
fn ignored_variables_that_grow() {
    let start = std::time::Instant::now();
    let src = "type Who = ana | ben
var turn: Who = ana
var served: set of int = {}
var cost: int = 0
action Serve(who: Who, c: 0..2):
    turn = who
    served = served | {len(served) + 1}
    cost += c
expect \"rule\": always eventually turn == ben
check:
    ignore served
    ignore cost
";
    let text = render(&qedo_checker::check(src).unwrap()[0]);
    assert!(text.contains("\"rule\" fails after"), "{text}");
    assert!(!text.contains("Note: `ignore`"), "{text}");
    assert!(start.elapsed().as_secs() < 30);
}

/// Too many choices for all of them do not keep a run from being found.
#[test]
fn ignored_variables_with_ever_more_values() {
    let src = "var busy: bool = false
var n: 0..60 = 0
var log: list of 0..1 max 3 = []
var more: list of 0..1 max 60 = []
action Start(quiet: bool):
    when not busy and n == 0
    busy = true
    if not quiet:
        log = append(log, 1)
action Stop:
    when busy
    busy = false
    log = append(log, 0)
action Grow(c: 0..1):
    when not busy and n < 60
    n += 1
    more = append(more, c)
expect \"rule\": never (Start then Stop then Start then Stop then [n == 60])
check:
    ignore log
    ignore more
    deadlock off
";
    let text = render(&qedo_checker::check(src).unwrap()[0]);
    assert!(
        text.contains("    4. Stop: busy = false, log = [1, 0, 0]\n"),
        "{text}"
    );
    assert!(text.contains("    64. Grow: n = 60, more = "), "{text}");
    assert!(!text.contains("Note: `ignore`"), "{text}");
}

/// Not all choices are followed if their values get large.
#[test]
fn ignored_variables_with_many_long_values() {
    let src = "var busy: bool = false
var n: 0..60 = 0
var log: list of 0..1 max 62 = []
action Start:
    when not busy and n == 0
    busy = true
    log = append(log, 0)
action Stop:
    when busy
    busy = false
    log = append(log, 0)
action Grow(c: 0..1):
    when not busy and n < 60
    n += 1
    log = append(log, c if n < 8 else 0)
expect \"rule\": never (Start then Stop then Start then Stop then [n == 60])
check:
    ignore log
    deadlock off
";
    let text = render(&qedo_checker::check(src).unwrap()[0]);
    let note = "step 63 is not possible with those of their values that were tried. ";
    assert!(text.contains(note), "{text}");
}

/// The reason in a note is no page of values.
#[test]
fn long_reasons_are_left_out() {
    for (max, shown) in [(30, true), (300, false)] {
        let src = format!(
            "var n: 0..1 = 0
var log: list of int max {max} = []
action Go:
    n = 1 - n
    log = append(log, n)
expect \"rule\": eventually always n == 0
check:
    ignore log
"
        );
        let text = render(&qedo_checker::check(&src).unwrap()[0]);
        assert!(
            text.contains("it cannot repeat forever with their values"),
            "{text}"
        );
        assert_eq!(text.contains("`log` would become"), shown, "{text}");
    }
}

/// Choices that no step takes make no values, but take time.
#[test]
fn ignored_variables_with_many_choices_to_try() {
    let start = std::time::Instant::now();
    let src = "var n: 0..9 = 0
var turns: int = 0
action Go:
    pick a from 0..300
    pick b from 0..300
    when a == 300 and b == 300
    n = (n + 1) mod 10
    turns += 1
expect \"rule\": eventually always n == 5
check:
    ignore turns
    int in 0..20
";
    let text = render(&qedo_checker::check(src).unwrap()[0]);
    assert!(text.contains("\"rule\" fails after 10 steps"), "{text}");
    assert!(!text.contains("Note: `ignore`"), "{text}");
    assert!(start.elapsed().as_secs() < 60);
}

/// Weights that name a copy matter only to a simulation.
#[test]
fn weights_of_a_copy() {
    let src = "actor N count 3:\n    var x: 0..1 = 0\naction Go:\n    pick n from N weighted {N[1]: 5}\n    n.x = 1\ncheck:\n    deadlock off\n";
    let reduced = |src: &str| {
        qedo_checker::check(src).unwrap()[0]
            .model
            .symmetry
            .is_some()
    };
    assert!(reduced(src));
    let simulated = format!("{src}    engine simulate\n");
    assert!(!reduced(&simulated));
    assert!(reduced(&simulated.replace(" weighted {N[1]: 5}", "")));
}

/// The order in which a map with more than one `for` is made decides only which
/// of several values a key gets.
#[test]
fn maps_with_more_than_one_for() {
    let reduced = |map: &str| {
        let src = format!(
            "actor P count 3:\n    var s: 0..1 = 0\n    action Go:\n        s = 1 - s\n\
             expect \"r\": always len({map}) >= 0\n"
        );
        symmetry_of(&model(&src)).is_some()
    };
    for (map, kept) in [
        ("{(a, b): a.s for a in P for b in P}", true),
        (
            "{(b, a): a.s for a in P if a.s == 0 for b in P if b != a}",
            true,
        ),
        ("{(a, 0, b, c): a.s for a in P for b in P for c in P}", true),
        ("{(a, b, c): c.s for a, b in P for c in P}", true),
        ("{(a, b): a.s for a, b in P}", true),
        ("{(a, i): a.s for a in P for i in 0..1}", true),
        ("{a: b.s for a in P for b in P}", false),
        ("{(b, b): a.s for a in P for b in P}", false),
        ("{(a, a): b.s for a, b in P}", false),
        ("{(a, b): c.s for a in P for b in P for c in P}", false),
        ("{(a, c): b.s for a, b in P for c in P}", false),
        ("{(a, a): 0 for a in P for a in P}", false),
        ("[a.s for a in P for i in 0..1]", false),
        ("{(a, b) for a in P for b in P}", true),
    ] {
        assert_eq!(reduced(map), kept, "{map}");
    }
}

/// The groups of names that are alike in a model.
fn names_alike(src: &str) -> Vec<Vec<String>> {
    let m = model(src);
    let groups = symmetry_of(&m).map_or(vec![], |sym| sym.groups);
    let names = groups.iter().filter_map(|g| match &g.of {
        Of::Names(all) => Some(all.iter().map(|s| m.syms.name(*s).to_string()).collect()),
        Of::Copies(_) => None,
    });
    names.collect()
}

/// Whatever tells names apart, in all the places where names can stand.
#[test]
fn names_told_apart_are_not_alike() {
    let base = "type V = a | b | c
type U = Got(v: V) | nothing | nil
var x: V or none = none
var u: U = nothing
var s: set of V = {}
var l: list of V max 3 = []
var m: map V to 0..3 = map v in V: 0
var n: 0..3 = 0
action Set(v: V):
    x = v
";
    let all = || vec![vec!["a", "b", "c"], vec!["nothing", "nil"]];
    let without = |gone: &str| {
        let mut all = all();
        all.iter_mut().for_each(|g| g.retain(|name| *name != gone));
        all.retain(|g| g.len() > 1);
        all
    };
    assert_eq!(names_alike(base), without("nothing"));
    // From here on, `u` starts with either.
    let base = base.replace("var u: U = nothing", "var u: U = any of {nothing, nil}");
    assert_eq!(names_alike(&base), all());
    let of_v = || without("nil");
    let of_u = || all()[1..].to_vec();
    let cases = [
        // One name.
        ("expect \"x\": always x != a or true", without("a")),
        ("expect \"x\": always x in {c, none} or true", without("c")),
        ("action T:\n    when u == nil\n    n = 1", of_v()),
        ("action T:\n    match u:\n        case nil:\n            n = 1\n        case _:\n            n = 2", of_v()),
        ("action T:\n    match u:\n        case Got(v: b):\n            n = 1\n        case _:\n            n = 2", without("b")),
        ("action T:\n    match u:\n        case Got(v: v):\n            x = v\n        case _:\n            n = 2", all()),
        ("var y: V = c", without("c")),
        ("var y: V = any of {a, b}", without("c")),
        ("const K = {a, b}\nvar y: set of K = {}", without("c")),
        ("const K = {{a, b}, {a, c}, {b, c}}\nvar y: set of K = {}", all()),
        ("const K = {{a, b}, {b, c}}\nvar y: set of K = {}", without("b")),
        ("expect \"x\": always s in {{}, {a, b, c}} or true", all()),
        ("expect \"x\": always (x, x) in {(a, a), (b, b), (c, c)} or true", all()),
        ("expect \"x\": always (x, x) in {(a, a), (b, c), (c, b)} or true", without("a")),
        ("expect \"x\": always l in {[a, a], [b, b], [c, c]} or true", all()),
        ("expect \"x\": always l in {[a, b], [b, a], [c, c]} or true", without("c")),
        ("expect \"x\": always m in {{a: 1}, {b: 1}, {c: 1}} or true", all()),
        ("const K = [a, b]\nvar y: set of V = {k for k in K}", of_u()),
        ("const K = {a: b, b: c, c: a}\nvar y: V or none = none\naction T:\n    y = K[x] if x != none else none", of_u()),
        ("const K = {a: a, b: b, c: c}\nvar y: V or none = none\naction T:\n    y = K[x] if x != none else none", all()),
        ("channel ch: U max 1\nactor R:\n    on nil from ch:\n        n = 1", of_v()),
        ("channel ch: U max 1\nactor R:\n    on Got(v: v) from ch:\n        x = v\n    ignore nil", of_v()),
        ("channel ch: U max 1\naction T:\n    send Got(v: a) on ch", without("a")),
        ("channel ch: U max 1\nactor R:\n    action T:\n        send Got(v: x if x != none else l[0]) on ch\nmonitor \"m\":\n    var k: 0..1 = 0\n    on R sends nil:\n        k = 1", of_v()),
        ("channel ch: U max 1\nactor R:\n    action T:\n        send Got(v: x if x != none else l[0]) on ch\nexpect \"x\": always not (last step is R sends Got(v: b)) or true", without("b")),
        ("actor R in V:\n    var k: 0..1 = 0", of_u()),
        ("assume x != a or true", without("a")),
        ("done when x == a", without("a")),
        ("check:\n    explore only where x != a or true", without("a")),
        ("view:\n    state when x == a as colour \"red\"\n    group G = x == b\n    group X = x", all()),
        ("expect \"x\": for each v in V: always x != v or true", of_u()),
        // Their order.
        ("expect \"x\": always (x == none or x < x) or true", of_u()),
        ("expect \"x\": always (x == none or x < 3) or true", all()),
        ("expect \"x\": always max(x, x) == x", of_u()),
        ("expect \"x\": always max(n, 1) == n or true", all()),
        ("expect \"x\": always first(V) in V", of_u()),
        ("expect \"x\": always len(l) == 0 or first(l) in V", all()),
        ("expect \"x\": always len(values(map v in V: v)) == 3", vec![]),
        ("expect \"x\": always len([v for v in V]) == 3", of_u()),
        ("expect \"x\": always (choose v in V: true) in V", of_u()),
        ("expect \"x\": always {0: v for v in V}[0] in V", of_u()),
        ("expect \"x\": always (map v, w in V: w) != {}", of_u()),
        ("expect \"x\": always (map v in V: v) != {}", all()),
        ("def two(d: set of V) = some v, w in d: v < w\nexpect \"x\": always two(s) or true", of_u()),
        ("expect \"x\": always (all v, w in {1, a, b, c}: v < w) or true", of_u()),
        ("expect \"x\": always {v: 0 for v in V} == m or true", all()),
        ("expect \"x\": always (fold t from none for v in V: v) != none", of_u()),
        ("action T:\n    for v in V:\n        x = v", of_u()),
        ("action T:\n    for i in 1..3:\n        n = i", all()),
        ("expect \"x\": conserved x", of_u()),
        ("expect \"x\": conserved len(s)", all()),
        ("def low(p: V or none, q: V or none) = p < q\nexpect \"x\": always low(x, x) or true", of_u()),
        ("def low(p: V or none) = p < x\nexpect \"x\": always low(none) or true", all()),
        // A definition counts for the values that it is called with.
        ("def low(p: V or none) = p < x\nexpect \"x\": always low(x) or true", of_u()),
        ("def low(p: int, q: int) = p < q\nexpect \"x\": always low(n, 3) or true", all()),
        ("def low(p: int, q: int) = p < q", all()),
        ("def is_a(p: V or none) = p == a", all()),
        ("def is_a(p: V or none) = p == a\nexpect \"x\": always is_a(x) or true", without("a")),
        ("def is_a(p: V or none) = p == a\ndef by(p: V or none) = is_a(p)\naction T:\n    when by(x)\n    n = 1", without("a")),
        ("def one(p: V or none) = if_any(p)\ndef if_any(p: V or none) = p in s\nexpect \"x\": always one(x) or true", all()),
        ("def head(q: list of V) = q[0]\nexpect \"x\": always len(l) == 0 or head(l) in V", all()),
        ("def count(p: int, q: set of V) = 0 if q == {} else p + count(p, q - {first(q)})\nexpect \"x\": always count(1, s) >= 0", of_u()),
        ("def down(p: int) = 0 if p < 1 else down(p - 1)\nexpect \"x\": always down(n) == 0", all()),
        ("def deep(p: int, k: int) = 0 if k < 1 else deep((p, p), k - 1)\nexpect \"x\": always deep(n, n) == 0", all()),
        ("def deep(p: V, k: int) = 0 if k < 1 else deep((p, p), k - 1)\nexpect \"x\": always deep(a, n) == 0", without("a")),
        ("def deep(p: set of V, k: int) = 0 if k < 1 else deep([p, p], k - 1)\nexpect \"x\": always deep({a, b}, n) == 0", without("c")),
        // An empty set or list, and other values that are no names, are not numbers.
        ("def next_of(p: set of V, q: set of V) = first(p - q)\nexpect \"x\": always next_of(V, {}) != x or true", of_u()),
        ("def next_of(p: set of V, q: V) = first(p - {q})\nexpect \"x\": always next_of(V, none) != x or true", of_u()),
        ("def join(p: list of V, q: list of V) = first({p + q})\nexpect \"x\": always join([], l) != l or true", vec![]),
        ("def low(p: V or none) = p < 3\nexpect \"x\": always low(true) or true", all()),
        ("expect \"x\": always [v for v in {}] == []", all()),
        ("expect \"x\": always len([v for v in {1, true}]) == 2", all()),
    ];
    for (extra, want) in cases {
        assert_eq!(names_alike(&format!("{base}{extra}\n")), want, "{extra}");
    }
}

/// What a variable goes through when it holds one of several constant sets or
/// lists: `V - z` is a set, and its first member tells names and copies apart.
#[test]
fn members_of_constant_collections() {
    // Whether the rule fails, and whether fewer states were checked, which
    // must not change the answer.
    let results = |src: &str| {
        let off = Options {
            symmetry: Some(false),
            ..Options::default()
        };
        let with = &qedo_checker::check(src).unwrap()[0];
        let without = &qedo_checker::check_with(src, &off).unwrap()[0];
        let fails = |r: &qedo_checker::Report| matches!(r.results[0].verdict, Verdict::Fails(_));
        assert_eq!(fails(with), fails(without), "{src}");
        (fails(with), with.states < without.states)
    };
    for of in [
        "{{{}}, {{}, {1}}}",
        "{[{}], [{1}, {}]}",
        "{{{}: 1}, {{}: 2}}",
    ] {
        for (v, head) in [
            ("V", "type V = a | b\n"),
            ("P", "actor P count 2:\n    var j: 0..1 = 0\n"),
        ] {
            let src = format!(
                "{head}var x: {v} = any\nconst K = {of}\nvar k: K = any of K\nexpect \"r\": always (some z in k: first({v} - z) == x)\ndone when true\n"
            );
            assert_eq!(results(&src), (true, false), "{src}");
        }
    }
    // Tuples of different lengths: the last part of the first one is a set.
    let src = "type V = a | b\nvar x: V = any\nconst K = {(1, 2, {}), (1, 3), (1, 4, 5)}\nvar k: K = (1, 2, {})\nvar bad: bool = false\naction Go:\n    when k == (1, 2, {})\n    let (p, q, z) = k\n    bad = first(V - z) != x\n    k = (1, 3)\nexpect \"r\": always not bad\ndone when true\n";
    assert_eq!(results(src), (true, false));
    // Numbers in such a collection can be compared, and tell nothing apart.
    for of in [
        "{{}, {1}, {1, 2}}",
        "{[], [1], [1, 2]}",
        "{{1: 5}, {1: 5, 2: 5}}",
    ] {
        let src = format!("type V = a | b\nvar x: V = any\nconst K = {of}\nvar k: K = any of K\nexpect \"r\": always (all z, w in k: z < w or w <= z)\ndone when true\n");
        assert_eq!(results(&src), (false, true), "{src}");
    }
}

/// Numbers count as one kind of argument, however many there are.
#[test]
fn definitions_called_with_many_numbers() {
    let head = "type V = a | b | c\nvar x: V = any\ndef low(p: int, q: int) = p < q\n";
    let numbers: Vec<String> = (0..12).map(|i| format!("low({i}, {i})")).collect();
    let numbers = format!(
        "{head}expect \"x\": always {} or true\n",
        numbers.join(" or ")
    );
    assert_eq!(names_alike(&numbers), [["a", "b", "c"]]);
    let vars: String = (0..12)
        .map(|i| format!("var n{i}: 0..{} = 0\n", i + 1))
        .collect();
    let calls: Vec<String> = (0..12).map(|i| format!("low(n{i}, n{i})")).collect();
    let vars = format!(
        "{head}{vars}expect \"x\": always {} or true\n",
        calls.join(" or ")
    );
    assert_eq!(names_alike(&vars), [["a", "b", "c"]]);
}

/// In a random run, names that are taken more often are special.
#[test]
fn weighted_names_are_told_apart() {
    let src = |weights: &str, engine: &str| {
        format!(
            "type V = a | b | c\nvar x: V or none = none\naction T:\n    \
             pick v from V weighted {weights}\n    x = v\ncheck:\n    engine {engine}\n"
        )
    };
    let some = "{a: 2, b: 1, c: 1}";
    let all = "{a: 2, b: 2, c: 2}";
    let abc = vec![vec!["a", "b", "c"]];
    assert_eq!(names_alike(&src(some, "simulate")), [["b", "c"]]);
    assert_eq!(names_alike(&src(all, "simulate")), abc);
    assert_eq!(names_alike(&src(some, "explore")), abc);
}

/// More names than anyone could try in all orders, of which a state has few.
#[test]
fn many_names_of_which_a_state_has_few() {
    let names: Vec<String> = (0..40).map(|i| format!("v{i}")).collect();
    let src = format!(
        "const V = {{{}}}\nvar s: set of V = {{}}\nvar last: V or none = none\n\
         action T(v: V):\n    when len(s) < 9\n    s = s | {{v}}\n    last = v\n",
        names.join(", ")
    );
    let r = &qedo_checker::check(&src).unwrap()[0];
    // Empty, or of 1 to 9 names with the last one among them.
    assert_eq!(r.states, 10);
    assert!(render(r).contains("the names `v0`, `v1`, `v2` and 37 more are"));
}

/// Names that all differ in a state are sorted by what they stand for.
#[test]
fn names_that_all_differ_are_sorted() {
    let src = "type V = a | b | c | d | e | f | g | h
var m: map V to 0..8 = map v in V: 0
action T(v: V, k: 1..8):
    when m[v] == 0 and (all w in V: m[w] != k)
    m[v] = k
";
    let r = &qedo_checker::check(src).unwrap()[0];
    // Which numbers are taken.
    assert_eq!(r.states, 256);
}

/// A sum depends on no order, also where a part of it is too large.
#[test]
fn sums_over_names() {
    let big = "m[v] * 4611686018427387904";
    let src = |rule: &str| {
        format!(
            "type V = a | b | c\nvar m: map V to -2..1 = any\n\
             def ones() = (count v in V: m[v] == 1) == 2 and (count v in V: m[v] == -2) == 1\n\
             expect \"x\": {rule}\n"
        )
    };
    let holds = |rule: &str| {
        let r = &qedo_checker::check(&src(rule)).unwrap()[0];
        matches!(r.results[0].verdict, Verdict::Holds)
    };
    assert!(holds(&format!(
        "always ones() implies (sum v in V: {big}) == 0"
    )));
    assert!(!holds(&format!(
        "always (all v in V: m[v] == 1) implies (sum v in V: {big}) > 0"
    )));
    assert!(!holds(&format!(
        "always (all v in V: m[v] == -2) implies (sum v in V: {big}) < 0"
    )));
}

#[test]
fn the_note_says_what_is_alike() {
    let note = |src: &str| {
        let text = render(&qedo_checker::check(src).unwrap()[0]);
        let at = text.find("Note: symmetry: ").expect("a note");
        text[at + 16..]
            .split(" (`symmetry off`")
            .next()
            .unwrap()
            .to_string()
    };
    let names = "type V = a | b\nvar x: V = any\n";
    let four = "type W = c | d | e | f\nvar y: W = any\n";
    let copies = "actor K count 2:\n    var n: 0..1 = 0\nactor L count 2:\n    var n: 0..1 = 0\n";
    let one = "are interchangeable, so states that differ only in which";
    let end = "is which were checked once";
    let some = "is which were not all checked";
    assert_eq!(
        note(names),
        format!("the names `a` and `b` {one} name {end}")
    );
    assert_eq!(
        note(&format!("{names}{four}{copies}")),
        format!(
            "the copies of `K`, `L`, and the names `a` and `b`, and the names \
             `c`, `d`, `e` and `f` {one} one {some}"
        )
    );
    assert_eq!(
        note(copies),
        format!("the copies of `K`, `L` {one} copy {some}")
    );
    // Not every order of more than 6 is tried.
    let of = |n: u32| note(&format!("actor K count {n}:\n    var n: 0..1 = 0\n"));
    assert_eq!(of(6), format!("the copies of `K` {one} copy {end}"));
    assert_eq!(of(7), format!("the copies of `K` {one} copy {some}"));
}

#[test]
fn ring_rotations_keep_adjacent_and_opposite_pairs_distinct() {
    let mut m = model(RING);
    let full = states(&m);
    assert_eq!(full.len(), 16);
    let sym = symmetry_of(&m).unwrap();
    // Adjacent pairs form an orbit under rotations, but not under all swaps.
    let adjacent: Vec<_> = (0..4)
        .map(|i| {
            let mut s = vec![Value::Bool(false); 4];
            s[i] = Value::Bool(true);
            s[(i + 1) % 4] = Value::Bool(true);
            s
        })
        .collect();
    assert!(detect(&m, &adjacent).symmetry.is_some());
    assert!(detect(&m, &adjacent[..1]).symmetry.is_none());
    for s in &full {
        let expected = (0..4)
            .map(|i| {
                let mut rotated = s.clone();
                rotated.rotate_left(i);
                rotated
            })
            .min()
            .unwrap();
        assert_eq!(sym.canon(&m, s.clone()), expected);
    }
    m.symmetry = Some(Arc::new(sym));
    assert_eq!(states(&m).len(), 6);
    traces_replay(RING, 8);

    // Six binary lights have 14 necklaces but only 13 if reflections
    // are also identified. Reversing a directed ring is not a rotation.
    let six = RING.replace("const N = 4", "const N = 6");
    assert_eq!(qedo_checker::check(&six).unwrap()[0].states, 14);
}

#[test]
fn a_ring_requires_the_exact_neighbor_and_no_other_distinguishing_use() {
    for index in [
        "me.id mod 3 + 1",
        "me.id mod N + 2",
        "me.id + 1",
        "1 mod N + 1",
        "Light[1].id mod N + 1",
        "me.id mod N",
    ] {
        let src = RING.replace("me.id mod N + 1", index);
        assert!(symmetry_of(&model(&src)).is_none(), "{index}");
    }
    for rule in ["always Light[1].lit", "eventually (all l in Light: l.lit)"] {
        let src = format!("{RING}expect \"extra\": {rule}\n");
        assert!(symmetry_of(&model(&src)).is_none(), "{rule}");
    }
}

#[test]
fn a_numeric_field_or_another_actor_is_not_a_ring_successor() {
    let other_field = RING
        .replace("var lit:", "var pos: 1..4 = 1\n    var lit:")
        .replace("me.id", "me.pos");
    let other_copy = RING.replace(
        "when lit and Light[me.id",
        "pick neighbor from Light\n        when lit and Light[neighbor.id",
    );
    let other_actor = "actor Light count 4:\n    var lit: bool = false\nactor Switch count 4:\n    var onoff: bool = false\n    action Flip:\n        when Light[me.id mod 4 + 1].lit\n        onoff = true\n";
    for src in [other_field.as_str(), other_copy.as_str(), other_actor] {
        assert!(symmetry_of(&model(src)).is_none(), "{src}");
    }
}

#[test]
fn temporal_symmetry_preserves_fixed_fairness() {
    let src = include_str!("../cases/live_symmetry.qed");
    let mut m = model(src);
    assert_eq!(states(&m).len(), 16);
    m.symmetry = Some(Arc::new(symmetry_of(&m).unwrap()));
    assert_eq!(states(&m).len(), 5);
    m.settings.engine = qedo_checker::ir::Engine::Simulate;
    assert!(symmetry_of(&m).is_none());
    for extra in [
        "fair: Finish",
        "expect \"step\": eventually (last step is Finish)",
        "var log: bool = false\ncheck:\n    ignore log",
    ] {
        assert!(
            symmetry_of(&model(&format!("{src}\n{extra}\n"))).is_none(),
            "{extra}"
        );
    }
}

#[test]
fn a_reduced_self_loop_can_take_two_concrete_steps() {
    let src = include_str!("../cases/live_symmetry_loop.qed");
    let mut m = model(src);
    m.symmetry = Some(Arc::new(symmetry_of(&m).unwrap()));
    assert_eq!(states(&m).len(), 1);
    let report = &qedo_checker::check(src).unwrap()[0];
    let Verdict::Fails(t) = &report.results[0].verdict else {
        panic!("expected a loop")
    };
    assert_eq!(t.loop_start, Some(0));
    assert_eq!(t.steps.len(), 3);
    assert_ne!(t.steps[0].state, t.steps[1].state);
    assert_eq!(t.steps[0].state, t.steps[2].state);
}

#[test]
fn only_groups_that_move_fair_units_are_excluded() {
    let src = include_str!("../cases/mixed_fairness.qed");
    for finish in ["Finish", "Finish (strongly fair)"] {
        let src = src.replace("Finish", finish);
        let reduced = &qedo_checker::check(&src).unwrap()[0];
        let full = &qedo_checker::check(&format!("{src}\ncheck:\n    symmetry off\n")).unwrap()[0];
        assert_eq!(full.states, 32);
        // Four distinct worker assignments times four counts of switches on.
        assert_eq!(reduced.states, 16);
        for report in [full, reduced] {
            assert!(matches!(report.results[0].verdict, Verdict::Holds));
        }
    }
    let all_fair = src.replace(" (unfair)", "");
    assert!(symmetry_of(&model(&all_fair)).is_none());
    let safety = src.replace("eventually", "possible");
    assert_eq!(qedo_checker::check(&safety).unwrap()[0].states, 12);
}
