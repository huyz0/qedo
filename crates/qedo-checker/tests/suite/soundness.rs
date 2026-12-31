//! Models that a mistake in the checker once gave a wrong verdict for. Each
//! verdict is checked with and without symmetry reduction.

use qedo_checker::explore::Options;
use qedo_checker::value::Value;
use qedo_checker::{check_with, Report, Verdict};

fn reports(src: &str, symmetry: Option<bool>) -> Vec<Report> {
    let opts = Options {
        symmetry,
        ..Options::default()
    };
    check_with(src, &opts).unwrap_or_else(|d| {
        let text: Vec<String> = d.iter().map(|d| d.render(src)).collect();
        panic!("model does not compile:\n{}", text.join("\n"))
    })
}

/// Checks that exactly the properties in `fails` fail, out of all those named.
#[track_caller]
fn verdicts(src: &str, holds: &[&str], fails: &[&str]) {
    for symmetry in [None, Some(false)] {
        let r = &reports(src, symmetry)[0];
        assert_eq!(r.error, None, "{src}");
        for (names, want) in [(holds, true), (fails, false)] {
            for name in names {
                let v = &r
                    .result(name)
                    .unwrap_or_else(|| panic!("no {name}"))
                    .verdict;
                let got = matches!(v, Verdict::Holds | Verdict::Witnessed(_));
                assert_eq!(got, want, "{name}, symmetry {symmetry:?}:\n{src}");
            }
        }
    }
}

#[test]
fn the_last_step_seen_through_definitions() {
    let src = "var x: 0..3 = 0
def shrank = x < was x
def also = shrank
def below(n: 0..3) = n < was x
action Up:
    x = (x + 1) mod 4
expect \"inline\": never x < was x
expect \"def\": never shrank
expect \"def of def\": never also
expect \"argument\": never below(x)
expect \"possible\": possible also
expect \"liveness\": always eventually shrank
expect \"liveness fails\": eventually always not shrank
";
    verdicts(
        src,
        &["possible", "liveness"],
        &["inline", "def", "def of def", "argument", "liveness fails"],
    );
}

#[test]
fn a_conserved_value_that_names_a_copy() {
    let src = "actor A count 2:
    action Take:
        owner = me
var owner: A = any
def held = owner
def again = held
def deep = again
def same(v: A) = v
def past(v: 0..1) = owner
def more(v: 0..1) = v + 1
expect \"variable\": conserved owner
expect \"def\": conserved deep
expect \"set\": conserved {owner}
expect \"number\": conserved len({owner})
";
    verdicts(src, &["number"], &["variable", "def", "set"]);
    // Values that name no copy still allow the reduction.
    let states = |property: &str, symmetry| {
        let model = src.split("expect").next().unwrap();
        reports(
            &format!("{model}def one = 1\nexpect \"c\": conserved {property}\n"),
            symmetry,
        )[0]
        .states
    };
    assert_eq!(states("one", None), 1);
    assert_eq!(states("one", Some(false)), 2);
    assert_eq!(states("deep", None), 2);
    // Nor does a definition with parameters hide what its value names.
    assert_eq!(states("same(owner)", None), 2);
    assert_eq!(states("past(1)", None), 2);
    assert_eq!(states("more(1)", None), 1);
}

#[test]
fn the_order_of_a_difference_of_sets() {
    let src = "var mark: A or none = none
actor A count 3:
    action Go:
        when who == none
        who = me
        for p in A - {me}:
            log1 = append(log1, p)
            mark = p
    action Again:
        when who == me and log2 == []
        for p in A - {me}:
            log2 = append(log2, p)
var who: A or none = none
var log1: list of A max 2 = []
var log2: list of A max 2 = []
done when log2 != []
expect \"same order\": always (log2 == [] or log1 == log2)
expect \"possible\": possible (log2 != [] and log1 == log2)
";
    verdicts(src, &["same order", "possible"], &[]);
}

#[test]
fn every_choice_of_a_monitor() {
    let src = "var x: 0..3 = 0
action Up:
    x = (x + 1) mod 4
monitor \"m\":
    var s: 0..2 = 0
    var t: 0..2 = 0
    on Up:
        pick v from 0..2
        when v != 1
        s = v
    on [s == 2]:
        pick v from 0..2
        t = v
    assert s != 2, \"s is two\"
    assert t != 1, \"t is one\"
    assert s != 1, \"s is one\"
    assert s == 2 or t == 0 or x != 1, \"t follows s\"
";
    verdicts(
        src,
        &["m: s is one", "no runtime errors"],
        &["m: s is two", "m: t is one"],
    );
    let r = &reports(src, None)[0];
    // x, s in {0, 2} and t: t stays 0 until s is 2.
    assert_eq!(r.states, 4 * 2 * 3);
    // One choice may fail while the others go on.
    let src = "var x: 0..3 = 0
action Up:
    x = (x + 1) mod 4
monitor \"m\":
    var s: 0..2 = 0
    on Up:
        pick v from 0..2
        assert v != 1 or x != 2, \"one\"
        s = v
    assert s != 2, \"s is two\"
";
    verdicts(src, &[], &["no runtime errors", "m: s is two"]);
}

#[test]
fn a_model_that_cannot_start() {
    let src = "const N = 1
var x: 0..3 = any
assume x > N + 1 and x < 3
action A:
    x = 0
expect \"false\": never true
";
    let why = "no initial state satisfies the `assume` conditions, so there is nothing to check";
    let r = &reports(src, None)[0];
    assert_eq!(r.error.as_deref(), Some(why));
    assert!(!r.all_hold());
    // So does a run that keeps the graph for exploring.
    let parsed = qedo_core::parse(src);
    let mut models = qedo_checker::compile::compile(src, &parsed.model).unwrap();
    let (r, graph) = qedo_checker::report::run_interactive(models.remove(0), &mut 0);
    assert_eq!(r.error.as_deref(), Some(why));
    assert!(graph.is_none());
    // A sweep may rule out some combinations, but not all of them.
    let some = reports(&format!("{src}check:\n    N in 0..1\n"), None);
    assert_eq!(
        some.iter().map(|r| r.states > 0).collect::<Vec<_>>(),
        [true, false]
    );
    assert!(some.iter().all(|r| r.error.is_none()));
    assert!(some[0].model.notes.is_empty());
    assert_eq!(some[1].model.notes, [format!("{why}.")]);
    let none = reports(&format!("{src}check:\n    N in 1..2\n"), None);
    assert!(none.iter().all(|r| r.error.as_deref() == Some(why)));
}

#[test]
fn leaving_the_int_range_is_not_a_deadlock() {
    let src = "var x: int = 0
action Up:
    x += 1
expect \"fine\": always x >= 0
";
    verdicts(src, &["fine", "no runtime errors", "no deadlock"], &[]);
    let r = &reports(src, None)[0];
    assert!(r.limits.beyond.contains(&true) && !r.cut_short());
    // Another way on does not hide it, and no way on at all is one.
    let stuck = "var x: int = 0
action Up:
    when x < 2
    x += 1
";
    verdicts(stuck, &[], &["no deadlock"]);
}

#[test]
fn a_pool_copy_starts_from_every_initial_value() {
    let src = "var seen: 0..2 = 0
actor W pool 1:
    var k: 0..2 = any
    var j: 0..2 = 1
    process:
        seen = k
        then fin
        j = 2
        k = 0
        stop
action Go:
    spawn W()
expect \"again\": always possible (seen == 2)
expect \"all\": for each v in 0..2: always possible (seen == v)
expect \"reset\": never (W[1] is at start and W[1].j != 1)
";
    verdicts(src, &["again", "all", "reset"], &[]);
}

#[test]
fn fair_loss_and_processes_that_receive() {
    let model = |process: &str, channel: &str| {
        format!(
            "type M = Ping | Pong
channel c: M max 1 {channel}
var got: bool = false
action Snd:
    when not got
    send Ping on c
actor R:
    process{process}:
        receive Ping from c
        got = true
done when got
expect \"arrives\": eventually got
"
        )
    };
    let notes = |src: &str| -> Vec<String> { reports(src, None)[0].model.notes.clone() };
    let plain = model("", "(lossy)");
    verdicts(&plain, &[], &["arrives"]);
    let n = notes(&plain);
    assert_eq!(n.len(), 1, "{n:?}");
    assert!(
        n[0].starts_with("The process of `R` receives from the lossy channel `c`"),
        "{n:?}"
    );
    let fair = model(" (strongly fair)", "(lossy)");
    verdicts(&fair, &["arrives"], &[]);
    let safe = plain.replace("eventually got", "possible got");
    let unfair = model("", "(unfair loss)");
    let sure = model("", "");
    for src in [fair, safe, unfair, sure] {
        assert!(notes(&src).is_empty(), "{src}");
    }
}

#[test]
fn a_long_chain_of_operators_is_checked() {
    let sum = " + 0".repeat(1000);
    let src =
        format!("var x: 0..1 = 0\naction A:\n    x = 1 - x\nexpect \"e\": always x{sum} <= 1\n");
    verdicts(&src, &["e"], &[]);
}

#[test]
fn properties_whose_condition_never_happens() {
    let src = "var x: 0..3 = 0
var y: 0..3 = 0
def big = x == 3
action Up:
    when x < 2
    x += 1
action Back:
    when x == 2
    x = 0
const Few = {4, 5}
expect \"implies\": always (big implies y == 1)
expect \"leads\": x == 3 leads to y == 1
expect \"eventually\": always (x == 3 implies eventually y == 1)
expect \"each\": for each v in 3..5: always (x == v implies y == 1)
expect \"empty\": for each v in Few where v < 3: never x == v
expect \"last state\": always (x == 2 implies y == 0)
expect \"some instance\": for each v in 2..5: always (x == v implies y == 0)
expect \"used\": x == 1 leads to x == 2
expect \"steps\": always (was x == 3 implies y == 1)
expect \"plain\": never x == 3
expect \"or\": always (x == 3 or x != 3)
expect \"fails\": always (x == 0 implies y == 1)
expect \"until\": always (x < 3 or eventually y == 1)
";
    for symmetry in [None, Some(false)] {
        let notes = reports(src, symmetry)[0].model.notes.clone();
        let names: Vec<&str> = notes.iter().map(|n| n.split('"').nth(1).unwrap()).collect();
        assert_eq!(names, ["implies", "leads", "eventually", "each", "empty"]);
        assert!(
            notes[0].ends_with(
                "the part before `implies` or `leads to`, is never true in the states explored."
            ),
            "{notes:?}"
        );
        assert!(notes[4].ends_with("its `for each` has no values to go through."));
    }
}

/// Rules about messages that name copies, in queues that each copy has.
#[test]
fn rules_that_look_into_a_channel() {
    let src = "type Msg = Hello(from: Node) | Bye
channel inbox per Node: Msg max 2 (reorder)
channel line: Msg max 2
actor Node count 3:
    var greeted: bool = false
    action Greet:
        when not greeted
        pick to from Node - {me}
        send Hello(from: me) on inbox[to]
        send Hello(from: me) on line
        greeted = true
expect \"not to itself\": always (all p in Node: Hello(from: p) not in inbox[p])
expect \"greeted\": always (all p in Node: all m in inbox[p]: m.from.greeted)
expect \"all in line\": always (len(line) == (count p in Node: p.greeted))
expect \"no bye\": always Bye not in line
expect \"an empty box\": always (some p in Node: len(inbox[p]) == 0)
expect \"quiet\": always (all p in Node: len(inbox[p]) == 0)
expect \"two at once\": possible (some p in Node: len(inbox[p]) == 2)
expect \"grows\": always len(line) >= len(was line)
check:
    deadlock off
";
    verdicts(
        src,
        &[
            "not to itself",
            "greeted",
            "all in line",
            "no bye",
            "an empty box",
            "two at once",
            "grows",
        ],
        &["quiet"],
    );
}

/// A number names one copy, so the copies are not interchangeable.
#[test]
fn queues_of_copies_with_a_number() {
    let model = |step: &str, rule: &str| {
        format!(
            "channel inbox per Node: 0..1 max 1
var to: Node or none = none
actor Node count 3:
    action Send:
        send 1 on inbox[me]
    action Choose:
        to = me
action Last(n: 1..3):
    {step}
expect \"rule\": always {rule}
check:
    deadlock off
"
        )
    };
    let quiet = "when to != none\n    send 0 on inbox[to]";
    verdicts(&model(quiet, "len(inbox[1]) == 0"), &[], &["rule"]);
    verdicts(&model(quiet, "len(inbox[4 - 1]) == 0"), &[], &["rule"]);
    let one = "(all p in Node: 0 not in inbox[p] or p == Node[2])";
    verdicts(&model("send 0 on inbox[2]", one), &["rule"], &[]);
    verdicts(&model("send 0 on inbox[n]", one), &[], &["rule"]);
    let reduced = |step: &str, rule: &str| {
        let report = &reports(&model(step, rule), None)[0];
        report.model.symmetry.is_some()
    };
    let plain = "(all p in Node: len(inbox[p]) <= 1)";
    assert!(reduced(quiet, plain));
    assert!(!reduced("send 0 on inbox[n]", plain));
    assert!(!reduced("send 0 on inbox[2]", plain));
    assert!(!reduced(quiet, "len(inbox[1]) <= 1"));
}

/// Copies stay interchangeable where a step works out whose queue it uses.
#[test]
fn queues_of_copies_that_a_step_chooses() {
    let states = |step: &str| {
        let src = format!(
            "channel inbox per Node: 0..1 max 1
var waiting: list of Node max 3 = []
var pair: (Node, 0..1) = any
const Few = {{Node[1], Node[2], Node[3]}}
def others(p: Node) = Node - {{p}}
actor Node count 3:
    var ready: bool = false
    action Wait:
        when len(waiting) < 3
        waiting = append(waiting, me)
        ready = true
    action Tell:
        {step}
expect \"one\": always (all p in Node: len(inbox[p]) <= 1)
check:
    deadlock off
"
        );
        let report = &reports(&src, None)[0];
        assert_eq!(report.error, None, "{src}");
        report.model.symmetry.is_some()
    };
    let send = "send 1 on inbox[to]";
    for step in [
        "when waiting != []\n        let to = first(waiting)",
        "when len(waiting) > 1\n        let to = last(rest(waiting))",
        "pick to from Node - {me}",
        "pick to from Few - {me}",
        "pick to from Node & {me}",
        "pick to from Few | Few",
        "pick to from Few | Node",
        "pick to from {n for n in Node if n.ready}",
        "pick to from others(me)",
        "let (to, n) = pair",
        "pick two from {pair}\n        let (to, n) = two",
        "let (to, n) = (Node[1], 1)",
    ] {
        let reduced = states(&format!("{step}\n        {send}"));
        // The last one names a copy.
        assert_eq!(reduced, !step.contains("Node[1]"), "{step}");
    }
    assert!(!states(
        "pick to from 1..3 - {2}\n        send 1 on inbox[to]"
    ));
}

/// Simulated runs go on from their own states, which may differ from stored
/// ones in ignored variables. They must not be mixed up.
#[test]
fn simulated_runs_with_ignored_variables_are_real() {
    let src = "var a: 0..6 = 0
var b: 0..6 = 0
var c: 0..6 = 0
action A:
    when a < 6
    a += 1
    b = c
action B:
    when c < 6 and b < 2
    c += 1
expect \"small\": always c < 5
check:
    deadlock off
    ignore b
";
    let mut failed = 0;
    for seed in 0..40 {
        let opts = Options {
            engine: Some(qedo_checker::ir::Engine::Simulate),
            runs: Some(10),
            seed: Some(seed),
            ..Options::default()
        };
        let r = &check_with(src, &opts).unwrap()[0];
        assert_eq!(r.error, None);
        let Verdict::Fails(t) = &r.result("small").unwrap().verdict else {
            continue;
        };
        failed += 1;
        for w in t.steps.windows(2) {
            let (before, after) = (&w[0].state, &w[1].state);
            let want = if before[0] == after[0] { 1 } else { 2 };
            assert_eq!(after[1], before[want], "seed {seed}");
        }
    }
    assert!(failed > 0);
}

/// With symmetry reduction, a simulated trace is replayed by the ignored
/// variables too, so that it ends in a state that breaks the rule.
#[test]
fn simulated_symmetric_runs_with_ignored_variables_end_in_the_failure() {
    let src = "var b: 0..3 = 0
var n: 0..9 = 0
actor Client count 3:
    var v: 0..1 = 0
    action Go:
        pick k from 0..3
        when v == 0
        v = 1
        n += 1
        b = k
    action Back:
        when v == 1 and b == 3
        v = 0
expect \"small\": always not (b == 2 and n == 3)
check:
    deadlock off
    engine simulate
    ignore b
";
    let r = &reports(src, None)[0];
    assert!(r.model.symmetry.is_some());
    let Verdict::Fails(t) = &r.result("small").unwrap().verdict else {
        panic!("no failure found");
    };
    let last = &t.steps.last().unwrap().state;
    assert_eq!(last[..2], [Value::Int(2), Value::Int(3)]);
}

/// A state that stands for others can itself have another one that stands for
/// it, here since each of two actors renames what the other refers to. Runs
/// must start from the states that the search stored.
#[test]
fn simulated_runs_start_from_stored_states() {
    let src = "var f: map P to Q = any
var g: map Q to P = any
actor P count 3:
    action Go:
        pick q from Q
        f[me] = q
actor Q count 3
expect \"round\": always (some p in P: g[f[p]] != p)
check:
    deadlock off
    engine simulate
    runs 300
";
    for seed in 0..5 {
        let opts = Options {
            seed: Some(seed),
            ..Options::default()
        };
        let r = &check_with(src, &opts).unwrap()[0];
        assert_eq!(r.error, None);
        assert!(r.model.symmetry.is_some());
        let Verdict::Fails(t) = &r.result("round").unwrap().verdict else {
            panic!("no failure found");
        };
        // The rule already fails in some initial state.
        assert_eq!(t.steps.len(), 1);
    }
}

/// Rules count their names from 0 again, so what steps know of theirs must not
/// count for a rule.
#[test]
fn rules_do_not_see_the_names_of_steps() {
    let numbers = "channel inbox per W: bool max 1
var k: 1..2 = 1
var sent: bool = false
actor W count 3:
    var u: bool = false
action S:
    pick w from W
    when not sent
    sent = true
    send true on inbox[w]
check:
    deadlock off
expect \"first is empty\": always (all x in {k, 1}: inbox[x] == [])
";
    verdicts(numbers, &[], &["first is empty"]);
    let shadow = numbers.replace("(all x in {k, 1}", "(all x in W: all x in {k, 1}");
    verdicts(&shadow, &[], &["first is empty"]);
}

/// The names in a rule keep what is known of them only in their own part.
#[test]
fn first_of_copies_with_names_of_unknown_type() {
    let src = "var m: map W to 0..1 = map w in W: 0
var done: bool = false
actor W count 2:
    action S:
        pick n from 1..1
        pick k from 1..1
        pick j from 1..1
        when not done
        m[me] = n
        done = true
check:
    deadlock off
expect \"not first\": always (all z in 0..0: all x in keys(m): all y in keys(m): x == y or first({x, y}) == y or m[x] == 0)
expect \"not last\": always (all z in 0..0: all x in keys(m): all y in keys(m): x == y or first({x, y}) == x or m[x] == 0)
";
    verdicts(src, &[], &["not first", "not last"]);
}

/// The last position of a process has no label, also when another has the
/// label `end`.
#[test]
fn a_label_with_the_name_of_the_last_position() {
    let src = "var x: 0..3 = 0
actor A:
    process:
        if x == 0:
            x = 1
            then end
            x = 2
        then
check:
    deadlock off
expect \"not later\": never (A is at end and x == 2)
expect \"not there\": never (A is at end and x == 1)
";
    verdicts(src, &["not later"], &["not there"]);
}

/// Only the copies of `A` would be swapped, not those of `D`.
#[test]
fn copies_that_are_keys_of_another_actor() {
    let src = "actor A count 2:
    var x: 0..1 = 0
    action Go:
        when all a in A: a.x == 0
        x = 1
    action Back:
        when x == 1
        x = 0
actor D in A:
    var v: 0..1 = 0
    action Up:
        when (some a in A: me == a and a.x == 1) and (all d in D: d.v == 0)
        v = 1
check:
    deadlock off
expect \"b\": always (all a in A: a.x == 0 or D[a].v == 1 or (all d in D: d.v == 0))
expect \"d == a\": always (some d in D: some a in A: d == a)
expect \"a == d\": always (some d in D: some a in A: a == d)
expect \"own key\": always (all d in D: all a in A: (a == d) == (D[a] == d))
";
    verdicts(src, &["d == a", "a == d", "own key"], &["b"]);
}

/// An error for one copy counts only if no other decides.
#[test]
fn errors_in_quantifiers_do_not_depend_on_the_order() {
    let src = "actor P count 2:
    var v: 0..2 = 0
    action Up:
        when all p in P: p == me or p.v == 0
        v = 2
check:
    deadlock off
expect \"all\": always not (all p in P: 10 / (p.v - 2) == 3)
expect \"some\": always (some p in P: 10 / (p.v - 2) == -5)
expect \"filter\": always (some p in P where 10 / (p.v - 2) == -5: p.v == 0)
expect \"first\": always (some i in 0..5: [7, 8][i] == 7)
expect \"last\": always (some i in 0..1: 4 / i == 4)
expect \"none decides\": always (all i in 0..1: 4 / i == 4)
expect \"wrong\": always (some i in 0..1: 4 / i == 5)
";
    verdicts(
        src,
        &["all", "some", "filter", "first", "last"],
        &["none decides", "wrong"],
    );
}

#[test]
fn a_restart_gives_names_not_copies() {
    let src = "const Names = {ana, ben}
actor X in Names (may crash, restart resetting o):
    var o: Names = any of {me}
    action G:
        o = ana
expect \"names\": always {X[ben].o} subset of Names
";
    verdicts(src, &["names"], &[]);
}

/// At N = 0 the variable can only be `none`, which is no mistake in the rule.
#[test]
fn comparisons_with_an_empty_type() {
    let src = "const N = 1
const S = 1..N
var y: S or none = none
action T:
    y = none
check:
    N in 0..2
expect \"none\": always (y == 1 or y == 2 or y == none)
";
    verdicts(src, &["none"], &[]);
}

#[test]
fn faults_can_hit_every_message_of_a_queue() {
    let of = |option: &str, rules: &str| {
        format!(
            "type M = A | B
channel net: M max 4 ({option})
var sent: 0..3 = 0
action Send:
    when sent < 3
    if sent == 1:
        send B on net
    else:
        send A on net
    sent += 1
check:
    deadlock off
{rules}"
        )
    };
    let lost = "expect \"last\": never (sent == 3 and net == [A, B])
expect \"first\": never (sent == 3 and net == [B, A])
expect \"middle\": never (sent == 3 and net == [A, A])
expect \"order\": never net == [B, B]
";
    verdicts(&of("lossy", lost), &["order"], &["last", "first", "middle"]);
    let twice = "expect \"last\": never net == [A, B, A, A]
expect \"first\": never net == [A, A, B, A]
expect \"middle\": never net == [A, B, B, A]
expect \"order\": never net == [B, A, B, A]
";
    verdicts(
        &of("duplicate", twice),
        &["order"],
        &["last", "first", "middle"],
    );
}

#[test]
fn patterns_with_an_empty_type() {
    let src = "const N = 1
const Names = {ana, ben}
const S = {i for i in Names if N > 0}
var y: S or none = none
var hit: bool = false
action T:
    match y:
        case ana:
            hit = true
        case none:
            hit = false
check:
    N in 0..2
expect \"no hit\": never hit
";
    verdicts(src, &["no hit"], &[]);
}

/// Working out the types for symmetry took twice as long for each operator.
#[test]
fn long_chains_take_no_time() {
    let ends = |src: String| {
        let (done, wait) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let _ = done.send(qedo_checker::check(&src).is_ok());
        });
        let ok = wait.recv_timeout(std::time::Duration::from_secs(60));
        assert_eq!(ok, Ok(true));
    };
    let model = |defs: &str, set: &str| {
        format!(
            "{defs}var last: 0..90 = 0\nactor P count 2:\n    var v: 0..1 = 0\n    action G:\n\
             \x20       when v == 1\n        for x in {set}:\n            last = x + x{}\ncheck:\n    deadlock off\n",
            " + x".repeat(60)
        )
    };
    let less: String = (0..60).map(|i| format!(" - {{{i}}}")).collect();
    ends(model("", &format!("(0..90){less}")));
    let mut defs = String::from("def d0(x: 0..1) = x..1\n");
    for i in 1..60 {
        defs += &format!("def d{i}(x: 0..1) = d{}(x) | d{0}(x)\n", i - 1);
    }
    ends(model(&defs, "d59(v)"));
}

/// Each pass of a loop ends a step, also when only some ways through its body
/// do.
#[test]
fn a_loop_never_runs_two_passes_in_one_step() {
    let head =
        "type M = A | B\ntype O = C(n: 0..1) | D\nvar c: M or none = A\nvar o: O = C(n: 0)\n\
                var x: 0..3 = 0\nvar s: set of 0..1 = {}\nactor P:\n    process:\n        loop:\n";
    let tail =
        "check:\n    deadlock off\nexpect \"rule\": always x != 1\nexpect \"any\": always x <= 3\n";
    for body in [
        "match c:\n    case A: x = 1 - x\n    case B:\n        then foo",
        "match c:\n    case B:\n        then foo\n    case A: x = 1 - x",
        "x = 1\nmatch c:\n    case B:\n        then foo\n    case none:\n        then bar",
        "x = 1\nmatch o:\n    case C(n: 1):\n        then foo\n    case D:\n        then bar",
        "match o:\n    case C(n: _): x = 1 - x\n    case D:\n        then foo",
        "match o:\n    case D:\n        then foo\n    case C(n: _): x = 1 - x",
        "for i in s:\n    x = 2\n    then tick\nx = 1 - x",
        "x = 1\nfor i in s:\n    then tick",
        "x = 1\nfor i in s:\n    loop:\n        x = 2",
        "x = 1\nfor i in {}:\n    then tick",
        "x = 1\nfor i in {me} - {me}:\n    then tick",
    ] {
        let body = body.replace('\n', "\n            ");
        let src = format!("{head}            {body}\n{tail}");
        verdicts(&src, &["any"], &["rule"]);
    }
}

/// A body that always ends its step gets no step without effect.
#[test]
fn a_loop_that_always_ends_its_step() {
    let states = |vars: &str, body: &str| {
        let body = body.replace('\n', "\n            ");
        let src = format!(
            "type O = C(n: 0..1) | D\nvar x: 0..1 = 0\n{vars}\nactor P:\n    process:\n        loop:\n\
             \x20           {body}\nexpect \"rule\": always x <= 1\n"
        );
        qedo_checker::check(&src).unwrap()[0].states
    };
    let plain = states("", "x = 1 - x\nthen a");
    assert_eq!(plain, states("", "x = 1 - x"));
    let o = "var o: O = D";
    for (vars, body) in [
        ("", "for i in 0..0:\n    x = 1 - x\n    then a"),
        ("", "for i in [3]:\n    x = 1 - x\n    then a"),
        ("", "for i in {3: 1}:\n    x = 1 - x\n    then a"),
        (
            o,
            "x = 1 - x\nmatch o:\n    case C(n: _):\n        then b\n    case D:\n        then a",
        ),
        (
            o,
            "x = 1 - x\nmatch o:\n    case C(n: 1):\n        then b\n    case _:\n        then a",
        ),
        (
            "type E = u | v\nvar m: E = v",
            "x = 1 - x\nmatch m:\n    case u:\n        then b\n    case v:\n        then a",
        ),
    ] {
        // Inside of a `for`, the step after `then` is one more place, and so is
        // one with another name.
        let more = usize::from(body.starts_with("for") || body.contains("then b"));
        assert_eq!(states(vars, body), plain + more, "{body}");
    }
}

#[test]
fn where_a_start_value_may_be() {
    let start = |src: &str| reports(src, None).remove(0).error;
    let ok = |src: &str| assert_eq!(start(src), None, "{src}");
    let wrong = |src: &str, want: &str| assert_eq!(start(src).unwrap(), want, "{src}");
    ok("var q: list of 0..1 = [0 for i in 1..1000]\n");
    ok("var q: list of 0..1 max 1001 = [0 for i in 1..1001]\n");
    wrong(
        "var q: list of 0..1 = [0 for i in 1..1001]\n",
        "the initial value of `q` is beyond 1,000 items in a list without `max`, where a check \
         stops; use a `max` for the list",
    );
    wrong(
        "var q: map 1..1 to list of 0..1 = {1: [0 for i in 1..1001]}\n",
        "the initial value of `q` is beyond 1,000 items in a list without `max`, where a check \
         stops; use a `max` for the list",
    );
    ok("var big: int = 8\n");
    wrong(
        "var big: int = 9\n",
        "the initial value of `big` is beyond the `int` range, where a check stops; use a wider \
         range for `int in` under `check:`",
    );
    // Outside of the type counts, wherever it is.
    wrong(
        "var p: (int, 0..1) = (9, 5)\n",
        "the initial value of `p` is (9, 5), outside its type (int, 0..1)",
    );
}

fn goes_wrong(r: &Report) -> bool {
    let found = r.result("no runtime errors").unwrap();
    assert!(r.error.is_none());
    matches!(found.verdict, Verdict::Fails(_))
}

/// A value that is only beyond what is checked may hide none that is wrong.
#[test]
fn a_wrong_part_counts_wherever_it_is() {
    let types = "type R = { n: int, s: 0..1 }\ntype L = { l: list of 0..1, s: 0..1 }\n\
                 type M = A(n: int, s: 0..1) | In(r: R, k: 0..1) | N\n";
    let far = "R { n: 9, s: 0 }";
    for (var, value) in [
        ("(int, 0..1) = (0, 0)", "(9, 5)".into()),
        ("M = N", "A(n: 9, s: 5)".into()),
        ("M = N", format!("In(r: {far}, k: 5)")),
        ("R = R { n: 0, s: 0 }", "R { n: 9, s: 5 }".into()),
        (
            "L = L { l: [], s: 0 }",
            "L { l: [0 for i in 1..1001], s: 5 }".into(),
        ),
        ("(R, 0..1) or none = none", format!("({far}, 5)")),
        (
            "list of R max 2 = []",
            format!("[{far}, R {{ n: 1, s: 2 }}]"),
        ),
        ("list of R max 2 = []", format!("[{far}, {far}, {far}]")),
        ("set of R = {}", format!("{{{far}, R {{ n: 9, s: 2 }}}}")),
        (
            "map 1..2 to R or none = {1: none, 2: none}",
            format!("{{1: {far}, 2: R {{ n: 0, s: 5 }}}}"),
        ),
    ] {
        let steps = [
            format!("var v: {var}\naction Go:\n    v = {value}\n"),
            format!(
                "channel c: {} max 1\naction Go:\n    send {value} on c\n",
                match var.split_once(" = ").unwrap().0 {
                    ty if ty.contains("list") => format!("({ty})"),
                    ty => ty.to_owned(),
                }
            ),
        ];
        for step in steps {
            let r = reports(&format!("{types}{step}"), None).remove(0);
            assert!(goes_wrong(&r), "{step}");
        }
    }
}

/// Only values that a step keeps end it, not those that it makes on the way.
#[test]
fn a_step_may_go_beyond_on_the_way() {
    let types = "type R = { n: int }\ndef far(k: int) = R { n: k + 100 }\n";
    let src = |last: &str| {
        format!("{types}var x: 0..3 = 0\naction Up:\n    when x < 3\n    {last}\n    x = x + 1\n")
    };
    let r = reports(&src("assert far(x) != far(5)"), None).remove(0);
    assert!(!goes_wrong(&r) && !r.limits.any());
    assert_eq!(r.states, 4);
    let r = reports(&src("assert far(x) != far(2)"), None).remove(0);
    assert!(goes_wrong(&r));
}

/// A step ends at a value that is too far only if somebody keeps the value.
#[test]
fn a_message_that_nobody_keeps_ends_no_step() {
    let src = |channel: &str, send: &str| {
        format!(
            "channel c{channel}\nvar x: 0..2 = 0\nactor A count 2:\n    var y: 0..1 = 0\n\
             action S:\n    when x < 2\n    {send}\n    x = x + 1\ndone when x == 2\n"
        )
    };
    for (channel, one, all) in [
        (": int max 1", "send 8 + x on c", "send 9 + x on c"),
        (
            " per A: int max 1",
            "send 8 + x on c[A[1]]",
            "broadcast 9 + x on c",
        ),
        (
            " per A: int max 1",
            "broadcast 8 + x on c",
            "send 9 + x on c[A[1]]",
        ),
    ] {
        // The second message waits for a place, or is lost without one.
        let r = reports(&src(channel, one), None).remove(0);
        assert!(!r.limits.any() && r.states == 2, "{one}");
        let found = &r.result("no deadlock").unwrap().verdict;
        assert!(matches!(found, Verdict::Fails(_)), "{one}");
        let lossy = format!("{channel} (drop when full)");
        let r = reports(&src(&lossy, one), None).remove(0);
        assert!(!r.limits.any() && r.states == 3, "{one}");
        // The first one has a place.
        for channel in [channel, &lossy] {
            let r = reports(&src(channel, all), None).remove(0);
            assert!(r.limits.any() && r.states == 1, "{all}");
        }
    }
    // One of the two queues still has a place.
    let send = "if x == 0:\n        send 8 on c[A[1]]\n    else:\n        broadcast 9 on c";
    let r = reports(&src(" per A: int max 1 (drop when full)", send), None).remove(0);
    assert!(r.limits.any() && r.states == 2);
    // A message of another type is wrong, whether there is a place or not.
    let r = reports(&src(": 0..8 max 1", "send 8 + x on c"), None).remove(0);
    assert!(goes_wrong(&r));
}

#[test]
fn all_values_of_a_new_copy_count() {
    for args in ["n: 9, s: 5", "s: 5, n: 9", "n: 9, s: 0", "n: 8, s: 1"] {
        let src = format!(
            "actor W pool 1:\n    var n: int = 0\n    var s: 0..1 = 0\n\
             var x: 0..1 = 0\naction S:\n    when x == 0\n    spawn W({args})\n    x = 1\n"
        );
        let r = reports(&src, None).remove(0);
        assert_eq!(goes_wrong(&r), args.contains("s: 5"), "{args}");
        assert_eq!(r.limits.any(), args == "n: 9, s: 0", "{args}");
    }
}

/// Nothing else ends a list that grows where no search looks at it.
#[test]
fn a_list_cannot_fill_the_memory() {
    let run = |grow: &str, times: usize| {
        let src = format!(
            "var x: 0..1 = 0\nvar l: list of 0..1 = [1]\naction Go:\n    when x == 0\n    \
             for i in 1..{times}:\n        {grow}\n    x = 1\n\
             expect \"can\": x == 1 or enabled Go\n"
        );
        let r = reports(&src, None).remove(0);
        assert!(r.limits.any(), "{grow}");
        !matches!(r.result("can").unwrap().verdict, Verdict::Fails(_))
    };
    assert!(run("l = l + l", 19));
    assert!(!run("l = l + l", 20));
    assert!(run("l = [v for p in [l, l] for v in p]", 19));
    assert!(!run("l = [v for p in [l, l] for v in p]", 60));
    let error = |value: &str| {
        let src = format!("def many = {value}\nexpect \"r\": len(many) >= 0\n");
        let r = reports(&src, None).remove(0);
        match &r.result("r").unwrap().verdict {
            Verdict::Unknown(why) => why.clone(),
            other => format!("{other:?}"),
        }
    };
    let ok = "Holds";
    let all = "[0 for i in 1..1000 for j in 1..1000]";
    let why = "a list can have at most 1,000,000 items";
    for (value, fits) in [
        (all.to_owned(), true),
        ("[0 for i in 1..1001 for j in 1..1000]".into(), false),
        ("[i for i in 1..1000000]".into(), true),
        ("[i for i in 0..1000000]".into(), false),
        (format!("append(rest({all}), 1)"), true),
        (format!("append({all}, 1)"), false),
        (
            "values({(i, j): 0 for i in 1..1000 for j in 1..1000})".into(),
            true,
        ),
        (
            "values({(i, j): 0 for i in 1..1001 for j in 1..1000})".into(),
            false,
        ),
        (format!("{all} + []"), true),
        (format!("{all} + [1]"), false),
        (format!("[v for p in [{all}, []] for v in p]"), true),
        (format!("[v for p in [[1], {all}] for v in p]"), false),
    ] {
        let found = error(&value);
        assert_eq!(found == ok, fits, "{value}: {found}");
        assert!(fits || found.contains(why), "{value}: {found}");
    }
}

#[test]
fn rendezvous_has_no_intermediate_state() {
    let src = "type M = Data(n: 1..2) | Noise
channel wire: M max 0 (sync)
var sent: bool = false
var got: 0..2 = 0
actor A:
    process:
        sent = false
        then offer
        send Data(n: 2) on wire
        sent = true
actor B:
    process:
        receive Data(n: v) from wire
        got = v
expect \"ready\": possible enabled B.start
expect \"atomic\": always (sent == (got == 2) and len(wire) == 0)
expect \"finish\": possible got == 2
";
    verdicts(src, &["ready", "atomic", "finish", "no deadlock"], &[]);
    verdicts(
        &src.replace("send Data(n: 2)", "send Noise"),
        &["atomic"],
        &["ready", "no deadlock", "finish"],
    );
}

#[test]
fn deferred_prefix_preserves_fifo_order() {
    let src = "type M = Wait | First | Last
channel q: M max 4
var sent: bool = false
action Fill:
    when not sent
    send Wait on q
    send Wait on q
    send First on q
    send Last on q
    sent = true
actor B:
    defer Wait
    var phase: 0..2 = 0
    on First from q:
        phase = 1
    on Last from q:
        assert phase == 1, \"order\"
        phase = 2
done when B.phase == 2
expect \"retained\": always (B.phase != 2 or q == [Wait, Wait])
expect \"finish\": possible B.phase == 2
";
    verdicts(
        src,
        &["retained", "finish", "no deadlock", "no runtime errors"],
        &[],
    );
    verdicts(
        &src.replace("    defer Wait\n", ""),
        &[],
        &["finish", "no deadlock"],
    );
}

#[test]
fn urgent_steps_block_only_the_clock_and_only_when_enabled() {
    let src = "actor A:
    timer t: 0..1
    var ready: bool = false
    var done: bool = false
    process:
        start t for 1
        then work (urgent)
        when ready
        done = true
    action Prepare:
        when t == 1
        ready = true
expect \"time can pass\": possible A.t expired
expect \"priority\": always (not A.ready or A.done or A.t == 1)
";
    verdicts(src, &["time can pass", "priority"], &[]);
    verdicts(&src.replace(" (urgent)", ""), &[], &["priority"]);
}

#[test]
fn state_hooks_cross_only_the_exited_and_entered_paths() {
    let src = "actor Gate:
    var n: 0..4 = 0
    state Closed:
        action Open:
            state = Active
        on exit:
            n = 1
    state Active:
        on enter:
            n += 1
        state Green:
            on enter:
                n += 1
            action Finish:
                state = Red
            on exit:
                n += 1
        state Red:
            action Remain:
                when true
expect \"entered\": possible Gate.n == 3
expect \"finished\": possible Gate.n == 4
expect \"atomic\": never (Gate.n == 1 or Gate.n == 2)
";
    verdicts(
        src,
        &[
            "entered",
            "finished",
            "atomic",
            "no runtime errors",
            "no deadlock",
        ],
        &[],
    );
    assert!(
        super::compile_errors::first_error(&src.replace("state = Red", "state = Blue"))
            .contains("unknown target state")
    );
}

#[test]
fn pause_is_a_simulation_breakpoint_only() {
    let src = "var n: 0..3 = 0
action Inc:
    when n < 3
    n += 1
done when n == 3
pause when n == 1
expect \"later\": possible n == 3
";
    verdicts(src, &["later", "no deadlock"], &[]);
    let sim = format!("{src}check:\n    engine simulate\n    runs 2\n");
    for sim in [
        sim.clone(),
        format!("{sim}    strategy coverage\n"),
        format!("{sim}    strategy pct\n"),
    ] {
        for n in [0, 1, 2] {
            let r = &reports(&sim.replace("n == 1", &format!("n == {n}")), None)[0];
            assert_eq!(r.error, None);
            assert_eq!(r.states, n + 1);
            assert_eq!(r.limits.runs, Some(2));
        }
    }
    assert!(
        super::compile_errors::first_error("var b: bool = true\npause when was b\n")
            .contains("about one state")
    );
}

#[test]
fn rendezvous_counts_for_both_participants() {
    let src = "type M = Ping | Pong
channel wire: M max 0 (sync)
var got: bool = false
actor A:
    action Offer (unfair):
        when not got
        send Ping on wire
actor B:
    on Ping from wire:
        got = true
done when got
expect \"both enabled\": always (got or (enabled A.Offer and enabled (B receives Ping)))
expect \"both events\": always (not got or ((last step is A sends Ping) and (last step is B receives Ping)))
expect \"fair receiver\": eventually got
";
    verdicts(
        src,
        &[
            "both enabled",
            "both events",
            "fair receiver",
            "no deadlock",
        ],
        &[],
    );
    verdicts(
        &src.replace("actor B:", "actor B (may pause):"),
        &[],
        &["fair receiver"],
    );
}

#[test]
fn clock_waits_for_urgent_rendezvous() {
    let src = "type M = Ping | Pong
channel wire: M max 0 (sync)
actor A:
    timer t: 0..1
    process:
        start t for 1
        then offer
        send Ping on wire
actor B:
    var got: bool = false
    urgent on Ping from wire:
        got = true
done when B.got
expect \"clock\": always (not A.t expired or B.got)
expect \"eventually ticks\": possible A.t expired
";
    verdicts(src, &["clock", "eventually ticks"], &[]);
    verdicts(
        &src.replace("urgent on", "on"),
        &["eventually ticks"],
        &["clock"],
    );
}

#[test]
fn gate_example_covers_the_synchronous_handler() {
    let src = include_str!("../../../../examples/messaging/rendezvous.qed");
    let report = &reports(src, None)[0];
    assert!(report.all_hold());
    assert_eq!(report.states, 6);
    assert!(report
        .fired
        .iter()
        .any(|(name, n)| name == "Gate.on Knock" && *n == 1));
    assert!(qedo_checker::tla::export(&report.model, "Gate").is_err());
}

#[test]
fn urgent_action_needs_a_complete_step() {
    let src = "channel q: bool max 1
actor A:
    timer t: 0..1
    process:
        start t for 1
    action Post (urgent):
        when t != none
        send true on q
expect \"before tick\": always (not A.t expired or len(q) == 1)
expect \"full queue permits tick\": possible A.t expired
";
    verdicts(src, &["before tick", "full queue permits tick"], &[]);
    verdicts(&src.replace(" (urgent)", ""), &[], &["before tick"]);
}

#[test]
fn per_copy_rendezvous_obeys_guards_and_reports_blocked_sends() {
    let src = "type M = Data(n: 1..2) | Ping
channel q per B: M max 1 (sync)
action Post:
    send Data(n: 2) on q[B[2]]
actor B count 2:
    var got: bool = false
    on Data(n: k) from q[me]:
        when k == me.id
        got = true
expect \"right\": possible B[2].got
expect \"wrong\": never B[1].got
";
    verdicts(src, &["right", "wrong", "no deadlock"], &[]);
    let stuck = src.replace("n: 2)", "n: 1)");
    verdicts(&stuck, &["wrong"], &["right", "no deadlock"]);
}

#[test]
fn synchronous_send_blocks_before_its_continuation() {
    let src = "type M = Ping | Pong
channel wire: M max 0 (sync)
var n: 0..3 = 0
action Send:
    when n == 0
    n = 1
    send Ping on wire
    assert n == 2, \"the receiver has run\"
    n = 3
actor Receiver:
    on Ping from wire:
        when n == 1
        n = 2
done when n == 3
expect \"atomic\": always (n == 0 or n == 3)
expect \"finish\": possible n == 3
";
    verdicts(
        src,
        &["no runtime errors", "atomic", "finish", "no deadlock"],
        &[],
    );
    let blocked = src.replace("on Ping", "on Pong");
    verdicts(
        &blocked,
        &["no runtime errors", "atomic"],
        &["no deadlock", "finish"],
    );
    verdicts(
        &src.replace("n = 2\n", "fail \"receiver failed\"\n"),
        &[],
        &["no runtime errors"],
    );
}

#[test]
fn generated_positions_are_read_only_through_actor_references() {
    let src = "actor A:
    var seen: bool = false
    state First:
        on exit:
            seen = true
        action Go:
            state = Second
    state Second:
        action Stay:
            seen = true
expect \"hook\": always (A.state != 2 or A.seen)
";
    for invalid in [
        src.replace("state = Second", "me.state = 2"),
        src.replace("seen = true", "A.state = 2"),
        format!("{src}actor B:\n    action Jump:\n        A.state = 2\n"),
        format!("{src}action Jump:\n    A.state += 1\n"),
    ] {
        let error = super::compile_errors::first_error(&invalid);
        assert!(error.contains("state = Target"), "{invalid}\n{error}");
    }
    verdicts(src, &["hook", "no runtime errors"], &[]);
    let indirect = format!("{src}action Jump:\n    let target = A\n    target.state = 2\n");
    verdicts(&indirect, &["hook"], &["no runtime errors"]);
    let ordinary = "actor A:
    var state: 1..2 = 1
    action Go:
        me.state = 2
expect \"writable\": possible A.state == 2
";
    verdicts(ordinary, &["writable", "no runtime errors"], &[]);
}

#[test]
fn adopting_a_role_preserves_state_protection() {
    let opts = Options {
        load: Some(std::sync::Arc::new(|_| {
            Ok("actor User:
    state First:
        action Go:
            state = Second
    state Second:
        action Stay:
            when true
"
            .to_owned())
        })),
        ..Options::default()
    };
    let src = "use \"role.qed\" as Role\nactor A is Role.User";
    for (write, expected) in [
        ("me.state = 2", "state = Target"),
        ("state = 2", "inside a state block"),
    ] {
        let bad = format!("{src}:\n    action Jump:\n        {write}\n");
        let errors = check_with(&bad, &opts).expect_err("illegal write");
        assert!(
            errors.iter().any(|d| d.message.contains(expected)),
            "{errors:?}"
        );
    }
    let good = format!("{src}\nexpect \"moved\": possible A.state == 2\n");
    let r = check_with(&good, &opts).unwrap();
    assert!(matches!(
        r[0].result("moved").unwrap().verdict,
        Verdict::Witnessed(_)
    ));
}
