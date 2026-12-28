//! `fair: Return(c, held[c]) when held[c] != {}`: promises about a part of an
//! action.

use crate::compile_errors::first_error;
use qedo_checker::explore::{Options, Verdict};
use qedo_checker::Report;

fn report(src: &str) -> Report {
    let src = format!("{src}check:\n    deadlock off\n");
    let reports = qedo_checker::check_with(&src, &Options::default());
    reports.unwrap_or_else(|e| panic!("{src}\n{e:?}")).remove(0)
}

fn verdict(report: &Report) -> &Verdict {
    let found = report.results.iter().find(|r| r.name == "r");
    &found.expect("the rule").verdict
}

fn holds(src: &str) -> bool {
    match verdict(&report(src)) {
        Verdict::Holds => true,
        Verdict::Fails(_) => false,
        other => panic!("{src}\n{other:?}"),
    }
}

/// The lines below the run of the rule "r", which fails.
fn why(src: &str) -> Vec<String> {
    match verdict(&report(src)) {
        Verdict::Fails(run) => run.waiting.clone(),
        other => panic!("{src}\n{other:?}"),
    }
}

fn unknown(src: &str) -> String {
    match verdict(&report(src)) {
        Verdict::Unknown(why) => why.clone(),
        other => panic!("{src}\n{other:?}"),
    }
}

fn notes(src: &str) -> Vec<String> {
    report(src).model.notes.clone()
}

/// Two clients that take one or two things, and give them back. `Skip` always
/// changes something, and nothing else has to happen by itself.
fn held(line: &str, rule: &str) -> String {
    format!(
        "var held: map 1..2 to 0..2 = {{1: 0, 2: 0}}\nvar up: bool = false\n\
         action Get(c: 1..2, n: 1..2):\n    when held[c] == 0\n    held[c] = n\n\
         action Back(c: 1..2, n: 1..2):\n    when held[c] == n\n    held[c] = 0\n\
         action Skip:\n    up = not up\n\
         {line}\nexpect \"r\": {rule}\n"
    )
}

const BACK: &str = "for each c in 1..2: held[c] > 0 leads to held[c] == 0";

#[test]
fn values() {
    for line in [
        "fair for each c in 1..2: Back(c, held[c])",
        "fair for each c in 1..2: Back(c, _)",
        "fair for each c in 1..2: Back(c, _) when held[c] > 0",
        "fair for each c in 1..2: Back(c, 1) or Back(c, 2)",
        "fair for each c, n in 1..2: Back(c, n)",
        "fair for each c in 1..2: for each n in 1..2: Back(c, n)",
        "fair for each c in 1..2: Back(3 - c, _)",
        "fair for each c in 1..2: (Back(c, _) when up) or (Back(c, _) when not up)",
        "fair: Back(1, _)\nfair: Back(2, _)",
        "fair: Back(1, _)\nstrongly fair: Back(2, _)",
    ] {
        assert!(holds(&held(line, BACK)), "{line}");
    }
    for line in [
        // The other client can come back again and again.
        "fair: Back",
        "fair: Back(_, _)",
        "fair: Back(1, _) or Back(2, _)",
        "fair: Back(1, _)",
        "fair: Back(1, _)\nstrongly fair: Back",
        "fair for each c in 1..2: Back(c, 1)",
        "fair for each c in 1..2: Back(c, 3 - held[c])",
        "fair for each c in 1..2 where c != 2: Back(c, _)",
        // Only while `up`, which goes on and off.
        "fair for each c in 1..2: Back(c, _) when up",
    ] {
        assert!(!holds(&held(line, BACK)), "{line}");
    }
    let line = "strongly fair for each c in 1..2: Back(c, _) when up";
    assert!(holds(&held(line, BACK)));
    // `Skip` has to happen for that.
    let still = held(line, BACK).replace("Skip:", "Skip (unfair):");
    assert!(!holds(&still));
}

/// A condition around several actions is one of each.
#[test]
fn conditions_around_several() {
    let src = |line: &str| {
        format!(
            "var x: 0..2 = 0\nvar lit: 0..1 = 0\naction One:\n    x = 1\naction Two:\n    x = 2\n\
             action Zero (unfair):\n    x = 0\naction Turn (unfair):\n    lit = 1 - lit\n\
             {line}\nexpect \"r\": (eventually always lit == 1) implies always eventually x > 0\n"
        )
    };
    for (line, want) in [
        ("fair: (One or Two) when lit == 1", true),
        ("fair: (One when lit == 1) or (Two when lit == 1)", true),
        ("fair: ((One or Two) when lit == 1) when true", true),
        ("fair: One or (Two when lit == 1)", true),
        ("fair: (One or Two) when lit == 0", false),
        ("fair: ((One or Two) when lit == 1) when lit == 0", false),
        ("fair: (One when lit == 0) or Two", true),
    ] {
        assert_eq!(holds(&src(line)), want, "{line}");
    }
}

/// Values of every kind, compared as `==` does.
#[test]
fn kinds_of_values() {
    let pre =
        "type Name = ana | bo\ntype Msg = Hi(n: 0..1) | Bye\ntype Place = {at: 0..1, by: Name}\n\
        actor Kid in {ana, bo}:\n    var n: 0..1 = 0\n    action Rest (unfair):\n        n = n\n\
        actor Cat count 2:\n    var n: 0..1 = 0\n    action Rest (unfair):\n        n = n\n\
        var seen: 0..1 = 0\nvar who: Name = ana\nvar flip: bool = false\n";
    for (ty, right, wrong) in [
        ("0..2", "1 + 1", "0"),
        ("bool", "true", "seen == 1"),
        ("Name", "bo", "who"),
        ("Name or none", "none", "ana"),
        ("Kid", "Kid[bo]", "Kid[ana]"),
        ("Kid", "bo", "who"),
        ("Cat", "Cat[2]", "Cat[1]"),
        ("Msg", "Hi(1)", "Bye"),
        ("Place", "Place {at: 1, by: bo}", "Place {at: 1, by: ana}"),
        ("set of 0..1", "{}", "{seen}"),
        ("set of 0..1", "{1, 0, 1}", "{0}"),
        ("map 0..1 to 0..1", "{0: 1, 1: 1}", "{0: 1, 1: 0}"),
        ("list of 0..1 max 2", "[1, 1]", "[1]"),
        ("(0..1, Name)", "(1, bo)", "(1, ana)"),
    ] {
        let src = |given: &str| {
            format!(
                "{pre}action Go(v: {ty}):\n    if v == {right}:\n        seen = 1\n    \
                 else:\n        flip = not flip\nfair: Go({given})\nexpect \"r\": eventually seen == 1\n"
            )
        };
        assert!(holds(&src(right)), "{ty}: {right}");
        assert!(!holds(&src(wrong)), "{ty}: {wrong}");
        assert!(!holds(&src("_")), "{ty}");
    }
}

/// `_` in each place.
#[test]
fn any_value_for_some() {
    let src = |given: &str| {
        format!(
            "var seen: 0..8 = 0\naction Go(a: 0..1, b: 0..1, c: 0..1):\n    when seen == 0\n    \
             seen = 1 + 4 * a + 2 * b + c\naction Skip:\n    seen = 0\n\
             strongly fair: Go({given})\nexpect \"r\": always eventually seen == 6\n"
        )
    };
    // `Go(1, 0, 1)` and nothing else.
    assert!(holds(&src("1, 0, 1")));
    for given in ["_, 0, 1", "1, _, 1", "1, 0, _", "_, _, _", "1, 1, 1"] {
        assert!(!holds(&src(given)), "{given}");
    }
}

/// The names in a value are those of the line, not those of the action.
#[test]
fn names() {
    let src = |line: &str| {
        format!(
            "var at: 1..2 = 1\nvar got: set of 1..2 = {{}}\n\
             action Move(to: 1..2, at_: 1..2):\n    let c = to\n    got = got | {{c}}\n\
             action Turn:\n    at = 3 - at\n{line}\nexpect \"r\": eventually len(got) == 2\n"
        )
    };
    for line in [
        "fair for each to in 1..2: Move(_, to)\nfair for each c in 1..2: Move(c, _)",
        "fair for each at_ in 1..2: Move(at_, 3 - at_)",
        "fair for each c in 1..2: Move(c, _) when c in {1, 2}",
        "fair for each at in 1..2: Move(at, at)",
    ] {
        assert!(holds(&src(line)), "{line}");
    }
    // The variable goes round, so no value of it is asked for all the time.
    assert!(!holds(&src("fair: Turn\nfair: Move(at, _) when at == 2")));
    assert!(holds(&src(
        "fair: Turn\nfair: Move(1, _)\nstrongly fair: Move(at, _) when at == 2"
    )));
}

/// Values and conditions are read before the step.
#[test]
fn before_the_step() {
    let src = |line: &str| {
        format!(
            "var x: 0..3 = 0\naction Set(to: 0..3):\n    when to == x + 1 or to == 0 and x > 0\n    \
             x = to\n{line}\nexpect \"r\": eventually x == 3\n"
        )
    };
    assert!(!holds(&src("fair: Set")));
    assert!(!holds(&src("fair: Set(x + 1) when x < 3")));
    assert!(holds(&src(
        "fair: Set(1)\nstrongly fair: Set(2)\nstrongly fair: Set(3)"
    )));
    let each = "strongly fair for each n in 0..2: Set(x + 1) when x == n";
    assert!(holds(&src(each)));
    assert!(!holds(&src(&each.replace("0..2", "0..1"))));
}

/// An error in a value or a condition is one of the rule. Conditions come
/// first.
#[test]
fn errors_in_values() {
    let src = |line: &str| {
        format!(
            "var x: 0..2 = 0\nvar has: map 0..1 to 0..2 = {{0: 1, 1: 2}}\n\
             action Set(to: 0..2):\n    x = to\n{line}\nexpect \"r\": eventually x == 2\n"
        )
    };
    let wrong = "`fair` in line 5 could not be evaluated: 2 is not a key of this map";
    for line in [
        "fair: Set(has[x])",
        "fair: Set when has[x] == 1",
        "fair: Set(has[x]) when x >= 0",
        "fair: (Set when has[x] == 1) when x >= 0",
    ] {
        assert_eq!(unknown(&src(line)), wrong, "{line}");
    }
    for line in [
        "fair: Set(has[x]) when x < 2",
        "fair: (Set when has[x] >= 0) when x < 2",
        "fair: Set(has[x]) when x in has",
    ] {
        let found = report(&src(line));
        assert!(matches!(verdict(&found), Verdict::Fails(_)), "{line}");
    }
    // Where the action is not possible, nobody asks.
    let line = src("fair: Set(has[x])").replace("x = to", "when x < 2 and to > x\n    x = to");
    assert!(holds(&line));
}

/// `Go(2)` goes wrong and `Go(1)` does not, or the other way round.
#[test]
fn steps_that_go_wrong() {
    let src = |given: &str| {
        format!(
            "var n: int = 0\nvar x: 0..1 = 0\naction Go(k: 1..2):\n    when n == 0\n    \
             if k == 2:\n        n += 5\n    else:\n        n = 1\n\
             action Skip:\n    x = 1 - x\nfair: Go({given})\nfair: Skip\n\
             expect \"r\": eventually n == 1\ncheck:\n    int in 0..2\n    deadlock off\n"
        )
    };
    let run = |given: &str| {
        let report = qedo_checker::check(&src(given)).unwrap().remove(0);
        match verdict(&report) {
            Verdict::Holds => "holds",
            Verdict::Fails(_) => "fails",
            _ => "unknown",
        }
    };
    // What comes after the step that went wrong is not known, so a run that
    // stays there owes it, and is none.
    assert_eq!(run("1"), "holds");
    assert_eq!(run("2"), "holds");
}

/// Two values that lead to the same state are the same step, unless they send
/// something else.
#[test]
fn the_same_step() {
    let src = |send: &str, rule: &str| {
        format!(
            "type Msg = Hi(n: 1..2)\nchannel net: Msg max 1\nactor Cat:\n    \
             var n: 0..1 = 0\n    on Hi(_) from net:\n        n = n\nactor Kid:\n    \
             var x: 0..1 = 0\n    action Go(k: 1..2):\n        x = 1 - x\n{send}\
             strongly fair: Kid.Go(1)\nexpect \"r\": always eventually {rule}\n"
        )
    };
    let same = src("", "Kid.x == 1");
    assert!(holds(&same));
    let monitor = "monitor \"m\":\n    var k: 0..1 = 0\n    on Kid.Go:\n        k = 1 - k\n";
    assert!(holds(&format!("{same}{monitor}")));
    let sends = |rule| holds(&src("        send Hi(k) on net\n", rule));
    assert!(sends("Kid.x == 1"));
    assert!(sends("last step is (Kid sends Hi(1))"));
    assert!(!sends("last step is (Kid sends Hi(2))"));
}

/// What `ignore` names does not tell steps apart.
#[test]
fn ignored() {
    let src = "var x: 0..1 = 0\nvar log: 0..2 = 0\naction Up(k: 1..2):\n    log = k\n    x = 1\n\
        action Log:\n    log = 0\nfair: Up(2)\nexpect \"r\": eventually x == 1\n\
        check:\n    deadlock off\n    ignore log\n";
    let report = qedo_checker::check(src).unwrap().remove(0);
    assert!(matches!(verdict(&report), Verdict::Holds));
    // A condition reads it.
    let src = src.replace("Up(2)", "Up(2) when log == 0");
    let report = qedo_checker::check(&src).unwrap().remove(0);
    let notes = &report.model.notes;
    assert!(notes.iter().any(|n| n.contains("log")), "{notes:?}");
}

#[test]
fn copies_of_an_actor() {
    let src = |line: &str| {
        format!(
            "var lit: bool = false\nactor Kid count 2:\n    var n: 0..2 = 0\n    \
             action Set(to: 0..2):\n        when n == 0 and to in {{0, me.id}}\n        n = to\n\
             action Turn:\n    lit = not lit\n{line}\n\
             expect \"r\": eventually all k in Kid: k.n == k.id\n"
        )
    };
    for (line, want) in [
        ("fair for each k in Kid: k.Set(k.id)", true),
        ("fair for each k in Kid: k.Set(k.id) when k.n == 0", true),
        ("fair for each i in 1..2: Kid[i].Set(i)", true),
        ("fair: Kid[1].Set(1)\nfair: Kid[2].Set(2)", true),
        ("fair for each k in Kid: k.Set(3 - k.id)", false),
        ("fair: Kid[1].Set(1)", false),
        ("fair: Kid.Set(1)\nfair: Kid.Set(2)", true),
        ("fair: Kid[1].Set(1) or Kid[2].Set(2)", true),
        ("fair: Kid.Set(_)", true),
    ] {
        assert_eq!(holds(&src(line)), want, "{line}");
    }
}

/// A line may ask what is in a channel, which a step may not.
#[test]
fn channels_and_definitions() {
    let src =
        "type Msg = Hi(n: 1..2)\nchannel net: Msg max 2\nvar sent: 0..2 = 0\nvar got: 0..1 = 0\n\
        def full = len(net) == 2\ndef other(n: 0..1) = 1 - n\n\
        action Put(n: 1..2):\n    when sent < 2\n    sent += 1\n    send Hi(n) on net\n\
        action Set(to: 0..1):\n    got = to\n\
        fair: Put\nfair: Set(other(0)) when full\nexpect \"r\": eventually got == 1\n";
    assert!(holds(src));
    assert!(!holds(&src.replace("other(0)", "other(1)")));
    assert!(!holds(&src.replace("when full", "when not full")));
}

/// Without a rule about runs, such a line changes nothing, and the copies stay
/// interchangeable.
#[test]
fn rules_about_states() {
    let src = "actor Kid count 3:\n    var n: 0..2 = 0\n    action Up(k: 1..2):\n        n = k\n\
        fair for each k in Kid: k.Up(k.n) when k.n > 0\nexpect \"r\": all k in Kid: k.n < 3\n";
    let report = report(src);
    assert!(matches!(verdict(&report), Verdict::Holds));
    assert!(report.model.symmetry.is_some() || report.states < 27);
}

#[test]
fn explanations() {
    let src = |line: &str, rule: &str| {
        format!(
            "var x: 0..2 = 0\nvar y: 0..2 = 0\naction Go(k: 0..2):\n    y = k\n\
             action Turn:\n    x = 1 - x\n{line}\nexpect \"r\": {rule}\n"
        )
    };
    let find = |line: &str, rule: &str| {
        let lines = why(&src(line, rule));
        let of_go = lines.iter().find(|l| l.starts_with("Go"));
        of_go.cloned().unwrap_or_else(|| format!("{lines:?}"))
    };
    let hint = "; `strongly fair` would not allow this run";
    assert_eq!(
        find(
            "fair: Turn\nfair: Go(2) when x == 1",
            "(eventually always last step is Turn) implies eventually y == 2"
        ),
        format!(
            "Go could happen while this repeats, but only now and then with a change that \
             `fair` in line 8 asks for, so that does not force it{hint}"
        )
    );
    assert_eq!(
        find("fair: Turn\nfair: Go(2) when x == 2", "eventually y == 2"),
        "Go could happen while this repeats, but never with a change that `fair` in line 8 asks for"
    );
    assert_eq!(
        find(
            "fair: Turn\nfair: Go(2) when x == 2",
            "(always eventually y == 1) implies eventually always y == 1"
        ),
        "Go happens while this repeats, but not with a change that `fair` in line 8 asks for"
    );
    assert_eq!(
        find(
            "fair: Turn\nfair: Go(2) when x == 1",
            "(always eventually y == 1) implies eventually y == 2 or eventually always y == 1"
        ),
        format!("Go happens while this repeats, but not with a change that `fair` in line 8 asks for{hint}")
    );
    assert_eq!(
        find(
            "fair: Turn\nfair for each k in 1..2: Go(k) when (x == 1 or k == 1)",
            "eventually y == 2"
        ),
        format!(
            "Go happens while this repeats, but not with every change that `fair` in line \
             8 asks for{hint}"
        )
    );
}

/// A step that does what the line asks, but changes nothing.
#[test]
fn steps_without_a_change() {
    let find = |takes: &str, line: &str| {
        let src = format!(
            "var x: 0..2 = 0\nvar b: bool = false\naction Set(k: 1..2):\n    x = {takes}\n\
             action T:\n    b = not b\nfair: T\n{line}\n\
             expect \"r\": (always eventually last step is Set) implies always eventually x == 0\n"
        );
        let lines = why(&src);
        let of_set = lines.iter().find(|l| l.starts_with("Set"));
        of_set.cloned().unwrap_or_else(|| format!("{lines:?}"))
    };
    for takes in ["k", "max(x, k)"] {
        assert_eq!(
            find(takes, "fair: Set(1)"),
            "Set happens while this repeats, but not with a change that `fair` in line 8 asks for"
        );
    }
    // Any value is the same as no brackets.
    for line in ["fair: Set", "fair: Set(_)"] {
        assert_eq!(
            find("max(x, k)", line),
            "Set happens while this repeats, but it changes nothing that counts for `fair` in \
             line 8"
        );
    }
}

/// Another action keeps the promise for one of the values.
#[test]
fn kept_by_another_action() {
    let lines = why(
        "var x: 0..2 = 0\nvar y: 0..1 = 0\nvar z: bool = false\naction A(k: 0..2):\n    x = k\n\
         action B:\n    y = 1 - y\naction Z:\n    z = not z\nfair: Z\n\
         fair for each k in 1..2: (A(k) when z) or (B when k == 1)\n\
         expect \"r\": (always eventually last step is A) implies eventually x > 0\n",
    );
    let of_a = lines.iter().find(|l| l.starts_with("A "));
    assert_eq!(
        of_a.map(String::as_str),
        Some(
            "A happens while this repeats, but not with a change that `fair` in line 11 asks \
             for; `strongly fair` would not allow this run"
        )
    );
}

/// No step of the action is left where it is possible, so nobody knows what
/// comes after it.
#[test]
fn all_steps_cut() {
    assert!(holds(
        r#"var n: int = 0
var b: bool = false
action Go(k: 1..2):
    n = 5 * k
action T:
    b = not b
fair: T
fair: Go(2)
expect "r": eventually n == 5
check:
    int in 0..4
    deadlock off
"#
    ));
}

/// A run may leave a promise out if it visits a state where nothing could keep
/// it. A step without an edge that would keep another promise does not count.
#[test]
fn another_promise_of_a_cut_step() {
    let found = report(
        r#"var n: int = 0
var y: 0..1 = 0
var z: bool = false
var c: bool = false
action S:
    z = not z
action T (unfair):
    c = not c
action P:
    y = 1
action Go(k: 1..2):
    n = 5 * k
fair: P when not c
fair: Go(1) when c
expect "r": eventually y == 1
check:
    int in 0..4
    deadlock off
"#,
    );
    let Verdict::Fails(run) = verdict(&found) else {
        panic!("{found:?}")
    };
    let repeated = &run.steps[run.loop_start.unwrap() + 1..];
    let took = |action: u32| repeated.iter().any(|step| step.unit == Some(action));
    assert!(took(0) && took(1));
}

/// Which line and which of its parts an explanation is about.
#[test]
fn the_most_useful_line() {
    let find = |src: &str| why(src).join("\n");
    let hint = "; `strongly fair` would not allow this run";
    let never = "but never with a change that `fair` in line 7 asks for";
    let seldom = "but only now and then with a change that `fair` in line";
    let not = "but not with a change that `fair` in line 12 asks for";
    // Another action keeps the promise, but this one never would.
    let kept = r#"var x: 0..2 = 0
var y: 0..1 = 0
action A(k: 1..2):
    x = k
action B:
    y = 1 - y
fair: (A(1) when y == 3) or B
expect "r": eventually x > 0
"#;
    let each = "fair for each k in 1..2: (A(k) when y == 3) or (B when k == 1)";
    let each = kept.replace("fair: (A(1) when y == 3) or B", each);
    for src in [kept, &each] {
        assert_eq!(
            find(src),
            format!("A could happen while this repeats, {never}")
        );
    }
    // The step that is asked for leaves the range.
    assert_eq!(
        find(
            r#"var n: int = 0
var b: bool = false
action Go(k: 0..2):
    n = 5 * k
action T:
    b = not b
fair: T
fair: Go(2) when b
expect "r": eventually n == 5
check:
    int in 0..4
    deadlock off
"#
        ),
        format!(
            "Go could happen while this repeats, {seldom} 8 asks for, so that does not force \
             it{hint}"
        )
    );
    // One line, but it asks for only one of the two.
    let lines = find(
        r#"var x: 0..1 = 0
var b: bool = false
var c: bool = false
action A:
    x = 1
action B:
    x = 1
action T:
    b = not b
fair: T
fair: (A when c) or (B when b)
expect "r": eventually x == 1
"#,
    );
    let lines: Vec<&str> = lines.lines().collect();
    let b = format!(
        "B could happen while this repeats, {seldom} 11 asks for, so that does not force it{hint}"
    );
    let a = "A could happen while this repeats, but never with a change that `fair` in line 11 \
             asks for";
    assert_eq!(lines, [&b, a]);
    // One promise of the line is kept by another action, though this one could
    // always keep it.
    assert_eq!(
        find(
            r#"var x: 0..2 = 0
var y: 0..1 = 0
var b: bool = false
action A(k: 1..2):
    x = k
action B:
    y = 1 - y
action T:
    b = not b
fair: T
fair for each k in 1..2: (A(k) when (k == 1 or b)) or (B when k == 1)
expect "r": eventually x > 0
"#
        ),
        format!(
            "A could happen while this repeats, but only now and then with some changes that \
             `fair` in line 11 asks for, so that does not force them{hint}"
        )
    );
    // What the line asks for can only go wrong, also where another value leaves
    // the range.
    for src in [
        r#"var x: 0..2 = 0
var b: bool = false
action Go(k: 1..2):
    when k == 1 or b
    assert k != 2
    x = k
action T:
    b = not b
fair: T
fair: Go(2)
expect "r": eventually x > 0
"#,
        r#"var n: int = 0
var b: bool = false
action Go(k: 1..3):
    when k == 1 or b
    assert k != 2
    n = 3 * k
action T:
    b = not b
fair: T
fair: Go(2)
expect "r": eventually n > 0
check:
    int in 0..4
    deadlock off
"#,
    ] {
        assert_eq!(
            find(src),
            "Go could happen while this repeats, but never with a change that `fair` in line 10 \
             asks for"
        );
    }
    // The whole action is also in the line.
    assert_eq!(
        find(
            r#"var x: 0..2 = 0
var b: bool = false
action A(k: 1..2):
    when b
    x = k
action T:
    b = not b
fair: T
fair: A(1) or A
expect "r": eventually x > 0
"#
        ),
        format!(
            "A could happen while this repeats, but only now and then, so `fair` in line 9 does \
             not force it{hint}"
        )
    );
    // It keeps one line, and not the other one.
    assert_eq!(
        find(
            r#"var x: 0..2 = 0
var b: bool = false
action A(k: 1..2):
    x = k
action R:
    x = 0
action T:
    b = not b
fair: R
fair: T
fair: A(1)
fair: A(2) when b
expect "r": eventually x == 2
"#
        ),
        format!("A happens while this repeats, {not}{hint}")
    );
    // Both lines never ask for it, but the second one could be kept.
    let lines = find(
        r#"var x: 0..2 = 0
var y: 0..1 = 0
var b: bool = false
action A(k: 0..2):
    x = k
action C:
    y = 1
action T:
    b = not b
fair: T
fair: A(1) when x == 1
fair: (A(2) when x == 2) or (C when b)
expect "r": (always eventually last step is A) implies eventually x == 2 or y == 1
"#,
    );
    let a = lines.lines().find(|l| l.starts_with("A "));
    let wanted = format!("A happens while this repeats, {not}{hint}");
    assert_eq!(a, Some(wanted.as_str()));
}

#[test]
fn what_a_rule_relies_on() {
    let relies = |line: &str, rule: &str| {
        let report = report(&held(line, rule));
        let found = report.results.iter().find(|r| r.name == "r").unwrap();
        found.relies.clone().unwrap_or_default()
    };
    let line = "fair for each c in 1..2: Back(c, _)";
    assert_eq!(
        relies(line, BACK),
        "a change by Back as line 11 asks happens some day if it stays possible"
    );
    let line = "fair for each c in 1..2: Back(c, _) or Skip";
    assert_eq!(
        relies(line, "eventually up or held[1] != 0 or held[2] != 0"),
        "a change by Back or Skip as line 11 asks happens some day if it stays possible"
    );
}

/// `some c in 1..2: …` is one promise, which a step for any value keeps.
#[test]
fn some_value() {
    let back = |c: u32| format!("held[{c}] > 0 leads to held[{c}] == 0");
    // A client that comes back at once can keep the promise alone.
    let line = "fair: some c in 1..2: Back(c, held[c]) when held[c] > 0";
    assert!(!holds(&held(line, BACK)));
    assert!(holds(&held(&line.replace(": some", " for each"), BACK)));
    assert!(holds(&held(
        line,
        "always eventually (held[1] == 0 or held[2] == 0)"
    )));
    // Each way to write what `Back(1, _) or Back(2, _)` says.
    for (line, one, two) in [
        ("some c in 1..2 where c != 1: Back(c, _)", false, true),
        ("some c in 1..2 where c != 1: Back(3 - c, _)", true, false),
        ("some c, d in 1..2 where c < d: Back(c, _)", true, false),
        (
            "some c in 1..2: some d in 1..2 where c < d: Back(d, _)",
            false,
            true,
        ),
        ("some d in 1..2: Back(1, _)", true, false),
        ("(some c in {}: Back(c, _)) or Back(1, _)", true, false),
        (
            "(some c in 1..2: Back(c, _)) when held[1] == 0",
            false,
            false,
        ),
        ("some c in 1..2: (Back(c, _) when c == 2)", false, true),
        ("some c in 1..2: Back(c, _)", false, false),
    ] {
        let line = format!("fair: {line}");
        assert_eq!(holds(&held(&line, &back(1))), one, "{line}");
        assert_eq!(holds(&held(&line, &back(2))), two, "{line}");
    }
    // A promise for each `c`, and a choice of `d` in each.
    for (line, want) in [
        ("some d in 1..2: Back(c, d)", true),
        ("some d in 1..2 where d != c: Back(d, _)", true),
        ("some d in 1..2 where d == 1: Back(c, d)", false),
        ("some d in 1..2 where d > c: Back(d, _)", false),
    ] {
        let line = format!("fair for each c in 1..2: {line}");
        assert_eq!(holds(&held(&line, BACK)), want, "{line}");
    }
}

#[test]
fn some_copy() {
    let src = |count: u32, line: &str, rule: &str| {
        format!(
            "actor Kid count {count}:\n    var n: 0..1 = 0\n    action Up:\n        n = 1 - n\n\
             {line}\nexpect \"r\": {rule}\n"
        )
    };
    let all = "for each k in Kid: eventually k.n == 1";
    let any = "eventually some k in Kid: k.n == 1";
    let line = "fair: some k in Kid: k.Up";
    assert!(holds(&src(2, line, any)));
    assert!(!holds(&src(2, line, all)));
    assert!(holds(&src(2, "fair for each k in Kid: k.Up", all)));
    // Many copies are not all named.
    let first = "eventually Kid[1].n == 1 and Kid[1].n == 0";
    let line = |max: u32| format!("fair: some k in Kid where k.id <= {max}: k.Up");
    let relies = |max| {
        let report = report(&src(4, &line(max), any));
        let found = report.results.iter().find(|r| r.name == "r").unwrap();
        found.relies.clone().unwrap_or_default()
    };
    assert!(!holds(&src(4, &line(4), first)));
    let about =
        |names: &str| format!("a change by {names} (line 5) happens some day if it stays possible");
    assert_eq!(relies(3), about("Kid[1].Up or Kid[2].Up or Kid[3].Up"));
    assert_eq!(relies(4), about("Kid.Up"));
    // Only the copies of the same action count.
    let line = "fair: (some k in Kid where k.id < 4: k.Up) or Kid[4].Down";
    let down = "    action Down:\n        n = 0\n";
    let found = report(&src(4, line, any).replace(line, &format!("{down}{line}")));
    let found = found.results.into_iter().find(|r| r.name == "r").unwrap();
    let relies = found.relies.unwrap_or_default();
    assert!(
        relies.contains("Kid[1].Up or Kid[2].Up or Kid[3].Up or Kid[4].Down"),
        "{relies}"
    );
    // The same copy counts once.
    let line = "fair: some x in 1..5: (Kid[1].Up when Kid[2].n < x)";
    let rule = "eventually Kid[1].n == 1";
    let report = report(&src(2, line, rule));
    let found = report.results.iter().find(|r| r.name == "r").unwrap();
    let want = "a change by Kid[1].Up as line 5 asks happens some day if it stays possible";
    assert_eq!(found.relies.as_deref(), Some(want));
}

/// The note names the use of a file, whose constants may differ.
#[test]
fn some_of_nothing_in_a_file() {
    let file = "const S = {1, 2}\nvar a: 0..2 = 0\naction Go(k: 1..2):\n    a = k\n\
        fair: some k in S: Go(k)\n";
    let options = Options {
        load: Some(std::sync::Arc::new(|_: &str| Ok(file.to_owned()))),
        ..Options::default()
    };
    let note = |name: &str| {
        format!(
            "`fair` in line 5 of k.qed promises nothing about `{name}.Go`, because its `some` \
             has no values to choose from."
        )
    };
    let notes = |b: &str| {
        let src = format!(
            "use \"k.qed\" as A with S = {{}}\nuse \"k.qed\" as B{b}\nexpect \"r\": eventually B.a > 0\n"
        );
        let report = qedo_checker::check_with(&src, &options).unwrap().remove(0);
        let all = report.model.notes.into_iter();
        all.filter(|n| n.contains("nothing")).collect::<Vec<_>>()
    };
    assert_eq!(notes(""), [note("A")]);
    assert_eq!(notes(" with S = {}"), [note("A"), note("B")]);
}

#[test]
fn some_of_nothing_for_an_actor() {
    let src = "actor Kid count 2:\n    var n: 0..1 = 0\n    action Up:\n        n = 1\n\
        var up: bool = false\naction Flip:\n    up = not up\n\
        fair: (some k in Kid where k.id > 2: k.Up) or Flip\n\
        expect \"r\": eventually some k in Kid: k.n == 1\n";
    let kid = "`fair` in line 8 promises nothing about `Kid.Up`, because its `some` has no values \
        to choose from.";
    let notes = notes(src);
    assert!(notes.iter().any(|n| n == kid), "{notes:?}");
    let last = why(src).pop().unwrap();
    let nothing = "but no `fair` line promises anything about them, so nothing forces them";
    assert!(last.ends_with(nothing), "{last}");
}

/// Each part of a line knows the names around it, and no others. A name hides
/// a variable, a constant or another name only there.
#[test]
fn names_of_some() {
    let src = |line: &str| {
        format!(
            "const s = {{2}}\nvar held: map 1..2 to 0..1 = {{1: 0, 2: 0}}\nvar c: 0..2 = 2\n\
             action Get(k: 1..2) (unfair):\n    held[k] = 1\n\
             action Back(k: 1..2):\n    when held[k] == 1\n    held[k] = 0\n{line}\n\
             expect \"r\": held[1] == 1 leads to held[1] == 0\n"
        )
    };
    for (line, want) in [
        // `c` after the brackets is the variable, which is 2.
        ("fair: (some c in {1}: Back(c)) when c == 2", true),
        ("fair: (some c in {1}: Back(c)) when c == 1", false),
        ("fair: some c in {1}: (Back(c) when c == 1)", true),
        ("fair: some c in {1}: (Back(c) when c == 2)", false),
        (
            "fair: (some c in {1}: Back(c) when c == 1) when c == 2",
            true,
        ),
        (
            "fair: some c in {1}: (some c in {c}: Back(c)) when c == 1",
            true,
        ),
        // The `c` of `for each`.
        (
            "fair for each c in 1..2: (some c in {3 - c}: Back(c)) when c == 2",
            true,
        ),
        (
            "fair for each c in 1..2: (some c in {3 - c}: Back(c)) when c == 1",
            false,
        ),
        // The set of a `some` can use the names around it.
        ("fair: some s in {{1}}: some i in s: Back(i)", true),
        ("fair: some i in s: Back(i)", false),
        ("fair for each s in {{1}, {2}}: some i in s: Back(i)", true),
        (
            "fair for each s in {{1}, {2}}: for each i in s: Back(i)",
            true,
        ),
        (
            "fair: some n in 1..2: some i in 1..n where i == n - 1: Back(i)",
            true,
        ),
    ] {
        assert_eq!(holds(&src(line)), want, "{line}");
    }
    // A definition without variables is fine.
    let line = "fair: some i in both where one(i): Back(i)";
    let defs = "def both = 1..2\ndef one(i: 1..2) = i == 1\n";
    assert!(holds(&src(line).replace(line, &format!("{defs}{line}"))));
    let nested = "expect \"r\": for each t in {{1}, {}}: for each i in t: \
                  held[i] == 1 leads to held[i] == 0\n";
    let src = src("fair for each i in 1..2: Back(i)").replace("expect \"r\"", "expect \"q\"");
    assert!(holds(&format!("{src}{nested}")));
}

/// An action that `some` names twice is one step of the promise.
#[test]
fn some_without_its_name() {
    let src = held("fair: some c in 1..2: Back or Back(c, _) or Skip", "true");
    let model = report(&src).model;
    assert_eq!(model.promises.len(), 1);
    assert_eq!(model.promises[0].steps.len(), 4);
}

#[test]
fn some_of_nothing() {
    let note = |line: &str| {
        let all = notes(&held(line, "true"));
        let all: Vec<_> = all.into_iter().filter(|n| n.contains("nothing")).collect();
        all.join("|")
    };
    let about = |names: &str| {
        format!(
            "`fair` in line 11 promises nothing about {names}, because its `some` has no \
             values to choose from."
        )
    };
    let some = &*about("`Back`");
    let each = &some.replace(
        "`some` has no values to choose from",
        "`for each` has no values to go through",
    );
    for (line, want) in [
        ("fair: some c in {}: Back(c, _)", some),
        ("fair: some c in 1..2 where c > 2: Back(c, _)", some),
        ("fair for each d in 1..2: some c in {}: Back(c, d)", some),
        ("fair for each d in {}: some c in {}: Back(c, d)", each),
        ("fair: (some c in {}: Back(c, _)) or Skip", some),
        (
            "fair for each d in 1..2: (some c in {}: Back(c, d) or Get(c, d) or Back(d, c)) or Skip",
            &about("`Back` or `Get`"),
        ),
        // `Back` is there with other values, or for the other `d`.
        ("fair: (some c in {}: Back(c, _)) or Back(1, _)", ""),
        (
            "fair for each d in 1..2: (some c in 1..2 where c > d: Back(c, _)) or Skip",
            "",
        ),
        (
            "fair for each c in 1..2: some d in 1..2 where d > c: Back(d, _)",
            "",
        ),
    ] {
        assert_eq!(note(line), want, "{line}");
    }
}

#[test]
fn notes_about_values() {
    let note = |line: &str| {
        let all = notes(&held(line, "true"));
        let mut all = all.into_iter().filter(|n| n.contains("promises nothing"));
        let one = all.next().unwrap_or_default();
        assert_eq!(all.next(), None, "{line}");
        one
    };
    let about = |name: &str, value: &str| {
        format!(
            "`fair` in line 11 promises nothing about `Back` with `{name}` = {value}, because \
             `{name}` never has this value."
        )
    };
    assert_eq!(note("fair: Back(3, _)"), about("c", "3"));
    assert_eq!(note("fair: Back(_, -1)"), about("n", "-1"));
    // Once, for the first value.
    assert_eq!(note("fair for each c in 2..5: Back(c, _)"), about("c", "3"));
    assert_eq!(
        note("fair for each c in 1..2: Back(c + 1, _)"),
        about("c", "3")
    );
    assert_eq!(
        note("fair for each c in {none, 1}: Back(c, _)"),
        about("c", "none")
    );
    for line in [
        "fair: Back(1, 2)",
        "fair: Back(held[1] + 5, 2)",
        "fair for each c in 1..2: Back(c, 3 - c)",
    ] {
        assert_eq!(note(line), "", "{line}");
    }
}

#[test]
fn mistakes() {
    let pre = "const N = 1\nvar x: 0..2 = 0\nvar lit: bool = true\nvar has: map 1..2 to 0..2 = {1: 0, 2: 0}\n\
        actor Kid count 2:\n    var n: 0..1 = 0\n    action Up(k: 1..2):\n        n = 1\n    \
        action Rest:\n        n = 0\n\
        monitor \"m\":\n    var seen: 0..1 = 0\n    on Go:\n        seen = 1\n\
        def before = was x\ndef can = enabled Go\ndef hidden = can\ndef last = last step is Go\n\
        action Go:\n    x = 1\naction Take(k: 1..2, s: set of 1..2):\n    x = k\n";
    let one_state = "a `fair` line is about one state, so it cannot use `was` or `last step is`";
    let enabled = "a `fair` line cannot use `enabled`";
    let each = "`for each` has to come first in a `fair` line";
    let truth = |not: &str| format!("the condition after `when` must be true or false, not {not}");
    for (line, want) in [
        (
            "fair for each _ in 1..2: Take(_, {1})",
            "`_` stands for any value in a `fair` line, so it is no name here",
        ),
        ("fair: Take(1)", "`Take` takes 2 value(s), not 1"),
        ("fair: Take()", "`Take` takes 2 value(s), not 0"),
        ("fair: Go(1)", "`Go` takes 0 value(s), not 1"),
        ("fair: Go()", "(the model compiled)"),
        ("fair: Kid[1].Up(1, 2)", "`Up` takes 1 value(s), not 2"),
        (
            "fair: Take(k: 1, _)",
            "the values in a `fair` line have no names",
        ),
        (
            "fair: Take(lit, _)",
            "`k` of `Take` is 1..2, and this is bool",
        ),
        (
            "fair: Take(true, _)",
            "`k` of `Take` is 1..2, and this is true",
        ),
        (
            "fair: Take(_, 1)",
            "`s` of `Take` is set of 1..2, and this is 1",
        ),
        ("fair: Take(_, has)", "(the model compiled)"),
        ("fair: Take(N, {N})", "(the model compiled)"),
        (
            "fair for each v in {none, true}: Take(v, _)",
            "(the model compiled)",
        ),
        ("fair: Go when x", &truth("0..2")),
        ("fair: Go when 1", &truth("1")),
        ("fair: Go when has[1]", &truth("0..2")),
        ("fair: Go when has[1] + 1", &truth("int")),
        ("fair: Go when was x == 1", one_state),
        ("fair: Take(was x, _)", one_state),
        ("fair: Go when before == 1", one_state),
        ("fair: Go when last", one_state),
        ("fair: Go when enabled Go", enabled),
        ("fair: Go when hidden", enabled),
        (
            "fair: Go when me == 1",
            "`me` is only meaningful inside an actor",
        ),
        ("fair: Go when seen == 1", "`seen` is not defined"),
        ("fair: Go when m.seen == 1", "`m` is not defined"),
        (
            "fair for each k in Kid: k.Rest when n == 1",
            "`n` is not defined",
        ),
        // The parameters are not known.
        ("fair: Take(_, _) when k == 1", "`k` is not defined"),
        ("fair: Take(1, {k})", "`k` is not defined"),
        (
            "fair for each v in {}: Go when Nope",
            "`Nope` is not defined",
        ),
        (
            "fair for each v in {}: Take(Nope, _)",
            "`Nope` is not defined",
        ),
        (
            "fair for each v in {}: Take(v)",
            "`Take` takes 2 value(s), not 1",
        ),
        (
            "fair: Take(_ + 1, _)",
            "`_` is no value: it is for a `case` pattern, or for a whole value in a `fair` line or after `enabled`",
        ),
        ("fair: (for each v in 1..2: Take(v, _)) when lit", each),
        ("fair: some v in 1..2: for each w in 1..2: Take(v, _)", each),
        (
            "fair: some _ in 1..2: Take(_, {1})",
            "`_` stands for any value in a `fair` line, so it is no name here",
        ),
        // A `when` after the brackets of `some` does not know its name.
        (
            "fair: (some v in 1..2: Take(v, _)) when v == 1",
            "`v` is not defined",
        ),
        (
            "fair: (some v in 1..2: (some w in 1..2: Take(v, {w})) when w == v) when lit",
            "`w` is not defined",
        ),
        (
            "fair for each v in {}: some w in Nope: Take(v, _)",
            "`Nope` is not defined",
        ),
        (
            "fair for each v in {} where Nope: Take(v, _)",
            "`Nope` is not defined",
        ),
        (
            "fair: some s in {{1}, 2}: some i in s: Take(i, _)",
            "`some` needs a fixed collection, not 2",
        ),
        (
            "fair: some v in 1: Take(v, _)",
            "`some` needs a fixed collection, not 1",
        ),
        (
            "fair for each v in 1: Take(v, _)",
            "`for each` needs a fixed collection, not 1",
        ),
        (
            "fair: some v in 1..x: Take(v, _)",
            "`x` is a variable, so it cannot be used here",
        ),
        ("fair: some v in {}: Take(Nope, _)", "`Nope` is not defined"),
        (
            "fair: some v in 1..2 where v: Take(v, _)",
            "a `where` condition must be true or false",
        ),
        (
            "fair: (some v in 1..2: Take(v, _)) or Take(v, _)",
            "`v` is not defined",
        ),
        ("fair: some k in Kid: k.Up(k.id)", "(the model compiled)"),
        (
            "fair for each v in {}: some w in 1..2: some u in Nope: Take(w, _)",
            "`Nope` is not defined",
        ),
        (
            "fair: some v in {}: some w in {v} where w == Nope: Take(w, _)",
            "`Nope` is not defined",
        ),
        (
            "fair for each v in {}: some w in {v} where w != v: Take(w, _)",
            "(the model compiled)",
        ),
        ("fair: Go or (for each v in 1..2: Take(v, _))", each),
        (
            "fair: Go when lit or Take(1, _)",
            "it is not clear whether this `or` belongs to the condition",
        ),
        (
            "fair: Go or Kid[1].Rest when lit",
            "it is not clear which actions this `when` is about",
        ),
    ] {
        assert_eq!(first_error(&format!("{pre}{line}\n")), want, "{line}");
    }
    // A set and a `where` read no variable through a definition, whatever the
    // values of the other names are.
    let state = "this needs the current state, so it cannot be used here";
    for each in ["{}", "1..2"] {
        for line in [
            "fair for each z in {each}: some k in busy: Take(k, _)",
            "fair for each z in {each}: for each k in busy: Take(k, _)",
            "fair for each z in {each} where big(z): Take(z, _)",
            "expect \"q\": for each z in {each}: for each k in busy: always x == k",
        ] {
            let line = line.replace("{each}", each);
            let defs = "def busy = {x}\ndef big(z: 1..2) = z > x\n";
            let errors = qedo_checker::check(&format!("{pre}{defs}{line}\n")).expect_err(&line);
            let errors: Vec<_> = errors.iter().map(|e| e.message.as_str()).collect();
            assert_eq!(errors, [state], "{line}");
        }
    }
    // Kinds are compared with the values, never without them.
    for line in [
        "expect \"q\": for each a in {none, 1, 2} where none not in {a, 1}: always x < 3",
        "expect \"q\": for each p in Kid where Kid[1] in {p, 1}: always x < 3",
        "expect \"q\": for each a in {}: for each b in {1} where none in {a, 1}: always x < 3",
        "fair for each v in {none, 1}: for each w in {none, 1} where w != v and none in {v, 1}: Go",
        "fair: some v in {none, 1} where none in {v, 1}: Go",
        "fair for each v in {none, 1}: Go when none in {v, 1}",
        "fair for each v in {}: some k in {1} where none in {v, 1}: Go",
    ] {
        let what = first_error(&format!("{pre}{line}\n"));
        assert_eq!(what, "(the model compiled)", "{line}");
    }
    let never = "these can never be equal: the left side is Kid, the right side is 1";
    let line = "fair: some v in 1..2: Go when Kid[v] == 1";
    assert_eq!(first_error(&format!("{pre}{line}\n")), never);
    // One mistake does not hide the next.
    let line = "fair: Take(1) or Go(2) or (Go when Nope) or Kid[1].Up(Nope)\n";
    let errors = qedo_checker::check(&format!("{pre}{line}")).expect_err("mistakes");
    let errors: Vec<_> = errors.iter().map(|e| e.message.as_str()).collect();
    assert_eq!(
        errors,
        [
            "`Take` takes 2 value(s), not 1",
            "`Go` takes 0 value(s), not 1",
            "`Nope` is not defined",
            "`Nope` is not defined",
        ]
    );
    // Nor is one said twice.
    let red = |line: &str| {
        let src = format!("{pre}type Colour = red | blue\n{line}\n");
        let errors = qedo_checker::check(&src).expect_err(line);
        errors.into_iter().map(|e| e.message).collect::<Vec<_>>()
    };
    let never = "these can never be equal: the left side is 0..2, the right side is";
    let (red_, none) = (format!("{never} red"), format!("{never} none"));
    for each in ["fair:", "fair for each v in 1..2:", "fair: some v in 1..2:"] {
        let line = format!("{each} (Go when x == red) or (Take(1, _) when x == none)");
        assert_eq!(red(&line), [&*red_, &none], "{line}");
        let line = format!("{each} (Go when x == red) or (Go when x)");
        assert_eq!(red(&line), [&*red_, &truth("0..2")], "{line}");
        let line = format!("{each} Go when len({{x == red}})");
        assert_eq!(red(&line), [&*red_], "{line}");
        let line = format!("{each} Take(x == red, _)");
        assert_eq!(red(&line), [&*red_], "{line}");
    }
    for each in ["fair:", "fair for each w in {}:", "fair for each w in {1}:"] {
        let line = "(some v in Nope: Take(v, _) or Go) or (some v in Non: Go)";
        let line = format!("{each} {line}");
        let want = ["`Nope` is not defined", "`Non` is not defined"];
        assert_eq!(red(&line), want, "{line}");
    }
}

#[test]
fn one_message_with_help() {
    let errors = |line: &str| {
        let src = format!("var x: 0..2 = 0\naction Go:\n    x = 1\n{line}\n");
        qedo_checker::check(&src).unwrap_err()
    };
    let found = errors("fair: Go(1)");
    assert_eq!(found[0].help.as_deref(), Some("leave the brackets out"));
    // Not one for each value.
    for line in [
        "fair for each c in 1..3: Go when c",
        "fair: some c in 1..3: Go when c",
        "fair for each d in 1..3: some c in 1..3 where c: Go",
    ] {
        let found = errors(line);
        assert_eq!(found.len(), 1, "{found:?}");
    }
}
