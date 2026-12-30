//! `ignore all but e`: of the variables, only the value of `e` tells states
//! apart.
use qedo_checker::explore::Options;
use qedo_checker::{Report, Verdict};

fn report(src: &str) -> Report {
    match qedo_checker::check(src) {
        Ok(mut reports) => reports.remove(0),
        Err(errors) => panic!("{errors:?}\n{src}"),
    }
}

fn states(src: &str) -> usize {
    report(src).states
}

fn message(src: &str) -> String {
    let Err(errors) = qedo_checker::check(src) else {
        panic!("no error: {src}");
    };
    errors[0].message.clone()
}

/// The variables that the note names, or nothing.
fn note(src: &str) -> String {
    let report = report(src);
    let of = |n: &String| {
        let names = n.strip_prefix("`ignore all but`: a step or rule reads ")?;
        Some(
            names
                .split(", and it is not plain to see")
                .next()?
                .to_string(),
        )
    };
    report.model.notes.iter().find_map(of).unwrap_or_default()
}

const CLOCK: &str = "var h: 0..11 = 0
var days: 0..50 = 0
action Tick:
    h = (h + 1) mod 12
    days = min(days + 1, 50) if h == 0 else days
";

#[test]
fn only_the_value_counts() {
    let with = |check: &str| states(&format!("{CLOCK}check:\n    symmetry off\n{check}"));
    let all = with("");
    assert_eq!(all, 51 * 12);
    assert_eq!(with("    ignore all but (h, days)\n"), all);
    assert_eq!(with("    ignore all but h\n"), 12);
    assert_eq!(with("    ignore days\n"), 12);
    assert_eq!(with("    ignore all but (h, days mod 2)\n"), 24);
    // From 0 to 2, and 3 hours later the state is an old one.
    assert_eq!(with("    ignore all but h mod 3\n"), 3);
    assert_eq!(with("    ignore all but 0\n"), 1);
    // A simulation tells all states apart.
    let random = |ignore| with(&format!("    engine simulate\n    runs 3\n{ignore}"));
    assert_eq!(random("    ignore all but 0\n"), random(""));
}

/// All that is not a variable of the model still counts.
#[test]
fn what_is_no_variable_counts() {
    let with = |src: &str| {
        let ignored = states(&format!(
            "{src}check:\n    symmetry off\n    deadlock off\n    ignore all but 0\n"
        ));
        let kept = states(&format!(
            "{src}check:\n    symmetry off\n    deadlock off\n"
        ));
        (ignored, kept)
    };
    let queue = "type M = A | B\nvar x: 0..1 = 0\nchannel c: M max 1\naction S(m: M):\n    \
                 send m on c\n    x = 1\n";
    assert_eq!(with(queue), (3, 3));
    let process = "actor P:\n    var x: 0..1 = 0\n    action Flip:\n        x = 1 - x\n    \
                   process:\n        x = 1\n        then one\n        x = 0\n";
    assert_eq!(with(process), (3, 6));
    let timer = "actor P:\n    var x: 0..1 = 0\n    timer t: 0..2\n    action Go:\n        \
                 when t == none\n        t = 2\n        x = 1\n";
    // Off, and at 2, 1 and 0.
    assert_eq!(with(timer), (4, 4));
    let monitor = "var x: 0..3 = 0\naction Up:\n    when x < 3\n    x += 1\nmonitor \"m\":\n    \
                   var seen: 0..2 = 0\n    on Up:\n        seen = min(seen + 1, 2)\n";
    assert_eq!(with(monitor), (3, 4));
    let crash =
        "actor P:\n    var x: 0..1 = 0\n    action Up:\n        x = 1 - x\nactor Q pool 2:\n    \
                 var y: 0..1 = 0\naction New:\n    spawn Q\n";
    assert_eq!(with(crash).0, 3);
}

/// The variables of a model are those of its actors, too.
#[test]
fn copies() {
    let src = |e: &str| {
        format!(
            "actor P count 2:\n    var x: 0..2 = 0\n    action Up:\n        x = (x + 1) mod 3\n\
             check:\n    symmetry off\n    ignore all but {e}\n"
        )
    };
    assert_eq!(states(&src("map p in P: p.x")), 9);
    assert_eq!(states(&src("(P[1].x, P[2].x)")), 9);
    assert_eq!(states(&src("P[1].x")), 3);
    assert_eq!(states(&src("sum p in P: p.x")), 5);
    // With symmetry, copies that the expression does not name are alike.
    let alike = |e: &str| states(&src(e).replace("    symmetry off\n", ""));
    assert_eq!(alike("map p in P: p.x"), 6);
    assert_eq!(alike("sum p in P: p.x"), 5);
    let names = |e: &str| {
        states(&format!(
            "type V = a | b | c\nvar s: set of V = {{}}\nvar old: list of V max 6 = []\n\
             action T(v: V):\n    s = s - {{v}} if v in s else s | {{v}}\n    old = append(old, v) if len(old) < 6 else old\n\
             check:\n    ignore all but {e}\n"
        ))
    };
    // Sets with 0, 1, 2 and 3 names, and those that hold `a` by itself.
    assert_eq!(names("s"), 4);
    assert_eq!(names("(a in s, len(s))"), 6);
    assert_eq!(alike("P[1].x"), 3);
}

#[test]
fn verdicts_and_runs() {
    let src = |rule: &str, e: &str| {
        format!("{CLOCK}expect \"r\": {rule}\ncheck:\n    ignore all but {e}\n")
    };
    let steps = |rule: &str, e: &str| match report(&src(rule, e)).results.remove(0).verdict {
        Verdict::Fails(t) | Verdict::Witnessed(t) => t.steps.len().checked_sub(1),
        _ => None,
    };
    assert_eq!(steps("always h < 7", "h"), Some(7));
    assert_eq!(steps("possible h == 11", "(h, days mod 2)"), Some(11));
    assert_eq!(steps("always h < 12", "h"), None);
    // Too little is kept to find it, and the note says so.
    assert_eq!(steps("possible days == 2", "h"), None);
    assert_eq!(note(&src("possible days == 2", "h")), "`days`");
    // Runs go through steps that really follow each other.
    let run = report(&src(
        "possible (h == 5 and days mod 2 == 1)",
        "(h, days mod 2)",
    ));
    let Verdict::Witnessed(run) = &run.results[0].verdict else {
        panic!("not found");
    };
    assert_eq!(run.steps.len() - 1, 12 + 5);
    // One that repeats comes back to what is kept, with other values.
    let round = report(
        "var x: 0..3 = 0\naction Up:\n    x = (x + 1) mod 4\n\
         expect \"r\": eventually always x mod 2 == 0\ncheck:\n    ignore all but x mod 2\n",
    );
    let Verdict::Fails(run) = &round.results[0].verdict else {
        panic!("it holds");
    };
    assert!(run.loop_start.is_some());
    let text = qedo_checker::render(&round);
    assert!(!text.contains("leaves out"), "{text}");
}

/// A rule about what happens in the end, on states that count as the same.
#[test]
fn fair_lines_count_what_is_kept() {
    let src = |e: &str| {
        format!(
            "var x: 0..1 = 0\nvar n: 0..1 = 0\naction Up:\n    n = 1 - n\n    x = 1\n\
             action Turn (unfair):\n    n = 1 - n\nfair: Up\nexpect \"r\": eventually x == 1\n\
             check:\n    deadlock off\n    ignore all but {e}\n"
        )
    };
    let holds = |e: &str| matches!(report(&src(e)).results[0].verdict, Verdict::Holds);
    assert!(holds("(x, n)"));
    assert!(holds("x"));
    // `Up` does not change what is kept, so nothing is promised.
    let turn = src("x").replace("    x = 1\n", "    x = x\n");
    assert!(!matches!(report(&turn).results[0].verdict, Verdict::Holds));
}

/// A promise about one value of an action is kept only by a step that leads to
/// what that value leads to.
#[test]
fn fair_lines_about_a_value() {
    let src = |e: &str| {
        format!(
            "var x: 0..2 = 0\nvar log: 0..2 = 0\naction Up(k: 1..2):\n    x = k\n    log = k\n\
             action Back:\n    x = 0\nfair: Up(2)\nexpect \"r\": eventually x == 2\n\
             check:\n    ignore all but {e}\n"
        )
    };
    for e in ["x", "(x, 0)", "(x, log)"] {
        let verdict = report(&src(e)).results.remove(0).verdict;
        assert!(matches!(verdict, Verdict::Holds), "{e}");
    }
    let other = src("x").replace("fair: Up(2)", "fair: Up(1)");
    assert!(matches!(
        report(&other).results[0].verdict,
        Verdict::Fails(_)
    ));
}

/// A state outside of `explore only where` has no steps, so it must not stand
/// for one inside.
#[test]
fn states_outside_the_limit() {
    let src = "var x: 0..3 = 0\nvar far: bool = false\naction Away:\n    when x == 0\n    \
               far = true\n    x = 1\naction Up:\n    when x < 3 and not far\n    x += 1\n\
               expect \"r\": possible x == 3\ncheck:\n    deadlock off\n    \
               explore only where not far\n    ignore all but x\n";
    assert!(matches!(
        report(src).results[0].verdict,
        Verdict::Witnessed(_)
    ));
    assert_eq!(states(src), 5);
}

#[test]
fn one_state_without_a_value() {
    let src = |start: u8, engine: &str| {
        format!(
            "var x: 0..3 = {start}\naction Down:\n    when x > 0\n    x -= 1\ndone when x == 0\n\
             check:\n    ignore all but 6 / x\n{engine}"
        )
    };
    let error = |r: &Report| {
        let last = r.results.iter().find(|p| p.name == "no runtime errors");
        match &last.expect("a result").verdict {
            Verdict::Fails(t) => t.failure.clone().expect("a reason"),
            _ => String::new(),
        }
    };
    let says = "division by zero, in `ignore all but`";
    assert!(error(&report(&src(3, ""))).contains(says));
    assert!(error(&report(&src(3, "    engine simulate\n    runs 2\n"))).contains(says));
    assert!(qedo_checker::render(&report(&src(0, ""))).contains(&format!("Model error: {says}")));
}

/// The note names what something reads and what is not plainly kept as a whole.
#[test]
fn the_note() {
    let of = |model: &str, e: &str| {
        note(&format!("var x: 0..2 = 0\nvar y: 0..2 = 0\n{model}check:\n    deadlock off\n    ignore all but {e}\n"))
    };
    let step = "action A:\n    when x == 0\n    y = 1\n";
    assert_eq!(of(step, "x"), "");
    assert_eq!(of(step, "(y, x)"), "");
    assert_eq!(of(step, "(y, (0, x))"), "");
    assert_eq!(of(step, "y"), "`x`");
    assert_eq!(of(step, "x + 0"), "`x`");
    assert_eq!(of("action A:\n    y = x\n", "(y, 0)"), "`x`");
    // A step that only changes a variable by itself: only if it is kept in part.
    let count = "action A:\n    y = (y + 1) mod 3\n    x = 1\n";
    assert_eq!(of(count, "x"), "");
    assert_eq!(of(count, "(x, y mod 2)"), "`y`");
    let add = "action A:\n    when true\n    y += 1\n    x = 1\n";
    assert_eq!(of(add, "x"), "");
    assert_eq!(of(add, "y mod 2"), "`y`");
    // Through definitions, rules, `done when` and the limit.
    let def = "def low() = x == 0\naction A:\n    when low()\n    y = 1\n";
    assert_eq!(of(def, "y"), "`x`");
    assert_eq!(of("def low() = x == 0\n", "y"), "");
    assert_eq!(
        of(
            "def both() = (x, y)\naction A:\n    when x == y\n    y = 1\n",
            "both()"
        ),
        ""
    );
    // Whatever keeps all its parts, also through definitions.
    for e in [
        "Pair(a: x, b: y)",
        "[x, y]",
        "{(x, y)}",
        "both(x, y)",
        "Both { a: x, b: y }",
        "all_of()",
        "(0, twice(y), x)",
    ] {
        let defs = "type Both = { a: 0..2, b: 0..2 }\ntype Two = Pair(a: 0..2, b: 0..2) | One\ndef both(a: int, b: int) = (b, [a])\ndef all_of() = both(x, y)\ndef twice(a: int) = (a, a)\naction A:\n    when x == y\n    y = 1\n";
        assert_eq!(of(defs, e), "", "{e}");
    }
    for e in ["{x, y}", "x + y", "both(y, 1)", "sum(x, y)", "again(x)"] {
        let defs = "def both(a: int, b: int) = (b, [a])\ndef sum(a: int, b: int) = a + b\ndef again(a: int) = 0 if a == 0 else again(a - 1)\naction A:\n    when x == 0\n    y = 1\n";
        assert_eq!(of(defs, e), "`x`", "{e}");
    }
    assert_eq!(of("expect \"r\": always x < 3\n", "y"), "`x`");
    assert_eq!(of("done when x == 0 and y == 0\n", "0"), "`x` and `y`");
    // What can happen also depends on what a step only counts with.
    let asks = "expect \"r\": always enabled(A) or true\n";
    assert_eq!(of(&format!("{add}{asks}"), "x"), "`y`");
    // Copies.
    let copies = "actor P count 2:\n    var n: 0..1 = 0\n    action Up:\n        when n == 0\n        n = 1\n";
    assert_eq!(of(copies, "x"), "`P.n`");
    assert_eq!(of(copies, "map p in P: p.n"), "");
    // Read from outside, and set there.
    let outside = "actor P count 2:\n    var n: 0..1 = 0\naction A:\n    when all p in P: p.n == 0\n    y = 1\n";
    assert_eq!(of(outside, "y"), "`P.n`");
    let set = "actor P count 2:\n    var n: 0..1 = 0\naction A:\n    P[1].n += 1\n";
    assert_eq!(of(set, "x"), "");
    assert_eq!(of(set, "P[1].n"), "`P.n`");
    assert_eq!(of(copies, "(x, {p: p.n for p in P})"), "");
    assert_eq!(of(copies, "(P[1].n, P[2].n)"), "");
    assert_eq!(of(copies, "{1: p.n for p in P}"), "`P.n`");
    assert_eq!(of(copies, "(P[1].n, x)"), "`P.n`");
    // Not plain to see.
    assert_eq!(of(copies, "((P[1] if true else P[2]).n, P[2].n)"), "`P.n`");
    assert_eq!(of(copies, "map p in P: x"), "`P.n`");
    assert_eq!(of(copies, "map p in P where p.n == 1: p.n"), "`P.n`");
    assert_eq!(of(copies, "map p in {P[1]}: p.n"), "`P.n`");
    assert_eq!(of(copies, "{p: p.n for p in P if p.n == 1}"), "`P.n`");
    // Two variables of each copy, and through definitions.
    let two = "actor P count 2:\n    var n: 0..1 = 0\n    var k: 0..1 = 0\n    action Up:\n        when n == 0 and k == 0\n        n = 1\ndef both(q: P) = (q.k, q.n)\ndef every() = map q in P: both(q)\n";
    for e in [
        "map p in P: (p.n, p.k)",
        "map p in P: both(p)",
        "every()",
        "[both(p) for p in P]",
        "(map p in P: p.n, {p: [p.k] for p in P})",
        "map p in P: (p.n, map q in P: (x, q.k))",
        "(both(P[1]), both(P[2]))",
    ] {
        assert_eq!(of(two, e), "", "{e}");
    }
    for e in [
        "map p in P: p.n",
        "map p in P: (p.n, P[1].k)",
        "{both(p) for p in P}",
        "(both(P[1]), P[2].n)",
        "map p in P: (p.n, 0 if x == 0 else p.k)",
    ] {
        let names = if e.starts_with('{') {
            "`P.n` and `P.k`"
        } else {
            "`P.k`"
        };
        assert_eq!(of(two, e), names, "{e}");
    }
    // A step that only counts, as for a variable of the model.
    for up in ["n = (n + 1) mod 2", "n = min(n + 1, 1)", "n = 1 - P[1].n"] {
        let count = format!(
            "actor P count 2:\n    var n: 0..1 = 0\n    action Up:\n        {up}\n        x = 1\n"
        );
        assert_eq!(of(&count, "x"), "", "{up}");
        assert_eq!(of(&count, "(x, P[1].n)"), "`P.n`", "{up}");
    }
    // A field of a record or of another actor with the same name.
    let field = "type Box = { n: 0..1, k: 0..1 }\nvar r: Box = Box { n: 0, k: 0 }\nactor Q count 2:\n    var n: 0..1 = 0\nactor P count 2:\n    var n: 0..1 = 0\n    action Up:\n        n = 1\n        x = 1\naction A:\n    when r.n == 0 and Q[1].n == 0\n    y = 1\n";
    assert_eq!(of(field, "(r, x)"), "`Q.n`");
    let one = "actor P:\n    var n: 0..1 = 0\n    action Up:\n        when n == 0\n        n = 1\n";
    assert_eq!(of(one, "P.n"), "");
    // Parts of a map.
    let map =
        "var m: map 1..2 to 0..1 = {i: 0 for i in 1..2}\naction A:\n    m[1] = 1\n    x = 1\n";
    assert_eq!(of(map, "x"), "");
    assert_eq!(of(map, "m[1]"), "`m`");
}

#[test]
fn mistakes() {
    let of = |check: &str| {
        message(&format!(
            "var x: 0..2 = 0\ndef old() = was x\ndef can() = enabled(A)\naction A:\n    x = 1\ncheck:\n{check}"
        ))
    };
    let one_state = "`ignore all but` is about one state, so it cannot use `was` or `last step is`";
    assert_eq!(of("    ignore all but was x\n"), one_state);
    assert_eq!(of("    ignore all but old()\n"), one_state);
    let can = "`ignore all but` cannot ask what is `enabled`: it says which values count";
    assert_eq!(of("    ignore all but enabled(A)\n"), can);
    assert_eq!(of("    ignore all but (x, can())\n"), can);
    assert_eq!(of("    ignore all but z\n"), "`z` is not defined");
    assert_eq!(
        of("    ignore all but x\n    ignore all but x\n"),
        "only one `ignore all but` is allowed"
    );
    let both = "`ignore all but` already leaves out all other variables";
    assert_eq!(of("    ignore all but x\n    ignore x\n"), both);
    assert_eq!(of("    ignore x\n    ignore all but x\n"), both);
    assert_eq!(of("    ignore all but\n"), "`ignore all but` needs a value");
    assert_eq!(of("    ignore\n"), "`ignore` needs a value");
    assert_eq!(
        of("    ignore all x\n"),
        "unknown check setting `ignore all`"
    );
}

/// The words mean nothing special elsewhere, and any expression can follow.
#[test]
fn what_follows() {
    let src = |e: &str| {
        format!("var but: 0..2 = 0\naction A:\n    but = (but + 1) mod 3\ncheck:\n    {e}\n")
    };
    for (e, want) in [
        ("ignore but", 1),
        ("ignore all but but", 3),
        ("ignore all but (but)", 3),
        ("ignore all but -but", 3),
        ("ignore all but [but, 1]", 3),
        ("ignore all but {but}", 3),
        ("ignore all but not (but == 0)", 2),
        ("ignore all but all i in 0..1: but != i", 1),
        ("ignore all but some i in 0..1: but == i", 1),
        ("ignore all but 1 if but == 0 else 2", 2),
    ] {
        assert_eq!(states(&src(e)), want, "{e}");
    }
}

/// The same result with more threads.
#[test]
fn threads() {
    let src = format!("{CLOCK}var z: 0..40 = 0\naction Z:\n    z = (z + 1) mod 41\ncheck:\n    ignore all but (h, z, days mod 3)\n");
    let with = |workers| {
        let options = Options {
            workers,
            ..Options::default()
        };
        let reports = qedo_checker::check_with(&src, &options).unwrap();
        (reports[0].states, qedo_checker::render(&reports[0]))
    };
    let one = with(1);
    assert_eq!(one.0, 12 * 41 * 3);
    assert_eq!(with(4), one);
}

/// A value on the way to a variable can be a copy: `c.who.n`.
#[test]
fn the_note_looks_through_copies() {
    let of = |step: &str, rule: &str, e: &str| {
        note(&format!(
            "actor P count 2:\n    var n: 0..2 = 0\n    var next: P or none = none\ntype Box = {{ who: P }}\n\
             var b: Box = Box {{ who: P[1] }}\nvar y: 0..1 = 0\naction A:\n    let c = b\n    {step}\n    y = 1\n\
             expect \"r\": always {rule}\ncheck:\n    deadlock off\n    ignore all but {e}\n"
        ))
    };
    let asks = "enabled(A)";
    for step in ["c.who.n += 1", "b.who.n += 1"] {
        assert_eq!(of(step, asks, "b"), "`P.n`", "{step}");
        assert_eq!(of(step, "0 < 1", "b"), "", "{step}");
        let part = "(b, map p in P: p.n mod 2)";
        assert_eq!(of(step, "0 < 1", part), "`P.n`", "{step}");
    }
    assert_eq!(of("c.who.n = 1", asks, "b"), "");
    // Whose variable it is depends on what comes before.
    assert_eq!(
        of(
            "c.who.next.n = 1 if c.who.next != none else 0",
            "0 < 1",
            "b"
        ),
        "`P.next`"
    );
}

/// The parts of a path: what leads on is read, what is set is not.
#[test]
fn the_note_and_paths() {
    let with = |rule: &str, step: &str| {
        note(&format!(
            "actor P count 2:\n    var n: 0..9 = 0\n    var next: P or none = none\n    \
             var m: map 1..2 to 0..9 = map i in 1..2: 0\ntype Box = {{ who: P, n: 0..9 }}\n\
             var b: Box = Box {{ who: P[1], n: 0 }}\nvar y: 0..1 = 0\nactor S:\n    \
             var r: Box = Box {{ who: P[1], n: 0 }}\n    action A:\n        let c = b\n        \
             {step}\n        y = 1\nexpect \"r\": always {rule} or true\ncheck:\n    \
             deadlock off\n    ignore all but (y, b, S.r)\n"
        ))
    };
    let of = |step: &str| with("enabled(S.A)", step);
    assert_eq!(of("y = 1"), "");
    assert_eq!(of("c.who.next.n = 1"), "`P.next`");
    assert_eq!(with("y == 0", "c.who.next.n = 1"), "`P.next`");
    assert_eq!(with("y == 0", "c.who.next.n += 1"), "`P.next`");
    assert_eq!(of("c.who.next.n += 1"), "`P.n` and `P.next`");
    assert_eq!(of("c.who.m[1] = 2"), "`P.m`");
    assert_eq!(of("c.who.n = 2"), "");
    // A field with the name of a variable.
    assert_eq!(of("b.n += 1"), "");
    assert_eq!(of("r.n += 1"), "");
}

/// The same from a variable of an actor that has one of several constants.
#[test]
fn the_note_looks_through_copies_of_constants() {
    let src = "actor P count 2:\n    var n: 0..2 = 0\ntype Box = { who: P or none, k: 0..1 }\n\
               const K = {Box { who: none, k: 0 }, Box { who: P[1], k: 1 }}\nactor S count 2:\n    \
               var y: 0..1 = 0\n    var b: K = Box { who: P[1], k: 1 }\n    action A:\n        \
               b.who.n = 1\n        y = 1\ncheck:\n    deadlock off\n    ignore all but map s in S: s.y\n";
    assert_eq!(note(src), "`S.b`");
    // Also from outside of the actor.
    let outside = src
        .replace(
            "    action A:\n        b.who",
            "action A(s: S):\n    s.b.who",
        )
        .replace("        y = 1", "    s.y = 1");
    assert_eq!(note(&outside), "`S.b`");
}

/// What only gives another variable its first value has done its work.
#[test]
fn the_note_leaves_out_starting_values() {
    let src = "var x: 0..3 = any\nvar y: 0..3 = x\naction A:\n    y = 1\ncheck:\n    deadlock off\n    ignore all but y\n";
    assert_eq!(note(src), "");
}

/// Another actor with a variable of the same name has nothing to do with it.
#[test]
fn the_note_knows_whose_variable_it_is() {
    let of = |more: &str| {
        note(&format!(
            "type N = ana | ben\ntype R = {{ n: 0..1, g: 0..1 }}\ntype M = Who(p: P) | Rec(r: R)\nvar y: 0..1 = 0\n\
             var b: R = R {{ n: 0, g: 0 }}\nvar t: (P, 0..1) = (P[1], 0)\nchannel c: M max 1\n\
             actor Q count 2:\n    var n: 0..1 = 0\n    var r: R = R {{ n: 0, g: 0 }}\n    action Set:\n        n = 1\n\
             actor A in N:\n    var n: 0..1 = 0\n    action Set:\n        n = 1\n\
             actor P count 2:\n    var n: 0..1 = 0\n    var l: list of R max 1 = []\n    action Mine:\n        when me.n == 0\n        y = 1\n    process:\n        when me.n == 0\n        y = 1\n\
             def zero(p: P) = p.n == 0\ndef same(q: P) = zero(q)\n\
             {more}\ncheck:\n    deadlock off\n    ignore all but (y, b, t, map p in P: p.n)\n"
        ))
    };
    let action = |head: &str, body: &str| {
        of(&format!(
            "action T{head}:\n    {}\n    y = 1",
            body.replace('\n', "\n    ")
        ))
    };
    for body in [
        "when all p in P: p.n == 0",
        "when P[1].n == 0",
        "pick p from P\nwhen p.n == 0",
        "when (choose p in P: true).n == 0",
        "when same(P[1])",
        "let r = b\nwhen r.n == 0",
        "let p = t[0]\nwhen p.n == 0",
        "let (p, k) = t\nwhen p.n == 0",
        "for p in P:\n    y = p.n",
        "for p, k in [(P[1], 1)]:\n    y = p.n",
        "P[1].n = 1 - P[2].n",
        "Q[1].r.g = 1",
    ] {
        assert_eq!(action("", body), "", "{body}");
    }
    assert_eq!(action("(p: P)", "when p.n == 0"), "");
    assert_eq!(action("(p: P)", "p.l[0].g = 1 - p.l[0].g"), "");
    assert_eq!(action("(q: Q)", "when q.n == 0"), "`Q.n`");
    // `p` is not `q`.
    let src = |e: &str| {
        note(&format!("var y: 0..1 = 0\nactor P count 2:\n    var n: 0..1 = 0\nactor Q count 2:\n    var n: 0..1 = 0\naction A:\n    when P[1].n == 0 and Q[1].n == 0\n    y = 1\ncheck:\n    deadlock off\n    ignore all but (y, map p in P: map q in Q: {e})\n"))
    };
    assert_eq!(src("p.n"), "`Q.n`");
    assert_eq!(src("q.n"), "`P.n`");
    assert_eq!(src("(p.n, q.n)"), "");
    assert_eq!(action("", "when all a in A: a.n == 0"), "`A.n`");
    assert_eq!(action("", "for q in Q:\n    y = q.n"), "`Q.n`");
    assert_eq!(of("expect \"r\": always (sum p in P: p.n) <= 2"), "");
    assert_eq!(of("actor S:\n    on Who(r) from c:\n        y = r.n"), "");
    assert_eq!(of("actor S:\n    on Rec(r) from c:\n        y = r.n"), "");
    // `me` as a value.
    for body in ["when zero(me)", "let k = me\nwhen k.n == 0"] {
        let body = body.replace('\n', "\n        ");
        let me = format!(
            "actor S count 2:\n    var n: 0..1 = 0\n    action Z:\n        {}\n        y = 1",
            body
        );
        assert_eq!(of(&me), "`S.n`", "{body}");
    }
    // A definition counts with all that it is called with, wherever that is.
    for line in [
        "fair: G when zero(Q[1])",
        "fair for each q in Q: G when zero(q)",
        "fair: H(1 if zero(Q[1]) else 0)",
        "strongly fair: G when not same(Q[1])",
        "expect \"r\": always (zero(Q[1]) or true)",
        "done when zero(Q[1]) and false",
        "monitor \"m\":\n    on G:\n        assert zero(Q[1]) or true",
    ] {
        let more = format!("action G:\n    y = 1\naction H(k: 0..1):\n    y = k\n{line}");
        assert_eq!(of(&more), "`Q.n`", "{line}");
    }
    // One of several types may be a copy of `Q`.
    for (ty, names) in [
        ("Q or 0..1", "`Q.n`"),
        ("0..1 or Q or none", "`Q.n`"),
        ("R or A", "`A.n`"),
        ("R or 0..1", ""),
        ("P or R", ""),
        ("Q or A", "`Q.n` and `A.n`"),
    ] {
        let head = format!("(q: {ty})");
        assert_eq!(action(&head, "when q.n == 0"), names, "{ty}");
    }
    // Only the initial states are asked.
    assert_eq!(of("assume all q in Q: q.n == 0"), "");
}

/// `actor A in S`: by copy, and by member of `S`.
#[test]
fn the_note_and_copies_with_keys() {
    let of = |e: &str| {
        note(&format!(
            "type Box = {{ n: 0..5 }}\ntype N = ana | ben\nvar b: Box = Box {{ n: 0 }}\nvar y: 0..1 = 0\n\
             actor A in N:\n    var n: 0..5 = 0\n    action Up:\n        n = min(n + 1, 5)\n\
             actor P count 2:\n    var k: 0..1 = 0\naction T:\n    when b.n == 0\n    y = 1\n\
             expect \"r\": always y == 0 or P[1].k == 0\ncheck:\n    deadlock off\n    ignore all but {e}\n"
        ))
    };
    assert_eq!(of("(b, y, map p in P: p.k)"), "");
    assert_eq!(of("(b, y, map i in 1..1: P[i].k)"), "`P.k`");
    assert_eq!(of("(b, y, map p in P: p.k, A[ana].n)"), "`A.n`");
    for e in [
        "map a in A: a.n",
        "map a in N: A[a].n",
        "[A[a].n for a in N]",
        "(A[ana].n, A[ben].n)",
    ] {
        assert_eq!(of(&format!("(b, y, map p in P: p.k, {e})")), "", "{e}");
    }
    assert_eq!(
        of("(b, y, map p in P: p.k, map a in {ana}: A[a].n)"),
        "`A.n`"
    );
}

/// A log is about the code. How a check tells states apart and where it stops
/// says nothing about that, also where that has no value.
#[test]
fn a_log_does_not_need_the_value() {
    use qedo_checker::conform::{events, verify};
    let jar_with = |start: u32, setting: &str| {
        format!(
            "var jar: 0..3 = {start}\naction Eat(n: 1..2):\n    when n <= jar\n    jar -= n\n\
             check:\n    deadlock off\n    {setting}\n"
        )
    };
    let jar = |start: u32| jar_with(start, "ignore all but 6 / jar");
    let conforms = |src: &str, log: &str| {
        let model = qedo_core::parse(src).model;
        let m = qedo_checker::compile::compile(src, &model)
            .unwrap()
            .remove(0);
        let runs = events::runs(events::scan(0, log).unwrap()).unwrap();
        let results = verify::verify(&m, runs, &verify::Options::default()).unwrap();
        verify::render(&m, &["run.log".into()], &results)
    };
    let eat = |n: u32, left: u32| {
        format!(
            "{{\"qedo\":{{\"step\":\"Eat\",\"args\":{{\"n\":{n}}},\"state\":{{\"jar\":{left}}}}}}}\n"
        )
    };
    let all = eat(2, 1) + &eat(1, 0);
    let text = conforms(&jar(3), &all);
    assert!(text.contains("✓ the run conforms (2 events)"), "{text}");
    for (start, limit) in [
        (3, "explore only where 6 / jar > 0"),
        (3, "explore only where 6 / (1 - was jar) < 9"),
    ] {
        let src = jar_with(start, limit);
        let text = conforms(&src, &all);
        assert!(text.contains("✓ the run conforms (2 events)"), "{text}");
        let text = qedo_checker::render(&report(&src));
        assert!(
            text.contains("by zero, in `explore only where`"),
            "{limit}: {text}"
        );
    }
    let empty = jar_with(0, "explore only where 6 / jar > 0")
        .replace("n <= jar", "true")
        .replace("jar -= n", "jar = n");
    let text = conforms(&empty, &eat(2, 2));
    assert!(text.contains("✓ the run conforms (1 event)"), "{text}");
    // A check needs it.
    let text = qedo_checker::render(&report(&jar(3)));
    assert!(
        text.contains("division by zero, in `ignore all but`"),
        "{text}"
    );
    // So does the first state of a check, but not of a run.
    let start = jar(0)
        .replace("n <= jar", "true")
        .replace("jar -= n", "jar = n");
    let text = conforms(&start, &eat(2, 2));
    assert!(text.contains("✓ the run conforms (1 event)"), "{text}");
}

/// With all its values, a run that was found can be impossible.
#[test]
fn runs_that_the_other_variables_do_not_allow() {
    let src = "var n: 0..1 = 0\nvar h: list of 0..1 max 3 = []\naction Up:\n    when n == 0\n    \
               n = 1\n    h = append(h, 1)\naction Down:\n    when n == 1\n    n = 0\n    \
               h = append(h, 0)\nexpect \"rule\": never (Up then Down then Up then Down)\n\
               check:\n    ignore all but n\n";
    let text = qedo_checker::render(&report(src));
    let note = "Note: `ignore all but`: the run shown for \"rule\" leaves out what happens to the \
                other variables, and step 4 is not possible with their values: `h` would become \
                [1, 0, 1, 0]; its type is list of 0..1 max 3. Without `ignore all but`, the result \
                may be another one.\n";
    assert!(text.contains(note), "{text}");
}

/// Values after `enabled` are read.
#[test]
fn the_note_and_values_after_enabled() {
    let of = |rule: &str| {
        note(&format!(
            "var x: 0..2 = 0\nvar y: 0..2 = 0\naction Take(n: 0..2):\n    when n > y\n    \
             y = n\naction Go:\n    x = 1\nexpect \"r\": always y > 0 or {rule}\ncheck:\n    \
             deadlock off\n    ignore all but y\n"
        ))
    };
    assert_eq!(of("enabled Take(x)"), "`x`");
    assert_eq!(of("enabled Take(y)"), "");
    assert_eq!(of("enabled Take(_)"), "");
}
