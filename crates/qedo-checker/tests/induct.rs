//! `qedo induct`: its output, and that the checker agrees with each proof.
#![cfg(unix)]
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn qedo(args: &[&str]) -> Output {
    qedo_with(args, None)
}

/// The programs in `first` count before others.
fn qedo_with(args: &[&str], first: Option<&Path>) -> Output {
    let mut dirs: Vec<PathBuf> = vec![];
    dirs.extend(first.map(PathBuf::from));
    // The mutation job keeps the solver off `PATH`, and names its directory.
    dirs.extend(std::env::var_os("QEDO_TEST_SOLVER").map(PathBuf::from));
    dirs.extend(std::env::split_paths(&std::env::var_os("PATH").unwrap()));
    let mut command = Command::new(env!("CARGO_BIN_EXE_qedo"));
    command.args(args).current_dir(root());
    command.env("PATH", std::env::join_paths(dirs).unwrap());
    command.output().unwrap()
}

fn induct(args: &[&str]) -> (Option<i32>, String, String) {
    let out = qedo(&[&["induct"], args].concat());
    let text = |bytes| String::from_utf8(bytes).unwrap();
    (out.status.code(), text(out.stdout), text(out.stderr))
}

const LOCK: &str = "examples/lock.qed";
const ALONE: &str = "crates/qedo-induct/tests/models/lock_alone.qed";
const BROKEN: &str = "crates/qedo-induct/tests/models/broken.qed";

#[test]
fn a_proof_for_every_size() {
    let want = "examples/lock.qed, for every N\nPROVED one at a time\n\
        PROVED the holder works\nPROVED no step fails\nPROVED a step is always possible\n\n\
        Summary\n  The question for every N: is each rule true at the start, and still true after \
        any step?\n  Proved: 2 rules, `no step fails` and `a step is always possible`, for runs of \
        any length.\n";
    assert_eq!(induct(&[LOCK]), (Some(0), want.into(), String::new()));
    let bank = induct(&["examples/bank.qed"]);
    assert_eq!(bank.0, Some(0));
    assert!(bank
        .1
        .starts_with("examples/bank.qed, for this size\nPROVED"));
    assert!(bank.1.contains(
        "\nnot covered: Bob can get everything: \
         a proof by induction does not cover what is possible\n"
    ));
    assert!(
        bank.1
            .contains("\n  Not covered, so still unknown: 1 rule.\n"),
        "{}",
        bank.1
    );
}

#[test]
fn a_rule_without_a_proof() {
    let (code, out, _) = induct(&[ALONE, "--timeout-ms", "5000"]);
    assert_eq!(code, Some(2));
    assert!(
        out.contains("NOT PROVED one at a time\n    with N = 2\n    before: "),
        "{out}"
    );
    assert!(out.contains("\n    step:   Worker["), "{out}");
    assert!(
        out.contains("\n  Not sure: 1 rule and `a step is always possible`. "),
        "{out}"
    );
    let next = format!("\n  - `qedo check {ALONE}` tries the model for N in 1..3 ");
    assert!(out.contains(&next), "{out}");
    assert!(
        out.contains("--timeout-ms 20000 ") == out.contains("\nUNKNOWN"),
        "{out}"
    );
    // Two workers are needed to break the rule.
    let (code, out, _) = induct(&[ALONE, "--max-size", "1"]);
    assert_eq!(code, Some(2));
    assert!(
        out.contains("UNKNOWN one at a time: it may fail, but no example at a small size does\n"),
        "{out}"
    );
}

#[test]
fn a_rule_that_starts_broken() {
    let (code, out, _) = induct(&[BROKEN]);
    assert_eq!(code, Some(1));
    assert!(
        out.contains("BROKEN starts busy: not true at the start\n    with N = 1\n"),
        "{out}"
    );
    assert!(out.contains("\n  Broken: 1 rule. "), "{out}");
}

#[test]
fn questions_go_to_files() {
    let dir = std::env::temp_dir().join(format!("qedo-induct-{}", std::process::id()));
    let (code, _, _) = induct(&[LOCK, "--smt-out", dir.to_str().unwrap()]);
    assert_eq!(code, Some(0));
    let count = std::fs::read_dir(&dir).unwrap().count();
    // Each question has a file of its own.
    let last = dir.join(format!("{:04}.smt2", count - 1));
    assert!(
        count > 5
            && std::fs::read_to_string(last)
                .unwrap()
                .contains("(check-sat)")
    );
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn mistakes_are_reported() {
    for args in [
        &[][..],
        &[LOCK, "--max-size", "0"],
        &[LOCK, "--timeout-ms", "0"],
        &[LOCK, "--max-size", "9"],
        &[LOCK, BROKEN],
    ] {
        let (code, _, err) = induct(args);
        assert_eq!(code, Some(2), "{args:?}");
        assert!(err.contains("usage"), "{args:?}: {err}");
    }
    let pools = "crates/qedo-checker/tests/cases/pools.qed";
    let (code, _, err) = induct(&[pools]);
    let line = std::fs::read_to_string(format!("../../{pools}")).unwrap();
    let line = 1 + line.lines().position(|l| l.contains(" pool ")).unwrap();
    let why = format!(
        "UNSUPPORTED {pools}:{line}: induction does not support pools yet\n\
        Nothing was checked, so this says nothing about the rules.\n\
        `qedo check {pools}` tries "
    );
    assert_eq!(code, Some(2));
    assert!(err.starts_with(&why), "{err}");
    let (code, _, err) = induct(&["examples/none.qed"]);
    assert_eq!(code, Some(2));
    assert!(err.contains("examples/none.qed"), "{err}");
    let (code, _, err) = induct(&["crates/qedo-checker/tests/cases/errors_types.qed"]);
    assert_eq!(code, Some(2));
    assert!(err.starts_with("error: "), "{err}");
}

#[test]
fn a_missing_solver_is_an_error() {
    let mut command = Command::new(env!("CARGO_BIN_EXE_qedo"));
    let out = command
        .args(["induct", LOCK])
        .env("PATH", "")
        .current_dir(root())
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8(out.stderr)
        .unwrap()
        .starts_with("ERROR z3: "));
}

/// The patterns and the examples that refine them hold for every size.
#[test]
fn patterns_and_their_examples_are_proved() {
    let mut proved = 0;
    for dir in ["crates/qedo-core/src/patterns", "examples/patterns"] {
        for entry in std::fs::read_dir(root().join(dir)).unwrap() {
            let name = entry.unwrap().file_name().into_string().unwrap();
            let (code, out, err) = induct(&[&format!("{dir}/{name}")]);
            assert_eq!(code, Some(0), "{name}: {out}{err}");
            assert!(!out.contains("not covered"), "{name}: {out}");
            proved += 1;
        }
    }
    assert_eq!(proved, 16);
}

/// The rules that `qedo check` found to fail.
fn failures(file: &str) -> Vec<String> {
    let out = qedo(&["check", "--time-limit", "20s", file]);
    let text = String::from_utf8(out.stdout).unwrap();
    // `check:` says what to compare and where to stop. That is not part of the
    // model, so for a proof an error in it is not one of a step.
    let of_check = [", in `ignore all but`\n", ", in `explore only where`\n"];
    let of_check = of_check.iter().any(|place| text.contains(place));
    let failed = text.lines().filter_map(|l| l.trim().strip_prefix("✗ "));
    let name = |line: &str| match line {
        l if l.starts_with("no runtime errors") => "no step fails".to_owned(),
        l if l.starts_with("no deadlock") => "a step is always possible".into(),
        l => l.split('"').nth(1).unwrap_or_default().into(),
    };
    let failed = failed.map(name);
    failed
        .filter(|name| !(of_check && name == "no step fails"))
        .collect()
}

/// Whatever induction proves must hold in every state the checker visits.
#[test]
fn the_checker_agrees_with_each_proof() {
    // Too slow for each mutant. The check job runs it.
    if std::env::var_os("QEDO_TEST_SOLVER").is_some() {
        return;
    }
    let dirs = [
        "examples",
        "examples/patterns",
        "crates/qedo-core/src/patterns",
        "skills/qedo/examples",
        "crates/qedo-checker/tests/cases",
        "crates/qedo-checker/tests/conform",
        "crates/qedo-core/tests/models",
        "crates/qedo-core/tests/scenarios",
        "crates/qedo-induct/tests/models",
    ];
    let mut files = vec![];
    for dir in dirs {
        for entry in std::fs::read_dir(root().join(dir)).unwrap() {
            let name = entry.unwrap().file_name().into_string().unwrap();
            if name.ends_with(".qed") && !name.starts_with("errors") {
                files.push(format!("{dir}/{name}"));
            }
        }
    }
    let (next, proofs) = (AtomicUsize::new(0), AtomicUsize::new(0));
    std::thread::scope(|s| {
        for _ in 0..3 {
            s.spawn(|| {
                while let Some(file) = files.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let (_, out, err) = induct(&[file, "--timeout-ms", "2000"]);
                    assert!(
                        !err.contains("ERROR") && !err.contains("panicked"),
                        "{file}: {err}"
                    );
                    let proved: Vec<_> = out
                        .lines()
                        .filter_map(|l| l.strip_prefix("PROVED "))
                        .collect();
                    if proved.is_empty() {
                        continue;
                    }
                    proofs.fetch_add(proved.len(), Ordering::Relaxed);
                    for name in failures(file) {
                        assert!(!proved.contains(&name.as_str()), "{file}: {name}");
                    }
                }
            });
        }
    });
    assert!(proofs.into_inner() > 150);
}

/// Runs a model that is not in a file yet.
fn induct_text(name: &str, src: &str, args: &[&str]) -> (Option<i32>, String, String) {
    let file = format!("qedo-induct-{name}-{}.qed", std::process::id());
    let path = std::env::temp_dir().join(file);
    std::fs::write(&path, src).unwrap();
    let out = induct(&[&[path.to_str().unwrap()], args].concat());
    std::fs::remove_file(&path).unwrap();
    out
}

#[test]
fn an_example_at_a_size_of_the_check() {
    let src =
        "const N = 4\nassume N >= 4\nvar n: 0..9 = 0\nactor W count N:\n    action Go:\n        \
               when n < 9\n        n = n + 1\nexpect \"r\": always n < 5\n\
               check:\n    N in 4..5\n    deadlock off\n";
    let (code, out, _) = induct_text("sizes", src, &[]);
    assert_eq!(code, Some(2));
    assert!(out.contains("NOT PROVED r\n    with N = 4\n"), "{out}");
    // An explicit limit stays the limit.
    let (code, _, err) = induct_text("sizes", src, &["--max-size", "3"]);
    assert_eq!(code, Some(2));
    assert!(err.contains("no initial state at a small size"), "{err}");
}

#[test]
fn a_constant_to_sweep() {
    let src = "const Names = {1, 2}\nconst N = 4\nconst M = 5\nvar n: 0..N = 0\naction Go:\n    \
               n = 0\nexpect \"r\": always n <= M\n";
    let (code, out, _) = induct_text("constant", src, &[]);
    assert_eq!(code, Some(0));
    assert!(out.contains("If `N` is a size, "), "{out}");
    // `check:` names it already.
    let src = format!("{src}check:\n    N in 4..5\n");
    let (code, out, _) = induct_text("constant", &src, &[]);
    assert_eq!(code, Some(0));
    assert!(out.ends_with("for runs of any length.\n"), "{out}");
}

/// Only one start breaks the rule, and the checker must read all of it.
const FREE_START: &str = r#"type Color = red | green
type Msg = Hi(n: 0..2, who: Color) | Bye
type R = {b: 0..1, a: Color}
const N = 2
actor Keyed in {red, green}:
    var k: 0..1 = any
actor Alone:
    var o: Keyed = any
actor P count N (may crash):
    var n: 0..2 = any
    process:
        then first
        n = 1
channel box per P: Msg max 1
channel net: Msg max 2
var c: Color or none = any
var m: Msg = any
var r: R = any
var t: (0..1, Color) = any
var s: set of 0..2 = any
var f: map Color to 0..1 = any
var l: list of 0..1 max 2 = any
var p: P = any
assume c != green and N >= 2
expect "rule": always not (c == red and m == Hi(n: 2, who: green) and r.a == green and r.b == 1 and t == (1, green) and s == {0, 2} and f == {red: 0, green: 1} and l == [1, 0] and p == P[2] and P[2].n == 2 and Keyed[green].k == 1 and Alone.o == Keyed[green])
check:
    N in 1..2
"#;

#[test]
fn a_broken_start_is_confirmed() {
    let (code, out, _) = induct_text("free", FREE_START, &[]);
    assert_eq!(code, Some(1), "{out}");
    let start = "BROKEN rule: not true at the start\n    with N = 2\n    state: c = red, ";
    assert!(out.contains(start), "{out}");
    // The formulas allow this start, but the checker has an error there.
    let src = "var x: 0..2 = any\naction A:\n    x = x\n\
               assume x == 1 or (some i in {1, 2}: i / x > 5)\nexpect \"r\": always x == 1\n";
    let (code, out, _) = induct_text("error", src, &[]);
    assert_eq!(code, Some(2), "{out}");
    assert!(
        out.contains("UNKNOWN r: the checker does not confirm the example"),
        "{out}"
    );
}

/// A model with more states than the checker can visit.
const MONEY: &str = "var a: 0..100000 = 1000\nvar b: 0..100000 = 0\n\
    action Move(n: 1..100000):\n    when n <= a\n    a -= n\n    b += n\n\
    action Back:\n    when b > 10\n    b = b / 7\n\
    expect \"r\": always b != 111\nexpect \"a\": always a >= 0\n\
    expect \"was\": always a <= was a\n";

fn at(name: &str, src: &str) -> String {
    let dir = std::env::temp_dir().join(format!("qedo-induct-steps-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(name);
    std::fs::write(&path, src).unwrap();
    path.to_str().unwrap().to_owned()
}

#[test]
fn runs_with_parts_that_are_not_shown() {
    let run = |src: &str| {
        let (code, out, _) = induct(&["--steps", "3", &at("hidden.qed", src)]);
        assert_eq!(code, Some(1), "{out}");
        let results = out.split("\n\nSummary\n").next().unwrap();
        results
            .lines()
            .skip(1)
            .map(str::to_owned)
            .collect::<Vec<_>>()
    };
    // The solver does not show `s`, so the checker looks for its value.
    let lines = run(
        "var s: set of 0..99 = any of {{1}, {3, 4}}\naction Go:\n    s = s\n\
                     expect \"one\": always 1 not in s\nexpect \"three\": always 3 not in s\n",
    );
    let want = [
        "BROKEN one: not true after 0 steps",
        "    0. initial state: s = {1}",
        "BROKEN three: not true after 0 steps",
        "    0. initial state: s = {3, 4}",
    ];
    assert_eq!(lines, want);
    // The solver does not know the count, so it finds more steps than needed.
    let lines = run(
        "var s: set of 0..99 = {}\nvar x: 0..100 = 0\naction Go:\n    \
                     s = with(s, len(s))\n    x = len(s)\naction Stay:\n    x = max(x, 0)\n\
                     expect \"r\": always x < 2\n",
    );
    assert!(
        lines[0].starts_with("BROKEN r: not true after 2 steps"),
        "{lines:?}"
    );
    let last = lines.last().unwrap();
    let why = "    A shorter run may break it too: a count or sum over a large set";
    assert_eq!(last, why);
    // Of the same length, one run is not known to break it and another one does.
    let lines = run(
        "var s: set of 0..99 = {}\nvar x: 0..100 = 0\nvar y: 0..1 = 0\n\
                     action Go:\n    s = with(s, len(s))\n    x = len(s)\n\
                     action Set:\n    x = 7\n    y = 1\n\
                     expect \"r\": always x < 2\n",
    );
    let want = [
        "BROKEN r: not true after 1 step",
        "    0. initial state: s = {}, x = 0, y = 0",
        "    1. Set: x = 7, y = 1",
    ];
    assert_eq!(lines, want);
    // Two rules with the same name.
    let lines = run(
        "var x: 0..5 = 0\naction T:\n    when x < 5\n    x = x + 1\n\
                     expect \"r\": always x < 1\nexpect \"r\": always x < 3\n",
    );
    assert_eq!(lines[0], "BROKEN r: not true after 1 step");
    assert_eq!(lines[3], "BROKEN r: not true after 3 steps");
    // An action with too many choices to try comes before the one that counts.
    let lines = run("var x: 0..100000 = 50000\nvar y: 0..100000 = 0\n\
                     action Split(a: 1..50000, b: 1..50000):\n    \
                     when a * 3 + b * 7 == x + 390000\n    y = a\n\
                     action Take(n: 50001..100000):\n    x = 100000 - n\n\
                     expect \"r\": always x != 1234\n");
    assert_eq!(lines[0], "BROKEN r: not true after 1 step");
    // A choice that is not shown next to one with many values.
    let lines = run(
        "var f: map 0..1 to set of 0..99 = {0: {1}, 1: {4}}\nvar x: 0..500 = 0\n\
                     action Go:\n    pick q from {f[0], f[1]}\n    pick n from 0..500\n    \
                     pick m from 0..500\n    x = n if m == 123 else 0\n\
                     expect \"r\": always x != 456\n",
    );
    assert_eq!(lines[0], "BROKEN r: not true after 1 step");
}

#[test]
fn runs_that_break_a_rule() {
    let path = at("money.qed", MONEY);
    let (code, out, _) = induct(&["--steps", "2", &path]);
    assert_eq!(code, Some(1));
    let lines: Vec<_> = out.lines().take_while(|l| !l.is_empty()).collect();
    // One step is enough, so there is no second one.
    let want = [
        &format!("{path}, runs of at most 2 steps"),
        "BROKEN r: not true after 1 step",
        "    0. initial state: a = 1000, b = 0",
        "    1. Move: a = 889, b = 111",
        "HOLDS for 2 steps: a",
        "not covered: was: the search does not cover rules about a step",
    ];
    assert_eq!(lines, want);
    let summary =
        "\n\nSummary\n  The question for this size: does a run of at most 2 steps break a \
                   rule?\n  Broken: 1 rule. ";
    assert!(out.contains(summary), "{out}");
    let path = at("low.qed", &MONEY.replace("b != 111", "b < 1001"));
    let (code, out, _) = induct(&[&path, "--steps", "1"]);
    assert_eq!(code, Some(3));
    assert!(
        out.contains(", runs of at most 1 step\nHOLDS for 1 step: r\n"),
        "{out}"
    );
    let (code, out, _) = induct(&[&path, "--steps", "2", "--time-limit", "0s"]);
    assert_eq!(code, Some(2));
    assert!(
        out.contains("UNKNOWN r: there was no time for longer runs\n"),
        "{out}"
    );
    let more = "`qedo induct --steps 2 --timeout-ms 40000 ";
    assert!(out.contains(more), "{out}");
    let only = MONEY.replace(
        "expect \"r\": always b != 111\nexpect \"a\": always a >= 0\n",
        "",
    );
    let path = at("was.qed", &only);
    assert_eq!(induct(&[&path, "--steps", "2"]).0, Some(2));
    let limited = format!("{}check:\n    explore only where a > 0\n", MONEY);
    let (_, out, _) = induct(&[&at("limited.qed", &limited), "--steps", "1"]);
    assert!(
        out.contains("Not looked for: runs that leave `explore only where`, "),
        "{out}"
    );
    for (limit, why) in [
        ("a > was a", "`was` in `explore only where`"),
        ("last step is Go", ""),
    ] {
        let limited = format!("{MONEY}check:\n    explore only where {limit}\n");
        let (code, out, err) = induct(&[&at("limited.qed", &limited), "--steps", "1"]);
        assert_eq!(code, Some(2), "{out}{err}");
        assert!(format!("{out}{err}").contains(why), "{out}{err}");
    }
    let path = at(
        "sizes.qed",
        "const N = 1\nconst M = 0\nvar x: 0..9 = N\nexpect \"r\": x + M < 3\n\
        check:\n    N in 1..2\n    M in 0..1\n",
    );
    let (code, out, _) = induct(&[&path, "--steps", "0"]);
    assert_eq!(code, Some(1));
    assert!(
        out.contains("not true after 0 steps\n    with M = 1, N = 2\n    0. "),
        "{out}"
    );
}

#[test]
fn options_that_do_not_go_together() {
    for args in [
        &["--steps", "2", "--max-size", "2", LOCK][..],
        &["--suggest", "--max-size", "2", LOCK],
        &["--suggest", "--steps", "2", LOCK],
        &["--suggest", "--try", "expect \"h\": always true", LOCK],
        &["--steps", "2", "--try", "expect \"h\": always true", LOCK],
        &[LOCK, "--try"],
        &["--suggest", "--time-limit", "x", LOCK],
        &["--time-limit", "2s", LOCK],
        &["--steps", "x", LOCK],
        &["--steps", "2", "--time-limit", "x", LOCK],
        &["--steps", "2"],
    ] {
        let (code, _, err) = induct(args);
        assert_eq!(code, Some(2), "{args:?}");
        assert!(err.contains("usage"), "{args:?} {err}");
    }
    let path = at(
        "no.qed",
        "var x: 0..1 = any\nassume x > 1\nexpect \"r\": x == 0\n",
    );
    let (code, _, err) = induct(&[&path, "--steps", "1"]);
    assert_eq!(code, Some(2));
    assert!(
        err.contains("no.qed:1: the model has no initial state"),
        "{err}"
    );
}

#[test]
fn helper_rules_for_a_proof() {
    let src = std::fs::read_to_string(root().join(ALONE)).unwrap();
    let (code, out, err) = induct_text("helped", &src, &["--suggest"]);
    assert_eq!((code, err.as_str()), (Some(2), ""), "{out}");
    assert!(
        out.contains(", for every N\nPROVED one at a time\n"),
        "{out}"
    );
    let (_, rules) = out
        .split_once("\nHelper rules, each of them proved:\n")
        .unwrap();
    let (rules, summary) = rules.split_once("\n\nSummary\n").unwrap();
    assert!(rules.starts_with("expect \"helper 1\": always "), "{out}");
    let next = "Next steps\n  - Add the helper rules to the model, so that later proofs have them.";
    assert!(summary.contains(next), "{out}");
    // With them, no search is needed.
    let src = src.replace("check:\n", "check:\n    deadlock off\n");
    let all = format!("{}\n{rules}\n", src.trim_end());
    let (code, out, _) = induct_text("helped", &all, &["--suggest"]);
    let none = "`NOT PROVED` or `UNKNOWN`, and there is none.\n";
    assert!(code == Some(0) && out.ends_with(none), "{out}");
}

/// `--try` for each rule.
fn try_text(name: &str, src: &str, rules: &[&str]) -> (Option<i32>, String, String) {
    let args: Vec<_> = rules.iter().flat_map(|rule| ["--try", rule]).collect();
    induct_text(&format!("try-{name}"), src, &args)
}

const OWNER: &str =
    "expect \"owner\": always (all a in Worker: a is at critical implies holder == a)";

#[test]
fn rules_to_try() {
    let src = std::fs::read_to_string(root().join(ALONE)).unwrap();
    let src = src.replace("check:\n", "check:\n    deadlock off\n");
    let wrong = "expect \"free\": always holder == none";
    let (code, out, err) = try_text("tried", &src, &[wrong, OWNER]);
    assert_eq!((code, err.as_str()), (Some(0), ""), "{out}");
    let run = "Left out after a check of the model:\n  \"free\" with N = 1:\n    \
               0. initial state: holder = none, Worker[1] is at start\n    \
               1. Worker[1] ran step start: holder = Worker[1], Worker[1] is at critical\n";
    assert!(out.starts_with(run), "{out}");
    let (_, rest) = out.split_once(".qed, for every N\n").unwrap();
    let want = "PROVED one at a time\nPROVED owner\nPROVED no step fails\n\nSummary\n";
    assert!(rest.starts_with(want), "{out}");
    let tried = "  Tried rules: 1 proved, 0 without a proof, 1 left out after the check. ";
    assert!(rest.contains(tried), "{out}");
    let next = "Next steps\n  - Add the tried rules that are `PROVED` to the model, so that later proofs have them.\n";
    assert!(rest.ends_with(next), "{out}");

    // The rules do not have to help, and only those of the model count.
    let other = "expect \"other\": always holder == none or holder in Worker";
    let (code, out, _) = try_text("tried", &src, &[other]);
    assert_eq!(code, Some(2), "{out}");
    assert!(out.contains("NOT PROVED one at a time\n"), "{out}");
    assert!(out.contains("PROVED other\n"), "{out}");
    assert!(
        out.contains("  - Keep the tried rules that are `PROVED`, and try more"),
        "{out}"
    );
    let (code, out, _) = try_text("tried", &src, &[wrong]);
    assert_eq!(code, Some(2), "{out}");
    assert!(
        out.contains("Tried rules: 0 proved, 0 without a proof, 1 left"),
        "{out}"
    );
    assert!(!out.contains("tried rules that are `PROVED`"), "{out}");
}

const COUNTER: &str = "var x: 0..9 = 0\naction Up:\n    when x < 4\n    x += 2\n\
                       expect \"small\": always x < 9\ncheck:\n    deadlock off";

#[test]
fn rules_to_try_next_to_the_rules_of_the_model() {
    // The model ends inside of a block. A rule can have more lines, or a comment.
    let long = "# Why.\nexpect \"long\":\n    always (x < 8\n      and x < 9)  # Both.\n";
    let (code, out, err) = try_text(
        "inside",
        COUNTER,
        &[long, "expect \"w\": always x >= was x"],
    );
    assert_eq!((code, err.as_str()), (Some(0), ""), "{out}");
    for line in ["PROVED small", "PROVED long", "PROVED w"] {
        assert!(out.lines().any(|l| l == line), "{line}: {out}");
    }
    assert!(!out.contains("the check ended before"), "{out}");
    // True in every state that occurs, but a step from 3 breaks it.
    let even = "expect \"no 5\": always x != 5";
    let (code, out, _) = try_text(
        "open",
        COUNTER,
        &[even, "expect \"goal\": always enabled Up or x >= 4"],
    );
    assert_eq!(code, Some(0), "{out}");
    assert!(out.contains("NOT PROVED no 5\n"), "{out}");
    assert!(out.contains("not covered: goal: "), "{out}");
    assert!(!out.contains("(line "), "{out}");
    assert!(
        out.contains("Tried rules: 0 proved, 2 without a proof, 0 left out"),
        "{out}"
    );
    assert!(!out.contains("--suggest"), "{out}");
    // An error in a rule is found like a state that breaks it.
    let (code, out, _) = try_text(
        "half",
        COUNTER,
        &["expect \"half\": always 9 / (x - 2) < 9"],
    );
    assert_eq!(code, Some(0), "{out}");
    let run = "  \"half\":\n    0. initial state: x = 0\n    1. Up: x = 2\n    division by zero\n";
    assert!(out.contains(run), "{out}");
    // False at the start.
    let (_, out, _) = try_text("start", COUNTER, &["expect \"start\": always x > 0"]);
    assert!(
        out.contains("  \"start\":\n    0. initial state: x = 0\n"),
        "{out}"
    );
    // A rule of the model that is wrong stays wrong.
    let wrong = COUNTER.replace("x < 9", "x < 4");
    let (code, out, _) = try_text("wrong", &wrong, &["expect \"h\": always x < 8"]);
    assert_eq!(code, Some(1), "{out}");
    assert!(
        out.contains("BROKEN small: a run of the model breaks it\n    0. initial state: x = 0\n    1. Up: x = 2\n    \
             2. Up: x = 4\nPROVED h\n"),
        "{out}"
    );
    let why = "  Broken: 1 rule. A run of the model breaks it, so no other rule can help.\n";
    assert!(out.contains(why), "{out}");
}

#[test]
fn a_model_that_goes_wrong_with_rules_to_try() {
    let rule = ["expect \"h\": always x >= 0"];
    let stop = COUNTER.replace("deadlock off", "deadlock on");
    let error = COUNTER.replace("    when x < 4\n", "");
    for (name, src, what, end) in [
        (
            "stop",
            stop,
            "a step is always possible",
            "no step is possible here",
        ),
        (
            "error",
            error,
            "no step fails",
            "Up tried a step and hit an error",
        ),
    ] {
        let (code, out, _) = try_text(name, &src, &rule);
        assert_eq!(code, Some(1), "{out}");
        assert!(out.contains("PROVED h\n"), "{out}");
        let run =
            format!("BROKEN {what}: a run of the model breaks it\n    0. initial state: x = 0\n");
        let (_, rest) = out.split_once(&run).expect(&out);
        assert!(rest.contains(&format!("\n    {end}")), "{out}");
        let line = format!(
            "  Broken: `{what}`. A run of the model breaks it, so no other rule can help.\n"
        );
        assert!(rest.contains(&line), "{out}");
    }
    let none = COUNTER.replace("action", "assume x > 3\naction");
    let (code, out, _) = try_text("none", &none, &rule);
    assert_eq!(code, Some(2), "{out}");
    assert!(
        out.starts_with("The model has an error at some size: no initial state"),
        "{out}"
    );
    // Too many states to see all of them.
    let big =
        "var a: 0..99999 = 0\nvar b: 0..99999 = 0\naction A:\n    when a < 99999\n    a += 1\n\
               action B:\n    when b < 99999\n    b += 1\nexpect \"r\": always a + b < 200000\n\
               check:\n    deadlock off\n";
    let rules = ["expect \"no\": always a < 3", "expect \"h\": always b >= 0"];
    let (code, out, _) = try_text("big", big, &rules);
    assert_eq!(code, Some(0), "{out}");
    let line =
        "    3. A: a = 3\nNo run that was seen breaks the other rules to try, but the check ended \
                before it saw every state.\n";
    assert!(out.contains(line), "{out}");
}

#[test]
fn rules_of_the_model_that_a_run_breaks() {
    // Also those that the solver does not cover, about steps, and with names.
    let src = "const N = 2\nactor A count N:\n    var x: 0..4 = 0\n    action Up:\n        when x < 4\n        \
               x += 2\nexpect \"fold\": always (fold t from 0 for i in 1..2: t + i) + A[1].x < 5\n\
               expect \"step\": for each a in A: always a.x == was a.x\n\
               expect \"same\": conserved A[1].x\n\
               expect \"end\": eventually A[1].x == 3\ncheck:\n    N in 1..2\n    deadlock off\n";
    let (code, out, _) = try_text(
        "own",
        src,
        &["expect \"h\": for each a in A: always a.x < 2"],
    );
    assert_eq!(code, Some(1), "{out}");
    let run = "    0. initial state: A[1].x = 0\n    1. A[1].Up: A[1].x = 2\n";
    let left =
        format!("Left out after a check of the model:\n  \"h\" for a = A[1] with N = 1:\n{run}");
    assert!(out.starts_with(&left), "{out}");
    for (name, at) in [("fold", ""), ("step", " for a = A[1]"), ("same", "")] {
        let line = format!("BROKEN {name}: a run of the model breaks it{at} with N = 1\n{run}");
        assert!(out.contains(&line), "{line} {out}");
    }
    assert!(out.contains("not covered: end: "), "{out}");
    let line = "  Broken: 3 rules. Runs of the model break them, so no other rule can help.\n";
    assert!(out.contains(line), "{out}");
    // Nothing else is wrong, but a rule that is not covered must count too.
    let src = COUNTER.replace("x < 9", "(fold t from 0 for i in 1..2: t + i) + x < 5");
    let (code, out, _) = try_text("covered", &src, &["expect \"h\": always x >= 0"]);
    assert_eq!(code, Some(1), "{out}");
}

/// The examples of the page about finding helper rules.
#[test]
fn the_guide_for_helper_rules() {
    let page = root().join("skills/qedo/references/proofs.md");
    let page = std::fs::read_to_string(page).unwrap();
    let mut seen = 0;
    for block in page.split("\n```qedo\n").skip(1) {
        // The rules are the next block, without a model of their own.
        let (model, rest) = block.split_once("\n```\n").unwrap();
        let (_, rules) = rest.split_once("\n```\n").unwrap();
        let (rules, _) = rules.split_once("\n```\n").unwrap();
        assert!(model.starts_with("model "), "{model}");
        seen += 1;
        let (code, out, err) = induct_text(&format!("guide-{seen}"), model, &[]);
        assert_eq!((code, err.as_str()), (Some(2), ""), "{out}");
        let rules: Vec<&str> = rules.lines().collect();
        let (code, out, err) = try_text(&format!("guide-{seen}"), model, &rules);
        assert_eq!((code, err.as_str()), (Some(0), ""), "{out}");
        let tried = format!(
            "Tried rules: {} proved, 0 without a proof, 0 left",
            rules.len()
        );
        assert!(out.contains(&tried), "{out}");
        // Each of them is needed.
        for i in 0..rules.len() {
            let mut fewer = rules.clone();
            let without = fewer.remove(i);
            let (code, out, _) = try_text(&format!("guide-{seen}"), model, &fewer);
            assert_eq!(code, Some(2), "{without} {out}");
        }
    }
    assert_eq!(seen, 6);
}

#[test]
fn unusual_models_with_rules_to_try() {
    // Rules of the model that are called like results of the checker.
    let src = COUNTER.replace("\"small\": always x < 9", "\"no deadlock\": always x < 4");
    let rule = ["expect \"h\": always x >= 0"];
    let (code, out, _) = try_text("name", &src.replace(" off", " on"), &rule);
    assert_eq!(code, Some(1), "{out}");
    let run = "    0. initial state: x = 0\n    1. Up: x = 2\n    2. Up: x = 4\n";
    for name in ["no deadlock", "a step is always possible"] {
        let line = format!("BROKEN {name}: a run of the model breaks it\n{run}");
        assert!(out.contains(&line), "{name}: {out}");
    }
    let src = src
        .replace("when x < 4\n    x += 2", "x = (x + 2) mod 6")
        .replace(" off", " on");
    let (_, out, _) = try_text("name2", &src, &rule);
    assert!(out.contains("BROKEN no deadlock: "), "{out}");
    assert!(!out.contains("BROKEN a step"), "{out}");
}

#[test]
fn a_rule_to_try_that_is_too_hard() {
    // With this rule in every question, the solver gives up on those of the model.
    let hard =
        "expect \"hard\": always (all c, d in Client: (c.ticket * d.ticket + called) mod N * \
                c.ticket <= N * N * N)";
    let model = "crates/qedo-induct/tests/models/ticket_lock.qed";
    let (code, out, _) = induct(&[model, "--timeout-ms", "1000", "--try", hard]);
    assert_eq!(code, Some(0), "{out}");
    assert!(out.contains("\nPROVED one at a time\n"), "{out}");
    // A rule that breaks only at a size without a check is no rule of the model.
    let src = "const N = 1\nvar x: 0..N = 0\nexpect \"a\": always x <= N\ncheck:\n    N in 1..2\n    deadlock off\n";
    let (code, out, _) = try_text("size", src, &["expect \"size\": always N >= 1"]);
    assert_eq!(code, Some(0), "{out}");
    assert!(
        out.contains("PROVED a\nBROKEN size: not true at the start\n"),
        "{out}"
    );
    let next = "Next steps\n  - Correct or drop the tried rule that is broken.\n";
    assert!(out.contains(next), "{out}");
}

#[test]
fn a_rule_to_try_that_takes_long() {
    let all = "all a in 1..90000: all b in 1..90000: all c in 1..90000";
    let rule = format!("expect \"slow\": always ({all}: a + b + c > x - 9)");
    let (code, out, _) = try_text("slow", COUNTER, &[&rule]);
    assert_eq!(code, Some(0), "{out}");
    let line = "No run that was seen breaks the other rules to try, but the check ended before";
    assert!(out.starts_with(line), "{out}");
    assert!(out.contains("PROVED small\n"), "{out}");
}

#[test]
fn rules_that_cannot_be_tried() {
    let one = "a rule to try is one `expect \"name\": …`";
    let ok = "expect \"h\": always true";
    let names = "give the rule to try another name";
    for (rules, want) in [
        (&["assume x > 1"][..], one),
        (&["expect \"h\": always true\nassume x > 1"], one),
        (&["assume x > 1\nexpect \"h\": always true"], one),
        (&["def f = 1"], one),
        (&["model \"M\"\nexpect \"h\": always true"], one),
        (&["scenario \"s\": Up"], one),
        (&[""], one),
        (&["# Nothing."], one),
        (&["expect \"\": always true"], "the name of a rule to try"),
        (&["expect \"small\u{200b}\": always true"], "the name of a rule to try"),
        (&["expect \"h \": always true"], "the name of a rule to try"),
        (&["expect \"h\\nPROVED small\": always true"], "the name of a rule to try"),
        (&[ok, ok], "there is already a rule \"h\": give"),
        (&["expect \"small\": always true"], names),
        (&["expect \"seen\": always true"], names),
        (&["expect \"no step fails\": always true"], names),
        (&["expect \"no deadlock\": always true"], names),
        (&["expect \"h\": always (x <"], "mistake in a rule to try:\nerror: "),
        (&["--suggest"], "mistake in a rule to try:\nerror: "),
        (
            &[ok, "# Why.\nexpect \"g\":\n    always x == y"],
            "mistake in a rule to try:\nerror: `y` is not defined\n --> 3:17\n",
        ),
        (
            &["expect \"g\": always x == true", ok],
            "mistake in a rule to try:\nerror: these can never be equal: the left side is 0..9, the \
             right side is true\n --> 1:20\n",
        ),
    ] {
        let src = COUNTER.replace("check:", "scenario \"seen\": Up\ncheck:");
        let (code, out, err) = try_text("refused", &src, rules);
        assert_eq!((code, out.as_str()), (Some(2), ""), "{rules:?} {err}");
        assert!(err.contains(want), "{rules:?} {err}");
    }
    // The names of the rules that come from a more abstract model.
    for name in ["one at a time (critical.qed)", "starts like critical.qed"] {
        let rule = format!("expect \"{name}\": always true");
        let (code, _, err) = induct(&["examples/ticket_lock.qed", "--try", &rule]);
        assert_eq!(code, Some(2), "{name}");
        assert!(err.contains(names), "{err}");
    }
    // Mistakes of the model itself come first.
    let (code, _, err) = try_text("mistake", "var x: 0..9 = y\n", &["nonsense"]);
    assert_eq!(code, Some(2));
    assert!(err.contains("`y` is not defined"), "{err}");
}

#[test]
fn a_search_for_helper_rules_without_a_proof() {
    // The rule fails in a run, so there is no proof of it. The other one has one.
    let src = "var x: 0..9 = 0\naction Up:\n    when x < 9\n    x += 1\n\
               expect \"small\": always x < 5\nexpect \"fits\": always x < 10\n";
    let (code, out, _) = induct_text("small", src, &["--suggest"]);
    let want = ", for this size\nBROKEN small: not true in a state that a run gets to\n\
                PROVED fits\n";
    assert!(code == Some(1) && out.contains(want), "{out}");
    let (code, out, _) = induct(&["--suggest", "--time-limit", "0s", ALONE]);
    assert_eq!(code, Some(2));
    let late = "The search for helper rules ran out of time. That says nothing against";
    assert!(out.contains(late), "{out}");
    assert!(
        out.contains("More time may help: `qedo induct --suggest --time-limit 60s "),
        "{out}"
    );
    // Questions go to files here too, those of the search after the others.
    let files = |options: &[&str]| {
        let dir = std::env::temp_dir().join(format!("qedo-induct-files-{}", std::process::id()));
        induct(&[options, &["--smt-out", dir.to_str().unwrap(), ALONE]].concat());
        let count = std::fs::read_dir(&dir).unwrap().count();
        std::fs::remove_dir_all(dir).unwrap();
        count
    };
    let (alone, with) = (files(&[]), files(&["--suggest"]));
    assert!(with > alone && alone > 0, "{alone} {with}");
}

/// The rules of the other file come after the helper rules in the last proof.
#[test]
fn helper_rules_next_to_rules_of_another_file() {
    let dir = std::env::temp_dir().join(format!("qedo-induct-two-files-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let other = "model \"Other\"\nvar s: 0..9 = 0\naction Up:\n    when s < 9\n    s += 1\n\
                 expect \"fits\": always s <= 9\nexpect \"small\": always s <= 5\n";
    std::fs::write(dir.join("other.qed"), other).unwrap();
    let lock = std::fs::read_to_string(root().join(ALONE)).unwrap();
    for (line, small) in [
        ("use \"other.qed\" as M", "small (M)"),
        (
            "var t: 0..9 = 0\naction Next:\n    when t < 9\n    t += 1\n\
          refines \"other.qed\" where s means t",
            "small (other.qed)",
        ),
    ] {
        let path = dir.join("main.qed");
        std::fs::write(&path, format!("{}\n{line}\n", lock.trim_end())).unwrap();
        let (code, out, err) = induct(&["--suggest", path.to_str().unwrap()]);
        assert!(out.contains("\nPROVED one at a time\n"), "{out}{err}");
        assert!(out.contains("\nexpect \"helper 1\": always "), "{out}");
        let fails = format!("\nBROKEN {small}: not true in a state that a run gets to\n");
        assert!(code == Some(1) && out.contains(&fails), "{out}");
        assert!(!out.contains("PROVED helper"), "{out}");
    }
    std::fs::remove_dir_all(dir).unwrap();
}

/// The search is not for rules about steps, and a hard question gets all of its
/// time if there is no search.
#[test]
fn a_rule_that_a_search_cannot_help() {
    let src = "var x: 0..9 = 0\nvar y: 0..9 = 0\naction Up:\n    when x < 9\n    x += 1\n\
               action Reset:\n    when y > x\n    x = 0\nexpect \"never down\": always x >= was x\n";
    let (_, out, _) = induct_text("steps", src, &[]);
    assert!(
        out.contains("\nNOT PROVED never down\n") && !out.contains("--suggest"),
        "{out}"
    );
    let (code, out, _) = induct_text("steps", src, &["--suggest"]);
    let none = "  No search for helper rules. They can only help a rule about single states ";
    assert!(code == Some(2) && out.contains(none), "{out}");
    assert!(!out.contains("The search"), "{out}");
}

/// A directory with a solver that knows nothing about the questions of `case`,
/// unless its command says so.
#[cfg(unix)]
fn slow_solver(name: &str, head: &str, case: &str) -> PathBuf {
    use std::os::unix::fs::PermissionsExt;
    let dir = std::env::temp_dir().join(format!("qedo-induct-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let solver = format!(
        "#!/bin/sh\n{head}\ntext=$(cat)\ncase $text in {case} || {{ echo unknown; exit; }};; \
         esac\nPATH=${{PATH#*:}}\nprintf '%s\\n' \"$text\" | z3 \"$@\"\n"
    );
    let program = dir.join("z3");
    std::fs::write(&program, solver).unwrap();
    std::fs::set_permissions(&program, std::fs::Permissions::from_mode(0o755)).unwrap();
    dir
}

/// This solver has no answer for `small` where it is also told about `far`.
#[cfg(unix)]
#[test]
fn a_rule_to_try_that_costs_another_proof() {
    let case = "*'x 424242))'*'(not (< '*' 9)))'*) false";
    let dir = slow_solver("costs", "", case);
    let model = dir.join("costs.qed");
    std::fs::write(&model, COUNTER).unwrap();
    let far = "expect \"far\": always x < 424242";
    let args = ["induct", model.to_str().unwrap(), "--try", far];
    let out = qedo_with(&args, Some(&dir));
    std::fs::remove_dir_all(&dir).unwrap();
    let text = String::from_utf8(out.stdout).unwrap();
    assert_eq!(out.status.code(), Some(0), "{text}");
    for line in [
        "\nPROVED small\nPROVED far\n",
        "\n    With the tried rules, some rules of the model have no proof. They are proved without them.\n",
        "\n  - Do not add all of the tried rules: they make other proofs too hard.",
    ] {
        assert!(text.contains(line), "{line}: {text}");
    }
}

/// A question that needs much time gets it in the end, also when the search found
/// helper rules for another rule. This solver knows nothing about one number until
/// it has 10 seconds.
#[cfg(unix)]
#[test]
fn a_hard_question_next_to_a_search() {
    let head = "for a in \"$@\"; do case $a in -t:*) t=${a#-t:};; esac; done";
    let dir = slow_solver("hard", head, "*424242*) [ \"$t\" -ge 10000 ]");
    let lock = std::fs::read_to_string(root().join(ALONE)).unwrap();
    let more = "\nvar hard: 1..1000000 = any\nexpect \"start\": always hard != 424242\n";
    let model = dir.join("hard.qed");
    std::fs::write(&model, lock + more).unwrap();
    let args = ["induct", "--suggest", "--timeout-ms", "20000"];
    let args = [&args[..], &[model.to_str().unwrap()]].concat();
    let out = qedo_with(&args, Some(&dir));
    std::fs::remove_dir_all(&dir).unwrap();
    let text = String::from_utf8(out.stdout).unwrap();
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert!(text.contains("\nBROKEN start: "), "{text}");
    assert!(text.contains("\nexpect \"helper 1\": "), "{text}");
}

#[test]
fn a_rule_may_go_beyond_the_range_of_int() {
    let model = "type R = { n: int }\nvar k: 0..5 = 0\naction Set(v: 0..5):\n    k = v\n\
                 expect \"far\": always R { n: k + 100 }.n >= 100\n\
                 expect \"not 3\": always R { n: k + 100 }.n >= 100 and k != 3\n\
                 check:\n    int in 0..3\n";
    let (code, out, _) = induct(&["--steps", "1", &at("far.qed", model)]);
    assert_eq!(code, Some(1), "{out}");
    let lines: Vec<_> = out.lines().skip(1).take_while(|l| !l.is_empty()).collect();
    let want = [
        "HOLDS for 1 step: far",
        "BROKEN not 3: not true after 1 step",
        "    0. initial state: k = 0",
        "    1. Set: k = 3",
    ];
    assert_eq!(lines, want);
}

#[test]
fn check_dispatches_proofs_and_bounded_search() {
    let path = std::env::temp_dir().join(format!("engines-{}.qed", std::process::id()));
    let file = path.to_str().unwrap();
    let check = |engine: &str, rule: &str, flags: &[&str], status: i32, expected: &str| {
        let src = format!("model \"Counter\"\nvar n: 0..2 = 0\naction Up:\n    n = (n + 1) mod 3\nexpect \"safe\": {rule}\ncheck:\n    engine {engine}\n");
        std::fs::write(&path, src).unwrap();
        let out = qedo(&[&["check", file], flags].concat());
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(out.status.code(), Some(status), "{text}");
        assert!(text.contains(expected), "{expected} missing in {text}");
    };
    let safe = "always n <= 2";
    let bad = "always n < 2";
    check("induct", safe, &[], 0, "PROVED safe");
    check("induct", "always n > 0", &[], 1, "BROKEN safe");
    check("induct", "possible n == 2", &[], 3, "not covered");
    check("symbolic", safe, &[], 3, "HOLDS for 10 steps");
    check("symbolic\n    max depth 1", bad, &[], 3, "HOLDS for 1 step");
    check(
        "symbolic\n    max depth 1",
        bad,
        &["--max-depth", "2", "--time-limit", "30s"],
        1,
        "BROKEN safe",
    );
    check(
        "induct\n    max depth 1",
        safe,
        &[],
        2,
        "induction has no max depth",
    );
    check(
        "induct\n    engine explore",
        safe,
        &[],
        2,
        "only one engine",
    );
    check("induct", safe, &["--workers", "2"], 2, "incompatible");
    check("induct", safe, &["--max-depth", "2"], 2, "incompatible");
    check("induct", safe, &["--time-limit", "1s"], 2, "incompatible");
    check("induct", safe, &["--exclude-model", "Other"], 0, "PROVED");
    for flag in ["--progress", "--skip-orders", "--no-symmetry"] {
        check("induct", safe, &[flag], 2, "exploration flags");
    }
    check(
        "induct",
        safe,
        &["--simulate", "--runs", "1"],
        0,
        "Simulated",
    );
    check("induct", safe, &["--json"], 0, "\"models\"");
    check("explore", safe, &[], 0, "reachable states");
    check("symbolic", "possible n == 2", &[], 0, "explicit checker");
    check(
        "induct",
        "always n >= 0\nscenario \"twice\": Up then Up",
        &[],
        2,
        "do not check scenarios",
    );
    check("induct", safe, &["--rules-of", file], 0, "");

    // An incomplete first input must not hide a later failure.
    let second = path.with_extension("second.qed");
    std::fs::copy(&path, &second).unwrap();
    check("symbolic", safe, &[], 3, "HOLDS");
    let both = || qedo(&["check", file, second.to_str().unwrap()]);
    let out = both();
    assert_eq!(out.status.code(), Some(3));
    assert!(String::from_utf8_lossy(&out.stdout).contains("PROVED safe"));
    std::fs::write(&second, "expect \"broken\": always false\n").unwrap();
    assert_eq!(both().status.code(), Some(1));
    std::fs::remove_file(second).unwrap();
    std::fs::remove_file(path).unwrap();
}

#[test]
fn engine_bounds_and_capabilities_are_explicit() {
    let path = std::env::temp_dir().join(format!("sweep-engine-{}.qed", std::process::id()));
    let run = |src: &str, args: &[&str]| {
        std::fs::write(&path, src).unwrap();
        let out = qedo(&[&["check", path.to_str().unwrap()], args].concat());
        (
            out.status.code(),
            format!(
                "{}{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            ),
        )
    };
    let src = "const N = 1\nvar n: 0..3 = 0\naction Up:\n    n = (n + 1) mod 4\nexpect \"limit\": always n < N\ncheck:\n    engine symbolic\n    max depth N\n    N in 1..2\n";
    let (code, text) = run(src, &[]);
    assert_eq!(code, Some(2), "{text}");
    assert!(text.contains("one max depth"), "{text}");
    assert_eq!(run(src, &["--max-depth", "2"]).0, Some(1));
    let unsupported =
        "channel c: bool max 0 (sync)\naction Go:\n    send true on c\ncheck:\n    engine induct\n";
    let (code, text) = run(unsupported, &[]);
    assert_eq!(code, Some(2), "{text}");
    assert!(
        text.contains("UNSUPPORTED") && text.contains("engine explore"),
        "{text}"
    );
    std::fs::remove_file(path).unwrap();
}

#[test]
fn json_dispatch_preserves_the_kind_of_evidence() {
    let path = std::env::temp_dir().join(format!("solver-json-{}.qed", std::process::id()));
    let file = path.to_str().unwrap();
    let check = |engine: &str, rule: &str, code, extra: &[&str]| {
        let src = format!("const N = 2\nvar n: 0..N = 0\naction Up:\n    n = (n + 1) mod (N + 1)\nexpect \"safe\": {rule}\ncheck:\n    N in 1..2\n    engine {engine}\n");
        std::fs::write(&path, src).unwrap();
        let out = qedo(&[&["check", "--json", file], extra].concat());
        assert_eq!(out.status.code(), Some(code), "{out:?}");
        serde_json::from_slice::<serde_json::Value>(&out.stdout).unwrap()
    };
    let witness = check(
        "symbolic",
        "possible n == 1",
        0,
        &["--no-symmetry", "--workers", "1"],
    );
    assert_eq!(witness["models"].as_array().unwrap().len(), 2);
    let proof = check("induct", "always n <= N", 0, &[]);
    assert_eq!(proof["solver"]["swept"][0], "N");
    assert_eq!(proof["solver"]["status"], "proved");
    assert_eq!(proof["solver"]["results"][0]["verdict"], "proved");
    assert_eq!(
        check("induct", "always n > 0", 1, &[])["solver"]["status"],
        "failed"
    );
    assert_eq!(
        check("induct", "possible n == 1", 3, &[])["solver"]["results"][0]["verdict"],
        "skipped"
    );
    let skipped = check("symbolic", "eventually n == 1", 3, &[]);
    assert_eq!(skipped["solver"]["results"][0]["verdict"], "skipped");
    assert_eq!(qedo(&["check", file]).status.code(), Some(3));
    let short = check("symbolic", "always n < 2", 3, &["--max-depth", "1"]);
    assert!(short["solver"]["results"][0].get("replay").is_none());
    assert!(skipped["solver"]["results"][0].get("replay").is_none());
    assert!(proof["solver"]["results"][0].get("replay").is_none());
    assert_eq!(short["solver"]["depth"], 1);
    assert_eq!(short["solver"]["results"][0]["verdict"], "bounded");
    assert_eq!(short["solver"]["status"], "incomplete");
    let broken = check("symbolic", "always n < 2", 1, &["--max-depth", "2"]);
    assert!(broken["solver"]["results"][0]["detail"]
        .as_str()
        .unwrap()
        .contains("Up: n = 2"));
    let both = check(
        "symbolic",
        "always n < 1\nexpect \"safe\": always n < 2",
        1,
        &[],
    );
    let rules = &both["solver"]["results"];
    assert!(!rules[0]["detail"].as_str().unwrap().contains("Up: n = 2"));
    for (i, size) in [1, 2].into_iter().enumerate() {
        let replay = &rules[i]["replay"];
        assert_eq!(replay["model"]["sweep"][0]["value"]["v"], size);
        assert!(replay["model"].get("check").is_none());
        let steps = replay["trace"]["steps"].as_array().unwrap();
        assert_eq!(steps.len(), size + 1);
        for (n, step) in steps.iter().enumerate() {
            assert_eq!(step["state"]["globals"]["n"]["v"], n);
        }
        assert_eq!(steps[1]["unit"], 0);
        assert_eq!(steps[1]["writes"]["n"], 4);
    }
    let zero = check("symbolic", "always n > 0", 1, &[]);
    assert_eq!(
        zero["solver"]["results"][0]["replay"]["trace"]["steps"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    let second = rules[1]["detail"].as_str().unwrap();
    assert!(
        second.contains("N = 2") && second.contains("Up: n = 2"),
        "{both}"
    );
    for engine in ["induct\n    max depth 1", "induct\n    engine symbolic"] {
        assert!(check(engine, "always n <= N", 2, &[])["errors"].is_array());
    }
    assert!(check("induct", "always unknownName", 2, &[])["errors"].is_array());
    assert!(check("induct", "always (", 2, &[])["errors"].is_array());
    assert_eq!(
        check("symbolic", "eventually n == 1", 3, &[])["solver"]["results"][0]["verdict"],
        "skipped"
    );
    std::fs::write(&path, "var x: bool = true\ncheck:\n    engine symbolic\n").unwrap();
    assert_eq!(qedo(&["check", file]).status.code(), Some(2));
    let out = qedo(&["check", "--json", file]);
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8(out.stdout).unwrap().contains("No rules"));
    std::fs::write(&path, "const N = 4\nassume N >= 4\nvar n: 0..9 = 0\naction Go:\n    when n < 9\n    n += 1\nexpect \"r\": always n < 5\ncheck:\n    N in 4..5\n    engine induct\n    deadlock off\n").unwrap();
    let out = qedo(&["check", "--json", file]);
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(
        doc["solver"]["results"][0]["verdict"], "not proved",
        "{doc}"
    );
    assert!(doc["solver"]["results"][0]["detail"]
        .as_str()
        .unwrap()
        .contains("N = 4"));
    std::fs::remove_file(path).unwrap();
}

#[test]
fn automatic_conservation_is_a_proof_of_the_family() {
    let transfers = "crates/qedo-induct/tests/models/transfers.qed";
    let out = qedo(&["check", "--json", transfers]);
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let models = doc["models"].as_array().unwrap();
    assert_eq!(models.len(), 8);
    for model in models {
        let check = &model["check"];
        assert!(
            check["notes"].to_string().contains("for every N and Total"),
            "{check}"
        );
        assert_eq!(check["all_hold"], true);
        assert!(check["results"][0].get("conservation").is_none());
        assert_eq!(
            check["results"][1]["conservation"],
            serde_json::json!({"status":"all_sizes","swept":["N","Total"]})
        );
    }
    let path = std::env::temp_dir().join(format!("auto-prove-{}.qed", std::process::id()));
    let file = path.to_str().unwrap();
    let run = |src: &str, flags: &[&str], code| {
        std::fs::write(&path, src).unwrap();
        let out = qedo(&[&["check", file], flags].concat());
        let text = String::from_utf8(out.stdout).unwrap();
        assert_eq!(
            out.status.code(),
            Some(code),
            "{text} {}",
            String::from_utf8_lossy(&out.stderr)
        );
        text
    };
    let src = "const N = 4
assume N >= 4
var a: 0..N = N
var b: 0..N = 0
action Move:
    when a > 0
    a = a - 1
    b = b + 1
done when a == 0
expect \"total\": conserved a + b
check:
    N in 4..5
";
    let proof = "for every N";
    assert_eq!(run(src, &[], 0).matches(proof).count(), 2);
    assert!(!run(src, &["--simulate", "--runs", "1"], 0).contains(proof));
    assert!(!run(
        &src.replace("N in 4..5", "N in 4..5\n    engine simulate\n    runs 1"),
        &[],
        0
    )
    .contains(proof));
    std::fs::write(&path, src).unwrap();
    let missing = Command::new(env!("CARGO_BIN_EXE_qedo"))
        .args(["check", file])
        .env("QEDO_Z3", path.with_extension("missing"))
        .output()
        .unwrap();
    assert!(missing.status.success());
    assert!(!String::from_utf8(missing.stdout).unwrap().contains(proof));
    let mixed = src.replace(
        "check:",
        "expect \"total\": conserved b\nexpect \"wrong\": always false\ncheck:",
    );
    let results = |src: &str, code| {
        let doc: serde_json::Value = serde_json::from_str(&run(src, &["--json"], code)).unwrap();
        doc["models"][0]["check"]["results"].clone()
    };
    let both = results(&mixed, 1);
    assert_eq!(both[0]["conservation"]["status"], "all_sizes");
    assert_eq!(both[1]["conservation"]["status"], "unproved");
    let size = src.split("check:").next().unwrap();
    let checked = results(size, 0);
    assert_eq!(checked[0]["verdict"], "holds");
    assert_eq!(checked[0]["conservation"]["status"], "unproved");
    let fixed = results(
        &size.replace("a = a -", "a -=").replace("b = b +", "b +="),
        0,
    );
    assert_eq!(
        fixed[0]["conservation"],
        serde_json::json!({"status":"local"})
    );
    let out = run(&mixed, &[], 1);
    assert_eq!(out.matches(proof).count(), 2, "{out}");
    assert!(out.contains("changes the value") && out.contains("\"wrong\" fails"));
    let dead = run(&src.replace("done when a == 0", ""), &[], 1);
    assert!(dead.contains(proof) && dead.contains("no deadlock"));
    // Correct for all tested sizes but false for larger ones.
    let larger = src.replace("b = b + 1", "b = b + (1 if N <= 5 else 0)");
    assert!(!run(&larger, &[], 0).contains(proof));
    let broken = run(&larger.replace("4..5", "4..6"), &[], 1);
    assert!(broken.contains("changes the value") && !broken.contains(proof));
    std::fs::remove_file(path).unwrap();
}

#[test]
fn optional_proof_honors_the_local_solver_override() {
    let dir = slow_solver(
        "optional",
        ": > \"$0.asked\"; echo unknown; exit",
        "*) true",
    );
    let model = "crates/qedo-induct/tests/models/transfers.qed";
    for (program, path) in [
        (dir.join("z3"), PathBuf::new()),
        (PathBuf::new(), dir.clone()),
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_qedo"))
            .current_dir(root())
            .args(["check", model])
            .env("QEDO_CACHE", &dir)
            .env("QEDO_Z3", program)
            .env("PATH", path)
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        assert!(!String::from_utf8(out.stdout)
            .unwrap()
            .contains("for every N"));
        std::fs::remove_file(dir.join("z3.asked")).expect("asked the selected local solver");
    }
    std::fs::remove_dir_all(dir).unwrap();
}
