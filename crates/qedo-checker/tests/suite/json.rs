//! Qedo View JSON golden tests. The saved documents double as the fixtures of
//! the browser renderer (`web/qedo-react/test/fixtures`), so the renderer is
//! always tested against what the checker writes today. `UPDATE_GOLDEN=1`
//! rewrites them; review the diff (and the renderer's snapshots).

use qedo_checker::explore::TraceStep;
use qedo_checker::json;
use qedo_checker::Verdict;
use std::path::{Path, PathBuf};

fn doc(src: &str) -> String {
    match qedo_checker::check(src) {
        Ok(reports) => json::document(src, &reports),
        Err(diags) => json::errors(src, &diags),
    }
}

/// Models whose documents are saved: the examples, every ported classic that
/// is quick in a debug build, and the feature cases that exercise the rest of
/// the format.
fn models() -> Vec<PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut out = Vec::new();
    for dir in [
        "../../examples",
        "../qedo-core/tests/scenarios",
        "tests/json",
    ] {
        for e in std::fs::read_dir(root.join(dir)).unwrap() {
            let p = e.unwrap().path();
            let slow = p.file_stem().is_some_and(|s| s == "paxos");
            if p.extension().is_some_and(|e| e == "qed") && !slow {
                out.push(p);
            }
        }
    }
    for case in [
        "monitors",
        "pools",
        "faults",
        "timers",
        "channel_options",
        "liveness",
        "sweep_int",
        "limits",
        "unsupported",
        "errors_types",
        "bad_init",
        "types",
        "too_many_conditions",
        "settings",
    ] {
        out.push(root.join(format!("tests/cases/{case}.qed")));
    }
    out.sort();
    out
}

#[test]
fn fixtures() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let fixtures = root.join("../../web/qedo-react/test/fixtures");
    let update = std::env::var_os("UPDATE_GOLDEN").is_some();
    let files = models();
    let failures: Vec<String> = std::thread::scope(|s| {
        let handles: Vec<_> = files
            .iter()
            .map(|path| {
                let fixtures = &fixtures;
                s.spawn(move || {
                    let src = std::fs::read_to_string(path).unwrap();
                    let got = doc(&src);
                    let name = path.file_stem().unwrap().to_str().unwrap();
                    let out = fixtures.join(format!("{name}.json"));
                    if update {
                        std::fs::create_dir_all(fixtures).unwrap();
                        std::fs::write(&out, &got).unwrap();
                        return None;
                    }
                    let want = std::fs::read_to_string(&out).unwrap_or_default();
                    (got != want).then(|| name.to_string())
                })
            })
            .collect();
        handles
            .into_iter()
            .filter_map(|h| h.join().unwrap())
            .collect()
    });
    assert!(
        failures.is_empty(),
        "JSON changed for {} (UPDATE_GOLDEN=1 to accept)",
        failures.join(", ")
    );
}

#[test]
fn strings_are_escaped() {
    let src = "model \"a \\\"quoted\\\" \\\\ name\"\nvar x: 0..1 = 0\naction Up:\n    when x < 1\n    x += 1\n";
    let d = doc(src);
    assert!(d.contains(r#""name":"a \"quoted\" \\ name""#), "{d}");
}

#[test]
fn shown_values_are_checked() {
    let model = |view: &str| {
        doc(&format!(
            "var x: 0..1 = 0\naction Up:\n    when x < 1\n    x += 1\nview:\n{view}"
        ))
    };
    let d = model("    show next = x + 1\n    show half = 1 / x\n");
    let int = |v| format!(r#"{{"k":"int","v":{v}}}"#);
    // `half` has no value while x is 0.
    assert!(
        d.contains(&format!(r#""shown":{{"next":{}}}"#, int(1))),
        "{d}"
    );
    let both = format!(r#""shown":{{"next":{},"half":{}}}"#, int(2), int(1));
    assert!(d.contains(&both), "{d}");
    let d = model("    show a = x\n    show a = 1\n");
    assert!(d.contains("`a` is already shown"), "{d}");
    let d = model("    show x = 1\n");
    assert!(d.contains("`x` is already a variable"), "{d}");
    let d = model("    show ready = enabled(Up)\n");
    assert!(
        d.contains(r#""shown":{"ready":{"k":"bool","v":true}}"#),
        "{d}"
    );
    assert!(
        d.contains(r#""shown":{"ready":{"k":"bool","v":false}}"#),
        "{d}"
    );
    // Only the state is known, not the step to it.
    let d = model("    show a = just_up\ndef just_up = last step is Up\n");
    assert!(d.contains("`show` is about one state"), "{d}");
    let d = model("    state when just_up as colour \"red\"\ndef just_up = last step is Up\n");
    assert!(d.contains("`state when` is about one state"), "{d}");
    let d = model("    show a = missing\n");
    assert!(d.contains("`missing` is not defined"), "{d}");
}

#[test]
fn only_enum_types_are_named_in_a_view() {
    let d = doc(
        "const S = {1, 2}\ntype T = S\ntype U = u(n: 0..1) | v\ntype E = a | b\n\
         var x: T = 1\nview:\n    T, U, x as colours {1: \"red\"}\n    T, E as colours {a: \"red\"}\n",
    );
    assert_eq!(d.matches(r#""types":"#).count(), 1, "{d}");
    assert!(d.contains(r#""types":["{a, b}"]"#), "{d}");
}

#[test]
fn control_characters_are_escaped() {
    // Diagnostics render with line breaks and tabs.
    let d = doc("var x: 0..3 = \n\tbad\r\n");
    assert!(d.contains("\\n"), "{d}");
    assert!(!d.contains('\t') && !d.contains('\r'), "{d}");
    let start = d.find("\"text\":\"").unwrap();
    assert!(
        !d[start..].lines().nth(1).is_some_and(|l| !l.is_empty()),
        "{d}"
    );
}

#[test]
fn every_document_is_one_line_of_json() {
    for path in models() {
        let src = std::fs::read_to_string(&path).unwrap();
        let d = doc(&src);
        assert!(d.ends_with("}\n"), "{}", path.display());
        assert_eq!(d.lines().count(), 1, "{}", path.display());
        assert!(
            d.starts_with("{\"version\":1,\"models\":"),
            "{}",
            path.display()
        );
    }
}

/// Steps with names of their own that go on with the same code start at its
/// line, not at the `if` or `loop:` before it.
#[test]
fn steps_that_share_code_have_its_line() {
    let src = "var up: bool = false
var n: 0..2 = 0
actor A:
    process:
        loop:
            up = not up
            if up:
                then rose
            else:
                then fell
            n = 1
            then tail
            if up:
                then p
            else:
                then q
";
    let d = doc(src);
    let step = |s: &str, line: usize| format!("\"label\":\"{s}\",\"line\":{line},");
    let place = |s: &str, line: usize, lines: &str| {
        format!("{{\"name\":\"A.{s}\",\"line\":{line},\"lines\":[{lines}],")
    };
    for want in [
        step("start", 6),
        step("rose", 11),
        step("fell", 11),
        step("tail", 13),
        step("p", 6),
        step("q", 6),
        place("rose", 11, "[11,12]"),
        place("fell", 11, "[11,12]"),
        place("p", 6, "[6,8],[10,10]"),
        place("q", 6, "[6,8],[10,10]"),
    ] {
        assert!(d.contains(&want), "{want}\n{d}");
    }
}

/// The end of a process is no step to cover, whatever its label.
#[test]
fn labels_at_the_end_are_not_covered() {
    let src = "var b: bool = any
actor A:
    process:
        if b:
            then p
        else:
            then q
";
    let d = doc(src);
    assert!(d.contains("\"name\":\"A.start\""), "{d}");
    assert!(!d.contains("\"name\":\"A.p\""), "{d}");
    assert!(!d.contains("\"name\":\"A.q\""), "{d}");
}

#[test]
fn approximate_checks_are_incomplete_even_without_collisions() {
    let src = "var x: 0..1 = 0\naction Stay:\n    x = 0\ncheck:\n    memory approximate\n";
    let text = doc(src);
    assert!(text.contains(r#""incomplete":["approximate"]"#), "{text}");
    let exact = doc(&src.replace("approximate", "exact"));
    assert!(exact.contains(r#""incomplete":[]"#), "{exact}");
    let other = doc(&src.replace("approximate", "other"));
    assert!(other.contains("Unknown memory setting") && other.contains(r#""incomplete":[]"#));
    let sim = doc(&format!("{src}    engine simulate\n    runs 1\n"));
    assert!(sim.contains(r#""incomplete":["simulation"]"#), "{sim}");
}

#[test]
fn what_was_not_followed() {
    let src = "var l: list of 0..1 = [0 for i in 1..1000]\nvar n: int = 8\n\
               action Longer:\n    l = append(l, 1)\naction More:\n    n = n + 1\n";
    let text = doc(src);
    assert!(text.contains(r#""incomplete":["int","list"]"#), "{text}");
    let report = qedo_checker::render(&qedo_checker::check(src).unwrap()[0]);
    let want = "Incomplete: exploration stopped at the `int` range and 1,000 items in a list \
                without `max`. Results cover";
    assert!(report.contains(want), "{report}");
    // Each by itself.
    let one = |src: &str| {
        let text = doc(src);
        let from = text.find(r#""incomplete":"#).unwrap();
        text[from..].split(']').next().unwrap().to_string()
    };
    let int = "var n: int = 8\naction More:\n    n = n + 1\n";
    assert_eq!(one(int), r#""incomplete":["int""#);
    let list = "var l: list of 0..1 = [0 for i in 1..1000]\naction Longer:\n    l = append(l, 1)\n";
    assert_eq!(one(list), r#""incomplete":["list""#);
}

/// Each step of a run says where the graph has its state, or one that counts as
/// the same: with other names of copies, other names, or other values of
/// ignored variables.
#[test]
fn runs_lie_in_the_graph() {
    let names = "type V = a | b | c
var done: set of V = {}
var last: V or none = none
action Take(v: V):
    when v not in done
    done = done | {v}
    last = v
expect \"never full\": always len(done) < 3
";
    let copies = "actor P count 3:
    var n: 0..1 = 0
    action Up:
        when n == 0
        n = 1
expect \"some rest\": always (some p in P: p.n == 0)
";
    let ignored = "var x: 0..2 = 0
var y: 0..1 = any
action Up:
    when x < 2
    x += 1
    y = 1 - y
expect \"small\": always x < 2
check:
    ignore y
";
    let plain = "var x: 0..2 = 0
action Up:
    x = (x + 1) mod 3
expect \"ends\": eventually always x == 0
";
    // The counter of the loop is not shown, so some states look the same.
    let counted = "var x: 0..1 = 0
actor P:
    process:
        for i in 1..3:
            then a
            x = 0
        then b
        x = 1
expect \"x\": always x == 0
";
    let kept = &ignored.replace("ignore y", "ignore all but (x, 0)");
    for src in [names, copies, ignored, kept, plain, counted] {
        let report = &qedo_checker::check(src).unwrap()[0];
        let graph = report.graph.as_ref().expect("a small graph");
        let (Verdict::Fails(run) | Verdict::Witnessed(run)) = &report.results[0].verdict else {
            panic!("a run: {src}");
        };
        let at: Vec<u32> = run.steps.iter().map(|s| s.at.expect("a place")).collect();
        assert!(graph.init.contains(&at[0]), "{src}");
        for (pair, step) in at.windows(2).zip(&run.steps[1..]) {
            let edge = |e: &(u32, u32, u32)| (e.0, e.1) == (pair[0], pair[1]);
            assert!(step.unit.is_none() || graph.edges.iter().any(edge), "{src}");
        }
        let moved = |(s, at): (&TraceStep, &u32)| graph.states[*at as usize] != s.state;
        let others = src == names || src == copies;
        assert_eq!(run.steps.iter().zip(&at).any(moved), others, "{src}");
        let text = doc(src);
        for at in &at {
            assert!(text.contains(&format!("}},\"at\":{at}}}")), "{src}");
        }
    }
    let large =
        "var x: 0..99 = 0\naction Up:\n    x = (x + 1) mod 100\nexpect \"few\": always x < 5\n";
    assert!(doc(large).contains("\"graph\":null") && !doc(large).contains("},\"at\":"));
}

#[test]
fn diagrams_distinguish_rendezvous_from_fifo() {
    let src = include_str!("../../../../examples/messaging/rendezvous.qed");
    let view = doc(src);
    assert!(view.contains(r#""delivery":"sync""#));
    assert!(view.contains(r#""delivery":"fifo""#));
}

#[test]
fn wait_cycle_preserves_every_link() {
    let deadlock = |src: &str| {
        let value: serde_json::Value = serde_json::from_str(&doc(src)).unwrap();
        value["models"][0]["check"]["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["name"] == "no deadlock")
            .unwrap()["trace"]
            .clone()
    };
    let ring = deadlock("actor R count 12:\n    var ready: bool = false\n    process:\n        when R[me.id mod 12 + 1].ready\n");
    assert_eq!(
        ring["wait_cycle"],
        serde_json::json!((1..=12).map(|i| format!("R[{i}]")).collect::<Vec<_>>())
    );
    let blocked = deadlock("var x: bool = false\naction Up:\n    when x\n    x = false\n");
    assert!(blocked["waiting"].is_array());
    assert!(blocked.get("wait_cycle").is_none());
}

#[test]
fn sampled_paths_are_distinct_from_explored_successors() {
    let src = include_str!("../cases/sample_rates.qed");
    let sample = |s: &str| {
        let d: serde_json::Value = serde_json::from_str(&doc(s)).unwrap();
        d["models"][0]["check"]["results"].clone()
    };
    let one = sample(&src.replace("runs 100", "runs 1"));
    assert_eq!(one[1]["verdict"], "fails");
    assert_eq!(
        one[1]["estimate"],
        serde_json::json!({"event":"violated","count":0,"runs":1,"strategy":"random","seed":"42"})
    );
    assert_eq!(one[2]["estimate"]["event"], "reached");
    assert_eq!(one[3]["estimate"]["count"], 0);
    assert_eq!(one[4]["estimate"]["count"], 1);
    assert!(one[5].get("estimate").is_none());
    assert!(sample(src.split("check:").next().unwrap())[0]
        .get("estimate")
        .is_none());
    for strategy in ["coverage", "pct"] {
        let guided = sample(&format!("{src}    strategy {strategy}\n"));
        assert_eq!(guided[0]["estimate"]["strategy"], strategy);
    }
    let initial = sample(&src.replace("x == 0\nexpect", "x == 2\nexpect"));
    assert_eq!(initial[0]["estimate"]["count"], 100);
    let error = sample(&src.replace("always x != 2", "always 1 / x == 1"));
    assert!(error[1].get("estimate").is_none());
}
