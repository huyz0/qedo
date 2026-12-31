//! Checking real code against a model: trace checking (`verify`), value
//! encoding and test generation (§8.5 of the spec).

use qedo_checker::conform::events;
use qedo_checker::conform::jsonv::{self, Json};
use qedo_checker::conform::testgen::{self, Cover};
use qedo_checker::conform::values;
use qedo_checker::conform::verify::{self, Conformance, Options, RunResult};
use qedo_checker::ir::Model;
use qedo_checker::Verdict;

pub(crate) fn model(path: &str) -> Model {
    let full = format!("{}/tests/conform/{path}", env!("CARGO_MANIFEST_DIR"));
    let src = std::fs::read_to_string(&full)
        .or_else(|_| {
            std::fs::read_to_string(format!("{}/../../{path}", env!("CARGO_MANIFEST_DIR")))
        })
        .unwrap();
    let parsed = qedo_core::parse(&src);
    assert!(!parsed.has_errors(), "{path}: {:?}", parsed.diagnostics);
    qedo_checker::compile::compile(&src, &parsed.model)
        .unwrap()
        .remove(0)
}

fn results(m: &Model, log: &str, opts: &Options) -> Vec<RunResult> {
    let found = events::scan(0, log).unwrap();
    verify::verify(m, events::runs(found).unwrap(), opts).unwrap()
}

/// The plain-language result of checking `log` against a model.
fn text(path: &str, log: &str) -> String {
    text_with(path, log, &Options::default())
}

fn text_with(path: &str, log: &str, opts: &Options) -> String {
    let m = model(path);
    verify::render(&m, &["run.log".to_string()], &results(&m, log, opts))
}

fn ev(step: &str, actor: &str, id: &str, state: &str) -> String {
    let mut fields = vec![format!("\"step\":\"{step}\"")];
    if !actor.is_empty() {
        fields.push(format!("\"actor\":\"{actor}\""));
    }
    if !id.is_empty() {
        fields.push(format!("\"id\":{id}"));
    }
    if !state.is_empty() {
        fields.push(format!("\"state\":{{{state}}}"));
    }
    format!("{{\"qedo\":{{{}}}}}\n", fields.join(","))
}

const BANK: &str = "examples/bank.qed";

#[test]
fn a_correct_run_conforms() {
    let log = format!(
        "app started\n{}{}",
        ev("transfer", "Teller", "2", "\"alice\":20,\"bob\":10"),
        ev("transfer", "Teller[1]", "", "\"alice\":10")
    );
    assert_eq!(
        text(BANK, &log),
        "Bank: 1 run checked, all conform to the model\n  ✓ the run conforms (2 events)\n"
    );
}

#[test]
fn a_lost_update_does_not_conform() {
    let log = format!(
        "{}{}",
        ev("transfer", "Teller", "1", "\"alice\":20,\"bob\":10"),
        ev("transfer", "Teller", "2", "\"alice\":20,\"bob\":10")
    );
    assert_eq!(
        text(BANK, &log),
        "Bank: 1 run checked, 1 failed
  ✗ the run does not conform at run.log line 2: Teller[2] transfer
    How the model explains the run up to there:
    0. initial state: alice = 30, bob = 0
    1. Teller[1].transfer: alice = 20, bob = 10
    then the log has Teller[2] transfer, but after this step the model has alice = 10, the log has 20; the model has bob = 20, the log has 10
"
    );
}

/// Why the documents say to log before the lock is released: the order of the
/// numbers is the order of the steps, whatever the order of the lines.
#[test]
fn events_must_be_numbered_in_the_order_of_the_steps() {
    let numbered =
        |event: String, seq: usize| event.replace("}}\n", &format!(",\"seq\":{seq}}}}}\n"));
    let first = ev("transfer", "Teller", "1", "\"alice\":20,\"bob\":10");
    let second = ev("transfer", "Teller", "2", "\"alice\":10,\"bob\":20");
    // Numbered inside the lock: the lines may be swapped.
    let log = numbered(second.clone(), 1) + &numbered(first.clone(), 0);
    assert!(text(BANK, &log).contains("✓ the run conforms (2 events)"));
    // Numbered after the release: a correct run, with its lines in the true
    // order, fails because of its numbers.
    let log = numbered(first, 1) + &numbered(second, 0);
    assert!(text(BANK, &log).contains("✗ the run does not conform at run.log line 2"));
    // And a mistake passes: the reader took the note before it was sent.
    let run = |note: usize, write: usize| {
        numbered(ev("start", "Worker", "", ""), 0)
            + &numbered(ev("Note", "Reader", "", ""), note)
            + &numbered(ev("write", "Worker", "", ""), write)
    };
    let out = text("process.qed", &run(1, 2));
    assert!(out.contains("✗ the run does not conform at run.log line 2"));
    let out = text("process.qed", &run(2, 1));
    assert!(out.contains("✓ the run conforms (3 events)"));
}

#[test]
fn the_end_of_a_run_has_a_state() {
    let end = |state: &str| format!("{{\"qedo\":{{\"end\":true,\"state\":{{{state}}}}}}}\n");
    let first = ev("transfer", "Teller", "1", "\"alice\":20,\"bob\":10");
    let fits = format!("{first}{}", end("\"alice\":20,\"bob\":10"));
    assert!(text(BANK, &fits).ends_with("✓ the run conforms (2 events)\n"));
    // The second transfer was not logged.
    let log = format!("{first}{}", end("\"alice\":10,\"bob\":20"));
    let out = text(BANK, &log);
    assert!(
        out.contains("  ✗ the run does not conform at run.log line 2: the end\n")
            && out.ends_with(
                "    1. Teller[1].transfer: alice = 20, bob = 10
    then the log has the end, but no logged step explains the last state: the model has alice = 20, the log has 10; the model has bob = 10, the log has 20\n"
            ),
        "{out}"
    );
    let gap = Options {
        gap: 1,
        ..Options::default()
    };
    assert!(text_with(BANK, &log, &gap).contains("✓"));
    // Nothing comes after the end, not even another run.
    for next in [first.clone(), end(""), "{\"qedo\":{\"init\":true}}".into()] {
        let out = text(BANK, &format!("{fits}{next}"));
        assert!(
            out.contains("at run.log line 3: ")
                && out.ends_with("but the run was over: the event before is an `end`\n"),
            "{out}"
        );
    }
    // A run without steps, and a state with a mistake.
    assert!(text(BANK, &end("\"alice\":30")).contains("✓"));
    assert!(text(BANK, &end("\"carol\":1")).contains("the model has no variable `carol`"));
    // The note that was sent last may be lost before the end.
    let sent = ev("start", "Worker", "", "") + &ev("write", "Worker", "", "");
    for net in ["[]", "[{\"Note\":{\"n\":1}}]"] {
        let out = text(
            "process.qed",
            &format!("{sent}{}", end(&format!("\"net\":{net}"))),
        );
        assert!(out.contains("✓"), "{out}");
    }
}

#[test]
fn a_run_that_must_be_complete() {
    let complete = Options {
        complete: true,
        ..Options::default()
    };
    let log = |last: usize| {
        format!(
            "{{\"qedo\":{{\"init\":true,\"seq\":0}}}}\n{}{{\"qedo\":{{\"end\":true,\"seq\":{last}}}}}\n",
            ev("transfer", "Teller", "1", "").replace("}}\n", ",\"seq\":1}}\n")
        )
    };
    assert!(text_with(BANK, &log(2), &complete).contains("✓ the run conforms (3 events)"));
    assert!(text(BANK, &log(4)).contains("✓"));
    assert_eq!(
        text_with(BANK, &log(4), &complete),
        "Bank: 1 run checked, 1 failed\n  ✗ the run may lack events, though the 3 it has fit the model: no event has the `seq` 2 to 3\n"
    );
    // What does not fit is worse, and said first.
    let wrong = log(4).replace("\"seq\":1", "\"seq\":1,\"state\":{\"alice\":0}");
    assert!(text_with(BANK, &wrong, &complete).contains("does not conform"));
    let m = model(BANK);
    let report = verify::report(&m, &results(&m, &log(4), &complete));
    assert!(matches!(
        report.results[0].verdict,
        qedo_checker::explore::Verdict::Unknown(_)
    ));
}

#[test]
fn a_step_the_model_does_not_allow() {
    let three = ev("transfer", "Teller", "1", "").repeat(3);
    let log = format!("{three}{}", ev("transfer", "Teller", "2", ""));
    let out = text(BANK, &log);
    assert!(
        out.contains("  ✗ the run does not conform at run.log line 4: Teller[2] transfer\n"),
        "{out}"
    );
    assert!(
        out.ends_with(
            "    then the log has Teller[2] transfer, but the model allows no step here\n"
        ),
        "{out}"
    );
}

#[test]
fn lists_the_steps_that_were_possible() {
    let out = text("process.qed", &ev("write", "Worker", "", ""));
    assert!(
        out.ends_with(
            "but the model does not allow it here (possible steps: Worker ran step start)\n"
        ),
        "{out}"
    );
}

#[test]
fn names_that_are_not_in_the_model() {
    let cases = [
        (
            ev("transfer", "Teller", "3", ""),
            "the model has no actor copy `Teller[3]`",
        ),
        (
            ev("transfer", "Clerk", "", ""),
            "the model has no actor copy `Clerk`",
        ),
        (
            ev("transfer", "Teller", "\"x\"", ""),
            "the model has no actor copy `Teller[\"x\"]`",
        ),
        (
            ev("pay", "Teller", "1", ""),
            "Teller[1] has no step called `pay` (its steps: transfer)",
        ),
        (
            ev("pay", "", "", ""),
            "the model has no step called `pay` (its steps: none)",
        ),
        (
            ev("transfer", "Teller", "1", "\"carol\":1"),
            "the model has no variable `carol`",
        ),
        (
            ev("transfer", "Teller", "1", "\"alice\":\"x\""),
            "`alice`: \"x\" is not a value of type 0..30",
        ),
        (
            ev("transfer", "Teller", "1", "\"alice\":31"),
            "`alice`: 31 is not a value of type 0..30",
        ),
    ];
    for (log, reason) in cases {
        let out = text(BANK, &log);
        assert!(out.ends_with(&format!("{reason}\n")), "{log}: {out}");
        assert!(
            out.contains("    0. initial state: alice = 30, bob = 0\n"),
            "{out}"
        );
    }
}

#[test]
fn process_labels_locals_and_handlers() {
    let log = format!(
        "{}{}{}",
        ev("start", "Worker", "", "\"mine\":1,\"x\":0"),
        ev(
            "write",
            "Worker",
            "",
            "\"x\":1,\"net\":[{\"Note\":{\"n\":1}}]"
        ),
        ev("Note", "Reader", "", "\"got\":1,\"net\":[]"),
    );
    assert_eq!(
        text("process.qed", &log),
        "Process: 1 run checked, all conform to the model\n  ✓ the run conforms (3 events)\n"
    );
    // A handler can also be named in full.
    let log = format!(
        "{}{}{}",
        ev("start", "Worker", "", ""),
        ev("write", "Worker", "", ""),
        ev("on Note", "Reader", "", "")
    );
    assert!(text("process.qed", &log).contains("✓ the run conforms (3 events)"));
}

#[test]
fn message_loss_may_happen_between_events() {
    // The note is lost, so the reader never gets it; the next write fails.
    let log = format!(
        "{}{}{}",
        ev("start", "Worker", "", ""),
        ev("write", "Worker", "", ""),
        ev("Note", "Reader", "", "\"got\":0"),
    );
    let out = text("process.qed", &log);
    assert!(
        out.ends_with("but after this step the model has got = 1, the log has 0\n"),
        "{out}"
    );
    // A lost message: nothing to receive, and the log shows the channel empty.
    let log = format!(
        "{}{}{}",
        ev("start", "Worker", "", ""),
        ev("write", "Worker", "", "\"net\":[]"),
        ev("start", "Worker", "", "")
    );
    let out = text("process.qed", &log);
    assert!(out.contains("line 2: Worker write"), "{out}");
}

#[test]
fn a_silent_loss_then_a_logged_step() {
    // Model: after the write, a lost message lets nothing else happen; the
    // event after the loss is checked from the state without the message.
    let log = format!(
        "{}{}{}",
        ev("start", "Worker", "", ""),
        ev("write", "Worker", "", "\"net\":[{\"Note\":{\"n\":1}}]"),
        ev("Note", "Reader", "", "\"net\":[]"),
    );
    assert!(text("process.qed", &log).contains("✓ the run conforms (3 events)"));
}

#[test]
fn message_loss_needs_no_event() {
    // `Check` does not touch the channel, so only a silent loss empties it.
    let log = format!(
        "{}{}{}",
        ev("start", "Worker", "", ""),
        ev("write", "Worker", "", "\"net\":[{\"Note\":{\"n\":1}}]"),
        ev("Check", "", "", "\"net\":[],\"got\":0"),
    );
    assert!(
        text("process.qed", &log).contains("✓ the run conforms (3 events)"),
        "{}",
        text("process.qed", &log)
    );
}

#[test]
fn unlogged_steps_need_a_gap() {
    let log = ev("write", "Worker", "", "\"x\":1");
    assert!(text("process.qed", &log).contains("✗ the run does not conform"));
    let gap = Options {
        gap: 1,
        ..Options::default()
    };
    assert!(text_with("process.qed", &log, &gap).contains("✓ the run conforms (1 event)"));
    // Two missing steps need a gap of two.
    let log = ev("transfer", "Teller", "1", "\"alice\":0");
    assert!(text_with(BANK, &log, &gap).contains("✗ the run does not conform"));
    let gap2 = Options {
        gap: 2,
        ..Options::default()
    };
    assert!(text_with(BANK, &log, &gap2).contains("✓ the run conforms"));
}

#[test]
fn initial_states() {
    let init = "{\"qedo\":{\"init\":true,\"state\":{\"alice\":30}}}\n";
    let log = format!("{init}{}", ev("transfer", "Teller", "1", ""));
    assert!(text(BANK, &log).contains("✓ the run conforms (2 events)"));
    let wrong = "{\"qedo\":{\"init\":true,\"state\":{\"alice\":20,\"bob\":0}}}\n";
    assert!(
        text(BANK, wrong).ends_with(
            "then the log has the initial state, but no initial state of the model fits: the model has alice = 30, the log has 20\n"
        ),
        "{}",
        text(BANK, wrong)
    );
    let late = format!("{}{init}", ev("transfer", "Teller", "1", ""));
    assert!(text(BANK, &late).ends_with("but an initial state can only come first in a run\n"));
}

#[test]
fn several_initial_states() {
    let log = "{\"qedo\":{\"init\":true,\"state\":{\"a\":2}}}\n{\"qedo\":{\"step\":\"Up\",\"state\":{\"a\":3}}}\n";
    assert!(text("choice.qed", log).contains("✓ the run conforms (2 events)"));
    // Each value fits some outcome of `Pick`, but no outcome has both.
    let log = "{\"qedo\":{\"step\":\"Pick\",\"state\":{\"a\":2,\"b\":true}}}\n";
    assert!(
        text("choice.qed", log)
            .ends_with("but after this step no single model state has all the logged values\n"),
        "{}",
        text("choice.qed", log)
    );
}

#[test]
fn open_steps_keep_every_outcome() {
    // `Pick` sets b to either value; only the second event says which.
    let log =
        "{\"qedo\":{\"step\":\"Pick\"}}\n{\"qedo\":{\"step\":\"Up\",\"state\":{\"b\":true}}}\n";
    assert!(text("choice.qed", log).contains("✓ the run conforms"));
    let log = "{\"qedo\":{\"step\":\"Pick\",\"state\":{\"b\":true}}}\n{\"qedo\":{\"step\":\"Up\",\"state\":{\"b\":false}}}\n";
    assert!(text("choice.qed", log).contains("✗ the run does not conform at run.log line 2"));
}

#[test]
fn runtime_errors_and_invariants() {
    let out = text("choice.qed", "{\"qedo\":{\"step\":\"Crash\"}}\n");
    assert!(
        out.ends_with("but taking it fails in the model: boom\n"),
        "{out}"
    );
    let log = "{\"qedo\":{\"step\":\"Up\"}}\n".repeat(3);
    let out = text("choice.qed", &log);
    assert!(
        out.contains("  ✗ the run follows the model but breaks a property at run.log line 3: Up\n")
            && out.ends_with(
                "    the run follows the model, but at Up it breaks \"a stays below 4\"\n"
            ),
        "{out}"
    );
    // While some matching state still keeps the invariant, the run is fine.
    let log = "{\"qedo\":{\"step\":\"Up\"}}\n";
    assert!(text("choice.qed", log).contains("✓"));
}

#[test]
fn too_many_states_is_unknown() {
    let opts = Options {
        gap: 3,
        max_states: 2,
        ..Options::default()
    };
    let out = text_with(BANK, &ev("transfer", "Teller", "1", ""), &opts);
    assert!(
        out.contains("  ? the run could not be checked after 1 event: more than 2 model states fit the log here"),
        "{out}"
    );
    // Exactly at the limit is fine: 4 states after up to 3 unlogged steps.
    let at_limit = Options {
        gap: 3,
        max_states: 4,
        ..Options::default()
    };
    assert!(text_with(BANK, &ev("transfer", "Teller", "1", ""), &at_limit).contains("✓"));
    // The count can jump past the limit in one go.
    let jump = Options {
        gap: 1,
        max_states: 3,
        ..Options::default()
    };
    let out = text_with("choice.qed", "{\"qedo\":{\"step\":\"Up\"}}\n", &jump);
    assert!(
        out.contains("more than 3 model states fit the log here"),
        "{out}"
    );
}

#[test]
fn a_log_goes_on_where_a_check_stops() {
    let ups = |to: i64| -> String {
        let up = |x| ev("Up", "", "", &format!("\"x\":{x}"));
        (1..=to).map(up).collect()
    };
    let out = text("beyond.qed", &ups(6));
    assert!(out.contains("✓ the run conforms (6 events)"), "{out}");
    let out = text("beyond.qed", &(ups(5) + &ev("Up", "", "", "\"x\":7")));
    let want = "but after this step the model has x = 6, the log has 7\n";
    assert!(out.ends_with(want), "{out}");
}

#[test]
fn runs_are_reported_separately() {
    let log = format!(
        "{}{}{}",
        ev("transfer", "Teller", "1", "").replace("{\"step\"", "{\"run\":\"a\",\"step\""),
        ev("transfer", "Teller", "1", "\"alice\":0")
            .replace("{\"step\"", "{\"run\":\"b\",\"step\""),
        ev("transfer", "Teller", "2", "").replace("{\"step\"", "{\"run\":\"a\",\"step\""),
    );
    let out = text(BANK, &log);
    assert!(out.starts_with("Bank: 2 runs checked, 1 failed\n  ✓ run \"a\" conforms (2 events)\n  ✗ run \"b\" does not conform at run.log line 2"), "{out}");
}

#[test]
fn the_model_must_have_an_initial_state() {
    let m = model("crates/qedo-checker/tests/cases/bad_init.qed");
    let found = events::scan(0, "{\"qedo\":{\"step\":\"x\"}}").unwrap();
    let err = verify::verify(
        &m,
        events::runs(found.clone()).unwrap(),
        &Options::default(),
    )
    .unwrap_err();
    assert!(err.contains("is 5"), "{err}");
    assert!(testgen::generate(&m, Cover::Steps, 10)
        .unwrap_err()
        .contains("is 5"));
}

#[test]
fn reports_for_the_renderer() {
    let m = model(BANK);
    let good = results(&m, &ev("transfer", "Teller", "1", ""), &Options::default());
    let bad = results(
        &m,
        &ev("transfer", "Teller", "1", "\"bob\":0"),
        &Options::default(),
    );
    let unknown = results(
        &m,
        &ev("transfer", "Teller", "1", ""),
        &Options {
            gap: 3,
            max_states: 1,
            ..Options::default()
        },
    );
    let mut all = good;
    all.extend(bad);
    all.extend(unknown);
    all[1].run = Some("r".into());
    let r = verify::report(&m, &all);
    assert_eq!(r.results.len(), 3);
    assert_eq!(r.results[0].name, "the run conforms to the model");
    assert_eq!(r.results[1].name, "run \"r\" conforms to the model");
    assert!(matches!(
        r.results[0].verdict,
        qedo_checker::Verdict::Witnessed(_)
    ));
    assert!(matches!(
        r.results[1].verdict,
        qedo_checker::Verdict::Fails(_)
    ));
    assert!(matches!(
        r.results[2].verdict,
        qedo_checker::Verdict::Unknown(_)
    ));
    assert_eq!(r.steps, 3);
    assert!(!r.all_hold());
    let doc = qedo_checker::json::document("", &[r]);
    assert!(doc.contains("\"verdict\":\"fails\""), "{doc}");
}

/// The tests of a generated file, written as a log with one run per test.
fn as_log(doc: &Json) -> String {
    let mut out = String::new();
    let Some(Json::Arr(tests)) = doc.get("tests") else {
        panic!("no tests")
    };
    for t in tests {
        let name = t.get("name").and_then(Json::as_str).unwrap();
        let Some(Json::Arr(steps)) = t.get("steps") else {
            panic!("no steps")
        };
        for s in steps {
            let Json::Obj(mut fields) = s.clone() else {
                panic!("a step is an object")
            };
            fields.push(("run".into(), Json::Str(name.into())));
            out.push_str(&Json::Obj(vec![("qedo".into(), Json::Obj(fields))]).text());
            out.push('\n');
        }
    }
    out
}

/// Generated tests are runs of the model: checking them as logs conforms.
fn generated_tests_conform(path: &str, cover: Cover, max: usize) -> usize {
    let m = model(path);
    let g = testgen::generate(&m, cover, max).unwrap();
    let log = as_log(&g.doc);
    let rs = results(&m, &log, &Options::default());
    assert_eq!(rs.len(), g.names.len(), "{path}");
    for r in &rs {
        assert!(
            matches!(r.outcome, Conformance::Conforms | Conformance::Breaks(_)),
            "{path} {:?} {:?}\n{log}",
            r.run,
            r.outcome
        );
    }
    g.names.len()
}

#[test]
fn generated_tests_of_every_example_conform() {
    for cover in [Cover::Steps, Cover::States, Cover::Transitions] {
        for path in [
            BANK,
            "examples/transfer.qed",
            "examples/request_reply.qed",
            "examples/messaging/rendezvous.qed",
            "examples/crossing.qed",
            "kinds.qed",
            "process.qed",
            "choice.qed",
        ] {
            assert!(generated_tests_conform(path, cover, 200) > 0);
        }
    }
}

#[test]
fn generated_tests_of_the_classics_conform() {
    let dir = format!(
        "{}/../qedo-core/tests/scenarios",
        env!("CARGO_MANIFEST_DIR")
    );
    let mut names: Vec<String> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .filter(|n| n.ends_with(".qed"))
        .collect();
    names.sort();
    let mut checked = 0;
    for n in names {
        // Too big for a debug build.
        if ["paxos.qed", "n_queens.qed", "hanoi.qed", "bakery.qed"].contains(&n.as_str()) {
            continue;
        }
        let path = format!("crates/qedo-core/tests/scenarios/{n}");
        generated_tests_conform(&path, Cover::Steps, 20);
        checked += 1;
    }
    assert!(checked >= 20, "{checked}");
}

fn doc(path: &str, cover: Cover, max: usize) -> testgen::Generated {
    testgen::generate(&model(path), cover, max).unwrap()
}

#[test]
fn bank_tests_by_coverage() {
    let steps = doc(BANK, Cover::Steps, 100);
    assert_eq!(
        steps.doc.text(),
        concat!(
            r#"{"qedo_tests":1,"model":"Bank","cover":"steps","id":"2b411dbc9bd04079","types":{"alice":"int","bob":"int"},"tests":["#,
            r#"{"name":"test 1","steps":[{"init":true,"state":{"alice":30,"bob":0}},{"step":"transfer","actor":"Teller","id":1,"state":{"alice":20,"bob":10}}]},"#,
            r#"{"name":"test 2","steps":[{"init":true,"state":{"alice":30,"bob":0}},{"step":"transfer","actor":"Teller","id":2,"state":{"alice":20,"bob":10}}]}]}"#
        )
    );
    assert_eq!(steps.names, ["test 1", "test 2"]);
    assert!(!steps.truncated && !steps.incomplete);
    // The same tests have the same id, others have another.
    assert_eq!(steps.id, doc(BANK, Cover::Steps, 2).id);
    assert_ne!(steps.id, doc(BANK, Cover::Steps, 1).id);
    // 4 states on one line: one test reaches them all.
    assert_eq!(doc(BANK, Cover::States, 100).names.len(), 1);
    // A state counts once, also if one step to it is past a limit.
    let twice = "var x: 0..1 = 0\naction Near:\n    when x == 0\n    x = 1\naction Far:\n    when x == 0\n    x = 1\ncheck:\n    deadlock off\n    explore only where not (last step is Far)\n";
    let twice = qedo_checker::compile::compile(twice, &qedo_core::parse(twice).model)
        .unwrap()
        .remove(0);
    for (cover, tests) in [(Cover::States, 1), (Cover::Transitions, 2)] {
        let found = testgen::generate(&twice, cover, 100).unwrap();
        assert_eq!(found.names.len(), tests);
    }
    // 6 transitions: the walk from each uncovered one continues while it can.
    let t = doc(BANK, Cover::Transitions, 100);
    assert_eq!(t.names.len(), 4);
    assert!(!doc(BANK, Cover::Transitions, 4).truncated);
    let cut = doc(BANK, Cover::Transitions, 3);
    assert!(cut.truncated);
    assert_eq!(cut.names.len(), 3);
    let Some(Json::Arr(tests)) = cut.doc.get("tests") else {
        panic!()
    };
    assert_eq!(tests.len(), 3);
}

#[test]
fn every_transition_is_covered() {
    for path in [
        BANK,
        "examples/request_reply.qed",
        "process.qed",
        "choice.qed",
    ] {
        let m = model(path);
        let init = qedo_checker::explore::initial_states(&m).unwrap();
        let (ex, _) = qedo_checker::explore::explore(&m, init);
        let g = &ex.graph;
        let mut want = std::collections::HashSet::new();
        for s in 0..g.states.len() as u32 {
            for e in g.out(s) {
                if e.unit != qedo_checker::explore::STUTTER {
                    want.insert((g.state(s), g.state(e.to), e.unit));
                }
            }
        }
        // Replaying each test through the model finds the transitions it takes.
        let t = testgen::generate(&m, Cover::Transitions, 10_000).unwrap();
        let log = as_log(&t.doc);
        let rs = results(&m, &log, &Options::default());
        let mut got = std::collections::HashSet::new();
        for r in &rs {
            for w in r.trace.steps.windows(2) {
                got.insert((w[0].state.clone(), w[1].state.clone(), w[1].unit.unwrap()));
            }
        }
        assert_eq!(got, want, "{path}");
        let states = testgen::generate(&m, Cover::States, 10_000).unwrap();
        let rs = results(&m, &as_log(&states.doc), &Options::default());
        let seen: std::collections::HashSet<_> = rs
            .iter()
            .flat_map(|r| r.trace.steps.iter().map(|s| s.state.clone()))
            .collect();
        assert_eq!(seen.len(), g.states.len(), "{path}");
        // Fewer tests than transitions, and no test is a prefix of another.
        assert!(t.names.len() < want.len(), "{path}");
    }
}

#[test]
fn open_steps_and_keyed_copies() {
    let choice = doc("choice.qed", Cover::Steps, 100).doc.text();
    assert!(
        choice.contains(r#"{"step":"Pick","state":{"a":1,"b":false},"open":true}"#),
        "{choice}"
    );
    assert!(
        !choice.contains(r#""step":"Up","state":{"a":2,"b":false},"open""#),
        "{choice}"
    );
    // Open is decided in the state before the step: after Pick sets b, Pick
    // is disabled, but the step that got there had two outcomes.
    let all = doc("choice.qed", Cover::Transitions, 100).doc.text();
    assert!(
        all.contains(r#"{"step":"Pick","state":{"a":1,"b":true},"open":true}"#),
        "{all}"
    );
    let kinds = doc("kinds.qed", Cover::Steps, 100).doc.text();
    assert!(
        kinds.contains(r#""step":"speak","actor":"Person","id":"ana""#),
        "{kinds}"
    );
    assert!(kinds.contains(r#""who":{"optional":"actor"}"#), "{kinds}");
    let process = doc("process.qed", Cover::Steps, 100).doc.text();
    assert!(
        process.contains(r#"{"step":"start","actor":"Worker","state":"#),
        "{process}"
    );
    assert!(
        process.contains(r#"{"step":"lose a message from net","state":"#),
        "{process}"
    );
    // Process positions and locals are left out.
    assert!(!process.contains("Worker step"), "{process}");
    let transfer = doc("examples/transfer.qed", Cover::Steps, 100).doc.text();
    assert!(!transfer.contains("Transfer[1] step"), "{transfer}");
    assert!(transfer.contains("Transfer[1].a"), "{transfer}");
}

#[test]
fn a_model_where_nothing_happens() {
    let g = doc("still.qed", Cover::Transitions, 10);
    assert_eq!(
        g.doc.text(),
        r#"{"qedo_tests":1,"model":"Still","cover":"transitions","id":"78f0faab4efc77ba","types":{"x":"int","c":"value"},"tests":[{"name":"test 1","steps":[{"init":true,"state":{"x":0,"c":[0,1]}}]}]}"#
    );
    assert!(g.incomplete);
}

#[test]
fn cover_names() {
    assert_eq!(Cover::parse("steps"), Some(Cover::Steps));
    assert_eq!(Cover::parse("states"), Some(Cover::States));
    assert_eq!(Cover::parse("transitions"), Some(Cover::Transitions));
    assert_eq!(Cover::parse("edges"), None);
}

/// Checks an initial-state event with one variable of `kinds.qed`.
fn kind(var: &str, json: &str) -> String {
    kind_in("kinds.qed", var, json)
}

fn kind_in(path: &str, var: &str, json: &str) -> String {
    let log = format!("{{\"qedo\":{{\"init\":true,\"state\":{{\"{var}\":{json}}}}}}}\n");
    let out = text(path, &log);
    match out.lines().nth(1) {
        Some(l) if l.contains('✓') => "ok".to_string(),
        _ => out.lines().last().unwrap().to_string(),
    }
}

#[test]
fn values_as_code_logs_them() {
    for (var, json) in [
        ("b", "false"),
        ("n", "0"),
        ("c", "\"red\""),
        ("p", "{\"y\":0,\"x\":0}"),
        ("s", "\"Empty\""),
        ("s", "{\"Empty\":{}}"),
        ("s", "{\"Empty\":null}"),
        ("s", "{\"Empty\":[]}"),
        ("t", "[0,false]"),
        ("l", "[]"),
        ("e", "[]"),
        ("m", "{\"ben\":0,\"ana\":0}"),
        ("m", "[[\"ana\",0],[\"ben\",0]]"),
        ("k", "{\"0\":false,\"1\":false}"),
        ("o", "null"),
        ("who", "null"),
        ("one", "\"ana\""),
        ("Person[ana].said", "0"),
    ] {
        assert_eq!(kind(var, json), "ok", "{var} = {json}");
    }
    // After `change`, in any order for the set.
    let log = "{\"qedo\":{\"step\":\"change\",\"state\":{\"e\":[2,0,2],\"s\":{\"Dot\":{\"at\":{\"x\":0,\"y\":1}}},\"o\":1,\"l\":[2,1],\"t\":[1,true],\"k\":[[1,true],[0,false]]}}}\n{\"qedo\":{\"step\":\"speak\",\"actor\":\"Person\",\"id\":\"ben\",\"state\":{\"who\":\"Person[ben]\",\"said\":1}}}\n";
    assert!(
        text("kinds.qed", log).contains("✓ the run conforms (2 events)"),
        "{}",
        text("kinds.qed", log)
    );
}

#[test]
fn values_that_do_not_fit() {
    let cases = [
        ("b", "1", "`b`: 1 is not a value of type bool"),
        ("n", "1.5", "`n`: 1.5 is not a value of type int"),
        ("c", "\"blue\"", "`c`: \"blue\" is not a value of type {red, green}"),
        ("p", "{\"x\":0}", "`p`: {\"x\":0} is not a value of type { x: 0..1, y: 0..1 }"),
        ("p", "{\"x\":0,\"y\":5}", "`p`: {\"x\":0,\"y\":5} is not a value of type { x: 0..1, y: 0..1 }"),
        ("s", "\"Dot\"", "`s`: \"Dot\" is not a value of type Dot(at: { x: 0..1, y: 0..1 }) | Empty"),
        ("s", "\"Nope\"", "`s`: \"Nope\" is not a value of type Dot(at: { x: 0..1, y: 0..1 }) | Empty"),
        ("s", "{\"Empty\":{},\"Dot\":{\"at\":{\"x\":0,\"y\":0}}}", "`s`: {\"Empty\":{},\"Dot\":{\"at\":{\"x\":0,\"y\":0}}} is not a value of type Dot(at: { x: 0..1, y: 0..1 }) | Empty"),
        ("s", "{\"Line\":{}}", "`s`: {\"Line\":{}} is not a value of type Dot(at: { x: 0..1, y: 0..1 }) | Empty"),
        ("s", "{\"Dot\":{}}", "`s`: {\"Dot\":{}} is not a value of type Dot(at: { x: 0..1, y: 0..1 }) | Empty"),
        ("s", "{\"Dot\":{},\"Empty\":{}}", "`s`: {\"Dot\":{},\"Empty\":{}} is not a value of type Dot(at: { x: 0..1, y: 0..1 }) | Empty"),
        ("p", "{\"x\":0,\"y\":0,\"z\":0}", "`p`: {\"x\":0,\"y\":0,\"z\":0} is not a value of type { x: 0..1, y: 0..1 }"),
        ("s", "{\"Empty\":{\"at\":1}}", "`s`: {\"Empty\":{\"at\":1}} is not a value of type Dot(at: { x: 0..1, y: 0..1 }) | Empty"),
        ("s", "{\"Empty\":[0]}", "`s`: {\"Empty\":[0]} is not a value of type Dot(at: { x: 0..1, y: 0..1 }) | Empty"),
        ("s", "{\"Dot\":null}", "`s`: {\"Dot\":null} is not a value of type Dot(at: { x: 0..1, y: 0..1 }) | Empty"),
        ("s", "{\"Empty\":0}", "`s`: {\"Empty\":0} is not a value of type Dot(at: { x: 0..1, y: 0..1 }) | Empty"),
        ("t", "[0,false,0]", "`t`: [0,false,0] is not a value of type (0..1, bool)"),
        ("t", "[0]", "`t`: [0] is not a value of type (0..1, bool)"),
        ("l", "[1,2,0]", "`l`: [1,2,0] is not a value of type list of 0..2 max 2"),
        ("l", "{}", "`l`: {} is not a value of type list of 0..2 max 2"),
        ("e", "[3]", "`e`: [3] is not a value of type set of 0..2"),
        ("m", "{\"ana\":0}", "`m`: {\"ana\":0} is not a value of type map {ana, ben} to 0..1"),
        ("m", "{\"cat\":0,\"ana\":0}", "`m`: \"cat\" is not a value of type {ana, ben}"),
        ("m", "[[\"ana\"]]", "`m`: [[\"ana\"]] is not a value of type map {ana, ben} to 0..1"),
        ("m", "[1]", "`m`: [1] is not a value of type map {ana, ben} to 0..1"),
        ("k", "{\"x\":true,\"1\":true}", "`k`: \"x\" is not a value of type 0..1"),
        ("k", "{\"[1\":true}", "`k`: \"[1\" is not a value of type 0..1"),
        ("o", "2", "`o`: 2 is not a value of type 0..1 or none"),
        ("who", "\"Person[cat]\"", "`who`: \"Person[cat]\" is not a value of type Person or none"),
        ("one", "\"cat\"", "`one`: \"cat\" is not a value of type {ana, ben}"),
    ];
    let wrong: Vec<String> = cases
        .iter()
        .map(|(var, json, msg)| (kind(var, json), msg))
        .filter(|(got, msg)| !got.ends_with(*msg))
        .map(|(got, _)| got)
        .collect();
    assert!(wrong.is_empty(), "{wrong:#?}");
}

#[test]
fn values_of_several_types() {
    let fits = |var: &str, json: &str| kind_in("mixed.qed", var, json);
    for (var, json) in [
        ("a", "null"),
        ("b", "[]"),
        ("c", "\"Empty\""),
        ("d", "{\"0\":0,\"1\":1}"),
        ("e", "\"red\""),
    ] {
        assert_eq!(fits(var, json), "ok", "{var} = {json}");
    }
    for (var, json, ty) in [
        ("a", "2", "0..1 or {red, green} or none"),
        ("a", "\"blue\"", "0..1 or {red, green} or none"),
        ("b", "[0,2]", "(0..1, bool) or (list of 0..1 max 2)"),
        (
            "c",
            "{\"x\":1,\"y\":1}",
            "{ x: 0..1 } or (Dot(x: 0..1) | Empty)",
        ),
        ("d", "{\"0\":2,\"1\":1}", "{red, green} or 0..1"),
        ("e", "\"Person[3]\"", "Person or {red, green}"),
    ] {
        let got = fits(var, json);
        let json = if var == "d" { "2" } else { json };
        let want = format!("`{var}`: {json} is not a value of type {ty}");
        assert!(got.ends_with(&want), "{want}\n{got}");
    }
    let log = "{\"qedo\":{\"step\":\"change\",\"state\":{\"a\":\"green\",\"b\":[1,true],\
               \"c\":{\"Dot\":{\"x\":1}},\"d\":{\"0\":0,\"1\":\"red\"},\"e\":\"Person[2]\"}}}\n\
               {\"qedo\":{\"step\":\"point\",\"actor\":\"Person\",\"id\":1,\"state\":{\"c\":{\"x\":1}}}}\n";
    let out = text("mixed.qed", log);
    assert!(out.contains("✓ the run conforms (2 events)"), "{out}");
    let out = text(
        "mixed.qed",
        &log.replace("{\"x\":1}}}}\n", "{\"x\":0}}}}\n"),
    );
    assert!(out.contains("✗ the run does not conform"), "{out}");
    let m = model("mixed.qed");
    for slot in &m.slots {
        let want = match slot.name.as_str() {
            "a" => r#"{"optional":"value"}"#,
            "d" => r#"{"map":["int","value"]}"#,
            _ => r#""value""#,
        };
        assert_eq!(values::describe(&m, &slot.ty).text(), want);
    }
    let tests = testgen::generate(&m, Cover::Transitions, 100).unwrap();
    assert!(!tests.incomplete && !tests.truncated);
}

#[test]
fn a_log_that_can_mean_two_values() {
    let m = model("mixed_sets.qed");
    let read = |var: &str, json: &str| {
        let ok = "{\"qedo\":{\"init\":true,\"state\":{\"a\":false}}}";
        let log =
            format!("{ok}\n{{\"qedo\":{{\"step\":\"change\",\"state\":{{\"{var}\":{json}}}}}}}\n");
        let runs = events::runs(events::scan(3, &log).unwrap()).unwrap();
        verify::verify(&m, runs, &Options::default()).unwrap()
    };
    // In a set, the order makes no difference. In a tuple, there are two.
    let unclear = "(set of 0..1) or (0..1, 0..1)";
    let both = "{(0, 1), [0, 1], [1]}";
    for (var, json, part, ty) in [
        (
            "a",
            "[0,1]",
            "[0,1]",
            "(set of 0..1) or (0..1, 0..1) or bool",
        ),
        ("b", "[[0],[1,1]]", "[1,1]", unclear),
        ("c", "[[0,0]]", "[0,0]", unclear),
        ("d", "[[0,1],0]", "[0,1]", unclear),
        ("e", "[0,1]", "[0,1]", both),
        ("f", "{\"red\":[0,1],\"blue\":[1]}", "[0,1]", both),
        ("g", "[[0,1],0]", "[0,1]", unclear),
        // Two keys look the same, but both have a value here.
        ("h", "[[[0,1],true],[[0,1],true],[[1],true]]", "[0,1]", both),
    ] {
        let message = format!(
            "`{var}`: {part} can be more than one value of type {ty}, and a log does not say which"
        );
        let got = read(var, json);
        match &got[0].outcome {
            Conformance::Unclear(d) => {
                assert_eq!((d.file, d.line, &d.reason), (3, 2, &message));
            }
            other => panic!("{var} = {json}: {other:?}"),
        }
        let files = vec!["run.log".to_string(); 4];
        assert_eq!(
            verify::render(&m, &files, &got).lines().nth(1).unwrap(),
            format!("  ? the run could not be checked beyond run.log line 2: {message}")
        );
        let report = verify::report(&m, &got);
        assert!(matches!(&report.results[0].verdict, Verdict::Unknown(why) if *why == message));
    }
    // More than one part is unclear, or a clear key is there twice.
    let src = "type A = (set of 0..1) or (0..1, 0..1)\n\
               type U = (list of 0..0 max 1) or (0..0, 0..0) or (set of 0..0)\n\
               const Both = {(0, 1), [0, 1], [1]}\n\
               var v: (U, (map U to bool) or 0..1) = ([], 0)\n\
               var w: (map Both to bool, Both) = (map k in Both: true, [1])\n\
               var p: (A, map 0..1 to 0..1) = ((0, 1), {0: 0, 1: 1})\n\
               var q: map ((set of 0..0) or (0..0, 0..0)) to 0..1 = {{}: 0, {0}: 0, (0, 0): 0}\n\
               var r: (set of (list of 0..1 max 2, bool)) or (map Both to bool) = {}\n";
    let parts = qedo_checker::compile::compile(src, &qedo_core::parse(src).model).unwrap();
    let decoded = |var: &str, json: &str| {
        let slot = parts[0].slots.iter().find(|s| s.name == var).unwrap();
        values::decode(&parts[0], &slot.ty, &jsonv::parse(json).unwrap())
    };
    let u = "[[[],true],[[0],true],[[0,0],true],[[],true],[[0],true]]";
    for (var, json) in [
        ("v", format!("[[0],{u}]")),
        ("v", format!("[[0,0],{u}]")),
        ("w", "[[[[0,1],true],[[0,1],true],[[1],true]],[0,1]]".into()),
        ("w", "[[[[0,1],true],[[0,1],true],[[1],true]],[1]]".into()),
        ("p", "[[0,1],[[0,0],[1,0]]]".into()),
        ("q", "[[[],0],[[0],0],[[0,0],1]]".into()),
        ("r", "[[[0,1],true],[[0,1],true],[[1],true]]".into()),
    ] {
        let got = decoded(var, &json);
        assert!(
            matches!(got, Err(values::Unread::Several(_))),
            "{var} = {json}: {got:?}"
        );
    }
    for (var, json) in [
        ("p", "[[0,1],[[0,0],[0,0]]]"),
        // An unclear key, but the map has all of them, and 7 is wrong for sure.
        ("q", "[[[],0],[[0],0],[[0,0],7]]"),
        ("v", "[[0,0],[[[],true]]]"),
        ("w", "[[[[0,1],true],[[1],true]],[0,1]]"),
    ] {
        let got = decoded(var, json);
        assert!(
            matches!(got, Err(values::Unread::Other(_))),
            "{var} = {json}: {got:?}"
        );
    }
    // What is wrong for sure counts first, in any order.
    let set = "\"step\":\"change\",";
    for (event, why) in [
        (
            format!("{set}\"state\":{{\"a\":[0,1],\"b\":7}}"),
            "`b`: 7 is not a value",
        ),
        (
            format!("{set}\"state\":{{\"b\":7,\"a\":[0,1]}}"),
            "`b`: 7 is not a value",
        ),
        (
            format!("{set}\"state\":{{\"a\":[0,1],\"b\":[[]]}}"),
            "the model has b = {}",
        ),
        (
            "\"init\":true,\"state\":{\"a\":[0,1],\"b\":[[]]}".into(),
            "the model has b = {}",
        ),
        (
            "\"step\":\"no\",\"state\":{\"a\":[0,1]}".into(),
            "has no step called `no`",
        ),
    ] {
        let out = text("mixed_sets.qed", &format!("{{\"qedo\":{{{event}}}}}\n"));
        assert!(
            out.contains("does not conform") && out.contains(why),
            "{event}: {out}"
        );
    }
    for event in ["\"init\":true", "\"end\":true"] {
        let log = format!("{{\"qedo\":{{{event},\"state\":{{\"a\":[0,1],\"b\":[]}}}}}}\n");
        assert!(
            text("mixed_sets.qed", &log).contains("could not be checked beyond"),
            "{event}"
        );
    }
    // A rule that every state breaks is broken however the value is read.
    let src = "type T = (set of 0..1) or (0..1, 0..1)\nvar a: T or bool = false\n\
               var b: 0..3 = 0\naction change:\n    a = (0, 1)\n    b = 3\n\
               action quiet:\n    a = (0, 1)\nexpect \"small\": always b < 3\n";
    let small = qedo_checker::compile::compile(src, &qedo_core::parse(src).model).unwrap();
    let go = |step: &str, more: &str| {
        let log = format!("{{\"qedo\":{{\"step\":\"{step}\",\"state\":{{\"a\":[0,1]{more}}}}}}}\n");
        results(&small[0], &log, &Options::default()).remove(0)
    };
    for more in ["", ",\"b\":3"] {
        assert!(matches!(go("change", more).outcome, Conformance::Breaks(_)));
    }
    // `a` was logged, so no note about a step without values.
    let quiet = go("quiet", "");
    assert!(matches!(quiet.outcome, Conformance::Unclear(_)) && quiet.blind.is_empty());
    // These have one meaning, whether it fits the model or not.
    let log = "{\"qedo\":{\"step\":\"change\",\"state\":{\"d\":[[0,1],\"red\"],\"e\":[1]}}}\n";
    let out = text("mixed_sets.qed", log);
    assert!(out.contains("✓ the run conforms (1 event)"), "{out}");
    for (var, json, why) in [
        ("a", "[0]", "the model has a = false"),
        ("a", "[]", "the model has a = false"),
        ("a", "true", "the model has a = false"),
        ("d", "[[1,0],\"red\"]", "the model has d = ((0, 1), red)"),
        ("d", "[[0,1],\"green\"]", "is not a value of type"),
        ("d", "[[0,1],5]", "is not a value of type"),
        ("g", "[[0,1],5]", "[[0,1],5] is not a value of type"),
        ("e", "[0]", "is not a value of type"),
        // This lacks a key, whichever one `[0,1]` is.
        ("h", "[[[0,1],true],[[1],true]]", "is not a value of type"),
        ("h", "[[[0,1],true],[[0,1],true]]", "is not a value of type"),
    ] {
        let out = verify::render(&m, &vec![String::new(); 4], &read(var, json));
        assert!(out.contains(why), "{var} = {json}: {out}");
    }
    let why = testgen::generate(&m, Cover::Steps, 100).err().unwrap();
    let want = "a: its type (set of 0..1) or (0..1, 0..1) or bool mixes a set with other values. \
                A test cannot tell from a logged array whether its order counts, so give the set \
                and the other values variables of their own";
    assert_eq!(why, want);
    // Also a constant set with a set in it, wherever it is.
    for (value, sets) in [
        ("{1}", true),
        ("({1}, 2)", true),
        ("[{1}]", true),
        ("Hi(s: {1})", true),
        ("R {s: {1}}", true),
        ("{1: {1}}", true),
        ("(1, red)", false),
        ("[1]", false),
        ("Lo(n: 1)", false),
        ("{1: P[1]}", false),
    ] {
        let src = format!(
            "type U = Hi(s: set of 0..1) | Lo(n: 0..1) | red\ntype R = {{s: set of 0..1}}\n\
             actor P count 2\nconst S = {{{value}, 1}}\nvar x: S or bool = true\n"
        );
        let m = qedo_checker::compile::compile(&src, &qedo_core::parse(&src).model).unwrap();
        assert_eq!(values::mixes_sets(&m[0].slots[0].ty), sets, "{value}");
    }
    // An empty map is an object, or an empty list of pairs, also in a constant.
    let src = "const K = {k for k in 1..1 if k > 1}\nconst C = {(map k in K: 0, 1), (map k in K: 0, 2)}\n\
               var c: C = ({}, 1)\nvar m: map K to bool = {}\nvar e: (map K to bool) or 0..1 = 0\n";
    let empty = qedo_checker::compile::compile(src, &qedo_core::parse(src).model).unwrap();
    for (var, json, fits) in [
        ("c", "[{},2]", true),
        ("c", "[[],2]", true),
        ("c", "[[],3]", false),
        ("c", "[{\"1\":0},2]", false),
        ("m", "{}", true),
        ("m", "[]", true),
        ("e", "{}", true),
    ] {
        let slot = empty[0].slots.iter().find(|s| s.name == var).unwrap();
        let got = values::decode(&empty[0], &slot.ty, &jsonv::parse(json).unwrap());
        assert_eq!(got.is_ok(), fits, "{var} = {json}: {got:?}");
        if let (true, Ok(v)) = (var != "c", got) {
            assert_eq!(
                values::encode_as(&empty[0], &slot.ty, &v).text(),
                "{}",
                "{var}"
            );
        }
    }
    // Also inside of other values, where only the type tells it from a set.
    let src = "const K = {k for k in 1..1 if k > 1}\ntype M = map K to bool\n\
               type U = Hi(m: M, s: set of 0..1) | red\ntype R = {m: M, s: set of 0..1}\n\
               var u: U = Hi(m: {}, s: {})\nvar r: R = R {m: {}, s: {}}\nvar t: (M, set of 0..1) = ({}, {})\n\
               var l: list of M max 1 = [{}]\nvar s: set of M = {{}}\nvar v: map 0..0 to M = {0: {}}\n\
               var k: map M to 0..1 = {{}: 1}\nvar o: M or none = {}\n";
    let inside = qedo_checker::compile::compile(src, &qedo_core::parse(src).model).unwrap();
    let first = &qedo_checker::explore::initial_states(&inside[0]).unwrap()[0];
    for (var, json) in [
        ("u", r#"{"Hi":{"m":{},"s":[]}}"#),
        ("r", r#"{"m":{},"s":[]}"#),
        ("t", "[{},[]]"),
        ("l", "[{}]"),
        ("s", "[{}]"),
        ("v", r#"{"0":{}}"#),
        ("k", r#"{"{}":1}"#),
        ("o", "{}"),
    ] {
        let slot = inside[0].slots.iter().position(|s| s.name == var).unwrap();
        let got = values::encode_as(&inside[0], &inside[0].slots[slot].ty, &first[slot]);
        assert_eq!(got.text(), json, "{var}");
        // None of these types has two values that are written the same way.
        assert!(!values::may_look_alike(&inside[0].slots[slot].ty), "{var}");
    }
    // Two values of a variable with one text: a test cannot say which it needs.
    let tests = |src: &str| {
        let m = qedo_checker::compile::compile(src, &qedo_core::parse(src).model).unwrap();
        qedo_checker::conform::testgen::generate(&m[0], Cover::Transitions, 100).map(|_| ())
    };
    let either = "type T = (list of 1..2 max 2) or (1..2, 1..2) or none\n";
    let set = "const T = {none, [1, 2], (1, 2)}\n";
    let body = "var x: T = none\naction A:\n    x = (1, 2)\n";
    for ty in [either, set] {
        assert_eq!(tests(&format!("{ty}{body}")), Ok(()));
        let why = tests(&format!("{ty}{body}action B:\n    x = [1, 2]\n")).unwrap_err();
        assert_eq!(
            why,
            "x: a test writes (1, 2) and [1, 2] the same way, as [1,2]. Give them \
             variables of their own"
        );
    }
    // An empty map and an empty list are not.
    let src = "const K = {k for k in 1..1 if k > 1}\nvar x: (map K to bool) or (list of 0..1 max 1) = {}\n\
               action A:\n    x = []\n";
    assert_eq!(tests(src), Ok(()));
    // Two keys of a map, wherever it is, and fields in another order.
    let map = |key: &str| format!("map k in {key}: 0");
    for (ty, value) in [
        ("map K to 0..1", map("K")),
        ("(0..1, map K to 0..1)", format!("(1, {})", map("K"))),
        ("list of map K to 0..1 max 1", format!("[{}]", map("K"))),
        ("set of map K to 0..1", format!("{{{}}}", map("K"))),
        (
            "map 0..1 to map K to 0..1",
            format!("map i in 0..1: ({})", map("K")),
        ),
        (
            "map (map K to 0..0) to 0..1",
            format!("{{{}: 1}}", map("K")),
        ),
        ("R", format!("R {{m: {}}}", map("K"))),
        ("U", format!("Has(m: {})", map("K"))),
    ] {
        let src = |key: &str| {
            format!(
                "type K = {key}\ntype R = {{m: map K to 0..1}}\ntype U = Has(m: map K to 0..1) | Not\n\
                 var x: {ty} = {value}\nvar y: 0..1 = 0\naction A:\n    y = 1\n"
            )
        };
        let why = tests(&src("(1..1, 2..2) or (list of 1..2 max 2)")).unwrap_err();
        assert!(
            why.starts_with("x: a test writes (1, 2) and [1, 2] the same"),
            "{ty}: {why}"
        );
        assert_eq!(tests(&src("(1..1, 2..2) or bool")), Ok(()), "{ty}");
    }
    let src = "type In = {a: 0..1, b: 0..1}\ntype S = Snd(b: 0..1, a: 0..1)\ntype R = {Snd: In}\n\
               var x: S or R = Snd(b: 0, a: 1)\naction A:\n    x = R {Snd: In {a: 1, b: 0}}\n";
    assert!(tests(src).unwrap_err().contains("the same way"));
    let src = "type T = (list of 1..2 max 2) or (1..2, 1..2)\nvar x: 0..2 = 0\n\
               action G(p: T):\n    x = 1 if p == (1, 2) else 2\n";
    let m = qedo_checker::compile::compile(src, &qedo_core::parse(src).model).unwrap();
    let why = testgen::generate(&m[0], Cover::Steps, 100).err().unwrap();
    let want = "G: a test writes (1, 1) and [1, 1] in `p` the same way, as [1,1]. \
                Give them actions of their own";
    assert_eq!(why, want);
}

#[test]
fn encodes_and_describes_every_type() {
    let m = model("kinds.qed");
    for slot in &m.slots {
        let d = values::describe(&m, &slot.ty).text();
        assert!(!d.is_empty());
    }
    let ty = |name: &str| m.slots.iter().find(|s| s.name == name).unwrap().ty.clone();
    assert_eq!(
        values::describe(&m, &ty("s")).text(),
        r#"{"variant":{"Dot":{"at":{"record":{"x":"int","y":"int"}}},"Empty":{}}}"#
    );
    assert_eq!(
        values::describe(&m, &ty("k")).text(),
        r#"{"map":["int","bool"]}"#
    );
    assert_eq!(values::describe(&m, &ty("one")).text(), r#""enum""#);
    let v = values::decode(
        &m,
        &ty("k"),
        &jsonv::parse(r#"{"1":true,"0":false}"#).unwrap(),
    )
    .unwrap();
    assert_eq!(values::encode(&m, &v).text(), r#"{"0":false,"1":true}"#);
    let t = values::decode(&m, &ty("t"), &jsonv::parse("[1,true]").unwrap()).unwrap();
    assert_eq!(values::encode(&m, &t).text(), "[1,true]");
}

#[test]
fn event_phrases() {
    let e = |j: &str| events::event(&jsonv::parse(j).unwrap(), 0, 1).unwrap();
    assert_eq!(
        verify::describe_event(&e(r#"{"init":true}"#)),
        "the initial state"
    );
    assert_eq!(verify::describe_event(&e(r#"{"end":true}"#)), "the end");
    assert_eq!(verify::describe_event(&e(r#"{"step":"go"}"#)), "go");
    assert_eq!(
        verify::describe_event(&e(r#"{"step":"go","actor":"A"}"#)),
        "A go"
    );
    assert_eq!(
        verify::describe_event(&e(r#"{"step":"go","actor":"A","id":2}"#)),
        "A[2] go"
    );
    assert_eq!(
        verify::describe_event(&e(r#"{"step":"go","actor":"A","id":"x"}"#)),
        "A[x] go"
    );
}

#[test]
fn files_are_named_in_results() {
    let m = model(BANK);
    let mut found = events::scan(0, &ev("transfer", "Teller", "1", "")).unwrap();
    found.extend(events::scan(1, &ev("transfer", "Teller", "1", "\"bob\":0")).unwrap());
    let rs = verify::verify(&m, events::runs(found).unwrap(), &Options::default()).unwrap();
    let out = verify::render(&m, &["a.log".into(), "b.log".into()], &rs);
    assert!(out.contains("at b.log line 1: Teller[1] transfer"), "{out}");
    let out = verify::render(&m, &[], &rs);
    assert!(out.contains("at ? line 1"), "{out}");
}

#[test]
fn one_rendezvous_is_one_event_with_two_participants() {
    let src = "channel c: bool max 0 (sync)
actor A:
    process:
        send true on c
actor B count 2:
    process:
        receive b from c
";
    let m = qedo_checker::compile::compile(src, &qedo_core::parse(src).model)
        .unwrap()
        .remove(0);
    let fits =
        |log: &str| results(&m, log, &Options::default())[0].outcome == Conformance::Conforms;
    let pair = r#"{"qedo":{"actor":"A","step":"start","receiver":{"message":true,"id":2,"actor":"B","step":"start"}}}"#;
    assert!(fits(pair));
    assert!(fits(r#"{"qedo":{"actor":"A","step":"start"}}"#));
    assert!(fits(r#"{"qedo":{"actor":"B","id":1,"step":"start"}}"#));
    assert!(!fits(&pair.replace("true", "false")));
    assert!(!fits(&pair.replace('2', "3")));
    assert!(!fits(&pair.replace("B", "A")));
    assert!(!fits(&format!("{pair}\n{pair}")));
    for cover in [Cover::Steps, Cover::Transitions] {
        let generated = testgen::generate(&m, cover, 10).unwrap();
        let Json::Arr(tests) = generated.doc.get("tests").unwrap() else {
            panic!()
        };
        assert_eq!(tests.len(), 2, "{tests:?}");
        for test in tests {
            let Json::Arr(steps) = test.get("steps").unwrap() else {
                panic!()
            };
            assert_eq!(steps.len(), 2);
            assert!(steps[1].get("receiver").is_some());
            assert!(fits(&format!("{{\"qedo\":{}}}", steps[1].text())));
        }
    }
}

#[test]
fn rendezvous_labels_belong_to_their_own_participant() {
    let src = "channel c: bool max 0 (sync)
actor A:
    process:
        send true on c
        then ready
        when true
actor B:
    process:
        when true
        then ready
        receive b from c
";
    let m = qedo_checker::compile::compile(src, &qedo_core::parse(src).model)
        .unwrap()
        .remove(0);
    let first = r#"{"qedo":{"actor":"B","step":"start"}}"#;
    let fits = |step: &str| {
        results(
            &m,
            &format!("{first}\n{{\"qedo\":{step}}}"),
            &Options::default(),
        )[0]
        .outcome
            == Conformance::Conforms
    };
    assert!(fits(r#"{"actor":"B","step":"ready"}"#));
    assert!(!fits(r#"{"actor":"B","step":"start"}"#));
    assert!(!fits(r#"{"actor":"A","step":"ready"}"#));
    let pair =
        r#"{"actor":"A","step":"start","receiver":{"actor":"B","step":"ready","message":true}}"#;
    assert!(fits(pair));
    assert!(!fits(&pair.replace("ready", "start")));
    assert!(!fits(&pair.replace("start", "ready")));
    assert!(!fits(&pair.replace("\"A\"", "\"B\"")));
    for bad in [
        r#"{"qedo":{"init":true,"receiver":{}}}"#,
        r#"{"qedo":{"step":"go","receiver":"B"}}"#,
    ] {
        assert!(events::scan(0, bad).is_err());
    }
}
