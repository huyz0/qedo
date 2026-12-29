//! Steps of TLA+ as actions of Qedo.
//!
//! Each block of `tests/actions.txt` says first what TLC finds, which `tests/sany/states.py` checks.
//! Qedo has to find as many states in the model that is written for it. `UPDATE_GOLDEN=1` writes
//! `tests/actions.out`.

#[path = "support/golden.rs"]
mod golden;
#[path = "support/models.rs"]
mod models;

use golden::{folder, golden};
use models::split;
use qedo_checker::Verdict;
use qedo_tla::enabled;
use qedo_tla::steps::{plain, starts};
use qedo_tla::time;
use qedo_tla::to_qedo::write;
use std::fs;

/// The model that is written for a block, or the message.
fn model(block: &str) -> Result<String, String> {
    let mut spec = split(block).unwrap_or_else(|message| panic!("{block}\n{message}"));
    let time = time::read(&mut spec).map_err(|problem| problem.render())?;
    let starts = starts(&mut spec, &time.init).map_err(|problem| problem.render())?;
    let action = &time.next.as_ref().expect("it has steps").action;
    let steps = plain(&mut spec, action).map_err(|problem| problem.render())?;
    let enabled = enabled::find(&mut spec, &starts, &steps, &time);
    write(&spec, "M", &starts, &steps, &time, &enabled).map_err(|problem| problem.render())
}

/// What Qedo finds, as a block says it.
fn found(text: &str) -> String {
    // TLC does not know that names are alike.
    let text = format!("{text}    symmetry off\n");
    let reports = qedo_checker::check(&text);
    let reports = reports.unwrap_or_else(|problems| panic!("{text}\n{}", problems[0].message));
    let report = &reports[0];
    if report.error.is_some() {
        // A start has no value, which is no mistake of a step.
        return "stops".to_string();
    }
    let failed = |name: &str| {
        let mut results = report.results.iter();
        let rule = results.find(|result| result.name == name);
        rule.is_some_and(|rule| !matches!(rule.verdict, Verdict::Holds))
    };
    if failed("no runtime errors") {
        return "stops".to_string();
    }
    let end = if failed("no deadlock") {
        ", deadlock"
    } else {
        ""
    };
    format!("{} states{end}", report.states)
}

#[test]
fn actions() {
    let blocks = fs::read_to_string(folder("actions.txt")).unwrap();
    let mut out = String::new();
    let mut wrong = String::new();
    for block in blocks.split("=====\n") {
        let (first, rest) = block.split_once('\n').unwrap();
        let expected = first.strip_prefix("\\* TLC: ").expect("TLC's result");
        let text = model(rest).unwrap_or_else(|message| panic!("{message}"));
        let found = found(&text);
        if found != expected {
            wrong += &format!("{expected}, but Qedo: {found}\n{text}\n");
        }
        let (_, text) = text.split_once('\n').expect("the name comes first");
        let text = text.replace("check:\n    int in -2147483648..2147483647\n", "");
        out += &format!("{block}-----{text}=====\n");
    }
    golden(&folder("actions.out"), &out);
    assert!(wrong.is_empty(), "{wrong}");
}
