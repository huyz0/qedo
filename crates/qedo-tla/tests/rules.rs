//! Properties, promises and limits of TLA+ as rules of Qedo.
//!
//! Each block of `tests/rules.txt` says first what TLC finds for each property, which
//! `tests/sany/rules.py` checks. Qedo has to find the same in the model that is written for it.
//! `UPDATE_GOLDEN=1` writes `tests/rules.out`. `tests/random_rules.txt` has random models, whose texts
//! nobody has to read.

#[path = "support/golden.rs"]
mod golden;

use golden::{folder, golden};
use qedo_checker::Verdict;
use qedo_tla::import::import;
use qedo_tla::names::File;
use std::collections::HashMap;
use std::fs;

/// The model for the text of a block with these properties, or the message.
fn model(block: &str, rules: &[&str]) -> Result<String, String> {
    let mut bodies = HashMap::from([("M", String::new())]);
    let mut name = "M";
    for line in block.split_inclusive('\n') {
        match line.trim_end().strip_prefix("\\* ") {
            Some(next) if !next.contains(' ') => name = next,
            _ => *bodies.entry(name).or_default() += line,
        }
    }
    let mut text = bodies.remove("cfg").expect("each block has a `.cfg` file");
    for rule in rules {
        text += &format!("PROPERTY {rule}\n");
    }
    let config = File {
        name: "M.cfg".to_string(),
        text: text.into(),
        as_written: None,
    };
    let find = |name: &str| {
        let body = bodies.get(name)?;
        Some(format!("---- MODULE {name} ----\n{body}====\n"))
    };
    match import("M", config, &find) {
        Ok(found) => Ok(found.text),
        Err(failed) => Err(failed.problem.render()),
    }
}

/// Whether all rules of a model hold.
fn holds(text: &str) -> bool {
    let reports = qedo_checker::check(text);
    let reports = reports.unwrap_or_else(|problems| panic!("{text}\n{}", problems[0].message));
    let report = &reports[0];
    assert!(report.error.is_none(), "{text}\n{:?}", report.error);
    let mut results = report.results.iter();
    results.all(|result| match &result.verdict {
        Verdict::Holds => true,
        _ => {
            assert_ne!(result.name, "no runtime errors", "{text}");
            false
        }
    })
}

/// Compares each block of a file, and gives the texts of the models.
fn compare(file: &str) -> String {
    let blocks = fs::read_to_string(folder(file)).unwrap();
    let (mut out, mut wrong) = (String::new(), String::new());
    for block in blocks.split("=====\n") {
        let (first, rest) = block.split_once('\n').unwrap();
        let expected = first.strip_prefix("\\* TLC: ").expect("TLC's results");
        let model =
            |rules: &[&str]| model(rest, rules).unwrap_or_else(|message| panic!("{message}"));
        let mut rules = Vec::new();
        for rule in expected.split(", ") {
            let (name, is_true) = rule.split_once(' ').unwrap();
            let text = model(&[name]);
            if holds(&text) != (is_true == "yes") {
                wrong += &format!("TLC: {rule}, but not Qedo\n{text}\n");
            }
            rules.push(name);
        }
        let text = model(&rules);
        let (_, text) = text.split_once('\n').expect("the name comes first");
        out += &format!("{block}-----{text}=====\n");
    }
    assert!(wrong.is_empty(), "{wrong}");
    out
}

#[test]
fn rules() {
    let found = compare("rules.txt");
    golden(&folder("rules.out"), &found);
}

#[test]
fn random_rules() {
    compare("random_rules.txt");
}

/// Which promises become a `fair` line. Each block of `tests/fair.txt` has an action for `p` and `r`,
/// and then promises for all `k` and some `r`. `tests/fair.out` has their lines, or `no line`.
#[test]
fn fair_lines() {
    let blocks = fs::read_to_string(folder("fair.txt")).unwrap();
    let mut out = String::new();
    for block in blocks.split("-\n") {
        let (action, promises) = block.split_once('\n').unwrap();
        out += &format!("{action}\n");
        let whole = |action: &str| {
            let all = ["x", "f", "q"].iter();
            let all = all.filter(|name| !action.contains(&format!("{name}' =")));
            let same: Vec<_> = all.map(|name| format!("/\\ {name}' = {name}")).collect();
            format!("/\\ ({action}) {}", same.join(" "))
        };
        for promise in promises.lines() {
            let text = format!(
                "EXTENDS Integers, FiniteSets
CONSTANT S
VARIABLES x, f, q
v == <<x, f, q>>
Next == \\E p, r \\in S : {}
Init == x = 0 /\\ f = [i \\in S |-> i] /\\ q = {{}}
Spec == Init /\\ [][Next]_v /\\ \\A k \\in S : WF_v(\\E r \\in S : {})
P == <>(x = 1)
\\* cfg
CONSTANT S = {{1, 2}}
SPECIFICATION Spec
",
                whole(action),
                whole(promise)
            );
            let text = model(&text, &["P"]).unwrap_or_else(|message| panic!("{message}"));
            let line = text.lines().find(|line| line.starts_with("fair"));
            out += &format!("    {promise}\n        {}\n", line.unwrap_or("no line"));
        }
    }
    golden(&folder("fair.out"), &out);
}

/// What Qedo cannot write. `tests/rules_errors.out` has the messages.
#[test]
fn mistakes() {
    let blocks = fs::read_to_string(folder("rules_errors.txt")).unwrap();
    let mut out = String::new();
    for block in blocks.split("=====\n") {
        let message = model(block, &[]).expect_err("this cannot be written");
        out += &format!("{block}-----\n{message}\n=====\n");
    }
    golden(&folder("rules_errors.out"), &out);
}
