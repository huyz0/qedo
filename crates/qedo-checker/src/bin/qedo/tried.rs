//! `qedo induct --try`: rules that are only added to the model for one proof.
//!
//! A rule can come from anywhere, such as an assistant, so nothing here trusts
//! it. It has to be one `expect` that leaves the rest of the model as it is, and
//! only the solver says what is proved.

use super::loader;
use qedo_checker::debug::expressions::constants;
use qedo_checker::explore::{Options, PropResult, STACK};
use qedo_checker::ir::{self, Check};
use qedo_checker::report::{render_trace, run_with, EFFORT};
use qedo_checker::{Report, Verdict};
use qedo_core::ast::{ItemKind, Model};
use qedo_core::{Diagnostic, Span};
use qedo_induct::{NO_DEADLOCK, NO_FAILURE};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{mpsc, Arc};
use std::time::{Duration, Instant};

/// The time to look for runs that break the rules. Most rules that are wrong
/// fail in a small model after a few steps.
const TIME: Duration = Duration::from_secs(10);
/// How much longer it may take to end. Nothing can stop the checker while it
/// looks at one rule in one state, so after this time it is left alone.
const TO_END: Duration = Duration::from_secs(5);

/// A model with the rules that no run breaks.
pub(super) struct Tried {
    pub(super) text: String,
    /// The names of these rules.
    pub(super) names: BTreeSet<String>,
    /// How many others there were.
    pub(super) left_out: usize,
    /// The other rules that a run breaks, called as in a proof, with the
    /// size and the run.
    pub(super) broken: BTreeMap<String, (String, String)>,
    /// What the check found, for the user.
    pub(super) found: String,
}

/// A rule in the text of the model.
struct Rule<'a> {
    name: String,
    text: &'a str,
}

/// What the checker calls its own rules.
const NO_ERRORS: &str = "no runtime errors";
const NO_STOP: &str = "no deadlock";

/// Adds the rules to a model without mistakes, and leaves out those that a run
/// breaks. `own` is what the checker makes of the model.
pub(super) fn add(
    path: &str,
    src: &str,
    own: &[ir::Model],
    rules: &[&str],
) -> Result<Tried, String> {
    let load = loader(path);
    let rules = rules.iter().map(|rule| alone(rule));
    let mut rules = rules.collect::<Result<Vec<_>, _>>()?;
    let mut taken = names(&qedo_core::parse(src).model);
    taken.extend([NO_FAILURE, NO_DEADLOCK, NO_ERRORS, NO_STOP].map(String::from));
    let properties = own.iter().flat_map(|model| &model.properties);
    taken.extend(properties.map(|rule| rule.name.clone()));
    for Rule { name, .. } in &rules {
        if !taken.insert(name.clone()) {
            return Err(format!(
                "there is already a rule \"{name}\": give the rule to try another name"
            ));
        }
    }
    let text = joined(src, &rules)?;
    let parsed = qedo_core::refine::parse(&text, Some(&load));
    let models = match parsed.has_errors() {
        true => Err(parsed.diagnostics),
        false => qedo_checker::compile::compile(&text, &parsed.model),
    };
    let models = models.map_err(|errors| mistakes(&text, &rules, &errors))?;
    let (reports, ended) = reports(path, models);
    let mut broken = BTreeMap::new();
    for report in &reports {
        // The checker's own results come after those of the rules.
        let rules = report.model.properties.len();
        for (i, result) in report.results.iter().enumerate() {
            let name = match result.name.as_str() {
                NO_ERRORS if i >= rules => NO_FAILURE,
                NO_STOP if i >= rules => NO_DEADLOCK,
                name => name,
            };
            if let Some(run) = shown(report, result) {
                broken.entry(name.to_owned()).or_insert(run);
            }
        }
    }
    let runs = rules.iter().filter_map(|rule| {
        let (at, run) = broken.get(&rule.name)?;
        Some(format!("  \"{}\"{at}:\n{run}", rule.name))
    });
    let mut found = runs.collect::<String>();
    if !found.is_empty() {
        found = format!("Left out after a check of the model:\n{found}");
    }
    if let Some(error) = reports.iter().find_map(|r| r.error.as_ref()) {
        found += &format!("The model has an error at some size: {error}\n");
    }
    if ended || reports.iter().any(|r| r.limits.any()) {
        found += "No run that was seen breaks the other rules to try, but the check ended before \
                  it saw every state.\n";
    }
    let before = rules.len();
    rules.retain(|rule| broken.remove(&rule.name).is_none());
    Ok(Tried {
        text: joined(src, &rules)?,
        left_out: before - rules.len(),
        broken,
        names: rules.into_iter().map(|rule| rule.name).collect(),
        found,
    })
}

/// What the checker says about the rules at each size, and whether some sizes are
/// missing.
fn reports(path: &str, models: Vec<ir::Model>) -> (Vec<Report>, bool) {
    let begun = Instant::now();
    let options = Options {
        load: Some(Arc::new(loader(path))),
        stop: Some(Arc::new(move || begun.elapsed() >= TIME)),
        ..Options::all_cores()
    };
    let (send, reports) = mpsc::channel();
    let sizes = models.len();
    let check = move || {
        let mut left = EFFORT;
        for mut m in models {
            // The solver covers no others, such as those about whole runs, which
            // can also take long.
            m.properties.retain(|rule| {
                let mut parts = rule.instances.iter();
                parts.any(|part| {
                    matches!(
                        part.check,
                        Check::Invariant(_) | Check::Start(_) | Check::Conserved(_)
                    )
                })
            });
            if send.send(run_with(m, &options, &mut left)).is_err() {
                return;
            }
        }
    };
    // Definitions can go deep. If it cannot start, no report comes.
    let _ = std::thread::Builder::new().stack_size(STACK).spawn(check);
    let left = || (TIME + TO_END).saturating_sub(begun.elapsed());
    let mut all = vec![];
    while let Ok(report) = reports.recv_timeout(left()) {
        all.push(report);
    }
    let ended = all.len() < sizes;
    (all, ended)
}

/// Reads one rule by itself.
fn alone(text: &str) -> Result<Rule<'_>, String> {
    let text = text.trim();
    let parsed = qedo_core::parse(text);
    if parsed.has_errors() {
        let errors = parsed.diagnostics.iter().map(|d| d.render(text));
        return Err(format!(
            "mistake in a rule to try:\n{}",
            errors.collect::<Vec<_>>().join("\n")
        ));
    }
    match parsed.model.items.as_slice() {
        [item] => match &item.kind {
            // The name is part of what is printed, so it must not look like more.
            ItemKind::Expect { name, .. }
                if name.value.is_empty()
                    || name.value.trim() != name.value
                    || name.value.contains(unseen) =>
            {
                Err(format!(
                    "the name of a rule to try is some text in one line, without spaces around \
                     it:\n{text}"
                ))
            }
            ItemKind::Expect { name, .. } => Ok(Rule {
                name: name.value.clone(),
                text,
            }),
            _ => Err(only_rules(text)),
        },
        _ => Err(only_rules(text)),
    }
}

/// Characters that change how the text around them looks, or cannot be seen.
fn unseen(c: char) -> bool {
    let unseen = [
        '\u{200b}'..='\u{200f}',
        '\u{2028}'..='\u{202e}',
        '\u{2060}'..='\u{206f}',
    ];
    c.is_control() || c == '\u{feff}' || unseen.iter().any(|range| range.contains(&c))
}

fn only_rules(text: &str) -> String {
    format!(
        "a rule to try is one `expect \"name\": …`, because anything else could change the \
         model:\n{text}"
    )
}

/// The names of the rules and scenarios of a model.
fn names(model: &Model) -> BTreeSet<String> {
    let names = model.items.iter().filter_map(|item| match &item.kind {
        ItemKind::Expect { name, .. } | ItemKind::Scenario { name, .. } => Some(&name.value),
        _ => None,
    });
    names.cloned().collect()
}

/// The model with the rules at its end. The rest of it must mean the same.
fn joined(src: &str, rules: &[Rule]) -> Result<String, String> {
    let mut text = src.trim_end().to_owned() + "\n";
    for rule in rules {
        text += rule.text;
        text.push('\n');
    }
    let (before, after) = (qedo_core::parse(src).model, qedo_core::parse(&text).model);
    let own = before.items.len();
    let same = after.items.len() == own + rules.len() && after.items[..own] == before.items[..];
    match same {
        true => Ok(text),
        false => Err("the rules to try would change the rest of the model".into()),
    }
}

/// Mistakes that only show together with the model, with the place in the rule.
fn mistakes(text: &str, rules: &[Rule], errors: &[Diagnostic]) -> String {
    let mut out = vec![];
    for error in errors {
        let mut start = text.len() - rules.iter().map(|r| r.text.len() + 1).sum::<usize>();
        let rule = rules.iter().find(|rule| {
            let end = start + rule.text.len();
            let here = (start..=end).contains(&(error.span.start as usize));
            if !here {
                start = end + 1;
            }
            here
        });
        out.push(match rule {
            Some(rule) => {
                let at = |i: u32| (i as usize).saturating_sub(start).min(rule.text.len());
                let error = Diagnostic {
                    span: Span::new(at(error.span.start), at(error.span.end)),
                    ..error.clone()
                };
                format!("mistake in a rule to try:\n{}", error.render(rule.text))
            }
            None => error.render(text),
        });
    }
    out.join("\n")
}

/// Where a rule fails, and the run.
fn shown(report: &Report, result: &PropResult) -> Option<(String, String)> {
    let Verdict::Fails(run) = &result.verdict else {
        return None;
    };
    let mut at = String::new();
    if !result.binding.is_empty() {
        at += &format!(" for {}", result.binding);
    }
    let values = constants(&report.model);
    if !values.is_empty() {
        at += &format!(" with {values}");
    }
    let mut text = String::new();
    render_trace(&report.model, run, &mut text);
    Some((at, text))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_rest_of_the_model_stays_the_same() {
        let rule = |text| Rule {
            name: "r".into(),
            text,
        };
        let src = "var x: 0..1 = 0\naction Go:\n    x = 1";
        let ok = "expect \"r\": always x < 2";
        let text = joined(src, &[rule(ok), rule(ok)]).unwrap();
        assert_eq!(text, format!("{src}\n{ok}\n{ok}\n"));
        // Another statement for the last action, and one more item.
        for text in ["    x = 0", "def y = 1\nexpect \"r\": always x < 2"] {
            assert!(joined(src, &[rule(text)]).is_err(), "{text}");
        }
        // As many items as expected, but not the same.
        assert!(joined("action Go:\n    skip", &[rule("    skip\ndef y = 1")]).is_err());
    }

    #[test]
    fn a_definition_that_goes_deep() {
        let sum = format!("{}down(n - 1){}", "(0 + ".repeat(20), ")".repeat(20));
        let src = format!(
            "def down(n: int) = 0 if n <= 0 else {sum}\nvar x: 0..9 = 0\naction Up:\n    \
             when x < 4\n    x += 2\nexpect \"small\": always down(180 + x) == 0\ncheck:\n    \
             deadlock off\n"
        );
        let add = move || {
            let parsed = qedo_core::parse(&src);
            let own = qedo_checker::compile::compile(&src, &parsed.model).unwrap();
            let tried = add("a.qed", &src, &own, &["expect \"h\": always x < 2"]).unwrap();
            (tried.left_out, tried.broken.len())
        };
        // As much as the command has.
        let thread = std::thread::Builder::new().stack_size(STACK).spawn(add);
        assert_eq!(thread.unwrap().join().unwrap(), (1, 0));
    }

    #[test]
    fn rules_named_like_those_of_the_checker() {
        let own = |name| format!("expect \"{name}\": always x < 1\n");
        let src = format!(
            "var x: 0..1 = 0\naction Flip:\n    x = 1 - x\n{}{}",
            own(NO_ERRORS),
            own(NO_STOP)
        );
        let parsed = qedo_core::parse(&src);
        let models = qedo_checker::compile::compile(&src, &parsed.model).unwrap();
        let tried = add("a.qed", &src, &models, &["expect \"h\": always x < 2"]).unwrap();
        // The model's own rules fail, and nothing is wrong with its steps.
        let broken: Vec<_> = tried.broken.keys().map(String::as_str).collect();
        assert_eq!(broken, [NO_STOP, NO_ERRORS]);
    }

    #[test]
    fn characters_that_cannot_be_seen() {
        let bad = "\n\u{1b}\u{200b}\u{200f}\u{2028}\u{202e}\u{2060}\u{feff}";
        assert!(bad.chars().all(unseen));
        assert!(!"a é中🍪-\u{2010}\u{2030}".chars().any(unseen));
    }
}
