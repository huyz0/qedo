//! `qedo induct --try`: rules that are only added to the model for one proof.
//!
//! A rule can come from anywhere, such as an assistant, so nothing here trusts
//! it. It has to be one `expect` that leaves the rest of the model as it is, and
//! only the solver says what is proved.

use super::loader;
use qedo_checker::debug::expressions::constants;
use qedo_checker::explore::{Options, PropResult};
use qedo_checker::report::{render_trace, run_with, EFFORT};
use qedo_checker::{suggest, Report, Verdict};
use qedo_core::ast::{ItemKind, Model};
use qedo_core::{Diagnostic, Span};
use qedo_induct::{NO_DEADLOCK, NO_FAILURE};
use std::collections::BTreeSet;
use std::sync::Arc;
use std::time::{Duration, Instant};

/// The time to look for runs that break the rules. Most rules that are wrong
/// fail in a small model after a few steps.
const TIME: Duration = Duration::from_secs(15);

/// A model with the rules that no run breaks.
pub(super) struct Tried {
    pub(super) text: String,
    /// The names of these rules.
    pub(super) names: BTreeSet<String>,
    /// How many others there were.
    pub(super) left_out: usize,
    /// The rules of the model itself that a run breaks.
    pub(super) broken: BTreeSet<String>,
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
    own: &[qedo_checker::ir::Model],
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
    let begun = Instant::now();
    let options = Options {
        load: Some(Arc::new(loader(path))),
        stop: Some(Arc::new(move || begun.elapsed() >= TIME)),
        ..Options::all_cores()
    };
    // Rules about whole runs can take long, and help no other rule.
    let states = suggest::helped(&models);
    let tried: BTreeSet<_> = rules.iter().map(|rule| rule.name.clone()).collect();
    let mut left = EFFORT;
    let reports = models.into_iter().map(|mut m| {
        let asked = |name: &String| states.contains(name) || tried.contains(name);
        m.properties.retain(|rule| asked(&rule.name));
        run_with(m, &options, &mut left)
    });
    let reports: Vec<Report> = reports.collect();
    let broken = |rule: &Rule| first_break(&reports, &rule.name);
    let runs = rules.iter().filter_map(broken);
    let mut found = runs.collect::<String>();
    if !found.is_empty() {
        found = format!("Left out, because a run of the model breaks them:\n{found}");
    }
    let own = states.difference(&tried);
    let fails = |name: &str| {
        let mut results = reports.iter().flat_map(|report| &report.results);
        results.any(|r| r.name == name && matches!(r.verdict, Verdict::Fails(_)))
    };
    let own = own.filter(|name| fails(name)).cloned().collect();
    for (name, what) in [(NO_ERRORS, "a runtime error"), (NO_STOP, "a deadlock")] {
        if fails(name) {
            found += &format!("A run of the model ends in {what}. `qedo check` shows it.\n");
        }
    }
    if let Some(error) = reports.iter().find_map(|r| r.error.as_ref()) {
        found += &format!("The model has an error at some size: {error}\n");
    }
    if reports.iter().any(|r| r.limits.any()) {
        found += "No run that was seen breaks the other rules, but the check ended before it saw \
                  every state.\n";
    }
    let before = rules.len();
    rules.retain(|rule| broken(rule).is_none());
    Ok(Tried {
        text: joined(src, &rules)?,
        left_out: before - rules.len(),
        broken: own,
        names: rules.into_iter().map(|rule| rule.name).collect(),
        found,
    })
}

/// Reads one rule by itself.
fn alone(text: &str) -> Result<Rule<'_>, String> {
    let mut text = text.trim();
    while let Some(comment) = text.strip_prefix('#') {
        text = comment.split_once('\n').map_or("", |(_, rest)| rest.trim());
    }
    let parsed = qedo_core::parse(text);
    if parsed.has_errors() {
        let errors = parsed.diagnostics.iter().map(|d| d.render(text));
        return Err(format!(
            "mistake in a rule to try:\n{}",
            errors.collect::<Vec<_>>().join("\n")
        ));
    }
    match parsed.model.items.as_slice() {
        [item] if text.starts_with("expect") => match &item.kind {
            ItemKind::Expect { name, .. } => Ok(Rule {
                name: name.value.clone(),
                text,
            }),
            _ => Err(only_rules(text)),
        },
        _ => Err(only_rules(text)),
    }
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

/// How a rule fails at the first size where it does.
fn first_break(reports: &[Report], name: &str) -> Option<String> {
    reports.iter().find_map(|report| {
        let mut results = report.results.iter();
        let breaks = |r: &&PropResult| r.name == name && r.breaks();
        let result = results.find(breaks)?;
        let mut at = match constants(&report.model).as_str() {
            "" => String::new(),
            values => format!(" with {values}"),
        };
        if !result.binding.is_empty() {
            at = format!(" for {}{at}", result.binding);
        }
        let mut out = format!("  \"{name}\"{at}:");
        match &result.verdict {
            Verdict::Fails(run) if !run.steps.is_empty() => {
                out.push('\n');
                render_trace(&report.model, run, &mut out);
            }
            Verdict::Fails(run) => {
                let why = run.failure.clone().unwrap_or_default();
                out += &format!(" {why}\n");
            }
            Verdict::Unknown(why) => out += &format!(" it could not be checked: {why}\n"),
            Verdict::Holds | Verdict::Witnessed(_) => return None,
        }
        Some(out)
    })
}
