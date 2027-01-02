//! Writes a flat model as a model of Qedo.

mod action;
mod code;
mod enabled;
mod expr;
mod fair;
mod form;
mod library;
mod member;
mod model;
mod names;
mod rule;
mod share;
mod start;
mod uses;

use crate::enabled::Enabled;
use crate::flat::{Behavior, FlatBody, Spec};
use crate::names::*;
use crate::steps::Plain;
use crate::time::Time;
use crate::types::find::{Find, Location, Out};
use crate::write_out::{place_of, problem_at};
use expr::{Env, Writer};
use fair::Kept;
use form::NO_VALUES;
use model::Parts;
use std::iter;

/// Writes a model: one that starts as `starts` say, with an action for each of `steps`, and with its
/// rules. Without a behaviour, there are only the assumptions of the modules. `enabled` is from
/// [`crate::enabled::find`] for the same parts.
pub fn write(
    spec: &Spec,
    name: &str,
    starts: &[Plain],
    steps: &[Plain],
    time: &Time,
    enabled: &Enabled,
) -> std::result::Result<String, Problem> {
    translation(spec, name, starts, steps, time, enabled).map(|(text, _)| text)
}

pub(crate) fn translation(
    spec: &Spec,
    name: &str,
    starts: &[Plain],
    steps: &[Plain],
    time: &Time,
    enabled: &Enabled,
) -> std::result::Result<(String, std::collections::BTreeSet<&'static str>), Problem> {
    let whole = |all: &[Plain]| all.iter().map(|one| one.whole.clone()).collect::<Vec<_>>();
    let (first, next) = (whole(starts), whole(steps));
    let mut find = Find::new(spec);
    if let Err(problem) = find.run(&first, &next) {
        return Err(find.in_model(with_source(spec, &find, *problem)));
    }
    let mut writer = Writer::new(spec, find, enabled);
    let written = written(&mut writer, name, starts, steps, time);
    let find = &writer.find;
    let text = written.map_err(|problem| find.in_model(with_source(spec, find, *problem)))?;
    Ok((text, writer.effects))
}

/// The same problem with the operator that it may come from, if the problem is a value that Qedo has
/// no form for. Its place is where the value is needed, which can be far away.
fn with_source(spec: &Spec, find: &Find, mut problem: Problem) -> Problem {
    let (message, why) = NO_VALUES;
    let Some((name, place)) = find
        .unclear
        .filter(|_| problem.diagnostic.message == message)
    else {
        return problem;
    };
    let file = &spec.files[place.file.at()];
    if !crate::names::library::is_own(&file.name, &file.text) {
        let line = file.line(place.span);
        let help = format!(
            "{why}. Look at `{name}` in line {line} of `{}.tla`",
            file.name
        );
        problem.diagnostic.help = Some(help);
    }
    problem
}

fn written<'a>(
    writer: &mut Writer<'a>,
    name: &str,
    starts: &'a [Plain],
    steps: &'a [Plain],
    time: &'a Time,
) -> Out<String> {
    let spec = writer.spec;
    let mut parts = Parts {
        name: name.to_string(),
        ..Parts::default()
    };
    let env = |file| Env {
        level: 0,
        names: Vec::new(),
        place: Location { file, ring: None },
        case: None,
    };
    let rule = match &spec.behavior {
        Behavior::None => None,
        Behavior::InitNext(rule, _) | Behavior::Specification(rule) => Some(rule),
    };
    if let Some(rule) = rule {
        if starts.is_empty() {
            let place = place_of(spec, rule.def);
            let help = "its conditions can never hold, so TLC finds nothing to check";
            let message = "no state can be the first one";
            return Err(Box::new(problem_at(spec, place, message, help)));
        }
        writer.start(starts, &mut parts)?;
    }
    for rule in &spec.invariants {
        let flat = &spec.defs[rule.def.at()];
        let (FlatBody::Term(body), Some(place)) = (&flat.body, flat.place) else {
            continue;
        };
        let code = writer.condition(body, &env(place.file))?;
        parts.always.push((rule.name.clone(), code, place));
    }
    for def in &spec.assumes {
        let flat = &spec.defs[def.at()];
        if let (FlatBody::Term(body), Some(place)) = (&flat.body, flat.place) {
            let code = writer.condition(body, &env(place.file))?;
            let word = match &*flat.name {
                "" => "assumption",
                name => name,
            };
            let has = |name: &str| {
                let mut all = parts.once.iter().chain(&parts.always);
                all.any(|(own, ..)| own == name)
            };
            let numbers = (2..).map(|number| format!("{word} {number}"));
            let mut names = iter::once(word.to_string()).chain(numbers);
            let name = names.find(|name| !has(name));
            let name = name.expect("there are names without end");
            parts.once.push((name, code, place));
        }
    }
    if let Some(rule) = &spec.view {
        let flat = &spec.defs[rule.def.at()];
        if let (FlatBody::Term(body), Some(place)) = (&flat.body, flat.place) {
            parts.view = Some((writer.write(body, &env(place.file))?.code, place));
        }
    }
    parts.limits = writer.limits()?;
    parts.actions = writer.actions(steps)?;
    writer.write_defs()?;
    let mut open = Vec::new();
    // A line may turn a `pick` into a parameter, which is not to change what later ones find.
    let all_lines = writer.compared(&parts.actions);
    let promised = &writer.enabled.promised;
    for (promise, steps) in time.promises.iter().zip(promised) {
        let fair = match steps {
            Ok(steps) if promise.fair.free.is_empty() => {
                writer.fair(promise, steps, &mut parts.actions, &all_lines)?
            }
            _ => Kept::Open,
        };
        match fair {
            Kept::Line(fair) => parts.fair.push(fair),
            Kept::Always => {}
            Kept::Open => open.push(promise),
        }
    }
    parts.rules = writer.rules(time, &open)?;
    writer.write_defs()?;
    // Mistakes that have no place of their own are said to be here.
    let place = starts.iter().map(|start| &start.whole);
    let invariants = spec.invariants.iter().map(|rule| &rule.def);
    let assumed = spec.assumes.iter().chain(invariants).filter_map(|def| {
        let def = &spec.defs[def.at()];
        match (&def.body, def.place) {
            (FlatBody::Term(term), Some(place)) => Some((term, place.file)),
            _ => None,
        }
    });
    let mut places = place.map(|part| (&part.term, part.file)).chain(assumed);
    let Some((at, file)) = places.next() else {
        return Ok(format!("model \"{name}\"\n\ncheck:\n    deadlock off\n"));
    };
    writer.model(parts, at, &env(file))
}
