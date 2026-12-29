//! Writes a flat model as a model of Qedo.

mod code;
mod expr;
mod form;
mod library;
mod member;
mod model;
mod names;
mod share;
mod uses;

use crate::flat::{FlatBody, Spec};
use crate::names::*;
use crate::types::find::{Find, Location, Out};
use crate::types::{Part, NOTHING};
use crate::write_out::problem_at;
use expr::{Env, Writer};
use model::Parts;
use std::collections::HashMap;
use std::iter;

/// Writes a model with its rules. A variable that `starts` give a value with `x = value` starts with
/// it, and all others with `any`. Steps are not written yet.
pub fn write(
    spec: &Spec,
    name: &str,
    starts: &[Part],
    steps: &[Part],
) -> std::result::Result<String, Problem> {
    let mut find = Find::new(spec);
    find.run(starts, steps).map_err(|problem| *problem)?;
    let mut writer = Writer::new(spec, find);
    written(&mut writer, name, starts).map_err(|problem| *problem)
}

fn written<'a>(writer: &mut Writer<'a>, name: &str, starts: &'a [Part]) -> Out<String> {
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
    let mut values = HashMap::new();
    let mut waiting: Vec<_> = starts.iter().map(|part| (part.file, &part.term)).collect();
    while let Some((file, term)) = waiting.pop() {
        match &*term.kind {
            TermKind::List { and: true, items } => {
                waiting.extend(items.iter().rev().map(|item| (file, item)));
            }
            TermKind::Op(op, args) => match (op.name, &args[..]) {
                ("/\\", [a, b]) => waiting.extend([(file, b), (file, a)]),
                ("=", [left, right]) => {
                    let TermKind::Symbol(id, _) = &*left.kind else {
                        continue;
                    };
                    let of = writer.find.variables[id];
                    let value = writer.write(right, &env(file))?;
                    let value = writer.to(value, of, right, &env(file))?;
                    let place = Place {
                        file,
                        span: right.span,
                    };
                    values.insert(*id, (value, place));
                }
                _ => {}
            },
            TermKind::Use { def, args, .. } if args.is_empty() => {
                let flat = &spec.defs[def.at()];
                if let (FlatBody::Term(body), Some(place)) = (&flat.body, flat.place) {
                    waiting.push((place.file, body));
                }
            }
            _ => {}
        }
    }
    writer.write_defs()?;
    for id in &spec.variables {
        let of = writer.find.variables[id];
        if of == NOTHING {
            if let Some((_, place)) = values.get(id) {
                return Err(Box::new(problem_at(
                    spec,
                    *place,
                    "this never has a value",
                    "it cannot be computed from what the modules say, so TLC most likely stops here",
                )));
            }
        } else {
            parts
                .variables
                .push((*id, of, values.remove(id).map(|(code, _)| code)));
        }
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
    writer.write_defs()?;
    let Some(first) = starts.first() else {
        return Ok(String::new());
    };
    writer.model(parts, &first.term, &env(first.file))
}
