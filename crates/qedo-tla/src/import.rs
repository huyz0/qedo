//! From the files of a TLA+ model to the text of a Qedo model.

use crate::flat::{self, Rule};
use crate::lexer::{lex, Tok};
use crate::names::{library, resolve, standard, File, Problem};
use crate::{cfg, steps, time, to_qedo};
use qedo_core::diagnostic::Diagnostic;
use std::collections::HashSet;

/// A model for Qedo.
#[derive(Debug)]
pub struct Imported {
    pub text: String,
    /// Things to know that are no mistakes.
    pub notes: Vec<Problem>,
}

/// Why there is no model.
#[derive(Debug)]
pub struct Failed {
    pub problem: Problem,
    /// The modules that have no file.
    pub missing: Vec<String>,
}

impl From<Problem> for Box<Failed> {
    fn from(problem: Problem) -> Box<Failed> {
        Box::new(Failed {
            problem,
            missing: Vec::new(),
        })
    }
}

/// The model of the module `root` with the settings in the file `config`. `find` has the text of each
/// other module `M` by this name, without `.tla`.
pub fn import(
    root: &str,
    config: File,
    find: &dyn Fn(&str) -> Option<String>,
) -> Result<Imported, Box<Failed>> {
    // What was read may differ from the file.
    let in_file = |problem: Problem| {
        let name = problem.file.strip_suffix(".tla");
        let Some((name, text)) = name.and_then(|name| Some((name, find(name)?))) else {
            return problem;
        };
        if library::changed(name, &text) != *problem.text {
            return problem;
        }
        let mut diagnostic = problem.diagnostic;
        diagnostic.span = library::place_before(name, &text, diagnostic.span);
        Problem {
            text: text.into(),
            diagnostic,
            ..problem
        }
    };
    let mut found = read(root, config, find).map_err(|mut failed| {
        failed.problem = in_file(failed.problem);
        failed
    })?;
    found.notes = found.notes.into_iter().map(in_file).collect();
    Ok(found)
}

fn read(
    root: &str,
    config: File,
    find: &dyn Fn(&str) -> Option<String>,
) -> Result<Imported, Box<Failed>> {
    let (module, modules) = resolve(root, find).map_err(|problem| {
        Box::new(Failed {
            problem,
            missing: missing(root, find),
        })
    })?;
    let settings = cfg::parse(&config.text).map_err(|diagnostic| Problem {
        file: config.name.clone(),
        text: config.text.clone(),
        diagnostic,
    })?;
    let mut spec = flat::flatten(module, modules, &settings, &config)?;
    let time = time::read(&mut spec)?;
    // What the text does not have yet.
    let rules = [
        ("rules about time", &spec.properties),
        ("limits", &spec.constraints),
        ("limits", &spec.action_constraints),
        ("a check after the run", &spec.postconditions),
    ];
    let left = rules
        .iter()
        .find_map(|(what, all)| Some((what, all.first()?)));
    if let Some((what, Rule { span, .. })) = left {
        return Err(Box::<Failed>::from(Problem {
            file: config.name,
            text: config.text,
            diagnostic: Diagnostic::error(*span, format!("Qedo cannot import {what} yet"))
                .with_help("take it out of the `.cfg` file to import the rest"),
        }));
    }
    let starts = match &time.init[..] {
        [] => Vec::new(),
        init => steps::starts(&mut spec, init)?,
    };
    let all_steps = match &time.next {
        Some(next) => steps::plain(&mut spec, &next.action)?,
        None => Vec::new(),
    };
    let text = to_qedo::write(&spec, root, &starts, &all_steps)?;
    let mut notes = spec.notes;
    notes.extend(time.notes);
    Ok(Imported { text, notes })
}

/// The modules without a file, in the order in which TLC would look for them. This only reads names, so
/// other mistakes in the files hide none of them.
fn missing(root: &str, find: &dyn Fn(&str) -> Option<String>) -> Vec<String> {
    let (mut known, mut missing) = (HashSet::new(), Vec::new());
    // Modules inside of others have no file of their own.
    let mut inside = HashSet::new();
    let mut waiting = vec![root.to_string()];
    while let Some(name) = waiting.pop() {
        if standard::find(&name).is_some() || !known.insert(name.clone()) {
            continue;
        }
        let own_text = || library::find(&name).map(String::from);
        let Some(text) = find(&name).or_else(own_text) else {
            if standard::community(&name).is_none() {
                missing.push(name);
            }
            continue;
        };
        let (used, own) = modules_in(&text);
        waiting.extend(used.into_iter().rev());
        inside.extend(own);
    }
    missing.retain(|name| !inside.contains(name));
    missing
}

/// The modules that a file uses, and those whose text it has.
fn modules_in(text: &str) -> (Vec<String>, Vec<String>) {
    let tokens = lex(text).unwrap_or_default();
    let (mut used, mut own) = (Vec::new(), Vec::new());
    for (at, token) in tokens.iter().enumerate() {
        // `A, B`
        let names = tokens[at + 1..].chunks(2).scan(true, |is_next, pair| {
            let is_name = std::mem::take(is_next) && pair[0].tok == Tok::Name;
            *is_next = matches!(pair, [_, comma] if comma.tok == Tok::Word(","));
            is_name.then(|| text[pair[0].span.range()].to_string())
        });
        let mut names = names.fuse();
        match token.tok {
            Tok::Begin => own.extend(names.next()),
            Tok::Word("EXTENDS") => used.extend(names),
            Tok::Word("INSTANCE") => used.extend(names.next()),
            _ => {}
        }
    }
    (used, own)
}
