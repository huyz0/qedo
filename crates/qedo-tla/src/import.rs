//! From the files of a TLA+ model to the text of a Qedo model.

mod driver;
mod trace;
use crate::flat::{self, Rule};
use crate::lexer::{lex, Tok};
use crate::names::{library, resolve, standard, File, Problem};
use crate::{cfg, enabled, steps, time, to_qedo};
use qedo_core::diagnostic::Diagnostic;
use std::collections::HashSet;

/// A model for Qedo.
#[derive(Debug)]
pub struct Imported {
    pub text: String,
    /// Import decisions, independent of whether a later check completes.
    pub effects: std::collections::BTreeSet<&'static str>,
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
    import_with_data(root, config, find, &|_| None)
}

/// Like [`import`], with a caller-provided reader for local NDJSON trace data.
pub fn import_with_data(
    root: &str,
    config: File,
    find: &dyn Fn(&str) -> Option<String>,
    load: &dyn Fn(&str) -> Option<String>,
) -> Result<Imported, Box<Failed>> {
    // TLC also looks for companion modules after the root module's closing line.
    let source = find(root);
    let companions = source.as_deref().map(companions).unwrap_or_default();
    let find = &|name: &str| {
        if name == root {
            source.clone()
        } else {
            find(name).or_else(|| companions.get(name).map(|s| s.to_string()))
        }
    };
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
    let mut found = read(load, root, config, find).map_err(|mut failed| {
        failed.problem = in_file(failed.problem);
        failed
    })?;
    found.notes = found.notes.into_iter().map(in_file).collect();
    Ok(found)
}

fn read(
    load: &dyn Fn(&str) -> Option<String>,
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
    let mut settings = cfg::parse(&config.text).map_err(|diagnostic| Problem {
        file: config.name.clone(),
        text: config.text.clone(),
        diagnostic,
    })?;
    // Replay folds the configured action constraint into the step.
    let mut effects = std::collections::BTreeSet::new();
    if !settings.constraints.is_empty() {
        effects.insert("state_constraint");
    }
    if !settings.action_constraints.is_empty() {
        effects.insert("action_constraint");
    }
    if settings.view.is_some() {
        effects.insert("view");
    }
    if settings.alias.is_some() {
        effects.insert("ignored_alias");
    }
    if settings.symmetry.is_some() {
        effects.insert("automatic_symmetry");
    }
    let replay = if settings.postconditions.is_empty() {
        None
    } else {
        find(root).and_then(|text| trace::prepare(&text, &mut settings, load))
    };
    let driver = if replay.is_none() {
        find(root).and_then(|text| driver::prepare(&text, &mut settings))
    } else {
        None
    };
    let replacement = replay.as_ref().map(|r| &r.source).or(driver.as_ref());
    let (module, modules) = if let Some(source) = replacement {
        resolve(root, &|name| {
            if name == root {
                Some(source.clone())
            } else {
                find(name)
            }
        })?
    } else {
        (module, modules)
    };
    let mut spec = flat::flatten(module, modules, &settings, &config)?;
    let time = time::read(&mut spec)?;
    // What the text does not have yet.
    let rules = [("a check after the run", &spec.postconditions)];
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
    let enabled = enabled::find(&mut spec, &starts, &all_steps, &time);
    let (mut text, written_effects) =
        to_qedo::translation(&spec, root, &starts, &all_steps, &time, &enabled)?;
    if let Some(replay) = &replay {
        let at = text.rfind("\ncheck:").map_or(text.len(), |i| i + 1);
        effects.insert("one_trace_order");
        text.insert_str(at, &replay.goal);
    }
    let mut notes = spec.notes;
    if driver.is_some() {
        effects.insert("external_driver");
        text.insert_str(
            0,
            &format!(
                "# {}\n# Branch numbers follow CASE order, with 0 for OTHER.\n",
                driver::WARNING
            ),
        );
        notes.push(Problem {
            file: format!("{root}.tla"),
            text: find(root).unwrap().into(),
            diagnostic: Diagnostic::warning(qedo_core::span::Span::at(0), driver::WARNING),
        });
    }
    notes.extend(time.notes);
    effects.extend(written_effects);
    effects.extend(spec.effects);
    Ok(Imported {
        text,
        notes,
        effects,
    })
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

fn companions(mut text: &str) -> std::collections::HashMap<&str, &str> {
    let mut found = std::collections::HashMap::new();
    let mut depth = 0;
    let Some(tokens) = lex(text) else {
        return found;
    };
    for token in tokens {
        match token.tok {
            Tok::Begin => depth += 1,
            Tok::Word("====") => {
                depth -= 1;
                if depth == 0 {
                    text = &text[token.span.range().end..];
                    break;
                }
            }
            _ => {}
        }
    }
    // Companion modules start on a new line. Ignore nested modules.
    let mut start = None;
    for line in text.split_inclusive('\n') {
        let header = line.trim_start();
        if header.starts_with("----") {
            let mut words = header.trim_start_matches('-').split_whitespace();
            if words.next() == Some("MODULE") {
                if depth == 0 {
                    start = words.next().map(|name| (name, text));
                }
                depth += 1;
            }
        } else if header.starts_with("====") && depth > 0 {
            depth -= 1;
            if depth == 0 {
                if let Some((name, source)) = start.take() {
                    found
                        .entry(name)
                        .or_insert(&source[..source.len() - text.len() + line.len()]);
                }
            }
        }
        text = &text[line.len()..];
    }
    found
}

#[test]
fn companions_follow_the_outer_module_only() {
    let text="---- MODULE Root ----\n---- MODULE Nested ----\n====\n---- MODULE Hidden ----\n====\n====\n====\n---- MODULE Visible ----\n====";
    let found = companions(text);
    assert_eq!(found.keys().collect::<Vec<_>>(), vec![&"Visible"]);
}
