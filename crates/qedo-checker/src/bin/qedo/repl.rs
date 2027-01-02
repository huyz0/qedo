//! Walk a model without exploring its entire graph. Expressions are
//! compiled against the same source snapshot as the current run.
use super::{loader, read, usage};
use qedo_checker::{
    debug::expressions::{self, Expressions},
    explore::{initial_states, LoadFn},
    ir::Model,
    report,
    walk::{self, Taken},
};
use std::{
    collections::HashMap,
    io::{self, IsTerminal},
    process::ExitCode,
    sync::{Arc, Mutex},
};

const HELP:&str="Enter a Qedo expression or use :models, :model N, :state, :steps, :step NAME, :step N, :back, :reset [N], :help, :quit.";

struct Case {
    label: String,
    source: Arc<str>,
    load: LoadFn,
    index: usize,
    model: Model,
}

pub(super) fn run(rest: &[String]) -> ExitCode {
    if rest.is_empty() || rest.iter().any(|path| path.starts_with('-')) {
        return usage();
    }
    let mut cases = Vec::new();
    for path in rest {
        let source = match read(path) {
            Ok(s) => Arc::<str>::from(s),
            Err(e) => return e,
        };
        let disk = loader(path);
        let files = Mutex::new(HashMap::new());
        let load: LoadFn = Arc::new(move |file| {
            files
                .lock()
                .unwrap()
                .entry(file.to_string())
                .or_insert_with(|| disk(file))
                .clone()
        });
        let models = match expressions::compile(&source, Some(&load)) {
            Ok(models) => models,
            Err(errors) => {
                eprintln!(
                    "{path}: {}",
                    qedo_checker::debug::mistakes(&source, &errors)
                );
                return ExitCode::from(2);
            }
        };
        for (index, model) in models.into_iter().enumerate() {
            let constants = expressions::constants(&model);
            let label = format!("{path} {constants}");
            cases.push(Case {
                label,
                source: source.clone(),
                load: load.clone(),
                index,
                model,
            });
        }
    }
    match session(&cases) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::from(2)
        }
    }
}

fn list(cases: &[Case]) {
    for (number, case) in (1..).zip(cases) {
        println!("{number}. {}", case.label.trim_end());
    }
}

fn start(case: &Case) -> Result<(Vec<Vec<qedo_checker::value::Value>>, Taken), String> {
    let m = &case.model;
    let starts = initial_states(m).map_err(|e| e.0.message)?;
    let first = starts.first().ok_or_else(|| report::why_no_start(m))?;
    let initial = walk::start(first.clone());
    Ok((starts, initial))
}

fn session(cases: &[Case]) -> Result<(), String> {
    if cases.len() > 1 {
        list(cases);
    }
    let mut available = cases.iter().filter_map(|case| match start(case) {
        Ok(run) => Some((case, run)),
        Err(e) => {
            eprintln!("{}: {e}", case.label.trim_end());
            None
        }
    });
    let Some((mut active, (mut starts, first))) = available.next() else {
        return Err("No model can start.".into());
    };
    let mut history = vec![first];
    println!("{} initial state(s). {HELP}", starts.len());
    if cases.len() > 1 {
        println!("Model {}", active.label.trim_end());
    }
    show(&active.model, &history);
    let stdin = io::stdin();
    let mut line = String::new();
    loop {
        if stdin.is_terminal() {
            print!("qedo> ");
        }
        line.clear();
        if stdin.read_line(&mut line).map_err(|e| e.to_string())? == 0 {
            return Ok(());
        }
        let text = line.trim();
        let (cmd, arg) = text
            .split_once(char::is_whitespace)
            .map_or((text, ""), |(c, a)| (c, a.trim()));
        let m = &active.model;
        let current = history.last().unwrap();
        match (cmd, arg) {
            ("", "") => continue,
            (":quit", "") => return Ok(()),
            (":help", "") => {
                println!("{HELP}");
                continue;
            }
            (":models", "") => {
                list(cases);
                println!("Model {}", active.label.trim_end());
                continue;
            }
            (":model", n) => {
                let Some(case) = n
                    .parse::<usize>()
                    .ok()
                    .and_then(|i| i.checked_sub(1))
                    .and_then(|i| cases.get(i))
                else {
                    eprintln!("No such model. Use :models.");
                    continue;
                };
                match start(case) {
                    Ok((states, first)) => {
                        active = case;
                        starts = states;
                        history = vec![first];
                        println!(
                            "Model {} ({} initial state(s))",
                            active.label.trim_end(),
                            starts.len()
                        );
                    }
                    Err(e) => {
                        eprintln!("{e}");
                        continue;
                    }
                }
            }
            (":state", "") => {}
            (":steps", "") => {
                let choices = walk::choices(m, &current.state);
                if choices.is_empty() {
                    println!("No enabled steps.");
                }
                for (i, c) in choices.iter().enumerate() {
                    let effect = match &c.result {
                        Ok(t) => report::changes(m, Some(&current.state), &t.state).join(", "),
                        Err(e) => format!("error: {e}"),
                    };
                    println!("{}. {}  {effect}", i + 1, c.text);
                }
                continue;
            }
            (":step", name) => {
                let choices = walk::choices(m, &current.state);
                let selected = if let Ok(n) = name.parse::<usize>() {
                    n.checked_sub(1).and_then(|i| choices.get(i))
                } else {
                    let mut matching = choices.iter().filter(|c| {
                        [c.text.as_str(), m.units[c.unit as usize].name.as_str()].contains(&name)
                    });
                    let first = matching.next();
                    if matching.next().is_some() {
                        eprintln!("Several choices. Use :steps and :step N.");
                        continue;
                    }
                    first
                };
                match selected.map(|c| &c.result) {
                    Some(Ok(t)) => history.push(t.clone()),
                    Some(Err(e)) => {
                        eprintln!("{e}");
                        continue;
                    }
                    None => {
                        eprintln!("No such enabled step. Use :steps.");
                        continue;
                    }
                }
            }
            (":back", "") => {
                if history.len() == 1 {
                    eprintln!("Already at the initial state.");
                    continue;
                }
                history.pop();
            }
            (":reset", which) => {
                let n = if which.is_empty() {
                    Some(1)
                } else {
                    which.parse::<usize>().ok()
                };
                let Some(state) = n.and_then(|n| n.checked_sub(1)).and_then(|i| starts.get(i))
                else {
                    eprintln!("No such initial state.");
                    continue;
                };
                history = vec![walk::start(state.clone())];
            }
            _ if text.starts_with(':') => {
                eprintln!("{HELP}");
                continue;
            }
            _ => {
                match evaluate(active, &history, text) {
                    Ok(value) => println!("{value}"),
                    Err(e) => eprintln!("{e}"),
                }
                continue;
            }
        }
        show(&active.model, &history);
    }
}

fn show(m: &Model, history: &[Taken]) {
    let fields = report::changes(m, None, &history.last().unwrap().state);
    println!("State {}: {}", history.len() - 1, fields.join(", "));
    for rule in walk::broken(m, history) {
        println!("Broken: {rule}");
    }
}

fn evaluate(active: &Case, history: &[Taken], text: &str) -> Result<String, String> {
    let (expr, models) =
        Expressions::add(&active.source, Some(&active.load), &[text.into()], None)?;
    let Some(compiled) = models.get(active.index) else {
        return Err("The selected combination is unavailable.".into());
    };
    if !compiled.syms.names().starts_with(active.model.syms.names()) {
        return Err("Cannot evaluate this expression in this state.".into());
    }
    let (current, before) = history.split_last().unwrap();
    let prev = before.last().unwrap_or(current);
    let mut env = qedo_checker::eval::Env::new(compiled, &current.state);
    env.prev = &prev.state;
    env.events = &current.events;
    env.progress = current.progress;
    let value = expr.value_in(&env, 0)?;
    Ok(compiled.show(&value))
}
