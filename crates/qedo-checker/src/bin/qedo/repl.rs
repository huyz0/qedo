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

const HELP:&str="Enter a Qedo expression or use :state, :steps, :step NAME, :step N, :back, :reset [N], :help, :quit.";

pub(super) fn run(rest: &[String]) -> ExitCode {
    let [path] = rest else {
        return usage();
    };
    if path.starts_with('-') {
        return usage();
    }
    let source = match read(path) {
        Ok(s) => s,
        Err(e) => return e,
    };
    match session(&source, path) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::from(2)
        }
    }
}

fn session(source: &str, path: &str) -> Result<(), String> {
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
    let models = expressions::compile(source, Some(&load))
        .map_err(|errors| qedo_checker::debug::mistakes(source, &errors))?;
    let [m] = models.as_slice() else {
        return Err("Choose one combination of constants for the REPL.".into());
    };
    let starts = initial_states(m).map_err(|e| e.0.message)?;
    let first = starts.first().ok_or_else(|| report::why_no_start(m))?;
    let mut history = vec![walk::start(first.clone())];
    println!("{} initial state(s). {HELP}", starts.len());
    show(m, &history);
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
        let current = history.last().unwrap();
        match (cmd, arg) {
            ("", "") => continue,
            (":quit", "") => return Ok(()),
            (":help", "") => {
                println!("{HELP}");
                continue;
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
                match evaluate(source, &load, m, &history, text) {
                    Ok(value) => println!("{value}"),
                    Err(e) => eprintln!("{e}"),
                }
                continue;
            }
        }
        show(m, &history);
    }
}

fn show(m: &Model, history: &[Taken]) {
    let fields = report::changes(m, None, &history.last().unwrap().state);
    println!("State {}: {}", history.len() - 1, fields.join(", "));
    for rule in walk::broken(m, history) {
        println!("Broken: {rule}");
    }
}

fn evaluate(
    source: &str,
    load: &LoadFn,
    m: &Model,
    history: &[Taken],
    text: &str,
) -> Result<String, String> {
    let (expr, models) = Expressions::add(source, Some(load), &[text.into()], None)?;
    let [compiled] = models.as_slice() else {
        return Err("Expected one model.".into());
    };
    if !compiled.syms.names().starts_with(m.syms.names()) {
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
