//! `to_qedo FOLDERS CFG [MODULE]`: writes a model for Qedo. The arguments are as in `flat`.

#[path = "../tests/support/parts.rs"]
mod parts;

use qedo_tla::flat::{FlatBody, Spec};
use qedo_tla::names::{resolve, File, Problem, Term, TermKind};
use qedo_tla::steps;
use qedo_tla::time::Time;
use qedo_tla::types::Part;
use std::path::Path;
use std::{env, fs, process};

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let path = Path::new(&args[1]);
    let mut folders = vec![path.parent().unwrap()];
    folders.extend(args[0].split(':').map(Path::new));
    let module = args.get(2).cloned();
    let root = module.unwrap_or_else(|| path.file_stem().unwrap().to_str().unwrap().to_string());
    let find = |name: &str| {
        let file = format!("{name}.tla");
        let read = |folder: &&Path| fs::read(folder.join(&file)).ok();
        let bytes = folders.iter().find_map(read)?;
        Some(String::from_utf8_lossy(&bytes).replace("\r\n", "\n"))
    };
    let text = fs::read_to_string(path).unwrap().replace("\r\n", "\n");
    let name = root.clone();
    let config = match qedo_tla::cfg::parse(&text) {
        Ok(config) => config,
        Err(error) => fail(&error.render(&text)),
    };
    let (root, modules) = match resolve(&root, &find) {
        Ok(found) => found,
        Err(problem) => fail(&problem.render()),
    };
    let file = File {
        name: path.file_name().unwrap().to_str().unwrap().to_string(),
        text: text.into(),
        as_written: None,
    };
    let mut spec = match qedo_tla::flat::flatten(root, modules, &config, &file) {
        Ok(spec) => spec,
        Err(problem) => fail(&problem.render()),
    };
    // `EACH=FOLDER` writes a model for each variable alone, whose start is `x = value`.
    if let Ok(folder) = env::var("EACH") {
        let (starts, _) = parts::parts(&spec);
        for Part { file, term } in items(&spec, &starts) {
            let TermKind::Op(_, args) = &*term.kind else {
                continue;
            };
            let TermKind::Symbol(id, _) = &*args[0].kind else {
                continue;
            };
            let path = Path::new(&folder).join(&spec.symbols[id.at()].name);
            // The model has only this one.
            spec.variables = vec![*id];
            let part = Part { file, term };
            let time = Time {
                init: vec![part],
                next: None,
                promises: Vec::new(),
                assumed: Vec::new(),
                properties: Vec::new(),
                notes: Vec::new(),
            };
            let text = starts_and_steps(&mut spec, &name, &time);
            let text = text.unwrap_or_else(|problem| problem.render());
            fs::write(path.with_extension("qed"), text).unwrap();
        }
        return;
    }
    match model(&mut spec, &name) {
        Ok(text) => print!("{text}"),
        Err(problem) => fail(&problem.render()),
    }
}

/// The whole model.
fn model(spec: &mut Spec, name: &str) -> Result<String, Problem> {
    let time = qedo_tla::time::read(spec)?;
    starts_and_steps(spec, name, &time)
}

fn starts_and_steps(spec: &mut Spec, name: &str, time: &Time) -> Result<String, Problem> {
    let starts = match &time.init[..] {
        [] => Vec::new(),
        init => steps::starts(spec, init)?,
    };
    let steps = match &time.next {
        Some(next) => steps::plain(spec, &next.action)?,
        None => Vec::new(),
    };
    let enabled = qedo_tla::enabled::find(spec, &starts, &steps, time);
    qedo_tla::to_qedo::write(spec, name, &starts, &steps, time, &enabled)
}

/// The parts of `/\` in the start.
fn items(spec: &Spec, starts: &[Part]) -> Vec<Part> {
    let mut waiting = starts.to_vec();
    let mut all = Vec::new();
    while let Some(part) = waiting.pop() {
        let inside = |term: &Term| Part {
            file: part.file,
            term: term.clone(),
        };
        match &*part.term.kind {
            TermKind::List { and: true, items } => waiting.extend(items.iter().map(inside)),
            TermKind::Op(op, args) if op.name == "/\\" => {
                waiting.extend(args.iter().map(inside));
            }
            TermKind::Use { def, args, .. } if args.is_empty() => {
                let def = &spec.defs[def.at()];
                if let (FlatBody::Term(term), Some(place)) = (&def.body, def.place) {
                    waiting.push(Part {
                        file: place.file,
                        term: term.clone(),
                    });
                }
            }
            _ => all.push(part),
        }
    }
    all
}

fn fail(message: &str) -> ! {
    println!("{message}");
    process::exit(1);
}
