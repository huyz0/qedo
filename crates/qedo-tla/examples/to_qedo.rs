//! `to_qedo FOLDERS CFG [MODULE]`: writes a model for Qedo. The arguments are as in `flat`.

#[path = "../tests/support/parts.rs"]
mod parts;

use qedo_tla::flat::{FlatBody, Spec};
use qedo_tla::names::{resolve, File, Term, TermKind};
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
    };
    let spec = match qedo_tla::flat::flatten(root, modules, &config, &file) {
        Ok(spec) => spec,
        Err(problem) => fail(&problem.render()),
    };
    let (starts, steps) = parts::parts(&spec);
    // `EACH=FOLDER` writes a model for each variable alone, whose start is `x = value`.
    if let Ok(folder) = env::var("EACH") {
        for part in items(&spec, &starts) {
            let text =
                match qedo_tla::to_qedo::write(&spec, &name, std::slice::from_ref(&part), &[]) {
                    Ok(text) => text,
                    Err(problem) => problem.render(),
                };
            let TermKind::Op(_, args) = &*part.term.kind else {
                continue;
            };
            let TermKind::Symbol(id, _) = &*args[0].kind else {
                continue;
            };
            let path = Path::new(&folder).join(&spec.symbols[id.at()].name);
            fs::write(path.with_extension("qed"), text).unwrap();
        }
        return;
    }
    match qedo_tla::to_qedo::write(&spec, &name, &starts, &steps) {
        Ok(text) => print!("{text}"),
        Err(problem) => fail(&problem.render()),
    }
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
