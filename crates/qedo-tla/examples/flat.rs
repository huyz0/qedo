//! `flat [--time | --branches | --steps] FOLDERS CFG OUT [MODULE]`: writes the flat model as one module to
//! `OUT/Flat.tla` and `OUT/Flat.cfg`, and the level of each definition to `OUT/levels`. The modules
//! are next to the `.cfg` file or in one of `FOLDERS`, with `:` between them. The main one has the
//! name of the `.cfg` file if there is no `MODULE`.
//!
//! With `--time`, the specification and the properties are taken apart first, and each part of a
//! property is one of its own. With `--branches`, so are the steps and the actions of the
//! promises. With `--steps`, the branches of the steps are plain.

#[path = "../tests/support/branches.rs"]
mod branches;
#[path = "../tests/support/flat.rs"]
mod flat;
#[path = "../tests/support/steps.rs"]
mod steps;
#[path = "../tests/support/time.rs"]
mod time;

use qedo_tla::branches::{split, Item};
use qedo_tla::flat::Spec;
use qedo_tla::names::{resolve, File};
use qedo_tla::time::{Kind, Time};
use std::path::Path;
use std::{env, fs, process};

fn main() {
    let mut args: Vec<String> = env::args().skip(1).collect();
    let with_branches = args[0] == "--branches";
    let with_steps = args[0] == "--steps";
    let with_time = args[0] == "--time" || with_branches || with_steps;
    if with_time {
        args.remove(0);
    }
    let (path, out) = (Path::new(&args[1]), Path::new(&args[2]));
    let mut folders = vec![path.parent().unwrap()];
    folders.extend(args[0].split(':').map(Path::new));
    let module = args.get(3).cloned();
    let root = module.unwrap_or_else(|| path.file_stem().unwrap().to_str().unwrap().to_string());
    let find = |name: &str| {
        let file = format!("{name}.tla");
        let read = |folder: &&Path| fs::read(folder.join(&file)).ok();
        let bytes = folders.iter().find_map(read)?;
        Some(String::from_utf8_lossy(&bytes).replace("\r\n", "\n"))
    };
    let text = fs::read_to_string(path).unwrap().replace("\r\n", "\n");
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
    match qedo_tla::flat::flatten(root, modules, &config, &file) {
        Ok(mut spec) => {
            if with_time {
                let mut time = match qedo_tla::time::read(&mut spec) {
                    Ok(time) => time,
                    Err(problem) => fail(&problem.render()),
                };
                println!("{}", summary(&time));
                if with_branches {
                    show_branches(&mut spec, &time);
                    if let Err(problem) = branches::rebuild(&mut spec, &mut time) {
                        fail(&problem.render());
                    }
                }
                if with_steps {
                    if let Err(problem) = steps::rebuild(&mut spec, &mut time) {
                        fail(&problem.render());
                    }
                }
                for note in &time.notes {
                    println!("{}", note.render());
                }
                spec = time::rebuild(spec, &time);
            }
            let (module, config) = flat::print(&spec);
            fs::create_dir_all(out).unwrap();
            fs::write(out.join("Flat.tla"), module).unwrap();
            fs::write(out.join("Flat.cfg"), config).unwrap();
            let levels = spec.defs.iter().map(|def| {
                let file = def.place.map(|place| &*spec.files[place.file.at()].name);
                format!("{} {} {}\n", file.unwrap_or("-"), def.name, def.level as u8)
            });
            fs::write(out.join("levels"), levels.collect::<String>()).unwrap();
            for note in &spec.notes {
                println!("{}", note.render());
            }
        }
        Err(problem) => fail(&problem.render()),
    }
}

fn fail(message: &str) -> ! {
    println!("{message}");
    process::exit(1);
}

/// The definitions on the way to each branch of the steps.
fn show_branches(spec: &mut Spec, time: &Time) {
    let Some(next) = &time.next else {
        return;
    };
    let branches = match split(spec, &next.action) {
        Ok(branches) => branches,
        Err(problem) => fail(&problem.render()),
    };
    for branch in branches {
        let names = branch.path.iter().map(|call| {
            let name = &spec.defs[call.def.at()].name;
            format!("{name}/{}", call.args.len())
        });
        let kinds = branch.items.iter().map(|item| match item {
            Item::Some(_) => 'E',
            Item::Part(_) => '.',
            Item::Fail(_) => '!',
        });
        println!(
            "  {} {}",
            names.collect::<Vec<_>>().join(" "),
            kinds.collect::<String>()
        );
    }
}

/// How many there are of each part.
fn summary(time: &Time) -> String {
    let kinds = time.properties.iter().map(|property| match property.kind {
        Kind::Start(_) => "start",
        Kind::Always(_) => "always",
        Kind::Steps(_) => "steps",
        Kind::Time(_) => "time",
    });
    format!(
        "init {}, promises {}, assumed {}, properties: {}",
        time.init.len(),
        time.promises.len(),
        time.assumed.len(),
        kinds.collect::<Vec<_>>().join(" ")
    )
}
