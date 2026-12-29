//! `flat [--time] FOLDERS CFG OUT [MODULE]`: writes the flat model as one module to `OUT/Flat.tla`
//! and `OUT/Flat.cfg`, and the level of each definition to `OUT/levels`. The modules are next to the
//! `.cfg` file or in one of `FOLDERS`, with `:` between them. The main one has the name of the
//! `.cfg` file if there is no `MODULE`.
//!
//! With `--time`, the specification and the properties are taken apart first, and each part of a
//! property is one of its own.

#[path = "../tests/support/flat.rs"]
mod flat;
#[path = "../tests/support/time.rs"]
mod time;

use qedo_tla::names::{resolve, File};
use qedo_tla::time::{Kind, Time};
use std::path::Path;
use std::{env, fs, process};

fn main() {
    let mut args: Vec<String> = env::args().skip(1).collect();
    let with_time = args[0] == "--time";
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
    };
    match qedo_tla::flat::flatten(root, modules, &config, &file) {
        Ok(mut spec) => {
            if with_time {
                let time = match qedo_tla::time::read(&mut spec) {
                    Ok(time) => time,
                    Err(problem) => fail(&problem.render()),
                };
                println!("{}", summary(&time));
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
