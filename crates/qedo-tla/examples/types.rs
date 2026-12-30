//! `types FOLDERS CFG [MODULE [DUMP]]`: writes the type of each variable, and each value in the
//! states that TLC wrote to `DUMP` that is not in it. The arguments are as in `flat`.

#[path = "../tests/support/parts.rs"]
mod parts;

#[path = "../tests/support/dump.rs"]
mod dump;

use qedo_tla::names::{resolve, File};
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
    let spec = match qedo_tla::flat::flatten(root, modules, &config, &file) {
        Ok(spec) => spec,
        Err(problem) => fail(&problem.render()),
    };
    let start = std::time::Instant::now();
    let (starts, steps) = parts::parts(&spec);
    match qedo_tla::types::find(&spec, &starts, &steps) {
        Ok(types) => {
            let mut states = args
                .get(3)
                .map(|path| dump::values(&fs::read_to_string(path).unwrap()));
            for id in &spec.variables {
                let (name, found) = (&spec.symbols[id.at()].name, types.variables[id]);
                println!("{name} : {}", types.kinds.show(found));
                let values = states.as_mut().and_then(|all| all.remove(&**name));
                let mut values = values.into_iter().flatten();
                if let Some(value) = values.find(|value| !dump::is_in(&types.kinds, found, value)) {
                    println!("NOT IN TYPE {value}");
                }
            }
        }
        Err(problem) => fail(&problem.render()),
    }
    eprintln!("time {:?}", start.elapsed());
}

fn fail(message: &str) -> ! {
    println!("{message}");
    process::exit(1);
}
