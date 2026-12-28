//! `flat FOLDERS CFG OUT [MODULE]`: writes the flat model as one module to `OUT/Flat.tla` and
//! `OUT/Flat.cfg`, and the level of each definition to `OUT/levels`. The modules are next to the
//! `.cfg` file or in one of `FOLDERS`, with `:` between them. The main one has the name of the
//! `.cfg` file if there is no `MODULE`.

#[path = "../tests/support/flat.rs"]
mod flat;

use qedo_tla::names::{resolve, File};
use std::path::Path;
use std::{env, fs, process};

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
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
        Ok(spec) => {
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
