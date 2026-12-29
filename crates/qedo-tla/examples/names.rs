//! Prints what each name means in the modules that a module uses, in the form that
//! `tests/sany/Names.java` prints for SANY: `names FOLDER FILE …`, where FOLDER has more modules,
//! or `names --errors FOLDER FILE …` to see also the error messages.

#[path = "../tests/support/names.rs"]
mod print;

use std::path::Path;

fn main() {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let errors = args.first().is_some_and(|arg| arg == "--errors");
    if errors {
        args.remove(0);
    }
    let more = args.remove(0);
    for file in args {
        println!("=== {file}");
        let path = Path::new(&file);
        let folders = [path.parent().unwrap_or(Path::new("")), Path::new(&more)];
        let find = |name: &str| {
            let read = |folder: &&Path| std::fs::read(folder.join(format!("{name}.tla"))).ok();
            let bytes = folders.iter().find_map(read)?;
            Some(String::from_utf8_lossy(&bytes).into_owned())
        };
        let root = path.file_stem().unwrap_or_default().to_string_lossy();
        match qedo_tla::names::resolve_as_written(&root, &find) {
            Ok((_, modules)) => print!("{}", print::print(&modules)),
            Err(problem) if errors => println!("{}", problem.render()),
            Err(_) => println!("refused"),
        }
    }
}
