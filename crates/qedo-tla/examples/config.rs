//! Prints `.cfg` files in the form that `tests/sany/Config.java` prints for TLC:
//! `config FILE …`, or `config --errors FILE …` to see also the error messages.

#[path = "../tests/support/config.rs"]
mod config;

fn main() {
    let mut files: Vec<String> = std::env::args().skip(1).collect();
    let errors = files.first().is_some_and(|arg| arg == "--errors");
    if errors {
        files.remove(0);
    }
    for file in files {
        let bytes = std::fs::read(&file).unwrap_or_else(|e| panic!("{file}: {e}"));
        let src = String::from_utf8_lossy(&bytes);
        println!("=== {file}");
        match qedo_tla::cfg::parse(&src) {
            Ok(config) => print!("{}", self::config::print(&config)),
            Err(error) if errors => println!("{}", error.render(&src)),
            Err(_) => println!("refused"),
        }
    }
}
