//! `qedo import --tla`: writes a TLA+ model as a model for Qedo.

use super::{parse_args, usage};
use qedo_tla::import::import_with_data;
use qedo_tla::names::{File, Problem};
use std::cell::RefCell;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

/// The text of a file, with the ends of lines that the importer knows.
fn read(path: &Path) -> Result<String, String> {
    let text = fs::read(path).map_err(|e| e.to_string()).and_then(|bytes| {
        String::from_utf8(bytes).map_err(|_| "it is not UTF-8. Save it in that form".to_string())
    });
    let text = text.map_err(|why| format!("cannot read {}: {why}", path.display()))?;
    let text = text.strip_prefix('\u{feff}').unwrap_or(&text);
    Ok(text.replace("\r\n", "\n"))
}

fn fail(message: &str) -> ExitCode {
    eprintln!("ERROR {message}");
    ExitCode::from(2)
}

pub(super) fn run(rest: &[String]) -> ExitCode {
    let options = ["--config", "--modules", "--out"];
    let Some(args) = parse_args(rest, &["--tla"], &options) else {
        return usage();
    };
    let ([path], true) = (args.files.as_slice(), args.flag("--tla")) else {
        return usage();
    };
    let path = Path::new(path);
    let is = |path: &Path, ending: &str| path.extension().is_some_and(|own| own == ending);
    let root = path.file_stem().and_then(|name| name.to_str());
    let (Some(root), true) = (root, is(path, "tla")) else {
        return fail("the model has to be a file that ends with `.tla`");
    };
    let out = args.value("--out").map(Path::new);
    // Else a slip could write over the TLA+ model.
    if out.is_some_and(|out| !is(out, "qed")) {
        return fail("the file for `--out` has to end with `.qed`");
    }
    let mut folders = vec![path.parent().unwrap_or(Path::new("")).to_path_buf()];
    folders.extend(args.all("--modules").into_iter().map(PathBuf::from));
    if let Some(folder) = folders[1..].iter().find(|folder| !folder.is_dir()) {
        return fail(&format!("there is no folder {}", folder.display()));
    }
    let model = match read(path) {
        Ok(model) => model,
        Err(why) => return fail(&why),
    };
    let config = match args.value("--config") {
        Some(config) => PathBuf::from(config),
        None => path.with_extension("cfg"),
    };
    if !config.exists() {
        return fail(&format!(
            "there is no {}, which says what TLC has to check. Name the file with `--config`",
            config.display()
        ));
    }
    let settings = match read(&config) {
        Ok(settings) => settings,
        Err(why) => return fail(&why),
    };
    let settings = File {
        name: config.display().to_string(),
        text: settings.into(),
        as_written: None,
    };
    let place = |name: &str| {
        let mut files = folders
            .iter()
            .map(|folder| folder.join(format!("{name}.tla")));
        files.find(|file| file.exists())
    };
    let unreadable = RefCell::new(None);
    let find = |name: &str| {
        if name == root {
            return Some(model.clone());
        }
        let text = read(&place(name)?);
        text.map_err(|why| unreadable.borrow_mut().get_or_insert(why).clone())
            .ok()
    };
    // A module can only request its own sibling data file.
    let data = |name: &str| {
        let file = path.with_extension("ndjson");
        if file.file_name()? != Path::new(name).file_name()? || file.is_symlink() {
            return None;
        }
        read(&file).ok()
    };
    let found = import_with_data(root, settings, &find, &data);
    if let Some(why) = &*unreadable.borrow() {
        return fail(why);
    }
    // With the folder, as there can be several.
    let render = |mut problem: Problem| {
        let name = problem.file.strip_suffix(".tla");
        if let Some(file) = name.and_then(place) {
            problem.file = file.display().to_string();
        }
        problem.render()
    };
    let model = match found {
        Ok(model) => model,
        Err(failed) => {
            eprintln!("{}", render(failed.problem));
            if !failed.missing.is_empty() {
                let names = failed.missing.join(".tla, ");
                eprintln!("Missing: {names}.tla. Name their folder with `--modules`");
            }
            return ExitCode::from(2);
        }
    };
    for note in model.notes {
        eprintln!("{}", render(note));
    }
    let Some(out) = out else {
        print!("{}", model.text);
        return ExitCode::SUCCESS;
    };
    match fs::write(out, &model.text) {
        Ok(()) => {
            println!("{}", out.display());
            ExitCode::SUCCESS
        }
        Err(e) => fail(&format!("cannot write {}: {e}", out.display())),
    }
}
