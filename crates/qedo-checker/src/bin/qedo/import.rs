//! `qedo import --tla`: writes a TLA+ model as a model for Qedo.

use super::{parse_args, usage};
use qedo_tla::import::import;
use qedo_tla::names::File;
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
    let beside = path.with_extension("cfg");
    let config = args.value("--config").map_or(&*beside, Path::new);
    let text = match read(config) {
        Ok(text) => text,
        Err(_) if args.value("--config").is_none() && !config.exists() => {
            let config = config.display();
            return fail(&format!(
                "there is no {config}, which says what TLC has to check. Name the file with \
                 `--config`"
            ));
        }
        Err(why) => return fail(&why),
    };
    let config = File {
        name: config
            .file_name()
            .map_or_else(String::new, |name| name.to_string_lossy().into()),
        text: text.into(),
        as_written: None,
    };
    let own = path.parent().unwrap_or(Path::new("")).to_path_buf();
    let mut folders = vec![own];
    folders.extend(args.all("--modules").into_iter().map(PathBuf::from));
    let unreadable = RefCell::new(None);
    let find = |name: &str| {
        let files = folders
            .iter()
            .map(|folder| folder.join(format!("{name}.tla")));
        let file = files.into_iter().find(|file| file.exists())?;
        let text = read(&file);
        text.map_err(|why| unreadable.borrow_mut().get_or_insert(why).clone())
            .ok()
    };
    if find(root).is_none() && unreadable.borrow().is_none() {
        return fail(&format!("there is no {}", path.display()));
    }
    let found = import(root, config, &find);
    if let Some(why) = &*unreadable.borrow() {
        return fail(why);
    }
    let model = match found {
        Ok(model) => model,
        Err(failed) => {
            eprintln!("{}", failed.problem.render());
            if !failed.missing.is_empty() {
                let names = failed.missing.join(".tla, ");
                eprintln!("Missing: {names}.tla. Name their folder with `--modules`");
            }
            return ExitCode::from(2);
        }
    };
    for note in &model.notes {
        eprintln!("{}", note.render());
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
