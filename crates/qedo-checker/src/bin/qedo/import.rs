//! `qedo import --tla`: writes a TLA+ model as a model for Qedo.

use super::{parse_args, usage};
use qedo_tla::import::import_with_data;
use qedo_tla::names::{File, Problem};
use serde_json::{json, Value};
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

fn diagnostic(problem: &Problem) -> Value {
    let d = &problem.diagnostic;
    let (line, column) =
        qedo_core::LineIndex::new(&problem.text).line_col(&problem.text, d.span.start);
    let severity = match d.severity {
        qedo_core::diagnostic::Severity::Error => "error",
        qedo_core::diagnostic::Severity::Warning => "warning",
    };
    json!({"severity":severity,"file":problem.file,"line":line,"column":column,"message":d.message,"help":d.help})
}

fn failure(kind: &str, diagnostic: Value, missing: &[String]) -> ExitCode {
    println!(
        "{}",
        json!({"version":1,"status":"error","fidelity":kind,"diagnostics":[diagnostic],"missing":missing})
    );
    ExitCode::from(2)
}

pub(super) fn run(rest: &[String]) -> ExitCode {
    let options = ["--config", "--modules", "--out"];
    let Some(args) = parse_args(rest, &["--tla", "--json"], &options) else {
        return usage();
    };
    let ([path], true) = (args.files.as_slice(), args.flag("--tla")) else {
        return usage();
    };
    let structured = args.flag("--json");
    let fail = |message: &str| {
        if structured {
            return failure(
                "input_error",
                json!({"severity":"error","message":message}),
                &[],
            );
        }
        eprintln!("ERROR {message}");
        ExitCode::from(2)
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
    let locate = |mut problem: Problem| {
        let name = problem.file.strip_suffix(".tla");
        if let Some(file) = name.and_then(place) {
            problem.file = file.display().to_string();
        }
        problem
    };
    let model = match found {
        Ok(model) => model,
        Err(failed) => {
            let problem = locate(failed.problem);
            if structured {
                return failure("unsupported", diagnostic(&problem), &failed.missing);
            }
            eprintln!("{}", problem.render());
            if !failed.missing.is_empty() {
                let names = failed.missing.join(".tla, ");
                eprintln!("Missing: {names}.tla. Name their folder with `--modules`");
            }
            return ExitCode::from(2);
        }
    };
    let notes = model.notes.into_iter().map(locate).collect::<Vec<_>>();
    if !structured {
        for note in &notes {
            eprintln!("{}", note.render());
        }
    }
    if let Some(out) = out {
        if let Err(e) = fs::write(out, &model.text) {
            return fail(&format!("cannot write {}: {e}", out.display()));
        }
    }
    if structured {
        let fidelity = model
            .effects
            .iter()
            .map(|&effect| match effect {
                "random_element" => (3, "sampled"),
                "state_constraint" | "action_constraint" => (1, "bounded"),
                _ => (2, "abstracted"),
            })
            .max()
            .unwrap_or((0, "exact"))
            .1;
        let diagnostics = notes.iter().map(diagnostic).collect::<Vec<_>>();
        println!(
            "{}",
            json!({"version":1,"status":"imported","fidelity":fidelity,"effects":model.effects,
            "diagnostics":diagnostics,"output":out,"model":out.is_none().then_some(model.text),
            "scope":"Translation only. Qedo checks integer states within 32-bit bounds. TLC verdict equivalence has not been established."})
        );
    } else if let Some(out) = out {
        println!("{}", out.display());
    } else {
        print!("{}", model.text);
    }
    ExitCode::SUCCESS
}
