//! `qedo links`: for each model of a folder, what it reads and which code belongs
//! to it, as JSON for other tools. A mistake in one model hides none of the others.
use super::{attach, models, parse_args, usage, ExitCode};
use qedo_checker::conform::{
    native,
    sources::{Disk, Sources},
};
use qedo_core::{
    ast::{ItemKind, Model},
    diagnostic::Severity,
};
use serde_json::{json, Value};
use std::{
    cell::RefCell,
    collections::BTreeMap,
    fs,
    hash::{DefaultHasher, Hash, Hasher},
    path::{Path, PathBuf},
};

/// Changes when a reader of the format would have to change.
const VERSION: u32 = 1;

/// Where files may be, and what their paths in the report start at.
struct Places {
    base: PathBuf,
    /// Whether nothing outside of `base` may be read.
    closed: bool,
}

impl Places {
    fn new(within: Option<&str>) -> Result<Self, String> {
        let base = within.unwrap_or(".");
        let folder = Path::new(base).canonicalize();
        let base = folder
            .and_then(|folder| folder.read_dir().map(|_| folder))
            .map_err(|e| format!("{base}: {e}"))?;
        let closed = within.is_some();
        Ok(Self { base, closed })
    }

    /// The text of a file. An error never quotes it.
    fn read(&self, path: &Path) -> Result<(PathBuf, String), String> {
        let real = path.canonicalize().map_err(|e| e.to_string())?;
        if self.closed && !real.starts_with(&self.base) {
            return Err("it is outside of the folder of `--within`".into());
        }
        // A pipe would never end.
        if !real.is_file() {
            return Err("it is not a file".into());
        }
        let text = fs::read_to_string(&real).map_err(|e| e.to_string())?;
        Ok((real, text))
    }

    /// The path of a file in the report, not where it leads to if it is a link.
    fn place(path: &Path) -> PathBuf {
        let folder = path.parent().filter(|dir| !dir.as_os_str().is_empty());
        let folder = folder.unwrap_or(Path::new(".")).canonicalize();
        match (folder, path.file_name()) {
            (Ok(folder), Some(name)) => folder.join(name),
            _ => path.to_owned(),
        }
    }

    /// A message whose paths start at the base too.
    fn tidy(&self, message: &str) -> String {
        let base = self.base.join("");
        message.replace(&*base.to_string_lossy(), "")
    }

    /// `path` from the base, with `/` on every system.
    fn show(&self, path: &Path) -> String {
        let path = path.strip_prefix(&self.base).unwrap_or(path);
        path.display()
            .to_string()
            .replace(std::path::MAIN_SEPARATOR, "/")
    }
}

/// The files with models: those named, and all in the folders that are named.
fn files(inputs: &[String]) -> Result<Vec<PathBuf>, String> {
    let mut files = vec![];
    for input in inputs {
        let path = Path::new(input);
        if !path.is_dir() {
            files.push(path.to_owned());
            continue;
        }
        let mut all = Disk.list(path)?;
        all.retain(|file| file.extension().is_some_and(|ext| ext == "qed"));
        all.sort();
        files.extend(all);
    }
    let mut seen = std::collections::BTreeSet::new();
    files.retain(|file| seen.insert(file.canonicalize().unwrap_or_else(|_| file.clone())));
    Ok(files)
}

/// The models of one file.
fn models_in(places: &Places, path: &Path) -> Result<Vec<Value>, String> {
    let (_, source) = places.read(path)?;
    let path = &Places::place(path);
    let sections = models::sections(&source);
    if sections.is_empty() {
        return Ok(vec![model(places, path, &source, 0..source.len(), None)]);
    }
    let several = sections.len() > 1;
    let all = sections.into_iter().map(|section| {
        let line = models::line_of(&source, section.header);
        let mut report = model(places, path, &source, section.range.clone(), Some(line));
        if several {
            report["text"] = source[section.range].into();
        }
        report
    });
    Ok(all.collect())
}

fn model(
    places: &Places,
    path: &Path,
    source: &str,
    range: std::ops::Range<usize>,
    header: Option<usize>,
) -> Value {
    let above = models::line_of(source, range.start) - 1;
    let text = &source[range];
    // What `use` and `refines` name, which other files can name too.
    let read = RefCell::new(BTreeMap::<PathBuf, String>::new());
    let blocked = RefCell::new(vec![]);
    let folder = path.parent().unwrap_or(Path::new(""));
    let load = |name: &str| match places.read(&folder.join(name)) {
        Ok((real, text)) => {
            read.borrow_mut().insert(real, text.clone());
            Ok(text)
        }
        Err(why) => {
            blocked
                .borrow_mut()
                .push(format!("cannot read {name}: {why}"));
            Err(why)
        }
    };
    let own = qedo_core::parse(text).model;
    let whole = qedo_core::refine::parse(text, Some(&load));
    let mut errors = blocked.take();
    // The messages about these files would say it again.
    if errors.is_empty() {
        let wrong = whole.diagnostics.iter();
        let wrong = wrong.filter(|d| d.severity == Severity::Error);
        errors.extend(wrong.map(|d| {
            let line = models::line_of(text, d.span.start as usize) + above;
            format!("line {line}: {}", d.message)
        }));
    }
    let read = read.into_inner();
    let mut digest = DefaultHasher::new();
    text.hash(&mut digest);
    // Without the paths, so that a model can move with its modules.
    let mut texts: Vec<_> = read.values().collect();
    texts.sort();
    texts.hash(&mut digest);

    let link = kind(&own, text);
    let mut actions = vec![];
    let mut plan = native::Bindings::default();
    if errors.is_empty() && link == Some("annotations") {
        match bound(places, path, text, &own, &whole.model) {
            Ok((bindings, results)) => {
                plan = bindings;
                let line = |offset: u32| models::line_of(text, offset as usize) + above;
                actions = results
                    .into_iter()
                    .map(|(name, found)| action(places, &plan, line, name, found))
                    .collect();
            }
            Err(e) => errors.push(places.tidy(&e)),
        }
    }
    if let (Some("mapping"), Err(e)) = (link, attach::header(text)) {
        errors.push(e);
    }
    let name = own.items.iter().find_map(|item| match &item.kind {
        ItemKind::Model(name) => Some(name.value.as_str()),
        _ => None,
    });
    let reads: Vec<_> = read.keys().map(|file| places.show(file)).collect();
    json!({
        "name": name, "file": places.show(path), "line": header.unwrap_or(1),
        "digest": format!("{:016x}", digest.finish()), "reads": reads,
        "link": link, "actions": actions, "fields": plan.fields, "ignored": plan.ignored,
        "errors": errors,
    })
}

/// How the model says which code belongs to it.
fn kind(model: &Model, text: &str) -> Option<&'static str> {
    let mut tags = model.annotations.values().flatten();
    let names_url = |tag: &qedo_core::ast::Annotation| {
        let mut keys = tag.args.iter().filter_map(|(key, _)| key.as_ref());
        tag.name.name == "location" && keys.any(|key| key.name == "url")
    };
    if model.annotations.is_empty() {
        // A broken one is there too.
        let mapped = !matches!(attach::header(text), Ok(None));
        return mapped.then_some("mapping");
    }
    Some(match tags.any(names_url) {
        true => "service",
        false => "annotations",
    })
}

type Found = Vec<(String, Result<(), String>)>;

/// What the annotations name, and whether each action has its method.
fn bound(
    places: &Places,
    path: &Path,
    text: &str,
    own: &Model,
    whole: &Model,
) -> Result<(native::Bindings, Found), String> {
    if attach::header(text)?.is_some() {
        return Err("cannot combine native annotations with legacy attachments".into());
    }
    // Only a right model has a binding.
    qedo_checker::compile::compile(text, whole).map_err(|errors| {
        let first = errors.first().map_or("", |e| e.message.as_str());
        format!("the model has a mistake: {first}")
    })?;
    let within = places.closed.then_some(places.base.as_path());
    let mut plan = native::bindings_in(&Disk, path, own, Some(whole), within)?;
    let found = plan.resolve_each(&Disk);
    Ok((plan, found))
}

fn action(
    places: &Places,
    plan: &native::Bindings,
    line: impl Fn(u32) -> usize,
    name: String,
    found: Result<(), String>,
) -> Value {
    let target = &plan.actions[&name];
    let mut report = json!({"name": name, "line": line(target.offset)});
    match (found, target.files.first(), target.definition) {
        (Ok(()), Some(file), Some(offset)) => {
            let code = fs::read_to_string(file).unwrap_or_default();
            report["code"] = json!({
                "file": places.show(file), "line": models::line_of(&code, offset),
                "type": target.host, "method": target.method,
            });
        }
        (found, ..) => {
            let why = found.err().unwrap_or_default();
            report["error"] = places.tidy(&why).into();
        }
    }
    report
}

pub(super) fn run(rest: &[String]) -> ExitCode {
    let Some(args) = parse_args(rest, &[], &["--within"]) else {
        return usage();
    };
    if args.files.is_empty() {
        return usage();
    }
    let found =
        Places::new(args.value("--within")).and_then(|places| Ok((files(&args.files)?, places)));
    let (files, places) = match found {
        Ok(found) => found,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::from(2);
        }
    };
    let (mut models, mut errors) = (vec![], vec![]);
    for file in &files {
        match models_in(&places, file) {
            Ok(found) => models.extend(found),
            Err(message) => {
                let shown = places.show(&Places::place(file));
                errors.push(json!({"file": shown, "message": message}));
            }
        }
    }
    println!(
        "{}",
        json!({"version": VERSION, "models": models, "errors": errors})
    );
    ExitCode::SUCCESS
}
