//! `qedo links`: for each model of a folder, what it reads and which code belongs
//! to it, as JSON for other tools. A mistake in one model hides none of the others.
use super::{attach, models, parse_args, usage, ExitCode};
use qedo_checker::conform::{native, sources::Disk};
use qedo_core::{ast::Model, diagnostic::Severity};
use serde_json::{json, Value};
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
    fs,
    hash::{DefaultHasher, Hash, Hasher},
    io::Read as _,
    path::{Component, Path, PathBuf},
};

#[path = "links/comments.rs"]
mod comments;
#[path = "links/mapping.rs"]
mod mapping;
use mapping::{Candidate, Names};

/// Changes when a reader of the format would have to change.
const VERSION: u32 = 1;

/// A longer model file is not read.
const MOST_BYTES: u64 = 1 << 20;

/// The most files that a model may read, counting each time. Modules that use
/// each other twice at every level double it with each.
const MOST_READS: usize = 256;

/// The most links that a path may go through, as in Linux.
const MOST_LINKS: usize = 40;

/// Why a path leads nowhere.
enum Lost {
    Outside,
    Missing,
}

impl std::fmt::Display for Lost {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(match self {
            Lost::Outside => "it is not in the folder of `--within`",
            Lost::Missing => "it is not there",
        })
    }
}

/// Where files may be, and what their paths in the report start at.
struct Places {
    base: PathBuf,
    /// Whether nothing outside of `base` may be read.
    closed: bool,
    /// What was read of the code, which other models can name too.
    seen: RefCell<native::Seen>,
    /// Folders by how the report calls their files, as one can be there often.
    shown: RefCell<BTreeMap<PathBuf, String>>,
}

impl Places {
    fn new(within: Option<&str>) -> Result<Self, String> {
        let base = within.unwrap_or(".");
        let folder = Path::new(base).canonicalize();
        let base = folder
            .and_then(|folder| folder.read_dir().map(|_| folder))
            .map_err(|e| format!("{base}: {e}"))?;
        Ok(Self {
            base,
            closed: within.is_some(),
            seen: RefCell::default(),
            shown: RefCell::default(),
        })
    }

    /// Where a path from the command line leads to, if that may be read. Does not
    /// tell whether there is something outside: a link in the folder is followed as
    /// in [`Places::follow`].
    fn real(&self, path: &Path) -> Result<PathBuf, String> {
        if !self.closed {
            return path.canonicalize().map_err(|e| e.to_string());
        }
        // A `..` of the command line only shortens the path, wherever it leads.
        let mut plain = std::env::current_dir().map_err(|e| e.to_string())?;
        for part in path.components() {
            match part {
                Component::ParentDir => _ = plain.pop(),
                part => plain.push(part),
            }
        }
        // What comes before the folder is not from there.
        let mut start = PathBuf::new();
        let mut parts = plain.components();
        let mut found = None;
        while found.is_none() {
            let Some(part) = parts.next() else { break };
            start.push(part);
            let real = start.canonicalize().ok();
            found = real.filter(|real| real.starts_with(&self.base));
        }
        let real = found.and_then(|at| self.follow(&at, parts.as_path()).ok());
        real.ok_or_else(|| "it is not in the folder of `--within`".into())
    }

    /// Where a path that a file names from this folder leads to. It may not go
    /// through a folder outside, not even if it comes back: whether that works
    /// would tell what is there.
    fn follow(&self, folder: &Path, name: &Path) -> Result<PathBuf, Lost> {
        let mut at = folder.to_owned();
        let mut links = 0;
        // Those that come first are last.
        let mut rest = vec![];
        let mut go = |at: &mut PathBuf, rest: &mut Vec<PathBuf>, path: &Path| {
            let inside = path.strip_prefix(&self.base).ok();
            if inside.is_some() {
                *at = self.base.clone();
            }
            let parts = inside.unwrap_or(path).components();
            let parts = parts.filter(|part| *part != Component::CurDir);
            rest.extend(parts.rev().map(|part| PathBuf::from(part.as_os_str())));
            links += 1;
            links <= MOST_LINKS
        };
        go(&mut at, &mut rest, name);
        while let Some(part) = rest.pop() {
            match part.components().next() {
                Some(Component::ParentDir) => _ = at.pop(),
                _ => at.push(&part),
            }
            if self.closed && !at.starts_with(&self.base) {
                return Err(Lost::Outside);
            }
            let kind = at.symlink_metadata().map_err(|_| Lost::Missing)?;
            if kind.is_symlink() {
                let target = at.read_link().map_err(|_| Lost::Missing)?;
                at.pop();
                if !go(&mut at, &mut rest, &target) {
                    return Err(Lost::Missing);
                }
            }
        }
        Ok(at)
    }

    /// The text of a model file. An error never quotes it.
    fn read(&self, path: &Path) -> Result<String, String> {
        self.read_real(&self.real(path)?)
    }

    fn read_real(&self, real: &Path) -> Result<String, String> {
        // A pipe would never end.
        if !real.is_file() {
            return Err("it is not a file".into());
        }
        let mut text = String::new();
        let file = fs::File::open(real).map_err(|e| e.to_string())?;
        let read = file.take(MOST_BYTES + 1).read_to_string(&mut text);
        if text.len() as u64 > MOST_BYTES {
            return Err("it is longer than 1 MB".into());
        }
        read.map_err(|e| e.to_string())?;
        Ok(text)
    }

    /// A message whose paths start at the base too.
    fn tidy(&self, message: &str) -> String {
        match self.base.parent() {
            None => message.into(),
            Some(_) => message.replace(&*self.base.join("").to_string_lossy(), ""),
        }
    }

    /// `path` from the base, with `/` on every system. A link has its own path,
    /// not that of where it leads to.
    fn show(&self, path: &Path) -> String {
        let place = |path: &Path| {
            let placed = path.strip_prefix(&self.base).unwrap_or(path);
            let placed = placed.display().to_string();
            placed.replace(std::path::MAIN_SEPARATOR, "/")
        };
        let (folder, Some(name)) = (folder_of(path), path.file_name()) else {
            return place(path);
        };
        let mut shown = self.shown.borrow_mut();
        if !shown.contains_key(folder) {
            let real = self.real(folder).unwrap_or_else(|_| folder.to_owned());
            // So that the name can follow.
            shown.insert(folder.to_owned(), place(&real.join("x")));
        }
        let folder = shown[folder].strip_suffix('x').unwrap_or_default();
        format!("{folder}{}", name.to_string_lossy())
    }
}

fn folder_of(file: &Path) -> &Path {
    let folder = file.parent().filter(|dir| !dir.as_os_str().is_empty());
    folder.unwrap_or(Path::new("."))
}

/// What the command found, in the order of the files.
#[derive(Default)]
struct Report {
    models: Vec<Value>,
    errors: Vec<Value>,
}

impl Report {
    fn error(&mut self, places: &Places, path: &Path, message: &str) {
        self.errors
            .push(json!({"file": places.show(path), "message": message}));
    }
}

fn wanted(path: &Path) -> bool {
    path.extension().is_some_and(|ext| ext == "qed")
        || mapping::is_file(path)
        || comments::is_code(path)
}

/// The files with models or mappings: those named, and all in the folders that are named.
fn files(places: &Places, inputs: &[String], report: &mut Report) -> Vec<PathBuf> {
    let mut files = vec![];
    for input in inputs {
        let path = Path::new(input);
        // Before all else, as what follows depends on what is there.
        if let (true, Err(why)) = (places.closed, places.real(path)) {
            report.error(places, path, &why);
            continue;
        }
        if !path.is_dir() {
            files.push(path.to_owned());
            continue;
        }
        let mut all = vec![];
        let walked = Disk.walk(path, wanted, &mut |found| {
            match found {
                Ok(file) => all.push(file),
                Err((folder, _)) => report.error(places, &folder, "this folder cannot be read"),
            }
            Ok(())
        });
        debug_assert!(walked.is_ok());
        all.sort();
        files.extend(all);
    }
    let mut seen = BTreeSet::new();
    files.retain(|file| seen.insert(file.canonicalize().unwrap_or_else(|_| file.clone())));
    files
}

/// A model for the report, and what a mapping file can name in it.
type Told = (Value, Names);

/// The models of one file.
fn models_in(places: &Places, path: &Path) -> Result<Vec<Told>, String> {
    let source = places.read(path)?;
    let sections = models::sections(&source);
    if sections.is_empty() {
        return Ok(vec![model(places, path, &source, None, 1)]);
    }
    let several = sections.len() > 1;
    // From one to the next, as a file can have thousands.
    let (mut line, mut at) = (1, 0);
    let mut line_at = |offset: usize| {
        let between = &source[at..offset];
        line += models::line_of(between, between.len()) - 1;
        at = offset;
        line
    };
    let all = sections.into_iter().map(|section| {
        let first = line_at(section.range.start);
        let line = line_at(section.header);
        let text = &source[section.range];
        let (mut report, names) = model(places, path, text, Some(&section.name), first);
        report["line"] = line.into();
        if several {
            report["text"] = text.into();
            report["textLine"] = first.into();
        }
        (report, names)
    });
    Ok(all.collect())
}

/// What `use` and `refines` name.
#[derive(Default)]
struct Read {
    /// Each time by the name that the model has for it.
    texts: Vec<(String, String)>,
    files: BTreeSet<PathBuf>,
    bytes: u64,
    blocked: Option<String>,
}

impl Read {
    fn load(&mut self, places: &Places, folder: &Path, name: &str) -> Result<String, String> {
        // One reason is enough, and nothing is worth reading after it.
        if self.blocked.is_some() {
            return Err("an earlier file cannot be read".into());
        }
        let real = places.follow(folder, Path::new(name));
        let real = real.map_err(|e| e.to_string());
        let found = real.and_then(|real| {
            let text = places.read_real(&real)?;
            self.bytes += text.len() as u64;
            if self.texts.len() == MOST_READS || self.bytes > MOST_BYTES {
                return Err("the model reads too many files".into());
            }
            self.files.insert(real);
            self.texts.push((name.into(), text.clone()));
            Ok(text)
        });
        found.inspect_err(|why| self.blocked = Some(format!("cannot read {name}: {why}")))
    }
}

/// A model with this text, whose first line is line `first` of the file.
fn model(places: &Places, path: &Path, text: &str, name: Option<&str>, first: usize) -> Told {
    // A model can have thousands of actions.
    let ends: Vec<_> = text.match_indices('\n').map(|(at, _)| at).collect();
    let line = |offset: usize| ends.partition_point(|end| *end < offset) + first;
    let read = RefCell::new(Read::default());
    let folder = places.real(folder_of(path)).unwrap_or_default();
    let load = |name: &str| read.borrow_mut().load(places, &folder, name);
    let own = qedo_core::parse(text).model;
    let whole = qedo_core::refine::parse(text, Some(&load));
    let read = read.into_inner();
    // The messages about that file would say it again.
    let mut errors: Vec<_> = read.blocked.into_iter().collect();
    if errors.is_empty() {
        let wrong = whole.diagnostics.iter();
        let wrong = wrong.filter(|d| d.severity == Severity::Error);
        errors
            .extend(wrong.map(|d| format!("line {}: {}", line(d.span.start as usize), d.message)));
    }
    let mut digest = DefaultHasher::new();
    // Comments at the end can belong to another model that follows.
    content(text).hash(&mut digest);
    // With names from the model on, so that it can move with its modules.
    read.texts.hash(&mut digest);

    let link = kind(&own, text);
    let mut actions = vec![];
    let mut plan = native::Bindings::default();
    let mut unlinked = None;
    let names = Names::new(name.unwrap_or_default(), &own, &whole.model, &line);
    if errors.is_empty() && link == Some("annotations") {
        match bound(places, path, text, &own, &whole.model) {
            Ok((bindings, results)) => {
                plan = bindings;
                actions = results
                    .into_iter()
                    .map(|(name, found)| {
                        let target = &plan.actions[&name];
                        let line = line(target.offset as usize);
                        action(places, target, line, &name, found)
                    })
                    .collect();
            }
            Err(e) => unlinked = Some(places.tidy(&native::with_lines(&e, line))),
        }
    }
    if link == Some("mapping") {
        let found = match attach::header(text) {
            Ok(Some(config)) if errors.is_empty() => {
                mapping::mapped(places, &folder, &names, &config)
            }
            Ok(_) => Ok(Default::default()),
            Err(e) => Err(e),
        };
        match found {
            Ok(found) => (plan, actions) = found,
            Err(e) => unlinked = Some(places.tidy(&e)),
        }
    }
    let reads: Vec<_> = read.files.iter().map(|file| places.show(file)).collect();
    let report = json!({
        "name": name, "file": places.show(path), "line": first,
        "digest": format!("{:016x}", digest.finish()), "reads": reads,
        "link": link, "mappings": [], "linkError": unlinked, "actions": actions, "fields": plan.fields, "ignored": plan.ignored,
        "errors": errors,
    });
    (report, names)
}

/// A text without the comments and empty lines at its end.
fn content(text: &str) -> &str {
    let mut text = text.trim_end();
    while let Some(line) = text.lines().next_back() {
        if !line.trim_start().starts_with('#') {
            break;
        }
        text = text[..text.len() - line.len()].trim_end();
    }
    text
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
        return match attach::header(text) {
            Ok(None) => None,
            Ok(Some(config)) if mapping::is_service(&config) => Some("service"),
            _ => Some("mapping"),
        };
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
    let within = places.closed.then_some(places.base.as_path());
    let mut plan = native::bindings_in(&Disk, path, own, Some(whole), within)?;
    let found = plan.resolve_after(&Disk, &mut places.seen.borrow_mut());
    Ok((plan, found))
}

fn action(
    places: &Places,
    target: &native::Target,
    line: usize,
    name: &str,
    found: Result<(), String>,
) -> Value {
    let mut report = json!({"name": name, "line": line});
    match (found, target.definition) {
        (Ok(()), Some(offset)) => {
            let file = target.method_file();
            let code = fs::read_to_string(file).unwrap_or_default();
            report["code"] = json!({
                "file": places.show(file), "line": models::line_of(&code, offset),
                "endLine": models::line_of(&code, target.end),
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
    let places = match Places::new(args.value("--within")) {
        Ok(places) => places,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::from(2);
        }
    };
    let mut report = Report::default();
    let files = files(&places, &args.files, &mut report).into_iter();
    let (mappings, files): (Vec<_>, Vec<_>) =
        files.partition(|file: &PathBuf| mapping::is_file(file));
    let (code, files): (Vec<_>, Vec<_>) =
        files.into_iter().partition(|file| comments::is_code(file));
    let folders = files
        .iter()
        .filter_map(|file| places.real(folder_of(file)).ok());
    let folders = folders.collect();
    let mut candidates: Vec<Candidate> = vec![];
    for file in files {
        match models_in(&places, &file) {
            Ok(found) => {
                for (model, names) in found {
                    let index = report.models.len();
                    let free = model["link"].is_null();
                    candidates.push(Candidate::new(&places, index, &file, names, free));
                    report.models.push(model);
                }
            }
            Err(message) => report.error(&places, &file, &message),
        }
    }
    mapping::assign(&places, &mappings, &candidates, &folders, &mut report);
    comments::models(&places, &code, &mut report);
    println!(
        "{}",
        json!({"version": VERSION, "models": report.models, "errors": report.errors})
    );
    ExitCode::SUCCESS
}
