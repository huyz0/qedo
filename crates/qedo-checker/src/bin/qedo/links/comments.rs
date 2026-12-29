//! Models that are written in the comments of code, as `// @qedo.model`.
use super::{action, folder_of, Places, Report, MOST_BYTES, MOST_READS};
use qedo_checker::conform::{
    attach::Attachment,
    native,
    project::{Fragment, Joined, Sections},
    sources::Disk,
};
use serde_json::{json, Value};
use std::{
    cmp::Ordering,
    collections::{BTreeMap, BTreeSet},
    ffi::OsStr,
    fs,
    hash::{DefaultHasher, Hash, Hasher},
    io::Read as _,
    path::{Path, PathBuf},
};

/// The most text of all models in comments. Many can share a long part.
const MOST_TEXT: usize = 16 << 20;

/// The most parts of a file without a model that are told, with a last one for the rest.
const MOST_LOST: usize = 100;

/// The most parts that a model is tried without.
const MOST_OTHERS: usize = 10;

/// What each of these comments starts with.
const MARK: &[u8] = b"// @qedo.";

pub(super) fn is_code(path: &Path) -> bool {
    let ext = path.extension().and_then(OsStr::to_str);
    matches!(ext, Some("go" | "rs" | "kt" | "ts" | "java"))
}

/// Whether a file can have such comments. Most files of a repository have none,
/// however long they are.
fn marked(path: &Path) -> std::io::Result<bool> {
    // A pipe would never end.
    if !path.is_file() {
        return Ok(false);
    }
    let mut file = fs::File::open(path)?;
    let mut buffer = vec![0; 1 << 16];
    // The end of the last part, in which a comment can start. It has no whole one.
    let mut kept = 0;
    loop {
        let read = file.read(&mut buffer[kept..])?;
        if read == 0 {
            return Ok(false);
        }
        let end = kept + read;
        if buffer[..end].windows(MARK.len()).any(|part| part == MARK) {
            return Ok(true);
        }
        let start = end.saturating_sub(MARK.len());
        buffer.copy_within(start..end, 0);
        kept = end - start;
    }
}

/// The sections of each file that was read.
#[derive(Default)]
struct Files(BTreeMap<PathBuf, Vec<Fragment>>);

impl Files {
    fn add(&mut self, places: &Places, path: &Path, report: &mut Report) {
        // A link has its own path, and the files beside it are those of its folder.
        let placed = places.real(folder_of(path));
        let placed = placed.map(|folder| folder.join(path.file_name().unwrap_or_default()));
        let read = placed.map_err(|why| (None, why)).and_then(|placed| {
            if self.0.contains_key(&placed) {
                return Ok(None);
            }
            let text = places.real(path).and_then(|real| {
                match marked(&real).map_err(|e| e.to_string())? {
                    true => places.read_real(&real),
                    false => Ok(String::new()),
                }
            });
            match text {
                Ok(text) => Ok(Some((placed, text))),
                Err(why) => Err((Some(placed), why)),
            }
        });
        match read {
            Ok(Some((placed, text))) => {
                let sections = Sections::new(placed.clone(), text);
                for why in sections.errors {
                    // The report names the file already.
                    let why = why.strip_prefix(&format!("{}:", placed.display()));
                    let why = why.unwrap_or_default();
                    let line = why.starts_with(|c: char| c.is_ascii_digit());
                    let why = match line {
                        true => format!("line {why}"),
                        false => why.trim().into(),
                    };
                    report.error(places, path, &why);
                }
                if let Some(line) = sections.lost {
                    let why = "Qedo cannot parse the code of this file, and may miss comments from here on";
                    report.error(places, path, &format!("line {line}: {why}"));
                }
                self.0.insert(placed, sections.fragments);
            }
            Ok(None) => (),
            Err((placed, why)) => {
                report.error(places, path, &why);
                // Not again if a model includes it.
                self.0.extend(placed.map(|placed| (placed, vec![])));
            }
        }
    }
}

/// What the parts of a model have in common: its name and the language.
type Key<'a> = (&'a str, &'a OsStr);

fn key(section: &Fragment) -> Key<'_> {
    let ext = section.path().extension();
    (section.name(), ext.unwrap_or_default())
}

fn word(body: &str) -> &str {
    body.split_whitespace().next().unwrap_or_default()
}

/// Whether all that the comments say is which code belongs to a model, which is
/// then in another file.
fn only_links<'a>(mut sections: impl Iterator<Item = &'a Fragment>) -> bool {
    sections.all(|section| {
        section.directives().all(|(_, body)| {
            let words = body.split_whitespace().count();
            match word(body) {
                "model" | "action" => words == 3,
                word => matches!(
                    word,
                    "include"
                        | "package"
                        | "state"
                        | "reset"
                        | "observe"
                        | "field"
                        | "ignore"
                        | "commit"
                        | "yield"
                ),
            }
        })
    })
}

/// The models of one name and language in a folder.
#[derive(Default)]
struct Open {
    /// Those that take parts of the folder: without `include` and with a rule.
    models: Vec<usize>,
    /// Those with a mistake in an `include`, or without a rule of their own. A part
    /// is for them only if there is no other.
    doubtful: Vec<usize>,
}

/// The nearest of these folders that is this one or above it.
fn nearest<'a>(all: &'a BTreeMap<&OsStr, Open>, folder: &Path) -> Option<&'a Open> {
    // As text, which compares fast where paths are long.
    let mut above = folder.ancestors().map(Path::as_os_str);
    above.find_map(|folder| all.get(folder))
}

/// A model with its parts.
struct Whole<'a> {
    root: &'a Fragment,
    parts: Vec<&'a Fragment>,
    /// A mistake in an `include`.
    wrong: Option<String>,
    /// Whether it includes files.
    closed: bool,
    /// Whether one of them is not there, or has not one part.
    missing: bool,
}

/// Adds the models in the comments of these files. A part belongs to a model that
/// includes its file. If none does, it is for the nearest one without `include` in
/// its folder or above, as if that folder were the project.
pub(super) fn models(places: &Places, paths: &[PathBuf], report: &mut Report) {
    let mut files = Files::default();
    for path in paths {
        files.add(places, path, report);
    }
    // Parts can be in files that are not among those of the command.
    let named: BTreeSet<_> = files.0.keys().cloned().collect();
    let roots = files.0.values().flatten().filter(|one| one.is_root());
    let includes = roots.flat_map(|root| root.includes().unwrap_or_default());
    for path in includes.collect::<BTreeSet<_>>() {
        if !files.0.contains_key(&path) && path.is_file() {
            files.add(places, &path, report);
        }
    }

    let named = |section: &&Fragment| named.contains(section.path());
    let sections = || files.0.values().flatten();
    let mut parts = BTreeMap::<&Path, BTreeMap<&str, Vec<&Fragment>>>::new();
    for part in sections().filter(|section| !section.is_root()) {
        let file = parts.entry(part.path()).or_default();
        file.entry(part.name()).or_default().push(part);
    }
    let mut models = vec![];
    let mut open = BTreeMap::<Key, BTreeMap<&OsStr, Open>>::new();
    let mut taken = BTreeSet::new();
    for root in sections().filter(|section| section.is_root()).filter(named) {
        let includes = root.includes();
        let closed = includes.as_ref().is_ok_and(|paths| !paths.is_empty());
        let mut own = vec![];
        let mut missing = false;
        // With a mistake in one, its parts are still not lost.
        for path in includes.as_deref().unwrap_or_default() {
            let there = parts.get_key_value(path.as_path());
            let Some((path, all)) =
                there.and_then(|(path, file)| Some((path, file.get(root.name())?)))
            else {
                missing = true;
                continue;
            };
            missing |= all.len() > 1;
            taken.insert((*path, root.name()));
            // More than these are a mistake in any case.
            if own.len() <= MOST_READS {
                own.extend(all.iter().take(2).copied());
            }
        }
        // One that names its parts is there too, so that others are not for a model
        // further up.
        let folder = open.entry(key(root)).or_default();
        let folder = folder
            .entry(folder_of(root.path()).as_os_str())
            .or_default();
        if !closed {
            let list = match includes.is_err() || only_links(std::iter::once(root)) {
                true => &mut folder.doubtful,
                false => &mut folder.models,
            };
            list.push(models.len());
        }
        models.push(Whole {
            root,
            parts: own,
            wrong: includes.err(),
            closed,
            missing,
        });
    }
    let mut lost = BTreeMap::<PathBuf, usize>::new();
    let mut lose = |part: &Fragment, why: &str| {
        let count = lost.entry(part.path().to_owned()).or_default();
        *count += 1;
        let (line, name) = (part.line(), part.name());
        let why = match (*count).cmp(&MOST_LOST) {
            Ordering::Less => format!("line {line}: the part {name} has no model: {why}"),
            Ordering::Equal => format!("line {line}: more parts from here on have no model"),
            Ordering::Greater => return,
        };
        report.error(places, part.path(), &why);
    };
    // Two of one model in a file are a mistake, which one more shows.
    let in_order = |file: &BTreeMap<_, Vec<_>>| {
        let mut all: Vec<_> = file.values().cloned().collect();
        all.sort_by_key(|all: &Vec<&Fragment>| all[0].line());
        all
    };
    for all in parts.values().flat_map(in_order) {
        let Some(part) = all.first().filter(|part| named(part)) else {
            continue;
        };
        if taken.contains(&(part.path(), part.name())) {
            continue;
        }
        let near = open.get(&key(part));
        let near = near.and_then(|all| nearest(all, folder_of(part.path())));
        let near = near.map(|open| (&*open.models, &*open.doubtful));
        match near {
            Some(([one], _) | ([], [one])) => models[*one].parts.extend(all.iter().take(2)),
            Some(([], [])) => lose(part, "the one in this folder or above names other files"),
            Some(_) => lose(part, "several models of one folder have the name"),
            None => lose(
                part,
                "no model includes this file or is in its folder or above it",
            ),
        }
    }
    let mut left = MOST_TEXT;
    let mut found = vec![];
    let mut wrong = vec![];
    for mut whole in models {
        let root = whole.root;
        let all = std::iter::once(root).chain(whole.parts.iter().copied());
        if whole.wrong.is_none() && !whole.missing && only_links(all.clone()) {
            let all = all.flat_map(|section| section.directives());
            let all: String = all.map(|(_, body)| format!("// @qedo.{body}\n")).collect();
            if let Err(why) = Attachment::from_comments(&all) {
                wrong.push((root, why));
            }
            continue;
        }
        let joined = match whole.wrong.take() {
            Some(why) => Err(why),
            None => fit(&mut whole, &mut left)
                .inspect(|(_, others)| {
                    for (part, why) in others {
                        let (line, name) = (part.line(), part.name());
                        let why = places.tidy(why);
                        let file = places.show(root.path());
                        let why = format!(
                        "line {line}: the part {name} is left out of the model in {file}: {why}"
                    );
                        report.error(places, part.path(), &why);
                    }
                })
                .map(|(joined, _)| joined),
        };
        found.push(model(places, root, &whole.parts, joined));
    }
    report.models.extend(found);
    for (root, why) in wrong {
        report.error(places, root.path(), &format!("line {}: {why}", root.line()));
    }
}

/// Parts that a model is without, each with the reason.
type LeftOut<'a> = Vec<(&'a Fragment, String)>;

/// Puts a model together. A part below its folder can be of a model that is gone,
/// and must not break this one. So if a mistake is in such a part, the model is
/// without it if that helps, and the parts that were left out come with the reason.
fn fit<'a>(whole: &mut Whole<'a>, left: &mut usize) -> Result<(Joined, LeftOut<'a>), String> {
    let root = whole.root;
    let mut parts = whole.parts.clone();
    let mut others = vec![];
    loop {
        let why = match join(root, &parts, left) {
            Ok(joined) => {
                whole.parts = parts;
                return Ok((joined, others));
            }
            Err(why) => why,
        };
        let below = |part: &&Fragment| {
            let line = why.strip_prefix(&*part.path().to_string_lossy());
            line.is_some_and(|line| line.starts_with(':'))
                && folder_of(part.path()) != folder_of(root.path())
        };
        match parts.iter().position(below) {
            Some(at) if !whole.closed && others.len() < MOST_OTHERS => {
                others.push((parts.remove(at), why));
            }
            // What came first is the most likely reason.
            _ => return Err(others.into_iter().next().map_or(why, |(_, first)| first)),
        }
    }
}

/// `left` is what the models together may still have as text.
fn join(root: &Fragment, parts: &[&Fragment], left: &mut usize) -> Result<Joined, String> {
    let bytes = |section: &&Fragment| -> usize {
        let all = section.directives();
        all.map(|(_, body)| body.len()).sum()
    };
    let bytes = bytes(&root) + parts.iter().map(bytes).sum::<usize>();
    if parts.len() > MOST_READS || MOST_BYTES.checked_sub(bytes as u64).is_none() {
        return Err("the model reads too many files".into());
    }
    match left.checked_sub(bytes) {
        Some(less) => *left = less,
        None => return Err("the models in comments are too long together".into()),
    }
    root.join(parts)
}

/// A model for the report.
fn model(
    places: &Places,
    root: &Fragment,
    parts: &[&Fragment],
    joined: Result<Joined, String>,
) -> Value {
    let sections = || std::iter::once(root).chain(parts.iter().copied());
    let mut digest = DefaultHasher::new();
    let mut linked = false;
    // The actions in the order of the files, each with its method.
    let mut named = vec![];
    for section in sections() {
        for (line, body) in section.directives() {
            // Which files there are does not matter, nor where the code logs a step.
            if !matches!(word(body), "include" | "commit" | "yield") {
                body.hash(&mut digest);
            }
            let words: Vec<_> = body.split_whitespace().collect();
            match *words.as_slice() {
                ["model", _, _] => linked = true,
                ["action", name, ..] => named.push((name, section, line)),
                _ => (),
            }
        }
    }
    let mut actions = vec![];
    let mut plan = native::Bindings::default();
    let mut unlinked = None;
    if let (true, Ok(joined)) = (linked, &joined) {
        let own = qedo_core::parse(&joined.model).model;
        let names = super::Names::new(root.name(), &own, &own, &|_| 0);
        match Attachment::from_comments(&joined.bindings)
            .and_then(|mapping| mapping.bindings(root.path(), &names.actions(), &names.variables()))
        {
            Ok(found) => plan = found,
            Err(why) => unlinked = Some(why),
        }
        let files: Vec<_> = sections()
            .map(|section| section.path().to_owned())
            .collect();
        let mut seen = places.seen.borrow_mut();
        // As each action keeps them.
        let host = plan
            .actions
            .values()
            .next()
            .map(|target| target.host.clone());
        let files = native::declaring(&Disk, &files, &host.unwrap_or_default(), &mut seen);
        for (name, section, line) in named.into_iter().filter(|_| unlinked.is_none()) {
            let mut told = match plan.actions.get_mut(name) {
                Some(target) => {
                    target.files.clone_from(&files);
                    let found = native::resolve_in(&Disk, name, target, &mut seen);
                    action(places, target, line, name, found)
                }
                None => {
                    let why = "the comment names no method".to_owned();
                    action(places, &native::Target::default(), line, name, Err(why))
                }
            };
            if section.path() != root.path() {
                told["file"] = places.show(section.path()).into();
            }
            actions.push(told);
        }
    }
    let reads: BTreeSet<_> = parts.iter().map(|part| places.show(part.path())).collect();
    let (text, errors) = match joined {
        Ok(joined) => (joined.model, vec![]),
        Err(why) => (String::new(), vec![places.tidy(&why)]),
    };
    json!({
        "name": root.name(), "file": places.show(root.path()), "line": root.line(),
        "digest": format!("{:016x}", digest.finish()), "reads": reads,
        "text": text, "link": linked.then_some("comments"), "mappings": [],
        "linkError": unlinked, "actions": actions, "fields": plan.fields,
        "ignored": plan.ignored, "errors": errors,
    })
}
