//! Which code a mapping gives to a model, and to which model a mapping file belongs.
use super::{action, folder_of, Places, Report};
use qedo_checker::conform::{attach::Attachment, bind, native, sources::Disk};
use qedo_core::ast::{ActionDecl, ActorItem, ItemKind, Model};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
};

/// The most folders with models or mapping files of one name. With more, a mapping
/// file is only for a model in the same folder or above.
const MOST_FOLDERS: usize = 500;

/// The most actions in what the mapping files say.
const MOST_ACTIONS: usize = 50_000;

/// What a mapping can name in a model.
#[derive(Default)]
pub(super) struct Names {
    /// The model, as one word.
    model: String,
    /// The actions, with their lines.
    actions: Vec<(String, usize)>,
    variables: Vec<String>,
}

/// Each action with its name in a mapping.
fn actions(model: &Model) -> impl Iterator<Item = (String, &ActionDecl)> {
    model.items.iter().flat_map(|item| match &item.kind {
        ItemKind::Action(action) => vec![(action.name.name.clone(), action)],
        ItemKind::Actor(actor) => {
            let members = actor.items.iter();
            let named = members.filter_map(|member| match member {
                ActorItem::Action(action) => {
                    Some((format!("{}.{}", actor.name.name, action.name.name), action))
                }
                _ => None,
            });
            named.collect()
        }
        _ => vec![],
    })
}

impl Names {
    /// An action of a module has the line of the `use` or the actor that brings
    /// it. `whole` is the model with its modules.
    pub fn new(name: &str, own: &Model, whole: &Model, line: &dyn Fn(usize) -> usize) -> Self {
        let mut variables = vec![];
        let mut places: BTreeMap<_, _> = actions(own)
            .map(|(name, action)| (name, action.span.start))
            .collect();
        for item in &own.items {
            let name = match &item.kind {
                ItemKind::Use { alias: Some(a), .. } => a,
                ItemKind::Actor(actor) => &actor.name,
                ItemKind::Var(var) => {
                    variables.push(var.name.name.clone());
                    continue;
                }
                _ => continue,
            };
            places.insert(format!("{}.", name.name), item.span.start);
        }
        let placed = |(name, _): (String, _)| {
            let owner = name.split_inclusive('.').next().unwrap_or_default();
            let at = places.get(&name).or_else(|| places.get(owner));
            let line = line(at.copied().unwrap_or_default() as usize);
            (name, line)
        };
        Names {
            model: bind::word(name),
            actions: actions(whole).map(placed).collect(),
            variables,
        }
    }

    pub fn actions(&self) -> BTreeSet<&str> {
        self.actions.iter().map(|(name, _)| name.as_str()).collect()
    }

    pub fn variables(&self) -> BTreeSet<&str> {
        self.variables.iter().map(String::as_str).collect()
    }
}

type Mapped = (native::Bindings, Vec<Value>);

/// What a mapping says about a model whose file is in `folder`, with each action
/// for the report.
pub(super) fn mapped(
    places: &Places,
    folder: &Path,
    names: &Names,
    config: &str,
) -> Result<Mapped, String> {
    let mapping = Attachment::parse(config)?;
    let model = mapping.get("model")?;
    if model != names.model {
        return Err(format!("the mapping is for a model {model}"));
    }
    let source = find(places, folder, mapping.get("source")?)?;
    let mut plan = mapping.bindings(&source, &names.actions(), &names.variables())?;
    let mut seen = places.seen.borrow_mut();
    let mut actions = vec![];
    for (name, line) in &names.actions {
        // Two actions can share a method, which annotations do not allow.
        actions.push(match plan.actions.get_mut(name) {
            Some(target) => {
                let found = native::resolve_in(&Disk, name, target, &mut seen);
                action(places, target, *line, name, found)
            }
            None => {
                let why = format!("the mapping has no line for action.{name}");
                action(places, &native::Target::default(), *line, name, Err(why))
            }
        });
    }
    Ok((plan, actions))
}

/// The file that a mapping names from this folder, if it can.
fn find(places: &Places, folder: &Path, source: &str) -> Result<PathBuf, String> {
    let path = Path::new(source);
    let lost = |why: &dyn std::fmt::Display| format!("the source {source} cannot be used: {why}");
    let real = places.follow(folder, path).map_err(|e| lost(&e))?;
    let Some(name) = path.file_name().filter(|_| real.is_file()) else {
        return Err(lost(&"it is not a file"));
    };
    // A link has its own path, and that is where the rest of a Go package is.
    let beside = places.follow(folder, path.parent().unwrap_or(Path::new("")));
    Ok(beside.map_err(|e| lost(&e))?.join(name))
}

/// Whether a mapping is for a service, whose actions have paths.
pub(super) fn is_service(config: &str) -> bool {
    let entries = || config.lines().filter_map(|line| line.split_once(": "));
    let path = |(key, value): (&str, &str)| {
        key.starts_with("action.") && value.trim_start().starts_with('/')
    };
    entries().any(path) && !entries().any(|(key, _)| matches!(key, "source" | "host"))
}

pub(super) fn is_file(path: &Path) -> bool {
    let name = path.file_name().unwrap_or_default().to_string_lossy();
    name.ends_with(".attach.yaml") || name.ends_with(".attach.yml")
}

/// A mapping file.
struct File {
    path: PathBuf,
    /// Its folder.
    folder: PathBuf,
    config: String,
    /// The name of the model as one word.
    model: String,
    /// None for a service.
    source: Option<String>,
}

impl File {
    fn read(places: &Places, path: &Path) -> Result<Self, String> {
        let config = places.read(path)?;
        let (model, source) = if is_service(&config) {
            let mut lines = config.lines();
            let model = lines.find_map(|line| line.strip_prefix("model: "));
            // This one can have the name as it is, too.
            (bind::word(model.unwrap_or_default().trim()), None)
        } else {
            let mapping = Attachment::parse(&config)?;
            mapping.get("host")?;
            (
                mapping.get("model")?.into(),
                Some(mapping.get("source")?.into()),
            )
        };
        Ok(Self {
            path: path.to_owned(),
            folder: places.real(folder_of(path))?,
            config,
            model,
            source,
        })
    }
}

/// A model that a mapping file can be for.
pub(super) struct Candidate {
    /// Which of the models in the report it is.
    index: usize,
    /// The folder of its file, where the paths of a mapping start.
    folder: PathBuf,
    names: Names,
    /// Whether it says nothing about code itself.
    free: bool,
}

impl Candidate {
    pub fn new(places: &Places, index: usize, file: &Path, names: Names, free: bool) -> Self {
        let folder = folder_of(file);
        Self {
            index,
            folder: places.real(folder).unwrap_or_else(|_| folder.to_owned()),
            names,
            free,
        }
    }
}

/// How many steps are between two folders, and whether one is in the other.
fn distance(a: &Path, b: &Path) -> (usize, bool) {
    let same = a.components().zip(b.components());
    let same = same.take_while(|(a, b)| a == b).count();
    let (a, b) = (a.components().count() - same, b.components().count() - same);
    (a + b, a == 0 || b == 0)
}

/// The models of one name by their folders, and the folders with mapping files for
/// that name.
#[derive(Default)]
struct Named<'a> {
    models: BTreeMap<&'a Path, Vec<&'a Candidate>>,
    files: BTreeSet<&'a Path>,
}

/// The models of one folder, seen from a mapping file.
struct Near<'a, 'b> {
    folder: &'a Path,
    models: &'b Vec<&'a Candidate>,
    steps: usize,
    /// Whether one of the two folders is in the other.
    line: bool,
}

/// The models of the nearest folders that fit.
fn nearest<'a>(all: &[Near<'a, '_>], fits: &dyn Fn(&Near) -> bool) -> Vec<&'a Candidate> {
    let mut groups = all.chunk_by(|a, b| a.steps == b.steps);
    let found = groups.find_map(|group| {
        let all = group.iter().filter(|near| fits(near));
        let all: Vec<_> = all.flat_map(|near| near.models).copied().collect();
        (!all.is_empty()).then_some(all)
    });
    found.unwrap_or_default()
}

/// Gives each mapping file to its model. Neither names the file of the other.
/// `folders` are those with model files.
pub(super) fn assign(
    places: &Places,
    paths: &[PathBuf],
    candidates: &[Candidate],
    folders: &BTreeSet<PathBuf>,
    report: &mut Report,
) {
    let mut files = vec![];
    for path in paths {
        match File::read(places, path) {
            Ok(file) => files.push(file),
            Err(why) => report.error(places, path, &why),
        }
    }
    let mut names = BTreeMap::<&str, Named>::new();
    for one in candidates.iter().filter(|one| one.free) {
        let named = names.entry(&one.names.model).or_default();
        named.models.entry(&one.folder).or_default().push(one);
    }
    for file in &files {
        let named = names.entry(&file.model).or_default();
        named.files.insert(&file.folder);
    }
    let mut actions = 0;
    for file in &files {
        let shown = |one: &Candidate| report.models[one.index]["file"].as_str();
        let one = match file.choose(places, &names[&*file.model], folders, &shown) {
            Ok(Some(one)) => one,
            Ok(None) => continue,
            Err(why) => {
                report.error(places, &file.path, &why);
                continue;
            }
        };
        actions += one.names.actions.len();
        if actions > MOST_ACTIONS {
            report.error(
                places,
                &file.path,
                "the mapping files have too many actions",
            );
            continue;
        }
        file.tell(places, one, &mut report.models[one.index]);
    }
}

impl File {
    /// The model that this file is for, by these rules:
    ///
    /// 1. One in the same folder, even if the source is not there from it.
    /// 2. The nearest above or below that has the source, or else the nearest.
    /// 3. The nearest elsewhere, if it has the source.
    ///
    /// If the folder of the file has other models, its own may be gone or renamed.
    /// Then only 2 counts, with the source, and for a model without a nearer
    /// mapping file. Else a broken link would move to a copy. None if there is
    /// nothing to say.
    fn choose<'a, 'b>(
        &self,
        places: &Places,
        named: &Named<'a>,
        folders: &BTreeSet<PathBuf>,
        shown: &dyn Fn(&Candidate) -> Option<&'b str>,
    ) -> Result<Option<&'a Candidate>, String> {
        let own = folders.contains(&self.folder);
        let taken = |near: &Near| {
            let mut files = named.files.iter();
            named.files.len() > MOST_FOLDERS
                || files.any(|folder| distance(folder, near.folder).0 < near.steps)
        };
        let near = |(folder, models): (&&'a Path, _)| {
            let (steps, line) = distance(&self.folder, folder);
            Near {
                folder,
                models,
                steps,
                line,
            }
        };
        let mut all: Vec<_> = match named.models.len() > MOST_FOLDERS {
            false => named.models.iter().map(near).collect(),
            true => {
                let above = self.folder.ancestors();
                let above = above.filter_map(|folder| named.models.get_key_value(folder));
                above.map(near).collect()
            }
        };
        all.sort_by_key(|near| near.steps);
        let (line, elsewhere): (Vec<_>, Vec<_>) = all.into_iter().partition(|near| near.line);
        let has = |near: &Near| match &self.source {
            Some(source) => find(places, near.folder, source).is_ok(),
            None => true,
        };
        let line: Vec<_> = line
            .into_iter()
            .filter(|near| near.steps == 0 || !own || !taken(near))
            .collect();
        let mut chosen = match &*line {
            [first, ..] if first.steps == 0 => first.models.clone(),
            _ => nearest(&line, &has),
        };
        if chosen.is_empty() && !own {
            chosen = nearest(&line, &|_| true);
        }
        if chosen.is_empty() && !own && self.source.is_some() {
            let first = elsewhere.first().map(|near| near.steps);
            let fits = |near: &Near| Some(near.steps) == first && !taken(near) && has(near);
            chosen = nearest(&elsewhere, &fits);
        }
        match (&*chosen, &self.source) {
            ([one], _) => Ok(Some(one)),
            // It names no code, so nothing is lost without its model.
            (_, None) => Ok(None),
            ([], Some(source)) => Err(format!(
                "no model fits: it needs the name {} and no other link to code, and has to find \
                 {source} from its folder",
                self.model
            )),
            _ => {
                // A file can have thousands of models of one name.
                let some = chosen.iter().take(MOST_FOLDERS);
                let files: BTreeSet<_> = some.filter_map(|one| shown(one)).collect();
                let some: Vec<_> = files.iter().take(3).copied().collect();
                let more = match files.len() > 3 {
                    true => " and others",
                    false => "",
                };
                Err(format!("several models fit: {}{more}", some.join(", ")))
            }
        }
    }

    /// Adds what this file says to its model.
    fn tell(&self, places: &Places, candidate: &Candidate, model: &mut Value) {
        if self.source.is_none() {
            // One for code says more.
            if model["link"].is_null() {
                model["link"] = "service".into();
            }
            return;
        }
        let found = match model["errors"] == json!([]) {
            true => mapped(places, &candidate.folder, &candidate.names, &self.config),
            false => Ok(Default::default()),
        };
        let (found, why) = match found {
            Ok(found) => (found, None),
            Err(why) => (Default::default(), Some(places.tidy(&why))),
        };
        model["link"] = "mapping".into();
        let told = json!({
            "file": places.show(&self.path), "linkError": why, "actions": found.1,
            "fields": found.0.fields, "ignored": found.0.ignored,
        });
        if let Some(all) = model["mappings"].as_array_mut() {
            all.push(told);
        }
    }
}
