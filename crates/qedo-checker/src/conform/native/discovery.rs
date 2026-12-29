use super::{
    super::attach::{declarations, methods_outside, struct_methods},
    *,
};

fn conventional(explicit: Option<&str>, default: &str, go: bool) -> String {
    if let Some(name) = explicit {
        return name.to_owned();
    }
    let mut name = default.to_owned();
    if go {
        if let Some(first) = name.get_mut(..1) {
            first.make_ascii_uppercase();
        }
    }
    name
}

/// A method: in which file, if that is not the one with the type, where its name
/// stands and where it ends.
type Place = (Option<PathBuf>, std::ops::Range<usize>);

/// Where a type declares each of its methods.
type Methods = BTreeMap<String, Vec<Place>>;

/// A file with its text, or why there is none.
type GoFile = (PathBuf, Result<String, String>);

/// What the files say, so that a plan with many actions parses each file once.
/// Files that cannot be read or parsed count too.
#[derive(Default)]
pub struct Seen {
    packages: BTreeMap<(PathBuf, String), Result<bool, String>>,
    hosts: BTreeMap<(PathBuf, String), Result<Option<Methods>, String>>,
    others: BTreeMap<(PathBuf, String), Result<Others, String>>,
    /// The Go files of the last folder that was looked through, as a package can
    /// have many types.
    folder: Option<(PathBuf, Vec<GoFile>)>,
}

impl Seen {
    fn in_package(&mut self, at: &dyn Sources, file: &Path, name: &str) -> Result<bool, String> {
        self.packages
            .entry((file.to_owned(), name.to_owned()))
            .or_insert_with(|| matches_package(at, file, name))
            .clone()
    }

    fn methods(
        &mut self,
        at: &dyn Sources,
        file: &Path,
        host: &str,
    ) -> Result<Option<&Methods>, String> {
        self.hosts
            .entry((file.to_owned(), host.to_owned()))
            .or_insert_with(|| methods(at, file, host))
            .as_ref()
            .map(Option::as_ref)
            .map_err(Clone::clone)
    }

    /// The method of a type that `file` declares. What stands there wins, as the
    /// other files of a package can have the same method for each system.
    fn method(
        &mut self,
        at: &dyn Sources,
        file: &Path,
        host: &str,
        name: &str,
    ) -> Result<Place, String> {
        if let Some(own) = self.methods(at, file, host)? {
            if let Some(place) = one(own, host, name)? {
                return Ok(place.clone());
            }
        }
        let missing = format!("missing method {host}.{name}");
        if ext(file) != "go" {
            return Err(missing);
        }
        let key = (file.to_owned(), host.to_owned());
        if !self.others.contains_key(&key) {
            let own = at.read(file).and_then(|text| package(file, &text));
            let found = own.and_then(|own| others(self.folder(at, file)?, file, own, host));
            self.others.insert(key.clone(), found);
        }
        let others = self.others[&key].as_ref().map_err(Clone::clone)?;
        match (one(&others.methods, host, name)?, others.unread.first()) {
            (Some(place), _) => Ok(place.clone()),
            (None, None) => Err(missing),
            (None, Some(why)) => Err(format!(
                "{missing}. A file of the package was not read: {why}"
            )),
        }
    }

    /// The Go files in the folder of a file.
    fn folder(&mut self, at: &dyn Sources, file: &Path) -> Result<&[GoFile], String> {
        let folder = file.parent().unwrap_or(Path::new(""));
        if self.folder.as_ref().is_none_or(|(path, _)| path != folder) {
            // It may only be open to those who know the name of a file.
            let mut files = at.beside(file).unwrap_or_default();
            files.retain(|other| ext(other) == "go");
            at.expect(&files)?;
            let read = |path: PathBuf| {
                let text = at.read(&path);
                (path, text)
            };
            let files = files.into_iter().map(read).collect();
            self.folder = Some((folder.to_owned(), files));
        }
        Ok(self.folder.as_ref().map_or(&[], |(_, files)| files))
    }
}

fn methods(at: &dyn Sources, file: &Path, host: &str) -> Result<Option<Methods>, String> {
    let src = at.read(file)?;
    // Most files of a folder say nothing about the type. Parsing is slow.
    if !src.contains(host) {
        return Ok(None);
    }
    let lang = ext(file);
    let found = declarations(lang, &src, host)
        .and_then(|found| match found {
            None => struct_methods(lang, &src, host),
            found => Ok(found),
        })
        .map_err(|e| format!("{}: {e}", file.display()))?;
    let place = |range| (None, range);
    let own = |(name, all): (&str, Vec<_>)| (name.to_owned(), all.into_iter().map(place).collect());
    Ok(found.map(|all| all.into_iter().map(own).collect()))
}

/// The methods of a Go type in the other files of its package.
#[derive(Clone, Default)]
struct Others {
    methods: Methods,
    /// Why some files could not be read.
    unread: Vec<String>,
}

fn others(all: &[GoFile], file: &Path, own: Option<String>, host: &str) -> Result<Others, String> {
    let mut found = Others::default();
    for (other, text) in all.iter().filter(|(path, _)| path != file) {
        let added = (|| {
            let text = text.as_ref().map_err(Clone::clone)?;
            // Parsing is slow.
            if !text.contains(host) || package(other, text)? != own {
                return Ok(());
            }
            let (declared, methods) = methods_outside("go", text, host)?;
            // A package declares a type once, so this one is of another program
            // or for another system.
            if declared {
                return Ok(());
            }
            for (name, places) in methods {
                let places = places.into_iter().map(|place| (Some(other.clone()), place));
                let all = found.methods.entry(name.to_owned()).or_default();
                all.extend(places);
            }
            Ok::<_, String>(())
        })();
        // The method may be in another one.
        found.unread.extend(added.err());
    }
    Ok(found)
}

fn one<'a>(methods: &'a Methods, host: &str, name: &str) -> Result<Option<&'a Place>, String> {
    match methods.get(name).map(Vec::as_slice) {
        Some([place]) => Ok(Some(place)),
        None => Ok(None),
        _ => Err(format!("ambiguous method {host}.{name}")),
    }
}

/// Resolve a single declaration. Search only its effective local roots.
/// A duplicate type requires disambiguation even if only one has the method.
pub fn resolve(key: &str, t: &mut Target) -> Result<(), String> {
    resolve_in(&Disk, key, t, &mut Seen::default())
}

/// The files that a type can be in, for many actions of it: the only one, two if it
/// is ambiguous, or the first that cannot be parsed. Else one without it.
pub fn declaring(at: &dyn Sources, files: &[PathBuf], host: &str, seen: &mut Seen) -> Vec<PathBuf> {
    let mut found = vec![];
    for file in files {
        match seen.methods(at, file, host) {
            Ok(None) => continue,
            Ok(Some(_)) => found.push(file.clone()),
            Err(_) if found.is_empty() => return vec![file.clone()],
            Err(_) => return vec![found.remove(0), file.clone()],
        }
        if found.len() == 2 {
            return found;
        }
    }
    if found.is_empty() {
        found.extend(files.first().cloned());
    }
    found
}

/// [`resolve`], with files from elsewhere than the disk, and for one of several
/// actions of the same code.
pub fn resolve_in(
    at: &dyn Sources,
    key: &str,
    t: &mut Target,
    seen: &mut Seen,
) -> Result<(), String> {
    let (namespace, host) = match t.host.rsplit_once('.') {
        Some((pkg, name)) => (Some(pkg), name),
        None => (None, t.host.as_str()),
    };
    if t.files.is_empty() {
        return Err(format!("missing source for {key}"));
    }
    let mut files = t.files.clone();
    if let Some(pkg) = namespace {
        files.retain(|file| folder_matches(file, pkg) != Some(false));
    }
    at.expect(&files)?;
    let mut matched: Option<(&Path, _)> = None;
    for file in &files {
        if let Some(pkg) = namespace {
            if !seen.in_package(at, file, pkg)? {
                continue;
            }
        }
        if seen.methods(at, file, host)?.is_none() {
            continue;
        }
        if let Some((other, _)) = &matched {
            return Err(format!(
                "ambiguous host {} in {} and {}",
                t.host,
                Path::display(other),
                file.display()
            ));
        }
        let go = ext(file) == "go";
        let method = conventional(t.method.as_deref(), key.rsplit('.').next().unwrap(), go);
        let result = (|| {
            let place = seen.method(at, file, host, &method)?;
            let mut api = |binding: &Option<String>, default: &str| -> Result<_, String> {
                let name = conventional(binding.as_deref(), default, go);
                if binding.is_some() {
                    seen.method(at, file, host, &name)?;
                    return Ok(Some(name));
                }
                // The usual name counts only beside the type, where it is there
                // on every system. Several of them are left alone.
                let own = seen.methods(at, file, host)?;
                let found = own.and_then(|own| own.get(&name));
                Ok(found.is_some_and(|all| all.len() == 1).then_some(name))
            };
            let reset = api(&t.reset, "reset")?;
            let observe = api(&t.observe, "observe")?;
            Ok::<_, String>((method, place, reset, observe))
        })();
        matched = Some((file.as_path(), result));
    }
    let (file, result) = matched.ok_or_else(|| format!("missing host {} for {key}", t.host))?;
    let (method, (apart, range), reset, observe) = result?;
    t.reset = reset;
    t.observe = observe;
    t.method = Some(method);
    t.definition = Some(range.start);
    t.end = range.end;
    t.apart = apart;
    t.files = vec![file.to_owned()];
    Ok(())
}

impl Bindings {
    /// Finds the method of every action, and says why for those without one.
    pub fn resolve_each(&mut self, at: &dyn Sources) -> Vec<(String, Result<(), String>)> {
        self.resolve_after(at, &mut Seen::default())
    }

    /// [`Bindings::resolve_each`] for one of several models of the same code.
    pub fn resolve_after(
        &mut self,
        at: &dyn Sources,
        seen: &mut Seen,
    ) -> Vec<(String, Result<(), String>)> {
        let mut used = BTreeMap::new();
        self.actions
            .iter_mut()
            .map(|(key, t)| {
                let result = resolve_in(at, key, t, seen).and_then(|()| {
                    let place = (t.method_file().to_owned(), t.definition);
                    match used.insert(place, key) {
                        None => Ok(()),
                        Some(other) => Err(format!(
                            "ambiguous action mapping for {key}: {other} has the same method"
                        )),
                    }
                });
                (key.clone(), result)
            })
            .collect()
    }
}

pub fn discover_bindings(
    path: &Path,
    model: &Model,
    whole: Option<&Model>,
) -> Result<Bindings, String> {
    let mut plan = bindings(path, model, whole)?;
    for (_, result) in plan.resolve_each(&Disk) {
        result?;
    }
    Ok(plan)
}
