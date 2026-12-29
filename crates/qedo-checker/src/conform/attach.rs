//! External bindings use the same checked adapter generator as source comments.
use super::{
    bind,
    native::{Bindings, Target, LONGEST_NAME},
    project,
};
use crate::ir::Model;
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
    path::Path,
};

/// A flat YAML subset. Values are plain names, space-separated names or a path.
#[derive(Default)]
pub struct Attachment(BTreeMap<String, String>);

impl Attachment {
    pub fn parse(text: &str) -> Result<Self, String> {
        let mut fields = BTreeMap::new();
        for (i, line) in text.lines().enumerate() {
            if line.trim().is_empty() || line.starts_with('#') {
                continue;
            }
            let (key, value) = line
                .split_once(": ")
                .ok_or_else(|| format!("line {}: expected key: value", i + 1))?;
            let value = value.trim();
            let valid = match key {
                "source" => {
                    !value.is_empty()
                        && value
                            .bytes()
                            .all(|b| b.is_ascii_alphanumeric() || b" ./_-".contains(&b))
                }
                "package" => bind::module(value),
                // `bind` explains why `Lock.owner` cannot be bound.
                "state" => {
                    !value.is_empty()
                        && value
                            .split_whitespace()
                            .all(|v| v.split('.').all(bind::ident))
                }
                "observe" | "ignore" => {
                    !value.is_empty() && value.split_whitespace().all(bind::ident)
                }
                "model" | "host" | "reset" => bind::ident(value),
                _ if key.starts_with("field.") => {
                    bind::ident(&key["field.".len()..]) && bind::ident(value)
                }
                _ => {
                    key.strip_prefix("action.")
                        .is_some_and(|k| k.split('.').all(bind::ident))
                        && bind::ident(value)
                }
            };
            if !valid || fields.insert(key.into(), value.into()).is_some() {
                return Err(format!(
                    "line {}: invalid or duplicate attachment field {key}",
                    i + 1
                ));
            }
        }
        Ok(Self(fields))
    }

    /// What the comments of a [`super::project::Joined`] say about code.
    pub fn from_comments(bindings: &str) -> Result<Self, String> {
        let mut config = String::new();
        let mut ignored = String::new();
        for line in bindings.lines() {
            let body = line.strip_prefix("// @qedo.").unwrap_or_default();
            let words: Vec<_> = body.split_whitespace().collect();
            match *words.as_slice() {
                ["model", _, host] => config += &format!("host: {host}\n"),
                ["package" | "state" | "reset" | "observe", ..] => {
                    config += &format!("{}: {}\n", words[0], words[1..].join(" "));
                }
                ["field", name, member] => config += &format!("field.{name}: {member}\n"),
                ["field", ..] => return Err(format!("invalid directive: {body}")),
                // Unlike the others, it can be there again.
                ["ignore", ..] => {
                    ignored.push(' ');
                    ignored += &words[1..].join(" ");
                }
                ["action", key, method] => config += &format!("action.{key}: {method}\n"),
                _ => (),
            }
        }
        if !ignored.is_empty() {
            config += &format!("ignore:{ignored}\n");
        }
        // Its lines are not those of a file.
        Self::parse(&config).map_err(|e| match e.split_once(": ") {
            Some((_, why)) => why.replace("attachment field", "directive"),
            None => e,
        })
    }

    pub fn get(&self, key: &str) -> Result<&str, String> {
        self.0
            .get(key)
            .map(String::as_str)
            .ok_or_else(|| format!("missing attachment field {key}"))
    }

    /// What belongs to these actions and variables of the model. An action
    /// without a line is left out, and nothing is looked up in `source`.
    pub fn bindings(
        &self,
        source: &Path,
        actions: &BTreeSet<&str>,
        variables: &BTreeSet<&str>,
    ) -> Result<Bindings, String> {
        let host = self.get("host")?;
        for key in ["host", "reset", "observe"] {
            if self
                .0
                .get(key)
                .is_some_and(|name| name.len() > LONGEST_NAME)
            {
                return Err(format!("the name for {key} is too long"));
            }
        }
        // `observe` can name getters after the method.
        let first = |key| {
            let value = self.0.get(key)?;
            value.split_whitespace().next().map(str::to_owned)
        };
        let mut out = Bindings::default();
        let known = |name: &str| match variables.contains(name) {
            true => Ok(name.to_owned()),
            false => Err(format!("the model has no variable {name}")),
        };
        for (key, value) in &self.0 {
            if key == "ignore" {
                for name in value.split_whitespace() {
                    out.ignored.insert(known(name)?);
                }
            } else if key == "state" {
                for name in value.split_whitespace() {
                    known(name)?;
                }
            } else if let Some(name) = key.strip_prefix("field.") {
                out.fields.insert(known(name)?, value.clone());
            } else if let Some(name) = key.strip_prefix("action.") {
                if !actions.contains(name) {
                    return Err(format!("the model has no action {name}"));
                }
                let target = Target {
                    host: host.into(),
                    method: Some(value.clone()),
                    reset: first("reset"),
                    observe: first("observe"),
                    files: vec![source.to_owned()],
                    ..Default::default()
                };
                out.actions.insert(name.into(), target);
            }
        }
        for name in variables {
            if !out.ignored.contains(*name) {
                let own = || (*name).to_owned();
                out.fields.entry(own()).or_insert_with(own);
            }
        }
        Ok(out)
    }

    /// The adapter for a type in `file`, whose text is the first in `code`.
    pub fn generate(&self, m: &Model, file: &Path, code: &[&str]) -> Result<String, String> {
        let lang = project::ext(file);
        let directives = self.directives(lang, code, true)?;
        bind::generate_for(m, lang, &directives, code, &[file])
    }

    pub fn project(
        &self,
        model: String,
        m: &Model,
        path: std::path::PathBuf,
        source: String,
    ) -> Result<project::Project, String> {
        let lang = project::ext(&path);
        // Proofs and checkpoints need these methods, every variable, and an
        // interface or a trait.
        for key in ["state", "reset", "observe"] {
            self.get(key)?;
        }
        let only_tests = |key: &&String| *key == "ignore" || key.starts_with("field.");
        if let Some(key) = self.0.keys().find(only_tests) {
            return Err(format!("only generated tests can use {key}"));
        }
        bind::action_ids(m)?;
        let bindings = self.directives(lang, &[&source], false)?;
        // Go and TypeScript need a name in the adapter, but nobody uses this one.
        let module = match lang {
            "go" | "ts" if self.get("package").is_err() => "// @qedo.package module\n",
            _ => "",
        };
        bind::generate(m, lang, &(module.to_owned() + &bindings))?;
        Ok(project::Project::attached(path, source, model, bindings))
    }

    /// `code` are the texts to look in, of which the first declares the type.
    fn directives(&self, lang: &str, code: &[&str], structs: bool) -> Result<String, String> {
        let source = code[0];
        let host = self.get("host")?;
        let mut methods = declarations(lang, source, host)?;
        if methods.is_none() && structs {
            methods = struct_methods(lang, source, host)?;
        }
        let mut methods = match methods {
            Some(methods) => methods,
            None if struct_methods(lang, source, host)?.is_some() => {
                return Err(format!(
                    "{host} is not an interface or a trait, which this command needs with an \
                     attachment"
                ))
            }
            None => return Err(format!("missing host {host}")),
        };
        let mut others = Methods::new();
        for other in &code[1..] {
            let (declared, methods) = methods_outside(lang, other, host)?;
            // Another type of that name, as in `native::resolve`.
            if declared {
                continue;
            }
            for (name, places) in methods {
                others.entry(name).or_default().extend(places);
            }
        }
        // What stands beside the type wins.
        for (name, places) in others {
            methods.entry(name).or_insert(places);
        }
        let mut directives = format!("// @qedo.model {} {host}\n", self.get("model")?);
        for (key, value) in &self.0 {
            match key.as_str() {
                "source" | "model" | "host" => continue,
                "state" | "package" | "ignore" => (),
                key if key.starts_with("field.") => (),
                _ => {
                    let name = value.split_whitespace().next().unwrap();
                    match methods.get(name).map(Vec::len) {
                        None => return Err(format!("missing method {host}.{name}")),
                        Some(1) => (),
                        _ => return Err(format!("ambiguous method {host}.{name}")),
                    }
                }
            }
            directives.push_str(&format!(
                "// @qedo.{} {value}\n",
                key.replacen("action.", "action ", 1)
                    .replacen("field.", "field ", 1)
            ));
        }
        Ok(directives)
    }
}

/// Where a type has its methods: for each name where the name stands, and where
/// the method ends.
pub(super) type Methods<'a> = BTreeMap<&'a str, Vec<Range<usize>>>;

/// Whether the source declares exactly one method of this name for the type.
pub fn declares_one(lang: &str, source: &str, host: &str, name: &str) -> Result<bool, String> {
    let mut methods = declarations(lang, source, host)?;
    if methods.is_none() {
        methods = struct_methods(lang, source, host)?;
    }
    let all = methods.as_ref().and_then(|methods| methods.get(name));
    Ok(all.is_some_and(|all| all.len() == 1))
}

/// Match direct members only. Signature and visibility checks belong to the host compiler.
pub(super) fn declarations<'a>(
    lang: &str,
    src: &'a str,
    host: &str,
) -> Result<Option<Methods<'a>>, String> {
    let tree = project::parse(lang, src)?;
    let root = tree.root_node();
    if root.has_error() {
        return Err("cannot parse attachment source".into());
    }
    let mut methods = Methods::new();
    let mut found = false;
    let mut stack = vec![root];
    while let Some(n) = stack.pop() {
        stack.extend(n.named_children(&mut n.walk()));
        let target = match lang {
            "rs" => n.kind() == "trait_item",
            "go" => {
                n.kind() == "type_spec"
                    && n.child_by_field_name("type")
                        .is_some_and(|t| t.kind() == "interface_type")
            }
            _ => matches!(
                n.kind(),
                "class_declaration" | "abstract_class_declaration" | "interface_declaration"
            ),
        };
        if !target
            || !n
                .child_by_field_name("name")
                .is_some_and(|id| &src[id.byte_range()] == host)
        {
            continue;
        }
        if found {
            return Err(format!("ambiguous host {host}"));
        }
        found = true;
        let body = n
            .child_by_field_name("body")
            .or_else(|| n.child_by_field_name("type"))
            .or_else(|| {
                n.named_children(&mut n.walk())
                    .find(|x| x.kind() == "class_body")
            })
            .ok_or_else(|| format!("missing body for {host}"))?;
        for method in body.named_children(&mut body.walk()) {
            if matches!(
                method.kind(),
                "method_declaration"
                    | "function_declaration"
                    | "method_definition"
                    | "method_signature"
                    | "abstract_method_signature"
                    | "function_item"
                    | "function_signature_item"
                    | "method_elem"
            ) {
                let Some(id) = method.child_by_field_name("name") else {
                    continue;
                };
                methods
                    .entry(&src[id.byte_range()])
                    .or_default()
                    .push(id.start_byte()..method.end_byte());
            }
        }
    }
    Ok(found.then_some(methods))
}

/// `Host` in the Go methods `func (s *Host) name()` and `func (s Host[T]) name()`.
pub(super) fn receiver<'a>(method: tree_sitter::Node, src: &'a str) -> Option<&'a str> {
    let ty = without_arguments(receiver_type(method)?);
    Some(&src[ty.byte_range()])
}

/// `Host` or `Host[T]` in a Go method.
fn receiver_type(method: tree_sitter::Node) -> Option<tree_sitter::Node> {
    let ty = first(method.child_by_field_name("receiver")?)?.child_by_field_name("type")?;
    match ty.kind() {
        "pointer_type" => first(ty),
        _ => Some(ty),
    }
}

/// What stands first in a node, without comments.
fn first(n: tree_sitter::Node) -> Option<tree_sitter::Node> {
    let mut all = n.walk();
    let found = n.named_children(&mut all).find(|n| !n.is_extra());
    found
}

/// The type in `func (s *Host[T]) name()` of Go and `impl Host<T> { fn name() }`
/// of Rust.
fn implemented<'t>(lang: &str, method: tree_sitter::Node<'t>) -> Option<tree_sitter::Node<'t>> {
    match (lang, method.kind()) {
        ("go", "method_declaration") => receiver_type(method),
        ("rs", "function_item") => {
            let of = method.parent()?.parent()?;
            let of = Some(of).filter(|of| of.kind() == "impl_item")?;
            of.child_by_field_name("type")
        }
        _ => None,
    }
}

/// Whether the method whose name stands at `at` is one of a Go or Rust type with
/// arguments, such as `Jar<T>`.
pub(super) fn has_arguments(lang: &str, src: &str, at: usize) -> Result<bool, String> {
    let tree = project::parse(lang, src)?;
    let mut node = tree.root_node().descendant_for_byte_range(at, at);
    while let Some(n) = node {
        if let Some(ty) = implemented(lang, n) {
            return Ok(without_arguments(ty) != ty);
        }
        node = n.parent();
    }
    Ok(false)
}

/// `Jar` in the Go type `Jar[T]` and the Rust type `Jar<T>`.
fn without_arguments(ty: tree_sitter::Node) -> tree_sitter::Node {
    let generic = Some(ty).filter(|ty| ty.kind() == "generic_type");
    generic
        .and_then(|ty| ty.child_by_field_name("type"))
        .unwrap_or(ty)
}

/// Methods declared for a Go or Rust struct, which are outside its declaration.
/// None if the source does not declare the struct.
pub(super) fn struct_methods<'a>(
    lang: &str,
    src: &'a str,
    host: &str,
) -> Result<Option<Methods<'a>>, String> {
    let (found, methods) = methods_outside(lang, src, host)?;
    Ok(found.then_some(methods))
}

/// [`struct_methods`], and whether the source declares the struct.
pub(super) fn methods_outside<'a>(
    lang: &str,
    src: &'a str,
    host: &str,
) -> Result<(bool, Methods<'a>), String> {
    let tree = project::parse(lang, src)?;
    let mut methods = Methods::new();
    // Those of `impl Jar<u8>`, which has a name with arguments.
    let mut special = Methods::new();
    let mut found = false;
    let mut stack = vec![tree.root_node()];
    while let Some(n) = stack.pop() {
        // In Go, a type in the body of a function is another one.
        if lang != "go" || matches!(n.kind(), "source_file" | "type_declaration") {
            stack.extend(n.named_children(&mut n.walk()));
        }
        let name = n.child_by_field_name("name");
        let owner = match (lang, n.kind()) {
            ("go", "type_spec") | ("rs", "struct_item" | "enum_item" | "union_item") => {
                found |= name.is_some_and(|id| &src[id.byte_range()] == host);
                continue;
            }
            _ => implemented(lang, n),
        };
        let Some((owner, name)) = owner.zip(name) else {
            continue;
        };
        let plain = without_arguments(owner);
        if &src[plain.byte_range()] == host {
            // A method of Go has the arguments always.
            let methods = if lang == "rs" && plain != owner {
                &mut special
            } else {
                &mut methods
            };
            methods
                .entry(&src[name.byte_range()])
                .or_default()
                .push(name.start_byte()..n.end_byte());
        }
    }
    // `impl Jar` is for the usual one if the parameters have defaults.
    for (name, places) in special {
        methods.entry(name).or_insert(places);
    }
    Ok((found, methods))
}

pub fn discover(m: &Model, go: bool, base: &str) -> Result<String, String> {
    let mut text = format!(
        "model: {}\n{base}state: {}\n",
        bind::word(&m.name),
        m.slots
            .iter()
            .map(|s| s.name.as_str())
            .collect::<Vec<_>>()
            .join(" ")
    );
    let mut used = std::collections::BTreeSet::new();
    for key in bind::action_keys(m)? {
        let mut name = key.rsplit('.').next().unwrap().to_owned();
        if go {
            name.get_mut(..1)
                .ok_or_else(|| format!("unsupported action {key}"))?
                .make_ascii_uppercase();
        }
        if !used.insert(name.clone()) {
            return Err(format!("ambiguous action {name}, map actions explicitly"));
        }
        text.push_str(&format!("action.{key}: {name}\n"));
    }
    Ok(text)
}
