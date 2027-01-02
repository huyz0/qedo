//! Cross-file edits for top-level declarations named by file imports.
use super::{cursor, local, range, rename, Span, Url, Value};
use qedo_core::modules::{exports, imported_names};
use serde_json::json;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

pub(super) struct Workspace<'a> {
    pub roots: &'a [PathBuf],
    pub docs: &'a BTreeMap<String, String>,
}

fn absolute(path: &Path) -> Option<PathBuf> {
    path.canonicalize()
        .ok()
        .or_else(|| Some(path.parent()?.canonicalize().ok()?.join(path.file_name()?)))
}

impl Workspace<'_> {
    fn inside(&self, path: &Path) -> bool {
        self.roots.iter().any(|root| path.starts_with(root))
    }

    fn open(&self, path: &Path) -> Option<(&str, &str)> {
        self.docs.iter().find_map(|(uri, text)| {
            (absolute(&local(uri)?)? == path).then_some((uri.as_str(), text.as_str()))
        })
    }

    fn read(&self, path: &Path) -> Option<(String, String)> {
        if let Some((uri, text)) = self.open(path) {
            return Some((uri.into(), text.into()));
        }
        if !self.inside(path) || !path.is_file() {
            return None;
        }
        Some((
            Url::from_file_path(path).ok()?.into(),
            fs::read_to_string(path).ok()?,
        ))
    }

    fn references(&self, file: &Path, text: &str) -> Vec<(String, qedo_core::ast::Ident)> {
        let load = |path: &str| {
            file.parent()
                .and_then(|dir| absolute(&dir.join(path)))
                .and_then(|p| self.read(&p))
                .map(|(_, s)| s)
                .ok_or_else(|| "Unknown module".into())
        };
        imported_names(qedo_core::parse(text).model, &load)
    }

    pub(super) fn request(
        &self,
        src: &str,
        uri: &str,
        params: &Value,
        prepare: bool,
    ) -> Result<Value, String> {
        if let (Some(file), Some(at)) = (local(uri), cursor(src, &params["position"])) {
            let imported = self.references(&file, src);
            if let Some((path, n)) = imported
                .into_iter()
                .find(|(_, n)| n.span.range().contains(&at))
            {
                let Some((target, text)) = file
                    .parent()
                    .and_then(|p| absolute(&p.join(path)))
                    .and_then(|p| self.read(&p))
                else {
                    return Ok(Value::Null);
                };
                let Some(decl) = exports(&mut qedo_core::parse(&text).model)
                    .into_iter()
                    .find(|d| d.name == n.name)
                else {
                    return Ok(Value::Null);
                };
                let mut query = params.clone();
                query["position"] = range(&text, decl.span)["start"].take();
                let edit = rename(&text, &target, &query, prepare, self)?;
                if edit.is_null() {
                    return Ok(edit);
                }
                if prepare {
                    return Ok(range(src, n.span));
                }
                if edit["changes"][uri].is_null() {
                    return Err("Cannot resolve the importing document.".into());
                }
                return Ok(edit);
            }
        }
        rename(src, uri, params, prepare, self)
    }

    fn files(&self) -> Result<BTreeSet<PathBuf>, String> {
        let mut paths: BTreeSet<_> = self
            .docs
            .keys()
            .filter_map(|uri| absolute(&local(uri)?))
            .collect();
        let mut dirs = self.roots.to_vec();
        while let Some(dir) = dirs.pop() {
            let entries = fs::read_dir(&dir).map_err(|e| e.to_string())?;
            for entry in entries {
                let entry = entry.map_err(|e| e.to_string())?;
                let ty = entry.file_type().map_err(|e| e.to_string())?;
                let p = entry.path();
                if ty.is_dir() {
                    if !matches!(
                        entry.file_name().to_str(),
                        Some(".git" | "target" | "node_modules")
                    ) {
                        dirs.push(p);
                    }
                } else if ty.is_file() && p.extension().is_some_and(|e| e == "qed") {
                    paths.insert(p);
                }
            }
        }
        Ok(paths)
    }

    pub(super) fn extend(
        &self,
        uri: &str,
        old: &str,
        new: &str,
        proposed: &str,
        changes: &mut Value,
    ) -> Result<(), String> {
        let Some(target) = local(uri).and_then(|p| absolute(&p)) else {
            return Ok(());
        };
        let mut updated = BTreeMap::from([(target.clone(), proposed.to_string())]);
        for file in self.files()? {
            if file == target {
                continue;
            }
            let Some((url, text)) = self.read(&file) else {
                continue;
            };
            if !text.contains("use") {
                continue;
            }

            let Some(dir) = file.parent() else {
                continue;
            };
            let mut spans: Vec<Span> = self
                .references(&file, &text)
                .into_iter()
                .filter_map(|(path, n)| {
                    if n.name != old {
                        return None;
                    }
                    (absolute(&dir.join(path))? == target).then_some(n.span)
                })
                .collect();
            if spans.is_empty() {
                continue;
            }
            spans.sort_by_key(|s| s.start);
            spans.dedup();
            let mut next = text.clone();
            let mut edits = vec![];
            for span in spans.into_iter().rev() {
                if text.get(span.range()) != Some(old) {
                    return Err("Cannot locate an imported name.".into());
                }
                next.replace_range(span.range(), new);
                edits.push(json!({"range":range(&text,span),"newText":new}));
            }
            changes[url] = Value::Array(edits);
            updated.insert(file, next);
        }
        // Check all affected importers against a single proposed snapshot.
        for (file, text) in &updated {
            if file == &target {
                continue;
            }
            let load = |name: &str| {
                let path = file
                    .parent()
                    .and_then(|dir| absolute(&dir.join(name)))
                    .ok_or("Unknown module")?;
                updated
                    .get(&path)
                    .cloned()
                    .or_else(|| self.read(&path).map(|(_, s)| s))
                    .ok_or_else(|| "Module outside workspace".to_string())
            };
            let parsed = qedo_core::refine::parse(text, Some(&load));
            if parsed.has_errors() || qedo_checker::compile::compile(text, &parsed.model).is_err() {
                return Err(format!("Cannot validate the rename in {}.", file.display()));
            }
        }
        Ok(())
    }
}
