//! Inventory roots first. Link includes and validate contracts only after selection.
use super::{parse_args, usage, Args, ExitCode};
use qedo_checker::conform::project::Catalog;
use qedo_core::ast::ItemKind;
use serde_json::json;
use std::path::{Path, PathBuf};

struct Entry {
    name: String,
    path: PathBuf,
    line: usize,
    default: bool,
    catalog: usize,
    standalone: Option<String>,
}

/// A model in a file that can have several.
pub(super) struct Section {
    pub name: String,
    /// Where its name is. Everything before the first model belongs to that.
    pub header: usize,
    pub range: std::ops::Range<usize>,
}

/// The models of a `.qed` file. None if no line names one.
pub(super) fn sections(src: &str) -> Vec<Section> {
    let model = qedo_core::parse(src).model;
    let headers: Vec<_> = model
        .items
        .iter()
        .filter_map(|item| {
            let ItemKind::Model(name) = &item.kind else {
                return None;
            };
            // Its annotations stand above it.
            let tags = model.annotations_for(item.span).iter();
            let start = tags.map(|tag| tag.span.start).min();
            let header = item.span.start as usize;
            Some((
                start.map_or(header, |start| start as usize),
                header,
                name.value.clone(),
            ))
        })
        .collect();
    let end = |i: usize| headers.get(i + 1).map_or(src.len(), |next| next.0);
    let models = headers.iter().enumerate();
    models
        .map(|(i, (start, header, name))| Section {
            name: name.clone(),
            header: *header,
            range: if i == 0 { 0 } else { *start }..end(i),
        })
        .collect()
}

fn standalone(path: &Path) -> Result<Vec<Entry>, String> {
    let src = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let entries = sections(&src).into_iter().map(|section| Entry {
        name: section.name,
        path: path.into(),
        line: line_of(&src, section.header),
        default: false,
        catalog: 0,
        standalone: Some(src[section.range].into()),
    });
    Ok(entries.collect())
}

/// The number of the line with the byte at `offset`.
pub(super) fn line_of(text: &str, offset: usize) -> usize {
    let before = &text.as_bytes()[..offset.min(text.len())];
    before.iter().filter(|b| **b == b'\n').count() + 1
}

pub fn exact(path: &str, name: &str) -> Result<String, ExitCode> {
    let mut selected = standalone(Path::new(path))
        .map_err(failure)?
        .into_iter()
        .filter(|e| e.name == name);
    match (selected.next(), selected.next()) {
        (Some(entry), None) => Ok(entry.standalone.unwrap()),
        _ => Err(failure(format!("{path}: expected one model named {name}"))),
    }
}

// One row of the glob matching table. '?' consumes a Unicode scalar.
fn matches(pattern: &str, name: &str) -> bool {
    let mut row = vec![false; name.chars().count() + 1];
    row[0] = true;
    for p in pattern.chars() {
        let mut previous = row[0];
        row[0] &= p == '*';
        for (i, c) in name.chars().enumerate() {
            let old = row[i + 1];
            row[i + 1] = if p == '*' {
                old || row[i]
            } else {
                previous && (p == '?' || p == c)
            };
            previous = old;
        }
    }
    *row.last().unwrap()
}

fn select(args: &Args) -> Result<(Vec<Catalog>, Vec<Entry>), String> {
    let patterns = |flag: &str| {
        args.values
            .iter()
            .filter(|(k, _)| k == flag)
            .map(|(_, v)| v.as_str())
            .collect::<Vec<_>>()
    };
    let include = patterns("--model");
    let exclude = patterns("--exclude-model");
    if args.flag("--all") && !include.is_empty() {
        return Err("choose --all or --model".into());
    }
    let mut catalogs = vec![];
    let mut entries = vec![];
    for input in &args.files {
        let catalog = Catalog::new(Path::new(input))?;
        for (name, path, line, default) in catalog.roots() {
            entries.push(Entry {
                name: name.into(),
                path: path.into(),
                line,
                default,
                catalog: catalogs.len(),
                standalone: None,
            });
        }
        for file in &catalog.standalone {
            entries.extend(standalone(file)?);
        }
        catalogs.push(catalog);
    }
    for p in &include {
        if !entries.iter().any(|e| matches(p, &e.name)) {
            return Err(format!("no model matches {p:?}"));
        }
    }
    entries.retain(|e| {
        (include.is_empty() || include.iter().any(|p| matches(p, &e.name)))
            && !exclude.iter().any(|p| matches(p, &e.name))
    });
    if entries.is_empty() {
        return Err("no models selected".into());
    }
    entries.sort_by(|a, b| (&a.name, &a.path, a.line).cmp(&(&b.name, &b.path, b.line)));
    Ok((catalogs, entries))
}

fn failure(message: String) -> ExitCode {
    eprintln!("{message}");
    ExitCode::from(2)
}

/// A model to check. The label names it in messages; the path finds its modules.
pub struct Source {
    pub label: String,
    pub path: String,
    pub text: String,
}

pub fn sources(args: &Args) -> Result<Vec<Source>, ExitCode> {
    let (catalogs, entries) = select(args).map_err(failure)?;
    let mut result = vec![];
    for e in entries {
        let text = match e.standalone {
            Some(s) => s,
            None => {
                catalogs[e.catalog]
                    .load(Some(&e.name))
                    .map_err(failure)?
                    .model
            }
        };
        let path = e.path.display().to_string();
        let label = format!("{path}:{} ({})", e.line, e.name);
        result.push(Source { label, path, text });
    }
    Ok(result)
}

pub fn list(rest: &[String]) -> ExitCode {
    let Some(args) = parse_args(rest, &["--json", "--all"], &["--model", "--exclude-model"]) else {
        return usage();
    };
    if args.files.is_empty() {
        return usage();
    }
    let entries = match select(&args) {
        Ok((_, entries)) => entries,
        Err(e) => return failure(e),
    };
    if args.flag("--json") {
        let rows = entries
            .iter()
            .map(|e| json!({"name":e.name,"file":e.path,"line":e.line,"default":e.default}))
            .collect::<Vec<_>>();
        println!("{}", json!(rows));
    } else {
        for e in entries {
            println!(
                "{}\t{}:{}{}",
                e.name,
                e.path.display(),
                e.line,
                if e.default { " (default)" } else { "" }
            );
        }
    }
    ExitCode::SUCCESS
}
