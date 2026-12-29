//! Inventory roots first. Link includes and validate contracts only after selection.
use super::{parse_args, usage, Args, ExitCode};
use qedo_checker::conform::project::Catalog;
use qedo_core::ast::ItemKind;
use serde_json::json;
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};

struct Entry {
    name: String,
    path: PathBuf,
    line: usize,
    default: bool,
    catalog: usize,
    /// The text of a model in a `.qed` file, and its first line there.
    standalone: Option<(String, usize)>,
}

/// The most lines of an annotation above a model after a mistake.
const MOST_LINES: usize = 50;

/// A model in a file that can have several.
pub(super) struct Section {
    pub name: String,
    /// Where its `model` line is.
    pub header: usize,
    pub range: std::ops::Range<usize>,
}

/// The models of a `.qed` file. None if no line names one. A mistake in one of
/// them hides none after it.
pub(super) fn sections(src: &str) -> Vec<Section> {
    let parsed = qedo_core::parse(src);
    let mut headers = BTreeMap::new();
    for item in &parsed.model.items {
        if let ItemKind::Model(name) = &item.kind {
            // Its annotations stand above it.
            let tags = parsed.model.annotations_for(item.span).iter();
            let start = tags.map(|tag| tag.span.start).min();
            let header = item.span.start;
            let start = start.unwrap_or(header).min(header) as usize;
            headers.insert(header as usize, (start, name.value.clone()));
        }
    }
    if parsed.has_errors() {
        // After a bracket without its end, the parser finds no more of them.
        for (at, line) in lines(src) {
            let name = line.strip_prefix("model").map(str::trim_start);
            if let Some(name) = name.and_then(|name| name.strip_prefix('"')) {
                let name = name.split('"').next().unwrap_or("").to_owned();
                headers.entry(at).or_insert((at, name));
            }
        }
    }
    let mut sections: Vec<Section> = vec![];
    for (header, (start, name)) in headers {
        // The first model has all that stands before it, and a later one the
        // comments and annotations above it.
        let start = match sections.last_mut() {
            None => 0,
            Some(before) => {
                let start = above(src, start);
                before.range.end = start;
                start
            }
        };
        let range = start..src.len();
        sections.push(Section {
            name,
            header,
            range,
        });
    }
    sections
}

/// The lines of a text, each with where it starts.
fn lines(src: &str) -> impl Iterator<Item = (usize, &str)> {
    let mut at = 0;
    src.split_inclusive('\n').map(move |line| {
        at += line.len();
        (at - line.len(), line)
    })
}

/// The lines before `end`, from the last one, each with where it starts.
fn lines_before(src: &str, end: usize) -> impl Iterator<Item = (usize, &str)> {
    let mut end = end;
    std::iter::from_fn(move || {
        let start = src[..end.checked_sub(1)?]
            .rfind('\n')
            .map_or(0, |at| at + 1);
        let line = &src[start..end];
        end = start;
        Some((start, line))
    })
}

/// Where the comments and annotations start that end at `end`.
fn above(src: &str, end: usize) -> usize {
    let (mut start, mut from, mut apart) = (end, end, false);
    while let Some((at, line)) = lines_before(src, from).next() {
        from = at;
        let line = line.trim();
        if line.is_empty() {
            apart = true;
            continue;
        }
        if !line.starts_with('#') {
            match annotation(src, at + src[at..].find(line).unwrap_or(0) + line.len()) {
                Some(first) => from = first,
                // One without its end is a mistake of the model that it touches.
                None if line.starts_with('@') && !apart => (),
                None => break,
            }
        }
        start = from;
    }
    start
}

/// Where the annotation starts that ends at `end`. It can have several lines.
fn annotation(src: &str, end: usize) -> Option<usize> {
    let mut lines = lines_before(src, end).take(MOST_LINES);
    let (start, _) = lines.find(|(_, line)| line.trim_start().starts_with('@'))?;
    let (mut open, mut quoted, mut escaped) = (0, false, false);
    let text = src[start..end].trim();
    for (at, c) in text.char_indices() {
        match c {
            _ if escaped => escaped = false,
            '\\' if quoted => escaped = true,
            '"' => quoted = !quoted,
            '(' if !quoted => open += 1,
            ')' if !quoted => {
                open -= 1;
                if open == 0 {
                    return (at + 1 == text.len()).then_some(start);
                }
            }
            '\n' if open == 0 => return None,
            _ => (),
        }
    }
    (open == 0).then_some(start)
}

fn standalone(path: &Path) -> Result<Vec<Entry>, String> {
    let src = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let entries = sections(&src).into_iter().map(|section| Entry {
        name: section.name,
        path: path.into(),
        line: line_of(&src, section.header),
        default: false,
        catalog: 0,
        standalone: Some((
            src[section.range.clone()].into(),
            line_of(&src, section.range.start),
        )),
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
        (Some(entry), None) => Ok(entry.standalone.unwrap().0),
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
        // The lines in messages count from there.
        let (text, first) = match e.standalone {
            Some((text, 1)) => (text, e.line),
            Some(later) => later,
            None => {
                let loaded = catalogs[e.catalog].load(Some(&e.name));
                (loaded.map_err(failure)?.model, e.line)
            }
        };
        let path = e.path.display().to_string();
        let label = format!("{path}:{first} ({})", e.name);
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
