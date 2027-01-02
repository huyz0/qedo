//! Full-document LSP over stdio. Diagnostics and highlighting use unsaved
//! text. Only an explicit definition request reads implementation sources.
#[path = "lsp/workspace.rs"]
mod workspace;
use lsp_server::{Connection, Message, Notification, Response};
use qedo_checker::compile::references::{is_builtin, resolve, Symbol};
use qedo_core::{
    lexer::{lex, TokenKind},
    Severity, Span,
};
use serde_json::{json, Value};
use std::{collections::BTreeMap, path::PathBuf, process::ExitCode};
use url::Url;

pub(super) fn run() -> ExitCode {
    match serve() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("qedo lsp: {e}");
            ExitCode::FAILURE
        }
    }
}

fn local(uri: &str) -> Option<PathBuf> {
    let url = Url::parse(uri).ok()?;
    if url.host().is_some() {
        return None;
    }
    url.to_file_path().ok()
}

fn serve() -> Result<(), Box<dyn std::error::Error>> {
    let (conn, threads) = Connection::stdio();
    let init = conn.initialize(json!({
        "textDocumentSync":{"openClose":true,"change":1},
        "completionProvider":{"triggerCharacters":["@"]},
        "semanticTokensProvider":{"legend":{"tokenTypes":["decorator","keyword","string","number"],"tokenModifiers":[]},"full":true},
        "definitionProvider":true,
        "renameProvider":{"prepareProvider":true},
        "hoverProvider":true,
        "documentFormattingProvider":true,
        "documentSymbolProvider":true
    }))?;
    let roots = init["workspaceFolders"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|v| &v["uri"])
        .chain([&init["rootUri"]])
        .filter_map(Value::as_str)
        .filter_map(local)
        .filter_map(|p| p.canonicalize().ok())
        .collect::<Vec<_>>();
    let mut docs = BTreeMap::<String, String>::new();
    for msg in &conn.receiver {
        match msg {
            Message::Request(req) => {
                if conn.handle_shutdown(&req)? {
                    break;
                }
                let uri = req.params["textDocument"]["uri"]
                    .as_str()
                    .unwrap_or_default();
                let workspace = workspace::Workspace {
                    roots: &roots,
                    docs: &docs,
                };
                let result = match (req.method.as_str(), docs.get(uri)) {
                    ("textDocument/semanticTokens/full", Some(src)) => Ok(tokens(src)),
                    ("textDocument/prepareRename", Some(src)) => {
                        workspace.request(src, uri, &req.params, true)
                    }
                    ("textDocument/rename", Some(src)) => {
                        workspace.request(src, uri, &req.params, false)
                    }
                    ("textDocument/hover", Some(src)) => {
                        Ok(hover(src, uri, &req.params["position"]).unwrap_or(Value::Null))
                    }
                    ("textDocument/formatting", Some(src)) => Ok(formatting(src)),
                    ("textDocument/documentSymbol", Some(src)) => Ok(symbols(src)),
                    ("textDocument/completion", Some(src)) => {
                        Ok(completion(src, &req.params["position"]))
                    }
                    ("textDocument/definition", Some(src)) => {
                        definition(src, uri, &req.params["position"], &roots)
                    }
                    _ => {
                        conn.sender.send(
                            Response::new_err(
                                req.id,
                                -32601,
                                "unsupported request or document".into(),
                            )
                            .into(),
                        )?;
                        continue;
                    }
                };
                let resp = match result {
                    Ok(value) => Response::new_ok(req.id, value),
                    Err(msg) => Response::new_err(req.id, -32803, msg),
                };
                conn.sender.send(resp.into())?;
            }
            Message::Notification(note) => {
                let doc = &note.params["textDocument"];
                let Some(uri) = doc["uri"].as_str() else {
                    continue;
                };
                let content = match note.method.as_str() {
                    "textDocument/didOpen" => doc["text"].as_str(),
                    "textDocument/didChange" => note.params["contentChanges"]
                        .as_array()
                        .and_then(|changes| changes.last())
                        .and_then(|c| c["text"].as_str()),
                    "textDocument/didClose" => {
                        docs.remove(uri);
                        None
                    }
                    _ => continue,
                };
                let problems = if let Some(src) = content {
                    docs.insert(uri.into(), src.into());
                    diagnostics(src, uri)
                } else {
                    Vec::new()
                };
                conn.sender.send(
                    Notification::new(
                        "textDocument/publishDiagnostics".into(),
                        json!({"uri":uri,"diagnostics":problems}),
                    )
                    .into(),
                )?;
            }
            _ => (),
        }
    }
    drop(conn);
    threads.join()?;
    Ok(())
}

fn spans(symbol: &Symbol) -> impl Iterator<Item = Span> + '_ {
    std::iter::once(symbol.declaration).chain(symbol.uses.iter().copied())
}

fn symbol_at<'a>(symbols: &'a [Symbol], src: &str, pos: &Value) -> Option<(&'a Symbol, Span)> {
    let at = cursor(src, pos)?;
    symbols.iter().filter(|s| !s.ambiguous).find_map(|s| {
        spans(s)
            .find(|span| span.range().contains(&at))
            .map(|span| (s, span))
    })
}

fn rename(
    src: &str,
    uri: &str,
    params: &Value,
    prepare: bool,
    workspace: &workspace::Workspace,
) -> Result<Value, String> {
    let symbols = resolve(src).unwrap_or_default();
    let Some((symbol, selected)) =
        symbol_at(&symbols, src, &params["position"]).filter(|(s, _)| s.kind != "property")
    else {
        return Ok(Value::Null);
    };
    // Built-in actor IDs, process entry and primitive types take precedence even when
    // the reference index finds a declaration with the same spelling.
    let implicit = |n: &str| {
        matches!(
            (symbol.kind, n),
            (_, "id" | "bool" | "int") | ("then", "start")
        ) || (symbol.kind != "then" && is_builtin(n))
    };
    if implicit(&src[symbol.declaration.range()]) {
        return Ok(Value::Null);
    }
    if prepare {
        return Ok(range(src, selected));
    }
    let name = params["newName"].as_str().unwrap_or_default();
    if implicit(name) {
        return Err("Cannot rename to or from an implicit Qedo name.".into());
    }
    if matches!(name, "me" | "_")
        || !lex(name)
            .0
            .first()
            .is_some_and(|t| t.kind == TokenKind::Ident && t.span.range() == (0..name.len()))
    {
        return Err("Choose a valid Qedo identifier.".into());
    }
    let mut edits = spans(symbol).collect::<Vec<_>>();
    edits.sort_by_key(|s| s.start);
    edits.dedup();
    let mut proposed = String::new();
    let mut from = 0;
    for span in &edits {
        proposed.push_str(&src[from..span.start as usize]);
        proposed.push_str(name);
        from = span.end as usize;
    }
    proposed.push_str(&src[from..]);

    // As in Studio, compare every binding, including unedited names that
    // could be captured by the new declaration.
    let delta = name.len() as i64 - symbol.declaration.range().len() as i64;
    let shift = |p: u32| i64::from(p) + delta * edits.partition_point(|e| e.end <= p) as i64;
    let same = |a: &Symbol, b: &Symbol| {
        a.kind == b.kind
            && a.ambiguous == b.ambiguous
            && a.uses.len() == b.uses.len()
            && spans(a).zip(spans(b)).all(|(x, y)| {
                (shift(x.start), shift(x.end)) == (i64::from(y.start), i64::from(y.end))
            })
    };
    if !resolve(&proposed).is_some_and(|after| {
        after.len() == symbols.len() && symbols.iter().zip(&after).all(|(a, b)| same(a, b))
    }) {
        return Err(
            "This name would change a binding or conflict with another declaration.".into(),
        );
    }
    // The index deliberately skips lowering. Check the actual compiler
    // too, including references resolved only during module expansion.
    let invalid = |text: &str| diagnostics(text, uri).iter().any(|d| d["severity"] == 1);
    if invalid(&proposed) && !invalid(src) {
        return Err("This rename would introduce a compiler error.".into());
    }
    let changes = edits
        .into_iter()
        .map(|span| json!({"range":range(src,span),"newText":name}))
        .collect::<Vec<_>>();
    let mut changes = json!({(uri):changes});
    if qedo_core::modules::exports(&mut qedo_core::parse(src).model)
        .iter()
        .any(|n| n.span == symbol.declaration)
    {
        workspace.extend(
            uri,
            &src[symbol.declaration.range()],
            name,
            &proposed,
            &mut changes,
        )?;
    }
    Ok(json!({"changes":changes}))
}

// Show the written declaration. The reference index's internal receiver type
// can describe just the element of a collection, not its full declared type.
fn hover(src: &str, uri: &str, pos: &Value) -> Option<Value> {
    let symbols = resolve(src)?;
    let (symbol, span) = symbol_at(&symbols, src, pos)?;
    let start = src[..symbol.declaration.start as usize]
        .rfind('\n')
        .map_or(0, |i| i + 1);
    let mut value = src[start..].lines().next()?.trim().to_owned();
    if matches!(symbol.kind, "def" | "const" | "local") {
        let path = local(uri);
        let load = path.as_ref().and_then(|p| p.to_str()).map(super::loader);
        let parsed = qedo_core::refine::parse(src, load.as_ref().map(|f| f as _));
        if !parsed.has_errors() {
            if let Some(ty) =
                qedo_checker::compile::inferred_type(src, &parsed.model, symbol.declaration)
            {
                value.push_str(&format!("\nInferred type: {ty}"));
            }
        }
    }
    let mut docs = src[..start]
        .lines()
        .rev()
        .map_while(|line| line.trim().strip_prefix('#').map(str::trim))
        .collect::<Vec<_>>();
    if !docs.is_empty() {
        docs.reverse();
        value.push_str("\n\n");
        value.push_str(&docs.join("\n"));
    }
    Some(json!({"contents":{"kind":"plaintext","value":value},"range":range(src,span)}))
}

// The client owns the unsaved buffer. A formatting request only proposes
// edits, and diagnostics already explain incomplete syntax.
fn formatting(src: &str) -> Value {
    match qedo_core::format::format(src) {
        Ok(text) if text != src => json!([{
            "range": range(src, Span::new(0, src.len())),
            "newText": text,
        }]),
        _ => json!([]),
    }
}

fn position(head: &str) -> [usize; 2] {
    [
        head.matches('\n').count(),
        head.rsplit('\n').next().unwrap().encode_utf16().count(),
    ]
}
fn range(src: &str, span: Span) -> Value {
    let point = |at: u32| {
        let [line, character] = position(&src[..at as usize]);
        json!({"line":line,"character":character})
    };
    json!({"start":point(span.start),"end":point(span.end)})
}
fn cursor(src: &str, pos: &Value) -> Option<usize> {
    let mut lines = src.split_inclusive('\n');
    let mut start = 0;
    for _ in 0..pos["line"].as_u64()? {
        start += lines.next()?.len();
    }
    let line = lines
        .next()
        .unwrap_or_default()
        .trim_end_matches(['\r', '\n']);
    let col = pos["character"].as_u64()? as usize;
    let prefix = line.encode_utf16().take(col).collect::<Vec<_>>();
    if prefix.len() != col {
        return None;
    }

    Some(start + String::from_utf16(&prefix).ok()?.len())
}

fn diagnostics(src: &str, uri: &str) -> Vec<Value> {
    let mut p = match local(uri).as_ref().and_then(|path| path.to_str()) {
        Some(path) => qedo_core::refine::parse(src, Some(&super::loader(path))),
        None => qedo_core::refine::parse(src, None),
    };
    if !p.has_errors() {
        if let Err(errors) = qedo_checker::compile::compile(src, &p.model) {
            p.diagnostics.extend(errors);
        }
    }
    p.diagnostics
        .into_iter()
        .map(|d| {
            let severity = match d.severity {
                Severity::Error => 1,
                Severity::Warning => 2,
            };
            json!({
                "range":range(src,d.span),
                "severity":severity,
                "source":"qedo",
                "message":d.message
            })
        })
        .collect()
}

fn completion(src: &str, pos: &Value) -> Value {
    let Some(at) = cursor(src, pos) else {
        return json!([]);
    };
    let line = src[..at].rsplit('\n').next().unwrap().trim_start();
    let Some(prefix) = line.strip_prefix('@') else {
        return json!([]);
    };
    let items = [
        "location", "bind", "action", "field", "reset", "observe", "commit", "ignore",
    ]
    .into_iter()
    .filter(|name| name.starts_with(prefix))
    .map(|name| json!({"label":name,"kind":14}))
    .collect::<Vec<_>>();
    json!(items)
}

fn tokens(src: &str) -> Value {
    let mut data = Vec::new();
    let mut prev = 0;
    let mut iter = lex(src).0.into_iter().peekable();
    while let Some(tok) = iter.next() {
        let mut span = tok.span;
        let kind = match tok.kind {
            TokenKind::AtSign => {
                if let Some(next) =
                    iter.next_if(|n| n.span.start == span.end && n.kind == TokenKind::Ident)
                {
                    span = span.to(next.span);
                }
                0
            }
            TokenKind::Str => 2,
            TokenKind::Int => 3,
            k if k.is_keyword() => 1,
            _ => continue,
        };
        let start = span.start as usize;
        let [line, col] = position(&src[prev..start]);
        data.extend([line, col, src[span.range()].encode_utf16().count(), kind, 0]);
        prev = start;
    }
    json!({"data":data})
}

/// The outline of a model: what it declares, and the parts of its actors.
fn symbols(src: &str) -> Value {
    use qedo_core::ast::{ActorItem, ItemKind};
    // The numbers of the protocol for kinds of symbols.
    const MODULE: u8 = 2;
    const CLASS: u8 = 5;
    const METHOD: u8 = 6;
    const RULE: u8 = 7;
    const FIELD: u8 = 8;
    const ENUM: u8 = 10;
    const CHANNEL: u8 = 11;
    const FUNCTION: u8 = 12;
    const VARIABLE: u8 = 13;
    const CONSTANT: u8 = 14;
    const EVENT: u8 = 24;
    let symbol = |name: &str, kind: u8, at: Span, whole: Span, children: Vec<Value>| {
        json!({
            // Editors refuse an empty name, which a new rule has at first.
            "name":if name.is_empty() { "(no name)" } else { name },
            "kind":kind,
            "range":range(src, whole),
            "selectionRange":range(src, at),
            "children":children
        })
    };
    let part = |item: &ActorItem| {
        let (name, kind, at, whole) = match item {
            ActorItem::Var(v) => (v.name.name.as_str(), VARIABLE, v.name.span, v.span),
            ActorItem::Def(d) => (d.name.name.as_str(), FUNCTION, d.name.span, d.span),
            ActorItem::Action(a) => (a.name.name.as_str(), METHOD, a.name.span, a.span),
            ActorItem::Timer { name, span, .. } => (name.name.as_str(), FIELD, name.span, *span),
            ActorItem::Process { span, .. } => ("process", METHOD, *span, *span),
            ActorItem::Handler(h) => (&src[h.event.span.range()], EVENT, h.event.span, h.span),
            _ => return None,
        };
        Some(symbol(name, kind, at, whole, vec![]))
    };
    let all = qedo_core::parse(src).model.items;
    let items = all.iter().filter_map(|item| {
        let mut children = vec![];
        let (name, kind, at) = match &item.kind {
            ItemKind::Use {
                alias: Some(name), ..
            } => (&name.name, MODULE, name.span),
            ItemKind::Const { name, .. } => (&name.name, CONSTANT, name.span),
            ItemKind::Type { name, .. } => (&name.name, ENUM, name.span),
            ItemKind::Var(v) => (&v.name.name, VARIABLE, v.name.span),
            ItemKind::Def(d) => (&d.name.name, FUNCTION, d.name.span),
            ItemKind::Action(a) => (&a.name.name, METHOD, a.name.span),
            ItemKind::Channel(c) => (&c.name.name, CHANNEL, c.name.span),
            ItemKind::Actor(a) => {
                children = a.items.iter().filter_map(part).collect();
                (&a.name.name, CLASS, a.name.span)
            }
            ItemKind::Monitor(m) => (&m.name.value, RULE, m.name.span),
            ItemKind::Expect { name, .. } | ItemKind::Scenario { name, .. } => {
                (&name.value, RULE, name.span)
            }
            _ => return None,
        };
        Some(symbol(name, kind, at, item.span, children))
    });
    items.collect()
}

fn definition(src: &str, uri: &str, pos: &Value, roots: &[PathBuf]) -> Result<Value, String> {
    use qedo_checker::conform::native;
    use qedo_core::ast::{ActionDecl, ActorItem, ItemKind};
    let Some(at) = cursor(src, pos) else {
        return Ok(Value::Null);
    };
    let parsed = qedo_core::parse(src);
    if parsed.has_errors() {
        return Ok(Value::Null);
    }
    let mut model = parsed.model;
    let selected = |a: &ActionDecl| {
        let header = a.span.start as usize..a.name.span.end as usize;
        header.contains(&at)
            || model
                .annotations
                .get(&a.span.start)
                .into_iter()
                .flatten()
                .any(|tag| tag.span.range().contains(&at))
    };
    // Navigation must work while other actions are still being mapped.
    // Keep only the selected declaration and its inherited defaults.
    model.items.retain_mut(|item| match &mut item.kind {
        ItemKind::Model(_) => true,
        ItemKind::Action(a) => selected(a),
        ItemKind::Actor(actor) => {
            actor.items.retain(|member| match member {
                ActorItem::Action(a) => selected(a),
                _ => false,
            });
            !actor.items.is_empty()
        }
        _ => false,
    });
    if model
        .items
        .iter()
        .all(|item| matches!(item.kind, ItemKind::Model(_)))
    {
        return Ok(Value::Null);
    }
    if model.annotations.is_empty() {
        return Ok(Value::Null);
    }
    let Some(path) = local(uri) else {
        return Ok(Value::Null);
    };
    let Some(dir) = path.parent().and_then(|d| d.canonicalize().ok()) else {
        return Ok(Value::Null);
    };
    let Some(root) = roots.iter().find(|root| dir.starts_with(root)) else {
        return Ok(Value::Null);
    };
    let plan = native::workspace_bindings(&path, &model, Some(root))?;
    let Some((key, mut target)) = plan.actions.into_iter().next() else {
        return Ok(Value::Null);
    };
    native::resolve(&key, &mut target)?;
    let file = target.method_file();
    let text = std::fs::read_to_string(file).map_err(|e| e.to_string())?;
    let start = target.definition.unwrap();
    let method = target.method.as_deref().unwrap();
    let end = start + method.len();
    if text.get(start..end) != Some(method) {
        return Err("definition changed, try again".into());
    }
    let link = Url::from_file_path(file).map_err(|_| "invalid source path")?;
    Ok(json!({"uri":link.as_str(),"range":range(&text,Span::new(start,end))}))
}
