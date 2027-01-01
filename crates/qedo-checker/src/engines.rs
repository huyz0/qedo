//! Common solver selection and structured results for Studio and the CLI.
use crate::{ir::Model, value::Value, witness::Starts};
use qedo_core::ast::{self, ItemKind};
use qedo_induct::{find, prove, Ask, Bounds, Found, Limits, Setting, Verdict};
use serde_json::json;
use std::{collections::BTreeSet, time::Duration};

/// None for explicit checking, true for bounded search, false for induction.
pub fn requested(ast: &ast::Model) -> Result<Option<bool>, &'static str> {
    use qedo_core::ast::{CheckItem, ExprKind};
    let mut engines = Vec::new();
    for item in &ast.items {
        if let ItemKind::Check(items) = &item.kind {
            for setting in items {
                if let CheckItem::Setting {
                    words,
                    value: Some(v),
                    ..
                } = setting
                {
                    if let ExprKind::Name(n) = &v.kind {
                        if words.iter().map(|w| w.name.as_str()).eq(["engine"]) {
                            engines.push(n.name.as_str());
                        }
                    }
                }
            }
        }
    }
    let symbolic = match engines.as_slice() {
        ["symbolic"] => true,
        ["induct"] => false,
        _ if engines.iter().any(|e| matches!(*e, "symbolic" | "induct")) => {
            return Err("choose only one engine in a check block")
        }
        _ => return Ok(None),
    };
    Ok(Some(symbolic))
}

#[derive(Clone, Copy)]
pub enum Engine {
    Induct,
    Symbolic(usize),
}

pub fn select(
    ast: &ast::Model,
    models: &[Model],
    symbolic: bool,
    depth: Option<usize>,
) -> Result<Option<Engine>, &'static str> {
    if ast
        .items
        .iter()
        .any(|i| matches!(i.kind, ItemKind::Scenario { .. }))
    {
        return Err("proof engines do not check scenarios. Use engine explore");
    }
    if !symbolic {
        if models.iter().any(|m| m.settings.max_depth.is_some()) {
            return Err("induction has no max depth. Use engine symbolic for a bounded search");
        }
        return Ok(Some(Engine::Induct));
    }
    // Configuration searches still need an explicit witness.
    let mut rules = models
        .iter()
        .flat_map(|m| &m.properties)
        .flat_map(|p| &p.instances)
        .peekable();
    if rules.peek().is_some() && rules.all(|r| matches!(r.check, crate::ir::Check::Possible(_))) {
        return Ok(None);
    }
    let depth = match depth {
        Some(n) => n,
        None => {
            let depths: BTreeSet<_> = models
                .iter()
                .map(|m| m.settings.max_depth.unwrap_or(10))
                .collect();
            if depths.len() != 1 {
                return Err("symbolic search needs one max depth for the sweep. Set --max-depth");
            }
            *depths.first().unwrap()
        }
    };
    Ok(Some(Engine::Symbolic(depth)))
}

fn unpack<T>(result: std::io::Result<Result<T, (String, usize)>>) -> Result<T, String> {
    result
        .map_err(|e| e.to_string())?
        .map_err(|(why, line)| format!("Unsupported at line {line}: {why}"))
}

/// A proof or bounded search does not produce an explicit graph. Only mark a
/// violation after replaying the solver's example in the checker.
pub fn solve(
    src: &str,
    ast: &ast::Model,
    models: &[Model],
    engine: Engine,
    time: Duration,
    ask: Ask,
) -> Result<(u8, String), String> {
    let mut starts = Starts::new(src, ast);
    let sizes = models.iter().map(|m| Setting {
        constants: m
            .sweep
            .iter()
            .filter_map(|(name, value)| match value {
                Value::Int(n) => Some((name.clone(), *n)),
                _ => None,
            })
            .collect(),
        int: m.settings.reach.int,
    });
    let mut results = Vec::new();
    let mut swept = vec![];
    let (engine, depth) = match engine {
        Engine::Induct => {
            let limits = Limits {
                named: sizes.map(|s| s.constants).collect(),
                ..Default::default()
            };
            let report = unpack(prove(
                src,
                ast,
                limits,
                &mut |scripts| ask(scripts, time),
                &mut |rule, state| starts.break_rule(rule, state),
            ))?;
            swept = report.swept;
            for rule in report.rules {
                let (verdict, detail) = match rule.verdict {
                    Verdict::Proved => ("proved", String::new()),
                    Verdict::Broken(state) => ("broken", state.to_string()),
                    Verdict::NotInductive(step) => ("not proved", step.to_string()),
                    Verdict::Skipped(why) => ("skipped", why),
                    Verdict::Unknown(why) => ("unknown", why),
                };
                results.push(json!({"name":rule.name,"verdict":verdict,"detail":detail}));
            }
            ("induct", None)
        }
        Engine::Symbolic(steps) => {
            let bounds = Bounds {
                steps,
                sizes: sizes.collect(),
                time,
            };
            // Replay time is shared by all rules. Save the trace when it is
            // confirmed, before another rule can use the remaining budget.
            let mut traces = std::collections::HashMap::new();
            let rules = unpack(find(src, ast, &bounds, ask, &mut |rule, run| {
                let Some((_, trace)) = starts.run(rule, run) else {
                    return false;
                };
                traces.insert((rule.name.to_owned(), rule.span), trace);
                true
            }))?;
            for rule in rules {
                let name = rule.name;
                let (verdict, detail) = match rule.found {
                    Found::Nothing => ("bounded", format!("No violation through depth {steps}")),
                    Found::Broken { run, .. } => {
                        let trace = traces
                            .remove(&(name.clone(), rule.span))
                            .ok_or("Missing confirmed trace")?;
                        let sizes = run
                            .sizes
                            .iter()
                            .map(|(key, value)| format!("{key} = {value}\n"))
                            .collect::<String>();
                        let trace = format!("{sizes}{trace}");
                        ("broken", trace)
                    }
                    Found::Skipped(why) => ("skipped", why),
                    Found::Unknown { why, .. } => ("unknown", why),
                };
                results.push(json!({"name":name,"verdict":verdict,"detail":detail}));
            }
            ("symbolic", Some(steps))
        }
    };
    let (status, code) = if results.iter().any(|r| r["verdict"] == "broken") {
        ("failed", 1)
    } else if results.iter().any(|r| r["verdict"] != "proved") {
        ("incomplete", 3)
    } else if results.is_empty() {
        return Err("No rules to check".into());
    } else {
        ("proved", 0)
    };
    Ok((code,json!({"version":1,"models":[],"solver":{"engine":engine,"depth":depth,"swept":swept,"results":results,"status":status}}).to_string()))
}
