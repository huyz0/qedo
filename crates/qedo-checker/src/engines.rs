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

fn setting(m: &Model) -> Setting {
    Setting {
        constants: m
            .sweep
            .iter()
            .filter_map(|(name, value)| match value {
                Value::Int(n) => Some((name.clone(), *n)),
                _ => None,
            })
            .collect(),
        int: m.settings.reach.int,
    }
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
    let sizes = models.iter().map(setting);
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
                let Some((m, trace)) = starts.confirmed(rule, run) else {
                    return false;
                };
                traces.insert(
                    (rule.name.to_owned(), rule.span),
                    (
                        crate::witness::describe(m, &trace),
                        crate::json::replay(src, m, &trace),
                    ),
                );
                true
            }))?;
            for rule in rules {
                let name = rule.name;
                let mut replay = None;
                let (verdict, detail) = match rule.found {
                    Found::Nothing => ("bounded", format!("No violation through depth {steps}")),
                    Found::Broken { run, doubt } => {
                        let ((length, trace), document) = traces
                            .remove(&(name.clone(), rule.span))
                            .ok_or("Missing confirmed trace")?;
                        replay = Some(
                            serde_json::from_str::<serde_json::Value>(&document)
                                .map_err(|e| e.to_string())?,
                        );
                        let sizes = run
                            .sizes
                            .iter()
                            .map(|(key, value)| format!("{key} = {value}\n"))
                            .collect::<String>();
                        let mut trace = format!("{sizes}{trace}");
                        if let Some(warning) = shorter_warning(length, doubt) {
                            trace.push_str(&warning);
                        }
                        ("broken", trace)
                    }
                    Found::Skipped(why) => ("skipped", why),
                    Found::Unknown { why, steps } => ("unknown", unknown_detail(why, steps)),
                };
                let mut result = json!({"name":name,"verdict":verdict,"detail":detail});
                if let Some(run) = replay {
                    result["replay"] = run;
                }
                results.push(result);
            }
            ("symbolic", Some(steps))
        }
    };
    let (status, code) = check_status(
        results.is_empty(),
        results.iter().any(|r| r["verdict"] == "broken"),
        results.iter().any(|r| r["verdict"] != "proved"),
    )?;
    Ok((code,json!({"version":1,"models":[],"solver":{"engine":engine,"depth":depth,"swept":swept,"results":results,"status":status}}).to_string()))
}

/// An unswept model has just one size. Its local proof needs no solver.
pub fn has_family(models: &[Model]) -> bool {
    models.iter().any(|m| {
        m.settings.engine == crate::ir::Engine::Explore
            && !m.sweep.is_empty()
            && m.properties
                .iter()
                .flat_map(|p| &p.instances)
                .any(|i| matches!(i.check, crate::ir::Check::Conserved(_)))
    })
}

/// Try the original symbolic model once, before checking any concrete size.
/// The only rules in this proof are step obligations. No state invariant,
/// including one the user is trying to check, can be assumed.
pub fn conservation(src: &str, ast: &ast::Model, models: &mut [Model], ask: Ask) {
    let mut family = ast.clone();
    let mut spans = Vec::new();
    family.items.retain(|item| match &item.kind {
        ItemKind::Expect { formula, .. } => {
            if !qedo_induct::conserved(formula) {
                return false;
            }
            spans.push(ast.locate(item.span).0);
            true
        }
        _ => true,
    });
    let budget = Duration::from_secs(2);
    let start = web_time::Instant::now();
    let limits = Limits {
        // Do not enumerate a Cartesian product of example sizes. The start
        // check has the actual settings; the proof still uses free constants.
        size: 0,
        named: models.iter().map(setting).map(|s| s.constants).collect(),
        together: Some(Default::default()),
        writing: budget,
        question: budget,
        text: Limits::default().text,
    };
    let mut run = |scripts: &[String]| {
        let left = budget.saturating_sub(start.elapsed());
        if left.is_zero() {
            return Err(std::io::ErrorKind::TimedOut.into());
        }
        ask(scripts, left)
    };
    let Ok(Ok(report)) = prove(src, &family, limits, &mut run, &mut |_, _| false) else {
        return;
    };
    // Every swept model constant must have been symbolic in the proof.
    let Some(first) = models.first() else { return };
    let expected: BTreeSet<_> = first.sweep.iter().map(|(name, _)| name).collect();
    if expected != report.swept.iter().collect() {
        return;
    }
    let scope = report.swept;
    for (span, rule) in spans.into_iter().zip(report.rules) {
        if rule.verdict != Verdict::Proved {
            continue;
        }
        for m in &mut *models {
            let mut matches = m
                .properties
                .iter()
                .enumerate()
                .filter(|(_, p)| p.span == span && p.name == rule.name);
            if let (Some((index, _)), None) = (matches.next(), matches.next()) {
                m.conservation.insert(index, scope.clone());
            }
        }
    }
}

/// Shared exit policy for text and structured solver checks.
pub fn check_status(
    empty: bool,
    broken: bool,
    incomplete: bool,
) -> Result<(&'static str, u8), &'static str> {
    if broken {
        Ok(("failed", 1))
    } else if empty {
        Err("No rules to check")
    } else if incomplete {
        Ok(("incomplete", 3))
    } else {
        Ok(("proved", 0))
    }
}

fn shorter_warning(length: usize, doubt: Option<(usize, String)>) -> Option<String> {
    doubt
        .filter(|(n, _)| *n < length)
        .map(|(_, why)| format!("\nA shorter run may break it too: {why}"))
}

fn unknown_detail(why: String, steps: Option<usize>) -> String {
    match steps {
        Some(n) => format!("{why}. No violation through depth {n}"),
        None => why,
    }
}

#[cfg(all(test, not(target_family = "wasm")))]
mod tests {
    use super::*;
    use qedo_induct::Answer;

    #[test]
    fn search_uncertainty() {
        let doubt = || Some((2, "timeout".to_owned()));
        assert_eq!(shorter_warning(2, doubt()), None);
        assert_eq!(shorter_warning(1, doubt()), None);
        assert_eq!(
            shorter_warning(3, doubt()).as_deref(),
            Some("\nA shorter run may break it too: timeout")
        );
        assert_eq!(unknown_detail("timeout".into(), None), "timeout");
        assert_eq!(
            unknown_detail("timeout".into(), Some(0)),
            "timeout. No violation through depth 0"
        );
    }

    #[test]
    fn only_safe_evaluations_are_elided() {
        let src = "const N = 1\nvar a: 0..N = any\nvar b: 0..N = 0\naction Go:\n    when a > 0\n    a = a - 1\n    b = b + 1\nexpect \"same\": conserved a + b\nexpect \"same\": conserved a\ncheck:\n    N in 1..2\n";
        let ast = qedo_core::parse(src).model;
        let mut models = crate::compile::compile(src, &ast).unwrap();
        let m = &mut models[0];
        m.conservation.insert(0, vec!["N".into()]);
        let init = crate::explore::initial_states(m).unwrap();
        let (_, early) = crate::explore::explore(m, init);
        assert!(early[0][0].is_some());
        assert!(early[1][0].is_none());
        let report = crate::report::run(m.clone());
        assert_eq!(report.model.notes.len(), 1);
        assert!(report.breaks());
        let mut missing = crate::compile::compile(src, &ast).unwrap();
        missing[0].sweep.clear();
        // A mismatched family must reject even a solver claiming success.
        let mut first = true;
        conservation(src, &ast, &mut missing, &mut |scripts, _| {
            let answer = if std::mem::take(&mut first) {
                Answer::Sat(String::new())
            } else {
                Answer::Unsat
            };
            Ok(vec![answer; scripts.len()])
        });
        assert!(missing[0].conservation.is_empty());
    }

    #[test]
    fn no_proof_without_an_answer_or_without_a_sweep() {
        let base =
            "const N = 1\nvar x: 0..N = 0\naction Set:\n    x = N\nexpect \"wrong\": conserved x\n";
        let sweep = format!("{base}check:\n    N in 1..2\n");
        for (src, attempt) in [
            (base.to_owned(), false),
            (sweep.replace("conserved x", "always x >= 0"), false),
            (sweep, true),
        ] {
            let mut asked = false;
            let reports = crate::check_with_solver(&src, &Default::default(), &mut |scripts, _| {
                asked = true;
                Ok(vec![Answer::Unknown("timeout".into()); scripts.len()])
            })
            .unwrap();
            assert_eq!(asked, attempt);
            for r in reports {
                assert!(r.model.conservation.is_empty());
                if attempt {
                    assert!(r.breaks());
                }
            }
        }
    }
}
