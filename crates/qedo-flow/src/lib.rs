//! Proves that one method follows one action of a Qedo model.
//!
//! A translator for each language turns compiler output into a small
//! language-neutral [`program`]. This crate knows nothing about the source
//! language: it executes the program symbolically ([`exec`]), reads the
//! action from the model ([`spec`]) and writes SMT queries that search for a
//! difference between the two.

pub mod concurrency;
pub mod exec;
pub mod linear;
pub mod program;
pub mod spec;

use exec::{Outcome, Path, Val};
use program::Program;
use spec::{Kind, Spec};
use std::collections::{BTreeMap, BTreeSet};

/// What a satisfiable query means.
#[derive(Clone, Debug, PartialEq)]
pub enum Meaning {
    /// The code and the model differ.
    Violation,
    /// The code reaches something the translator could not express.
    Unsupported(String),
    /// The query must be satisfiable, or the proof says nothing.
    Witness,
}

#[derive(Clone, Debug)]
pub struct Query {
    pub label: String,
    pub meaning: Meaning,
    pub smt: String,
    /// Names to print from a counterexample.
    pub symbols: Vec<String>,
    /// Solver flags and the model obligations they identify.
    pub failures: Vec<(String, String)>,
    /// The result depends on a value the prover knows nothing about, so a
    /// satisfying assignment may be impossible in the real program.
    pub inexact: bool,
    /// File and line in the implementation.
    pub site: Option<(String, u32)>,
}

#[derive(Debug)]
pub struct Plan {
    pub queries: Vec<Query>,
    /// Facts the proof relies on without checking them.
    pub assumptions: BTreeSet<String>,
    /// Why no other thread can interleave with the method, if that is known.
    pub atomic: Option<String>,
}

struct Report<'a> {
    prefix: &'static str,
    state: &'a BTreeMap<String, String>,
    picks: &'a [(String, &'static str)],
    reasons: &'a [String],
    conditions: &'a [String],
}

fn all(terms: &[String]) -> String {
    format!("(and true true {})", terms.join(" "))
}

fn differs(a: &BTreeMap<String, String>, b: &BTreeMap<String, String>) -> String {
    let terms = a
        .iter()
        .map(|(name, value)| format!("(distinct {value} {})", b[name]))
        .collect::<Vec<_>>();
    format!("(or false false {})", terms.join(" "))
}

/// `model` is the text of a valid model. `fields` maps each of its variables
/// to a dotted field path of the object that owns the entry method.
pub fn plan(
    model: &str,
    action: &str,
    fields: &BTreeMap<String, String>,
    program: &Program,
) -> Result<Plan, String> {
    let spec = Spec::read(model, action)?;
    let bound = bindings(&spec, fields, program)?;
    let run = exec::run(program, &bound)?;
    let entry = &program.functions[&program.entry];
    let mut assumptions = run.assumptions.clone();

    let mut declarations = String::from("(set-logic ALL)\n(set-option :produce-models true)\n");
    let mut declare = |name: &str, kind: Kind| {
        let sort = if kind == Kind::Bool { "Bool" } else { "Int" };
        declarations.push_str(&format!("(declare-const {name} {sort})\n"));
    };
    let mut facts = String::new();
    let mut symbols = vec![];
    for name in &spec.swept {
        declare(&format!("const_{name}"), Kind::Int);
        symbols.push(format!("const_{name}"));
    }
    for var in &spec.vars {
        let name = format!("pre_{}", var.name);
        declare(&name, var.kind);
        if let Some(ty) = run.widths.get(&var.name) {
            facts.push_str(&format!("(assert {})\n", ty.contains(&name)));
        }
        symbols.push(name);
    }
    for (name, ty) in &run.symbols {
        declare(name, if ty.is_some() { Kind::Int } else { Kind::Bool });
        if let Some(ty) = ty {
            facts.push_str(&format!("(assert {})\n", ty.contains(name)));
        }
        if name.starts_with("arg_") {
            symbols.push(name.clone());
        }
    }
    declarations.push_str(&facts);
    let params: BTreeSet<_> = entry.params.iter().map(|(name, _)| name.as_str()).collect();
    for p in &spec.params {
        let symbol = format!("arg_{}", p.name);
        let host = run.symbols.iter().find(|(name, _)| **name == symbol);
        match host {
            Some((_, ty)) if ty.is_some() == (p.kind == Kind::Int) => {}
            _ if params.contains(p.name.as_str()) => {
                return Err(format!("parameter {} has a different type", p.name))
            }
            _ => return Err(format!("{} has no parameter named {}", entry.name, p.name)),
        }
        if p.kind == Kind::Int {
            assumptions.insert(format!("callers pass a {} the model allows", p.name));
        }
    }
    for skipped in &spec.skipped {
        assumptions.insert(format!("property {skipped:?} is not used in this proof"));
    }

    let pre = spec.state("pre_");
    let mut domain = spec.domain(&pre)?;
    domain.extend(spec.param_ranges()?);
    let step = spec.step(&pre)?;
    let enabled = step.possible("true");
    let disabled = format!("(not {enabled})");

    let mut queries = vec![];
    let mut add = |label: String,
                   meaning,
                   terms: Vec<String>,
                   site,
                   extra: &[(&str, String)],
                   report: Option<Report<'_>>| {
        let body = all(&terms);
        let mut smt = declarations.clone();
        let mut symbols = symbols.clone();
        let mut failures = vec![];
        if let Some(report) = report {
            if report.prefix == "initial" {
                // No arbitrary pre-state or method arguments participate here.
                symbols.retain(|name| name.starts_with("const_"));
            }
            for (name, sort) in report.picks {
                smt.push_str(&format!("(declare-const {name} {sort})\n"));
                symbols.push(name.clone());
            }
            for var in &spec.vars {
                let name = format!("{}_{}", report.prefix, var.name);
                let sort = match var.kind {
                    Kind::Int => "Int",
                    Kind::Bool => "Bool",
                };
                let term = &report.state[&var.name];
                smt.push_str(&format!("(define-fun {name} () {sort} {term})\n"));
                symbols.push(name);
            }
            for (i, (reason, term)) in report.reasons.iter().zip(report.conditions).enumerate() {
                let name = format!("failed_{i}");
                smt.push_str(&format!("(define-fun {name} () Bool (not {term}))\n"));
                symbols.push(name.clone());
                failures.push((name, reason.clone()));
            }
        }
        for (name, value) in extra {
            let sort = if value.starts_with("bool:") {
                "Bool"
            } else {
                "Int"
            };
            let value = value.strip_prefix("bool:").unwrap_or(value);
            smt.push_str(&format!("(define-fun {name} () {sort} {value})\n"));
            symbols.push((*name).to_owned());
        }
        smt.push_str(&format!("(assert {body})\n(check-sat)\n"));
        queries.push(Query {
            inexact: body.contains("unk_"),
            label,
            meaning,
            smt,
            symbols,
            failures,
            site,
        });
    };

    let start = spec.initial()?;
    let (reasons, conditions): (Vec<_>, Vec<_>) =
        spec.initial_conditions(&start)?.into_iter().unzip();
    let mut initial = spec.constants()?;
    initial.push(format!("(not {})", all(&conditions)));
    add(
        "initial-domain".into(),
        Meaning::Violation,
        initial,
        None,
        &[],
        Some(Report {
            prefix: "initial",
            state: &start,
            picks: &[],
            reasons: &reasons,
            conditions: &conditions,
        }),
    );
    let mut can_run = domain.clone();
    can_run.push(enabled.clone());
    add("enabled".into(), Meaning::Witness, can_run, None, &[], None);
    // Free pick constants here are existential witnesses of a bad step.
    // Keep the guard and all displayed values tied to that same witness.
    let mut violations = domain.clone();
    violations.push(step.guard.clone());
    violations.push(format!("(not {})", all(&step.valid)));
    add(
        "invariant".into(),
        Meaning::Violation,
        violations,
        None,
        &[],
        Some(Report {
            prefix: "post",
            state: &step.post,
            picks: &step.picks,
            reasons: &step.reasons,
            conditions: &step.valid,
        }),
    );

    for (i, path) in run.paths.iter().enumerate() {
        let mut add = |label: &str, meaning, terms: &[String], site, extra: &[(&str, String)]| {
            let mut parts = domain.clone();
            parts.extend(path.cond.iter().cloned());
            parts.extend(terms.iter().cloned());
            add(
                format!("{label}-{}", i + 1),
                meaning,
                parts,
                site,
                extra,
                None,
            );
        };
        let site = path.site.clone();
        let accepted = match &path.outcome {
            Outcome::Unsupported(why) => {
                add(
                    "unsupported",
                    Meaning::Unsupported(why.clone()),
                    &[],
                    site,
                    &[],
                );
                continue;
            }
            Outcome::Failure(why) => {
                assumptions.insert(format!("a call the model refuses may fail ({why})"));
                add(
                    "failure",
                    Meaning::Violation,
                    std::slice::from_ref(&enabled),
                    site,
                    &[],
                );
                continue;
            }
            Outcome::Return(value) => match accepted(&entry.result, value) {
                Ok(accepted) => accepted,
                Err(why) => {
                    add("unsupported", Meaning::Unsupported(why), &[], site, &[]);
                    continue;
                }
            },
        };
        if !path.exact.is_empty() {
            let inexact = format!("(not {})", all(&path.exact));
            add(
                "precision",
                Meaning::Violation,
                &[inexact],
                site.clone(),
                &[],
            );
        }
        let post = post(&spec, path, &pre);
        // Check the result on the actual post-state. The update query below
        // requires that same state to be explained by a single legal choice.
        let expected = spec.result(action, &post)?;
        if let Some(expected) = expected {
            let actual = match (&path.outcome, entry.result.as_str()) {
                (Outcome::Return(Val::Int(term)), "int") => term,
                _ => return Err("result contract requires an integer return".into()),
            };
            add(
                "guard",
                Meaning::Violation,
                std::slice::from_ref(&disabled),
                site.clone(),
                &[],
            );
            add(
                "result",
                Meaning::Violation,
                &[enabled.clone(), format!("(distinct {expected} {actual})")],
                site.clone(),
                &[
                    ("expected_result", expected),
                    ("actual_result", actual.clone()),
                ],
            );
        } else if action != "@init" && matches!(entry.result.as_str(), "other" | "int") {
            assumptions.insert("the result is not compared with the model".into());
        }
        if let Some(accepted) = accepted {
            let differ = format!("(distinct {accepted} {enabled})");
            add("guard", Meaning::Violation, &[differ], site.clone(), &[]);
        }
        let mut shown = vec![];
        for var in &spec.vars {
            let tag = if var.kind == Kind::Bool { "bool:" } else { "" };
            // With choices there may be several legal results.
            if step.picks.is_empty() {
                shown.push((
                    format!("expected_{}", var.name),
                    format!("{tag}{}", step.post[&var.name]),
                ));
            }
            shown.push((
                format!("actual_{}", var.name),
                format!("{tag}{}", post[&var.name]),
            ));
        }
        let shown: Vec<_> = shown.iter().map(|(n, v)| (n.as_str(), v.clone())).collect();
        let write = path.write.clone().or(site);
        if path.write.is_some() {
            let changed = differs(&post, &pre);
            add(
                "refusal-after-write",
                Meaning::Violation,
                &[disabled.clone(), changed],
                write.clone(),
                &[],
            );
        }
        let difference = differs(&post, &step.post);
        let matches = step.possible(&format!("(not {difference})"));
        let wrong = format!("(not {matches})");
        add(
            "update",
            Meaning::Violation,
            &[enabled.clone(), wrong],
            write,
            &shown,
        );
    }
    Ok(Plan {
        queries,
        assumptions,
        atomic: run.atomic,
    })
}

/// The term that says whether a call was accepted, if the result says so.
fn accepted(result: &str, value: &Val) -> Result<Option<String>, String> {
    match (result, value) {
        ("bool", _) => value.boolean().map(Some),
        ("error", Val::Null) => Ok(Some("true".into())),
        ("error", Val::Object | Val::Ref(..)) => Ok(Some("false".into())),
        ("error", _) => Err("cannot tell whether the returned error is nil".into()),
        _ => Ok(None),
    }
}

fn post(spec: &Spec, path: &Path, pre: &BTreeMap<String, String>) -> BTreeMap<String, String> {
    spec.vars
        .iter()
        .map(|v| {
            let value = path.state.get(&v.name).unwrap_or(&pre[&v.name]);
            (v.name.clone(), value.clone())
        })
        .collect()
}

fn bindings(
    spec: &Spec,
    fields: &BTreeMap<String, String>,
    program: &Program,
) -> Result<BTreeMap<String, (String, Kind)>, String> {
    let mut bound = BTreeMap::new();
    for var in &spec.vars {
        let (root, suffix) = var.name.split_once('.').unwrap_or((&var.name, ""));
        let path = fields
            .get(root)
            .ok_or_else(|| format!("unmapped state {}", var.name))?;
        let nested;
        let path = if suffix.is_empty() {
            path
        } else {
            nested = format!("{path}.{suffix}");
            &nested
        };
        if let Some(known) = &program.fields {
            // The list can name a struct, or the fields inside it.
            let listed = |f: &String| f == path || path.starts_with(&format!("{f}."));
            if !known.iter().any(listed) {
                return Err(format!("the type has no field {path}"));
            }
        }
        if bound
            .insert(path.clone(), (var.name.clone(), var.kind))
            .is_some()
        {
            return Err(format!("two variables use the field {path}"));
        }
    }

    Ok(bound)
}

/// A conservative inventory, including paths whose guards may be infeasible.
/// Only classify a method as read-only when every path has known effects.
pub fn mapped_writes(
    model: &str,
    fields: &BTreeMap<String, String>,
    program: &Program,
) -> Result<BTreeSet<String>, String> {
    let spec = Spec::read(model, "@init")?;
    let bound = bindings(&spec, fields, program)?;
    let run = exec::run(program, &bound)?;
    if run.writes.is_empty() {
        if run.paths.is_empty() {
            return Err("no completed path".into());
        }
        if let Some(why) = run.assumptions.first() {
            return Err(format!("depends on assumption: {why}"));
        }
        for path in run.paths {
            if let Outcome::Unsupported(why) = path.outcome {
                return Err(why);
            }
        }
    }
    Ok(run.writes)
}
