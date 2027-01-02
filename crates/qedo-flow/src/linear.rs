//! Two overlapping calls. First prove each implementation against a
//! deterministic model action. Then both serial executions are legal
//! references, with the same inputs and initial state as each schedule.
use super::*;
use exec::schedules::{explore, Schedule};

#[derive(Debug)]
pub struct PairPlan {
    pub plan: Plan,
    pub count: usize,
}

fn different(a: &Schedule, b: &Schedule) -> Result<String, String> {
    let mut parts = vec![differs(&a.post, &b.post)];
    for (x, y) in a.results.iter().zip(&b.results) {
        match (x, y) {
            (Val::Int(x), Val::Int(y)) | (Val::Bool(x), Val::Bool(y)) => {
                parts.push(format!("(distinct {x} {y})"))
            }
            _ => return Err("schedule needs scalar return values".into()),
        }
    }
    Ok(format!("(or {})", parts.join(" ")))
}

fn trace(s: &Schedule) -> String {
    s.events
        .iter()
        .map(|e| format!("{}@{}:{}", e.call, e.site.0, e.site.1))
        .collect::<Vec<_>>()
        .join(" ")
}

/// Every query in the returned plan must pass, including both sequential
/// proofs. Only deterministic, fully modeled return outcomes are eligible.
pub fn pair(
    model: &str,
    fields: &BTreeMap<String, String>,
    left: (&str, &Program),
    right: (&str, &Program),
) -> Result<PairPlan, String> {
    let exploration = explore(model, fields, left.1, right.1)?;
    let mut queries = vec![];
    let mut assumptions = BTreeSet::new();
    let mut declarations = String::from("(set-logic ALL)\n(set-option :produce-models true)\n");
    let mut symbols = vec![];
    let mut declare = |name: String, integer: bool| {
        let sort = if integer { "Int" } else { "Bool" };
        declarations.push_str(&format!("(declare-const {name} {sort})\n"));
        symbols.push(name);
    };
    let root = Spec::read(model, left.0)?;
    let pre = root.state("pre_");
    let mut domain = root.domain(&pre)?;
    for name in &root.swept {
        declare(format!("const_{name}"), true);
    }
    for slot in &root.vars {
        let name = &pre[&slot.name];
        declare(name.clone(), slot.kind == Kind::Int);
        if let Some(w) = exploration.widths.get(&slot.name) {
            domain.push(w.contains(name));
        }
    }
    for (name, width) in &exploration.inputs {
        declare(name.clone(), width.is_some());
        if let Some(w) = width {
            domain.push(w.contains(name));
        }
    }
    for (side, (key, program)) in [("left", left), ("right", right)] {
        let spec = Spec::read(model, key)?;
        if key == "@init" {
            return Err("constructors cannot overlap actions".into());
        }
        if !spec.step(&pre)?.picks.is_empty() {
            return Err("two-call proofs require deterministic actions".into());
        }
        match program.functions[&program.entry].result.as_str() {
            "bool" => {}
            "int" if spec.result(key, &pre)?.is_some() => {}
            _ => {
                return Err(
                    "two-call proofs require Boolean acceptance or an integer contract".into(),
                )
            }
        }
        let single = plan(model, key, fields, program)?;
        assumptions.extend(single.assumptions);
        for mut q in single.queries {
            q.label = format!("{side}-{}", q.label);
            queries.push(q);
        }
        let args = spec
            .params
            .iter()
            .map(|p| format!("(arg_{} {side}_{})", p.name, p.name))
            .collect::<Vec<_>>();
        if !args.is_empty() {
            domain.push(format!(
                "(let ({}) {})",
                args.join(" "),
                all(&spec.param_ranges()?)
            ));
        }
    }
    declarations.push_str(&format!("(assert {})\n", all(&domain)));
    let schedules = &exploration.schedules;
    // Depth-first traversal always explores call 0 first and call 1 last.
    // Check that both endpoints really are serial before using them.
    let first = schedules.first().ok_or("no completed schedules")?;
    let last = schedules.last().unwrap();
    for serial in [first, last] {
        let mut switches = serial.events.iter().map(|e| e.call).collect::<Vec<_>>();
        switches.dedup();
        if switches.len() != 2 {
            return Err("missing serial schedules".into());
        }
    }
    if first.events[0].call == last.events[0].call {
        return Err("missing reverse schedule".into());
    }
    queries.push(Query {
        label: "pair-domain".into(),
        meaning: Meaning::Witness,
        smt: format!("{declarations}(check-sat)\n"),
        symbols: symbols.clone(),
        failures: vec![],
        inexact: false,
        site: None,
    });
    let mut failures = vec![];
    let mut flags = vec![];
    for (i, s) in schedules.iter().enumerate() {
        let flag = format!("schedule_{i}");
        declarations.push_str(&format!(
            "(define-fun {flag} () Bool (and {} {}))\n",
            different(s, first)?,
            different(s, last)?
        ));
        2_000_000usize
            .checked_sub(declarations.len())
            .ok_or("two-call query exceeds size limit")?;
        flags.push(flag.clone());
        failures.push((flag, trace(s)));
    }
    declarations.push_str(&format!("(assert (or {}))\n(check-sat)\n", flags.join(" ")));
    symbols.extend(flags);
    queries.push(Query {
        label: "linearizability".into(),
        meaning: Meaning::Violation,
        smt: declarations,
        symbols,
        failures,
        inexact: false,
        site: None,
    });
    Ok(PairPlan {
        plan: Plan {
            queries,
            assumptions,
            atomic: None,
        },
        count: schedules.len(),
    })
}
