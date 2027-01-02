//! Overlapping calls. First prove each implementation against a
//! deterministic model action. Then all serial executions are legal
//! references, with the same inputs and initial state as each schedule.
use super::*;
use exec::schedules::{search, Event, Schedule};

#[derive(Debug)]
pub struct PairPlan {
    pub plan: Plan,
    pub count: usize,
}

fn different<const N: usize>(a: &Schedule<N>, b: &Schedule<N>) -> Result<String, String> {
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

fn trace(events: &[Event]) -> String {
    events
        .iter()
        .map(|e| format!("{}@{}:{}", e.call, e.site.0, e.site.1))
        .collect::<Vec<_>>()
        .join(" ")
}

/// Every query in the returned plan must pass, including all sequential
/// proofs. Only deterministic, fully modeled return outcomes are eligible.
pub fn pair(
    model: &str,
    fields: &BTreeMap<String, String>,
    left: (&str, &Program),
    right: (&str, &Program),
) -> Result<PairPlan, String> {
    history(
        model,
        fields,
        [("left", left), ("right", right)],
        2048,
        2,
        false,
        None,
    )
}

/// Check completion under a non-idling scheduler as well as linearizability.
pub fn progress(
    model: &str,
    fields: &BTreeMap<String, String>,
    left: (&str, &Program),
    right: (&str, &Program),
    steps: usize,
) -> Result<PairPlan, String> {
    history(
        model,
        fields,
        [("left", left), ("right", right)],
        2048,
        2,
        false,
        Some(steps),
    )
}

/// FIFO store buffers with full fences at lock operations and return.
pub fn buffered_pair(
    model: &str,
    fields: &BTreeMap<String, String>,
    left: (&str, &Program),
    right: (&str, &Program),
) -> Result<PairPlan, String> {
    history(
        model,
        fields,
        [("left", left), ("right", right)],
        8192,
        2,
        true,
        None,
    )
}

/// All three invocations overlap, so each of the six orders is eligible.
pub fn triple(
    model: &str,
    fields: &BTreeMap<String, String>,
    calls: [(&str, &Program); 3],
) -> Result<PairPlan, String> {
    let [a, b, c] = calls;
    history(
        model,
        fields,
        [("left", a), ("right", b), ("third", c)],
        8192,
        6,
        false,
        None,
    )
}

fn history<const N: usize>(
    model: &str,
    fields: &BTreeMap<String, String>,
    calls: [(&str, (&str, &Program)); N],
    budget: usize,
    orders: usize,
    buffered: bool,
    steps: Option<usize>,
) -> Result<PairPlan, String> {
    let mut deadlock = None;
    let exploration = search(
        model,
        fields,
        calls.map(|(side, (_, p))| (side, p)),
        budget,
        buffered,
        steps.map(|_| &mut deadlock),
    )?;
    let (_, (key, _)) = calls[0];
    let mut queries = vec![];
    let mut assumptions = BTreeSet::new();
    let mut declarations = String::from("(set-logic ALL)\n(set-option :produce-models true)\n");
    let mut symbols = vec![];
    let mut declare = |name: String, integer: bool| {
        let sort = if integer { "Int" } else { "Bool" };
        declarations.push_str(&format!("(declare-const {name} {sort})\n"));
        symbols.push(name);
    };
    let root = Spec::read(model, key)?;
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
    for (side, (key, program)) in calls {
        let spec = Spec::read(model, key)?;
        if key == "@init" {
            return Err("constructors cannot overlap actions".into());
        }
        if !spec.step(&pre)?.picks.is_empty() {
            return Err("concurrent proofs require deterministic actions".into());
        }
        match program.functions[&program.entry].result.as_str() {
            "bool" => {}
            "int" if spec.result(key, &pre)?.is_some() => {}
            _ => {
                return Err(
                    "concurrent proofs require Boolean acceptance or an integer contract".into(),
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
    let mut serial = BTreeMap::new();
    for s in schedules {
        let mut order = s.events.iter().map(|e| e.call).collect::<Vec<_>>();
        order.dedup();
        if order.len() == N {
            serial.insert(order, s);
        }
    }
    if serial.len() != orders {
        return Err("missing serial schedules".into());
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
    if let Some(limit) = steps {
        // Straight-line programs have no data-dependent control flow.
        // A blocked prefix or overdue return is feasible on the entire
        // common domain, whose non-emptiness is checked above.
        let late = schedules.iter().find(|s| s.events.len() > limit);
        let failure = match (deadlock, late) {
            (Some(events), _) => Some(("deadlock", trace(&events))),
            (None, Some(s)) => Some(("progress-bound", trace(&s.events))),
            _ => None,
        };
        let (label, reason) = failure.unzip();
        let mut witness = symbols.clone();
        witness.push("progress_failed".into());
        queries.push(Query{
            label:label.unwrap_or("progress").into(),
            meaning:Meaning::Violation,
            smt:format!("{declarations}(define-fun progress_failed () Bool {})\n(assert progress_failed)\n(check-sat)\n",reason.is_some()),
            symbols:witness,
            failures:reason.into_iter().map(|r|("progress_failed".into(),r)).collect(),
            inexact:false,site:None,
        });
    }
    let mut failures = vec![];
    let mut flags = vec![];
    let mut seen = BTreeSet::new();
    for (i, s) in schedules.iter().enumerate() {
        let flag = format!("schedule_{i}");
        // Identical predicates share the first representative trace.
        let violation = all(&serial
            .values()
            .map(|reference| different(s, reference))
            .collect::<Result<Vec<_>, _>>()?);
        if !seen.insert(violation.clone()) {
            continue;
        }
        declarations.push_str(&format!("(define-fun {flag} () Bool {violation})\n"));
        2_000_000usize
            .checked_sub(declarations.len())
            .ok_or("concurrent query exceeds size limit")?;
        flags.push(flag.clone());
        failures.push((flag, trace(&s.events)));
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
