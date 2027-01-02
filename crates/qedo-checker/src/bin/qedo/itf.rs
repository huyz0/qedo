//! Informal Trace Format. Keep the declared type through nested values
//! because Qedo represents the empty map by the empty set.
use qedo_checker::{
    explore::Verdict,
    ir::Model,
    report,
    ty::{Reach, Ty},
    value::{Names, Value},
};
use serde_json::{json, Value as Json};
use std::process::ExitCode;

fn encode(m: &Model, t: Option<&Ty>, v: &Value) -> Json {
    match t {
        Some(Ty::Optional(inner)) => return encode(m, Some(inner), v),
        Some(Ty::Either(e)) => {
            return encode(
                m,
                e.types.iter().find(|t| t.check(v, Reach::ALL).is_ok()),
                v,
            )
        }
        _ => {}
    }
    match v {
        Value::Bool(b) => json!(b),
        Value::Int(n) => json!({"#bigint":n.to_string()}),
        Value::None => json!({"tag":"none"}),
        Value::Sym(s) => json!(m.syms.name(*s)),
        Value::Actor(a, c) => json!({"actor":m.actor_copy(*a,*c)}),
        Value::Variant(tag, values) => {
            let fields = match t {
                Some(Ty::Union(vars)) => vars.iter().find(|(n, _)| n == tag).map(|(_, fs)| fs),
                _ => None,
            };
            let args = values
                .iter()
                .enumerate()
                .map(|(i, x)| encode(m, fields.and_then(|fs| fs.get(i)).map(|(_, ty)| ty), x))
                .collect::<Vec<_>>();
            json!({"tag":m.syms.name(*tag),"args":args})
        }
        Value::Record(fields) => fields
            .iter()
            .map(|(name, x)| {
                let ty = match t {
                    Some(Ty::Record(fs)) => fs.iter().find(|(n, _)| n == name).map(|(_, ty)| ty),
                    _ => None,
                };
                (m.syms.name(*name).to_owned(), encode(m, ty, x))
            })
            .collect(),
        Value::Tuple(xs) => {
            let items = xs
                .iter()
                .enumerate()
                .map(|(i, x)| {
                    encode(
                        m,
                        match t {
                            Some(Ty::Tuple(ts)) => ts.get(i),
                            _ => None,
                        },
                        x,
                    )
                })
                .collect::<Vec<_>>();
            json!({"#tup":items})
        }
        Value::List(xs) => {
            let ty = match t {
                Some(Ty::List(inner, _)) => Some(inner.as_ref()),
                _ => None,
            };
            xs.iter().map(|x| encode(m, ty, x)).collect()
        }
        Value::Set(xs) => {
            let ty = match (t, xs.is_empty()) {
                (Some(Ty::Map(..)), true) => {
                    return json!({"#map":[]});
                }
                (Some(Ty::Set(inner)), _) => Some(inner.as_ref()),
                _ => None,
            };
            let items = xs.iter().map(|x| encode(m, ty, x)).collect::<Vec<_>>();
            json!({"#set":items})
        }
        Value::Map(xs) => {
            let (key, val) = match t {
                Some(Ty::Map(k, v, _)) => (Some(k.as_ref()), Some(v.as_ref())),
                _ => (None, None),
            };
            let pairs = xs
                .iter()
                .map(|(k, v)| [encode(m, key, k), encode(m, val, v)])
                .collect::<Vec<_>>();
            json!({"#map":pairs})
        }
    }
}

pub(super) fn run(mut models: Vec<Model>, property: Option<&str>) -> ExitCode {
    let error = ExitCode::from(2);
    if models.len() != 1 {
        eprintln!("ITF export needs one model. Select one combination of constants.");
        return error;
    }
    let r = report::run(models.remove(0));
    if let Some(message) = r.error {
        eprintln!("{message}");
        return error;
    }
    let found = r
        .results
        .iter()
        .filter(|p| property.is_none_or(|n| p.name == n))
        .filter_map(|p| {
            let (kind, trace) = match &p.verdict {
                Verdict::Fails(t) => ("counterexample", t),
                Verdict::Witnessed(t) => ("witness", t),
                _ => return None,
            };
            (!trace.steps.is_empty()).then_some((kind, p, trace))
        })
        .min_by_key(|(kind, _, _)| *kind == "witness");
    let Some((kind, p, t)) = found else {
        eprintln!("No matching counterexample or witness to export.");
        return error;
    };
    let m = &r.model;
    let mut used = std::collections::HashSet::from(["#meta".to_string()]);
    let vars = m
        .slots
        .iter()
        .map(|s| {
            let mut name = s.name.clone();
            while !used.insert(name.clone()) {
                name.push('_');
            }
            name
        })
        .collect::<Vec<_>>();
    let mut states = Vec::new();
    for (index, step) in t.steps.iter().enumerate() {
        if step.state.len() != vars.len() {
            eprintln!("Cannot export an incomplete trace state.");
            return error;
        }
        let mut state = json!({"#meta":{"index":index,"unit":step.unit}});
        for ((name, slot), v) in vars.iter().zip(&m.slots).zip(step.state.iter()) {
            state[name] = encode(m, Some(&slot.ty), v);
        }
        states.push(state);
    }
    let meta = json!({"format":"ITF","source":"Qedo","property":p.name,"binding":p.binding,"kind":kind,"failure":t.failure});
    let mut trace = json!({"#meta":meta,"vars":vars,"states":states});
    if let Some(index) = t.loop_start {
        trace["loop"] = json!(index);
    }
    println!("{trace}");
    ExitCode::SUCCESS
}
