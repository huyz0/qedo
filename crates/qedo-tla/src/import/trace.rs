//! Trace replay with a header and a causally ordered NDJSON event stream.
//! Keep the level in the state and require each transition to match its event.
//! With a monotonically increasing level, reaching the end is equivalent to
//! the TLC diameter postcondition (including the initial state).
use crate::ast::{Expr, ExprKind as E, Module, PartKind, UnitKind};
use crate::cfg::Config;
use crate::lexer::lex;
use serde_json::Value;

fn definition<'a>(module: &'a Module, name: &str) -> Option<&'a Expr> {
    module.units.iter().find_map(|u| match &u.kind {
        UnitKind::Operator {
            name: n,
            body,
            params,
        } if n.text == name && params.is_empty() => Some(body),
        _ => None,
    })
}

pub(super) fn reference(expr: &Expr) -> Option<(&str, &[Expr])> {
    let E::Ref(parts) = &expr.kind else {
        return None;
    };
    let [p] = &parts[..] else { return None };
    let PartKind::Name(name) = &p.kind else {
        return None;
    };
    Some((name, &p.args))
}

pub(super) fn call<'a>(expr: &'a Expr, name: &str) -> Option<&'a [Expr]> {
    let (op, args) = reference(expr)?;
    (op == name).then_some(args)
}

pub(super) fn binding(expr: &Expr) -> Option<(&str, &Expr, &Expr)> {
    let E::Let { units, body } = &expr.kind else {
        return None;
    };
    let [unit] = &units[..] else { return None };
    let UnitKind::Operator {
        name,
        body: value,
        params,
    } = &unit.kind
    else {
        return None;
    };
    params.is_empty().then_some((&name.text, value, body))
}

fn clock_path(expr: &Expr) -> Option<Vec<String>> {
    let E::Lambda { params, body } = &expr.kind else {
        return None;
    };
    let [param] = &params[..] else { return None };
    let mut path = vec![];
    let mut cursor = &**body;
    while let E::Field(base, name) = &cursor.kind {
        path.push(name.text.clone());
        cursor = base;
    }
    call(cursor, &param.text)?;
    path.reverse();
    Some(path)
}

// A strict vector-clock predecessor necessarily has a smaller sum of ticks.
// Equal sums are concurrent, so preserve file order for ties.
fn ordered(rows: &[Value], path: &[String]) -> Option<Vec<String>> {
    let mut events = vec![];
    let mut seen = std::collections::HashSet::new();
    for event in rows {
        let clock = path
            .iter()
            .try_fold(event, |v, key| v.get(key))?
            .as_object()?;
        let mut ticks = 0u64;
        let mut stamp = vec![];
        for (key, value) in clock {
            let n = value.as_u64()?;
            ticks = ticks.checked_add(n)?;
            if n > 0 {
                stamp.push((key, n));
            }
        }
        stamp.sort();
        if !seen.insert(stamp) {
            return None;
        }
        events.push((ticks, literal(event)?));
    }
    events.sort_by_key(|e| e.0);
    Some(events.into_iter().map(|(_, s)| s).collect())
}

fn literal(value: &Value) -> Option<String> {
    Some(match value {
        Value::Bool(b) => b.to_string().to_uppercase(),
        Value::Number(n) => n.as_i64()?.to_string(),
        Value::String(s) if !s.chars().any(char::is_control) => value.to_string(),
        Value::Object(fields) if !fields.is_empty() => {
            let mut items = vec![];
            let record = fields.keys().all(|k| {
                k.starts_with(|c: char| c.is_ascii_alphabetic())
                    && k.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
            });
            for (key, val) in fields {
                let val = literal(val)?;
                items.push(if record {
                    format!("{key} |-> {val}")
                } else {
                    format!("{} :> {val}", literal(&Value::String(key.clone()))?)
                });
            }
            if record {
                format!("[{}]", items.join(", "))
            } else {
                format!("({})", items.join(" @@ "))
            }
        }
        _ => return None,
    })
}

pub struct Replay {
    pub source: String,
    pub goal: String,
}

pub fn prepare(
    source: &str,
    config: &mut Config,
    load: &dyn Fn(&str) -> Option<String>,
) -> Option<Replay> {
    let [post] = &config.postconditions[..] else {
        return None;
    };
    let [constraint] = &config.action_constraints[..] else {
        return None;
    };
    let module = crate::parse(source).ok()?;
    let tokens = lex(source)?;
    let text = |e: &Expr| &source[e.span.range()];
    let compact = |e: &Expr| {
        tokens
            .iter()
            .filter(|t| t.span.start >= e.span.start && t.span.end <= e.span.end)
            .map(|t| &source[t.span.range()])
            .collect::<String>()
    };
    let (diameter, stats, check) = binding(definition(&module, &post.text)?)?;
    let E::If { test, then, other } = &check.kind else {
        return None;
    };
    let E::Infix(eq, left, right) = &test.kind else {
        return None;
    };
    let [log] = call(right, "Len")? else {
        return None;
    };
    let (log_name, []) = reference(log)? else {
        return None;
    };
    let [_, failure] = call(other, "Print")? else {
        return None;
    };
    if compact(stats) != r#"TLCGet("stats").diameter"#
        || eq.op.name != "="
        || compact(left) != format!("{diameter}-1")
        || text(then) != "TRUE"
        || text(failure) != "FALSE"
    {
        return None;
    }
    let log_body = definition(&module, log_name)?;
    let (suffix, subseq, sort) = binding(log_body)?;
    let [stream, start, end] = call(subseq, "SubSeq")? else {
        return None;
    };
    let (raw_name, []) = reference(stream)? else {
        return None;
    };
    let [list, clock, _, _] = call(sort, "CausalOrder")? else {
        return None;
    };
    if text(list) != suffix || text(start) != "2" || compact(end) != format!("Len({raw_name})") {
        return None;
    }
    let raw = definition(&module, raw_name)?;
    let [path] = call(raw, "ndJsonDeserialize")? else {
        return None;
    };
    let path = match &path.kind {
        E::If { test, other, .. } if compact(test).ends_with("\\inDOMAINIOEnv") => other.as_ref(),
        _ => path,
    };
    let E::String(path) = &path.kind else {
        return None;
    };
    let spec = definition(&module, &config.specification.as_ref()?.text)?;
    let E::Infix(and, init, always) = &spec.kind else {
        return None;
    };
    let E::Prefix(op, square) = &always.kind else {
        return None;
    };
    let E::Action {
        changes: false,
        action,
        sub,
    } = &square.kind
    else {
        return None;
    };
    if and.op.name != "/\\" || op.op.name != "[]" || source.contains("qedoTrace") {
        return None;
    }
    let guard = definition(&module, &constraint.text)?;
    let (level, get, body) = binding(guard)?;
    if compact(get) != r#"TLCGet("level")"#
        || !compact(body).starts_with(&format!("/\\{level}<=Len({log_name})/\\"))
    {
        return None;
    }
    let data = load(path)?;
    let rows: Vec<Value> = data
        .lines()
        .map(serde_json::from_str)
        .collect::<Result<_, _>>()
        .ok()?;
    let (header, events) = rows.split_first()?;
    let sorted = ordered(events, &clock_path(clock)?)?;
    if sorted.is_empty() {
        return None;
    }
    // The original stream remains available to header readers. Use small
    // named blocks to keep the generated expressions within parser limits.
    let mut blocks = String::new();
    let mut sequence = |prefix: &str, items: &[String]| {
        let mut names = vec![];
        for (i, chunk) in items.chunks(20).enumerate() {
            let name = format!("qedoTrace{prefix}{i}");
            blocks.push_str(&format!("{name} == <<{}>>\n", chunk.join(", ")));
            names.push(name);
        }
        names.join(" \\o ")
    };
    let ordered = sequence("Block", &sorted);
    let raw_events = events.iter().map(literal).collect::<Option<Vec<_>>>()?;
    let original = sequence("Input", &raw_events);
    let raw_value = format!("<<{}>> \\o {original}", literal(header)?);
    let mut edits = vec![
        (raw.span.range(), raw_value),
        (log_body.span.range(), ordered),
    ];
    for group in tokens.windows(4) {
        let range = group[0].span.start as usize..group[3].span.end as usize;
        if group
            .iter()
            .map(|t| &source[t.span.range()])
            .eq(["TLCGet", "(", r#""level""#, ")"])
        {
            edits.push((range, "qedoTraceLevel".to_string()));
        }
    }
    let first = module.units.first()?.span.start as usize;
    edits.push((first..first, format!("VARIABLE qedoTraceLevel\n{blocks}")));
    let last = module.units.last()?.span.end as usize;
    let mut new_spec = format!("\nqedoTraceSpec == ({} /\\ qedoTraceLevel = 1) /\\ [][({}) /\\ qedoTraceLevel' = qedoTraceLevel + 1 /\\ {}]_<<{}, qedoTraceLevel>>\n",text(init),text(action),constraint.text,text(sub));
    // Repeated states at different positions have different remaining events.
    if let Some(view) = &mut config.view {
        new_spec.push_str(&format!(
            "qedoTraceView == <<{}, qedoTraceLevel>>\n",
            view.text
        ));
        view.text = "qedoTraceView".into();
    }
    edits.push((last..last, new_spec));
    let mut result = source.to_owned();
    edits.sort_by_key(|(range, _)| range.start);
    let mut limit = source.len();
    for (range, replacement) in edits.into_iter().rev() {
        if range.end > limit {
            return None;
        }
        limit = range.start;
        result.replace_range(range, &replacement);
    }
    let goal = format!(
        "expect \"{}\": possible qedoTraceLevel == {}\n\n",
        post.text,
        rows.len()
    );
    config.specification.as_mut()?.text = "qedoTraceSpec".into();
    config.postconditions.clear();
    config.action_constraints.clear();
    config.check_deadlock = Some(false);
    Some(Replay {
        source: result,
        goal,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn event_literals_distinguish_records_and_maps() {
        for (value, expected) in [
            (json!(false), "FALSE"),
            (json!({"is_ok":true}), "[is_ok |-> TRUE]"),
            (json!({"x-y":2}), r#"("x-y" :> 2)"#),
        ] {
            assert_eq!(literal(&value).as_deref(), Some(expected));
        }
        assert_eq!(literal(&json!({})), None);
        assert_eq!(literal(&json!("line\nbreak")), None);
    }

    #[test]
    fn missing_clock_entries_mean_zero() {
        let rows = [json!({"a":1}), json!({"a":1,"b":0})];
        assert!(ordered(&rows, &[]).is_none());
    }
}

#[test]
fn replay_edits_can_touch_but_not_overlap() {
    let source = include_str!("../../tests/import/Bank.tla");
    let translate = |text: &str| {
        let mut config =
            crate::cfg::parse("SPECIFICATION Spec ACTION_CONSTRAINT Guard POSTCONDITION Accepted")
                .unwrap();
        prepare(text, &mut config, &|_| {
            Some(
                r#"{"N":1}
{"vc":{"0":1},"node":0,"number":1}"#
                    .into(),
            )
        })
    };
    let adjacent = source.replace(
        "====",
        r#"Position == TLCGet("level")
===="#,
    );
    assert!(translate(&adjacent)
        .unwrap()
        .source
        .contains("Position == qedoTraceLevel"));
    let overlapping = source.replace("r.node", r#"TLCGet("level")"#);
    assert!(translate(&overlapping).is_none());
}
