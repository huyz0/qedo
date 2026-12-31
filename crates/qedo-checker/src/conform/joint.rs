//! A synchronous exchange has one atomic outcome and two participants.
use super::jsonv::Json;
use super::values::encode;
use super::verify::short_name;
use crate::ir::{Event, Model, UnitKind};

pub(super) fn participant(m: &Model, u: usize, name: String) -> Vec<(String, Json)> {
    let mut fields = vec![("step".into(), Json::Str(name))];
    if let Some((a, c)) = m.units[u].owner {
        let actor = &m.actors[a as usize];
        fields.push(("actor".into(), Json::Str(actor.name.clone())));
        if !actor.single {
            let id = match &actor.keys {
                Some(keys) => encode(m, &keys[c as usize]),
                None => Json::Int(i64::from(c) + 1),
            };
            fields.push(("id".into(), id));
        }
    }
    fields
}

pub(super) fn receiver(m: &Model, events: &[Event]) -> Option<Json> {
    let (u, msg) = events.iter().find_map(|e| match e {
        Event::Receive {
            receiver: Some(u),
            msg,
            ..
        } => Some((*u as usize, msg)),
        _ => None,
    })?;
    let unit = &m.units[u];
    let name = match unit.kind {
        UnitKind::Process => events
            .iter()
            .rev()
            .find_map(|e| match e {
                Event::Step { name, .. } => Some(m.syms.name(*name).to_owned()),
                _ => None,
            })
            .expect("a receiving process has a step label"),
        _ => short_name(m, unit),
    };
    let mut fields = participant(m, u, name);
    fields.push(("message".into(), encode(m, msg)));
    Some(Json::Obj(fields))
}

// Adapters can reorder object fields, including inside a variant payload.
pub(super) fn same(a: &Json, b: &Json) -> bool {
    match (a, b) {
        (Json::Obj(x), Json::Obj(y)) => {
            x.len() == y.len() && x.iter().all(|(k, v)| b.get(k).is_some_and(|w| same(v, w)))
        }
        (Json::Arr(x), Json::Arr(y)) => {
            x.len() == y.len() && x.iter().zip(y).all(|(v, w)| same(v, w))
        }
        _ => a == b,
    }
}

#[cfg(test)]
mod tests {
    use super::same;
    use crate::conform::jsonv::parse;

    #[test]
    fn receiver_fields_are_unordered_but_sequences_are_ordered() {
        let first = parse(r#"[{"id":1,"amount":2}]"#).unwrap();
        let reordered = parse(r#"[{"amount":2,"id":1}]"#).unwrap();
        assert!(same(&first, &reordered));
        let message = parse(r#"{"Data":{"n":2,"items":[true,false]}}"#).unwrap();
        for (other, expected) in [
            (r#"{"Data":{"items":[true,false],"n":2}}"#, true),
            (r#"{"Data":{"items":[true,false],"n":2,"x":3}}"#, false),
            (r#"{"Data":{"items":[true,false,true],"n":2}}"#, false),
            (r#"{"Data":{"items":[false,true],"n":2}}"#, false),
            (r#"{"Data":{"items":[true,false],"m":2}}"#, false),
        ] {
            assert_eq!(same(&message, &parse(other).unwrap()), expected);
        }
    }
}
