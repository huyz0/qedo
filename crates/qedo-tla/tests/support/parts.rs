//! Finds the start and the steps of a model for `types::find`. For a `SPECIFICATION` this goes only
//! through `/\\` and names.

use qedo_tla::flat::*;
use qedo_tla::names::*;
use qedo_tla::types::Part;

pub fn parts(spec: &Spec) -> (Vec<Part>, Vec<Part>) {
    let part = |rule: &Rule| body(spec, rule.def);
    let (mut starts, mut steps) = (Vec::new(), Vec::new());
    match &spec.behavior {
        Behavior::None => {}
        Behavior::InitNext(init, next) => {
            starts.extend(part(init));
            steps.extend(part(next));
        }
        Behavior::Specification(rule) => {
            let mut waiting: Vec<_> = part(rule).into_iter().collect();
            while let Some(Part { file, term }) = waiting.pop() {
                let inside = |term: &Term| Part {
                    file,
                    term: term.clone(),
                };
                match &*term.kind {
                    TermKind::List { and: true, items } => waiting.extend(items.iter().map(inside)),
                    TermKind::Op(op, args) if op.name == "/\\" => {
                        waiting.extend(args.iter().map(inside));
                    }
                    TermKind::Op(op, args) if op.name == "[]" => {
                        if let TermKind::Action { action, .. } = &*args[0].kind {
                            steps.push(inside(action));
                        }
                    }
                    TermKind::Use { def, args, .. } if args.is_empty() => {
                        waiting.extend(body(spec, *def));
                    }
                    TermKind::Fair { .. } | TermKind::Quantified { all: true, .. } => {}
                    _ => starts.push(inside(&term)),
                }
            }
        }
    }
    (starts, steps)
}

fn body(spec: &Spec, def: DefId) -> Option<Part> {
    let def = &spec.defs[def.at()];
    match (&def.body, def.place) {
        (FlatBody::Term(term), Some(place)) => Some(Part {
            file: place.file,
            term: term.clone(),
        }),
        _ => None,
    }
}
