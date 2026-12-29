//! Puts the branches of a step together again. TLC must find the same with it as with the step.

use qedo_tla::branches::{split, Branch, Item};
use qedo_tla::flat::Spec;
use qedo_tla::names::*;
use qedo_tla::ops::OPS;
use qedo_tla::time::{Part, Time};

/// Takes the steps of the model and the actions of its promises apart and puts them together again.
pub fn rebuild(spec: &mut Spec, time: &mut Time) -> Result<(), Problem> {
    let next = time.next.iter_mut().map(|next| &mut next.action);
    let promises = time.promises.iter_mut().map(|one| &mut one.fair.act.action);
    for action in next.chain(promises) {
        action.term = join(&split(spec, action)?);
    }
    Ok(())
}

fn join(branches: &[Branch]) -> Term {
    let span = qedo_core::span::Span::at(0);
    let new = |kind| Term::new(kind, span);
    let branch = |branch: &Branch| {
        let mut items = Vec::new();
        for item in branch.items.iter().rev() {
            match item {
                Item::Part(Part { term, .. }) => items.insert(0, term.clone()),
                Item::Fail(_) => {
                    let texts = ["1".into(), "a".into()];
                    let [number, text] = texts;
                    let same = OPS.iter().find(|op| op.name == "=").unwrap();
                    let sides = vec![new(TermKind::Number(number)), new(TermKind::String(text))];
                    items.insert(0, new(TermKind::Op(same, sides)));
                }
                Item::Some(bounds) => {
                    let copy = |bound: &Bound| Bound {
                        names: bound.names.clone(),
                        set: bound.set.clone(),
                    };
                    let body = std::mem::take(&mut items);
                    items.push(new(TermKind::Quantified {
                        all: false,
                        bounds: bounds.bounds.iter().map(copy).collect(),
                        body: new(TermKind::List {
                            and: true,
                            items: body,
                        }),
                    }));
                }
            }
        }
        new(TermKind::List { and: true, items })
    };
    let items = branches.iter().map(branch).collect();
    new(TermKind::List { and: false, items })
}
