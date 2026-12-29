//! Puts the plain branches of a step together again. TLC must find the same with it as with the step.

use qedo_tla::flat::Spec;
use qedo_tla::names::{Problem, Term, TermKind};
use qedo_tla::steps::{plain, starts, Plain};
use qedo_tla::time::Time;

pub fn rebuild(spec: &mut Spec, time: &mut Time) -> Result<(), Problem> {
    if let Some(next) = &mut time.next {
        let branches = plain(spec, &next.action)?;
        next.action.term = whole(branches, &next.action.term);
    }
    if let [first, ..] = &time.init[..] {
        let mut first = first.clone();
        first.term = whole(starts(spec, &time.init)?, &first.term);
        time.init = vec![first];
    }
    Ok(())
}

fn whole(branches: Vec<Plain>, at: &Term) -> Term {
    let items: Vec<_> = branches.into_iter().map(|one| one.whole.term).collect();
    let kind = match items.is_empty() {
        true => TermKind::Word("FALSE"),
        false => TermKind::List { and: false, items },
    };
    Term::new(kind, at.span)
}
