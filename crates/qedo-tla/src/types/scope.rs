//! Which names around a term it uses: parameters, and names that `\\E`, `LAMBDA` … bind.

use super::*;
use crate::flat::FlatBody;
use std::collections::{BTreeMap, HashSet};

/// What the definitions of `LET` use.
pub struct Scope {
    /// For each of them the names around it, also through others that it uses.
    pub around: HashMap<DefId, HashSet<LocalId>>,
}

impl Scope {
    /// `rings` has all definitions, those that others use first.
    pub fn new(spec: &Spec, rings: &[Vec<usize>]) -> Scope {
        let mut in_let = HashSet::new();
        for def in &spec.defs {
            let FlatBody::Term(body) = &def.body else {
                continue;
            };
            each(body, &mut |term| {
                if let TermKind::Let { defs, .. } = &*term.kind {
                    in_let.extend(defs.iter().map(|def| def.at()));
                }
            });
        }
        let mut scope = Scope {
            around: HashMap::new(),
        };
        for ring in rings {
            let ring: Vec<_> = ring.iter().filter(|def| in_let.contains(def)).collect();
            loop {
                let before = scope.count(&ring);
                for &&def in &ring {
                    let flat = &spec.defs[def];
                    let mut names = match &flat.body {
                        FlatBody::Term(body) => scope.free(body),
                        _ => HashSet::new(),
                    };
                    for name in &flat.params {
                        names.remove(name);
                    }
                    scope.around.insert(DefId(def as u32), names);
                }
                if scope.count(&ring) == before {
                    break;
                }
            }
        }
        scope
    }

    fn count(&self, ring: &[&usize]) -> usize {
        let names = |def: &&usize| self.around.get(&DefId(**def as u32)).map(HashSet::len);
        ring.iter().filter_map(names).sum()
    }

    /// The names that are bound outside of `term`.
    pub fn free(&self, term: &Term) -> HashSet<LocalId> {
        let mut names = HashSet::new();
        let mut bound = Vec::new();
        each(term, &mut |term| {
            match &*term.kind {
                TermKind::Local(id, _) => {
                    names.insert(*id);
                }
                TermKind::Use { def, .. } => {
                    names.extend(self.around.get(def).into_iter().flatten())
                }
                _ => {}
            }
            binds(&term.kind, &mut bound);
        });
        for name in bound {
            names.remove(&name);
        }
        names
    }
}

/// Those of `names` that are in `free`, in order. The last one counts if there are several.
pub fn seen<T: Copy>(free: &HashSet<LocalId>, names: &[(LocalId, T)]) -> Vec<(LocalId, T)> {
    let used = names.iter().filter(|(name, _)| free.contains(name));
    let used: BTreeMap<_, _> = used.copied().collect();
    used.into_iter().collect()
}

fn each<'a>(term: &'a Term, see: &mut dyn FnMut(&'a Term)) {
    let mut waiting = vec![term];
    while let Some(term) = waiting.pop() {
        see(term);
        waiting.extend(term.kind.inside());
    }
}

/// Adds the names that a term binds for its parts.
fn binds(kind: &TermKind, all: &mut Vec<LocalId>) {
    let mut add = |names: &Binder| match names {
        Binder::Each(names) | Binder::Tuple(names) => all.extend(names),
    };
    match kind {
        TermKind::Quantified { bounds, .. } | TermKind::Each { bounds, .. } => {
            bounds.iter().for_each(|bound| add(&bound.names));
        }
        TermKind::Function { itself, bounds, .. } => {
            bounds.iter().for_each(|bound| add(&bound.names));
            all.extend(itself);
        }
        TermKind::Choose { names, .. } | TermKind::Filter { names, .. } => add(names),
        TermKind::Lambda(names, _) | TermKind::Unbounded { names, .. } => all.extend(names),
        TermKind::Except { changes, .. } => all.extend(changes.iter().map(|change| change.old)),
        _ => {}
    }
}
