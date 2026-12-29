//! Finds the definitions that use themselves.

use super::*;

/// Marks the definitions that use themselves, maybe through others. Some may do it only in a part
/// that is never needed, so nothing is refused here.
pub fn mark(defs: &mut [Flat]) {
    let uses: Vec<_> = defs.iter().map(used).collect();
    for ring in rings(&uses) {
        if ring.len() > 1 || uses[ring[0]].contains(&ring[0]) {
            for id in ring {
                defs[id].recursive = true;
            }
        }
    }
}

/// All definitions, those that others use first. Where all use each other, most come after those
/// that they use.
pub fn order(defs: &[Flat]) -> Vec<usize> {
    rings_of(defs)
        .into_iter()
        .flat_map(|ring| ring.into_iter().rev())
        .collect()
}

/// All definitions, in groups that all use each other.
pub fn rings_of(defs: &[Flat]) -> Vec<Vec<usize>> {
    let uses: Vec<_> = defs.iter().map(used).collect();
    rings(&uses)
}

/// The definitions that `def` uses.
fn used(def: &Flat) -> Vec<usize> {
    let mut used = Vec::new();
    let mut waiting = Vec::new();
    if let FlatBody::Term(term) = &def.body {
        waiting.push(term);
    }
    while let Some(term) = waiting.pop() {
        if let TermKind::Use { def, .. } = &*term.kind {
            used.push(def.at());
        }
        waiting.extend(term.kind.inside());
    }
    used
}

/// The groups of definitions that all use each other, most of them of one, those that others use
/// first.
/// `uses` has for each one the others that it uses. This is Tarjan's method, with a list for the
/// calls so that a long chain takes no stack.
fn rings(uses: &[Vec<usize>]) -> Vec<Vec<usize>> {
    const NEW: usize = usize::MAX;
    let mut order = vec![NEW; uses.len()];
    let mut lowest = vec![NEW; uses.len()];
    let mut is_open = vec![false; uses.len()];
    let (mut open, mut calls, mut rings) = (Vec::new(), Vec::new(), Vec::new());
    let mut count = 0;
    for start in 0..uses.len() {
        if order[start] != NEW {
            continue;
        }
        calls.push((start, 0));
        while let Some((at, next)) = calls.pop() {
            if next == 0 {
                order[at] = count;
                lowest[at] = count;
                count += 1;
                open.push(at);
                is_open[at] = true;
            }
            if let Some(&to) = uses[at].get(next) {
                calls.push((at, next + 1));
                if order[to] == NEW {
                    calls.push((to, 0));
                } else if is_open[to] {
                    lowest[at] = lowest[at].min(order[to]);
                }
                continue;
            }
            if let Some((from, _)) = calls.last() {
                lowest[*from] = lowest[*from].min(lowest[at]);
            }
            if lowest[at] == order[at] {
                let from = open.iter().rposition(|id| *id == at).expect("it is open");
                let ring = open.split_off(from);
                for id in &ring {
                    is_open[*id] = false;
                }
                rings.push(ring);
            }
        }
    }
    rings
}
