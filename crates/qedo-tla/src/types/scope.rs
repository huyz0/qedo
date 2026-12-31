//! Which names around a term it uses: parameters, and names that `\\E`, `LAMBDA` … bind.

use super::*;
use crate::flat::FlatBody;
use std::collections::{BTreeMap, HashSet};

/// What definitions use.
pub struct Scope {
    /// For each of them the names around it, also through others that it uses. Only those of a `LET`
    /// have any.
    pub around: HashMap<DefId, HashSet<LocalId>>,
}

impl Scope {
    /// `rings` has all definitions, those that others use first.
    pub fn new(spec: &Spec, rings: &[Vec<usize>]) -> Scope {
        let mut scope = Scope {
            around: HashMap::new(),
        };
        // A sampled value inside a LET also depends on the parameters of
        // the surrounding calls, even when the set itself is constant.
        let mut parents = HashMap::new();
        let mut samples = HashSet::new();
        for (id, def) in spec.defs.iter().enumerate() {
            if let FlatBody::Term(body) = &def.body {
                each(body, &mut |t| match &*t.kind {
                    TermKind::Let { defs, .. } => {
                        for inner in defs.iter() {
                            parents.insert(inner.at(), id);
                        }
                    }
                    TermKind::Use { def, .. }
                        if spec.defs[def.at()].name == "RandomElement"
                            && matches!(spec.defs[def.at()].body, FlatBody::Standard(_)) =>
                    {
                        samples.insert(id);
                    }
                    _ => {}
                });
            }
        }
        for ring in rings {
            loop {
                let before = scope.count(ring);
                for &def in ring {
                    let flat = &spec.defs[def];
                    let mut names = match &flat.body {
                        FlatBody::Term(body) => scope.free(body),
                        _ => HashSet::new(),
                    };
                    if samples.contains(&def) {
                        let mut at = def;
                        while let Some(&outer) = parents.get(&at) {
                            names.extend(
                                spec.defs[outer]
                                    .params
                                    .iter()
                                    .copied()
                                    .filter(|id| spec.locals[id.at()].args == 0),
                            );
                            at = outer;
                        }
                    }
                    for name in &flat.params {
                        names.remove(name);
                    }
                    scope.around.insert(DefId(def as u32), names);
                }
                if scope.count(ring) == before {
                    break;
                }
            }
        }
        scope
    }

    fn count(&self, ring: &[usize]) -> usize {
        let names = |def: &usize| self.around.get(&DefId(*def as u32)).map(HashSet::len);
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

/// The parameters in which a variable may get a value: those that stand as a formula, or where an
/// action has the variable, as `v` in `v = 1`, or with `true` in `v' = 1`. This has to go to all places that
/// `Find::assign` and `Find::variable` go to.
pub fn places<'a>(
    spec: &'a Spec,
    roots: impl Iterator<Item = &'a Part>,
) -> HashSet<(LocalId, bool)> {
    let mut places = Places {
        spec,
        terms: roots.map(|part| (&part.term, false)).collect(),
        seen: HashSet::new(),
        found: HashSet::new(),
    };
    loop {
        let before = (places.terms.len(), places.found.len());
        let mut at = 0;
        while let Some((term, is_next)) = places.terms.get(at).copied() {
            places.visit(term, is_next);
            at += 1;
        }
        // Backwards, a parameter that is passed on many times is found at once.
        for (term, is_next) in places.terms.clone().into_iter().rev() {
            places.visit(term, is_next);
        }
        if (places.terms.len(), places.found.len()) == before {
            return places.found;
        }
    }
}

struct Places<'a> {
    spec: &'a Spec,
    /// The bodies of definitions that stand as a formula or a variable.
    terms: Vec<(&'a Term, bool)>,
    seen: HashSet<(DefId, bool)>,
    found: HashSet<(LocalId, bool)>,
}

impl<'a> Places<'a> {
    /// `is_next` says whether there is a `'` around the term.
    fn visit(&mut self, term: &'a Term, is_next: bool) {
        let mut waiting = vec![(term, is_next)];
        while let Some((term, is_next)) = waiting.pop() {
            let inside: Vec<&Term> = match &*term.kind {
                TermKind::Local(id, args) => {
                    self.found.insert((*id, is_next));
                    // The operator may also put a `'` to its arguments.
                    waiting.extend(args.iter().map(|arg| (arg, true)));
                    args.iter().collect()
                }
                TermKind::Use { def, args, .. } => {
                    let flat = &self.spec.defs[def.at()];
                    if let FlatBody::Term(body) = &flat.body {
                        if self.seen.insert((*def, is_next)) {
                            self.terms.push((body, is_next));
                        }
                    }
                    for (param, arg) in flat.params.iter().zip(args) {
                        for is_next in [false, true] {
                            if self.found.contains(&(*param, is_next)) {
                                waiting.push((arg, is_next));
                            }
                        }
                    }
                    Vec::new()
                }
                TermKind::Op(op, args) => match (op.name, &**args) {
                    ("'", [variable]) => {
                        waiting.push((variable, true));
                        Vec::new()
                    }
                    ("/\\" | "\\/", args) => args.iter().collect(),
                    ("=>", [_, then]) => vec![then],
                    ("=" | "\\in" | "\\subseteq", [left, _]) => vec![left],
                    _ => Vec::new(),
                },
                TermKind::List { items, .. } => items.iter().collect(),
                TermKind::If([_, yes, no]) => vec![yes, no],
                TermKind::Case { arms, other } => {
                    arms.iter().map(|(_, value)| value).chain(other).collect()
                }
                TermKind::Let { body, .. }
                | TermKind::Quantified { body, .. }
                | TermKind::Lambda(_, body)
                | TermKind::Function { value: body, .. }
                | TermKind::Index(body, _)
                | TermKind::Action { action: body, .. } => vec![body],
                _ => Vec::new(),
            };
            waiting.extend(inside.into_iter().map(|term| (term, is_next)));
        }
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::flat::{cycles, flatten};
    use crate::{cfg, names::resolve, names::File};

    /// Each way to bind a name. The first is the assumption. Only `p` and `q` come from outside.
    #[test]
    fn names_around() {
        let module = r"---- MODULE M ----
EXTENDS Integers
Use(F(_)) == F(1)
Out(p, q) ==
    LET In(m) == q
        A(n) == <<\E a \in {p} : a = n, {b : b \in {1}}, [c \in {1} |-> c], CHOOSE d \in {1} : d = 1,
                  {e \in {1} : e = 1}, Use(LAMBDA f : f), [<<1>> EXCEPT ![1] = @], In(1),
                  LET g[h \in {1}] == IF h = 1 THEN 1 ELSE g[h] IN g, \A <<i, j>> \in {<<1, 1>>} : i = j>>
    IN A(1)
ASSUME Out(1, 2) # 3
====
";
        let find = |name: &str| (name == "M").then(|| module.to_string());
        let (root, modules) = resolve("M", &find).unwrap_or_else(|e| panic!("{}", e.render()));
        let config = cfg::parse("").unwrap_or_else(|_| panic!("it is empty"));
        let file = File {
            name: "M.cfg".to_string(),
            text: "".into(),
            as_written: None,
        };
        let spec =
            flatten(root, modules, &config, &file).unwrap_or_else(|e| panic!("{}", e.render()));
        let scope = Scope::new(&spec, &cycles::rings_of(&spec.defs));
        let mut all = Vec::new();
        for (def, names) in &scope.around {
            let names = names
                .iter()
                .map(|name| spec.locals[name.at()].name.to_string());
            let mut names: Vec<_> = names.collect();
            names.sort();
            all.push(format!("{}: {}", spec.defs[def.at()].name, names.join(" ")));
        }
        all.sort();
        assert_eq!(all, [": ", "A: p q", "In: q", "Out: ", "Use: ", "g: "]);
    }
}
