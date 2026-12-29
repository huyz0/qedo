//! Takes a step apart into its branches, the different things that can happen in it.
//!
//! `Next == Tick \/ \E p \in Proc : Take(p) \/ Give(p)` has three. [`split`] gives them for any
//! step, so the action in `WF_v(A)` is cut in the same places as the one in `[][Next]_v`.

use crate::flat::{FlatBody, Levels, Spec};
use crate::names::*;
use crate::ops::OPS;
use crate::write_out::{problem, Bounds, Goal, Part, Result, Writer, MAX_DEPTH};

/// How many branches a step may have.
const MAX_BRANCHES: usize = 1000;

/// One thing that can happen. The step is what is true if one of its branches is.
#[derive(Clone, Debug)]
pub struct Branch {
    /// The definitions that lead here, from the outside in. In `A /\ B`, those are the ones of the
    /// parts that have several branches. If they lead through no definition, but one of the other
    /// parts is one, it is that one.
    pub path: Vec<Call>,
    /// All must hold. They are in the order of the text, because a set can depend on a condition
    /// before it: `q # <<>> /\ \E m \in Head(q) : …`.
    pub items: Vec<Item>,
    /// The part that makes this branch another one than those beside it. In `A /\ B`, where both have
    /// several, it is in the last one.
    pub place: Place,
}

/// A definition that was written out.
#[derive(Clone, Debug)]
pub struct Call {
    /// The one in the model, also if the branch has a copy of it.
    pub def: DefId,
    pub args: Vec<Part>,
}

#[derive(Clone, Debug)]
pub enum Item {
    /// `\E x \in S`. All items behind it can use the names. The sets may depend on variables.
    Some(Bounds),
    /// A condition or a step that has no branches.
    Part(Part),
    /// TLC stops with a mistake if it gets here, since this `CASE` has no `OTHER` and none of its
    /// conditions is true.
    Fail(Place),
}

/// The branches of `action`. This adds definitions and names to `spec`, as [`crate::time::read`]
/// does, so [`Levels`] that were made before do not know all of it.
///
/// `\/` and `\E` are taken apart where they are about a step. `IF` and `CASE` stay whole if there is
/// none of these in them, and so does everything else, such as `\A`.
///
/// A definition that uses itself also stays whole, and so does one with an `ENABLED` in an instance
/// with parameters.
pub fn split(spec: &mut Spec, action: &Part) -> std::result::Result<Vec<Branch>, Problem> {
    let new = spec.defs.len();
    let mut writer = Writer::new(spec, Goal::Steps);
    writer.file = action.file;
    let branches = writer.branches(&action.term).map_err(|problem| *problem)?;
    set_levels(spec, new);
    Ok(branches)
}

/// Finds the levels of the definitions from `new` on.
pub(crate) fn set_levels(spec: &mut Spec, new: usize) {
    let mut levels = Levels::new(spec);
    let defs = spec.defs[new..].iter();
    let found: Vec<_> = defs
        .map(|def| match &def.body {
            FlatBody::Term(body) => levels.level(body).unwrap_or(def.level),
            _ => def.level,
        })
        .collect();
    for (def, level) in spec.defs[new..].iter_mut().zip(found) {
        def.level = level;
    }
}

impl Writer<'_> {
    fn branches(&mut self, term: &Term) -> Result<Vec<Branch>> {
        self.spend(1, term.span)?;
        if !self.is_marked(term)? {
            return match &*term.kind {
                // An argument that is a condition does not need its name.
                TermKind::Use { def, args, .. }
                    if self.is_argument(*def) && !self.has_fixed(*def, term.span)? =>
                {
                    self.inside(*def, args, term.span, |writer, body| writer.whole(body))
                }
                _ => self.whole(term),
            };
        }
        if self.depth == MAX_DEPTH {
            let message = "this is too deep inside other steps";
            return self.problem(term.span, message, "make the step simpler");
        }
        self.depth += 1;
        let branches = self.any_branches(term)?;
        self.depth -= 1;
        Ok(branches)
    }

    fn any_branches(&mut self, term: &Term) -> Result<Vec<Branch>> {
        match &*term.kind {
            TermKind::List { and, .. } => self.row(term, *and),
            TermKind::Op(op, _) if op.name == "/\\" => self.row(term, true),
            TermKind::Op(op, _) if op.name == "\\/" => self.row(term, false),
            TermKind::Let { defs, body, .. } => {
                self.lets.push(defs.clone());
                let branches = self.branches(body)?;
                self.lets.pop();
                Ok(branches)
            }
            TermKind::Use { def, args, .. } => self.call(term, *def, args),
            TermKind::Quantified {
                all: false,
                bounds,
                body,
            } => {
                let sets = bounds.iter().map(|bound| {
                    Ok(Bound {
                        names: bound.names.clone(),
                        set: self.part(&bound.set)?.term,
                    })
                });
                let sets = sets.collect::<Result<_>>()?;
                let bounds_len = bounds.len();
                let bounds = Item::Some(Bounds {
                    file: self.file,
                    span: term.span,
                    bounds: sets,
                });
                let mut branches = self.branches(body)?;
                self.spend(branches.len() * bounds_len, term.span)?;
                for branch in &mut branches {
                    branch.items.insert(0, bounds.clone());
                }
                Ok(branches)
            }
            TermKind::Action {
                changes,
                action,
                sub,
            } => {
                let same = op("UNCHANGED", vec![sub.clone()], term.span);
                let mut branches = self.branches(action)?;
                if !changes {
                    branches.extend(self.whole(&same)?);
                    return self.at_most(branches, term);
                }
                let other = self.whole(&op("~", vec![same], term.span))?;
                self.combine(branches, other, term)
            }
            TermKind::If([test, then, other]) => {
                let arms = [(test, then)];
                self.arms(term, &arms, Some(other))
            }
            TermKind::Case { arms, other } => {
                let arms: Vec<_> = arms.iter().map(|(test, value)| (test, value)).collect();
                self.arms(term, &arms, other.as_ref())
            }
            _ => self.whole(term),
        }
    }

    fn whole(&mut self, term: &Term) -> Result<Vec<Branch>> {
        let part = self.part(term)?;
        Ok(vec![Branch {
            path: Vec::new(),
            place: part.place(),
            items: vec![Item::Part(part)],
        }])
    }

    /// `a /\ b /\ c` or `a \/ b \/ c`, which may be a longer row than the stack is deep.
    fn row(&mut self, term: &Term, and: bool) -> Result<Vec<Branch>> {
        let mut waiting = vec![term];
        let mut branches = Vec::new();
        // The paths of the parts of `/\` that have only one branch.
        let mut paths = Vec::new();
        if and {
            branches.push(Branch {
                path: Vec::new(),
                items: Vec::new(),
                place: self.place(term.span),
            });
        }
        while let Some(part) = waiting.pop() {
            match &*part.kind {
                TermKind::List { and: this, items } if *this == and => {
                    waiting.extend(items.iter().rev());
                }
                TermKind::Op(op, operands) if op.name == ["\\/", "/\\"][usize::from(and)] => {
                    waiting.extend(operands.iter().rev());
                }
                _ => {
                    let new = self.branches(part)?;
                    if let ([one], true) = (&new[..], and) {
                        if !one.path.is_empty() {
                            paths.push(one.path.clone());
                        }
                    }
                    branches = match and {
                        true => self.combine(branches, new, term)?,
                        false => {
                            branches.extend(new);
                            self.at_most(branches, term)?
                        }
                    };
                }
            }
        }
        if let ([path], true) = (&paths[..], branches.iter().all(|one| one.path.is_empty())) {
            for branch in &mut branches {
                branch.path = path.clone();
            }
        }
        Ok(branches)
    }

    /// Each of `first` together with each of `second`. A second one that is alone does not count for
    /// the path, as `Send(m)` in `/\ Take(p) /\ Send(m)`.
    fn combine(
        &mut self,
        mut first: Vec<Branch>,
        second: Vec<Branch>,
        term: &Term,
    ) -> Result<Vec<Branch>> {
        if let [one] = &second[..] {
            self.spend(first.len() * one.items.len(), term.span)?;
            for branch in &mut first {
                branch.items.extend(one.items.iter().cloned());
            }
            return Ok(first);
        }
        if first.len() * second.len() > MAX_BRANCHES {
            return self.too_many(term);
        }
        let mut all = Vec::new();
        for a in &first {
            for b in &second {
                let items: Vec<_> = a.items.iter().chain(&b.items).cloned().collect();
                self.spend(items.len(), term.span)?;
                all.push(Branch {
                    path: a.path.iter().chain(&b.path).cloned().collect(),
                    items,
                    place: b.place,
                });
            }
        }
        Ok(all)
    }

    fn at_most(&self, branches: Vec<Branch>, term: &Term) -> Result<Vec<Branch>> {
        match branches.len() > MAX_BRANCHES {
            true => self.too_many(term),
            false => Ok(branches),
        }
    }

    fn too_many<T>(&self, term: &Term) -> Result<T> {
        let message = format!("this step has more than {MAX_BRANCHES} branches");
        let help =
            "each `\\/` between steps makes one more, and several in one `/\\` make one for \
                    each combination";
        problem(self.spec, self.place(term.span), message, help)
    }

    fn call(&mut self, term: &Term, def: DefId, args: &[Term]) -> Result<Vec<Branch>> {
        let flat = &self.spec.defs[def.at()];
        if flat.recursive || !matches!(flat.body, FlatBody::Term(_)) {
            return self.whole(term);
        }
        if self.has_fixed(def, term.span)? {
            return self.whole(term);
        }
        let call = match self.is_argument(def) {
            true => None,
            false => {
                let parts = args.iter().map(|arg| self.part(arg));
                Some(Call {
                    args: parts.collect::<Result<_>>()?,
                    def: self.origin(def),
                })
            }
        };
        let mut branches =
            self.inside(def, args, term.span, |writer, body| writer.branches(body))?;
        self.spend(branches.len() * args.len(), term.span)?;
        for branch in &mut branches {
            branch.path.splice(0..0, call.clone());
        }
        Ok(branches)
    }

    /// `CASE`, or `IF` with one of `arms`. The first arm whose condition is true counts, as in TLC.
    fn arms(
        &mut self,
        term: &Term,
        arms: &[(&Term, &Term)],
        other: Option<&Term>,
    ) -> Result<Vec<Branch>> {
        let mut found = Vec::new();
        for (_, value) in arms {
            found.push(self.branches(value)?);
        }
        let last = other.map(|other| self.branches(other)).transpose()?;
        let is_one = |branches: &Vec<Branch>| {
            let is_part = |item: &Item| matches!(item, Item::Part(_));
            branches.len() == 1 && branches[0].items.iter().all(is_part)
        };
        if found.iter().chain(&last).all(is_one) {
            return self.whole(term);
        }
        // The opposite of all conditions before.
        let mut before = Vec::new();
        let mut all = Vec::new();
        for ((test, _), branches) in arms.iter().zip(found) {
            let mut items = before.clone();
            items.push(Item::Part(self.part(test)?));
            all.extend(self.under(items, branches, term)?);
            let not = op("~", vec![(*test).clone()], test.span);
            before.push(Item::Part(self.part(&not)?));
        }
        if let Some(branches) = last {
            all.extend(self.under(before, branches, term)?);
        } else {
            let place = self.place(term.span);
            before.push(Item::Fail(place));
            all.push(Branch {
                path: Vec::new(),
                items: before,
                place,
            });
        }
        self.at_most(all, term)
    }

    /// `branches` with `items` in front.
    fn under(
        &mut self,
        items: Vec<Item>,
        mut branches: Vec<Branch>,
        term: &Term,
    ) -> Result<Vec<Branch>> {
        for branch in &mut branches {
            branch.items.splice(0..0, items.iter().cloned());
            self.spend(branch.items.len(), term.span)?;
        }
        Ok(branches)
    }
}

fn op(name: &str, operands: Vec<Term>, span: qedo_core::span::Span) -> Term {
    let op = OPS.iter().find(|op| op.name == name);
    Term::new(TermKind::Op(op.expect("it is there"), operands), span)
}
