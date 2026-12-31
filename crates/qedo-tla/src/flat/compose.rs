//! Eliminate a deterministic intermediate state in A \cdot B.
use super::*;
use std::collections::HashMap;
use std::result::Result;
use TermKind::*;

pub fn expand(spec: &mut Spec) -> Result<(), Problem> {
    let mut budget = 100_000usize;
    for index in 0..spec.defs.len() {
        let def = &spec.defs[index];
        let FlatBody::Term(body) = &def.body else {
            continue;
        };
        let mut pending = vec![body];
        while let Some(t) = pending.pop() {
            if let Op(op, args) = &*t.kind {
                if op.name == "\\cdot" {
                    let file = &spec.files[def.place.unwrap().file.at()];
                    let error = || Problem {
                        file: format!("{}.tla", file.name),
                        text: file.text.clone(),
                        diagnostic: Diagnostic::error(t.span, "Qedo cannot check `\\cdot`")
                            .with_help("write the two steps as one"),
                    };
                    if !std::ptr::eq(t, body) || args.len() != 2 {
                        return Err(error());
                    }
                    let mut copy = Expand {
                        spec,
                        values: HashMap::new(),
                        params: HashMap::new(),
                        depth: 0,
                        budget: &mut budget,
                    };
                    let result = copy.compose(&args[0], &args[1]).map_err(|_| error())?;
                    spec.defs[index].body = FlatBody::Term(result);
                    break;
                }
            }
            pending.extend(t.kind.inside());
        }
    }
    Ok(())
}

struct Expand<'a> {
    spec: &'a Spec,
    values: HashMap<SymbolId, Term>,
    params: HashMap<LocalId, Term>,
    depth: usize,
    budget: &'a mut usize,
}

impl Expand<'_> {
    fn compose(&mut self, left: &Term, right: &Term) -> Result<Term, ()> {
        // The first action must determine the whole intermediate state from
        // the old one. A residual prime would incorrectly refer to the final state.
        let first = self.term(left)?;
        let mut items = Vec::new();
        let mut pending = vec![first];
        while let Some(t) = pending.pop() {
            match &*t.kind {
                List { and: true, items } => pending.extend(items.iter().rev().cloned()),
                Op(op, args) if op.name == "/\\" => pending.extend(args.iter().rev().cloned()),
                Op(op, args) if op.name == "UNCHANGED" => {
                    self.assign(&args[0], args[0].clone())?;
                }
                Op(op, args)
                    if op.name == "="
                        && matches!(&*args[0].kind,Op(prime,_) if prime.name=="'") =>
                {
                    let Op(_, var) = &*args[0].kind else {
                        unreachable!()
                    };
                    self.assign(&var[0], args[1].clone())?;
                }
                _ => {
                    self.state_only(&t)?;
                    items.push(t);
                }
            }
        }
        if self.values.len() != self.spec.variables.len() {
            return Err(());
        }
        items.push(self.term(right)?);
        Ok(Term::new(List { and: true, items }, left.span))
    }

    fn state_only(&mut self, value: &Term) -> Result<(), ()> {
        let mut todo = vec![value];
        while let Some(t) = todo.pop() {
            *self.budget = self.budget.checked_sub(1).ok_or(())?;
            if matches!(&*t.kind,Op(op,_) if matches!(op.name,"'"|"UNCHANGED"|"ENABLED")) {
                return Err(());
            }
            todo.extend(t.kind.inside());
        }
        Ok(())
    }

    fn assign(&mut self, var: &Term, value: Term) -> Result<(), ()> {
        self.state_only(&value)?;
        let Symbol(id, _) = &*var.kind else {
            return Err(());
        };
        if !self.spec.variables.contains(id) || self.values.insert(*id, value).is_some() {
            return Err(());
        }
        Ok(())
    }
}

impl Change for Expand<'_> {
    type Error = ();
    fn bind(&mut self, id: LocalId) -> Result<LocalId, ()> {
        Ok(id)
    }
    fn term(&mut self, t: &Term) -> Result<Term, ()> {
        *self.budget = self.budget.checked_sub(1).ok_or(())?;
        if self.depth >= 80 {
            return Err(());
        }
        self.depth += 1;
        let result = match &*t.kind {
            Local(id, args) if self.params.contains_key(id) => {
                if !args.is_empty() {
                    return Err(());
                }
                self.params[id].clone()
            }
            Symbol(id, _) if self.values.contains_key(id) => self.values[id].clone(),
            Op(op, args) if op.name == "'" => {
                if !matches!(&args[..],[arg] if matches!(&*arg.kind,Symbol(id,_) if self.spec.variables.contains(id)))
                {
                    return Err(());
                }
                t.clone()
            }
            Op(op, _)
                if op.name == "\\cdot" || (op.name == "UNCHANGED" && !self.values.is_empty()) =>
            {
                return Err(())
            }
            Let { body, .. } => self.term(body)?,
            Use { def, args, .. } if matches!(self.spec.defs[def.at()].body, FlatBody::Term(_)) => {
                let d = &self.spec.defs[def.at()];
                let FlatBody::Term(inner) = &d.body else {
                    unreachable!()
                };
                if d.recursive || d.params.len() != args.len() {
                    return Err(());
                }
                let args = args
                    .iter()
                    .map(|a| self.term(a))
                    .collect::<Result<Vec<_>, _>>()?;
                self.params.extend(d.params.iter().copied().zip(args));
                let result = self.term(inner)?;
                for p in &d.params {
                    self.params.remove(p);
                }
                result
            }
            _ => Term::new(t.kind.map(self)?, t.span),
        };
        self.depth -= 1;
        Ok(result)
    }
}

#[test]
fn bound_names_survive_expansion_and_siblings_share_no_depth() {
    let spec = Spec::default();
    let mut budget = 1000;
    let mut copy = Expand {
        spec: &spec,
        values: HashMap::new(),
        params: HashMap::new(),
        depth: 2,
        budget: &mut budget,
    };
    let id = LocalId(7);
    assert_eq!(copy.bind(id), Ok(id));
    let local = Term::new(Local(id, vec![]), Default::default());
    let term = copy.term(&local).unwrap();
    assert!(matches!(*term.kind, Local(n,_) if n==id));
    assert_eq!(copy.depth, 2);
}
