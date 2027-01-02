//! Reads one action and the invariants of a Qedo model as SMT terms.
//!
//! A constant that the `check` block sweeps stands for any whole number the
//! `assume` lines allow, so a proof covers every size of the model.
mod maps;
use crate::program::number;
use maps::Binding;
use qedo_core::ast::{
    ActorItem, AssignOp, BinaryOp as B, CheckItem, DefDecl, Expr, ExprKind as E, Init, ItemKind,
    Param, QuantKind as Q, Stmt, StmtKind, TypeExpr, TypeKind, UnaryOp as U, VarDecl,
};
use qedo_core::diagnostic::Severity;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Int,
    Bool,
}

type Terms = BTreeMap<String, String>;

#[derive(Clone, Debug)]
pub struct Slot {
    pub name: String,
    pub kind: Kind,
    bounds: Option<(Expr, Expr)>,
    init: Option<Expr>,
}

pub struct Spec {
    partial: BTreeSet<String>,
    sets: BTreeMap<String, Vec<String>>,
    maps: BTreeMap<String, Vec<String>>,
    constructor: bool,
    pub vars: Vec<Slot>,
    pub params: Vec<Slot>,
    /// Constants that stand for any whole number.
    pub swept: Vec<String>,
    /// Names of properties the proof does not use.
    pub skipped: Vec<String>,
    consts: BTreeMap<String, Expr>,
    defs: BTreeMap<String, DefDecl>,
    assumes: Vec<Expr>,
    invariants: Vec<(String, Expr)>,
    changes: Vec<(String, Expr)>,
    conserved: Vec<(String, Expr)>,
    body: Vec<Stmt>,
}

/// The effect of the action on one state.
#[derive(Clone, Debug)]
pub struct Step {
    pub guard: String,
    pub post: Terms,
    /// The ranges and invariants the action must keep.
    pub valid: Vec<String>,
    pub(crate) picks: Vec<(String, &'static str)>,
    pub(crate) reasons: Vec<String>,
    iterations_left: usize,
}

impl Step {
    /// All fields, guards and the predicate refer to one joint choice.
    pub(crate) fn possible(&self, predicate: &str) -> String {
        let condition = and(&self.guard, predicate);
        if self.picks.is_empty() {
            condition
        } else {
            let names = self
                .picks
                .iter()
                .map(|(name, sort)| format!("({name} {sort})"))
                .collect::<Vec<_>>();
            format!("(exists ({}) {condition})", names.join(" "))
        }
    }
}

enum Domain {
    Gate(String, Box<Domain>),
    Range(String, String),
    Set(Vec<String>),
    Combine(&'static str, Box<Domain>, Box<Domain>),
}

impl Domain {
    // Give each occurrence a short name before reusing it in the membership
    // tests. The simultaneous let keeps nested cardinalities independent.
    fn bind_elements(&mut self, bindings: &mut Vec<String>) -> Result<(), String> {
        match self {
            Self::Gate(_, d) => d.bind_elements(bindings)?,
            Self::Range(..) => return Err("len needs literal sets when combining sets".into()),
            Self::Combine(_, a, b) => {
                a.bind_elements(bindings)?;
                b.bind_elements(bindings)?;
            }
            Self::Set(values) => {
                for value in values {
                    let name = format!("elem_{}", bindings.len());
                    bindings.push(format!("({name} {value})"));
                    *value = name;
                }
            }
        }
        Ok(())
    }

    fn size(mut self) -> Result<String, String> {
        if let Self::Range(lo, hi) = self {
            return Ok(format!("(ite (< {hi} {lo}) 0 (+ 1 (- {hi} {lo})))"));
        }
        let mut bindings = vec![];
        self.bind_elements(&mut bindings)?;
        if bindings.is_empty() {
            return Ok("0".into());
        }
        if bindings.len() > 64 {
            return Err("len supports at most 64 literal elements".into());
        }
        let mut sum = String::from("(+ 0");
        // Count the first occurrence of each value that belongs to the result.
        // Distinct expressions may be equal in only some states.
        for i in 0..bindings.len() {
            let name = format!("elem_{i}");
            let mut test = self.contains(&name);
            for j in 0..i {
                test = and(&test, &format!("(distinct {name} elem_{j})"));
            }
            sum.push_str(&format!(" (ite {test} 1 0)"));
        }
        Ok(format!("(let ({}) {sum}))", bindings.join(" ")))
    }

    fn contains(&self, var: &str) -> String {
        match self {
            Self::Gate(flag, d) => and(flag, &d.contains(var)),
            Self::Combine(op, a, b) => format!("({op} {} {})", a.contains(var), b.contains(var)),
            Self::Range(lo, hi) => format!("(<= {lo} {var} {hi})"),
            Self::Set(values) if values.is_empty() => "false".into(),
            Self::Set(values) => {
                let mut tests = String::from("(or false");
                for value in values {
                    tests.push_str(&format!(" (= {var} {value})"));
                }
                format!("{tests})")
            }
        }
    }
}

struct Scope<'a> {
    spec: &'a Spec,
    state: &'a Terms,
    previous: Option<&'a Terms>,
    locals: Vec<(String, Binding)>,
    depth: usize,
}

fn and(a: &str, b: &str) -> String {
    format!("(and {a} {b})")
}

impl Spec {
    pub fn read(text: &str, action: &str) -> Result<Self, String> {
        let parsed = qedo_core::parse(text);
        if let Some(d) = parsed
            .diagnostics
            .iter()
            .find(|d| d.severity == Severity::Error)
        {
            return Err(format!("invalid model: {}", d.message));
        }
        let mut spec = Spec {
            constructor: action == "@init",
            vars: vec![],
            partial: BTreeSet::new(),
            sets: BTreeMap::new(),
            maps: BTreeMap::new(),
            params: vec![],
            swept: vec![],
            skipped: vec![],
            consts: BTreeMap::new(),
            defs: BTreeMap::new(),
            assumes: vec![],
            invariants: vec![],
            changes: vec![],
            conserved: vec![],
            body: vec![],
        };
        let mut found = false;
        let mut take = |spec: &mut Spec, key: String, params: &[Param], body: &[Stmt]| {
            if key == action {
                found = true;
                spec.params = params
                    .iter()
                    .map(|p| Slot::read(&p.name.name, &p.ty, None))
                    .collect::<Result<_, _>>()?;
                spec.body = body.to_vec();
            }
            Ok::<_, String>(())
        };
        let mut expects = vec![];
        for item in &parsed.model.items {
            match &item.kind {
                ItemKind::Const { name, value } => {
                    spec.consts.insert(name.name.clone(), value.clone());
                }
                ItemKind::Var(v) => spec.add_variable(v)?,
                ItemKind::Def(d) => {
                    spec.defs.insert(d.name.name.clone(), d.clone());
                }
                ItemKind::Action(a) => take(&mut spec, a.name.name.clone(), &a.params, &a.body)?,
                ItemKind::Actor(actor) => {
                    for member in &actor.items {
                        match member {
                            ActorItem::Action(a) => {
                                let key = format!("{}.{}", actor.name.name, a.name.name);
                                take(&mut spec, key, &a.params, &a.body)?;
                            }
                            ActorItem::Var(v) => {
                                return Err(format!(
                                    "{}.{} belongs to one actor copy",
                                    actor.name.name, v.name.name
                                ))
                            }
                            _ => {}
                        }
                    }
                }
                ItemKind::Assume(e) => spec.assumes.push(e.clone()),
                ItemKind::Expect { name, formula, .. } => expects.push((name, formula)),
                ItemKind::Check(items) => {
                    for item in items {
                        // `int in a..b` bounds the checker, not the model.
                        match item {
                            CheckItem::Sweep { name, .. } if name.name != "int" => {
                                spec.swept.push(name.name.clone())
                            }
                            _ => {}
                        }
                    }
                }
                ItemKind::Use { path, .. } => {
                    return Err(format!("cannot prove a model that uses {} yet", path.value))
                }
                ItemKind::Refines { path, .. } => {
                    spec.skipped.push(format!("refines {}", path.value));
                }
                _ => {}
            }
        }
        if !found && !spec.constructor {
            return Err(format!("the model has no action {action}"));
        }
        let state = spec.state("pre_");
        for (name, formula) in expects {
            let mut scope = spec.scope(&state, false);
            match &formula.kind {
                E::Unary {
                    op: op @ (U::Always | U::Never),
                    operand,
                } => {
                    let condition = if *op == U::Never {
                        Expr {
                            kind: E::Unary {
                                op: U::Not,
                                operand: operand.clone(),
                            },
                            span: formula.span,
                        }
                    } else {
                        (**operand).clone()
                    };
                    // Only state predicates may restrict arbitrary pre-states.
                    // Try again with a predecessor to detect was, even in a def.
                    if scope.truth(&condition).is_ok() {
                        spec.invariants.push((name.value.clone(), condition));
                    } else {
                        scope.previous = Some(&state);
                        if scope.truth(&condition).is_ok() {
                            spec.changes.push((name.value.clone(), condition));
                        } else {
                            spec.skipped.push(name.value.clone());
                        }
                    }
                }
                E::Unary {
                    op: U::Conserved,
                    operand,
                } if scope.term(operand).is_ok() => {
                    spec.conserved
                        .push((name.value.clone(), (**operand).clone()));
                }
                // Reachability is about the model alone.
                E::Unary {
                    op: U::Possible, ..
                } => continue,
                _ => spec.skipped.push(name.value.clone()),
            }
        }
        Ok(spec)
    }

    pub(crate) fn result(&self, action: &str, post: &Terms) -> Result<Option<String>, String> {
        let name = format!("result_{action}");
        if !self.defs.contains_key(&name) {
            return Ok(None);
        }
        let (kind, term) = self.scope(post, false).call(&name, &[])?;
        if kind != Kind::Int {
            return Err(format!("{name} must be a whole number"));
        }
        Ok(Some(term))
    }

    /// Each variable as a symbol with this prefix.
    pub fn state(&self, prefix: &str) -> Terms {
        self.vars
            .iter()
            .map(|v| (v.name.clone(), format!("{prefix}{}", v.name)))
            .collect()
    }

    fn scope<'a>(&'a self, state: &'a Terms, params: bool) -> Scope<'a> {
        let locals = self
            .params
            .iter()
            .filter(|_| params)
            .map(|p| {
                (
                    p.name.clone(),
                    Binding::Scalar((p.kind, format!("arg_{}", p.name))),
                )
            })
            .collect();
        Scope {
            spec: self,
            state,
            locals,
            depth: 0,
            previous: None,
        }
    }

    pub fn initial(&self) -> Result<Terms, String> {
        // A value can depend on the variables above it.
        let mut terms = Terms::new();
        for v in &self.vars {
            let init = v
                .init
                .as_ref()
                .ok_or_else(|| format!("{} needs one initial value", v.name))?;
            let mut scope = self.scope(&terms, false);
            let term = if let Some((_, key)) = v.name.split_once(".s") {
                scope.set(init, &mut Some(Kind::Int))?.contains(key)
            } else if v
                .name
                .split_once('.')
                .is_some_and(|(root, _)| self.partial.contains(root))
            {
                match v.kind {
                    Kind::Bool => "false".into(),
                    Kind::Int => "0".into(),
                }
            } else if let Some((_, key)) = v.name.split_once(".k") {
                scope
                    .require_map(init)?
                    .lookup((Kind::Int, key.into()), None)?
                    .1
            } else {
                scope.term(init)?.1
            };
            terms.insert(v.name.clone(), term);
        }
        Ok(terms)
    }

    pub fn constants(&self) -> Result<Vec<String>, String> {
        let empty = Terms::new();
        let mut scope = self.scope(&empty, false);
        self.assumes.iter().map(|e| scope.truth(e)).collect()
    }

    /// What holds in every state the proof considers.
    pub fn domain(&self, state: &Terms) -> Result<Vec<String>, String> {
        let mut terms = self.constants()?;
        // A constructor must establish the invariant from arbitrary storage.
        if !self.constructor {
            terms.extend(self.valid(state)?.into_iter().map(|(_, term)| term));
        }
        Ok(terms)
    }

    pub(crate) fn initial_conditions(
        &self,
        initial: &Terms,
    ) -> Result<Vec<(String, String)>, String> {
        let mut conditions = self.valid(initial)?;
        self.check_changes(initial, initial, &mut conditions)?;
        Ok(conditions)
    }

    fn check_changes(
        &self,
        previous: &Terms,
        state: &Terms,
        valid: &mut Vec<(String, String)>,
    ) -> Result<(), String> {
        let mut scope = self.scope(state, false);
        scope.previous = Some(previous);
        for (name, change) in &self.changes {
            valid.push((format!("rule {name:?}"), scope.truth(change)?));
        }
        Ok(())
    }

    fn valid(&self, state: &Terms) -> Result<Vec<(String, String)>, String> {
        let mut scope = self.scope(state, false);
        let mut terms = vec![];
        for v in &self.vars {
            if let Some(term) = scope.range(v, &state[&v.name])? {
                terms.push((format!("range of {}", v.name), term));
            }
        }
        for (name, e) in &self.invariants {
            terms.push((format!("rule {name:?}"), scope.truth(e)?));
        }
        Ok(terms)
    }

    pub fn param_ranges(&self) -> Result<Vec<String>, String> {
        let empty = Terms::new();
        let mut scope = self.scope(&empty, false);
        let mut terms = vec![];
        for p in &self.params {
            terms.extend(scope.range(p, &format!("arg_{}", p.name))?);
        }
        Ok(terms)
    }

    pub fn step(&self, state: &Terms) -> Result<Step, String> {
        let mut post = state.clone();
        let mut step = Step {
            guard: "true".into(),
            post: Terms::new(),
            valid: vec![],
            picks: vec![],
            reasons: vec![],
            iterations_left: 32,
        };
        if self.constructor {
            // The plan checks initial_conditions separately. There is no
            // transition from the uninitialized receiver to conserve.
            step.post = self.initial()?;
            return Ok(step);
        }
        let mut locals = self.scope(state, true).locals;
        self.block(&self.body, "true", state, &mut post, &mut locals, &mut step)?;
        let mut checks = self.valid(&post)?;
        self.check_changes(state, &post, &mut checks)?;
        // Conservation relates the endpoints of the atomic action. It imposes
        // no assumption about the value in an arbitrary starting state.
        let mut before = self.scope(state, false);
        let mut after = self.scope(&post, false);
        for (name, expr) in &self.conserved {
            let (_, old) = before.term(expr)?;
            let (_, new) = after.term(expr)?;
            checks.push((format!("rule {name:?}"), format!("(= {old} {new})")));
        }
        for (reason, condition) in checks {
            step.reasons.push(reason);
            step.valid.push(condition);
        }
        step.post = post;
        Ok(step)
    }

    fn block(
        &self,
        body: &[Stmt],
        when: &str,
        previous: &Terms,
        state: &mut Terms,
        locals: &mut Vec<(String, Binding)>,
        step: &mut Step,
    ) -> Result<(), String> {
        let implied = |term: String| format!("(=> {when} {term})");
        for stmt in body {
            let mut scope = Scope {
                spec: self,
                state,
                locals: locals.clone(),
                depth: 0,
                previous: Some(previous),
            };
            match &stmt.kind {
                StmtKind::When(e) => step.guard = and(&step.guard, &implied(scope.truth(e)?)),
                StmtKind::For {
                    names,
                    domain,
                    body,
                } => {
                    let [name] = names.as_slice() else {
                        return Err("proofs need one loop variable".into());
                    };
                    let values = scope.iterations(domain)?;
                    // Charge nested loops and both symbolic branches to one
                    // budget. Never prove a prefix of a longer action.
                    step.iterations_left = step
                        .iterations_left
                        .checked_sub(values.len())
                        .ok_or("proofs support 32 model loop iterations per action")?;
                    for (value, flag) in values {
                        let mut inner = locals.clone();
                        inner.push((name.name.clone(), Binding::Scalar(value)));
                        if let Some(test) = flag {
                            let mut end = state.clone();
                            self.block(
                                body,
                                &and(when, &test),
                                previous,
                                &mut end,
                                &mut inner,
                                step,
                            )?;
                            merge(state, &test, end);
                        } else {
                            self.block(body, when, previous, state, &mut inner, step)?;
                        }
                        for term in state.values() {
                            check_expansion(term)?;
                        }
                    }
                }
                StmtKind::Pick {
                    name,
                    domain,
                    weights: None,
                } => {
                    let mut kind = None;
                    let set = scope.set(domain, &mut kind)?;
                    // An empty domain disables this branch, so its sort cannot
                    // affect an enabled result.
                    let kind = kind.unwrap_or(Kind::Int);
                    let sort = match kind {
                        Kind::Int => "Int",
                        Kind::Bool => "Bool",
                    };
                    let symbol = format!("pick_{}", step.picks.len());
                    step.picks.push((symbol.clone(), sort));
                    step.guard = and(&step.guard, &implied(set.contains(&symbol)));
                    locals.push((name.name.clone(), Binding::Scalar((kind, symbol))));
                }
                StmtKind::Let { names, value } if names.len() == 1 => {
                    let value = match scope.map(value)? {
                        Some(m) => Binding::Map(m),
                        None => Binding::Scalar(scope.term(value)?),
                    };
                    locals.push((names[0].name.clone(), value));
                }
                StmtKind::Assign { target, op, value } => {
                    let mut writes = Terms::new();
                    match &target.kind {
                        E::Name(n) if self.sets.contains_key(&n.name) => {
                            let (key, flag) = scope.set_update(&n.name, value)?;
                            let keys = &self.sets[&n.name];
                            step.check_key(when, &n.name, keys, &key);
                            maps::update(state, &n.name, "s", keys, &key, &flag);
                            continue;
                        }
                        E::Name(n) if self.partial.contains(&n.name) => {
                            let key = scope.removal(&n.name, value)?;
                            let keys = &self.maps[&n.name];
                            step.check_key(when, &n.name, keys, &key);
                            maps::update(state, &n.name, "p", keys, &key, "false");
                            continue;
                        }
                        E::Name(n) => {
                            let rhs = scope.assigned(value, when, step)?;
                            let term = scope.assignment(&n.name, *op, rhs)?;
                            writes.insert(n.name.clone(), term);
                        }
                        E::Index { base, index } => {
                            let E::Name(n) = &base.kind else {
                                return Err("nested map update".into());
                            };
                            let keys = self
                                .maps
                                .get(&n.name)
                                .ok_or("the action assigns to part of a variable")?;
                            let key = scope.int(index)?;
                            step.check_key(when, &n.name, keys, &key);
                            let rhs = scope.assigned(value, when, step)?;
                            for k in keys {
                                let slot = format!("{}.k{k}", n.name);
                                let term = scope.assignment(&slot, *op, rhs.clone())?;
                                let next = maps::select(keys, &key, k, &term, &state[&slot]);
                                writes.insert(slot, next);
                            }
                            if self.partial.contains(&n.name) {
                                if !matches!(op, AssignOp::Set) {
                                    return Err("partial entries need direct assignment".into());
                                }
                                for k in keys {
                                    let slot = format!("{}.p{k}", n.name);
                                    writes.insert(
                                        slot.clone(),
                                        maps::select(keys, &key, k, "true", &state[&slot]),
                                    );
                                }
                            }
                        }
                        _ => return Err("the action assigns to part of a variable".into()),
                    }
                    for (name, term) in &writes {
                        let var = self.vars.iter().find(|v| v.name == *name).unwrap();
                        if let Some(range) = scope.range(var, term)? {
                            step.reasons
                                .push(format!("range during assignment to {name}"));
                            step.valid.push(implied(range));
                        }
                    }
                    state.extend(writes);
                }
                StmtKind::If {
                    branches,
                    otherwise,
                } => {
                    let mut tests = vec![];
                    for (test, _) in branches {
                        tests.push(scope.truth(test)?);
                    }
                    let empty = vec![];
                    let mut rest = when.to_owned();
                    let mut ends = vec![];
                    let bodies = branches.iter().map(|(_, b)| b);
                    let last = otherwise.as_ref().unwrap_or(&empty);
                    for (i, body) in bodies.chain([last]).enumerate() {
                        let when = match tests.get(i) {
                            Some(test) => and(&rest, test),
                            None => rest.clone(),
                        };
                        let mut end = state.clone();
                        let mut inner = locals.clone();
                        self.block(body, &when, previous, &mut end, &mut inner, step)?;
                        ends.push(end);
                        if let Some(test) = tests.get(i) {
                            rest = and(&rest, &format!("(not {test})"));
                        }
                    }
                    let mut merged = ends.pop().unwrap_or_else(|| state.clone());
                    for (test, end) in tests.iter().zip(ends).rev() {
                        merge(&mut merged, test, end);
                    }
                    *state = merged;
                }
                _ => return Err("the action uses a statement proofs do not support".into()),
            }
        }
        Ok(())
    }
}

// Repeated substitutions such as x = x + x can grow exponentially.
pub(crate) fn check_expansion(term: &str) -> Result<(), String> {
    if term.len() > 65536 {
        return Err("the expanded loop expression is too large".into());
    }
    Ok(())
}

/// The checker visits set members once in value order. A domain depending
/// on the state would need a symbolic ordering, so refuse it here.
fn loop_values(domain: &Expr) -> Result<Vec<(Kind, String)>, String> {
    fn integer(e: &Expr) -> Result<i128, String> {
        match &e.kind {
            E::Int(n) => Ok(i128::from(*n)),
            _ => Err("proofs need literal integers in this loop".into()),
        }
    }
    let numbers = match &domain.kind {
        E::EmptyBraces => return Ok(vec![]),
        E::Binary {
            op: B::Range,
            lhs,
            rhs,
        } => {
            // One extra element lets the caller reject an oversized range.
            (integer(lhs)?..=integer(rhs)?)
                .take(33)
                .collect::<BTreeSet<_>>()
        }
        E::Set(items) if matches!(items[0].kind, E::Bool(_)) => {
            let mut values = BTreeSet::new();
            for item in items {
                let E::Bool(value) = item.kind else {
                    return Err("proofs need literal truth values in this loop".into());
                };
                values.insert(value);
            }
            return Ok(values
                .into_iter()
                .map(|value| (Kind::Bool, value.to_string()))
                .collect());
        }
        E::Set(items) => items.iter().map(integer).collect::<Result<_, _>>()?,
        _ => return Err("proofs need a literal set or range for a loop".into()),
    };
    Ok(numbers
        .into_iter()
        .map(|value| (Kind::Int, number(value)))
        .collect())
}

#[test]
fn loop_expansion_boundary() {
    assert!(check_expansion(&"x".repeat(65536)).is_ok());
    assert!(check_expansion(&"x".repeat(65537)).is_err());
}

impl Slot {
    fn read(name: &str, ty: &TypeExpr, init: Option<Expr>) -> Result<Self, String> {
        let (kind, bounds) = match &ty.kind {
            TypeKind::Named(n) if n.name == "bool" => (Kind::Bool, None),
            TypeKind::Named(n) if n.name == "int" => (Kind::Int, None),
            TypeKind::Range { lo, hi } => (Kind::Int, Some(((**lo).clone(), (**hi).clone()))),
            _ => return Err(format!("{name} must be a whole number or a truth value")),
        };
        Ok(Slot {
            name: name.into(),
            kind,
            bounds,
            init,
        })
    }

    fn var(v: &VarDecl) -> Result<Self, String> {
        let init = match &v.init {
            Some(Init::Value(e)) => Some(e.clone()),
            _ => None,
        };
        Self::read(&v.name.name, &v.ty, init)
    }
}

impl Scope<'_> {
    fn range(&mut self, slot: &Slot, value: &str) -> Result<Option<String>, String> {
        let Some((lo, hi)) = &slot.bounds else {
            return Ok(None);
        };
        Ok(Some(format!(
            "(<= {} {value} {})",
            self.int(lo)?,
            self.int(hi)?
        )))
    }

    fn int(&mut self, e: &Expr) -> Result<String, String> {
        match self.term(e)? {
            (Kind::Int, s) => Ok(s),
            _ => Err("expected a whole number".into()),
        }
    }

    fn truth(&mut self, e: &Expr) -> Result<String, String> {
        match self.term(e)? {
            (Kind::Bool, s) => Ok(s),
            _ => Err("expected a truth value".into()),
        }
    }

    fn name(&mut self, name: &str) -> Result<(Kind, String), String> {
        if let Some((_, value)) = self.locals.iter().rev().find(|(n, _)| n == name) {
            return match value {
                Binding::Scalar(term) => Ok(term.clone()),
                Binding::Map(_) => Err("a map needs a key".into()),
            };
        }
        if let Some(value) = self.state.get(name) {
            let var = self.spec.vars.iter().find(|v| v.name == name);
            let kind = var.map_or(Kind::Int, |v| v.kind);
            return Ok((kind, value.clone()));
        }
        if self.spec.swept.iter().any(|n| n == name) {
            return Ok((Kind::Int, format!("const_{name}")));
        }
        if let Some(value) = self.spec.consts.get(name) {
            return self.term(value);
        }
        self.call(name, &[])
    }

    fn call(&mut self, name: &str, args: &[&Expr]) -> Result<(Kind, String), String> {
        if let ("len", [domain]) = (name, args) {
            if let Some(map) = self.map(domain)? {
                return Ok((Kind::Int, map.keys(&mut None)?.size()?));
            }
            return Ok((Kind::Int, self.set(domain, &mut None)?.size()?));
        }
        if let ("min" | "max", [a, b]) = (name, args) {
            let (a, b) = (self.int(a)?, self.int(b)?);
            let op = if name == "min" { "<=" } else { ">=" };
            return Ok((Kind::Int, format!("(ite ({op} {a} {b}) {a} {b})")));
        }
        let def = self
            .spec
            .defs
            .get(name)
            .filter(|d| d.params.len() == args.len())
            .ok_or_else(|| format!("proofs do not support {name}"))?;
        if self.depth > 32 {
            return Err(format!("{name} is recursive"));
        }
        let mut locals = vec![];
        for (p, arg) in def.params.iter().zip(args) {
            locals.push((p.name.name.clone(), Binding::Scalar(self.term(arg)?)));
        }
        let mut inner = Scope {
            spec: self.spec,
            state: self.state,
            locals,
            depth: self.depth + 1,
            previous: self.previous,
        };
        inner.term(&def.body)
    }

    fn set(&mut self, e: &Expr, kind: &mut Option<Kind>) -> Result<Domain, String> {
        let mut check = |found| {
            if kind.is_some_and(|k| k != found) {
                return Err("compares two types".to_string());
            }
            *kind = Some(found);
            Ok(())
        };
        match &e.kind {
            E::Call { callee, args } if matches!(&callee.kind,E::Name(n) if n.name=="keys") => {
                let [arg] = args.as_slice() else {
                    return Err("keys needs a map".into());
                };
                self.require_map(&arg.value)?.keys(kind)
            }
            E::Name(n) if self.spec.sets.contains_key(&n.name) => {
                check(Kind::Int)?;
                let mut domain = Domain::Set(vec![]);
                for key in &self.spec.sets[&n.name] {
                    let slot = format!("{}.s{key}", n.name);
                    let flag = self
                        .state
                        .get(&slot)
                        .ok_or("set used before initialization")?;
                    let part = Domain::Gate(flag.clone(), Box::new(Domain::Set(vec![key.clone()])));
                    domain = Domain::Combine("or", Box::new(domain), Box::new(part));
                }
                Ok(domain)
            }
            E::EmptyBraces => Ok(Domain::Set(vec![])),
            E::Set(items) => {
                let mut values = vec![];
                for item in items {
                    let (k, value) = self.term(item)?;
                    check(k)?;
                    values.push(value);
                }
                Ok(Domain::Set(values))
            }
            E::Binary {
                op: B::Range,
                lhs,
                rhs,
            } => {
                check(Kind::Int)?;
                Ok(Domain::Range(self.int(lhs)?, self.int(rhs)?))
            }
            E::Binary {
                op: op @ (B::Union | B::Intersect),
                lhs,
                rhs,
            } => {
                let symbol = if *op == B::Union { "or" } else { "and" };
                Ok(Domain::Combine(
                    symbol,
                    Box::new(self.set(lhs, kind)?),
                    Box::new(self.set(rhs, kind)?),
                ))
            }
            _ => Err("proofs need literal sets or ranges".into()),
        }
    }

    fn term(&mut self, e: &Expr) -> Result<(Kind, String), String> {
        match &e.kind {
            E::Quantifier {
                kind: quant @ (Q::All | Q::Some),
                names,
                domain,
                filter,
                body,
            } => {
                let all = *quant == Q::All;
                // Evaluate the domain outside all bindings, including for
                // "all i, j in S", which ranges over the product S x S.
                let mut kind = None;
                let domain = self.set(domain, &mut kind)?;
                let Some(kind) = kind else {
                    return Ok((Kind::Bool, all.to_string()));
                };
                let sort = match kind {
                    Kind::Int => "Int",
                    Kind::Bool => "Bool",
                };
                let mut inner = Scope {
                    locals: self.locals.clone(),
                    ..*self
                };
                let mut bindings = String::new();
                let mut guard = "true".to_owned();
                for name in names {
                    // A definition can receive an outer bound symbol as an argument.
                    let var = format!("bound_{}_{}", self.depth, inner.locals.len());
                    bindings.push_str(&format!("({var} {sort})"));
                    guard = and(&guard, &domain.contains(&var));
                    inner
                        .locals
                        .push((name.name.clone(), Binding::Scalar((kind, var))));
                }
                if let Some(test) = filter {
                    guard = and(&guard, &inner.truth(test)?);
                }
                let predicate = inner.truth(body)?;
                let (binder, join) = if all {
                    ("forall", "=>")
                } else {
                    ("exists", "and")
                };
                Ok((
                    Kind::Bool,
                    format!("({binder} ({bindings}) ({join} {guard} {predicate}))"),
                ))
            }
            E::Unary {
                op: U::Was,
                operand,
            } => {
                let state = self.previous.ok_or("was needs a step")?;
                let mut old = Scope {
                    state,
                    locals: self.locals.clone(),
                    ..*self
                };
                old.term(operand)
            }
            E::Index { base, index } => self.require_map(base)?.lookup(self.term(index)?, None),
            E::Int(n) => Ok((Kind::Int, number(i128::from(*n)))),
            E::Bool(b) => Ok((Kind::Bool, b.to_string())),
            E::Name(n) => self.name(&n.name),
            E::Call { callee, args } => {
                let E::Name(name) = &callee.kind else {
                    return Err("proofs support calls by name only".into());
                };
                let args: Vec<_> = args.iter().map(|a| &a.value).collect();
                self.call(&name.name, &args)
            }
            E::Unary {
                op: U::Not,
                operand,
            } => Ok((Kind::Bool, format!("(not {})", self.truth(operand)?))),
            E::Unary {
                op: U::Neg,
                operand,
            } => Ok((Kind::Int, format!("(- {})", self.int(operand)?))),
            E::Cond {
                then,
                cond,
                otherwise,
            } => {
                if let Some(value) = self.guarded_read(then, cond, otherwise)? {
                    return Ok(value);
                }
                let test = self.truth(cond)?;
                let (kind, a) = self.term(then)?;
                let (other, b) = self.term(otherwise)?;
                if kind != other {
                    return Err("both sides of a condition need one type".into());
                }
                Ok((kind, format!("(ite {test} {a} {b})")))
            }
            E::Binary { op, lhs, rhs } => self.binary(*op, lhs, rhs),
            _ => Err("proofs support whole numbers and truth values only".into()),
        }
    }

    fn binary(&mut self, op: B, lhs: &Expr, rhs: &Expr) -> Result<(Kind, String), String> {
        if op == B::Subset {
            let mut kind = None;
            let a = self.set(lhs, &mut kind)?;
            let b = self.set(rhs, &mut kind)?;
            let sort = match kind {
                Some(Kind::Bool) => "Bool",
                _ => "Int",
            };
            return Ok((
                Kind::Bool,
                format!(
                    "(forall ((member {sort})) (=> {} {}))",
                    a.contains("member"),
                    b.contains("member")
                ),
            ));
        }
        if matches!(op, B::In | B::NotIn) {
            let (kind, value) = self.term(lhs)?;
            let domain = match self.map(rhs)? {
                Some(map) => map.keys(&mut Some(kind))?,
                None => self.set(rhs, &mut Some(kind))?,
            };
            let term = format!(
                "(let ((candidate {value})) {})",
                domain.contains("candidate")
            );
            let term = if op == B::In {
                term
            } else {
                format!("(not {term})")
            };
            return Ok((Kind::Bool, term));
        }
        let (from, to, symbol) = match op {
            B::Add => (Kind::Int, Kind::Int, "+"),
            B::Sub => (Kind::Int, Kind::Int, "-"),
            B::Mul => (Kind::Int, Kind::Int, "*"),
            B::Lt => (Kind::Int, Kind::Bool, "<"),
            B::Le => (Kind::Int, Kind::Bool, "<="),
            B::Gt => (Kind::Int, Kind::Bool, ">"),
            B::Ge => (Kind::Int, Kind::Bool, ">="),
            B::And => (Kind::Bool, Kind::Bool, "and"),
            B::Or => (Kind::Bool, Kind::Bool, "or"),
            B::Implies => (Kind::Bool, Kind::Bool, "=>"),
            B::Eq | B::Ne => {
                let ((left, a), (right, b)) = (self.term(lhs)?, self.term(rhs)?);
                if left != right {
                    return Err("compares two types".into());
                }
                let symbol = if op == B::Eq { "=" } else { "distinct" };
                return Ok((Kind::Bool, format!("({symbol} {a} {b})")));
            }
            _ => return Err(format!("proofs do not support the operator {op:?}")),
        };
        let (a, b) = if from == Kind::Int {
            (self.int(lhs)?, self.int(rhs)?)
        } else {
            (self.truth(lhs)?, self.truth(rhs)?)
        };
        Ok((to, format!("({symbol} {a} {b})")))
    }
}

fn merge(state: &mut Terms, test: &str, end: Terms) {
    for (name, value) in end {
        let old = &state[&name];
        if old != &value {
            state.insert(name, format!("(ite {test} {value} {old})"));
        }
    }
}

// Freeze membership before the first iteration, even if the body changes it.
type Iteration = (maps::Scalar, Option<String>);
impl Scope<'_> {
    fn iterations(&self, domain: &Expr) -> Result<Vec<Iteration>, String> {
        let (root, keys, flag) = match &domain.kind {
            E::Name(n) if self.spec.sets.contains_key(&n.name) => {
                (&n.name, &self.spec.sets[&n.name], Some("s"))
            }
            E::Call { callee, args } if matches!(&callee.kind,E::Name(n) if n.name=="keys") => {
                let [arg] = args.as_slice() else {
                    return Err("keys needs a map".into());
                };
                let E::Name(n) = &arg.value.kind else {
                    return Err("loop needs a state map".into());
                };
                let keys = self
                    .spec
                    .maps
                    .get(&n.name)
                    .ok_or("loop needs a state map")?;
                let flag = self.spec.partial.contains(&n.name).then_some("p");
                (&n.name, keys, flag)
            }
            _ => {
                return Ok(loop_values(domain)?
                    .into_iter()
                    .map(|v| (v, None))
                    .collect())
            }
        };
        Ok(keys
            .iter()
            .map(|key| {
                let test = flag.map(|prefix| self.state[&format!("{root}.{prefix}{key}")].clone());
                ((Kind::Int, key.clone()), test)
            })
            .collect())
    }
}

impl Scope<'_> {
    fn assignment(
        &self,
        name: &str,
        op: AssignOp,
        (kind, value): maps::Scalar,
    ) -> Result<String, String> {
        let var = self
            .spec
            .vars
            .iter()
            .find(|v| v.name == name)
            .ok_or_else(|| format!("{name} is not a variable"))?;
        if kind != var.kind {
            return Err(format!("{name} gets a value of another type"));
        }
        let old = &self.state[name];
        Ok(match op {
            AssignOp::Set => value,
            AssignOp::Add => format!("(+ {old} {value})"),
            AssignOp::Sub => format!("(- {old} {value})"),
        })
    }
}
