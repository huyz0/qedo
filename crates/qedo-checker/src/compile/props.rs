//! Properties (`expect`, `scenario`) and monitors.

use super::expr::{is_enabled, ENABLED_MESSAGE};
use super::{BindKind, Compiler, Cx, G};
use crate::eval::eval_const;
use crate::infer;
use crate::ir::*;
use crate::ty::Ty;
use crate::value::Value;
use qedo_core::ast::{self, BinaryOp, ExprKind, ItemKind, QuantKind, SeqKind, UnaryOp};
use qedo_core::Span;

const FAIR_TAKES: &str = "`fair` takes actions, like `fair: Take or Give` or \
                          `fair for each p in Phil: p.Take`";

/// The values of the names of `for each` and `some`.
type Binding = Vec<(String, Value)>;

/// `p in S where …:` after `for each`, or after `some` in a `fair` line.
#[derive(Clone, Copy)]
struct Bind<'e> {
    names: &'e [ast::Ident],
    domain: &'e ast::Expr,
    filter: Option<&'e ast::Expr>,
}

/// What is around a part of a `fair` line.
#[derive(Clone, Default)]
struct FairOuter<'e> {
    some: Vec<Bind<'e>>,
    conditions: Vec<Condition<'e>>,
}

/// What stands after a `when` in a `fair` line.
#[derive(Clone, Copy)]
struct Condition<'e> {
    e: &'e ast::Expr,
    /// So many names are known there. Those of a `some` inside of the brackets
    /// before the `when` come after them.
    names: usize,
}

/// An action in a `fair` line.
struct FairPart<'e> {
    /// The `some p in S:` around it, from the outside in.
    some: Vec<Bind<'e>>,
    /// `Take` or `p.Take`, without the values.
    action: &'e ast::Expr,
    /// What is in the brackets after it, if they are there.
    values: Option<&'e [ast::Arg]>,
    conditions: Vec<Condition<'e>>,
    params: Vec<ast::Param>,
    /// Of any copy.
    step: PromisedStep,
}

/// Type `ty` in words, or its only value.
fn kind_of(ty: &Ty, m: &Model) -> String {
    infer::only(ty).map_or_else(|| ty.show(m), |v| m.show(&v))
}

/// `_`, where any value will do.
fn any_value(e: &ast::Expr) -> bool {
    matches!(&e.kind, ExprKind::Name(n) if n.name == "_")
}

/// The names, the group, the `where` and the rest of `for each x in S: …`.
#[allow(clippy::type_complexity)]
fn for_each(e: &ast::Expr) -> Option<(&[ast::Ident], &ast::Expr, Option<&ast::Expr>, &ast::Expr)> {
    match &e.kind {
        ExprKind::Quantifier {
            kind: QuantKind::ForEach,
            names,
            domain,
            filter,
            body,
        } => Some((names, domain, filter.as_deref(), body)),
        _ => None,
    }
}

/// Whether an expression uses temporal operators (so it is not a plain
/// condition on one state).
fn temporal(e: &ast::Expr) -> bool {
    match &e.kind {
        // What a step does, asked of one state.
        ExprKind::Unary {
            op: UnaryOp::Enabled,
            ..
        } => false,
        ExprKind::Unary { op, operand } => {
            matches!(
                op,
                UnaryOp::Always
                    | UnaryOp::Eventually
                    | UnaryOp::Never
                    | UnaryOp::Possible
                    | UnaryOp::Next
            ) || temporal(operand)
        }
        ExprKind::Binary { op, lhs, rhs } => {
            matches!(op, BinaryOp::Until | BinaryOp::LeadsTo) || temporal(lhs) || temporal(rhs)
        }
        ExprKind::Seq { .. } | ExprKind::Message { .. } => true,
        _ => false,
    }
}

/// Whether `never (…)` holds an event pattern: a sequence, or one message
/// event such as `A sends M`.
fn has_seq(e: &ast::Expr) -> bool {
    matches!(e.kind, ExprKind::Seq { .. } | ExprKind::Message { .. })
}

impl Compiler<'_> {
    pub fn monitors(&mut self) {
        let ast = self.ast;
        let mut idx = 0;
        for item in &ast.items {
            let ItemKind::Monitor(mon) = &item.kind else {
                continue;
            };
            let mut handlers = Vec::new();
            for mi in &mon.items {
                match mi {
                    ast::MonitorItem::Var(_) => {}
                    ast::MonitorItem::Handler(h) => {
                        let mut cx = Cx::new(None);
                        cx.monitor = Some(idx);
                        cx.property = true;
                        if h.channel.is_some() {
                            self.error(
                                h.span,
                                "a monitor watches events (`on A receives M:`), not channels",
                            );
                        }
                        cx.pattern = true;
                        let event = self.event(&mut cx, &h.event);
                        cx.pattern = false;
                        let mut code = Vec::new();
                        self.block(&mut cx, &h.body, &mut code);
                        code.push(Ins {
                            i: I::End,
                            span: h.span,
                        });
                        let prog = self.m.programs.len() as u32;
                        self.m.programs.push(Program {
                            spans: vec![],
                            code,
                            frame: cx.frame as usize,
                            names: cx.names,
                            params: 0,
                        });
                        handlers.push(MonitorHandler { event, prog });
                    }
                    ast::MonitorItem::Pending(p) => {
                        let mut cx = Cx::new(None);
                        cx.monitor = Some(idx);
                        cx.property = true;
                        let c = self.expr(&mut cx, p);
                        let f = Formula::Always(Box::new(Formula::Eventually(Box::new(
                            Formula::Not(Box::new(Formula::Atom(c))),
                        ))));
                        self.m.properties.push(Property {
                            name: format!("{} (not pending forever)", mon.name.value),
                            span: p.span,
                            instances: vec![Instance {
                                binding: String::new(),
                                check: Check::Ltl(f),
                                frame: cx.frame as usize,
                                names: cx.names,
                            }],
                        });
                    }
                    ast::MonitorItem::Assert {
                        cond,
                        message,
                        span,
                    } => {
                        let mut cx = Cx::new(None);
                        cx.monitor = Some(idx);
                        cx.property = true;
                        let c = self.expr(&mut cx, cond);
                        let msg = message
                            .as_ref()
                            .map(|m| m.value.clone())
                            .unwrap_or_else(|| "assertion".into());
                        self.m.properties.push(Property {
                            name: format!("{}: {msg}", mon.name.value),
                            span: *span,
                            instances: vec![Instance {
                                binding: String::new(),
                                check: Check::Invariant(c),
                                frame: cx.frame as usize,
                                names: cx.names,
                            }],
                        });
                    }
                }
            }
            self.m.monitors.push(Monitor {
                name: mon.name.value.clone(),
                handlers,
            });
            idx += 1;
        }
    }

    pub fn properties(&mut self) {
        let ast = self.ast;
        for item in &ast.items {
            match &item.kind {
                ItemKind::Expect { name, formula } => {
                    if qedo_core::refine::made(name.span, formula.span) {
                        self.m.refined.push(name.span);
                    }
                    let instances =
                        self.instances(formula, &mut |c, cx, body| c.classify(cx, body));
                    self.m.properties.push(Property {
                        name: name.value.clone(),
                        span: item.span,
                        instances,
                    });
                }
                ItemKind::Scenario {
                    name,
                    modifiers,
                    pattern,
                } => {
                    let mut impossible = false;
                    for m in modifiers {
                        match m.text().as_str() {
                            "impossible" => impossible = true,
                            other => self.error(
                                m.span,
                                format!("unknown scenario option `{other}`; expected impossible"),
                            ),
                        }
                    }
                    let instances = self.instances(pattern, &mut |c, cx, body| {
                        let p = c.seq(cx, body);
                        Some(if impossible {
                            Check::Never(p)
                        } else {
                            Check::Witness(p)
                        })
                    });
                    self.m.properties.push(Property {
                        name: format!("scenario: {}", name.value),
                        span: item.span,
                        instances,
                    });
                }
                _ => {}
            }
        }
    }

    /// Expands `for each` at the start of a property into one instance per
    /// combination of values.
    fn instances(
        &mut self,
        formula: &ast::Expr,
        make: &mut dyn FnMut(&mut Self, &mut Cx, &ast::Expr) -> Option<Check>,
    ) -> Vec<Instance> {
        let Some((bindings, body)) = self.bindings(formula) else {
            return vec![];
        };
        let mut out = Vec::new();
        for b in bindings {
            let mut cx = Cx::new(None);
            cx.property = true;
            for (n, v) in &b {
                cx.bind_value(n, v.clone());
            }
            let binding = b
                .iter()
                .map(|(n, v)| {
                    // In a module the name is `Lock.n`.
                    let n = n.rsplit('.').next().unwrap_or(n);
                    // `refines` puts a number after its own: `me'3`.
                    let n = n.split('\'').next().unwrap_or(n);
                    format!("{n} = {}", self.show(v))
                })
                .collect::<Vec<_>>()
                .join(", ");
            if let Some(check) = make(self, &mut cx, body) {
                out.push(Instance {
                    binding,
                    check,
                    frame: cx.frame as usize,
                    names: cx.names,
                });
            }
        }
        out
    }

    /// Every choice of the values of `for each` at the start of `formula`, and
    /// what comes after it. `None` after an error.
    fn bindings<'e>(&mut self, formula: &'e ast::Expr) -> Option<(Vec<Binding>, &'e ast::Expr)> {
        let mut bindings = vec![vec![]];
        let mut outer: Vec<&str> = vec![];
        let mut body = formula;
        while let Some((names, domain, filter, inner)) = for_each(body) {
            let bind = Bind {
                names,
                domain,
                filter,
            };
            bindings = self.grow("for each", &outer, &bindings, bind)?;
            outer.extend(names.iter().map(|n| n.name.as_str()));
            body = inner;
        }
        Some((bindings, body))
    }

    /// Reports what is wrong with the set and the `where` of `bind` if there are
    /// no values to try them with. `outer` are the names around it.
    fn binds(&mut self, outer: &[&str], bind: Bind) -> bool {
        let errors = self.diags.len();
        let mut cx = Cx::constant();
        cx.open = true;
        for name in outer {
            cx.local(name, BindKind::Scoped);
        }
        let mut parts = vec![self.expr(&mut cx, bind.domain)];
        for n in bind.names {
            cx.local(&n.name, BindKind::Scoped);
        }
        parts.extend(bind.filter.map(|filter| self.expr(&mut cx, filter)));
        for part in parts {
            // Through a definition, as a variable itself is an error already.
            if !crate::explore::state_free(&self.m.defs, &part) {
                let what = "this needs the current state, so it cannot be used here";
                self.error(part.span, what);
            }
        }
        self.diags.len() == errors
    }

    /// What the constant `e` is with the values of `binding`.
    fn value_with(&mut self, binding: &[(String, Value)], e: &ast::Expr) -> Option<Value> {
        let mut cx = Cx::constant();
        for (n, v) in binding {
            cx.bind_value(n, v.clone());
        }
        let errors = self.diags.len();
        let e = self.expr(&mut cx, e);
        if self.diags.len() > errors {
            return None;
        }
        self.eval_const(&e, cx.frame as usize)
    }

    /// Each of the `bindings`, which hold values for the `outer` names, with
    /// every choice of values for the names of `bind`.
    fn grow(
        &mut self,
        word: &str,
        outer: &[&str],
        bindings: &[Binding],
        bind: Bind,
    ) -> Option<Vec<Binding>> {
        let Bind {
            names,
            domain,
            filter,
        } = bind;
        let mut next = Vec::new();
        let mut tried = false;
        for b in bindings {
            let values: Vec<Value> = match self.value_with(b, domain)? {
                Value::Set(s) => s.iter().cloned().collect(),
                Value::List(l) => l.iter().cloned().collect(),
                Value::Map(m) => m.keys().cloned().collect(),
                other => {
                    let shown = self.show(&other);
                    self.error(
                        domain.span,
                        format!("`{word}` needs a fixed collection, not {shown}"),
                    );
                    return None;
                }
            };
            let mut combos: Vec<Vec<(String, Value)>> = vec![b.clone()];
            for n in names {
                let mut grown = Vec::new();
                for c in &combos {
                    for v in &values {
                        let mut c2 = c.clone();
                        c2.push((n.name.clone(), v.clone()));
                        grown.push(c2);
                    }
                }
                combos = grown;
            }
            for c in combos {
                tried = true;
                let fits = match filter {
                    Some(f) => self.value_with(&c, f)?,
                    None => Value::Bool(true),
                };
                match fits {
                    Value::Bool(true) => next.push(c),
                    Value::Bool(false) => {}
                    _ => {
                        let what = "a `where` condition must be true or false";
                        self.error(filter.unwrap_or(domain).span, what);
                        return None;
                    }
                }
            }
        }
        // A mistake is one also where no value shows it.
        (tried || self.binds(outer, bind)).then_some(next)
    }

    /// The `fair` lines. The actions in them owe nothing by themselves.
    pub fn promises(&mut self) {
        let ast = self.ast;
        let lines = ast.items.iter().filter_map(|item| match &item.kind {
            ItemKind::Fair { strongly, steps } => Some((item.span, *strongly, steps)),
            _ => None,
        });
        for (line, (span, strongly, steps)) in lines.enumerate() {
            let mut bindings = vec![vec![]];
            let mut names = vec![];
            let mut steps = steps;
            let mut known = true;
            while let ast::FairSteps::Bind {
                each: true,
                names: new,
                domain,
                filter,
                steps: inner,
            } = steps
            {
                let filter = filter.as_ref();
                let bind = Bind {
                    names: new,
                    domain,
                    filter,
                };
                let outer: Vec<_> = names.iter().map(|(name, _)| *name).collect();
                let grown = self.fair_bind(bind, &mut names);
                match grown.then(|| self.grow("for each", &outer, &bindings, bind)) {
                    Some(Some(grown)) => bindings = grown,
                    _ => {
                        known = false;
                        break;
                    }
                }
                steps = inner;
            }
            if !known {
                continue;
            }
            let mut actions = vec![];
            let errors = self.diags.len();
            let outer = FairOuter::default();
            self.fair_parts(&names, steps, &outer, &mut actions);
            let place = self.line_of(span);
            let promises = self.m.promises.len();
            let each: Vec<_> = names.iter().map(|(name, _)| *name).collect();
            if bindings.is_empty() {
                // Only for the mistakes.
                for part in &actions {
                    if self.choices(part, &each, vec![]).is_none() {
                        break;
                    }
                }
            }
            for binding in &bindings {
                let steps = actions.iter();
                let steps = steps.map(|part| self.steps(part, &each, binding, &place));
                // One mistake does not hide those in the other parts.
                let steps: Vec<_> = steps.collect();
                let Some(steps) = steps.into_iter().collect::<Option<Vec<_>>>() else {
                    break;
                };
                let steps = steps.concat();
                if steps.is_empty() {
                    continue;
                }
                self.m.promises.push(Promise {
                    line,
                    place: place.clone(),
                    fairness: match strongly {
                        true => Fairness::Strong,
                        false => Fairness::Weak,
                    },
                    steps,
                });
            }
            if self.diags.len() == errors {
                self.missing(span, &actions, promises, bindings.is_empty());
            }
        }
        for unit in &mut self.m.units {
            if self.m.in_promises.iter().any(|step| step.is(unit)) {
                unit.fairness = Fairness::Unfair;
            }
        }
    }

    /// Says which `actions` of the line at `span` nothing is promised about. Its
    /// promises start at `first`, and `each` says that its `for each` has no
    /// values.
    fn missing(&mut self, span: Span, actions: &[FairPart], first: usize, each: bool) {
        let place = self.line_of(span);
        let why = match each {
            true => "its `for each` has no values to go through",
            false => "its `some` has no values to choose from",
        };
        let made = self.m.promises[first..].iter().flat_map(|p| &p.steps);
        let made: Vec<_> = made
            .map(|step| (step.of_any_copy().who, step.name))
            .collect();
        let mut names = vec![];
        for FairPart { step, .. } in actions {
            let mut name = self.syms.name(step.name).to_owned();
            if let Some((actor, _)) = step.who {
                name = format!("{}.{name}", self.m.actors[actor as usize].name);
            }
            let name = format!("`{name}`");
            if !made.contains(&(step.who, step.name)) && !names.contains(&name) {
                names.push(name);
            }
        }
        if !names.is_empty() {
            let names = names.join(" or ");
            let note = format!("`fair` in {place} promises nothing about {names}, because {why}.");
            self.m.note(span, note);
        }
    }

    /// Collects the actions in `steps`, with what is around them. This does not
    /// ask for the values of `names`, which `for each` and `some` bind, so it is
    /// the same for all checked sizes.
    fn fair_parts<'e>(
        &mut self,
        names: &[(&'e str, Option<u32>)],
        steps: &'e ast::FairSteps,
        outer: &FairOuter<'e>,
        all: &mut Vec<FairPart<'e>>,
    ) {
        match steps {
            ast::FairSteps::Bind {
                each: false,
                names: new,
                domain,
                filter,
                steps,
            } => {
                let bind = Bind {
                    names: new,
                    domain,
                    filter: filter.as_ref(),
                };
                let mut names = names.to_vec();
                if self.fair_bind(bind, &mut names) {
                    let mut outer = outer.clone();
                    outer.some.push(bind);
                    self.fair_parts(&names, steps, &outer, all);
                }
            }
            ast::FairSteps::Bind { domain, .. } => self.error_help(
                domain.span,
                "`for each` has to come first in a `fair` line",
                "write it around everything else, like `fair for each p in Phil: \
                 (p.Take when full) or p.Give`",
            ),
            ast::FairSteps::Or(parts) => {
                for part in parts {
                    self.fair_parts(names, part, outer, all);
                }
            }
            ast::FairSteps::When(steps, condition) => {
                let mut outer = outer.clone();
                outer.conditions.push(Condition {
                    e: condition,
                    names: names.len(),
                });
                self.fair_parts(names, steps, &outer, all);
            }
            ast::FairSteps::Action(e) => {
                let (action, values) = match &e.kind {
                    ExprKind::Call { callee, args } => (&**callee, Some(args.as_slice())),
                    _ => (e, None),
                };
                let Some((step, params)) = self.promised_action(names, action) else {
                    return;
                };
                let part = FairPart {
                    some: outer.some.clone(),
                    action,
                    values,
                    conditions: outer.conditions.clone(),
                    params,
                    step,
                };
                if self.makes_sense(&part, names) {
                    all.push(part);
                }
            }
        }
    }

    /// Adds the names that `bind` binds, with the actor that they are copies of.
    /// Reports a name that cannot be used.
    fn fair_bind<'e>(&mut self, bind: Bind<'e>, names: &mut Vec<(&'e str, Option<u32>)>) -> bool {
        if let Some(any) = bind.names.iter().find(|n| n.name == "_") {
            let what = "`_` stands for any value in a `fair` line, so it is no name here";
            self.error_help(any.span, what, "write a name, like `p`");
            return false;
        }
        // An actor, not one of the names, which may be a copy of it.
        let hidden: Vec<_> = names.iter().map(|&(n, _)| (n, None)).collect();
        let actor = self.promised_actor(&hidden, bind.domain);
        names.extend(bind.names.iter().map(|n| (n.name.as_str(), actor)));
        true
    }

    /// The `bindings` of the names of `for each`, `each`, with every choice of the
    /// `some` around `part`.
    fn choices(
        &mut self,
        part: &FairPart,
        each: &[&str],
        mut bindings: Vec<Binding>,
    ) -> Option<Vec<Binding>> {
        let mut outer = each.to_vec();
        for bind in &part.some {
            bindings = self.grow("some", &outer, &bindings, *bind)?;
            outer.extend(bind.names.iter().map(|n| n.name.as_str()));
        }
        Some(bindings)
    }

    /// The steps that `part` asks for with these values of the names of
    /// `for each`, `each`: one for every choice of its `some`.
    fn steps(
        &mut self,
        part: &FairPart,
        each: &[&str],
        binding: &Binding,
        line: &str,
    ) -> Option<Vec<PromisedStep>> {
        let mut steps = vec![];
        for binding in &self.choices(part, each, vec![binding.clone()])? {
            let step = self.of_copy(part.step, part.action, binding)?;
            let step = self.only(step, part, binding, line)?;
            // `Take` is the same for every choice.
            if !steps.contains(&step) {
                steps.push(step);
            }
        }
        Some(steps)
    }

    /// Reports what is wrong with the values and conditions of `part`, whatever
    /// the values of `names` are.
    fn makes_sense(&mut self, part: &FairPart, names: &[(&str, Option<u32>)]) -> bool {
        let errors = self.diags.len();
        let mut cx = Cx::new(None);
        cx.property = true;
        cx.open = true;
        for condition in &part.conditions {
            cx.push();
            for (name, _) in &names[..condition.names] {
                cx.local(name, BindKind::Scoped);
            }
            self.fair_value(&mut cx, condition.e);
            cx.pop();
        }
        for (name, _) in names {
            cx.local(name, BindKind::Scoped);
        }
        let Some(args) = part.values else {
            return self.diags.len() == errors;
        };
        for arg in args {
            if let Some(name) = &arg.name {
                let help = "write only the values, in the order of the parameters";
                self.error_help(name.span, "the values in a `fair` line have no names", help);
            }
            if !any_value(&arg.value) {
                self.fair_value(&mut cx, &arg.value);
            }
        }
        let (takes, not) = (part.params.len(), args.len());
        if takes != not {
            let name = self.syms.name(part.step.name);
            let what = format!("`{name}` takes {takes} value(s), not {not}");
            let help = match takes {
                0 => "leave the brackets out",
                _ => "write `_` where any value will do, or leave the brackets out",
            };
            self.error_help(part.action.span, what, help);
        }
        self.diags.len() == errors
    }

    /// The action that is written as `e`, as one of any copy, with its
    /// parameters.
    fn promised_action(
        &mut self,
        names: &[(&str, Option<u32>)],
        e: &ast::Expr,
    ) -> Option<(PromisedStep, Vec<ast::Param>)> {
        let (name, who) = match &e.kind {
            ExprKind::Name(name) => {
                let hidden = names.iter().any(|(n, _)| *n == name.name);
                if hidden || !matches!(self.globals.get(&name.name), Some(G::Action)) {
                    let what = format!("`{}` is not an action; {FAIR_TAKES}", name.name);
                    self.error(name.span, what);
                    return None;
                }
                (name, None)
            }
            ExprKind::Field { base, field } => {
                // Whatever the values are, it has to mean something.
                let errors = self.diags.len();
                let mut cx = Cx::constant();
                for (name, _) in names {
                    cx.local(name, BindKind::Scoped);
                }
                self.expr(&mut cx, base);
                if self.diags.len() > errors {
                    return None;
                }
                let actor = match &base.kind {
                    // `Phil[1]`, not an item of one of the names.
                    ExprKind::Index { base, .. } => {
                        let hidden: Vec<_> = names.iter().map(|&(n, _)| (n, None)).collect();
                        self.promised_actor(&hidden, base)
                    }
                    _ => self.promised_actor(names, base),
                };
                let Some(actor) = actor else {
                    self.error_help(
                        base.span,
                        format!("it is not clear which actor this `{}` is of", field.name),
                        "name the actor, like `Phil[1].Take`, or `p.Take` after \
                         `p in Phil where p != Phil[1]:`",
                    );
                    return None;
                };
                (field, Some((actor, None)))
            }
            _ => {
                self.error(e.span, FAIR_TAKES);
                return None;
            }
        };
        let step = PromisedStep {
            who,
            name: self.syms.intern(&name.name),
            only: None,
        };
        let params = self.can_promise(step, name)?;
        if !self.m.in_promises.contains(&step) {
            self.m.in_promises.push(step);
        }
        Some((step, params))
    }

    /// The actor that is written as `e`, or that the name `e` is a copy of.
    fn promised_actor(&self, names: &[(&str, Option<u32>)], e: &ast::Expr) -> Option<u32> {
        let ExprKind::Name(name) = &e.kind else {
            return None;
        };
        // The last one hides the others.
        if let Some((_, actor)) = names.iter().rev().find(|(n, _)| *n == name.name) {
            return *actor;
        }
        match self.globals.get(&name.name) {
            Some(G::Actor(actor)) => Some(*actor),
            _ => None,
        }
    }

    /// Whether a `fair` line can be about this action. Reports why not.
    fn can_promise(&mut self, step: PromisedStep, name: &ast::Ident) -> Option<Vec<ast::Param>> {
        let errors = self.diags.len();
        let mut top = self.ast.items.iter();
        let mut shown = name.name.clone();
        let action = match step.who {
            None => top.find_map(|item| match &item.kind {
                ItemKind::Action(a) if a.name.name == name.name => Some(a),
                _ => None,
            }),
            Some((actor, _)) => {
                self.has_step(actor, name, true);
                let info = &self.m.actors[actor as usize];
                shown = format!("{}.{shown}", info.name);
                if info.pauses {
                    let who = info.name.clone();
                    let what = "so nothing can be promised about its actions";
                    self.error(name.span, format!("`{who}` `may pause`, {what}"));
                }
                let item = &self.ast.items[self.actor_scopes[actor as usize].item];
                let ItemKind::Actor(decl) = &item.kind else {
                    unreachable!("actor scope of a non-actor item")
                };
                decl.items.iter().find_map(|item| match item {
                    ast::ActorItem::Action(a) if a.name.name == name.name => Some(a),
                    _ => None,
                })
            }
        };
        if self.diags.len() > errors {
            return None;
        }
        let Some(action) = action else {
            self.error_help(
                name.span,
                format!("`{shown}` is a step of a process, and `fair` takes actions"),
                "a whole process can be fair: `process (strongly fair):`",
            );
            return None;
        };
        let own = action.modifiers.iter().map(|m| m.text());
        if let Some(own) = own.clone().find(|text| text.ends_with("fair")) {
            self.error_help(
                name.span,
                format!("`{shown}` is `({own})`, so it cannot be in a `fair` line"),
                "the `fair` lines say all that is promised about an action that they name",
            );
            return None;
        }
        Some(action.params.clone())
    }

    /// The step for the copy that `action` names, with these values of
    /// `for each` and `some`.
    fn of_copy(
        &mut self,
        step: PromisedStep,
        action: &ast::Expr,
        binding: &[(String, Value)],
    ) -> Option<PromisedStep> {
        let (Some((actor, _)), ExprKind::Field { base, .. }) = (step.who, &action.kind) else {
            return Some(step);
        };
        let mut cx = Cx::constant();
        for (n, v) in binding {
            cx.bind_value(n, v.clone());
        }
        // The name of an actor means any copy.
        if matches!(&base.kind, ExprKind::Name(n) if cx.lookup(&n.name).is_none()) {
            return Some(step);
        }
        let copy = self.expr(&mut cx, base);
        let Value::Actor(_, copy) = self.eval_const(&copy, cx.frame as usize)? else {
            unreachable!("only copies of an actor are left")
        };
        let who = Some((actor, Some(copy)));
        Some(PromisedStep { who, ..step })
    }

    /// The same step, only with the values and under the conditions of `part`.
    fn only(
        &mut self,
        step: PromisedStep,
        part: &FairPart,
        binding: &[(String, Value)],
        line: &str,
    ) -> Option<PromisedStep> {
        let mut values = part.values.into_iter().flatten();
        if values.all(|arg| any_value(&arg.value)) && part.conditions.is_empty() {
            return Some(step);
        }
        let mut units = self.m.units.iter().filter(|unit| step.is(unit));
        let Some(UnitKind::Program { prog, .. }) = units.next().map(|unit| &unit.kind) else {
            // The program has an error elsewhere, so the action is not there.
            return Some(step);
        };
        let mut program = self.m.programs[*prog as usize].clone();
        let errors = self.diags.len();
        // The parameters and names of the action are not known here.
        let mut cx = Cx::new(None);
        cx.property = true;
        cx.frame = program.frame as Local;
        cx.names = std::mem::take(&mut program.names);
        let mut conditions = vec![];
        for &Condition { e, names } in &part.conditions {
            cx.push();
            for (n, v) in &binding[..names] {
                cx.bind_value(n, v.clone());
            }
            let errors = self.diags.len();
            let condition = self.fair_value(&mut cx, e);
            cx.pop();
            if self.diags.len() > errors {
                continue;
            }
            let ty = self.ty_of(&cx, &condition);
            if let Some(ty) = ty.filter(|ty| !infer::may_equal(&self.m, ty, &Ty::Bool)) {
                let ty = kind_of(&ty, self.synced());
                let what = format!("the condition after `when` must be true or false, not {ty}");
                self.error(e.span, what);
            }
            conditions.push(condition);
        }
        for (n, v) in binding {
            cx.bind_value(n, v.clone());
        }
        let mut values = vec![];
        let args = part.values.unwrap_or_default();
        for ((arg, param), ins) in args.iter().zip(&part.params).zip(&mut program.code) {
            if any_value(&arg.value) {
                continue;
            }
            let errors = self.diags.len();
            let value = self.fair_value(&mut cx, &arg.value);
            if self.diags.len() > errors {
                continue;
            }
            let I::Pick(_, all, _) = &mut ins.i else {
                unreachable!("an action starts with its parameters")
            };
            // The value is worked out once, before the step.
            let given = cx.local("_", BindKind::Scoped);
            let one = cx.local("_", BindKind::Scoped);
            let is = |k| Box::new(E::new(k, value.span));
            let equal = K::Binary(BinaryOp::Eq, is(K::Local(one)), is(K::Local(given)));
            let domain = std::mem::replace(&mut all.k, K::Lit(Value::None));
            all.k = K::Comprehension {
                kind: Comp::Set,
                element: is(K::Local(one)),
                value: None,
                binds: vec![one],
                domain: Box::new(E::new(domain, all.span)),
                filter: Some(is(equal)),
            };
            self.may_fit(&cx, part, param, (&arg.value, given, &value), all, line);
            values.push((given, value));
        }
        if self.diags.len() > errors {
            return None;
        }
        program.frame = cx.frame as usize;
        program.names = cx.names;
        self.m.narrowed.push(Narrowed {
            conditions,
            values,
            program,
        });
        let only = Some(self.m.narrowed.len() as u32 - 1);
        Some(PromisedStep { only, ..step })
    }

    /// Reports a value that parameter `param` never has. `fits` is the set of
    /// its values that are equal to it.
    fn may_fit(
        &mut self,
        cx: &Cx,
        part: &FairPart,
        param: &ast::Param,
        (arg, given, value): (&ast::Expr, Local, &E),
        fits: &E,
        line: &str,
    ) {
        let action = self.syms.name(part.step.name).to_string();
        // Without the prefix that it has in another file.
        let name = param.name.name.rsplit('.').next().unwrap_or_default();
        // Another constant, or another value of a name, may fit.
        if !self.is_const(cx, arg) {
            let takes = self.ty(&param.ty);
            let is = self.ty_of(cx, value);
            if let (Some(takes), Some(is)) = (takes, is) {
                if !infer::may_equal(&self.m, &takes, &is) {
                    let m = self.synced();
                    let (takes, is) = (takes.show(m), kind_of(&is, m));
                    let what = format!("`{name}` of `{action}` is {takes}, and this is {is}");
                    self.error(arg.span, what);
                    return;
                }
            }
        }
        self.sync_model();
        let mut frame = vec![Value::None; cx.frame as usize];
        let fixed = |e: &E, frame: &mut Vec<Value>| eval_const(&self.m, e, frame).ok();
        let Some(value) = fixed(value, &mut frame) else {
            return;
        };
        frame[given as usize] = value.clone();
        if fixed(fits, &mut frame) != Some(Value::empty_set()) {
            return;
        }
        let about = format!("`fair` in {line} promises nothing about `{action}` with `{name}` = ");
        if !self.m.notes.iter().any(|note| note.starts_with(&about)) {
            let value = self.show(&value);
            let note = format!("{about}{value}, because `{name}` never has this value.");
            self.m.note(arg.span, note);
        }
    }

    /// A value or condition of a `fair` line, which reads the state before the
    /// step.
    fn fair_value(&mut self, cx: &mut Cx, e: &ast::Expr) -> E {
        let value = self.expr(cx, e);
        self.state_only(&value, "a `fair` line");
        if crate::explore::asks_enabled(&self.m.defs, &value) {
            self.error(e.span, "a `fair` line cannot use `enabled`");
        }
        value
    }

    /// Decides how a property is checked.
    fn classify(&mut self, cx: &mut Cx, f: &ast::Expr) -> Option<Check> {
        match &f.kind {
            ExprKind::Unary {
                op: UnaryOp::Possible,
                operand,
            } => {
                if temporal(operand) {
                    self.error(operand.span, "`possible` takes a condition on one state");
                    return None;
                }
                Some(Check::Possible(self.expr(cx, operand)))
            }
            ExprKind::Unary {
                op: UnaryOp::Always,
                operand,
            } if matches!(
                operand.kind,
                ExprKind::Unary {
                    op: UnaryOp::Possible,
                    ..
                }
            ) =>
            {
                let ExprKind::Unary { operand: inner, .. } = &operand.kind else {
                    unreachable!()
                };
                if temporal(inner) {
                    self.error(
                        inner.span,
                        "`always possible` takes a condition on one state",
                    );
                    return None;
                }
                let c = self.expr(cx, inner);
                self.state_only(&c, "`always possible`");
                Some(Check::AlwaysPossible(c))
            }
            ExprKind::Unary {
                op: UnaryOp::Conserved,
                operand,
            } => {
                let e = self.expr(cx, operand);
                self.state_only(&e, "`conserved`");
                Some(Check::Conserved(e))
            }
            ExprKind::Unary {
                op: UnaryOp::Never,
                operand,
            } if has_seq(operand) => Some(Check::Never(self.seq(cx, operand))),
            ExprKind::Unary {
                op: UnaryOp::Always,
                operand,
            } if !temporal(operand) => Some(Check::Invariant(self.expr(cx, operand))),
            ExprKind::Unary {
                op: UnaryOp::Never,
                operand,
            } if !temporal(operand) => {
                let c = self.expr(cx, operand);
                let span = c.span;
                Some(Check::Invariant(E::new(K::Not(Box::new(c)), span)))
            }
            _ if !temporal(f) => Some(Check::Start(self.expr(cx, f))),
            _ => self.formula(cx, f).map(Check::Ltl),
        }
    }

    fn formula(&mut self, cx: &mut Cx, f: &ast::Expr) -> Option<Formula> {
        let b = Box::new;
        if !temporal(f) {
            return Some(Formula::Atom(self.expr(cx, f)));
        }
        Some(match &f.kind {
            ExprKind::Unary { op, operand } => {
                let inner = self.formula(cx, operand)?;
                match op {
                    UnaryOp::Not => Formula::Not(b(inner)),
                    UnaryOp::Always => Formula::Always(b(inner)),
                    UnaryOp::Eventually => Formula::Eventually(b(inner)),
                    UnaryOp::Never => Formula::Always(b(Formula::Not(b(inner)))),
                    UnaryOp::Next => Formula::Next(b(inner)),
                    UnaryOp::Possible => {
                        self.error(f.span, "`possible` must be the whole property (it is about some run, not every run)");
                        return None;
                    }
                    _ => {
                        self.error(
                            f.span,
                            "this operator cannot be applied to a temporal formula",
                        );
                        return None;
                    }
                }
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let l = self.formula(cx, lhs)?;
                let r = self.formula(cx, rhs)?;
                match op {
                    BinaryOp::And => Formula::And(b(l), b(r)),
                    BinaryOp::Or => Formula::Or(b(l), b(r)),
                    BinaryOp::Implies => Formula::Or(b(Formula::Not(b(l))), b(r)),
                    BinaryOp::Until => Formula::Until(b(l), b(r)),
                    BinaryOp::LeadsTo => Formula::Always(b(Formula::Or(
                        b(Formula::Not(b(l))),
                        b(Formula::Eventually(b(r))),
                    ))),
                    _ => {
                        self.error(
                            f.span,
                            "this operator cannot be applied to a temporal formula",
                        );
                        return None;
                    }
                }
            }
            ExprKind::Message { subject, .. } if is_enabled(subject) => {
                self.error(f.span, ENABLED_MESSAGE);
                return None;
            }
            ExprKind::Seq { .. } | ExprKind::Message { .. } => {
                self.error(
                    f.span,
                    "an event pattern must be used as `never (pattern)` or in a `scenario`",
                );
                return None;
            }
            _ => {
                self.error(f.span, "this cannot be used in a temporal formula");
                return None;
            }
        })
    }

    /// An event sequence: `A then B then, without C, D`.
    pub fn seq(&mut self, cx: &mut Cx, e: &ast::Expr) -> Pattern {
        let mut parts: Vec<&ast::Expr> = Vec::new();
        let mut links_ast: Vec<&SeqKind> = Vec::new();
        fn flatten<'e>(
            e: &'e ast::Expr,
            parts: &mut Vec<&'e ast::Expr>,
            links: &mut Vec<&'e SeqKind>,
        ) {
            match &e.kind {
                ExprKind::Seq { kind, lhs, rhs } => {
                    flatten(lhs, parts, links);
                    links.push(kind);
                    flatten(rhs, parts, links);
                }
                _ => parts.push(e),
            }
        }
        flatten(e, &mut parts, &mut links_ast);
        if parts.len() > 63 {
            self.error(e.span, "a pattern can have at most 63 events");
            parts.truncate(63);
            links_ast.truncate(62);
        }
        cx.pattern = true;
        let mut event = |e: &ast::Expr| {
            // Names in a condition, as in `[last step is A receives Hi(n: k)
            // and x > k]`, are only for that condition.
            let condition = matches!(e.kind, ExprKind::List(_));
            if condition {
                cx.push();
            }
            cx.event = !condition;
            let out = self.event(cx, e);
            cx.event = false;
            if condition {
                cx.pop();
            }
            cx.end_event();
            out
        };
        let events = parts.iter().map(|p| event(p)).collect();
        let links = links_ast
            .iter()
            .map(|k| match k {
                SeqKind::Then => Link::Then,
                SeqKind::Immediately => Link::Immediately,
                SeqKind::Without(w) => Link::Without(event(w), w.span),
            })
            .collect();
        cx.pattern = false;
        Pattern {
            events,
            spans: parts.iter().map(|p| p.span).collect(),
            links,
            frame: cx.frame as usize,
        }
    }
}
