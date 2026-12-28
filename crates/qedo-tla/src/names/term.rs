//! Finds what the names in expressions mean.

use super::scope::{add, error, Resolver, Result};
use super::*;
use crate::ast::{self, Expr, ExprKind, Part, PartKind};
use crate::ops;

/// What TLA+ itself calls by a word.
pub(super) fn word(name: &str) -> Option<&'static str> {
    let words = ["TRUE", "FALSE", "BOOLEAN", "STRING"];
    words.into_iter().find(|word| *word == name)
}

/// `1 argument`, `2 arguments`
pub(super) fn arguments(count: usize) -> String {
    match count {
        0 => "no arguments".to_string(),
        1 => "1 argument".to_string(),
        _ => format!("{count} arguments"),
    }
}

/// A use of a name before its arguments are read.
struct Head {
    /// The name as the text has it, for messages.
    name: String,
    /// For each argument, how many arguments it takes itself.
    params: Vec<usize>,
    target: Target,
}

enum Target {
    Symbol(SymbolId),
    Local(LocalId),
    Def(Path, DefId),
}

type Path = Vec<(InstanceId, Vec<Term>)>;

impl Head {
    fn with(self, args: Vec<Term>) -> TermKind {
        match self.target {
            Target::Symbol(id) => TermKind::Symbol(id, args),
            Target::Local(id) => TermKind::Local(id, args),
            Target::Def(path, def) => TermKind::Use { path, def, args },
        }
    }
}

impl Resolver<'_> {
    pub fn term(&mut self, expr: &Expr) -> Result<Term> {
        let span = expr.span;
        let kind = match &expr.kind {
            ExprKind::Paren(inner) | ExprKind::Label { body: inner, .. } => {
                return self.term(inner);
            }
            ExprKind::Number(text) => TermKind::Number(text.as_str().into()),
            ExprKind::String(text) => TermKind::String(text.as_str().into()),
            ExprKind::Ref(parts) => return self.parts(parts, 0, span),
            ExprKind::Lambda { .. } => {
                return error(
                    span,
                    "`LAMBDA` can only stand for an operator, as an argument",
                );
            }
            ExprKind::Infix(..)
            | ExprKind::Prefix(..)
            | ExprKind::Postfix(..)
            | ExprKind::Index(..)
            | ExprKind::Field(..) => return self.row(expr),
            ExprKind::Product(sets) => TermKind::Product(self.terms(sets)?),
            ExprKind::List { and, items } => TermKind::List {
                and: *and,
                items: self.terms(items)?,
            },
            ExprKind::If { test, then, other } => {
                TermKind::If([self.term(test)?, self.term(then)?, self.term(other)?])
            }
            ExprKind::Case { arms, other } => {
                let mut read = Vec::new();
                for (test, value) in arms {
                    read.push((self.term(test)?, self.term(value)?));
                }
                TermKind::Case {
                    arms: read,
                    other: self.optional(other.as_deref())?,
                }
            }
            ExprKind::Let { units, body } => {
                let (defs, instances, body) = self.in_let(units, |this| this.term(body))?;
                TermKind::Let {
                    defs: defs.into(),
                    instances: instances.into(),
                    body,
                }
            }
            ExprKind::Quantified { all, bounds, body } => {
                let begin = self.begin();
                let bounds = self.bounds(bounds)?;
                let body = self.term(body)?;
                self.end(begin);
                TermKind::Quantified {
                    all: *all,
                    bounds,
                    body,
                }
            }
            ExprKind::Unbounded {
                all,
                temporal,
                names,
                body,
            } => {
                let begin = self.begin();
                let names = self.locals(names)?;
                let body = self.term(body)?;
                self.end(begin);
                TermKind::Unbounded {
                    all: *all,
                    temporal: *temporal,
                    names,
                    body,
                }
            }
            ExprKind::Choose { names, set, body } => {
                let set = self.optional(set.as_deref())?;
                let begin = self.begin();
                let names = self.names(names)?;
                let body = self.term(body)?;
                self.end(begin);
                TermKind::Choose { names, set, body }
            }
            ExprKind::Set(items) => TermKind::Set(self.terms(items)?),
            ExprKind::Filter { names, set, test } => {
                let set = self.term(set)?;
                let begin = self.begin();
                let names = self.names(names)?;
                let test = self.term(test)?;
                self.end(begin);
                TermKind::Filter { names, set, test }
            }
            ExprKind::Each { value, bounds } => {
                let begin = self.begin();
                let bounds = self.bounds(bounds)?;
                let value = self.term(value)?;
                self.end(begin);
                TermKind::Each { value, bounds }
            }
            ExprKind::Tuple(items) => TermKind::Tuple(self.terms(items)?),
            ExprKind::Function { bounds, value } => {
                let begin = self.begin();
                let bounds = self.bounds(bounds)?;
                let value = self.term(value)?;
                self.end(begin);
                TermKind::Function {
                    itself: None,
                    bounds,
                    value,
                }
            }
            ExprKind::Functions(from, to) => TermKind::Functions(self.term(from)?, self.term(to)?),
            ExprKind::Record(fields) => TermKind::Record(self.fields(fields)?),
            ExprKind::Records(fields) => TermKind::Records(self.fields(fields)?),
            ExprKind::Except { base, changes } => {
                let base = self.term(base)?;
                let changes = changes.iter().map(|change| self.change(change));
                TermKind::Except {
                    base,
                    changes: changes.collect::<Result<_>>()?,
                }
            }
            ExprKind::Action {
                changes,
                action,
                sub,
            } => TermKind::Action {
                changes: *changes,
                action: self.term(action)?,
                sub: self.term(sub)?,
            },
            ExprKind::Fair {
                strong,
                sub,
                action,
            } => TermKind::Fair {
                strong: *strong,
                sub: self.term(sub)?,
                action: self.term(action)?,
            },
        };
        Ok(Term::new(kind, span))
    }

    fn optional(&mut self, expr: Option<&Expr>) -> Result<Option<Term>> {
        expr.map(|expr| self.term(expr)).transpose()
    }

    fn terms(&mut self, exprs: &[Expr]) -> Result<Vec<Term>> {
        exprs.iter().map(|expr| self.term(expr)).collect()
    }

    fn fields(&mut self, fields: &[(ast::Name, Expr)]) -> Result<Vec<(Rc<str>, Term)>> {
        let read =
            |(name, value): &(ast::Name, Expr)| Ok((name.text.as_str().into(), self.term(value)?));
        fields.iter().map(read).collect()
    }

    fn change(&mut self, change: &ast::Change) -> Result<Changed> {
        // Here `@` is the one of an `EXCEPT` around this one.
        let mut path = Vec::new();
        for step in &change.path {
            path.push(match step {
                ast::Step::Index(args) => Step::Index(self.terms(args)?),
                ast::Step::Field(name) => Step::Field(name.text.as_str().into()),
            });
        }
        let old = Local {
            name: "@".into(),
            args: 0,
            place: self.place(change.value.span),
        };
        let old = add!(self.locals, LocalId, old);
        self.scope.old.push(old);
        let value = self.term(&change.value)?;
        self.scope.old.pop();
        Ok(Changed { path, old, value })
    }

    // --- bound names ---

    fn locals(&mut self, names: &[ast::Name]) -> Result<Vec<LocalId>> {
        names.iter().map(|name| self.local(name, 0)).collect()
    }

    fn names(&mut self, names: &ast::Names) -> Result<Names> {
        Ok(match names {
            ast::Names::Each(names) => Names::Each(self.locals(names)?),
            ast::Names::Tuple(names) => Names::Tuple(self.locals(names)?),
        })
    }

    /// The sets in `x \in S, y \in T`, which cannot use `x` and `y`.
    pub fn sets(&mut self, bounds: &[ast::Bound]) -> Result<Vec<Term>> {
        bounds.iter().map(|bound| self.term(&bound.set)).collect()
    }

    pub fn bind(&mut self, bounds: &[ast::Bound], sets: Vec<Term>) -> Result<Vec<Bound>> {
        let mut read = Vec::new();
        for (bound, set) in bounds.iter().zip(sets) {
            let names = self.names(&bound.names)?;
            read.push(Bound { names, set });
        }
        Ok(read)
    }

    fn bounds(&mut self, bounds: &[ast::Bound]) -> Result<Vec<Bound>> {
        let sets = self.sets(bounds)?;
        self.bind(bounds, sets)
    }

    // --- uses of names ---

    /// Operators in a row, such as `a + -b' + c[1].d`. The row may be long, so this takes no stack
    /// for each operator.
    fn row(&mut self, expr: &Expr) -> Result<Term> {
        // Each operator before its operands, and those from right to left.
        let mut row = Vec::new();
        let mut waiting = vec![expr];
        while let Some(expr) = waiting.pop() {
            row.push(expr);
            match &expr.kind {
                ExprKind::Infix(_, left, right) => waiting.extend([&**left, right]),
                ExprKind::Prefix(_, of)
                | ExprKind::Postfix(_, of)
                | ExprKind::Index(of, _)
                | ExprKind::Field(of, _) => waiting.push(of),
                _ => {}
            }
        }
        let mut done: Vec<Term> = Vec::new();
        for expr in row.into_iter().rev() {
            let mut operands = |count: usize| done.split_off(done.len() - count);
            let kind = match &expr.kind {
                ExprKind::Infix(symbol, ..) => {
                    let args = operands(2);
                    self.operator(symbol, args)?
                }
                ExprKind::Prefix(symbol, _) | ExprKind::Postfix(symbol, _) => {
                    let args = operands(1);
                    self.operator(symbol, args)?
                }
                ExprKind::Index(_, args) => {
                    let base = operands(1).remove(0);
                    TermKind::Index(base, self.terms(args)?)
                }
                ExprKind::Field(_, name) => {
                    let base = operands(1).remove(0);
                    TermKind::Field(base, name.text.as_str().into())
                }
                _ => {
                    done.push(self.term(expr)?);
                    continue;
                }
            };
            let span = expr.span;
            done.push(Term::new(kind, span));
        }
        Ok(done.remove(0))
    }

    /// `a + b` and the like, also where a module defines `+`.
    fn operator(&mut self, symbol: &ast::Symbol, args: Vec<Term>) -> Result<TermKind> {
        if ops::of_language(symbol.op) {
            return Ok(TermKind::Op(symbol.op, args));
        }
        let name = symbol.op.name.to_string();
        let meaning = self.lookup(&name, symbol.span)?;
        let head = self.head(meaning, name, Vec::new(), symbol.span)?;
        let expected = vec![0; args.len()];
        if head.params != expected {
            let message = format!(
                "`{}` is an operator with {}, not one between or beside values",
                head.name,
                arguments(head.params.len())
            );
            return error(symbol.span, message);
        }
        Ok(head.with(args))
    }

    /// An argument for a parameter that takes `args` arguments itself.
    pub fn argument(&mut self, expr: &Expr, args: usize) -> Result<Term> {
        if args == 0 {
            return self.term(expr);
        }
        let expected = |found: String| {
            let message = format!(
                "an operator with {} has to stand here, not {found}",
                arguments(args)
            );
            error(expr.span, message)
        };
        match &expr.kind {
            ExprKind::Lambda { params, body } => {
                if params.len() != args {
                    return expected(format!("one with {}", arguments(params.len())));
                }
                let begin = self.begin();
                let params = self.locals(params)?;
                let body = self.term(body)?;
                self.end(begin);
                Ok(Term::new(TermKind::Lambda(params, body), expr.span))
            }
            ExprKind::Ref(parts) => self.parts(parts, args, expr.span),
            _ => expected("a value".to_string()),
        }
    }

    /// The operator or value `name`, which has to take `args` arguments.
    pub fn reference(&mut self, name: &str, args: usize, span: Span) -> Result<Term> {
        let part = Part {
            kind: PartKind::Name(name.to_string()),
            args: Vec::new(),
            span,
        };
        self.parts(&[part], args, span)
    }

    /// A name with all its parts and arguments, such as `I(1)!F(2)`. It is a value, or an
    /// operator that takes `args` arguments.
    fn parts(&mut self, parts: &[Part], args: usize, span: Span) -> Result<Term> {
        let mut path = Path::new();
        let mut names = String::new();
        let mut at = 0;
        // `I!F` as an operator takes the arguments of `I(p)` first.
        let whole = args > 0 && parts.iter().all(|part| part.args.is_empty());
        let mut unnamed = Vec::new();
        // Walks through the instances: the names after `!` are those of the module.
        let mut head = loop {
            let part = &parts[at];
            let name = match &part.kind {
                PartKind::Name(name) => name,
                PartKind::OldValue => match self.scope.old.last() {
                    Some(old) if parts.len() == 1 => {
                        let kind = TermKind::Local(*old, Vec::new());
                        return self.fits(Term::new(kind, span), args);
                    }
                    Some(_) => return error(part.span, "no part of `@` has a name"),
                    None => {
                        return error(
                            part.span,
                            "`@` has a meaning only in the new value of an `EXCEPT`",
                        )
                    }
                },
                _ => return error(part.span, "expected a name of the module after `!`"),
            };
            names += name;
            if path.is_empty() {
                if let Some(word) = word(name) {
                    let kind = TermKind::Word(word);
                    self.no_more(parts, at)?;
                    return self.fits(Term::new(kind, span), args);
                }
                if let Some(op) = ops::find(name).filter(|op| ops::of_language(op)) {
                    if parts.len() > 1 {
                        let message =
                            format!("`{}` belongs to TLA+ itself and has no parts", op.name);
                        return error(span, message);
                    }
                    return self.language(op, part, args, span);
                }
            }
            let meaning = match path.last() {
                None => self.lookup(name, part.span)?,
                Some((instance, _)) => self.exported(*instance, name, part.span)?,
            };
            let Meaning::Instance(through, id) = meaning else {
                break self.head(meaning, names, path, part.span)?;
            };
            self.copy(through.len(), span)?;
            path.extend(through.into_iter().map(|id| (id, Vec::new())));
            let params = self.takes(&self.out.instances[id.at()].params);
            let values = match whole && params.iter().all(|args| *args == 0) {
                true => params
                    .iter()
                    .map(|_| self.unnamed(span, &mut unnamed))
                    .collect(),
                false => self.arguments(part, &names, &params)?,
            };
            path.push((id, values));
            names += "!";
            at += 1;
            if at == parts.len() {
                let name = names.trim_end_matches('!');
                let message = format!(
                    "`{name}` is an instance of a module; a name of the module has to follow"
                );
                let help = format!("write `{name}!Name`");
                return Err(Diagnostic::error(span, message).with_help(help));
            }
        };
        let part = &parts[at];
        if let Some(first) = parts.get(at + 1) {
            head = self.part_of(head, &parts[at + 1..], first.span)?;
        }
        if args > 0 && part.args.is_empty() {
            // The operator itself, as an argument.
            head.params.extend(vec![0; unnamed.len()]);
            if head.params == vec![0; args] {
                let has_values = parts.iter().any(|part| !part.args.is_empty());
                if unnamed.is_empty() && !has_values {
                    let kind = head.with(Vec::new());
                    return Ok(Term::new(kind, span));
                }
                self.copy(args, span)?;
                let more = args - unnamed.len();
                let values = (0..more)
                    .map(|_| self.unnamed(span, &mut unnamed))
                    .collect();
                let kind = head.with(values);
                let body = Term::new(kind, span);
                let kind = TermKind::Lambda(unnamed, body);
                return Ok(Term::new(kind, span));
            }
            let message = format!(
                "an operator with {} has to stand here, but `{}` {}",
                arguments(args),
                head.name,
                takes(&head.params)
            );
            return error(span, message);
        }
        let values = self.arguments(part, &head.name, &head.params)?;
        let kind = head.with(values);
        self.fits(Term::new(kind, span), args)
    }

    /// A parameter that the text does not name, added to `params`.
    fn unnamed(&mut self, span: Span, params: &mut Vec<LocalId>) -> Term {
        let local = Local {
            name: "".into(),
            args: 0,
            place: self.place(span),
        };
        let local = add!(self.locals, LocalId, local);
        params.push(local);
        let kind = TermKind::Local(local, Vec::new());
        Term::new(kind, span)
    }

    /// Refuses a value where an operator has to stand.
    fn fits(&self, term: Term, args: usize) -> Result<Term> {
        if args == 0 {
            return Ok(term);
        }
        let message = format!(
            "an operator with {} has to stand here, not a value",
            arguments(args)
        );
        error(term.span, message)
    }

    fn no_more(&self, parts: &[Part], at: usize) -> Result<()> {
        if !parts[at].args.is_empty() || parts.len() > at + 1 {
            return error(parts[at].span, "this word has no arguments and no parts");
        }
        Ok(())
    }

    /// `\cup` or `SUBSET` as an argument, or in front of its operands: `\cup(a, b)`.
    fn language(
        &mut self,
        op: &'static ops::Op,
        part: &Part,
        args: usize,
        span: Span,
    ) -> Result<Term> {
        let takes = if op.fix == ops::Fix::Infix { 2 } else { 1 };
        if !part.args.is_empty() {
            let values = self.arguments(part, op.name, &vec![0; takes])?;
            let kind = match op.name {
                "\\X" => TermKind::Product(values),
                _ => TermKind::Op(op, values),
            };
            return self.fits(Term::new(kind, span), args);
        }
        if takes != args {
            let message = format!(
                "`{}` takes {}, and cannot stand here",
                op.name,
                arguments(takes)
            );
            return error(span, message);
        }
        let kind = TermKind::Op(op, Vec::new());
        Ok(Term::new(kind, span))
    }

    /// What the module of `instance` means by `name`, if others can see it.
    fn exported(&self, instance: InstanceId, name: &str, span: Span) -> Result<Meaning> {
        let module = self.out.instances[instance.at()].module;
        let module = &self.out.modules[module.at()];
        let entry = module.names.get(name).filter(|entry| !entry.local);
        match entry.map(|entry| &entry.meaning) {
            Some(meaning @ (Meaning::Def(..) | Meaning::Instance(..))) => Ok(meaning.clone()),
            Some(_) => {
                let message = format!("`{name}` is a constant or variable of `{}`", module.name);
                let help = "use what stands for it in this module";
                Err(Diagnostic::error(span, message).with_help(help))
            }
            None => error(
                span,
                format!("the module `{}` has no `{name}`", module.name),
            ),
        }
    }

    /// How many arguments each argument of `def` takes, or nothing for a theorem with `PROVE`.
    pub fn params(&self, def: DefId) -> Option<Vec<usize>> {
        match &self.out.defs[def.at()].body {
            Body::Term(params, _) => Some(self.takes(params)),
            Body::Standard(params) => Some(params.to_vec()),
            Body::Missing(params) => Some(params.clone()),
            Body::Proof => None,
        }
    }

    pub fn takes(&self, params: &[LocalId]) -> Vec<usize> {
        params
            .iter()
            .map(|id| self.out.locals[id.at()].args)
            .collect()
    }

    /// `span` is where the name stands.
    fn head(&mut self, meaning: Meaning, name: String, mut path: Path, span: Span) -> Result<Head> {
        let (params, target) = match meaning {
            Meaning::Symbol(id) => {
                let args = self.out.symbols[id.at()].args;
                (vec![0; args], Target::Symbol(id))
            }
            Meaning::Local(id) => {
                self.used.insert(id);
                let args = self.out.locals[id.at()].args;
                (vec![0; args], Target::Local(id))
            }
            Meaning::Def(through, def) => {
                self.copy(through.len(), span)?;
                path.extend(through.into_iter().map(|id| (id, Vec::new())));
                let Some(params) = self.params(def) else {
                    let message = format!("`{name}` is a theorem with `PROVE`, not a formula");
                    return error(span, message);
                };
                (params, Target::Def(path, def))
            }
            Meaning::Instance(..) => {
                return error(span, format!("`{name}` is an instance of a module"))
            }
        };
        Ok(Head {
            name,
            params,
            target,
        })
    }

    /// `Inv!2`, the second part of a definition, and `Inv!:`, all of it. It becomes a definition
    /// of its own, because a `.cfg` file that replaces `Inv` does not change its parts.
    fn part_of(&mut self, head: Head, parts: &[Part], span: Span) -> Result<Head> {
        let mut steps = Vec::new();
        let mut name = head.name;
        for part in parts {
            let step = match &part.kind {
                PartKind::Number(text) => text.parse().ok().filter(|step| *step > 0),
                PartKind::Body => Some(0),
                _ => None,
            };
            let Some(step) = step.filter(|_| part.args.is_empty()) else {
                let message = format!("Qedo cannot take this part of `{name}`");
                let help =
                    "only `!1`, `!2` and so on, and `!:` can follow the name of a definition";
                return Err(Diagnostic::error(part.span, message).with_help(help));
            };
            name += "!";
            match step {
                0 => name += ":",
                _ => name += &step.to_string(),
            }
            steps.push(step);
        }
        let Target::Def(path, whole) = head.target else {
            return error(
                span,
                format!("only a definition has parts, so there is no `{name}`"),
            );
        };
        let def = match self.parts.get(&(whole, steps.clone())) {
            Some(known) => *known,
            None => {
                let def = &self.out.defs[whole.at()];
                let Body::Term(params, term) = &def.body else {
                    return error(
                        span,
                        format!("this definition has no parts, so there is no `{name}`"),
                    );
                };
                let term = match self.part(term, &steps) {
                    Ok(term) => term,
                    Err(true) => return error(span, format!("there is no `{name}`")),
                    Err(false) => {
                        return error(span, format!("Qedo cannot take the part `{name}`"));
                    }
                };
                let count = params.len();
                let part = Def {
                    name: name.clone(),
                    body: Body::Term(params.clone(), term),
                    module: def.module,
                    recursive: false,
                    fact: false,
                    place: def.place,
                };
                self.copy(count, span)?;
                let part = add!(self.defs, DefId, part);
                self.parts.insert((whole, steps), part);
                part
            }
        };
        Ok(Head {
            name,
            params: head.params,
            target: Target::Def(path, def),
        })
    }

    /// What `!2!1` takes from `term`, numbered as in SANY. Otherwise, whether there is no such part.
    fn part(&self, term: &Term, steps: &[u32]) -> std::result::Result<Term, bool> {
        let mut term = term;
        // The definitions around the part, which it can use.
        let mut around = Vec::new();
        let mut steps = steps.iter();
        while let Some(step) = steps.next() {
            let Some(at) = step.checked_sub(1) else {
                // `!:`
                continue;
            };
            let at = at as usize;
            let next = match &*term.kind {
                TermKind::Let {
                    defs,
                    instances,
                    body,
                } => {
                    around.push((defs, instances));
                    [body].get(at).copied()
                }
                TermKind::Case { arms, other } => {
                    let arm = match (arms.get(at), other) {
                        (Some((test, value)), _) => [Some(test), Some(value)],
                        (None, Some(other)) if at == arms.len() => [None, Some(other)],
                        _ => return Err(true),
                    };
                    match steps.next() {
                        Some(1) => arm[0],
                        Some(2) => arm[1],
                        Some(0) | None => return Err(false),
                        _ => None,
                    }
                }
                TermKind::Use { path, def, args } => {
                    let mut operands = Vec::new();
                    for (instance, args) in path {
                        let params = &self.out.instances[instance.at()].params;
                        operands.extend(args.iter().zip(self.takes(params)));
                    }
                    operands.extend(args.iter().zip(self.params(*def).unwrap_or_default()));
                    match operands.get(at) {
                        // An operator is no part.
                        Some((_, 1..)) => return Err(false),
                        operand => operand.map(|(term, _)| *term),
                    }
                }
                TermKind::List { items: args, .. }
                | TermKind::Tuple(args)
                | TermKind::Set(args)
                | TermKind::Product(args)
                | TermKind::Op(_, args)
                | TermKind::Symbol(_, args)
                | TermKind::Local(_, args) => args.get(at),
                TermKind::If(parts) => parts.get(at),
                TermKind::Quantified { bounds, .. }
                | TermKind::Each { bounds, .. }
                | TermKind::Function { bounds, .. } => bounds.get(at).map(|bound| &bound.set),
                TermKind::Choose { set, .. } => set.as_ref().filter(|_| at == 0),
                TermKind::Filter { set, .. } => (at == 0).then_some(set),
                TermKind::Functions(a, b)
                | TermKind::Action {
                    action: a, sub: b, ..
                }
                | TermKind::Fair {
                    sub: a, action: b, ..
                } => [a, b].get(at).copied(),
                TermKind::Record(fields) | TermKind::Records(fields) => {
                    fields.get(at).map(|(_, value)| value)
                }
                TermKind::Except { base, .. } => match at {
                    0 => Some(base),
                    _ => return Err(false),
                },
                TermKind::Index(base, args) => match at {
                    0 => Some(base),
                    _ if args.len() > 1 => return Err(false),
                    _ => args.get(at - 1),
                },
                TermKind::Field(base, _) => match at {
                    0 => Some(base),
                    _ => return Err(false),
                },
                TermKind::Number(_)
                | TermKind::String(_)
                | TermKind::Word(_)
                | TermKind::Lambda(..)
                | TermKind::Unbounded { .. }
                | TermKind::Free { .. } => None,
            };
            term = next.ok_or(true)?;
        }
        let mut term = term.clone();
        for (defs, instances) in around.into_iter().rev() {
            let span = term.span;
            let kind = TermKind::Let {
                defs: defs.clone(),
                instances: instances.clone(),
                body: term,
            };
            term = Term::new(kind, span);
        }
        Ok(term)
    }

    /// The arguments after a name, one for each of `params`.
    fn arguments(&mut self, part: &Part, name: &str, params: &[usize]) -> Result<Vec<Term>> {
        if part.args.len() != params.len() {
            let message = format!(
                "`{name}` {}, but gets {}",
                takes(params),
                arguments(part.args.len())
            );
            return error(part.span, message);
        }
        let pairs = part.args.iter().zip(params);
        pairs.map(|(arg, args)| self.argument(arg, *args)).collect()
    }
}

/// `takes 2 arguments`
fn takes(params: &[usize]) -> String {
    let operators = params.iter().filter(|args| **args > 0).count();
    match (operators, params.len()) {
        (0, count) => format!("takes {}", arguments(count)),
        (1, 1) => "takes an operator".to_string(),
        (_, count) => format!("takes {}, also operators", arguments(count)),
    }
}
