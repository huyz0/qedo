//! Reads expressions.

use crate::ast::*;
use crate::lexer::Tok;
use crate::ops::{self, Fix, Op};
use crate::parser::{Parser, Result, NESTING};
use qedo_core::diagnostic::Diagnostic;
use qedo_core::span::Span;

/// What a quantifier or `PICK` binds.
pub(crate) enum Variables {
    Bounds(Vec<Bound>),
    Names(Vec<Name>),
}

/// A row of operators and operands, before it is known which operator goes first.
enum Item {
    Operand(Expr),
    Prefix(Symbol),
    Infix(Symbol),
}

impl Item {
    fn symbol(&self) -> Option<Symbol> {
        match self {
            Item::Operand(_) => None,
            Item::Prefix(symbol) | Item::Infix(symbol) => Some(*symbol),
        }
    }
}

/// Two operators that need brackets to show which goes first.
struct Conflict(Symbol, Symbol);

fn expr(kind: ExprKind, span: Span) -> Expr {
    Expr { kind, span }
}

fn boxed(expr: Expr) -> Box<Expr> {
    Box::new(expr)
}

impl Parser<'_> {
    pub fn expr(&mut self) -> Result<Expr> {
        self.deeper(NESTING, |p| {
            let items = p.items()?;
            p.group(items)
        })
    }

    fn items(&mut self) -> Result<Vec<Item>> {
        let mut items = Vec::new();
        loop {
            while let Some(op) = self.prefix() {
                self.deepen(1)?;
                items.push(Item::Prefix(self.symbol(op)));
            }
            if let Some(open) = self.open()? {
                items.push(Item::Operand(open));
                return Ok(items);
            }
            let left = items.last().and_then(Item::symbol);
            let operand = self.operand()?;
            let operand = self.suffixes(left, operand)?;
            if *self.peek_expr() == Tok::Word("::") {
                let label = self.label(left, operand)?;
                items.push(Item::Operand(label));
                return Ok(items);
            }
            items.push(Item::Operand(operand));
            let Some(op) = self.operator(Fix::Infix) else {
                return Ok(items);
            };
            self.deepen(1)?;
            items.push(Item::Infix(self.symbol(op)));
        }
    }

    fn symbol(&mut self, op: &'static Op) -> Symbol {
        let span = self.next();
        Symbol { op, span }
    }

    fn operator(&self, fix: Fix) -> Option<&'static Op> {
        match self.peek_expr() {
            Tok::Op(op) if op.fix == fix => Some(op),
            _ => None,
        }
    }

    /// The operator in front of an operand. `-.` is only the name of one.
    fn prefix(&self) -> Option<&'static Op> {
        match self.peek_expr() {
            Tok::Op(op) if op.name == "-" => Some(&ops::MINUS),
            Tok::Op(op) if op.fix == Fix::Prefix && op.name != "-." => Some(op),
            _ => None,
        }
    }

    pub fn is_in(&self) -> bool {
        matches!(self.peek(), Tok::Op(op) if op.name == "\\in")
    }

    pub fn eat_in(&mut self) -> bool {
        let found = self.is_in();
        if found {
            self.next();
        }
        found
    }

    fn expect_in(&mut self) -> Result<()> {
        if self.eat_in() {
            Ok(())
        } else {
            Err(self.expected("`\\in`"))
        }
    }

    // --- operators ---

    fn group(&self, items: Vec<Item>) -> Result<Expr> {
        let mut symbols = items.iter().filter_map(Item::symbol);
        let differs = symbols.find(|symbol| ops::before_2024(symbol.op).is_some());
        let now = order(&items, |op| *op);
        let order = match differs {
            None => now,
            // Take what either version of TLC accepts, unless they mean different things.
            Some(symbol) => match (now, order(&items, |op| ops::before_2024(op).unwrap_or(*op))) {
                (Ok(now), Ok(before)) if now != before => {
                    let message = format!(
                        "versions of TLC disagree how `{}` binds here",
                        symbol.op.name
                    );
                    return Err(Diagnostic::error(symbol.span, message)
                        .with_help("put brackets around it and its operand"));
                }
                (Err(_), Ok(before)) => Ok(before),
                (now, _) => now,
            },
        };
        let order = order.map_err(|conflict| self.conflict(&conflict))?;
        Ok(build(items, &order))
    }

    fn conflict(&self, Conflict(left, right): &Conflict) -> Diagnostic {
        let text = |symbol: &Symbol| &self.src[symbol.span.range()];
        let (left, first) = (text(left), text(right));
        let message = if left == first {
            format!("TLA+ does not say which `{first}` goes first here")
        } else {
            format!("TLA+ does not say whether `{left}` or `{first}` goes first here")
        };
        Diagnostic::error(right.span, message).with_help("put brackets around one of them")
    }

    /// `'`, `^+`, `[…]` and `.name` after an operand.
    fn suffixes(&mut self, left: Option<Symbol>, mut operand: Expr) -> Result<Expr> {
        loop {
            let start = operand.span;
            let kind = if let Some(op) = self.operator(Fix::Postfix) {
                let symbol = self.symbol(op);
                if let Some(left) = left.filter(|left| left.op.high >= op.low) {
                    return Err(self.conflict(&Conflict(left, symbol)));
                }
                ExprKind::Postfix(symbol, boxed(operand))
            } else if *self.peek_expr() == Tok::Word("[") {
                self.next();
                if self.is_bound() {
                    let message = "`\\in` in an argument needs brackets around it";
                    return Err(
                        Diagnostic::error(self.span(), message).with_help("write `f[(x \\in S)]`")
                    );
                }
                let args = self.comma_list(Self::expr)?;
                self.expect("]")?;
                ExprKind::Index(boxed(operand), args)
            } else if *self.peek_expr() == Tok::Word(".") {
                self.next();
                ExprKind::Field(boxed(operand), self.free_name()?)
            } else {
                return Ok(operand);
            };
            self.deepen(1)?;
            operand = expr(kind, self.since(start));
        }
    }

    /// `name(x) :: body`, after its name was read as an operand.
    fn label(&mut self, left: Option<Symbol>, operand: Expr) -> Result<Expr> {
        let sign = self.next();
        let start = operand.span;
        let Some((name, params)) = label_name(operand) else {
            return Err(Diagnostic::error(
                sign,
                "`::` has to follow a label, such as `name` or `name(x)`",
            ));
        };
        let body = self.expr()?;
        if let (Some(left), ExprKind::Infix(symbol, ..)) = (left, &body.kind) {
            // Without the label, `left` would take only the first part of the body.
            if left.op.high >= symbol.op.low {
                let message = "without this label, the text after it would mean something else";
                return Err(Diagnostic::error(sign, message)
                    .with_help("put brackets around the label and its expression"));
            }
        }
        let kind = ExprKind::Label {
            name,
            params,
            body: boxed(body),
        };
        Ok(expr(kind, self.since(start)))
    }

    // --- operands ---

    /// An expression that goes on as far as possible, such as `IF`.
    fn open(&mut self) -> Result<Option<Expr>> {
        let Tok::Word(word) = *self.peek_expr() else {
            return Ok(None);
        };
        let start = self.span();
        let kind = match word {
            "IF" => {
                self.next();
                let test = boxed(self.expr()?);
                self.expect("THEN")?;
                let then = boxed(self.expr()?);
                self.expect("ELSE")?;
                let other = boxed(self.expr()?);
                ExprKind::If { test, then, other }
            }
            "CASE" => self.case()?,
            "LET" => {
                self.next();
                let units = self.local_units()?;
                self.expect("IN")?;
                let body = boxed(self.expr()?);
                ExprKind::Let { units, body }
            }
            "CHOOSE" => {
                self.next();
                let names = if self.is("<<") {
                    Names::Tuple(self.name_tuple()?)
                } else {
                    Names::Each(vec![self.name()?])
                };
                let set = if self.eat_in() {
                    Some(boxed(self.expr()?))
                } else {
                    None
                };
                self.expect(":")?;
                let body = boxed(self.expr()?);
                ExprKind::Choose { names, set, body }
            }
            "\\A" | "\\E" => {
                self.next();
                let variables = self.variables()?;
                self.expect(":")?;
                let body = boxed(self.expr()?);
                let all = word == "\\A";
                match variables {
                    Variables::Bounds(bounds) => ExprKind::Quantified { all, bounds, body },
                    Variables::Names(names) => ExprKind::Unbounded {
                        all,
                        temporal: false,
                        names,
                        body,
                    },
                }
            }
            "\\AA" | "\\EE" => {
                self.next();
                let names = self.names()?;
                self.expect(":")?;
                ExprKind::Unbounded {
                    all: word == "\\AA",
                    temporal: true,
                    names,
                    body: boxed(self.expr()?),
                }
            }
            _ => return Ok(None),
        };
        Ok(Some(expr(kind, self.since(start))))
    }

    fn case(&mut self) -> Result<ExprKind> {
        self.next();
        let mut arms = vec![self.arm()?];
        let mut other = None;
        while other.is_none() && self.is_box() {
            self.next();
            if self.eat("OTHER") {
                self.expect("->")?;
                other = Some(boxed(self.expr()?));
            } else {
                arms.push(self.arm()?);
            }
        }
        Ok(ExprKind::Case { arms, other })
    }

    fn is_box(&self) -> bool {
        matches!(self.peek_expr(), Tok::Op(op) if op.name == "[]")
    }

    fn arm(&mut self) -> Result<(Expr, Expr)> {
        let test = self.expr()?;
        self.expect("->")?;
        Ok((test, self.expr()?))
    }

    /// Whether the next token can start an operand.
    pub fn starts_operand(&self) -> bool {
        match self.peek_expr() {
            Tok::Name | Tok::Number | Tok::Text(_) | Tok::Op(_) => true,
            Tok::Step(step) => step.named,
            Tok::Word(word) => matches!(
                *word,
                "(" | "["
                    | "{"
                    | "<<"
                    | "WF_"
                    | "SF_"
                    | "IF"
                    | "CASE"
                    | "LET"
                    | "CHOOSE"
                    | "\\A"
                    | "\\E"
                    | "\\AA"
                    | "\\EE"
            ),
            _ => false,
        }
    }

    fn operand(&mut self) -> Result<Expr> {
        let start = self.span();
        let kind = match self.peek_expr().clone() {
            Tok::Op(_) if self.is_bullet() => self.list()?,
            Tok::Op(_) | Tok::Name => return self.reference(),
            Tok::Step(step) if step.named => {
                if self.levels.last().is_none_or(Option::is_none) && self.levels.len() < 2 {
                    return Err(Diagnostic::error(
                        start,
                        "the name of a step has a meaning only inside its proof",
                    ));
                }
                return self.reference();
            }
            Tok::Number => {
                let mut text = self.text().to_string();
                self.next();
                if self.is(".") && *self.ahead(1) == Tok::Number {
                    self.next();
                    if *self.peek() != Tok::Number {
                        return Err(self.expected("the digits after `.`"));
                    }
                    text = format!("{text}.{}", self.text());
                    self.next();
                }
                ExprKind::Number(text)
            }
            Tok::Text(text) => {
                self.next();
                ExprKind::String(text)
            }
            Tok::Word("(") => {
                self.next();
                let inner = self.expr()?;
                self.expect(")")?;
                ExprKind::Paren(boxed(inner))
            }
            Tok::Word("{") => self.set()?,
            Tok::Word("[") => self.square()?,
            Tok::Word("<<") => self.angle()?,
            Tok::Word(word @ ("WF_" | "SF_")) => self.fairness(word == "SF_")?,
            Tok::Word("LAMBDA") => {
                return Err(Diagnostic::error(
                    start,
                    "`LAMBDA` can only be an argument, or follow `<-`",
                ))
            }
            _ => return Err(self.expected("an expression")),
        };
        Ok(expr(kind, self.since(start)))
    }

    /// Whether `/\` or `\/` stands here. `\land` and `\lor` do not start lists.
    fn is_bullet(&self) -> bool {
        matches!(self.text(), "/\\" | "\\/" | "∧" | "∨")
    }

    fn list(&mut self) -> Result<ExprKind> {
        let sign = self.ahead(0).clone();
        let column = self.column();
        self.lists.push(column);
        let mut items = Vec::new();
        while self.is_bullet() && *self.ahead(0) == sign && self.column() == column {
            self.next();
            items.push(self.expr()?);
        }
        self.lists.pop();
        Ok(ExprKind::List {
            and: matches!(sign, Tok::Op(op) if op.name == "/\\"),
            items,
        })
    }

    // --- names and arguments ---

    fn reference(&mut self) -> Result<Expr> {
        let start = self.span();
        let mut parts = vec![self.named_part()?];
        while *self.peek_expr() == Tok::Word("!") {
            let sign = self.next();
            let part = match self.peek() {
                Tok::Name if self.text() == "@" => self.mark(PartKind::At),
                Tok::Word("<<") => self.mark(PartKind::First),
                Tok::Word(">>") => self.mark(PartKind::Last),
                Tok::Word(":") => self.mark(PartKind::Body),
                Tok::Number => {
                    let number = PartKind::Number(self.text().to_string());
                    self.mark(number)
                }
                Tok::Word("(") => {
                    let start = self.span();
                    Part {
                        kind: PartKind::Args,
                        args: self.args()?,
                        span: self.since(start),
                    }
                }
                Tok::Name | Tok::Op(_) => self.named_part()?,
                _ => return Err(self.expected("a name after `!`")),
            };
            let unequal = sign.to(part.span);
            if &self.src[unequal.range()] == "!=" && self.starts_plain_operand() {
                return Err(Diagnostic::error(unequal, "TLA+ has no operator `!=`")
                    .with_help("write `#` or `/=`"));
            }
            self.deepen(1)?;
            parts.push(part);
        }
        Ok(expr(ExprKind::Ref(parts), self.since(start)))
    }

    /// Whether the next token can only start an operand, not go on with a name.
    fn starts_plain_operand(&self) -> bool {
        matches!(
            self.peek_expr(),
            Tok::Name | Tok::Number | Tok::Text(_) | Tok::Word("{" | "<<")
        )
    }

    fn mark(&mut self, kind: PartKind) -> Part {
        Part {
            kind,
            args: Vec::new(),
            span: self.next(),
        }
    }

    /// A name or an operator symbol, maybe with arguments.
    fn named_part(&mut self) -> Result<Part> {
        let kind = match self.op() {
            Some(op) => PartKind::Name(op.name.to_string()),
            None if self.text() == "@" => PartKind::OldValue,
            None => PartKind::Name(self.text().to_string()),
        };
        let span = self.next();
        let args = if *self.peek_expr() == Tok::Word("(") {
            self.args()?
        } else {
            Vec::new()
        };
        Ok(Part { kind, args, span })
    }

    fn args(&mut self) -> Result<Vec<Expr>> {
        self.expect("(")?;
        let args = self.comma_list(Self::argument)?;
        self.expect(")")?;
        Ok(args)
    }

    /// An argument: an expression, an operator such as `+`, or `LAMBDA`.
    pub fn argument(&mut self) -> Result<Expr> {
        let start = self.span();
        if let Tok::Op(op) = *self.peek_expr() {
            if self.ends_argument() {
                if op.name == "\\X" {
                    return Err(Diagnostic::error(start, "`\\X` cannot be an argument"));
                }
                self.next();
                let part = Part {
                    kind: PartKind::Name(op.name.to_string()),
                    args: Vec::new(),
                    span: start,
                };
                return Ok(expr(ExprKind::Ref(vec![part]), start));
            }
        }
        if *self.peek_expr() != Tok::Word("LAMBDA") {
            return self.expr();
        }
        self.next();
        let params = self.names()?;
        self.expect(":")?;
        let body = boxed(self.expr()?);
        Ok(expr(ExprKind::Lambda { params, body }, self.since(start)))
    }

    /// Whether the token after the next one ends an argument or a substitution.
    fn ends_argument(&self) -> bool {
        match self.ahead(1) {
            Tok::Begin => true,
            Tok::Word(word) => matches!(
                *word,
                "," | ")"
                    | "LOCAL"
                    | "INSTANCE"
                    | "THEOREM"
                    | "ASSUME"
                    | "AXIOM"
                    | "CONSTANT"
                    | "VARIABLE"
                    | "RECURSIVE"
                    | "----"
                    | "===="
            ),
            _ => self.defines_ahead(1),
        }
    }

    // --- names that are bound ---

    pub fn bounds(&mut self) -> Result<Vec<Bound>> {
        self.comma_list(|p| {
            let names = if p.is("<<") {
                Names::Tuple(p.name_tuple()?)
            } else {
                Names::Each(p.names()?)
            };
            p.expect_in()?;
            let set = p.expr()?;
            Ok(Bound { names, set })
        })
    }

    /// `x \in S, y \in T` or `x, y`.
    pub fn variables(&mut self) -> Result<Variables> {
        let mut at = 1;
        while self.is_ahead(at, ",") {
            at += 2;
        }
        if self.is("<<") || !self.is_ahead(at, ":") {
            self.bounds().map(Variables::Bounds)
        } else {
            self.names().map(Variables::Names)
        }
    }

    /// Whether `x \in`, `x, y \in` or `<<…>> \in` stands here, which binds names in a set, a
    /// function or `TAKE`.
    pub fn is_bound(&self) -> bool {
        let is_name = |at| *self.ahead(at) == Tok::Name && !self.is_old_value(at);
        let mut at = 1;
        if self.is("<<") {
            let mut depth = 1;
            while depth > 0 {
                match self.ahead(at) {
                    Tok::Word("<<") => depth += 1,
                    Tok::Word(">>" | ">>_") => depth -= 1,
                    Tok::Name if self.is_old_value(at) => return false,
                    Tok::End | Tok::Bad(_) => return false,
                    _ => {}
                }
                at += 1;
            }
        } else {
            if !is_name(0) {
                return false;
            }
            while self.is_ahead(at, ",") {
                if !is_name(at + 1) {
                    return false;
                }
                at += 2;
            }
        }
        matches!(self.ahead(at), Tok::Op(op) if op.name == "\\in")
    }

    // --- brackets ---

    fn set(&mut self) -> Result<ExprKind> {
        self.next();
        if self.eat("}") {
            return Ok(ExprKind::Set(Vec::new()));
        }
        let start = self.span();
        let first = if self.is_bound() {
            let names = if self.is("<<") {
                Names::Tuple(self.name_tuple()?)
            } else {
                Names::Each(vec![self.name()?])
            };
            let left = self.since(start);
            let Some(op) = self.operator(Fix::Infix).filter(|_| self.is_in()) else {
                return Err(self.expected("`\\in`").with_help(
                    "`{x \\in S : …}` binds one name; for more, use a tuple `<<x, y>> \\in S \\X T`",
                ));
            };
            let symbol = self.symbol(op);
            let set = self.expr()?;
            if self.eat(":") {
                let test = boxed(self.expr()?);
                self.expect("}")?;
                return Ok(ExprKind::Filter {
                    names,
                    set: boxed(set),
                    test,
                });
            }
            membership(names, left, symbol, set)?
        } else {
            self.expr()?
        };
        if self.is(":") {
            if matches!(&first.kind, ExprKind::Infix(symbol, ..) if symbol.op.name == "\\in") {
                return Err(self
                    .expected("`}`")
                    .with_help("put brackets around the part before `:`"));
            }
            self.next();
            let bounds = self.bounds()?;
            self.expect("}")?;
            return Ok(ExprKind::Each {
                value: boxed(first),
                bounds,
            });
        }
        let mut items = vec![first];
        while self.eat(",") {
            items.push(self.expr()?);
        }
        self.expect("}")?;
        Ok(ExprKind::Set(items))
    }

    fn square(&mut self) -> Result<ExprKind> {
        self.next();
        if self.is_bound() {
            let bounds = self.bounds()?;
            self.expect("|->")?;
            let value = boxed(self.expr()?);
            self.expect("]")?;
            return Ok(ExprKind::Function { bounds, value });
        }
        let named = *self.peek() == Tok::Name;
        if self.is_ahead(1, "|->") && (named || self.is_free_name()) {
            let fields = self.fields("|->")?;
            return Ok(ExprKind::Record(fields));
        }
        if self.is_ahead(1, ":") && named {
            let fields = self.fields(":")?;
            return Ok(ExprKind::Records(fields));
        }
        let first = boxed(self.expr()?);
        if self.eat("->") {
            let to = boxed(self.expr()?);
            self.expect("]")?;
            return Ok(ExprKind::Functions(first, to));
        }
        if self.eat("EXCEPT") {
            let changes = self.comma_list(Self::change)?;
            self.expect("]")?;
            return Ok(ExprKind::Except {
                base: first,
                changes,
            });
        }
        if self.eat("]_") {
            let sub = boxed(self.subscript()?);
            return Ok(ExprKind::Action {
                changes: false,
                action: first,
                sub,
            });
        }
        Err(self.expected("`->`, `EXCEPT` or `]_`"))
    }

    fn fields(&mut self, sign: &str) -> Result<Vec<(Name, Expr)>> {
        // TLC allows a reserved word only as the first name.
        let name = self.free_name()?;
        self.expect(sign)?;
        let mut fields = vec![(name, self.expr()?)];
        while self.eat(",") {
            let name = self.name()?;
            self.expect(sign)?;
            fields.push((name, self.expr()?));
        }
        self.expect("]")?;
        Ok(fields)
    }

    /// `![1].a = value`
    fn change(&mut self) -> Result<Change> {
        self.expect("!")?;
        let mut path = Vec::new();
        loop {
            if self.eat(".") {
                path.push(Step::Field(self.free_name()?));
            } else if self.eat("[") {
                path.push(Step::Index(self.comma_list(Self::expr)?));
                self.expect("]")?;
            } else {
                break;
            }
        }
        if path.is_empty() {
            return Err(self.expected("`[` or `.`"));
        }
        if !matches!(self.peek(), Tok::Op(op) if op.name == "=") {
            return Err(self.expected("`=`"));
        }
        self.next();
        let value = self.expr()?;
        Ok(Change { path, value })
    }

    fn angle(&mut self) -> Result<ExprKind> {
        self.next();
        if self.eat(">>") {
            return Ok(ExprKind::Tuple(Vec::new()));
        }
        let mut items = self.comma_list(Self::expr)?;
        if self.is(">>_") && items.len() == 1 {
            self.next();
            return Ok(ExprKind::Action {
                changes: true,
                action: boxed(items.remove(0)),
                sub: boxed(self.subscript()?),
            });
        }
        self.expect(">>")?;
        Ok(ExprKind::Tuple(items))
    }

    /// The `v` of `[A]_v`.
    fn subscript(&mut self) -> Result<Expr> {
        let mut sub = self.deeper(NESTING, Self::small)?;
        if let Some(args) = last_args(&mut sub).filter(|args| !args.is_empty()) {
            return Err(Diagnostic::error(
                args[0].span,
                "TLC ignores the arguments of a name after `]_` or `>>_`",
            )
            .with_help("put brackets around the whole expression after `_`"));
        }
        Ok(sub)
    }

    /// What may stand after `_` without brackets: a name, or something that has its own.
    fn small(&mut self) -> Result<Expr> {
        let start = self.span();
        let kind = match self.peek() {
            Tok::Word("(" | "{" | "[" | "<<") => return self.operand(),
            Tok::Name => {
                let mut parts = vec![self.named_part()?];
                while self.is("!") {
                    self.next();
                    if *self.peek() != Tok::Name {
                        return Err(self.expected("a name after `!`"));
                    }
                    self.deepen(1)?;
                    parts.push(self.named_part()?);
                }
                ExprKind::Ref(parts)
            }
            _ => {
                return Err(self
                    .expected("the variables after `_`")
                    .with_help("write a name, or put brackets around the expression"))
            }
        };
        Ok(expr(kind, self.since(start)))
    }

    /// `WF_v(A)`
    fn fairness(&mut self, strong: bool) -> Result<ExprKind> {
        self.next();
        let mut sub = self.deeper(NESTING, Self::small)?;
        let action = if *self.peek_expr() == Tok::Word("(") {
            self.next();
            let action = self.expr()?;
            self.expect(")")?;
            action
        } else {
            // The brackets after the name hold the action: `WF_v(A)`, not `v(A)`.
            let args = last_args(&mut sub).filter(|args| args.len() == 1);
            match args.and_then(Vec::pop) {
                Some(action) => action,
                None => return Err(self.expected("one action in `(` … `)`")),
            }
        };
        Ok(ExprKind::Fair {
            strong,
            sub: boxed(sub),
            action: boxed(action),
        })
    }
}

/// The `x \in S` of `{x \in S, …}`, which turned out to be an ordinary item. `left` is the place
/// of the names.
fn membership(names: Names, left: Span, symbol: Symbol, set: Expr) -> Result<Expr> {
    // TLC reads `{x \in S /\ y}` as `x \in (S /\ y)`, which nobody means.
    if let ExprKind::Infix(right, ..) = &set.kind {
        if right.op.low <= symbol.op.high {
            let message = format!(
                "inside `{{`, TLC reads this `{}` as a part of the set after `\\in`",
                right.op.name
            );
            return Err(Diagnostic::error(right.span, message)
                .with_help("put brackets around the part with `\\in`"));
        }
    }
    let reference = |name: Name| {
        let part = Part {
            kind: PartKind::Name(name.text),
            args: Vec::new(),
            span: name.span,
        };
        expr(ExprKind::Ref(vec![part]), name.span)
    };
    let (tuple, names) = match names {
        Names::Each(names) => (false, names),
        Names::Tuple(names) => (true, names),
    };
    let mut items = names.into_iter().map(reference);
    let left = match items.next() {
        Some(only) if !tuple => only,
        first => expr(
            ExprKind::Tuple(first.into_iter().chain(items).collect()),
            left,
        ),
    };
    let span = left.span.to(set.span);
    let kind = ExprKind::Infix(symbol, boxed(left), boxed(set));
    Ok(expr(kind, span))
}

/// The arguments of the last part of a name.
fn last_args(expr: &mut Expr) -> Option<&mut Vec<Expr>> {
    match &mut expr.kind {
        ExprKind::Ref(parts) => parts.last_mut().map(|part| &mut part.args),
        _ => None,
    }
}

/// The name and the parameters of a label, if `operand` can be one.
fn label_name(operand: Expr) -> Option<(Name, Vec<Name>)> {
    let ExprKind::Ref(mut parts) = operand.kind else {
        return None;
    };
    if parts.len() != 1 {
        return None;
    }
    let part = parts.pop()?;
    let params = part.args.into_iter().map(|arg| match label_name(arg)? {
        (name, params) if params.is_empty() => Some(name),
        _ => None,
    });
    let params = params.collect::<Option<Vec<Name>>>()?;
    let PartKind::Name(text) = part.kind else {
        return None;
    };
    let plain = text.starts_with(|c: char| c.is_alphanumeric() || c == '_');
    let name = Name {
        text,
        span: part.span,
    };
    plain.then_some((name, params))
}

/// The order in which the operators of a row take their operands: the places of all items, each
/// operator after its operands. `tight` says how an operator binds.
fn order(
    items: &[Item],
    tight: impl Fn(&'static Op) -> Op,
) -> std::result::Result<Vec<usize>, Conflict> {
    let mut order = Vec::with_capacity(items.len());
    let mut waiting: Vec<(usize, Symbol)> = Vec::new();
    for (at, item) in items.iter().enumerate() {
        match item {
            Item::Operand(_) => order.push(at),
            Item::Prefix(symbol) => {
                // `a * -b` needs brackets, because `*` binds tighter than this `-`.
                if let Some(&(_, left)) = waiting.last().filter(|(before, _)| before + 1 == at) {
                    let fits = tight(left.op).low <= symbol.op.high;
                    if symbol.op.name == "-." && !fits {
                        return Err(Conflict(left, *symbol));
                    }
                }
                waiting.push((at, *symbol));
            }
            Item::Infix(symbol) => {
                let right = tight(symbol.op);
                while let Some(&(place, before)) = waiting.last() {
                    let left = tight(before.op);
                    if left.low > right.high || left == right && left.groups_left {
                        order.push(place);
                        waiting.pop();
                    } else if left.high < right.low {
                        break;
                    } else {
                        return Err(Conflict(before, *symbol));
                    }
                }
                waiting.push((at, *symbol));
            }
        }
    }
    order.extend(waiting.iter().rev().map(|(place, _)| place));
    Ok(order)
}

/// Builds the tree of a row of operators, whose `order` puts operators after their operands.
fn build(items: Vec<Item>, order: &[usize]) -> Expr {
    let mut items: Vec<Option<Item>> = items.into_iter().map(Some).collect();
    let mut done: Vec<Expr> = Vec::new();
    for &at in order {
        let built = match (items[at].take(), done.pop()) {
            (Some(Item::Operand(operand)), before) => {
                done.extend(before);
                operand
            }
            (Some(Item::Prefix(symbol)), Some(operand)) => {
                let span = symbol.span.to(operand.span);
                expr(ExprKind::Prefix(symbol, boxed(operand)), span)
            }
            (Some(Item::Infix(symbol)), Some(right)) => {
                let left = done.pop().expect("an infix operator follows an operand");
                infix(symbol, left, right)
            }
            _ => unreachable!("each operator is used once, after its operands"),
        };
        done.push(built);
    }
    done.pop().expect("a row has an operand")
}

fn infix(symbol: Symbol, left: Expr, right: Expr) -> Expr {
    let span = left.span.to(right.span);
    let kind = match (symbol.op.name, left.kind) {
        // `A \X B \X C` is one product of three sets.
        ("\\X", ExprKind::Product(mut sets)) => {
            sets.push(right);
            ExprKind::Product(sets)
        }
        ("\\X", kind) => ExprKind::Product(vec![expr(kind, left.span), right]),
        (_, kind) => ExprKind::Infix(symbol, boxed(expr(kind, left.span)), boxed(right)),
    };
    expr(kind, span)
}
