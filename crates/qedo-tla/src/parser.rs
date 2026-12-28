//! Reads modules and the units inside them.

use crate::ast::*;
use crate::lexer::{lex, Tok, Token};
use crate::ops::{Fix, Op};
use qedo_core::diagnostic::Diagnostic;
use qedo_core::span::Span;
use std::mem;

pub(crate) type Result<T> = std::result::Result<T, Diagnostic>;

/// Limits how deep the tree gets, so that nothing that walks it runs out of stack: one level
/// of nesting counts as [`NESTING`], one operator in a row of operators as 1.
const MAX_DEPTH: u32 = 1000;
pub(crate) const NESTING: u32 = 16;

const COMPARE: &str = "`==` defines a name; to compare two values, write `=`";

/// Reads the first module in `src`. As in TLC, text around it is ignored.
pub fn parse(src: &str) -> Result<Module> {
    let Some(tokens) = lex(src) else {
        return Err(
            Diagnostic::error(Span::at(0), "this file has no TLA+ module")
                .with_help("a module starts with `---- MODULE Name ----` and ends with `====`"),
        );
    };
    let mut parser = Parser {
        src,
        tokens,
        at: 0,
        lists: Vec::new(),
        depth: 0,
        uses: Vec::new(),
        levels: Vec::new(),
    };
    parser.module()
}

pub(crate) struct Parser<'a> {
    pub src: &'a str,
    tokens: Vec<Token>,
    at: usize,
    /// The columns of the `/\` and `\/` lists that are open here.
    pub lists: Vec<u32>,
    depth: u32,
    /// The modules that `INSTANCE` names in this unit so far.
    pub uses: Vec<Name>,
    /// The levels of the proofs that are open here, `None` before the first step of one.
    pub levels: Vec<Option<u32>>,
}

impl Parser<'_> {
    // --- tokens ---

    fn token(&self, ahead: usize) -> &Token {
        let last = self.tokens.len() - 1;
        &self.tokens[(self.at + ahead).min(last)]
    }

    /// Whether the next token stands at or left of the sign of the innermost list, which ends
    /// the list, also inside brackets.
    fn left_of_list(&self) -> bool {
        let column = self.token(0).column;
        self.lists.last().is_some_and(|&list| column <= list)
    }

    /// The next token, [`Tok::End`] where the innermost list ends.
    pub fn peek(&self) -> &Tok {
        if self.left_of_list() {
            &Tok::End
        } else {
            &self.token(0).tok
        }
    }

    /// The next token of an expression, which also ends where a definition starts.
    pub fn peek_expr(&self) -> &Tok {
        if self.defines_ahead(0) {
            &Tok::End
        } else {
            self.peek()
        }
    }

    /// A token further on, wherever it stands.
    pub fn ahead(&self, ahead: usize) -> &Tok {
        &self.token(ahead).tok
    }

    pub fn is_ahead(&self, ahead: usize, word: &str) -> bool {
        matches!(self.ahead(ahead), Tok::Word(w) if *w == word)
    }

    pub fn defines_ahead(&self, ahead: usize) -> bool {
        self.token(ahead).defines
    }

    /// How many tokens the `<<…>>` that starts here has, `None` if it cannot bind names.
    pub fn tuple_length(&self) -> Option<usize> {
        self.token(0).closed.map(|end| end + 1 - self.at)
    }

    pub fn is_old_value(&self, ahead: usize) -> bool {
        &self.src[self.token(ahead).span.range()] == "@"
    }

    pub fn column(&self) -> u32 {
        self.token(0).column
    }

    pub fn span(&self) -> Span {
        self.token(0).span
    }

    pub fn text(&self) -> &str {
        &self.src[self.span().range()]
    }

    /// The span from `start` to the end of the last token that was read.
    pub fn since(&self, start: Span) -> Span {
        start.to(self.tokens[self.at.max(1) - 1].span)
    }

    pub fn next(&mut self) -> Span {
        let span = self.span();
        self.at += 1;
        span
    }

    pub fn is(&self, word: &str) -> bool {
        matches!(self.peek(), Tok::Word(w) if *w == word)
    }

    pub fn eat(&mut self, word: &str) -> bool {
        let found = self.is(word);
        if found {
            self.next();
        }
        found
    }

    pub fn expect(&mut self, word: &str) -> Result<Span> {
        if self.is(word) {
            Ok(self.next())
        } else {
            Err(self.expected(&format!("`{word}`")))
        }
    }

    /// The error that the next token is not what has to stand here.
    pub fn expected(&self, what: &str) -> Diagnostic {
        let token = self.token(0);
        if let Tok::Bad(bad) = &token.tok {
            return bad.clone();
        }
        let span = token.span;
        let mut later = self.tokens[self.at.min(self.tokens.len())..].iter();
        let sign = later.find(|later| later.tok == Tok::Word("=="));
        let sign = sign.filter(|_| token.defines || token.tok == Tok::Word("=="));
        // `===`, where the module was meant to end.
        if let Some(sign) =
            sign.filter(|sign| self.src[sign.span.range().start..].starts_with("==="))
        {
            let start = sign.span.start as usize;
            return Diagnostic::error(Span::new(start, start + 3), "`===` is no sign of TLA+")
                .with_help("a module ends with at least four `=`");
        }
        if let Some(sign) = sign.filter(|_| token.defines) {
            let message = format!("expected {what} before this definition");
            // On a line of its own it is a definition. Otherwise it may be meant as something else.
            return if self.follows_on_its_line() {
                Diagnostic::error(sign.span, message).with_help(COMPARE)
            } else {
                Diagnostic::error(span, message)
            };
        }
        if self.left_of_list() && token.tok != Tok::End {
            let message = format!("expected {what} before the list around it ends");
            let error = Diagnostic::error(span, message);
            let wanted = match &token.tok {
                Tok::Word(word) => what == format!("`{word}`"),
                Tok::Name => what == "a name" || what == "an expression",
                Tok::Number | Tok::Text(_) => what == "an expression",
                _ => false,
            };
            return error.with_help(if wanted {
                "a list of `/\\` or `\\/` ends at the first text that does not stand to the \
                 right of these signs; move this text to the right"
            } else {
                "a list of `/\\` or `\\/` ends here, because this text does not stand to the \
                 right of these signs"
            });
        }
        let found = match &token.tok {
            Tok::End => "the end of the module".to_string(),
            Tok::Begin => "a new module".to_string(),
            Tok::Word("====") => "the end of the module".to_string(),
            Tok::Word("----") => "a line of dashes".to_string(),
            Tok::Text(_) => "a string".to_string(),
            _ => format!("`{}`", &self.src[span.range()]),
        };
        let error = Diagnostic::error(span, format!("expected {what}, found {found}"));
        match &token.tok {
            Tok::Op(op) if what == "`==`" && op.name == "=" => {
                error.with_help("a definition is written with `==`")
            }
            Tok::End => error.with_help("a module ends with a line `====`"),
            Tok::Word("==") => error.with_help(COMPARE),
            _ => error,
        }
    }

    pub fn deeper<T>(&mut self, by: u32, read: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let before = self.depth;
        self.deepen(by)?;
        let result = read(self);
        self.depth = before;
        result
    }

    /// Goes `by` deeper until the [`Parser::deeper`] around it ends.
    pub fn deepen(&mut self, by: u32) -> Result<()> {
        self.depth += by;
        if self.depth > MAX_DEPTH {
            return Err(
                Diagnostic::error(self.span(), "this expression is too deeply nested")
                    .with_help("give parts of it their own definitions"),
            );
        }
        Ok(())
    }

    // --- names ---

    fn take_name(&mut self) -> Name {
        let text = self.text().to_string();
        let span = self.next();
        Name { text, span }
    }

    /// A name that is declared here.
    pub fn name(&mut self) -> Result<Name> {
        match self.peek() {
            Tok::Name if self.text() == "@" => Err(Diagnostic::error(
                self.span(),
                "`@` stands for the old value inside `EXCEPT` and cannot be a name",
            )),
            Tok::Name => Ok(self.take_name()),
            Tok::Word(word) if word.starts_with(|c: char| c.is_ascii_uppercase()) => {
                let error = self.expected("a name");
                Err(error.with_help(format!("`{}` is a reserved word", self.text())))
            }
            _ => Err(self.expected("a name")),
        }
    }

    /// The name of a field or a module, which may also be a reserved word.
    pub fn free_name(&mut self) -> Result<Name> {
        if self.is_free_name() {
            Ok(self.take_name())
        } else {
            self.name()
        }
    }

    pub fn is_free_name(&self) -> bool {
        let starts_word = self.text().starts_with(|c: char| c.is_ascii_alphabetic());
        match self.peek() {
            Tok::Word("_") => true,
            Tok::Word(_) | Tok::Op(_) => starts_word,
            _ => false,
        }
    }

    pub fn comma_list<T>(&mut self, item: impl Fn(&mut Self) -> Result<T>) -> Result<Vec<T>> {
        let mut items = vec![item(self)?];
        while self.eat(",") {
            items.push(item(self)?);
        }
        Ok(items)
    }

    pub fn names(&mut self) -> Result<Vec<Name>> {
        self.comma_list(Self::name)
    }

    /// `<<x, y>>`
    pub fn name_tuple(&mut self) -> Result<Vec<Name>> {
        self.expect("<<")?;
        if self.eat(">>") {
            return Ok(Vec::new());
        }
        let names = self.names()?;
        self.expect(">>")?;
        Ok(names)
    }

    /// The operator that stands here.
    pub fn op(&self) -> Option<&'static Op> {
        match self.peek() {
            Tok::Op(op) => Some(op),
            _ => None,
        }
    }

    pub fn op_name(&mut self, op: &Op) -> Name {
        Name {
            text: op.name.to_string(),
            span: self.next(),
        }
    }

    /// `x`, `F(_, _)`, `_+_`, `-. _` or `_ ^+`.
    pub fn declaration(&mut self) -> Result<Decl> {
        let first = self.op();
        if self.eat("_") {
            return match self.op().filter(|op| op.fix != Fix::Prefix) {
                Some(op) => {
                    let name = self.op_name(op);
                    let infix = op.fix == Fix::Infix;
                    if infix {
                        self.expect("_")?;
                    }
                    let args = if infix { 2 } else { 1 };
                    Ok(Decl { name, args })
                }
                None => Err(self.expected("an operator such as `+`")),
            };
        }
        if let Some(op) = first.filter(|op| op.fix == Fix::Prefix) {
            let name = self.op_name(op);
            self.expect("_")?;
            return Ok(Decl { name, args: 1 });
        }
        let name = self.name()?;
        let mut args = 0;
        if self.eat("(") {
            args = self.comma_list(|p| p.expect("_"))?.len();
            self.expect(")")?;
        }
        Ok(Decl { name, args })
    }

    fn params(&mut self) -> Result<Vec<Decl>> {
        if !self.eat("(") {
            return Ok(Vec::new());
        }
        let params = self.comma_list(Self::declaration)?;
        self.expect(")")?;
        Ok(params)
    }

    // --- modules ---

    fn module(&mut self) -> Result<Module> {
        self.deeper(NESTING, |p| {
            let start = p.next();
            let name = p.free_name()?;
            p.expect("----")?;
            let extends = if p.eat("EXTENDS") {
                p.comma_list(Self::free_name)?
            } else {
                Vec::new()
            };
            let mut units = Vec::new();
            while !p.is("====") {
                let unit = p.unit()?;
                let uses = mem::take(&mut p.uses);
                units.extend(unit.map(|unit| Unit { uses, ..unit }));
            }
            p.next();
            Ok(Module {
                name,
                extends,
                units,
                span: p.since(start),
            })
        })
    }

    /// One unit, `None` for text without meaning to TLC.
    fn unit(&mut self) -> Result<Option<Unit>> {
        let start = self.span();
        let kind = match self.peek() {
            Tok::Word("----") => {
                self.next();
                return Ok(None);
            }
            Tok::Word("USE") if self.is_ahead(1, "ONLY") => {
                self.next();
                return Err(self.expected("an expression"));
            }
            Tok::Word("USE" | "HIDE") => {
                self.facts()?;
                return Ok(None);
            }
            Tok::Word("VARIABLE") => {
                self.next();
                UnitKind::Variables(self.names()?)
            }
            Tok::Word("CONSTANT") => {
                self.next();
                UnitKind::Constants(self.comma_list(Self::declaration)?)
            }
            Tok::Word("RECURSIVE") => self.recursive()?,
            Tok::Word("INSTANCE") => UnitKind::Instance(self.instance()?),
            Tok::Word("LOCAL") if self.is_ahead(1, "INSTANCE") => {
                self.next();
                let kind = UnitKind::Instance(self.instance()?);
                return Ok(Some(self.finish(start, true, kind)));
            }
            Tok::Word("ASSUME" | "AXIOM") => {
                self.next();
                UnitKind::Assume {
                    name: self.fact_name()?,
                    body: self.expr()?,
                }
            }
            Tok::Word("THEOREM") => self.theorem()?,
            Tok::Begin => UnitKind::Module(self.module()?),
            // More text after a complete unit, such as the `b` of `x == a b`.
            Tok::Name if !self.defines_ahead(0) && self.follows_on_its_line() => {
                return Err(self.expected("a definition or `====`"))
            }
            Tok::Word("LOCAL") | Tok::Name | Tok::Op(_) => return self.definition().map(Some),
            _ => return Err(self.expected("a definition or `====`")),
        };
        Ok(Some(self.finish(start, false, kind)))
    }

    /// Whether the token before the next one stands on the same line.
    fn follows_on_its_line(&self) -> bool {
        let between = self.tokens[self.at - 1].span.end as usize..self.span().start as usize;
        !self.src[between].contains(['\n', '\r'])
    }

    fn finish(&self, start: Span, local: bool, kind: UnitKind) -> Unit {
        Unit {
            kind,
            local,
            uses: Vec::new(),
            span: self.since(start),
        }
    }

    fn recursive(&mut self) -> Result<UnitKind> {
        self.next();
        Ok(UnitKind::Recursive(self.comma_list(Self::declaration)?))
    }

    /// `name ==` after `ASSUME` or `THEOREM`.
    fn fact_name(&mut self) -> Result<Option<Name>> {
        if !self.is_ahead(1, "==") {
            return Ok(None);
        }
        let name = self.name()?;
        self.next();
        Ok(Some(name))
    }

    fn theorem(&mut self) -> Result<UnitKind> {
        self.next();
        let name = self.fact_name()?;
        let body = self.statement()?;
        if self.begins_proof() {
            self.proof()?;
        }
        Ok(UnitKind::Theorem { name, body })
    }

    /// `INSTANCE M WITH x <- 1`
    pub fn instance(&mut self) -> Result<Instance> {
        self.expect("INSTANCE")?;
        let module = self.free_name()?;
        self.uses.push(module.clone());
        let mut with = Vec::new();
        if self.eat("WITH") {
            with = self.comma_list(|p| {
                let name = match p.op() {
                    Some(op) => p.op_name(op),
                    _ => p.name()?,
                };
                p.expect("<-")?;
                Ok((name, p.argument()?))
            })?;
        }
        Ok(Instance { module, with })
    }

    /// The definitions of `LET`.
    pub fn local_units(&mut self) -> Result<Vec<Unit>> {
        let mut units = Vec::new();
        while units.is_empty() || !self.is("IN") {
            let start = self.span();
            units.push(if self.is("RECURSIVE") {
                let kind = self.recursive()?;
                self.finish(start, false, kind)
            } else {
                self.definition()?
            });
        }
        Ok(units)
    }

    pub fn definition(&mut self) -> Result<Unit> {
        let start = self.span();
        let local = self.eat("LOCAL");
        let kind = if self.is_ahead(1, "[") {
            self.function_definition()?
        } else {
            self.operator_definition()?
        };
        Ok(self.finish(start, local, kind))
    }

    fn function_definition(&mut self) -> Result<UnitKind> {
        let name = self.name()?;
        self.expect("[")?;
        let bounds = self.bounds()?;
        self.expect("]")?;
        self.expect("==")?;
        let body = self.expr()?;
        Ok(UnitKind::Function { name, bounds, body })
    }

    fn operator_definition(&mut self) -> Result<UnitKind> {
        let plain = |name| Decl { name, args: 0 };
        let (name, params) = if let Some(op) = self.op().filter(|op| op.fix == Fix::Prefix) {
            let name = self.op_name(op);
            (name, vec![plain(self.name()?)])
        } else {
            let first = self.name()?;
            match self.op().filter(|op| op.fix != Fix::Prefix) {
                // `x = 1` is a mistake, not a definition of `=`.
                Some(op) if op.fix == Fix::Postfix || self.is_ahead(2, "==") => {
                    let name = self.op_name(op);
                    let mut params = vec![plain(first)];
                    if op.fix == Fix::Infix {
                        params.push(plain(self.name()?));
                    }
                    (name, params)
                }
                _ => {
                    let params = self.params()?;
                    self.expect("==")?;
                    if self.is("INSTANCE") {
                        return Ok(UnitKind::NamedInstance {
                            name: first,
                            params,
                            instance: self.instance()?,
                        });
                    }
                    let body = self.expr()?;
                    return Ok(UnitKind::Operator {
                        name: first,
                        params,
                        body,
                    });
                }
            }
        };
        self.expect("==")?;
        let body = self.expr()?;
        Ok(UnitKind::Operator { name, params, body })
    }
}
