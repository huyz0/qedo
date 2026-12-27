//! Prints the tree of a module in the form that `tests/sany/Tree.java` prints for SANY.

use qedo_core::span::Span;
use qedo_tla::ast::*;
use std::fmt::Write as _;

pub fn print(src: &str, module: &Module) -> String {
    let mut tree = Tree::new(src);
    tree.module(module);
    tree.out
}

struct Tree {
    out: String,
    indent: usize,
    /// Line and column of each byte, as SANY counts them.
    places: Vec<(u32, u32)>,
}

impl Tree {
    fn new(src: &str) -> Tree {
        let mut places = Vec::with_capacity(src.len() + 1);
        let (mut line, mut column) = (1, 1_u32);
        let mut chars = src.chars().peekable();
        while let Some(c) = chars.next() {
            places.extend(std::iter::repeat_n((line, column), c.len_utf8()));
            match c {
                '\r' if chars.peek() == Some(&'\n') => column += 1,
                '\n' | '\r' => (line, column) = (line + 1, 1),
                '\t' => column = column.div_ceil(8) * 8 + 1,
                _ => column += c.len_utf16() as u32,
            }
        }
        places.push((line, column));
        Tree {
            out: String::new(),
            indent: 0,
            places,
        }
    }

    fn line(&mut self, what: &str, span: Span) {
        let (line, column) = self.places[span.start as usize];
        let indent = self.indent;
        writeln!(self.out, "{:indent$}{what} {line}:{column}", "").unwrap();
    }

    /// A line for something that has no place of its own.
    fn note(&mut self, what: &str) {
        let indent = self.indent;
        writeln!(self.out, "{:indent$}{what}", "").unwrap();
    }

    fn node(&mut self, what: &str, span: Span, inside: impl FnOnce(&mut Self)) {
        self.line(what, span);
        self.indent += 1;
        inside(self);
        self.indent -= 1;
    }

    fn name(&mut self, name: &Name) {
        self.line(&name.text, name.span);
    }

    fn decl(&mut self, decl: &Decl) {
        self.line(&format!("{}/{}", decl.name.text, decl.args), decl.name.span);
    }

    fn module(&mut self, module: &Module) {
        self.node("module", module.span, |t| {
            t.name(&module.name);
            module.extends.iter().for_each(|name| t.name(name));
            module.units.iter().for_each(|unit| t.unit(unit));
        });
    }

    fn unit(&mut self, unit: &Unit) {
        let local = if unit.local { "local " } else { "" };
        let span = unit.span;
        match &unit.kind {
            UnitKind::Constants(decls) => self.node("constants", span, |t| {
                decls.iter().for_each(|d| t.decl(d));
            }),
            UnitKind::Recursive(decls) => self.node("recursive", span, |t| {
                decls.iter().for_each(|d| t.decl(d));
            }),
            UnitKind::Variables(names) => self.node("variables", span, |t| {
                names.iter().for_each(|n| t.name(n));
            }),
            UnitKind::Operator { name, params, body } => {
                self.node(&format!("{local}operator"), span, |t| {
                    t.name(name);
                    params.iter().for_each(|d| t.decl(d));
                    t.expr(body);
                });
            }
            UnitKind::Function { name, bounds, body } => {
                self.node(&format!("{local}function"), span, |t| {
                    t.name(name);
                    bounds.iter().for_each(|b| t.bound(b));
                    t.expr(body);
                });
            }
            UnitKind::Instance(instance) => self.node(&format!("{local}instance"), span, |t| {
                t.instance(instance);
            }),
            UnitKind::NamedInstance {
                name,
                params,
                instance,
            } => self.node(&format!("{local}named instance"), span, |t| {
                t.name(name);
                params.iter().for_each(|d| t.decl(d));
                t.instance(instance);
            }),
            UnitKind::Assume { name, body } => self.node("assume", span, |t| {
                name.iter().for_each(|n| t.name(n));
                t.expr(body);
            }),
            UnitKind::Theorem { name, body } => self.node("theorem", span, |t| {
                name.iter().for_each(|n| t.name(n));
                body.iter().for_each(|e| t.expr(e));
            }),
            UnitKind::Module(module) => self.module(module),
        }
    }

    fn instance(&mut self, instance: &Instance) {
        self.name(&instance.module);
        for (name, value) in &instance.with {
            self.node(&format!("with {}", name.text), name.span, |t| t.expr(value));
        }
    }

    fn names(&mut self, names: &Names) {
        match names {
            Names::Each(names) => names.iter().for_each(|n| self.name(n)),
            Names::Tuple(names) => {
                self.note("tuple of names");
                names.iter().for_each(|n| self.name(n));
            }
        }
    }

    fn bound(&mut self, bound: &Bound) {
        self.note("bound");
        self.names(&bound.names);
        self.expr(&bound.set);
    }

    fn fields(&mut self, fields: &[(Name, Expr)]) {
        for (name, value) in fields {
            self.name(name);
            self.expr(value);
        }
    }

    fn exprs<'a>(&mut self, what: &str, span: Span, exprs: impl IntoIterator<Item = &'a Expr>) {
        self.node(what, span, |t| exprs.into_iter().for_each(|e| t.expr(e)));
    }

    fn expr(&mut self, expr: &Expr) {
        let span = expr.span;
        match &expr.kind {
            ExprKind::Number(text) => self.line(&format!("number {text}"), span),
            ExprKind::String(text) => {
                let text = text
                    .replace('\\', "\\\\")
                    .replace('\n', "\\n")
                    .replace('\r', "\\r");
                self.line(&format!("string \"{text}\""), span);
            }
            ExprKind::Ref(parts) => match parts.as_slice() {
                [part] if part.args.is_empty() => {
                    self.line(&format!("ref {}", part_name(part)), span);
                }
                _ => self.node("ref", span, |t| parts.iter().for_each(|p| t.part(p))),
            },
            ExprKind::Lambda { params, body } => self.node("lambda", span, |t| {
                params.iter().for_each(|n| t.name(n));
                t.expr(body);
            }),
            ExprKind::Prefix(symbol, operand) => {
                self.exprs(&format!("prefix {:?}", symbol.op), span, [&**operand]);
            }
            ExprKind::Infix(symbol, left, right) => {
                self.exprs(&format!("infix {:?}", symbol.op), span, [&**left, &**right]);
            }
            ExprKind::Postfix(symbol, operand) => {
                self.exprs(&format!("postfix {:?}", symbol.op), span, [&**operand]);
            }
            ExprKind::Product(sets) => self.exprs("product", span, sets),
            ExprKind::List { and, items } => {
                let what = if *and { "list /\\" } else { "list \\/" };
                self.exprs(what, span, items);
            }
            ExprKind::If { test, then, other } => {
                self.exprs("if", span, [&**test, &**then, &**other])
            }
            ExprKind::Case { arms, other } => self.node("case", span, |t| {
                for (test, value) in arms {
                    t.expr(test);
                    t.expr(value);
                }
                if let Some(other) = other {
                    t.note("other");
                    t.expr(other);
                }
            }),
            ExprKind::Let { units, body } => self.node("let", span, |t| {
                units.iter().for_each(|u| t.unit(u));
                t.expr(body);
            }),
            ExprKind::Quantified { all, bounds, body } => {
                self.node(if *all { "\\A" } else { "\\E" }, span, |t| {
                    bounds.iter().for_each(|b| t.bound(b));
                    t.expr(body);
                });
            }
            ExprKind::Unbounded {
                all,
                temporal,
                names,
                body,
            } => {
                let what = match (all, temporal) {
                    (true, false) => "\\A",
                    (false, false) => "\\E",
                    (true, true) => "\\AA",
                    (false, true) => "\\EE",
                };
                self.node(what, span, |t| {
                    names.iter().for_each(|n| t.name(n));
                    t.expr(body);
                });
            }
            ExprKind::Choose { names, set, body } => self.node("choose", span, |t| {
                t.names(names);
                set.iter().for_each(|e| t.expr(e));
                t.expr(body);
            }),
            ExprKind::Set(items) => self.exprs("set", span, items),
            ExprKind::Filter { names, set, test } => self.node("filter", span, |t| {
                t.names(names);
                t.expr(set);
                t.expr(test);
            }),
            ExprKind::Each { value, bounds } => self.node("each", span, |t| {
                t.expr(value);
                bounds.iter().for_each(|b| t.bound(b));
            }),
            ExprKind::Tuple(items) => self.exprs("tuple", span, items),
            ExprKind::Function { bounds, value } => self.node("fun", span, |t| {
                bounds.iter().for_each(|b| t.bound(b));
                t.expr(value);
            }),
            ExprKind::Functions(from, to) => self.exprs("functions", span, [&**from, &**to]),
            ExprKind::Record(fields) => self.node("record", span, |t| t.fields(fields)),
            ExprKind::Records(fields) => self.node("records", span, |t| t.fields(fields)),
            ExprKind::Except { base, changes } => self.node("except", span, |t| {
                t.expr(base);
                for change in changes {
                    t.note("change");
                    for step in &change.path {
                        match step {
                            Step::Field(name) => t.name(name),
                            Step::Index(args) => {
                                t.note("index");
                                args.iter().for_each(|e| t.expr(e));
                            }
                        }
                    }
                    t.note("to");
                    t.expr(&change.value);
                }
            }),
            ExprKind::Index(function, args) => self.node("index", span, |t| {
                t.expr(function);
                args.iter().for_each(|e| t.expr(e));
            }),
            ExprKind::Field(record, name) => self.node("field", span, |t| {
                t.expr(record);
                t.name(name);
            }),
            ExprKind::Action {
                changes,
                action,
                sub,
            } => {
                let what = if *changes { "<<>>_" } else { "[]_" };
                self.exprs(what, span, [&**action, &**sub]);
            }
            ExprKind::Fair {
                strong,
                sub,
                action,
            } => self.exprs(
                if *strong { "SF_" } else { "WF_" },
                span,
                [&**sub, &**action],
            ),
            ExprKind::Label { name, params, body } => self.node("label", span, |t| {
                t.name(name);
                params.iter().for_each(|n| t.name(n));
                t.expr(body);
            }),
            ExprKind::Paren(inner) => self.exprs("paren", span, [&**inner]),
        }
    }

    fn part(&mut self, part: &Part) {
        self.note(&part_name(part));
        self.indent += 1;
        part.args.iter().for_each(|e| self.expr(e));
        self.indent -= 1;
    }
}

fn part_name(part: &Part) -> String {
    match &part.kind {
        PartKind::Name(name) => name.clone(),
        PartKind::OldValue => "@".to_string(),
        PartKind::Args => "!()".to_string(),
        PartKind::Number(number) => format!("!{number}"),
        PartKind::First => "!<<".to_string(),
        PartKind::Last => "!>>".to_string(),
        PartKind::Body => "!:".to_string(),
        PartKind::At => "!@".to_string(),
    }
}
