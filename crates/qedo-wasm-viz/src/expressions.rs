//! Syntax-only projection for Studio. Only static labels and byte offsets
//! cross the boundary. The original source owns whitespace and comments.
use qedo_core::ast::*;
use std::fmt::Write;

#[cfg_attr(target_arch = "wasm32", wasm_bindgen::prelude::wasm_bindgen)]
pub fn expressions(src: &str) -> String {
    let parsed = qedo_core::parse(src);
    if parsed.has_errors() {
        return "null".into();
    }
    let mut tree = Tree(String::from("["));
    use ItemKind as I;
    for item in &parsed.model.items {
        match &item.kind {
            I::Const { value, .. } => tree.add("Constant", value),
            I::Def(d) => tree.add("Definition", &d.body),
            I::Var(v) => tree.var(v),
            I::Action(a) => tree.block(&a.body),
            I::Channel(c) => tree.add("Capacity", &c.capacity),
            I::Actor(a) => {
                match &a.multiplicity {
                    Multiplicity::Count(e) | Multiplicity::Pool(e) | Multiplicity::In(e) => {
                        tree.add("Instances", e)
                    }
                    Multiplicity::Single => (),
                }
                for member in &a.items {
                    match member {
                        ActorItem::Def(d) => tree.add("Definition", &d.body),
                        ActorItem::Var(v) => tree.var(v),
                        ActorItem::Process { body, .. } => tree.block(body),
                        ActorItem::Action(a) => tree.block(&a.body),
                        ActorItem::Handler(h) => {
                            tree.add("Handler", &h.event);
                            tree.block(&h.body)
                        }
                        _ => (),
                    }
                }
            }
            I::Monitor(m) => {
                for item in &m.items {
                    match item {
                        MonitorItem::Var(v) => tree.var(v),
                        MonitorItem::Handler(h) => tree.block(&h.body),
                        MonitorItem::Pending(e) => tree.add("Pending", e),
                        MonitorItem::Assert { cond, .. } => tree.add("Assertion", cond),
                    }
                }
            }
            I::View(items) => {
                for item in items {
                    match item {
                        ViewItem::Group { levels, .. } => {
                            for level in levels {
                                tree.add("Group by", level);
                            }
                        }
                        ViewItem::Show { value, .. } => tree.add("Display", value),
                        ViewItem::StateColour { condition, .. } => {
                            tree.add("State colour", condition)
                        }
                        ViewItem::Layout { .. } => {}
                    }
                }
            }
            I::Expect { formula, .. } => tree.add("Property", formula),
            I::Assume(e) => tree.add("Assumption", e),
            I::DoneWhen(e) => tree.add("Completion", e),
            I::PauseWhen(e) => tree.add("Breakpoint", e),
            I::Scenario { pattern, .. } => tree.add("Scenario", pattern),
            _ => (),
        }
    }
    tree.0.push(']');
    tree.0
}

struct Tree(String);
impl Tree {
    fn var(&mut self, v: &VarDecl) {
        if let Some(Init::Value(e) | Init::AnyOf(e)) = &v.init {
            self.add("Initial value", e)
        }
    }
    fn block(&mut self, b: &Block) {
        use StmtKind as S;
        for s in b {
            match &s.kind {
                S::Assign { value, .. } | S::Let { value, .. } => self.add("Assignment", value),
                S::Assert { cond, .. } => self.add("Assertion", cond),
                S::When(e) => self.add("Guard", e),
                S::If {
                    branches,
                    otherwise,
                } => {
                    for (test, body) in branches {
                        self.add("Condition", test);
                        self.block(body)
                    }
                    if let Some(body) = otherwise {
                        self.block(body)
                    }
                }
                S::Loop(body) => self.block(body),
                S::Match { scrutinee, cases } => {
                    self.add("Match", scrutinee);
                    for c in cases {
                        self.block(&c.body)
                    }
                }
                S::For { domain, body, .. } => {
                    self.add("Collection", domain);
                    self.block(body)
                }
                S::Pick {
                    domain, weights, ..
                } => {
                    self.add("Choices", domain);
                    if let Some(e) = weights {
                        self.add("Weights", e)
                    }
                }
                S::Receive { pattern, .. } => self.add("Pattern", pattern),
                S::Send { message, .. } | S::Broadcast { message, .. } => {
                    self.add("Message", message)
                }
                S::Spawn(e) => self.add("Spawn", e),
                S::StartTimer { duration, .. } => self.add("Duration", duration),
                _ => (),
            }
        }
    }
    fn add(&mut self, role: &'static str, e: &Expr) {
        use ExprKind as E;
        if !self.0.ends_with('[') {
            self.0.push(',')
        }
        let kind = match &e.kind {
            E::Binary { .. } => "binary",
            E::Unary { .. } => "unary",
            E::Cond { .. } => "conditional",
            E::Call { .. } => "call",
            E::Quantifier { .. } | E::Fold { .. } => "quantifier",
            E::Index { .. } => "index",
            E::Field { .. } => "field",
            E::Comprehension { .. } | E::Joined(..) => "comprehension",
            E::Record { .. } => "record",
            E::MapLit(_) => "map",
            E::List(_) => "list",
            E::Tuple(_) => "tuple",
            E::Set(_) => "set",
            E::Message { .. } => "event",
            E::Seq { .. } => "sequence",
            _ => "value",
        };
        write!(
            self.0,
            "[\"{role}\",\"{kind}\",{},{},[",
            e.span.start, e.span.end
        )
        .unwrap();
        self.parts(e);
        self.0.push_str("]]");
    }

    /// The parts of comprehension `e`, whose first `for` are `outer`.
    fn comprehension(&mut self, e: &Expr, outer: &[(&Expr, Option<&Expr>)]) {
        let ExprKind::Comprehension {
            element,
            value,
            domain,
            filter,
            ..
        } = &e.kind
        else {
            return;
        };
        self.add("Element", element);
        if let Some(v) = value {
            self.add("Value", v)
        }
        for (domain, filter) in outer.iter().chain(&[(&**domain, filter.as_deref())]) {
            self.add("Domain", domain);
            if let Some(f) = filter {
                self.add("Filter", f)
            }
        }
    }

    fn parts(&mut self, e: &Expr) {
        use ExprKind as E;
        match &e.kind {
            E::Binary { lhs, rhs, .. } | E::Seq { lhs, rhs, .. } => {
                self.add("Left", lhs);
                self.add("Right", rhs)
            }
            E::Unary { operand, .. } => self.add("Operand", operand),
            E::Index { base, index } => {
                self.add("Source", base);
                self.add("Index", index)
            }
            E::Field { base, .. } => self.add("Source", base),
            E::Cond {
                then,
                cond,
                otherwise,
            } => {
                self.add("If true", then);
                self.add("Condition", cond);
                self.add("Otherwise", otherwise)
            }
            E::Call { callee, args } => {
                self.add("Function", callee);
                for arg in args {
                    self.add("Argument", &arg.value)
                }
            }
            E::List(items) | E::Set(items) | E::Tuple(items) => {
                for item in items {
                    self.add("Item", item)
                }
            }
            E::MapLit(pairs) => {
                for (k, v) in pairs {
                    self.add("Key", k);
                    self.add("Value", v)
                }
            }
            E::Record { fields, .. } => {
                for (_, v) in fields {
                    self.add("Field", v)
                }
            }
            E::Fold {
                first,
                domain,
                filter,
                body,
                ..
            } => {
                self.add("Start", first);
                self.add("Domain", domain);
                if let Some(f) = filter {
                    self.add("Filter", f)
                }
                self.add("Body", body);
            }
            E::Quantifier {
                domain,
                filter,
                body,
                ..
            } => {
                self.add("Domain", domain);
                if let Some(f) = filter {
                    self.add("Filter", f)
                }
                self.add("Body", body);
            }
            E::Comprehension { .. } => self.comprehension(e, &[]),
            E::Message {
                subject, message, ..
            } => {
                self.add("Actor", subject);
                self.add("Message", message)
            }
            // The comprehensions in it are not in the file by themselves.
            E::Joined(_, all) => {
                let (mut all, mut outer) = (all, vec![]);
                while let E::Comprehension {
                    element,
                    domain,
                    filter,
                    ..
                } = &all.kind
                {
                    outer.push((&**domain, filter.as_deref()));
                    if let E::Joined(_, inner) = &element.kind {
                        all = inner;
                        continue;
                    }
                    self.comprehension(element, &outer);
                    break;
                }
            }
            _ => (),
        }
    }
}
#[test]
fn expression_ranges() {
    let src = "var x: 0..2 = 0\nexpect \"π\": always (\n    x == 0 or x == 1\n)";
    let result = expressions(src);
    assert!(result.contains(&format!(
        "[\"Left\",\"value\",{},",
        src.find("x ==").unwrap()
    )));
    assert_eq!(result.matches("\"binary\"").count(), 3);
    assert_eq!(expressions("var x:"), "null");
}

/// The parts of a collection with several `for` are those in the file.
#[test]
fn several_for() {
    let src =
        "expect \"x\": always {a + b for a in 0..1 if a > 0 for c in 4..5 for b in 2..3} != {}";
    let result = expressions(src);
    assert_eq!(result.matches("\"comprehension\"").count(), 1, "{result}");
    let mut at = 0;
    for (role, text) in [
        ("Element", "a + b"),
        ("Domain", "0..1"),
        ("Filter", "a > 0"),
        ("Domain", "4..5"),
        ("Domain", "2..3"),
    ] {
        let start = src.find(text).unwrap();
        let part = format!("[\"{role}\",\"binary\",{start},{}", start + text.len());
        at += result[at..]
            .find(&part)
            .unwrap_or_else(|| panic!("{part} in {result}"));
    }
}
