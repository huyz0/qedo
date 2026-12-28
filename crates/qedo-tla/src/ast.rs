//! The syntax tree of a TLA+ module.

use crate::ops::Op;
use qedo_core::span::Span;

/// A name as it is written. For an operator symbol it is the symbol's name in [`crate::ops`].
#[derive(Clone, Debug, PartialEq)]
pub struct Name {
    pub text: String,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Module {
    pub name: Name,
    pub extends: Vec<Name>,
    pub units: Vec<Unit>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Unit {
    pub kind: UnitKind,
    /// Written with `LOCAL`.
    pub local: bool,
    /// The modules that this makes instances of, also inside its expressions. Empty for a module
    /// inside this one, whose own units have theirs, and for the units of a `LET`.
    pub uses: Vec<Name>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum UnitKind {
    Constants(Vec<Decl>),
    Variables(Vec<Name>),
    /// `RECURSIVE F(_)`
    Recursive(Vec<Decl>),
    /// `F(x, G(_)) == body`, also `a + b == body`, `~ a == body` and `a ^+ == body`.
    Operator {
        name: Name,
        params: Vec<Decl>,
        body: Expr,
    },
    /// `f[x \in S] == body`
    Function {
        name: Name,
        bounds: Vec<Bound>,
        body: Expr,
    },
    /// `INSTANCE M WITH …`
    Instance(Instance),
    /// `I(x) == INSTANCE M WITH …`
    NamedInstance {
        name: Name,
        params: Vec<Decl>,
        instance: Instance,
    },
    Assume {
        name: Option<Name>,
        body: Expr,
    },
    /// A theorem. Its proof is read and dropped.
    Theorem {
        name: Option<Name>,
        /// Missing for `ASSUME … PROVE …`.
        body: Option<Expr>,
    },
    /// A module inside this one.
    Module(Module),
}

/// A declared name and how many arguments it takes: `x`, `F(_, _)`, `_+_`.
#[derive(Clone, Debug, PartialEq)]
pub struct Decl {
    pub name: Name,
    pub args: usize,
}

#[derive(Clone, Debug)]
pub struct Instance {
    pub module: Name,
    /// `WITH name <- value`
    pub with: Vec<(Name, Expr)>,
}

/// `x, y \in S` or `<<x, y>> \in S`
#[derive(Clone, Debug)]
pub struct Bound {
    pub names: Names,
    pub set: Expr,
}

#[derive(Clone, Debug)]
pub enum Names {
    /// Each name takes its own value.
    Each(Vec<Name>),
    /// The names take the parts of one tuple.
    Tuple(Vec<Name>),
}

/// An operator where it is used.
#[derive(Clone, Copy, Debug)]
pub struct Symbol {
    pub op: &'static Op,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    /// A number as it is written: `12`, `1.5`, `\hFF`.
    Number(String),
    String(String),
    /// `x`, `F(1)`, `I(2)!Op(3)`, `Init!2`, and `+` where an operator is an argument.
    Ref(Vec<Part>),
    /// `LAMBDA x, y : body`, only as an argument or after `<-`.
    Lambda {
        params: Vec<Name>,
        body: Box<Expr>,
    },
    Prefix(Symbol, Box<Expr>),
    Infix(Symbol, Box<Expr>, Box<Expr>),
    Postfix(Symbol, Box<Expr>),
    /// `A \X B \X C`
    Product(Vec<Expr>),
    /// A list whose items stand under each other, each after `/\` (or `\/`).
    List {
        and: bool,
        items: Vec<Expr>,
    },
    If {
        test: Box<Expr>,
        then: Box<Expr>,
        other: Box<Expr>,
    },
    Case {
        arms: Vec<(Expr, Expr)>,
        other: Option<Box<Expr>>,
    },
    Let {
        units: Vec<Unit>,
        body: Box<Expr>,
    },
    /// `\A x \in S, y \in T : body` or `\E …`
    Quantified {
        all: bool,
        bounds: Vec<Bound>,
        body: Box<Expr>,
    },
    /// `\A x, y : body`, and `\AA x : body` over whole behaviours.
    Unbounded {
        all: bool,
        temporal: bool,
        names: Vec<Name>,
        body: Box<Expr>,
    },
    Choose {
        names: Names,
        set: Option<Box<Expr>>,
        body: Box<Expr>,
    },
    /// `{a, b}`
    Set(Vec<Expr>),
    /// `{x \in S : test}`
    Filter {
        names: Names,
        set: Box<Expr>,
        test: Box<Expr>,
    },
    /// `{value : x \in S}`
    Each {
        value: Box<Expr>,
        bounds: Vec<Bound>,
    },
    /// `<<a, b>>`
    Tuple(Vec<Expr>),
    /// `[x \in S |-> value]`
    Function {
        bounds: Vec<Bound>,
        value: Box<Expr>,
    },
    /// `[S -> T]`
    Functions(Box<Expr>, Box<Expr>),
    /// `[a |-> 1, b |-> 2]`
    Record(Vec<(Name, Expr)>),
    /// `[a : S, b : T]`
    Records(Vec<(Name, Expr)>),
    /// `[f EXCEPT ![1].a = 2]`
    Except {
        base: Box<Expr>,
        changes: Vec<Change>,
    },
    /// `f[a, b]`
    Index(Box<Expr>, Vec<Expr>),
    /// `r.name`
    Field(Box<Expr>, Name),
    /// `[action]_sub`, or `<<action>>_sub` when `changes`.
    Action {
        changes: bool,
        action: Box<Expr>,
        sub: Box<Expr>,
    },
    /// `WF_sub(action)`, or `SF_sub(action)` when `strong`.
    Fair {
        strong: bool,
        sub: Box<Expr>,
        action: Box<Expr>,
    },
    /// `name(x) :: body`
    Label {
        name: Name,
        params: Vec<Name>,
        body: Box<Expr>,
    },
    Paren(Box<Expr>),
}

/// One part of a name with `!`.
#[derive(Clone, Debug)]
pub struct Part {
    pub kind: PartKind,
    /// `(a, b)` after it, empty when there are no brackets.
    pub args: Vec<Expr>,
    /// The name, number or sign alone, without the `!` before it and the arguments after it.
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum PartKind {
    /// A name as it is written, also `ℕ`, or an operator by its name in [`crate::ops`].
    Name(String),
    /// `@`: the old value inside `EXCEPT`. It stands alone or before `!`.
    OldValue,
    /// Only arguments: the `(1)` of `F!(1)`.
    Args,
    /// `!1`: the first part of an expression, and so on.
    Number(String),
    /// `!<<`: the first operand.
    First,
    /// `!>>`: the last operand.
    Last,
    /// `!:`: the body of a definition.
    Body,
    /// `!@`: the body of a quantifier.
    At,
}

/// `![1].a = value` inside `EXCEPT`.
#[derive(Clone, Debug)]
pub struct Change {
    pub path: Vec<Step>,
    pub value: Expr,
}

#[derive(Clone, Debug)]
pub enum Step {
    Index(Vec<Expr>),
    Field(Name),
}
