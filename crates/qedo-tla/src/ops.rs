//! The operators of TLA+: how tightly each one binds, and its other spellings.
//!
//! The numbers come from SANY, the reader that TLC uses. How tightly an operator binds is a
//! range. Where the ranges of two neighbours overlap, TLA+ asks for brackets.

use std::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fix {
    Prefix,
    Infix,
    Postfix,
}
use Fix::{Infix, Postfix, Prefix};

/// One operator. All spellings of it (`\cup`, `\union`, `∪`) share one entry.
#[derive(Clone, Copy)]
pub struct Op {
    pub name: &'static str,
    /// The loosest and the tightest it may bind.
    pub low: u32,
    pub high: u32,
    /// Whether `a op b op c` means `(a op b) op c`. Otherwise it needs brackets.
    pub groups_left: bool,
    pub fix: Fix,
}

impl fmt::Debug for Op {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name)
    }
}

impl PartialEq for Op {
    fn eq(&self, other: &Op) -> bool {
        self.name == other.name
    }
}
impl Eq for Op {}

const fn op(name: &'static str, low: u32, high: u32, groups_left: bool, fix: Fix) -> Op {
    Op {
        name,
        low,
        high,
        groups_left,
        fix,
    }
}

/// `-` in front of an operand. Where it needs a name, that is `-.`.
pub const MINUS: Op = op("-.", 120, 120, false, Prefix);

pub static OPS: &[Op] = &[
    op("'", 150, 150, false, Postfix),
    op("^", 140, 140, false, Infix),
    op("/", 130, 130, false, Infix),
    op("*", 130, 130, true, Infix),
    op("-", 110, 110, true, Infix),
    MINUS,
    op("+", 100, 100, true, Infix),
    op("=", 50, 50, false, Infix),
    op("~", 40, 40, true, Prefix),
    op("/\\", 30, 30, true, Infix),
    op("\\/", 30, 30, true, Infix),
    op("~>", 20, 20, false, Infix),
    op("=>", 10, 10, false, Infix),
    op("[]", 40, 150, false, Prefix),
    op("<>", 40, 150, false, Prefix),
    op("ENABLED", 40, 150, false, Prefix),
    op("UNCHANGED", 40, 150, false, Prefix),
    op("SUBSET", 80, 80, false, Prefix),
    op("UNION", 80, 80, false, Prefix),
    op("DOMAIN", 90, 90, false, Prefix),
    op("^+", 150, 150, false, Postfix),
    op("^*", 150, 150, false, Postfix),
    op("^#", 150, 150, false, Postfix),
    op("\\cdot", 50, 140, true, Infix),
    op("<=>", 20, 20, false, Infix),
    op("-+->", 20, 20, false, Infix),
    op("#", 50, 50, false, Infix),
    op("\\subseteq", 50, 50, false, Infix),
    op("\\in", 50, 50, false, Infix),
    op("\\notin", 50, 50, false, Infix),
    op("<", 50, 50, false, Infix),
    op("<=", 50, 50, false, Infix),
    op(">", 50, 50, false, Infix),
    op(">=", 50, 50, false, Infix),
    op("\\X", 100, 130, true, Infix),
    op("\\", 80, 80, false, Infix),
    op("\\cap", 80, 80, true, Infix),
    op("\\cup", 80, 80, true, Infix),
    op("...", 90, 90, false, Infix),
    op("..", 90, 90, false, Infix),
    op("|", 100, 110, true, Infix),
    op("||", 100, 110, true, Infix),
    op("&&", 130, 130, true, Infix),
    op("&", 130, 130, true, Infix),
    op("$$", 90, 130, true, Infix),
    op("$", 90, 130, true, Infix),
    op("??", 90, 130, true, Infix),
    op("%%", 100, 110, true, Infix),
    op("%", 100, 110, false, Infix),
    op("##", 90, 130, true, Infix),
    op("++", 100, 100, true, Infix),
    op("--", 110, 110, true, Infix),
    op("**", 130, 130, true, Infix),
    op("//", 130, 130, false, Infix),
    op("^^", 140, 140, false, Infix),
    op("@@", 60, 60, true, Infix),
    op("!!", 90, 130, false, Infix),
    op("|-", 50, 50, false, Infix),
    op("|=", 50, 50, false, Infix),
    op("-|", 50, 50, false, Infix),
    op("=|", 50, 50, false, Infix),
    op("<:", 70, 70, false, Infix),
    op(":>", 70, 70, false, Infix),
    op(":=", 50, 50, false, Infix),
    op("::=", 50, 50, false, Infix),
    op("\\oplus", 100, 100, true, Infix),
    op("\\ominus", 110, 110, true, Infix),
    op("\\odot", 130, 130, true, Infix),
    op("\\oslash", 130, 130, false, Infix),
    op("\\otimes", 130, 130, true, Infix),
    op("\\uplus", 90, 130, true, Infix),
    op("\\sqcap", 90, 130, true, Infix),
    op("\\sqcup", 90, 130, true, Infix),
    op("\\div", 130, 130, false, Infix),
    op("\\wr", 90, 140, false, Infix),
    op("\\star", 130, 130, true, Infix),
    op("\\o", 130, 130, true, Infix),
    op("\\bigcirc", 130, 130, true, Infix),
    op("\\bullet", 130, 130, true, Infix),
    op("\\prec", 50, 50, false, Infix),
    op("\\succ", 50, 50, false, Infix),
    op("\\preceq", 50, 50, false, Infix),
    op("\\succeq", 50, 50, false, Infix),
    op("\\sim", 50, 50, false, Infix),
    op("\\simeq", 50, 50, false, Infix),
    op("\\ll", 50, 50, false, Infix),
    op("\\gg", 50, 50, false, Infix),
    op("\\asymp", 50, 50, false, Infix),
    op("\\subset", 50, 50, false, Infix),
    op("\\supset", 50, 50, false, Infix),
    op("\\supseteq", 50, 50, false, Infix),
    op("\\approx", 50, 50, false, Infix),
    op("\\cong", 50, 50, false, Infix),
    op("\\sqsubset", 50, 50, false, Infix),
    op("\\sqsubseteq", 50, 50, false, Infix),
    op("\\sqsupset", 50, 50, false, Infix),
    op("\\sqsupseteq", 50, 50, false, Infix),
    op("\\doteq", 50, 50, false, Infix),
    op("\\propto", 50, 50, false, Infix),
];

/// Other spellings, each with the name in [`OPS`].
pub static ALIASES: &[(&str, &str)] = &[
    ("\\lnot", "~"),
    ("\\neg", "~"),
    ("¬", "~"),
    ("\\land", "/\\"),
    ("∧", "/\\"),
    ("\\lor", "\\/"),
    ("∨", "\\/"),
    ("↝", "~>"),
    ("⇒", "=>"),
    ("□", "[]"),
    ("◇", "<>"),
    ("⁺", "^+"),
    ("⋅", "\\cdot"),
    ("\\equiv", "<=>"),
    ("≡", "<=>"),
    ("⇔", "<=>"),
    ("⇸", "-+->"),
    ("/=", "#"),
    ("≠", "#"),
    ("⊆", "\\subseteq"),
    ("∈", "\\in"),
    ("∉", "\\notin"),
    ("\\leq", "<="),
    ("=<", "<="),
    ("≤", "<="),
    ("\\geq", ">="),
    ("≥", ">="),
    ("\\times", "\\X"),
    ("×", "\\X"),
    ("\\intersect", "\\cap"),
    ("∩", "\\cap"),
    ("\\union", "\\cup"),
    ("∪", "\\cup"),
    ("…", "..."),
    ("‥", ".."),
    ("‖", "||"),
    ("⁇", "??"),
    ("‼", "!!"),
    ("⊢", "|-"),
    ("⊨", "|="),
    ("⊣", "-|"),
    ("⫤", "=|"),
    ("≔", ":="),
    ("⩴", "::="),
    ("(+)", "\\oplus"),
    ("⊕", "\\oplus"),
    ("(-)", "\\ominus"),
    ("⊖", "\\ominus"),
    ("(.)", "\\odot"),
    ("⊙", "\\odot"),
    ("(/)", "\\oslash"),
    ("⊘", "\\oslash"),
    ("(\\X)", "\\otimes"),
    ("⊗", "\\otimes"),
    ("⊎", "\\uplus"),
    ("⊓", "\\sqcap"),
    ("⊔", "\\sqcup"),
    ("÷", "\\div"),
    ("≀", "\\wr"),
    ("⋆", "\\star"),
    ("\\circ", "\\o"),
    ("∘", "\\o"),
    ("◯", "\\bigcirc"),
    ("●", "\\bullet"),
    ("≺", "\\prec"),
    ("≻", "\\succ"),
    ("⪯", "\\preceq"),
    ("⪰", "\\succeq"),
    ("∼", "\\sim"),
    ("≃", "\\simeq"),
    ("≪", "\\ll"),
    ("≫", "\\gg"),
    ("≍", "\\asymp"),
    ("⊂", "\\subset"),
    ("⊃", "\\supset"),
    ("⊇", "\\supseteq"),
    ("≈", "\\approx"),
    ("≅", "\\cong"),
    ("⊏", "\\sqsubset"),
    ("⊑", "\\sqsubseteq"),
    ("⊐", "\\sqsupset"),
    ("⊒", "\\sqsupseteq"),
    ("≐", "\\doteq"),
    ("∝", "\\propto"),
];

/// The operators that belong to the language. No module defines them, all others are like names.
static LANGUAGE: &[&str] = &[
    "'",
    "=",
    "~",
    "/\\",
    "\\/",
    "~>",
    "=>",
    "[]",
    "<>",
    "ENABLED",
    "UNCHANGED",
    "SUBSET",
    "UNION",
    "DOMAIN",
    "\\cdot",
    "<=>",
    "-+->",
    "#",
    "\\subseteq",
    "\\in",
    "\\notin",
    "\\X",
    "\\",
    "\\cap",
    "\\cup",
];

/// Whether `op` belongs to the language, so that no module can define it.
pub fn of_language(op: &Op) -> bool {
    LANGUAGE.contains(&op.name)
}

/// The operator that is spelled exactly `text`.
pub fn find(text: &str) -> Option<&'static Op> {
    let alias = ALIASES.iter().find(|(spelling, _)| *spelling == text);
    let name = alias.map_or(text, |(_, name)| name);
    OPS.iter().find(|op| op.name == name)
}

/// The operators that TLC 1.7.4 binds more tightly than later versions do.
static BEFORE_2024: &[Op] = &[
    op("SUBSET", 100, 130, false, Prefix),
    op("UNION", 100, 130, false, Prefix),
    op("DOMAIN", 100, 130, false, Prefix),
];

/// How TLC 1.7.4 binds an operator, if later versions bind it more loosely.
pub fn before_2024(op: &Op) -> Option<Op> {
    BEFORE_2024.iter().find(|old| *old == op).copied()
}
