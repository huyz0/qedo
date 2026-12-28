//! Splits a module into tokens.

use crate::ops::{self, Fix, Op};
use qedo_core::diagnostic::Diagnostic;
use qedo_core::span::Span;

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Tok {
    /// `---- MODULE`
    Begin,
    /// A reserved word or a bracket. Words with several forms (`CONSTANTS`) have the first one.
    Word(&'static str),
    Op(&'static Op),
    Name,
    Number,
    Text(String),
    /// `<1>2.` and the like, at the start of a step of a proof.
    Step(Step),
    /// Text that is no token, with the reason.
    Bad(Diagnostic),
    End,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Step {
    pub level: Level,
    /// `<1>2`, which may also stand for the step's fact in an expression.
    pub named: bool,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Level {
    /// `<3>`
    Number(u32),
    /// `<*>`
    Same,
    /// `<+>`
    Deeper,
}

#[derive(Clone, Debug)]
pub(crate) struct Token {
    pub tok: Tok,
    pub span: Span,
    /// The column as TLC counts it: a tab goes to the next multiple of 8.
    pub column: u32,
    /// A definition starts here, so the expression before it ends.
    pub defines: bool,
    /// For `<<`, where its `>>` stands, if there is no `@` between them.
    pub closed: Option<usize>,
}

/// Reserved words, with the word that stands for all its forms.
const WORDS: &[(&str, &str)] = &[
    ("ACTION", "ACTION"),
    ("ACTIONS", "ACTION"),
    ("ASSUME", "ASSUME"),
    ("ASSUMPTION", "AXIOM"),
    ("AXIOM", "AXIOM"),
    ("BY", "BY"),
    ("CASE", "CASE"),
    ("CHOOSE", "CHOOSE"),
    ("CONSTANT", "CONSTANT"),
    ("CONSTANTS", "CONSTANT"),
    ("COROLLARY", "THEOREM"),
    ("DEF", "DEF"),
    ("DEFINE", "DEFINE"),
    ("DEFS", "DEF"),
    ("ELSE", "ELSE"),
    ("EXCEPT", "EXCEPT"),
    ("EXTENDS", "EXTENDS"),
    ("HAVE", "HAVE"),
    ("HIDE", "HIDE"),
    ("IF", "IF"),
    ("IN", "IN"),
    ("INSTANCE", "INSTANCE"),
    ("LAMBDA", "LAMBDA"),
    ("LEMMA", "THEOREM"),
    ("LET", "LET"),
    ("LOCAL", "LOCAL"),
    ("MODULE", "MODULE"),
    ("NEW", "NEW"),
    ("OBVIOUS", "OBVIOUS"),
    ("OMITTED", "OMITTED"),
    ("ONLY", "ONLY"),
    ("OTHER", "OTHER"),
    ("PICK", "PICK"),
    ("PROOF", "PROOF"),
    ("PROPOSITION", "THEOREM"),
    ("PROVE", "PROVE"),
    ("QED", "QED"),
    ("RECURSIVE", "RECURSIVE"),
    ("STATE", "STATE"),
    ("SUFFICES", "SUFFICES"),
    ("TAKE", "TAKE"),
    ("TEMPORAL", "TEMPORAL"),
    ("TEMPORALS", "TEMPORAL"),
    ("THEN", "THEN"),
    ("THEOREM", "THEOREM"),
    ("USE", "USE"),
    ("VARIABLE", "VARIABLE"),
    ("VARIABLES", "VARIABLE"),
    ("WITH", "WITH"),
    ("WITNESS", "WITNESS"),
];

/// Signs that are no operators, with the one that stands for all its spellings.
const SIGNS: &[(&str, &str)] = &[
    ("[]ASSUME", "[]ASSUME"),
    ("[]PROVE", "[]PROVE"),
    ("\\E", "\\E"),
    ("\\exists", "\\E"),
    ("∃", "\\E"),
    ("\\A", "\\A"),
    ("\\forall", "\\A"),
    ("∀", "\\A"),
    ("\\EE", "\\EE"),
    ("\\AA", "\\AA"),
    // A sign of its own to TLC, though nothing uses it.
    ("-|-", "-|-"),
    (",", ","),
    (":", ":"),
    ("::", "::"),
    ("∷", "::"),
    (".", "."),
    ("==", "=="),
    ("≜", "=="),
    ("(", "("),
    (")", ")"),
    ("[", "["),
    ("]_", "]_"),
    ("]", "]"),
    ("{", "{"),
    ("}", "}"),
    ("<<", "<<"),
    ("⟨", "<<"),
    (">>_", ">>_"),
    ("⟩_", ">>_"),
    (">>", ">>"),
    ("⟩", ">>"),
    ("!", "!"),
    ("->", "->"),
    ("→", "->"),
    ("<-", "<-"),
    ("←", "<-"),
    ("|->", "|->"),
    ("↦", "|->"),
];

/// The tokens from the first `---- MODULE` in `src`, `None` if there is none. Text before it is
/// ignored. The last token is [`Tok::End`], or [`Tok::Bad`] where the text stops to be TLA+.
pub(crate) fn lex(src: &str) -> Option<Vec<Token>> {
    let mut lexer = Lexer {
        src,
        at: 0,
        column: 1,
        split: 0,
        config: false,
    };
    while begin(lexer.rest()).is_none() {
        // A module can only start at the first of several dashes.
        for _ in 0..run(lexer.rest(), |c| c == '-').max(1) {
            lexer.skip()?;
        }
    }
    let mut tokens = lexer.tokens();
    mark_definitions(&mut tokens);
    pair_angles(src, &mut tokens);
    Some(tokens)
}

/// The tokens of a `.cfg` file, which has no module around them. The last one is as in [`lex`].
pub(crate) fn lex_config(src: &str) -> Vec<Token> {
    let mut lexer = Lexer {
        src,
        at: 0,
        column: 1,
        split: 0,
        config: true,
    };
    lexer.tokens()
}

/// The length of `---- MODULE` at the start of `text`.
fn begin(text: &str) -> Option<usize> {
    let dashes = run(text, |c| c == '-');
    if dashes < 4 {
        return None;
    }
    let spaces = run(&text[dashes..], |c| c == ' ');
    let word = dashes + spaces;
    let found = text[word..].starts_with("MODULE");
    found.then_some(word + "MODULE".len())
}

/// How many bytes at the start of `text` hold only characters that `keep` accepts.
fn run(text: &str, keep: impl Fn(char) -> bool) -> usize {
    text.find(|c| !keep(c)).unwrap_or(text.len())
}

struct Lexer<'a> {
    src: &'a str,
    at: usize,
    column: u32,
    /// Up to here stands text such as `1_2_3`, which is no name and splits into numbers and `_`.
    split: usize,
    /// This is a `.cfg` file, where strings have no `\n` and the like.
    config: bool,
}

impl<'a> Lexer<'a> {
    fn rest(&self) -> &'a str {
        &self.src[self.at..]
    }

    /// Moves over one character and counts the column.
    fn skip(&mut self) -> Option<char> {
        let c = self.rest().chars().next()?;
        self.at += c.len_utf8();
        match c {
            // A carriage return ends a line also when it stands alone.
            '\n' | '\r' => self.column = 1,
            // A tab ends at a multiple of 8, so the next character is one after it.
            '\t' => self.column = (self.column - 1) / 8 * 8 + 9,
            _ => self.column += c.len_utf16() as u32,
        }
        Some(c)
    }

    /// All tokens from here on.
    fn tokens(&mut self) -> Vec<Token> {
        let mut tokens = Vec::new();
        loop {
            let trivia = self.trivia();
            let (start, column) = (self.at, self.column);
            let (tok, len) = match trivia {
                Err(bad) => (Tok::Bad(bad), 0),
                Ok(()) => self.token(),
            };
            while self.at < start + len {
                self.skip();
            }
            let last = matches!(tok, Tok::Bad(_) | Tok::End);
            tokens.push(Token {
                tok,
                span: Span::new(start, start + len),
                column,
                defines: false,
                closed: None,
            });
            if last {
                return tokens;
            }
        }
    }

    /// Moves over spaces and comments.
    fn trivia(&mut self) -> Result<(), Diagnostic> {
        loop {
            let rest = self.rest();
            if rest.starts_with("\\*") {
                let len = run(rest, |c| c != '\n' && c != '\r');
                let end = self.at + len;
                while self.at < end {
                    self.skip();
                }
            } else if rest.starts_with("(*") {
                self.comment()?;
            } else if rest.starts_with([' ', '\t', '\n', '\r']) {
                self.skip();
            } else {
                return Ok(());
            }
        }
    }

    /// Moves over a comment `(* … *)`, which may hold others.
    fn comment(&mut self) -> Result<(), Diagnostic> {
        let start = self.at;
        let mut depth = 0;
        loop {
            let rest = self.rest();
            let step = if rest.starts_with("(*") {
                depth += 1;
                2
            } else if rest.starts_with("*)") {
                depth -= 1;
                2
            } else {
                1
            };
            for _ in 0..step {
                if self.skip().is_none() {
                    return Err(Diagnostic::error(
                        Span::new(start, start + 2),
                        "this comment does not end",
                    )
                    .with_help("end it with `*)`"));
                }
            }
            if depth == 0 {
                return Ok(());
            }
        }
    }

    /// The token here and its length.
    fn token(&mut self) -> (Tok, usize) {
        let rest = self.rest();
        let Some(first) = rest.chars().next() else {
            return (Tok::End, 0);
        };
        if let Some(len) = begin(rest) {
            return (Tok::Begin, len);
        }
        for (sign, word) in [('-', "----"), ('=', "====")] {
            let len = run(rest, |c| c == sign);
            if len >= 4 {
                return (Tok::Word(word), len);
            }
        }
        if first == '"' {
            return self.string();
        }
        if first.is_ascii_alphanumeric() || first == '_' {
            return self.word();
        }
        if first == '@' && !rest.starts_with("@@") || matches!(first, 'ℕ' | 'ℤ' | 'ℝ') {
            return (Tok::Name, first.len_utf8());
        }
        step(rest)
            .or_else(|| based_number(rest))
            .or_else(|| sign(rest))
            .unwrap_or_else(|| {
                let span = Span::new(self.at, self.at + first.len_utf8());
                let bad = Diagnostic::error(span, format!("TLA+ has no sign `{}`", shown(first)));
                (Tok::Bad(bad), 0)
            })
    }

    /// A name, a reserved word or a number.
    fn word(&mut self) -> (Tok, usize) {
        let rest = self.rest();
        for sign in ["WF_", "SF_"] {
            if rest.starts_with(sign) {
                return (Tok::Word(sign), sign.len());
            }
        }
        if self.at >= self.split {
            let len = run(rest, |c| c.is_ascii_alphanumeric() || c == '_');
            let text = &rest[..len];
            if let Some((_, word)) = WORDS.iter().find(|(form, _)| *form == text) {
                return (Tok::Word(word), len);
            }
            if text.contains(|c: char| c.is_ascii_alphabetic()) {
                return match ops::find(text) {
                    Some(op) => (Tok::Op(op), len),
                    None => (Tok::Name, len),
                };
            }
            self.split = self.at + len;
        }
        match run(rest, |c| c.is_ascii_digit()) {
            0 => (Tok::Word("_"), 1),
            digits => (Tok::Number, digits),
        }
    }

    fn string(&self) -> (Tok, usize) {
        let mut text = String::new();
        let mut chars = self.rest().char_indices().skip(1);
        let bad = |span, message: &str| (Tok::Bad(Diagnostic::error(span, message)), 0);
        while let Some((at, c)) = chars.next() {
            match c {
                '"' => return (Tok::Text(text), at + 1),
                '\n' | '\r' => break,
                '\\' if self.config => {
                    let start = self.at + at;
                    let message = "a string in this file cannot have a `\\`";
                    return bad(Span::new(start, start + 1), message);
                }
                '\\' => match chars.next() {
                    Some((_, 'n')) => text.push('\n'),
                    Some((_, 't')) => text.push('\t'),
                    Some((_, 'r')) => text.push('\r'),
                    Some((_, 'f')) => text.push('\u{c}'),
                    Some((_, c @ ('\\' | '"'))) => text.push(c),
                    _ => {
                        let start = self.at + at;
                        return bad(
                            Span::new(start, start + 1),
                            r#"after `\`, a string allows only `n`, `t`, `r`, `f`, `\` and `"`"#,
                        );
                    }
                },
                _ => text.push(c),
            }
        }
        bad(
            Span::new(self.at, self.at + 1),
            "this string does not end on its line",
        )
    }
}

/// How a character that is not allowed appears in a message.
fn shown(c: char) -> String {
    if c.is_control() || c.is_whitespace() || c == '\u{feff}' {
        format!("U+{:04X}", u32::from(c))
    } else {
        c.to_string()
    }
}

/// `<1>`, `<1>2`, `<1>2.`, `<*>`, `<+>a`.
fn step(rest: &str) -> Option<(Tok, usize)> {
    let inner = rest.strip_prefix('<')?;
    let digits = run(inner, |c| c.is_ascii_digit());
    let (level, len) = match inner.chars().next()? {
        '*' => (Level::Same, 1),
        '+' => (Level::Deeper, 1),
        _ if digits > 0 => {
            // A level beyond any real proof counts as the deepest.
            let level = inner[..digits].parse().unwrap_or(u32::MAX);
            (Level::Number(level), digits)
        }
        _ => return None,
    };
    let after = inner[len..].strip_prefix('>')?;
    let dots = |text: &str| run(text, |c| c == '.');
    if after.starts_with(['*', '-']) {
        let step = Step {
            level,
            named: false,
        };
        return Some((Tok::Step(step), len + 3 + dots(&after[1..])));
    }
    let name = run(after, |c| c.is_ascii_alphanumeric() || c == '_');
    let dotted = dots(&after[name..]);
    let named = name > 0 && dotted == 0;
    Some((Tok::Step(Step { level, named }), len + 2 + name + dotted))
}

/// `\b101`, `\o17`, `\hFF`.
fn based_number(rest: &str) -> Option<(Tok, usize)> {
    let mut chars = rest.strip_prefix('\\')?.chars();
    let base = match chars.next()? {
        'b' | 'B' => 2,
        'o' | 'O' => 8,
        'h' | 'H' => 16,
        _ => return None,
    };
    let digits = run(chars.as_str(), |c| c.is_digit(base));
    (digits > 0).then_some((Tok::Number, 2 + digits))
}

/// The longest sign at the start of `rest`.
fn sign(rest: &str) -> Option<(Tok, usize)> {
    let words = SIGNS.iter().map(|(form, _)| *form);
    let names = ops::OPS.iter().map(|op| op.name);
    let aliases = ops::ALIASES.iter().map(|(form, _)| *form);
    let form = words
        .chain(names)
        .chain(aliases)
        .filter(|form| rest.starts_with(form))
        .max_by_key(|form| form.len())?;
    let tok = match SIGNS.iter().find(|(sign, _)| *sign == form) {
        Some((_, word)) => Tok::Word(word),
        None => Tok::Op(ops::find(form)?),
    };
    Some((tok, form.len()))
}

/// Finds where each definition starts, by going back from its `==`. An expression has no sign
/// at its end, so the next definition has to end it: `CASE a -> b [] c == 1` has one arm.
fn mark_definitions(tokens: &mut [Token]) {
    // The brackets that are open here, and where the last closed one was opened.
    let (mut open, mut opened) = (Vec::new(), None);
    for at in 1..tokens.len() {
        match tokens[at].tok {
            Tok::Word("(" | "[") => open.push(at),
            Tok::Word(")" | "]") => opened = open.pop(),
            _ => {}
        }
        if tokens[at].tok != Tok::Word("==") {
            continue;
        }
        let start = definition_start(tokens, at, opened);
        // `ASSUME name == …` is no definition.
        let before = start.checked_sub(1).map(|before| &tokens[before].tok);
        let named = matches!(before, Some(Tok::Word("ASSUME" | "AXIOM" | "THEOREM")));
        // After anything else, such as `1 ==`, the `==` is a mistake, and not what ends here.
        let begins = matches!(tokens[start].tok, Tok::Name | Tok::Op(_));
        tokens[start].defines = begins && !named;
    }
}

/// Finds the `>>` of each `<<`. As in SANY, `>>_` closes nothing here, and the `<<` of `a!<<`
/// counts, so some have none. Names that are bound cannot hold `@`.
fn pair_angles(src: &str, tokens: &mut [Token]) {
    // The `<<` that are open here, and whether an `@` follows them.
    let mut open: Vec<(usize, bool)> = Vec::new();
    for at in 0..tokens.len() {
        match &tokens[at].tok {
            Tok::Word("<<") => open.push((at, false)),
            Tok::Word(">>") => {
                let Some((start, old)) = open.pop() else {
                    continue;
                };
                tokens[start].closed = (!old).then_some(at);
                if let Some((_, around)) = open.last_mut() {
                    *around |= old;
                }
            }
            Tok::Name if &src[tokens[at].span.range()] == "@" => {
                if let Some((_, old)) = open.last_mut() {
                    *old = true;
                }
            }
            _ => {}
        }
    }
}

/// `opened` is where the last bracket before `equals` was opened.
fn definition_start(tokens: &[Token], equals: usize, opened: Option<usize>) -> usize {
    let is_name = |at: usize| tokens[at].tok == Tok::Name;
    let op = |at: usize| match tokens[at].tok {
        Tok::Op(op) => Some(op.fix),
        _ => None,
    };
    let last = equals - 1;
    match &tokens[last].tok {
        Tok::Word(")" | "]") => match opened {
            Some(at) if is_name(at - 1) => at - 1,
            _ => last,
        },
        Tok::Name => match op(last - 1) {
            Some(Fix::Infix) if is_name(last - 2) => last - 2,
            // In `WITH + <- ~ x == 1` the `~` belongs to the substitution.
            Some(Fix::Prefix) if tokens[last - 2].tok != Tok::Word("<-") => last - 1,
            _ => last,
        },
        Tok::Op(_) => last - 1,
        _ => last,
    }
}
