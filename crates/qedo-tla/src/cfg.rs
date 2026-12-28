//! Reads the `.cfg` file of a model, which says what its constants are and what TLC checks.

use crate::ast::Name;
use crate::lexer::{lex_config, Tok, Token};
use crate::ops;
use qedo_core::diagnostic::Diagnostic;
use qedo_core::span::Span;
use std::collections::hash_map::{Entry, HashMap};
use std::collections::BTreeSet;

type Result<T> = std::result::Result<T, Diagnostic>;

#[derive(Clone, Debug, Default)]
pub struct Config {
    pub constants: Vec<Assign>,
    pub specification: Option<Name>,
    pub init: Option<Name>,
    pub next: Option<Name>,
    pub view: Option<Name>,
    pub symmetry: Option<Name>,
    pub alias: Option<Name>,
    pub invariants: Vec<Name>,
    pub properties: Vec<Name>,
    pub constraints: Vec<Name>,
    pub action_constraints: Vec<Name>,
    pub postconditions: Vec<Name>,
    /// `None` if the file does not say it. TLC then looks for deadlocks.
    pub check_deadlock: Option<bool>,
}

/// What one line under `CONSTANTS` says about a name.
#[derive(Clone, Debug)]
pub struct Assign {
    /// The name. `I!K` is one name.
    pub name: Name,
    /// The arguments in `F(1, 2) = 3`, else empty.
    pub args: Vec<Value>,
    /// `M` in `N = [M] 3` and `N <- [M] D`: this is about the `N` of that module.
    pub module: Option<Name>,
    pub to: To,
    /// The whole line.
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum To {
    /// `N = 3`
    Value(Value),
    /// `N <- D`
    Definition(Name),
}

/// A value as it is written. Two sets are the same value if they are equal once [`Value::sorted`].
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Value {
    Bool(bool),
    Int(i32),
    String(String),
    /// A name that stands for nothing but itself, such as `p1` in `Phil = {p1, p2}`.
    Model(String),
    /// The members in their order in the file, where one may stand twice.
    Set(Vec<Value>),
}

/// The words that start a part of the file. TLC has several forms for most lists.
const KEYWORDS: &[(&str, Part)] = &[
    ("CONSTANT", Part::Constants),
    ("CONSTANTS", Part::Constants),
    ("SPECIFICATION", Part::One(|c| &mut c.specification)),
    ("INIT", Part::One(|c| &mut c.init)),
    ("NEXT", Part::One(|c| &mut c.next)),
    ("VIEW", Part::One(|c| &mut c.view)),
    ("SYMMETRY", Part::One(|c| &mut c.symmetry)),
    ("ALIAS", Part::One(|c| &mut c.alias)),
    ("INVARIANT", Part::List(|c| &mut c.invariants)),
    ("INVARIANTS", Part::List(|c| &mut c.invariants)),
    ("PROPERTY", Part::List(|c| &mut c.properties)),
    ("PROPERTIES", Part::List(|c| &mut c.properties)),
    ("CONSTRAINT", Part::List(|c| &mut c.constraints)),
    ("CONSTRAINTS", Part::List(|c| &mut c.constraints)),
    (
        "ACTION_CONSTRAINT",
        Part::List(|c| &mut c.action_constraints),
    ),
    (
        "ACTION_CONSTRAINTS",
        Part::List(|c| &mut c.action_constraints),
    ),
    ("POSTCONDITION", Part::List(|c| &mut c.postconditions)),
    ("POSTCONDITIONS", Part::List(|c| &mut c.postconditions)),
    ("CHECK_DEADLOCK", Part::Deadlock),
    ("_PERIODIC", Part::Internal),
    ("_RL_REWARD", Part::Internal),
    ("_POSSIBLE", Part::Internal),
];

#[derive(Clone, Copy)]
enum Part {
    Constants,
    One(fn(&mut Config) -> &mut Option<Name>),
    List(fn(&mut Config) -> &mut Vec<Name>),
    Deadlock,
    /// Settings that TLC has for its own developers.
    Internal,
}

/// Sets inside sets, so that nothing that walks a value runs out of stack.
const MAX_DEPTH: usize = 60;

pub fn parse(src: &str) -> Result<Config> {
    let mut parser = Parser {
        src,
        tokens: lex_config(src),
        at: 0,
        assigned: HashMap::new(),
    };
    let mut config = Config::default();
    while *parser.tok() != Tok::End {
        parser.part(&mut config)?;
    }
    Ok(config)
}

struct Parser<'a> {
    src: &'a str,
    tokens: Vec<Token>,
    at: usize,
    /// What the file has said so far about each name (of a module).
    assigned: HashMap<(String, Option<String>), Assigned>,
}

enum Assigned {
    Whole,
    /// `F(1) = …`: the arguments that have a value, and how many `F` takes.
    Table(usize, BTreeSet<Vec<Value>>),
}

impl Parser<'_> {
    fn token(&self) -> &Token {
        // Nothing moves past the last token.
        &self.tokens[self.at]
    }

    fn tok(&self) -> &Tok {
        &self.token().tok
    }

    fn span(&self) -> Span {
        self.token().span
    }

    fn text(&self) -> &str {
        &self.src[self.span().range()]
    }

    fn since(&self, start: Span) -> Span {
        start.to(self.tokens[self.at.max(1) - 1].span)
    }

    fn eat(&mut self, word: &str) -> bool {
        let found = matches!(self.tok(), Tok::Word(w) if *w == word);
        self.at += usize::from(found);
        found
    }

    fn expected(&self, what: &str) -> Diagnostic {
        let message = match self.tok() {
            Tok::Bad(bad) => return bad.clone(),
            Tok::End => format!("expected {what}, but the file ends here"),
            _ => format!("expected {what}, found `{}`", self.text()),
        };
        let mut error = Diagnostic::error(self.span(), message);
        if self.is_comment(self.span()) {
            error.help = Some(COMMENT.to_string());
        } else if self.keyword(0).is_some() {
            error.help = Some(format!("`{}` is a keyword of this file", self.text()));
        }
        error
    }

    /// Whether the sign at `span` starts a comment or a line between two parts elsewhere.
    fn is_comment(&self, span: Span) -> bool {
        let text = &self.src[span.range()];
        let line = self.src[..span.range().start].rsplit('\n').next();
        matches!(text, "#" | "//" | "--" | "%%")
            // Elsewhere, `7 % 2` is a formula.
            || text == "%" && line.is_some_and(|before| before.trim().is_empty())
            || text.starts_with("----")
            || text.starts_with("====")
            || self.src[span.range().start..].starts_with("/*")
    }

    /// The error where a name or a keyword has to stand, with `help` if the sign here gives no
    /// better idea of the mistake.
    fn expected_name(&self, what: &str, help: Option<&str>) -> Diagnostic {
        let mut error = self.expected(what);
        if error.help.is_none() {
            error.help = match self.tok() {
                Tok::Bad(_) | Tok::End => None,
                Tok::Word(",") => Some("this file has no commas between its entries".to_string()),
                _ => help.map(str::to_string),
            };
        }
        error
    }

    /// The part that starts at the token `ahead` of the next one.
    fn keyword(&self, ahead: usize) -> Option<Part> {
        let token = self.tokens.get(self.at + ahead)?;
        let text = &self.src[token.span.range()];
        let found = KEYWORDS.iter().find(|(word, _)| *word == text);
        found.map(|(_, part)| *part)
    }

    fn part(&mut self, config: &mut Config) -> Result<()> {
        let Some(part) = self.keyword(0) else {
            return Err(self.no_keyword());
        };
        let start = self.span();
        let word = self.text().to_string();
        self.at += 1;
        let twice = || Diagnostic::error(start, format!("`{word}` may stand only once in a file"));
        match part {
            Part::One(field) => {
                let name = self.only_definition(&word)?;
                if field(config).replace(name).is_some() {
                    return Err(twice());
                }
            }
            Part::List(field) => {
                while *self.tok() != Tok::End && self.keyword(0).is_none() {
                    field(config).push(self.definition(&format!("a name after `{word}`"))?);
                }
            }
            Part::Deadlock => {
                let on = match self.text() {
                    "TRUE" => true,
                    "FALSE" => false,
                    _ => return Err(self.expected("`TRUE` or `FALSE` after `CHECK_DEADLOCK`")),
                };
                self.at += 1;
                if config.check_deadlock.replace(on).is_some() {
                    return Err(twice());
                }
            }
            Part::Constants => {
                while *self.tok() != Tok::End && self.keyword(0).is_none() {
                    let assign = self.assign(config.constants.last())?;
                    self.once(&assign)?;
                    config.constants.push(assign);
                }
            }
            Part::Internal => {
                let message = format!("Qedo does not support `{word}`");
                return Err(Diagnostic::error(start, message));
            }
        }
        Ok(())
    }

    /// The error where a part of the file has to start.
    fn no_keyword(&self) -> Diagnostic {
        let what = "a keyword such as `CONSTANTS` or `INVARIANTS`";
        if *self.tok() != Tok::Name {
            return self.expected_name(what, Some(FORMULA));
        }
        if let Some(help) = needs_capitals(self.text()) {
            return self.expected_name(what, Some(&help));
        }
        let help = if self.at == 0 {
            "this file says what to check: `SPECIFICATION`, or `INIT` and `NEXT`, then `CONSTANTS`, `INVARIANTS` and `PROPERTIES`"
        } else {
            "the part before this takes one name only, so here the next one has to start"
        };
        self.expected_name(what, Some(help))
    }

    fn is(&self, word: &str) -> bool {
        matches!(self.tok(), Tok::Word(w) if *w == word)
    }

    /// The one name after `word`. A definition may be called `INIT` or `NEXT`, as in
    /// `INIT INIT NEXT NEXT`, but in `INIT NEXT Next` the first name is missing.
    fn only_definition(&mut self, word: &str) -> Result<Name> {
        let what = format!("a name after `{word}`");
        if self.keyword(0).is_some() {
            let next = self.tokens.get(self.at + 1).map(|next| &next.tok);
            if self.keyword(1).is_none() && next != Some(&Tok::End) {
                return Err(self.expected(&what));
            }
        }
        self.definition(&what)
    }

    /// The name of a definition that TLC computes or checks. TLC also takes signs here, and says
    /// later that nothing has such a name.
    fn definition(&mut self, what: &str) -> Result<Name> {
        if matches!(self.tok(), Tok::Op(_)) {
            return Err(self.expected_name(what, Some(FORMULA)));
        }
        let name = self.name(what, Some(FORMULA))?;
        self.no_bang(&name)?;
        Ok(name)
    }

    /// Refuses `I!Inv`, which TLC reads as three names.
    fn no_bang(&self, name: &Name) -> Result<()> {
        if !self.is("!") {
            return Ok(());
        }
        let message = "a name with `!` cannot stand here";
        let mut end = self.at;
        let is_name = |at: usize| self.tokens.get(at).is_some_and(|t| t.tok == Tok::Name);
        while self.tokens[end].tok == Tok::Word("!") && is_name(end + 1) {
            end += 2;
        }
        let error = Diagnostic::error(self.span(), message);
        if end == self.at {
            return Err(error);
        }
        let last = self.tokens[end - 1].span;
        let all = &self.src[name.span.to(last).range()];
        let last = &self.src[last.range()];
        Err(error.with_help(format!(
            "write a definition such as `{last} == {all}` in the module, and `{last}` here"
        )))
    }

    /// TLC takes any sign as a name. Here it has to be a name or an operator that a module can
    /// define, and that TLC finds: it knows each operator by one spelling only.
    fn name(&mut self, what: &str, help: Option<&str>) -> Result<Name> {
        let text = self.text();
        match self.tok() {
            Tok::Name if text.is_ascii() && !matches!(text, "@" | "TRUE" | "FALSE") => {}
            Tok::Op(op) if op.name == "=" => return Err(self.expected_name(what, help)),
            Tok::Op(op) if ops::of_language(op) => {
                let message = format!("`{text}` belongs to TLA+ itself and is no definition");
                let mut error = Diagnostic::error(self.span(), message);
                error.help = self.is_comment(self.span()).then(|| COMMENT.to_string());
                return Err(error);
            }
            Tok::Op(op) => {
                let known = match op.name {
                    "<=" => "\\leq",
                    ">=" => "\\geq",
                    name => name,
                };
                if text != known {
                    let message = format!("TLC knows this operator only as `{known}` here");
                    return Err(Diagnostic::error(self.span(), message));
                }
            }
            _ => return Err(self.expected_name(what, help)),
        }
        let name = Name {
            text: match self.tok() {
                Tok::Op(op) => op.name.to_string(),
                _ => text.to_string(),
            },
            span: self.span(),
        };
        self.at += 1;
        Ok(name)
    }

    /// `N = 3`, `F(1) = 2`, `N <- D`, `I!N <- D`, `N = [M] 3` or `N <- [M] D`, after `previous`.
    fn assign(&mut self, previous: Option<&Assign>) -> Result<Assign> {
        let mut name = self.assigned_name(previous)?;
        while self.eat("!") {
            let part = self.name("a name after `!`", None)?;
            name.text += "!";
            name.text += &part.text;
            name.span = name.span.to(part.span);
        }
        let mut args = Vec::new();
        if self.eat("(") {
            loop {
                args.push(self.value(1)?);
                if !self.eat(",") {
                    break;
                }
            }
            if !self.eat(")") {
                return Err(self.unfinished("`,` or `)` after an argument"));
            }
        }
        // Not `←`, which TLC does not take here.
        let (module, to) = if self.text() == "<-" && args.is_empty() {
            self.at += 1;
            (self.module()?, To::Definition(self.replacement(&name)?))
        } else if self.is_equals() {
            self.at += 1;
            (self.module()?, To::Value(self.value(0)?))
        } else {
            let signs = if args.is_empty() {
                "`=` or `<-`"
            } else {
                "`=`"
            };
            let error = self.expected(&format!("{signs} after `{}`", name.text));
            return Err(if self.is("==") {
                error.with_help("in this file, a single `=` gives a value")
            } else if let Some(help) = needs_capitals(&name.text) {
                error.with_help(help)
            } else {
                error
            });
        };
        Ok(Assign {
            span: self.since(name.span),
            name,
            args,
            module,
            to,
        })
    }

    /// The name at the start of an entry. Also finds text that goes on after the last entry.
    fn assigned_name(&mut self, previous: Option<&Assign>) -> Result<Name> {
        let what = "the name of a constant";
        if let Some(previous) = previous.filter(|_| self.is("<-") || self.is_equals()) {
            // `N =` at the end of a line, and `M = 4` on the next one.
            let before = &previous.name.text;
            if let To::Value(Value::Model(text)) | To::Definition(Name { text, .. }) = &previous.to
            {
                let message = format!("`{text}` is already what `{before}` gets");
                let help = format!("if `{text}` starts an entry, `{before}` has no value");
                return Err(Diagnostic::error(self.span(), message).with_help(help));
            }
        }
        // `N = 1 .. 3`
        let help = previous.map(|_| NO_FORMULA);
        if matches!(self.tok(), Tok::Op(_)) && !self.starts_entry(0) {
            return Err(self.expected_name(what, help));
        }
        self.name(what, help)
    }

    /// Whether the token `ahead` of the next one is the name at the start of an entry.
    fn starts_entry(&self, ahead: usize) -> bool {
        let rest = &self.tokens[self.at + ahead..];
        if !matches!(rest[0].tok, Tok::Name | Tok::Op(_)) {
            return false;
        }
        let is_equals = |token: &Token| matches!(&token.tok, Tok::Op(op) if op.name == "=");
        match rest.get(1) {
            Some(next) if next.tok == Tok::Word("(") => {
                // `F(1) = 2`, but not `(3)` after a sign.
                let close = rest.iter().position(|token| token.tok == Tok::Word(")"));
                close.is_some_and(|close| rest.get(close + 1).is_some_and(is_equals))
            }
            Some(next) => matches!(next.tok, Tok::Word("!" | "<-")) || is_equals(next),
            None => false,
        }
    }

    /// The definition after `name <-`.
    fn replacement(&mut self, name: &Name) -> Result<Name> {
        let what = "the name of a definition";
        if self.starts_part() {
            return Err(self.expected(what));
        }
        let start = self.at;
        let is_bool = matches!(self.text(), "TRUE" | "FALSE");
        if (is_bool || *self.tok() != Tok::Name) && self.value(0).is_ok() {
            // `N <- 3`, but not `N <- 1 .. 3`, which is no value either.
            let ends = matches!(self.tok(), Tok::End | Tok::Name) || self.keyword(0).is_some();
            self.at = start;
            if ends {
                let help = format!("to give a value, write `{} = …`", name.text);
                return Err(self.expected(what).with_help(help));
            }
        }
        self.at = start;
        let is_sign = matches!(self.tok(), Tok::Op(_));
        if let Some(Tok::Number | Tok::Word(_)) = self.tokens.get(start + 1).map(|next| &next.tok) {
            if is_sign && self.keyword(1).is_none() {
                // `N <- -1`
                return Err(self.expected_name(what, Some(NO_FORMULA)));
            }
        }
        let of_language = matches!(self.tok(), Tok::Op(op) if ops::of_language(op));
        let to = self.name(what, Some(NO_FORMULA)).map_err(|mut error| {
            if of_language {
                // `N <- SUBSET S`
                error.help.get_or_insert(NO_FORMULA.to_string());
            }
            error
        })?;
        self.no_bang(&to)?;
        Ok(to)
    }

    fn is_equals(&self) -> bool {
        matches!(self.tok(), Tok::Op(op) if op.name == "=")
    }

    /// `[M]`, if it stands here.
    fn module(&mut self) -> Result<Option<Name>> {
        if !self.is("[") {
            return Ok(None);
        }
        let closed = self.tokens.get(self.at + 2).map(|token| &token.tok);
        if closed != Some(&Tok::Word("]")) {
            return Err(self.unfinished("a value"));
        }
        self.at += 1;
        let name = self.name("the name of a module", None)?;
        self.at += 1;
        Ok(Some(name))
    }

    /// `depth` is how many brackets are around this value.
    fn value(&mut self, depth: usize) -> Result<Value> {
        let text = self.text();
        let starts_with_letter = text.starts_with(|c: char| c.is_ascii_alphabetic());
        let value = match self.tok() {
            // Inside brackets a keyword can only be a value.
            _ if depth == 0 && self.starts_part() => return Err(self.expected("a value")),
            Tok::Number => Value::Int(self.number()?),
            Tok::Text(string) => Value::String(string.clone()),
            Tok::Word("{") => return self.set(depth),
            Tok::Name if text == "TRUE" => Value::Bool(true),
            Tok::Name if text == "FALSE" => Value::Bool(false),
            Tok::Name if text.is_ascii() && text != "@" => Value::Model(text.to_string()),
            // To TLC, a reserved word is a name here.
            Tok::Word(_) | Tok::Op(_) if starts_with_letter && !self.starts_formula() => {
                Value::Model(text.to_string())
            }
            _ => return Err(self.unfinished("a value")),
        };
        self.at += 1;
        Ok(value)
    }

    /// Whether the token `ahead` of the next one is on the line of the one before it.
    fn same_line(&self, ahead: usize) -> bool {
        let at = self.at + ahead;
        let between = self.tokens[at - 1].span.range().end..self.tokens[at].span.range().start;
        !self.src[between].contains('\n')
    }

    /// Whether the keyword here starts a part, so that the value or name before it is missing.
    /// TLC takes `N = INIT` as a value. So does this, if it stands on one line.
    fn starts_part(&self) -> bool {
        let is_value = || {
            let ends = self.tokens[self.at + 1].tok == Tok::End;
            self.same_line(0) && (ends || self.keyword(1).is_some() || self.starts_entry(1))
        };
        self.keyword(0).is_some() && !is_value()
    }

    /// Whether the reserved word here starts a formula such as `SUBSET S`. TLC refuses the token
    /// after it, but that would be a confusing place for the error.
    fn starts_formula(&self) -> bool {
        let takes_more = match self.tok() {
            Tok::Op(_) => true,
            Tok::Word(word) => {
                ["IF", "CASE", "LET", "CHOOSE", "LAMBDA", "WF_", "SF_"].contains(word)
            }
            _ => false,
        };
        let continues = match &self.tokens[self.at + 1].tok {
            Tok::Name | Tok::Number | Tok::Text(_) | Tok::Word("{" | "(" | "[" | "<<") => true,
            Tok::Word(_) | Tok::Op(_) => self.src[self.tokens[self.at + 1].span.range()]
                .starts_with(|c: char| c.is_ascii_alphabetic()),
            _ => false,
        };
        let ends = self.keyword(1).is_some() || self.starts_entry(1);
        takes_more && continues && self.same_line(1) && !ends
    }

    /// The error inside of a value, which may be meant as a formula.
    fn unfinished(&self, what: &str) -> Diagnostic {
        let mut error = self.expected(what);
        let formula = match self.tok() {
            Tok::Op(_) => true,
            Tok::Word(word) => !matches!(*word, "}" | ")" | "]" | "," | "="),
            _ => false,
        };
        if formula && error.help.is_none() {
            error.help = Some(NO_FORMULA.to_string());
        }
        error
    }

    fn number(&self) -> Result<i32> {
        let text = self.text();
        if text.starts_with('\\') {
            return Err(self
                .expected("a value")
                .with_help("numbers in this file have only the digits `0` to `9`"));
        }
        // The text has only digits, so it can only be too large.
        text.parse().map_err(|_| {
            let message = "this number is too large; the largest in TLC is 2147483647";
            Diagnostic::error(self.span(), message)
        })
    }

    fn set(&mut self, depth: usize) -> Result<Value> {
        if depth == MAX_DEPTH {
            let message = "too many sets inside each other";
            return Err(Diagnostic::error(self.span(), message));
        }
        self.at += 1;
        let mut members = Vec::new();
        if self.eat("}") {
            return Ok(Value::Set(members));
        }
        loop {
            members.push(self.value(depth + 1)?);
            if !self.eat(",") {
                break;
            }
        }
        if !self.eat("}") {
            return Err(self.unfinished("`,` or `}` after a member of a set"));
        }
        Ok(Value::Set(members))
    }

    /// Refuses a name that gets two meanings. TLC takes one of them and says nothing, or fails.
    fn once(&mut self, assign: &Assign) -> Result<()> {
        let name = &assign.name.text;
        let module = assign.module.as_ref().map(|module| module.text.clone());
        let twice = |what: String| Err(Diagnostic::error(assign.span, what));
        let entry = match self.assigned.entry((name.clone(), module)) {
            Entry::Vacant(new) => {
                if assign.args.is_empty() {
                    new.insert(Assigned::Whole);
                    return Ok(());
                }
                new.insert(Assigned::Table(assign.args.len(), BTreeSet::new()))
            }
            Entry::Occupied(old) => old.into_mut(),
        };
        match entry {
            Assigned::Table(count, _) if !assign.args.is_empty() && *count != assign.args.len() => {
                let s = if *count == 1 { "" } else { "s" };
                twice(format!(
                    "an earlier line gives `{name}` {count} argument{s}"
                ))
            }
            Assigned::Table(_, known) if !assign.args.is_empty() => {
                let args = assign.args.iter().map(Value::sorted).collect();
                if known.insert(args) {
                    Ok(())
                } else {
                    twice(format!("`{name}` has a value for these arguments already"))
                }
            }
            _ => twice(format!("this file says already what `{name}` is")),
        }
    }
}

const NO_FORMULA: &str =
    "a value is a number without a sign, a string, `TRUE`, `FALSE`, a name or a set of these; for anything else, write a definition in the module, and here `<-` with its name";

const COMMENT: &str = "a comment starts with `\\*`";

const FORMULA: &str =
    "only names can stand here; write a definition in the module, and its name in this file";

/// What to say about a name that is a keyword in small letters.
fn needs_capitals(name: &str) -> Option<String> {
    let capitals = name.to_ascii_uppercase();
    let known = KEYWORDS.iter().any(|(word, _)| *word == capitals);
    known.then(|| format!("keywords have only capitals: `{capitals}`"))
}

impl Value {
    /// The same value, with each member of a set once and in a fixed order.
    pub fn sorted(&self) -> Value {
        match self {
            Value::Set(members) => {
                let members: BTreeSet<Value> = members.iter().map(Value::sorted).collect();
                Value::Set(members.into_iter().collect())
            }
            other => other.clone(),
        }
    }
}
