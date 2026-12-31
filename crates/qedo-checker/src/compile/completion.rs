//! Complete against a temporary AST with a single cursor identifier. The
//! actual document is never compiled to a state graph for this query.
use super::*;
use qedo_core::{
    lexer::{lex, TokenKind as T},
    LineIndex,
};

#[derive(Default)]
pub(super) struct Probe {
    pos: u32,
    seen: bool,
    owner: String,
    receiver: Ty,
    expected: Ty,
    locals: HashMap<String, Option<Id>>,
}

impl Index {
    pub(super) fn capture(&mut self, cx: &Cx, n: &Ident, receiver: Ty) {
        let Some(p) = self.probe.as_mut().filter(|p| p.pos == n.span.start) else {
            return;
        };
        p.seen = true;
        p.receiver = receiver;
        p.owner = self.owner.clone();
        for scope in &cx.scopes {
            for (name, binding) in scope {
                if let Bind::Local(slot, k) = binding {
                    p.locals.insert(
                        name.clone(),
                        (*k != BindKind::Expired).then_some(self.locals[*slot as usize]),
                    );
                }
            }
        }
    }
    pub(super) fn expect_at(&mut self, e: &Expr, t: Ty) {
        if let Some(p) = self.probe.as_mut().filter(|p| p.pos == e.span.start) {
            p.expected = t;
        }
    }
    fn canonical<'a>(&'a self, mut t: &'a str) -> &'a str {
        for _ in 0..self.aliases.len() {
            let Some(next) = self.aliases.get(t) else {
                break;
            };
            t = next;
        }
        t
    }
}

pub struct Candidate {
    pub name: String,
    pub kind: &'static str,
    pub ty: Ty,
    pub line: usize,
    pub preferred: bool,
}
pub struct Completions {
    pub context: &'static str,
    pub keywords: Vec<&'static str>,
    pub symbols: Vec<Candidate>,
    pub expected: Ty,
}

fn context(parents: &[T], line: &[T]) -> (&'static str, &'static [&'static str]) {
    let first = line.first().copied();
    let last = line.last().copied();
    let parent = parents.last().copied();
    if last == Some(T::Dot) {
        return ("member", &[]);
    }
    if line.is_empty() {
        return match parent {
            None => (
                "top",
                &[
                    "model",
                    "const",
                    "type",
                    "var",
                    "def",
                    "action",
                    "actor",
                    "channel",
                    "expect",
                    "scenario",
                    "monitor",
                    "assume",
                    "done when",
                    "pause when",
                    "fair",
                    "strongly fair",
                    "view",
                    "check",
                    "use",
                ],
            ),
            Some(T::Actor) => (
                "actor",
                &[
                    "var",
                    "def",
                    "action",
                    "process",
                    "on",
                    "timer",
                    "ignore",
                    "defer",
                    "state",
                    "urgent on",
                ],
            ),
            Some(T::Monitor) => ("monitor", &["var", "on", "assert", "pending when"]),
            Some(T::View) => ("view", &["show", "group", "state when"]),
            Some(T::Check) => (
                "check",
                &[
                    "max depth",
                    "max states",
                    "symmetry",
                    "skip orders",
                    "explore only where",
                    "ignore",
                    "ignore all but",
                ],
            ),
            Some(T::Match) => ("case", &["case"]),
            _ if parents.contains(&T::Process) => (
                "process",
                &[
                    "when",
                    "let",
                    "pick",
                    "if",
                    "for",
                    "match",
                    "loop",
                    "then",
                    "assert",
                    "send",
                    "receive",
                    "broadcast",
                    "stop",
                    "fail",
                    "spawn",
                ],
            ),
            _ => (
                "statement",
                &[
                    "when",
                    "let",
                    "pick",
                    "if",
                    "for",
                    "match",
                    "assert",
                    "send",
                    "receive",
                    "broadcast",
                    "fail",
                    "spawn",
                ],
            ),
        };
    }
    if matches!(first, Some(T::Var | T::Channel | T::Action | T::Def))
        && last == Some(T::Colon)
        && !line.contains(&T::Assign)
    {
        return (
            "type",
            &["bool", "int", "map", "partial map", "list", "set"],
        );
    }
    if first == Some(T::Type) && last == Some(T::Assign) {
        return (
            "type",
            &["bool", "int", "map", "partial map", "list", "set"],
        );
    }
    if last == Some(T::On) && matches!(first, Some(T::Send | T::Broadcast))
        || last == Some(T::From) && matches!(first, Some(T::Receive | T::On))
    {
        return ("channel", &[]);
    }
    if last == Some(T::As) && parent == Some(T::View) {
        return (
            "widget",
            &[
                "colours",
                "state colours",
                "chip colours",
                "transition",
                "bars",
                "card",
                "queue",
                "colour",
            ],
        );
    }
    if line.len() == 1 {
        match first {
            Some(
                T::Var
                | T::Type
                | T::Def
                | T::Const
                | T::Action
                | T::Actor
                | T::Channel
                | T::Then
                | T::Let
                | T::Pick
                | T::Model
                | T::Expect
                | T::Scenario
                | T::For
                | T::Monitor,
            ) => return ("name", &[]),
            Some(T::Send | T::Broadcast | T::Receive | T::On | T::Case) => return ("message", &[]),
            _ => {}
        }
    }
    if first == Some(T::Actor) && line.len() == 2 {
        return ("modifier", &["count", "in", "pool", "is"]);
    }
    if first == Some(T::Expect) && last == Some(T::Colon) {
        return (
            "property",
            &[
                "always",
                "possible",
                "eventually",
                "never",
                "conserved",
                "for each",
                "all",
                "some",
                "not",
            ],
        );
    }
    // `ignore all but`
    let words = parent == Some(T::Check) && line == [T::Ident, T::All, T::Ident];
    if !words
        && matches!(
            last,
            Some(T::Ident | T::RParen | T::RBracket | T::True | T::False | T::Int)
        )
    {
        return match first {
            Some(T::Send | T::Broadcast) if !line.contains(&T::On) => ("operator", &["on"]),
            Some(T::Receive | T::On) if !line.contains(&T::From) => ("operator", &["from"]),
            Some(T::For | T::All | T::KwSome) if !line.contains(&T::In) => ("operator", &["in"]),
            Some(T::Pick) if !line.contains(&T::From) => ("operator", &["from"]),
            Some(T::Channel) if line.contains(&T::Colon) => ("operator", &["max"]),
            _ if parent == Some(T::View) => ("operator", &["as"]),
            _ => ("operator", &["and", "or", "implies", "in", "is", "mod"]),
        };
    }
    (
        "expression",
        &[
            "true", "false", "not", "none", "all", "some", "map", "fold", "choose", "enabled",
        ],
    )
}

/// The type that is being written at the end of `line`, if there is one, such as
/// `set of Phil or` in `var x: set of Phil or`. If a bracket is open in it, the
/// part from there on, and whether there is one. Of brackets that are closed,
/// only the last one is left. `text` has the text of each token.
fn type_so_far<'a>(line: &[T], text: &[&'a str]) -> Option<(Vec<(T, &'a str)>, bool)> {
    let after = |is: fn(&T) -> bool| Some(line.iter().rposition(is)? + 1);
    let assigned = line.contains(&T::Assign);
    // `timer` is no keyword.
    let timer = matches!(line, [T::Ident, T::Ident, T::Colon, ..]);
    let start = match line.first()? {
        T::Var | T::Channel | T::Action | T::Def if !assigned => after(|t| *t == T::Colon),
        T::Ident if timer && !assigned => after(|t| *t == T::Colon),
        // Also the type of a field. After `|`, the name of a variant comes.
        T::Type => after(|t| matches!(t, T::Assign | T::Colon)),
        // A union that goes over several lines.
        T::Pipe => after(|t| *t == T::Colon),
        _ => None,
    }?;
    let mut part: Vec<(T, &str)> = vec![];
    // For each open bracket, where it is in `part`.
    let mut open = vec![];
    for (&t, &word) in line.iter().zip(text).skip(start) {
        if opens(&t) {
            // One after a name or number has values or fields in it, as in
            // `0..len(` and `type T = Ping(`.
            let ends = matches!(t, T::LParen)
                && part.last().is_none_or(|(before, word)| {
                    matches!(before, T::Or | T::Of | T::LParen | T::Comma | T::Map) || *word == "to"
                });
            open.push((part.len(), ends));
        } else if closes(&t) {
            // Or this is the end of the parameters or fields.
            part.truncate(open.pop()?.0);
        } else if open.is_empty() && matches!(t, T::Comma | T::Pipe) {
            return None;
        }
        part.push((t, word));
    }
    let types = open.iter().all(|(_, types)| *types);
    let from = open.last().map_or(0, |(at, _)| *at);
    types.then(|| (part.split_off(from), !open.is_empty()))
}

/// The same as [`context`] in a type.
fn type_context(line: &[T], text: &[&str]) -> Option<(&'static str, &'static [&'static str])> {
    let (part, within) = type_so_far(line, text)?;
    // How many of these there are, and how many of the words that belong to them.
    let count = |of: T, word: &str| {
        let words = part.iter().filter(|(_, w)| *w == word).count();
        (part.iter().filter(|(t, _)| *t == of).count(), words)
    };
    let ((lists, limits), (maps, tos)) = (count(T::List, "max"), count(T::Map, "to"));
    let channel = line[0] == T::Channel && !within;
    let last = (*line.last()?, *text.last()?);
    // The type ends before the capacity of the channel.
    if channel && limits > lists && last.1 != "max" {
        return None;
    }
    Some(match last {
        (T::Or, _) => (
            "type",
            &["bool", "int", "map", "partial map", "list", "set", "none"],
        ),
        (T::Colon | T::Of | T::LParen | T::Comma, _) | (T::Ident, "to") => (
            "type",
            &["bool", "int", "map", "partial map", "list", "set"],
        ),
        (T::Ident, "max") => ("expression", &[]),
        (T::Ident, "partial") => ("operator", &["map"]),
        (T::Ident | T::Int | T::RParen | T::KwNone, _) => {
            // The key of a map ends before anything around the map goes on.
            let key = maps > tos;
            let mut nearest = part.iter().rev().map(|(t, _)| *t);
            let in_list = nearest.find(|t| matches!(t, T::List | T::Map)) == Some(T::List);
            let max = lists > limits && (in_list || !key) || channel && !key;
            match (max, key) {
                (true, true) => ("operator", &["or", "to", "max"]),
                (true, false) => ("operator", &["or", "max"]),
                (false, true) => ("operator", &["or", "to"]),
                (false, false) => ("operator", &["or"]),
            }
        }
        _ => return None,
    })
}

/// Where the cursor is in a line that starts with `fair`.
enum Place<'a> {
    /// Before the `:` of this `for each` or `some`.
    Header(&'a [T]),
    /// In `[…]` or in the brackets after an action, or in a condition. This is
    /// the part from the bracket or the `when` on.
    Value(&'a [T]),
    /// Where the actions are. `or` if there is one before, in these brackets.
    Steps { or: bool },
}

fn opens(t: &T) -> bool {
    matches!(t, T::LParen | T::LBracket | T::LBrace)
}

fn closes(t: &T) -> bool {
    matches!(t, T::RParen | T::RBracket | T::RBrace)
}

/// How many brackets `line` opens and does not close.
fn left_open(line: &[T]) -> usize {
    let opened = line.iter().filter(|t| opens(t)).count();
    opened.saturating_sub(line.iter().filter(|t| closes(t)).count())
}

/// What comes after the `for each x in S:` or `some x in S:` that `line` starts
/// with, if its `:` is there.
fn after_header(line: &[T]) -> Option<&[T]> {
    // What is still open: brackets, and what waits for its `:`. In a `where`,
    // that can also be an `all x in S`. The `:` of `(count x in S: …)` closes
    // nothing here.
    let mut open: Vec<&T> = vec![];
    let mut left = line.iter();
    while let Some(t) = left.next() {
        match t {
            T::For | T::All | T::KwSome => open.push(t),
            t if opens(t) => open.push(t),
            T::Colon => drop(open.pop_if(|t| !opens(t))),
            t if closes(t) => {
                let at = open.iter().rposition(|t| opens(t));
                open.truncate(at.unwrap_or(0));
            }
            _ => {}
        }
        if open.is_empty() {
            return Some(left.as_slice());
        }
    }
    None
}

/// Where the first bracket in `line` is that nothing in it opens.
fn end(line: &[T]) -> Option<usize> {
    let mut depth = 0;
    line.iter().position(|t| {
        depth += i32::from(opens(t)) - i32::from(closes(t));
        depth < 0
    })
}

/// Whether an `or` can come next in this condition: in brackets, or in what an
/// `all x in S:` says.
fn takes_or(condition: &[T]) -> bool {
    let mut open = 0;
    let far = condition.iter().any(|t| {
        open += i32::from(opens(t)) - i32::from(closes(t));
        open == 0 && matches!(t, T::All | T::KwSome)
    });
    far || open > 0
}

fn place(line: &[T]) -> Place<'_> {
    let mut at = 0;
    // Whether there is an `or`, in each bracket around the cursor.
    let mut ors = vec![false];
    while let Some(t) = line.get(at) {
        let rest = &line[at..];
        let called = at > 0 && matches!(line[at - 1], T::Ident | T::RBracket);
        at += match t {
            T::For | T::KwSome => match after_header(rest) {
                Some(after) => {
                    // An `or` before it is over: it reaches as far as it can.
                    ors.pop();
                    ors.push(false);
                    rest.len() - after.len()
                }
                None => return Place::Header(rest),
            },
            T::When => match end(&rest[1..]) {
                Some(length) => length + 1,
                None => return Place::Value(rest),
            },
            T::LBracket | T::LBrace | T::LParen if called || *t != T::LParen => {
                match end(&rest[1..]) {
                    Some(length) => length + 2,
                    None => return Place::Value(rest),
                }
            }
            T::LParen => {
                ors.push(false);
                1
            }
            T::RParen => {
                ors.truncate((ors.len() - 1).max(1));
                1
            }
            T::Or => {
                ors.pop();
                ors.push(true);
                1
            }
            _ => 1,
        };
    }
    Place::Steps {
        or: ors.last() == Some(&true),
    }
}

/// The same as [`context`] in a line that starts with `fair`.
fn fair_context(line: &[T]) -> (&'static str, &'static [&'static str]) {
    let or = match place(line) {
        Place::Header(part) => {
            return match part {
                [_] | [T::For, _] => ("name", &[]),
                [.., T::Comma] if !part.contains(&T::In) => ("name", &[]),
                _ => context(&[], part),
            }
        }
        // Not as a statement.
        Place::Value(part) => return context(&[], &[&[T::Assign], &part[1..]].concat()),
        Place::Steps { or } => or,
    };
    match line {
        [] => ("operator", &["fair"]),
        [_] => ("operator", &["for each"]),
        [.., T::Colon | T::Or] | [.., T::Colon | T::Or | T::LParen, T::LParen] => {
            ("fair", &["some"])
        }
        // It would not be clear what it is about.
        [.., T::Ident | T::RParen | T::RBracket] if or => ("operator", &["or"]),
        [.., T::Ident | T::RParen | T::RBracket] => ("operator", &["or", "when"]),
        _ => context(&[], line),
    }
}

// The lexer supplies logical lines (including multiline parentheses) and
// indentation. A marker swallowed by a string or comment has no token.
pub fn complete(src: &str, from: usize, to: usize) -> Option<Completions> {
    const HOLE: &str = "__qedo_cursor";
    let before = src.get(..from)?;
    let after = src.get(to..)?;
    if to < from {
        return None;
    }
    let (tokens, _) = lex(&format!("{before}{HOLE}"));
    let mut parents = Vec::new();
    let (mut line, mut text) = (Vec::new(), Vec::new());
    let mut prior = T::Eof;
    let mut closes = Vec::new();
    let mut branch = false;
    let mut found = false;
    let mut head = from;
    // The lines that the current block belongs to, and where the first starts.
    let (mut above, mut above_head) = (Vec::<Vec<T>>::new(), from);
    let mut last = vec![];
    for token in tokens {
        if token.span.start as usize == from && token.kind == T::Ident {
            found = true;
            break;
        }
        match token.kind {
            T::Indent => {
                if parents.is_empty() {
                    above_head = head;
                }
                above.push(std::mem::take(&mut last));
                parents.push(prior);
            }
            T::Dedent => {
                above.pop();
                branch = matches!(parents.pop(), Some(T::If | T::Elif));
            }
            T::Newline => {
                prior = line.first().copied().unwrap_or(T::Eof);
                last = std::mem::take(&mut line);
                text.clear();
            }
            t => {
                if line.is_empty() {
                    head = token.span.start as usize;
                }
                match t {
                    T::LParen => closes.push(')'),
                    T::LBracket => closes.push(']'),
                    T::LBrace => closes.push('}'),
                    T::RParen | T::RBracket | T::RBrace => {
                        closes.pop();
                    }
                    _ => {}
                }
                line.push(t);
                // An open string also has the added word in it.
                let written = token.span.start as usize..token.span.end as usize;
                text.push(before.get(written).unwrap_or_default());
            }
        }
    }
    if !found {
        return None;
    }
    // The first value of a variable can only use the variables above it.
    let first = line.first() == Some(&T::Var) && line.contains(&T::Assign);
    // The actions of a `fair` line can also be in a block below it.
    let start = if above.is_empty() { head } else { above_head };
    let mut whole = above.concat();
    whole.extend(&line);
    let words = before[start..].split(|c: char| !(c.is_alphanumeric() || c == '_'));
    let mut words = words.filter(|word| !word.is_empty());
    let word = words.next();
    let strongly = word == Some("strongly");
    let fair = !whole.is_empty() && (strongly || word == Some("fair"));
    let words_of_fair = &whole[usize::from(strongly).min(whole.len())..];
    let place = place(words_of_fair);
    // How many brackets are open in a header like `some x in S`, whose `:` is not there yet.
    let header = match place {
        Place::Header(part) => Some(left_open(part)),
        _ => None,
    };
    let steps = fair && matches!(place, Place::Steps { .. });
    let (mode, words) = match fair {
        true => fair_context(words_of_fair),
        false => type_context(&line, &text).unwrap_or_else(|| context(&parents, &line)),
    };
    let mut words = words.to_vec();
    if let (true, Place::Value(part)) = (fair, &place) {
        let or = part[0] != T::When || takes_or(&part[1..]);
        words.retain(|word| *word != "enabled" && (or || *word != "or"));
    }
    let mut result = Completions {
        context: mode,
        keywords: words,
        symbols: vec![],
        expected: None,
    };
    if branch && matches!(mode, "statement" | "process") {
        result.keywords.extend(["elif", "else"]);
    }
    if matches!(
        mode,
        "name" | "operator" | "modifier" | "widget" | "actor" | "monitor" | "top"
    ) {
        return Some(result);
    }
    let statement = matches!(mode, "process" | "statement");
    let replacement = if statement {
        "assert "
    } else if mode == "view" {
        "show placeholder = "
    } else {
        ""
    };
    let insert_at = if mode == "member"
        && !fair
        && line.first() == Some(&T::Ident)
        && !line.contains(&T::Assign)
    {
        head
    } else {
        from
    };
    let prefix = if insert_at != from {
        if parents.is_empty() {
            "def __probe = "
        } else {
            "assert "
        }
    } else {
        replacement
    };
    let start = format!(
        "{}{}{}{HOLE}",
        &before[..insert_at],
        prefix,
        &before[insert_at..]
    );
    let pos = (from + prefix.len()) as u32;
    let parse_at = |s: &str| {
        let parsed = qedo_core::parse(s);
        index(
            s,
            &parsed.model,
            Some(Probe {
                pos,
                ..Probe::default()
            }),
        )
    };
    let mut text = format!("{start}{after}");
    let mut r = parse_at(&text);
    if !r.probe.as_ref()?.seen {
        // Complete a dangling expression or header, retaining later
        // declarations and the original line numbers.
        let suffix = after.find('\n').map_or("", |n| &after[n..]);
        // The `:` comes before the brackets around the header.
        let around = header.map_or(0, |inside| closes.len().saturating_sub(inside));
        let (around, inside) = closes.split_at(around);
        let closing: String = inside.iter().rev().collect();
        let around: String = around.iter().rev().collect();
        let tail = match line.first() {
            _ if fair && header.is_some() => ": __action",
            Some(T::If | T::Elif | T::For) => ": assert true",
            Some(T::Send | T::Broadcast) if !line.contains(&T::On) => " on __channel",
            Some(T::Receive) if !line.contains(&T::From) => " from __channel",
            _ => "",
        };
        text = format!("{start}{closing}{tail}{around}{suffix}");
        r = parse_at(&text);
    }
    let p = r.probe.take()?;
    let lines = LineIndex::new(&text);
    let mut visible: HashMap<&str, Option<Id>> = HashMap::new();
    // Declared in this line or below it.
    let below = |id: Id| r.symbols[id].declaration.start as usize >= head;
    if mode == "member" {
        let Some(t) = p.receiver.as_deref() else {
            return Some(result);
        };
        let owner = r.canonical(t);
        if let Some(fields) = r.fields.get(owner) {
            for (name, t) in fields {
                result.symbols.push(Candidate {
                    name: name.to_owned(),
                    kind: "field",
                    ty: t.clone(),
                    line: r.names.get("").and_then(|g| g.get(owner)).map_or(0, |id| {
                        lines.line_col(&text, r.symbols[*id].declaration.start).0
                    }),
                    preferred: true,
                });
            }
        }
        if let Some(table) = r.names.get(owner) {
            for (name, &id) in table {
                visible.insert(name, Some(id));
            }
            if !steps {
                result.keywords.push("id");
            }
        }
    } else {
        for scope in ["", p.owner.as_str()] {
            if let Some(table) = r.names.get(scope) {
                for (name, &id) in table {
                    // In a monitor it still means the thing outside.
                    let outside = first && below(id) && scope.starts_with('#');
                    if !outside || !visible.contains_key(name.as_str()) {
                        visible.insert(name, Some(id));
                    }
                }
            }
        }
        if !p.owner.is_empty()
            && !p.owner.starts_with('#')
            && matches!(mode, "expression" | "property")
        {
            result.keywords.push("me");
        }
        for (name, id) in &p.locals {
            visible.insert(name, *id);
        }
    }
    let expected = p.expected.map(|t| r.canonical(&t).to_owned());
    // A value of a type like `A or B` can be one of several types.
    result.expected = expected.filter(|t| !r.mixed.contains(t));
    if mode == "expression" && result.expected.is_none() {
        for &(name, _, _, _) in super::super::expr::BUILTINS {
            if !visible.contains_key(name) {
                result.symbols.push(Candidate {
                    name: name.into(),
                    kind: "builtin",
                    ty: None,
                    line: 0,
                    preferred: false,
                });
            }
        }
    }
    let own = r.names.get(p.owner.as_str());
    // The variable of this line, whose first value this is.
    let this = before[head..].trim_start().strip_prefix("var");
    let this = this.and_then(|this| this.split(':').next());
    let this = this.and_then(|this| own?.get(this.trim()));
    let again = this.is_some_and(|id| r.again.contains(id));
    // An actor or monitor can use the variables outside of all actors, and its
    // own above. Those of a module come after the others.
    let has_value = |id: Id| {
        let has = |table: Option<&HashMap<String, Id>>| {
            let mut all = table.into_iter().flatten();
            all.find(|(_, other)| **other == id)
                .map(|(name, _)| name.contains('.'))
        };
        let own = has(own).map(|module| !below(id) && !(module && p.owner.is_empty()));
        !again && own.unwrap_or_else(|| has(r.names.get("")).is_some())
    };
    // A definition can be used if all that it uses can be.
    let usable = |id: Id| {
        let (mut seen, mut todo) = (HashSet::new(), vec![id]);
        while let Some(id) = todo.pop() {
            match r.symbols[id].kind {
                "timer" | "channel" => return false,
                "var" if !has_value(id) => return false,
                _ => {}
            }
            for (_, body) in r.bodies.iter().filter(|(def, _)| *def == id) {
                // Where a process is and what a step does say nothing yet.
                let words = &text[body.start as usize..body.end as usize];
                let mut words = words.split(|c: char| !c.is_alphanumeric() && c != '_');
                if words.any(|word| matches!(word, "is" | "was" | "enabled")) {
                    return false;
                }
                let inside = |n: &Span| body.start <= n.start && n.end <= body.end;
                let used = (0..r.symbols.len()).filter(|k| r.symbols[*k].uses.iter().any(inside));
                todo.extend(used.filter(|k| seen.insert(*k)));
            }
        }
        true
    };
    for (name, id) in visible {
        let Some(id) = id else { continue };
        let s = &r.symbols[id];
        // Those of a copy have no value yet.
        if first && (!usable(id) || mode == "member" && s.kind == "var") {
            continue;
        }
        // The probe lives in an expression or a private receiver context.
        // User declarations with the same spelling are still valid candidates.
        if s.ambiguous {
            continue;
        }
        let keep = match mode {
            "type" => matches!(s.kind, "type" | "actor" | "const"),
            "channel" => s.kind == "channel",
            "message" | "case" => s.kind == "state",
            "member" if steps => s.kind == "action",
            // In a value, an action is nothing.
            "member" if fair => matches!(s.kind, "var" | "timer"),
            "fair" => matches!(s.kind, "action" | "actor" | "local"),
            "member" => matches!(s.kind, "var" | "action" | "then" | "timer"),
            "process" | "statement" => s.kind == "var",
            "check" => s.kind == "const",
            "view" => true,
            _ if s.kind == "action" => line.last() == Some(&T::Enabled),
            _ => !matches!(s.kind, "then" | "type"),
        };
        if !keep {
            continue;
        }
        let preferred =
            s.ty.as_ref()
                .is_some_and(|t| Some(r.canonical(t)) == result.expected.as_deref());
        if s.kind == "state" && result.expected.is_some() && !preferred {
            continue;
        }
        result.symbols.push(Candidate {
            name: name.to_owned(),
            kind: s.kind,
            ty: s.ty.clone(),
            line: lines.line_col(&text, s.declaration.start).0,
            preferred,
        });
    }
    if result.expected.as_deref() == Some("bool") {
        result.keywords = vec!["true", "false", "not"];
    }
    if result.expected.is_some() && result.expected.as_deref() != Some("bool") {
        result.keywords.clear();
    }
    result.symbols.sort_by(|a, b| {
        b.preferred
            .cmp(&a.preferred)
            .then_with(|| a.name.cmp(&b.name))
    });
    Some(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn query(src: &str) -> Completions {
        complete(src, src.len(), src.len()).unwrap_or_else(|| panic!("nothing for {src}"))
    }
    fn has(q: &Completions, key: &str) -> bool {
        q.symbols.iter().any(|s| s.name == key)
    }
    #[test]
    fn scope_and_expiration() {
        let q=query("var total: 0..2 = 0\nactor A:\n    var hidden: bool = false\nactor B:\n    var own: bool = true\n    process:\n        for i in 1..2:\n            let temp = i\n            then doneReading\n            if true:\n                let inner = i\n                assert ");
        for name in ["i", "inner", "total", "own", "len"] {
            assert!(has(&q, name), "{name}");
        }
        assert!(!has(&q, "hidden") && !has(&q, "temp"));
    }
    #[test]
    fn types_after_or() {
        let base = "type Phase = ready | waiting\ntype Mix = Phase or bool or none\ntype More = Mix\nactor Client count 2:\n    var state: Phase = ready\n";
        let types = ["bool", "int", "map", "partial map", "list", "set"];
        for line in [
            "var x: ",
            "var x: set of ",
            "var x: (",
            "var x: (0..1, ",
            "var x: map Phase to ",
            "var x: map Phase to (",
            "type T = ",
            "type T = A(x: ",
            "type T = A(x: 0..1 or bool) | B(y: list of ",
            "type T = A(x: 0..1)\n    | B(y: Phase, z: ",
            "var x: map (",
            "action A(x: ",
            "action A(x: 0..1, y: set of ",
            "actor A:\n    timer t: ",
            "channel c: ",
        ] {
            let q = query(&format!("{base}{line}"));
            assert_eq!((q.context, &q.keywords[..]), ("type", &types[..]), "{line}");
            assert!(has(&q, "Phase") && has(&q, "Client") && !has(&q, "ready"));
        }
        for line in [
            "var x: 0..1 or ",
            "var x: set of Phase or ",
            "var x: map Phase or ",
            "type T = none or ",
            "type T = red\n    | A(x: Phase or ",
            "action A(x: Phase or ",
            "action A(z: bool, x: (0..1, bool) or ",
            "actor A:\n    var x: Phase or ",
            "channel c per Client: Phase or ",
        ] {
            let q = query(&format!("{base}{line}"));
            assert_eq!(q.context, "type", "{line}");
            assert_eq!(q.keywords, [&types[..], &["none"]].concat(), "{line}");
            assert!(has(&q, "Phase") && has(&q, "Client") && !has(&q, "ready"));
        }
        for (line, words) in [
            ("var x: Phase ", &["or"][..]),
            ("var x: partial ", &["map"]),
            ("var x: set of partial ", &["map"]),
            ("var x: partial map Phase ", &["or", "to"]),
            ("var x: 0..3 ", &["or"]),
            ("var x: (0..3, bool) ", &["or"]),
            ("var x: Phase or none ", &["or"]),
            ("type T = set of Phase ", &["or"]),
            ("action A(x: Phase ", &["or"]),
            ("var x: list of Phase ", &["or", "max"]),
            ("var x: map Phase ", &["or", "to"]),
            ("var x: map Phase to list of bool ", &["or", "max"]),
            ("var x: map list of bool ", &["or", "to", "max"]),
            ("var x: list of map Phase ", &["or", "to"]),
            ("var x: map list of Phase max 2 ", &["or", "to"]),
            ("channel c: map Phase ", &["or", "to"]),
            ("var x: list of Phase max 2 ", &["or"]),
            ("var x: (list of Phase) ", &["or"]),
            ("var x: map (list of Phase) ", &["or", "to"]),
            ("var x: list of (set of Phase) ", &["or", "max"]),
            ("var x: map Phase to (list of Phase ", &["or", "max"]),
            ("channel c: (list of Phase) ", &["or", "max"]),
            ("channel c: (list of Phase max 2 ", &["or"]),
            ("type T = red\n    | A(x: Phase ", &["or"]),
            ("var x: 0..len(Phase) ", &["or"]),
            ("channel c: list of Phase max 2 ", &["or", "max"]),
            ("type T = {a: 0..1, b: Phase ", &["or"]),
            ("channel c: Phase ", &["or", "max"]),
            ("actor A:\n    timer t: 0..3 ", &["or"]),
            ("actor A:\n    timer t: list of Phase ", &["or", "max"]),
            ("type T = red\n    | A(x: list of Phase ", &["or", "max"]),
        ] {
            let q = query(&format!("{base}{line}"));
            assert_eq!((q.context, &q.keywords[..]), ("operator", words), "{line}");
        }
        // The name of a field or variant comes next, or nothing of a type.
        for line in [
            "type T = {",
            "type T = {a: 0..1, ",
            "type T = {a: 0..1} ",
            "type T = A(",
            "type T = A(x: 0..1, ",
            "type T = A(x: 0..1) ",
            "type T = red | ",
            "type T = red | blue ",
            "action A(x: 0..1, ",
            "action A(x: 0..1) ",
            "channel c: Phase max 2 ",
            "channel c: list of Phase max 2 max 2 (",
            "channel c: (list of Phase max 2) max 2 (drop ",
            "channel c: Phase max 2 (reorder, ",
            "channel c: Phase max 2 (reorder, drop ",
        ] {
            let q = query(&format!("{base}{line}"));
            let mut tokens: Vec<T> = lex(line).0.iter().map(|t| t.kind).collect();
            tokens.retain(|t| !matches!(t, T::Newline | T::Eof));
            let old = context(&[], &tokens);
            assert_eq!((q.context, &q.keywords[..]), (old.0, old.1), "{line}");
        }
        for line in [
            "var y: 0..len(",
            "var y: 0..max(1, ",
            "var y: map Phase to 0..max(1, ",
            "var x: Phase = ",
            "var x: 0..",
            "var x: list of bool max ",
            "def d(x: Phase or bool) = ",
            "actor A:\n    timer t: 0..3 = ",
            "action A:\n    x = {a: ",
            "action A:\n    f(a: ",
        ] {
            assert_eq!(
                query(&format!("{base}{line}")).context,
                "expression",
                "{line}"
            );
        }
        // Any of its values can come next.
        for t in ["Mix", "More", "Phase or bool"] {
            let q = query(&format!("{base}var x: {t} = "));
            assert!(q.expected.is_none() && has(&q, "ready"), "{t}");
            assert!(q.keywords.contains(&"true"), "{t}");
        }
        let q = query(&format!(
            "{base}type S = set of Mix\nvar x: map Phase to S = {{ready: "
        ));
        assert!(q.expected.is_none() && has(&q, "ready"));
    }
    #[test]
    fn what_ignore_all_but_keeps() {
        let base = "var jar: 0..2 = 0\nactor Kid count 2:\n    var eaten: 0..2 = 0\ncheck:\n    ";
        let q = query(base);
        assert!(q.keywords.contains(&"ignore") && q.keywords.contains(&"ignore all but"));
        for before in ["ignore all but ", "ignore all but (jar, "] {
            let q = query(&format!("{base}{before}"));
            assert_eq!(q.context, "expression");
            assert!(has(&q, "jar"));
        }
        let q = query(&format!("{base}ignore all but jar "));
        assert_eq!(q.context, "operator");
        let q = query(&format!("{base}ignore all but (all k in Kid: k."));
        assert_eq!(q.context, "member");
        assert!(has(&q, "eaten"));
    }
    #[test]
    fn incomplete_members_and_expected_type() {
        let base="type Phase = ready | waiting\ntype Msg = Ping | Pong\nactor Client count 2:\n    var state: Phase = ready\n";
        for expr in ["Client[1].", "(all c in Client: c."] {
            let q = query(&format!("{base}expect \"test\": always {expr}"));
            assert_eq!(q.context, "member");
            assert!(has(&q, "state") && !has(&q, "Client"));
        }
        let q = query(&format!(
            "{base}expect \"test\": always Client[1].state == "
        ));
        assert_eq!(q.expected.as_deref(), Some("Phase"));
        assert!(has(&q, "ready") && has(&q, "waiting") && !has(&q, "Ping"));
        let q = query("type Phase = idle | busy\nvar state: Phase = ");
        assert!(q.symbols.iter().any(|s| s.name == "idle" && s.preferred));
    }
    #[test]
    fn first_values_use_what_is_above() {
        let below = "\nvar low: 0..3 = 0\naction Go:\n    low = 1\n";
        let at = |before: &str| {
            let src = format!("{before}{below}");
            let found = complete(&src, before.len(), before.len()).unwrap();
            let mut names: Vec<_> = found
                .symbols
                .into_iter()
                .filter(|s| s.kind != "builtin")
                .collect();
            names.sort_by(|a, b| a.name.cmp(&b.name));
            names
                .into_iter()
                .map(|s| s.name)
                .collect::<Vec<_>>()
                .join(" ")
        };
        let top = "const N = 1\nchannel q: 0..1 max 1\nvar high: 0..3 = 0\n";
        assert_eq!(at(&format!("{top}var mid: 0..3 = ")), "N high");
        assert_eq!(at(&format!("{top}var mid: 0..3 = any of ")), "N high");
        assert_eq!(at(&format!("{top}var mid: 0..3 = 1 + ")), "N high");
        let kid =
            format!("{top}actor Kid:\n    timer t: 0..1\n    var a: 0..3 = 0\n    var b: 0..3 = ");
        assert_eq!(at(&kid), "Kid N a high low");
        let late = format!("{top}monitor \"m\":\n    var a: 0..3 = 0\n    var b: 0..3 = ");
        assert_eq!(at(&late), "N a high low");
        // A name means the outer one until the monitor's own is above.
        let hidden = format!("{top}monitor \"m\":\n    var b: 0..3 = ");
        let src = format!("{hidden}\n    var high: 0..1 = 0{below}");
        let found = complete(&src, hidden.len(), hidden.len()).unwrap();
        let high = found.symbols.iter().find(|s| s.name == "high").unwrap();
        assert_eq!(high.line, 3);
        // From there on it is the own one.
        let hidden = format!("{top}monitor \"m\":\n    var high: 0..1 = 0\n    var b: 0..3 = ");
        let found = complete(&hidden, hidden.len(), hidden.len()).unwrap();
        let high = found.symbols.iter().find(|s| s.name == "high").unwrap();
        assert_eq!(high.line, 5);
        // In an actor it is the own one everywhere.
        let hidden = format!("{top}actor Kid:\n    var b: 0..3 = ");
        let src = format!("{hidden}\n    var high: 0..1 = 0{below}");
        let found = complete(&src, hidden.len(), hidden.len()).unwrap();
        assert!(found.symbols.iter().all(|s| s.name != "high"));
        // It would get its value again later.
        for (head, var) in [
            ("actor Kid pool 2:", "b"),
            ("actor Kid (may crash, restart resetting b):", "b"),
        ] {
            let kid = format!("{top}{head}\n    var a: 0..3 = 0\n    var {var}: 0..3 = ");
            assert_eq!(at(&kid), "Kid N", "{head}");
        }
        let kid = format!("{top}actor Kid (may crash, restart resetting a):\n    var a: 0..3 = 0\n    var b: 0..3 = ");
        assert_eq!(at(&kid), "Kid N a high low");
        let copies =
            format!("{top}actor Kid count 2:\n    var a: 0..3 = 0\n    var b: 0..3 = Kid[1].");
        assert_eq!(at(&copies), "");
        // So do definitions that use them, also through others.
        let defs = "def hi = high\ndef lo = low\ndef most = lo + hi\ndef len = N\n\
                    def past = was high\ndef can = enabled Go\n";
        assert_eq!(at(&format!("{top}{defs}var mid: 0..3 = ")), "N hi high len");
        let kid = |head: &str| {
            let own = "var a: 0..3 = 0\n    def twice = b + a\n    def one = a";
            at(&format!(
                "{top}{defs}actor Kid{head}:\n    {own}\n    var b:0..3 = "
            ))
        };
        assert_eq!(kid(""), "Kid N a hi high len lo low most one");
        assert_eq!(kid(" pool 2"), "Kid N len");
        // Other places keep all of them.
        assert_eq!(at(&format!("{top}def d = ")), "N d high low q");
    }
    #[test]
    fn fair_lines() {
        let base =
            "var x: 0..1 = 0\naction Go:\n    x = 1\nactor Kid count 2:\n    var n: 0..1 = 0\n    \
            action Up:\n        n = 1\n    process:\n        n = 0\n        then wait\n";
        let at = |line: &str| query(&format!("{base}{line}"));
        let names =
            |line: &str| -> Vec<String> { at(line).symbols.into_iter().map(|s| s.name).collect() };
        for strongly in ["", "strongly "] {
            let line = |text: &str| format!("{strongly}{text}");
            assert_eq!(names(&line("fair: ")), ["Go", "Kid"]);
            assert_eq!(names(&line("fair: Go or ")), ["Go", "Kid"]);
            assert_eq!(names(&line("fair: Kid[1].")), ["Up"]);
            assert_eq!(names(&line("fair:Go or ")), ["Go", "Kid"]);
            assert_eq!(names(&line("fair: (")), ["Go", "Kid"]);
            assert_eq!(names(&line("fair for each k in Kid: ")), ["Go", "Kid", "k"]);
            assert_eq!(names(&line("fair for each k in Kid: k.")), ["Up"]);
            assert!(names(&line("fair for each k in ")).contains(&"Kid".to_owned()));
            assert_eq!(at(&line("fair ")).keywords, ["for each"]);
            assert_eq!(at(&line("fair for each k ")).keywords, ["in"]);
            assert_eq!(at(&line("fair for each ")).context, "name");
            assert_eq!(at(&line("fair: Go ")).keywords, ["or", "when"]);
            assert_eq!(at(&line("fair: Kid[1] ")).keywords, ["or", "when"]);
            assert!(at(&line("fair: Kid[1].")).keywords.is_empty());
            // In a block below.
            assert_eq!(names(&line("fair:\n    ")), ["Go", "Kid"]);
            assert_eq!(names(&line("fair:\n    Go or ")), ["Go", "Kid"]);
            assert_eq!(names(&line("fair:\n    Kid.")), ["Up"]);
            let each = line("fair for each k in Kid:\n    ");
            assert_eq!(names(&each), ["Go", "Kid", "k"]);
            assert_eq!(names(&format!("{each}k.")), ["Up"]);
            assert_eq!(at(&format!("{each}k.Up ")).keywords, ["or", "when"]);
            let two = format!("{each}for each j in Kid:\n        ");
            assert_eq!(names(&two), ["Go", "Kid", "j", "k"]);
            assert_eq!(names(&format!("{two}j.")), ["Up"]);
        }
        assert_eq!(at("strongly ").keywords, ["fair"]);
        // A `where` is a condition, up to its own `:`.
        let each = "fair for each k in Kid where ";
        for part in [
            "",
            "k == Kid[1] or ",
            "all j in Kid: ",
            "k == Kid[1] or (k.n == 0 or ",
            "(count j in Kid: ",
            "(choose j in Kid: ",
            "k in {j for j in Kid if (some i in Kid: ",
            // It goes on after `,`, and after brackets that are closed.
            "max(k.n, ",
            "(count j in Kid: j == k) > 0 and ",
            "((k == Kid[1])) or ",
            "[k, k][0] == k and ",
            "k in {j for j in Kid} and ",
            "(some i in Kid: i == k) and all j in Kid: ",
            "all j in Kid: (some i in Kid: i == j) and ",
        ] {
            let q = at(&format!("{each}{part}"));
            assert_eq!(q.context, "expression", "{part}");
            assert!(has(&q, "k") && has(&q, "Kid"), "{part}");
        }
        assert!(names(&format!("{each}k.")).contains(&"n".to_owned()));
        for part in [
            "all j in Kid: j == k: ",
            "(k == Kid[1]): ",
            "(count j in Kid: j == k) > 0: ",
            "[k, k][0] == k: ",
            "k in {j for j in Kid}: ",
            "(some i in Kid: i == k) and all j in Kid: j == k: ",
        ] {
            assert_eq!(
                names(&format!("{each}{part}")),
                ["Go", "Kid", "k"],
                "{part}"
            );
        }
        // The number of a copy is a value.
        for index in ["Kid[k.", "Go or Kid[1 + k."] {
            let q = at(&format!("fair for each k in Kid: {index}"));
            assert!(q.keywords.contains(&"id") && has(&q, "n"), "{index}");
        }
        assert_eq!(at("fair: Kid[1 + ").context, "expression");
        assert!(at("fair: Kid[x ").keywords.contains(&"mod"));
        assert_eq!(names("fair: Kid[[1, 2][0]]."), ["Up"]);
        // An action is no value.
        for part in ["Kid[1].Up(Kid[1].", "Kid[1].Up when Kid[1]."] {
            assert_eq!(names(&format!("fair: {part}")), ["n"], "{part}");
        }
        // Values and conditions, with the names that they can use.
        for part in [
            "k.Up(",
            "k.Up(1, ",
            "k.Up when ",
            "(k.Up when ",
            "Go or (k.Up when x == 0 and ",
            "((Go or k.Up) when (x == 0 or ",
            "Go(len({j for j in Kid if j == ",
            "k.Up({",
            "k.Up when all j in Kid: ",
        ] {
            let q = at(&format!("fair for each k in Kid: {part}"));
            assert_eq!(q.context, "expression", "{part}");
            assert!(has(&q, "k") && has(&q, "x"), "{part}");
            assert!(!q.keywords.contains(&"enabled"), "{part}");
        }
        for part in ["Go when x ", "Go(x ", "(Go when x "] {
            let q = at(&format!("fair: {part}"));
            assert!(q.keywords.contains(&"mod"), "{part}");
        }
        // An `or` in a condition needs brackets.
        for (part, or) in [
            ("Go when x ", false),
            ("Go when x == len({1}) ", false),
            ("(Go when x == 1 ", false),
            ("Go when (x ", true),
            ("Go when not (x == 1 and (x == 2) ", true),
            ("Go(x ", true),
            ("Go when all k in Kid: k.n == 1 ", true),
            ("Go when (all k in Kid: k.n == 1) ", false),
        ] {
            let q = at(&format!("fair: {part}"));
            assert_eq!(q.keywords.contains(&"or"), or, "{part}");
        }
        // After them come actions again.
        for part in [
            "Go(1) or ",
            "Go(x, {1, 2}) or ",
            "(Go when x == 0) or ",
            "(Go(1) when (x == 0) or (x == 1)) or ",
            "((Go when x == 0) or ",
            "Go or (",
            "((",
        ] {
            assert_eq!(names(&format!("fair: {part}")), ["Go", "Kid"], "{part}");
        }
        // `when` needs brackets after an `or`.
        for (part, words) in [
            ("Go(1) ", &["or", "when"][..]),
            ("Go or Go ", &["or"]),
            ("Go or (Go ", &["or", "when"]),
            ("(Go or Go ", &["or"]),
            ("(Go or Go) ", &["or", "when"]),
            ("Go or (Go) ", &["or"]),
            // The last bracket of a value or condition closes nothing else.
            ("Go or (Go(1) ", &["or", "when"]),
            ("Go or ((Go when (x == 0)) ", &["or", "when"]),
            ("(Go when x == 0) ", &["or", "when"]),
        ] {
            assert_eq!(at(&format!("fair: {part}")).keywords, words, "{part}");
        }
        // The `for` of a set is not a `for each`.
        let set = "fair: Kid[len({k for k in Kid})]";
        assert_eq!(names(&format!("{set}.")), ["Up"]);
        assert_eq!(names(&format!("{set}.Up or ")), ["Go", "Kid"]);
        // Each `for each` is the same.
        let two = "fair for each k in Kid: for each ";
        assert_eq!(at(two).context, "name");
        assert_eq!(at(&format!("{two}j ")).keywords, ["in"]);
        assert_eq!(at(&format!("{two}j, ")).context, "name");
        assert_eq!(at(&format!("{two}i, j ")).keywords, ["in"]);
        assert_eq!(names(&format!("{two}j in Kid: j.")), ["Up"]);
        assert_eq!(names("fair: (for each k in Kid: k."), ["Up"]);
        // `some` is the same, and can stand where an action can.
        for start in ["fair: ", "fair:\n    ", "fair: Go or ", "fair: (Go or ("] {
            let q = at(start);
            assert_eq!(
                (names(start), &q.keywords[..]),
                (["Go", "Kid"].map(String::from).to_vec(), &["some"][..])
            );
            let some = format!("{start}some ");
            assert_eq!(at(&some).context, "name");
            assert_eq!(at(&format!("{some}k ")).keywords, ["in"]);
            assert_eq!(at(&format!("{some}j, ")).context, "name");
            assert!(has(&at(&format!("{some}k in ")), "Kid"));
            for part in ["k.", "(k.", "(k.n == 0) or len({1, k."] {
                let q = at(&format!("{some}k in Kid where {part}"));
                assert!(has(&q, "n"), "{part}");
            }
            let body = format!("{some}k in Kid where k.n == 0: ");
            assert_eq!(names(&body), ["Go", "Kid", "k"]);
            assert_eq!(at(&body).keywords, ["some"]);
            assert_eq!(names(&format!("{body}k.")), ["Up"]);
            assert!(has(&at(&format!("{body}k.Up(")), "k"));
            // An `or` before it is not part of the same group.
            assert_eq!(at(&format!("{body}k.Up ")).keywords, ["or", "when"]);
            assert_eq!(at(&format!("{body}k.Up or Go ")).keywords, ["or"]);
        }
        assert_eq!(at("fair: Go or (some k in Kid: k.Up) ").keywords, ["or"]);
        assert_eq!(at("fair: (some k in Kid: k.Up) ").keywords, ["or", "when"]);
        // These lines come before what they name, too.
        let first = "fair: ";
        let q = complete(&format!("{first}\n{base}"), first.len(), first.len()).unwrap();
        assert!(has(&q, "Go") && !has(&q, "x"));
        // Elsewhere it is a name.
        let q = query("var fair: 0..1 = 0\naction Go:\n    fair ");
        assert!(q.keywords.contains(&"or"), "{:?}", q.keywords);
    }
    #[test]
    fn actions_after_enabled() {
        let base = "var x: 0..1 = 0\naction Go(n: 0..1):\n    x = n\nactor Kid count 2:\n    \
                    var n: 0..1 = 0\n    action Up:\n        n = 1\n";
        let at = |rule: &str| query(&format!("{base}expect \"a\": always {rule}"));
        for rule in ["enabled ", "x == 1 and not enabled "] {
            let q = at(rule);
            assert!(has(&q, "Go") && has(&q, "Kid"), "{rule}");
        }
        assert!(has(&at("enabled Kid[1]."), "Up"));
        // Steps can ask, too.
        let q = query(&format!("{base}action Stay:\n    when not enabled "));
        assert!(has(&q, "Go") && has(&q, "Kid"));
        let q = query(&format!("{base}action Stay:\n    when "));
        assert!(q.keywords.contains(&"enabled") && !has(&q, "Go"));
        // Its values are like any others.
        for rule in ["", "enabled Go(", "enabled Go(x) == "] {
            let q = at(rule);
            assert!(has(&q, "x") && !has(&q, "Go"), "{rule}");
        }
    }
    #[test]
    fn limits_look_at_states_and_steps() {
        let base = "var x: 0..1 = 0\naction Go:\n    x = 1\ncheck:\n    explore only where ";
        for part in ["", "was ", "x == was "] {
            assert!(has(&query(&format!("{base}{part}")), "x"), "{part}");
        }
    }
    #[test]
    fn context_and_suppression() {
        assert_eq!(query("").context, "top");
        // A member, at the start of a statement and as a value.
        for value in ["", "Kid.n = "] {
            let kid = "actor Kid:\n    var n: 0..1 = 0\n    action Up:\n        ";
            assert!(has(&query(&format!("{kid}{value}Kid.")), "n"), "{value}");
        }
        assert!(query("actor A:\n    ").keywords.contains(&"process"));
        assert!(query("actor A:\n    process:\n        ")
            .keywords
            .contains(&"then"));
        assert!(!query("action Go:\n    ").keywords.contains(&"then"));
        assert!(query("action Go:\n    if true:\n        assert true\n    ")
            .keywords
            .contains(&"else"));
        for s in ["# no suggestions", "expect \"description ", "model \"#"] {
            assert!(complete(s, s.len(), s.len()).is_none());
        }
    }
}
