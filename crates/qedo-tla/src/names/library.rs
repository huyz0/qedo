//! Modules that come with Qedo as TLA+ text: those of <https://github.com/tlaplus/CommunityModules>
//! that define values, as they are there, and a few of our own. `library/changes.txt` has other
//! definitions for a few of theirs.

use crate::lexer::{lex, Tok, Token};
use std::borrow::Cow;
use std::ops::Range;

macro_rules! library {
    ($($name:literal)*) => {
        &[$(($name, include_str!(concat!("library/", $name, ".tla")))),*]
    };
}

static LIBRARY: &[(&str, &str)] = library! {
    "Bags" "BagsExt" "Bitwise" "Combinatorics" "DyadicRationals" "FiniteSetsExt" "Folds" "Functions"
    "Graphs" "Quorum" "Relation" "SequencesExt" "UndirectedGraphs" "VectorClocks"
    "Qedo_TLC" "Qedo_TLCExt"
};

static CHANGES: &str = include_str!("library/changes.txt");

/// What a new text uses, and what the module must have for it. A copy may be only a part.
const NEEDS: [(&str, &str); 5] = [
    ("\\o", "Sequences"),
    ("Len(", "Sequences"),
    ("Append(", "Sequences"),
    ("FoldFunctionOnSet(", "FoldFunctionOnSet"),
    ("AreConnectedIn(", "AreConnectedIn"),
];

/// The licence of the modules of the community. It has to be wherever their texts are, so it is
/// part of the program.
#[used]
pub static LICENSE: &str = include_str!("library/LICENSE");

/// The text of the module `name`.
pub fn find(name: &str) -> Option<&'static str> {
    let (_, text) = LIBRARY.iter().find(|(module, _)| *module == name)?;
    Some(text)
}

/// The text of the module `name` to read for `text`, which comes with Qedo or with a model.
pub fn changed<'a>(name: &str, text: &'a str) -> Cow<'a, str> {
    let mut found = Cow::Borrowed(text);
    for block in CHANGES.split("\n==== ").skip(1) {
        let (module, block) = block.split_once('\n').expect("it has a text");
        if module != name {
            continue;
        }
        let (old, new) = block.split_once("\n---- ").expect("it has a new text");
        let (_, new) = new.split_once('\n').expect("the first line says why");
        let has = |word: &str| {
            let mut words = text.split(|c: char| !c.is_alphanumeric());
            words.any(|own| own == word)
        };
        if (NEEDS.iter()).any(|(used, need)| new.contains(used) && !has(need)) {
            continue;
        }
        let place = old.split("\nor\n").find_map(|old| place_of(old, &found));
        if let Some(place) = place {
            found.to_mut().replace_range(place, new.trim_end());
        }
    }
    found
}

/// Where the definition `old` stands in `text`, whatever its spaces and comments are.
fn place_of(old: &str, text: &str) -> Option<Range<usize>> {
    // Only a module can be read, so the text gets the start of one.
    let old = format!("---- MODULE\n{old}");
    let (words, all) = (lex(&old)?, lex(text)?);
    let words = words
        .iter()
        .filter(|token| old[..token.span.range().start].contains('\n'));
    let words = words.map(|token| &old[token.span.range()]);
    let mut words: Vec<_> = words.collect();
    // The last one is the end.
    words.pop();
    let is_start = |token: &Token| text[..token.span.range().start].ends_with('\n');
    // The next token starts something new, so the definition does not go on.
    let mut places = all.windows(words.len() + 1);
    let place = places.find(|found| {
        let (last, found) = found.split_last().expect("it is not empty");
        is_start(&found[0])
            && (is_start(last) || last.tok == Tok::End)
            && found
                .iter()
                .zip(&words)
                .all(|(a, b)| text[a.span.range()] == **b)
    })?;
    Some(place[0].span.range().start..place[words.len() - 1].span.range().end)
}

/// The names that `text` defines at the start of a line, but not those that are `LOCAL`.
fn heads(text: &str) -> Vec<&str> {
    let tokens = lex(text).unwrap_or_default();
    let heads = tokens.windows(2).filter_map(|pair| {
        let at = pair[0].span.range();
        let before = &text[..at.start];
        let is_first = before.ends_with('\n') || before.ends_with("\n ");
        let is_head = pair[0].tok == Tok::Name && matches!(pair[1].tok, Tok::Word("(" | "=="));
        (is_first && is_head).then(|| &text[at])
    });
    heads.collect()
}

/// Whether `text` defines only names from `known`, so that it is a copy of that module.
pub fn is_copy(text: &str, known: &[(&str, &[usize])]) -> bool {
    let heads = heads(text);
    let is_known = |name: &&str| known.iter().any(|(own, _)| own == name);
    !heads.is_empty() && heads.iter().all(is_known)
}

/// A module that defines `name`.
pub fn home(name: &str) -> Option<&'static str> {
    let mut all = LIBRARY.iter();
    let module = all.find(|(_, text)| heads(text).contains(&name));
    Some(shown(module?.0))
}

/// The name that people know for the module `name`.
pub fn shown(name: &str) -> &str {
    name.strip_prefix("Qedo_").unwrap_or(name)
}

/// Whether this text of the module `name` is the one that comes with Qedo.
pub fn is_own(name: &str, text: &str) -> bool {
    find(name).is_some_and(|own| changed(name, own) == text)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each block of `changes.txt` is about a text that is there, and finds each of its versions.
    #[test]
    fn changes_match() {
        for block in CHANGES.split("\n==== ").skip(1) {
            let (module, block) = block.split_once('\n').expect("it has a text");
            let (old, new) = block.split_once("\n---- ").expect("it has a new text");
            let (_, new) = new.split_once('\n').expect("the first line says why");
            let text = find(module).expect("it comes with Qedo");
            // Only older releases define this one.
            if !old.starts_with("FoldFunction(") {
                assert!(
                    changed(module, text).contains(new.trim_end()),
                    "{module}: {old}"
                );
            }
            for old in old.split("\nor\n") {
                let around = |text| {
                    format!("---- MODULE {module} ----\nEXTENDS Sequences\nFoldFunctionOnSet(a) == 1\nAreConnectedIn(a) == 1\n{text}\n\nB == 2\n====")
                };
                let own = around(format!("{} \\* own\n", old.replace(" ==", "  ==")));
                let found = changed(module, &own).contains(new.trim_end());
                assert!(found, "{module}: {old}");
                let more = around(format!("{old} + 1"));
                assert_eq!(changed(module, &more), more);
            }
        }
    }
}
