//! Questions that divide by a number without a known value, such as `x mod N`.
//!
//! The solver has few ways to reason about them, and often gives up. The same
//! question can be asked with a function that it knows nothing about in the
//! place of the division, and the few facts that most models need. These are
//! true of the division, so what is impossible in that question is impossible
//! in the first one too. An answer other than that says nothing.

use crate::smt;
use std::time::Duration;

/// The two functions, and facts about them for a divisor above 0: what they
/// are for a number from one divisor below 0 to two above, and how they change
/// from one number to another that is about as near.
const FACTS: &str = "\
(declare-fun mod! (Int Int) Int)
(declare-fun div! (Int Int) Int)
(assert (forall ((x Int) (b Int)) (! (=> (< 0 b) (and \
(<= 0 (mod! x b)) (< (mod! x b) b) \
(=> (and (<= 0 x) (< x b)) (= (mod! x b) x)) \
(=> (and (<= b x) (< x (* 2 b))) (= (mod! x b) (- x b))) \
(=> (and (<= (- b) x) (< x 0)) (= (mod! x b) (+ x b))))) \
:pattern ((mod! x b)))))
(assert (forall ((x Int) (b Int)) (! (=> (< 0 b) (and \
(=> (<= 0 x) (and (<= 0 (div! x b)) (<= (div! x b) x))) \
(=> (and (<= 0 x) (< x b)) (= (div! x b) 0)) \
(=> (and (<= b x) (< x (* 2 b))) (= (div! x b) 1)) \
(=> (and (<= (- b) x) (< x 0)) (= (div! x b) (- 1))))) \
:pattern ((div! x b)))))
(assert (forall ((x Int) (y Int) (b Int)) (! (=> (< 0 b) \
(let ((r (+ (mod! x b) (- y x)))) (and \
(=> (and (<= 0 r) (< r b)) (= (mod! y b) r)) \
(=> (and (<= b r) (< r (* 2 b))) (= (mod! y b) (- r b))) \
(=> (and (<= (- b) r) (< r 0)) (= (mod! y b) (+ r b)))))) \
:pattern ((mod! x b) (mod! y b)))))
(assert (forall ((x Int) (y Int) (b Int)) (! (=> (< 0 b) \
(let ((r (+ (mod! x b) (- y x)))) (and \
(=> (and (<= 0 r) (< r b)) (= (div! y b) (div! x b))) \
(=> (and (<= b r) (< r (* 2 b))) (= (div! y b) (+ (div! x b) 1))) \
(=> (and (<= (- b) r) (< r 0)) (= (div! y b) (- (div! x b) 1)))))) \
:pattern ((div! x b) (div! y b)))))
";

/// The time for a question itself before the facts are tried. Most answers that
/// need no facts take less.
pub const FIRST: Duration = Duration::from_millis(300);

/// The time for a question with the facts. Most proofs with them take less than
/// a tenth of a second, and the slowest one known takes 1.7 seconds.
const WITH_FACTS: Duration = Duration::from_secs(3);

/// The script, with little time if it divides by a number that is not known.
pub fn quickly(script: String) -> String {
    match hide(&script) {
        Some(_) => smt::within(FIRST, &script),
        None => script,
    }
}

/// The script with facts in the place of divisions by numbers that are not
/// known, or nothing if it has none.
pub fn with_facts(script: &str) -> Option<String> {
    let hidden = hide(script)?;
    let at = hidden.find("(assert ")?;
    let (start, rest) = hidden.split_at(at);
    Some(smt::within(WITH_FACTS, &format!("{start}{FACTS}{rest}")))
}

/// Puts `mod!` and `div!` in the place of `mod` and `div`, except where the
/// divisor is a literal number. The solver knows all about those.
fn hide(text: &str) -> Option<String> {
    // Where each term that is not closed yet starts, and its last part.
    let mut open: Vec<(usize, usize)> = vec![];
    let mut found = vec![];
    for (i, c) in text.bytes().enumerate() {
        match c {
            b'(' => open.push((i, i)),
            b' ' => {
                if let Some(term) = open.last_mut() {
                    term.1 = i + 1;
                }
            }
            b')' => {
                let Some((start, last)) = open.pop() else {
                    continue;
                };
                let divides = ["(mod ", "(div "]
                    .iter()
                    .any(|op| text[start..i].starts_with(op));
                if divides && !is_known(&text[last..i]) {
                    found.push(start + "(mod".len());
                }
            }
            _ => {}
        }
    }
    if found.is_empty() {
        return None;
    }
    // A term inside of another one is closed first.
    found.sort_unstable();
    let mut out = String::with_capacity(text.len() + found.len());
    let mut done = 0;
    for at in found {
        out.push_str(&text[done..at]);
        out.push('!');
        done = at;
    }
    Some(out + &text[done..])
}

/// Whether a divisor is a number, or `(abs n)` for a number.
fn is_known(divisor: &str) -> bool {
    let inner = divisor
        .strip_prefix("(abs ")
        .and_then(|d| d.strip_suffix(')'));
    smt::number(inner.unwrap_or(divisor)).is_some()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn divisions_by_unknown_numbers_are_hidden() {
        for (term, hidden) in [
            ("(mod x c_N)", Some("(mod! x c_N)")),
            ("(mod (+ x 1) (- c_N 1))", Some("(mod! (+ x 1) (- c_N 1))")),
            (
                "(= (mod (mod a c_N) 3) (div (abs (mod b y)) (abs y)))",
                Some("(= (mod (mod! a c_N) 3) (div! (abs (mod! b y)) (abs y)))"),
            ),
            (
                "(mod (mod a (mod b c)) 3)\n(mod x y)",
                Some("(mod (mod! a (mod! b c)) 3)\n(mod! x y)"),
            ),
            ("(mod x 3)", None),
            ("(mod c_N (- 3))", None),
            ("(div (abs c_N) (abs 2))", None),
            ("(div (abs x) (abs (- 2)))", None),
            ("(f mod div)) (model x y)", None),
        ] {
            assert_eq!(hide(term).as_deref(), hidden, "{term}");
        }
    }

    #[test]
    fn facts_come_before_what_uses_them() {
        let script = "(declare-const n Int)\n(assert (= (mod 7 n) 1))\n(check-sat)\n";
        let want = format!(
            "(set-option :timeout 3000)\n(declare-const n Int)\n{FACTS}\
             (assert (= (mod! 7 n) 1))\n(check-sat)\n"
        );
        assert_eq!(with_facts(script), Some(want));
        let known = "(assert (= (mod 7 2) 1))";
        assert_eq!(with_facts(known), None);
        assert_eq!(quickly(known.into()), known);
        let first = format!("(set-option :timeout 300)\n{script}");
        assert_eq!(quickly(script.into()), first);
    }
}
