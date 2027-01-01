//! Whitespace-only formatting. The lexer supplies the block structure and
//! literal boundaries. Physical line breaks and standalone comments stay put.
use crate::lexer::{lex, Token, TokenKind::*};
use crate::Diagnostic;

/// Format a standalone source without expanding imports or running a model.
pub fn format(source: &str) -> Result<String, Vec<Diagnostic>> {
    let parsed = crate::parse(source);
    if parsed.has_errors() {
        return Err(parsed.diagnostics);
    }
    let (tokens, _) = lex(source);
    let mut tokens = tokens.iter().peekable();
    let mut result = String::with_capacity(source.len());
    let (mut block, mut brackets, mut start) = (0usize, 0usize, 0);
    for line in source.split_inclusive('\n') {
        let end = start + line.len();
        let mut prev: Option<&Token> = None;
        let mut unary = false;
        let mut tail = start;
        while let Some(t) = tokens.next_if(|t| (t.span.start as usize) < end) {
            match t.kind {
                Indent => {
                    block += 1;
                    continue;
                }
                Dedent => {
                    block -= 1;
                    continue;
                }
                Newline => continue,
                _ => {}
            }
            let closing = matches!(t.kind, RParen | RBrace | RBracket);
            if closing {
                brackets -= 1;
            }
            if let Some(p) = prev {
                if !unary && space(p, t) {
                    result.push(' ');
                }
            } else {
                result.push_str(&"    ".repeat(block + brackets));
            }
            unary = t.kind == Minus
                && !matches!(prev.map(|p| p.kind), Some(Ident | Int | RParen | RBracket));
            result.push_str(&source[t.span.range()]);
            if matches!(t.kind, LParen | LBrace | LBracket) {
                brackets += 1;
            }
            prev = Some(t);
            tail = t.span.end as usize;
        }
        let rest = source[tail..end].trim_end();
        if !rest.is_empty() {
            if prev.is_some() {
                result.push_str("  ");
                result.push_str(rest.trim_start());
            } else {
                result.push_str(rest);
            }
        }
        result.push('\n');
        start = end;
    }
    Ok(result)
}

fn space(left: &Token, right: &Token) -> bool {
    match (left.kind, right.kind) {
        (_, Comma | Colon | Dot | DotDot | RParen | RBracket | RBrace)
        | (LParen | LBracket | LBrace | Dot | DotDot | AtSign, _) => false,
        // A call to a definition named next must touch the parenthesis.
        // With a space it can be the temporal operator instead.
        // Keep separation for declaration options such as (unfair), too.
        (Ident, LParen) => left.span.end != right.span.start,
        (Ident | RBracket | RParen, LBracket) => false,
        _ => true,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check(src: &str, expected: &str) {
        let formatted = format(src).unwrap();
        assert_eq!(formatted, expected);
        assert_eq!(format(&formatted).unwrap(), formatted);
        assert_eq!(signature(src), signature(&formatted));
    }

    fn signature(s: &str) -> Vec<(crate::lexer::TokenKind, &str)> {
        lex(s)
            .0
            .into_iter()
            .map(|t| {
                (
                    t.kind,
                    match t.kind {
                        Newline | Indent | Dedent | Eof => "",
                        _ => &s[t.span.range()],
                    },
                )
            })
            .collect()
    }

    #[test]
    fn preserves_comments_strings_layout_and_operators() {
        check("model \"# 雪\"# title\r\n\r\nvar x : -2 .. 3= -1\naction Go :\n  # keep\n  if x< 2 :\n    x+= 1 # increment  \n  else:\n    x =x - 1\nexpect \"ok\":always x<=3",
            "model \"# 雪\"  # title\n\nvar x: -2..3 = -1\naction Go:\n  # keep\n    if x < 2:\n        x += 1  # increment\n    else:\n        x = x - 1\nexpect \"ok\": always x <= 3\n");
        check(
            "def f( x:int , y:int )= (\nx+ [ 1 ,2 ][ 0 ]\n)\n# end",
            "def f(x: int, y: int) = (\n    x + [1, 2][0]\n)\n# end\n",
        );
        check(
            "def next(x: bool)=x\nexpect \"step\":next (next(true))",
            "def next(x: bool) = x\nexpect \"step\": next (next(true))\n",
        );
        check(
            "action Go (unfair):\n  when true",
            "action Go (unfair):\n    when true\n",
        );
        check("", "");
        assert!(format("var x: =").is_err());
    }

    #[test]
    fn examples_keep_the_same_tokens_and_layout() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
        for file in std::fs::read_dir(root).unwrap() {
            let path = file.unwrap().path();
            if path.extension().is_some_and(|e| e == "qed") {
                let src = std::fs::read_to_string(path).unwrap();
                let out = format(&src).unwrap();
                check(&src, &out);
            }
        }
    }
}
