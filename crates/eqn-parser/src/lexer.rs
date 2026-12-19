use std::fmt;

use crate::{Grammar, ParseError};

/// A lexical unit of source text.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum Token {
    /// A literal, as written: a numeral, or text in braces.
    Number(String),
    /// An identifier, as written.
    Ident(String),
    /// An operator symbol declared by the grammar.
    Op(String),
    /// `(`
    LParen,
    /// `)`
    RParen,
    /// `,`
    Comma,
}

impl fmt::Display for Token {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Number(text) | Self::Ident(text) | Self::Op(text) => text,
            Self::LParen => "(",
            Self::RParen => ")",
            Self::Comma => ",",
        })
    }
}

impl Token {
    /// Whether `c` may begin an identifier: a letter or `_`.
    pub(crate) fn opens_ident(c: char) -> bool {
        c.is_alphabetic() || c == '_'
    }

    /// Byte length of the longest prefix of `s` whose chars all satisfy
    /// `pred`.
    fn span(s: &str, pred: impl Fn(char) -> bool) -> usize {
        s.find(|c: char| !pred(c)).unwrap_or(s.len())
    }

    /// The numeric literal at the start of `s`, digits with an optional
    /// fraction (`2.5`), and its byte length.
    fn number(s: &str) -> (Self, usize) {
        let mut len = Self::span(s, |c| c.is_ascii_digit());
        if s[len..].starts_with('.') {
            let fraction = Self::span(&s[len + 1..], |c| c.is_ascii_digit());
            if fraction > 0 {
                len += 1 + fraction;
            }
        }
        (Self::Number(s[..len].to_owned()), len)
    }

    /// The literal in braces at the start of `s`, which opens with `{`, and
    /// its byte length: the text up to the brace that closes the first one,
    /// both included. `None` when that brace is missing.
    fn braced(s: &str) -> Option<(Self, usize)> {
        let mut depth = 0usize;
        let end = s.char_indices().find_map(|(at, c)| {
            match c {
                '{' => depth += 1,
                '}' => depth -= 1,
                _ => {}
            }
            (depth == 0).then_some(at + 1)
        })?;
        Some((Self::Number(s[..end].to_owned()), end))
    }

    /// The identifier at the start of `s`, letters, digits and `_`, and its
    /// byte length.
    fn ident(s: &str) -> (Self, usize) {
        let len = Self::span(s, |c| c.is_alphanumeric() || c == '_');
        (Self::Ident(s[..len].to_owned()), len)
    }
}

impl Grammar {
    /// Splits `src` into tokens, each paired with its byte offset. Whitespace
    /// is skipped; a literal is digits with an optional fraction (`2.5`); an
    /// identifier is a letter or `_` followed by letters, digits or `_`; and
    /// anything else must be one of the grammar's operator symbols, matched
    /// longest first. Where no operator matches, text in balanced braces
    /// (`{0, 2}`) is one literal, kept whole.
    pub(crate) fn tokenize(&self, src: &str) -> Result<Vec<(Token, usize)>, ParseError> {
        let symbols = self.symbols();
        let mut tokens = Vec::new();
        let mut at = 0;

        while let Some(c) = src[at..].chars().next() {
            let rest = &src[at..];
            let (token, len) = match c {
                c if c.is_whitespace() => {
                    at += c.len_utf8();
                    continue;
                }
                '(' => (Token::LParen, 1),
                ')' => (Token::RParen, 1),
                ',' => (Token::Comma, 1),
                c if c.is_ascii_digit() => Token::number(rest),
                c if Token::opens_ident(c) => Token::ident(rest),
                c => match symbols.iter().find(|symbol| rest.starts_with(*symbol)) {
                    Some(symbol) => (Token::Op((*symbol).to_owned()), symbol.len()),
                    None if c == '{' => {
                        Token::braced(rest).ok_or_else(|| ParseError::at(at, "unclosed `{`"))?
                    }
                    None => return Err(ParseError::at(at, format!("unexpected `{c}`"))),
                },
            };
            tokens.push((token, at));
            at += len;
        }

        Ok(tokens)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Assoc;

    fn grammar() -> anyhow::Result<Grammar> {
        Grammar::new()
            .infix("+", 1, Assoc::Left)?
            .infix("-", 1, Assoc::Left)?
            .infix("*", 2, Assoc::Left)?
            .infix("/", 2, Assoc::Left)?
            .infix("^", 4, Assoc::Right)?
            .infix("\u{2227}", 2, Assoc::Left)?
            .infix("\\oplus", 1, Assoc::Left)?
            .infix("**", 4, Assoc::Right)
    }

    fn tokens(src: &str) -> Vec<Token> {
        grammar()
            .unwrap()
            .tokenize(src)
            .unwrap()
            .into_iter()
            .map(|(t, _)| t)
            .collect()
    }

    fn op(symbol: &str) -> Token {
        Token::Op(symbol.into())
    }

    #[test]
    fn tokenizes_operators_and_atoms() {
        // `\theta \wedge d`: identifiers and operators may be any unicode.
        assert_eq!(
            tokens("x_1 + 2.5*(y) - z/w^2, \u{3b8} \u{2227} d"),
            vec![
                Token::Ident("x_1".into()),
                op("+"),
                Token::Number("2.5".into()),
                op("*"),
                Token::LParen,
                Token::Ident("y".into()),
                Token::RParen,
                op("-"),
                Token::Ident("z".into()),
                op("/"),
                Token::Ident("w".into()),
                op("^"),
                Token::Number("2".into()),
                Token::Comma,
                Token::Ident("\u{3b8}".into()),
                op("\u{2227}"),
                Token::Ident("d".into()),
            ]
        );
    }

    #[test]
    fn matches_the_longest_operator() {
        assert_eq!(
            tokens("a ** b \\oplus c"),
            vec![
                Token::Ident("a".into()),
                op("**"),
                Token::Ident("b".into()),
                op("\\oplus"),
                Token::Ident("c".into()),
            ]
        );
        assert_eq!(
            tokens("a*b"),
            vec![Token::Ident("a".into()), op("*"), Token::Ident("b".into())]
        );
    }

    #[test]
    fn records_byte_offsets() -> anyhow::Result<()> {
        // `\theta` is two bytes.
        let offsets: Vec<usize> = grammar()?
            .tokenize("\u{3b8} + 12")?
            .into_iter()
            .map(|(_, at)| at)
            .collect();
        assert_eq!(offsets, vec![0, 3, 5]);
        Ok(())
    }

    #[test]
    fn a_trailing_dot_is_not_part_of_a_number() -> anyhow::Result<()> {
        assert_eq!(
            grammar()?.tokenize("1.x").unwrap_err(),
            ParseError::at(1, "unexpected `.`")
        );
        Ok(())
    }

    #[test]
    fn text_in_braces_is_one_literal_up_to_the_matching_brace() {
        assert_eq!(
            tokens("x + {0, {1}} * {}"),
            vec![
                Token::Ident("x".into()),
                op("+"),
                Token::Number("{0, {1}}".into()),
                op("*"),
                Token::Number("{}".into()),
            ]
        );
    }

    #[test]
    fn a_declared_operator_wins_over_an_opening_brace() -> anyhow::Result<()> {
        let grammar = Grammar::new().prefix("{|", 1)?;
        let tokens: Vec<Token> = grammar
            .tokenize("{| {1}")?
            .into_iter()
            .map(|(t, _)| t)
            .collect();
        assert_eq!(tokens, vec![op("{|"), Token::Number("{1}".into())]);
        Ok(())
    }

    #[test]
    fn rejects_a_brace_that_is_never_closed() -> anyhow::Result<()> {
        assert_eq!(
            grammar()?.tokenize("x + {0, {1}").unwrap_err(),
            ParseError::at(4, "unclosed `{`")
        );
        assert_eq!(
            grammar()?.tokenize("x }").unwrap_err(),
            ParseError::at(2, "unexpected `}`")
        );
        Ok(())
    }

    #[test]
    fn rejects_undeclared_symbols() -> anyhow::Result<()> {
        assert_eq!(
            grammar()?.tokenize("x $ y").unwrap_err(),
            ParseError::at(2, "unexpected `$`")
        );
        assert_eq!(
            Grammar::new().tokenize("x + y").unwrap_err(),
            ParseError::at(2, "unexpected `+`")
        );
        Ok(())
    }
}
