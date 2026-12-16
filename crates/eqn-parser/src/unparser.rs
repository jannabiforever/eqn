//! The inverse of the parser: an [`Ast`] written back as source text that
//! parses to the same tree, with only the parentheses it needs.

use std::fmt;

use crate::Grammar;
use crate::ast::Ast;
use crate::grammar::{Role, Trailing};

impl Grammar {
    /// The source text of `ast` in this grammar: [`parse`](Self::parse)
    /// reads it back as `ast`, with [`Ast::Group`] nodes only where the
    /// text needs parentheses. Groups already in `ast` are kept.
    ///
    /// Operators print by their own spelling, juxtaposition included, and
    /// an operator the grammar does not declare is parenthesized with its
    /// operands.
    pub fn unparse(&self, ast: &Ast) -> String {
        let mut out = String::new();
        // NOTE: writing to a `String` cannot fail.
        let _ = self.write(ast, &mut out);
        out
    }

    /// Writes [`unparse`](Self::unparse)'s text of `ast` to `out`.
    pub fn write(&self, ast: &Ast, out: &mut dyn fmt::Write) -> fmt::Result {
        self.write_in(ast, 0, 0, out)
    }

    /// Writes `ast` where the parser would read it with `expr(min)` and
    /// where the next operator in the text, if any, binds its left operand
    /// with power `follow`: a node is grouped exactly when the parser would
    /// otherwise attach it to something else.
    fn write_in(&self, ast: &Ast, min: u16, follow: u16, out: &mut dyn fmt::Write) -> fmt::Result {
        match ast {
            Ast::Number(text) | Ast::Ident(text) => out.write_str(text),
            Ast::Call(name, args) => {
                write!(out, "{name}(")?;
                for (i, arg) in args.iter().enumerate() {
                    if i > 0 {
                        out.write_str(", ")?;
                    }
                    self.write(arg, out)?;
                }
                out.write_str(")")
            }
            Ast::Group(inner) => self.grouped(inner, out),
            Ast::Prefix(op, inner) => {
                let Some(power) = self.prefix_power(op) else {
                    return self.grouped(ast, out);
                };
                // NOTE: an operator after the operand would continue it.
                if follow >= power {
                    return self.grouped(ast, out);
                }
                out.write_str(op)?;
                Self::separate(op, out)?;
                self.write_in(inner, power, follow, out)
            }
            Ast::Infix(op, lhs, rhs) => {
                let Some(Trailing::Infix { left, right }) = self.trailing(op) else {
                    return self.undeclared(op, &[lhs, rhs], out);
                };
                if left < min || follow >= right {
                    return self.grouped(ast, out);
                }
                self.write_in(lhs, min, left, out)?;
                if self.is_tight(op) {
                    out.write_str(op)?;
                    Self::separate(op, out)?;
                } else {
                    write!(out, " {op} ")?;
                }
                match rhs.as_ref() {
                    Ast::Prefix(..) if self.groups_negative_factors(op) => self.grouped(rhs, out),
                    rhs => self.write_in(rhs, right, follow, out),
                }
            }
            Ast::Postfix(op, inner) => {
                let Some(Trailing::Postfix { left }) = self.trailing(op) else {
                    return self.undeclared(op, &[inner], out);
                };
                if left < min {
                    return self.grouped(ast, out);
                }
                self.write_in(inner, min, left, out)?;
                out.write_str(op)
            }
        }
    }

    fn grouped(&self, ast: &Ast, out: &mut dyn fmt::Write) -> fmt::Result {
        out.write_str("(")?;
        self.write(ast, out)?;
        out.write_str(")")
    }

    /// `(a op b)` for an operator this grammar cannot parse, with every
    /// compound operand grouped.
    fn undeclared(&self, op: &str, operands: &[&Ast], out: &mut dyn fmt::Write) -> fmt::Result {
        out.write_str("(")?;
        for (i, operand) in operands.iter().enumerate() {
            if i > 0 {
                write!(out, " {op} ")?;
            }
            self.write_in(operand, u16::MAX, u16::MAX, out)?;
        }
        if operands.len() == 1 {
            out.write_str(op)?;
        }
        out.write_str(")")
    }

    /// A space after an operator spelled with a trailing letter, such as
    /// `\neg`, so that it does not run into an identifier.
    fn separate(op: &str, out: &mut dyn fmt::Write) -> fmt::Result {
        if op.ends_with(|c: char| c.is_alphanumeric()) {
            out.write_str(" ")?;
        }
        Ok(())
    }

    /// Whether `op` is written without spaces: a one-character product,
    /// quotient or power, as in `2*x^2/y`.
    fn is_tight(&self, op: &str) -> bool {
        op.chars().count() == 1
            && matches!(
                self.role_of(op),
                Some(Role::Product { .. } | Role::Quotient | Role::Power | Role::Multiple)
            )
    }

    /// Whether a prefix operand on the right of `op` is parenthesized,
    /// `x*(-3)` rather than `x*-3`, for legibility only.
    fn groups_negative_factors(&self, op: &str) -> bool {
        matches!(
            self.role_of(op),
            Some(Role::Product { .. } | Role::Quotient)
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Assoc;

    fn grammar() -> anyhow::Result<Grammar> {
        Grammar::new()
            .infix("=", 0, Assoc::Left)?
            .infix("+", 1, Assoc::Left)?
            .infix("-", 1, Assoc::Left)?
            .infix("*", 2, Assoc::Left)?
            .infix("/", 2, Assoc::Left)?
            .juxtaposition("*")?
            .prefix("-", 3)?
            .prefix("~", 0)?
            .infix("^", 4, Assoc::Right)?
            .postfix("!", 5)?
            .prefix("\\neg", 3)?
            .role("+", Role::Sum)?
            .role("-", Role::Difference)?
            .role("*", Role::Product { commutative: true })?
            .role("/", Role::Quotient)?
            .role("^", Role::Power)
    }

    fn strip_groups(ast: Ast) -> Ast {
        let strip = |a: Box<Ast>| Box::new(strip_groups(*a));
        match ast {
            Ast::Group(inner) => strip_groups(*inner),
            Ast::Prefix(op, a) => Ast::Prefix(op, strip(a)),
            Ast::Postfix(op, a) => Ast::Postfix(op, strip(a)),
            Ast::Infix(op, a, b) => Ast::Infix(op, strip(a), strip(b)),
            Ast::Call(name, args) => Ast::Call(name, args.into_iter().map(strip_groups).collect()),
            leaf => leaf,
        }
    }

    /// A xorshift generator, so the property test needs no dependency.
    struct Random(u64);

    impl Random {
        fn below(&mut self, n: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            (self.0 % n as u64) as usize
        }

        fn ast(&mut self, depth: usize) -> Ast {
            let boxed = |r: &mut Self| Box::new(r.ast(depth - 1));
            match if depth == 0 {
                self.below(2)
            } else {
                self.below(9)
            } {
                0 => Ast::Number(self.below(10).to_string()),
                1 => Ast::Ident(["x", "y", "z"][self.below(3)].to_owned()),
                2 => Ast::Call(
                    "f".to_owned(),
                    vec![self.ast(depth - 1), self.ast(depth - 1)],
                ),
                3 => Ast::Prefix(["-", "~", "\\neg"][self.below(3)].to_owned(), boxed(self)),
                4 => Ast::Postfix("!".to_owned(), boxed(self)),
                _ => {
                    let op = ["=", "+", "-", "*", "/", "^"][self.below(6)].to_owned();
                    Ast::Infix(op, boxed(self), boxed(self))
                }
            }
        }
    }

    #[test]
    fn unparsed_text_parses_back_to_the_same_tree() -> anyhow::Result<()> {
        let grammar = grammar()?;
        let mut random = Random(0x9E37_79B9_7F4A_7C15);
        for _ in 0..5000 {
            let ast = random.ast(4);
            let text = grammar.unparse(&ast);
            let parsed = grammar
                .parse(&text)
                .map_err(|e| anyhow::anyhow!("{text}: {e}"))?;
            assert_eq!(strip_groups(parsed), ast, "{text}");
        }
        Ok(())
    }

    #[test]
    fn only_needed_parentheses_are_written() -> anyhow::Result<()> {
        let grammar = grammar()?;
        for text in [
            "a + b + c",
            "a + (b + c)",
            "a - (b - c)",
            "(a + b)*c",
            "a^b^c",
            "(a^b)^c",
            "-a^2",
            "(-a)^2",
            "-(a*b)",
            "-a*b",
            "a*(-b)",
            "a + -b",
            "a - -b",
            "(~a) + b",
            "~a + b",
            "x! + y",
            "(-x)!",
            "-x^2!",
            "\\neg x + y",
            "f(a + b, c)*2",
            "a + b = c*d",
        ] {
            assert_eq!(grammar.unparse(&grammar.parse(text)?), text);
        }
        Ok(())
    }
}
