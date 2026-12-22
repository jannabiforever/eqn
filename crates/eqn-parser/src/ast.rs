use std::fmt;

/// An untyped syntax tree. Operators are carried by their spelling: the
/// [`Grammar`](crate::Grammar) decided how they parse, and the lowering
/// decides what they mean.
///
/// # Mental model
///
/// The shape of an expression and nothing more: seven kinds of node, no types
/// and no positions. It is what the parser returns and what a lowering
/// consumes; `2 x` and `2 * x` are the same node because juxtaposition is
/// read as the operator the grammar assigns it.
///
/// # Why this shape
///
/// The enum is closed on purpose. Every lowering must answer every kind of
/// node, so a type's notation is fully described by what its `from_ast`
/// accepts, and no node can slip through unhandled. Operators are carried by
/// spelling, not by an enum of known operators, which is what lets each
/// grammar bring its own. Groups are nodes, so the tree records what was
/// written and lowering, not parsing, chooses whether to look through it.
///
/// # Examples
///
/// Build a tree by hand and write it as source with a grammar, the way a
/// [`ToAst`](crate::ToAst) type does; unnecessary parentheses are dropped and
/// needed ones added:
///
/// ```
/// use eqn_parser::{Assoc, Ast, Grammar};
///
/// let grammar = Grammar::new()
///     .infix("+", 1, Assoc::Left)?
///     .infix("*", 2, Assoc::Left)?;
///
/// let (a, b, c) = (
///     || Ast::Ident("a".into()),
///     || Ast::Ident("b".into()),
///     || Ast::Ident("c".into()),
/// );
/// let sum = Ast::infix("+", a(), b());
///
/// assert_eq!(
///     grammar.unparse(&Ast::infix("*", sum.clone(), c())),
///     "(a + b) * c"
/// );
/// assert_eq!(grammar.unparse(&Ast::infix("+", sum, c())), "a + b + c");
/// # Ok::<(), anyhow::Error>(())
/// ```
///
/// # See also
///
/// [`Grammar::parse`](crate::Grammar::parse) makes one,
/// [`FromAst`](crate::FromAst) reads one, and [`ToAst`](crate::ToAst) writes
/// one.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum Ast {
    /// A literal, a numeral or text in braces, kept as written so the
    /// lowering decides how to read it.
    Number(String),
    /// An identifier, such as `x` or `\theta`.
    Ident(String),
    /// `f(a, b, ...)`
    Call(String, Vec<Ast>),
    /// A parenthesized expression.
    Group(Box<Ast>),
    /// `op a`
    Prefix(String, Box<Ast>),
    /// `a op b`. Juxtaposition appears as whichever operator the grammar
    /// assigned it.
    Infix(String, Box<Ast>, Box<Ast>),
    /// `a op`
    Postfix(String, Box<Ast>),
}

impl Ast {
    /// `lhs op rhs`
    pub fn infix(op: &str, lhs: Ast, rhs: Ast) -> Self {
        Self::Infix(op.to_owned(), Box::new(lhs), Box::new(rhs))
    }

    /// `(self)`
    pub fn grouped(self) -> Self {
        Self::Group(Box::new(self))
    }

    /// Whether `text` holds a space or a sign outside parentheses and
    /// braces and after its first character: the mark of a sum, which is
    /// more than one token.
    fn is_sum(text: &str) -> bool {
        let mut depth = usize::from(text.starts_with('{'));
        text.chars().skip(1).any(|c| {
            match c {
                '(' | '{' => depth += 1,
                ')' | '}' => depth = depth.saturating_sub(1),
                _ => {}
            }
            depth == 0 && matches!(c, ' ' | '+' | '-')
        })
    }

    /// The literal `value` displays as, with a leading minus sign written
    /// as the prefix operator `negation`, as [`literal`](Self::literal)
    /// reads it: `3` or `-3`. A value that displays as a sum, such as
    /// `1 + i`, is grouped whole, so that it stays one operand.
    pub fn literal_of(value: &impl fmt::Display, negation: &str) -> Self {
        let text = value.to_string();
        if Self::is_sum(&text) {
            return Self::Number(text).grouped();
        }
        match text.strip_prefix('-') {
            Some(magnitude) if !magnitude.is_empty() => Self::Prefix(
                negation.to_owned(),
                Box::new(Self::Number(magnitude.to_owned())),
            ),
            _ => Self::Number(text),
        }
    }

    /// The prefix operator `op` applied to `inner`, which is grouped when
    /// it is a numeral, so that `-(3)` is not read as the literal `-3`.
    pub fn prefixed(op: &str, inner: Ast) -> Self {
        let inner = match inner {
            Self::Number(_) => inner.grouped(),
            inner => inner,
        };
        Self::Prefix(op.to_owned(), Box::new(inner))
    }

    /// The text of a numeric literal, or of one under the prefix operator
    /// `negation`: `3` or `-3`.
    pub fn literal(&self, negation: &str) -> Option<String> {
        match self {
            Self::Number(text) => Some(text.clone()),
            Self::Prefix(op, inner) if op == negation => match inner.as_ref() {
                Self::Number(text) => Some(format!("-{text}")),
                _ => None,
            },
            _ => None,
        }
    }

    /// The value of an integer literal, possibly under `negation`.
    pub fn integer(&self, negation: &str) -> Option<isize> {
        self.literal(negation)?.parse().ok()
    }

    /// Flattens a left-to-right chain of infix operators into its operands.
    ///
    /// `role` classifies each operator: `None` ends the chain, `Some(false)`
    /// continues it and `Some(true)` continues it while marking the right
    /// operand as inverted (`a - b - c` is `a`, `-b`, `-c`). Parentheses are
    /// never looked through. A node that is not a chain yields itself.
    ///
    /// This is how a lowering turns the binary tree a parser must build into
    /// the n-ary node of a type that treats a sum or product as one
    /// operation:
    ///
    /// ```
    /// use eqn_parser::{Assoc, Ast, Grammar};
    ///
    /// let grammar = Grammar::new()
    ///     .infix("+", 1, Assoc::Left)?
    ///     .infix("-", 1, Assoc::Left)?
    ///     .infix("*", 2, Assoc::Left)?;
    ///
    /// let sum = |op: &str| match op {
    ///     "+" => Some(false),
    ///     "-" => Some(true),
    ///     _ => None,
    /// };
    /// let terms = grammar.parse("a - b + (c - d) - e * f")?.operands(sum);
    ///
    /// // The flags mark the negated terms; the group stays one term; the
    /// // product is not a chain of this role, so it ends the chain.
    /// let flags: Vec<bool> = terms.iter().map(|(negated, _)| *negated).collect();
    /// assert_eq!(flags, [false, true, false, true]);
    /// assert!(matches!(terms[2].1, Ast::Group(_)));
    /// assert_eq!(terms[3].1.to_string(), "e * f");
    /// # Ok::<(), anyhow::Error>(())
    /// ```
    pub fn operands(self, role: impl Fn(&str) -> Option<bool>) -> Vec<(bool, Ast)> {
        let mut out = Vec::new();
        self.collect_operands(&role, false, &mut out);
        out
    }

    fn collect_operands(
        self,
        role: &impl Fn(&str) -> Option<bool>,
        inverted: bool,
        out: &mut Vec<(bool, Ast)>,
    ) {
        match self {
            Self::Infix(op, lhs, rhs) => match role(&op) {
                Some(inverse) => {
                    lhs.collect_operands(role, inverted, out);
                    rhs.collect_operands(role, inverted ^ inverse, out);
                }
                None => out.push((inverted, Self::Infix(op, lhs, rhs))),
            },
            ast => out.push((inverted, ast)),
        }
    }
}

/// Renders the tree back into source form. Juxtaposition prints as the
/// operator it stands for.
impl fmt::Display for Ast {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Number(text) | Self::Ident(text) => f.write_str(text),
            Self::Call(name, args) => {
                write!(f, "{name}(")?;
                for (i, arg) in args.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    arg.fmt(f)?;
                }
                f.write_str(")")
            }
            Self::Group(inner) => write!(f, "({inner})"),
            Self::Prefix(op, inner) => write!(f, "{op}{inner}"),
            Self::Infix(op, lhs, rhs) => write!(f, "{lhs} {op} {rhs}"),
            Self::Postfix(op, inner) => write!(f, "{inner}{op}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_literal_that_displays_as_a_sum_is_grouped_whole() {
        for text in ["1 + i", "-1 - i", "1/2 + 1/2*sqrt(3)*i", "a-b"] {
            assert_eq!(
                Ast::literal_of(&text, "-"),
                Ast::Number(text.to_owned()).grouped()
            );
        }
    }

    #[test]
    fn a_literal_that_is_one_token_or_a_product_is_not_grouped() {
        for text in [
            "3",
            "3/2",
            "2*sqrt(3)",
            "RootOf(x^3 - 2, 0)",
            "sqrt(2)",
            "{0, 2}",
            "{}",
        ] {
            assert_eq!(Ast::literal_of(&text, "-"), Ast::Number(text.to_owned()));
        }
        assert_eq!(
            Ast::literal_of(&"-3/2", "-"),
            Ast::Prefix("-".to_owned(), Box::new(Ast::Number("3/2".to_owned())))
        );
    }
}
