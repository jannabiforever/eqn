use std::fmt;

/// An untyped syntax tree. Operators are carried by their spelling: the
/// [`Grammar`](crate::Grammar) decided how they parse, and the lowering
/// decides what they mean.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Ast {
    /// A numeric literal, kept as written so the lowering decides how to
    /// read it.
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

    /// The literal `value` displays as, with a leading minus sign written
    /// as the prefix operator `negation`, as [`literal`](Self::literal)
    /// reads it: `3` or `-3`.
    pub fn literal_of(value: &impl fmt::Display, negation: &str) -> Self {
        let text = value.to_string();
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
