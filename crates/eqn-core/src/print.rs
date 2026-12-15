use std::fmt;

/// How tightly a printed expression binds, from loosest to tightest. The
/// levels are those every expression grammar in the workspace shares: sums,
/// products, prefix operators, powers, and atoms. An operand is
/// parenthesized when it binds looser than its position requires.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Precedence {
    /// `a + b`, and anything not known to bind tighter.
    Sum,
    /// `a * b`
    Product,
    /// `-a`
    Prefix,
    /// `a^n`
    Power,
    /// A name, a numeral, a call or a parenthesized expression.
    Atom,
}

impl Precedence {
    /// The precedence of a leaf printed as `text`. A name or a numeral is an
    /// atom and a negated one is a prefix application; any other text, such
    /// as `3/4` or a whole polynomial, is parenthesized wherever it is an
    /// operand.
    pub fn of_leaf(text: &str) -> Self {
        let is_atom = |s: &str| {
            !s.is_empty()
                && s.chars()
                    .all(|c| c.is_alphanumeric() || c == '_' || c == '.')
        };
        if is_atom(text) {
            Self::Atom
        } else if text.strip_prefix('-').is_some_and(is_atom) {
            Self::Prefix
        } else {
            Self::Sum
        }
    }

    /// Writes `operand`, which binds at `self`, in a position that needs
    /// `needed`: parenthesized when `self` binds looser.
    pub fn write(
        self,
        f: &mut fmt::Formatter<'_>,
        needed: Self,
        operand: &impl fmt::Display,
    ) -> fmt::Result {
        if self < needed {
            write!(f, "({operand})")
        } else {
            write!(f, "{operand}")
        }
    }
}

/// An infix operator symbol as it is printed between two operands: tight for
/// a product or a quotient (`2*x`, `x/y`), spaced otherwise (`x + y`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Infix<'a>(pub &'a str);

impl fmt::Display for Infix<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            "*" | "/" => f.write_str(self.0),
            symbol => write!(f, " {symbol} "),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_and_numerals_are_atoms_and_only_their_negations_are_prefix() {
        for atom in ["x", "x_1", "42", "2.5", "alpha"] {
            assert_eq!(Precedence::of_leaf(atom), Precedence::Atom);
            assert_eq!(Precedence::of_leaf(&format!("-{atom}")), Precedence::Prefix);
        }
        for composite in ["3/4", "x + 1", "-x + 1", "", "-"] {
            assert_eq!(Precedence::of_leaf(composite), Precedence::Sum);
        }
    }
}
