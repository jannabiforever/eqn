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

    /// Writes `operand` as LaTeX in a position that needs `needed`:
    /// between `\left(` and `\right)` when it binds looser.
    pub fn write_latex<T: Latex + ?Sized>(
        f: &mut fmt::Formatter<'_>,
        needed: Self,
        operand: &T,
    ) -> fmt::Result {
        if operand.latex_precedence() < needed {
            write!(f, "\\left({}\\right)", operand.latex())
        } else {
            operand.fmt_latex(f)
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

/// A value with a LaTeX rendering, SymPy's `latex(expr)`. The output is
/// math-mode source without delimiters, ready for `$...$`.
pub trait Latex {
    /// Writes the value as LaTeX.
    fn fmt_latex(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result;

    /// How tightly the rendering binds, for the parentheses an enclosing
    /// expression puts around it.
    fn latex_precedence(&self) -> Precedence {
        Precedence::Atom
    }

    /// The LaTeX rendering, as a value that implements [`fmt::Display`]:
    /// `expr.latex().to_string()`.
    fn latex(&self) -> InLatex<'_, Self> {
        InLatex(self)
    }
}

/// A value displayed as its LaTeX rendering; see [`Latex::latex`].
pub struct InLatex<'a, T: ?Sized>(&'a T);

impl<T: Latex + ?Sized> fmt::Display for InLatex<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt_latex(f)
    }
}

impl<T: Latex + ?Sized> Latex for &T {
    fn fmt_latex(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        (**self).fmt_latex(f)
    }

    fn latex_precedence(&self) -> Precedence {
        (**self).latex_precedence()
    }
}

/// The rendered factors of a product, side by side as LaTeX writes them,
/// with `\cdot` before a factor that starts with a numeral or a sign, which
/// would otherwise run into the one before it (`2 \cdot 3`, `x \cdot -1`).
pub struct Juxtaposition(pub Vec<String>);

impl fmt::Display for Juxtaposition {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, factor) in self.0.iter().enumerate() {
            if i > 0 {
                let numeric = factor.starts_with(|c: char| c.is_ascii_digit() || c == '-');
                f.write_str(if numeric { " \\cdot " } else { " " })?;
            }
            f.write_str(factor)?;
        }
        Ok(())
    }
}

/// The rendered terms of a sum, each joined by `+`, or by `-` when it
/// renders with a leading minus sign.
pub struct Terms(pub Vec<String>);

impl fmt::Display for Terms {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, term) in self.0.iter().enumerate() {
            match term.strip_prefix('-') {
                Some(magnitude) if i > 0 => write!(f, " - {magnitude}")?,
                _ if i > 0 => write!(f, " + {term}")?,
                _ => f.write_str(term)?,
            }
        }
        Ok(())
    }
}

/// Renders `operand` as LaTeX for a position that needs `needed`, as text.
pub struct Operand<'a, T: ?Sized>(pub &'a T, pub Precedence);

impl<T: Latex + ?Sized> fmt::Display for Operand<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Precedence::write_latex(f, self.1, self.0)
    }
}

/// Integers render as their numerals; a negative one binds like a prefix
/// minus.
macro_rules! impl_latex_for_integers {
    ($($t:ty),*) => {$(
        impl Latex for $t {
            fn fmt_latex(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                fmt::Display::fmt(self, f)
            }

            fn latex_precedence(&self) -> Precedence {
                Precedence::of_leaf(&self.to_string())
            }
        }
    )*};
}

impl_latex_for_integers!(
    i8,
    i16,
    i32,
    i64,
    i128,
    isize,
    u8,
    u16,
    u32,
    u64,
    u128,
    usize,
    num_bigint::BigUint,
    num_bigint::BigInt
);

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

    #[test]
    fn numerals_and_signs_are_separated_by_a_dot_and_letters_are_not() {
        let parts = |v: &[&str]| v.iter().map(ToString::to_string).collect::<Vec<_>>();
        assert_eq!(Juxtaposition(parts(&["2", "x", "y"])).to_string(), "2 x y");
        assert_eq!(
            Juxtaposition(parts(&["x", "2", "-y"])).to_string(),
            "x \\cdot 2 \\cdot -y"
        );
        assert_eq!(
            Terms(parts(&["-x", "2 y", "-3"])).to_string(),
            "-x + 2 y - 3"
        );
    }

    #[test]
    fn a_negative_integer_binds_like_a_prefix_minus() {
        assert_eq!((-3i64).latex().to_string(), "-3");
        assert_eq!((-3i64).latex_precedence(), Precedence::Prefix);
        assert_eq!(crate::set::Z::from(12).latex_precedence(), Precedence::Atom);
    }
}
