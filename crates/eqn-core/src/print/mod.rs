use std::fmt;

/// LaTeX, in a configurable style.
pub mod latex;
/// The plain-text syntax the parsers read.
pub mod plain;

use latex::LatexPrinter;
use plain::Plain;

// ================================================================================
// Precedence
// ================================================================================

/// How tightly a printed expression binds, from loosest to tightest: sums,
/// products, prefix operators, powers, and atoms. An operand is grouped
/// when it binds looser than its position requires.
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
    /// A name, a numeral, a call or a grouped expression.
    Atom,
}

impl Precedence {
    /// The precedence of a leaf printed as `text`. A name or a numeral is an
    /// atom and a negated one is a prefix application; any other text is
    /// grouped wherever it is an operand.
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
}

// ================================================================================
// The neutral tree
// ================================================================================

/// A mathematical expression as it is to be written, independent of any
/// notation: the tree every expression type lowers to ([`ToMath`]) and every
/// [`Printer`] writes. A node says what is written, not what it means, so
/// two expressions that print alike lower alike.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Math {
    /// A numeral, or any other leaf given as text.
    Number(String),
    /// A named variable.
    Symbol(String),
    /// `-a`
    Neg(Box<Math>),
    /// `a_1 + ... + a_n`; a negated term reads as subtracted.
    Sum(Vec<Math>),
    /// `a_1 a_2 ... a_n`, in order.
    Product {
        /// The factors. A [`Math::Reciprocal`] or [`Math::Inverse`] after
        /// the first reads as a division.
        factors: Vec<Math>,
        /// Whether the factors commute, so that a printer may regroup them,
        /// for instance under one fraction bar.
        commutative: bool,
    },
    /// `1 / a` in a field.
    Reciprocal(Box<Math>),
    /// `a^{-1}` in a group.
    Inverse(Box<Math>),
    /// The constant `n / d`.
    Ratio(Box<Math>, Box<Math>),
    /// `a^{n}`
    Power(Box<Math>, Box<Math>),
    /// The multiple `n a` of an element of an additive group.
    Multiple(Box<Math>, Box<Math>),
    /// The operands joined by an operation symbol with no standard
    /// notation, `a_1 SYMBOL ... SYMBOL a_n`.
    Operation(String, Vec<Math>),
    /// The named function applied to its arguments, `f(a_1, ..., a_n)`.
    Apply(String, Vec<Math>),
    /// The derivative of the first expression with respect to the second.
    Derivative(Box<Math>, Box<Math>),
    /// The exterior derivative `d a`.
    Differential(Box<Math>),
    /// The wedge product `a_1 \wedge ... \wedge a_n`.
    Wedge(Vec<Math>),
    /// The equation `a = b`.
    Equation(Box<Math>, Box<Math>),
}

impl Math {
    /// The leaf printed as `value` displays, with a leading minus sign split
    /// off as a [`Math::Neg`]: how a type with only a [`fmt::Display`]
    /// implements [`ToMath`].
    pub fn leaf(value: &impl fmt::Display) -> Self {
        let text = value.to_string();
        match text.strip_prefix('-') {
            Some(magnitude) if !magnitude.is_empty() => {
                Self::Neg(Box::new(Self::Number(magnitude.to_owned())))
            }
            _ => Self::Number(text),
        }
    }

    /// Writes the tree with `printer`, dispatching each node to the
    /// printer method of its kind.
    pub fn write(&self, printer: &dyn Printer, out: &mut dyn fmt::Write) -> fmt::Result {
        let p = printer;
        match self {
            Self::Number(text) => p.number(p, text, out),
            Self::Symbol(name) => p.symbol(p, name, out),
            Self::Neg(inner) => p.neg(p, inner, out),
            Self::Sum(terms) => p.sum(p, terms, out),
            Self::Product {
                factors,
                commutative,
            } => p.product(p, factors, *commutative, out),
            Self::Reciprocal(inner) => p.reciprocal(p, inner, out),
            Self::Inverse(inner) => p.inverse(p, inner, out),
            Self::Ratio(numerator, denominator) => p.ratio(p, numerator, denominator, out),
            Self::Power(base, exponent) => p.power(p, base, exponent, out),
            Self::Multiple(base, multiplier) => p.multiple(p, base, multiplier, out),
            Self::Operation(symbol, operands) => p.operation(p, symbol, operands, out),
            Self::Apply(name, arguments) => p.apply(p, name, arguments, out),
            Self::Derivative(of, with_respect_to) => p.derivative(p, of, with_respect_to, out),
            Self::Differential(inner) => p.differential(p, inner, out),
            Self::Wedge(factors) => p.wedge(p, factors, out),
            Self::Equation(lhs, rhs) => p.equation(p, lhs, rhs, out),
        }
    }

    /// The tree as `printer` writes it, as a string.
    pub fn printed(&self, printer: &dyn Printer) -> String {
        let mut out = String::new();
        // NOTE: writing to a `String` cannot fail.
        let _ = self.write(printer, &mut out);
        out
    }
}

// ================================================================================
// Lowering
// ================================================================================

/// A value that can be written as mathematics: it lowers to a [`Math`] tree,
/// and any [`Printer`] writes that tree.
pub trait ToMath {
    /// The value as a neutral expression tree.
    fn to_math(&self) -> Math;

    /// The value as `printer` writes it, as a [`fmt::Display`].
    fn printed_with<'p, P: Printer>(&self, printer: &'p P) -> Printed<'p, P> {
        Printed {
            math: self.to_math(),
            printer,
        }
    }

    /// The value as LaTeX in the default style, SymPy's `latex(expr)`:
    /// `expr.latex().to_string()`. For another style, use
    /// [`printed_with`](Self::printed_with) and a configured
    /// [`LatexPrinter`].
    fn latex(&self) -> Printed<'static, LatexPrinter> {
        self.printed_with(&LatexPrinter::DEFAULT)
    }
}

impl<T: ToMath + ?Sized> ToMath for &T {
    fn to_math(&self) -> Math {
        (**self).to_math()
    }
}

/// A lowered value together with the printer that writes it.
pub struct Printed<'p, P> {
    math: Math,
    printer: &'p P,
}

impl<P: Printer> fmt::Display for Printed<'_, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.math.write(self.printer, f)
    }
}

/// Integers lower to their numerals.
macro_rules! impl_to_math_for_integers {
    ($($t:ty),*) => {$(
        impl ToMath for $t {
            fn to_math(&self) -> Math {
                Math::leaf(self)
            }
        }
    )*};
}

impl_to_math_for_integers!(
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

// ================================================================================
// Printers
// ================================================================================

/// A notation for [`Math`] trees: one method per kind of node.
///
/// Every method receives `p`, the printer the whole tree is written with,
/// and writes its children through it ([`Math::write`] or
/// [`operand`](Self::operand)), so a printer that overrides one method
/// still has its override applied at every depth. A method it does not
/// override is answered by [`fallback`](Self::fallback). To change one
/// thing about LaTeX output, wrap a [`LatexPrinter`], return it from
/// `fallback`, and override the one method.
pub trait Printer {
    /// The printer that answers every method this one does not override.
    fn fallback(&self) -> &dyn Printer {
        &Plain
    }

    /// How tightly `math` binds as this notation writes it.
    fn precedence(&self, p: &dyn Printer, math: &Math) -> Precedence {
        self.fallback().precedence(p, math)
    }

    /// `math` in a position that needs `needed`: grouped when it binds
    /// looser.
    fn operand(
        &self,
        p: &dyn Printer,
        math: &Math,
        needed: Precedence,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        if p.precedence(p, math) < needed {
            p.group(p, math, out)
        } else {
            math.write(p, out)
        }
    }

    /// `math` in parentheses.
    fn group(&self, p: &dyn Printer, math: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        self.fallback().group(p, math, out)
    }

    /// See [`Math::Number`].
    fn number(&self, p: &dyn Printer, text: &str, out: &mut dyn fmt::Write) -> fmt::Result {
        self.fallback().number(p, text, out)
    }

    /// See [`Math::Symbol`].
    fn symbol(&self, p: &dyn Printer, name: &str, out: &mut dyn fmt::Write) -> fmt::Result {
        self.fallback().symbol(p, name, out)
    }

    /// See [`Math::Neg`].
    fn neg(&self, p: &dyn Printer, inner: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        self.fallback().neg(p, inner, out)
    }

    /// See [`Math::Sum`].
    fn sum(&self, p: &dyn Printer, terms: &[Math], out: &mut dyn fmt::Write) -> fmt::Result {
        self.fallback().sum(p, terms, out)
    }

    /// See [`Math::Product`].
    fn product(
        &self,
        p: &dyn Printer,
        factors: &[Math],
        commutative: bool,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        self.fallback().product(p, factors, commutative, out)
    }

    /// See [`Math::Reciprocal`].
    fn reciprocal(&self, p: &dyn Printer, inner: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        self.fallback().reciprocal(p, inner, out)
    }

    /// See [`Math::Inverse`].
    fn inverse(&self, p: &dyn Printer, inner: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        self.fallback().inverse(p, inner, out)
    }

    /// See [`Math::Ratio`].
    fn ratio(
        &self,
        p: &dyn Printer,
        numerator: &Math,
        denominator: &Math,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        self.fallback().ratio(p, numerator, denominator, out)
    }

    /// See [`Math::Power`].
    fn power(
        &self,
        p: &dyn Printer,
        base: &Math,
        exponent: &Math,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        self.fallback().power(p, base, exponent, out)
    }

    /// See [`Math::Multiple`].
    fn multiple(
        &self,
        p: &dyn Printer,
        base: &Math,
        multiplier: &Math,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        self.fallback().multiple(p, base, multiplier, out)
    }

    /// See [`Math::Operation`].
    fn operation(
        &self,
        p: &dyn Printer,
        symbol: &str,
        operands: &[Math],
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        self.fallback().operation(p, symbol, operands, out)
    }

    /// See [`Math::Apply`].
    fn apply(
        &self,
        p: &dyn Printer,
        name: &str,
        arguments: &[Math],
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        self.fallback().apply(p, name, arguments, out)
    }

    /// See [`Math::Derivative`].
    fn derivative(
        &self,
        p: &dyn Printer,
        of: &Math,
        with_respect_to: &Math,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        self.fallback().derivative(p, of, with_respect_to, out)
    }

    /// See [`Math::Differential`].
    fn differential(&self, p: &dyn Printer, inner: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        self.fallback().differential(p, inner, out)
    }

    /// See [`Math::Wedge`].
    fn wedge(&self, p: &dyn Printer, factors: &[Math], out: &mut dyn fmt::Write) -> fmt::Result {
        self.fallback().wedge(p, factors, out)
    }

    /// See [`Math::Equation`].
    fn equation(
        &self,
        p: &dyn Printer,
        lhs: &Math,
        rhs: &Math,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        self.fallback().equation(p, lhs, rhs, out)
    }
}

#[cfg(test)]
mod tests;
