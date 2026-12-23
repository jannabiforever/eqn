use std::fmt;

use super::latex::LatexPrinter;
use super::{Math, Precedence, Printer};

/// Plain text with Unicode mathematical notation, for terminals and
/// documents that are not typeset: integer exponents as superscripts, `\cdot`
/// between factors, Greek names as letters, digits after a name as
/// subscripts, `\wedge` and `\vee` for the lattice operations, and `\sqrt{}`
/// for the power `1/2`. The text is for reading and is not meant to be parsed
/// back; [`Display`](fmt::Display) is the notation that is.
///
/// # Mental model
///
/// The same [`Math`] tree that [`LatexPrinter`] writes, set in a notation
/// that needs no typesetting. A construct with no one-line Unicode form, such
/// as a stacked fraction or a matrix, is written inline, so nothing is
/// drawn in two dimensions.
///
/// # Why this shape
///
/// A printer only chooses how the nodes of a tree are written, so adding this
/// notation changes neither an expression type nor its lowering: every type
/// that lowers to [`Math`] is printed by it as it is by any other printer.
///
/// # Examples
///
/// ```
/// use eqn_core::print::Math;
/// use eqn_core::print::unicode::UnicodePrinter;
///
/// let x = || Box::new(Math::Symbol("x".to_owned()));
/// let square = Math::Power(x(), Box::new(Math::Number("2".to_owned())));
/// let sum = Math::Sum(vec![square, Math::Symbol("theta1".to_owned())]);
/// assert_eq!(
///     sum.printed(&UnicodePrinter::DEFAULT),
///     "x\u{b2} + \u{3b8}\u{2081}"
/// );
/// ```
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct UnicodePrinter {
    /// Whether a commutative product with reciprocals or negative powers is
    /// written over one slash, `x/y^{2}`, rather than as `x \cdot y^{-2}`.
    pub fold_fractions: bool,
    /// Whether a join, a meet and a complement are written as the union, the
    /// intersection and the complement of sets, rather than as `\vee`,
    /// `\wedge` and `\neg`.
    pub joins_as_unions: bool,
}

impl Default for UnicodePrinter {
    fn default() -> Self {
        Self::DEFAULT
    }
}

impl UnicodePrinter {
    /// Folded fractions and joins written as `\vee`.
    pub const DEFAULT: Self = Self {
        fold_fractions: true,
        joins_as_unions: false,
    };

    /// The multiplication dot.
    const DOT: &'static str = "\u{b7}";

    /// The names of the Greek letters, and the letters.
    const GREEK: [(&'static str, char); 36] = [
        ("alpha", '\u{3b1}'),
        ("beta", '\u{3b2}'),
        ("gamma", '\u{3b3}'),
        ("delta", '\u{3b4}'),
        ("epsilon", '\u{3b5}'),
        ("varepsilon", '\u{3f5}'),
        ("zeta", '\u{3b6}'),
        ("eta", '\u{3b7}'),
        ("theta", '\u{3b8}'),
        ("iota", '\u{3b9}'),
        ("kappa", '\u{3ba}'),
        ("lambda", '\u{3bb}'),
        ("mu", '\u{3bc}'),
        ("nu", '\u{3bd}'),
        ("xi", '\u{3be}'),
        ("pi", '\u{3c0}'),
        ("rho", '\u{3c1}'),
        ("sigma", '\u{3c3}'),
        ("tau", '\u{3c4}'),
        ("upsilon", '\u{3c5}'),
        ("phi", '\u{3c6}'),
        ("varphi", '\u{3d5}'),
        ("chi", '\u{3c7}'),
        ("psi", '\u{3c8}'),
        ("omega", '\u{3c9}'),
        ("Gamma", '\u{393}'),
        ("Delta", '\u{394}'),
        ("Theta", '\u{398}'),
        ("Lambda", '\u{39b}'),
        ("Xi", '\u{39e}'),
        ("Pi", '\u{3a0}'),
        ("Sigma", '\u{3a3}'),
        ("Upsilon", '\u{3a5}'),
        ("Phi", '\u{3a6}'),
        ("Psi", '\u{3a8}'),
        ("Omega", '\u{3a9}'),
    ];

    /// The superscript digits `0` to `9`.
    const SUPERSCRIPT_DIGITS: [char; 10] = [
        '\u{2070}', '\u{b9}', '\u{b2}', '\u{b3}', '\u{2074}', '\u{2075}', '\u{2076}', '\u{2077}',
        '\u{2078}', '\u{2079}',
    ];

    /// The subscript digits `0` to `9`.
    const SUBSCRIPT_DIGITS: [char; 10] = [
        '\u{2080}', '\u{2081}', '\u{2082}', '\u{2083}', '\u{2084}', '\u{2085}', '\u{2086}',
        '\u{2087}', '\u{2088}', '\u{2089}',
    ];

    /// The superscript minus sign.
    const SUPERSCRIPT_MINUS: char = '\u{207b}';

    /// The superscript letter c, which marks a complement.
    const SUPERSCRIPT_C: char = '\u{1d9c}';

    /// `digits` as superscripts, when it is a nonempty run of decimal digits.
    fn superscript_digits(digits: &str) -> Option<String> {
        digits
            .chars()
            .map(|c| c.to_digit(10).map(|d| Self::SUPERSCRIPT_DIGITS[d as usize]))
            .collect::<Option<String>>()
            .filter(|text| !text.is_empty())
    }

    /// `digits` as subscripts, when it is a nonempty run of decimal digits.
    fn subscript_digits(digits: &str) -> Option<String> {
        digits
            .chars()
            .map(|c| c.to_digit(10).map(|d| Self::SUBSCRIPT_DIGITS[d as usize]))
            .collect::<Option<String>>()
            .filter(|text| !text.is_empty())
    }

    /// The exponent as superscripts, when it is an integer numeral, possibly
    /// negated.
    fn superscript(exponent: &Math) -> Option<String> {
        match exponent {
            Math::Number(digits) => Self::superscript_digits(digits),
            Math::Neg(magnitude) => match magnitude.as_ref() {
                Math::Number(digits) => Self::superscript_digits(digits)
                    .map(|text| format!("{}{text}", Self::SUPERSCRIPT_MINUS)),
                _ => None,
            },
            _ => None,
        }
    }

    /// The factors as text, the way each is written in a product: the first
    /// one grouped unless it is a prefix expression at least, and the others
    /// unless they are powers at least.
    fn rendered(p: &dyn Printer, factors: &[Math]) -> Result<Vec<String>, fmt::Error> {
        factors
            .iter()
            .enumerate()
            .map(|(i, factor)| {
                let needed = if i == 0 {
                    Precedence::Prefix
                } else {
                    Precedence::Power
                };
                let mut text = String::new();
                p.operand(p, factor, needed, &mut text).map(|()| text)
            })
            .collect()
    }

    /// `factors` as a product, a leading `-1` written as a sign only.
    fn dotted(p: &dyn Printer, factors: &[Math], out: &mut dyn fmt::Write) -> fmt::Result {
        let rendered = Self::rendered(p, factors)?;
        match rendered.split_first() {
            Some((sign, rest)) if !rest.is_empty() && sign == "-1" => {
                out.write_str("-")?;
                out.write_str(&rest.join(Self::DOT))
            }
            _ => out.write_str(&rendered.join(Self::DOT)),
        }
    }

    /// Whether a product is written over a slash.
    fn folds(&self, factors: &[Math], commutative: bool) -> bool {
        self.fold_fractions
            && commutative
            && factors
                .iter()
                .any(|f| LatexPrinter::denominator_factor(f).is_some())
    }

    /// The operands joined by `symbol`, each grouped when it binds looser
    /// than `needed`.
    fn joined(
        p: &dyn Printer,
        operands: &[Math],
        symbol: &str,
        needed: Precedence,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        for (i, operand) in operands.iter().enumerate() {
            if i > 0 {
                write!(out, " {symbol} ")?;
            }
            p.operand(p, operand, needed, out)?;
        }
        Ok(())
    }
}

/// Overrides every [`Printer`] method, so it ends every
/// [`fallback`](Printer::fallback) chain.
impl Printer for UnicodePrinter {
    fn fallback(&self) -> &dyn Printer {
        self
    }

    fn precedence(&self, p: &dyn Printer, math: &Math) -> Precedence {
        match math {
            Math::Number(text) => Precedence::of_leaf(text),
            Math::Symbol(_) | Math::Differential(_) | Math::Matrix(_) | Math::Apply(..) => {
                Precedence::Atom
            }
            Math::Neg(_) => Precedence::Prefix,
            Math::Sum(v)
            | Math::Operation(_, v)
            | Math::Wedge(v)
            | Math::Join(v)
            | Math::Meet(v)
                if v.len() == 1 =>
            {
                p.precedence(p, &v[0])
            }
            Math::Product {
                factors,
                commutative,
            } if factors.len() == 1 && !self.folds(factors, *commutative) => {
                p.precedence(p, &factors[0])
            }
            Math::Sum(_) | Math::Equation(..) | Math::Join(_) => Precedence::Sum,
            Math::Complement(_) if self.joins_as_unions => Precedence::Power,
            Math::Complement(_) => Precedence::Prefix,
            Math::Operation(symbol, _) if symbol != "*" => Precedence::Sum,
            Math::Ratio(numerator, _) if matches!(**numerator, Math::Neg(_)) => Precedence::Prefix,
            Math::Reciprocal(_) if !self.fold_fractions => Precedence::Power,
            Math::Operation(..)
            | Math::Product { .. }
            | Math::Reciprocal(_)
            | Math::Ratio(..)
            | Math::Multiple(..)
            | Math::Derivative(..)
            | Math::Integral(..)
            | Math::Wedge(_)
            | Math::Meet(_) => Precedence::Product,
            Math::Power(..) | Math::Inverse(_) => Precedence::Power,
        }
    }

    fn group(&self, p: &dyn Printer, math: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        out.write_str("(")?;
        math.write(p, out)?;
        out.write_str(")")
    }

    /// The text, with the set without elements written as the empty set.
    fn number(&self, _: &dyn Printer, text: &str, out: &mut dyn fmt::Write) -> fmt::Result {
        match Math::braced(text).map(str::trim) {
            Some("") => out.write_str("\u{2205}"),
            _ => out.write_str(text),
        }
    }

    /// The name, with a Greek letter's name as the letter (`theta` is the
    /// letter \theta) and a numeral after `_`, or trailing digits, as
    /// subscripts (`x_1` and `x1` are both x with the subscript 1). Any other
    /// suffix after `_` is kept as written.
    fn symbol(&self, _: &dyn Printer, name: &str, out: &mut dyn fmt::Write) -> fmt::Result {
        let (body, suffix) = match name.split_once('_') {
            Some((body, suffix)) => (body, Some(suffix).filter(|s| !s.is_empty())),
            None => {
                let body = name.trim_end_matches(|c: char| c.is_ascii_digit());
                match &name[body.len()..] {
                    digits if !digits.is_empty() && !body.is_empty() => (body, Some(digits)),
                    _ => (name, None),
                }
            }
        };
        match Self::GREEK.iter().find(|(greek, _)| *greek == body) {
            Some((_, letter)) => write!(out, "{letter}")?,
            None => out.write_str(body)?,
        }
        match suffix {
            Some(suffix) => match Self::subscript_digits(suffix) {
                Some(subscript) => out.write_str(&subscript),
                None => write!(out, "_{suffix}"),
            },
            None => Ok(()),
        }
    }

    fn neg(&self, p: &dyn Printer, inner: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        out.write_str("-")?;
        p.operand(p, inner, Precedence::Product, out)
    }

    /// Terms joined by `+`, or by `-` when a term is written with a leading
    /// minus sign.
    fn sum(&self, p: &dyn Printer, terms: &[Math], out: &mut dyn fmt::Write) -> fmt::Result {
        for (i, term) in terms.iter().enumerate() {
            let mut text = String::new();
            p.operand(p, term, Precedence::Product, &mut text)?;
            match text.strip_prefix('-') {
                Some(magnitude) if i > 0 => write!(out, " - {magnitude}")?,
                _ if i > 0 => write!(out, " + {text}")?,
                _ => out.write_str(&text)?,
            }
        }
        Ok(())
    }

    /// Factors joined by a dot; a commutative product with reciprocals or
    /// negative powers has them under one slash when
    /// [`UnicodePrinter::fold_fractions`] is set.
    fn product(
        &self,
        p: &dyn Printer,
        factors: &[Math],
        commutative: bool,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        if !self.folds(factors, commutative) {
            return Self::dotted(p, factors, out);
        }
        let mut numerator = Vec::new();
        let mut denominator = Vec::new();
        for factor in factors {
            match LatexPrinter::denominator_factor(factor) {
                Some(Math::Product { factors, .. }) => denominator.extend(factors),
                Some(factor) => denominator.push(factor),
                None => numerator.push(factor.clone()),
            }
        }
        if numerator.is_empty() {
            out.write_str("1")?;
        } else {
            Self::dotted(p, &numerator, out)?;
        }
        out.write_str("/")?;
        match denominator.as_slice() {
            [only] => p.operand(p, only, Precedence::Power, out),
            many => {
                out.write_str("(")?;
                Self::dotted(p, many, out)?;
                out.write_str(")")
            }
        }
    }

    /// `1/x`, or `x^{-1}` when fractions are not folded.
    fn reciprocal(&self, p: &dyn Printer, inner: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        if self.fold_fractions {
            out.write_str("1/")?;
            p.operand(p, inner, Precedence::Power, out)
        } else {
            self.inverse(p, inner, out)
        }
    }

    fn inverse(&self, p: &dyn Printer, inner: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        p.operand(p, inner, Precedence::Atom, out)?;
        write!(out, "{}\u{b9}", Self::SUPERSCRIPT_MINUS)
    }

    fn ratio(
        &self,
        p: &dyn Printer,
        numerator: &Math,
        denominator: &Math,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        numerator.write(p, out)?;
        out.write_str("/")?;
        denominator.write(p, out)
    }

    /// An integer exponent as superscripts, the exponent `1/2` as a root
    /// sign, and any other exponent after `^`.
    fn power(
        &self,
        p: &dyn Printer,
        base: &Math,
        exponent: &Math,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        let one = Math::Number("1".to_owned());
        let two = Math::Number("2".to_owned());
        if matches!(exponent, Math::Ratio(n, d) if **n == one && **d == two) {
            out.write_str("\u{221a}")?;
            return p.operand(p, base, Precedence::Atom, out);
        }
        p.operand(p, base, Precedence::Atom, out)?;
        match Self::superscript(exponent) {
            Some(superscript) => out.write_str(&superscript),
            None => {
                out.write_str("^")?;
                p.operand(p, exponent, Precedence::Atom, out)
            }
        }
    }

    fn multiple(
        &self,
        p: &dyn Printer,
        base: &Math,
        multiplier: &Math,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        p.operand(p, multiplier, Precedence::Prefix, out)?;
        out.write_str(Self::DOT)?;
        p.operand(p, base, Precedence::Power, out)
    }

    /// `+` and `*` as a sum and a product; any other symbol between the
    /// operands as written.
    fn operation(
        &self,
        p: &dyn Printer,
        symbol: &str,
        operands: &[Math],
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        match symbol {
            "+" => self.sum(p, operands, out),
            "*" => Self::dotted(p, operands, out),
            symbol => Self::joined(p, operands, symbol, Precedence::Power, out),
        }
    }

    fn apply(
        &self,
        p: &dyn Printer,
        name: &str,
        arguments: &[Math],
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        write!(out, "{name}(")?;
        for (i, argument) in arguments.iter().enumerate() {
            if i > 0 {
                out.write_str(", ")?;
            }
            argument.write(p, out)?;
        }
        out.write_str(")")
    }

    fn derivative(
        &self,
        p: &dyn Printer,
        of: &Math,
        with_respect_to: &Math,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        out.write_str("d/d")?;
        p.operand(p, with_respect_to, Precedence::Atom, out)?;
        out.write_str(" ")?;
        p.operand(p, of, Precedence::Power, out)
    }

    fn integral(
        &self,
        p: &dyn Printer,
        of: &Math,
        with_respect_to: &Math,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        out.write_str("\u{222b} ")?;
        p.operand(p, of, Precedence::Product, out)?;
        out.write_str(" d")?;
        p.operand(p, with_respect_to, Precedence::Atom, out)
    }

    fn differential(&self, p: &dyn Printer, inner: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        out.write_str("d")?;
        p.operand(p, inner, Precedence::Atom, out)
    }

    fn wedge(&self, p: &dyn Printer, factors: &[Math], out: &mut dyn fmt::Write) -> fmt::Result {
        Self::joined(p, factors, "\u{2227}", Precedence::Product, out)
    }

    fn equation(
        &self,
        p: &dyn Printer,
        lhs: &Math,
        rhs: &Math,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        lhs.write(p, out)?;
        out.write_str(" = ")?;
        rhs.write(p, out)
    }

    /// `a \vee b`, or `a \cup b` when
    /// [`UnicodePrinter::joins_as_unions`] is set. A meet among the operands
    /// is grouped, since no convention on which of the two binds tighter is
    /// shared by all readers.
    fn join(&self, p: &dyn Printer, operands: &[Math], out: &mut dyn fmt::Write) -> fmt::Result {
        let symbol = if self.joins_as_unions {
            "\u{222a}"
        } else {
            "\u{2228}"
        };
        Self::joined(p, operands, symbol, Precedence::Prefix, out)
    }

    /// `a \wedge b`, or `a \cap b` when
    /// [`UnicodePrinter::joins_as_unions`] is set.
    fn meet(&self, p: &dyn Printer, operands: &[Math], out: &mut dyn fmt::Write) -> fmt::Result {
        let symbol = if self.joins_as_unions {
            "\u{2229}"
        } else {
            "\u{2227}"
        };
        Self::joined(p, operands, symbol, Precedence::Prefix, out)
    }

    /// `\neg a`, or `a^{c}` when [`UnicodePrinter::joins_as_unions`] is set.
    fn complement(&self, p: &dyn Printer, inner: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        if self.joins_as_unions {
            p.operand(p, inner, Precedence::Atom, out)?;
            write!(out, "{}", Self::SUPERSCRIPT_C)
        } else {
            out.write_str("\u{ac}")?;
            p.operand(p, inner, Precedence::Prefix, out)
        }
    }

    /// The rows as a list of lists, `[[a, b], [c, d]]`.
    fn matrix(&self, p: &dyn Printer, rows: &[Vec<Math>], out: &mut dyn fmt::Write) -> fmt::Result {
        out.write_str("[")?;
        for (i, row) in rows.iter().enumerate() {
            if i > 0 {
                out.write_str(", ")?;
            }
            out.write_str("[")?;
            for (j, entry) in row.iter().enumerate() {
                if j > 0 {
                    out.write_str(", ")?;
                }
                entry.write(p, out)?;
            }
            out.write_str("]")?;
        }
        out.write_str("]")
    }
}
