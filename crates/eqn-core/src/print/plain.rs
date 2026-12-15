use std::fmt;

use super::{Math, Precedence, Printer};

/// The plain-text notation the expression parsers read: `+`, `-`, `*`, `/`,
/// `x^n`, `f(x)`, `inv(x)`, `D(f, x)`, `dx` and `\wedge` as its character.
/// Printing an expression with it and parsing the text gives back the same
/// element. This is what the expression types' [`fmt::Display`] writes.
///
/// It overrides every [`Printer`] method, so it is the end of every
/// [`fallback`](Printer::fallback) chain.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Plain;

impl Plain {
    /// The wedge product as plain text.
    pub const WEDGE: &'static str = "\u{2227}";

    /// `factors` as a product led by `first_needed`.
    fn factors(
        p: &dyn Printer,
        factors: &[Math],
        first_needed: Precedence,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        for (i, factor) in factors.iter().enumerate() {
            match factor {
                _ if i == 0 => p.operand(p, factor, first_needed, out)?,
                Math::Reciprocal(inner) | Math::Inverse(inner) => {
                    out.write_str("/")?;
                    p.operand(p, inner, Precedence::Power, out)?;
                }
                _ => {
                    out.write_str("*")?;
                    p.operand(p, factor, Precedence::Power, out)?;
                }
            }
        }
        Ok(())
    }

    /// The magnitude of a term that reads as subtracted: a negation, or a
    /// product led by a negated numeral (`-1` drops out entirely).
    fn subtracted(term: &Math) -> Option<Math> {
        match term {
            Math::Neg(inner) => Some((**inner).clone()),
            Math::Product {
                factors,
                commutative,
            } if factors.len() > 1 => match &factors[0] {
                Math::Neg(numeral) if matches!(**numeral, Math::Number(_)) => {
                    let mut factors = factors.clone();
                    if **numeral == Math::Number("1".to_owned()) {
                        factors.remove(0);
                    } else {
                        factors[0] = (**numeral).clone();
                    }
                    Some(match factors.len() {
                        1 => factors.pop().unwrap(),
                        _ => Math::Product {
                            factors,
                            commutative: *commutative,
                        },
                    })
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn is_minus_one(math: &Math) -> bool {
        matches!(math, Math::Neg(inner) if **inner == Math::Number("1".to_owned()))
    }
}

impl Printer for Plain {
    fn fallback(&self) -> &dyn Printer {
        self
    }

    fn precedence(&self, p: &dyn Printer, math: &Math) -> Precedence {
        match math {
            Math::Number(text) => Precedence::of_leaf(text),
            Math::Symbol(_)
            | Math::Inverse(_)
            | Math::Apply(..)
            | Math::Derivative(..)
            | Math::Differential(_) => Precedence::Atom,
            Math::Neg(_) => Precedence::Prefix,
            Math::Sum(v) | Math::Operation(_, v) | Math::Wedge(v) if v.len() == 1 => {
                p.precedence(p, &v[0])
            }
            Math::Product { factors, .. } if factors.len() == 1 => p.precedence(p, &factors[0]),
            Math::Sum(_) | Math::Operation(..) | Math::Ratio(..) | Math::Equation(..) => {
                Precedence::Sum
            }
            Math::Product { .. } | Math::Reciprocal(_) => Precedence::Product,
            Math::Wedge(_) => Precedence::Product,
            Math::Power(..) | Math::Multiple(..) => Precedence::Power,
        }
    }

    fn group(&self, p: &dyn Printer, math: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        out.write_str("(")?;
        math.write(p, out)?;
        out.write_str(")")
    }

    fn number(&self, _: &dyn Printer, text: &str, out: &mut dyn fmt::Write) -> fmt::Result {
        out.write_str(text)
    }

    fn symbol(&self, _: &dyn Printer, name: &str, out: &mut dyn fmt::Write) -> fmt::Result {
        out.write_str(name)
    }

    fn neg(&self, p: &dyn Printer, inner: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        out.write_str("-")?;
        p.operand(p, inner, Precedence::Power, out)
    }

    fn sum(&self, p: &dyn Printer, terms: &[Math], out: &mut dyn fmt::Write) -> fmt::Result {
        for (i, term) in terms.iter().enumerate() {
            match Self::subtracted(term) {
                Some(magnitude) if i > 0 => {
                    out.write_str(" - ")?;
                    p.operand(p, &magnitude, Precedence::Product, out)?;
                }
                _ => {
                    if i > 0 {
                        out.write_str(" + ")?;
                    }
                    p.operand(p, term, Precedence::Product, out)?;
                }
            }
        }
        Ok(())
    }

    fn product(
        &self,
        p: &dyn Printer,
        factors: &[Math],
        _: bool,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        // NOTE: a leading `-1` is only a sign: `-1*x*y` prints as `-x*y`,
        // which reads back as `(-x)*y`, the same element.
        match factors.split_first() {
            Some((sign, rest)) if !rest.is_empty() && Self::is_minus_one(sign) => {
                out.write_str("-")?;
                Self::factors(p, rest, Precedence::Power, out)
            }
            _ => Self::factors(p, factors, Precedence::Prefix, out),
        }
    }

    fn reciprocal(&self, p: &dyn Printer, inner: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        out.write_str("1/")?;
        p.operand(p, inner, Precedence::Power, out)
    }

    fn inverse(&self, p: &dyn Printer, inner: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        out.write_str("inv(")?;
        inner.write(p, out)?;
        out.write_str(")")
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

    fn power(
        &self,
        p: &dyn Printer,
        base: &Math,
        exponent: &Math,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        p.operand(p, base, Precedence::Atom, out)?;
        out.write_str("^")?;
        exponent.write(p, out)
    }

    /// `a^n`, which is how the additive group parser reads `n a`.
    fn multiple(
        &self,
        p: &dyn Printer,
        base: &Math,
        multiplier: &Math,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        self.power(p, base, multiplier, out)
    }

    fn operation(
        &self,
        p: &dyn Printer,
        symbol: &str,
        operands: &[Math],
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        // NOTE: a term of `+` may be a product; any other operation's
        // operands bind at least as tightly as a prefix minus.
        let needed = if symbol == "+" {
            Precedence::Product
        } else {
            Precedence::Prefix
        };
        for (i, operand) in operands.iter().enumerate() {
            if i > 0 {
                match symbol {
                    "*" | "/" => out.write_str(symbol)?,
                    _ => write!(out, " {symbol} ")?,
                }
            }
            p.operand(p, operand, needed, out)?;
        }
        Ok(())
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
        self.apply(p, "D", &[of.clone(), with_respect_to.clone()], out)
    }

    /// `dx` for a one-character operand, which the form parser reads as `d`
    /// applied to it, and `d(...)` otherwise.
    fn differential(&self, p: &dyn Printer, inner: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        let text = inner.printed(p);
        if text.chars().count() == 1 {
            write!(out, "d{text}")
        } else {
            write!(out, "d({text})")
        }
    }

    fn wedge(&self, p: &dyn Printer, factors: &[Math], out: &mut dyn fmt::Write) -> fmt::Result {
        for (i, factor) in factors.iter().enumerate() {
            if i > 0 {
                write!(out, " {} ", Self::WEDGE)?;
            }
            p.operand(p, factor, Precedence::Power, out)?;
        }
        Ok(())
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
}
