use std::fmt;

use super::{Math, Precedence, Printer};

/// How a [`LatexPrinter`] writes a product of two factors.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub enum LatexMultiplication {
    /// Side by side, `2 x y`, with `\cdot` before a factor that starts with
    /// a numeral or a sign, which would otherwise run into the one before
    /// it (`x \cdot 3`).
    #[default]
    Juxtaposition,
    /// `2 \cdot x \cdot y`
    Cdot,
    /// `2 \times x \times y`
    Times,
}

/// LaTeX, as math-mode source without delimiters. The fields choose among
/// the common conventions; to change anything else, wrap the printer and
/// override the [`Printer`] methods that need it (see [`Printer`]).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct LatexPrinter {
    /// How products are written.
    pub multiplication: LatexMultiplication,
    /// Whether a commutative product with reciprocals or negative powers is
    /// written as one `\frac`, `\frac{x}{y^{2}}`, rather than as `x y^{-2}`.
    pub fold_fractions: bool,
    /// Whether `exp(x)` is written `e^{x}` rather than `\exp\left(x\right)`.
    pub exp_as_power: bool,
    /// Whether a join, a meet and a complement are written as the union,
    /// the intersection and the complement of sets, `a \cup b`,
    /// `a \cap b` and `a^{c}`, rather than `a \vee b`, `a \wedge b` and
    /// `\neg a`.
    pub joins_as_unions: bool,
}

impl Default for LatexPrinter {
    fn default() -> Self {
        Self::DEFAULT
    }
}

impl LatexPrinter {
    /// Juxtaposed products, folded fractions, `e^{x}`, and joins as
    /// `a \vee b`.
    pub const DEFAULT: Self = Self {
        multiplication: LatexMultiplication::Juxtaposition,
        fold_fractions: true,
        exp_as_power: true,
        joins_as_unions: false,
    };

    /// The Greek letters LaTeX has commands for, lowercase and the capitals
    /// that differ from Latin ones.
    const GREEK: [&'static str; 36] = [
        "alpha",
        "beta",
        "gamma",
        "delta",
        "epsilon",
        "varepsilon",
        "zeta",
        "eta",
        "theta",
        "iota",
        "kappa",
        "lambda",
        "mu",
        "nu",
        "xi",
        "pi",
        "rho",
        "sigma",
        "tau",
        "upsilon",
        "phi",
        "varphi",
        "chi",
        "psi",
        "omega",
        "Gamma",
        "Delta",
        "Theta",
        "Lambda",
        "Xi",
        "Pi",
        "Sigma",
        "Upsilon",
        "Phi",
        "Psi",
        "Omega",
    ];

    /// The functions LaTeX has an operator command for.
    const OPERATORS: [&'static str; 12] = [
        "exp", "log", "ln", "sin", "cos", "tan", "sec", "csc", "cot", "sinh", "cosh", "tanh",
    ];

    /// The rendered factors joined as [`LatexPrinter::multiplication`] says.
    fn join_factors(&self, factors: &[String], out: &mut dyn fmt::Write) -> fmt::Result {
        for (i, factor) in factors.iter().enumerate() {
            if i > 0 {
                let numeric = factor.starts_with(|c: char| c.is_ascii_digit() || c == '-');
                out.write_str(match self.multiplication {
                    LatexMultiplication::Juxtaposition if !numeric => " ",
                    LatexMultiplication::Juxtaposition | LatexMultiplication::Cdot => " \\cdot ",
                    LatexMultiplication::Times => " \\times ",
                })?;
            }
            out.write_str(factor)?;
        }
        Ok(())
    }

    /// `factors` side by side, a leading `-1` written as a sign only.
    fn juxtaposed(
        &self,
        p: &dyn Printer,
        factors: &[Math],
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        let rendered: Vec<String> = factors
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
            .collect::<Result<_, _>>()?;
        match rendered.split_first() {
            Some((sign, rest)) if !rest.is_empty() && sign == "-1" => {
                out.write_str("-")?;
                self.join_factors(rest, out)
            }
            _ => self.join_factors(&rendered, out),
        }
    }

    /// The denominator factor a numerator factor stands for, if it is a
    /// reciprocal or a negative power: `1/y` and `y^{-1}` give `y`.
    pub(super) fn denominator_factor(factor: &Math) -> Option<Math> {
        match factor {
            Math::Reciprocal(inner) => Some((**inner).clone()),
            Math::Power(base, exponent) => match exponent.as_ref() {
                Math::Neg(magnitude) if **magnitude == Math::Number("1".to_owned()) => {
                    Some((**base).clone())
                }
                Math::Neg(magnitude) => Some(Math::Power(base.clone(), magnitude.clone())),
                _ => None,
            },
            _ => None,
        }
    }

    /// One side of a fraction bar, which groups it, so a lone factor needs
    /// no parentheses.
    fn fraction_side(&self, p: &dyn Printer, factors: &[Math]) -> Result<String, fmt::Error> {
        let mut text = String::new();
        match factors {
            [] => text.push('1'),
            [only] => only.write(p, &mut text)?,
            _ => self.juxtaposed(p, factors, &mut text)?,
        }
        Ok(text)
    }

    /// Whether a product is written as a fraction.
    fn folds(&self, factors: &[Math], commutative: bool) -> bool {
        self.fold_fractions
            && commutative
            && factors
                .iter()
                .any(|f| Self::denominator_factor(f).is_some())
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

    /// `\frac{numerator}{denominator}`, with a leading sign of the numerator
    /// put in front of the bar.
    fn fraction(numerator: &str, denominator: &str, out: &mut dyn fmt::Write) -> fmt::Result {
        match numerator.strip_prefix('-') {
            Some(magnitude) => write!(out, "-\\frac{{{magnitude}}}{{{denominator}}}"),
            None => write!(out, "\\frac{{{numerator}}}{{{denominator}}}"),
        }
    }
}

/// Overrides every [`Printer`] method, so it ends every
/// [`fallback`](Printer::fallback) chain.
impl Printer for LatexPrinter {
    fn fallback(&self) -> &dyn Printer {
        self
    }

    fn precedence(&self, p: &dyn Printer, math: &Math) -> Precedence {
        match math {
            Math::Number(text) => Precedence::of_leaf(text),
            Math::Symbol(_) | Math::Differential(_) | Math::Matrix(_) => Precedence::Atom,
            Math::Apply(name, _) if name == "exp" && self.exp_as_power => Precedence::Power,
            Math::Apply(..) => Precedence::Atom,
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
            Math::Product { factors, .. } if factors.len() == 1 => p.precedence(p, &factors[0]),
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
        out.write_str("\\left(")?;
        math.write(p, out)?;
        out.write_str("\\right)")
    }

    /// The text, with the braces of a set written by its elements as
    /// `\left\{` and `\right\}`, and `\emptyset` for the set without
    /// elements.
    fn number(&self, _: &dyn Printer, text: &str, out: &mut dyn fmt::Write) -> fmt::Result {
        match Math::braced(text).map(str::trim) {
            Some("") => out.write_str("\\emptyset"),
            Some(elements) => write!(out, "\\left\\{{{elements}\\right\\}}"),
            None => out.write_str(text),
        }
    }

    /// The name, with a Greek letter's name as its command (`theta` is
    /// `\theta`) and a suffix after `_`, or trailing digits, as a subscript
    /// (`x_1` and `x1` are `x_{1}`).
    fn symbol(&self, _: &dyn Printer, name: &str, out: &mut dyn fmt::Write) -> fmt::Result {
        let (body, subscript) = match name.split_once('_') {
            Some((body, subscript)) => (body, Some(subscript).filter(|s| !s.is_empty())),
            None => {
                let body = name.trim_end_matches(|c: char| c.is_ascii_digit());
                match &name[body.len()..] {
                    digits if !digits.is_empty() && !body.is_empty() => (body, Some(digits)),
                    _ => (name, None),
                }
            }
        };
        if Self::GREEK.contains(&body) {
            write!(out, "\\{body}")?;
        } else {
            out.write_str(body)?;
        }
        match subscript {
            Some(subscript) => write!(out, "_{{{subscript}}}"),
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

    fn product(
        &self,
        p: &dyn Printer,
        factors: &[Math],
        commutative: bool,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        if !self.folds(factors, commutative) {
            return self.juxtaposed(p, factors, out);
        }
        let mut numerator = Vec::new();
        let mut denominator = Vec::new();
        for factor in factors {
            match Self::denominator_factor(factor) {
                Some(Math::Product { factors, .. }) => denominator.extend(factors),
                Some(factor) => denominator.push(factor),
                None => numerator.push(factor.clone()),
            }
        }
        Self::fraction(
            &self.fraction_side(p, &numerator)?,
            &self.fraction_side(p, &denominator)?,
            out,
        )
    }

    /// `\frac{1}{x}`, or `x^{-1}` when fractions are not folded.
    fn reciprocal(&self, p: &dyn Printer, inner: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        if self.fold_fractions {
            Self::fraction("1", &inner.printed(p), out)
        } else {
            self.inverse(p, inner, out)
        }
    }

    fn inverse(&self, p: &dyn Printer, inner: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        p.operand(p, inner, Precedence::Atom, out)?;
        out.write_str("^{-1}")
    }

    fn ratio(
        &self,
        p: &dyn Printer,
        numerator: &Math,
        denominator: &Math,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        Self::fraction(&numerator.printed(p), &denominator.printed(p), out)
    }

    fn power(
        &self,
        p: &dyn Printer,
        base: &Math,
        exponent: &Math,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        p.operand(p, base, Precedence::Atom, out)?;
        write!(out, "^{{{}}}", exponent.printed(p))
    }

    fn multiple(
        &self,
        p: &dyn Printer,
        base: &Math,
        multiplier: &Math,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        p.operand(p, multiplier, Precedence::Prefix, out)?;
        out.write_str(" ")?;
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
            "*" => self.juxtaposed(p, operands, out),
            symbol => {
                for (i, operand) in operands.iter().enumerate() {
                    if i > 0 {
                        write!(out, " {symbol} ")?;
                    }
                    p.operand(p, operand, Precedence::Power, out)?;
                }
                Ok(())
            }
        }
    }

    /// `\sin\left(x\right)` for a function LaTeX knows,
    /// `\operatorname{f}\left(x\right)` otherwise, and `e^{x}` when
    /// [`LatexPrinter::exp_as_power`] is set.
    fn apply(
        &self,
        p: &dyn Printer,
        name: &str,
        arguments: &[Math],
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        let arguments: Vec<String> = arguments.iter().map(|a| a.printed(p)).collect();
        let arguments = arguments.join(", ");
        if name == "exp" && self.exp_as_power {
            return write!(out, "e^{{{arguments}}}");
        }
        if Self::OPERATORS.contains(&name) {
            write!(out, "\\{name}")?;
        } else {
            write!(out, "\\operatorname{{{name}}}")?;
        }
        write!(out, "\\left({arguments}\\right)")
    }

    fn derivative(
        &self,
        p: &dyn Printer,
        of: &Math,
        with_respect_to: &Math,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        write!(out, "\\frac{{d}}{{d {}}} ", with_respect_to.printed(p))?;
        p.operand(p, of, Precedence::Power, out)
    }

    fn integral(
        &self,
        p: &dyn Printer,
        of: &Math,
        with_respect_to: &Math,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        out.write_str("\\int ")?;
        p.operand(p, of, Precedence::Product, out)?;
        write!(out, " \\, d {}", with_respect_to.printed(p))
    }

    fn differential(&self, p: &dyn Printer, inner: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        out.write_str("d")?;
        p.operand(p, inner, Precedence::Atom, out)
    }

    fn wedge(&self, p: &dyn Printer, factors: &[Math], out: &mut dyn fmt::Write) -> fmt::Result {
        Self::joined(p, factors, "\\wedge", Precedence::Product, out)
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
    /// [`LatexPrinter::joins_as_unions`] is set. A meet among the operands
    /// is grouped, since no convention on which of the two binds tighter
    /// is shared by all readers.
    fn join(&self, p: &dyn Printer, operands: &[Math], out: &mut dyn fmt::Write) -> fmt::Result {
        let symbol = if self.joins_as_unions {
            "\\cup"
        } else {
            "\\vee"
        };
        Self::joined(p, operands, symbol, Precedence::Prefix, out)
    }

    /// `a \wedge b`, or `a \cap b` when
    /// [`LatexPrinter::joins_as_unions`] is set.
    fn meet(&self, p: &dyn Printer, operands: &[Math], out: &mut dyn fmt::Write) -> fmt::Result {
        let symbol = if self.joins_as_unions {
            "\\cap"
        } else {
            "\\wedge"
        };
        Self::joined(p, operands, symbol, Precedence::Prefix, out)
    }

    /// `\neg a`, or `a^{c}` when [`LatexPrinter::joins_as_unions`] is set.
    fn complement(&self, p: &dyn Printer, inner: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        if self.joins_as_unions {
            p.operand(p, inner, Precedence::Atom, out)?;
            out.write_str("^{c}")
        } else {
            out.write_str("\\neg ")?;
            p.operand(p, inner, Precedence::Prefix, out)
        }
    }

    /// The rows in a `pmatrix` environment: entries separated by `&` and
    /// rows by `\\`.
    fn matrix(&self, p: &dyn Printer, rows: &[Vec<Math>], out: &mut dyn fmt::Write) -> fmt::Result {
        out.write_str("\\begin{pmatrix}")?;
        for (i, row) in rows.iter().enumerate() {
            out.write_str(if i > 0 { " \\\\ " } else { " " })?;
            for (j, entry) in row.iter().enumerate() {
                if j > 0 {
                    out.write_str(" & ")?;
                }
                entry.write(p, out)?;
            }
        }
        out.write_str(" \\end{pmatrix}")
    }
}
