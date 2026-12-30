//! Mathematics laid out in two dimensions: stacked fractions, radicals with
//! an overbar and raised exponents, from eqn's [`Math`] tree.
//!
//! Only the shapes that exact geometry produces are drawn this way: sums,
//! products, ratios, reciprocals, powers, square roots and equations. Any
//! other node falls back to eqn's one-line Unicode text.

use std::fmt;

use eqn_core::print::latex::LatexPrinter;
use eqn_core::print::unicode::UnicodePrinter;
use eqn_core::print::{Math, Printer};
use geometry_core::describe::Description;
use gpui::{AnyElement, Div, IntoElement, ParentElement, Styled, div, px, rgb};

const INK: u32 = 0x111827;

/// The description of a shape as an element whose text is `size` pixels high,
/// set with TeX's layout when RaTeX accepts it and with the plain layout of
/// this module otherwise.
pub fn describe(description: &Description, size: f32) -> AnyElement {
    let (prefix, latex) = latex_of(description);
    if let Some(formula) = crate::tex_view::formula(&latex, size * TEX_SCALE) {
        return row(size)
            .child(text(prefix, size))
            .child(formula)
            .into_any_element();
    }
    plain(description, size)
}

/// How much larger the TeX em is than the surrounding text size, since the
/// KaTeX fonts have a small x-height.
const TEX_SCALE: f32 = 1.15;

/// The words that go before the formula, and the formula as LaTeX.
fn latex_of(description: &Description) -> (&'static str, String) {
    let tex = |math: &Math| math.printed(&Tex);
    match description {
        Description::Point(x, y) => ("", format!("\\left({},\\;{}\\right)", tex(x), tex(y))),
        Description::Equation(equation) => ("", tex(equation)),
        Description::Length(length) => ("length ", tex(length)),
        Description::Area(area) => ("area ", tex(area)),
        Description::Missing => ("", "\\text{does not exist}".to_owned()),
        Description::TooLong { characters } => {
            ("", format!("\\text{{{characters} characters long}}"))
        }
    }
}

/// eqn's LaTeX notation, with `sqrt(x)` written as a radical.
struct Tex;

impl Printer for Tex {
    fn fallback(&self) -> &dyn Printer {
        &LatexPrinter::DEFAULT
    }

    /// Factors side by side, as TeX sets `\\frac{5}{16}\\sqrt{3}`: only sums
    /// and negations get brackets, a fraction does not.
    fn product(
        &self,
        p: &dyn Printer,
        factors: &[Math],
        _commutative: bool,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        for factor in factors {
            if matches!(factor, Math::Sum(_) | Math::Neg(_)) {
                out.write_str("\\left(")?;
                factor.write(p, out)?;
                out.write_str("\\right)")?;
            } else {
                factor.write(p, out)?;
            }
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
        match arguments {
            [radicand] if name == "sqrt" => {
                out.write_str("\\sqrt{")?;
                radicand.write(p, out)?;
                out.write_str("}")
            }
            _ => self.fallback().apply(p, name, arguments, out),
        }
    }
}

/// The layout of this module's own, without TeX.
fn plain(description: &Description, size: f32) -> AnyElement {
    match description {
        Description::Point(x, y) => {
            // Parentheses grow with a stacked fraction between them.
            let bracket = if is_tall(x) || is_tall(y) {
                size * 2.0
            } else {
                size
            };
            row(size)
                .child(text("(", bracket))
                .child(math(x, size))
                .child(text(",\u{2009}", size))
                .child(math(y, size))
                .child(text(")", bracket))
                .into_any_element()
        }
        Description::Equation(equation) => math(equation, size),
        Description::Length(length) => row(size)
            .child(text("length ", size))
            .child(math(length, size))
            .into_any_element(),
        Description::Area(area) => row(size)
            .child(text("area ", size))
            .child(math(area, size))
            .into_any_element(),
        Description::Missing => text("does not exist", size).into_any_element(),
        Description::TooLong { characters } => {
            text(&format!("{characters} characters long"), size).into_any_element()
        }
    }
}

/// `math` as an element whose text is `size` pixels high.
pub fn math(node: &Math, size: f32) -> AnyElement {
    match node {
        Math::Number(digits) => text(digits, size).into_any_element(),
        Math::Symbol(name) => text(name, size).italic().into_any_element(),
        Math::Neg(inner) => row(size)
            .child(text("\u{2212}", size))
            .child(operand(inner, size))
            .into_any_element(),
        Math::Sum(terms) => sum(terms, size),
        Math::Product { factors, .. } => product(factors, size),
        Math::Reciprocal(inner) => {
            fraction(text("1", size).into_any_element(), math(inner, size), size)
        }
        Math::Ratio(numerator, denominator) => {
            fraction(math(numerator, size), math(denominator, size), size)
        }
        Math::Power(base, exponent) => row(size)
            .child(if is_atom(base) {
                math(base, size)
            } else {
                parenthesized(base, size)
            })
            .child(
                div()
                    .relative()
                    .top(px(-size * 0.35))
                    .child(self::math(exponent, size * 0.7)),
            )
            .into_any_element(),
        Math::Apply(name, arguments) if name == "sqrt" && arguments.len() == 1 => {
            radical(&arguments[0], size)
        }
        Math::Equation(left, right) => row(size)
            .child(self::math(left, size))
            .child(text(" = ", size))
            .child(self::math(right, size))
            .into_any_element(),
        other => text(&other.printed(&UnicodePrinter::DEFAULT), size).into_any_element(),
    }
}

fn row(size: f32) -> Div {
    div()
        .flex()
        .items_center()
        .text_size(px(size))
        .text_color(rgb(INK))
}

fn text(content: &str, size: f32) -> Div {
    div()
        .text_size(px(size))
        .text_color(rgb(INK))
        .child(content.to_owned())
}

/// Whether the node is drawn taller than a line of text.
fn is_tall(node: &Math) -> bool {
    match node {
        Math::Ratio(..) | Math::Reciprocal(_) => true,
        Math::Sum(items) | Math::Product { factors: items, .. } => items.iter().any(is_tall),
        Math::Neg(inner) => is_tall(inner),
        Math::Apply(name, args) if name == "sqrt" => args.iter().any(is_tall),
        _ => false,
    }
}

fn is_atom(math: &Math) -> bool {
    matches!(math, Math::Number(_) | Math::Symbol(_))
        || matches!(math, Math::Apply(name, args) if name == "sqrt" && args.len() == 1)
}

/// `inner` in parentheses.
fn parenthesized(inner: &Math, size: f32) -> AnyElement {
    row(size)
        .child(text("(", size))
        .child(math(inner, size))
        .child(text(")", size))
        .into_any_element()
}

/// An operand of a negation or a product: grouped when it is a sum or a
/// negation.
fn operand(inner: &Math, size: f32) -> AnyElement {
    match inner {
        Math::Sum(_) | Math::Neg(_) => parenthesized(inner, size),
        _ => math(inner, size),
    }
}

fn sum(terms: &[Math], size: f32) -> AnyElement {
    let mut line = row(size);
    for (index, term) in terms.iter().enumerate() {
        match (index, term) {
            (0, term) => line = line.child(math(term, size)),
            (_, Math::Neg(inner)) => {
                line = line
                    .child(text(" \u{2212} ", size))
                    .child(operand(inner, size));
            }
            (_, term) => line = line.child(text(" + ", size)).child(math(term, size)),
        }
    }
    line.into_any_element()
}

fn product(factors: &[Math], size: f32) -> AnyElement {
    let reciprocal = |factor: &Math| match factor {
        Math::Reciprocal(inner) | Math::Inverse(inner) => Some((**inner).clone()),
        _ => None,
    };
    let denominators: Vec<Math> = factors.iter().filter_map(reciprocal).collect();
    let numerators: Vec<&Math> = factors
        .iter()
        .filter(|factor| reciprocal(factor).is_none())
        .collect();
    if !denominators.is_empty() {
        let above = if numerators.is_empty() {
            text("1", size).into_any_element()
        } else {
            juxtaposed(&numerators, size)
        };
        let below = juxtaposed(&denominators.iter().collect::<Vec<_>>(), size);
        return fraction(above, below, size);
    }
    juxtaposed(&numerators, size)
}

/// Factors side by side: a middle dot before a factor that starts with a
/// digit, a thin space before any other.
fn juxtaposed(factors: &[&Math], size: f32) -> AnyElement {
    let mut line = row(size);
    for (index, factor) in factors.iter().enumerate() {
        if index > 0 {
            let starts_with_digit = matches!(factor, Math::Number(_) | Math::Ratio(..));
            line = line.child(text(
                if starts_with_digit {
                    "\u{b7}"
                } else {
                    "\u{200a}"
                },
                size,
            ));
        }
        line = line.child(operand(factor, size));
    }
    line.into_any_element()
}

fn fraction(numerator: AnyElement, denominator: AnyElement, size: f32) -> AnyElement {
    let centered = |content: AnyElement| {
        div()
            .flex()
            .justify_center()
            .px(px(size * 0.2))
            .child(content)
    };
    div()
        .flex()
        .flex_col()
        .child(centered(numerator))
        .child(div().h(px(1.0)).bg(rgb(INK)))
        .child(centered(denominator))
        .into_any_element()
}

fn radical(radicand: &Math, size: f32) -> AnyElement {
    row(size)
        .items_stretch()
        .child(
            div()
                .flex()
                .items_end()
                .child(text("\u{221a}", size * 1.15)),
        )
        .child(
            div()
                .flex()
                .items_center()
                .border_t_1()
                .border_color(rgb(INK))
                .px(px(size * 0.15))
                .child(math(radicand, size)),
        )
        .into_any_element()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn number(digits: &str) -> Math {
        Math::Number(digits.to_owned())
    }

    fn five_sixteenths_root_three() -> Math {
        Math::Product {
            factors: vec![
                Math::Ratio(Box::new(number("5")), Box::new(number("16"))),
                Math::Apply("sqrt".to_owned(), vec![number("3")]),
            ],
            commutative: true,
        }
    }

    #[test]
    fn a_square_root_is_written_as_a_radical_in_latex() {
        let (_, latex) = latex_of(&Description::Length(five_sixteenths_root_three()));
        assert_eq!(latex, "\\frac{5}{16}\\sqrt{3}");
    }

    #[test]
    fn a_fraction_beside_a_radical_has_no_brackets() {
        let (_, latex) = latex_of(&Description::Area(five_sixteenths_root_three()));
        assert!(!latex.contains("\\left"), "{latex}");
    }

    #[test]
    fn a_point_is_written_between_stretching_brackets() {
        let point = Description::Point(number("1"), five_sixteenths_root_three());
        let (_, latex) = latex_of(&point);
        assert_eq!(latex, "\\left(1,\\;\\frac{5}{16}\\sqrt{3}\\right)");
    }

    #[test]
    fn every_kind_of_description_is_laid_out_by_ratex() {
        let x = Math::Symbol("x".to_owned());
        let equation = Math::Equation(
            Box::new(Math::Power(Box::new(x), Box::new(number("2")))),
            Box::new(number("4")),
        );
        for description in [
            Description::Point(number("1"), five_sixteenths_root_three()),
            Description::Equation(equation),
            Description::Length(five_sixteenths_root_three()),
            Description::Area(five_sixteenths_root_three()),
            Description::Missing,
        ] {
            let (_, latex) = latex_of(&description);
            assert!(
                crate::tex_view::formula(&latex, 14.0).is_some(),
                "RaTeX rejected {latex}"
            );
        }
    }
}
