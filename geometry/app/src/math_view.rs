//! Mathematics laid out in two dimensions: stacked fractions, radicals with
//! an overbar and raised exponents, from eqn's [`Math`] tree.
//!
//! Only the shapes that exact geometry produces are drawn this way: sums,
//! products, ratios, reciprocals, powers, square roots and equations. Any
//! other node falls back to eqn's one-line Unicode text.

use eqn_core::print::Math;
use eqn_core::print::unicode::UnicodePrinter;
use geometry_core::describe::Description;
use gpui::{AnyElement, Div, IntoElement, ParentElement, Styled, div, px, rgb};

const INK: u32 = 0x111827;

/// The description of a shape as an element whose text is `size` pixels high.
pub fn describe(description: &Description, size: f32) -> AnyElement {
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
