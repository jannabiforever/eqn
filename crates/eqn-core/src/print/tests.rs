use std::fmt;

use super::latex::{LatexMultiplication, LatexPrinter};
use super::plain::Plain;
use super::*;

fn n(text: &str) -> Math {
    Math::Number(text.to_owned())
}

fn s(name: &str) -> Math {
    Math::Symbol(name.to_owned())
}

fn product(factors: Vec<Math>) -> Math {
    Math::Product {
        factors,
        commutative: true,
    }
}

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
fn a_negative_integer_lowers_to_a_negated_numeral() {
    assert_eq!((-3i64).to_math(), Math::Neg(Box::new(n("3"))));
    assert_eq!(crate::set::Z::from(12).to_math(), n("12"));
    assert_eq!((-3i64).latex().to_string(), "-3");
}

#[test]
fn latex_writes_greek_names_as_commands_and_suffixes_as_subscripts() {
    let latex = |name: &str| s(name).printed(&LatexPrinter::DEFAULT);
    assert_eq!(latex("x"), "x");
    assert_eq!(latex("theta"), "\\theta");
    assert_eq!(latex("Omega_0"), "\\Omega_{0}");
    assert_eq!(latex("x1"), "x_{1}");
    assert_eq!(latex("x_max"), "x_{max}");
    assert_eq!(latex("beta12"), "\\beta_{12}");
    assert_eq!(latex("thetas"), "thetas");
}

#[test]
fn the_multiplication_setting_chooses_how_factors_are_joined() {
    let term = product(vec![n("2"), s("x"), n("3")]);
    let with = |multiplication| {
        term.printed(&LatexPrinter {
            multiplication,
            ..LatexPrinter::DEFAULT
        })
    };
    assert_eq!(with(LatexMultiplication::Juxtaposition), "2 x \\cdot 3");
    assert_eq!(with(LatexMultiplication::Cdot), "2 \\cdot x \\cdot 3");
    assert_eq!(with(LatexMultiplication::Times), "2 \\times x \\times 3");
}

#[test]
fn only_commutative_products_fold_into_fractions() {
    let factors = vec![s("x"), Math::Reciprocal(Box::new(s("y")))];
    let folded = product(factors.clone()).printed(&LatexPrinter::DEFAULT);
    assert_eq!(folded, "\\frac{x}{y}");
    let unfolded = LatexPrinter {
        fold_fractions: false,
        ..LatexPrinter::DEFAULT
    };
    assert_eq!(product(factors.clone()).printed(&unfolded), "x y^{-1}");
    let in_a_group = Math::Product {
        factors: vec![s("x"), Math::Inverse(Box::new(s("y")))],
        commutative: false,
    };
    assert_eq!(in_a_group.printed(&LatexPrinter::DEFAULT), "x y^{-1}");
    assert_eq!(in_a_group.printed(&Plain), "x/y");
}

/// LaTeX with every symbol upright.
struct Upright(LatexPrinter);

impl Printer for Upright {
    fn fallback(&self) -> &dyn Printer {
        &self.0
    }

    fn symbol(&self, _: &dyn Printer, name: &str, out: &mut dyn fmt::Write) -> fmt::Result {
        write!(out, "\\mathrm{{{name}}}")
    }
}

#[test]
fn an_overridden_method_applies_at_every_depth() {
    let math = Math::Sum(vec![
        Math::Power(Box::new(s("x")), Box::new(n("2"))),
        Math::Apply("sin".to_owned(), vec![s("y")]),
    ]);
    assert_eq!(
        math.printed(&Upright(LatexPrinter::DEFAULT)),
        "\\mathrm{x}^{2} + \\sin\\left(\\mathrm{y}\\right)"
    );
}

#[test]
fn every_node_prints_in_plain_text_and_in_latex() {
    let x = || Box::new(s("x"));
    let nodes = [
        (Math::Neg(x()), "-x", "-x"),
        (
            Math::Ratio(Box::new(Math::Neg(Box::new(n("3")))), Box::new(n("2"))),
            "-3/2",
            "-\\frac{3}{2}",
        ),
        (Math::Multiple(x(), Box::new(n("3"))), "x^3", "3 x"),
        (
            Math::Operation("o".to_owned(), vec![s("f"), s("g")]),
            "f o g",
            "f o g",
        ),
        (Math::Derivative(x(), x()), "D(x, x)", "\\frac{d}{d x} x"),
        (Math::Differential(x()), "dx", "dx"),
        (
            Math::Wedge(vec![
                Math::Differential(x()),
                Math::Differential(Box::new(s("y"))),
            ]),
            "dx \u{2227} dy",
            "dx \\wedge dy",
        ),
        (Math::Equation(x(), Box::new(n("1"))), "x = 1", "x = 1"),
        (
            Math::Apply("exp".to_owned(), vec![s("x")]),
            "exp(x)",
            "e^{x}",
        ),
        (
            Math::Apply("f".to_owned(), vec![s("x")]),
            "f(x)",
            "\\operatorname{f}\\left(x\\right)",
        ),
    ];
    for (math, plain, latex) in nodes {
        assert_eq!(math.printed(&Plain), plain);
        assert_eq!(math.printed(&LatexPrinter::DEFAULT), latex);
    }
}
