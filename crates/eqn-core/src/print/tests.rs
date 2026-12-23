use std::fmt;

use eqn_parser::Assoc;

use super::latex::{LatexMultiplication, LatexPrinter};
use super::unicode::UnicodePrinter;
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
    for set in ["{0, 2}", "{}", "{{0}, {}}"] {
        assert_eq!(Precedence::of_leaf(set), Precedence::Atom);
    }
    for composite in ["3/4", "x + 1", "-x + 1", "", "-", "{0} + {1}"] {
        assert_eq!(Precedence::of_leaf(composite), Precedence::Sum);
    }
}

fn field_grammar() -> anyhow::Result<Grammar> {
    Grammar::new()
        .infix("+", 1, Assoc::Left)?
        .infix("-", 1, Assoc::Left)?
        .infix("*", 2, Assoc::Left)?
        .infix("/", 2, Assoc::Left)?
        .prefix("-", 3)?
        .infix("^", 4, Assoc::Right)?
        .infix("<>", 1, Assoc::Left)?
        .role("+", Role::Sum)?
        .role("-", Role::Difference)?
        .role("*", Role::Product { commutative: true })?
        .role("/", Role::Quotient)?
        .role("^", Role::Power)?
        .role("D", Role::Derivative)
}

fn lowered(text: &str) -> anyhow::Result<Math> {
    let grammar = field_grammar()?;
    Ok(Math::from_ast(&grammar.parse(text)?, &grammar))
}

#[test]
fn lowering_gives_each_operator_the_node_of_its_role() -> anyhow::Result<()> {
    let neg = |m: Math| Math::Neg(Box::new(m));
    assert_eq!(
        lowered("x - y + -3")?,
        Math::Sum(vec![s("x"), neg(s("y")), neg(n("3"))])
    );
    assert_eq!(
        lowered("x/y*z")?,
        product(vec![s("x"), Math::Reciprocal(Box::new(s("y"))), s("z")])
    );
    assert_eq!(
        lowered("D(x, x) <> f(x) <> 3/4")?,
        Math::Operation(
            "<>".to_owned(),
            vec![
                Math::Derivative(Box::new(s("x")), Box::new(s("x"))),
                Math::Apply("f".to_owned(), vec![s("x")]),
                product(vec![n("3"), Math::Reciprocal(Box::new(n("4")))]),
            ]
        )
    );
    Ok(())
}

#[test]
fn lowering_gives_joins_meets_and_complements_their_own_nodes() -> anyhow::Result<()> {
    let grammar = Grammar::new()
        .infix("|", 1, Assoc::Left)?
        .infix("&", 2, Assoc::Left)?
        .prefix("~", 3)?
        .role("|", Role::Join)?
        .role("&", Role::Meet)?
        .role("~", Role::Complement)?;
    assert_eq!(
        Math::from_ast(&grammar.parse("x | y & ~z & {0} | (x | y)")?, &grammar),
        Math::Join(vec![
            s("x"),
            Math::Meet(vec![s("y"), Math::Complement(Box::new(s("z"))), n("{0}")]),
            Math::Join(vec![s("x"), s("y")]),
        ])
    );
    Ok(())
}

#[test]
fn lowering_flattens_chains_but_not_parentheses() -> anyhow::Result<()> {
    assert_eq!(
        lowered("x + (y + z)")?,
        Math::Sum(vec![s("x"), Math::Sum(vec![s("y"), s("z")])])
    );
    Ok(())
}

#[test]
fn a_lone_negative_power_of_a_commutative_product_is_a_product() -> anyhow::Result<()> {
    let power = Math::Power(Box::new(s("x")), Box::new(Math::Neg(Box::new(n("2")))));
    assert_eq!(lowered("x^-2")?, product(vec![power.clone()]));
    assert_eq!(lowered("y*x^-2")?, product(vec![s("y"), power]));
    assert_eq!(
        lowered("x^-2")?.printed(&LatexPrinter::DEFAULT),
        "\\frac{1}{x^{2}}"
    );
    Ok(())
}

#[test]
fn a_numeral_with_a_slash_is_a_ratio() -> anyhow::Result<()> {
    let literal = Ast::literal_of(&"-3/2", "-");
    let math = Math::from_ast(&literal, &field_grammar()?);
    assert_eq!(math.printed(&LatexPrinter::DEFAULT), "-\\frac{3}{2}");
    Ok(())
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
fn every_node_prints_in_latex() {
    let x = || Box::new(s("x"));
    let nodes = [
        (Math::Neg(x()), "-x"),
        (
            Math::Ratio(Box::new(Math::Neg(Box::new(n("3")))), Box::new(n("2"))),
            "-\\frac{3}{2}",
        ),
        (Math::Multiple(x(), Box::new(n("3"))), "3 x"),
        (
            Math::Operation("o".to_owned(), vec![s("f"), s("g")]),
            "f o g",
        ),
        (Math::Derivative(x(), x()), "\\frac{d}{d x} x"),
        (Math::Differential(x()), "dx"),
        (
            Math::Wedge(vec![
                Math::Differential(x()),
                Math::Differential(Box::new(s("y"))),
            ]),
            "dx \\wedge dy",
        ),
        (Math::Equation(x(), Box::new(n("1"))), "x = 1"),
        (Math::Join(vec![s("x"), s("y")]), "x \\vee y"),
        (Math::Meet(vec![s("x"), s("y")]), "x \\wedge y"),
        (Math::Complement(x()), "\\neg x"),
        (
            Math::Matrix(vec![vec![s("x"), n("0")], vec![n("1"), s("y")]]),
            "\\begin{pmatrix} x & 0 \\\\ 1 & y \\end{pmatrix}",
        ),
        (n("{0, 2}"), "\\left\\{0, 2\\right\\}"),
        (n("{}"), "\\emptyset"),
        (Math::Apply("exp".to_owned(), vec![s("x")]), "e^{x}"),
        (
            Math::Apply("f".to_owned(), vec![s("x")]),
            "\\operatorname{f}\\left(x\\right)",
        ),
    ];
    for (math, latex) in nodes {
        assert_eq!(math.printed(&LatexPrinter::DEFAULT), latex);
    }
}

#[test]
fn joins_print_as_unions_when_the_printer_is_set_to() {
    let sets = LatexPrinter {
        joins_as_unions: true,
        ..LatexPrinter::DEFAULT
    };
    let complement = |m: Math| Math::Complement(Box::new(m));
    let math = Math::Join(vec![
        Math::Meet(vec![s("x"), complement(s("y"))]),
        complement(complement(Math::Join(vec![s("x"), n("{1}")]))),
    ]);
    assert_eq!(
        math.printed(&sets),
        "\\left(x \\cap y^{c}\\right) \\cup \\left(\\left(x \\cup \\left\\{1\\right\\}\\right)^{c}\\right)^{c}"
    );
    assert_eq!(
        math.printed(&LatexPrinter::DEFAULT),
        "\\left(x \\wedge \\neg y\\right) \\vee \\neg \\neg \\left(x \\vee \\left\\{1\\right\\}\\right)"
    );
}

#[cfg(feature = "jupyter")]
mod jupyter {
    use super::*;
    use crate::print::jupyter::MimeBundle;

    struct Fraction;

    impl ToMath for Fraction {
        fn to_math(&self) -> Math {
            Math::Ratio(Box::new(n("1")), Box::new(n("2")))
        }
    }

    impl fmt::Display for Fraction {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("1/2")
        }
    }

    #[test]
    fn a_bundle_holds_the_text_and_the_formula_in_display_math() {
        let bundle = MimeBundle::of(&Fraction);
        assert_eq!(bundle.plain(), "1/2");
        assert_eq!(bundle.latex(), "$$\\frac{1}{2}$$");
    }

    #[test]
    fn a_bundle_is_written_as_one_evcxr_block_per_mime_type() {
        let mut out = Vec::new();
        MimeBundle::of(&Fraction).write_to(&mut out).unwrap();
        assert_eq!(
            String::from_utf8(out).unwrap(),
            "EVCXR_BEGIN_CONTENT text/plain\n1/2\nEVCXR_END_CONTENT\n\
             EVCXR_BEGIN_CONTENT text/latex\n$$\\frac{1}{2}$$\nEVCXR_END_CONTENT\n"
        );
    }
}

#[test]
fn unicode_writes_integer_exponents_as_superscripts_and_others_after_a_caret() {
    let unicode = |math: Math| math.printed(&UnicodePrinter::DEFAULT);
    let power = |base: Math, exponent: Math| Math::Power(Box::new(base), Box::new(exponent));
    let neg = |m: Math| Math::Neg(Box::new(m));
    assert_eq!(unicode(power(s("x"), n("2"))), "x\u{b2}");
    assert_eq!(unicode(power(s("x"), n("10"))), "x\u{b9}\u{2070}");
    assert_eq!(unicode(power(s("x"), neg(n("3")))), "x\u{207b}\u{b3}");
    assert_eq!(unicode(power(s("x"), s("n"))), "x^n");
    assert_eq!(
        unicode(power(s("x"), Math::Sum(vec![s("n"), n("1")]))),
        "x^(n + 1)"
    );
    assert_eq!(
        unicode(power(Math::Sum(vec![s("x"), n("1")]), n("2"))),
        "(x + 1)\u{b2}"
    );
    assert_eq!(
        unicode(power(power(s("x"), n("2")), n("3"))),
        "(x\u{b2})\u{b3}"
    );
    let half = Math::Ratio(Box::new(n("1")), Box::new(n("2")));
    assert_eq!(unicode(power(s("x"), half.clone())), "\u{221a}x");
    assert_eq!(
        unicode(power(Math::Sum(vec![s("x"), n("1")]), half)),
        "\u{221a}(x + 1)"
    );
    assert_eq!(unicode(Math::Inverse(Box::new(s("g")))), "g\u{207b}\u{b9}");
}

#[test]
fn unicode_writes_greek_names_as_letters_and_numeral_suffixes_as_subscripts() {
    let unicode = |name: &str| s(name).printed(&UnicodePrinter::DEFAULT);
    assert_eq!(unicode("x"), "x");
    assert_eq!(unicode("theta"), "\u{3b8}");
    assert_eq!(unicode("Omega_0"), "\u{3a9}\u{2080}");
    assert_eq!(unicode("x1"), "x\u{2081}");
    assert_eq!(unicode("beta12"), "\u{3b2}\u{2081}\u{2082}");
    assert_eq!(unicode("x_max"), "x_max");
    assert_eq!(unicode("thetas"), "thetas");
}

#[test]
fn unicode_joins_factors_with_a_dot_and_folds_reciprocals_under_a_slash() {
    let unicode = |math: Math| math.printed(&UnicodePrinter::DEFAULT);
    let reciprocal = |m: Math| Math::Reciprocal(Box::new(m));
    assert_eq!(
        unicode(product(vec![n("2"), s("x"), s("y")])),
        "2\u{b7}x\u{b7}y"
    );
    assert_eq!(unicode(product(vec![n("-1"), s("x"), s("y")])), "-x\u{b7}y");
    assert_eq!(unicode(product(vec![s("x"), reciprocal(s("y"))])), "x/y");
    assert_eq!(
        unicode(product(vec![
            s("x"),
            reciprocal(s("y")),
            reciprocal(s("z"))
        ])),
        "x/(y\u{b7}z)"
    );
    assert_eq!(
        unicode(product(vec![
            Math::Sum(vec![s("x"), n("1")]),
            reciprocal(Math::Sum(vec![s("y"), n("1")])),
        ])),
        "(x + 1)/(y + 1)"
    );
    assert_eq!(unicode(reciprocal(s("x"))), "1/x");
    let negative_power = Math::Power(Box::new(s("x")), Box::new(Math::Neg(Box::new(n("2")))));
    assert_eq!(unicode(product(vec![negative_power.clone()])), "1/x\u{b2}");
    let unfolded = UnicodePrinter {
        fold_fractions: false,
        ..UnicodePrinter::DEFAULT
    };
    assert_eq!(
        product(vec![s("x"), reciprocal(s("y"))]).printed(&unfolded),
        "x\u{b7}y\u{207b}\u{b9}"
    );
    let noncommutative = Math::Product {
        factors: vec![s("x"), Math::Inverse(Box::new(s("y")))],
        commutative: false,
    };
    assert_eq!(unicode(noncommutative), "x\u{b7}y\u{207b}\u{b9}");
}

#[test]
fn every_node_prints_in_unicode() {
    let x = || Box::new(s("x"));
    let nodes = [
        (Math::Neg(x()), "-x"),
        (
            Math::Ratio(Box::new(Math::Neg(Box::new(n("3")))), Box::new(n("2"))),
            "-3/2",
        ),
        (Math::Multiple(x(), Box::new(n("3"))), "3\u{b7}x"),
        (
            Math::Operation("o".to_owned(), vec![s("f"), s("g")]),
            "f o g",
        ),
        (Math::Derivative(x(), x()), "d/dx x"),
        (
            Math::Integral(Box::new(Math::Apply("sin".to_owned(), vec![s("x")])), x()),
            "\u{222b} sin(x) dx",
        ),
        (Math::Differential(x()), "dx"),
        (
            Math::Wedge(vec![
                Math::Differential(x()),
                Math::Differential(Box::new(s("y"))),
            ]),
            "dx \u{2227} dy",
        ),
        (Math::Equation(x(), Box::new(n("1"))), "x = 1"),
        (Math::Join(vec![s("x"), s("y")]), "x \u{2228} y"),
        (Math::Meet(vec![s("x"), s("y")]), "x \u{2227} y"),
        (Math::Complement(x()), "\u{ac}x"),
        (
            Math::Matrix(vec![vec![s("x"), n("0")], vec![n("1"), s("y")]]),
            "[[x, 0], [1, y]]",
        ),
        (n("{0, 2}"), "{0, 2}"),
        (n("{}"), "\u{2205}"),
        (Math::Apply("f".to_owned(), vec![s("x"), s("y")]), "f(x, y)"),
        (
            Math::Sum(vec![
                s("x"),
                Math::Neg(Box::new(product(vec![n("2"), s("y")]))),
            ]),
            "x - 2\u{b7}y",
        ),
        (
            Math::Neg(Box::new(Math::Sum(vec![s("x"), n("1")]))),
            "-(x + 1)",
        ),
    ];
    for (math, unicode) in nodes {
        assert_eq!(math.printed(&UnicodePrinter::DEFAULT), unicode);
    }
}

#[test]
fn unicode_joins_print_as_unions_when_the_printer_is_set_to() {
    let sets = UnicodePrinter {
        joins_as_unions: true,
        ..UnicodePrinter::DEFAULT
    };
    let complement = |m: Math| Math::Complement(Box::new(m));
    let math = Math::Join(vec![
        Math::Meet(vec![s("x"), complement(s("y"))]),
        complement(Math::Join(vec![s("x"), n("{1}")])),
    ]);
    assert_eq!(
        math.printed(&sets),
        "(x \u{2229} y\u{1d9c}) \u{222a} (x \u{222a} {1})\u{1d9c}"
    );
    assert_eq!(
        math.printed(&UnicodePrinter::DEFAULT),
        "(x \u{2227} \u{ac}y) \u{2228} \u{ac}(x \u{2228} {1})"
    );
}

#[test]
fn a_parsed_expression_prints_in_unicode_with_the_notation_of_its_grammar() -> anyhow::Result<()> {
    let grammar = field_grammar()?;
    let math = Math::from_ast(&grammar.parse("(x + 1)^2*pi/y^3 - 1/2")?, &grammar);
    assert_eq!(
        math.printed(&UnicodePrinter::DEFAULT),
        "(x + 1)\u{b2}\u{b7}\u{3c0}/y\u{b3} - 1/2"
    );
    Ok(())
}
