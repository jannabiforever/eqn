use eqn_algebra::field::PrimeField;
use eqn_algebra::field::fraction::Fraction;
use eqn_algebra::number::{QAdd, QMul};
use eqn_poly::Polynomial;
use eqn_poly::univariate::{Univariate, UnivariateRing};

type Rationals = (QAdd, QMul);
type RationalPolynomials = UnivariateRing<Rationals>;

fn over_q(src: &str) -> Univariate<Rationals> {
    Univariate::try_from(src.parse::<Polynomial<Rationals>>().unwrap()).unwrap()
}

fn fraction(numerator: &str, denominator: &str) -> Fraction<RationalPolynomials> {
    Fraction::new(over_q(numerator), over_q(denominator))
}

#[test]
fn one_over_x_squared_minus_one_splits_over_its_two_roots() {
    let parts = fraction("1", "x^2 - 1").apart();
    assert_eq!(parts.to_string(), "(1/2)/(x - 1) - (1/2)/(x + 1)");
}

#[test]
fn a_repeated_factor_gives_a_term_for_each_power() {
    let parts = fraction("x^2 + 1", "x^3 - x^2").apart();
    assert_eq!(parts.to_string(), "2/(x - 1) - 1/x^2 - 1/x");
    assert_eq!(parts.terms.len(), 3);
}

#[test]
fn an_improper_fraction_keeps_its_polynomial_part() {
    let parts = fraction("x^3 + 2*x^2 + 1", "x^2 - 1").apart();
    assert_eq!(parts.polynomial, over_q("x + 2"));
}

#[test]
fn partial_fractions_add_up_to_the_fraction() {
    for (numerator, denominator) in [
        ("1", "x^2 - 1"),
        ("x^2 + 1", "x^3 - x^2"),
        ("x^5 + 3*x - 2", "(x - 1)^2*(x^2 + 1)^2*x"),
        ("7", "x^4 - 1"),
        ("0", "x + 1"),
        ("3*x^2 + 1", "5"),
        ("x^2 + 1", "x^2 + 1"),
    ] {
        let fraction = fraction(numerator, denominator);
        assert_eq!(
            fraction.clone().apart().sum(),
            fraction.cancel(),
            "{numerator} / {denominator}"
        );
    }
}

#[test]
fn every_numerator_has_smaller_degree_than_its_irreducible() {
    let parts = fraction("x^5 + 3*x - 2", "(x - 1)^2*(x^2 + 1)^2*x").apart();
    for term in &parts.terms {
        assert!(term.numerator.degree() < term.irreducible.degree());
    }
}

#[test]
fn cancelling_divides_out_the_common_factor() {
    let cancelled = fraction("x^2 - 1", "x^2 + 2*x + 1").cancel();
    assert_eq!(cancelled, fraction("x - 1", "x + 1").cancel());
    assert_eq!(cancelled.to_string(), "(x - 1)/(x + 1)");
}

#[test]
fn partial_fractions_over_a_finite_field_add_up_to_the_fraction() {
    type F5 = PrimeField<5>;
    let numerator =
        Univariate::<F5>::try_from("x^2 + 3".parse::<Polynomial<F5>>().unwrap()).unwrap();
    let denominator =
        Univariate::<F5>::try_from("x^3 + 4*x".parse::<Polynomial<F5>>().unwrap()).unwrap();
    let fraction = Fraction::<UnivariateRing<F5>>::new(numerator, denominator);
    assert_eq!(fraction.clone().apart().sum(), fraction.cancel());
}
