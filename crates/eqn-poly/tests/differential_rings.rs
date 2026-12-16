use std::fmt::Debug;

use eqn_algebra::differential::{DerivationIndex, DifferentialRing};
use eqn_algebra::field::fraction::{Frac, Fraction, FractionField};
use eqn_algebra::number::{QAdd, QMul};
use eqn_algebra::ring::{Ring, RingElem};
use eqn_core::quotient::Quotient;
use eqn_core::symbol::Symbol;
use eqn_poly::univariate::{Univariate, UnivariateRing};
use eqn_poly::{Polynomial, PolynomialRing};

type Rationals = (QAdd, QMul);
type Polynomials = PolynomialRing<Rationals>;
type RationalPolynomials = UnivariateRing<Rationals>;
type RationalFunctions = FractionField<RationalPolynomials>;

fn polynomial(src: &str) -> Polynomial<Rationals> {
    src.parse().unwrap()
}

fn over_q(src: &str) -> Univariate<Rationals> {
    Univariate::try_from(polynomial(src)).unwrap()
}

fn rational_function(numerator: &str, denominator: &str) -> Frac<RationalPolynomials> {
    Quotient::new(Fraction::new(over_q(numerator), over_q(denominator)))
}

fn rational_functions() -> Vec<Frac<RationalPolynomials>> {
    vec![
        rational_function("0", "1"),
        rational_function("3", "2"),
        rational_function("x", "1"),
        rational_function("1", "x"),
        rational_function("x^2 + 1", "x - 1"),
        rational_function("2 x", "x^3 + x + 1"),
    ]
}

/// Checks the laws a differential ring declares on every pair of
/// `samples` and every pair of `indices`.
fn assert_derivation_laws<R>(samples: &[RingElem<R>], indices: &[DerivationIndex<R>])
where
    R: DifferentialRing,
    RingElem<R>: Debug,
{
    for i in indices {
        for a in samples {
            for b in samples {
                assert_eq!(
                    R::derive(R::add(a.clone(), b.clone()), i),
                    R::add(R::derive(a.clone(), i), R::derive(b.clone(), i)),
                    "additivity at {a:?}, {b:?}"
                );
                assert_eq!(
                    R::derive(R::multiply(a.clone(), b.clone()), i),
                    R::add(
                        R::multiply(R::derive(a.clone(), i), b.clone()),
                        R::multiply(a.clone(), R::derive(b.clone(), i)),
                    ),
                    "the Leibniz rule at {a:?}, {b:?}"
                );
            }
            for j in indices {
                assert_eq!(
                    R::derive(R::derive(a.clone(), i), j),
                    R::derive(R::derive(a.clone(), j), i),
                    "commutation at {a:?}"
                );
            }
        }
    }
}

#[test]
fn partial_derivatives_of_polynomials_are_commuting_derivations() {
    let samples = ["0", "5", "x", "x y + 1", "x^3 - 2 y^2 z", "x y z + z^2"].map(polynomial);
    let indices = ["x", "y", "z"].map(Symbol::new);

    assert_derivation_laws::<Polynomials>(&samples, &indices);
}

#[test]
fn the_derivative_of_univariate_polynomials_is_a_derivation() {
    let samples = ["0", "7", "x", "x^2 + 1", "3 x^4 - x"].map(over_q);

    assert_derivation_laws::<RationalPolynomials>(&samples, &[()]);
}

#[test]
fn the_quotient_rule_extends_the_derivation_to_rational_functions() {
    assert_derivation_laws::<RationalFunctions>(&rational_functions(), &[()]);
}

#[test]
fn the_quotient_rule_agrees_with_the_derivation_on_polynomials() {
    for p in ["0", "7", "x^2 + 1", "3 x^4 - x"].map(over_q) {
        assert_eq!(
            RationalFunctions::derive(Quotient::new(Fraction::integral(p.clone())), &()),
            Quotient::new(Fraction::integral(RationalPolynomials::derive(p, &())))
        );
    }
}

#[test]
fn the_derivative_of_an_inverse_is_minus_the_derivative_over_the_square() {
    assert_eq!(
        RationalFunctions::derive(rational_function("1", "x"), &()),
        RationalFunctions::negate(rational_function("1", "x^2"))
    );
}

#[test]
fn the_constants_of_rational_functions_are_the_rational_numbers() {
    for f in rational_functions() {
        let fraction = f.clone().into_representative();
        let is_number = *fraction.denominator() == over_q("1")
            && fraction
                .numerator()
                .degree()
                .is_none_or(|degree| degree == 0);
        assert_eq!(RationalFunctions::is_constant(&f, &()), is_number, "{f:?}");
    }
}
