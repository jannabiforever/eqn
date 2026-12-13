use eqn_algebra::field::fraction::{
    Frac, Fraction, FractionAdd, FractionField, FractionMul, LowestTerms, Q,
};
use eqn_algebra::field::{Field, Fp, PrimeField};
use eqn_algebra::operator_impl::{QAdd, QMul};
use eqn_algebra::ring::{Ring, SemiRing};
use eqn_core::op::BinaryOperator;
use eqn_core::quotient::{NormalForm, Quotient};
use eqn_poly::Polynomial;
use eqn_poly::univariate::{Univariate, UnivariateRing};

type Rationals = (QAdd, QMul);
type RationalPolynomials = UnivariateRing<Rationals>;
type RationalFunctions = FractionField<RationalPolynomials>;

type F3 = PrimeField<3>;
type F3Polynomials = UnivariateRing<F3>;
type F3Functions = FractionField<F3Polynomials>;

fn over_q(src: &str) -> Univariate<Rationals> {
    Univariate::try_from(src.parse::<Polynomial<Rationals>>().unwrap()).unwrap()
}

fn rational_function(numerator: &str, denominator: &str) -> Frac<RationalPolynomials> {
    Quotient::new(Fraction::new(over_q(numerator), over_q(denominator)))
}

fn over_f3<const N: usize>(coefficients: [u64; N]) -> Univariate<F3> {
    Univariate::new(coefficients.map(Fp::new).to_vec())
}

/// Every polynomial over `F_3` of degree below two, and the nonzero ones.
fn f3_linear() -> (Vec<Univariate<F3>>, Vec<Univariate<F3>>) {
    let all: Vec<_> = (0..3)
        .flat_map(|a| (0..3).map(move |b| over_f3([a, b])))
        .collect();
    let nonzero = all.iter().filter(|p| !p.is_zero()).cloned().collect();
    (all, nonzero)
}

/// Fractions over `F_3[x]` with numerator and denominator of degree below
/// two, most of them not in lowest terms.
fn f3_fractions() -> Vec<Fraction<F3Polynomials>> {
    let (all, nonzero) = f3_linear();
    all.iter()
        .flat_map(|n| {
            nonzero
                .iter()
                .map(move |d| Fraction::new(n * &over_f3([1, 1]), d * &over_f3([1, 1])))
        })
        .collect()
}

#[test]
fn x_squared_minus_one_over_x_minus_one_is_x_plus_one() {
    assert_eq!(
        rational_function("x^2 - 1", "x - 1"),
        rational_function("x + 1", "1")
    );
}

#[test]
fn a_rational_function_is_held_with_a_monic_denominator() {
    let half = "1/2".parse::<Q>().unwrap();
    let reduced = rational_function("2 x", "4 x + 2").into_representative();

    assert_eq!(
        reduced.numerator(),
        &Univariate::new(vec![Rationals::zero(), half.clone()])
    );
    assert_eq!(
        reduced.denominator(),
        &Univariate::new(vec![half, Rationals::one()])
    );
}

#[test]
fn one_over_x_plus_one_over_x_plus_one_is_two_x_plus_one_over_x_squared_plus_x() {
    assert_eq!(
        RationalFunctions::add(rational_function("1", "x"), rational_function("1", "x + 1")),
        rational_function("2 x + 1", "x^2 + x")
    );
}

#[test]
fn lowest_terms_over_f3_polynomials_are_a_congruence_for_both_fraction_operations() {
    let fractions = f3_fractions();
    for a in &fractions {
        for b in &fractions {
            let (a_reduced, b_reduced) = (
                LowestTerms::reduce(a.clone()),
                LowestTerms::reduce(b.clone()),
            );

            assert_eq!(
                LowestTerms::reduce(FractionAdd::apply(a.clone(), b.clone())),
                LowestTerms::reduce(FractionAdd::apply(a_reduced.clone(), b_reduced.clone()))
            );
            assert_eq!(
                LowestTerms::reduce(FractionMul::apply(a.clone(), b.clone())),
                LowestTerms::reduce(FractionMul::apply(a_reduced, b_reduced))
            );
        }
    }
}

#[test]
fn rational_functions_over_f3_satisfy_the_field_laws() {
    let elements: Vec<Frac<F3Polynomials>> =
        f3_fractions().into_iter().map(Quotient::new).collect();
    let sample = &elements[..20];

    for a in &elements {
        assert_eq!(
            F3Functions::add(a.clone(), F3Functions::negate(a.clone())),
            F3Functions::zero()
        );
        if *a != F3Functions::zero() {
            assert_eq!(
                F3Functions::multiply(a.clone(), F3Functions::invert(a.clone())),
                F3Functions::one()
            );
        }
    }

    for a in sample {
        for b in sample {
            assert_eq!(
                F3Functions::multiply(a.clone(), b.clone()),
                F3Functions::multiply(b.clone(), a.clone())
            );
            for c in sample {
                assert_eq!(
                    F3Functions::add(F3Functions::add(a.clone(), b.clone()), c.clone()),
                    F3Functions::add(a.clone(), F3Functions::add(b.clone(), c.clone()))
                );
                assert_eq!(
                    F3Functions::multiply(a.clone(), F3Functions::add(b.clone(), c.clone())),
                    F3Functions::add(
                        F3Functions::multiply(a.clone(), b.clone()),
                        F3Functions::multiply(a.clone(), c.clone())
                    )
                );
            }
        }
    }
}
