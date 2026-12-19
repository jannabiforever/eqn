//! Polynomials over a commutative ring and what the ring's structure makes
//! of them.
//!
//! [`Polynomial<R>`] is `R[x_1, ..., x_n]` on the symbols of `R`'s domain
//! and [`univariate::Univariate<R>`] is `R[x]`. Each property of `R` that
//! carries over to the polynomial ring is an impl: gcds and resultants over
//! a GCD domain, factorization over the integers, the
//! rationals and finite fields ([`factor`]), the finite fields `F_{p^n}`
//! as quotients of `F_p[x]` ([`finite_field`]), and solvers for polynomial
//! equations ([`solver`]).

#![warn(missing_docs)]

use std::collections::BTreeMap;
use std::collections::btree_map::Entry;
use std::marker::PhantomData;
use std::num::NonZeroUsize;
use std::ops::{Add, Mul, Neg};

use eqn_algebra::differential::{
    Additive, Commuting, Composition, Derivation, DifferentialRing, Leibniz, RationalComposition,
};
use eqn_algebra::field::fraction::{Frac, Fraction, FractionField};
use eqn_algebra::module::{Module, ModuleElem, ModuleScalar};
use eqn_algebra::ring::domain::GcdDomain;
use eqn_algebra::ring::{CommutativeRing, RingElem, RingExpr, SemiRing};
use eqn_core::op::BinaryOperator;
use eqn_core::quotient::Quotient;
use eqn_core::set::Set;
use eqn_core::symbol::Symbol;

/// The field of algebraic numbers.
pub mod algebraic;
mod arithmetic;
/// Polynomial congruences modulo `n`, and systems of congruences to
/// several moduli.
pub mod congruence;
pub mod constant_coefficients;
/// Rings of ordinary differential polynomials and Ritt's reduction.
pub mod differential;
mod domain;
pub mod factor;
/// Finite fields `F_{p^n}` as quotients `F_p[x] / (M)` by an irreducible `M`.
pub mod finite_field;
/// Monomial orders, Groebner bases and ideals of polynomial rings over a
/// field.
pub mod groebner;
/// Integration of rational functions.
pub mod integration;
/// Liouvillian solutions of second-order linear differential equations.
pub mod kovacic;
pub mod linear_system;
/// Ore polynomial rings: linear differential and recurrence operators.
pub mod ore;
mod parse;
/// Polynomial solutions of linear differential and recurrence equations.
pub mod polynomial_solutions;
pub mod polynomial_system;
mod print;
/// Rational solutions of linear differential and recurrence equations.
pub mod rational_solutions;
/// The ordered field of real algebraic numbers.
pub mod real_algebraic;
/// Differential elimination: radical differential ideals and their
/// regular components.
pub mod rosenfeld_groebner;
pub mod solver;
pub mod univariate;

// NOTE: the crate README's examples compile as doctests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
pub struct ReadmeDoctests;

// ================================================================================
// Monomial
// ================================================================================

/// A product of symbols of `D` with positive exponents; the empty product is
/// `1`.
#[derive_where::derive_where(Clone, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Monomial<D: Set>(BTreeMap<Symbol<D>, NonZeroUsize>);

impl<D: Set> Monomial<D> {
    /// The empty product.
    pub const ONE: Self = Self(BTreeMap::new());

    /// Whether this is the empty product.
    pub fn is_one(&self) -> bool {
        self.0.is_empty()
    }

    /// `\partial_s` as a monomial: the exponent of `s` and the monomial with
    /// that exponent lowered by one, or `None` when `s` does not occur.
    fn derive(mut self, s: &Symbol<D>) -> Option<(usize, Self)> {
        let exponent = self.0.remove(s)?.get();
        if let Some(reduced) = NonZeroUsize::new(exponent - 1) {
            self.0.insert(s.clone(), reduced);
        }
        Some((exponent, self))
    }
}

impl<D: Set> From<Symbol<D>> for Monomial<D> {
    fn from(s: Symbol<D>) -> Self {
        Self(BTreeMap::from([(s, NonZeroUsize::MIN)]))
    }
}

/// # Panics
///
/// Panics if an exponent of the product overflows `usize`.
impl<D: Set> Mul for Monomial<D> {
    type Output = Self;

    fn mul(mut self, rhs: Self) -> Self {
        for (s, e) in rhs.0 {
            self.0
                .entry(s)
                .and_modify(|total| *total = total.checked_add(e.get()).expect("exponent overflow"))
                .or_insert(e);
        }
        self
    }
}

// ================================================================================
// Polynomial
// ================================================================================

/// An element of `R[x_1, ..., x_n]` on the symbols of `R`'s domain: a finite
/// sum of monomials with nonzero coefficients, so equality is equality of
/// polynomials.
#[derive_where::derive_where(Clone, Debug, Eq, Hash, PartialEq; RingElem<R>)]
pub struct Polynomial<R: CommutativeRing> {
    constant: RingElem<R>,
    terms: BTreeMap<Monomial<R::Domain>, RingElem<R>>,
}

impl<R: CommutativeRing> Polynomial<R> {
    /// The zero polynomial.
    pub fn zero() -> Self {
        Self {
            constant: R::zero(),
            terms: BTreeMap::new(),
        }
    }

    /// The constant polynomial `1`.
    pub fn one() -> Self {
        Self {
            constant: R::one(),
            terms: BTreeMap::new(),
        }
    }

    /// The constant polynomial `value`.
    pub fn constant(value: RingElem<R>) -> Self {
        Self {
            constant: value,
            terms: BTreeMap::new(),
        }
    }

    /// `self^{exponent}`.
    ///
    /// # Panics
    ///
    /// Panics if an exponent of the result overflows `usize`.
    // ponytail: repeated multiplication, square-and-multiply if exponents grow
    pub fn pow(self, exponent: NonZeroUsize) -> Self {
        (1..exponent.get()).fold(self.clone(), |acc, _| acc * self.clone())
    }

    fn into_terms(self) -> impl Iterator<Item = (Monomial<R::Domain>, RingElem<R>)> {
        std::iter::once((Monomial::ONE, self.constant)).chain(self.terms)
    }
}

/// Collects like terms and drops zero coefficients.
impl<R: CommutativeRing> FromIterator<(Monomial<R::Domain>, RingElem<R>)> for Polynomial<R> {
    fn from_iter<I: IntoIterator<Item = (Monomial<R::Domain>, RingElem<R>)>>(iter: I) -> Self {
        let mut polynomial = Self::zero();
        for (monomial, coefficient) in iter {
            if monomial.is_one() {
                polynomial.constant = R::add(polynomial.constant, coefficient);
                continue;
            }
            match polynomial.terms.entry(monomial) {
                Entry::Vacant(slot) => {
                    slot.insert(coefficient);
                }
                Entry::Occupied(mut slot) => {
                    *slot.get_mut() = R::add(slot.get().clone(), coefficient);
                }
            }
        }
        polynomial
            .terms
            .retain(|_, coefficient| *coefficient != R::zero());
        polynomial
    }
}

impl<R: CommutativeRing> From<Symbol<R::Domain>> for Polynomial<R> {
    fn from(s: Symbol<R::Domain>) -> Self {
        [(Monomial::from(s), R::one())].into_iter().collect()
    }
}

/// Evaluation of the free ring expression: the unique ring map sending each
/// symbol to itself.
impl<R: CommutativeRing> From<RingExpr<R>> for Polynomial<R> {
    fn from(expr: RingExpr<R>) -> Self {
        match expr {
            RingExpr::Const(c) => Self::constant(c),
            RingExpr::Symbol(s) => Self::from(s),
            RingExpr::Neg(inner) => -Self::from(*inner),
            RingExpr::Add(v) => v.into_iter().map(Self::from).fold(Self::zero(), Add::add),
            RingExpr::Mul(v) => v.into_iter().map(Self::from).fold(Self::one(), Mul::mul),
            RingExpr::Pow { base, exponent } => Self::from(*base).pow(exponent),
        }
    }
}

/// The polynomial as a ring expression: the sum of its terms, each a
/// coefficient times a product of powers of symbols.
impl<R: CommutativeRing> From<Polynomial<R>> for RingExpr<R> {
    fn from(polynomial: Polynomial<R>) -> Self {
        Self::Add(
            polynomial
                .into_terms()
                .map(|(monomial, coefficient)| {
                    let powers = monomial.0.into_iter().map(|(s, exponent)| Self::Pow {
                        base: Box::new(Self::Symbol(s)),
                        exponent,
                    });
                    Self::Mul(
                        std::iter::once(Self::Const(coefficient))
                            .chain(powers)
                            .collect(),
                    )
                })
                .collect(),
        )
    }
}

impl<R: CommutativeRing> Add for Polynomial<R> {
    type Output = Self;

    fn add(self, rhs: Self) -> Self {
        self.into_terms().chain(rhs.into_terms()).collect()
    }
}

impl<R: CommutativeRing> Neg for Polynomial<R> {
    type Output = Self;

    fn neg(self) -> Self {
        self.into_terms()
            .map(|(monomial, coefficient)| (monomial, R::negate(coefficient)))
            .collect()
    }
}

impl<R: CommutativeRing> Mul for Polynomial<R> {
    type Output = Self;

    fn mul(self, rhs: Self) -> Self {
        let rhs: Vec<_> = rhs.into_terms().collect();
        self.into_terms()
            .flat_map(|(m, a)| {
                rhs.iter()
                    .map(move |(n, b)| (m.clone() * n.clone(), R::multiply(a.clone(), b.clone())))
            })
            .collect()
    }
}

// ================================================================================
// PolynomialRing
// ================================================================================

impl<R: CommutativeRing> Set for Polynomial<R> {}

#[derive(BinaryOperator)]
#[operator(
    domain = Polynomial<R>,
    symbol = R::ADD_SYMBOL,
    apply = Add::add,
    identity = Polynomial::zero(),
    inverse = Neg::neg,
    inverse_symbol = R::SUB_SYMBOL,
    associative,
    commutative,
)]
/// Addition of polynomials.
pub struct PolynomialAdd<R: CommutativeRing>(PhantomData<R>);

#[derive(BinaryOperator)]
#[operator(
    domain = Polynomial<R>,
    symbol = R::MUL_SYMBOL,
    apply = Mul::mul,
    identity = Polynomial::one(),
    associative,
    commutative,
)]
/// Multiplication of polynomials.
pub struct PolynomialMul<R: CommutativeRing>(PhantomData<R>);

/// The commutative ring of polynomials over `R`.
///
/// A newtype rather than the `(Polynomial, PolynomialAdd, PolynomialMul)` tuple
/// so this crate can implement foreign traits like [`DifferentialRing`] on it.
pub struct PolynomialRing<R: CommutativeRing>(PhantomData<R>);

impl<R: CommutativeRing> SemiRing for PolynomialRing<R> {
    type Domain = Polynomial<R>;
    type Addition = PolynomialAdd<R>;
    type Multiplication = PolynomialMul<R>;
}

impl<R: CommutativeRing> Module for PolynomialRing<R> {
    type Scalars = R;
    type Domain = Polynomial<R>;
    type Addition = PolynomialAdd<R>;

    fn scale(scalar: ModuleScalar<Self>, value: ModuleElem<Self>) -> ModuleElem<Self> {
        Polynomial::constant(scalar) * value
    }
}

/// The partial derivatives `\partial/\partial s` of polynomials, one per
/// symbol `s`.
pub struct PartialDerivative<R: CommutativeRing>(PhantomData<R>);

impl<R: CommutativeRing> Derivation for PartialDerivative<R> {
    type Domain = Polynomial<R>;
    type Index = Symbol<R::Domain>;

    fn apply(a: Polynomial<R>, s: &Self::Index) -> Polynomial<R> {
        a.terms
            .into_iter()
            .filter_map(|(monomial, coefficient)| {
                let (exponent, reduced) = monomial.derive(s)?;
                Some((reduced, R::multiply(R::from_usize(exponent), coefficient)))
            })
            .collect()
    }
}

impl<R: CommutativeRing> Additive<PolynomialAdd<R>> for PartialDerivative<R> {}
impl<R: CommutativeRing> Leibniz<PolynomialAdd<R>, PolynomialMul<R>> for PartialDerivative<R> {}
impl<R: CommutativeRing> Commuting for PartialDerivative<R> {}

/// The free commutative `R`-algebra on its symbols, with `\partial/\partial s`.
impl<R: CommutativeRing> DifferentialRing for PolynomialRing<R> {
    type Derivation = PartialDerivative<R>;
}

impl<R: CommutativeRing> Polynomial<R> {
    /// The image under the ring homomorphism to `A` that is `constant` on
    /// the coefficients and sends the symbol `s` to `point(s)`.
    fn image<A: CommutativeRing>(
        &self,
        constant: impl Fn(RingElem<R>) -> RingElem<A>,
        point: impl Fn(&Symbol<R::Domain>) -> RingElem<A>,
    ) -> RingElem<A> {
        self.terms
            .iter()
            .map(|(monomial, coefficient)| {
                monomial
                    .0
                    .iter()
                    .flat_map(|(symbol, exponent)| std::iter::repeat_n(symbol, exponent.get()))
                    .fold(constant(coefficient.clone()), |product, symbol| {
                        A::multiply(product, point(symbol))
                    })
            })
            .fold(constant(self.constant.clone()), A::add)
    }
}

/// Polynomials compose by substituting polynomials for symbols, and
/// substituting never fails.
impl<R: CommutativeRing> Composition for PolynomialRing<R> {
    fn compose(
        f: &Polynomial<R>,
        substitution: &[(Symbol<R::Domain>, Polynomial<R>)],
    ) -> Option<Polynomial<R>> {
        Some(f.image::<Self>(Polynomial::constant, |symbol| {
            substitution
                .iter()
                .find(|(index, _)| index == symbol)
                .map_or_else(|| Polynomial::from(symbol.clone()), |(_, g)| g.clone())
        }))
    }
}

/// Polynomials take fractions of polynomials for their symbols.
impl<R: GcdDomain> RationalComposition for PolynomialRing<R> {
    fn compose_fractions(
        f: &Polynomial<R>,
        substitution: &[(Symbol<R::Domain>, Frac<Self>)],
    ) -> Option<Frac<Self>> {
        let included = |p: Polynomial<R>| Quotient::new(Fraction::integral(p));
        Some(f.image::<FractionField<Self>>(
            |c| included(Polynomial::constant(c)),
            |symbol| {
                substitution
                    .iter()
                    .find(|(index, _)| index == symbol)
                    .map_or_else(
                        || included(Polynomial::from(symbol.clone())),
                        |(_, g)| g.clone(),
                    )
            },
        ))
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::algebra::Algebra;
    use eqn_algebra::number::{ZAdd, ZMul};
    use eqn_core::set::Z;

    use super::*;

    type R = (ZAdd, ZMul);
    type P = Polynomial<R>;
    type Poly = PolynomialRing<R>;

    fn poly(src: &str) -> P {
        src.parse().unwrap()
    }

    fn xs() -> Symbol<Z> {
        Symbol::new("x")
    }

    fn ys() -> Symbol<Z> {
        Symbol::new("y")
    }

    #[test]
    fn equality_is_equality_of_polynomials() {
        assert_eq!(poly("x + y"), poly("y + x"));
        assert_eq!(poly("x - x"), P::zero());
        assert_eq!(poly("(x + 1) (x - 1)"), poly("x^2 - 1"));
        assert_eq!(poly("0 x"), P::zero());
        assert_ne!(poly("x"), poly("y"));
    }

    #[test]
    fn ring_laws_hold_on_representatives() {
        let samples = ["0", "3", "x", "y - 1", "x y + x^2"].map(poly);
        for a in &samples {
            for b in &samples {
                assert_eq!(a.clone() * b.clone(), b.clone() * a.clone());
                for d in &samples {
                    assert_eq!(
                        (a.clone() * b.clone()) * d.clone(),
                        a.clone() * (b.clone() * d.clone())
                    );
                    assert_eq!(
                        a.clone() * (b.clone() + d.clone()),
                        a.clone() * b.clone() + a.clone() * d.clone()
                    );
                }
            }
        }
    }

    #[test]
    fn coefficients_scale_polynomials_and_embed_as_constants() {
        assert_eq!(Poly::scale(Z::from(3), poly("x")), poly("3 x"));
        assert_eq!(Poly::from_scalar(Z::from(4)), poly("4"));
    }

    #[test]
    fn coefficient_action_satisfies_the_algebra_laws() {
        let p = poly("x + 2");
        let q = poly("y - 3");

        assert_eq!(Poly::scale(Z::ZERO, p.clone()), P::zero());
        assert_eq!(Poly::scale(Z::from(1), p.clone()), p);
        assert_eq!(
            Poly::scale(Z::from(2 + 3), p.clone()),
            Poly::scale(Z::from(2), p.clone()) + Poly::scale(Z::from(3), p.clone())
        );
        assert_eq!(
            Poly::scale(Z::from(2 * 3), p.clone()),
            Poly::scale(Z::from(2), Poly::scale(Z::from(3), p.clone()))
        );
        assert_eq!(
            Poly::scale(Z::from(2), p.clone() + q.clone()),
            Poly::scale(Z::from(2), p.clone()) + Poly::scale(Z::from(2), q.clone())
        );
        assert_eq!(
            Poly::scale(Z::from(2), p.clone() * q.clone()),
            Poly::scale(Z::from(2), p.clone()) * q.clone()
        );
        assert_eq!(
            Poly::scale(Z::from(2), p.clone() * q.clone()),
            p * Poly::scale(Z::from(2), q)
        );
    }

    #[test]
    fn ring_expressions_evaluate_to_polynomials() {
        assert_eq!(poly("(x + 1)^2"), poly("x^2 + 2 x + 1"));
    }

    #[test]
    fn a_polynomial_read_as_an_expression_evaluates_back_to_itself() {
        for src in ["0", "-3", "x", "2 x^2 y - y + 7", "(x - y)^3"] {
            assert_eq!(P::from(RingExpr::from(poly(src))), poly(src), "{src}");
        }
    }

    #[test]
    fn derive_of_a_power() {
        assert_eq!(Poly::derive(poly("x^2"), &xs()), poly("2 x"));
    }

    #[test]
    fn derive_of_a_product() {
        assert_eq!(Poly::derive(poly("x y"), &xs()), poly("y"));
    }

    #[test]
    fn derive_of_a_sum_only_sees_its_own_variable() {
        assert_eq!(Poly::derive(poly("x^3 + y"), &ys()), poly("1"));
    }

    #[test]
    fn derive_of_a_constant_is_zero() {
        assert_eq!(Poly::derive(poly("5"), &xs()), P::zero());
    }

    #[test]
    fn derivations_commute_and_satisfy_leibniz() {
        let p = poly("x^2 y + x");
        let q = poly("x y^3 - 2");
        assert_eq!(
            Poly::derive(Poly::derive(p.clone(), &xs()), &ys()),
            Poly::derive(Poly::derive(p.clone(), &ys()), &xs())
        );
        assert_eq!(
            Poly::derive(p.clone() * q.clone(), &xs()),
            Poly::derive(p.clone(), &xs()) * q.clone() + p * Poly::derive(q, &xs())
        );
    }

    #[test]
    fn composition_substitutes_simultaneously_and_fixes_unlisted_symbols() {
        type P = Polynomial<(ZAdd, ZMul)>;
        let p = |source: &str| source.parse::<P>().expect("a polynomial");
        let x = Symbol::<Z>::new("x");
        let y = Symbol::<Z>::new("y");
        assert_eq!(
            PolynomialRing::compose(&p("x^2 * y + z + 3"), &[(x, p("y")), (y, p("x + 1"))]),
            Some(p("y^2 * (x + 1) + z + 3"))
        );
    }

    #[test]
    fn composition_is_a_ring_homomorphism_obeying_the_chain_rule() {
        type R = PolynomialRing<(ZAdd, ZMul)>;
        let p = |source: &str| {
            source
                .parse::<Polynomial<(ZAdd, ZMul)>>()
                .expect("a polynomial")
        };
        let symbols = ["x", "y", "z"].map(Symbol::<Z>::new);
        let g = [p("x * y - z"), p("y^2 + 2"), p("z")];
        let substitution: Vec<_> = symbols
            .iter()
            .cloned()
            .zip(g.iter().cloned())
            .take(2)
            .collect();
        let compose = |f: &Polynomial<(ZAdd, ZMul)>| R::compose(f, &substitution).expect("defined");
        let samples = [
            p("x^2 * y + z"),
            p("x * y * z - 4 * y^3"),
            p("7"),
            p("z^2 - x"),
        ];
        for a in &samples {
            for b in &samples {
                assert_eq!(compose(&(a.clone() + b.clone())), compose(a) + compose(b));
                assert_eq!(compose(&(a.clone() * b.clone())), compose(a) * compose(b));
            }
            for j in &symbols {
                let chain = symbols
                    .iter()
                    .zip(&g)
                    .map(|(i, g_i)| compose(&R::derive(a.clone(), i)) * R::derive(g_i.clone(), j))
                    .fold(Polynomial::zero(), |sum, term| sum + term);
                assert_eq!(R::derive(compose(a), j), chain);
            }
        }
    }

    #[test]
    fn rational_functions_compose_where_the_denominator_survives() {
        use eqn_algebra::number::{QAdd, QMul};
        type P = PolynomialRing<(QAdd, QMul)>;
        type K = FractionField<P>;
        let ratio = |n: &str, d: &str| -> Frac<P> {
            Quotient::new(Fraction::new(
                n.parse().expect("a polynomial"),
                d.parse().expect("a polynomial"),
            ))
        };
        let x = Symbol::new("x");
        assert_eq!(
            K::compose(&ratio("x + 1", "x - 1"), &[(x.clone(), ratio("1", "y"))]),
            Some(ratio("1 + y", "1 - y"))
        );
        assert_eq!(
            K::compose(&ratio("1", "x - 1"), &[(x, ratio("y", "y"))]),
            None
        );
    }
}
