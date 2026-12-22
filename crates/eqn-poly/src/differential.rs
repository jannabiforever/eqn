//! Rings of ordinary differential polynomials `R\{y_1, ..., y_n\}` over a
//! ring of constants `R`: rankings, leaders, initials and separants, and
//! Ritt's reduction, the division step of differential elimination.
//!
//! # Mental model
//!
//! A differential polynomial is an ordinary polynomial whose variables are
//! `y`, `y'`, `y''`, and so on, treated as independent symbols. The
//! derivative of a polynomial in them is the chain rule, `y` going to `y'`,
//! `y'` to `y''`, and so on. What a differential equation lets one do is
//! use `y'' = y` to eliminate `y''` wherever it occurs, as division by a
//! polynomial eliminates its leading term. Which derivative is the highest,
//! and so the one to eliminate, is a choice, a ranking, in the way that a
//! monomial order is for Groebner bases.
//!
//! Ritt's reduction is division with that rule. The dividend `p` is
//! reduced by differentiating the divisor as many times as it takes for its
//! leader to meet the highest derivative of `p` that can be eliminated, and
//! then pseudo-dividing. What is left is reduced with respect to the
//! divisors, and a combination of the divisors and their derivatives gives
//! back `p`, up to a multiplier made of initials and separants.
//!
//! # Why this shape
//!
//! Derivatives are symbols read from their names, `y_1` for `y'`, so a
//! differential polynomial is a [`Polynomial`] underneath and every
//! polynomial algorithm applies to it unchanged. Differentiation adds only
//! the chain rule, and the derivation is declared as one, so the laws a
//! rewriter or a solver relies on are the ones the ring declares.
//!
//! The ranking is a type, [`Ranking`], so that a computation fixed in one
//! ranking cannot be continued in another by mistake. [`Orderly`] ranks by
//! order first; [`Eliminating`] ranks by indeterminate first, so that
//! every derivative of a smaller indeterminate ranks lower.
//!
//! The multiplier of a reduction is returned and not hidden. A reduction by
//! a divisor with a non-constant initial multiplies by it, which loses
//! the solutions on which the initial vanishes, and a caller who needs them
//! must know what was multiplied by.
//!
//! # Examples
//!
//! The derivative follows the chain rule, and `y'' - y` reduces to zero by
//! `y' - y`, because it is the derivative of `y' - y` plus `y' - y`
//! itself:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_poly::Polynomial;
//! use eqn_poly::differential::{DifferentialPolynomial, Orderly};
//!
//! type P = DifferentialPolynomial<(QAdd, QMul)>;
//! let poly = |src: &str| P::from(src.parse::<Polynomial<(QAdd, QMul)>>().unwrap());
//!
//! assert_eq!(poly("y_2 + y").derive(), poly("y_1 + y_3"));
//!
//! let chain = [poly("y_1 - y")];
//! let reduction = poly("y_2 - y").reduce::<Orderly>(&chain);
//! assert_eq!(reduction.remainder, poly("0"));
//! ```
//!
//! The leader is the highest derivative that occurs, in the ranking
//! chosen, and the two rankings differ on `y'` against `z`:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_core::symbol::Symbol;
//! use eqn_poly::Polynomial;
//! use eqn_poly::differential::{DifferentialPolynomial, Eliminating, Orderly};
//!
//! type P = DifferentialPolynomial<(QAdd, QMul)>;
//! let p = P::from("y_1 + z".parse::<Polynomial<(QAdd, QMul)>>().unwrap());
//!
//! // By order, `y'` is above `z`; by indeterminate, `z` is above every `y`.
//! assert_eq!(
//!     p.leader::<Orderly>().unwrap().indeterminate,
//!     Symbol::new("y")
//! );
//! assert_eq!(
//!     p.leader::<Eliminating>().unwrap().indeterminate,
//!     Symbol::new("z")
//! );
//! ```
//!
//! # See also
//!
//! - [`crate::rosenfeld_groebner`]: differential elimination, which uses this
//!   reduction to split a system into cases.
//! - [`crate::groebner`]: the algebraic analogue, with monomial orders in the
//!   place of rankings.
//! - [`crate::ore`]: linear operators, where the same equations are written as
//!   operators and not as polynomials in derivatives.

use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::fmt;
use std::marker::PhantomData;
use std::ops::{Add, Mul, Neg};

use eqn_algebra::differential::{Additive, Commuting, Derivation, DifferentialRing, Leibniz};
use eqn_algebra::ring::domain::IntegralDomain;
use eqn_algebra::ring::{CommutativeRing, RingElem, SemiRing};
use eqn_core::op::BinaryOperator;
use eqn_core::set::Set;
use eqn_core::symbol::Symbol;

use crate::univariate::Univariate;
use crate::{Polynomial, PolynomialRing};

// ================================================================================
// Derivatives
// ================================================================================

/// A derivative `y^{(k)}` of a differential indeterminate `y`, of the
/// order `k`.
///
/// As a symbol, `y^{(0)}` is written `y` and `y^{(k)}` is written `y_k`
/// for `k \ge 1`, so a symbol whose name ends in an underscore and a
/// positive number without leading zeros is always read as a derivative.
#[derive_where::derive_where(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Derivative<D: Set> {
    /// The indeterminate `y`.
    pub indeterminate: Symbol<D>,
    /// The order `k`.
    pub order: usize,
}

impl<D: Set> Set for Derivative<D> {}

impl<D: Set> Derivative<D> {
    /// The derivative that the symbol `s` is read as.
    pub fn of_symbol(s: &Symbol<D>) -> Self {
        let order = s.name().rsplit_once('_').and_then(|(name, digits)| {
            let canonical = !name.is_empty() && !digits.starts_with('0');
            let order = digits.parse::<usize>().ok().filter(|_| canonical)?;
            Some((name, order))
        });
        match order {
            Some((name, order)) => Self {
                indeterminate: Symbol::new(name),
                order,
            },
            None => Self {
                indeterminate: s.clone(),
                order: 0,
            },
        }
    }

    /// The symbol that is read as this derivative.
    pub fn symbol(&self) -> Symbol<D> {
        match self.order {
            0 => self.indeterminate.clone(),
            order => Symbol::new(format!("{}_{order}", self.indeterminate.name())),
        }
    }

    /// The derivative of this derivative, of the next order.
    pub fn derived(&self) -> Self {
        Self {
            indeterminate: self.indeterminate.clone(),
            order: self.order + 1,
        }
    }
}

// ================================================================================
// Rankings
// ================================================================================

/// A ranking: a total order on the derivatives with `u < u'` and
/// `u < v \implies u' < v'` for all derivatives `u` and `v`. It is then a
/// well-order.
pub trait Ranking {
    /// The order of `a` and `b`.
    fn compare<D: Set>(a: &Derivative<D>, b: &Derivative<D>) -> Ordering;
}

/// The orderly ranking: by the order first, then by the indeterminate.
pub struct Orderly;

impl Ranking for Orderly {
    fn compare<D: Set>(a: &Derivative<D>, b: &Derivative<D>) -> Ordering {
        (a.order, &a.indeterminate).cmp(&(b.order, &b.indeterminate))
    }
}

/// The elimination ranking: by the indeterminate first, then by the
/// order, so that every derivative of a smaller indeterminate is smaller.
pub struct Eliminating;

impl Ranking for Eliminating {
    fn compare<D: Set>(a: &Derivative<D>, b: &Derivative<D>) -> Ordering {
        (&a.indeterminate, a.order).cmp(&(&b.indeterminate, b.order))
    }
}

// ================================================================================
// Differential polynomials
// ================================================================================

/// An element of `R\{y_1, ..., y_n\}`: a polynomial over `R` in the
/// derivatives of the indeterminates, each symbol read by
/// [`Derivative::of_symbol`]. The elements of `R` are constants.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq; Polynomial<R>)]
pub struct DifferentialPolynomial<R: CommutativeRing>(Polynomial<R>);

impl<R: CommutativeRing> Set for DifferentialPolynomial<R> {}

/// The polynomial in the derivatives, each written as its symbol: `y_1`
/// for `y'` and `y_2` for `y''`.
impl<R: CommutativeRing> fmt::Display for DifferentialPolynomial<R>
where
    RingElem<R>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl<R: CommutativeRing> From<Polynomial<R>> for DifferentialPolynomial<R> {
    fn from(polynomial: Polynomial<R>) -> Self {
        Self(polynomial)
    }
}

impl<R: CommutativeRing> From<DifferentialPolynomial<R>> for Polynomial<R> {
    fn from(polynomial: DifferentialPolynomial<R>) -> Self {
        polynomial.0
    }
}

impl<R: CommutativeRing> Add for DifferentialPolynomial<R> {
    type Output = Self;

    fn add(self, rhs: Self) -> Self {
        Self(self.0 + rhs.0)
    }
}

impl<R: CommutativeRing> Neg for DifferentialPolynomial<R> {
    type Output = Self;

    fn neg(self) -> Self {
        Self(-self.0)
    }
}

impl<R: CommutativeRing> Mul for DifferentialPolynomial<R> {
    type Output = Self;

    fn mul(self, rhs: Self) -> Self {
        Self(self.0 * rhs.0)
    }
}

/// The result of Ritt's reduction of `p` by `a_1, ..., a_m`:
///
/// `multiplier \cdot p = remainder + \sum_j c_j \cdot a_{i_j}^{(k_j)}`.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq; Polynomial<R>)]
pub struct RittReduction<R: CommutativeRing> {
    /// The remainder, reduced with respect to every `a_i`.
    pub remainder: DifferentialPolynomial<R>,
    /// A product of initials and separants of the `a_i`.
    pub multiplier: DifferentialPolynomial<R>,
    /// The terms `(i_j, k_j, c_j)` of the combination, with `i_j` counted
    /// from zero.
    pub combination: Vec<(usize, usize, DifferentialPolynomial<R>)>,
}

impl<R: IntegralDomain> DifferentialPolynomial<R> {
    /// The polynomial in the derivatives.
    pub const fn polynomial(&self) -> &Polynomial<R> {
        &self.0
    }

    /// The derivatives that occur.
    pub fn derivatives(&self) -> BTreeSet<Derivative<R::Domain>> {
        self.0.symbols().iter().map(Derivative::of_symbol).collect()
    }

    /// The derivative, by the chain rule:
    /// `\sum_u (\partial p / \partial u) \cdot u'`.
    pub fn derive(self) -> Self {
        let terms = self.derivatives().into_iter().map(|u| {
            let partial = PolynomialRing::derive(self.0.clone(), &u.symbol());
            partial * Polynomial::from(u.derived().symbol())
        });
        Self(terms.fold(Polynomial::zero(), Add::add))
    }

    /// The derivative of the order `k`.
    pub fn derive_times(self, k: usize) -> Self {
        (0..k).fold(self, |p, _| p.derive())
    }

    /// The leader: the greatest derivative that occurs, or `None` for an
    /// element of `R`.
    pub fn leader<K: Ranking>(&self) -> Option<Derivative<R::Domain>> {
        self.derivatives().into_iter().max_by(K::compare)
    }

    /// The degree in the derivative `u`.
    pub fn degree_in(&self, u: &Derivative<R::Domain>) -> usize {
        self.0.clone().in_symbol(&u.symbol()).degree().unwrap_or(0)
    }

    /// The initial: the coefficient of the highest power of the leader,
    /// or `None` for an element of `R`.
    pub fn initial<K: Ranking>(&self) -> Option<Self> {
        let leader = self.leader::<K>()?;
        let in_leader = self.0.clone().in_symbol(&leader.symbol());
        in_leader.leading().cloned().map(Self)
    }

    /// The separant: the partial derivative in the leader, which is the
    /// initial of every proper derivative. `None` for an element of `R`.
    pub fn separant<K: Ranking>(&self) -> Option<Self> {
        let leader = self.leader::<K>()?;
        Some(Self(PolynomialRing::derive(
            self.0.clone(),
            &leader.symbol(),
        )))
    }

    /// Whether `self` is reduced with respect to `a`, which is not in
    /// `R`: no proper derivative of the leader of `a` occurs, and the
    /// degree in that leader is below that of `a`.
    pub fn is_reduced_by<K: Ranking>(&self, a: &Self) -> bool {
        let Some(leader) = a.leader::<K>() else {
            return false;
        };
        let proper = self
            .derivatives()
            .iter()
            .any(|u| u.indeterminate == leader.indeterminate && u.order > leader.order);
        !proper && self.degree_in(&leader) < a.degree_in(&leader)
    }

    /// Ritt's reduction by `chain`, whose members are not in `R`: the
    /// greatest derivative that keeps `self` from being reduced is
    /// eliminated by a pseudo-division, by a member of the chain when the
    /// derivative is its leader and by a derivative of a member otherwise,
    /// until the remainder is reduced with respect to every member.
    ///
    /// # Panics
    ///
    /// Panics if a member of `chain` is in `R`.
    pub fn reduce<K: Ranking>(self, chain: &[Self]) -> RittReduction<R> {
        let leaders: Vec<Derivative<R::Domain>> = chain
            .iter()
            .map(|a| {
                a.leader::<K>()
                    .expect("a member of the chain is a constant")
            })
            .collect();
        let mut remainder = self;
        let mut multiplier = Self(Polynomial::one());
        let mut combination: Vec<(usize, usize, Self)> = Vec::new();
        loop {
            // NOTE: the greatest obstruction strictly decreases in rank or
            // in degree at every pass, and a ranking is a well-order.
            let obstruction = remainder
                .derivatives()
                .into_iter()
                .filter_map(|u| {
                    let (i, order) = leaders.iter().enumerate().find_map(|(i, leader)| {
                        let order = (u.indeterminate == leader.indeterminate)
                            .then(|| u.order.checked_sub(leader.order))??;
                        let divides =
                            order > 0 || remainder.degree_in(&u) >= chain[i].degree_in(&u);
                        divides.then_some((i, order))
                    })?;
                    Some((u, i, order))
                })
                .max_by(|(u, ..), (v, ..)| K::compare(u, v));
            let Some((u, i, order)) = obstruction else {
                break;
            };

            let symbol = u.symbol();
            let divisor = chain[i].clone().derive_times(order).0.in_symbol(&symbol);
            let degree = divisor.degree().expect("the leader occurs");
            let leading = divisor.leading().expect("nonzero").clone();
            let mut dividend = remainder.0.in_symbol(&symbol);
            while let Some(excess) = dividend.degree().and_then(|m| m.checked_sub(degree)) {
                let top = dividend.leading().expect("nonzero").clone();
                let mut shift = vec![Polynomial::zero(); excess];
                shift.push(top);
                let shift = Univariate::<PolynomialRing<R>>::new(shift);
                let cofactor = Self(Polynomial::from_symbol(shift.clone(), &symbol));
                dividend =
                    Univariate::constant(leading.clone()) * dividend + -(shift * divisor.clone());

                let scale = Self(leading.clone());
                multiplier = scale.clone() * multiplier;
                for (.., c) in &mut combination {
                    *c = scale.clone() * c.clone();
                }
                combination.push((i, order, cofactor));
            }
            remainder = Self(Polynomial::from_symbol(dividend, &symbol));
        }
        RittReduction {
            remainder,
            multiplier,
            combination,
        }
    }
}

// ================================================================================
// The differential ring
// ================================================================================

#[derive(BinaryOperator)]
#[operator(
    domain = DifferentialPolynomial<R>,
    symbol = R::ADD_SYMBOL,
    apply = Add::add,
    identity = DifferentialPolynomial(Polynomial::zero()),
    inverse = Neg::neg,
    inverse_symbol = R::SUB_SYMBOL,
    associative,
    commutative,
)]
/// Addition of differential polynomials.
pub struct DifferentialPolynomialAdd<R: CommutativeRing>(PhantomData<R>);

#[derive(BinaryOperator)]
#[operator(
    domain = DifferentialPolynomial<R>,
    symbol = R::MUL_SYMBOL,
    apply = Mul::mul,
    identity = DifferentialPolynomial(Polynomial::one()),
    associative,
    commutative,
)]
/// Multiplication of differential polynomials.
pub struct DifferentialPolynomialMul<R: CommutativeRing>(PhantomData<R>);

/// The differential ring `R\{y_1, ..., y_n\}` of ordinary differential
/// polynomials over the constants `R`.
pub struct DifferentialPolynomialRing<R: CommutativeRing>(PhantomData<R>);

impl<R: CommutativeRing> SemiRing for DifferentialPolynomialRing<R> {
    type Domain = DifferentialPolynomial<R>;
    type Addition = DifferentialPolynomialAdd<R>;
    type Multiplication = DifferentialPolynomialMul<R>;
}

/// The derivation of `R\{y_1, ..., y_n\}` that sends `y^{(k)}` to
/// `y^{(k + 1)}` and `R` to zero, a family of one member.
pub struct TotalDerivative<R: IntegralDomain>(PhantomData<R>);

impl<R: IntegralDomain> Derivation for TotalDerivative<R> {
    type Domain = DifferentialPolynomial<R>;
    type Index = ();

    fn apply(a: DifferentialPolynomial<R>, _: &()) -> DifferentialPolynomial<R> {
        a.derive()
    }
}

impl<R: IntegralDomain> Additive<DifferentialPolynomialAdd<R>> for TotalDerivative<R> {}
impl<R: IntegralDomain> Leibniz<DifferentialPolynomialAdd<R>, DifferentialPolynomialMul<R>>
    for TotalDerivative<R>
{
}
impl<R: IntegralDomain> Commuting for TotalDerivative<R> {}

impl<R: IntegralDomain> DifferentialRing for DifferentialPolynomialRing<R> {
    type Derivation = TotalDerivative<R>;
}

#[cfg(test)]
mod tests {
    use eqn_algebra::number::{QAdd, QMul};

    use super::*;

    type Rationals = (QAdd, QMul);
    type P = DifferentialPolynomial<Rationals>;
    type U = Derivative<<Rationals as SemiRing>::Domain>;

    fn poly(src: &str) -> P {
        P::from(src.parse::<Polynomial<Rationals>>().unwrap())
    }

    fn derivative(name: &str, order: usize) -> U {
        Derivative {
            indeterminate: Symbol::new(name),
            order,
        }
    }

    fn samples() -> Vec<P> {
        [
            "0",
            "3",
            "y",
            "y_1 - y",
            "y_1^2 + y^2 - 1",
            "y_2 + z y_1",
            "z_1 - y^2",
            "y_1 z_2 - z^3 + 2",
            "y_3 z + y_1 z_1",
        ]
        .map(poly)
        .into()
    }

    /// `multiplier \cdot p - remainder - \sum_j c_j a_{i_j}^{(k_j)}`.
    fn defect(p: &P, chain: &[P], reduction: &RittReduction<Rationals>) -> P {
        reduction.combination.iter().fold(
            reduction.multiplier.clone() * p.clone() + -reduction.remainder.clone(),
            |sum, (i, k, c)| sum + -(c.clone() * chain[*i].clone().derive_times(*k)),
        )
    }

    #[test]
    fn a_differential_polynomial_prints_as_a_polynomial_in_the_derivatives() {
        assert_eq!(poly("y_1^2 - 4 y").to_string(), "y_1^2 - 4*y");
        assert_eq!(poly("y_2 + y").derive().to_string(), "y_1 + y_3");
    }

    #[test]
    fn a_derivative_is_read_back_from_its_symbol() {
        for u in [
            derivative("y", 0),
            derivative("y", 1),
            derivative("y", 12),
            derivative("a_b", 3),
            derivative("x_0", 0),
            derivative("x_01", 2),
        ] {
            assert_eq!(U::of_symbol(&u.symbol()), u);
        }
    }

    #[test]
    fn both_rankings_are_compatible_with_derivation() {
        let derivatives: Vec<U> = ["y", "z"]
            .iter()
            .flat_map(|name| (0..4).map(|order| derivative(name, order)))
            .collect();
        for u in &derivatives {
            assert!(Orderly::compare(u, &u.derived()).is_lt());
            assert!(Eliminating::compare(u, &u.derived()).is_lt());
            for v in &derivatives {
                assert_eq!(
                    Orderly::compare(u, v),
                    Orderly::compare(&u.derived(), &v.derived())
                );
                assert_eq!(
                    Eliminating::compare(u, v),
                    Eliminating::compare(&u.derived(), &v.derived())
                );
            }
        }
    }

    #[test]
    fn the_rankings_disagree_on_a_high_derivative_of_a_small_indeterminate() {
        let (high, low) = (derivative("y", 3), derivative("z", 0));
        assert!(Orderly::compare(&high, &low).is_gt());
        assert!(Eliminating::compare(&high, &low).is_lt());
    }

    #[test]
    fn derivation_is_additive_and_satisfies_the_leibniz_rule() {
        for p in samples() {
            for q in samples() {
                assert_eq!(
                    (p.clone() + q.clone()).derive(),
                    p.clone().derive() + q.clone().derive()
                );
                assert_eq!(
                    (p.clone() * q.clone()).derive(),
                    p.clone().derive() * q.clone() + p.clone() * q.clone().derive()
                );
            }
        }
    }

    #[test]
    fn constants_have_derivative_zero_and_an_indeterminate_derives_to_the_next_order() {
        assert_eq!(poly("7").derive(), poly("0"));
        assert_eq!(poly("y").derive(), poly("y_1"));
        assert_eq!(poly("y_1 y").derive(), poly("y_2 y + y_1^2"));
    }

    #[test]
    fn the_leader_depends_on_the_ranking() {
        let p = poly("y_2 + z_1^3");
        assert_eq!(p.leader::<Orderly>(), Some(derivative("y", 2)));
        assert_eq!(p.leader::<Eliminating>(), Some(derivative("z", 1)));
        assert_eq!(poly("5").leader::<Orderly>(), None);
    }

    #[test]
    fn the_separant_is_the_initial_of_every_proper_derivative() {
        for p in samples() {
            let Some(separant) = p.separant::<Orderly>() else {
                continue;
            };
            for k in 1..3 {
                let derived = p.clone().derive_times(k);
                assert_eq!(
                    derived.initial::<Orderly>(),
                    Some(separant.clone()),
                    "{p:?}"
                );
            }
        }
    }

    #[test]
    fn a_polynomial_is_its_initial_times_a_power_of_the_leader_plus_a_lower_tail() {
        let p = poly("(z + 1) y_1^2 + y y_1 + z");
        assert_eq!(p.initial::<Orderly>(), Some(poly("z + 1")));
        assert_eq!(p.separant::<Orderly>(), Some(poly("2 (z + 1) y_1 + y")));
        assert_eq!(p.initial::<Eliminating>(), Some(poly("y_1^2 + 1")));
    }

    #[test]
    fn ritt_reduction_writes_the_scaled_dividend_as_remainder_plus_a_combination() {
        let chains = [
            vec![poly("y_1 - y")],
            vec![poly("y_1^2 + y^2 - 1")],
            vec![poly("z y_1 - 1"), poly("z_1 - y^2")],
            vec![poly("y_2 + z y_1"), poly("z_1^2 - z")],
        ];
        for chain in &chains {
            for p in samples() {
                let orderly = p.clone().reduce::<Orderly>(chain);
                assert_eq!(defect(&p, chain, &orderly), poly("0"), "{p:?} by {chain:?}");
                let eliminating = p.clone().reduce::<Eliminating>(chain);
                assert_eq!(
                    defect(&p, chain, &eliminating),
                    poly("0"),
                    "{p:?} by {chain:?}"
                );
            }
        }
    }

    #[test]
    fn the_remainder_is_reduced_with_respect_to_every_member() {
        let chain = [poly("z y_1 - 1"), poly("z_1 - y^2")];
        for p in samples() {
            let reduction = p.clone().reduce::<Orderly>(&chain);
            for a in &chain {
                assert!(reduction.remainder.is_reduced_by::<Orderly>(a), "{p:?}");
            }
        }
    }

    #[test]
    fn the_multiplier_is_a_product_of_initials_and_separants() {
        // NOTE: the initial of `a` is `z` and its separant is `2 z y_1`.
        // Eliminating `y_2` leaves `y_1 - z_1 y_1^2`, which `a` reduces
        // once more.
        let chain = [poly("z y_1^2 - y")];
        let algebraic = poly("y_1^3").reduce::<Orderly>(&chain);
        assert_eq!(algebraic.multiplier, poly("z"));
        assert_eq!(algebraic.remainder, poly("y y_1"));
        let differential = poly("y_2").reduce::<Orderly>(&chain);
        assert_eq!(differential.multiplier, poly("2 z^2 y_1"));
        assert_eq!(differential.remainder, poly("z y_1 - z_1 y"));
    }

    #[test]
    fn the_derivatives_of_a_member_reduce_to_zero() {
        let chain = [poly("y_1^2 + y^2 - 1")];
        for k in 0..4 {
            let p = chain[0].clone().derive_times(k) * poly("z_1 + y");
            assert_eq!(p.reduce::<Orderly>(&chain).remainder, poly("0"));
        }
    }

    #[test]
    fn the_solutions_of_the_pendulum_circle_satisfy_the_harmonic_equation() {
        // NOTE: `y'^2 + y^2 = 1` gives `2 y' (y'' + y) = 0`, so `y'' + y`
        // lies in the ideal saturated by the separant `2 y'`.
        let reduction = poly("y_2 + y").reduce::<Orderly>(&[poly("y_1^2 + y^2 - 1")]);
        assert_eq!(reduction.remainder, poly("0"));
        assert_eq!(reduction.multiplier, poly("2 y_1"));
    }

    #[test]
    #[should_panic(expected = "a member of the chain is a constant")]
    fn a_constant_cannot_divide() {
        poly("y").reduce::<Orderly>(&[poly("2")]);
    }
}
