use std::marker::PhantomData;

use eqn_core::quotient::Quotient;
use eqn_core::set::Set;

use crate::field::Field;
use crate::field::fraction::{Frac, FracAdd, FracMul, Fraction, FractionField};
use crate::ring::domain::GcdDomain;
use crate::ring::{CommutativeRing, RingAdd, RingElem, RingMul};

// ================================================================================
// Derivations
// ================================================================================

/// A family of unary operations `\partial_i` on one domain, named by
/// [`Index`](Self::Index). The laws that make the family one of
/// derivations are declared by [`Additive`], [`Leibniz`] and
/// [`Commuting`].
pub trait Derivation {
    /// The set the operations act on.
    type Domain: Set;
    /// Names a member of the family.
    type Index;

    /// `\partial_i a`.
    fn apply(a: Self::Domain, i: &Self::Index) -> Self::Domain;
}

/// Marks each member of the family as additive over the addition `A` on
/// the same domain:
///
/// `\partial_i (a + b) = \partial_i a + \partial_i b` for all `a`, `b`.
pub trait Additive<A>: Derivation {}

/// Marks each member of the family as satisfying the Leibniz rule for the
/// addition `A` and the multiplication `M` on the same domain:
///
/// `\partial_i (a b) = (\partial_i a) b + a (\partial_i b)` for all `a`,
/// `b`.
pub trait Leibniz<A, M>: Derivation {}

/// Marks the members of the family as commuting with one another:
///
/// `\partial_i \partial_j a = \partial_j \partial_i a` for all `a`, `i`,
/// `j`.
pub trait Commuting: Derivation {}

// ================================================================================
// DifferentialRing
// ================================================================================

/// Alias for the names of the derivations of a differential ring.
pub type DerivationIndex<R> = <<R as DifferentialRing>::Derivation as Derivation>::Index;

/// A differential ring: a commutative ring with a family of commuting
/// derivations.
pub trait DifferentialRing: CommutativeRing {
    /// The derivations of this ring.
    ///
    /// Should be additive, satisfy the Leibniz rule and commute with one
    /// another.
    type Derivation: Derivation<Domain = Self::Domain>
        + Additive<RingAdd<Self>>
        + Leibniz<RingAdd<Self>, RingMul<Self>>
        + Commuting;

    /// `\partial_i a`.
    fn derive(a: RingElem<Self>, i: &DerivationIndex<Self>) -> RingElem<Self> {
        <Self::Derivation as Derivation>::apply(a, i)
    }

    /// Whether `\partial_i a = 0`. The elements constant for every `i`
    /// form a subring, the ring of constants.
    fn is_constant(a: &RingElem<Self>, i: &DerivationIndex<Self>) -> bool {
        Self::derive(a.clone(), i) == Self::zero()
    }
}

/// A differential field: a differential ring that is a field. Its
/// constants form a subfield, and a derivation is determined on inverses
/// by `\partial (a^{-1}) = -(\partial a) a^{-2}`.
pub trait DifferentialField: DifferentialRing + Field {}

/// Any differential ring that is a field is a differential field for free.
impl<F: DifferentialRing + Field> DifferentialField for F {}

// ================================================================================
// The field of fractions of a differential ring
// ================================================================================

/// The one extension of the derivations of `R` to its field of fractions,
/// by the quotient rule
/// `\partial (n / d) = ((\partial n) d - n (\partial d)) / d^2`.
pub struct QuotientRule<R: DifferentialRing + GcdDomain>(PhantomData<R>);

impl<R: DifferentialRing + GcdDomain> Derivation for QuotientRule<R> {
    type Domain = Frac<R>;
    type Index = DerivationIndex<R>;

    fn apply(a: Frac<R>, i: &Self::Index) -> Frac<R> {
        let fraction = a.into_representative();
        let (numerator, denominator) =
            (fraction.numerator().clone(), fraction.denominator().clone());
        let left = R::multiply(R::derive(numerator.clone(), i), denominator.clone());
        let right = R::multiply(numerator, R::derive(denominator.clone(), i));
        Quotient::new(Fraction::new(
            R::add(left, R::negate(right)),
            R::multiply(denominator.clone(), denominator),
        ))
    }
}

impl<R: DifferentialRing + GcdDomain> Additive<FracAdd<R>> for QuotientRule<R> {}
impl<R: DifferentialRing + GcdDomain> Leibniz<FracAdd<R>, FracMul<R>> for QuotientRule<R> {}
impl<R: DifferentialRing + GcdDomain> Commuting for QuotientRule<R> {}

/// `\mathrm{Frac}(R)` with the derivations of `R` extended by the quotient
/// rule.
impl<R: DifferentialRing + GcdDomain> DifferentialRing for FractionField<R> {
    type Derivation = QuotientRule<R>;
}
