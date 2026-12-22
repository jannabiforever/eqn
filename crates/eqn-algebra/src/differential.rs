use std::marker::PhantomData;

use eqn_core::quotient::Quotient;
use eqn_core::set::Set;

use crate::field::Field;
use crate::field::fraction::{Frac, FracAdd, FracMul, Fraction, FractionField};
use crate::ring::domain::GcdDomain;
use crate::ring::{CommutativeRing, RingAdd, RingElem, RingMul, SemiRing};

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
///
/// # Mental model
///
/// A ring in which "rate of change" makes sense: each derivation
/// `\partial_i` is additive, obeys the product rule, and commutes with the
/// others, and nothing else is assumed. Polynomials in some variables
/// with `\partial_i = \partial / \partial x_i`, rational functions, and
/// elementary expressions are the standard cases. The elements with
/// `\partial_i a = 0` for every `i` are the constants, and form a subring.
///
/// # Why this shape
///
/// A derivation is data, a family of maps, and the laws that make it one
/// are three marker traits, [`Additive`], [`Leibniz`] and [`Commuting`],
/// each stated for the operations of the ring they refer to. A ring
/// can name only a derivation that declares all three for its own
/// addition and multiplication, so code that relies on the product rule
/// cannot be handed a map that does not obey it, and the same machinery
/// serves rings of functions of one variable and of many, by the type
/// that names the members of the family.
///
/// The extension to fractions is a function of the laws alone: the
/// quotient rule is the only way to extend a derivation to
/// the field of fractions, so a differential ring that is a GCD domain
/// gets a differential field of fractions without a line of its own.
///
/// # Examples
///
/// The smallest instance: the integers with the derivation that sends every
/// element to zero, so that every element is constant. The three laws are
/// declared, each against the operations they refer to.
///
/// ```
/// use eqn_algebra::differential::{Additive, Commuting, Derivation, DifferentialRing, Leibniz};
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_algebra::ring::SemiRing;
/// use eqn_core::set::Z;
///
/// struct Constants;
///
/// impl SemiRing for Constants {
///     type Domain = Z;
///     type Addition = ZAdd;
///     type Multiplication = ZMul;
/// }
///
/// struct Zero;
///
/// impl Derivation for Zero {
///     type Domain = Z;
///     type Index = ();
///
///     fn apply(_: Z, _: &()) -> Z {
///         Z::from(0)
///     }
/// }
///
/// impl Additive<ZAdd> for Zero {}
/// impl Leibniz<ZAdd, ZMul> for Zero {}
/// impl Commuting for Zero {}
///
/// impl DifferentialRing for Constants {
///     type Derivation = Zero;
/// }
///
/// assert!(Constants::is_constant(&Z::from(5), &()));
/// assert_eq!(Constants::derive(Z::from(5), &()), Z::from(0));
/// ```
///
/// A map that does not declare the laws is refused as the derivation of
/// a ring:
///
/// ```compile_fail,E0277
/// use eqn_algebra::differential::{Derivation, DifferentialRing};
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_algebra::ring::SemiRing;
/// use eqn_core::set::Z;
///
/// struct Constants;
///
/// impl SemiRing for Constants {
///     type Domain = Z;
///     type Addition = ZAdd;
///     type Multiplication = ZMul;
/// }
///
/// // Adding one is not additive and does not obey the product rule.
/// struct AddOne;
///
/// impl Derivation for AddOne {
///     type Domain = Z;
///     type Index = ();
///
///     fn apply(a: Z, _: &()) -> Z {
///         a + Z::from(1)
///     }
/// }
///
/// impl DifferentialRing for Constants {
///     type Derivation = AddOne;
/// }
/// ```
///
/// # See also
///
/// [`DifferentialField`] for the case with division, [`Composition`] for
/// substituting functions for the variables, and [`QuotientRule`] for the
/// extension to fractions. The polynomial rings of `eqn-poly` and the
/// elementary expressions of `eqn-analysis` are instances, and
/// `eqn-diffgeom` and `eqn-physics` are written against the trait.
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
// Composition
// ================================================================================

/// A differential ring of functions of the variables its derivations are
/// named by, closed under substitution for those variables.
///
/// A substitution lists pairs `(i, g_i)`. It is simultaneous, it fixes
/// the constants and the variables it does not list, and it uses the
/// first pair where an index is listed twice. Substituting is a ring
/// homomorphism where it is defined, and it obeys the chain rule
/// `\partial_j (f \circ g) =
/// \sum_i ((\partial_i f) \circ g) (\partial_j g_i)`, the sum over all
/// variables with `g_i = x_i` for the unlisted ones.
pub trait Composition: DifferentialRing {
    /// `f \circ g`, the image of `f` under the substitution. `None` where
    /// it is undefined, as when a denominator becomes zero.
    fn compose(
        f: &RingElem<Self>,
        substitution: &[(DerivationIndex<Self>, RingElem<Self>)],
    ) -> Option<RingElem<Self>>;
}

/// A domain whose elements can be composed with fractions of its
/// elements, with values in its field of fractions. This is what lets
/// the field of fractions compose.
pub trait RationalComposition: Composition + GcdDomain + Sized {
    /// `f \circ g` for a substitution of fractions. `None` where it is
    /// undefined.
    fn compose_fractions(
        f: &RingElem<Self>,
        substitution: &[(DerivationIndex<Self>, Frac<Self>)],
    ) -> Option<Frac<Self>>;
}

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

/// Rational functions compose where the denominator does not vanish:
/// `(n / d) \circ g = (n \circ g) / (d \circ g)`.
impl<R: RationalComposition> Composition for FractionField<R> {
    fn compose(f: &Frac<R>, substitution: &[(DerivationIndex<R>, Frac<R>)]) -> Option<Frac<R>> {
        let fraction = f.representative();
        let numerator = R::compose_fractions(fraction.numerator(), substitution)?;
        let denominator = R::compose_fractions(fraction.denominator(), substitution)?;
        (denominator != Self::zero()).then(|| Self::multiply(numerator, Self::invert(denominator)))
    }
}
