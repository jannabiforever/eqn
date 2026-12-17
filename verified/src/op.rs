use vstd::prelude::*;

verus! {

/// A set, carried by a type. A value of the carrier is an element when
/// `is_element` holds.
pub trait Set: Sized {
    /// Whether this value of the carrier is an element of the set.
    spec fn is_element(self) -> bool;
}

/// A binary operation on a set.
pub trait BinaryOperator {
    /// The set the operation acts on.
    type Domain: Set;

    /// `Op(a, b)`.
    spec fn apply(a: Self::Domain, b: Self::Domain) -> Self::Domain;

    /// `Op(a, b)` is an element of the domain whenever `a` and `b` are.
    proof fn closed(a: Self::Domain, b: Self::Domain)
        requires
            a.is_element(),
            b.is_element(),
        ensures
            Self::apply(a, b).is_element(),
    ;
}

/// An associative binary operation.
pub trait Associative: BinaryOperator {
    /// `Op(Op(a, b), c) == Op(a, Op(b, c))`.
    proof fn associative(a: Self::Domain, b: Self::Domain, c: Self::Domain)
        requires
            a.is_element(),
            b.is_element(),
            c.is_element(),
        ensures
            Self::apply(Self::apply(a, b), c) == Self::apply(a, Self::apply(b, c)),
    ;
}

/// A commutative binary operation.
pub trait Commutative: BinaryOperator {
    /// `Op(a, b) == Op(b, a)`.
    proof fn commutative(a: Self::Domain, b: Self::Domain)
        requires
            a.is_element(),
            b.is_element(),
        ensures
            Self::apply(a, b) == Self::apply(b, a),
    ;
}

/// A binary operation that distributes over the operation `Other` on the
/// same domain, from both sides.
pub trait DistributesOver<Other: BinaryOperator<Domain = Self::Domain>>: BinaryOperator {
    /// `Op(a, Other(b, c)) == Other(Op(a, b), Op(a, c))`.
    proof fn left_distributive(a: Self::Domain, b: Self::Domain, c: Self::Domain)
        requires
            a.is_element(),
            b.is_element(),
            c.is_element(),
        ensures
            Self::apply(a, Other::apply(b, c)) == Other::apply(
                Self::apply(a, b),
                Self::apply(a, c),
            ),
    ;

    /// `Op(Other(b, c), a) == Other(Op(b, a), Op(c, a))`.
    proof fn right_distributive(a: Self::Domain, b: Self::Domain, c: Self::Domain)
        requires
            a.is_element(),
            b.is_element(),
            c.is_element(),
        ensures
            Self::apply(Other::apply(b, c), a) == Other::apply(
                Self::apply(b, a),
                Self::apply(c, a),
            ),
    ;
}

/// A binary operation with an identity element.
pub trait Identity: BinaryOperator {
    /// The identity element.
    spec fn identity() -> Self::Domain;

    /// `identity()` is an element of the domain.
    ///
    /// NOTE: stated in the presence of an element, because the hypotheses
    /// on a type's constants are part of `is_element` and a type that
    /// fails them carries the empty set.
    proof fn identity_is_an_element(witness: Self::Domain)
        requires
            witness.is_element(),
        ensures
            Self::identity().is_element(),
    ;

    /// `Op(a, identity()) == Op(identity(), a) == a`.
    proof fn identity_is_neutral(a: Self::Domain)
        requires
            a.is_element(),
        ensures
            Self::apply(a, Self::identity()) == a,
            Self::apply(Self::identity(), a) == a,
    ;
}

/// A binary operation in which every element has an inverse.
pub trait Inverse: Identity {
    /// The inverse of `a`.
    spec fn inverse(a: Self::Domain) -> Self::Domain;

    /// `Op(a, inverse(a)) == Op(inverse(a), a) == identity()`.
    proof fn inverse_cancels(a: Self::Domain)
        requires
            a.is_element(),
        ensures
            Self::inverse(a).is_element(),
            Self::apply(a, Self::inverse(a)) == Self::identity(),
            Self::apply(Self::inverse(a), a) == Self::identity(),
    ;
}

} // verus!
