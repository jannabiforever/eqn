//! Commutative monoids with a total order compatible with the operation.

use std::cmp::Ordering;

use eqn_core::op::Commutative;

use super::{Monoid, MonoidElem};

/// A commutative monoid with a total order on its elements that the
/// operation respects: `a <= b` implies `a * c <= b * c`.
///
/// # Mental model
///
/// Quantities that add up and can be compared: lengths, counts, errors.
/// The nonnegative reals, the naturals and every ordered field's
/// additive structure are examples.
///
/// # Why this shape
///
/// A distance takes its values in an ordered monoid, not in an ordered
/// field, because the triangle inequality only adds and compares. Asking
/// for less lets a count or a valuation measure distance too, and a
/// bound on a sum of errors is stated once for all of them. The order is
/// a function of the structure, not of the elements, so an element type
/// can carry different orders in different structures.
///
/// The compatibility law cannot be checked by the compiler, so each
/// instance has a test.
///
/// # See also
///
/// [`OrderedField`](crate::field::ordered::OrderedField) orders a field,
/// and [`AdditiveMonoid`](crate::ring::additive::AdditiveMonoid) is its
/// additive monoid as an instance of this trait.
pub trait OrderedMonoid: Monoid<Operator: Commutative> {
    /// The order of `a` and `b`.
    fn order(a: &MonoidElem<Self>, b: &MonoidElem<Self>) -> Ordering;
}
