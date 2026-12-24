//! The additive monoid of a semiring.

use std::marker::PhantomData;

use super::{RingAdd, RingElem, SemiRing};
use crate::monoid::Monoid;

/// The additive monoid of the semiring `S`: its elements under its
/// addition.
///
/// # Mental model
///
/// The same elements, with the multiplication forgotten. A ring is two
/// structures on one set, and this is the one that sums.
///
/// # Why this shape
///
/// A semiring is a pair of operators and a monoid a one-tuple, so the sum of
/// a ring is a structure of its own that has to be named to be handed to
/// code that asks for a monoid. Carrying the semiring as a parameter, not
/// the operator, keeps the ring that the monoid came from in the type, so
/// an order given to the ring is an order of this monoid.
///
/// # See also
///
/// [`OrderedMonoid`](crate::monoid::ordered::OrderedMonoid) is implemented
/// for the additive monoid of every
/// [`OrderedField`](crate::field::ordered::OrderedField).
#[derive_where::derive_where(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AdditiveMonoid<S: SemiRing>(PhantomData<S>);

impl<S: SemiRing> Monoid for AdditiveMonoid<S> {
    type Domain = RingElem<S>;
    type Operator = RingAdd<S>;
}
