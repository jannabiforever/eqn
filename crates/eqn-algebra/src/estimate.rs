//! Estimates: a region of a set described by a center and a bound on the
//! distance from it.

use eqn_core::set::Set;

use crate::metric::{Distance, DistanceValue, Metric};
use crate::monoid::Monoid;

/// An element of the set that an [`Estimate`] describes a region of.
pub type Point<B> = <<B as Estimate>::Metric as Distance>::Domain;

/// The bound on distance of an [`Estimate`].
pub type Epsilon<B> = DistanceValue<<B as Estimate>::Metric>;

/// A region of a metric space, given by a center and a bound `epsilon`
/// such that every point of the region is within `epsilon` of the center.
///
/// # Mental model
///
/// "About `c`, off by at most `e`". An estimate is the answer to a
/// question that has no exact answer in the set that is asked in: it says
/// where the answer is, and how well. It says nothing about the answer
/// itself. When the bound is the identity, the region is the center alone
/// and the estimate is exact.
///
/// # Why this shape
///
/// The metric is a parameter of the estimate and not of the points, so
/// naming it fixes what is estimated: an interval of rationals under the
/// absolute value locates a real number, which the rationals do not
/// contain, and under a `p`-adic distance it would locate a `p`-adic one.
/// The estimated point need not be an element of the set of centers.
///
/// An order is asked of distances and not of points, so a region of a set
/// with no order, such as a disc in the Gaussian rationals, is an estimate
/// too. The type is a role and not a representation: an interval is one
/// kind, a disc another, and code that only reads a center and a radius
/// takes any.
///
/// An estimate is not a claim. That a region holds a solution, or exactly
/// one, is a claim made on top of it by the code that proved it.
///
/// The laws cannot be checked by the compiler, so each instance has a
/// test: a point of the region is within the bound of the center, the
/// center is in the region, and a region is exact exactly when its bound
/// is the identity.
///
/// # Examples
///
/// ```
/// use eqn_algebra::estimate::Estimate;
/// use eqn_algebra::interval::Interval;
/// use eqn_algebra::number::{Q, QAdd, QMul};
///
/// let q = |s: &str| s.parse::<Q>().unwrap();
/// let region = Interval::<(QAdd, QMul)>::new(q("1"), q("2"));
///
/// assert_eq!(region.center(), q("3/2"));
/// assert_eq!(region.epsilon(), q("1/2"));
/// assert!(region.contains(&q("7/4")));
/// assert!(!region.is_exact());
/// ```
///
/// # See also
///
/// [`Interval`](crate::interval::Interval) is the estimate of an ordered
/// field under [`Absolute`](crate::metric::Absolute).
pub trait Estimate: Set {
    /// The distance that the bound is measured in.
    type Metric: Metric;

    /// The center of the region.
    fn center(&self) -> Point<Self>;

    /// An upper bound on the distance from the center to a point of the
    /// region.
    fn epsilon(&self) -> Epsilon<Self>;

    /// Whether `point` lies in the region.
    fn contains(&self, point: &Point<Self>) -> bool;

    /// Whether the region is its center alone.
    fn is_exact(&self) -> bool {
        self.epsilon() == <<Self::Metric as Distance>::Value as Monoid>::identity()
    }

    /// The center, if the region is exactly it.
    fn into_exact(self) -> Result<Point<Self>, Self>
    where
        Self: Sized,
    {
        match self.is_exact() {
            true => Ok(self.center()),
            false => Err(self),
        }
    }
}
