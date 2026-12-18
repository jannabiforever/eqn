use std::marker::PhantomData;

use eqn_algebra::module::free::{FreeModule, Vector, VectorAdd};
use eqn_algebra::module::{Module, ModuleElem, ModuleScalar};
use eqn_algebra::ring::{CommutativeRing, RingElem};

/// The four axes of Minkowski space: time, then the three of space.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Axis {
    /// The time axis, `\mu = 0`.
    T,
    /// The first axis of space, `\mu = 1`.
    X,
    /// The second axis of space, `\mu = 2`.
    Y,
    /// The third axis of space, `\mu = 3`.
    Z,
}

impl Axis {
    /// The four axes in the order `0, 1, 2, 3`.
    pub const ALL: [Self; 4] = [Self::T, Self::X, Self::Y, Self::Z];

    /// Whether the axis is the time axis.
    pub fn is_time(self) -> bool {
        self == Self::T
    }
}

/// A four-vector `v = v^\mu e_\mu` with components in `R`: the coefficient
/// of the axis `\mu` is the contravariant component `v^\mu`.
pub type FourVector<R> = Vector<R, Axis>;

/// Addition of four-vectors.
pub type FourVectorAdd<R> = VectorAdd<R, Axis>;

/// Minkowski space over the commutative ring `R`: the free module on the
/// four [`Axis`] with the metric `\eta = diag(1, -1, -1, -1)`.
pub struct MinkowskiSpace<R: CommutativeRing>(PhantomData<R>);

impl<R: CommutativeRing> MinkowskiSpace<R> {
    /// The diagonal entry `\eta_{\mu\mu}` of the metric: `1` for time and
    /// `-1` for space.
    pub fn signature(axis: Axis) -> RingElem<R> {
        if axis.is_time() {
            R::one()
        } else {
            R::negate(R::one())
        }
    }

    /// The four-vector with the components `(v^0, v^1, v^2, v^3)`.
    pub fn vector(components: [RingElem<R>; 4]) -> FourVector<R> {
        Axis::ALL.into_iter().zip(components).collect()
    }

    /// The inner product
    /// `v \cdot w = v^0 w^0 - v^1 w^1 - v^2 w^2 - v^3 w^3`.
    pub fn inner(v: &FourVector<R>, w: &FourVector<R>) -> RingElem<R> {
        v.coefficients()
            .map(|(axis, component)| {
                R::multiply(
                    Self::signature(*axis),
                    R::multiply(component.clone(), w.coefficient(axis)),
                )
            })
            .fold(R::zero(), R::add)
    }

    /// The quadratic form `Q(v) = v \cdot v`.
    pub fn square(v: &FourVector<R>) -> RingElem<R> {
        Self::inner(v, v)
    }
}

impl<R: CommutativeRing> Module for MinkowskiSpace<R> {
    type Scalars = R;
    type Domain = FourVector<R>;
    type Addition = FourVectorAdd<R>;

    fn scale(scalar: ModuleScalar<Self>, value: ModuleElem<Self>) -> ModuleElem<Self> {
        FreeModule::<R, Axis>::scale(scalar, value)
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::number::{ZAdd, ZMul};
    use eqn_algebra::ring::SemiRing;
    use eqn_core::op::BinaryOperator;
    use eqn_core::set::Z;

    use super::*;

    type Integers = (ZAdd, ZMul);
    type Space = MinkowskiSpace<Integers>;

    fn vector(components: [i32; 4]) -> FourVector<Integers> {
        Space::vector(components.map(Z::from))
    }

    fn samples() -> Vec<FourVector<Integers>> {
        [[0, 0, 0, 0], [1, 0, 0, 0], [5, 3, 0, 4], [2, -1, 7, 3]]
            .map(vector)
            .to_vec()
    }

    #[test]
    fn the_metric_has_signature_plus_minus_minus_minus() {
        let squares = Axis::ALL.map(|axis| Space::square(&Vector::generator(axis)));
        assert_eq!(squares, [1, -1, -1, -1].map(Z::from));
        assert_eq!(Space::square(&vector([5, 3, 0, 4])), Z::ZERO);
        assert_eq!(Space::square(&vector([2, -1, 7, 3])), Z::from(-55));
    }

    #[test]
    fn the_inner_product_is_symmetric_and_bilinear() {
        for v in samples() {
            for w in samples() {
                assert_eq!(Space::inner(&v, &w), Space::inner(&w, &v));
                for x in samples() {
                    let sum = FourVectorAdd::<Integers>::apply(w.clone(), x.clone());
                    assert_eq!(
                        Space::inner(&v, &sum),
                        Space::inner(&v, &w) + Space::inner(&v, &x)
                    );
                }
                let scaled = Space::scale(Z::from(3), w.clone());
                assert_eq!(
                    Space::inner(&v, &scaled),
                    Integers::multiply(Z::from(3), Space::inner(&v, &w))
                );
            }
        }
    }

    #[test]
    fn the_inner_product_is_the_polar_form_of_the_square() {
        for v in samples() {
            for w in samples() {
                let sum = FourVectorAdd::<Integers>::apply(v.clone(), w.clone());
                assert_eq!(
                    Space::square(&sum),
                    Space::square(&v) + Space::square(&w) + Z::from(2) * Space::inner(&v, &w)
                );
            }
        }
    }
}
