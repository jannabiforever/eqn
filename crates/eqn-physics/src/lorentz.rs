use std::fmt;
use std::marker::PhantomData;

use eqn_algebra::module::free::{FreeModule, Vector, VectorAdd};
use eqn_algebra::module::{Module, ModuleElem, ModuleScalar};
use eqn_algebra::ring::{CommutativeRing, RingElem};
use eqn_clifford::algebra::CliffordAlgebra;
use eqn_clifford::form::QuadraticForm;
use eqn_parser::{Ast, Grammar, ToAst};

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

/// The basis vector of the axis: `e_t`, `e_x`, `e_y` or `e_z`.
impl ToAst for Axis {
    fn notation() -> anyhow::Result<Grammar> {
        Ok(Grammar::new())
    }

    fn to_ast(&self) -> Ast {
        Ast::Ident(
            match self {
                Self::T => "e_t",
                Self::X => "e_x",
                Self::Y => "e_y",
                Self::Z => "e_z",
            }
            .to_owned(),
        )
    }
}

/// The basis vector of the axis, as [`ToAst`] writes it.
impl fmt::Display for Axis {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write_source(f)
    }
}

/// A four-vector `v = v^\mu e_\mu` with components in `R`: the coefficient
/// of the axis `\mu` is the contravariant component `v^\mu`.
pub type FourVector<R> = Vector<R, Axis>;

/// Addition of four-vectors.
pub type FourVectorAdd<R> = VectorAdd<R, Axis>;

/// Minkowski space over the commutative ring `R`: the free module on the
/// four [`Axis`] with the metric `\eta = diag(1, -1, -1, -1)`.
///
/// # Mental model
///
/// Spacetime as a four-dimensional space whose squared length can be
/// negative: time counts positively and space negatively, so the square of
/// a vector is the interval, `v \cdot v = t^2 - x^2 - y^2 - z^2`. Vectors of
/// positive square are timelike, of negative square spacelike, and of zero
/// square null, which is where light travels.
///
/// # Why this shape
///
/// The metric is a [`QuadraticForm`] on the four axes, not a separate
/// notion of inner product, so the space is at once a module whose vectors
/// have a square and the input of the Clifford construction. A result that
/// holds for a form holds for it, and the spacetime algebra is the
/// algebra of this form with no further definition.
///
/// # Examples
///
/// The interval tells the three kinds of vectors apart:
///
/// ```
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_core::set::Z;
/// use eqn_physics::lorentz::MinkowskiSpace;
///
/// type Space = MinkowskiSpace<(ZAdd, ZMul)>;
///
/// let at_rest = Space::vector([2, 0, 0, 0].map(Z::from));
/// let moving = Space::vector([3, 1, 1, 1].map(Z::from));
/// let light = Space::vector([1, 1, 0, 0].map(Z::from));
///
/// assert_eq!(Space::square(&at_rest), Z::from(4)); // timelike
/// assert_eq!(Space::square(&moving), Z::from(6)); // timelike
/// assert_eq!(Space::square(&light), Z::from(0)); // null
/// assert_eq!(Space::inner(&at_rest, &light), Z::from(2));
/// ```
///
/// The metric on an axis is `+1` for time and `-1` for space:
///
/// ```
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_core::set::Z;
/// use eqn_physics::lorentz::{Axis, MinkowskiSpace};
///
/// type Space = MinkowskiSpace<(ZAdd, ZMul)>;
///
/// assert_eq!(Space::signature(Axis::T), Z::from(1));
/// assert_eq!(Space::signature(Axis::Z), Z::from(-1));
/// ```
///
/// # See also
///
/// [`SpacetimeAlgebra`] multiplies the vectors of this space,
/// [`DiracAlgebra`](crate::dirac::DiracAlgebra) represents that product by
/// matrices, and [`FourVector`] is the type of an element.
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

/// The metric as a quadratic form on the axes: `Q(e_\mu) = \eta_{\mu\mu}`,
/// and distinct axes are orthogonal.
impl<R: CommutativeRing> QuadraticForm<R> for MinkowskiSpace<R> {
    type Generator = Axis;

    fn square(e: &Axis) -> RingElem<R> {
        Self::signature(*e)
    }

    fn polar(_: &Axis, _: &Axis) -> RingElem<R> {
        R::zero()
    }
}

/// The spacetime algebra over `R`: the Clifford algebra of Minkowski space,
/// of rank sixteen with the blades of the four axes as a basis.
///
/// The product of vectors is the sum of an inner and an outer part,
/// `v w = v \cdot w + v \wedge w`: the scalar part of the product of two
/// vectors is their inner product, and the rest is the oriented plane they
/// span. The product of the four axes is a pseudoscalar `I`, which squares
/// to `-1`.
///
/// ```
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_clifford::blade::{Blade, Multivector};
/// use eqn_core::set::Z;
/// use eqn_physics::lorentz::{Axis, SpacetimeAlgebra};
///
/// type Integers = (ZAdd, ZMul);
/// type Cl = SpacetimeAlgebra<Integers>;
///
/// let axis = |axes: &[Axis]| -> Multivector<Integers, Axis> {
///     [(axes.iter().copied().collect::<Blade<Axis>>(), Z::from(1))]
///         .into_iter()
///         .collect()
/// };
/// let (t, x) = (axis(&[Axis::T]), axis(&[Axis::X]));
///
/// assert_eq!(Cl::product(t.clone(), t.clone()).to_string(), "1");
/// assert_eq!(Cl::product(x.clone(), x.clone()).to_string(), "-1");
/// assert_eq!(Cl::product(t, x).to_string(), "e_t*e_x");
///
/// let pseudoscalar = axis(&Axis::ALL);
/// assert_eq!(
///     Cl::product(pseudoscalar.clone(), pseudoscalar).to_string(),
///     "-1"
/// );
/// ```
pub type SpacetimeAlgebra<R> = CliffordAlgebra<R, MinkowskiSpace<R>>;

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

    #[test]
    fn the_quadratic_form_on_axes_evaluates_to_the_square() {
        for v in samples() {
            assert_eq!(
                <Space as QuadraticForm<Integers>>::evaluate(&v),
                Space::square(&v)
            );
        }
    }

    #[test]
    fn axes_of_the_spacetime_algebra_square_to_the_signature_and_anticommute() {
        type Spacetime = SpacetimeAlgebra<Integers>;
        let e = |axis: Axis| -> eqn_clifford::blade::Multivector<Integers, Axis> {
            Vector::generator(eqn_clifford::blade::Blade::from(axis))
        };
        for mu in Axis::ALL {
            assert_eq!(
                Spacetime::product(e(mu), e(mu)),
                Spacetime::scale(Space::signature(mu), Spacetime::one())
            );
            for nu in Axis::ALL {
                if mu != nu {
                    assert_eq!(
                        Spacetime::product(e(mu), e(nu)),
                        Spacetime::scale(Z::from(-1), Spacetime::product(e(nu), e(mu)))
                    );
                }
            }
        }
    }

    #[test]
    fn four_vectors_and_spacetime_multivectors_are_written_on_the_axes() {
        use eqn_core::print::ToMath;

        let p = vector([5, -3, 0, 1]);
        assert_eq!(p.to_string(), "5*e_t - 3*e_x + e_z");
        assert_eq!(p.latex().to_string(), "5 e_{t} - 3 e_{x} + e_{z}");

        type Spacetime = SpacetimeAlgebra<Integers>;
        let e = |axis: Axis| -> eqn_clifford::blade::Multivector<Integers, Axis> {
            Vector::generator(eqn_clifford::blade::Blade::from(axis))
        };
        let bivector = Spacetime::product(e(Axis::X), e(Axis::T));
        assert_eq!(bivector.to_string(), "-e_t*e_x");
        assert_eq!(Spacetime::product(e(Axis::X), e(Axis::X)).to_string(), "-1");
    }
}
