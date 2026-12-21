//! Quadratic forms on free modules.

use std::fmt::Debug;
use std::marker::PhantomData;

use eqn_algebra::module::free::Vector;
use eqn_algebra::ring::{CommutativeRing, RingElem};
use eqn_core::symbol::Symbol;

/// A quadratic form `Q` on the free module over `R` on its generators, given
/// on generators: by `Q(e)` and by its polar form
/// `B(e, f) = Q(e + f) - Q(e) - Q(f)` on pairs of distinct generators.
///
/// The polar form must be symmetric, `B(e, f) = B(f, e)`. Rust cannot verify
/// this, so implementations should cover it with tests.
///
/// # Mental model
///
/// A table of squared lengths and pairings of the generators: `Q(e)` on the
/// diagonal and `B(e, f)` off it, a symmetric matrix that is finite only
/// when the generators are. A form whose polar form is zero is the
/// orthogonal case, where the generators are mutually perpendicular and
/// the form is just a weight `Q(e)` for each of them.
///
/// # Why this shape
///
/// The form is given on generators and extended to every vector by
/// [`evaluate`](Self::evaluate), so the data of a form is no more than its
/// values on generators and pairs of them, and the extension is
/// quadratic by construction: `Q(c v) = c^2 Q(v)`. The generators are an
/// associated type of any order, so a form can be a rule over a type
/// that has more generators than anyone will list, such as the four axes
/// of spacetime or every symbol.
///
/// # Examples
///
/// The value on a vector combines the squares and the pairings, here
/// `4 Q(a) + 9 Q(b) + 6 B(a, b)`:
///
/// ```
/// use eqn_algebra::module::free::Vector;
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_clifford::form::QuadraticForm;
/// use eqn_core::set::Z;
/// use eqn_core::symbol::Symbol;
///
/// type Integers = (ZAdd, ZMul);
///
/// struct Slanted;
///
/// impl QuadraticForm<Integers> for Slanted {
///     type Generator = Symbol<Z>;
///
///     fn square(e: &Symbol<Z>) -> Z {
///         Z::from(if e.name() == "a" { 1 } else { -1 })
///     }
///
///     fn polar(_: &Symbol<Z>, _: &Symbol<Z>) -> Z {
///         Z::from(3)
///     }
/// }
///
/// let v: Vector<Integers> = [
///     (Symbol::new("a"), Z::from(2)),
///     (Symbol::new("b"), Z::from(3)),
/// ]
/// .into_iter()
/// .collect();
/// assert_eq!(Slanted::evaluate(&v), Z::from(4 * 1 + 9 * -1 + 6 * 3));
/// ```
///
/// A form is tied to the ring it is given over, so it cannot be used with
/// another one:
///
/// ```compile_fail,E0277
/// use eqn_algebra::number::{QAdd, QMul, ZAdd, ZMul};
/// use eqn_clifford::algebra::CliffordAlgebra;
/// use eqn_clifford::form::QuadraticForm;
/// use eqn_core::set::Z;
/// use eqn_core::symbol::Symbol;
///
/// struct OverIntegers;
///
/// impl QuadraticForm<(ZAdd, ZMul)> for OverIntegers {
///     type Generator = Symbol<Z>;
///
///     fn square(_: &Symbol<Z>) -> Z {
///         Z::from(1)
///     }
///
///     fn polar(_: &Symbol<Z>, _: &Symbol<Z>) -> Z {
///         Z::from(0)
///     }
/// }
///
/// let _ = CliffordAlgebra::<(QAdd, QMul), OverIntegers>::product;
/// ```
///
/// # See also
///
/// [`CliffordAlgebra`](crate::algebra::CliffordAlgebra) multiplies by the
/// rules the form gives, [`Clifford::form`](crate::Clifford::form) is the
/// form seen from an algebra, and [`ZeroForm`] is the form of the exterior
/// algebra.
pub trait QuadraticForm<R: CommutativeRing> {
    /// The generators of the free module that carries the form.
    type Generator: Clone + Debug + Ord;

    /// `Q(e)`.
    fn square(e: &Self::Generator) -> RingElem<R>;

    /// `B(e, f)` for distinct generators `e` and `f`.
    fn polar(e: &Self::Generator, f: &Self::Generator) -> RingElem<R>;

    /// `Q(v) = \sum_i c_i^2 Q(e_i) + \sum_{i < j} c_i c_j B(e_i, e_j)` for
    /// `v = \sum_i c_i e_i`.
    fn evaluate(v: &Vector<R, Self::Generator>) -> RingElem<R> {
        let terms: Vec<_> = v.coefficients().collect();
        let mut value = R::zero();
        for (i, (e, c)) in terms.iter().enumerate() {
            let square = R::multiply((*c).clone(), (*c).clone());
            value = R::add(value, R::multiply(square, Self::square(e)));
            for (f, d) in &terms[i + 1..] {
                let cross = R::multiply((*c).clone(), (*d).clone());
                value = R::add(value, R::multiply(cross, Self::polar(e, f)));
            }
        }
        value
    }
}

/// The zero quadratic form on the free module on the generators `B`,
/// `Q(v) = 0` for every `v`.
pub struct ZeroForm<R: CommutativeRing, B: Clone + Debug + Ord = Symbol<RingElem<R>>>(
    PhantomData<(R, B)>,
);

impl<R: CommutativeRing, B: Clone + Debug + Ord> QuadraticForm<R> for ZeroForm<R, B> {
    type Generator = B;

    fn square(_: &B) -> RingElem<R> {
        R::zero()
    }

    fn polar(_: &B, _: &B) -> RingElem<R> {
        R::zero()
    }
}
