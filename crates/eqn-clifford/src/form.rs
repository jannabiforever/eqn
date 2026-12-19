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
