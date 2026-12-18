//! Quadratic forms on the free module on symbols.

use std::marker::PhantomData;

use eqn_algebra::module::free::Vector;
use eqn_algebra::ring::{CommutativeRing, RingElem};
use eqn_core::symbol::Symbol;

/// A quadratic form `Q` on the free module over `R` on symbols, given on
/// generators: by `Q(e)` and by its polar form
/// `B(e, f) = Q(e + f) - Q(e) - Q(f)` on pairs of distinct generators.
///
/// The polar form must be symmetric, `B(e, f) = B(f, e)`. Rust cannot verify
/// this, so implementations should cover it with tests.
pub trait QuadraticForm<R: CommutativeRing> {
    /// `Q(e)`.
    fn square(e: &Symbol<RingElem<R>>) -> RingElem<R>;

    /// `B(e, f)` for distinct generators `e` and `f`.
    fn polar(e: &Symbol<RingElem<R>>, f: &Symbol<RingElem<R>>) -> RingElem<R>;

    /// `Q(v) = \sum_i c_i^2 Q(e_i) + \sum_{i < j} c_i c_j B(e_i, e_j)` for
    /// `v = \sum_i c_i e_i`.
    fn evaluate(v: &Vector<R>) -> RingElem<R> {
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

/// The zero quadratic form, `Q(v) = 0` for every `v`.
pub struct ZeroForm<R: CommutativeRing>(PhantomData<R>);

impl<R: CommutativeRing> QuadraticForm<R> for ZeroForm<R> {
    fn square(_: &Symbol<RingElem<R>>) -> RingElem<R> {
        R::zero()
    }

    fn polar(_: &Symbol<RingElem<R>>, _: &Symbol<RingElem<R>>) -> RingElem<R> {
        R::zero()
    }
}
