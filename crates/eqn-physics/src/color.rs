//! The colour algebra of QCD: the generators of `SU(N)` in the fundamental
//! representation, their structure constants, and the colour factors that
//! are traces of them.
//!
//! # Mental model
//!
//! A quark carries one of `N` colours, a gluon one of `N^2 - 1`. A
//! diagram's colour factor is a number made of the matrices `T_a` that act on
//! a quark's colour and the constants `f_{abc}` and `d_{abc}` that tie the
//! gluons together, and is computed by contracting indices, with no
//! reference to momenta.
//!
//! # Why this shape
//!
//! The numbers are exact. Every colour factor is a rational number or a
//! rational multiple of a square root, so a colour identity (`C_F`,
//! `f_{acd} f_{bcd} = N \delta_{ab}`) is an equality that holds or does not,
//! not a floating-point agreement. The generators are those of
//! [`GellMann`], which are an integer matrix times one scalar each, so the
//! scalars only need the square roots that the normalization of the
//! diagonal matrices asks for, and the field is a parameter. The real
//! algebraic numbers have all of them.
//!
//! # Examples
//!
//! The colour factor of a gluon exchanged between two quark lines closed
//! into a ring, `\operatorname{tr}(T^a T^b T^a T^b)`, is `-(N^2 - 1) / (4
//! N)`, and the constants satisfy the identity `f_{acd} f_{bcd} = N
//! \delta_{ab}`:
//!
//! ```
//! use eqn_algebra::number::Q;
//! use eqn_algebra::ring::complex::Complex;
//! use eqn_physics::color::Color;
//! use eqn_poly::real_algebraic::{RealAlgebraic, RealAlgebraicNumbers};
//!
//! let color = Color::<RealAlgebraicNumbers, 3>::new().unwrap();
//! let rational = |text: &str| RealAlgebraic::from(text.parse::<Q>().unwrap());
//!
//! assert_eq!(color.fundamental_casimir(), rational("4/3"));
//! assert_eq!(
//!     color.contracted_trace(&[0, 1, 0, 1]),
//!     Complex::from_real(rational("-2/3"))
//! );
//!
//! // f_{458} = sqrt(3) / 2, with indices counted from one.
//! let root: RealAlgebraic = "1/2*sqrt(3)".parse().unwrap();
//! assert_eq!(color.f().constant(3, 4, 7), &root);
//! ```
//!
//! # See also
//!
//! [`GellMann`] for the generators, and [`dirac`](crate::dirac) for the other
//! half of a QCD amplitude, the spinors that the generators act beside.

use eqn_algebra::field::{Field, SquareRoot};
use eqn_algebra::lie::gell_mann::GellMann;
use eqn_algebra::lie::structure::{StructureConstants, SymmetricConstants};
use eqn_algebra::ring::complex::{Complex, Complexes};
use eqn_algebra::ring::{RingElem, SemiRing};

/// The colour algebra of `SU(N)` over the field `F`: the generators `T_a`
/// with `\operatorname{tr}(T_a T_b) = \delta_{ab} / 2`, and the constants
/// `f_{abc}` and `d_{abc}` of their commutators and anticommutators.
pub struct Color<F: Field, const N: usize> {
    generators: GellMann<F, N>,
    f: StructureConstants<F>,
    d: SymmetricConstants<F>,
}

impl<F: Field, const N: usize> Color<F, N>
where
    RingElem<F>: SquareRoot,
{
    /// The colour algebra, or `None` when `F` lacks a square root that the
    /// generators need.
    pub fn new() -> Option<Self> {
        let generators = GellMann::new()?;
        let (f, d) = (
            generators.structure_constants(),
            generators.symmetric_constants(),
        );
        Some(Self { generators, f, d })
    }

    /// The generators and the traces of their products.
    pub fn generators(&self) -> &GellMann<F, N> {
        &self.generators
    }

    /// The constants `f_{abc}` with `[T_a, T_b] = i f_{abc} T_c`.
    pub fn f(&self) -> &StructureConstants<F> {
        &self.f
    }

    /// The constants `d_{abc}` with `\{T_a, T_b\} = \delta_{ab} / N + d_{abc}
    /// T_c`.
    pub fn d(&self) -> &SymmetricConstants<F> {
        &self.d
    }

    /// The number `N^2 - 1` of gluon colours.
    pub fn gluons(&self) -> usize {
        self.generators.dimension()
    }

    /// The quadratic Casimir `C_F = (N^2 - 1) / (2 N)` of the fundamental
    /// representation, `\sum_a T_a T_a = C_F \cdot 1`.
    pub fn fundamental_casimir(&self) -> RingElem<F> {
        F::multiply(F::from_usize(N * N - 1), F::invert(F::from_usize(2 * N)))
    }

    /// The quadratic Casimir `C_A = N` of the adjoint representation,
    /// `\sum_{cd} f_{acd} f_{bcd} = C_A \delta_{ab}`.
    pub fn adjoint_casimir(&self) -> RingElem<F> {
        F::from_usize(N)
    }

    /// The Dynkin index `T_F = 1/2` of the fundamental representation,
    /// `\operatorname{tr}(T_a T_b) = T_F \delta_{ab}`.
    pub fn index(&self) -> RingElem<F> {
        F::invert(F::from_usize(2))
    }

    /// The trace `\operatorname{tr}(T_{a_1} \cdots T_{a_k})`, the indices
    /// counted from zero.
    pub fn trace(&self, word: &[usize]) -> Complex<F> {
        self.generators.trace(word)
    }

    /// The trace of a product of generators in which every index is summed
    /// over the gluon colours: an equal label is one summed index, so
    /// `[0, 1, 0, 1]` is `\sum_{a b} \operatorname{tr}(T_a T_b T_a T_b)`.
    ///
    /// The cost is `(N^2 - 1)^m` traces for `m` distinct labels.
    pub fn contracted_trace(&self, labels: &[usize]) -> Complex<F> {
        let mut distinct: Vec<usize> = labels.to_vec();
        distinct.sort_unstable();
        distinct.dedup();
        let (gluons, count) = (self.gluons(), distinct.len());

        let mut total = <Complexes<F>>::zero();
        let mut assignment = vec![0; count];
        loop {
            let word: Vec<usize> = labels
                .iter()
                .map(|label| assignment[distinct.binary_search(label).unwrap()])
                .collect();
            total = <Complexes<F>>::add(total, self.trace(&word));

            // The next assignment, counting in base `gluons`.
            let mut position = 0;
            while position < count {
                assignment[position] += 1;
                if assignment[position] < gluons {
                    break;
                }
                assignment[position] = 0;
                position += 1;
            }
            if position == count {
                return total;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::number::{Q, QAdd, QMul};
    use eqn_poly::real_algebraic::{RealAlgebraic, RealAlgebraicNumbers};

    use super::*;

    type Reals = RealAlgebraicNumbers;

    fn number(text: &str) -> RealAlgebraic {
        text.parse().unwrap()
    }

    fn su3() -> Color<Reals, 3> {
        Color::new().unwrap()
    }

    #[test]
    fn the_standard_structure_constants_of_su_three_are_reproduced() {
        let color = su3();
        let (half, root) = (number("1/2"), number("1/2*sqrt(3)"));

        // Indices counted from one, as in the textbooks.
        for (a, b, c, value) in [
            (1, 2, 3, number("1")),
            (1, 4, 7, half.clone()),
            (1, 5, 6, -half.clone()),
            (2, 4, 6, half.clone()),
            (2, 5, 7, half.clone()),
            (3, 4, 5, half.clone()),
            (3, 6, 7, -half),
            (4, 5, 8, root.clone()),
            (6, 7, 8, root),
        ] {
            assert_eq!(color.f().constant(a - 1, b - 1, c - 1), &value);
        }
        assert!(color.f().is_alternating());
    }

    #[test]
    fn the_standard_symmetric_constants_of_su_three_are_reproduced() {
        let color = su3();
        let (half, third) = (number("1/2"), number("1/3*sqrt(3)"));
        let sixth = number("1/6*sqrt(3)");

        for (a, b, c, value) in [
            (1, 1, 8, third.clone()),
            (1, 4, 6, half.clone()),
            (1, 5, 7, half.clone()),
            (2, 2, 8, third.clone()),
            (2, 4, 7, -half.clone()),
            (2, 5, 6, half.clone()),
            (3, 3, 8, third.clone()),
            (3, 4, 4, half.clone()),
            (3, 5, 5, half.clone()),
            (3, 6, 6, -half.clone()),
            (3, 7, 7, -half),
            (4, 4, 8, -sixth.clone()),
            (5, 5, 8, -sixth.clone()),
            (6, 6, 8, -sixth.clone()),
            (7, 7, 8, -sixth),
            (8, 8, 8, -third),
        ] {
            assert_eq!(color.d().constant(a - 1, b - 1, c - 1), &value);
        }
        assert!(color.d().is_symmetric());
    }

    #[test]
    fn the_casimirs_and_contraction_identities_hold_for_su_three() {
        let color = su3();
        let gluons = color.gluons();
        let (zero, one) = (number("0"), number("1"));
        assert_eq!(color.fundamental_casimir(), number("4/3"));
        assert_eq!(color.adjoint_casimir(), number("3"));
        assert_eq!(color.index(), number("1/2"));

        for a in 0..gluons {
            for b in 0..gluons {
                let (mut ff, mut dd) = (zero.clone(), zero.clone());
                for c in 0..gluons {
                    for d in 0..gluons {
                        ff = Reals::add(
                            ff,
                            Reals::multiply(
                                color.f().constant(a, c, d).clone(),
                                color.f().constant(b, c, d).clone(),
                            ),
                        );
                        dd = Reals::add(
                            dd,
                            Reals::multiply(
                                color.d().constant(a, c, d).clone(),
                                color.d().constant(b, c, d).clone(),
                            ),
                        );
                    }
                }
                let delta = if a == b { one.clone() } else { zero.clone() };
                // C_A delta and (N^2 - 4) / N delta.
                assert_eq!(ff, Reals::multiply(number("3"), delta.clone()));
                assert_eq!(dd, Reals::multiply(number("5/3"), delta));
            }
        }
    }

    #[test]
    fn the_generators_sum_to_the_fundamental_casimir() {
        let color = su3();
        let mut sum = eqn_algebra::matrix::square::SquareMatrix::<Complexes<Reals>, 3>::zero();
        let generators = color.generators().generators();
        for generator in &generators {
            sum = sum + generator.clone() * generator.clone();
        }
        assert_eq!(
            sum,
            eqn_algebra::matrix::square::SquareMatrix::scalar(Complex::from_real(
                color.fundamental_casimir()
            ))
        );
    }

    #[test]
    fn a_product_of_three_generators_has_trace_one_quarter_of_d_plus_i_f() {
        let color = su3();
        for (a, b, c) in [(0, 1, 2), (3, 4, 7), (0, 0, 7), (2, 5, 6), (7, 7, 7)] {
            let expected = Complex::new(
                Reals::multiply(number("1/4"), color.d().constant(a, b, c).clone()),
                Reals::multiply(number("1/4"), color.f().constant(a, b, c).clone()),
            );
            assert_eq!(color.trace(&[a, b, c]), expected);
        }
    }

    #[test]
    fn contracted_traces_are_the_known_colour_factors() {
        let color = su3();

        // tr(T^a T^a) = C_F N, and tr(T^a T^b T^a T^b) = -(N^2 - 1) / (4 N).
        assert_eq!(
            color.contracted_trace(&[0, 0]),
            Complex::from_real(number("4"))
        );
        assert_eq!(
            color.contracted_trace(&[0, 1, 0, 1]),
            Complex::from_real(number("-2/3"))
        );
    }

    #[test]
    fn the_generators_are_hermitian_traceless_and_orthonormal_up_to_one_half() {
        let color = su3();
        let generators = color.generators().generators();

        for (a, generator) in generators.iter().enumerate() {
            assert_eq!(generator.adjoint(), *generator);
            assert_eq!(generator.trace(), Complex::zero());
            for (b, other) in generators.iter().enumerate() {
                let expected = if a == b { number("1/2") } else { number("0") };
                assert_eq!(
                    (generator.clone() * other.clone()).trace(),
                    Complex::from_real(expected)
                );
            }
        }
    }

    #[test]
    fn su_two_has_the_levi_civita_constants_over_the_rationals() {
        let color = Color::<(QAdd, QMul), 2>::new().unwrap();
        let q = |text: &str| text.parse::<Q>().unwrap();

        assert_eq!(color.f().constant(0, 1, 2), &q("1"));
        assert_eq!(color.fundamental_casimir(), q("3/4"));
        assert_eq!(color.adjoint_casimir(), q("2"));
        assert!(Color::<(QAdd, QMul), 3>::new().is_none());
    }

    #[test]
    fn the_fundamental_casimir_of_su_four_is_the_sum_of_the_squared_generators() {
        let color = Color::<Reals, 4>::new().unwrap();
        let mut sum = eqn_algebra::matrix::square::SquareMatrix::<Complexes<Reals>, 4>::zero();
        for generator in color.generators().generators() {
            sum = sum + generator.clone() * generator;
        }
        assert_eq!(
            sum,
            eqn_algebra::matrix::square::SquareMatrix::scalar(Complex::from_real(
                color.fundamental_casimir()
            ))
        );
        assert_eq!(color.fundamental_casimir(), number("15/8"));
    }
}
