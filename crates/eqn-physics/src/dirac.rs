use std::marker::PhantomData;

use eqn_algebra::matrix::square::{MatrixRing, SquareMatrix, SquareMatrixAdd, SquareMatrixMul};
use eqn_algebra::module::{Module, ModuleElem, ModuleScalar};
use eqn_algebra::ring::complex::{Complex, Complexes};
use eqn_algebra::ring::{CommutativeRing, RingElem, SemiRing};
use eqn_clifford::Clifford;
use eqn_clifford::blade::Multivector;

use crate::lorentz::{Axis, FourVector, MinkowskiSpace, SpacetimeAlgebra};

/// A `4 \times 4` matrix over `R[i]`, an element of the Dirac algebra.
pub type DiracMatrix<R> = SquareMatrix<Complexes<R>, 4>;

/// An entry of a gamma matrix: `0`, `1`, `-1`, `i` or `-i`.
#[derive(Clone, Copy)]
enum Unit {
    O,
    P,
    M,
    I,
    J,
}

/// The Dirac algebra over the commutative ring `R`: the algebra
/// `M_4(R[i])` over `R[i]` with the gamma matrices of the Dirac
/// representation.
///
/// It is a Clifford algebra of Minkowski space over `R[i]`: the vector
/// `v` goes to the slashed matrix `v^\mu \gamma_\mu`, which squares to
/// `v \cdot v`. Over the complex numbers it is the whole Clifford algebra of
/// complexified Minkowski space.
///
/// # Mental model
///
/// The gamma matrices are four matrices that multiply like the axes of
/// spacetime: `\gamma^\mu \gamma^\nu + \gamma^\nu \gamma^\mu =
/// 2 \eta^{\mu\nu}`. Slashing a vector, `\not{v} = v^\mu \gamma_\mu`,
/// turns it into a matrix with the same square as the vector has, so
/// matrix arithmetic stands in for the product of spacetime. Physicists
/// meet the matrices first, and the algebra they generate is the spacetime
/// algebra written in a basis of columns.
///
/// # Why this shape
///
/// The matrices are one [`Clifford`] algebra of Minkowski space among
/// others, so they are specified by the relation and are not a new
/// kind of object: every identity that follows from the relation holds
/// for them, and [`represent`](Self::represent) is the homomorphism from
/// the spacetime algebra that sends each axis to its gamma matrix. Another
/// choice of matrices that satisfy the relation is another representation
/// of the same algebra.
///
/// # Examples
///
/// The gamma matrices anticommute to twice the metric:
///
/// ```
/// use eqn_algebra::algebra::Algebra;
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_algebra::ring::complex::Complex;
/// use eqn_algebra::ring::{Ring, SemiRing};
/// use eqn_core::set::Z;
/// use eqn_physics::dirac::DiracAlgebra;
/// use eqn_physics::lorentz::Axis;
///
/// type Dirac = DiracAlgebra<(ZAdd, ZMul)>;
///
/// let anticommutator = |mu: Axis, nu: Axis| {
///     Dirac::add(
///         Dirac::multiply(Dirac::gamma(mu), Dirac::gamma(nu)),
///         Dirac::multiply(Dirac::gamma(nu), Dirac::gamma(mu)),
///     )
/// };
/// let scalar = |c: i32| Dirac::from_scalar(Complex::from_real(Z::from(c)));
///
/// assert_eq!(anticommutator(Axis::T, Axis::T), scalar(2));
/// assert_eq!(anticommutator(Axis::X, Axis::X), scalar(-2));
/// assert_eq!(anticommutator(Axis::T, Axis::Y), Dirac::zero());
/// ```
///
/// A product in the spacetime algebra and the product of its matrices
/// agree, so a computation can be done in either:
///
/// ```
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_algebra::ring::SemiRing;
/// use eqn_algebra::ring::complex::{Complex, Complexes};
/// use eqn_clifford::blade::{Blade, Multivector};
/// use eqn_physics::dirac::DiracAlgebra;
/// use eqn_physics::lorentz::{Axis, SpacetimeAlgebra};
///
/// type Integers = (ZAdd, ZMul);
/// type Gaussian = Complexes<Integers>;
/// type Dirac = DiracAlgebra<Integers>;
///
/// let term = |axes: &[Axis]| -> Multivector<Gaussian, Axis> {
///     [(
///         axes.iter().copied().collect::<Blade<Axis>>(),
///         Complex::one(),
///     )]
///     .into_iter()
///     .collect()
/// };
/// let (a, b) = (term(&[Axis::T, Axis::X]), term(&[Axis::X, Axis::Z]));
///
/// let in_algebra = Dirac::represent(SpacetimeAlgebra::<Gaussian>::product(a.clone(), b.clone()));
/// let in_matrices = Dirac::multiply(Dirac::represent(a), Dirac::represent(b));
/// assert_eq!(in_algebra, in_matrices);
/// ```
///
/// Traces of gamma matrices recover the metric, the first step of every
/// trace computation:
///
/// ```
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_algebra::ring::SemiRing;
/// use eqn_algebra::ring::complex::Complex;
/// use eqn_core::set::Z;
/// use eqn_physics::dirac::DiracAlgebra;
/// use eqn_physics::lorentz::Axis;
///
/// type Dirac = DiracAlgebra<(ZAdd, ZMul)>;
///
/// let trace = |mu: Axis, nu: Axis| Dirac::multiply(Dirac::gamma(mu), Dirac::gamma(nu)).trace();
/// assert_eq!(
///     trace(Axis::T, Axis::T),
///     Complex::new(Z::from(4), Z::from(0))
/// );
/// assert_eq!(
///     trace(Axis::Y, Axis::Y),
///     Complex::new(Z::from(-4), Z::from(0))
/// );
/// assert_eq!(
///     trace(Axis::T, Axis::Y),
///     Complex::new(Z::from(0), Z::from(0))
/// );
/// ```
///
/// # See also
///
/// [`MinkowskiSpace`] is the space whose vectors it slashes,
/// [`SpacetimeAlgebra`] is the algebra it represents, and
/// [`DiracSpinors`](crate::spinor::DiracSpinors) is the module of columns
/// it acts on.
pub struct DiracAlgebra<R: CommutativeRing>(PhantomData<R>);

impl<R: CommutativeRing> DiracAlgebra<R> {
    /// The gamma matrix `\gamma^\mu` of the Dirac representation, in
    /// `2 \times 2` blocks with the Pauli matrices `\sigma^k`:
    ///
    /// `\gamma^0 = diag(1, -1)`, and `\gamma^k` has the blocks `\sigma^k`
    /// above the diagonal and `-\sigma^k` below it.
    ///
    /// They satisfy
    /// `\gamma^\mu \gamma^\nu + \gamma^\nu \gamma^\mu = 2 \eta^{\mu\nu}`.
    pub fn gamma(axis: Axis) -> DiracMatrix<R> {
        use Unit::{I, J, M, O, P};
        let rows = match axis {
            Axis::T => [[P, O, O, O], [O, P, O, O], [O, O, M, O], [O, O, O, M]],
            Axis::X => [[O, O, O, P], [O, O, P, O], [O, M, O, O], [M, O, O, O]],
            Axis::Y => [[O, O, O, J], [O, O, I, O], [O, I, O, O], [J, O, O, O]],
            Axis::Z => [[O, O, P, O], [O, O, O, M], [M, O, O, O], [O, P, O, O]],
        };
        SquareMatrix::from_rows(rows.map(|row| row.map(Self::unit)))
    }

    /// The gamma matrix with a lower index,
    /// `\gamma_\mu = \eta_{\mu\mu} \gamma^\mu`.
    pub fn lowered_gamma(axis: Axis) -> DiracMatrix<R> {
        Self::scale(
            Complex::from_real(MinkowskiSpace::<R>::signature(axis)),
            Self::gamma(axis),
        )
    }

    /// The chirality matrix
    /// `\gamma^5 = i \gamma^0 \gamma^1 \gamma^2 \gamma^3`.
    ///
    /// It squares to `1` and anticommutes with every `\gamma^\mu`.
    pub fn gamma5() -> DiracMatrix<R> {
        let product = Axis::ALL
            .map(Self::gamma)
            .into_iter()
            .fold(Self::one(), Self::multiply);
        Self::scale(Complex::i(), product)
    }

    /// The slashed matrix `v^\mu \gamma_\mu = v^0 \gamma^0 - v^k \gamma^k`
    /// of a four-vector with components in `R[i]`.
    pub fn slash(v: FourVector<Complexes<R>>) -> DiracMatrix<R> {
        v.into_coefficients()
            .map(|(axis, component)| Self::scale(component, Self::lowered_gamma(axis)))
            .fold(Self::zero(), Self::add)
    }

    /// The slashed matrix of a four-vector with components in `R`.
    pub fn slash_of_real(v: FourVector<R>) -> DiracMatrix<R> {
        Self::slash(
            v.into_coefficients()
                .map(|(axis, component)| (axis, Complex::from_real(component)))
                .collect(),
        )
    }

    /// The matrix of an element of the spacetime algebra over `R[i]`: the
    /// homomorphism of algebras that sends the axis `e_\mu` to
    /// `\gamma_\mu`, and so a blade to the product of the gamma matrices
    /// of its axes in increasing order.
    ///
    /// The trace of the matrix is four times the coefficient of the empty
    /// blade.
    pub fn represent(x: Multivector<Complexes<R>, Axis>) -> DiracMatrix<R> {
        SpacetimeAlgebra::<Complexes<R>>::lift::<Self>(x)
    }

    /// The conjugate transpose `m^\dagger`.
    pub fn hermitian_conjugate(m: &DiracMatrix<R>) -> DiracMatrix<R> {
        m.map(|entry| entry.clone().conjugate()).transpose()
    }

    /// The Dirac adjoint `\bar{m} = \gamma^0 m^\dagger \gamma^0`.
    ///
    /// It reverses products, `\bar{a b} = \bar{b} \bar{a}`, and fixes every
    /// `\gamma^\mu`.
    pub fn adjoint(m: &DiracMatrix<R>) -> DiracMatrix<R> {
        Self::multiply(
            Self::gamma(Axis::T),
            Self::multiply(Self::hermitian_conjugate(m), Self::gamma(Axis::T)),
        )
    }

    fn unit(unit: Unit) -> Complex<R> {
        match unit {
            Unit::O => Complex::zero(),
            Unit::P => Complex::one(),
            Unit::M => -Complex::one(),
            Unit::I => Complex::i(),
            Unit::J => -Complex::i(),
        }
    }
}

impl<R: CommutativeRing> SemiRing for DiracAlgebra<R> {
    type Domain = DiracMatrix<R>;
    type Addition = SquareMatrixAdd<Complexes<R>, 4>;
    type Multiplication = SquareMatrixMul<Complexes<R>, 4>;
}

impl<R: CommutativeRing> Module for DiracAlgebra<R> {
    type Scalars = Complexes<R>;
    type Domain = DiracMatrix<R>;
    type Addition = SquareMatrixAdd<Complexes<R>, 4>;

    fn scale(scalar: ModuleScalar<Self>, value: ModuleElem<Self>) -> ModuleElem<Self> {
        MatrixRing::<Complexes<R>, 4>::scale(scalar, value)
    }
}

impl<R: CommutativeRing> Clifford for DiracAlgebra<R> {
    type Vectors = MinkowskiSpace<Complexes<R>>;

    fn vector(v: ModuleElem<Self::Vectors>) -> RingElem<Self> {
        Self::slash(v)
    }

    fn form(v: ModuleElem<Self::Vectors>) -> ModuleScalar<Self> {
        MinkowskiSpace::<Complexes<R>>::square(&v)
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::algebra::Algebra;
    use eqn_algebra::module::free::Vector;
    use eqn_algebra::number::{ZAdd, ZMul};
    use eqn_algebra::ring::Ring;
    use eqn_clifford::blade::Blade;
    use eqn_core::set::Z;

    use super::*;

    type Integers = (ZAdd, ZMul);
    type Gaussian = Complexes<Integers>;
    type Dirac = DiracAlgebra<Integers>;
    type Space = MinkowskiSpace<Gaussian>;
    type Spacetime = SpacetimeAlgebra<Gaussian>;

    fn complex(real: i32, imaginary: i32) -> Complex<Integers> {
        Complex::new(Z::from(real), Z::from(imaginary))
    }

    fn scalar(real: i32, imaginary: i32) -> DiracMatrix<Integers> {
        Dirac::from_scalar(complex(real, imaginary))
    }

    fn eta(mu: Axis, nu: Axis) -> i32 {
        match (mu == nu, mu.is_time()) {
            (false, _) => 0,
            (true, true) => 1,
            (true, false) => -1,
        }
    }

    fn anticommutator(
        a: &DiracMatrix<Integers>,
        b: &DiracMatrix<Integers>,
    ) -> DiracMatrix<Integers> {
        Dirac::add(
            Dirac::multiply(a.clone(), b.clone()),
            Dirac::multiply(b.clone(), a.clone()),
        )
    }

    fn product(axes: &[Axis]) -> DiracMatrix<Integers> {
        axes.iter()
            .map(|axis| Dirac::gamma(*axis))
            .fold(Dirac::one(), Dirac::multiply)
    }

    fn vectors() -> Vec<FourVector<Gaussian>> {
        [
            [(1, 0), (0, 0), (0, 0), (0, 0)],
            [(5, 0), (3, 0), (0, 0), (4, 0)],
            [(2, 0), (-1, 0), (7, 0), (3, 0)],
            [(1, 2), (0, -1), (3, 1), (-2, 5)],
        ]
        .map(|components| Space::vector(components.map(|(a, b)| complex(a, b))))
        .to_vec()
    }

    #[test]
    fn gamma_matrices_anticommute_to_twice_the_metric() {
        for mu in Axis::ALL {
            for nu in Axis::ALL {
                assert_eq!(
                    anticommutator(&Dirac::gamma(mu), &Dirac::gamma(nu)),
                    scalar(2 * eta(mu, nu), 0)
                );
                assert_eq!(
                    anticommutator(&Dirac::lowered_gamma(mu), &Dirac::lowered_gamma(nu)),
                    scalar(2 * eta(mu, nu), 0)
                );
            }
        }
    }

    #[test]
    fn a_slashed_vector_squares_to_its_minkowski_square() {
        for v in vectors() {
            let slashed = Dirac::vector(v.clone());
            assert_eq!(
                Dirac::multiply(slashed.clone(), slashed),
                Dirac::from_scalar(Dirac::form(v))
            );
        }
    }

    #[test]
    fn slashed_vectors_anticommute_to_twice_their_inner_product() {
        for v in vectors() {
            for w in vectors() {
                let inner = Space::inner(&v, &w);
                assert_eq!(
                    anticommutator(&Dirac::slash(v.clone()), &Dirac::slash(w)),
                    Dirac::from_scalar(Gaussian::add(inner.clone(), inner))
                );
            }
        }
    }

    #[test]
    fn slashing_a_real_vector_contracts_it_with_the_gamma_matrices() {
        let p = MinkowskiSpace::<Integers>::vector([5, 3, 0, 4].map(Z::from));
        let expected = [(Axis::T, 5), (Axis::X, -3), (Axis::Z, -4)]
            .into_iter()
            .map(|(axis, component)| Dirac::scale(complex(component, 0), Dirac::gamma(axis)))
            .fold(Dirac::zero(), Dirac::add);
        assert_eq!(Dirac::slash_of_real(p), expected);
    }

    #[test]
    fn gamma5_exchanges_the_upper_and_lower_blocks() {
        let (o, l) = (complex(0, 0), complex(1, 0));
        assert_eq!(
            Dirac::gamma5(),
            SquareMatrix::from_rows([
                [o.clone(), o.clone(), l.clone(), o.clone()],
                [o.clone(), o.clone(), o.clone(), l.clone()],
                [l.clone(), o.clone(), o.clone(), o.clone()],
                [o.clone(), l, o.clone(), o],
            ])
        );
    }

    #[test]
    fn gamma5_squares_to_one_and_anticommutes_with_every_gamma_matrix() {
        let gamma5 = Dirac::gamma5();
        assert_eq!(
            Dirac::multiply(gamma5.clone(), gamma5.clone()),
            Dirac::one()
        );
        for mu in Axis::ALL {
            assert_eq!(anticommutator(&gamma5, &Dirac::gamma(mu)), Dirac::zero());
        }
    }

    #[test]
    fn the_trace_of_one_is_four() {
        assert_eq!(Dirac::one().trace(), complex(4, 0));
    }

    #[test]
    fn the_trace_of_an_odd_number_of_gamma_matrices_vanishes() {
        for mu in Axis::ALL {
            assert_eq!(product(&[mu]).trace(), complex(0, 0));
            for nu in Axis::ALL {
                for rho in Axis::ALL {
                    assert_eq!(product(&[mu, nu, rho]).trace(), complex(0, 0));
                }
            }
        }
    }

    #[test]
    fn the_trace_of_two_gamma_matrices_is_four_times_the_metric() {
        for mu in Axis::ALL {
            for nu in Axis::ALL {
                assert_eq!(product(&[mu, nu]).trace(), complex(4 * eta(mu, nu), 0));
            }
        }
    }

    #[test]
    fn the_trace_of_four_gamma_matrices_is_the_sum_over_pairings() {
        for mu in Axis::ALL {
            for nu in Axis::ALL {
                for rho in Axis::ALL {
                    for sigma in Axis::ALL {
                        let pairings = eta(mu, nu) * eta(rho, sigma)
                            - eta(mu, rho) * eta(nu, sigma)
                            + eta(mu, sigma) * eta(nu, rho);
                        assert_eq!(
                            product(&[mu, nu, rho, sigma]).trace(),
                            complex(4 * pairings, 0)
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn traces_with_gamma5_vanish_below_four_gamma_matrices() {
        let gamma5 = Dirac::gamma5();
        assert_eq!(gamma5.trace(), complex(0, 0));
        for mu in Axis::ALL {
            for nu in Axis::ALL {
                let with_two = Dirac::multiply(gamma5.clone(), product(&[mu, nu]));
                assert_eq!(with_two.trace(), complex(0, 0));
            }
        }
    }

    #[test]
    fn the_trace_of_gamma5_with_all_four_gamma_matrices_is_minus_four_i() {
        let all = Dirac::multiply(Dirac::gamma5(), product(&Axis::ALL));
        assert_eq!(all.trace(), complex(0, -4));
    }

    #[test]
    fn the_trace_of_two_slashed_vectors_is_four_times_their_inner_product() {
        for v in vectors() {
            for w in vectors() {
                let trace =
                    Dirac::multiply(Dirac::slash(v.clone()), Dirac::slash(w.clone())).trace();
                assert_eq!(
                    trace,
                    Gaussian::multiply(complex(4, 0), Space::inner(&v, &w))
                );
            }
        }
    }

    #[test]
    fn the_dirac_adjoint_fixes_gamma_matrices_and_negates_gamma5() {
        for mu in Axis::ALL {
            assert_eq!(Dirac::adjoint(&Dirac::gamma(mu)), Dirac::gamma(mu));
        }
        assert_eq!(
            Dirac::adjoint(&Dirac::gamma5()),
            Dirac::negate(Dirac::gamma5())
        );
    }

    #[test]
    fn the_dirac_adjoint_is_an_involution_that_reverses_products() {
        let samples = [
            Dirac::gamma5(),
            Dirac::slash(vectors().remove(3)),
            Dirac::add(product(&[Axis::X, Axis::Y]), scalar(2, -3)),
        ];
        for a in &samples {
            assert_eq!(Dirac::adjoint(&Dirac::adjoint(a)), *a);
            for b in &samples {
                assert_eq!(
                    Dirac::adjoint(&Dirac::multiply(a.clone(), b.clone())),
                    Dirac::multiply(Dirac::adjoint(b), Dirac::adjoint(a))
                );
            }
        }
    }

    fn multivectors() -> Vec<Multivector<Gaussian, Axis>> {
        let term = |coefficient: (i32, i32), axes: &[Axis]| -> Multivector<Gaussian, Axis> {
            [(
                axes.iter().copied().collect(),
                complex(coefficient.0, coefficient.1),
            )]
            .into_iter()
            .collect()
        };
        let sum = |terms: Vec<Multivector<Gaussian, Axis>>| {
            terms.into_iter().fold(Spacetime::zero(), Spacetime::add)
        };
        vec![
            term((1, 0), &[]),
            term((0, 1), &[Axis::Y]),
            sum(vec![
                term((2, -1), &[Axis::T]),
                term((3, 0), &[Axis::X, Axis::Z]),
            ]),
            sum(vec![
                term((1, 1), &[]),
                term((-2, 0), &[Axis::T, Axis::X, Axis::Y]),
                term((0, 5), &Axis::ALL),
            ]),
        ]
    }

    #[test]
    fn the_representation_is_a_homomorphism_of_algebras() {
        assert_eq!(Dirac::represent(Spacetime::one()), Dirac::one());
        for x in multivectors() {
            for y in multivectors() {
                assert_eq!(
                    Dirac::represent(Spacetime::multiply(x.clone(), y.clone())),
                    Dirac::multiply(Dirac::represent(x.clone()), Dirac::represent(y.clone()))
                );
                assert_eq!(
                    Dirac::represent(Spacetime::add(x.clone(), y.clone())),
                    Dirac::add(Dirac::represent(x.clone()), Dirac::represent(y.clone()))
                );
            }
        }
    }

    #[test]
    fn the_representation_sends_vectors_to_slashed_matrices() {
        for v in vectors() {
            assert_eq!(
                Dirac::represent(Spacetime::vector(v.clone())),
                Dirac::slash(v)
            );
        }
    }

    #[test]
    fn the_trace_of_a_represented_element_is_four_times_its_scalar_part() {
        for x in multivectors() {
            let scalar_part = x.coefficient(&Blade::default());
            assert_eq!(
                Dirac::represent(x).trace(),
                Gaussian::multiply(complex(4, 0), scalar_part)
            );
        }
    }

    #[test]
    fn the_sixteen_blades_are_represented_by_independent_matrices() {
        // tr(\bar{a} b) of the matrices of two blades is zero unless the
        // blades are equal, and then it is +4 or -4.
        let blades: Vec<Blade<Axis>> = (0..16u8)
            .map(|mask| {
                Axis::ALL
                    .into_iter()
                    .enumerate()
                    .filter(|(i, _)| mask >> i & 1 == 1)
                    .map(|(_, axis)| axis)
                    .collect()
            })
            .collect();
        let matrix = |blade: &Blade<Axis>| Dirac::represent(Vector::generator(blade.clone()));
        for a in &blades {
            for b in &blades {
                let trace = Dirac::multiply(Dirac::adjoint(&matrix(a)), matrix(b)).trace();
                if a == b {
                    assert!(trace == complex(4, 0) || trace == complex(-4, 0));
                } else {
                    assert_eq!(trace, complex(0, 0));
                }
            }
        }
    }
}
