use std::fmt;
use std::marker::PhantomData;
use std::ops::{Add, Neg};

use eqn_algebra::matrix::Matrix;
use eqn_algebra::matrix::square::SquareMatrix;
use eqn_algebra::module::{Module, ModuleElem, ModuleScalar};
use eqn_algebra::ring::complex::{Complex, Complexes};
use eqn_algebra::ring::{CommutativeRing, RingElem, SemiRing};
use eqn_core::op::BinaryOperator;
use eqn_core::print::{Math, ToMath};
use eqn_core::set::Set;

use crate::dirac::DiracMatrix;

/// A Dirac spinor: a column of four components in `R[i]`, on which the
/// matrices of the Dirac algebra act.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq)]
pub struct DiracSpinor<R: CommutativeRing>([Complex<R>; 4]);

impl<R: CommutativeRing> DiracSpinor<R> {
    /// The spinor with the given components, from the top of the column.
    pub fn new(components: [Complex<R>; 4]) -> Self {
        Self(components)
    }

    /// The spinor whose components are all zero.
    pub fn zero() -> Self {
        Self(std::array::from_fn(|_| Complex::zero()))
    }

    /// The spinor with `1` as component `index`, counted from zero, and zero
    /// elsewhere.
    ///
    /// # Panics
    ///
    /// If `index` is not less than four.
    pub fn basis(index: usize) -> Self {
        assert!(index < 4, "a Dirac spinor has four components");
        Self(std::array::from_fn(|i| {
            if i == index {
                Complex::one()
            } else {
                Complex::zero()
            }
        }))
    }

    /// The components, from the top of the column.
    pub fn components(&self) -> &[Complex<R>; 4] {
        &self.0
    }
}

impl<R: CommutativeRing> Set for DiracSpinor<R> {}

impl<R: CommutativeRing> DiracSpinor<R> {
    /// The spinor as a matrix of one column.
    pub fn column(&self) -> Matrix<Complexes<R>> {
        Matrix::from_rows(self.0.iter().map(|c| vec![c.clone()]).collect())
    }
}

/// The column as a matrix is written, one component per row:
/// `[[1], [0], [i], [0]]`.
impl<R: CommutativeRing> fmt::Display for DiracSpinor<R>
where
    RingElem<R>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.column().fmt(f)
    }
}

/// The column, for a printer: in LaTeX a `pmatrix` of one column.
impl<R: CommutativeRing> ToMath for DiracSpinor<R>
where
    RingElem<R>: fmt::Display,
{
    fn to_math(&self) -> Math {
        self.column().to_math()
    }
}

/// The sum, component by component.
impl<R: CommutativeRing> Add for DiracSpinor<R> {
    type Output = Self;

    fn add(self, other: Self) -> Self {
        let [a0, a1, a2, a3] = self.0;
        let [b0, b1, b2, b3] = other.0;
        Self([a0 + b0, a1 + b1, a2 + b2, a3 + b3])
    }
}

/// The additive inverse, component by component.
impl<R: CommutativeRing> Neg for DiracSpinor<R> {
    type Output = Self;

    fn neg(self) -> Self {
        Self(self.0.map(Neg::neg))
    }
}

/// Addition of Dirac spinors.
#[derive(BinaryOperator)]
#[operator(
    domain = DiracSpinor<R>,
    symbol = R::ADD_SYMBOL,
    apply = Add::add,
    identity = DiracSpinor::zero(),
    inverse = Neg::neg,
    inverse_symbol = R::SUB_SYMBOL,
    associative,
    commutative
)]
pub struct DiracSpinorAdd<R: CommutativeRing>(PhantomData<R>);

/// The module of Dirac spinors over `R[i]`, free of rank four, with the
/// action of the Dirac algebra and the invariant pairing
/// `\bar{u} v = u^\dagger \gamma^0 v`.
///
/// # Mental model
///
/// The columns that the gamma matrices multiply: the things a field takes
/// as values, and on which the Dirac equation `(\not{p} - m) u = 0` is
/// written. The pairing `\bar{u} v` is the invariant way to compare two of
/// them. It is not positive: two components count positively and two
/// negatively, according to the sign of `\gamma^0` on them, so it is a
/// bilinear form like the metric of spacetime and not a norm.
///
/// # Why this shape
///
/// Spinors are a module of their own over the complex scalars, and the
/// matrices act on them by [`act`](Self::act), instead of being identified
/// with them. The action and the pairing are tied by one identity,
/// `\bar{u} (m v) = \bar{(\bar{m} u)} v`: the Dirac adjoint of a matrix is
/// its transpose for the pairing.
///
/// # Examples
///
/// A particle at rest solves the Dirac equation, and so does an
/// antiparticle with the opposite sign of the mass:
///
/// ```
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_core::set::Z;
/// use eqn_physics::dirac::DiracAlgebra;
/// use eqn_physics::lorentz::MinkowskiSpace;
/// use eqn_physics::spinor::{DiracSpinor, DiracSpinors};
///
/// type Integers = (ZAdd, ZMul);
///
/// let rest = MinkowskiSpace::<Integers>::vector([2, 0, 0, 0].map(Z::from));
/// let slashed = DiracAlgebra::<Integers>::slash_of_real(rest);
///
/// let particle = DiracSpinor::<Integers>::basis(0);
/// let antiparticle = DiracSpinor::<Integers>::basis(2);
///
/// // (\not{p} - m) u = 0 and (\not{p} + m) v = 0, for m = 2.
/// let twice = |u: &DiracSpinor<Integers>| u.clone() + u.clone();
/// assert_eq!(DiracSpinors::act(&slashed, &particle), twice(&particle));
/// assert_eq!(
///     DiracSpinors::act(&slashed, &antiparticle),
///     -twice(&antiparticle)
/// );
/// ```
///
/// The pairing is positive on the particle at rest, negative on the
/// antiparticle, and zero between them:
///
/// ```
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_algebra::ring::complex::Complex;
/// use eqn_core::set::Z;
/// use eqn_physics::spinor::{DiracSpinor, DiracSpinors};
///
/// type Integers = (ZAdd, ZMul);
///
/// let (u, v) = (
///     DiracSpinor::<Integers>::basis(0),
///     DiracSpinor::<Integers>::basis(2),
/// );
/// assert_eq!(
///     DiracSpinors::pairing(&u, &u),
///     Complex::new(Z::from(1), Z::from(0))
/// );
/// assert_eq!(
///     DiracSpinors::pairing(&v, &v),
///     Complex::new(Z::from(-1), Z::from(0))
/// );
/// assert_eq!(
///     DiracSpinors::pairing(&u, &v),
///     Complex::new(Z::from(0), Z::from(0))
/// );
/// ```
///
/// # See also
///
/// [`DiracAlgebra`](crate::dirac::DiracAlgebra) is the algebra that acts,
/// and [`DiracSpinor`] is an element.
pub struct DiracSpinors<R: CommutativeRing>(PhantomData<R>);

impl<R: CommutativeRing> DiracSpinors<R> {
    /// The spinor `m u`.
    pub fn act(m: &DiracMatrix<R>, u: &DiracSpinor<R>) -> DiracSpinor<R> {
        DiracSpinor(m.apply(&u.0))
    }

    /// The pairing `\bar{u} v = u^\dagger \gamma^0 v`:
    /// `\bar{u}_0 v_0 + \bar{u}_1 v_1 - \bar{u}_2 v_2 - \bar{u}_3 v_3` with
    /// the bars on components for conjugation.
    ///
    /// It is linear in `v`, conjugate linear in `u`, and
    /// `\bar{u} (m v) = \bar{(\bar{m} u)} v` for the Dirac adjoint
    /// `\bar{m}` of a matrix.
    pub fn pairing(u: &DiracSpinor<R>, v: &DiracSpinor<R>) -> Complex<R> {
        u.0.iter()
            .zip(&v.0)
            .enumerate()
            .map(|(i, (a, b))| {
                let term = a.clone().conjugate() * b.clone();
                if i < 2 { term } else { -term }
            })
            .fold(Complex::zero(), Add::add)
    }

    /// The matrix `u \bar{v}`, which sends `w` to `(\bar{v} w) u`.
    pub fn outer(u: &DiracSpinor<R>, v: &DiracSpinor<R>) -> DiracMatrix<R> {
        SquareMatrix::from_rows(std::array::from_fn(|i| {
            std::array::from_fn(|j| {
                let entry = u.0[i].clone() * v.0[j].clone().conjugate();
                if j < 2 { entry } else { -entry }
            })
        }))
    }
}

impl<R: CommutativeRing> Module for DiracSpinors<R> {
    type Scalars = Complexes<R>;
    type Domain = DiracSpinor<R>;
    type Addition = DiracSpinorAdd<R>;

    fn scale(scalar: ModuleScalar<Self>, value: ModuleElem<Self>) -> ModuleElem<Self> {
        DiracSpinor(
            value
                .0
                .map(|component| Complexes::<R>::multiply(scalar.clone(), component)),
        )
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::algebra::Algebra;
    use eqn_algebra::number::{ZAdd, ZMul};
    use eqn_algebra::ring::Ring;
    use eqn_core::set::Z;

    use super::*;
    use crate::dirac::DiracAlgebra;
    use crate::lorentz::{Axis, MinkowskiSpace};

    type Integers = (ZAdd, ZMul);
    type Gaussian = Complexes<Integers>;
    type Dirac = DiracAlgebra<Integers>;
    type Spinors = DiracSpinors<Integers>;
    type Spinor = DiracSpinor<Integers>;

    fn complex(real: i32, imaginary: i32) -> Complex<Integers> {
        Complex::new(Z::from(real), Z::from(imaginary))
    }

    fn spinor(components: [(i32, i32); 4]) -> Spinor {
        DiracSpinor::new(components.map(|(a, b)| complex(a, b)))
    }

    fn spinors() -> Vec<Spinor> {
        vec![
            DiracSpinor::basis(0),
            DiracSpinor::basis(3),
            spinor([(1, 2), (0, -1), (3, 0), (-2, 5)]),
            spinor([(0, 1), (4, 4), (-1, -3), (2, 0)]),
        ]
    }

    fn matrices() -> Vec<DiracMatrix<Integers>> {
        vec![
            Dirac::gamma(Axis::Y),
            Dirac::gamma5(),
            Dirac::add(
                Dirac::multiply(Dirac::gamma(Axis::T), Dirac::gamma(Axis::Z)),
                Dirac::from_scalar(complex(2, -3)),
            ),
        ]
    }

    fn add(u: &Spinor, v: &Spinor) -> Spinor {
        DiracSpinorAdd::<Integers>::apply(u.clone(), v.clone())
    }

    /// `\slashed{p} + c` for a real momentum `p` and an integer `c`.
    fn slash_plus(p: [i32; 4], c: i32) -> DiracMatrix<Integers> {
        Dirac::add(
            Dirac::slash_of_real(MinkowskiSpace::<Integers>::vector(p.map(Z::from))),
            Dirac::from_scalar(complex(c, 0)),
        )
    }

    #[test]
    fn spinors_satisfy_the_module_laws() {
        let (r, s) = (complex(2, -1), complex(0, 3));
        for u in spinors() {
            assert_eq!(add(&u, &Spinor::zero()), u);
            assert_eq!(add(&u, &-u.clone()), Spinor::zero());
            assert_eq!(Spinors::scale(Gaussian::one(), u.clone()), u);
            assert_eq!(
                Spinors::scale(Gaussian::multiply(r.clone(), s.clone()), u.clone()),
                Spinors::scale(r.clone(), Spinors::scale(s.clone(), u.clone()))
            );
            assert_eq!(
                Spinors::scale(Gaussian::add(r.clone(), s.clone()), u.clone()),
                add(
                    &Spinors::scale(r.clone(), u.clone()),
                    &Spinors::scale(s.clone(), u.clone())
                )
            );
            for v in spinors() {
                assert_eq!(add(&u, &v), add(&v, &u));
                assert_eq!(
                    Spinors::scale(r.clone(), add(&u, &v)),
                    add(
                        &Spinors::scale(r.clone(), u.clone()),
                        &Spinors::scale(r.clone(), v.clone())
                    )
                );
            }
        }
    }

    #[test]
    fn the_dirac_algebra_acts_linearly_and_compatibly_with_products() {
        for u in spinors() {
            assert_eq!(Spinors::act(&Dirac::one(), &u), u);
            for a in matrices() {
                for b in matrices() {
                    assert_eq!(
                        Spinors::act(&Dirac::multiply(a.clone(), b.clone()), &u),
                        Spinors::act(&a, &Spinors::act(&b, &u))
                    );
                    assert_eq!(
                        Spinors::act(&Dirac::add(a.clone(), b.clone()), &u),
                        add(&Spinors::act(&a, &u), &Spinors::act(&b, &u))
                    );
                }
                for v in spinors() {
                    assert_eq!(
                        Spinors::act(&a, &add(&u, &v)),
                        add(&Spinors::act(&a, &u), &Spinors::act(&a, &v))
                    );
                }
            }
        }
    }

    #[test]
    fn the_pairing_is_sesquilinear_and_hermitian() {
        let r = complex(2, -1);
        for u in spinors() {
            for v in spinors() {
                let pairing = Spinors::pairing(&u, &v);
                assert_eq!(Spinors::pairing(&v, &u), pairing.clone().conjugate());
                assert_eq!(
                    Spinors::pairing(&u, &Spinors::scale(r.clone(), v.clone())),
                    Gaussian::multiply(r.clone(), pairing.clone())
                );
                assert_eq!(
                    Spinors::pairing(&Spinors::scale(r.clone(), u.clone()), &v),
                    Gaussian::multiply(r.clone().conjugate(), pairing)
                );
            }
            assert_eq!(Spinors::pairing(&u, &u).imaginary(), &Z::ZERO);
        }
    }

    #[test]
    fn the_dirac_adjoint_of_a_matrix_is_its_adjoint_for_the_pairing() {
        for m in matrices() {
            for u in spinors() {
                for v in spinors() {
                    assert_eq!(
                        Spinors::pairing(&u, &Spinors::act(&m, &v)),
                        Spinors::pairing(&Spinors::act(&Dirac::adjoint(&m), &u), &v)
                    );
                }
            }
        }
    }

    #[test]
    fn the_outer_product_sends_a_spinor_to_its_pairing_times_the_left_factor() {
        for u in spinors() {
            for v in spinors() {
                let outer = Spinors::outer(&u, &v);
                assert_eq!(outer.trace(), Spinors::pairing(&v, &u));
                for w in spinors() {
                    assert_eq!(
                        Spinors::act(&outer, &w),
                        Spinors::scale(Spinors::pairing(&v, &w), u.clone())
                    );
                }
            }
        }
    }

    #[test]
    fn spinors_at_rest_solve_the_dirac_equation() {
        let m = 3;
        for s in 0..2 {
            let particle = Spinor::basis(s);
            let antiparticle = Spinor::basis(s + 2);
            assert_eq!(
                Spinors::act(&slash_plus([m, 0, 0, 0], -m), &particle),
                Spinor::zero()
            );
            assert_eq!(
                Spinors::act(&slash_plus([m, 0, 0, 0], m), &antiparticle),
                Spinor::zero()
            );
            assert_eq!(Spinors::pairing(&particle, &particle), complex(1, 0));
            assert_eq!(
                Spinors::pairing(&antiparticle, &antiparticle),
                complex(-1, 0)
            );
            assert_eq!(Spinors::pairing(&particle, &antiparticle), complex(0, 0));
        }
    }

    #[test]
    fn the_spin_sums_at_rest_are_the_energy_projectors() {
        let spin_sum = |indices: [usize; 2]| {
            indices
                .map(|i| Spinors::outer(&Spinor::basis(i), &Spinor::basis(i)))
                .into_iter()
                .fold(Dirac::zero(), Dirac::add)
        };
        let twice = |matrix: DiracMatrix<Integers>| Dirac::add(matrix.clone(), matrix);
        assert_eq!(twice(spin_sum([0, 1])), slash_plus([1, 0, 0, 0], 1));
        assert_eq!(twice(spin_sum([2, 3])), slash_plus([1, 0, 0, 0], -1));
    }

    #[test]
    fn on_shell_momenta_give_solutions_of_the_dirac_equation() {
        // p = (5, 0, 3, 0) has p^2 = 16 = m^2 for m = 4.
        let (p, m) = ([5, 0, 3, 0], 4);
        assert_eq!(
            Dirac::multiply(slash_plus(p, -m), slash_plus(p, m)),
            Dirac::zero()
        );
        for s in 0..4 {
            let u = Spinors::act(&slash_plus(p, m), &Spinor::basis(s));
            let v = Spinors::act(&slash_plus(p, -m), &Spinor::basis(s));
            assert_ne!(u, Spinor::zero());
            assert_eq!(Spinors::act(&slash_plus(p, -m), &u), Spinor::zero());
            assert_eq!(Spinors::act(&slash_plus(p, m), &v), Spinor::zero());
        }
    }

    #[test]
    fn the_vector_current_of_a_solution_is_conserved_in_momentum_space() {
        // \bar{u}(p) \slashed{q} u(p) = 0 for q = p - p = 0 is trivial, so
        // take two solutions of the same mass: \bar{u}(p') (\slashed{p'} -
        // \slashed{p}) u(p) = (m - m) \bar{u}(p') u(p) = 0.
        let (p, q, m) = ([5, 0, 3, 0], [5, 3, 0, 0], 4);
        let difference = Dirac::add(slash_plus(q, 0), Dirac::negate(slash_plus(p, 0)));
        for r in 0..4 {
            for s in 0..4 {
                let u = Spinors::act(&slash_plus(p, m), &Spinor::basis(s));
                let w = Spinors::act(&slash_plus(q, m), &Spinor::basis(r));
                assert_eq!(
                    Spinors::pairing(&w, &Spinors::act(&difference, &u)),
                    complex(0, 0)
                );
            }
        }
    }

    #[test]
    fn spinors_and_dirac_matrices_are_written_as_matrices() {
        let u = spinor([(1, 0), (0, 0), (0, -1), (2, 3)]);
        assert_eq!(u.to_string(), "[[1], [0], [-i], [2 + 3*i]]");
        assert_eq!(
            u.latex().to_string(),
            "\\begin{pmatrix} 1 \\\\ 0 \\\\ -i \\\\ 2 + 3 i \\end{pmatrix}"
        );
        assert_eq!(
            Dirac::gamma(Axis::Y).to_string(),
            "[[0, 0, 0, -i], [0, 0, i, 0], [0, i, 0, 0], [-i, 0, 0, 0]]"
        );
        assert_eq!(
            Dirac::gamma(Axis::T).latex().to_string(),
            "\\begin{pmatrix} 1 & 0 & 0 & 0 \\\\ 0 & 1 & 0 & 0 \\\\ 0 & 0 & -1 & 0 \\\\ 0 & 0 & 0 & -1 \\end{pmatrix}"
        );
    }
}
