use eqn_core::set::Z;

use super::structure::{StructureConstants, SymmetricConstants};
use crate::field::{Field, SquareRoot};
use crate::matrix::square::SquareMatrix;
use crate::number::{ZAdd, ZMul};
use crate::ring::RingElem;
use crate::ring::complex::{Complex, Complexes};

type Integers = (ZAdd, ZMul);

/// The kind of a generalized Gell-Mann matrix.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Kind {
    /// The real symmetric matrix with ones at `(j, k)` and `(k, j)`.
    Symmetric(usize, usize),
    /// The imaginary antisymmetric matrix with `-i` at `(j, k)` and `i` at
    /// `(k, j)`.
    Antisymmetric(usize, usize),
    /// The diagonal matrix with `l` ones, then `-l`, then zeros.
    Diagonal(usize),
}

/// The generalized Gell-Mann matrices `\lambda_a` and the Hermitian
/// generators `T_a = \lambda_a / 2` of `\mathfrak{su}(N)`, over a field `F`
/// that has the square roots they need.
///
/// The `N^2 - 1` matrices are Hermitian and traceless with
/// `\operatorname{tr}(T_a T_b) = \delta_{ab} / 2`, and
/// `[T_a, T_b] = i \sum_c f_{abc} T_c` with `f` real and alternating.
///
/// # Mental model
///
/// The physicist's basis of the same algebra that
/// [`classical`](super::classical) writes in an integral basis: Pauli matrices
/// for `N = 2`, the eight matrices of the strong interaction for `N = 3`. The
/// only difference from the integral basis is the length of the diagonal ones,
/// which are scaled to have the same norm as the rest, and that scale is a
/// square root.
///
/// # Why this shape
///
/// Every matrix is a rational-integer matrix times one scalar of `F`, and
/// every trace and commutator of generators is a product of such scalars
/// with an integer computed in the Gaussian integers. So the structure
/// constants are exact in any field with the roots, and cost three
/// multiplications each in `F`, which matters when `F` is the real
/// algebraic numbers. The constructor returns `None` where the field lacks
/// a root, so a number that is not there is never replaced by an
/// approximation.
///
/// # Examples
///
/// Over the rationals the roots of `N = 2` exist and those of `N = 3` do
/// not:
///
/// ```
/// use eqn_algebra::lie::gell_mann::GellMann;
/// use eqn_algebra::number::{QAdd, QMul};
///
/// type Rationals = (QAdd, QMul);
///
/// assert!(GellMann::<Rationals, 2>::new().is_some());
/// assert!(GellMann::<Rationals, 3>::new().is_none());
/// ```
///
/// # See also
///
/// [`SquareRoot`], and [`StructureConstants`] for the table of `f`.
pub struct GellMann<F: Field, const N: usize> {
    /// The scalar `s_a` with `\lambda_a = s_a B_a` for the integral matrix
    /// `B_a`.
    scales: Vec<RingElem<F>>,
    /// The scalar `t_a = s_a / 2` with `T_a = t_a B_a`.
    generator_scales: Vec<RingElem<F>>,
    kinds: Vec<Kind>,
    integral: Vec<SquareMatrix<Complexes<Integers>, N>>,
}

impl<F: Field, const N: usize> GellMann<F, N>
where
    RingElem<F>: SquareRoot,
{
    /// The generators, or `None` when `F` has no square root of
    /// `2 / (l (l + 1))` for some `1 \le l < N`.
    pub fn new() -> Option<Self> {
        let mut kinds = Vec::new();
        for k in 1..N {
            for j in 0..k {
                kinds.push(Kind::Symmetric(j, k));
                kinds.push(Kind::Antisymmetric(j, k));
            }
            kinds.push(Kind::Diagonal(k));
        }
        let scales = kinds
            .iter()
            .map(|kind| match kind {
                Kind::Diagonal(l) => {
                    let ratio =
                        F::multiply(F::from_usize(2), F::invert(F::from_usize(l * (l + 1))));
                    ratio.square_root()
                }
                _ => Some(F::one()),
            })
            .collect::<Option<Vec<_>>>()?;
        let integral = Self::build_integral(&kinds);
        let generator_scales = scales
            .iter()
            .map(|scale| F::multiply(scale.clone(), F::invert(F::from_usize(2))))
            .collect();
        Some(Self {
            scales,
            generator_scales,
            kinds,
            integral,
        })
    }

    /// The number `N^2 - 1` of generators.
    pub fn dimension(&self) -> usize {
        self.kinds.len()
    }

    /// The matrices `B_a` with `\lambda_a = s_a B_a`: the Gell-Mann matrices
    /// before the diagonal ones are scaled, with entries in the Gaussian
    /// integers.
    pub fn integral_matrices(&self) -> &[SquareMatrix<Complexes<Integers>, N>] {
        &self.integral
    }

    fn build_integral(kinds: &[Kind]) -> Vec<SquareMatrix<Complexes<Integers>, N>> {
        let gaussian = |re: i32, im: i32| Complex::<Integers>::new(Z::from(re), Z::from(im));
        kinds
            .iter()
            .map(|&kind| {
                SquareMatrix::from_fn(|r, c| match kind {
                    Kind::Symmetric(j, k) if (r, c) == (j, k) || (r, c) == (k, j) => gaussian(1, 0),
                    Kind::Antisymmetric(j, k) if (r, c) == (j, k) => gaussian(0, -1),
                    Kind::Antisymmetric(j, k) if (r, c) == (k, j) => gaussian(0, 1),
                    Kind::Diagonal(l) if r == c && r < l => gaussian(1, 0),
                    Kind::Diagonal(l) if r == c && r == l => gaussian(-(l as i32), 0),
                    _ => Complex::zero(),
                })
            })
            .collect()
    }

    /// The image of an integer in `F`.
    fn integer(value: &Z) -> RingElem<F> {
        let value = i64::try_from(value.clone()).expect("an entry of a small matrix");
        let magnitude = F::from_usize(value.unsigned_abs() as usize);
        if value < 0 {
            F::negate(magnitude)
        } else {
            magnitude
        }
    }

    fn scaled(&self, scale: impl Fn(usize) -> RingElem<F>) -> Vec<SquareMatrix<Complexes<F>, N>> {
        self.integral
            .iter()
            .enumerate()
            .map(|(a, matrix)| {
                let scale = scale(a);
                matrix.map(|entry| {
                    Complex::new(
                        F::multiply(scale.clone(), Self::integer(entry.real())),
                        F::multiply(scale.clone(), Self::integer(entry.imaginary())),
                    )
                })
            })
            .collect()
    }

    /// The Gell-Mann matrices `\lambda_a`, in the order of the standard
    /// ones for `N = 3`: the symmetric and antisymmetric matrices of each
    /// new row and column, then the diagonal matrix that row and column
    /// open.
    pub fn lambdas(&self) -> Vec<SquareMatrix<Complexes<F>, N>> {
        self.scaled(|a| self.scales[a].clone())
    }

    /// The Hermitian generators `T_a = \lambda_a / 2`.
    pub fn generators(&self) -> Vec<SquareMatrix<Complexes<F>, N>> {
        self.scaled(|a| self.generator_scales[a].clone())
    }

    /// The product `t_{a_1} \cdots t_{a_k}` of the scales of generators.
    fn scale_of(&self, word: &[usize]) -> RingElem<F> {
        word.iter().fold(F::one(), |product, &a| {
            F::multiply(product, self.generator_scales[a].clone())
        })
    }

    /// The trace `\operatorname{tr}(T_{a_1} \cdots T_{a_k})` of a product of
    /// generators, indices counted from zero.
    ///
    /// # Panics
    ///
    /// If an index is not less than the dimension.
    pub fn trace(&self, word: &[usize]) -> Complex<F> {
        let product = word.iter().fold(SquareMatrix::identity(), |product, &a| {
            product * self.integral[a].clone()
        });
        let (trace, scale) = (product.trace(), self.scale_of(word));
        Complex::new(
            F::multiply(scale.clone(), Self::integer(trace.real())),
            F::multiply(scale, Self::integer(trace.imaginary())),
        )
    }

    /// The structure constants `f_{abc}` of `[T_a, T_b] = i f_{abc} T_c`.
    ///
    /// They are also the structure constants of `\mathfrak{su}(N)` in the
    /// basis of the anti-Hermitian matrices `-i T_a`, so the table is that of
    /// [`MatrixLieAlgebra`](super::classical::MatrixLieAlgebra) up to the
    /// change of basis.
    pub fn structure_constants(&self) -> StructureConstants<F> {
        let integral = &self.integral;
        let d = self.dimension();
        let commutators: Vec<Vec<_>> = (0..d)
            .map(|a| {
                (0..d)
                    .map(|b| {
                        let (ab, ba) = (
                            integral[a].clone() * integral[b].clone(),
                            integral[b].clone() * integral[a].clone(),
                        );
                        ab + (-ba)
                    })
                    .collect()
            })
            .collect();
        StructureConstants::new(d, |a, b, c| {
            // f = 2 \operatorname{Im} \operatorname{tr}([T_a, T_b] T_c)
            let trace = (commutators[a][b].clone() * integral[c].clone()).trace();
            if *trace.imaginary() == Z::from(0) {
                return F::zero();
            }
            F::multiply(
                F::multiply(F::from_usize(2), self.scale_of(&[a, b, c])),
                Self::integer(trace.imaginary()),
            )
        })
    }

    /// The constants `d_{abc}` of `\{T_a, T_b\} = \delta_{ab} / N + \sum_c
    /// d_{abc} T_c`.
    pub fn symmetric_constants(&self) -> SymmetricConstants<F> {
        let integral = &self.integral;
        let d = self.dimension();
        let anticommutators: Vec<Vec<_>> = (0..d)
            .map(|a| {
                (0..d)
                    .map(|b| {
                        integral[a].clone() * integral[b].clone()
                            + integral[b].clone() * integral[a].clone()
                    })
                    .collect()
            })
            .collect();
        SymmetricConstants::new(d, |a, b, c| {
            // d = 2 \operatorname{Re} \operatorname{tr}(\{T_a, T_b\} T_c)
            let trace = (anticommutators[a][b].clone() * integral[c].clone()).trace();
            if *trace.real() == Z::from(0) {
                return F::zero();
            }
            F::multiply(
                F::multiply(F::from_usize(2), self.scale_of(&[a, b, c])),
                Self::integer(trace.real()),
            )
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::number::{Q, QAdd, QMul};
    use crate::ring::SemiRing;

    type Rationals = (QAdd, QMul);

    fn q(text: &str) -> Q {
        text.parse().unwrap()
    }

    #[test]
    fn the_pauli_matrices_are_the_gell_mann_matrices_of_su_two() {
        let lambdas = GellMann::<Rationals, 2>::new().unwrap().lambdas();
        let c = |re: &str, im: &str| Complex::<Rationals>::new(q(re), q(im));

        assert_eq!(
            lambdas[0],
            SquareMatrix::from_rows([[c("0", "0"), c("1", "0")], [c("1", "0"), c("0", "0")]])
        );
        assert_eq!(
            lambdas[1],
            SquareMatrix::from_rows([[c("0", "0"), c("0", "-1")], [c("0", "1"), c("0", "0")]])
        );
        assert_eq!(
            lambdas[2],
            SquareMatrix::from_rows([[c("1", "0"), c("0", "0")], [c("0", "0"), c("-1", "0")]])
        );
    }

    #[test]
    fn the_generators_of_su_two_have_the_structure_constants_of_the_levi_civita_symbol() {
        let su2 = GellMann::<Rationals, 2>::new().unwrap();
        let f = su2.structure_constants();

        assert!(f.is_alternating());
        assert!(f.satisfies_jacobi());
        assert_eq!(f.constant(0, 1, 2), &q("1"));
        assert_eq!(f.constant(1, 2, 0), &q("1"));
        assert_eq!(f.constant(1, 0, 2), &q("-1"));
        assert_eq!(f.constant(0, 0, 2), &q("0"));
    }

    #[test]
    fn the_generators_of_su_two_satisfy_the_anticommutation_relation_with_d_zero() {
        let su2 = GellMann::<Rationals, 2>::new().unwrap();
        let d = su2.symmetric_constants();

        assert!(d.is_symmetric());
        for a in 0..3 {
            for b in 0..3 {
                for c in 0..3 {
                    assert_eq!(d.constant(a, b, c), &q("0"));
                }
            }
        }
    }

    #[test]
    fn traces_of_two_generators_are_one_half_times_the_kronecker_delta() {
        let su2 = GellMann::<Rationals, 2>::new().unwrap();
        for a in 0..3 {
            for b in 0..3 {
                let expected = if a == b { q("1/2") } else { q("0") };
                assert_eq!(su2.trace(&[a, b]), Complex::from_real(expected));
            }
        }
    }

    #[test]
    fn the_generators_match_the_commutator_of_matrices() {
        let su2 = GellMann::<Rationals, 2>::new().unwrap();
        let (generators, f) = (su2.generators(), su2.structure_constants());

        for a in 0..3 {
            for b in 0..3 {
                let commutator = generators[a].clone() * generators[b].clone()
                    + (-(generators[b].clone() * generators[a].clone()));
                let mut expected = SquareMatrix::<Complexes<Rationals>, 2>::zero();
                for (c, generator) in generators.iter().enumerate() {
                    let coefficient = Complex::new(q("0"), f.constant(a, b, c).clone());
                    expected = expected
                        + generator.map(|entry| {
                            <Complexes<Rationals>>::multiply(coefficient.clone(), entry.clone())
                        });
                }
                assert_eq!(commutator, expected);
            }
        }
    }
}
