use crate::ring::{CommutativeRing, RingElem};

/// The structure constants `f_{ab}^c` of a Lie algebra of finite rank in a
/// basis `e_1, \dots, e_d`, defined by `[e_a, e_b] = \sum_c f_{ab}^c e_c`.
///
/// # Mental model
///
/// The multiplication table of the algebra. A bracket is bilinear, so the
/// brackets of the basis elements say what every bracket is, and the table
/// is the whole algebra once a basis is fixed.
///
/// # Why this shape
///
/// The table holds elements of the scalar ring, so one table serves every
/// way of writing the algebra: matrices, vector fields, or nothing at all.
/// What it asks of the scalars is commutativity, because the Jacobi
/// identity is a polynomial identity in the constants and `d^4` of its
/// instances are checked by [`satisfies_jacobi`](Self::satisfies_jacobi).
///
/// # Examples
///
/// The cross product of `\mathbb{Z}^3` as a Lie algebra, with
/// `[e_1, e_2] = e_3` and its cyclic permutations:
///
/// ```
/// use eqn_algebra::lie::structure::StructureConstants;
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_core::set::Z;
///
/// let cross = StructureConstants::<(ZAdd, ZMul)>::new(3, |a, b, c| match (a, b, c) {
///     (0, 1, 2) | (1, 2, 0) | (2, 0, 1) => Z::from(1),
///     (1, 0, 2) | (2, 1, 0) | (0, 2, 1) => Z::from(-1),
///     _ => Z::from(0),
/// });
///
/// assert!(cross.is_alternating());
/// assert!(cross.satisfies_jacobi());
///
/// let x = [1, 0, 0].map(Z::from);
/// let y = [0, 1, 0].map(Z::from);
/// assert_eq!(cross.bracket(&x, &y), [0, 0, 1].map(Z::from).to_vec());
/// ```
///
/// # See also
///
/// [`MatrixLieAlgebra::structure_constants`](super::classical::MatrixLieAlgebra::structure_constants)
/// for the table of a classical algebra.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq; RingElem<R>)]
pub struct StructureConstants<R: CommutativeRing> {
    dimension: usize,
    constants: Vec<RingElem<R>>,
}

impl<R: CommutativeRing> StructureConstants<R> {
    /// The table of rank `dimension` whose constant `f_{ab}^c` is
    /// `constant(a, b, c)`.
    pub fn new(dimension: usize, constant: impl Fn(usize, usize, usize) -> RingElem<R>) -> Self {
        let mut constants = Vec::with_capacity(dimension.pow(3));
        for a in 0..dimension {
            for b in 0..dimension {
                for c in 0..dimension {
                    constants.push(constant(a, b, c));
                }
            }
        }
        Self {
            dimension,
            constants,
        }
    }

    /// The rank `d` of the algebra.
    pub fn dimension(&self) -> usize {
        self.dimension
    }

    /// The constant `f_{ab}^c`, with the indices counted from zero.
    ///
    /// # Panics
    ///
    /// If an index is not less than the dimension.
    pub fn constant(&self, a: usize, b: usize, c: usize) -> &RingElem<R> {
        assert!(
            a < self.dimension && b < self.dimension && c < self.dimension,
            "the indices of a constant are below the dimension"
        );
        &self.constants[(a * self.dimension + b) * self.dimension + c]
    }

    /// The coordinates of the bracket `[x, y]` of two elements given by their
    /// coordinates.
    ///
    /// # Panics
    ///
    /// If a vector does not have as many coordinates as the dimension.
    pub fn bracket(&self, x: &[RingElem<R>], y: &[RingElem<R>]) -> Vec<RingElem<R>> {
        assert!(
            x.len() == self.dimension && y.len() == self.dimension,
            "an element has one coordinate for each basis element"
        );
        (0..self.dimension)
            .map(|c| {
                let mut sum = R::zero();
                for (a, xa) in x.iter().enumerate() {
                    for (b, yb) in y.iter().enumerate() {
                        let term = R::multiply(
                            R::multiply(xa.clone(), yb.clone()),
                            self.constant(a, b, c).clone(),
                        );
                        sum = R::add(sum, term);
                    }
                }
                sum
            })
            .collect()
    }

    /// Whether `[e_a, e_a] = 0` and `[e_a, e_b] = -[e_b, e_a]` for the basis
    /// elements, the alternation of the bracket on the basis.
    pub fn is_alternating(&self) -> bool {
        (0..self.dimension).all(|a| {
            (0..self.dimension).all(|b| {
                (0..self.dimension).all(|c| {
                    let sum = R::add(
                        self.constant(a, b, c).clone(),
                        self.constant(b, a, c).clone(),
                    );
                    sum == R::zero() && (a != b || *self.constant(a, b, c) == R::zero())
                })
            })
        })
    }

    /// Whether `[e_a, [e_b, e_c]] + [e_b, [e_c, e_a]] + [e_c, [e_a, e_b]]`
    /// vanishes for every triple of basis elements, which by trilinearity is
    /// the Jacobi identity.
    pub fn satisfies_jacobi(&self) -> bool {
        let basis = |index: usize| -> Vec<RingElem<R>> {
            (0..self.dimension)
                .map(|c| if c == index { R::one() } else { R::zero() })
                .collect()
        };
        (0..self.dimension).all(|a| {
            (0..self.dimension).all(|b| {
                (0..self.dimension).all(|c| {
                    let (x, y, z) = (basis(a), basis(b), basis(c));
                    let terms = [
                        self.bracket(&x, &self.bracket(&y, &z)),
                        self.bracket(&y, &self.bracket(&z, &x)),
                        self.bracket(&z, &self.bracket(&x, &y)),
                    ];
                    (0..self.dimension).all(|k| {
                        let sum = terms
                            .iter()
                            .fold(R::zero(), |sum, term| R::add(sum, term[k].clone()));
                        sum == R::zero()
                    })
                })
            })
        })
    }

    /// The Killing form `\kappa(e_a, e_b) = \operatorname{tr}(\operatorname{ad}
    /// e_a \operatorname{ad} e_b) = \sum_{c, k} f_{ac}^k f_{bk}^c`, as the
    /// matrix of its values on the basis.
    pub fn killing_form(&self) -> Vec<Vec<RingElem<R>>> {
        (0..self.dimension)
            .map(|a| {
                (0..self.dimension)
                    .map(|b| {
                        let mut sum = R::zero();
                        for c in 0..self.dimension {
                            for k in 0..self.dimension {
                                let term = R::multiply(
                                    self.constant(a, c, k).clone(),
                                    self.constant(b, k, c).clone(),
                                );
                                sum = R::add(sum, term);
                            }
                        }
                        sum
                    })
                    .collect()
            })
            .collect()
    }
}

/// Constants `d_{abc}` that are symmetric in all three indices, such as those
/// of the anticommutator of the generators of `\mathfrak{su}(N)`:
/// `\{T_a, T_b\} = \delta_{ab} / N + \sum_c d_{abc} T_c`.
///
/// # See also
///
/// [`StructureConstants`] for the alternating constants of the bracket, and
/// [`GellMann::symmetric_constants`](super::gell_mann::GellMann::symmetric_constants).
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq; RingElem<R>)]
pub struct SymmetricConstants<R: CommutativeRing> {
    dimension: usize,
    constants: Vec<RingElem<R>>,
}

impl<R: CommutativeRing> SymmetricConstants<R> {
    /// The table of rank `dimension` whose constant `d_{abc}` is
    /// `constant(a, b, c)`.
    pub fn new(dimension: usize, constant: impl Fn(usize, usize, usize) -> RingElem<R>) -> Self {
        let mut constants = Vec::with_capacity(dimension.pow(3));
        for a in 0..dimension {
            for b in 0..dimension {
                for c in 0..dimension {
                    constants.push(constant(a, b, c));
                }
            }
        }
        Self {
            dimension,
            constants,
        }
    }

    /// The rank `d`.
    pub fn dimension(&self) -> usize {
        self.dimension
    }

    /// The constant `d_{abc}`, with the indices counted from zero.
    ///
    /// # Panics
    ///
    /// If an index is not less than the dimension.
    pub fn constant(&self, a: usize, b: usize, c: usize) -> &RingElem<R> {
        assert!(
            a < self.dimension && b < self.dimension && c < self.dimension,
            "the indices of a constant are below the dimension"
        );
        &self.constants[(a * self.dimension + b) * self.dimension + c]
    }

    /// Whether the constant is unchanged by every permutation of its indices.
    pub fn is_symmetric(&self) -> bool {
        (0..self.dimension).all(|a| {
            (0..self.dimension).all(|b| {
                (0..self.dimension).all(|c| {
                    let value = self.constant(a, b, c);
                    value == self.constant(b, a, c) && value == self.constant(a, c, b)
                })
            })
        })
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::set::Z;

    use super::*;
    use crate::number::{ZAdd, ZMul};

    type Integers = (ZAdd, ZMul);

    /// The Levi-Civita symbol of three indices below three.
    fn levi_civita(a: usize, b: usize, c: usize) -> Z {
        match (a, b, c) {
            (0, 1, 2) | (1, 2, 0) | (2, 0, 1) => Z::from(1),
            (0, 2, 1) | (2, 1, 0) | (1, 0, 2) => Z::from(-1),
            _ => Z::from(0),
        }
    }

    #[test]
    fn the_cross_product_table_is_alternating_and_satisfies_the_jacobi_identity() {
        let cross = StructureConstants::<Integers>::new(3, levi_civita);
        assert!(cross.is_alternating());
        assert!(cross.satisfies_jacobi());
    }

    #[test]
    fn a_table_that_is_not_alternating_is_detected() {
        let table = StructureConstants::<Integers>::new(2, |a, b, c| {
            if (a, b, c) == (0, 1, 0) {
                Z::from(1)
            } else {
                Z::from(0)
            }
        });
        assert!(!table.is_alternating());
    }

    #[test]
    fn a_table_that_breaks_the_jacobi_identity_is_detected() {
        // [e_0, e_1] = e_1, [e_1, e_2] = e_0 and no other brackets.
        let table = StructureConstants::<Integers>::new(3, |a, b, c| match (a, b, c) {
            (0, 1, 1) | (1, 2, 0) => Z::from(1),
            (1, 0, 1) => Z::from(-1),
            (2, 1, 0) => Z::from(-1),
            _ => Z::from(0),
        });
        assert!(table.is_alternating());
        assert!(!table.satisfies_jacobi());
    }

    #[test]
    fn the_bracket_of_coordinates_is_the_cross_product() {
        let cross = StructureConstants::<Integers>::new(3, levi_civita);
        let x = [1, 2, 3].map(Z::from);
        let y = [-4, 0, 5].map(Z::from);
        assert_eq!(cross.bracket(&x, &y), [10, -17, 8].map(Z::from).to_vec());
    }

    #[test]
    fn the_killing_form_of_the_cross_product_is_minus_two_times_the_identity() {
        let cross = StructureConstants::<Integers>::new(3, levi_civita);
        let form = cross.killing_form();
        for (a, row) in form.iter().enumerate() {
            for (b, value) in row.iter().enumerate() {
                let expected = if a == b { -2 } else { 0 };
                assert_eq!(value, &Z::from(expected));
            }
        }
    }
}
