//! Residuated idempotent semirings and the one-sided linear systems
//! `A \otimes x = b` over them, with the completed max-plus semiring
//! `\mathbb{Z} \cup \{-\infty, +\infty\}` as the instance.

use eqn_core::op::{BinaryOperator, Commutative};
use eqn_core::set::{Set, Z};

use crate::matrix::Matrix;
use crate::ring::{IdempotentSemiRing, RingElem};

/// A commutative idempotent semiring with residuals: for all `a` and `b`
/// there is a greatest `x` with `a \otimes x \le b` in the natural
/// order, written `a \backslash b`. So
///
/// `x \le a \backslash b` exactly when `a \otimes x \le b`.
///
/// The order has binary meets and a greatest element, which the residual
/// of a matrix needs.
pub trait ResiduatedSemiRing: IdempotentSemiRing<Multiplication: Commutative> {
    /// The residual `a \backslash b`.
    fn residual(a: &RingElem<Self>, b: &RingElem<Self>) -> RingElem<Self>;

    /// The greatest lower bound of `a` and `b` in the natural order.
    fn meet(a: RingElem<Self>, b: RingElem<Self>) -> RingElem<Self>;

    /// The greatest element of the natural order.
    fn top() -> RingElem<Self>;
}

impl<S: ResiduatedSemiRing> Matrix<S> {
    /// The vector `A \otimes x`.
    ///
    /// # Panics
    ///
    /// If `x` has a length other than the number of columns.
    pub fn apply(&self, x: &[RingElem<S>]) -> Vec<RingElem<S>> {
        assert_eq!(x.len(), self.col_count(), "one entry of x per column");
        self.rows()
            .iter()
            .map(|row| {
                row.iter()
                    .zip(x)
                    .map(|(a, x)| S::multiply(a.clone(), x.clone()))
                    .fold(S::zero(), S::add)
            })
            .collect()
    }

    /// The principal solution `A \backslash b`: the greatest `x` with
    /// `A \otimes x \le b`, whose entry `j` is the meet over the rows `i`
    /// of `a_{ij} \backslash b_i`.
    ///
    /// # Panics
    ///
    /// If `b` has a length other than the number of rows.
    pub fn residual(&self, b: &[RingElem<S>]) -> Vec<RingElem<S>> {
        assert_eq!(b.len(), self.row_count(), "one entry of b per row");
        (0..self.col_count())
            .map(|j| {
                self.rows()
                    .iter()
                    .zip(b)
                    .map(|(row, b)| S::residual(&row[j], b))
                    .fold(S::top(), S::meet)
            })
            .collect()
    }

    /// The greatest solution of `A \otimes x = b`, which is the principal
    /// solution when that solves the system; `None` when the system has
    /// no solution.
    ///
    /// # Panics
    ///
    /// If `b` has a length other than the number of rows.
    pub fn greatest_solution(&self, b: &[RingElem<S>]) -> Option<Vec<RingElem<S>>> {
        let principal = self.residual(b);
        (self.apply(&principal) == b).then_some(principal)
    }
}

// ================================================================================
// Max-plus
// ================================================================================

/// The integers with a least element `-\infty` and a greatest element
/// `+\infty`, in their order.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ExtendedInteger {
    /// `-\infty`, below every integer.
    NegativeInfinity,
    /// An integer.
    Finite(Z),
    /// `+\infty`, above every integer.
    PositiveInfinity,
}

impl Set for ExtendedInteger {}

/// The integer, or `-oo` and `+oo` for the two infinities.
impl std::fmt::Display for ExtendedInteger {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NegativeInfinity => f.write_str("-oo"),
            Self::Finite(n) => n.fmt(f),
            Self::PositiveInfinity => f.write_str("+oo"),
        }
    }
}

impl ExtendedInteger {
    /// The sum, with `-\infty` absorbing: `-\infty + a = -\infty` for
    /// every `a`, and `+\infty + a = +\infty` for every other `a`.
    fn plus(self, other: Self) -> Self {
        match (self, other) {
            (Self::NegativeInfinity, _) | (_, Self::NegativeInfinity) => Self::NegativeInfinity,
            (Self::PositiveInfinity, _) | (_, Self::PositiveInfinity) => Self::PositiveInfinity,
            (Self::Finite(a), Self::Finite(b)) => Self::Finite(a + b),
        }
    }
}

/// The larger of two extended integers, the addition of the max-plus
/// semiring.
#[derive(BinaryOperator)]
#[operator(domain = ExtendedInteger, symbol = "max", apply = Ord::max, identity = ExtendedInteger::NegativeInfinity, associative, commutative, idempotent)]
pub struct ExtendedIntegerMax;

/// The sum of two extended integers with `-\infty` absorbing, the
/// multiplication of the max-plus semiring.
#[derive(BinaryOperator)]
#[operator(domain = ExtendedInteger, symbol = "+", apply = ExtendedInteger::plus, identity = ExtendedInteger::Finite(Z::ZERO), associative, commutative)]
pub struct ExtendedIntegerPlus;

/// The completed max-plus semiring
/// `(\mathbb{Z} \cup \{\pm\infty\}, \max, +)`.
pub type MaxPlus = (ExtendedIntegerMax, ExtendedIntegerPlus);

/// `a \backslash b = b - a` for integers, extended so that the residual
/// is the greatest `x` with `a + x \le b` in every case.
impl ResiduatedSemiRing for MaxPlus {
    fn residual(a: &ExtendedInteger, b: &ExtendedInteger) -> ExtendedInteger {
        use ExtendedInteger::{Finite, NegativeInfinity, PositiveInfinity};

        match (a, b) {
            (NegativeInfinity, _) | (_, PositiveInfinity) => PositiveInfinity,
            (PositiveInfinity, _) | (_, NegativeInfinity) => NegativeInfinity,
            (Finite(a), Finite(b)) => Finite(b - a),
        }
    }

    fn meet(a: ExtendedInteger, b: ExtendedInteger) -> ExtendedInteger {
        a.min(b)
    }

    fn top() -> ExtendedInteger {
        ExtendedInteger::PositiveInfinity
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ring::SemiRing;

    fn finite(n: i32) -> ExtendedInteger {
        ExtendedInteger::Finite(Z::from(n))
    }

    #[test]
    fn extended_integers_print_the_infinities_as_oo() {
        let printed: Vec<_> = [
            ExtendedInteger::NegativeInfinity,
            finite(-3),
            finite(0),
            ExtendedInteger::PositiveInfinity,
        ]
        .iter()
        .map(ExtendedInteger::to_string)
        .collect();

        assert_eq!(printed, ["-oo", "-3", "0", "+oo"]);
        let matrix =
            Matrix::<MaxPlus>::from_rows(vec![vec![finite(1), ExtendedInteger::NegativeInfinity]]);
        assert_eq!(matrix.to_string(), "[[1, -oo]]");
    }

    fn samples() -> Vec<ExtendedInteger> {
        let mut samples = vec![
            ExtendedInteger::NegativeInfinity,
            ExtendedInteger::PositiveInfinity,
        ];
        samples.extend((-2..=2).map(finite));
        samples
    }

    fn matrix(rows: &[&[ExtendedInteger]]) -> Matrix<MaxPlus> {
        Matrix::from_rows(rows.iter().map(|row| row.to_vec()).collect())
    }

    /// Every vector of length `n` with entries among the samples.
    fn vectors(n: usize) -> Vec<Vec<ExtendedInteger>> {
        (0..n).fold(vec![Vec::new()], |vectors, _| {
            vectors
                .iter()
                .flat_map(|v| {
                    samples().into_iter().map(move |s| {
                        let mut v = v.clone();
                        v.push(s);
                        v
                    })
                })
                .collect()
        })
    }

    #[test]
    fn max_plus_is_a_commutative_idempotent_semiring() {
        for a in samples() {
            assert_eq!(MaxPlus::add(a.clone(), a.clone()), a);
            assert_eq!(MaxPlus::add(a.clone(), MaxPlus::zero()), a);
            assert_eq!(MaxPlus::multiply(a.clone(), MaxPlus::one()), a);
            assert_eq!(
                MaxPlus::multiply(a.clone(), MaxPlus::zero()),
                MaxPlus::zero()
            );
            for b in samples() {
                assert_eq!(
                    MaxPlus::multiply(a.clone(), b.clone()),
                    MaxPlus::multiply(b.clone(), a.clone())
                );
                assert_eq!(MaxPlus::le(&a, &b), a <= b);
                for c in samples() {
                    assert_eq!(
                        MaxPlus::multiply(MaxPlus::multiply(a.clone(), b.clone()), c.clone()),
                        MaxPlus::multiply(a.clone(), MaxPlus::multiply(b.clone(), c.clone()))
                    );
                    assert_eq!(
                        MaxPlus::multiply(a.clone(), MaxPlus::add(b.clone(), c.clone())),
                        MaxPlus::add(
                            MaxPlus::multiply(a.clone(), b.clone()),
                            MaxPlus::multiply(a.clone(), c.clone())
                        )
                    );
                }
            }
        }
    }

    #[test]
    fn an_element_is_below_the_residual_exactly_when_its_product_is_below() {
        for a in samples() {
            for b in samples() {
                let residual = MaxPlus::residual(&a, &b);
                for x in samples() {
                    assert_eq!(
                        MaxPlus::le(&x, &residual),
                        MaxPlus::le(&MaxPlus::multiply(a.clone(), x.clone()), &b),
                        "{a:?} \\ {b:?} against {x:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn the_principal_solution_solves_the_system_whenever_anything_does() {
        let n = ExtendedInteger::NegativeInfinity;
        let systems = [
            matrix(&[&[finite(0), finite(1)], &[finite(2), finite(-1)]]),
            matrix(&[&[finite(1), n.clone()], &[n.clone(), n.clone()]]),
            matrix(&[
                &[finite(0), finite(0)],
                &[finite(1), finite(-2)],
                &[n.clone(), finite(2)],
            ]),
        ];
        for a in systems {
            for b in vectors(a.row_count()) {
                let solutions: Vec<_> = vectors(a.col_count())
                    .into_iter()
                    .filter(|x| a.apply(x) == b)
                    .collect();
                match a.greatest_solution(&b) {
                    Some(greatest) => {
                        assert_eq!(a.apply(&greatest), b);
                        for x in &solutions {
                            assert!(x.iter().zip(&greatest).all(|(x, g)| x <= g));
                        }
                    }
                    None => assert!(solutions.is_empty(), "{a:?} x = {b:?}"),
                }
            }
        }
    }

    #[test]
    fn a_system_with_incompatible_rows_has_no_solution() {
        let a = matrix(&[&[finite(0)], &[finite(0)]]);

        assert_eq!(a.greatest_solution(&[finite(1), finite(2)]), None);
        assert_eq!(
            a.greatest_solution(&[finite(3), finite(3)]),
            Some(vec![finite(3)])
        );
    }
}
