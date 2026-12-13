//! Wang's EEZ algorithm: a square-free polynomial in `x` and `y_1, ...,
//! y_k` is factored at a point `y = a`, and the factors are lifted one
//! symbol at a time by Hensel lifting, each step solving a multivariate
//! diophantine equation. Every factor is given the leading coefficient in
//! `x` of the whole polynomial, so the lifting is determined, and the true
//! factors are the primitive parts of the lifted ones.
//!
//! See Geddes, Czapor and Labahn, Algorithms for Computer Algebra,
//! Algorithms 6.2 to 6.4.

use eqn_algebra::ring::RingElem;
use eqn_algebra::ring::domain::{GcdDomain, IntegralDomain, UniqueFactorizationDomain};
use eqn_core::symbol::Symbol;

use super::super::FactorableField;
use crate::univariate::{Univariate, UnivariateRing};
use crate::{Polynomial, PolynomialRing};

impl<F: FactorableField> Polynomial<F> {
    /// The irreducible factors of a square-free polynomial in `x` and
    /// `others` that is primitive and separable in `x`, or `None` when no
    /// tried point is good or the point's factorization does not lift,
    /// which happens when the image splits further than the polynomial.
    pub(super) fn eez_split(
        &self,
        x: &Symbol<F::Domain>,
        others: &[Symbol<F::Domain>],
    ) -> Option<Vec<Self>> {
        let degree = self.degree_in(x);
        let leading = self.clone().in_symbol(x).leading().cloned()?;
        let (point, images) = Self::points(others.len())
            .filter_map(|point| {
                let at = |p: &Self| p.clone().evaluated(others, &point);
                if at(&leading) == Self::zero() {
                    return None;
                }
                let image = at(self).in_symbol(x).map_coefficients::<F>(|c| c.constant);
                let separable =
                    UnivariateRing::gcd(image.clone(), image.clone().derive()).degree() == Some(0);
                (image.degree() == Some(degree) && separable).then(|| {
                    let factors: Vec<_> = UnivariateRing::factor(image)
                        .factors
                        .into_iter()
                        .map(|(u, _)| u)
                        .collect();
                    (point, factors)
                })
            })
            .take(Self::GOOD_POINTS)
            .min_by_key(|(_, factors)| factors.len())?;
        if images.len() == 1 {
            return Some(vec![self.clone()]);
        }

        let shift = |p: Self, sign: bool| {
            others.iter().zip(&point).fold(p, |p, (y, a)| {
                let a = if sign {
                    a.clone()
                } else {
                    F::negate(a.clone())
                };
                p.substitute(y, Self::from(y.clone()) + Self::constant(a))
            })
        };
        let leading = shift(leading, true);
        let scale = (1..images.len()).fold(Self::one(), |acc, _| acc * leading.clone());
        let target = scale * shift(self.clone(), true);
        let at_zero = leading
            .clone()
            .evaluated(others, &vec![F::zero(); others.len()]);
        let factors = images
            .into_iter()
            .map(|u| at_zero.clone() * Self::from_symbol(u.map_coefficients(Self::constant), x))
            .collect();

        let lifting = Lifting {
            x: x.clone(),
            symbols: others.to_vec(),
            bound: others
                .iter()
                .map(|y| target.degree_in(y))
                .max()
                .unwrap_or(0),
        };
        let lifted = lifting.lift(target, factors, &leading)?;
        let factors: Vec<_> = lifted
            .into_iter()
            .map(|u| {
                let primitive = Self::from_symbol(u.in_symbol(x).primitive_part(), x);
                PolynomialRing::normalize(shift(primitive, false))
            })
            .collect();
        let product = factors.iter().fold(Self::one(), |acc, q| acc * q.clone());
        (product == PolynomialRing::normalize(self.clone())).then_some(factors)
    }

    /// The number of good points whose factor counts are compared.
    const GOOD_POINTS: usize = 3;

    /// Points of `F^k` with small coordinates, zero most often since it
    /// keeps the shifted polynomial sparse.
    fn points(k: usize) -> impl Iterator<Item = Vec<RingElem<F>>> {
        let values: Vec<_> = (0..8)
            .flat_map(|i| [F::from_usize(i), F::negate(F::from_usize(i))])
            .collect();
        (0..64u64).map(move |n| {
            (0..k)
                .map(|i| {
                    let digit = (n.wrapping_mul(0x9e37_79b9) >> (3 * i)) % 16;
                    let digit = if n < 4 { n * u64::from(i == 0) } else { digit };
                    values[usize::try_from(digit).expect("small")].clone()
                })
                .collect()
        })
    }

    /// The image under `y_i \mapsto a_i`.
    fn evaluated(self, symbols: &[Symbol<F::Domain>], point: &[RingElem<F>]) -> Self {
        symbols
            .iter()
            .zip(point)
            .fold(self, |p, (y, a)| p.substitute(y, Self::constant(a.clone())))
    }

    /// The coefficient of `y^m`.
    fn coefficient_of(&self, y: &Symbol<F::Domain>, m: usize) -> Self {
        self.clone()
            .in_symbol(y)
            .coefficients()
            .get(m)
            .cloned()
            .unwrap_or_else(Self::zero)
    }

    fn power(y: &Symbol<F::Domain>, m: usize) -> Self {
        (0..m).fold(Self::one(), |acc, _| acc * Self::from(y.clone()))
    }
}

/// Hensel lifting in `x` over the symbols `y_1, ..., y_k`, in coordinates
/// where the point is the origin, modulo the `(bound + 1)`-th power of the
/// ideal `(y_1, ..., y_k)`.
struct Lifting<F: FactorableField> {
    x: Symbol<F::Domain>,
    symbols: Vec<Symbol<F::Domain>>,
    bound: usize,
}

impl<F: FactorableField> Lifting<F> {
    /// Factors `U_i` with `\prod_i U_i = target`, each with leading
    /// coefficient `leading` in `x` and `U_i \equiv` the `i`-th of `factors`
    /// at the origin, lifting in `y_1`, then `y_2`, and so on; `None` when
    /// no such factors exist.
    fn lift(
        &self,
        target: Polynomial<F>,
        mut factors: Vec<Polynomial<F>>,
        leading: &Polynomial<F>,
    ) -> Option<Vec<Polynomial<F>>> {
        let k = self.symbols.len();
        let mut images = vec![target];
        for y in self.symbols.iter().rev() {
            let image = images.last().expect("nonempty").clone();
            images.push(image.substitute(y, Polynomial::zero()));
        }
        images.reverse();

        for j in 1..=k {
            let y = &self.symbols[j - 1];
            let target = &images[j];
            let previous = factors.clone();
            let leading_j = self.symbols[j..]
                .iter()
                .fold(leading.clone(), |p, z| p.substitute(z, Polynomial::zero()));
            factors = factors
                .into_iter()
                .map(|u| self.with_leading(u, &leading_j))
                .collect();
            let mut error = target.clone() + -Self::product(&factors);
            for m in 1..=target.degree_in(y) {
                if error == Polynomial::zero() {
                    break;
                }
                let c = error.coefficient_of(y, m);
                if c == Polynomial::zero() {
                    continue;
                }
                let corrections = self.diophantine(&previous, c, j - 1)?;
                let power = Polynomial::power(y, m);
                factors = factors
                    .into_iter()
                    .zip(corrections)
                    .map(|(u, d)| u + d * power.clone())
                    .collect();
                error = target.clone() + -Self::product(&factors);
            }
            if error != Polynomial::zero() {
                return None;
            }
        }
        Some(factors)
    }

    /// `\sigma_i` with `\sum_i \sigma_i \prod_{j \ne i} a_j = c` modulo the
    /// `(bound + 1)`-th power of `(y_1, ..., y_v)` and `\deg_x \sigma_i <
    /// \deg_x a_i`, for `a_i` pairwise coprime at the origin, in `x` and the
    /// first `v` symbols; `None` when there is none.
    fn diophantine(
        &self,
        a: &[Polynomial<F>],
        c: Polynomial<F>,
        v: usize,
    ) -> Option<Vec<Polynomial<F>>> {
        let Some(y) = v.checked_sub(1).map(|i| &self.symbols[i]) else {
            return self.univariate_diophantine(a, c);
        };
        let at_zero: Vec<_> = a
            .iter()
            .map(|p| p.clone().substitute(y, Polynomial::zero()))
            .collect();
        let mut sigma =
            self.diophantine(&at_zero, c.clone().substitute(y, Polynomial::zero()), v - 1)?;
        let cofactors = Self::cofactors::<PolynomialRing<F>>(a);
        let combination = |sigma: &[Polynomial<F>]| {
            sigma
                .iter()
                .zip(&cofactors)
                .fold(Polynomial::zero(), |acc, (s, b)| {
                    acc + s.clone() * b.clone()
                })
        };
        let mut error = self.truncated(c.clone() + -combination(&sigma), v);
        for m in 1..=self.bound {
            if error == Polynomial::zero() {
                break;
            }
            let cm = error.coefficient_of(y, m);
            if cm == Polynomial::zero() {
                continue;
            }
            let power = Polynomial::power(y, m);
            let delta: Vec<_> = self
                .diophantine(&at_zero, cm, v - 1)?
                .into_iter()
                .map(|d| d * power.clone())
                .collect();
            error = self.truncated(error + -combination(&delta), v);
            sigma = sigma.into_iter().zip(delta).map(|(s, d)| s + d).collect();
        }
        Some(sigma.into_iter().map(|s| self.truncated(s, v)).collect())
    }

    /// The diophantine equation in `x` alone: `\sigma_i = c b_i^{-1} \bmod
    /// a_i` with `b_i = \prod_{j \ne i} a_j`, checked to sum to `c`.
    fn univariate_diophantine(
        &self,
        a: &[Polynomial<F>],
        c: Polynomial<F>,
    ) -> Option<Vec<Polynomial<F>>> {
        let in_x = |p: &Polynomial<F>| {
            p.clone()
                .in_symbol(&self.x)
                .map_coefficients::<F>(|c| c.constant)
        };
        let a: Vec<_> = a.iter().map(in_x).collect();
        let c = in_x(&c);
        let cofactors = Self::cofactors::<UnivariateRing<F>>(&a);
        let sigma: Vec<_> = a
            .iter()
            .zip(&cofactors)
            .map(|(a_i, b_i)| {
                let (_, inverse, _) = (b_i.clone() % a_i).extended_gcd(a_i.clone());
                (&c * &inverse) % a_i
            })
            .collect();
        let sum = sigma
            .iter()
            .zip(&cofactors)
            .fold(Univariate::zero(), |acc, (s, b)| acc + s * b);
        (sum == c).then(|| {
            sigma
                .into_iter()
                .map(|s| Polynomial::from_symbol(s.map_coefficients(Polynomial::constant), &self.x))
                .collect()
        })
    }

    /// `b_i = \prod_{j \ne i} a_j`.
    fn cofactors<R: IntegralDomain>(a: &[RingElem<R>]) -> Vec<RingElem<R>> {
        (0..a.len())
            .map(|i| {
                a.iter()
                    .enumerate()
                    .filter(|&(j, _)| j != i)
                    .fold(R::one(), |acc, (_, p)| R::multiply(acc, p.clone()))
            })
            .collect()
    }

    fn product(factors: &[Polynomial<F>]) -> Polynomial<F> {
        factors
            .iter()
            .fold(Polynomial::one(), |acc, u| acc * u.clone())
    }

    /// `u` with its leading coefficient in `x` replaced by `leading`.
    fn with_leading(&self, u: Polynomial<F>, leading: &Polynomial<F>) -> Polynomial<F> {
        let mut coefficients = u.in_symbol(&self.x).into_coefficients();
        if let Some(last) = coefficients.last_mut() {
            *last = leading.clone();
        }
        Polynomial::from_symbol(Univariate::new(coefficients), &self.x)
    }

    /// `p` without its terms of total degree above `bound` in the first `v`
    /// symbols.
    fn truncated(&self, p: Polynomial<F>, v: usize) -> Polynomial<F> {
        let symbols = &self.symbols[..v];
        p.into_terms()
            .filter(|(monomial, _)| {
                symbols.iter().map(|y| monomial.exponent(y)).sum::<usize>() <= self.bound
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::field::PrimeField;
    use eqn_algebra::field::fraction::FractionField;
    use eqn_algebra::operator_impl::{ZAdd, ZMul};
    use eqn_parser::FromLiteral;

    use super::*;

    type Rationals = FractionField<(ZAdd, ZMul)>;

    /// Checks that EEZ itself, without the Kronecker fallback, splits `f`
    /// in `x` over the other symbols into exactly `expected`.
    fn assert_lifts<F>(f: &str, others: &[&str], expected: &[&str])
    where
        F: FactorableField,
        RingElem<F>: FromLiteral,
    {
        let parse = |src: &str| PolynomialRing::normalize(src.parse::<Polynomial<F>>().unwrap());
        let others: Vec<_> = others.iter().map(|&y| Symbol::new(y)).collect();
        let factors = parse(f)
            .eez_split(&Symbol::new("x"), &others)
            .expect("the factorization at some point lifts");
        assert_eq!(factors.len(), expected.len(), "{factors:?}");
        for factor in expected {
            assert!(
                factors.contains(&parse(factor)),
                "{factor} missing from {factors:?}"
            );
        }
    }

    #[test]
    fn linear_factors_in_three_symbols_lift_from_their_images() {
        assert_lifts::<Rationals>(
            "(x + y + z) (x y z - 1) (x - z)",
            &["y", "z"],
            &["x + y + z", "x y z - 1", "x - z"],
        );
    }

    #[test]
    fn leading_coefficients_in_the_other_symbols_are_recovered_by_primitive_parts() {
        assert_lifts::<Rationals>(
            "(y z x^2 + 1) (z x - y) (x + y + z + 1)",
            &["y", "z"],
            &["y z x^2 + 1", "z x - y", "x + y + z + 1"],
        );
    }

    #[test]
    fn factors_in_four_symbols_lift_one_symbol_at_a_time() {
        assert_lifts::<Rationals>(
            "(x + y w + z) (x w - z^2 + y) (x^2 - y z w + 1)",
            &["y", "z", "w"],
            &["x + y w + z", "x w - z^2 + y", "x^2 - y z w + 1"],
        );
    }

    #[test]
    fn factors_over_f7_lift_like_those_over_q() {
        assert_lifts::<PrimeField<7>>(
            "(x^2 + y z + 3) (x - 2 y + z^2)",
            &["y", "z"],
            &["x^2 + y z + 3", "x - 2 y + z^2"],
        );
    }

    #[test]
    fn an_irreducible_in_three_symbols_is_its_own_only_factor() {
        assert_lifts::<Rationals>("x^2 + y^2 + z^2 + 1", &["y", "z"], &["x^2 + y^2 + z^2 + 1"]);
    }
}
