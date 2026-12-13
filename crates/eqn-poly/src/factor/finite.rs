//! Factorization over a finite field, by distinct-degree and equal-degree
//! splitting (Cantor-Zassenhaus).

use eqn_algebra::field::{Fp, PrimeField};
use eqn_algebra::ring::RingElem;
use eqn_algebra::ring::domain::GcdDomain;
use eqn_core::set::N;

use super::{FactorableField, PerfectField};
use crate::finite_field::{FiniteField, Fq, IrreduciblePolynomial};
use crate::univariate::{Univariate, UnivariateRing};

/// A finite field `\mathbb{F}_q`, `q = p^n`, with its elements enumerated.
pub trait GaloisField: PerfectField {
    /// The degree `n` over the prime field.
    const DEGREE: usize;

    /// The element whose coordinates in a fixed basis over `\mathbb{F}_p`
    /// are the first `n` base-`p` digits of `index`, least significant first.
    fn element(index: u64) -> RingElem<Self>;

    /// The order `q = p^n`.
    fn order() -> N {
        N::from(Self::CHARACTERISTIC).pow(u32::try_from(Self::DEGREE).expect("degree fits in u32"))
    }
}

impl<const P: u64> PerfectField for PrimeField<P> {
    const CHARACTERISTIC: u64 = P;

    /// Every element of `\mathbb{F}_p` is fixed by the Frobenius map.
    fn frobenius_preimage(a: Fp<P>) -> Fp<P> {
        a
    }
}

impl<const P: u64> GaloisField for PrimeField<P> {
    const DEGREE: usize = 1;

    fn element(index: u64) -> Fp<P> {
        Fp::new(index)
    }
}

impl<const P: u64, const D: usize, M: IrreduciblePolynomial<P, D>> PerfectField
    for FiniteField<P, D, M>
{
    const CHARACTERISTIC: u64 = P;

    /// The Frobenius map has order `n`, so its inverse is its `(n - 1)`-th
    /// power.
    fn frobenius_preimage(mut a: Fq<P, D, M>) -> Fq<P, D, M> {
        for _ in 1..D {
            a = Self::pow(a, u128::from(P));
        }
        a
    }
}

impl<const P: u64, const D: usize, M: IrreduciblePolynomial<P, D>> GaloisField
    for FiniteField<P, D, M>
{
    const DEGREE: usize = D;

    fn element(mut index: u64) -> Fq<P, D, M> {
        let digits = std::array::from_fn(|_| {
            let digit = index % P;
            index /= P;
            digit
        });
        Self::from_values(digits)
    }
}

/// A finite field splits square-free polynomials by Cantor-Zassenhaus.
impl<F: GaloisField> FactorableField for F {
    fn split_square_free(f: Univariate<F>) -> Vec<Univariate<F>> {
        f.distinct_degree_parts()
            .into_iter()
            .flat_map(|(part, degree)| part.equal_degree_factors(degree))
            .collect()
    }
}

impl<F: GaloisField> Univariate<F> {
    /// The distinct-degree factorization of a monic square-free polynomial:
    /// pairs `(g_d, d)` where `g_d` is the product of its monic irreducible
    /// factors of degree `d`, for each `d` that occurs.
    ///
    /// The irreducibles of degree dividing `d` are the factors of
    /// `x^{q^d} - x`.
    fn distinct_degree_parts(self) -> Vec<(Self, usize)> {
        let order = F::order();
        let mut parts = Vec::new();
        let mut rest = self;
        let mut frobenius = Self::x();
        let mut degree = 1;
        while rest.degree().is_some_and(|n| n >= 2 * degree) {
            frobenius = frobenius.pow_mod(&order, &rest);
            let part = UnivariateRing::gcd(frobenius.clone() - Self::x(), rest.clone());
            if part.degree() != Some(0) {
                rest = UnivariateRing::divide_exactly(rest, &part);
                frobenius = frobenius % &rest;
                parts.push((part, degree));
            }
            degree += 1;
        }
        if let Some(n) = rest.degree().filter(|&n| n > 0) {
            parts.push((rest, n));
        }
        parts
    }

    /// The monic irreducible factors of a monic product of distinct
    /// irreducibles all of degree `degree`.
    ///
    /// Each split takes the gcd with a map of a pseudo-random `a` that is
    /// `0` modulo about half of the factors: `a^{(q^d - 1) / 2} - 1` in odd
    /// characteristic and the trace `\sum_{k < nd} a^{2^k}` in characteristic
    /// two.
    fn equal_degree_factors(self, degree: usize) -> Vec<Self> {
        let mut seeds = Seeds::default();
        let mut pending = vec![self];
        let mut factors = Vec::new();
        while let Some(f) = pending.pop() {
            if f.degree() == Some(degree) {
                factors.push(f);
                continue;
            }
            let split =
                std::iter::repeat_with(|| f.splitting_candidate(seeds.polynomial(&f), degree))
                    .map(|candidate| UnivariateRing::gcd(candidate, f.clone()))
                    .find(|g| {
                        g.degree()
                            .is_some_and(|d| d > 0 && d < f.degree().unwrap_or(0))
                    })
                    .expect("a random element splits a reducible equal-degree product");
            pending.push(UnivariateRing::divide_exactly(f, &split));
            pending.push(split);
        }
        factors
    }

    /// The polynomial whose gcd with `self` may split it, from the seed `a`.
    fn splitting_candidate(&self, a: Self, degree: usize) -> Self {
        if F::CHARACTERISTIC == 2 {
            let mut power = a % self;
            let mut trace = power.clone();
            for _ in 1..F::DEGREE * degree {
                power = &power * &power % self;
                trace = trace + power.clone();
            }
            trace
        } else {
            let exponent =
                (F::order().pow(u32::try_from(degree).expect("degree fits in u32")) - 1u8) / 2u8;
            a.pow_mod(&exponent, self) - Self::one()
        }
    }
}

/// A deterministic pseudo-random stream, splitmix64.
#[derive(Default)]
struct Seeds {
    state: u64,
}

impl Seeds {
    fn next(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A polynomial of degree below that of `modulus`.
    fn polynomial<F: GaloisField>(&mut self, modulus: &Univariate<F>) -> Univariate<F> {
        let length = modulus.degree().unwrap_or(0);
        Univariate::new((0..length).map(|_| F::element(self.next())).collect())
    }
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroUsize;

    use eqn_algebra::ring::SemiRing;
    use eqn_algebra::ring::domain::UniqueFactorizationDomain;

    use super::*;

    /// Every monic polynomial over `\mathbb{F}_P` of degree `1..=max`.
    fn monic<const P: u64>(max: u32) -> impl Iterator<Item = Univariate<PrimeField<P>>> {
        (1..=max).flat_map(|degree| {
            (0..P.pow(degree)).map(move |index| {
                let mut coefficients: Vec<_> =
                    (0..degree).map(|k| Fp::new(index / P.pow(k))).collect();
                coefficients.push(Fp::one());
                Univariate::new(coefficients)
            })
        })
    }

    /// Checks that `factor(f)` multiplies back to `f` and lists distinct
    /// monic irreducibles, irreducibility decided by trial division.
    fn assert_factors_into_irreducibles<const P: u64>(f: Univariate<PrimeField<P>>) {
        let factorization = UnivariateRing::factor(f.clone());
        let factors: Vec<_> = factorization
            .factors
            .iter()
            .map(|(p, _)| p.clone())
            .collect();
        for (i, p) in factors.iter().enumerate() {
            assert_eq!(p.leading(), Some(&Fp::one()));
            assert!(p.is_irreducible(), "{p:?} divides {f:?} and is reducible");
            assert!(!factors[..i].contains(p));
        }
        assert_eq!(factorization.product(), f);
    }

    fn over<const P: u64, const L: usize>(coefficients: [u64; L]) -> Univariate<PrimeField<P>> {
        Univariate::new(coefficients.map(Fp::new).to_vec())
    }

    #[test]
    fn every_small_polynomial_over_f2_and_f3_factors_into_distinct_irreducibles() {
        monic::<2>(8).for_each(assert_factors_into_irreducibles);
        monic::<3>(5).for_each(assert_factors_into_irreducibles);
    }

    #[test]
    fn products_of_known_irreducibles_over_f101_factor_back_into_them() {
        let irreducibles = [over::<101, 2>([3, 1]), over([2, 0, 1]), over([1, 1, 0, 1])];
        assert!(irreducibles.iter().all(Univariate::is_irreducible));
        let f = &(&irreducibles[0] * &irreducibles[0]) * &(&irreducibles[1] * &irreducibles[2]);
        let factorization = UnivariateRing::factor(&f * &over([7]));

        assert_eq!(factorization.unit, over([7]));
        assert_eq!(factorization.factors.len(), 3);
        for (p, e) in factorization.factors {
            let expected = if p == irreducibles[0] { 2 } else { 1 };
            assert!(irreducibles.contains(&p));
            assert_eq!(e.get(), expected);
        }
    }

    #[test]
    fn a_pth_power_over_f2_factors_with_multiplicity_p() {
        let factorization = UnivariateRing::factor(over::<2, 5>([1, 0, 0, 0, 1]));
        assert_eq!(factorization.factors.len(), 1);
        assert_eq!(factorization.factors[0].0, over([1, 1]));
        assert_eq!(factorization.factors[0].1, NonZeroUsize::new(4).unwrap());
    }

    #[test]
    fn an_irreducible_over_f3_splits_into_conjugate_roots_over_f9() {
        type F9 = FiniteField<3, 2>;
        let x_squared_plus_one = Univariate::<F9>::new(vec![F9::one(), F9::zero(), F9::one()]);
        let factorization = UnivariateRing::factor(x_squared_plus_one.clone());

        assert!(over::<3, 3>([1, 0, 1]).is_irreducible());
        assert_eq!(factorization.factors.len(), 2);
        assert!(
            factorization
                .factors
                .iter()
                .all(|(p, _)| p.degree() == Some(1))
        );
        assert_eq!(factorization.product(), x_squared_plus_one);
    }

    #[test]
    fn every_element_of_f4_is_a_square_so_x_squared_plus_a_is_a_square() {
        type F4 = FiniteField<2, 2>;
        for index in 0..4 {
            let a = F4::element(index);
            let f = Univariate::<F4>::new(vec![a, F4::zero(), F4::one()]);
            let factorization = UnivariateRing::factor(f.clone());

            assert_eq!(factorization.factors.len(), 1);
            assert_eq!(factorization.factors[0].1.get(), 2);
            assert_eq!(factorization.product(), f);
        }
    }

    #[test]
    fn square_free_parts_are_coprime_square_free_and_multiply_back() {
        for f in monic::<3>(5) {
            let parts = f.clone().square_free_decomposition();
            for (i, (a, _)) in parts.iter().enumerate() {
                let derivative = a.clone().derive();
                assert_eq!(UnivariateRing::gcd(a.clone(), derivative).degree(), Some(0));
                for (b, _) in &parts[..i] {
                    assert_eq!(UnivariateRing::gcd(a.clone(), b.clone()).degree(), Some(0));
                }
            }
            let product = parts.into_iter().fold(Univariate::one(), |acc, (a, e)| {
                (0..e.get()).fold(acc, |acc, _| &acc * &a)
            });
            assert_eq!(product, f);
        }
    }
}
