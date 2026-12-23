//! Factorization over `\mathbb{Q}`: a square-free polynomial is cleared to a
//! primitive one over `\mathbb{Z}`, factored modulo a prime, Hensel lifted
//! and recombined (Zassenhaus).

use eqn_algebra::field::fraction::{Fraction, FractionField};
use eqn_algebra::field::{Fp, PrimeField};
use eqn_algebra::number::{Q, ZAdd, ZMul};
use eqn_algebra::ring::domain::{GcdDomain, UniqueFactorizationDomain};
use eqn_core::quotient::Quotient;
use eqn_core::set::{N, Z};
use num_integer::Integer;

use super::{FactorableField, PerfectField};
use crate::univariate::{Univariate, UnivariateRing};

type Integers = (ZAdd, ZMul);
type Rationals = FractionField<Integers>;

/// A modular factor count and the factorization through that prime.
type PrimeAttempt = (
    fn(&Univariate<Integers>) -> Option<usize>,
    fn(Univariate<Integers>) -> Vec<Univariate<Integers>>,
);

impl PerfectField for Rationals {
    const CHARACTERISTIC: u64 = 0;

    fn frobenius_preimage(_: Q) -> Q {
        unreachable!("the rationals have characteristic zero")
    }

    /// The gcd of the primitive integer associates, made monic: by Gauss's
    /// lemma it is the gcd over the rationals, and the integers have a
    /// gcd of polynomials that does not grow fractions.
    fn univariate_gcd(a: Univariate<Rationals>, b: Univariate<Rationals>) -> Univariate<Rationals> {
        if a.is_zero() || b.is_zero() {
            return UnivariateRing::gcd(a, b);
        }
        let (a, b) = (
            Univariate::<Integers>::primitive_associate(a),
            Univariate::<Integers>::primitive_associate(b),
        );
        let gcd = Integers::polynomial_gcd(a.coefficients(), b.coefficients())
            .map(Univariate::new)
            .unwrap_or_else(|| a.subresultant_gcd(b));
        gcd.map_coefficients(|c| Quotient::new(Fraction::integral(c)))
            .monic()
    }
}

/// The rationals split a square-free polynomial through its primitive
/// associate over the integers, by Gauss's lemma.
impl FactorableField for Rationals {
    fn split_square_free(f: Univariate<Rationals>) -> Vec<Univariate<Rationals>> {
        Univariate::<Integers>::primitive_associate(f)
            .zassenhaus()
            .into_iter()
            .map(|factor| {
                factor
                    .map_coefficients(|c| Quotient::new(Fraction::integral(c)))
                    .monic()
            })
            .collect()
    }
}

impl Univariate<Integers> {
    /// The primes tried, in order.
    const PRIMES: [PrimeAttempt; 25] = [
        (
            Self::modular_factor_count::<3>,
            Self::zassenhaus_modulo::<3>,
        ),
        (
            Self::modular_factor_count::<5>,
            Self::zassenhaus_modulo::<5>,
        ),
        (
            Self::modular_factor_count::<7>,
            Self::zassenhaus_modulo::<7>,
        ),
        (
            Self::modular_factor_count::<11>,
            Self::zassenhaus_modulo::<11>,
        ),
        (
            Self::modular_factor_count::<13>,
            Self::zassenhaus_modulo::<13>,
        ),
        (
            Self::modular_factor_count::<17>,
            Self::zassenhaus_modulo::<17>,
        ),
        (
            Self::modular_factor_count::<19>,
            Self::zassenhaus_modulo::<19>,
        ),
        (
            Self::modular_factor_count::<23>,
            Self::zassenhaus_modulo::<23>,
        ),
        (
            Self::modular_factor_count::<29>,
            Self::zassenhaus_modulo::<29>,
        ),
        (
            Self::modular_factor_count::<31>,
            Self::zassenhaus_modulo::<31>,
        ),
        (
            Self::modular_factor_count::<37>,
            Self::zassenhaus_modulo::<37>,
        ),
        (
            Self::modular_factor_count::<41>,
            Self::zassenhaus_modulo::<41>,
        ),
        (
            Self::modular_factor_count::<43>,
            Self::zassenhaus_modulo::<43>,
        ),
        (
            Self::modular_factor_count::<47>,
            Self::zassenhaus_modulo::<47>,
        ),
        (
            Self::modular_factor_count::<53>,
            Self::zassenhaus_modulo::<53>,
        ),
        (
            Self::modular_factor_count::<59>,
            Self::zassenhaus_modulo::<59>,
        ),
        (
            Self::modular_factor_count::<61>,
            Self::zassenhaus_modulo::<61>,
        ),
        (
            Self::modular_factor_count::<67>,
            Self::zassenhaus_modulo::<67>,
        ),
        (
            Self::modular_factor_count::<71>,
            Self::zassenhaus_modulo::<71>,
        ),
        (
            Self::modular_factor_count::<73>,
            Self::zassenhaus_modulo::<73>,
        ),
        (
            Self::modular_factor_count::<79>,
            Self::zassenhaus_modulo::<79>,
        ),
        (
            Self::modular_factor_count::<83>,
            Self::zassenhaus_modulo::<83>,
        ),
        (
            Self::modular_factor_count::<89>,
            Self::zassenhaus_modulo::<89>,
        ),
        (
            Self::modular_factor_count::<97>,
            Self::zassenhaus_modulo::<97>,
        ),
        (
            Self::modular_factor_count::<101>,
            Self::zassenhaus_modulo::<101>,
        ),
    ];

    /// The number of primes whose factor counts are compared.
    const CANDIDATES: usize = 3;

    /// The primitive polynomial over `\mathbb{Z}` with positive leading
    /// coefficient that is a rational multiple of `f`.
    fn primitive_associate(f: Univariate<Rationals>) -> Self {
        let denominators = f.coefficients().iter().fold(Z::from(1), |lcm, c| {
            lcm.lcm(c.representative().denominator())
        });
        f.map_coefficients(|c| {
            let c = c.into_representative();
            c.numerator() * (&denominators / c.denominator())
        })
        .primitive_part()
    }

    /// The coefficients reduced into `[0, m)`.
    fn reduced(self, m: &Z) -> Self {
        self.map_coefficients(|c| c.mod_floor(m))
    }

    /// The coefficients reduced into `(-m / 2, m / 2]`.
    fn symmetric(self, m: &Z) -> Self {
        let half: Z = m / 2;
        self.map_coefficients(|c| {
            let c = c.mod_floor(m);
            if c > half { c - m } else { c }
        })
    }

    /// Division with remainder by a monic polynomial, which needs no
    /// division of coefficients.
    fn div_rem_monic(self, divisor: &Self) -> (Self, Self) {
        let degree = divisor.degree().expect("division by the zero polynomial");
        let mut remainder = self.into_coefficients();
        let mut quotient = vec![Z::ZERO; remainder.len().saturating_sub(degree)];
        for shift in (0..quotient.len()).rev() {
            let coefficient = std::mem::take(&mut remainder[shift + degree]);
            for (i, d) in divisor.coefficients()[..degree].iter().enumerate() {
                remainder[shift + i] -= &coefficient * d;
            }
            quotient[shift] = coefficient;
        }
        (Self::new(quotient), Self::new(remainder))
    }

    fn modulo<const P: u64>(&self) -> Univariate<PrimeField<P>> {
        self.clone().map_coefficients(|c| {
            Fp::new(u64::try_from(c.mod_floor(&Z::from(P))).expect("a residue fits in u64"))
        })
    }

    fn lifted<const P: u64>(f: Univariate<PrimeField<P>>) -> Self {
        f.map_coefficients(|c| Z::from(c.value()))
    }

    /// The monic irreducible factors modulo `P`, when `P` divides neither
    /// the leading coefficient nor the discriminant.
    fn modular_factors<const P: u64>(&self) -> Option<Vec<Univariate<PrimeField<P>>>> {
        let image = self.modulo::<P>();
        if image.degree() != self.degree() {
            return None;
        }
        let derivative = image.clone().derive();
        if UnivariateRing::gcd(image.clone(), derivative).degree() != Some(0) {
            return None;
        }
        let factors = UnivariateRing::factor(image).factors;
        Some(factors.into_iter().map(|(factor, _)| factor).collect())
    }

    fn modular_factor_count<const P: u64>(&self) -> Option<usize> {
        self.modular_factors::<P>().map(|factors| factors.len())
    }

    /// The irreducible factors of a square-free primitive polynomial with
    /// positive leading coefficient, each primitive with positive leading
    /// coefficient.
    fn zassenhaus(self) -> Vec<Self> {
        if self.degree() == Some(1) {
            return vec![self];
        }
        let mut candidates = Self::PRIMES
            .iter()
            .filter_map(|&(count, factor)| Some((count(&self)?, factor)))
            .take(Self::CANDIDATES);
        let mut best = candidates
            .next()
            .expect("some tried prime is good for the polynomial");
        for candidate in candidates {
            if candidate.0 < best.0 {
                best = candidate;
            }
        }
        match best {
            (1, _) => vec![self],
            (_, factor) => factor(self),
        }
    }

    /// `zassenhaus` through the prime `P`.
    fn zassenhaus_modulo<const P: u64>(self) -> Vec<Self> {
        let factors = self
            .modular_factors::<P>()
            .expect("P is good for the polynomial");
        let modulus = self.lifting_modulus(P);
        let lifted = self.hensel_lift(&factors, &modulus);
        self.recombine(lifted, &modulus)
    }

    /// The least power of `p` above twice the Mignotte bound: every factor of
    /// `self` scaled to leading coefficient `lc(self)` has coefficients of
    /// absolute value at most `|lc(self)| 2^n \|self\|_2`.
    fn lifting_modulus(&self, p: u64) -> Z {
        let n = self.degree().unwrap_or(0);
        let norm = self
            .coefficients()
            .iter()
            .map(|c| c.magnitude() * c.magnitude())
            .sum::<N>()
            .sqrt()
            + 1u8;
        let lc = self.leading().expect("nonzero").magnitude().clone();
        let bound = Z::from((lc * norm) << n) * 2;
        let p = Z::from(p);
        let mut modulus = p.clone();
        while modulus <= bound {
            modulus *= &p;
        }
        modulus
    }

    /// Monic `u_i` with `self \equiv lc(self) \prod_i u_i (mod modulus)` and
    /// `u_i \equiv` the `i`-th factor modulo `P`, for a power `modulus` of
    /// `P` and pairwise coprime monic `factors` whose product is `self`
    /// modulo `P` up to its leading coefficient.
    fn hensel_lift<const P: u64>(
        &self,
        factors: &[Univariate<PrimeField<P>>],
        modulus: &Z,
    ) -> Vec<Self> {
        let leading = self.leading().expect("nonzero").clone();
        if let [_] = factors {
            let inverse = leading.extended_gcd(modulus).x;
            return vec![(self * &Self::constant(inverse)).reduced(modulus)];
        }

        let (left, right) = factors.split_at(factors.len() / 2);
        let product = |factors: &[Univariate<PrimeField<P>>]| {
            factors.iter().fold(Univariate::one(), |acc, f| &acc * f)
        };
        let g = &Univariate::constant(Fp::new(
            u64::try_from(leading.mod_floor(&Z::from(P))).expect("a residue fits in u64"),
        )) * &product(left);
        let h = product(right);
        let (_, s, t) = g.clone().extended_gcd(h.clone());

        let (mut g, mut h, mut s, mut t) = (
            Self::lifted(g),
            Self::lifted(h),
            Self::lifted(s),
            Self::lifted(t),
        );
        let mut m = Z::from(P);
        while m < *modulus {
            (g, h, s, t) = self.hensel_step(g, h, s, t, &m);
            m = &m * &m;
        }
        let (g, h) = (g.reduced(modulus), h.reduced(modulus));

        let mut lifted = g.hensel_lift(left, modulus);
        lifted.extend(h.hensel_lift(right, modulus));
        lifted
    }

    /// One quadratic Hensel step: from `self \equiv g h` and `s g + t h
    /// \equiv 1` modulo `m`, with `h` monic, the same congruences modulo
    /// `m^2`.
    ///
    /// See von zur Gathen and Gerhard, Modern Computer Algebra, Algorithm
    /// 15.10.
    fn hensel_step(&self, g: Self, h: Self, s: Self, t: Self, m: &Z) -> (Self, Self, Self, Self) {
        let m = &(m * m);
        let error = (self.clone() - &g * &h).reduced(m);
        let (q, r) = (&s * &error).reduced(m).div_rem_monic(&h);
        let g = (g.clone() + &t * &error + &q * &g).reduced(m);
        let h = (h + r).reduced(m);

        let defect = (&s * &g + &t * &h - Self::one()).reduced(m);
        let (c, d) = (&s * &defect).reduced(m).div_rem_monic(&h);
        let s = (s - d).reduced(m);
        let t = (t.clone() - &t * &defect - &c * &g).reduced(m);
        (g, h, s, t)
    }

    /// The true factors from the lifted ones: the products of subsets of
    /// `lifted`, scaled by the leading coefficient and read in the symmetric
    /// range, that divide `self`, tried by increasing subset size.
    fn recombine(self, mut lifted: Vec<Self>, modulus: &Z) -> Vec<Self> {
        let mut factors = Vec::new();
        let mut rest = self;
        let mut size = 1;
        while 2 * size <= lifted.len() {
            let leading = Self::constant(rest.leading().expect("nonzero").clone());
            let scaled = |subset: &mut dyn Iterator<Item = &Self>| {
                subset
                    .fold(leading.clone(), |acc, u| &acc * u)
                    .symmetric(modulus)
            };
            let split = Combinations::new(lifted.len(), size).find_map(|subset| {
                let g = scaled(&mut subset.iter().map(|&i| &lifted[i]));
                let h = scaled(
                    &mut (0..lifted.len())
                        .filter(|i| !subset.contains(i))
                        .map(|i| &lifted[i]),
                );
                (&g * &h == &leading * &rest).then_some((subset, g, h))
            });
            match split {
                Some((subset, g, h)) => {
                    for &i in subset.iter().rev() {
                        lifted.remove(i);
                    }
                    factors.push(g.primitive_part());
                    rest = h.primitive_part();
                }
                None => size += 1,
            }
        }
        factors.push(rest);
        factors
    }
}

/// The `k`-element subsets of `{0, ..., n - 1}`, as ascending index lists in
/// lexicographic order.
pub(super) struct Combinations {
    n: usize,
    next: Option<Vec<usize>>,
}

impl Combinations {
    pub(super) fn new(n: usize, k: usize) -> Self {
        Self {
            n,
            next: (k <= n).then(|| (0..k).collect()),
        }
    }
}

impl Iterator for Combinations {
    type Item = Vec<usize>;

    fn next(&mut self) -> Option<Vec<usize>> {
        let current = self.next.take()?;
        let k = current.len();
        let mut following = current.clone();
        if let Some(i) = (0..k).rev().find(|&i| following[i] < self.n - k + i) {
            following[i] += 1;
            for j in i + 1..k {
                following[j] = following[j - 1] + 1;
            }
            self.next = Some(following);
        }
        Some(current)
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::ring::domain::Factorization;

    use super::*;
    use crate::Polynomial;

    type RationalPolynomials = UnivariateRing<Rationals>;

    fn over_q(src: &str) -> Univariate<Rationals> {
        Univariate::try_from(src.parse::<Polynomial<Rationals>>().unwrap()).unwrap()
    }

    #[test]
    fn the_rational_gcd_through_the_integers_is_the_euclidean_gcd() {
        let coefficients = |cs: &[&str]| {
            Univariate::<Rationals>::new(cs.iter().map(|c| c.parse::<Q>().unwrap()).collect())
        };
        let linear = coefficients(&["1/2", "1"]);
        let cubic = coefficients(&["5", "-1/3", "0", "1"]);
        let quadratic = coefficients(&["7/6", "0", "1"]);
        let samples = [
            Univariate::zero(),
            coefficients(&["3/2"]),
            coefficients(&["0", "1"]),
            coefficients(&["-1/4", "0", "1"]),
            &linear * &cubic,
            &linear * &quadratic,
            coefficients(&["-1", "0", "3/7", "0", "0", "1"]),
            &(&linear * &linear) * &cubic,
        ];
        for a in &samples {
            for b in &samples {
                assert_eq!(
                    Rationals::univariate_gcd(a.clone(), b.clone()),
                    RationalPolynomials::gcd(a.clone(), b.clone())
                );
            }
        }
    }

    /// Checks that the factorization multiplies back to `f` and that its
    /// factors and multiplicities are `expected`, in any order.
    fn assert_factors(f: &str, expected: &[(&str, usize)]) -> Factorization<RationalPolynomials> {
        let f = over_q(f);
        let factorization = RationalPolynomials::factor(f.clone());
        assert_eq!(
            factorization.factors.len(),
            expected.len(),
            "{factorization:?}"
        );
        for (factor, multiplicity) in expected {
            let factor = over_q(factor);
            assert!(
                factorization
                    .factors
                    .iter()
                    .any(|(p, e)| *p == factor && e.get() == *multiplicity),
                "{factor:?}^{multiplicity} missing from {factorization:?}"
            );
        }
        assert_eq!(factorization.clone().product(), f);
        factorization
    }

    #[test]
    fn a_difference_of_squares_splits_into_monic_linear_factors() {
        assert_factors("x^2 - 1", &[("x - 1", 1), ("x + 1", 1)]);
    }

    #[test]
    fn the_leading_coefficient_is_the_unit_and_the_factors_are_monic() {
        let f = over_q("6 x^3 + x^2 - x");
        let factorization = RationalPolynomials::factor(f.clone());
        let expected = ["x", "2 x + 1", "3 x - 1"].map(|p| over_q(p).monic());

        assert_eq!(factorization.unit, over_q("6"));
        assert_eq!(factorization.factors.len(), 3);
        assert!(
            factorization
                .factors
                .iter()
                .all(|(p, _)| expected.contains(p))
        );
        assert_eq!(factorization.product(), f);
    }

    #[test]
    fn x_to_the_eighth_minus_one_splits_into_cyclotomic_polynomials() {
        assert_factors(
            "x^8 - 1",
            &[("x - 1", 1), ("x + 1", 1), ("x^2 + 1", 1), ("x^4 + 1", 1)],
        );
    }

    #[test]
    fn x_to_the_fourth_plus_one_is_irreducible_though_reducible_modulo_every_prime() {
        assert_factors("x^4 + 1", &[("x^4 + 1", 1)]);
    }

    #[test]
    fn repeated_factors_keep_their_multiplicities() {
        assert_factors(
            "(x - 1)^3 (x^2 + 1)^2 (x + 2)",
            &[("x - 1", 3), ("x^2 + 1", 2), ("x + 2", 1)],
        );
    }

    #[test]
    fn coefficients_far_beyond_a_machine_word_are_recovered_by_lifting() {
        let big = "1000000000000000000000000000000";
        assert_factors(
            &format!("(x - {big}) (x^2 + 7 x + {big}) (x^3 - 2)"),
            &[
                (&format!("x - {big}"), 1),
                (&format!("x^2 + 7 x + {big}"), 1),
                ("x^3 - 2", 1),
            ],
        );
    }

    #[test]
    fn a_product_of_six_quadratics_is_recombined_from_many_modular_factors() {
        let quadratics = [
            "x^2 + 1",
            "x^2 + 2",
            "x^2 - 2",
            "x^2 + 3",
            "x^2 - 3",
            "x^2 + x + 1",
        ];
        let product = quadratics.map(|q| format!("({q})")).join(" ");
        assert_factors(&product, &quadratics.map(|q| (q, 1)));
    }

    #[test]
    fn factors_of_products_of_small_polynomials_multiply_back_and_are_irreducible() {
        let small: Vec<Univariate<Rationals>> = (0..40u64)
            .map(|seed| {
                let degree = 1 + seed % 3;
                let coefficients = (0..=degree)
                    .map(|k| {
                        let value = i64::try_from((seed * 7 + k * 13) % 11).unwrap() - 5;
                        let value = if k == degree && value == 0 { 1 } else { value };
                        Quotient::new(Fraction::integral(Z::from(value)))
                    })
                    .collect();
                Univariate::new(coefficients)
            })
            .collect();
        for window in small.windows(3) {
            let f = window.iter().fold(Univariate::one(), |acc, p| &acc * p);
            let factorization = RationalPolynomials::factor(f.clone());
            for (p, _) in &factorization.factors {
                let again = RationalPolynomials::factor(p.clone());
                assert_eq!(again.factors.len(), 1, "{p:?} split again into {again:?}");
                assert_eq!(again.factors[0].1.get(), 1);
            }
            assert_eq!(factorization.product(), f);
        }
    }
}
