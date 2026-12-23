//! Partial fractions: a fraction over a Euclidean domain with unique
//! factorization written as a sum of one polynomial part and fractions whose
//! denominators are powers of irreducibles.
//!
//! # Examples
//!
//! The integers are a Euclidean domain too, so a fraction of integers splits
//! over the prime powers of its denominator, with the numerators the
//! remainders of the integers' division:
//!
//! ```
//! use eqn_algebra::field::fraction::Fraction;
//! use eqn_algebra::number::{ZAdd, ZMul};
//! use eqn_core::set::Z;
//!
//! let fraction = Fraction::<(ZAdd, ZMul)>::new(Z::from(11), Z::from(12));
//! let parts = fraction.clone().apart();
//! assert!(
//!     parts
//!         .terms
//!         .iter()
//!         .all(|t| t.irreducible == Z::from(2) || t.irreducible == Z::from(3))
//! );
//! assert_eq!(parts.sum(), fraction.cancel());
//! ```

use std::fmt;
use std::num::NonZeroUsize;

use eqn_core::quotient::Quotient;

use super::fraction::{Frac, Fraction, LowestTerms};
use crate::ring::RingElem;
use crate::ring::domain::{
    EuclideanDomain, Factorization, GcdDomain, IntegralDomain, UniqueFactorizationDomain,
};

/// The term `numerator / irreducible^power` of a partial fraction
/// decomposition, whose numerator has smaller norm than the irreducible.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq; RingElem<R>)]
pub struct PartialTerm<R: IntegralDomain> {
    /// The numerator.
    pub numerator: RingElem<R>,
    /// The irreducible `p` of the denominator.
    pub irreducible: RingElem<R>,
    /// The exponent `k` of `p^k`.
    pub power: NonZeroUsize,
}

impl<R: IntegralDomain> PartialTerm<R> {
    /// The term as a fraction, with `irreducible^power` as its denominator.
    pub fn fraction(&self) -> Fraction<R> {
        let denominator = std::iter::repeat_n(self.irreducible.clone(), self.power.get())
            .reduce(R::multiply)
            .expect("the power is positive");
        Fraction::new(self.numerator.clone(), denominator)
    }
}

/// The partial fraction decomposition of a fraction: a polynomial part and
/// the terms `c / p^k` over the irreducible factors `p` of the denominator.
///
/// Over a Euclidean domain `R` with unique factorization, every fraction
/// `a / d` is the sum of an element of `R` and, for each irreducible `p`
/// with `p^e` exactly dividing `d`, the terms `c_k / p^k` for `1 \le k \le e`
/// with `c_k` of smaller norm than `p`. The terms are unique up to the
/// choice of associates and remainders.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq; RingElem<R>)]
pub struct PartialFractions<R: IntegralDomain> {
    /// The part of the fraction that is an element of `R`.
    pub polynomial: RingElem<R>,
    /// The terms with a nonzero numerator, grouped by irreducible, the
    /// highest power of each first.
    pub terms: Vec<PartialTerm<R>>,
}

impl<R: GcdDomain> PartialFractions<R> {
    /// The fraction these terms add up to, in lowest terms.
    pub fn sum(&self) -> Frac<R> {
        self.terms.iter().fold(
            Quotient::new(Fraction::integral(self.polynomial.clone())),
            |sum, term| LowestTerms::added(sum, Quotient::new(term.fraction())),
        )
    }
}

/// The polynomial part, if it is not zero or nothing else is left, and then
/// the terms, joined by `+`, or by `-` where a numerator prints with a minus
/// sign.
impl<R: IntegralDomain> fmt::Display for PartialFractions<R>
where
    RingElem<R>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Each part is its sign, which is `-` when it prints with one, and
        // the text of its magnitude.
        let mut parts: Vec<(bool, String)> = Vec::new();
        if self.polynomial != R::zero() || self.terms.is_empty() {
            let text = self.polynomial.to_string();
            parts.push(match text.strip_prefix('-') {
                Some(magnitude) => (true, magnitude.to_string()),
                None => (false, text),
            });
        }
        for term in &self.terms {
            let fraction = term.fraction();
            let negated = R::negate(term.numerator.clone());
            let negative = term.numerator.to_string() == format!("-{negated}");
            parts.push(match negative {
                true => (
                    true,
                    Fraction::<R>::new(negated, fraction.denominator().clone()).to_string(),
                ),
                false => (false, fraction.to_string()),
            });
        }
        let mut text = String::new();
        for (index, (negative, part)) in parts.into_iter().enumerate() {
            match (index, negative) {
                (0, true) => text.push('-'),
                (0, false) => {}
                (_, true) => text.push_str(" - "),
                (_, false) => text.push_str(" + "),
            }
            text.push_str(&part);
        }
        f.write_str(&text)
    }
}

impl<R: GcdDomain> Fraction<R> {
    /// The fraction in lowest terms, as the class `\mathrm{Frac}(R)` that
    /// holds it. Two fractions cancel to the same class exactly when their
    /// ratios are equal.
    pub fn cancel(self) -> Frac<R> {
        Quotient::new(self)
    }
}

impl<R: EuclideanDomain + UniqueFactorizationDomain> Fraction<R> {
    /// The partial fraction decomposition of the fraction.
    ///
    /// The fraction is cancelled first, so the terms are those of its
    /// lowest terms. The denominator is factored, and the remainder of the
    /// numerator is split over the prime powers of the denominator by the
    /// Chinese remainder theorem, then each part is expanded in powers of
    /// its irreducible.
    pub fn apart(self) -> PartialFractions<R> {
        let lowest = self.cancel().into_representative();
        let (numerator, denominator) = (lowest.numerator().clone(), lowest.denominator().clone());
        let (quotient, remainder) = R::div_rem(numerator, &denominator);
        let Factorization { factors, .. } = R::factor(denominator.clone());

        let mut terms = Vec::new();
        let mut explained = R::zero();
        for (irreducible, multiplicity) in factors {
            let power = std::iter::repeat_n(irreducible.clone(), multiplicity.get())
                .reduce(R::multiply)
                .expect("the multiplicity is positive");
            let cofactor = R::divide_exactly(denominator.clone(), &power);
            // NOTE: the cofactor is coprime to the prime power, so the
            // gcd is the chosen associate of one and `s` inverts the
            // cofactor modulo the prime power.
            let (_, inverse, _) = R::extended_gcd(cofactor.clone(), power.clone());
            let part = R::remainder(R::multiply(remainder.clone(), inverse), &power);
            explained = R::add(explained, R::multiply(part.clone(), cofactor));

            let mut rest = part;
            let mut digits = Vec::new();
            for _ in 0..multiplicity.get() {
                let (next, digit) = R::div_rem(rest, &irreducible);
                digits.push(digit);
                rest = next;
            }
            // The digit at `p^j` divided by `p^e` is `digit / p^{e - j}`.
            for (j, numerator) in digits.into_iter().enumerate() {
                if numerator != R::zero() {
                    terms.push(PartialTerm {
                        numerator,
                        irreducible: irreducible.clone(),
                        power: NonZeroUsize::new(multiplicity.get() - j)
                            .expect("the digit index is below the multiplicity"),
                    });
                }
            }
        }
        // The terms leave out the multiple of the denominator by which the
        // remainder differs from the sum of the parts.
        let leftover = R::divide_exactly(R::add(remainder, R::negate(explained)), &denominator);
        PartialFractions {
            polynomial: R::add(quotient, leftover),
            terms,
        }
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::set::Z;

    use super::*;
    use crate::number::{ZAdd, ZMul};

    type Integers = (ZAdd, ZMul);

    fn fraction(numerator: i64, denominator: i64) -> Fraction<Integers> {
        Fraction::new(Z::from(numerator), Z::from(denominator))
    }

    #[test]
    fn partial_fractions_of_integers_add_up_to_the_fraction() {
        for numerator in -30..=30 {
            for denominator in [1, 2, 6, 12, 18, 45, 360, -8, -30] {
                let fraction = fraction(numerator, denominator);
                assert_eq!(
                    fraction.clone().apart().sum(),
                    fraction.clone().cancel(),
                    "{fraction}"
                );
            }
        }
    }

    #[test]
    fn every_term_has_a_numerator_below_its_prime() {
        for numerator in 0..=100 {
            for term in fraction(numerator, 360).apart().terms {
                assert!(term.numerator < term.irreducible, "{numerator}/360");
            }
        }
    }

    #[test]
    fn a_fraction_with_denominator_one_has_no_terms() {
        let parts = fraction(7, 1).apart();
        assert!(parts.terms.is_empty());
        assert_eq!(parts.polynomial, Z::from(7));
    }

    #[test]
    fn cancelling_divides_out_the_gcd() {
        assert_eq!(fraction(6, -4).cancel().to_string(), "-3/2");
    }

    #[test]
    fn the_extended_euclidean_algorithm_gives_a_bezout_identity() {
        for a in -20..=20 {
            for b in -20..=20 {
                let (g, s, t) = Integers::extended_gcd(Z::from(a), Z::from(b));
                assert_eq!(g, Integers::gcd(Z::from(a), Z::from(b)));
                assert_eq!(s * Z::from(a) + t * Z::from(b), g, "{a}, {b}");
            }
        }
    }
}
