//! The gcd of integer polynomials by reduction modulo word-sized primes and
//! the Chinese remainder theorem.

use eqn_core::set::Z;
use num_integer::Integer;

/// The primes below `2^32`, largest first.
struct WordPrimes(u64);

impl WordPrimes {
    const BOUND: u64 = 1 << 32;

    fn new() -> Self {
        Self(Self::BOUND)
    }

    /// Whether `n < 2^32` is prime, by Miller-Rabin with bases that are
    /// exact below `2.1 \cdot 10^{12}`.
    fn is_prime(n: u64) -> bool {
        const BASES: [u64; 5] = [2, 3, 5, 7, 11];
        if n < 2 {
            return false;
        }
        if BASES.contains(&n) {
            return true;
        }
        if BASES.iter().any(|b| n.is_multiple_of(*b)) {
            return false;
        }
        let shift = (n - 1).trailing_zeros();
        let odd = (n - 1) >> shift;
        BASES.iter().all(|&base| {
            let mut x = PolynomialModulo::power(base, odd, n);
            if x == 1 || x == n - 1 {
                return true;
            }
            (1..shift).any(|_| {
                x = x * x % n;
                x == n - 1
            })
        })
    }
}

impl Iterator for WordPrimes {
    type Item = u64;

    fn next(&mut self) -> Option<u64> {
        loop {
            self.0 = self.0.checked_sub(1)?;
            if Self::is_prime(self.0) {
                return Some(self.0);
            }
        }
    }
}

/// A polynomial over `\mathbb{Z}/p` for a prime `p < 2^32`, by its
/// coefficients from the constant term up, without trailing zeros.
struct PolynomialModulo {
    modulus: u64,
    coefficients: Vec<u64>,
}

impl PolynomialModulo {
    /// `base^exponent \bmod modulus`.
    fn power(base: u64, mut exponent: u64, modulus: u64) -> u64 {
        let (mut result, mut base) = (1, base % modulus);
        while exponent > 0 {
            if exponent & 1 == 1 {
                result = result * base % modulus;
            }
            base = base * base % modulus;
            exponent >>= 1;
        }
        result
    }

    /// The residue of an integer modulo `p`.
    fn residue(a: &Z, modulus: u64) -> u64 {
        let remainder = a
            .magnitude()
            .iter_u32_digits()
            .rev()
            .fold(0, |r, digit| ((r << 32) | u64::from(digit)) % modulus);
        if a < &Z::from(0) && remainder != 0 {
            modulus - remainder
        } else {
            remainder
        }
    }

    fn reduced(coefficients: &[Z], modulus: u64) -> Self {
        let mut polynomial = Self {
            modulus,
            coefficients: coefficients
                .iter()
                .map(|c| Self::residue(c, modulus))
                .collect(),
        };
        polynomial.trim();
        polynomial
    }

    fn trim(&mut self) {
        while self.coefficients.last() == Some(&0) {
            self.coefficients.pop();
        }
    }

    fn degree(&self) -> Option<usize> {
        self.coefficients.len().checked_sub(1)
    }

    /// The inverse of nonzero `a`, by Fermat's little theorem.
    fn inverse(&self, a: u64) -> u64 {
        Self::power(a, self.modulus - 2, self.modulus)
    }

    /// The remainder of division by nonzero `divisor`.
    fn remainder(mut self, divisor: &Self) -> Self {
        let n = divisor.coefficients.len();
        let p = self.modulus;
        let lead_inverse = self.inverse(divisor.coefficients[n - 1]);
        while self.coefficients.len() >= n {
            let m = self.coefficients.len();
            let factor = self.coefficients[m - 1] * lead_inverse % p;
            if factor != 0 {
                let shift = m - n;
                for (i, d) in divisor.coefficients.iter().enumerate() {
                    let slot = &mut self.coefficients[shift + i];
                    *slot = (*slot + p - factor * d % p) % p;
                }
            }
            self.coefficients.pop();
            self.trim();
        }
        self
    }

    /// The monic gcd, by the Euclidean algorithm; zero for two zeros.
    fn gcd(self, other: Self) -> Self {
        let (mut a, mut b) = (self, other);
        while b.degree().is_some() {
            let r = a.remainder(&b);
            a = b;
            b = r;
        }
        a.monic()
    }

    fn monic(mut self) -> Self {
        if let Some(&lead) = self.coefficients.last() {
            let inverse = self.inverse(lead);
            self.scale(inverse);
        }
        self
    }

    fn scale(&mut self, factor: u64) {
        let p = self.modulus;
        for c in &mut self.coefficients {
            *c = *c * factor % p;
        }
    }
}

/// A polynomial over `\mathbb{Z}` known modulo a product of primes, in the
/// symmetric range around zero.
struct Reconstruction {
    modulus: Z,
    coefficients: Vec<Z>,
}

impl Reconstruction {
    fn new() -> Self {
        Self {
            modulus: Z::from(1),
            coefficients: Vec::new(),
        }
    }

    /// Adds the information of an image with the same degree, and says
    /// whether the image agreed with what was already known.
    fn extend(&mut self, image: &PolynomialModulo) -> bool {
        let p = image.modulus;
        let prime = Z::from(p);
        if self.coefficients.is_empty() {
            self.coefficients = image
                .coefficients
                .iter()
                .map(|&c| {
                    let c = Z::from(c);
                    if &c * 2 > prime { c - &prime } else { c }
                })
                .collect();
            self.modulus = prime;
            return false;
        }
        let inverse = image.inverse(PolynomialModulo::residue(&self.modulus, p));
        let combined = &self.modulus * &prime;
        let mut agreed = true;
        for (c, &image_c) in self.coefficients.iter_mut().zip(&image.coefficients) {
            let known = PolynomialModulo::residue(c, p);
            let difference = (image_c + p - known) % p;
            if difference != 0 {
                agreed = false;
                *c += &self.modulus * Z::from(difference * inverse % p);
                if &*c * 2 > combined {
                    *c -= &combined;
                }
            }
        }
        self.modulus = combined;
        agreed
    }
}

/// The gcd of two integer polynomials, by Brown's modular algorithm.
///
/// The images modulo primes have the gcd's degree except for finitely many
/// unlucky ones, which a lower degree exposes. The images are combined by
/// the Chinese remainder theorem until the combination stops changing and
/// divides both inputs, which is checked by exact division, so a wrong
/// answer is never returned.
pub(super) struct ModularGcd;

impl ModularGcd {
    fn content(a: &[Z]) -> Z {
        a.iter().fold(Z::from(0), |gcd, c| gcd.gcd(c))
    }

    fn primitive_part(a: &[Z]) -> Vec<Z> {
        let content = Self::content(a);
        a.iter().map(|c| c / &content).collect()
    }

    /// Whether `divisor` divides `a`, by long division that must stay exact.
    fn divides(divisor: &[Z], a: &[Z]) -> bool {
        let n = divisor.len();
        let lead = &divisor[n - 1];
        let mut remainder = a.to_vec();
        while remainder.len() >= n {
            let m = remainder.len();
            let (quotient, rest) = remainder[m - 1].div_rem(lead);
            if rest != Z::from(0) {
                return false;
            }
            if quotient != Z::from(0) {
                for (i, d) in divisor.iter().enumerate() {
                    remainder[m - n + i] -= &quotient * d;
                }
            }
            remainder.pop();
            while remainder.last() == Some(&Z::from(0)) {
                remainder.pop();
            }
        }
        remainder.is_empty()
    }

    /// The gcd of nonzero `a` and `b`, with positive leading coefficient.
    pub(super) fn of(a: &[Z], b: &[Z]) -> Vec<Z> {
        let content = Self::content(a).gcd(&Self::content(b));
        let (a, b) = (Self::primitive_part(a), Self::primitive_part(b));
        let lead = a[a.len() - 1].gcd(&b[b.len() - 1]);
        let mut best_degree = a.len().min(b.len()) - 1;
        let mut reconstruction = Reconstruction::new();
        for p in WordPrimes::new() {
            let (ap, bp) = (
                PolynomialModulo::reduced(&a, p),
                PolynomialModulo::reduced(&b, p),
            );
            if ap.degree() != Some(a.len() - 1) || bp.degree() != Some(b.len() - 1) {
                continue;
            }
            let mut image = ap.gcd(bp);
            let degree = image
                .degree()
                .expect("a modular gcd of nonzero polynomials is nonzero");
            if degree == 0 {
                return vec![content];
            }
            if degree > best_degree {
                continue;
            }
            if degree < best_degree {
                best_degree = degree;
                reconstruction = Reconstruction::new();
            }
            image.scale(PolynomialModulo::residue(&lead, p));
            if reconstruction.extend(&image) {
                let candidate = Self::primitive_part(&reconstruction.coefficients);
                let sign = if candidate[candidate.len() - 1] < Z::from(0) {
                    Z::from(-1)
                } else {
                    Z::from(1)
                };
                let candidate: Vec<Z> = candidate.iter().map(|c| c * &sign).collect();
                if Self::divides(&candidate, &a) && Self::divides(&candidate, &b) {
                    return candidate.iter().map(|c| c * &content).collect();
                }
            }
        }
        unreachable!("there are more primes below 2^32 than a gcd has coefficient bits")
    }
}
