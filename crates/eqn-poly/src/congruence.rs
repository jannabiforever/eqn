//! Polynomial congruences `f(x) \equiv 0 \pmod n`, solved in
//! `\mathbb{Z} / n\mathbb{Z}` by splitting `n` into prime powers: roots
//! modulo each prime, lifted to the prime power by Hensel's lemma, and
//! recombined by the Chinese remainder theorem.

use eqn_algebra::number::{IntegersModulo, Zn};
use eqn_algebra::ring::RingExpr;
use eqn_core::quotient::Quotient;
use eqn_core::set::Z;
use eqn_core::solver::{Equation, SolutionSet, Solver};
use eqn_core::symbol::Symbol;
use num_integer::Integer;

use crate::Polynomial;

/// The polynomials over `\mathbb{F}_p` for a prime `p` chosen at run time,
/// as coefficient lists from the constant term up with no leading zero.
struct PrimeResidues {
    p: Z,
}

impl PrimeResidues {
    /// Primes up to this bound have their roots found by trying every
    /// residue.
    const EXHAUSTIVE: u64 = 1 << 12;

    /// `f` with its coefficients reduced modulo `p`.
    fn reduce(&self, f: &[Z]) -> Vec<Z> {
        let mut reduced: Vec<Z> = f.iter().map(|c| c.mod_floor(&self.p)).collect();
        while reduced.last() == Some(&Z::ZERO) {
            reduced.pop();
        }
        reduced
    }

    /// The inverse of nonzero `a` modulo `p`, by Fermat's little theorem.
    fn invert(&self, a: &Z) -> Z {
        a.modpow(&(&self.p - 2), &self.p)
    }

    /// The quotient and remainder of `f` by nonzero `g`.
    fn div_rem(&self, f: Vec<Z>, g: &[Z]) -> (Vec<Z>, Vec<Z>) {
        let lead = self.invert(g.last().expect("the divisor is nonzero"));
        let mut remainder = f;
        let mut quotient = vec![Z::ZERO; (remainder.len() + 1).saturating_sub(g.len())];
        while remainder.len() >= g.len() {
            let shift = remainder.len() - g.len();
            let factor =
                (remainder.last().expect("the remainder is nonzero") * &lead).mod_floor(&self.p);
            for (offset, c) in g.iter().enumerate() {
                remainder[shift + offset] =
                    (&remainder[shift + offset] - &factor * c).mod_floor(&self.p);
            }
            quotient[shift] = factor;
            remainder = self.reduce(&remainder);
        }
        (self.reduce(&quotient), remainder)
    }

    /// `f g` modulo `modulus`.
    fn multiply(&self, f: &[Z], g: &[Z], modulus: &[Z]) -> Vec<Z> {
        let mut product = vec![Z::ZERO; (f.len() + g.len()).saturating_sub(1)];
        for (i, a) in f.iter().enumerate() {
            for (j, b) in g.iter().enumerate() {
                product[i + j] += a * b;
            }
        }
        self.div_rem(self.reduce(&product), modulus).1
    }

    /// `f^{exponent}` modulo `modulus`, by repeated squaring.
    fn power(&self, f: &[Z], exponent: &Z, modulus: &[Z]) -> Vec<Z> {
        let mut result = self.div_rem(vec![Z::from(1)], modulus).1;
        let mut square = self.div_rem(f.to_vec(), modulus).1;
        let mut exponent = exponent.clone();
        while exponent > Z::ZERO {
            if exponent.is_odd() {
                result = self.multiply(&result, &square, modulus);
            }
            square = self.multiply(&square, &square, modulus);
            exponent >>= 1;
        }
        result
    }

    /// A greatest common divisor of `f` and `g`, by the Euclidean
    /// algorithm.
    fn gcd(&self, f: Vec<Z>, g: Vec<Z>) -> Vec<Z> {
        let (mut f, mut g) = (f, g);
        while !g.is_empty() {
            let remainder = self.div_rem(f, &g).1;
            f = g;
            g = remainder;
        }
        f
    }

    /// `f - 1`.
    fn minus_one(&self, f: Vec<Z>) -> Vec<Z> {
        let mut f = f;
        if f.is_empty() {
            f.push(Z::ZERO);
        }
        f[0] -= 1;
        self.reduce(&f)
    }

    /// The roots of `g`, a product of distinct linear factors over an odd
    /// prime field, by Cantor-Zassenhaus splitting: for a shift `a`, half
    /// of the nonzero values `r + a` are squares, and
    /// `\gcd(g, (x + a)^{(p - 1) / 2} - 1)` collects the roots `r` for
    /// which they are.
    fn split(&self, g: Vec<Z>, roots: &mut Vec<Z>) {
        match g.len() {
            0 | 1 => return,
            2 => {
                roots.push((-&g[0] * self.invert(&g[1])).mod_floor(&self.p));
                return;
            }
            _ => {}
        }
        let half = (&self.p - 1) / 2;
        let mut shift = Z::ZERO;
        loop {
            let power = self.power(&[shift.clone(), Z::from(1)], &half, &g);
            let part = self.gcd(g.clone(), self.minus_one(power));
            if part.len() > 1 && part.len() < g.len() {
                let (rest, _) = self.div_rem(g, &part);
                self.split(part, roots);
                self.split(rest, roots);
                return;
            }
            shift += 1;
        }
    }

    /// The roots of `f` in `\mathbb{F}_p`, or `None` when `f` vanishes
    /// identically and `p` is too large for them to be listed.
    fn roots(&self, f: &[Z]) -> Option<Vec<Z>> {
        let f = self.reduce(f);
        if self.p <= Z::from(Self::EXHAUSTIVE) {
            let mut roots = Vec::new();
            let mut candidate = Z::ZERO;
            while candidate < self.p {
                if Congruence::evaluate(&f, &candidate, &self.p) == Z::ZERO {
                    roots.push(candidate.clone());
                }
                candidate += 1;
            }
            return Some(roots);
        }
        if f.is_empty() {
            return None;
        }
        if f.len() == 1 {
            return Some(Vec::new());
        }
        // NOTE: `x^p - x` is the product of `x - r` over all of
        // `\mathbb{F}_p`, so its gcd with `f` is the product of `x - r`
        // over the roots of `f`.
        let x = [Z::ZERO, Z::from(1)];
        let mut frobenius = self.power(&x, &self.p, &f);
        frobenius.resize(frobenius.len().max(2), Z::ZERO);
        frobenius[1] -= 1;
        let linear = self.gcd(f, self.reduce(&frobenius));
        let mut roots = Vec::new();
        self.split(linear, &mut roots);
        Some(roots)
    }
}

/// The congruence `f(x) \equiv 0`, with `f` an integer polynomial given by
/// its coefficients from the constant term up.
struct Congruence;

impl Congruence {
    /// A solver lists at most this many residues before it answers with a
    /// condition instead.
    const LISTED: usize = 1 << 16;

    /// `f(x)` modulo `modulus`, by Horner's rule.
    fn evaluate(f: &[Z], x: &Z, modulus: &Z) -> Z {
        f.iter()
            .rev()
            .fold(Z::ZERO, |value, c| (value * x + c).mod_floor(modulus))
    }

    /// `f'(x)` modulo `modulus`.
    fn evaluate_derivative(f: &[Z], x: &Z, modulus: &Z) -> Z {
        let derivative: Vec<Z> = f
            .iter()
            .enumerate()
            .skip(1)
            .map(|(degree, c)| c * Z::from(degree))
            .collect();
        Self::evaluate(&derivative, x, modulus)
    }

    /// The prime powers `p^k` exactly dividing `n`, as `(p, k)`.
    fn prime_powers(mut n: u64) -> Vec<(u64, u32)> {
        let mut powers = Vec::new();
        let mut p = 2;
        while p <= n / p {
            let mut exponent = 0;
            while n.is_multiple_of(p) {
                n /= p;
                exponent += 1;
            }
            if exponent > 0 {
                powers.push((p, exponent));
            }
            p += 1;
        }
        if n > 1 {
            powers.push((n, 1));
        }
        powers
    }

    /// The roots of `f` modulo `p^k`, lifted from the roots modulo `p` one
    /// power at a time. A root `r` modulo `p^j` with `f'(r) \not\equiv 0`
    /// lifts in exactly one way; otherwise every lift `r + t p^j` is a
    /// root or none is. `None` when there are too many to list.
    fn roots_modulo_prime_power(f: &[Z], p: u64, k: u32) -> Option<Vec<Z>> {
        let prime = PrimeResidues { p: Z::from(p) };
        let mut roots = prime.roots(f)?;
        let mut modulus = prime.p.clone();
        for _ in 1..k {
            let next = &modulus * &prime.p;
            let mut lifted = Vec::new();
            for root in roots {
                let value = Self::evaluate(f, &root, &next);
                let slope = Self::evaluate_derivative(f, &root, &prime.p);
                if slope != Z::ZERO {
                    let step = (-(value / &modulus) * prime.invert(&slope)).mod_floor(&prime.p);
                    lifted.push(root + step * &modulus);
                } else if value == Z::ZERO {
                    if p > (Self::LISTED - lifted.len()) as u64 {
                        return None;
                    }
                    lifted.extend((0..p).map(|step| &root + Z::from(step) * &modulus));
                }
            }
            roots = lifted;
            modulus = next;
        }
        (roots.len() <= Self::LISTED).then_some(roots)
    }

    /// The roots of `f` modulo `n`, in `[0, n)` and in increasing order,
    /// or `None` when there are too many to list.
    fn roots(f: &[Z], n: u64) -> Option<Vec<Z>> {
        let mut roots = vec![Z::ZERO];
        let mut modulus = Z::from(1);
        for (p, k) in Self::prime_powers(n) {
            let power = Z::from(p).pow(k);
            let local = Self::roots_modulo_prime_power(f, p, k)?;
            if roots.len().saturating_mul(local.len()) > Self::LISTED {
                return None;
            }
            // NOTE: the Chinese remainder theorem. `u` is the inverse of
            // `modulus` modulo `power`, so `r + modulus u (s - r)` is `r`
            // modulo `modulus` and `s` modulo `power`.
            let u = modulus.extended_gcd(&power).x;
            let next = &modulus * &power;
            roots = roots
                .iter()
                .flat_map(|r| {
                    local
                        .iter()
                        .map(|s| (r + &modulus * &u * (s - r)).mod_floor(&next))
                        .collect::<Vec<_>>()
                })
                .collect();
            modulus = next;
        }
        roots.sort();
        Some(roots)
    }
}

/// Solves polynomial equations in one unknown in
/// `\mathbb{Z} / n\mathbb{Z}`, when the coefficients are constants. The
/// ring has zero divisors for composite `n`, so a polynomial may have more
/// roots than its degree: the solver finds the roots modulo each prime
/// power dividing `n` and combines them. When the coefficients depend on
/// other symbols, or the roots are too many to list, the equation is
/// returned as a condition.
#[derive(Default)]
pub struct CongruenceSolver<const M: u64>;

impl<const M: u64> CongruenceSolver<M> {
    /// The solver modulo `M`.
    pub fn new() -> Self {
        Self
    }
}

impl<const M: u64> Solver for CongruenceSolver<M> {
    type Expr = RingExpr<IntegersModulo<M>>;

    fn solve(
        &self,
        equation: Equation<Self::Expr>,
        unknown: &Symbol<Zn<M>>,
    ) -> SolutionSet<Self::Expr> {
        let p = Polynomial::<IntegersModulo<M>>::of_equation(equation);
        if p == Polynomial::zero() {
            return SolutionSet::All;
        }
        // NOTE: `f` is read off term by term; a term in another symbol
        // makes the coefficients depend on that symbol.
        let mut f: Vec<Z> = Vec::new();
        for (monomial, coefficient) in p.clone().into_terms() {
            let degree = match monomial.0.iter().next() {
                None => 0,
                Some((symbol, exponent)) if symbol == unknown && monomial.0.len() == 1 => {
                    exponent.get()
                }
                Some(_) => return p.into_condition(),
            };
            f.resize(f.len().max(degree + 1), Z::ZERO);
            f[degree] = coefficient.into_representative();
        }
        match Congruence::roots(&f, M) {
            Some(roots) => SolutionSet::Finite(
                roots
                    .into_iter()
                    .map(|root| RingExpr::Const(Quotient::new(root)))
                    .collect(),
            ),
            None => p.into_condition(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn equation<const M: u64>(src: &str) -> Equation<RingExpr<IntegersModulo<M>>> {
        src.parse().unwrap()
    }

    fn x<const M: u64>() -> Symbol<Zn<M>> {
        Symbol::new("x")
    }

    fn class<const M: u64>(value: u64) -> RingExpr<IntegersModulo<M>> {
        RingExpr::Const(Quotient::new(Z::from(value)))
    }

    fn holds<const M: u64>(equation: Equation<RingExpr<IntegersModulo<M>>>) -> bool {
        Polynomial::of_equation(equation) == Polynomial::zero()
    }

    /// Checks that the solver returns exactly the residues that satisfy
    /// `src`, by trying every residue modulo `M`.
    fn assert_solves_exactly<const M: u64>(src: &str) {
        let expected: Vec<_> = (0..M)
            .map(class::<M>)
            .filter(|value| holds(equation::<M>(src).substituted(x(), value)))
            .collect();
        let solved = match equation::<M>(src).solve_for(&x(), &CongruenceSolver::new()) {
            SolutionSet::Finite(roots) => roots,
            SolutionSet::All => (0..M).map(class::<M>).collect(),
            SolutionSet::Condition(condition) => panic!("`{src}` came back as {condition:?}"),
        };
        assert_eq!(solved, expected, "{src} modulo {M}");
    }

    const EQUATIONS: [&str; 10] = [
        "x^2 = 1",
        "x^2 = 0",
        "x^2 + x = 0",
        "x^3 - x = 0",
        "2*x = 1",
        "2*x = 4",
        "6*x = 0",
        "x^2 + 1 = 0",
        "x^4 + 3*x^2 + 2 = 5*x",
        "x = x",
    ];

    #[test]
    fn roots_are_exactly_the_residues_that_satisfy_the_congruence() {
        for src in EQUATIONS {
            assert_solves_exactly::<1>(src);
            assert_solves_exactly::<2>(src);
            assert_solves_exactly::<7>(src);
            assert_solves_exactly::<8>(src);
            assert_solves_exactly::<12>(src);
            assert_solves_exactly::<27>(src);
            assert_solves_exactly::<49>(src);
            assert_solves_exactly::<360>(src);
        }
    }

    #[test]
    fn a_square_has_four_square_roots_modulo_a_product_of_two_odd_primes() {
        let SolutionSet::Finite(roots) =
            equation::<77>("x^2 = 4").solve_for(&x(), &CongruenceSolver::new())
        else {
            panic!("the congruence was not solved");
        };
        assert_eq!(roots, [2, 9, 68, 75].map(class::<77>));
    }

    #[test]
    fn roots_modulo_a_large_prime_are_found_without_trying_every_residue() {
        const P: u64 = 1_000_000_007;
        let SolutionSet::Finite(roots) =
            equation::<P>("x^3 - 6*x^2 + 11*x = 6").solve_for(&x(), &CongruenceSolver::new())
        else {
            panic!("the congruence was not solved");
        };
        assert_eq!(roots, [1, 2, 3].map(class::<P>));

        let SolutionSet::Finite(roots) =
            equation::<P>("x^2 = 2").solve_for(&x(), &CongruenceSolver::new())
        else {
            panic!("the congruence was not solved");
        };
        assert_eq!(roots.len(), 2);
        for root in roots {
            assert!(holds(equation::<P>("x^2 = 2").substituted(x(), &root)));
        }
    }

    #[test]
    fn simple_roots_lift_to_the_square_of_a_large_prime() {
        const Q: u64 = 1_000_003 * 1_000_003;
        let SolutionSet::Finite(roots) =
            equation::<Q>("x^2 = 9").solve_for(&x(), &CongruenceSolver::new())
        else {
            panic!("the congruence was not solved");
        };
        assert_eq!(roots, [3, Q - 3].map(class::<Q>));
    }

    #[test]
    fn roots_too_many_to_list_are_a_condition() {
        const Q: u64 = 1_000_003 * 1_000_003;
        assert!(matches!(
            equation::<Q>("x^2 = 0").solve_for(&x(), &CongruenceSolver::new()),
            SolutionSet::Condition(_)
        ));
    }

    #[test]
    fn coefficients_that_depend_on_other_symbols_are_a_condition() {
        assert!(matches!(
            equation::<12>("a*x = 1").solve_for(&x(), &CongruenceSolver::new()),
            SolutionSet::Condition(_)
        ));
    }
}
