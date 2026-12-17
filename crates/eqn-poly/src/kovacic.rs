//! Liouvillian solutions of second-order linear differential equations
//! with rational-function coefficients over the rationals, by the first
//! case of Kovacic's algorithm: solutions `y` whose logarithmic derivative
//! `y' / y` is a rational function, over the rationals or over the
//! algebraic numbers.

use eqn_algebra::differential::DifferentialRing;
use eqn_algebra::field::Field;
use eqn_algebra::field::fraction::{Frac, Fraction, FractionField};
use eqn_algebra::matrix::Matrix;
use eqn_algebra::number::{Q, QAdd, QMul};
use eqn_algebra::ring::domain::UniqueFactorizationDomain;
use eqn_algebra::ring::{Ring, RingElem, SemiRing};
use eqn_core::quotient::Quotient;
use eqn_core::set::Z;

use crate::algebraic::{Algebraic, AlgebraicNumbers};
use crate::ore::{Differentiation, OrePolynomial};
use crate::univariate::{Univariate, UnivariateRing};

type Rationals = (QAdd, QMul);
type Polynomials = UnivariateRing<Rationals>;
type Functions = FractionField<Polynomials>;
type FunctionsOver<K> = FractionField<UnivariateRing<K>>;
type FunctionOver<K> = Frac<UnivariateRing<K>>;

/// A field of constants containing the rationals, in which the first case
/// of Kovacic's algorithm looks for the exponents and the poles of
/// `y' / y`.
pub trait LiouvillianConstants: Field {
    /// The rational `q` as a constant.
    fn rational(q: Q) -> RingElem<Self>;

    /// A square root of `a`, if the field has one.
    fn square_root(a: &RingElem<Self>) -> Option<RingElem<Self>>;

    /// The natural number that `a` is, if it is one.
    fn natural(a: &RingElem<Self>) -> Option<usize>;

    /// The roots of the irreducible `p`, if the field has all of them.
    fn roots(p: &Univariate<Rationals>) -> Option<Vec<RingElem<Self>>>;
}

/// The rationals: square roots of squares, and the root of a linear
/// polynomial.
impl LiouvillianConstants for Rationals {
    fn rational(q: Q) -> Q {
        q
    }

    fn square_root(a: &Q) -> Option<Q> {
        let fraction = a.representative();
        let root = |n: &Z| (*n >= Z::from(0)).then(|| n.sqrt()).filter(|r| r * r == *n);
        let numerator = root(fraction.numerator())?;
        let denominator = root(fraction.denominator())?;
        Some(Quotient::new(Fraction::new(numerator, denominator)))
    }

    fn natural(a: &Q) -> Option<usize> {
        let fraction = a.representative();
        match *fraction.denominator() == Z::from(1) {
            true => usize::try_from(fraction.numerator()).ok(),
            false => None,
        }
    }

    fn roots(p: &Univariate<Rationals>) -> Option<Vec<Q>> {
        let [constant, slope] = p.coefficients() else {
            return None;
        };
        let root = Rationals::multiply(constant.clone(), Rationals::invert(slope.clone()));
        Some(vec![Rationals::negate(root)])
    }
}

/// The algebraic numbers, which have every square root and every root.
impl LiouvillianConstants for AlgebraicNumbers {
    fn rational(q: Q) -> Algebraic {
        Algebraic::from(q)
    }

    fn square_root(a: &Algebraic) -> Option<Algebraic> {
        Some(a.square_root())
    }

    fn natural(a: &Algebraic) -> Option<usize> {
        match a.is_real() {
            true => Rationals::natural(&a.real().as_rational()?),
            false => None,
        }
    }

    fn roots(p: &Univariate<Rationals>) -> Option<Vec<Algebraic>> {
        Some(Algebraic::roots_of(p))
    }
}

/// What is known about the Liouvillian solutions of `L \cdot y = 0` for a
/// differential operator `L` of order two over `\mathbb{Q}(x)`, searched
/// with the constants `K`.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq; FunctionOver<K>)]
pub enum LiouvillianSolution<K: LiouvillianConstants> {
    /// A rational function `u` over `K` such that `y = \exp \int u` is a
    /// solution: `L = M \cdot (\partial - u)` for an operator `M` of order
    /// one.
    Exponential(FunctionOver<K>),
    /// A proof that zero is the only Liouvillian solution: the orders of
    /// the poles rule out every case of Kovacic's theorem.
    Nonexistent,
    /// Neither: either there is no solution with `y' / y` in `K(x)` and a
    /// solution algebraic over that of higher degree is not ruled out, or
    /// the search needs constants outside `K`.
    Undecided,
}

/// The equation `z'' = r z` with `r = numerator / denominator` in lowest
/// terms and nonzero.
struct ReducedEquation {
    numerator: Univariate<Rationals>,
    denominator: Univariate<Rationals>,
}

/// One choice at a pole `c`: the exponent `\alpha_c` and the part of
/// `z' / z` with poles at `c`.
type FiniteChoice<K> = (RingElem<K>, FunctionOver<K>);

/// One choice at infinity: the exponent `\alpha_\infty` and the polynomial
/// part of `z' / z`.
type InfiniteChoice<K> = (RingElem<K>, Univariate<K>);

impl ReducedEquation {
    /// `a / b`.
    fn ratio<K: Field>(a: &RingElem<K>, b: &RingElem<K>) -> RingElem<K> {
        K::multiply(a.clone(), K::invert(b.clone()))
    }

    /// `a - b`.
    fn difference<K: Field>(a: RingElem<K>, b: RingElem<K>) -> RingElem<K> {
        K::add(a, K::negate(b))
    }

    /// `n / 2`.
    fn half<K: Field>(n: usize) -> RingElem<K> {
        Self::ratio::<K>(&K::from_usize(n), &K::from_usize(2))
    }

    /// `numerator / denominator`.
    fn fraction<K: Field>(numerator: Univariate<K>, denominator: Univariate<K>) -> FunctionOver<K> {
        Quotient::new(Fraction::new(numerator, denominator))
    }

    /// `p` with its coefficients as constants of `K`.
    fn embedded<K: LiouvillianConstants>(p: &Univariate<Rationals>) -> Univariate<K> {
        Univariate::new(p.coefficients().iter().cloned().map(K::rational).collect())
    }

    /// The two roots `1/2 \pm 1/2 \sqrt{1 + 4 b}` of
    /// `\alpha (\alpha - 1) = b`, if they are in `K`.
    fn exponents<K: LiouvillianConstants>(b: &RingElem<K>) -> Option<[RingElem<K>; 2]> {
        let discriminant = K::add(K::one(), K::multiply(K::from_usize(4), b.clone()));
        let half_root = K::multiply(Self::half::<K>(1), K::square_root(&discriminant)?);
        Some([
            K::add(Self::half::<K>(1), half_root.clone()),
            Self::difference::<K>(Self::half::<K>(1), half_root),
        ])
    }

    /// The first `terms` coefficients of the power series `a / b` at zero,
    /// for `b(0) \ne 0`.
    fn series<K: Field>(a: &[RingElem<K>], b: &[RingElem<K>], terms: usize) -> Vec<RingElem<K>> {
        let mut quotient: Vec<RingElem<K>> = Vec::with_capacity(terms);
        for k in 0..terms {
            let known = (1..=k.min(b.len() - 1)).fold(K::zero(), |sum, i| {
                K::add(sum, K::multiply(b[i].clone(), quotient[k - i].clone()))
            });
            let target = Self::difference::<K>(a.get(k).cloned().unwrap_or_else(K::zero), known);
            quotient.push(Self::ratio::<K>(&target, &b[0]));
        }
        quotient
    }

    /// The power series `w` with `w^2 = q` up to the length of `q`, if its
    /// constant term is in `K`.
    fn series_square_root<K: LiouvillianConstants>(q: &[RingElem<K>]) -> Option<Vec<RingElem<K>>> {
        let leading = K::square_root(&q[0])?;
        let double = K::multiply(K::from_usize(2), leading.clone());
        let mut w = vec![leading];
        for k in 1..q.len() {
            let cross = (1..k).fold(K::zero(), |sum, i| {
                K::add(sum, K::multiply(w[i].clone(), w[k - i].clone()))
            });
            w.push(Self::ratio::<K>(
                &Self::difference::<K>(q[k].clone(), cross),
                &double,
            ));
        }
        Some(w)
    }

    /// The coefficients of `p(c + h)` as a polynomial in `h`.
    fn shifted<K: Field>(p: &Univariate<K>, c: &RingElem<K>) -> Vec<RingElem<K>> {
        let step: Univariate<K> = Univariate::new(vec![c.clone(), K::one()]);
        p.coefficients()
            .iter()
            .rev()
            .fold(Univariate::zero(), |sum, a| {
                sum * step.clone() + Univariate::constant(a.clone())
            })
            .into_coefficients()
    }

    /// The order of `r` at infinity: the degree of the denominator minus
    /// that of the numerator.
    fn order_at_infinity(&self) -> isize {
        // NOTE: degrees of polynomials in memory are far below
        // `isize::MAX`.
        let degree = |p: &Univariate<Rationals>| p.degree().unwrap_or(0) as isize;
        degree(&self.denominator) - degree(&self.numerator)
    }

    /// The choices at the pole `c` of the even order `multiplicity`.
    /// `None` when they are not in `K`.
    fn choices_at<K: LiouvillianConstants>(
        &self,
        pole: &RingElem<K>,
        multiplicity: usize,
    ) -> Option<Vec<FiniteChoice<K>>> {
        let local: Univariate<K> = Univariate::new(vec![K::negate(pole.clone()), K::one()]);
        let power = |n: usize| (0..n).fold(Univariate::one(), |product, _| product * local.clone());
        // NOTE: `r = h^{-2 \nu} q(h)` with `h = x - c` and `q(0) \ne 0`.
        let nu = multiplicity / 2;
        let cofactor = Self::shifted::<K>(&Self::embedded::<K>(&self.denominator), pole)
            .split_off(multiplicity);
        let q = Self::series::<K>(
            &Self::shifted::<K>(&Self::embedded::<K>(&self.numerator), pole),
            &cofactor,
            nu,
        );
        if nu == 1 {
            let simple = |alpha: RingElem<K>| {
                let part = Self::fraction::<K>(Univariate::constant(alpha.clone()), local.clone());
                (alpha, part)
            };
            return Some(Self::exponents::<K>(&q[0])?.map(simple).into());
        }
        // NOTE: `\sqrt{r} = h^{-\nu} w(h)`. With the sign `s`, the part of
        // `z' / z` at the pole is `s (w_0 h^{-\nu} + ... + w_{\nu - 2} h^{-2})`
        // plus `\alpha / h` for `\alpha = s w_{\nu - 1} + \nu / 2`.
        let w = Self::series_square_root::<K>(&q)?;
        let choice = |negative: bool| {
            let signed = |a: &RingElem<K>| match negative {
                true => K::negate(a.clone()),
                false => a.clone(),
            };
            let alpha = K::add(signed(&w[nu - 1]), Self::half::<K>(nu));
            let part = w[..nu - 1].iter().enumerate().fold(
                Self::fraction::<K>(Univariate::constant(alpha.clone()), local.clone()),
                |sum, (i, a)| {
                    let term = Self::fraction::<K>(Univariate::constant(signed(a)), power(nu - i));
                    FunctionsOver::<K>::add(sum, term)
                },
            );
            (alpha, part)
        };
        Some(vec![choice(false), choice(true)])
    }

    /// The choices at the poles in the roots of the irreducible `factor`
    /// of the denominator, of the given multiplicity, which is one or
    /// even: one list of choices for each pole, or one for all the roots
    /// together. `None` when they are not in `K`.
    fn finite_choices<K: LiouvillianConstants>(
        &self,
        factor: &Univariate<Rationals>,
        multiplicity: usize,
    ) -> Option<Vec<Vec<FiniteChoice<K>>>> {
        if multiplicity == 1 {
            // NOTE: the exponent at a simple pole is one, so the conjugate
            // roots of `p` together contribute `p' / p` and `\deg p`.
            let degree = K::from_usize(factor.degree()?);
            let part = Self::fraction::<K>(
                Self::embedded::<K>(&factor.clone().derive()),
                Self::embedded::<K>(factor),
            );
            return Some(vec![vec![(degree, part)]]);
        }
        K::roots(factor)?
            .iter()
            .map(|pole| self.choices_at::<K>(pole, multiplicity))
            .collect()
    }

    /// The choices at infinity, where the order of `r` is even or above
    /// two. `None` when they are not in `K`.
    fn infinite_choices<K: LiouvillianConstants>(&self) -> Option<Vec<InfiniteChoice<K>>> {
        let order = self.order_at_infinity();
        if order > 2 {
            return Some(vec![
                (K::zero(), Univariate::zero()),
                (K::one(), Univariate::zero()),
            ]);
        }
        let numerator = Self::embedded::<K>(&self.numerator);
        let denominator = Self::embedded::<K>(&self.denominator);
        if order == 2 {
            let b = Self::ratio::<K>(numerator.leading()?, denominator.leading()?);
            let flat = |alpha: RingElem<K>| (alpha, Univariate::zero());
            return Some(Self::exponents::<K>(&b)?.map(flat).into());
        }
        // NOTE: `r = x^{2 \nu} q(1 / x)` and `\sqrt{r} = x^\nu w(1 / x)`.
        // With the sign `s`, the polynomial part of `z' / z` is
        // `s (w_0 x^\nu + ... + w_\nu)` and
        // `\alpha = s w_{\nu + 1} - \nu / 2`.
        let nu = order.unsigned_abs() / 2;
        let reversed = |p: &Univariate<K>| -> Vec<RingElem<K>> {
            p.coefficients().iter().rev().cloned().collect()
        };
        let q = Self::series::<K>(&reversed(&numerator), &reversed(&denominator), nu + 2);
        let w = Self::series_square_root::<K>(&q)?;
        let choice = |negative: bool| {
            let signed = |a: &RingElem<K>| match negative {
                true => K::negate(a.clone()),
                false => a.clone(),
            };
            let alpha = Self::difference::<K>(signed(&w[nu + 1]), Self::half::<K>(nu));
            let polynomial = Univariate::new(w[..=nu].iter().rev().map(signed).collect());
            (alpha, polynomial)
        };
        Some(vec![choice(false), choice(true)])
    }

    /// A nonzero polynomial `P` of degree at most `degree` with
    /// `P'' + 2 \omega P' + potential \cdot P = 0`, if there is one.
    fn polynomial_factor<K: LiouvillianConstants>(
        omega: &FunctionOver<K>,
        potential: &FunctionOver<K>,
        degree: usize,
    ) -> Option<Univariate<K>> {
        let integral =
            |p: Univariate<K>| -> FunctionOver<K> { Quotient::new(Fraction::integral(p)) };
        let monomial = |k: usize, c: usize| -> FunctionOver<K> {
            let mut coefficients = vec![K::zero(); k];
            coefficients.push(K::from_usize(c));
            integral(Univariate::new(coefficients))
        };
        // NOTE: the images of `1, x, ..., x^d`, cleared of the denominators
        // of `\omega` and of the potential, are polynomials, and `P` is a
        // linear relation between them.
        let clearing = integral(
            omega.representative().denominator().clone()
                * potential.representative().denominator().clone(),
        );
        let images: Option<Vec<Vec<RingElem<K>>>> = (0..=degree)
            .map(|k| {
                let second = match k {
                    0 | 1 => FunctionsOver::<K>::zero(),
                    _ => monomial(k - 2, k * (k - 1)),
                };
                let first = match k {
                    0 => FunctionsOver::<K>::zero(),
                    _ => FunctionsOver::<K>::multiply(monomial(k - 1, 2 * k), omega.clone()),
                };
                let image = FunctionsOver::<K>::add(
                    FunctionsOver::<K>::add(second, first),
                    FunctionsOver::<K>::multiply(monomial(k, 1), potential.clone()),
                );
                let cleared =
                    FunctionsOver::<K>::multiply(image, clearing.clone()).into_representative();
                let (polynomial, rest) = cleared.numerator().clone().div_rem(cleared.denominator());
                rest.is_zero().then(|| polynomial.into_coefficients())
            })
            .collect();
        let images = images?;
        let height = images.iter().map(Vec::len).max()?;
        if height == 0 {
            return Some(Univariate::one());
        }
        let rows = (0..height)
            .map(|i| {
                images
                    .iter()
                    .map(|image| image.get(i).cloned().unwrap_or_else(K::zero))
                    .collect()
            })
            .collect();
        let relation = Matrix::<K>::from_rows(rows).kernel().into_iter().next()?;
        Some(Univariate::new(relation))
    }

    /// A `z' / z` in `K(x)` built from one choice at every place, if the
    /// choices leave a polynomial factor of `z` that exists.
    fn candidate<K: LiouvillianConstants>(
        &self,
        finite: &[&FiniteChoice<K>],
        infinite: &InfiniteChoice<K>,
    ) -> Option<FunctionOver<K>> {
        let weight = finite
            .iter()
            .fold(K::zero(), |sum, (alpha, _)| K::add(sum, alpha.clone()));
        let degree = K::natural(&Self::difference::<K>(infinite.0.clone(), weight))?;
        // NOTE: `z = P \exp \int \omega` solves `z'' = r z` exactly when
        // `P'' + 2 \omega P' + (\omega' + \omega^2 - r) P = 0`.
        let omega = finite.iter().fold(
            Quotient::new(Fraction::integral(infinite.1.clone())),
            |sum, (_, part)| FunctionsOver::<K>::add(sum, part.clone()),
        );
        let r = Self::fraction::<K>(
            Self::embedded::<K>(&self.numerator),
            Self::embedded::<K>(&self.denominator),
        );
        let potential = FunctionsOver::<K>::add(
            FunctionsOver::<K>::add(
                FunctionsOver::<K>::derive(omega.clone(), &()),
                FunctionsOver::<K>::multiply(omega.clone(), omega.clone()),
            ),
            FunctionsOver::<K>::negate(r),
        );
        let polynomial = Self::polynomial_factor::<K>(&omega, &potential, degree)?;
        let logarithmic = Self::fraction::<K>(polynomial.clone().derive(), polynomial);
        Some(FunctionsOver::<K>::add(omega, logarithmic))
    }

    /// What is known about the Liouvillian solutions of `z'' = r z`, with
    /// `z' / z` in place of `y' / y`.
    fn solution<K: LiouvillianConstants>(&self) -> LiouvillianSolution<K> {
        let poles = Polynomials::factor(self.denominator.clone()).factors;
        let orders: Vec<usize> = poles.iter().map(|(_, m)| m.get()).collect();
        let at_infinity = self.order_at_infinity();
        // NOTE: the necessary conditions of Kovacic's theorem for a
        // solution with `z' / z` algebraic of degree 1, of degree 2, and
        // of degree 4, 6 or 12.
        let first = orders.iter().all(|m| *m == 1 || m % 2 == 0)
            && (at_infinity % 2 == 0 || at_infinity > 2);
        let second = orders.iter().any(|m| *m == 2 || (*m > 2 && m % 2 == 1));
        let third = orders.iter().all(|m| *m <= 2) && at_infinity >= 2;
        let otherwise = match second || third {
            true => LiouvillianSolution::Undecided,
            false => LiouvillianSolution::Nonexistent,
        };
        if !first {
            return otherwise;
        }
        let finite: Option<Vec<Vec<Vec<FiniteChoice<K>>>>> = poles
            .iter()
            .map(|(factor, m)| self.finite_choices::<K>(factor, m.get()))
            .collect();
        let (Some(finite), Some(infinite)) = (finite, self.infinite_choices::<K>()) else {
            return LiouvillianSolution::Undecided;
        };
        let mut families: Vec<Vec<&FiniteChoice<K>>> = vec![Vec::new()];
        for choices in finite.iter().flatten() {
            families = families
                .into_iter()
                .flat_map(|family| {
                    choices.iter().map(move |choice| {
                        let mut longer = family.clone();
                        longer.push(choice);
                        longer
                    })
                })
                .collect();
        }
        families
            .iter()
            .flat_map(|family| infinite.iter().map(move |choice| (family, choice)))
            .find_map(|(family, choice)| self.candidate::<K>(family, choice))
            .map_or(otherwise, LiouvillianSolution::Exponential)
    }
}

impl OrePolynomial<Differentiation<Functions>> {
    /// What is known about the Liouvillian solutions of `self \cdot y = 0`
    /// for an operator of order two, by the first case of Kovacic's
    /// algorithm: a solution with `y' / y` in `\mathbb{Q}(x)`, found
    /// whenever one exists and the exponents and the poles of order above
    /// one are rational.
    ///
    /// # Panics
    ///
    /// Panics if the order of `self` is not two.
    pub fn liouvillian_solution(&self) -> LiouvillianSolution<Rationals> {
        self.liouvillian_solution_over()
    }

    /// What is known about the Liouvillian solutions of `self \cdot y = 0`
    /// for an operator of order two, by the first case of Kovacic's
    /// algorithm over the algebraic numbers: a solution with `y' / y` a
    /// rational function with algebraic coefficients, found whenever one
    /// exists.
    ///
    /// # Panics
    ///
    /// Panics if the order of `self` is not two.
    pub fn algebraic_liouvillian_solution(&self) -> LiouvillianSolution<AlgebraicNumbers> {
        self.liouvillian_solution_over()
    }

    /// The first case of Kovacic's algorithm with the constants `K`.
    fn liouvillian_solution_over<K: LiouvillianConstants>(&self) -> LiouvillianSolution<K> {
        let [c, b, a] = self.coefficients() else {
            panic!("Kovacic's algorithm is for operators of order two");
        };
        // NOTE: `y = z \exp(-\int p / 2)` turns `y'' + p y' + q y = 0`
        // into `z'' = r z` with `r = p^2 / 4 + p' / 2 - q`.
        let leading = Functions::invert(a.clone());
        let half = Quotient::new(Fraction::integral(Univariate::constant(
            ReducedEquation::half::<Rationals>(1),
        )));
        let shift = Functions::multiply(half, Functions::multiply(b.clone(), leading.clone()));
        let r = Functions::add(
            Functions::add(
                Functions::multiply(shift.clone(), shift.clone()),
                Functions::derive(shift.clone(), &()),
            ),
            Functions::negate(Functions::multiply(c.clone(), leading)),
        );
        let shift = shift.into_representative();
        let shift = ReducedEquation::fraction::<K>(
            ReducedEquation::embedded::<K>(shift.numerator()),
            ReducedEquation::embedded::<K>(shift.denominator()),
        );
        let back = |u: FunctionOver<K>| {
            FunctionsOver::<K>::add(u, FunctionsOver::<K>::negate(shift.clone()))
        };
        if r == Functions::zero() {
            return LiouvillianSolution::Exponential(back(FunctionsOver::<K>::zero()));
        }
        let fraction = r.into_representative();
        let reduced = ReducedEquation {
            numerator: fraction.numerator().clone(),
            denominator: fraction.denominator().clone(),
        };
        match reduced.solution::<K>() {
            LiouvillianSolution::Exponential(u) => LiouvillianSolution::Exponential(back(u)),
            unknown => unknown,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Polynomial;

    type Operator = OrePolynomial<Differentiation<Functions>>;
    type Function = Frac<Polynomials>;

    fn over_q(src: &str) -> Univariate<Rationals> {
        Univariate::try_from(src.parse::<Polynomial<Rationals>>().unwrap()).unwrap()
    }

    fn function(numerator: &str, denominator: &str) -> Function {
        Quotient::new(Fraction::new(over_q(numerator), over_q(denominator)))
    }

    /// The operator `\partial^2 - r` of the equation `y'' = r y`.
    fn reduced(numerator: &str, denominator: &str) -> Operator {
        Operator::new(vec![
            Functions::negate(function(numerator, denominator)),
            Functions::zero(),
            Functions::one(),
        ])
    }

    /// `\partial - u`, which annihilates `\exp \int u`.
    fn annihilator(u: Function) -> Operator {
        Operator::new(vec![Functions::negate(u), Functions::one()])
    }

    /// Whether `\exp \int u` is found for `operator` with a `u` that the
    /// operator is right divisible by.
    fn finds_a_right_factor(operator: &Operator) -> bool {
        match operator.liouvillian_solution() {
            LiouvillianSolution::Exponential(u) => {
                operator.clone().right_div_rem(&annihilator(u)).1 == Operator::zero()
            }
            _ => false,
        }
    }

    #[test]
    fn the_airy_equation_has_no_liouvillian_solution() {
        assert_eq!(
            reduced("x", "1").liouvillian_solution(),
            LiouvillianSolution::Nonexistent
        );
        assert_eq!(
            reduced("x^3 + 1", "1").liouvillian_solution(),
            LiouvillianSolution::Nonexistent
        );
    }

    #[test]
    fn exponentials_of_polynomials_are_found() {
        // NOTE: `e^{\pm x}`, `e^{x^2 / 2}`, `x e^{x^2 / 2}` and
        // `e^{x^3 / 3}`.
        for r in ["1", "4", "x^2 + 1", "x^2 + 3", "x^4 + 2*x"] {
            assert!(finds_a_right_factor(&reduced(r, "1")), "y'' = ({r}) y");
        }
    }

    #[test]
    fn powers_and_essential_singularities_are_found() {
        // NOTE: `x^2`, `x^{1/2}`, `e^{1/x}`, `x^2 - 2` and
        // `e^x / x`.
        for (numerator, denominator) in [
            ("2", "x^2"),
            ("0 - 1", "4*x^2"),
            ("2*x + 1", "x^4"),
            ("2", "x^2 - 2"),
            ("x^2 - 2*x + 2", "x^2"),
        ] {
            let operator = reduced(numerator, denominator);
            assert!(
                finds_a_right_factor(&operator),
                "y'' = ({numerator}) / ({denominator}) y"
            );
        }
    }

    #[test]
    fn the_solution_of_a_vanishing_reduced_equation_is_a_polynomial() {
        assert!(finds_a_right_factor(&reduced("0", "1")));
    }

    #[test]
    fn a_product_of_first_order_operators_with_rational_poles_has_its_factor_found() {
        let functions = [
            function("0", "1"),
            function("1", "1"),
            function("x", "1"),
            function("1", "x"),
            function("0 - 3", "2*x"),
            function("x^2 + 1", "x - 1"),
            function("1", "x^2"),
            function("2*x", "x^2 - 1"),
            function("1", "x^3 - x^2"),
        ];
        for u in &functions {
            for v in &functions {
                let operator = annihilator(v.clone()) * annihilator(u.clone());
                assert!(finds_a_right_factor(&operator), "v = {v:?}, u = {u:?}");
            }
        }
    }

    #[test]
    fn scaling_the_operator_keeps_the_solution() {
        let operator = Operator::coefficient(function("x^2 + 1", "x"))
            * annihilator(function("1", "x"))
            * annihilator(function("x", "1"));
        assert!(finds_a_right_factor(&operator));
    }

    #[test]
    fn irrational_exponents_are_left_undecided() {
        // NOTE: `y'' = y / x^2` has the solutions `x^{(1 \pm \sqrt{5}) / 2}`.
        assert_eq!(
            reduced("1", "x^2").liouvillian_solution(),
            LiouvillianSolution::Undecided
        );
    }

    #[test]
    fn an_irrational_leading_coefficient_is_left_undecided() {
        // NOTE: `y'' = -y` has the solutions `e^{\pm i x}`.
        assert_eq!(
            reduced("0 - 1", "1").liouvillian_solution(),
            LiouvillianSolution::Undecided
        );
    }

    #[test]
    fn a_pole_of_odd_order_above_two_leaves_only_the_second_case_open() {
        assert_eq!(
            reduced("1", "x^3").liouvillian_solution(),
            LiouvillianSolution::Undecided
        );
    }

    #[test]
    #[should_panic(expected = "Kovacic's algorithm is for operators of order two")]
    fn an_operator_of_order_one_is_rejected() {
        annihilator(function("1", "x")).liouvillian_solution();
    }

    /// Whether `z' / z = u` solves `z'' = r z`, which is the Riccati
    /// equation `u' + u^2 = r`, for the solution found over the algebraic
    /// numbers.
    fn solves_riccati_over_the_algebraic_numbers(numerator: &str, denominator: &str) -> bool {
        type K = AlgebraicNumbers;
        let r = ReducedEquation::fraction::<K>(
            ReducedEquation::embedded::<K>(&over_q(numerator)),
            ReducedEquation::embedded::<K>(&over_q(denominator)),
        );
        match reduced(numerator, denominator).algebraic_liouvillian_solution() {
            LiouvillianSolution::Exponential(u) => {
                let square = FunctionsOver::<K>::multiply(u.clone(), u.clone());
                FunctionsOver::<K>::add(FunctionsOver::<K>::derive(u, &()), square) == r
            }
            _ => false,
        }
    }

    #[test]
    fn irrational_exponents_are_found_over_the_algebraic_numbers() {
        // NOTE: `y'' = y / x^2` has the solutions `x^{(1 \pm \sqrt{5}) / 2}`
        // and `y'' = -y / x^2` has `x^{(1 \pm \sqrt{3} i) / 2}`.
        assert!(solves_riccati_over_the_algebraic_numbers("1", "x^2"));
        assert!(solves_riccati_over_the_algebraic_numbers("0 - 1", "x^2"));
    }

    #[test]
    fn irrational_rates_are_found_over_the_algebraic_numbers() {
        // NOTE: `e^{\pm i x}` and `e^{\pm \sqrt{2} x}`.
        assert!(solves_riccati_over_the_algebraic_numbers("0 - 1", "1"));
        assert!(solves_riccati_over_the_algebraic_numbers("2", "1"));
    }

    #[test]
    fn irrational_poles_of_order_two_are_found_over_the_algebraic_numbers() {
        // NOTE: `z = 1 / (x^2 - 2)` solves `z'' = (6 x^2 + 4) / (x^2 - 2)^2 z`.
        assert_eq!(
            reduced("6 x^2 + 4", "x^4 - 4 x^2 + 4").liouvillian_solution(),
            LiouvillianSolution::Undecided
        );
        assert!(solves_riccati_over_the_algebraic_numbers(
            "6 x^2 + 4",
            "x^4 - 4 x^2 + 4"
        ));
    }

    #[test]
    fn what_the_rationals_find_the_algebraic_numbers_find() {
        for (numerator, denominator) in [("1", "1"), ("x^2 + 1", "1"), ("2", "x^2"), ("3", "4 x^2")]
        {
            assert!(
                finds_a_right_factor(&reduced(numerator, denominator)),
                "y'' = ({numerator}) / ({denominator}) y"
            );
            assert!(
                solves_riccati_over_the_algebraic_numbers(numerator, denominator),
                "y'' = ({numerator}) / ({denominator}) y"
            );
        }
    }

    #[test]
    fn the_airy_equation_has_no_liouvillian_solution_over_the_algebraic_numbers() {
        assert_eq!(
            reduced("x", "1").algebraic_liouvillian_solution(),
            LiouvillianSolution::Nonexistent
        );
    }
}
