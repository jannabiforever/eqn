//! Liouvillian solutions of second-order linear differential equations
//! with rational-function coefficients over the rationals, by Kovacic's
//! algorithm: solutions `y` whose logarithmic derivative `y' / y` is a
//! rational function or algebraic of degree 2, 4, 6 or 12 over the
//! rational functions, with constants in the rationals or in the
//! algebraic numbers.
//!
//! # Mental model
//!
//! A second-order equation `y'' = r y` has a solution `y = \exp \int \omega`
//! exactly when `\omega = y' / y` satisfies the Riccati equation
//! `\omega' + \omega^2 = r`. A Liouvillian solution is one for which
//! `\omega` is algebraic over `\mathbb{Q}(x)`, and Kovacic's theorem sorts
//! the possible `\omega` by how algebraic they are: rational (case one),
//! of degree two (case two), or of degree 4, 6 or 12 (case three, the
//! tetrahedral, octahedral and icosahedral groups). Each case is a finite
//! computation from the poles of `r` and its behavior at infinity, which fix
//! the possible exponents; a candidate is checked by solving for a
//! polynomial.
//!
//! # Why this shape
//!
//! The answer is a [`LiouvillianSolution`] with one variant per way the
//! search can end, so no outcome is confused with another. A solution of
//! each shape is described by data that can be checked: `\omega` itself
//! for an exponential, its two values for the second case, its minimal
//! polynomial for the third. [`LiouvillianSolution::Nonexistent`] is a
//! proof that no case has a solution, and
//! [`LiouvillianSolution::Undecided`] says only that the search needs
//! constants it was not given.
//!
//! The constants are a type parameter, [`LiouvillianConstants`], because
//! whether the search can be exhaustive depends on them. Over the algebraic
//! numbers every exponent and radicand the cases ask for exists, so the
//! answer is never `Undecided`; over the rationals the search is
//! exhaustive only where the exponents it meets are rational.
//!
//! # Examples
//!
//! Airy's equation `y'' = x y` has no Liouvillian solution, a fact that
//! the algorithm proves and not merely fails to find:
//!
//! ```
//! use eqn_algebra::field::fraction::{Frac, Fraction, FractionField};
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_core::quotient::Quotient;
//! use eqn_poly::Polynomial;
//! use eqn_poly::kovacic::LiouvillianSolution;
//! use eqn_poly::ore::{Differentiation, OrePolynomial};
//! use eqn_poly::univariate::{Univariate, UnivariateRing};
//!
//! type Rationals = (QAdd, QMul);
//! type D = Differentiation<FractionField<UnivariateRing<Rationals>>>;
//!
//! fn function(numerator: &str, denominator: &str) -> Frac<UnivariateRing<Rationals>> {
//!     let p =
//!         |s: &str| Univariate::try_from(s.parse::<Polynomial<Rationals>>().unwrap()).unwrap();
//!     Quotient::new(Fraction::new(p(numerator), p(denominator)))
//! }
//!
//! // y'' - r y, with r = x.
//! let airy = OrePolynomial::<D>::new(vec![
//!     function("-x", "1"),
//!     function("0", "1"),
//!     function("1", "1"),
//! ]);
//! assert_eq!(
//!     airy.liouvillian_solution(),
//!     LiouvillianSolution::Nonexistent
//! );
//!
//! // y'' - y has `y' / y = 1` among its solutions.
//! let exponential = OrePolynomial::<D>::new(vec![
//!     function("-1", "1"),
//!     function("0", "1"),
//!     function("1", "1"),
//! ]);
//! assert_eq!(exponential.liouvillian_solution().to_string(), "y'/y = 1");
//! ```
//!
//! The constants matter. `y'' = y / x^2` is solved by `x^{(1 \pm \sqrt{5}) /
//! 2}`, which the rationals describe as a pair and the algebraic numbers as the
//! two exponents:
//!
//! ```
//! use eqn_algebra::field::fraction::{Frac, Fraction, FractionField};
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_core::quotient::Quotient;
//! use eqn_poly::Polynomial;
//! use eqn_poly::kovacic::LiouvillianSolution;
//! use eqn_poly::ore::{Differentiation, OrePolynomial};
//! use eqn_poly::univariate::{Univariate, UnivariateRing};
//!
//! type Rationals = (QAdd, QMul);
//! type D = Differentiation<FractionField<UnivariateRing<Rationals>>>;
//!
//! fn function(numerator: &str, denominator: &str) -> Frac<UnivariateRing<Rationals>> {
//!     let p =
//!         |s: &str| Univariate::try_from(s.parse::<Polynomial<Rationals>>().unwrap()).unwrap();
//!     Quotient::new(Fraction::new(p(numerator), p(denominator)))
//! }
//!
//! let euler = OrePolynomial::<D>::new(vec![
//!     function("-1", "x^2"),
//!     function("0", "1"),
//!     function("1", "1"),
//! ]);
//!
//! assert!(matches!(
//!     euler.liouvillian_solution(),
//!     LiouvillianSolution::Quadratic { .. }
//! ));
//! assert_eq!(
//!     euler.algebraic_liouvillian_solution().to_string(),
//!     "y'/y = (1/2 + 1/2*sqrt(5))/x"
//! );
//! ```
//!
//! # See also
//!
//! - [`crate::ore`]: the operators this algorithm takes apart.
//! - [`crate::rational_solutions`]: rational solutions of equations of any
//!   order, the simplest solutions to look for first.
//! - [`crate::algebraic`]: the field of constants that completes the search.
//! - [`crate::constant_coefficients`]: the equations with constant
//!   coefficients, whose solutions are exponentials.

use std::fmt;

use eqn_algebra::differential::DifferentialRing;
use eqn_algebra::field::Field;
use eqn_algebra::field::fraction::{Frac, Fraction, FractionField};
use eqn_algebra::matrix::Matrix;
use eqn_algebra::number::{Q, QAdd, QMul};
use eqn_algebra::ring::domain::UniqueFactorizationDomain;
use eqn_algebra::ring::{Ring, RingElem, SemiRing};
use eqn_core::quotient::Quotient;
use eqn_core::set::Z;
use eqn_parser::{Assoc, Ast, Role, ToAst};

use crate::algebraic::{Algebraic, AlgebraicNumbers};
use crate::ore::{Differentiation, OrePolynomial};
use crate::univariate::{Univariate, UnivariateRing};

type Rationals = (QAdd, QMul);
type Polynomials = UnivariateRing<Rationals>;
type Functions = FractionField<Polynomials>;
type FunctionsOver<K> = FractionField<UnivariateRing<K>>;
type FunctionOver<K> = Frac<UnivariateRing<K>>;

/// A field of constants containing the rationals, in which Kovacic's
/// algorithm looks for the exponents and the poles of `y' / y`.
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
    /// Rational functions `a` and `b` over `K`, with `b` nonzero, such
    /// that both `y = \exp \int (a \pm \sqrt{b})` are solutions: `y' / y`
    /// is algebraic of degree at most two over `K(x)`.
    Quadratic {
        /// The half `a` of the sum of the two values of `y' / y`.
        rational: FunctionOver<K>,
        /// The square `b` of the half of their difference.
        radicand: FunctionOver<K>,
    },
    /// A monic polynomial `m` over `K(x)`, irreducible of degree 4, 6 or
    /// 12, such that `y = \exp \int \omega` is a solution for every root
    /// `\omega` of `m`: the minimal polynomial of `y' / y`, which is
    /// algebraic of that degree over `K(x)`.
    Algebraic(Univariate<FunctionsOver<K>>),
    /// A proof that zero is the only Liouvillian solution: no case of
    /// Kovacic's theorem has a solution.
    Nonexistent,
    /// Neither: the search needs constants outside `K`.
    Undecided,
}

impl<K: LiouvillianConstants> LiouvillianSolution<K>
where
    RingElem<K>: ToAst,
{
    /// `p` as a syntax tree in the symbol `x`, highest degree first, with
    /// a term whose coefficient is written with a leading minus sign
    /// subtracted.
    fn polynomial_ast(p: &Univariate<K>) -> Ast {
        let x = |k: usize| match k {
            1 => Ast::Ident("x".to_owned()),
            _ => Ast::infix("^", Ast::Ident("x".to_owned()), Ast::Number(k.to_string())),
        };
        let term = |k: usize, c: &RingElem<K>| match (k, c == &K::one()) {
            (0, _) => c.to_ast(),
            (_, true) => x(k),
            (_, false) => Ast::infix("*", c.to_ast(), x(k)),
        };
        let terms = p.coefficients().iter().enumerate().rev();
        let sum = terms
            .filter(|(_, c)| **c != K::zero())
            .fold(None, |sum, (k, c)| {
                let mut written = String::new();
                let negative =
                    Self::write(&c.to_ast(), &mut written).is_ok() && written.starts_with('-');
                Some(match (sum, negative) {
                    (None, _) => term(k, c),
                    (Some(sum), true) => Ast::infix("-", sum, term(k, &K::negate(c.clone()))),
                    (Some(sum), false) => Ast::infix("+", sum, term(k, c)),
                })
            });
        sum.unwrap_or_else(|| Ast::Number("0".to_owned()))
    }

    /// `f` as a syntax tree: the numerator over the denominator, or the
    /// numerator alone over the denominator one. A constant numerator
    /// `\pm 1 / n` is written as `\pm 1` over `n` times the denominator.
    fn function_ast(f: &FunctionOver<K>) -> Ast {
        let fraction = f.representative();
        let (numerator, denominator) = (fraction.numerator(), fraction.denominator());
        if denominator == &Univariate::one() {
            return Self::polynomial_ast(numerator);
        }
        let unit_over = |c: &RingElem<K>| {
            K::natural(&K::invert(c.clone()))
                .filter(|n| *n > 1)
                .map(K::from_usize)
        };
        let scaled =
            |n: RingElem<K>| Self::polynomial_ast(&(Univariate::constant(n) * denominator.clone()));
        let one = || Ast::Number("1".to_owned());
        match numerator.coefficients() {
            [c] => match (unit_over(c), unit_over(&K::negate(c.clone()))) {
                (Some(n), _) => Ast::infix("/", one(), scaled(n)),
                (_, Some(n)) => Ast::prefixed("-", Ast::infix("/", one(), scaled(n))),
                _ => {
                    // NOTE: a literal such as `3/2` is one token to the
                    // grammar, which would write `3/2/x` for `(3/2)/x`.
                    let constant = match c.to_ast() {
                        Ast::Number(text) if text.contains('/') => Ast::Number(text).grouped(),
                        ast => ast,
                    };
                    Ast::infix("/", constant, Self::polynomial_ast(denominator))
                }
            },
            _ => Ast::infix(
                "/",
                Self::polynomial_ast(numerator),
                Self::polynomial_ast(denominator),
            ),
        }
    }

    /// `m` as a syntax tree in the symbol `w` over the syntax trees of its
    /// coefficients, highest degree first, with a term whose coefficient
    /// has a numerator with a leading coefficient written with a leading
    /// minus sign subtracted, and a coefficient that is a quotient in
    /// parentheses.
    fn minimal_polynomial_ast(m: &Univariate<FunctionsOver<K>>) -> Ast {
        let w = |k: usize| match k {
            1 => Ast::Ident("w".to_owned()),
            _ => Ast::infix("^", Ast::Ident("w".to_owned()), Ast::Number(k.to_string())),
        };
        let coefficient =
            |c: &FunctionOver<K>| match c.representative().denominator() == &Univariate::one() {
                true => Self::function_ast(c),
                false => Self::function_ast(c).grouped(),
            };
        let term = |k: usize, c: &FunctionOver<K>| match (k, c == &FunctionsOver::<K>::one()) {
            (0, _) => Self::function_ast(c),
            (_, true) => w(k),
            (_, false) => Ast::infix("*", coefficient(c), w(k)),
        };
        let negative = |c: &FunctionOver<K>| {
            let mut written = String::new();
            c.representative().numerator().leading().is_some_and(|a| {
                Self::write(&a.to_ast(), &mut written).is_ok() && written.starts_with('-')
            })
        };
        let terms = m.coefficients().iter().enumerate().rev();
        let sum = terms
            .filter(|(_, c)| **c != FunctionsOver::<K>::zero())
            .fold(None, |sum, (k, c)| {
                Some(match (sum, negative(c)) {
                    (None, _) => term(k, c),
                    (Some(sum), true) => {
                        Ast::infix("-", sum, term(k, &FunctionsOver::<K>::negate(c.clone())))
                    }
                    (Some(sum), false) => Ast::infix("+", sum, term(k, c)),
                })
            });
        sum.unwrap_or_else(|| Ast::Number("0".to_owned()))
    }

    /// Writes `ast` in the syntax of polynomials with `/` for quotients.
    fn write(ast: &Ast, f: &mut dyn fmt::Write) -> fmt::Result {
        Univariate::<Rationals>::notation()
            .and_then(|grammar| grammar.infix("/", 2, Assoc::Left))
            .and_then(|grammar| grammar.role("/", Role::Quotient))
            .map_err(|_| fmt::Error)?
            .write(ast, f)
    }
}

/// The logarithmic derivative that was found: `y'/y = u` for an
/// exponential, `y'/y = a +- sqrt(b)` for a quadratic pair, written
/// `y'/y = +-sqrt(b)` when `a` is zero, `y'/y = w where m = 0` for a
/// minimal polynomial `m` written in the symbol `w`; `none` and
/// `undecided` otherwise.
impl<K: LiouvillianConstants> fmt::Display for LiouvillianSolution<K>
where
    RingElem<K>: ToAst,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Exponential(u) => {
                f.write_str("y'/y = ")?;
                Self::write(&Self::function_ast(u), f)
            }
            Self::Quadratic { rational, radicand } => {
                f.write_str("y'/y = ")?;
                if rational != &FunctionsOver::<K>::zero() {
                    Self::write(&Self::function_ast(rational), f)?;
                    f.write_str(" ")?;
                }
                f.write_str("+-")?;
                if rational != &FunctionsOver::<K>::zero() {
                    f.write_str(" ")?;
                }
                let root = Ast::Call("sqrt".to_owned(), vec![Self::function_ast(radicand)]);
                Self::write(&root, f)
            }
            Self::Algebraic(minimal) => {
                f.write_str("y'/y = w where ")?;
                Self::write(&Self::minimal_polynomial_ast(minimal), f)?;
                f.write_str(" = 0")
            }
            Self::Nonexistent => f.write_str("none"),
            Self::Undecided => f.write_str("undecided"),
        }
    }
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

/// One choice of the second case at a pole, or at the conjugate poles in
/// the roots of one factor: the sum of the exponents `e_c` and the sum of
/// `e_c / (2 (x - c))`.
type SecondChoice<K> = (isize, FunctionOver<K>);

/// One choice of the third case at a pole, or at the conjugate poles in
/// the roots of one factor: the sum of the exponents `e_c` and the sum of
/// `e_c / (x - c)`.
type ThirdChoice<K> = (isize, FunctionOver<K>);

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

    /// The polynomial `p` as a rational function.
    fn integral<K: Field>(p: Univariate<K>) -> FunctionOver<K> {
        Quotient::new(Fraction::integral(p))
    }

    /// `n f`.
    fn scaled<K: Field>(n: usize, f: &FunctionOver<K>) -> FunctionOver<K> {
        let factor = Self::integral::<K>(Univariate::constant(K::from_usize(n)));
        FunctionsOver::<K>::multiply(factor, f.clone())
    }

    /// `r` as a rational function over `K`.
    fn right_hand_side<K: LiouvillianConstants>(&self) -> FunctionOver<K> {
        Self::fraction::<K>(
            Self::embedded::<K>(&self.numerator),
            Self::embedded::<K>(&self.denominator),
        )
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
    /// `\sum_i a_i P^{(i)} = 0` for the `coefficients` `a_0, a_1, \dots`,
    /// if there is one.
    fn polynomial_factor<K: LiouvillianConstants>(
        coefficients: &[FunctionOver<K>],
        degree: usize,
    ) -> Option<Univariate<K>> {
        let monomial = |k: usize, c: usize| -> FunctionOver<K> {
            let mut terms = vec![K::zero(); k];
            terms.push(K::from_usize(c));
            Self::integral::<K>(Univariate::new(terms))
        };
        // NOTE: the images of `1, x, ..., x^d`, cleared of the denominators
        // of the coefficients, are polynomials, and `P` is a linear
        // relation between them.
        let clearing =
            Self::integral::<K>(coefficients.iter().fold(Univariate::one(), |product, a| {
                product * a.representative().denominator().clone()
            }));
        let images: Option<Vec<Vec<RingElem<K>>>> = (0..=degree)
            .map(|k| {
                let image = coefficients.iter().enumerate().take(k + 1).fold(
                    FunctionsOver::<K>::zero(),
                    |sum, (i, a)| {
                        let falling = (0..i).fold(1, |product, j| product * (k - j));
                        let term =
                            FunctionsOver::<K>::multiply(monomial(k - i, falling), a.clone());
                        FunctionsOver::<K>::add(sum, term)
                    },
                );
                let cleared =
                    FunctionsOver::<K>::multiply(image, clearing.clone()).into_representative();
                let (polynomial, rest) = cleared.numerator().clone().div_rem(cleared.denominator());
                rest.is_zero().then(|| polynomial.into_coefficients())
            })
            .collect();
        Self::relation::<K>(&images?)
    }

    /// A nonzero polynomial `\sum_k p_k x^k` of degree below the number of
    /// `images` with `\sum_k p_k v_k = 0` for the images `v_0, v_1, \dots`,
    /// each the list of the coefficients of a polynomial, if there is one.
    fn relation<K: Field>(images: &[Vec<RingElem<K>>]) -> Option<Univariate<K>> {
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
        let omega = finite
            .iter()
            .fold(Self::integral::<K>(infinite.1.clone()), |sum, (_, part)| {
                FunctionsOver::<K>::add(sum, part.clone())
            });
        let potential = FunctionsOver::<K>::add(
            FunctionsOver::<K>::add(
                FunctionsOver::<K>::derive(omega.clone(), &()),
                FunctionsOver::<K>::multiply(omega.clone(), omega.clone()),
            ),
            FunctionsOver::<K>::negate(self.right_hand_side::<K>()),
        );
        let coefficients = [
            potential,
            Self::scaled::<K>(2, &omega),
            FunctionsOver::<K>::one(),
        ];
        let polynomial = Self::polynomial_factor::<K>(&coefficients, degree)?;
        let logarithmic = Self::fraction::<K>(polynomial.clone().derive(), polynomial);
        Some(FunctionsOver::<K>::add(omega, logarithmic))
    }

    /// The first case: a `z' / z` in `K(x)`, if there is one. `None` when
    /// the search needs constants outside `K`.
    fn exponential<K: LiouvillianConstants>(
        &self,
        poles: &[(Univariate<Rationals>, usize)],
    ) -> Option<Option<FunctionOver<K>>> {
        let finite: Vec<Vec<Vec<FiniteChoice<K>>>> = poles
            .iter()
            .map(|(factor, m)| self.finite_choices::<K>(factor, *m))
            .collect::<Option<_>>()?;
        let infinite = self.infinite_choices::<K>()?;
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
        let found = families
            .iter()
            .flat_map(|family| infinite.iter().map(move |choice| (family, choice)))
            .find_map(|(family, choice)| self.candidate::<K>(family, choice));
        Some(found)
    }

    /// The integer that `a` is, if it is one.
    fn integer<K: LiouvillianConstants>(a: &RingElem<K>) -> Option<isize> {
        let natural = |a: &RingElem<K>| K::natural(a).and_then(|n| isize::try_from(n).ok());
        natural(a).or_else(|| natural(&K::negate(a.clone())).map(|n| -n))
    }

    /// The integers among `2` and `2 \pm 2 \sqrt{1 + 4 b}`.
    fn double_exponents<K: LiouvillianConstants>(b: &RingElem<K>) -> Vec<isize> {
        // NOTE: `2 \sqrt{1 + 4 b} = \sqrt{4 + 16 b}`.
        let discriminant = K::add(K::from_usize(4), K::multiply(K::from_usize(16), b.clone()));
        match K::square_root(&discriminant).and_then(|root| Self::integer::<K>(&root)) {
            Some(0) | None => vec![2],
            Some(n) => vec![2, 2 + n, 2 - n],
        }
    }

    /// `e / 2 \cdot numerator / denominator`.
    fn half_multiple<K: LiouvillianConstants>(
        e: isize,
        numerator: Univariate<K>,
        denominator: Univariate<K>,
    ) -> FunctionOver<K> {
        let half = K::rational(Quotient::new(Fraction::new(Z::from(e), Z::from(2))));
        Self::fraction::<K>(Univariate::constant(half) * numerator, denominator)
    }

    /// The choices of the second case at the poles in the roots of the
    /// irreducible `factor` of the denominator, of the given
    /// multiplicity: one list of choices for each pole of order two, and
    /// one choice for all the roots together otherwise. `None` when the
    /// poles of order two are not in `K`.
    fn second_choices<K: LiouvillianConstants>(
        &self,
        factor: &Univariate<Rationals>,
        multiplicity: usize,
    ) -> Option<Vec<Vec<SecondChoice<K>>>> {
        if multiplicity != 2 {
            // NOTE: the exponent is four at a simple pole and the order of
            // the pole above two, so the conjugate roots of `p` together
            // contribute `e / 2 \cdot p' / p` and `e \deg p`.
            let e = match multiplicity {
                1 => 4,
                order => isize::try_from(order).ok()?,
            };
            let degree = isize::try_from(factor.degree()?).ok()?;
            let part = Self::half_multiple::<K>(
                e,
                Self::embedded::<K>(&factor.clone().derive()),
                Self::embedded::<K>(factor),
            );
            return Some(vec![vec![(e * degree, part)]]);
        }
        let numerator = Self::embedded::<K>(&self.numerator);
        let denominator = Self::embedded::<K>(&self.denominator);
        let choices = |pole: &RingElem<K>| -> Vec<SecondChoice<K>> {
            let b = Self::double_pole_coefficient::<K>(&numerator, &denominator, pole);
            let local: Univariate<K> = Univariate::new(vec![K::negate(pole.clone()), K::one()]);
            Self::double_exponents::<K>(&b)
                .into_iter()
                .map(|e| {
                    let part = Self::half_multiple::<K>(e, Univariate::one(), local.clone());
                    (e, part)
                })
                .collect()
        };
        Some(K::roots(factor)?.iter().map(choices).collect())
    }

    /// The coefficient of `(x - c)^{-2}` in `numerator / denominator` at
    /// its pole `c` of order two.
    fn double_pole_coefficient<K: Field>(
        numerator: &Univariate<K>,
        denominator: &Univariate<K>,
        pole: &RingElem<K>,
    ) -> RingElem<K> {
        let cofactor = Self::shifted::<K>(denominator, pole).split_off(2);
        Self::ratio::<K>(&Self::shifted::<K>(numerator, pole)[0], &cofactor[0])
    }

    /// The exponents of the second case at infinity.
    fn second_infinite_exponents<K: LiouvillianConstants>(&self) -> Option<Vec<isize>> {
        match self.order_at_infinity() {
            2 => {
                let numerator = Self::embedded::<K>(&self.numerator);
                let denominator = Self::embedded::<K>(&self.denominator);
                let b = Self::ratio::<K>(numerator.leading()?, denominator.leading()?);
                Some(Self::double_exponents::<K>(&b))
            }
            order if order > 2 => Some(vec![0, 2, 4]),
            order => Some(vec![order]),
        }
    }

    /// The second case: `a` and `b` in `K(x)` with `z' / z = a \pm
    /// \sqrt{b}`, if the case has a solution. `None` when the search
    /// needs constants outside `K`.
    fn quadratic<K: LiouvillianConstants>(
        &self,
        poles: &[(Univariate<Rationals>, usize)],
    ) -> Option<Option<(FunctionOver<K>, FunctionOver<K>)>> {
        let places: Vec<Vec<Vec<SecondChoice<K>>>> = poles
            .iter()
            .map(|(factor, m)| self.second_choices::<K>(factor, *m))
            .collect::<Option<_>>()?;
        let at_infinity = self.second_infinite_exponents::<K>()?;
        let mut families: Vec<SecondChoice<K>> = vec![(0, FunctionsOver::<K>::zero())];
        for choices in places.iter().flatten() {
            families = families
                .iter()
                .flat_map(|(weight, theta)| {
                    choices.iter().map(move |(e, part)| {
                        (
                            weight + e,
                            FunctionsOver::<K>::add(theta.clone(), part.clone()),
                        )
                    })
                })
                .collect();
        }
        let found = families
            .iter()
            .flat_map(|family| at_infinity.iter().map(move |e| (family, *e)))
            .find_map(|((weight, theta), e)| self.second_candidate::<K>(theta, e - weight));
        Some(found)
    }

    /// `a` and `b` with `z' / z = a \pm \sqrt{b}` built from the sum
    /// `\theta` of the choices at the poles, if `twice`, which is twice
    /// the degree of the polynomial factor, is a natural even number and
    /// the factor exists.
    fn second_candidate<K: LiouvillianConstants>(
        &self,
        theta: &FunctionOver<K>,
        twice: isize,
    ) -> Option<(FunctionOver<K>, FunctionOver<K>)> {
        let degree = usize::try_from(twice).ok().filter(|n| n % 2 == 0)? / 2;
        let add = |a: FunctionOver<K>, b: FunctionOver<K>| FunctionsOver::<K>::add(a, b);
        let times = |a: &FunctionOver<K>, b: &FunctionOver<K>| {
            FunctionsOver::<K>::multiply(a.clone(), b.clone())
        };
        let derived = |a: &FunctionOver<K>| FunctionsOver::<K>::derive(a.clone(), &());
        let minus = |a: FunctionOver<K>| FunctionsOver::<K>::negate(a);
        let r = self.right_hand_side::<K>();
        // NOTE: the symmetric square of `z'' = r z`, satisfied by the
        // product of two solutions, twisted by `\exp \int \theta`:
        // `P''' + 3 \theta P'' + (3 \theta^2 + 3 \theta' - 4 r) P'
        // + (\theta'' + 3 \theta \theta' + \theta^3 - 4 r \theta - 2 r') P =
        //   0`.
        let slope = derived(theta);
        let square = times(theta, theta);
        let constant = add(
            add(
                add(derived(&slope), Self::scaled::<K>(3, &times(theta, &slope))),
                times(&square, theta),
            ),
            minus(add(
                Self::scaled::<K>(4, &times(&r, theta)),
                Self::scaled::<K>(2, &derived(&r)),
            )),
        );
        let linear = add(
            add(Self::scaled::<K>(3, &square), Self::scaled::<K>(3, &slope)),
            minus(Self::scaled::<K>(4, &r)),
        );
        let coefficients = [
            constant,
            linear,
            Self::scaled::<K>(3, theta),
            FunctionsOver::<K>::one(),
        ];
        let polynomial = Self::polynomial_factor::<K>(&coefficients, degree)?;
        // NOTE: with `\phi = \theta + P' / P`, the logarithmic derivative
        // `\omega` of a solution is a root of
        // `\omega^2 - \phi \omega + \phi' / 2 + \phi^2 / 2 - r`, which is
        // `a \pm \sqrt{b}` for `a = \phi / 2` and `b = r - a^2 - a'`.
        let phi = add(
            theta.clone(),
            Self::fraction::<K>(polynomial.clone().derive(), polynomial),
        );
        let half = Self::integral::<K>(Univariate::constant(Self::half::<K>(1)));
        let rational = times(&half, &phi);
        let radicand = add(
            r,
            minus(add(times(&rational, &rational), derived(&rational))),
        );
        Some((rational, radicand))
    }

    /// The integers among `6 + 12 k / n \cdot \sqrt{1 + 4 b}` for the
    /// integers `k` with `|k| \le n / 2`.
    fn third_exponents<K: LiouvillianConstants>(b: &RingElem<K>, n: usize) -> Vec<isize> {
        let discriminant = K::add(K::one(), K::multiply(K::from_usize(4), b.clone()));
        let Some(root) = K::square_root(&discriminant) else {
            return vec![6];
        };
        let step = |k: usize| {
            let multiple = Self::ratio::<K>(&K::from_usize(12 * k), &K::from_usize(n));
            Self::integer::<K>(&K::multiply(multiple, root.clone())).filter(|e| *e != 0)
        };
        let moved = (1..=n / 2).filter_map(step).flat_map(|e| [6 + e, 6 - e]);
        std::iter::once(6).chain(moved).collect()
    }

    /// The polynomial that `f` is.
    fn polynomial<K: Field>(f: FunctionOver<K>) -> Univariate<K> {
        let fraction = f.into_representative();
        fraction
            .numerator()
            .clone()
            .div_rem(fraction.denominator())
            .0
    }

    /// The polynomials `P_n, P_{n - 1}, \dots, P_{-1}` with `P_n = -P` and
    /// `P_{i - 1} = -S P_i' + ((n - i) S' - T) P_i - (n - i) (i + 1) R
    /// P_{i + 1}`, for `P_{n + 1} = 0` and the polynomials `S`, `T` and
    /// `R`.
    fn descent<K: Field>(
        n: usize,
        [s, t, r]: [&Univariate<K>; 3],
        p: Univariate<K>,
    ) -> Vec<Univariate<K>> {
        let times = |c: usize, a: &Univariate<K>| &Univariate::constant(K::from_usize(c)) * a;
        let slope = s.clone().derive();
        let mut chain = vec![Univariate::zero(), -p];
        for i in (0..=n).rev() {
            let [above, current] = &chain[chain.len() - 2..] else {
                unreachable!("the chain starts with two polynomials");
            };
            let below = &(times(n - i, &slope) - t.clone()) * current
                - s * &current.clone().derive()
                - times((n - i) * (i + 1), &(r * above));
            chain.push(below);
        }
        chain.split_off(1)
    }

    /// The monic polynomial of degree `n` whose roots are logarithmic
    /// derivatives of solutions, built from the sum `\sigma` of the
    /// choices at the poles, if the polynomial factor of the given
    /// `degree` exists. `radical` is the product of `x - c` over the
    /// poles `c`.
    fn third_candidate<K: LiouvillianConstants>(
        &self,
        n: usize,
        radical: &Univariate<K>,
        sigma: &FunctionOver<K>,
        degree: usize,
    ) -> Option<Univariate<FunctionsOver<K>>> {
        let s = Self::integral::<K>(radical.clone());
        let twelfth = Self::ratio::<K>(&K::from_usize(n), &K::from_usize(12));
        // NOTE: `\theta = n / 12 \cdot \sigma` has simple poles and `r`
        // has poles of order at most two, so `S \theta` and `S^2 r` are
        // polynomials.
        let theta = FunctionsOver::<K>::multiply(
            Self::integral::<K>(Univariate::constant(twelfth)),
            sigma.clone(),
        );
        let t = Self::polynomial::<K>(FunctionsOver::<K>::multiply(s.clone(), theta));
        let r = Self::polynomial::<K>(FunctionsOver::<K>::multiply(
            FunctionsOver::<K>::multiply(s.clone(), s.clone()),
            self.right_hand_side::<K>(),
        ));
        let monomial = |k: usize| {
            let mut terms = vec![K::zero(); k];
            terms.push(K::one());
            Univariate::<K>::new(terms)
        };
        // NOTE: `P_{-1}` is linear in `P`, and it vanishes exactly when
        // `\sum_i S^i P_i / (n - i)! \cdot \omega^i` is carried into a
        // multiple of itself by `\omega' = r - \omega^2`.
        let images: Vec<Vec<RingElem<K>>> = (0..=degree)
            .map(|k| {
                Self::descent::<K>(n, [radical, &t, &r], monomial(k))
                    .pop()
                    .map(Univariate::into_coefficients)
                    .unwrap_or_default()
            })
            .collect();
        let polynomial = Self::relation::<K>(&images)?;
        let chain = Self::descent::<K>(n, [radical, &t, &r], polynomial.clone());
        // NOTE: divided by the leading coefficient `-S^n P`, the
        // coefficient of `\omega^i` is `-P_i / ((n - i)! S^{n - i} P)`.
        let mut scale = Univariate::<K>::constant(K::negate(K::one())) * polynomial;
        let mut coefficients = Vec::with_capacity(n + 1);
        for (j, numerator) in chain.into_iter().take(n + 1).enumerate() {
            coefficients.push(Self::fraction::<K>(numerator, scale.clone()));
            scale = &(&Univariate::constant(K::from_usize(j + 1)) * radical) * &scale;
        }
        coefficients.reverse();
        Some(Univariate::new(coefficients))
    }

    /// The third case for the degree `n`, which is 4, 6 or 12: a monic
    /// polynomial of degree `n` whose roots are logarithmic derivatives
    /// of solutions, if there is one. `r` has the `simple` poles in the
    /// roots of irreducible polynomials and the `double` poles `c` with
    /// the coefficient of `(x - c)^{-2}`, and no other pole.
    fn algebraic_of_degree<K: LiouvillianConstants>(
        &self,
        n: usize,
        simple: &[&Univariate<Rationals>],
        double: &[(RingElem<K>, RingElem<K>)],
    ) -> Option<Univariate<FunctionsOver<K>>> {
        let local =
            |pole: &RingElem<K>| Univariate::<K>::new(vec![K::negate(pole.clone()), K::one()]);
        // NOTE: the exponent at a simple pole is twelve, so the conjugate
        // roots of `p` together contribute `12 p' / p` and `12 \deg p`.
        let fixed: Vec<ThirdChoice<K>> = simple
            .iter()
            .map(|factor| {
                let degree = factor.degree().unwrap_or(0) as isize;
                let part = FunctionsOver::<K>::multiply(
                    Self::integral::<K>(Univariate::constant(K::from_usize(12))),
                    Self::fraction::<K>(
                        Self::embedded::<K>(&(*factor).clone().derive()),
                        Self::embedded::<K>(factor),
                    ),
                );
                (12 * degree, part)
            })
            .collect();
        let places: Vec<Vec<ThirdChoice<K>>> = double
            .iter()
            .map(|(pole, b)| {
                Self::third_exponents::<K>(b, n)
                    .into_iter()
                    .map(|e| {
                        let exponent = K::rational(Quotient::new(Fraction::integral(Z::from(e))));
                        let part = Self::fraction::<K>(Univariate::constant(exponent), local(pole));
                        (e, part)
                    })
                    .collect()
            })
            .collect();
        let at_infinity = match self.order_at_infinity() {
            2 => {
                let numerator = Self::embedded::<K>(&self.numerator);
                let denominator = Self::embedded::<K>(&self.denominator);
                let b = Self::ratio::<K>(numerator.leading()?, denominator.leading()?);
                Self::third_exponents::<K>(&b, n)
            }
            _ => Self::third_exponents::<K>(&K::zero(), n),
        };
        let radical = double.iter().fold(
            simple
                .iter()
                .fold(Univariate::<K>::one(), |product, factor| {
                    product * Self::embedded::<K>(factor)
                }),
            |product, (pole, _)| product * local(pole),
        );
        let mut families: Vec<Vec<&ThirdChoice<K>>> = vec![fixed.iter().collect()];
        for choices in &places {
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
            .flat_map(|family| at_infinity.iter().map(move |e| (family, *e)))
            .find_map(|(family, e)| {
                // NOTE: the degree of the polynomial factor is
                // `n / 12 \cdot (e_\infty - \sum_c e_c)`.
                let weight: isize = family.iter().map(|(e, _)| e).sum();
                let twelve = usize::try_from(e - weight).ok()? * n;
                let degree = twelve.is_multiple_of(12).then_some(twelve / 12)?;
                let sigma = family
                    .iter()
                    .fold(FunctionsOver::<K>::zero(), |sum, (_, part)| {
                        FunctionsOver::<K>::add(sum, part.clone())
                    });
                self.third_candidate::<K>(n, &radical, &sigma, degree)
            })
    }

    /// The third case, for an equation without a solution of the first
    /// two cases and an `r` with poles of order at most two only: the
    /// minimal polynomial of `z' / z` over `K(x)`, of degree 4, 6 or 12,
    /// if the case has a solution. `None` when the search needs constants
    /// outside `K`.
    fn algebraic<K: LiouvillianConstants>(
        &self,
        poles: &[(Univariate<Rationals>, usize)],
    ) -> Option<Option<Univariate<FunctionsOver<K>>>> {
        let simple: Vec<&Univariate<Rationals>> = poles
            .iter()
            .filter(|(_, m)| *m == 1)
            .map(|(factor, _)| factor)
            .collect();
        let numerator = Self::embedded::<K>(&self.numerator);
        let denominator = Self::embedded::<K>(&self.denominator);
        let double: Vec<(RingElem<K>, RingElem<K>)> = poles
            .iter()
            .filter(|(_, m)| *m == 2)
            .map(|(factor, _)| K::roots(factor))
            .collect::<Option<Vec<_>>>()?
            .into_iter()
            .flatten()
            .map(|pole| {
                let b = Self::double_pole_coefficient::<K>(&numerator, &denominator, &pole);
                (pole, b)
            })
            .collect();
        // NOTE: a polynomial of the least of the degrees 4, 6 and 12 has
        // for roots one orbit of the differential Galois group, which is
        // the tetrahedral, the octahedral or the icosahedral group, so it
        // is irreducible.
        Some(
            [4, 6, 12]
                .into_iter()
                .find_map(|n| self.algebraic_of_degree::<K>(n, &simple, &double)),
        )
    }

    /// What is known about the Liouvillian solutions of `z'' = r z`, with
    /// `z' / z` in place of `y' / y`.
    fn solution<K: LiouvillianConstants>(&self) -> LiouvillianSolution<K> {
        let poles: Vec<(Univariate<Rationals>, usize)> =
            Polynomials::factor(self.denominator.clone())
                .factors
                .iter()
                .map(|(factor, m)| (factor.clone(), m.get()))
                .collect();
        let at_infinity = self.order_at_infinity();
        // NOTE: the necessary conditions of Kovacic's theorem for a
        // solution with `z' / z` algebraic of degree 1, of degree 2, and
        // of degree 4, 6 or 12.
        let first = poles.iter().all(|(_, m)| *m == 1 || m % 2 == 0)
            && (at_infinity % 2 == 0 || at_infinity > 2);
        let second = poles.iter().any(|(_, m)| *m == 2 || (*m > 2 && m % 2 == 1));
        let third = poles.iter().all(|(_, m)| *m <= 2) && at_infinity >= 2;
        let mut complete = true;
        if first {
            match self.exponential::<K>(&poles) {
                Some(Some(u)) => return LiouvillianSolution::Exponential(u),
                Some(None) => {}
                None => complete = false,
            }
        }
        if second {
            match self.quadratic::<K>(&poles) {
                Some(Some((rational, radicand))) if radicand == FunctionsOver::<K>::zero() => {
                    return LiouvillianSolution::Exponential(rational);
                }
                Some(Some((rational, radicand))) => {
                    return LiouvillianSolution::Quadratic { rational, radicand };
                }
                Some(None) => {}
                None => complete = false,
            }
        }
        if complete && third {
            match self.algebraic::<K>(&poles) {
                Some(Some(minimal)) => return LiouvillianSolution::Algebraic(minimal),
                Some(None) => {}
                None => complete = false,
            }
        }
        match complete {
            true => LiouvillianSolution::Nonexistent,
            false => LiouvillianSolution::Undecided,
        }
    }
}

impl OrePolynomial<Differentiation<Functions>> {
    /// What is known about the Liouvillian solutions of `self \cdot y = 0`
    /// for an operator of order two, by Kovacic's algorithm: a solution
    /// with `y' / y` in `\mathbb{Q}(x)` or algebraic of degree 2, 4, 6 or
    /// 12 over it, found whenever one exists and the exponents and the
    /// poles of even order are rational.
    ///
    /// # Panics
    ///
    /// Panics if the order of `self` is not two.
    pub fn liouvillian_solution(&self) -> LiouvillianSolution<Rationals> {
        self.liouvillian_solution_over()
    }

    /// What is known about the Liouvillian solutions of `self \cdot y = 0`
    /// for an operator of order two, by Kovacic's algorithm over the
    /// algebraic numbers: a solution with `y' / y` a rational function
    /// with algebraic coefficients or algebraic of degree 2, 4, 6 or 12
    /// over those, found whenever one exists, so the answer is never
    /// undecided.
    ///
    /// # Panics
    ///
    /// Panics if the order of `self` is not two.
    pub fn algebraic_liouvillian_solution(&self) -> LiouvillianSolution<AlgebraicNumbers> {
        self.liouvillian_solution_over()
    }

    /// Kovacic's algorithm with the constants `K`.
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
            LiouvillianSolution::Quadratic { rational, radicand } => {
                LiouvillianSolution::Quadratic {
                    rational: back(rational),
                    radicand,
                }
            }
            LiouvillianSolution::Algebraic(minimal) if shift != FunctionsOver::<K>::zero() => {
                // NOTE: `z' / z = y' / y + p / 2`.
                let moved = ReducedEquation::shifted::<FunctionsOver<K>>(&minimal, &shift);
                LiouvillianSolution::Algebraic(Univariate::new(moved))
            }
            unknown => unknown,
        }
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::ring::domain::GcdDomain;
    use eqn_core::symbol::Symbol;

    use super::*;
    use crate::{Polynomial, PolynomialRing};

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

    /// Whether `a` and `b` satisfy `a' = r - a^2 - b` and `b' = -4 a b`,
    /// which make both `a \pm \sqrt{b}` solve the Riccati equation
    /// `u' + u^2 = r`.
    fn solve_riccati_together(r: &Function, a: &Function, b: &Function) -> bool {
        let square = Functions::multiply(a.clone(), a.clone());
        let slope = Functions::add(
            r.clone(),
            Functions::negate(Functions::add(square, b.clone())),
        );
        let four = function("4", "1");
        let decay = Functions::negate(Functions::multiply(
            four,
            Functions::multiply(a.clone(), b.clone()),
        ));
        Functions::derive(a.clone(), &()) == slope && Functions::derive(b.clone(), &()) == decay
    }

    #[test]
    fn irrational_exponents_are_found_as_a_conjugate_pair_over_the_rationals() {
        // NOTE: `y'' = y / x^2` has the solutions `x^{(1 \pm \sqrt{5}) / 2}`.
        assert_eq!(
            reduced("1", "x^2").liouvillian_solution(),
            LiouvillianSolution::Quadratic {
                rational: function("1", "2*x"),
                radicand: function("5", "4*x^2"),
            }
        );
    }

    #[test]
    fn the_example_of_kovacic_for_the_second_case_is_solved() {
        // NOTE: `y'' = (1 / x - 3 / (16 x^2)) y` has the solutions
        // `x^{1/4} e^{\pm 2 \sqrt{x}}`.
        assert_eq!(
            reduced("16*x - 3", "16*x^2").liouvillian_solution(),
            LiouvillianSolution::Quadratic {
                rational: function("1", "4*x"),
                radicand: function("1", "x"),
            }
        );
    }

    #[test]
    fn a_square_root_that_is_not_rational_has_its_equation_solved_by_the_second_case() {
        // NOTE: `\exp \int (a \pm \sqrt{b})` with `a = -b' / (4 b)` solve
        // `y'' = (a' + a^2 + b) y`.
        for (numerator, denominator) in [
            ("1", "x"),
            ("2", "x"),
            ("0 - 1", "x"),
            ("x", "1"),
            ("x^3", "1"),
            ("1", "x^3"),
            ("x", "x - 1"),
        ] {
            let b = function(numerator, denominator);
            let logarithmic = Functions::multiply(
                Functions::derive(b.clone(), &()),
                Functions::invert(b.clone()),
            );
            let a = Functions::negate(Functions::multiply(function("1", "4"), logarithmic));
            let r = Functions::add(
                Functions::add(
                    Functions::derive(a.clone(), &()),
                    Functions::multiply(a.clone(), a.clone()),
                ),
                b,
            );
            let operator = Operator::new(vec![
                Functions::negate(r.clone()),
                Functions::zero(),
                Functions::one(),
            ]);
            match operator.liouvillian_solution() {
                LiouvillianSolution::Quadratic { rational, radicand } => assert!(
                    solve_riccati_together(&r, &rational, &radicand),
                    "b = ({numerator}) / ({denominator})"
                ),
                other => panic!("b = ({numerator}) / ({denominator}): {other:?}"),
            }
        }
    }

    #[test]
    fn the_second_case_keeps_the_first_order_term_of_the_operator() {
        // NOTE: `y = z / x` with `z'' = (1 / x - 3 / (16 x^2)) z` solves
        // `y'' + (2 / x) y' - (1 / x - 3 / (16 x^2)) y = 0`.
        let operator = Operator::new(vec![
            Functions::negate(function("16*x - 3", "16*x^2")),
            function("2", "x"),
            Functions::one(),
        ]);
        assert_eq!(
            operator.liouvillian_solution(),
            LiouvillianSolution::Quadratic {
                rational: function("0 - 3", "4*x"),
                radicand: function("1", "x"),
            }
        );
    }

    #[test]
    fn irrational_poles_of_order_two_are_left_to_the_algebraic_numbers_by_the_second_case() {
        // NOTE: `b = (x^2 + 1) / x` and `a = -b' / (4 b)`, with poles of
        // order two at `\pm i`, give
        // `r = (16 x^7 + 48 x^5 + 5 x^4 + 48 x^3 - 18 x^2 + 16 x - 3) / (16 x^2
        // (x^2 + 1)^2)`.
        type K = AlgebraicNumbers;
        let numerator = "16*x^7 + 48*x^5 + 5*x^4 + 48*x^3 - 18*x^2 + 16*x - 3";
        let denominator = "16*x^6 + 32*x^4 + 16*x^2";
        assert_eq!(
            reduced(numerator, denominator).liouvillian_solution(),
            LiouvillianSolution::Undecided
        );
        let embedded = |numerator: &str, denominator: &str| {
            ReducedEquation::fraction::<K>(
                ReducedEquation::embedded::<K>(&over_q(numerator)),
                ReducedEquation::embedded::<K>(&over_q(denominator)),
            )
        };
        assert_eq!(
            reduced(numerator, denominator).algebraic_liouvillian_solution(),
            LiouvillianSolution::Quadratic {
                rational: embedded("1 - x^2", "4*x^3 + 4*x"),
                radicand: embedded("x^2 + 1", "x"),
            }
        );
    }

    #[test]
    fn the_second_case_over_the_algebraic_numbers_agrees_with_the_rationals() {
        type K = AlgebraicNumbers;
        let embedded = |numerator: &str, denominator: &str| {
            ReducedEquation::fraction::<K>(
                ReducedEquation::embedded::<K>(&over_q(numerator)),
                ReducedEquation::embedded::<K>(&over_q(denominator)),
            )
        };
        assert_eq!(
            reduced("16*x - 3", "16*x^2").algebraic_liouvillian_solution(),
            LiouvillianSolution::Quadratic {
                rational: embedded("1", "4*x"),
                radicand: embedded("1", "x"),
            }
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
    fn a_pole_of_odd_order_above_two_alone_has_no_liouvillian_solution() {
        // NOTE: only the second case is open, and its exponents leave no
        // degree for the polynomial factor.
        assert_eq!(
            reduced("1", "x^3").liouvillian_solution(),
            LiouvillianSolution::Nonexistent
        );
    }

    #[test]
    fn solutions_print_as_logarithmic_derivatives() {
        for (numerator, denominator, printed) in [
            ("2", "x^2", "y'/y = 2/x"),
            ("x^2 + 1", "1", "y'/y = x"),
            ("0 - 1", "4*x^2", "y'/y = 1/(2*x)"),
            ("3", "4*x^2", "y'/y = (3/2)/x"),
            ("x^2 - 2*x + 2", "x^2", "y'/y = (x - 1)/x"),
            ("16*x - 3", "16*x^2", "y'/y = 1/(4*x) +- sqrt(1/x)"),
            ("1", "x^2", "y'/y = 1/(2*x) +- sqrt((5/4)/x^2)"),
            ("x", "1", "none"),
            ("0 - 1", "1", "undecided"),
        ] {
            assert_eq!(
                reduced(numerator, denominator)
                    .liouvillian_solution()
                    .to_string(),
                printed
            );
        }
    }

    #[test]
    fn a_quadratic_pair_without_a_rational_part_prints_the_root_alone() {
        let pair = LiouvillianSolution::<Rationals>::Quadratic {
            rational: Functions::zero(),
            radicand: function("x + 1", "x"),
        };
        assert_eq!(pair.to_string(), "y'/y = +-sqrt((x + 1)/x)");
    }

    #[test]
    fn algebraic_coefficients_print_in_the_notation_of_algebraic_numbers() {
        for (numerator, denominator, printed) in [
            ("2", "1", "y'/y = sqrt(2)"),
            ("0 - 1", "x^2", "y'/y = (1/2 + 1/2*sqrt(3)*i)/x"),
            ("16*x - 3", "16*x^2", "y'/y = 1/(4*x) +- sqrt(1/x)"),
        ] {
            assert_eq!(
                reduced(numerator, denominator)
                    .algebraic_liouvillian_solution()
                    .to_string(),
                printed
            );
        }
    }

    /// The operator of the equation `y'' = r y` whose solutions have the
    /// exponent differences `1 / l`, `1 / m` and `1 / n` at zero, one and
    /// infinity: `r = (1 / l^2 - 1) / (4 x^2) + (1 / m^2 - 1) / (4 (x - 1)^2)
    /// - (1 / l^2 + 1 / m^2 - 1 / n^2 - 1) / (4 x (x - 1))`.
    fn triangle(l: u32, m: u32, n: u32) -> Operator {
        let (l, m, n) = (l * l, m * m, n * n);
        let at_zero = function(&format!("0 - {}", l - 1), &format!("{}*x^2", 4 * l));
        let at_one = function(
            &format!("0 - {}", m - 1),
            &format!("{0}*x^2 - {1}*x + {0}", 4 * m, 8 * m),
        );
        let between = function(
            &format!("{}", l * m * n + l * m - m * n - l * n),
            &format!("{0}*x^2 - {0}*x", 4 * l * m * n),
        );
        let r = Functions::add(Functions::add(at_zero, at_one), between);
        Operator::new(vec![
            Functions::negate(r),
            Functions::zero(),
            Functions::one(),
        ])
    }

    /// The minimal polynomial found for `operator`.
    fn minimal_polynomial(operator: &Operator) -> Univariate<Functions> {
        match operator.liouvillian_solution() {
            LiouvillianSolution::Algebraic(minimal) => minimal,
            other => panic!("no minimal polynomial: {other:?}"),
        }
    }

    /// Whether `\omega' = -c - b \omega - \omega^2` carries `m(\omega)` into
    /// a multiple of itself, which makes `\exp \int \omega` a solution of
    /// `y'' + b y' + c y = 0` for every root `\omega` of `m`.
    fn is_closed_under_the_riccati_flow(operator: &Operator, m: &Univariate<Functions>) -> bool {
        let [c, b, _] = operator.coefficients() else {
            panic!("the operator has order two");
        };
        let flow = Univariate::<Functions>::new(vec![
            Functions::negate(c.clone()),
            Functions::negate(b.clone()),
            Functions::negate(Functions::one()),
        ]);
        let slopes = m.coefficients().iter().cloned();
        let moved =
            Univariate::<Functions>::new(slopes.map(|a| Functions::derive(a, &())).collect())
                + m.clone().derive() * flow;
        moved.div_rem(m).1.is_zero()
    }

    /// `m` times the least common denominator of its coefficients, as a
    /// polynomial in `x` and `w` over the rationals.
    fn cleared(m: &Univariate<Functions>) -> Polynomial<Rationals> {
        let denominators = m
            .coefficients()
            .iter()
            .map(|a| a.representative().denominator());
        let common = denominators.fold(Univariate::one(), |common, denominator| {
            let shared = Polynomials::gcd(common.clone(), denominator.clone());
            common * Polynomials::divide_exactly(denominator.clone(), &shared)
        });
        let coefficients = m.coefficients().iter().map(|a| {
            let fraction = a.representative();
            let cofactor = Polynomials::divide_exactly(common.clone(), fraction.denominator());
            Polynomial::from(fraction.numerator().clone() * cofactor)
        });
        Polynomial::from_symbol(Univariate::new(coefficients.collect()), &Symbol::new("w"))
    }

    #[test]
    fn the_example_of_kovacic_for_the_third_case_is_solved() {
        // NOTE: `r = -3 / (16 x^2) - 2 / (9 (x - 1)^2) + 3 / (16 x (x - 1))`.
        let operator = reduced("0 - 32*x^2 + 27*x - 27", "144*x^4 - 288*x^3 + 144*x^2");
        assert_eq!(operator, triangle(2, 3, 3));
        assert_eq!(
            operator.liouvillian_solution().to_string(),
            "y'/y = w where w^4 - ((8/3*x - 1)/(x^2 - x))*w^3 \
             + ((8/3*x^2 - 49/24*x + 3/8)/(x^4 - 2*x^3 + x^2))*w^2 \
             - ((32/27*x^3 - 299/216*x^2 + 25/48*x - 1/16)/(x^6 - 3*x^5 + 3*x^4 - x^3))*w \
             + (16/81*x^4 - 101/324*x^3 + 413/2304*x^2 - 17/384*x + 1/256)\
             /(x^8 - 4*x^7 + 6*x^6 - 4*x^5 + x^4) = 0"
        );
    }

    #[test]
    fn the_equations_of_the_platonic_triangles_have_degrees_four_six_and_twelve() {
        // NOTE: the tetrahedral, the octahedral and the icosahedral
        // triangle of the list of Schwarz.
        for (triangle_of, degree) in [((2, 3, 3), 4), ((2, 3, 4), 6), ((2, 3, 5), 12)] {
            let (l, m, n) = triangle_of;
            assert_eq!(
                minimal_polynomial(&triangle(l, m, n)).degree(),
                Some(degree),
                "({l}, {m}, {n})"
            );
        }
    }

    #[test]
    fn every_root_of_the_minimal_polynomial_is_the_logarithmic_derivative_of_a_solution() {
        for (l, m, n) in [(2, 3, 3), (3, 2, 3), (2, 3, 4)] {
            let operator = triangle(l, m, n);
            assert!(
                is_closed_under_the_riccati_flow(&operator, &minimal_polynomial(&operator)),
                "({l}, {m}, {n})"
            );
        }
    }

    #[test]
    fn the_minimal_polynomial_is_irreducible() {
        let w = Symbol::new("w");
        let polynomial = cleared(&minimal_polynomial(&triangle(2, 3, 3)));
        let factors = PolynomialRing::<Rationals>::factor(polynomial).factors;
        let in_w: Vec<usize> = factors
            .iter()
            .filter(|(factor, _)| factor.symbols().contains(&w))
            .map(|(_, multiplicity)| multiplicity.get())
            .collect();
        assert_eq!(in_w, [1]);
    }

    #[test]
    fn a_triangle_with_an_infinite_group_has_no_liouvillian_solution() {
        // NOTE: the triangles of the hyperbolic plane, which leave only
        // the third case open.
        for (l, m, n) in [(2, 3, 7), (2, 4, 5), (3, 3, 4)] {
            assert_eq!(
                triangle(l, m, n).liouvillian_solution(),
                LiouvillianSolution::Nonexistent,
                "({l}, {m}, {n})"
            );
        }
    }

    #[test]
    fn the_third_case_keeps_the_first_order_term_of_the_operator() {
        // NOTE: `y = z / x` for the `z` of the tetrahedral triangle solves
        // `y'' + (2 / x) y' - r y = 0`.
        let reduced = triangle(2, 3, 3);
        let [c, _, _] = reduced.coefficients() else {
            panic!("the operator has order two");
        };
        let operator = Operator::new(vec![c.clone(), function("2", "x"), Functions::one()]);
        let minimal = minimal_polynomial(&operator);
        assert_eq!(minimal.degree(), Some(4));
        assert!(is_closed_under_the_riccati_flow(&operator, &minimal));
        assert!(!is_closed_under_the_riccati_flow(&reduced, &minimal));
    }

    #[test]
    fn irrational_poles_of_order_two_are_left_to_the_algebraic_numbers_by_the_third_case() {
        // NOTE: the tetrahedral triangle pulled back by `x \mapsto x^2 + 1`
        // has `r = 3 / (4 (x^2 + 1)^2) - 5 / (36 x^2)`, with poles of
        // order two at `\pm i`.
        type K = AlgebraicNumbers;
        let operator = reduced("0 - 5*x^4 + 17*x^2 - 5", "36*x^6 + 72*x^4 + 36*x^2");
        assert_eq!(
            operator.liouvillian_solution(),
            LiouvillianSolution::Undecided
        );
        let expected = Univariate::<Functions>::new(vec![
            function(
                "625*x^8 + 890*x^6 + 423*x^4 + 82*x^2 + 5",
                "1296*x^12 + 5184*x^10 + 7776*x^8 + 5184*x^6 + 1296*x^4",
            ),
            function(
                "0 - 125*x^6 - 137*x^4 - 43*x^2 - 4",
                "54*x^9 + 162*x^7 + 162*x^5 + 54*x^3",
            ),
            function("25*x^4 + 19*x^2 + 3", "6*x^6 + 12*x^4 + 6*x^2"),
            function("0 - 10*x^2 - 4", "3*x^3 + 3*x"),
            Functions::one(),
        ]);
        assert!(is_closed_under_the_riccati_flow(&operator, &expected));
        let embedded = expected.coefficients().iter().map(|a| {
            let fraction = a.representative();
            ReducedEquation::fraction::<K>(
                ReducedEquation::embedded::<K>(fraction.numerator()),
                ReducedEquation::embedded::<K>(fraction.denominator()),
            )
        });
        assert_eq!(
            operator.algebraic_liouvillian_solution(),
            LiouvillianSolution::Algebraic(Univariate::new(embedded.collect()))
        );
    }

    #[test]
    fn a_minimal_polynomial_prints_as_an_equation_in_w() {
        let minimal = LiouvillianSolution::<Rationals>::Algebraic(Univariate::new(vec![
            function("1", "x^2"),
            function("0 - 1", "x"),
            Functions::zero(),
            function("1 - x", "1"),
            Functions::one(),
        ]));
        assert_eq!(
            minimal.to_string(),
            "y'/y = w where w^4 - (x - 1)*w^3 - (1/x)*w + 1/x^2 = 0"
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
