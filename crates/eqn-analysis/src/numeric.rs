//! Solutions of equations located by certified regions instead of named.
//!
//! An equation whose solutions cannot be written in the set it is posed in
//! (`x^2 = 2` over the rationals) still has an answer: where the solutions
//! are, and to what accuracy. A [`Locator`] returns that as a [`Located`]
//! set of regions, each of them proved to hold exactly one solution.
//!
//! **Experimental.** The estimates and distances it is built on are in
//! `eqn_algebra`; this module is where the claims about equations are made,
//! and its API may change.
//!
//! # Mental model
//!
//! A solver names the solutions, and a locator points at them. Pointing is
//! coarser than naming and never wrong: each region of [`Located::isolated`]
//! holds one solution and no other, however wide it is, so narrowing a
//! region keeps the claim true, and a region that would not hold exactly
//! one solution is not offered as isolated. What is not yet decided is kept
//! apart in [`Located::undecided`], and whether anything lies outside the
//! window that was asked about is [`Located::is_exhaustive`].
//!
//! # Why this shape
//!
//! A region of a metric space is an
//! [`Estimate`], a center and a bound, and
//! says nothing about solutions. That a solution lies in it, and only one, is a
//! different statement, made by whoever proved it, so it is a type of its own:
//! [`Isolating`] wraps an estimate, and its constructor is private to this
//! module. A value of `Isolating` is the erased proof (Rule 008): the only way
//! to have one is to have gone through code that established it. Arithmetic on
//! an estimate does not carry the claim (a sum of two isolating regions holds
//! no one solution), so [`Isolating`] has none.
//!
//! The result is a refinement of what a solver returns, not a replacement.
//! A solution set that is finite and exact can be read off as a
//! [`SolutionSet`] by [`Located::into_solution_set`], and anything less is
//! handed back unchanged so that no information is lost on the way.
//!
//! # Examples
//!
//! The roots of `x^2 = 2` over the rationals, to within `1/1000`, with the
//! guarantee that each interval holds one root:
//!
//! ```
//! use eqn_algebra::estimate::Estimate;
//! use eqn_algebra::number::{Q, QAdd, QMul};
//! use eqn_algebra::ring::RingExpr;
//! use eqn_analysis::numeric::Locator;
//! use eqn_analysis::numeric::polynomial::RationalPolynomialLocator;
//! use eqn_core::solver::Equation;
//! use eqn_core::symbol::Symbol;
//!
//! type Expr = RingExpr<(QAdd, QMul)>;
//! let equation = "x^2 = 2".parse::<Equation<Expr>>().unwrap();
//! let x = Symbol::new("x");
//!
//! let locator = RationalPolynomialLocator::new();
//! let window = locator.window_of_all_roots(&equation, &x).unwrap();
//! let located = locator
//!     .locate(equation, &x, &window, &"1/1000".parse::<Q>().unwrap())
//!     .unwrap();
//!
//! assert_eq!(located.isolated().len(), 2);
//! assert!(located.is_exhaustive());
//! assert!(located.isolated().iter().all(|r| !r.is_exact()));
//! ```
//!
//! # See also
//!
//! [`eqn_poly::real_roots`] counts and isolates the real roots of a
//! polynomial, which [`polynomial::RationalPolynomialLocator`] uses, and
//! [`eqn_poly::solver`] names the roots that lie in the coefficient ring.

use eqn_algebra::estimate::{Epsilon, Estimate, Point};
use eqn_core::evaluate::Evaluate;
use eqn_core::rewriter::{ExprDom, Expression};
use eqn_core::set::Set;
use eqn_core::solver::{Equation, SolutionSet};
use eqn_core::symbol::Symbol;

/// Locators of the real roots of polynomials.
pub mod polynomial;

/// An estimate that is proved to hold exactly one solution of some
/// condition.
///
/// The condition is not part of the type; it is the one of the [`Located`]
/// the value was returned in. What the type records is that the claim was
/// made, by code that proved it, and it cannot be made by anyone else: the
/// constructor is private to this module.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Isolating<B: Estimate>(B);

impl<B: Estimate> Set for Isolating<B> {}

impl<B: Estimate> Isolating<B> {
    /// The region.
    pub fn region(&self) -> &B {
        &self.0
    }

    /// The region, without the claim.
    pub fn into_region(self) -> B {
        self.0
    }
}

/// An isolating region is an estimate of its solution.
impl<B: Estimate> Estimate for Isolating<B> {
    type Metric = B::Metric;

    fn center(&self) -> Point<B> {
        self.0.center()
    }

    fn epsilon(&self) -> Epsilon<B> {
        self.0.epsilon()
    }

    fn contains(&self, point: &Point<B>) -> bool {
        self.0.contains(point)
    }
}

/// The solutions of an equation in an unknown, within a window, located by
/// regions: some proved to hold exactly one solution, some not yet decided.
///
/// A region of [`isolated`](Self::isolated) holds exactly one solution that
/// lies in the window and none other. A region of
/// [`undecided`](Self::undecided) may hold any number of solutions in the
/// window, including none. A solution in the window is in exactly one of
/// the two.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Located<E: Expression, B: Estimate> {
    equation: Equation<E>,
    unknown: Symbol<ExprDom<E>>,
    within: B,
    isolated: Vec<Isolating<B>>,
    undecided: Vec<B>,
    exhaustive: bool,
}

impl<E: Expression, B: Estimate> Located<E, B> {
    /// The located solutions of `equation` in `unknown` within `within`.
    ///
    /// The regions are the caller's claim, which is why only code that
    /// proved the claims may build the `isolated` list from [`Isolating`]
    /// values; `exhaustive` says that every solution lies in `within`.
    pub fn new(
        equation: Equation<E>,
        unknown: Symbol<ExprDom<E>>,
        within: B,
        isolated: Vec<Isolating<B>>,
        undecided: Vec<B>,
        exhaustive: bool,
    ) -> Self {
        Self {
            equation,
            unknown,
            within,
            isolated,
            undecided,
            exhaustive,
        }
    }

    /// The equation that was solved.
    pub fn equation(&self) -> &Equation<E> {
        &self.equation
    }

    /// The unknown of the equation.
    pub fn unknown(&self) -> &Symbol<ExprDom<E>> {
        &self.unknown
    }

    /// The window the solutions were asked for in.
    pub fn within(&self) -> &B {
        &self.within
    }

    /// The regions that each hold exactly one solution in the window.
    pub fn isolated(&self) -> &[Isolating<B>] {
        &self.isolated
    }

    /// The regions that may hold solutions in the window.
    pub fn undecided(&self) -> &[B] {
        &self.undecided
    }

    /// Whether every solution of the equation lies in the window.
    pub fn is_exhaustive(&self) -> bool {
        self.exhaustive
    }
}

impl<E: Evaluate, B: Estimate<Metric: eqn_algebra::metric::Metric>> Located<E, B>
where
    ExprDom<E>: Set,
{
    /// The isolated solutions that are known exactly, as constants, in the
    /// order of the regions.
    pub fn exact(&self) -> Vec<E>
    where
        B: Estimate<Metric: eqn_algebra::metric::Distance<Domain = ExprDom<E>>>,
    {
        self.isolated
            .iter()
            .filter(|region| region.is_exact())
            .map(|region| E::constant(region.center()))
            .collect()
    }

    /// The solution set that this is, if it is exact: every solution lies in
    /// the window, none is undecided, and every isolated one is known
    /// exactly. Otherwise the located set is returned unchanged.
    pub fn into_solution_set(self) -> Result<SolutionSet<E>, Self>
    where
        B: Estimate<Metric: eqn_algebra::metric::Distance<Domain = ExprDom<E>>>,
    {
        let exact = self.exhaustive
            && self.undecided.is_empty()
            && self.isolated.iter().all(Estimate::is_exact);
        match exact {
            true => Ok(SolutionSet::Finite(self.exact())),
            false => Err(self),
        }
    }
}

/// Why an equation could not be located.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LocateError {
    /// The equation has symbols other than the unknown, so its solutions
    /// depend on their values.
    FreeSymbols,
    /// Every value of the unknown is a solution, so there is nothing to
    /// isolate.
    Everywhere,
    /// The bound on the error was not positive, so no region that is not a
    /// point can satisfy it.
    NonPositiveEpsilon,
}

impl std::fmt::Display for LocateError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::FreeSymbols => "the equation has symbols besides the unknown",
            Self::Everywhere => "every value of the unknown is a solution",
            Self::NonPositiveEpsilon => "the bound on the error is not positive",
        })
    }
}

impl std::error::Error for LocateError {}

/// A method that locates the solutions of equations in a kind of region,
/// the counterpart of [`Solver`](eqn_core::solver::Solver) for answers
/// that cannot be named.
///
/// A locator returns regions of the kind it was built for, each as small as
/// `epsilon` asks, within a window that bounds the question. Whatever it
/// calls isolated has been proved to hold exactly one solution.
pub trait Locator {
    /// The expressions whose equations are located.
    type Expr: Expression;

    /// The kind of region in which solutions are located.
    type Region: Estimate;

    /// The solutions of `equation` in `unknown` that lie in `within`, each
    /// isolated in a region whose bound is at most `epsilon`.
    fn locate(
        &self,
        equation: Equation<Self::Expr>,
        unknown: &Symbol<ExprDom<Self::Expr>>,
        within: &Self::Region,
        epsilon: &Epsilon<Self::Region>,
    ) -> Result<Located<Self::Expr, Self::Region>, LocateError>;
}
