//! Locating the real roots of polynomial equations over the rationals.

use eqn_algebra::field::Field;
use eqn_algebra::field::ordered::OrderedField;
use eqn_algebra::interval::Interval;
use eqn_algebra::number::{Q, QAdd, QMul};
use eqn_algebra::ring::domain::UniqueFactorizationDomain;
use eqn_algebra::ring::{Ring, RingExpr, SemiRing};
use eqn_core::solver::Equation;
use eqn_core::symbol::Symbol;
use eqn_poly::Polynomial;
use eqn_poly::univariate::{Univariate, UnivariateRing};

use super::{Isolating, LocateError, Located, Locator};

type Rationals = (QAdd, QMul);
type Intervals = Interval<Rationals>;

/// Locates the real roots of an equation `f = g` over the rationals in one
/// unknown, in closed rational intervals.
///
/// The roots of `f - g` are isolated by Sturm sequences and narrowed by
/// bisection, so every claim is exact. A rational root is found by
/// factoring and returned as a point; an irrational one in an interval of
/// width at most twice the bound `epsilon`. A root that an interval holds
/// across the edge of the window is narrowed until it is in or out, which
/// ends because a rational edge is not an irrational root, so nothing is
/// left undecided.
#[derive(Clone, Copy, Debug, Default)]
pub struct RationalPolynomialLocator;

/// How a region lies against the window it is asked about.
enum Position {
    Inside,
    Outside,
    Across,
}

impl RationalPolynomialLocator {
    /// The locator.
    pub fn new() -> Self {
        Self
    }

    /// The polynomial `lhs - rhs` in `unknown`, or why it is not one.
    fn polynomial(
        equation: &Equation<RingExpr<Rationals>>,
        unknown: &Symbol<Q>,
    ) -> Result<Univariate<Rationals>, LocateError> {
        let p = Polynomial::from(equation.lhs.clone()) + -Polynomial::from(equation.rhs.clone());
        if p.symbols().iter().any(|symbol| symbol != unknown) {
            return Err(LocateError::FreeSymbols);
        }
        match Univariate::try_from(p) {
            Ok(f) if f.is_zero() => Err(LocateError::Everywhere),
            Ok(f) => Ok(f),
            Err(_) => Err(LocateError::FreeSymbols),
        }
    }

    /// A window that holds every real root of the equation: the interval
    /// from the negative to the positive root bound of `lhs - rhs`.
    pub fn window_of_all_roots(
        &self,
        equation: &Equation<RingExpr<Rationals>>,
        unknown: &Symbol<Q>,
    ) -> Result<Intervals, LocateError> {
        let bound = Self::polynomial(equation, unknown)?.root_bound();
        Ok(Interval::new(Rationals::negate(bound.clone()), bound))
    }

    /// The rational roots of `f`, which are those of its linear factors.
    fn rational_roots(f: &Univariate<Rationals>) -> Vec<Q> {
        UnivariateRing::<Rationals>::factor(f.clone())
            .factors
            .iter()
            .filter_map(|(factor, _)| match factor.coefficients() {
                [constant, leading] => Some(Rationals::negate(Rationals::multiply(
                    constant.clone(),
                    Rationals::invert(leading.clone()),
                ))),
                _ => None,
            })
            .collect()
    }

    /// Where `region` lies against `window`.
    fn position(region: &Intervals, window: &Intervals) -> Position {
        if !window.meets(region) {
            Position::Outside
        } else if window.contains(region.lower()) && window.contains(region.upper()) {
            Position::Inside
        } else {
            Position::Across
        }
    }
}

impl Locator for RationalPolynomialLocator {
    type Expr = RingExpr<Rationals>;
    type Region = Intervals;

    fn locate(
        &self,
        equation: Equation<Self::Expr>,
        unknown: &Symbol<Q>,
        within: &Intervals,
        epsilon: &Q,
    ) -> Result<Located<Self::Expr, Intervals>, LocateError> {
        if Rationals::sign(epsilon).is_le() {
            return Err(LocateError::NonPositiveEpsilon);
        }
        let f = Self::polynomial(&equation, unknown)?;
        let rational_roots = Self::rational_roots(&f);
        let width = Rationals::add(epsilon.clone(), epsilon.clone());

        let mut isolated = Vec::new();
        let mut exhaustive = true;
        for interval in f.isolating_intervals() {
            let mut region = match rational_roots.iter().find(|root| interval.contains(root)) {
                Some(root) => Interval::point(root.clone()),
                None => f.narrowed(interval, &width),
            };
            loop {
                match Self::position(&region, within) {
                    Position::Inside => {
                        isolated.push(Isolating(region));
                        break;
                    }
                    Position::Outside => {
                        exhaustive = false;
                        break;
                    }
                    Position::Across => {
                        let half = Rationals::multiply(
                            region.width(),
                            Rationals::invert(Rationals::from_usize(2)),
                        );
                        region = f.narrowed(region, &half);
                    }
                }
            }
        }
        Ok(Located::new(
            equation,
            unknown.clone(),
            within.clone(),
            isolated,
            Vec::new(),
            exhaustive,
        ))
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::estimate::Estimate;
    use eqn_algebra::metric::{Absolute, Distance};
    use eqn_core::solver::SolutionSet;
    use eqn_poly::real_algebraic::RealAlgebraic;

    use super::*;

    type Expr = RingExpr<Rationals>;

    fn q(src: &str) -> Q {
        src.parse().unwrap()
    }

    fn equation(src: &str) -> Equation<Expr> {
        src.parse().unwrap()
    }

    fn x() -> Symbol<Q> {
        Symbol::new("x")
    }

    fn locate(src: &str, within: Option<(&str, &str)>, epsilon: &str) -> Located<Expr, Intervals> {
        let locator = RationalPolynomialLocator::new();
        let equation = equation(src);
        let window = match within {
            Some((l, u)) => Interval::new(q(l), q(u)),
            None => locator.window_of_all_roots(&equation, &x()).unwrap(),
        };
        locator
            .locate(equation, &x(), &window, &q(epsilon))
            .unwrap()
    }

    fn polynomial(equation: &Equation<Expr>) -> Univariate<Rationals> {
        RationalPolynomialLocator::polynomial(equation, &x()).unwrap()
    }

    #[test]
    fn each_isolating_region_holds_exactly_one_root_of_the_equation() {
        for src in [
            "x^2 = 2",
            "x^3 - x = 0",
            "(2 x - 1) (x^2 - 2) = 0",
            "x^3 - 3 x + 1 = 0",
            "(x - 1)^2 (x + 2) = 0",
            "x^5 - 5 x^3 + 4 x = 0",
        ] {
            let located = locate(src, None, "1/100");
            let f = polynomial(located.equation());
            assert_eq!(located.isolated().len(), f.real_root_count(), "{src}");
            assert!(located.is_exhaustive());
            for region in located.isolated() {
                assert_eq!(f.real_root_count_in(region.region()), 1, "{src}");
            }
        }
    }

    #[test]
    fn an_irrational_root_is_located_within_the_bound() {
        let located = locate("x^2 = 2", None, "1/1000");
        let root = RealAlgebraic::roots_of(&polynomial(located.equation()));
        assert_eq!(located.isolated().len(), 2);
        for (region, root) in located.isolated().iter().zip(root) {
            assert!(Rationals::order(&region.epsilon(), &q("1/1000")).is_le());
            assert!(!region.is_exact());
            assert!(RealAlgebraic::from(region.region().lower().clone()) < root);
            assert!(root < RealAlgebraic::from(region.region().upper().clone()));
        }
    }

    #[test]
    fn a_rational_root_is_located_exactly() {
        let located = locate("(2 x - 1) (x^2 - 2) = 0", None, "1/100");
        let exact: Vec<Expr> = located.exact();
        assert_eq!(exact, vec![Expr::Const(q("1/2"))]);
    }

    #[test]
    fn exact_solutions_satisfy_the_equation_and_make_a_solution_set() {
        let located = locate("(2 x - 1) (x - 3) = 0", None, "1/100");
        let equation = located.equation().clone();
        let SolutionSet::Finite(roots) = located.into_solution_set().unwrap() else {
            panic!("the roots are finite");
        };
        assert_eq!(roots.len(), 2);
        for root in roots {
            let Equation { lhs, rhs } = equation.clone().substituted(x(), &root);
            let p = Polynomial::from(lhs) + -Polynomial::from(rhs);
            assert_eq!(p, Polynomial::zero());
        }
    }

    #[test]
    fn a_set_with_an_irrational_root_is_handed_back_unchanged() {
        let located = locate("x^2 = 2", None, "1/100");
        let back = located.clone().into_solution_set().unwrap_err();
        assert_eq!(back, located);
    }

    #[test]
    fn a_window_that_cuts_off_roots_is_not_exhaustive() {
        let located = locate("x^3 - x = 0", Some(("-1/2", "2")), "1/100");
        assert_eq!(located.isolated().len(), 2);
        assert!(!located.is_exhaustive());
        assert!(located.clone().into_solution_set().is_err());
    }

    #[test]
    fn an_irrational_root_across_the_edge_of_the_window_is_decided() {
        let inside = locate("x^2 = 2", Some(("141/100", "142/100")), "1");
        assert_eq!(inside.isolated().len(), 1);
        assert!(inside.undecided().is_empty());
        let region = inside.isolated()[0].region();
        assert!(Absolute::<Rationals>::within(
            &q("0"),
            &region.center(),
            &q("142/100")
        ));
        let outside = locate("x^2 = 2", Some(("14143/10000", "15")), "1");
        assert!(outside.isolated().is_empty());
        assert!(!outside.is_exhaustive());
    }

    #[test]
    fn a_double_root_is_located_once() {
        let located = locate("(x - 1)^2 = 0", None, "1/10");
        assert_eq!(located.isolated().len(), 1);
    }

    #[test]
    fn an_equation_with_another_symbol_is_refused() {
        let locator = RationalPolynomialLocator::new();
        let equation = equation("a x = 1");
        let window = Interval::new(q("-1"), q("1"));
        assert_eq!(
            locator
                .locate(equation, &x(), &window, &q("1/10"))
                .unwrap_err(),
            LocateError::FreeSymbols
        );
    }

    #[test]
    fn an_identity_and_a_nonpositive_bound_are_refused() {
        let locator = RationalPolynomialLocator::new();
        let window = Interval::new(q("-1"), q("1"));
        assert_eq!(
            locator
                .locate(equation("x + 1 = 1 + x"), &x(), &window, &q("1/10"))
                .unwrap_err(),
            LocateError::Everywhere
        );
        assert_eq!(
            locator
                .locate(equation("x = 0"), &x(), &window, &q("0"))
                .unwrap_err(),
            LocateError::NonPositiveEpsilon
        );
    }
}
