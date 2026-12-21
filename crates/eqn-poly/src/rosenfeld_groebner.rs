//! Differential elimination for systems of ordinary polynomial
//! differential equations by the Rosenfeld-Groebner algorithm of Boulier,
//! Lazard, Ollivier and Petitot: a radical differential ideal as an
//! intersection of ideals presented by regular differential systems, with
//! membership decided by Ritt's reduction and a Groebner basis.
//!
//! # Mental model
//!
//! Solving a system of differential equations is deciding what follows from
//! it, and for polynomial equations that is more than one case. The equation
//! `y'^2 = 4 y` has the general solutions `y = (x - c)^2` and the singular
//! solution `y = 0`, which is not of that form. Differentiating gives
//! `2 y' y'' = 4 y'`, and dividing by `y'` to get `y'' = 2` loses the singular
//! solution without a sign that it was lost.
//!
//! The algorithm keeps both. At each step, a division by an initial or a
//! separant splits the problem into the solutions on which that quantity is
//! not zero, where the division is allowed and carries on, and those on which
//! it is zero, which are added to the equations and treated as a new problem.
//! The answer is a list of regular differential systems, equations with
//! inequations, whose solution sets together are the solutions of the input.
//!
//! # Why this shape
//!
//! The ideal is held as its decomposition, and membership of a
//! differential polynomial is checked against every component, so that a
//! polynomial is in the ideal only if it vanishes on every solution, general
//! and singular. The decomposition is not a heuristic for finding solutions
//! but a statement about all of them, and an empty decomposition is a proof
//! that the system has no solution, not a failure to find one.
//!
//! The ranking is a type parameter, since a decomposition is relative to
//! it, and since the components are regular only for it.
//!
//! # Examples
//!
//! The equation `y'^2 = 4 y` splits into its general and singular parts, and
//! the display shows both, equations first and inequations after a
//! semicolon:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_poly::Polynomial;
//! use eqn_poly::differential::{DifferentialPolynomial, Orderly};
//! use eqn_poly::rosenfeld_groebner::RadicalDifferentialIdeal;
//!
//! type Rationals = (QAdd, QMul);
//! type P = DifferentialPolynomial<Rationals>;
//! let poly = |src: &str| P::from(src.parse::<Polynomial<Rationals>>().unwrap());
//!
//! let ideal =
//!     RadicalDifferentialIdeal::<Rationals, Orderly>::generated_by([poly("y_1^2 - 4 y")], []);
//!
//! assert_eq!(ideal.components().len(), 2);
//! assert_eq!(
//!     ideal.to_string(),
//!     "{y_1^2 - 4*y = 0; 2*y_1 != 0} or {-8*y = 0}"
//! );
//! ```
//!
//! For `y'^2 + y^2 = 1`, the general solutions `\sin(x + c)` satisfy
//! `y'' + y = 0` and the singular ones `y = \pm 1` do not, so the ideal
//! contains `y' (y'' + y)` but not `y'' + y`:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_poly::Polynomial;
//! use eqn_poly::differential::{DifferentialPolynomial, Orderly};
//! use eqn_poly::rosenfeld_groebner::RadicalDifferentialIdeal;
//!
//! type Rationals = (QAdd, QMul);
//! type P = DifferentialPolynomial<Rationals>;
//! let poly = |src: &str| P::from(src.parse::<Polynomial<Rationals>>().unwrap());
//!
//! let circle =
//!     RadicalDifferentialIdeal::<Rationals, Orderly>::generated_by([poly("y_1^2 + y^2 - 1")], []);
//!
//! assert!(circle.is_proper());
//! assert!(!circle.contains(&poly("y_2 + y")));
//! assert!(circle.contains(&poly("y_1 * (y_2 + y)")));
//! ```
//!
//! Inconsistent equations leave no component, and that is a proof:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_poly::Polynomial;
//! use eqn_poly::differential::{DifferentialPolynomial, Orderly};
//! use eqn_poly::rosenfeld_groebner::RadicalDifferentialIdeal;
//!
//! type Rationals = (QAdd, QMul);
//! type P = DifferentialPolynomial<Rationals>;
//! let poly = |src: &str| P::from(src.parse::<Polynomial<Rationals>>().unwrap());
//!
//! let none = RadicalDifferentialIdeal::<Rationals, Orderly>::generated_by(
//!     [poly("y"), poly("y - 1")],
//!     [],
//! );
//! assert!(!none.is_proper());
//! ```
//!
//! # See also
//!
//! - [`crate::differential`]: differential polynomials, rankings, and the
//!   reduction this algorithm splits on.
//! - [`crate::groebner`]: the algebraic ideals the components are decided by.

use std::cmp::Ordering;
use std::fmt;
use std::marker::PhantomData;

use eqn_algebra::field::Field;
use eqn_algebra::ring::RingElem;
use eqn_core::symbol::Symbol;

use crate::Polynomial;
use crate::differential::{DifferentialPolynomial, Ranking};
use crate::groebner::{DegRevLex, PolynomialIdeal};

// ================================================================================
// Regular differential systems
// ================================================================================

/// The differential ideal `[A] : H^\infty` of a regular differential
/// system: the equations `A` are autoreduced in the ranking `K`, and the
/// inequations `H` are reduced with respect to `A` and stand for the
/// initials and the separants of `A` among others. The ideal is radical
/// and proper.
#[derive_where::derive_where(Clone, Debug; Polynomial<F>)]
pub struct RegularDifferentialSystem<F: Field, K: Ranking> {
    equations: Vec<DifferentialPolynomial<F>>,
    inequations: Vec<DifferentialPolynomial<F>>,
    /// The polynomial ideal `(A, 1 - w \prod H)`, whose members free of
    /// `w` are those of `(A) : H^\infty`.
    saturation: PolynomialIdeal<F, DegRevLex>,
    #[derive_where(skip)]
    ranking: PhantomData<K>,
}

/// The equations and, after a semicolon, the inequations of the system:
/// `{y_1^2 - 4*y = 0; y_1 != 0}`.
impl<F: Field, K: Ranking> fmt::Display for RegularDifferentialSystem<F, K>
where
    RingElem<F>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let equations: Vec<String> = self.equations.iter().map(|p| format!("{p} = 0")).collect();
        let inequations: Vec<String> = self
            .inequations
            .iter()
            .map(|p| format!("{p} != 0"))
            .collect();
        let parts: Vec<String> = [equations, inequations]
            .into_iter()
            .filter(|part| !part.is_empty())
            .map(|part| part.join(", "))
            .collect();
        write!(f, "{{{}}}", parts.join("; "))
    }
}

impl<F: Field, K: Ranking> RegularDifferentialSystem<F, K> {
    /// The system of `equations` and `inequations`, with the inequations
    /// replaced by their remainders. `None` when the ideal is not proper.
    fn new(
        equations: Vec<DifferentialPolynomial<F>>,
        inequations: &[DifferentialPolynomial<F>],
    ) -> Option<Self> {
        let mut reduced: Vec<DifferentialPolynomial<F>> = Vec::new();
        for h in inequations {
            let remainder = h.clone().reduce::<K>(&equations).remainder;
            if remainder == Polynomial::zero().into() {
                return None;
            }
            let constant = remainder.leader::<K>().is_none();
            if !constant && !reduced.contains(&remainder) {
                reduced.push(remainder);
            }
        }

        // NOTE: a symbol that occurs nowhere in the system.
        let used: Vec<Symbol<F::Domain>> = equations
            .iter()
            .chain(&reduced)
            .flat_map(|p| p.polynomial().symbols())
            .collect();
        let witness = (0..)
            .map(|n| Symbol::new(format!("saturation{n}")))
            .find(|s| !used.contains(s))
            .expect("some symbol is unused");
        let product = reduced
            .iter()
            .fold(Polynomial::from(witness), |product, h| {
                product * h.polynomial().clone()
            });
        let generators = equations
            .iter()
            .map(|a| a.polynomial().clone())
            .chain([Polynomial::one() + -product]);
        let saturation = PolynomialIdeal::generated_by(generators);
        saturation.is_proper().then_some(Self {
            equations,
            inequations: reduced,
            saturation,
            ranking: PhantomData,
        })
    }

    /// The equations `A`, in increasing rank.
    pub fn equations(&self) -> &[DifferentialPolynomial<F>] {
        &self.equations
    }

    /// The inequations `H`, without the constants.
    pub fn inequations(&self) -> &[DifferentialPolynomial<F>] {
        &self.inequations
    }

    /// Whether `p` lies in `[A] : H^\infty`: by Rosenfeld's lemma, whether
    /// its remainder by `A` lies in the polynomial ideal
    /// `(A) : H^\infty`.
    pub fn contains(&self, p: DifferentialPolynomial<F>) -> bool {
        let remainder = p.reduce::<K>(&self.equations).remainder;
        self.saturation.contains(remainder.into())
    }
}

// ================================================================================
// Radical differential ideals
// ================================================================================

/// A radical differential ideal `\{P\} : Q^\infty` of
/// `F\{y_1, ..., y_n\}`: the differential polynomials that vanish on
/// every solution of the equations `P = 0` on which no member of `Q`
/// vanishes identically. It is held as an intersection of the ideals of
/// regular differential systems in the ranking `K`.
///
/// NOTE: the intersection may hold redundant components, so two values
/// can present the same ideal.
#[derive_where::derive_where(Clone, Debug; Polynomial<F>)]
pub struct RadicalDifferentialIdeal<F: Field, K: Ranking> {
    components: Vec<RegularDifferentialSystem<F, K>>,
}

/// The components joined by `or`, since a solution of the ideal solves
/// one of them, and `{}` for the unit ideal, which has no solution.
impl<F: Field, K: Ranking> fmt::Display for RadicalDifferentialIdeal<F, K>
where
    RingElem<F>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let components: Vec<String> = self.components.iter().map(ToString::to_string).collect();
        if components.is_empty() {
            f.write_str("{}")
        } else {
            f.write_str(&components.join(" or "))
        }
    }
}

impl<F: Field, K: Ranking> RadicalDifferentialIdeal<F, K> {
    /// The order of the ranks of `p` and `q`, neither in `F`: by the
    /// leader, then by the degree in it.
    fn compare_ranks(p: &DifferentialPolynomial<F>, q: &DifferentialPolynomial<F>) -> Ordering {
        let rank = |p: &DifferentialPolynomial<F>| {
            let leader = p.leader::<K>().expect("not a constant");
            let degree = p.degree_in(&leader);
            (leader, degree)
        };
        let ((u, d), (v, e)) = (rank(p), rank(q));
        K::compare(&u, &v).then(d.cmp(&e))
    }

    /// `set` with `p` added, unless it is there.
    fn with(
        mut set: Vec<DifferentialPolynomial<F>>,
        p: DifferentialPolynomial<F>,
    ) -> Vec<DifferentialPolynomial<F>> {
        if !set.contains(&p) {
            set.push(p);
        }
        set
    }

    /// Adds to `components` the regular differential systems whose ideals
    /// intersect in `\{equations\} : inequations^\infty`.
    fn decompose(
        equations: Vec<DifferentialPolynomial<F>>,
        inequations: Vec<DifferentialPolynomial<F>>,
        components: &mut Vec<RegularDifferentialSystem<F, K>>,
    ) {
        let zero = DifferentialPolynomial::from(Polynomial::zero());
        let mut equations: Vec<_> = equations.into_iter().filter(|p| *p != zero).collect();
        let inconsistent = equations.iter().any(|p| p.leader::<K>().is_none());
        if inconsistent || inequations.contains(&zero) {
            return;
        }

        // NOTE: an autoreduced subset of the least rank: in increasing
        // rank, keep what is reduced with respect to everything kept.
        equations.sort_by(Self::compare_ranks);
        let mut chain: Vec<DifferentialPolynomial<F>> = Vec::new();
        let mut rest: Vec<DifferentialPolynomial<F>> = Vec::new();
        for p in equations.iter().cloned() {
            match chain.iter().all(|a| p.is_reduced_by::<K>(a)) {
                true => chain.push(p),
                false => rest.push(p),
            }
        }
        let remainders = rest
            .into_iter()
            .map(|p| p.reduce::<K>(&chain).remainder)
            .filter(|r| *r != zero)
            .fold(Vec::new(), Self::with);
        let factors: Vec<DifferentialPolynomial<F>> = chain
            .iter()
            .flat_map(|a| [a.initial::<K>(), a.separant::<K>()])
            .flatten()
            .filter(|h| h.leader::<K>().is_some())
            .fold(Vec::new(), Self::with);

        // NOTE: where the initials and the separants of the chain do not
        // vanish, the equations are equivalent to the chain with the
        // remainders. A chain that reduces every equation to zero is a
        // characteristic set, and the system is regular.
        let general = factors
            .iter()
            .cloned()
            .fold(inequations.clone(), Self::with);
        if remainders.is_empty() {
            components.extend(RegularDifferentialSystem::new(chain, &general));
        } else {
            let smaller = chain.into_iter().chain(remainders).collect();
            Self::decompose(smaller, general, components);
        }

        // NOTE: the solutions on which an initial or a separant vanishes.
        // It is reduced with respect to the chain and lower than the
        // member it comes from, so the least rank decreases.
        for h in factors {
            Self::decompose(
                Self::with(equations.clone(), h),
                inequations.clone(),
                components,
            );
        }
    }

    /// `\{equations\} : inequations^\infty`.
    pub fn generated_by(
        equations: impl IntoIterator<Item = DifferentialPolynomial<F>>,
        inequations: impl IntoIterator<Item = DifferentialPolynomial<F>>,
    ) -> Self {
        let mut components = Vec::new();
        Self::decompose(
            equations.into_iter().fold(Vec::new(), Self::with),
            inequations.into_iter().fold(Vec::new(), Self::with),
            &mut components,
        );
        Self { components }
    }

    /// The regular differential systems whose ideals intersect in this
    /// ideal.
    pub fn components(&self) -> &[RegularDifferentialSystem<F, K>] {
        &self.components
    }

    /// Whether `p` lies in the ideal: whether `p` vanishes on every
    /// solution of the system.
    pub fn contains(&self, p: &DifferentialPolynomial<F>) -> bool {
        self.components.iter().all(|c| c.contains(p.clone()))
    }

    /// Whether the ideal is strictly smaller than the ring: whether the
    /// system has a solution in some differential field extension.
    pub fn is_proper(&self) -> bool {
        !self.components.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::number::{QAdd, QMul};

    use super::*;
    use crate::differential::{Eliminating, Orderly};

    type Rationals = (QAdd, QMul);
    type P = DifferentialPolynomial<Rationals>;

    fn poly(src: &str) -> P {
        P::from(src.parse::<Polynomial<Rationals>>().unwrap())
    }

    fn ideal<K: Ranking>(
        equations: &[&str],
        inequations: &[&str],
    ) -> RadicalDifferentialIdeal<Rationals, K> {
        RadicalDifferentialIdeal::generated_by(
            equations.iter().copied().map(poly),
            inequations.iter().copied().map(poly),
        )
    }

    fn systems() -> Vec<Vec<&'static str>> {
        vec![
            vec!["y_1 - y"],
            vec!["y_1^2 + y^2 - 1"],
            vec!["y_1^2 - 4 y"],
            vec!["z - y_1", "z_1 + y"],
            vec!["y_1 z - 1", "z_1 - y^2"],
            vec!["y_1 y - z", "z_1^2 - y"],
            vec!["y_2 y - y_1^2"],
        ]
    }

    #[test]
    fn an_ideal_prints_as_its_regular_systems() {
        assert_eq!(
            ideal::<Orderly>(&["y_1 - y"], &[]).to_string(),
            "{-1*y + y_1 = 0}"
        );
        assert_eq!(
            ideal::<Orderly>(&["y_1^2 - 4 y"], &[]).to_string(),
            "{y_1^2 - 4*y = 0; 2*y_1 != 0} or {-8*y = 0}"
        );
        assert_eq!(
            ideal::<Orderly>(&["z - y_1", "z_1 + y"], &["y"]).to_string(),
            "{-1*y_1 + z = 0, y + z_1 = 0; y != 0}"
        );
        assert_eq!(ideal::<Orderly>(&["y", "y - 1"], &[]).to_string(), "{}");
    }

    #[test]
    fn the_ideal_contains_its_generators_and_their_derivatives() {
        for system in systems() {
            let orderly = ideal::<Orderly>(&system, &[]);
            let eliminating = ideal::<Eliminating>(&system, &[]);
            assert!(orderly.is_proper() && eliminating.is_proper(), "{system:?}");
            for p in system.iter().copied().map(poly) {
                for k in 0..3 {
                    let derived = p.clone().derive_times(k);
                    assert!(orderly.contains(&derived), "{system:?}: {p:?}");
                    assert!(eliminating.contains(&derived), "{system:?}: {p:?}");
                }
            }
        }
    }

    #[test]
    fn the_ideal_is_closed_under_sums_and_multiples() {
        for system in systems() {
            let generated = ideal::<Orderly>(&system, &[]);
            let combination = system
                .iter()
                .copied()
                .map(poly)
                .enumerate()
                .fold(poly("0"), |sum, (k, p)| {
                    sum + poly("z_1 + y + 2") * p.derive_times(k)
                });
            assert!(generated.contains(&combination), "{system:?}");
        }
    }

    #[test]
    fn a_proper_ideal_does_not_contain_one() {
        for system in systems() {
            assert!(
                !ideal::<Orderly>(&system, &[]).contains(&poly("1")),
                "{system:?}"
            );
        }
    }

    #[test]
    fn the_circle_equation_has_a_general_and_a_singular_component() {
        // NOTE: `y'^2 + y^2 = 1` has the solutions `\sin(x + c)`, which
        // satisfy `y'' + y = 0`, and the singular solutions `y = \pm 1`,
        // which do not.
        let circle = ideal::<Orderly>(&["y_1^2 + y^2 - 1"], &[]);
        assert_eq!(circle.components().len(), 2);
        assert!(circle.components()[0].contains(poly("y_2 + y")));
        assert!(!circle.components()[1].contains(poly("y_2 + y")));
        assert!(circle.components()[1].contains(poly("y^2 - 1")));
        assert!(!circle.contains(&poly("y_2 + y")));
        assert!(circle.contains(&poly("y_1 * (y_2 + y)")));
        assert!(circle.contains(&poly("(y^2 - 1) (y_2 + y)")));
    }

    #[test]
    fn an_inequation_removes_the_singular_component() {
        let general = ideal::<Orderly>(&["y_1^2 + y^2 - 1"], &["y_1"]);
        assert_eq!(general.components().len(), 1);
        assert!(general.contains(&poly("y_2 + y")));
        let singular = ideal::<Orderly>(&["y_1^2 - 4 y"], &["y_2 - 2"]);
        assert!(singular.contains(&poly("y")));
    }

    #[test]
    fn a_radical_ideal_contains_the_roots_of_its_members() {
        // NOTE: `y'^2 = 0` has the solutions of `y' = 0`.
        let constants = ideal::<Orderly>(&["y_1^2"], &[]);
        assert!(constants.contains(&poly("y_1")));
        assert!(constants.contains(&poly("y_2")));
        assert!(!constants.contains(&poly("y")));
    }

    #[test]
    fn an_elimination_ranking_finds_the_equation_of_one_unknown() {
        // NOTE: `z = y'` and `z' = -y` give `y'' + y = 0` and
        // `z'' + z = 0`.
        let system = ["z - y_1", "z_1 + y"];
        let generated = ideal::<Eliminating>(&system, &[]);
        assert!(generated.contains(&poly("y_2 + y")));
        assert!(generated.contains(&poly("z_2 + z")));
        assert!(!generated.contains(&poly("y_1 + y")));
        let equations = generated.components()[0].equations();
        assert!(equations.contains(&poly("y_2 + y")), "{equations:?}");
    }

    #[test]
    fn an_inconsistent_system_generates_the_whole_ring() {
        let none = ideal::<Orderly>(&["y_1 - y", "y_1 - y - 1"], &[]);
        assert!(!none.is_proper());
        assert!(none.contains(&poly("1")));
        let excluded = ideal::<Orderly>(&["y_1"], &["y_2"]);
        assert!(!excluded.is_proper());
    }

    #[test]
    fn a_system_without_equations_is_the_zero_ideal() {
        let free = ideal::<Orderly>(&[], &["y"]);
        assert!(free.is_proper());
        assert!(free.contains(&poly("0")));
        assert!(!free.contains(&poly("y_1")));
    }

    #[test]
    fn membership_does_not_depend_on_the_ranking() {
        let candidates = [
            "y_2 + y",
            "y_1 * (y_2 + y)",
            "z_2 + z",
            "y_2 - 2",
            "y_1 * (y_2 - 2)",
            "y_2 y_1 z + y_1^2 z_1",
            "z_1 y_1 + z y_2",
            "y",
            "1",
        ];
        for system in systems() {
            let orderly = ideal::<Orderly>(&system, &[]);
            let eliminating = ideal::<Eliminating>(&system, &[]);
            for candidate in candidates.map(poly) {
                assert_eq!(
                    orderly.contains(&candidate),
                    eliminating.contains(&candidate),
                    "{system:?}: {candidate:?}"
                );
            }
        }
    }
}
