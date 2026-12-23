//! The power set of a finite set, the Boolean algebra of its subsets
//! under union, intersection and complement.

use std::fmt;
use std::str::FromStr;

use eqn_core::op::{Absorbs, BinaryOperator, DistributesOver};
use eqn_core::set::Set;

use super::ComplementedLattice;

/// The subsets of `\{0, ..., N - 1\}`: the power set
/// `\mathcal{P}(\{0, ..., N - 1\})`. Every finite Boolean algebra is
/// isomorphic to one of these.
///
/// # Mental model
///
/// `N` switches, each on or off: union turns on a switch that either
/// operand has on, intersection keeps the ones both have on, and the
/// complement flips them all. The width `N` is part of the type, so the
/// complement always knows what "all the others" means, which a bare set
/// of naturals could not say.
///
/// # Examples
///
/// ```
/// use eqn_algebra::lattice::power_set::PowerSet;
///
/// let evens = PowerSet::<4>::new([0, 2]);
/// let small = PowerSet::<4>::new([0, 1]);
///
/// assert_eq!(evens.clone().union(small.clone()), PowerSet::new([0, 1, 2]));
/// assert_eq!(evens.clone().intersection(small), PowerSet::new([0]));
/// assert_eq!(evens.complement(), PowerSet::new([1, 3]));
/// ```
///
/// The width is part of the type, so subsets of different sets cannot be
/// mixed:
///
/// ```compile_fail,E0308
/// use eqn_algebra::lattice::power_set::PowerSet;
///
/// let _ = PowerSet::<3>::empty().union(PowerSet::<4>::empty());
/// ```
///
/// # See also
///
/// [`PowerSetAlgebra`] for the lattice they form, and
/// [`BooleanAlgebra`](super::BooleanAlgebra) for what that gives.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct PowerSet<const N: usize> {
    members: [bool; N],
}

impl<const N: usize> Set for PowerSet<N> {}

impl<const N: usize> PowerSet<N> {
    /// The subset that holds exactly `points`.
    ///
    /// # Panics
    ///
    /// If a point is at least `N`. [`Self::checked_new`] returns `None`
    /// instead.
    pub fn new(points: impl IntoIterator<Item = usize>) -> Self {
        Self::checked_new(points).expect("a subset holds points below N")
    }

    /// The subset that holds exactly `points`, or `None` if a point is at
    /// least `N`.
    pub fn checked_new(points: impl IntoIterator<Item = usize>) -> Option<Self> {
        let mut members = [false; N];
        for point in points {
            *members.get_mut(point)? = true;
        }
        Some(Self { members })
    }

    /// The empty subset `\emptyset`.
    pub fn empty() -> Self {
        Self {
            members: [false; N],
        }
    }

    /// The whole set `\{0, ..., N - 1\}`.
    pub fn whole() -> Self {
        Self { members: [true; N] }
    }

    /// Whether `point` is in the subset. No point from `N` on is.
    pub fn contains(&self, point: usize) -> bool {
        self.members.get(point).copied().unwrap_or(false)
    }

    /// The points of the subset, in increasing order.
    pub fn points(&self) -> impl Iterator<Item = usize> + '_ {
        (0..N).filter(|point| self.members[*point])
    }

    /// The number of points of the subset.
    pub fn cardinality(&self) -> usize {
        self.points().count()
    }

    /// The union `self \cup other`.
    pub fn union(self, other: Self) -> Self {
        Self {
            members: std::array::from_fn(|point| self.members[point] || other.members[point]),
        }
    }

    /// The intersection `self \cap other`.
    pub fn intersection(self, other: Self) -> Self {
        Self {
            members: std::array::from_fn(|point| self.members[point] && other.members[point]),
        }
    }

    /// The complement `\{0, ..., N - 1\} \setminus self`.
    pub fn complement(self) -> Self {
        Self {
            members: self.members.map(std::ops::Not::not),
        }
    }

    /// Whether `self \subseteq other`.
    pub fn is_subset_of(&self, other: &Self) -> bool {
        self.points().all(|point| other.members[point])
    }
}

/// The points in braces, in increasing order: `{0, 2}`, and `{}` for the
/// empty subset.
impl<const N: usize> fmt::Display for PowerSet<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let points: Vec<String> = self.points().map(|point| point.to_string()).collect();
        write!(f, "{{{}}}", points.join(", "))
    }
}

/// Reads what [`fmt::Display`] writes; the points may come in any order
/// and more than once.
impl<const N: usize> FromStr for PowerSet<N> {
    type Err = anyhow::Error;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let Some(points) = s
            .trim()
            .strip_prefix('{')
            .and_then(|rest| rest.strip_suffix('}'))
        else {
            anyhow::bail!("`{s}` is not a subset, which is written like `{{0, 2}}`");
        };
        let mut members = [false; N];
        if points.trim().is_empty() {
            return Ok(Self { members });
        }
        for point in points.split(',').map(str::trim) {
            let Ok(index) = point.parse::<usize>() else {
                anyhow::bail!("`{point}` is not a point, which is a natural number");
            };
            anyhow::ensure!(index < N, "the point `{index}` is not below {N}");
            members[index] = true;
        }
        Ok(Self { members })
    }
}

/// The union of two subsets.
#[derive(BinaryOperator)]
#[operator(domain = PowerSet<N>, symbol = "|", apply = PowerSet::union, identity = PowerSet::empty(), associative, commutative, idempotent)]
pub struct PowerSetUnion<const N: usize>;

/// The intersection of two subsets.
#[derive(BinaryOperator)]
#[operator(domain = PowerSet<N>, symbol = "&", apply = PowerSet::intersection, identity = PowerSet::whole(), associative, commutative, idempotent)]
pub struct PowerSetIntersection<const N: usize>;

impl<const N: usize> Absorbs<PowerSetIntersection<N>> for PowerSetUnion<N> {}
impl<const N: usize> Absorbs<PowerSetUnion<N>> for PowerSetIntersection<N> {}
impl<const N: usize> DistributesOver<PowerSetIntersection<N>> for PowerSetUnion<N> {}
impl<const N: usize> DistributesOver<PowerSetUnion<N>> for PowerSetIntersection<N> {}

/// The Boolean algebra of the subsets of `\{0, ..., N - 1\}`, ordered by
/// inclusion.
pub type PowerSetAlgebra<const N: usize> = (PowerSetUnion<N>, PowerSetIntersection<N>);

/// The subsets of a set form a Boolean algebra under the complement in
/// the set.
impl<const N: usize> ComplementedLattice for PowerSetAlgebra<N> {
    fn complement(a: PowerSet<N>) -> PowerSet<N> {
        a.complement()
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::print::ToMath;
    use eqn_core::print::latex::LatexPrinter;
    use eqn_core::rewriter::{Expression, Rewriter};
    use eqn_core::solver::{System, SystemSolutionSet};
    use eqn_core::symbol::Symbol;

    use super::*;
    use crate::lattice::rewriter::BooleanRewriter;
    use crate::lattice::solver::BooleanSolver;
    use crate::lattice::tests::{
        join_and_meet_distribute_over_each_other, the_bounds_are_the_least_and_greatest_elements,
        the_lattice_laws_hold,
    };
    use crate::lattice::{BoundedLattice, Lattice, LatticeExpr};

    type Subsets = PowerSetAlgebra<3>;
    type Formula = LatticeExpr<PowerSetAlgebra<2>>;
    type Assignment = Vec<(Symbol<PowerSet<2>>, PowerSet<2>)>;

    /// Every subset of `\{0, ..., N - 1\}`.
    fn subsets<const N: usize>() -> Vec<PowerSet<N>> {
        (0..1usize << N)
            .map(|mask| PowerSet::new((0..N).filter(|point| mask >> point & 1 == 1)))
            .collect()
    }

    fn symbol(name: &str) -> Symbol<PowerSet<2>> {
        Symbol::new(name)
    }

    /// Every assignment of subsets of two points to `names`.
    fn assignments(names: &[&str]) -> Vec<Assignment> {
        names.iter().fold(vec![Vec::new()], |partial, name| {
            partial
                .iter()
                .flat_map(|assignment| {
                    subsets().into_iter().map(move |value| {
                        let mut extended = assignment.clone();
                        extended.push((symbol(name), value));
                        extended
                    })
                })
                .collect()
        })
    }

    fn value(formula: &Formula, assignment: &Assignment) -> PowerSet<2> {
        let assigned = assignment.iter().fold(formula.clone(), |f, (s, v)| {
            f.substituted(s.clone(), &Formula::Const(*v))
        });
        match BooleanRewriter::new().rewritten_expr(assigned) {
            Formula::Const(v) => v,
            other => panic!("{other} is not closed"),
        }
    }

    fn holds(system: &System<Formula>, assignment: &Assignment) -> bool {
        system
            .equations
            .iter()
            .all(|e| value(&e.lhs, assignment) == value(&e.rhs, assignment))
    }

    fn solve(src: &str, unknowns: &[&str]) -> SystemSolutionSet<Formula> {
        let unknowns: Vec<_> = unknowns.iter().map(|name| symbol(name)).collect();
        src.parse::<System<Formula>>()
            .unwrap()
            .solve_for(&unknowns, &BooleanSolver::new())
    }

    /// Checks the family against brute force for every value of the
    /// symbols `others`: each instance solves the system, and each
    /// solution is the instance of the family at itself.
    fn the_family_is_the_solution_set(src: &str, unknowns: &[&str], others: &[&str]) {
        let system: System<Formula> = src.parse().unwrap();
        let SystemSolutionSet::Family { values, parameters } = solve(src, unknowns) else {
            panic!("{src} has a general solution");
        };
        let names: Vec<String> = parameters.iter().map(|p| p.name().to_owned()).collect();
        let names: Vec<&str> = names.iter().map(String::as_str).collect();
        for fixed in assignments(others) {
            for instance in assignments(&names) {
                let context: Assignment = fixed.iter().chain(&instance).cloned().collect();
                let point: Assignment = unknowns
                    .iter()
                    .zip(&values)
                    .map(|(name, v)| (symbol(name), value(v, &context)))
                    .chain(fixed.iter().cloned())
                    .collect();
                assert!(holds(&system, &point), "{src} at {point:?}");
            }
            for candidate in assignments(unknowns) {
                let point: Assignment = candidate.iter().chain(&fixed).cloned().collect();
                if !holds(&system, &point) {
                    continue;
                }
                // NOTE: the parameter `t_i` stands for the unknown `x_i`.
                let at_itself: Assignment = (1..)
                    .map(|index| symbol(&format!("t{index}")))
                    .zip(candidate.iter().map(|(_, v)| *v))
                    .chain(fixed.iter().cloned())
                    .collect();
                for ((_, expected), v) in candidate.iter().zip(&values) {
                    assert_eq!(value(v, &at_itself), *expected, "{src} at {point:?}");
                }
            }
        }
    }

    #[test]
    fn union_and_intersection_are_idempotent_commutative_associative_and_absorb_each_other() {
        the_lattice_laws_hold::<Subsets>(&subsets());
    }

    #[test]
    fn union_and_intersection_distribute_over_each_other() {
        join_and_meet_distribute_over_each_other::<Subsets>(&subsets());
    }

    #[test]
    fn the_empty_subset_and_the_whole_set_bound_the_subsets() {
        the_bounds_are_the_least_and_greatest_elements::<Subsets>(&subsets());
        assert_eq!(Subsets::bottom(), PowerSet::new([]));
        assert_eq!(Subsets::top(), PowerSet::new([0, 1, 2]));
    }

    #[test]
    fn a_subset_and_its_complement_cover_the_set_and_are_disjoint() {
        for a in subsets::<3>() {
            let complement = Subsets::complement(a);
            assert_eq!(Subsets::join(a, complement), Subsets::top());
            assert_eq!(Subsets::meet(a, complement), Subsets::bottom());
            assert_eq!(Subsets::complement(complement), a);
            assert_eq!(a.cardinality() + complement.cardinality(), 3);
        }
    }

    #[test]
    fn de_morgan_duality_holds_for_subsets() {
        for a in subsets::<3>() {
            for b in subsets::<3>() {
                assert_eq!(
                    Subsets::complement(Subsets::join(a, b)),
                    Subsets::meet(Subsets::complement(a), Subsets::complement(b))
                );
                assert_eq!(
                    Subsets::complement(Subsets::meet(a, b)),
                    Subsets::join(Subsets::complement(a), Subsets::complement(b))
                );
            }
        }
    }

    #[test]
    fn the_order_of_the_power_set_is_inclusion() {
        for a in subsets::<3>() {
            for b in subsets::<3>() {
                assert_eq!(Subsets::le(&a, &b), a.is_subset_of(&b));
                assert_eq!(
                    a.is_subset_of(&b),
                    a.points().all(|point| b.contains(point))
                );
            }
        }
        assert!(!PowerSet::<3>::whole().contains(3));
    }

    #[test]
    fn a_subset_prints_its_points_in_increasing_order_and_reads_back() {
        assert_eq!(PowerSet::<3>::new([2, 0]).to_string(), "{0, 2}");
        assert_eq!(PowerSet::<3>::empty().to_string(), "{}");
        assert_eq!(
            "{2,0, 2}".parse::<PowerSet<3>>().unwrap(),
            PowerSet::new([0, 2])
        );
        for a in subsets::<3>() {
            assert_eq!(a.to_string().parse::<PowerSet<3>>().unwrap(), a);
        }
    }

    #[test]
    fn rejects_text_that_is_not_a_subset_of_the_points_below_n() {
        let error = |src: &str| src.parse::<PowerSet<3>>().unwrap_err().to_string();
        assert_eq!(
            error("0, 2"),
            "`0, 2` is not a subset, which is written like `{0, 2}`"
        );
        assert_eq!(error("{0, 3}"), "the point `3` is not below 3");
        assert_eq!(
            error("{0, x}"),
            "`x` is not a point, which is a natural number"
        );
        assert_eq!(
            error("{0,}"),
            "`` is not a point, which is a natural number"
        );
    }

    #[test]
    fn an_expression_over_a_power_set_reads_subsets_as_constants_and_prints_them_back() {
        let expr: Formula = "x & {1, 0} | ~{}".parse().unwrap();
        assert_eq!(
            expr,
            Formula::Join(vec![
                Formula::Meet(vec![
                    Formula::Symbol(symbol("x")),
                    Formula::Const(PowerSet::whole()),
                ]),
                Formula::Const(PowerSet::empty()).complement(),
            ])
        );
        assert_eq!(expr.to_string(), "x & {0, 1} | ~{}");
        assert_eq!(expr.to_string().parse::<Formula>().unwrap(), expr);
        assert!("x | {2}".parse::<Formula>().is_err());
        assert!("x | 1".parse::<Formula>().is_err());
    }

    #[test]
    fn latex_writes_an_expression_over_a_power_set_with_unions_when_asked() {
        let expr: Formula = "x & {0, 1} | ~(y | {})".parse().unwrap();
        assert_eq!(
            expr.latex().to_string(),
            "\\left(x \\wedge \\left\\{0, 1\\right\\}\\right) \\vee \\neg \\left(y \\vee \\emptyset\\right)"
        );
        let sets = LatexPrinter {
            joins_as_unions: true,
            ..LatexPrinter::DEFAULT
        };
        assert_eq!(
            expr.printed_with(&sets).to_string(),
            "\\left(x \\cap \\left\\{0, 1\\right\\}\\right) \\cup \\left(y \\cup \\emptyset\\right)^{c}"
        );
    }

    #[test]
    fn constants_fold_by_union_intersection_and_complement() {
        let boolean = |src: &str| BooleanRewriter::new().rewritten_expr(src.parse().unwrap());
        let folded: Formula = boolean("{0} | {1} & ~{0}");
        assert_eq!(folded, Formula::Const(PowerSet::whole()));
        assert_eq!(boolean("{0} & x | {1} & x"), boolean("x"));
        assert_eq!(boolean("{0} & x & {1}"), boolean("{}"));
        assert_eq!(boolean("{0} & x | {0} & ~x"), boolean("{0}"));
    }

    #[test]
    fn the_blake_form_has_the_values_of_the_formula_on_every_subset() {
        for src in [
            "x & {0} | ~x & y",
            "~(x | {1} & ~y) | x & {0}",
            "({0} | x) & ({1} | ~x) & y",
            "~({0} & x | {1} & ~y)",
        ] {
            let formula: Formula = src.parse().unwrap();
            let form = BooleanRewriter::new().rewritten_expr(formula.clone());
            for assignment in assignments(&["x", "y"]) {
                assert_eq!(
                    value(&form, &assignment),
                    value(&formula, &assignment),
                    "{src} at {assignment:?}"
                );
            }
        }
    }

    #[test]
    fn every_instance_of_the_family_solves_the_system_and_every_solution_is_one() {
        the_family_is_the_solution_set("x & {0} = {0}", &["x"], &[]);
        the_family_is_the_solution_set("x | y = {0, 1}; x & y = {}", &["x", "y"], &[]);
        the_family_is_the_solution_set("x & a = a & {1}", &["x"], &["a"]);
        the_family_is_the_solution_set("x & ~y | ~x & y = a", &["x", "y"], &["a"]);
    }

    #[test]
    fn an_equation_between_disjoint_subsets_has_no_solution() {
        assert_eq!(solve("x & {0} = {1}", &["x"]), SystemSolutionSet::Empty);
        for x in subsets::<2>() {
            assert_ne!(
                x.intersection(PowerSet::new([0])),
                PowerSet::new([1]),
                "{x}"
            );
        }
    }

    #[test]
    fn a_system_solvable_only_for_some_subsets_is_a_condition() {
        let src = "x | a = {0}";
        assert_eq!(
            solve(src, &["x"]),
            SystemSolutionSet::Condition(src.parse().unwrap())
        );
    }

    #[test]
    fn a_point_at_least_n_is_not_a_checked_subset() {
        assert_eq!(PowerSet::<3>::checked_new([0, 3]), None);
        assert_eq!(
            PowerSet::<3>::checked_new([0, 2]),
            Some(PowerSet::new([0, 2]))
        );
    }
}
