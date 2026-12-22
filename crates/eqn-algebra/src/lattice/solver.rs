use std::marker::PhantomData;

use eqn_core::rewriter::{Expression, Rewriter};
use eqn_core::solver::{System, SystemSolutionSet, SystemSolver};
use eqn_core::symbol::Symbol;

use super::rewriter::BooleanRewriter;
use super::{BooleanAlgebra, LatticeExpr};

/// Solves systems of equations over a Boolean algebra by Boole's
/// successive elimination.
///
/// The system is one equation `h = 0`, with `h` the join of the
/// symmetric differences of the two sides. An unknown `x` is eliminated
/// through `h(0) \wedge h(1) = 0`, which holds exactly when some `x`
/// solves `h = 0`, and then `x = h(0) \vee (t \wedge \neg h(1))` runs
/// over all solutions as the parameter `t` runs over the algebra. The
/// family is reproductive: a solution is the instance of the family at
/// itself.
///
/// The answer is [`SystemSolutionSet::Empty`] when the condition left
/// after eliminating every unknown is a constant other than `\bot`, and
/// [`SystemSolutionSet::Condition`] when it depends on the other symbols.
///
/// # Mental model
///
/// Boolean algebra is linear algebra with idempotence: a system is a
/// single condition `h = 0`, an unknown is removed by asking whether
/// either of its two values works, and what is left says when a solution
/// exists. The parameters of the answer are the freedom the system leaves.
///
/// # Examples
///
/// Two unknowns that must split the whole set between them: a free choice
/// of `x`, and `y` is whatever is left.
///
/// ```
/// use eqn_algebra::lattice::solver::BooleanSolver;
/// use eqn_algebra::lattice::{And, LatticeExpr, Or};
/// use eqn_core::solver::{System, SystemSolutionSet};
/// use eqn_core::symbol::Symbol;
///
/// type Formula = LatticeExpr<(Or, And)>;
///
/// let system = "x | y = 1; x & y = 0".parse::<System<Formula>>().unwrap();
/// let unknowns = [Symbol::new("x"), Symbol::new("y")];
///
/// assert_eq!(
///     system.solve_for(&unknowns, &BooleanSolver::new()),
///     SystemSolutionSet::Family {
///         values: vec!["t1".parse().unwrap(), "~t1".parse().unwrap()],
///         parameters: vec![Symbol::new("t1")],
///     }
/// );
/// ```
///
/// An equation that holds only for some values of the other symbols is
/// returned as the condition on them:
///
/// ```
/// use eqn_algebra::lattice::solver::BooleanSolver;
/// use eqn_algebra::lattice::{And, LatticeExpr, Or};
/// use eqn_core::solver::{System, SystemSolutionSet};
/// use eqn_core::symbol::Symbol;
///
/// type Formula = LatticeExpr<(Or, And)>;
///
/// let system = "x & a = b".parse::<System<Formula>>().unwrap();
/// assert_eq!(
///     system
///         .clone()
///         .solve_for(&[Symbol::new("x")], &BooleanSolver::new()),
///     SystemSolutionSet::Condition(system)
/// );
/// ```
///
/// NOTE: the Blake form of the eliminated equations can grow
/// exponentially with the number of symbols.
#[derive_where::derive_where(Clone, Copy, Default)]
pub struct BooleanSolver<L> {
    _lattice_marker: PhantomData<L>,
}

impl<L: BooleanAlgebra> BooleanSolver<L> {
    /// The solver.
    pub fn new() -> Self {
        Self::default()
    }

    /// `h` at `x = \bot` and at `x = \top`.
    fn cofactors(h: &LatticeExpr<L>, x: &Symbol<L::Domain>) -> (LatticeExpr<L>, LatticeExpr<L>) {
        (
            h.clone()
                .substituted(x.clone(), &LatticeExpr::Const(L::bottom())),
            h.clone()
                .substituted(x.clone(), &LatticeExpr::Const(L::top())),
        )
    }
}

impl<L: BooleanAlgebra> SystemSolver for BooleanSolver<L> {
    type Expr = LatticeExpr<L>;

    fn solve(
        &self,
        system: System<Self::Expr>,
        unknowns: &[Symbol<L::Domain>],
    ) -> SystemSolutionSet<Self::Expr> {
        let rewriter = BooleanRewriter::<L>::new();
        let differences = system
            .equations
            .iter()
            .map(|equation| {
                let (lhs, rhs) = (equation.lhs.clone(), equation.rhs.clone());
                lhs.clone()
                    .meet(rhs.clone().complement())
                    .join(lhs.complement().meet(rhs))
            })
            .fold(LatticeExpr::Const(L::bottom()), LatticeExpr::join);

        // NOTE: `eliminated[k]` is the equation in the unknowns but the
        // last `k`.
        let mut eliminated = vec![rewriter.rewritten_expr(differences)];
        for unknown in unknowns.iter().rev() {
            let h = eliminated.last().expect("the list starts nonempty");
            let (zero, one) = Self::cofactors(h, unknown);
            eliminated.push(rewriter.rewritten_expr(zero.meet(one)));
        }
        let consistency = eliminated.last().expect("the list starts nonempty");
        if *consistency != LatticeExpr::Const(L::bottom()) {
            return match consistency.free_symbols().is_empty() {
                true => SystemSolutionSet::Empty,
                false => SystemSolutionSet::Condition(system),
            };
        }

        let parameters = system.fresh_parameters(unknowns, unknowns.len());
        let mut values: Vec<LatticeExpr<L>> = Vec::new();
        for (index, (unknown, parameter)) in unknowns.iter().zip(&parameters).enumerate() {
            let h = unknowns[..index].iter().zip(&values).fold(
                eliminated[unknowns.len() - index - 1].clone(),
                |h, (solved, value)| h.substituted(solved.clone(), value),
            );
            let (zero, one) = Self::cofactors(&h, unknown);
            let free = LatticeExpr::Symbol(parameter.clone()).meet(one.complement());
            values.push(rewriter.rewritten_expr(zero.join(free)));
        }
        let parameters = parameters
            .into_iter()
            .filter(|parameter| values.iter().any(|value| value.contains_symbol(parameter)))
            .collect();
        SystemSolutionSet::Family { values, parameters }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lattice::{And, Or, Truth};

    type Truths = (Or, And);
    type Formula = LatticeExpr<Truths>;

    fn symbol(name: &str) -> Symbol<Truth> {
        Symbol::new(name)
    }

    fn solve(system: &str, unknowns: &[&str]) -> SystemSolutionSet<Formula> {
        let unknowns: Vec<_> = unknowns.iter().map(|name| symbol(name)).collect();
        system
            .parse::<System<Formula>>()
            .unwrap()
            .solve_for(&unknowns, &BooleanSolver::new())
    }

    /// Every assignment of truth values to `names`.
    fn assignments(names: &[&str]) -> Vec<Vec<(Symbol<Truth>, Truth)>> {
        (0..1u32 << names.len())
            .map(|row| {
                names
                    .iter()
                    .enumerate()
                    .map(|(bit, name)| (symbol(name), Truth(row >> bit & 1 == 1)))
                    .collect()
            })
            .collect()
    }

    fn value(formula: &Formula, assignment: &[(Symbol<Truth>, Truth)]) -> Truth {
        let assigned = assignment.iter().fold(formula.clone(), |f, (s, v)| {
            f.substituted(s.clone(), &Formula::Const(*v))
        });
        match BooleanRewriter::new().rewritten_expr(assigned) {
            Formula::Const(v) => v,
            other => panic!("{other} is not closed"),
        }
    }

    fn holds(system: &System<Formula>, assignment: &[(Symbol<Truth>, Truth)]) -> bool {
        system
            .equations
            .iter()
            .all(|e| value(&e.lhs, assignment) == value(&e.rhs, assignment))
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
                let context: Vec<_> = fixed.iter().chain(&instance).cloned().collect();
                let point: Vec<_> = unknowns
                    .iter()
                    .zip(&values)
                    .map(|(name, v)| (symbol(name), value(v, &context)))
                    .chain(fixed.iter().cloned())
                    .collect();
                assert!(holds(&system, &point), "{src} at {point:?}");
            }
            for candidate in assignments(unknowns) {
                let point: Vec<_> = candidate.iter().chain(&fixed).cloned().collect();
                if !holds(&system, &point) {
                    continue;
                }
                // NOTE: the parameter `t_i` stands for the unknown `x_i`.
                let at_itself: Vec<_> = (1..)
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
    fn every_instance_of_the_family_solves_the_system_and_every_solution_is_one() {
        the_family_is_the_solution_set("x | a = 1", &["x"], &["a"]);
        the_family_is_the_solution_set("x & y = a; x | y = 1", &["x", "y"], &["a"]);
        the_family_is_the_solution_set("x & ~y | ~x & y = a", &["x", "y"], &["a"]);
        the_family_is_the_solution_set("x | y | z = 1; x & y = 0", &["x", "y", "z"], &[]);
        the_family_is_the_solution_set("x & a = a & b; y | x = y", &["x", "y"], &["a", "b"]);
    }

    #[test]
    fn a_determined_system_has_one_solution_without_parameters() {
        assert_eq!(
            solve("x | y = 0", &["x", "y"]),
            SystemSolutionSet::point(vec!["0".parse().unwrap(), "0".parse().unwrap()])
        );
        assert_eq!(
            solve("~x = a & b", &["x"]),
            SystemSolutionSet::point(vec![
                BooleanRewriter::new().rewritten_expr("~(a & b)".parse().unwrap())
            ])
        );
    }

    #[test]
    fn an_unconstrained_unknown_is_its_parameter() {
        assert_eq!(
            solve("x | ~x = 1", &["x"]),
            SystemSolutionSet::Family {
                values: vec!["t1".parse().unwrap()],
                parameters: vec![symbol("t1")],
            }
        );
    }

    #[test]
    fn a_contradiction_has_no_solution() {
        assert_eq!(solve("x & ~x = 1", &["x"]), SystemSolutionSet::Empty);
        assert_eq!(
            solve("x | y = 0; x = 1", &["x", "y"]),
            SystemSolutionSet::Empty
        );
    }

    #[test]
    fn a_system_solvable_only_for_some_values_of_the_other_symbols_is_a_condition() {
        let src = "x & a = b";
        assert_eq!(
            solve(src, &["x"]),
            SystemSolutionSet::Condition(src.parse().unwrap())
        );
    }
}
