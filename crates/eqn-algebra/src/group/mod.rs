use eqn_core::evaluate::Evaluate;
use eqn_core::op::{BinaryOperator, Commutative, Inverse};
use eqn_core::rewriter::Expression;
use eqn_core::set::Set;
use eqn_core::symbol::Symbol;

use crate::monoid::{Monoid, MonoidElem};

/// Cyclic subgroups and discrete logarithms.
pub mod cyclic;
/// Free groups and equations with one unknown in them.
pub mod free;
/// Normal subgroups.
pub mod normal;
mod parse;
/// Symmetric groups and conjugacy in them.
pub mod permutation;
/// Subgroups of symmetric groups, by a base and a strong generating set.
pub mod permutation_group;
mod print;
/// Quotient groups by a normal subgroup.
pub mod quotient;
/// Rewriters that canonicalize group expressions.
pub mod rewriter;
/// Solvers for equations in a group.
pub mod solver;

/// A group: a set equipped with an associative binary operation, an identity
/// element, and a two-sided inverse for every element.
///
/// The inherited [`Monoid`] supplies the set, operation, and identity.
/// [`Inverse`] declares that, for every element `x`, both
/// `inverse(x) * x` and `x * inverse(x)` equal [`Monoid::identity`], where `*`
/// denotes [`Monoid::apply`]. Rust cannot verify these laws, so implementations
/// should cover them with property tests where practical.
///
/// # Mental model
///
/// Symmetries, or reversible steps: every move can be undone, moves compose
/// in order, and doing nothing is a move. The integers under addition, the
/// rotations of a square, the permutations of `n` points. Because every
/// element can be cancelled, equations of the form `a x = b` always have
/// exactly one solution, `x = a^{-1} b`.
///
/// # Why this shape
///
/// A group is a [`Monoid`] whose operator also implements [`Inverse`], so
/// the trait adds one law and no data. The blanket impl means the
/// classification is automatic: declare the inverse on the operator and
/// every group rewriter and solver applies, with nothing else to write.
///
/// Group and [`AbelianGroup`] are kept apart because the answers differ.
/// Without commutativity, `x y x^{-1}` is a conjugate, not `y`, and a
/// solver that moved `x` across would be wrong. The group rewriter keeps
/// the order of factors, so it cancels only what stands next to its
/// inverse; the abelian one may collect across the whole product.
///
/// # Examples
///
/// The same expression under both rewriters. `x + y - x - y + x` has no
/// adjacent inverse pair, so the group rewriter leaves it; commutativity
/// lets the abelian rewriter cancel `y` against `-y` and `x` against `-x`,
/// leaving one `x`.
///
/// ```
/// use eqn_algebra::group::GroupExpr;
/// use eqn_algebra::group::rewriter::{AbelianGroupRewriter, GroupRewriter};
/// use eqn_algebra::number::ZAdd;
/// use eqn_core::rewriter::Expression;
///
/// type Expr = GroupExpr<(ZAdd,)>;
///
/// let word = "x + y - x - y + x".parse::<Expr>().unwrap();
///
/// assert_eq!(word.rewritten(&GroupRewriter::new()), word);
/// assert_eq!(
///     word.rewritten(&AbelianGroupRewriter::new()),
///     "x".parse::<Expr>().unwrap()
/// );
/// ```
///
/// Solving uses the same split. In a group the unknown `y` is conjugated by
/// `x`; in an abelian group it is not.
///
/// ```
/// use eqn_algebra::group::GroupExpr;
/// use eqn_algebra::group::solver::{AbelianGroupSolver, GroupSolver};
/// use eqn_algebra::number::ZAdd;
/// use eqn_core::solver::{Equation, SolutionSet};
/// use eqn_core::symbol::Symbol;
///
/// type Expr = GroupExpr<(ZAdd,)>;
///
/// let equation = "x + y - x = 3".parse::<Equation<Expr>>().unwrap();
/// let y = Symbol::new("y");
///
/// assert_eq!(
///     equation.clone().solve_for(&y, &AbelianGroupSolver::new()),
///     SolutionSet::Finite(vec!["3".parse().unwrap()])
/// );
/// assert_eq!(
///     equation.solve_for(&y, &GroupSolver::new()),
///     SolutionSet::Finite(vec!["-x + 3 + x".parse().unwrap()])
/// );
/// ```
///
/// # See also
///
/// [`quotient`] and [`normal`] for quotient groups, [`permutation`] and
/// [`permutation_group`] for symmetric groups and their subgroups,
/// [`cyclic`] for discrete logarithms and [`free`] for equations in free
/// groups.
pub trait Group: Monoid<Operator: BinaryOperator + Inverse> {
    /// Source spelling of "apply to the inverse": `a INVERSE_SYMBOL b` and
    /// `INVERSE_SYMBOL a`.
    const INVERSE_SYMBOL: &'static str = <Self::Operator as Inverse>::INVERSE_SYMBOL;

    /// Returns the two-sided inverse of `value` under the group's operation.
    fn inverse(value: MonoidElem<Self>) -> MonoidElem<Self> {
        <Self::Operator as Inverse>::inverse(value)
    }
}

/// Classifies every monoid whose operation supplies inverses as a group.
impl<M> Group for M
where
    M: Monoid,
    M::Operator: Inverse,
{
}

/// An abelian group: a group whose operation is commutative.
///
/// In addition to the group laws, `x * y` must equal `y * x` for every pair of
/// elements in the set. [`Commutative`] declares this law.
///
/// This is the rung that the additive part of every ring reaches, so the
/// abelian group rewriter and solver are what a ring's sums go through.
pub trait AbelianGroup: Group + Monoid<Operator: Commutative> {}

/// Classifies every group with a commutative operation as an abelian group.
impl<G> AbelianGroup for G
where
    G: Group,
    G::Operator: Commutative,
{
}

/// An expression tree over a group. `Inv` is the operation that distinguishes
/// it from a [`crate::monoid::MonoidExpr`].
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq)]
pub enum GroupExpr<G: Group> {
    /// An element of the group.
    Const(MonoidElem<G>),
    /// A variable.
    Symbol(Symbol<G::Domain>),
    /// The inverse `a^{-1}`.
    Inv(Box<GroupExpr<G>>),
    /// The product `a_1 * ... * a_n`, in order.
    Op(Vec<GroupExpr<G>>),
    /// `base^{exponent}`; a negative exponent is a power of the inverse.
    Pow {
        /// The base.
        base: Box<GroupExpr<G>>,
        /// The integer exponent.
        exponent: isize,
    },
}

impl<D: Set, G: Group<Domain = D>> From<Symbol<D>> for GroupExpr<G> {
    fn from(value: Symbol<D>) -> Self {
        Self::Symbol(value)
    }
}

/// Evaluation by the group's operation and inverse: powers of a constant are
/// repeated products of it, or of its inverse for a negative exponent.
impl<G: Group> Evaluate for GroupExpr<G> {
    fn constant(value: G::Domain) -> Self {
        Self::Const(value)
    }

    fn as_constant(&self) -> Option<&G::Domain> {
        match self {
            Self::Const(value) => Some(value),
            _ => None,
        }
    }

    fn fold_node(&mut self) {
        let folded = match self {
            Self::Const(_) | Self::Symbol(_) => None,
            Self::Inv(inner) => inner
                .as_constant()
                .map(|value| Self::Const(G::inverse(value.clone()))),
            Self::Pow { base, exponent } => base
                .as_constant()
                .map(|value| Self::pow_constant(value.clone(), *exponent)),
            Self::Op(operands) => operands
                .iter()
                .map(Self::as_constant)
                .collect::<Option<Vec<_>>>()
                .map(|values| {
                    Self::Const(
                        values
                            .into_iter()
                            .cloned()
                            .reduce(G::apply)
                            .unwrap_or_else(G::identity),
                    )
                }),
        };
        if let Some(folded) = folded {
            *self = folded;
        }
    }
}

impl<G: Group> Expression for GroupExpr<G> {
    type Domain = G::Domain;

    fn children(&self) -> &[Self] {
        match self {
            Self::Const(_) | Self::Symbol(_) => &[],
            Self::Inv(inner) | Self::Pow { base: inner, .. } => std::slice::from_ref(inner),
            Self::Op(v) => v,
        }
    }

    fn children_mut(&mut self) -> &mut [Self] {
        match self {
            Self::Const(_) | Self::Symbol(_) => &mut [],
            Self::Inv(inner) | Self::Pow { base: inner, .. } => std::slice::from_mut(inner),
            Self::Op(v) => v,
        }
    }

    fn as_symbol(&self) -> Option<&Symbol<Self::Domain>> {
        match self {
            Self::Symbol(s) => Some(s),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use std::ops::Add;

    use eqn_core::op::BinaryOperator;
    use eqn_core::quotient::{Congruence, NormalForm};

    use super::*;
    use crate::group::normal::NormalSubgroup;

    #[derive(BinaryOperator)]
    #[operator(domain = i64, symbol = "+", apply = Add::add, identity = 0, inverse = |a| -a, inverse_symbol = "-", associative, commutative)]
    pub(super) struct Addition;

    pub(super) type IntegerAdditionGroup = (Addition,);

    #[derive(Clone, Copy, Debug, Eq, PartialEq, Set)]
    pub(super) struct Symmetry {
        rotation: u8,
        pub(super) reflected: bool,
    }

    impl Symmetry {
        pub(super) const fn new(rotation: u8, reflected: bool) -> Self {
            Self {
                rotation,
                reflected,
            }
        }

        const fn applied(self, rhs: Self) -> Self {
            let rhs_rotation = if self.reflected {
                (3 - rhs.rotation) % 3
            } else {
                rhs.rotation
            };
            Symmetry::new(
                (self.rotation + rhs_rotation) % 3,
                self.reflected ^ rhs.reflected,
            )
        }

        const fn identity() -> Self {
            Self::new(0, false)
        }

        const fn inversed(self) -> Self {
            let rotation = if self.reflected {
                self.rotation
            } else {
                (3 - self.rotation) % 3
            };
            Self::new(rotation, self.reflected)
        }
    }

    #[derive(BinaryOperator)]
    #[operator(domain = Symmetry, symbol = "*", apply = Symmetry::applied, identity = Symmetry::identity(), inverse = Symmetry::inversed, inverse_symbol = "/", associative)]
    pub(super) struct Compose;

    pub(super) type D3 = (Compose,);

    pub(super) fn symmetries() -> [Symmetry; 6] {
        [
            Symmetry::new(0, false),
            Symmetry::new(1, false),
            Symmetry::new(2, false),
            Symmetry::new(0, true),
            Symmetry::new(1, true),
            Symmetry::new(2, true),
        ]
    }

    struct EvenIntegers;

    impl NormalForm<i64> for EvenIntegers {
        fn reduce(value: i64) -> i64 {
            value.rem_euclid(2)
        }
    }

    impl Congruence<Addition> for EvenIntegers {}

    impl NormalSubgroup for EvenIntegers {
        type Group = IntegerAdditionGroup;
    }

    #[test]
    fn invertible_monoid_is_a_group() {
        assert_eq!(IntegerAdditionGroup::inverse(7), -7);
    }

    #[test]
    fn inverse_satisfies_both_group_laws() {
        for value in [-10, -1, 0, 1, 10] {
            let inverse = IntegerAdditionGroup::inverse(value);

            assert_eq!(
                IntegerAdditionGroup::apply(inverse, value),
                IntegerAdditionGroup::identity()
            );
            assert_eq!(
                IntegerAdditionGroup::apply(value, inverse),
                IntegerAdditionGroup::identity()
            );
        }
    }

    #[test]
    fn even_integers_form_a_subgroup() {
        for value in [-10, -2, 0, 4, 12] {
            assert!(EvenIntegers::contains(&IntegerAdditionGroup::inverse(
                value
            )));
        }
    }

    #[test]
    fn reduction_mod_two_is_a_congruence_for_addition() {
        for a in -5..=5 {
            for b in -5..=5 {
                assert_eq!(
                    EvenIntegers::reduce(Addition::apply(a, b)),
                    EvenIntegers::reduce(Addition::apply(
                        EvenIntegers::reduce(a),
                        EvenIntegers::reduce(b)
                    ))
                );
            }
        }
    }

    #[test]
    fn abelian_group_operator_is_commutative() {
        for lhs in [-10, -1, 0, 1, 10] {
            for rhs in [-10, -1, 0, 1, 10] {
                assert_eq!(
                    IntegerAdditionGroup::apply(lhs, rhs),
                    IntegerAdditionGroup::apply(rhs, lhs)
                );
            }
        }
    }

    pub(super) type Expr = GroupExpr<IntegerAdditionGroup>;

    pub(super) fn expr(src: &str) -> Expr {
        src.parse().unwrap()
    }

    #[test]
    fn descendants_are_preorder_left_to_right() {
        let (x, y) = (expr("x"), expr("y"));
        let (inv, pow) = (expr("inv(x)"), expr("y^2"));
        let product = expr("inv(x) + y^2");

        assert_eq!(product.children(), [inv.clone(), pow.clone()]);
        assert_eq!(
            product.descendants().collect::<Vec<_>>(),
            [&inv, &x, &pow, &y]
        );
        assert_eq!(product.degrees_of_freedom(), 2);

        let mut product = product;
        let mut seen = vec![];
        let mut walk = product.descendants_mut();
        while let Some(e) = walk.next() {
            seen.push(e.clone());
            if matches!(e, Expr::Pow { .. }) {
                walk.skip_children();
            }
        }
        assert_eq!(seen, [inv, x, pow]);
    }

    #[test]
    fn group_expression_supports_substitution() {
        let product = expr("x + inv(x) + (x + y)^2");

        assert_eq!(product.degrees_of_freedom(), 2);
        assert_eq!(
            product.substituted(Symbol::new("x"), &expr("4")),
            expr("4 + inv(4) + (4 + y)^2")
        );
    }
}
