use std::cmp::Ordering;
use std::marker::PhantomData;

use eqn_core::rewriter::Rewriter;

use super::{BooleanAlgebra, DistributiveLattice, Lattice, LatticeElem, LatticeExpr};

// ================================================================================
// Lattice laws
// ================================================================================

impl<L: Lattice> LatticeExpr<L> {
    /// Structural order used for canonical sorting. Never compares domain
    /// elements: constants tie, which keeps `Ord` off the domain.
    fn cmp_structural(&self, other: &Self) -> Ordering {
        const fn rank<L: Lattice>(e: &LatticeExpr<L>) -> u8 {
            match e {
                LatticeExpr::Const(_) => 0,
                LatticeExpr::Symbol(_) => 1,
                LatticeExpr::Complement(_) => 2,
                LatticeExpr::Meet(_) => 3,
                LatticeExpr::Join(_) => 4,
            }
        }

        match (self, other) {
            (Self::Symbol(a), Self::Symbol(b)) => a.cmp(b),
            (Self::Complement(a), Self::Complement(b)) => a.cmp_structural(b),
            (Self::Meet(a), Self::Meet(b)) | (Self::Join(a), Self::Join(b)) => {
                Self::cmp_lists(a, b)
            }
            (a, b) => rank(a).cmp(&rank(b)),
        }
    }

    /// The lexicographic order of two lists under [`Self::cmp_structural`].
    fn cmp_lists(a: &[Self], b: &[Self]) -> Ordering {
        a.iter()
            .zip(b)
            .map(|(i, j)| i.cmp_structural(j))
            .find(|c| *c != Ordering::Equal)
            .unwrap_or(a.len().cmp(&b.len()))
    }

    /// The operands of `self` when it is a join (`join` set) or a meet
    /// (`join` unset), and `self` alone otherwise.
    fn operands(&self, join: bool) -> &[Self] {
        match (self, join) {
            (Self::Join(operands), true) | (Self::Meet(operands), false) => operands,
            (other, _) => std::slice::from_ref(other),
        }
    }

    /// The normal form under associativity, commutativity, idempotence
    /// and absorption.
    fn normalized(self) -> Self {
        match self {
            Self::Const(_) | Self::Symbol(_) => self,
            Self::Complement(inner) => inner.normalized().complement(),
            Self::Join(operands) => Self::combined(operands, true),
            Self::Meet(operands) => Self::combined(operands, false),
        }
    }

    /// The join (`join` set) or the meet of the operands: nested
    /// operations of the same kind are spliced, constants fold into one,
    /// repeated operands are dropped, and so is every operand that
    /// another one absorbs.
    fn combined(operands: Vec<Self>, join: bool) -> Self {
        let mut constant: Option<LatticeElem<L>> = None;
        let mut rest: Vec<Self> = Vec::new();
        for operand in operands {
            let operand = operand.normalized();
            let parts = match (operand, join) {
                (Self::Join(parts), true) | (Self::Meet(parts), false) => parts,
                (other, _) => vec![other],
            };
            for part in parts {
                match part {
                    Self::Const(c) => {
                        constant = Some(match (constant.take(), join) {
                            (Some(k), true) => L::join(k, c),
                            (Some(k), false) => L::meet(k, c),
                            (None, _) => c,
                        });
                    }
                    other if rest.contains(&other) => {}
                    other => rest.push(other),
                }
            }
        }
        rest.sort_by(Self::cmp_structural);

        let all: Vec<Self> = constant.map(Self::Const).into_iter().chain(rest).collect();
        // NOTE: `a \vee (a \wedge b) = a`: an operand is absorbed when its
        // operands under the other operation include all those of another
        // operand.
        let absorbed = |operand: &Self| {
            all.iter().any(|other| {
                other != operand
                    && other
                        .operands(!join)
                        .iter()
                        .all(|part| operand.operands(!join).contains(part))
            })
        };
        let mut kept: Vec<Self> = all
            .iter()
            .filter(|operand| !absorbed(operand))
            .cloned()
            .collect();
        match (kept.len(), join) {
            (1, _) => kept.pop().expect("one operand is kept"),
            (_, true) => Self::Join(kept),
            (_, false) => Self::Meet(kept),
        }
    }
}

/// Normalizes lattice expressions with the lattice laws alone:
/// associativity, commutativity and idempotence of the join and of the
/// meet, and absorption. Nested joins and meets flatten, constants fold,
/// operands sort, and repeated and absorbed operands drop.
///
/// This is the weakest of the three rewriters of this module and the only
/// one for a lattice that is not distributive. [`DistributiveLatticeRewriter`]
/// and [`BooleanRewriter`] decide more, and need more.
///
/// NOTE: equal elements of the free lattice may keep different forms;
/// the word problem of free lattices needs Whitman's condition, which
/// this rewriter does not test.
#[derive_where::derive_where(Clone, Copy, Default)]
pub struct LatticeRewriter<L> {
    _lattice_marker: PhantomData<L>,
}

impl<L: Lattice> LatticeRewriter<L> {
    /// The rewriter.
    pub fn new() -> Self {
        Self::default()
    }
}

impl<L: Lattice> Rewriter for LatticeRewriter<L> {
    type Expr = LatticeExpr<L>;

    fn rewrite_expr(&self, expr: &mut Self::Expr) {
        let taken = std::mem::replace(expr, LatticeExpr::Join(Vec::new()));
        *expr = taken.normalized();
    }
}

// ================================================================================
// Distributive laws
// ================================================================================

/// A meet of a constant and of literals, one term of a join of meets.
/// Without a constant the term is the meet of its literals alone.
#[derive_where::derive_where(Clone)]
struct Term<L: Lattice> {
    constant: Option<LatticeElem<L>>,
    /// Sorted by [`LatticeExpr::cmp_structural`], without repetition.
    literals: Vec<LatticeExpr<L>>,
}

impl<L: Lattice> Term<L> {
    /// The meet of the two terms.
    fn meet(&self, other: &Self) -> Self {
        let constant = match (self.constant.clone(), other.constant.clone()) {
            (Some(a), Some(b)) => Some(L::meet(a, b)),
            (a, None) => a,
            (None, b) => b,
        };
        let mut literals = self.literals.clone();
        for literal in &other.literals {
            if !literals.contains(literal) {
                literals.push(literal.clone());
            }
        }
        literals.sort_by(LatticeExpr::cmp_structural);
        Self { constant, literals }
    }

    /// Whether `self \vee other = self`, read off the literals and the
    /// constants: the literals of `self` are among those of `other` and
    /// the constant of `other` is below that of `self`.
    fn absorbs(&self, other: &Self) -> bool {
        let below = match (&other.constant, &self.constant) {
            (_, None) => true,
            (None, Some(_)) => false,
            (Some(a), Some(b)) => L::le(a, b),
        };
        below
            && self
                .literals
                .iter()
                .all(|literal| other.literals.contains(literal))
    }

    /// The term without the literal `literal`.
    fn without(&self, literal: &LatticeExpr<L>) -> Self {
        Self {
            constant: self.constant.clone(),
            literals: self
                .literals
                .iter()
                .filter(|other| *other != literal)
                .cloned()
                .collect(),
        }
    }

    /// The terms with equal literals joined into one, by distributivity:
    /// `(c \wedge m) \vee (d \wedge m) = (c \vee d) \wedge m`.
    fn grouped(terms: Vec<Self>) -> Vec<Self> {
        let mut groups: Vec<Self> = Vec::new();
        for term in terms {
            match groups
                .iter_mut()
                .find(|group| group.literals == term.literals)
            {
                Some(group) => {
                    group.constant = match (group.constant.take(), term.constant) {
                        (Some(a), Some(b)) => Some(L::join(a, b)),
                        _ => None,
                    };
                }
                None => groups.push(term),
            }
        }
        groups
    }

    /// The terms that no other term absorbs, shortest first. The terms
    /// have pairwise different literals.
    fn reduced(terms: Vec<Self>) -> Vec<Self> {
        let mut kept: Vec<Self> = terms
            .iter()
            .enumerate()
            .filter(|(i, term)| {
                !terms
                    .iter()
                    .enumerate()
                    .any(|(j, other)| j != *i && other.absorbs(term))
            })
            .map(|(_, term)| term.clone())
            .collect();
        kept.sort_by(|a, b| {
            a.literals
                .len()
                .cmp(&b.literals.len())
                .then_with(|| LatticeExpr::cmp_lists(&a.literals, &b.literals))
        });
        kept
    }

    fn into_expr(self) -> LatticeExpr<L> {
        let mut operands: Vec<LatticeExpr<L>> = self
            .constant
            .map(LatticeExpr::Const)
            .into_iter()
            .chain(self.literals)
            .collect();
        match operands.len() {
            1 => operands.pop().expect("one operand"),
            _ => LatticeExpr::Meet(operands),
        }
    }
}

impl<L: DistributiveLattice> LatticeExpr<L> {
    /// The expression as a join of meets, by distributing every meet
    /// over the joins under it. A complement is a literal, with its
    /// operand in distributive normal form.
    fn terms(self) -> Vec<Term<L>> {
        match self {
            Self::Const(c) => vec![Term {
                constant: Some(c),
                literals: Vec::new(),
            }],
            Self::Symbol(_) => vec![Term {
                constant: None,
                literals: vec![self],
            }],
            Self::Complement(inner) => vec![Term {
                constant: None,
                literals: vec![inner.distributive_normal().complement()],
            }],
            Self::Join(operands) => operands.into_iter().flat_map(Self::terms).collect(),
            Self::Meet(operands) => operands.into_iter().map(Self::terms).fold(
                vec![Term {
                    constant: None,
                    literals: Vec::new(),
                }],
                |product, terms| {
                    product
                        .iter()
                        .flat_map(|a| terms.iter().map(move |b| a.meet(b)))
                        .collect()
                },
            ),
        }
    }

    /// The join of the terms.
    fn from_terms(terms: Vec<Term<L>>) -> Self {
        let mut operands: Vec<Self> = terms.into_iter().map(Term::into_expr).collect();
        match operands.len() {
            1 => operands.pop().expect("one operand"),
            _ => Self::Join(operands),
        }
    }

    /// The join of meets in which no term absorbs another.
    fn distributive_normal(self) -> Self {
        Self::from_terms(Term::reduced(Term::grouped(self.terms())))
    }
}

/// Normalizes expressions over a distributive lattice into a join of
/// meets in which terms with the same literals are merged and no term
/// absorbs another. Two expressions without constants are equal in every
/// distributive lattice exactly when their normal forms agree.
///
/// A complement is kept as an unknown of its own.
///
/// Applies to every [`DistributiveLattice`], which are exactly the lattices
/// whose two operations distribute over each other.
#[derive_where::derive_where(Clone, Copy, Default)]
pub struct DistributiveLatticeRewriter<L> {
    _lattice_marker: PhantomData<L>,
}

impl<L: DistributiveLattice> DistributiveLatticeRewriter<L> {
    /// The rewriter.
    pub fn new() -> Self {
        Self::default()
    }
}

impl<L: DistributiveLattice> Rewriter for DistributiveLatticeRewriter<L> {
    type Expr = LatticeExpr<L>;

    fn rewrite_expr(&self, expr: &mut Self::Expr) {
        let taken = std::mem::replace(expr, LatticeExpr::Join(Vec::new()));
        *expr = taken.distributive_normal();
    }
}

// ================================================================================
// Boolean laws
// ================================================================================

impl<L: BooleanAlgebra> Term<L> {
    /// The term with a constant `\top` dropped; `None` when the term is
    /// `\bot`: its constant is `\bot` or it holds a symbol and its
    /// complement.
    fn boolean(mut self) -> Option<Self> {
        if self.constant.as_ref() == Some(&L::top()) {
            self.constant = None;
        }
        let contradicts = self.literals.iter().any(|literal| {
            matches!(literal, LatticeExpr::Complement(inner) if self.literals.contains(inner))
        });
        (!contradicts && self.constant.as_ref() != Some(&L::bottom())).then_some(self)
    }

    /// The consensus terms of the pairs of `terms` that no term already
    /// absorbs: for `x \wedge s` and `\neg x \wedge t`, the term
    /// `s \wedge t`.
    fn consensus(terms: &[Self]) -> Vec<Self> {
        let mut found: Vec<Self> = Vec::new();
        for s in terms {
            for t in terms {
                for literal in &s.literals {
                    let opposite = literal.clone().complement();
                    if !t.literals.contains(&opposite) {
                        continue;
                    }
                    let Some(resolvent) = s.without(literal).meet(&t.without(&opposite)).boolean()
                    else {
                        continue;
                    };
                    if !terms.iter().chain(&found).any(|u| u.absorbs(&resolvent)) {
                        found.push(resolvent);
                    }
                }
            }
        }
        found
    }
}

impl<L: BooleanAlgebra> LatticeExpr<L> {
    /// The expression, or its complement when `negated` is set, with
    /// every complement pushed down to the symbols by De Morgan duality
    /// and the double complement law, and taken on the constants.
    fn negation_normal(self, negated: bool) -> Self {
        let each = |operands: Vec<Self>| -> Vec<Self> {
            operands
                .into_iter()
                .map(|operand| operand.negation_normal(negated))
                .collect()
        };
        match (self, negated) {
            (Self::Const(c), true) => Self::Const(L::complement(c)),
            (Self::Symbol(s), true) => Self::Symbol(s).complement(),
            (leaf @ (Self::Const(_) | Self::Symbol(_)), false) => leaf,
            (Self::Complement(inner), _) => inner.negation_normal(!negated),
            (Self::Join(operands), false) | (Self::Meet(operands), true) => {
                Self::Join(each(operands))
            }
            (Self::Meet(operands), false) | (Self::Join(operands), true) => {
                Self::Meet(each(operands))
            }
        }
    }

    /// The Blake canonical form: the join of all prime implicants.
    fn blake(self) -> Self {
        let clean = |terms: Vec<Term<L>>| -> Vec<Term<L>> {
            Term::reduced(
                Term::grouped(terms)
                    .into_iter()
                    .filter_map(Term::boolean)
                    .collect(),
            )
        };
        let mut terms = clean(
            self.negation_normal(false)
                .terms()
                .into_iter()
                .filter_map(Term::boolean)
                .collect(),
        );
        loop {
            let found = Term::consensus(&terms);
            if found.is_empty() {
                break;
            }
            terms.extend(found);
            terms = clean(terms);
        }
        match terms.as_slice() {
            [] => Self::Const(L::bottom()),
            [term] if term.constant.is_none() && term.literals.is_empty() => Self::Const(L::top()),
            _ => Self::from_terms(terms),
        }
    }
}

/// Normalizes expressions over a Boolean algebra into the Blake
/// canonical form: the join of all prime implicants, each a meet of
/// symbols and complements of symbols. Two expressions whose constants
/// are `\bot` and `\top` are equal in every Boolean algebra exactly when
/// their forms agree.
///
/// This is the decision procedure for Boolean algebra: to prove a law, such
/// as De Morgan's, rewrite both sides and compare. See the module
/// documentation of [`crate::lattice`] for examples.
///
/// NOTE: the number of prime implicants can grow exponentially with the
/// number of symbols.
#[derive_where::derive_where(Clone, Copy, Default)]
pub struct BooleanRewriter<L> {
    _lattice_marker: PhantomData<L>,
}

impl<L: BooleanAlgebra> BooleanRewriter<L> {
    /// The rewriter.
    pub fn new() -> Self {
        Self::default()
    }
}

impl<L: BooleanAlgebra> Rewriter for BooleanRewriter<L> {
    type Expr = LatticeExpr<L>;

    fn rewrite_expr(&self, expr: &mut Self::Expr) {
        let taken = std::mem::replace(expr, LatticeExpr::Join(Vec::new()));
        *expr = taken.blake();
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::rewriter::Expression;
    use eqn_core::symbol::Symbol;

    use super::*;
    use crate::lattice::{And, Or, Truth, ZMax, ZMin};

    type Truths = (Or, And);
    type BySize = (ZMax, ZMin);
    type Formula = LatticeExpr<Truths>;
    type Sized = LatticeExpr<BySize>;

    fn lattice(src: &str) -> Sized {
        LatticeRewriter::new().rewritten_expr(src.parse().unwrap())
    }

    fn distributive(src: &str) -> Sized {
        DistributiveLatticeRewriter::new().rewritten_expr(src.parse().unwrap())
    }

    fn boolean(src: &str) -> Formula {
        BooleanRewriter::new().rewritten_expr(src.parse().unwrap())
    }

    /// The values of `formula` over all assignments of `x`, `y`, `z`.
    fn truth_table(formula: &Formula) -> Vec<Formula> {
        (0..8u8)
            .map(|row| {
                let assigned = ["x", "y", "z"].iter().enumerate().fold(
                    formula.clone(),
                    |assigned, (bit, name)| {
                        let value = Formula::Const(Truth(row >> bit & 1 == 1));
                        assigned.substituted(Symbol::new(*name), &value)
                    },
                );
                BooleanRewriter::new().rewritten_expr(assigned)
            })
            .collect()
    }

    #[test]
    fn joins_and_meets_are_associative_commutative_and_idempotent() {
        assert_eq!(lattice("(x | y) | z"), lattice("z | (y | x)"));
        assert_eq!(lattice("x & y & x"), lattice("y & x"));
        assert_eq!(lattice("x | x"), lattice("x"));
        assert_eq!(lattice("3 | x | 5"), lattice("x | 5"));
        assert_eq!(lattice("3 & x & 5"), lattice("3 & x"));
    }

    #[test]
    fn an_operand_absorbs_its_meets_and_its_joins() {
        assert_eq!(lattice("x | x & y"), lattice("x"));
        assert_eq!(lattice("x & (y | x)"), lattice("x"));
        assert_eq!(lattice("x & y | x & y & z"), lattice("x & y"));
        assert_eq!(lattice("~x | ~x & y"), lattice("~x"));
    }

    #[test]
    fn the_lattice_laws_alone_do_not_distribute() {
        assert_ne!(lattice("x & (y | z)"), lattice("x & y | x & z"));
        assert_eq!(distributive("x & (y | z)"), distributive("x & y | x & z"));
    }

    #[test]
    fn the_two_distributive_laws_give_one_normal_form() {
        assert_eq!(distributive("(x | y) & (x | z)"), distributive("x | y & z"));
        assert_eq!(
            distributive("x & y | y & z | z & x"),
            distributive("(x | y) & (y | z) & (z | x)")
        );
        assert_eq!(distributive("x | 3 & x"), distributive("x"));
        assert_eq!(distributive("2 & x | 5 & x"), distributive("5 & x"));
        assert_eq!(distributive("(2 | x) & 7"), distributive("2 | 7 & x"));
    }

    #[test]
    fn a_complement_is_an_unknown_to_a_distributive_lattice() {
        assert_eq!(
            distributive("~x & (x | y)"),
            distributive("~x & x | ~x & y")
        );
        assert_eq!(distributive("~(y | x | y)"), distributive("~(x | y)"));
    }

    #[test]
    fn a_formula_and_its_complement_join_to_truth_and_meet_to_falsity() {
        assert_eq!(boolean("x | ~x"), boolean("1"));
        assert_eq!(boolean("x & ~x"), boolean("0"));
        assert_eq!(boolean("(x | y) & ~(x | y)"), boolean("0"));
        assert_eq!(boolean("~~x"), boolean("x"));
        assert_eq!(boolean("~0 & x"), boolean("x"));
    }

    #[test]
    fn de_morgan_duality_holds_for_formulas() {
        assert_eq!(boolean("~(x | y)"), boolean("~x & ~y"));
        assert_eq!(boolean("~(x & y & z)"), boolean("~x | ~y | ~z"));
    }

    #[test]
    fn equal_formulas_have_the_same_blake_form() {
        for (a, b) in [
            ("x & y | ~x & y", "y"),
            ("(x | y) & (~x | y)", "y"),
            ("x | ~x & y", "x | y"),
            ("x & y | ~x & z | y & z", "x & y | ~x & z"),
            ("(x | y) & (~x | z)", "x & z | ~x & y"),
            ("x & ~y | ~x & y | x & y", "x | y"),
            (
                "(x | y | z) & ~(x & y & z) & 1",
                "~(x & y & z | ~x & ~y & ~z) | 0",
            ),
        ] {
            assert_eq!(boolean(a), boolean(b), "{a} and {b}");
        }
    }

    #[test]
    fn the_blake_form_holds_every_prime_implicant() {
        assert_eq!(
            boolean("x & y | ~x & z"),
            "y & z | x & y | ~x & z"
                .parse::<Formula>()
                .map(|f| Formula::from_terms(Term::reduced(f.terms())))
                .unwrap()
        );
    }

    #[test]
    fn the_blake_form_has_the_truth_table_of_the_formula() {
        for src in [
            "x & y | ~x & z",
            "~(x | y & ~z) | x & z",
            "(x | ~y) & (y | ~z) & (z | ~x)",
            "x & ~x | y",
            "~(x & (y | ~(z & x)))",
        ] {
            let formula: Formula = src.parse().unwrap();
            assert_eq!(truth_table(&boolean(src)), truth_table(&formula), "{src}");
        }
    }

    #[test]
    fn formulas_with_different_truth_tables_have_different_forms() {
        assert_ne!(boolean("x | y"), boolean("x & y"));
        assert_ne!(boolean("x & y | z"), boolean("x & (y | z)"));
    }

    #[test]
    fn rewriting_is_idempotent() {
        for src in ["x & (y | z) | ~x", "(x | y) & (~x | z)", "~(x & y) | z & 1"] {
            let once = boolean(src);
            assert_eq!(BooleanRewriter::new().rewritten_expr(once.clone()), once);
        }
        let once = distributive("(x | 2) & (y | x & 7)");
        assert_eq!(
            DistributiveLatticeRewriter::new().rewritten_expr(once.clone()),
            once
        );
        let once = lattice("x & (y | x & z | 4) | 1");
        assert_eq!(LatticeRewriter::new().rewritten_expr(once.clone()), once);
    }
}
