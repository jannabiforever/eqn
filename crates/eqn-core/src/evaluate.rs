use std::collections::BTreeMap;

use crate::rewriter::Expression;
use crate::set::Set;
use crate::symbol::Symbol;

// ================================================================================
// Assignment
// ================================================================================

/// A partial assignment of elements of the set `D` to symbols over `D`.
///
/// # Mental model
///
/// The "where" of `x^2 + y` where `x = 3`: a finite table from symbols to
/// elements. A symbol the table does not mention is left as it is, so an
/// assignment need not cover an expression to be applied to it.
///
/// # Why this shape
///
/// The symbol and the element have the same set in their types, so an
/// assignment cannot give a symbol a value from another set, in the way that
/// an expression cannot contain such a symbol. Values are elements of the
/// set and never expressions: an expression to put in place of a symbol is
/// what [`Expression::substitute`] is for.
///
/// # Examples
///
/// ```
/// use eqn_core::evaluate::Assignment;
/// use eqn_core::set::Z;
/// use eqn_core::symbol::Symbol;
///
/// let assignment = Assignment::from([("x", Z::from(3)), ("y", Z::from(-1))]);
/// assert_eq!(assignment.get(&Symbol::new("x")), Some(&Z::from(3)));
/// assert_eq!(assignment.get(&Symbol::new("z")), None);
/// ```
///
/// # See also
///
/// [`Evaluate`], which applies one to an expression.
#[derive_where::derive_where(Clone, Debug, Default, Eq, PartialEq)]
pub struct Assignment<D: Set> {
    values: BTreeMap<Symbol<D>, D>,
}

impl<D: Set> Assignment<D> {
    /// The assignment of nothing to nothing.
    pub fn new() -> Self {
        Self::default()
    }

    /// The assignment with `symbol` given the value `value`, replacing the
    /// value it had.
    pub fn with(mut self, symbol: Symbol<D>, value: D) -> Self {
        self.insert(symbol, value);
        self
    }

    /// Gives `symbol` the value `value`, and returns the value it had.
    pub fn insert(&mut self, symbol: Symbol<D>, value: D) -> Option<D> {
        self.values.insert(symbol, value)
    }

    /// The value of `symbol`, if it has one.
    pub fn get(&self, symbol: &Symbol<D>) -> Option<&D> {
        self.values.get(symbol)
    }

    /// Whether `symbol` has a value.
    pub fn contains(&self, symbol: &Symbol<D>) -> bool {
        self.values.contains_key(symbol)
    }

    /// The symbols that have a value, in their order.
    pub fn symbols(&self) -> impl Iterator<Item = &Symbol<D>> {
        self.values.keys()
    }

    /// The number of symbols that have a value.
    pub fn len(&self) -> usize {
        self.values.len()
    }

    /// Whether no symbol has a value.
    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    /// The assignment without the value of `symbol`.
    pub fn without(&self, symbol: &Symbol<D>) -> Self {
        let mut rest = self.clone();
        rest.values.remove(symbol);
        rest
    }
}

impl<D: Set> FromIterator<(Symbol<D>, D)> for Assignment<D> {
    fn from_iter<I: IntoIterator<Item = (Symbol<D>, D)>>(pairs: I) -> Self {
        Self {
            values: pairs.into_iter().collect(),
        }
    }
}

/// Symbols written by name, as in source. A name that occurs twice keeps its
/// last value.
impl<D: Set, const N: usize> From<[(&str, D); N]> for Assignment<D> {
    fn from(pairs: [(&str, D); N]) -> Self {
        pairs
            .into_iter()
            .map(|(name, value)| (Symbol::new(name), value))
            .collect()
    }
}

// ================================================================================
// Unevaluated
// ================================================================================

/// The failure of [`Evaluate::evaluate`]: the expression that is left when
/// the assignment has been applied and the tree did not fold to an element.
///
/// It is the partial evaluation, so a caller that wanted the value only if
/// it exists can fall back to it.
// NOTE: std derive, because derive_where refuses a bound on the bare type
// parameter and these bounds are exactly what std derive adds.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Unevaluated<E: Expression> {
    remaining: E,
}

impl<E: Expression> Unevaluated<E> {
    /// The expression after the assignment, with every node that could be
    /// folded folded.
    pub fn remaining(&self) -> &E {
        &self.remaining
    }

    /// The expression after the assignment, with every node that could be
    /// folded folded.
    pub fn into_remaining(self) -> E {
        self.remaining
    }

    /// The symbols the assignment left out. Empty when the tree holds a
    /// node that has no value in the set, as `exp(1)` has none in the
    /// rationals.
    pub fn unassigned(&self) -> std::collections::BTreeSet<&Symbol<E::Domain>> {
        self.remaining.free_symbols()
    }
}

impl<E: Expression> std::fmt::Display for Unevaluated<E> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let unassigned = self.unassigned();
        if unassigned.is_empty() {
            return write!(f, "the expression has no value in its set");
        }
        write!(f, "the expression has unassigned symbols: ")?;
        for (i, symbol) in unassigned.into_iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{}", symbol.name())?;
        }
        Ok(())
    }
}

impl<E: Expression + std::fmt::Debug> std::error::Error for Unevaluated<E> {}

// ================================================================================
// Evaluate
// ================================================================================

/// An expression that can be folded to an element of its set, using the
/// operations of the structure it is written for.
///
/// # Mental model
///
/// Plugging numbers into a formula. Each symbol with a value in the
/// [`Assignment`] becomes a constant, and then every node whose operands are
/// all constants is replaced by the constant that the structure's own
/// operation gives, from the leaves up. If nothing is left but a constant,
/// that is the value of the expression.
///
/// # Why this shape
///
/// Evaluation is substitution of constants followed by arithmetic in the
/// domain, and it is not rewriting: it spends no law, only the operations
/// themselves. So it cannot be wrong in a structure that lacks a law, and
/// it does not need a rewriter chosen for it, where `substituted` followed
/// by a rewriter would have to pick one. The two agree: rewriting the
/// substituted tree reaches the constant that evaluation computes.
///
/// A node that has no value in the set stays in the tree. A function that is
/// only known at trivial arguments, or the inverse of zero, is not an
/// element of the field, and inventing one would be a wrong answer. The
/// result is then a partial evaluation, which is an expression again.
///
/// A symbol that an expression binds, such as the variable of a derivative,
/// is not a free occurrence of an assigned symbol of the same name, so
/// the assignment does not reach through its binder.
///
/// # Examples
///
/// See `eqn_algebra::ring::RingExpr` for ring expressions and
/// `eqn_analysis::ElementaryExpr` for an expression that is only partly
/// evaluated.
///
/// # See also
///
/// [`Expression::substitute`] to put an expression, not an element, in place
/// of a symbol, and [`Rewriter`](crate::rewriter::Rewriter) for simplifying
/// what is left.
pub trait Evaluate: Expression {
    // ================================================================================
    // Required methods
    // ================================================================================

    /// The expression that is the element `value`.
    fn constant(value: Self::Domain) -> Self;

    /// The element this node is, if it is a constant.
    fn as_constant(&self) -> Option<&Self::Domain>;

    /// Replaces this node by a constant if every operand is a constant and
    /// the node has a value in the set. Does nothing otherwise, and never
    /// looks below the operands.
    fn fold_node(&mut self);

    // ================================================================================
    // Provided methods
    // ================================================================================

    /// The symbol this node binds in its operands, if it binds one. An
    /// assignment is not applied to that symbol below the node.
    fn bound_symbol(&self) -> Option<&Symbol<Self::Domain>> {
        None
    }

    /// Applies the assignment in place: every assigned symbol becomes a
    /// constant and every node whose operands are constants is folded.
    fn evaluate_partially_mut(&mut self, assignment: &Assignment<Self::Domain>) {
        if let Some(symbol) = self.as_symbol() {
            if let Some(value) = assignment.get(symbol) {
                *self = Self::constant(value.clone());
            }
            return;
        }
        match self.bound_symbol().cloned() {
            Some(bound) if assignment.contains(&bound) => {
                let inner = assignment.without(&bound);
                for child in self.children_mut() {
                    child.evaluate_partially_mut(&inner);
                }
            }
            _ => {
                for child in self.children_mut() {
                    child.evaluate_partially_mut(assignment);
                }
            }
        }
        self.fold_node();
    }

    /// The expression with the assignment applied, folded as far as the
    /// assignment allows.
    fn evaluate_partially(&self, assignment: &Assignment<Self::Domain>) -> Self {
        let mut expr = self.clone();
        expr.evaluate_partially_mut(assignment);
        expr
    }

    /// The element the expression is when the assignment is applied, or what
    /// is left of the expression if it is not an element.
    fn evaluate(
        &self,
        assignment: &Assignment<Self::Domain>,
    ) -> Result<Self::Domain, Unevaluated<Self>> {
        let remaining = self.evaluate_partially(assignment);
        match remaining.as_constant() {
            Some(value) => Ok(value.clone()),
            None => Err(Unevaluated { remaining }),
        }
    }
}
