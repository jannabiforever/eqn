//! Differential forms on a manifold and the exterior derivative.
//!
//! A [`Manifold`] is known through its ring of functions, a differential
//! ring whose derivations are the partial derivatives along a [`Chart`].
//! A [`DifferentialForm`] is an expression built from those functions by
//! sums, wedge products and the exterior derivative `d`, and the rewriters
//! in [`rewriter`] bring it to a normal form in the basis
//! `dx^{i_1} \wedge ... \wedge dx^{i_k}` of the chart.
//!
//! **Experimental.** This crate ships so that it can be tried, but its API is
//! not settled and may break in 0.2. It is expected to change more than the
//! rest of eqn.

#![warn(missing_docs)]

use std::collections::HashSet;

use eqn_algebra::ring::RingElem;
use eqn_algebra::ring::differential::DifferentialRing;
use eqn_core::rewriter::Expression;
use eqn_core::symbol::Symbol;

mod parse;
/// Rewriters that normalize differential forms in a chart.
pub mod rewriter;

// NOTE: the workspace README's examples compile as this crate's doctests,
// because its dependencies reach every crate the README uses.
#[cfg(doctest)]
#[doc = include_str!("../../../README.md")]
pub struct ReadmeDoctests;

// NOTE: the crate README's examples compile as doctests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
pub struct CrateReadmeDoctests;

/// Source spellings of the wedge product: its character and its LaTeX name.
pub(crate) const WEDGE_SYMBOLS: [&str; 2] = ["\u{2227}", r"\wedge"];

/// A manifold is known to the library through its ring of functions.
pub trait Manifold {
    /// The ring of 0-forms along the [`Chart`].
    type Functions: DifferentialRing<Index: Clone + Into<RingElem<Self::Functions>>>;

    /// The dimension of the manifold.
    const DIM: usize;
}

/// A 0-form on the manifold `M`: an element of `M::Functions`.
pub type ZeroForm<M> = RingElem<<M as Manifold>::Functions>;

/// A coordinate on the manifold `M`.
pub type Coordinate<M> = <<M as Manifold>::Functions as DifferentialRing>::Index;

/// A differential form on the manifold `M`, as an expression tree.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq; ZeroForm<M>)]
pub enum DifferentialForm<M: Manifold> {
    /// A 0-form: any element of `M`'s ring of functions.
    Scalar(ZeroForm<M>),
    /// `-\omega`
    Neg(Box<Self>),
    /// `\omega_1 + ... + \omega_n`
    Add(Vec<Self>),
    /// `\omega_1 \wedge ... \wedge \omega_n`
    Wedged(Vec<Self>),
    /// The exterior derivative `d\omega`.
    Differential(Box<Self>),
}

/// Substitution is available whenever the 0-forms are themselves expression
/// trees; `Expression` is implemented on `DifferentialForm<M>` under that
/// condition.
impl<M: Manifold> Expression for DifferentialForm<M>
where
    ZeroForm<M>: Expression,
{
    type Domain = <ZeroForm<M> as Expression>::Domain;

    fn children(&self) -> &[Self] {
        match self {
            Self::Scalar(_) => &[],
            Self::Neg(inner) | Self::Differential(inner) => std::slice::from_ref(inner),
            Self::Add(v) | Self::Wedged(v) => v,
        }
    }

    fn children_mut(&mut self) -> &mut [Self] {
        match self {
            Self::Scalar(_) => &mut [],
            Self::Neg(inner) | Self::Differential(inner) => std::slice::from_mut(inner),
            Self::Add(v) | Self::Wedged(v) => v,
        }
    }

    fn as_symbol(&self) -> Option<&Symbol<Self::Domain>> {
        match self {
            Self::Scalar(e) => e.as_symbol(),
            _ => None,
        }
    }

    /// A composite `Scalar` hides its symbols from the generic descendant
    /// walk, so this overrides the default: a coordinate can only be
    /// replaced by a 0-form, and the replacement happens inside the
    /// elementary expression tree.
    fn substitute(&mut self, sym: Symbol<Self::Domain>, expr: &Self) {
        if let Self::Scalar(e) = self {
            if let Self::Scalar(with) = expr {
                e.substitute(sym, with);
            }
            return;
        }
        for child in self.children_mut() {
            child.substitute(sym.clone(), expr);
        }
    }

    /// Overridden for the same reason as [`substitute`](Self::substitute):
    /// free symbols live inside each `Scalar` leaf's own expression tree.
    fn degrees_of_freedom(&self) -> usize {
        std::iter::once(self)
            .chain(self.descendants())
            .filter_map(|node| match node {
                Self::Scalar(e) => Some(e),
                _ => None,
            })
            .flat_map(|e| std::iter::once(e).chain(e.descendants()))
            .filter_map(Expression::as_symbol)
            .collect::<HashSet<_>>()
            .len()
    }
}

impl<M: Manifold> From<Symbol<<ZeroForm<M> as Expression>::Domain>> for DifferentialForm<M>
where
    ZeroForm<M>: Expression,
{
    fn from(value: Symbol<<ZeroForm<M> as Expression>::Domain>) -> Self {
        Self::Scalar(ZeroForm::<M>::from(value))
    }
}

/// A coordinate chart: names, for each position `i`, the derivation
/// `\partial_i` and the coordinate function `x^i`. The contract is `\partial_i
/// x^j = \delta_ij`.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq; Coordinate<M>)]
pub struct Chart<M: Manifold> {
    coordinates: Vec<Coordinate<M>>,
}

impl<M: Manifold> Chart<M> {
    /// A chart names one coordinate per dimension; any other count is a
    /// contract violation, not an error.
    pub fn new(coordinates: impl Into<Vec<Coordinate<M>>>) -> Self {
        let coordinates = coordinates.into();
        assert_eq!(
            coordinates.len(),
            M::DIM,
            "a chart names one coordinate per dimension"
        );
        Self { coordinates }
    }

    /// The coordinates, in chart order.
    pub fn coordinates(&self) -> &[Coordinate<M>] {
        &self.coordinates
    }

    /// `x^i` as a 0-form.
    pub fn coordinate(&self, i: usize) -> Option<DifferentialForm<M>> {
        self.coordinates
            .get(i)
            .cloned()
            .map(|c| DifferentialForm::Scalar(c.into()))
    }

    /// `dx^i`.
    pub fn differential(&self, i: usize) -> Option<DifferentialForm<M>> {
        self.coordinate(i)
            .map(|c| DifferentialForm::Differential(Box::new(c)))
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::field::fraction::{Fraction, Q};
    use eqn_algebra::operator_impl::{QAdd, QMul, ZAdd, ZMul};
    use eqn_analysis::rewriter::ElementaryRewriter;
    use eqn_analysis::{ElementaryExpr, ElementaryFunctionRing};
    use eqn_core::rewriter::Rewriter;
    use eqn_core::set::Z;
    use eqn_poly::PolynomialRing;

    use super::*;
    use crate::rewriter::GradedCommutativeRewriter;

    #[derive(Debug)]
    pub(super) struct Plane;
    impl Manifold for Plane {
        type Functions = ElementaryFunctionRing<(QAdd, QMul)>;
        const DIM: usize = 2;
    }

    #[derive(Debug)]
    pub(super) struct IntPlane;
    impl Manifold for IntPlane {
        type Functions = PolynomialRing<(ZAdd, ZMul)>;
        const DIM: usize = 2;
    }

    fn constant(c: Q) -> DifferentialForm<Plane> {
        DifferentialForm::Scalar(ElementaryExpr::Const(c))
    }

    #[test]
    fn a_chart_names_one_coordinate_per_dimension() {
        assert_eq!(
            Chart::<Plane>::new([Symbol::new("x"), Symbol::new("y")])
                .coordinates()
                .len(),
            Plane::DIM
        );
    }

    #[test]
    #[should_panic(expected = "a chart names one coordinate per dimension")]
    fn a_chart_of_the_wrong_size_is_rejected() {
        Chart::<Plane>::new([Symbol::new("x")]);
    }

    #[test]
    fn two_charts_on_the_plane() {
        let cartesian = Chart::<Plane>::new([Symbol::new("x"), Symbol::new("y")]);
        let polar = Chart::<Plane>::new([Symbol::new("r"), Symbol::new("theta")]);

        assert_eq!(
            cartesian.differential(0).unwrap(),
            DifferentialForm::Differential(Box::new(DifferentialForm::Scalar(
                ElementaryExpr::Symbol(Symbol::new("x"))
            )))
        );
        assert_ne!(cartesian.differential(0), polar.differential(0));
    }

    #[test]
    fn substitute_replaces_coordinate_inside_differential() {
        let polar = Chart::<Plane>::new([Symbol::new("r"), Symbol::new("theta")]);
        // omega = r \wedge dtheta, two free symbols
        let mut omega = DifferentialForm::Wedged(vec![
            polar.coordinate(0).unwrap(),
            polar.differential(1).unwrap(),
        ]);
        assert_eq!(omega.degrees_of_freedom(), 2);

        // theta := 3  =>  r \wedge d3
        omega.substitute(
            Symbol::new("theta"),
            &constant(Q::from(Fraction::integral(Z::from(3)))),
        );
        assert_eq!(
            omega,
            DifferentialForm::Wedged(vec![
                polar.coordinate(0).unwrap(),
                DifferentialForm::Differential(Box::new(constant(Q::from(Fraction::integral(
                    Z::from(3)
                ))))),
            ])
        );
        assert_eq!(omega.degrees_of_freedom(), 1);
    }

    #[test]
    fn substitute_into_composite_scalar_updates_degrees_of_freedom() {
        let xy = Chart::<Plane>::new([Symbol::new("x"), Symbol::new("y")]);
        let x = || ElementaryExpr::Symbol(Symbol::new("x"));
        let y = || ElementaryExpr::Symbol(Symbol::new("y"));

        // omega = (x^2 + y) dx
        let coeff = ElementaryExpr::Add(vec![
            ElementaryExpr::Pow {
                base: Box::new(x()),
                exponent: 2,
            },
            y(),
        ]);
        let mut omega = DifferentialForm::Wedged(vec![
            DifferentialForm::Scalar(coeff),
            xy.differential(0).unwrap(),
        ]);
        assert_eq!(omega.degrees_of_freedom(), 2);

        // y := 3  =>  (x^2 + 3) dx
        omega.substitute(
            Symbol::new("y"),
            &constant(Q::from(Fraction::integral(Z::from(3)))),
        );
        assert_eq!(omega.degrees_of_freedom(), 1);

        let expected = DifferentialForm::Wedged(vec![
            DifferentialForm::Scalar(ElementaryExpr::Add(vec![
                ElementaryExpr::Pow {
                    base: Box::new(x()),
                    exponent: 2,
                },
                ElementaryExpr::Const(Q::from(Fraction::integral(Z::from(3)))),
            ])),
            xy.differential(0).unwrap(),
        ]);

        // `substitute` does not normalize; compare after normalizing both
        // sides.
        let f = GradedCommutativeRewriter::<Plane, _>::new(xy.clone(), ElementaryRewriter::new());
        assert_eq!(f.rewritten_expr(omega), f.rewritten_expr(expected));
    }
}
