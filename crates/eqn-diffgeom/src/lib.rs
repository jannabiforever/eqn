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
//! not settled and may break in any release. It is expected to change more
//! than the rest of eqn.
//!
//! # Mental model
//!
//! On paper a differential form is a sum of terms `f \, dx^{i_1} \wedge ...
//! \wedge dx^{i_k}`, a function times a wedge of basis one-forms, and `d` acts
//! on it by differentiating the function and prepending the new basis form.
//! This crate holds a form as the expression that was written, and the
//! rewriters expand it into that sum. A [`Chart`] is the choice of basis
//! (which symbols are the coordinates), so the same manifold has as many
//! normal forms of a form as it has charts.
//!
//! # Why this shape
//!
//! A manifold is known only through its ring of functions. The exterior
//! derivative needs derivations that are additive, Leibniz and commuting,
//! and those are exactly what [`DifferentialRing`] declares, so `d^2 = 0`
//! is not a rule of the rewriter: it is a consequence of the derivations
//! commuting, and holds over every ring of functions that declares them.
//! Elementary functions and polynomials over the integers are both rings of
//! functions of a manifold below, with no code specific to either.
//!
//! The rewriters take the normalizer of the 0-forms as a parameter. What
//! counts as the same function (collecting like terms, nothing at all) is
//! the choice of the ring and the caller, and the form-level rewriter does the
//! exterior algebra alone. The exterior algebra has two normalizers of its own,
//! one without reordering and one with graded commutativity, for the same
//! reason as in the rest of eqn: each uses only the laws it names.
//!
//! # Examples
//!
//! The exterior derivative in the chart `(r, \theta)` of the plane, where
//! the radius is a coordinate and the function `r^2 \theta` is a 0-form:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_analysis::ElementaryFunctionRing;
//! use eqn_analysis::rewriter::ElementaryRewriter;
//! use eqn_core::rewriter::Expression;
//! use eqn_core::symbol::Symbol;
//! use eqn_diffgeom::rewriter::GradedCommutativeRewriter;
//! use eqn_diffgeom::{Chart, DifferentialForm, Manifold};
//!
//! struct Plane;
//! impl Manifold for Plane {
//!     type Functions = ElementaryFunctionRing<(QAdd, QMul)>;
//!     const DIM: usize = 2;
//! }
//!
//! let polar = Chart::<Plane>::new([Symbol::new("r"), Symbol::new("theta")]);
//! let rewriter = GradedCommutativeRewriter::new(polar, ElementaryRewriter::new());
//! let rewrite = |src: &str| {
//!     src.parse::<DifferentialForm<Plane>>()
//!         .unwrap()
//!         .rewritten(&rewriter)
//! };
//!
//! assert_eq!(
//!     rewrite("d(r^2 theta)"),
//!     rewrite("2 r theta d(r) + r^2 d(theta)")
//! );
//! ```
//!
//! A manifold needs no analysis. The polynomials over the integers are the
//! algebraic de Rham complex of the plane, with no function normalizer to
//! pass because a polynomial is already in normal form:
//!
//! ```
//! use eqn_algebra::number::{ZAdd, ZMul};
//! use eqn_core::rewriter::{Rewriter, TrivialRewriter};
//! use eqn_core::symbol::Symbol;
//! use eqn_diffgeom::rewriter::GradedCommutativeRewriter;
//! use eqn_diffgeom::{Chart, DifferentialForm, Manifold, ZeroForm};
//! use eqn_poly::PolynomialRing;
//!
//! struct IntegerPlane;
//! impl Manifold for IntegerPlane {
//!     type Functions = PolynomialRing<(ZAdd, ZMul)>;
//!     const DIM: usize = 2;
//! }
//!
//! let chart = Chart::<IntegerPlane>::new([Symbol::new("x"), Symbol::new("y")]);
//! let rewriter =
//!     GradedCommutativeRewriter::new(chart, TrivialRewriter::<ZeroForm<IntegerPlane>>::new());
//! let rewrite =
//!     |src: &str| rewriter.rewritten_expr(src.parse::<DifferentialForm<IntegerPlane>>().unwrap());
//!
//! assert_eq!(rewrite("d(x^2 y)"), rewrite("2 x y dx + x^2 dy"));
//! assert_eq!(rewrite("d(d(x^2 y))"), rewrite("0"));
//! ```
//!
//! Functions that cannot be differentiated are not a manifold. The ring of
//! the rationals has no derivations, and the compiler says so:
//!
//! ```compile_fail,E0277
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_diffgeom::Manifold;
//!
//! struct Line;
//! impl Manifold for Line {
//!     type Functions = (QAdd, QMul);
//!     const DIM: usize = 1;
//! }
//! ```
//!
//! # See also
//!
//! [`DifferentialForm`] for the expressions, [`rewriter`] for the two
//! normalizers, and `eqn_analysis::ElementaryFunctionRing` and
//! `eqn_poly::PolynomialRing` for the rings used above. The wedge product
//! of coordinate forms is a blade of `eqn_clifford`, which is where the
//! sign of a permutation and the vanishing of a repeated factor come from.

#![warn(missing_docs)]

use std::collections::BTreeSet;

use eqn_algebra::differential::{Derivation, DerivationIndex, DifferentialRing};
use eqn_algebra::ring::RingElem;
use eqn_core::rewriter::Expression;
use eqn_core::symbol::Symbol;

mod parse;
mod print;
/// Rewriters that normalize differential forms in a chart.
pub mod rewriter;

// NOTE: the crate README's examples compile as doctests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
pub struct CrateReadmeDoctests;

/// Source spellings of the wedge product: its character and its LaTeX name.
pub(crate) const WEDGE_SYMBOLS: [&str; 2] = ["\u{2227}", r"\wedge"];

/// A manifold is known to the library through its ring of functions.
///
/// # Mental model
///
/// What the exterior calculus needs of a space is its smooth functions, a
/// differential ring, and its dimension. The points, the topology and the
/// atlas are not asked for. A manifold here is that pair, given a name as a
/// type, so that `Plane` and `Sphere` are different types even when their
/// functions are the same ring.
///
/// # Why this shape
///
/// Naming the manifold by a type, and not by its functions, keeps forms on
/// different spaces from being added: a form on one manifold is not a form
/// on another, however alike their rings. The functions are an associated
/// type so that any ring whose derivations obey the laws is a space of
/// functions, and the dimension is a constant so that a [`Chart`] of the
/// wrong size is caught when it is built and degrees above it vanish
/// without a run-time dimension to carry.
///
/// # Examples
///
/// Two manifolds with one ring of functions are two types, and a form on one
/// is not a form on the other:
///
/// ```compile_fail,E0308
/// use eqn_algebra::number::{QAdd, QMul};
/// use eqn_analysis::ElementaryFunctionRing;
/// use eqn_diffgeom::{DifferentialForm, Manifold};
///
/// struct Plane;
/// impl Manifold for Plane {
///     type Functions = ElementaryFunctionRing<(QAdd, QMul)>;
///     const DIM: usize = 2;
/// }
/// struct Sphere;
/// impl Manifold for Sphere {
///     type Functions = ElementaryFunctionRing<(QAdd, QMul)>;
///     const DIM: usize = 2;
/// }
///
/// fn on_the_plane(_: DifferentialForm<Plane>) {}
/// fn on_the_sphere() -> DifferentialForm<Sphere> {
///     DifferentialForm::Add(vec![])
/// }
/// on_the_plane(on_the_sphere());
/// ```
///
/// # See also
///
/// [`Chart`] to choose coordinates, [`DifferentialForm`] for the forms on it,
/// and `eqn_algebra::differential` for [`DifferentialRing`].
pub trait Manifold {
    /// The ring of 0-forms along the [`Chart`].
    type Functions: DifferentialRing<
        Derivation: Derivation<Index: Clone + Into<RingElem<Self::Functions>>>,
    >;

    /// The dimension of the manifold.
    const DIM: usize;
}

/// A 0-form on the manifold `M`: an element of `M::Functions`.
pub type ZeroForm<M> = RingElem<<M as Manifold>::Functions>;

/// A coordinate on the manifold `M`.
pub type Coordinate<M> = DerivationIndex<<M as Manifold>::Functions>;

/// A differential form on the manifold `M`, as an expression tree.
///
/// # Mental model
///
/// A form as written: functions, sums, wedge products and `d` in a tree, with
/// the 0-forms as leaves. Like `eqn_analysis::ElementaryExpr`, the tree
/// records how the form is written, and one of the rewriters in [`rewriter`]
/// is what reads it as a sum of basis terms in a chart.
///
/// # Why this shape
///
/// `d` is a node and not a method, so a form such as `d(f \wedge g)` can be
/// stated without a chart and normalized in whichever chart is wanted. The
/// degree of a form is not in the type, because it is a property of the normal
/// form: a tree may add forms of different degrees, and it is the rewriter,
/// not the type, that reads it.
///
/// # Examples
///
/// The parser reads the notation of the page, and the printer writes it
/// back:
///
/// ```
/// use eqn_algebra::number::{QAdd, QMul};
/// use eqn_analysis::ElementaryFunctionRing;
/// use eqn_diffgeom::{DifferentialForm, Manifold};
///
/// struct Plane;
/// impl Manifold for Plane {
///     type Functions = ElementaryFunctionRing<(QAdd, QMul)>;
///     const DIM: usize = 2;
/// }
///
/// let form: DifferentialForm<Plane> = r"x dx \wedge dy".parse().unwrap();
/// assert_eq!(form.to_string(), "x \u{2227} dx \u{2227} dy");
/// ```
///
/// # See also
///
/// [`Chart`] for the basis forms, and [`rewriter`] for how a form is
/// normalized.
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
    fn free_symbols(&self) -> BTreeSet<&Symbol<Self::Domain>> {
        std::iter::once(self)
            .chain(self.descendants())
            .filter_map(|node| match node {
                Self::Scalar(e) => Some(e),
                _ => None,
            })
            .flat_map(|e| e.free_symbols())
            .collect()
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
///
/// # Mental model
///
/// An ordered list of the symbols that are coordinates. Position `i` names a
/// function `x^i`, its differential `dx^i`, and the derivation `\partial_i`
/// that differentiates in it and holds the other coordinates fixed. The
/// differentials, in order, are the basis in which a form is expanded.
///
/// # Why this shape
///
/// A chart is data about a manifold, not a part of it, so a form is
/// independent of the chart it is written in until it is normalized, and two
/// charts on one manifold are two values of the same type. The list is
/// ordered because the basis is: the order is what makes `dx \wedge dy` and
/// `dy \wedge dx` different terms to be compared.
///
/// # Examples
///
/// Coordinates are named by position, and the differentials follow the same
/// order:
///
/// ```
/// use eqn_algebra::number::{QAdd, QMul};
/// use eqn_analysis::ElementaryFunctionRing;
/// use eqn_core::symbol::Symbol;
/// use eqn_diffgeom::{Chart, Manifold};
///
/// struct Plane;
/// impl Manifold for Plane {
///     type Functions = ElementaryFunctionRing<(QAdd, QMul)>;
///     const DIM: usize = 2;
/// }
///
/// let chart = Chart::<Plane>::new([Symbol::new("x"), Symbol::new("y")]);
/// assert_eq!(chart.coordinates().len(), Plane::DIM);
/// assert_eq!(chart.differential(1).unwrap().to_string(), "dy");
/// assert!(chart.differential(2).is_none());
/// ```
///
/// A chart with a coordinate missing is a contract violation, and panics:
///
/// ```should_panic
/// use eqn_algebra::number::{QAdd, QMul};
/// use eqn_analysis::ElementaryFunctionRing;
/// use eqn_core::symbol::Symbol;
/// use eqn_diffgeom::{Chart, Manifold};
///
/// struct Plane;
/// impl Manifold for Plane {
///     type Functions = ElementaryFunctionRing<(QAdd, QMul)>;
///     const DIM: usize = 2;
/// }
///
/// Chart::<Plane>::new([Symbol::new("x")]);
/// ```
///
/// # See also
///
/// [`Manifold`] for the dimension it must match, and
/// [`rewriter::GradedCommutativeRewriter`] for the normalizer that uses it.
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
    use eqn_algebra::field::fraction::Fraction;
    use eqn_algebra::number::{Q, QAdd, QMul, ZAdd, ZMul};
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
