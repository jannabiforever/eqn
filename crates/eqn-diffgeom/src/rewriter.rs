use eqn_algebra::differential::DifferentialRing;
use eqn_algebra::module::free::Vector;
use eqn_algebra::ring::{Ring, SemiRing};
use eqn_clifford::blade::Blade;
use eqn_core::rewriter::Rewriter;

use crate::{Chart, DifferentialForm, Manifold, ZeroForm};

// ================================================================================
// Normalization engine
// ================================================================================

/// `coeff \cdot dx_{i_1} \wedge ... \wedge dx_{i_n}`
#[derive_where::derive_where(Clone)]
struct Term<M: Manifold> {
    coeff: ZeroForm<M>,
    atoms: Vec<usize>,
}

impl<M: Manifold> Term<M> {
    fn one() -> Self {
        Self {
            coeff: M::Functions::one(),
            atoms: vec![],
        }
    }

    fn negated(mut self) -> Self {
        self.coeff = M::Functions::negate(self.coeff);
        self
    }

    fn wedge(&self, other: &Self) -> Self {
        Self {
            coeff: M::Functions::multiply(self.coeff.clone(), other.coeff.clone()),
            atoms: self.atoms.iter().chain(&other.atoms).copied().collect(),
        }
    }

    fn differential(self, chart: &Chart<M>) -> Vec<Self> {
        (0..M::DIM)
            .map(|i| Self {
                coeff: M::Functions::derive(self.coeff.clone(), &chart.coordinates()[i]),
                atoms: std::iter::once(i)
                    .chain(self.atoms.iter().copied())
                    .collect(),
            })
            .collect()
    }

    /// The coefficient is dropped when it *is* the constant `ONE` and there
    /// is at least one wedge factor to carry the term.
    fn into_form(self, chart: &Chart<M>) -> DifferentialForm<M> {
        let mut factors: Vec<DifferentialForm<M>> = self
            .atoms
            .into_iter()
            .map(|i| {
                DifferentialForm::Differential(Box::new(DifferentialForm::Scalar(
                    chart.coordinates()[i].clone().into(),
                )))
            })
            .collect();
        let coeff_is_one = self.coeff == M::Functions::one();
        if factors.is_empty() || !coeff_is_one {
            factors.insert(0, DifferentialForm::Scalar(self.coeff));
        }
        match factors.len() {
            1 => factors.pop().unwrap(),
            _ => DifferentialForm::Wedged(factors),
        }
    }
}

impl<M: Manifold> Term<M> {
    /// Graded commutativity: sorts each term's wedge factors with the
    /// permutation sign (`dx \wedge dx = 0` drops the term), then sorts terms
    /// by their atoms and merges equal ones into a single coefficient.
    ///
    /// The sorted factors are a [`Blade`] of coordinate indices, and the
    /// terms are a vector of the free module on blades, which is where equal
    /// blades merge.
    fn canonicalize(ts: Vec<Self>) -> Vec<Self> {
        ts.into_iter()
            .filter_map(|t| {
                let (odd, blade) = Blade::alternating(t.atoms)?;
                let coeff = if odd {
                    M::Functions::negate(t.coeff)
                } else {
                    t.coeff
                };
                Some((blade, coeff))
            })
            .collect::<Vector<M::Functions, Blade<usize>>>()
            .into_coefficients()
            .map(|(blade, coeff)| Self {
                coeff,
                atoms: blade.generators().copied().collect(),
            })
            .collect()
    }
}

impl<M: Manifold> DifferentialForm<M> {
    fn terms(self, chart: &Chart<M>) -> Vec<Term<M>> {
        match self {
            DifferentialForm::Scalar(e) => vec![Term {
                coeff: e,
                atoms: vec![],
            }],
            DifferentialForm::Neg(x) => x.terms(chart).into_iter().map(Term::negated).collect(),
            DifferentialForm::Add(xs) => xs.into_iter().flat_map(|x| x.terms(chart)).collect(),
            DifferentialForm::Wedged(xs) => xs.into_iter().fold(vec![Term::one()], |acc, x| {
                let rhs = x.terms(chart);
                acc.iter()
                    .flat_map(|a| rhs.iter().map(move |b| a.wedge(b)))
                    .collect()
            }),
            DifferentialForm::Differential(x) => x
                .terms(chart)
                .into_iter()
                .flat_map(|t| t.differential(chart))
                .collect(),
        }
    }

    /// Expands the tree into its term list by linearity, distributing `\wedge`
    /// over `+` and real differentiation of each coefficient in the given
    /// chart; terms of degree above `M::DIM` vanish. The canonical form is
    /// a flat term list, so the tree is consumed rather than edited in
    /// place.
    fn take_terms(&mut self, chart: &Chart<M>) -> Vec<Term<M>> {
        let taken = std::mem::replace(self, DifferentialForm::Add(Vec::new()));
        taken
            .terms(chart)
            .into_iter()
            .filter(|t| t.atoms.len() <= M::DIM)
            .collect()
    }

    /// Rebuilds a form from its terms: normalizes each coefficient into the
    /// algebra's canonical form (this is where `d^2 = 0` / `dc = 0` fall out,
    /// as `derive` already produced a real zero for them), then drops terms
    /// whose coefficient normalizes to zero.
    fn from_terms<N: Rewriter<Expr = ZeroForm<M>>>(
        mut ts: Vec<Term<M>>,
        chart: &Chart<M>,
        functions: &N,
    ) -> Self {
        for t in &mut ts {
            functions.rewrite_expr(&mut t.coeff);
        }
        ts.retain(|t| t.coeff != M::Functions::zero());
        match ts.len() {
            0 => DifferentialForm::Scalar(M::Functions::zero()),
            1 => ts.pop().unwrap().into_form(chart),
            _ => DifferentialForm::Add(ts.into_iter().map(|t| t.into_form(chart)).collect()),
        }
    }

    /// Normalizes by the exterior-algebra laws that need no ordering; wedge
    /// factors keep their written order.
    fn normalize<N: Rewriter<Expr = ZeroForm<M>>>(&mut self, chart: &Chart<M>, functions: &N) {
        *self = Self::from_terms(self.take_terms(chart), chart, functions);
    }

    /// [`Self::normalize`] plus graded commutativity: wedge factors sort into
    /// a canonical order and like terms collect.
    fn normalize_graded<N: Rewriter<Expr = ZeroForm<M>>>(
        &mut self,
        chart: &Chart<M>,
        functions: &N,
    ) {
        *self = Self::from_terms(Term::canonicalize(self.take_terms(chart)), chart, functions);
    }
}

// ================================================================================
// Formatters
// ================================================================================

/// Normalizes by the exterior-algebra laws that need no ordering: linearity,
/// `\wedge` distributing over `+`, Leibniz via real differentiation of
/// coefficients (`d^2 = 0` and `dc = 0` come from the algebra's `derive`),
/// and vanishing above degree `M::DIM` -- the exterior derivative in
/// `chart`, with 0-forms canonicalized by `functions`. Wedge factors keep
/// their written order.
///
/// # Mental model
///
/// The exterior algebra with nothing assumed about the order of its
/// factors: `d` is evaluated, `\wedge` is distributed over `+`, the form is
/// flattened into a list of terms `f \, dx^{i_1} \wedge ... \wedge dx^{i_k}`,
/// and the terms are returned as they came, with a coefficient that is a
/// normal form of the function ring.
///
/// # Why this shape
///
/// This is the rewriter for what holds without graded commutativity. It
/// is weaker than [`GradedCommutativeRewriter`] on purpose: it lets a caller
/// see a form before the sign of a reordering is applied, and it says what
/// the exterior derivative alone does.
///
/// # Examples
///
/// Written order is kept, so `dy \wedge dx` is not identified with
/// `-dx \wedge dy`, which the graded rewriter does identify:
///
/// ```
/// use eqn_algebra::number::{QAdd, QMul};
/// use eqn_analysis::ElementaryFunctionRing;
/// use eqn_analysis::rewriter::ElementaryRewriter;
/// use eqn_core::rewriter::Rewriter;
/// use eqn_core::symbol::Symbol;
/// use eqn_diffgeom::rewriter::{ExteriorRewriter, GradedCommutativeRewriter};
/// use eqn_diffgeom::{Chart, DifferentialForm, Manifold};
///
/// struct Plane;
/// impl Manifold for Plane {
///     type Functions = ElementaryFunctionRing<(QAdd, QMul)>;
///     const DIM: usize = 2;
/// }
///
/// let chart = Chart::<Plane>::new([Symbol::new("x"), Symbol::new("y")]);
/// let exterior = ExteriorRewriter::new(chart.clone(), ElementaryRewriter::new());
/// let graded = GradedCommutativeRewriter::new(chart, ElementaryRewriter::new());
/// let form = |src: &str| src.parse::<DifferentialForm<Plane>>().unwrap();
///
/// let swapped = form(r"dy \wedge dx");
/// let negated = form(r"-(dx \wedge dy)");
/// assert_ne!(
///     exterior.rewritten_expr(swapped.clone()),
///     exterior.rewritten_expr(negated.clone())
/// );
/// assert_eq!(
///     graded.rewritten_expr(swapped),
///     graded.rewritten_expr(negated)
/// );
/// ```
///
/// # See also
///
/// [`GradedCommutativeRewriter`] for the one that also sorts, and
/// [`Chart`] for the basis it expands in.
pub struct ExteriorRewriter<M: Manifold, N: Rewriter<Expr = ZeroForm<M>>> {
    chart: Chart<M>,
    functions: N,
}

impl<M: Manifold, N: Rewriter<Expr = ZeroForm<M>>> ExteriorRewriter<M, N> {
    /// The rewriter in `chart`, with 0-forms canonicalized by `functions`.
    pub fn new(chart: Chart<M>, functions: N) -> Self {
        Self { chart, functions }
    }
}

impl<M: Manifold, N: Rewriter<Expr = ZeroForm<M>>> Rewriter for ExteriorRewriter<M, N> {
    type Expr = DifferentialForm<M>;

    fn rewrite_expr(&self, expr: &mut Self::Expr) {
        expr.normalize(&self.chart, &self.functions);
    }
}

/// [`ExteriorRewriter`] plus graded commutativity: wedge factors sort into
/// a canonical order with the permutation sign, `dx \wedge dx = 0`, and like
/// terms collect into one coefficient -- the exterior derivative in
/// `chart`, with 0-forms canonicalized by `functions`.
///
/// # Mental model
///
/// The normal form of a form in a chart: a sum over increasing index sets
/// `i_1 < ... < i_k` of a function times `dx^{i_1} \wedge ... \wedge
/// dx^{i_k}`, with the signs of the reorderings already in the
/// coefficients. Two forms are equal when this sum agrees and the
/// function normalizer identifies the coefficients, so it is the one to
/// compare with.
///
/// # Why this shape
///
/// The basis of the exterior algebra is indexed by subsets, not sequences,
/// so a canonical form must sort, and sorting is where the sign and the
/// vanishing of a repeated factor come from. The terms are the free module
/// on blades of coordinate indices, so terms with the same blade merge by
/// adding coefficients, and no form-specific merging code is needed.
/// A term of degree above the dimension repeats an index, so it vanishes the
/// same way, and a term whose coefficient normalizes to zero is dropped.
///
/// # Examples
///
/// The exterior derivative squares to zero, a wedge square vanishes, and
/// `d` of a 1-form is its curl:
///
/// ```
/// use eqn_algebra::number::{QAdd, QMul};
/// use eqn_analysis::ElementaryFunctionRing;
/// use eqn_analysis::rewriter::ElementaryRewriter;
/// use eqn_core::rewriter::Expression;
/// use eqn_core::symbol::Symbol;
/// use eqn_diffgeom::rewriter::GradedCommutativeRewriter;
/// use eqn_diffgeom::{Chart, DifferentialForm, Manifold};
///
/// struct Plane;
/// impl Manifold for Plane {
///     type Functions = ElementaryFunctionRing<(QAdd, QMul)>;
///     const DIM: usize = 2;
/// }
///
/// let chart = Chart::<Plane>::new([Symbol::new("x"), Symbol::new("y")]);
/// let rewriter = GradedCommutativeRewriter::new(chart, ElementaryRewriter::new());
/// let rewrite = |src: &str| {
///     src.parse::<DifferentialForm<Plane>>()
///         .unwrap()
///         .rewritten(&rewriter)
/// };
///
/// assert_eq!(rewrite("d(d(x^3 sin(y)))"), rewrite("0"));
/// assert_eq!(rewrite(r"dx \wedge dx"), rewrite("0"));
/// assert_eq!(rewrite(r"d(-y dx + x dy)"), rewrite(r"2 dx \wedge dy"));
/// ```
///
/// On a plane there is no 3-form, so a form of degree above the dimension
/// is zero:
///
/// ```
/// use eqn_algebra::number::{QAdd, QMul};
/// use eqn_analysis::ElementaryFunctionRing;
/// use eqn_analysis::rewriter::ElementaryRewriter;
/// use eqn_core::rewriter::Expression;
/// use eqn_core::symbol::Symbol;
/// use eqn_diffgeom::rewriter::GradedCommutativeRewriter;
/// use eqn_diffgeom::{Chart, DifferentialForm, Manifold};
///
/// struct Plane;
/// impl Manifold for Plane {
///     type Functions = ElementaryFunctionRing<(QAdd, QMul)>;
///     const DIM: usize = 2;
/// }
///
/// let chart = Chart::<Plane>::new([Symbol::new("x"), Symbol::new("y")]);
/// let rewriter = GradedCommutativeRewriter::new(chart, ElementaryRewriter::new());
/// let rewrite = |src: &str| {
///     src.parse::<DifferentialForm<Plane>>()
///         .unwrap()
///         .rewritten(&rewriter)
/// };
///
/// assert_eq!(rewrite(r"x dx \wedge dy \wedge d(x y)"), rewrite("0"));
/// ```
///
/// # See also
///
/// [`ExteriorRewriter`] for the one that keeps the written order,
/// [`Chart`] for the basis, and `eqn_clifford::blade::Blade`, which the
/// sorted index sets are.
pub struct GradedCommutativeRewriter<M: Manifold, N: Rewriter<Expr = ZeroForm<M>>> {
    chart: Chart<M>,
    functions: N,
}

impl<M: Manifold, N: Rewriter<Expr = ZeroForm<M>>> GradedCommutativeRewriter<M, N> {
    /// The rewriter in `chart`, with 0-forms canonicalized by `functions`.
    pub fn new(chart: Chart<M>, functions: N) -> Self {
        Self { chart, functions }
    }
}

impl<M: Manifold, N: Rewriter<Expr = ZeroForm<M>>> Rewriter for GradedCommutativeRewriter<M, N> {
    type Expr = DifferentialForm<M>;

    fn rewrite_expr(&self, expr: &mut Self::Expr) {
        expr.normalize_graded(&self.chart, &self.functions);
    }
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroUsize;

    use eqn_algebra::field::fraction::Fraction;
    use eqn_algebra::number::{Q, QAdd, QMul};
    use eqn_analysis::ElementaryExpr;
    use eqn_analysis::rewriter::ElementaryRewriter;
    use eqn_core::rewriter::TrivialRewriter;
    use eqn_core::set::Z;
    use eqn_core::symbol::Symbol;
    use eqn_poly::Polynomial;

    use super::*;
    use crate::Chart;
    use crate::tests::*;

    fn xy() -> Chart<Plane> {
        Chart::new([Symbol::new("x"), Symbol::new("y")])
    }

    /// A chart where `y` is not a coordinate, unlike [`xy`].
    fn xz() -> Chart<Plane> {
        Chart::new([Symbol::new("x"), Symbol::new("z")])
    }

    fn x() -> ZeroForm<Plane> {
        ElementaryExpr::Symbol(Symbol::new("x"))
    }

    fn y() -> ZeroForm<Plane> {
        ElementaryExpr::Symbol(Symbol::new("y"))
    }

    /// A symbol that is never a chart coordinate in these tests: a
    /// parameter.
    fn a() -> ZeroForm<Plane> {
        ElementaryExpr::Symbol(Symbol::new("a"))
    }

    fn c(i: i64) -> ZeroForm<Plane> {
        ElementaryExpr::Const(Q::from(Fraction::integral(Z::from(i))))
    }

    fn sc(e: ZeroForm<Plane>) -> DifferentialForm<Plane> {
        DifferentialForm::Scalar(e)
    }

    fn dx() -> DifferentialForm<Plane> {
        xy().differential(0).unwrap()
    }

    fn dy() -> DifferentialForm<Plane> {
        xy().differential(1).unwrap()
    }

    fn wedge(xs: Vec<DifferentialForm<Plane>>) -> DifferentialForm<Plane> {
        DifferentialForm::Wedged(xs)
    }

    fn d(x: DifferentialForm<Plane>) -> DifferentialForm<Plane> {
        DifferentialForm::Differential(Box::new(x))
    }

    fn pow(base: ZeroForm<Plane>, exponent: isize) -> ZeroForm<Plane> {
        ElementaryExpr::Pow {
            base: Box::new(base),
            exponent,
        }
    }

    // --------------------------------------------------------------------------
    // IntPlane: the algebraic de Rham complex, `Polynomial<(ZAdd, ZMul)>`
    // 0-forms
    // --------------------------------------------------------------------------

    fn ixy() -> Chart<IntPlane> {
        Chart::new([Symbol::new("x"), Symbol::new("y")])
    }

    fn ix() -> ZeroForm<IntPlane> {
        Polynomial::from(Symbol::new("x"))
    }

    fn iy() -> ZeroForm<IntPlane> {
        Polynomial::from(Symbol::new("y"))
    }

    fn ic(i: i64) -> ZeroForm<IntPlane> {
        Polynomial::constant(Z::from(i))
    }

    fn isc(e: ZeroForm<IntPlane>) -> DifferentialForm<IntPlane> {
        DifferentialForm::Scalar(e)
    }

    fn idx() -> DifferentialForm<IntPlane> {
        ixy().differential(0).unwrap()
    }

    fn idy() -> DifferentialForm<IntPlane> {
        ixy().differential(1).unwrap()
    }

    fn ipow(base: ZeroForm<IntPlane>, exponent: usize) -> ZeroForm<IntPlane> {
        base.pow(NonZeroUsize::new(exponent).unwrap())
    }

    #[test]
    fn d_of_x_squared_y_over_int_plane() {
        // d(x^2 \cdot y) = 2xy dx + x^2 dy
        let f = GradedCommutativeRewriter::new(ixy(), TrivialRewriter::new());
        let expr = ipow(ix(), 2) * iy();
        assert_eq!(
            f.rewritten_expr(DifferentialForm::Differential(Box::new(isc(expr)))),
            DifferentialForm::Add(vec![
                DifferentialForm::Wedged(vec![isc(ic(2) * ix() * iy()), idx(),]),
                DifferentialForm::Wedged(vec![isc(ipow(ix(), 2)), idy()]),
            ])
        );
    }

    #[test]
    fn d_squared_vanishes_over_int_plane() {
        // d(d(x^2 \cdot y)) = 0
        let f = GradedCommutativeRewriter::new(ixy(), TrivialRewriter::new());
        let expr = ipow(ix(), 2) * iy();
        let dd = DifferentialForm::Differential(Box::new(DifferentialForm::Differential(
            Box::new(isc(expr)),
        )));
        assert_eq!(f.rewritten_expr(dd), isc(ic(0)));
    }

    #[test]
    fn d_of_wedged_product_over_int_plane() {
        // d(x \cdot y \wedge dx) = -x dx \wedge dy
        let f = GradedCommutativeRewriter::new(ixy(), TrivialRewriter::new());
        let xy_dx = DifferentialForm::Wedged(vec![isc(ix() * iy()), idx()]);
        assert_eq!(
            f.rewritten_expr(DifferentialForm::Differential(Box::new(xy_dx))),
            DifferentialForm::Wedged(vec![isc(ic(-1) * ix()), idx(), idy(),])
        );
    }

    #[test]
    fn d_squared_and_d_const_vanish() {
        let f = ExteriorRewriter::new(xy(), ElementaryRewriter::<(QAdd, QMul)>::new());
        assert_eq!(f.rewritten_expr(d(dx())), sc(c(0)));
        assert_eq!(f.rewritten_expr(d(sc(c(7)))), sc(c(0)));
    }

    #[test]
    fn leibniz_differentiates_a_product() {
        let f = ExteriorRewriter::new(xy(), ElementaryRewriter::<(QAdd, QMul)>::new());
        // d(x*y) = y dx + x dy
        assert_eq!(
            f.rewritten_expr(d(sc(ElementaryExpr::Mul(vec![x(), y()])))),
            DifferentialForm::Add(vec![wedge(vec![sc(y()), dx()]), wedge(vec![sc(x()), dy()])])
        );
    }

    #[test]
    fn exterior_keeps_order_and_distributes() {
        let f = ExteriorRewriter::new(xy(), ElementaryRewriter::<(QAdd, QMul)>::new());
        assert_eq!(
            f.rewritten_expr(wedge(vec![dy(), dx()])),
            wedge(vec![dy(), dx()])
        );
        // 2 \wedge (x + dy) \wedge dx = 2x \wedge dx + 2 dy \wedge dx
        let e = wedge(vec![
            sc(c(2)),
            DifferentialForm::Add(vec![sc(x()), dy()]),
            dx(),
        ]);
        assert_eq!(
            f.rewritten_expr(e),
            DifferentialForm::Add(vec![
                wedge(vec![sc(ElementaryExpr::Mul(vec![c(2), x()])), dx()]),
                wedge(vec![sc(c(2)), dy(), dx()]),
            ])
        );
    }

    #[test]
    fn graded_commutative_sorts_with_sign() {
        let f = GradedCommutativeRewriter::new(xy(), ElementaryRewriter::<(QAdd, QMul)>::new());
        // dy \wedge dx = -(dx \wedge dy)
        assert_eq!(
            f.rewritten_expr(wedge(vec![dy(), dx()])),
            wedge(vec![sc(c(-1)), dx(), dy()])
        );
        // dx \wedge dx = 0
        assert_eq!(f.rewritten_expr(wedge(vec![dx(), dx()])), sc(c(0)));
        // dx \wedge dy + dy \wedge dx = 0 ; dx \wedge dy + dx \wedge dy = 2 dx
        // \wedge dy
        let a = wedge(vec![dx(), dy()]);
        let b = wedge(vec![dy(), dx()]);
        assert_eq!(
            f.rewritten_expr(DifferentialForm::Add(vec![a.clone(), b])),
            sc(c(0))
        );
        assert_eq!(
            f.rewritten_expr(DifferentialForm::Add(vec![a.clone(), a])),
            wedge(vec![sc(c(2)), dx(), dy()])
        );
    }

    #[test]
    fn forms_above_dim_vanish() {
        let dz = d(sc(ElementaryExpr::Symbol(Symbol::new("z"))));
        let top = wedge(vec![dx(), dy(), dz]);
        assert_eq!(
            ExteriorRewriter::new(xy(), ElementaryRewriter::<(QAdd, QMul)>::new())
                .rewritten_expr(top),
            sc(c(0))
        );
    }

    fn assert_idempotent<R: Rewriter>(rewriter: &R, expr: R::Expr)
    where
        R::Expr: PartialEq + std::fmt::Debug + Clone,
    {
        let once = rewriter.rewritten_expr(expr);
        assert_eq!(rewriter.rewritten_expr(once.clone()), once);
    }

    #[test]
    fn normalize_is_idempotent() {
        let inputs = [
            sc(c(0)),
            DifferentialForm::Add(vec![]),
            DifferentialForm::Neg(Box::new(DifferentialForm::Neg(Box::new(sc(x()))))),
            d(wedge(vec![sc(x()), dy()])),
            wedge(vec![dy(), dx()]),
            DifferentialForm::Add(vec![wedge(vec![dx(), dy()]), wedge(vec![dy(), dx()])]),
            wedge(vec![
                sc(c(2)),
                DifferentialForm::Add(vec![sc(x()), dy()]),
                dx(),
            ]),
            wedge(vec![dx(), dy(), dx()]),
            d(sc(pow(x(), 2))),
            d(d(sc(ElementaryExpr::Mul(vec![pow(x(), 2), y()])))),
        ];
        for expr in inputs {
            assert_idempotent(
                &ExteriorRewriter::new(xy(), ElementaryRewriter::<(QAdd, QMul)>::new()),
                expr.clone(),
            );
            assert_idempotent(
                &GradedCommutativeRewriter::new(xy(), ElementaryRewriter::<(QAdd, QMul)>::new()),
                expr,
            );
        }

        let int_inputs = [
            isc(ic(0)),
            DifferentialForm::Add(vec![]),
            DifferentialForm::Neg(Box::new(DifferentialForm::Neg(Box::new(isc(ix()))))),
            DifferentialForm::Differential(Box::new(DifferentialForm::Wedged(vec![
                isc(ix()),
                idy(),
            ]))),
            DifferentialForm::Wedged(vec![idy(), idx()]),
            DifferentialForm::Add(vec![
                DifferentialForm::Wedged(vec![idx(), idy()]),
                DifferentialForm::Wedged(vec![idy(), idx()]),
            ]),
            DifferentialForm::Wedged(vec![
                isc(ic(2)),
                DifferentialForm::Add(vec![isc(ix()), idy()]),
                idx(),
            ]),
            DifferentialForm::Wedged(vec![idx(), idy(), idx()]),
            DifferentialForm::Differential(Box::new(isc(ipow(ix(), 2)))),
            DifferentialForm::Differential(Box::new(DifferentialForm::Differential(Box::new(
                isc(ipow(ix(), 2) * iy()),
            )))),
        ];
        for expr in int_inputs {
            assert_idempotent(
                &ExteriorRewriter::new(ixy(), TrivialRewriter::new()),
                expr.clone(),
            );
            assert_idempotent(
                &GradedCommutativeRewriter::new(ixy(), TrivialRewriter::new()),
                expr,
            );
        }
    }

    // --------------------------------------------------------------------------
    // `d` differentiates in coordinates
    // --------------------------------------------------------------------------

    #[test]
    fn d_of_a_square() {
        // d(x^2) = 2x dx
        let f = GradedCommutativeRewriter::new(xy(), ElementaryRewriter::<(QAdd, QMul)>::new());
        assert_eq!(
            f.rewritten_expr(d(sc(pow(x(), 2)))),
            wedge(vec![sc(ElementaryExpr::Mul(vec![c(2), x()])), dx()])
        );
    }

    #[test]
    fn d_of_a_square_plus_sin() {
        // d(x^2 + sin y) = 2x dx + cos(y) dy
        let f = GradedCommutativeRewriter::new(xy(), ElementaryRewriter::<(QAdd, QMul)>::new());
        let expr = sc(ElementaryExpr::Add(vec![
            pow(x(), 2),
            ElementaryExpr::elementary(eqn_analysis::Elementary::Sin, y()),
        ]));
        assert_eq!(
            f.rewritten_expr(d(expr)),
            DifferentialForm::Add(vec![
                wedge(vec![sc(ElementaryExpr::Mul(vec![c(2), x()])), dx()]),
                wedge(vec![
                    sc(ElementaryExpr::elementary(
                        eqn_analysis::Elementary::Cos,
                        y()
                    )),
                    dy()
                ]),
            ])
        );
    }

    #[test]
    fn d_of_a_product() {
        // d(x*y) = y dx + x dy
        let f = GradedCommutativeRewriter::new(xy(), ElementaryRewriter::<(QAdd, QMul)>::new());
        assert_eq!(
            f.rewritten_expr(d(sc(ElementaryExpr::Mul(vec![x(), y()])))),
            DifferentialForm::Add(vec![wedge(vec![sc(y()), dx()]), wedge(vec![sc(x()), dy()])])
        );
    }

    #[test]
    fn d_of_wedged_product_form() {
        // d(xy \wedge dx) = -x dx \wedge dy
        let f = GradedCommutativeRewriter::new(xy(), ElementaryRewriter::<(QAdd, QMul)>::new());
        let xy_dx = wedge(vec![sc(ElementaryExpr::Mul(vec![x(), y()])), dx()]);
        assert_eq!(
            f.rewritten_expr(d(xy_dx)),
            wedge(vec![sc(ElementaryExpr::Mul(vec![c(-1), x()])), dx(), dy()])
        );
    }

    #[test]
    fn d_squared_via_real_differentiation() {
        // d(d(x^2 y)) = 0
        let f = GradedCommutativeRewriter::new(xy(), ElementaryRewriter::<(QAdd, QMul)>::new());
        let expr = sc(ElementaryExpr::Mul(vec![pow(x(), 2), y()]));
        assert_eq!(f.rewritten_expr(d(d(expr))), sc(c(0)));
    }

    #[test]
    fn repeated_atom_and_degree_above_dim_vanish() {
        let f = GradedCommutativeRewriter::new(xy(), ElementaryRewriter::<(QAdd, QMul)>::new());
        assert_eq!(f.rewritten_expr(wedge(vec![dx(), dy(), dx()])), sc(c(0)));

        let dz = d(sc(ElementaryExpr::Symbol(Symbol::new("z"))));
        let top = wedge(vec![dx(), dy(), dz]);
        assert_eq!(f.rewritten_expr(top), sc(c(0)));
    }

    #[test]
    fn parameters_are_constant_under_d() {
        let f = GradedCommutativeRewriter::new(xy(), ElementaryRewriter::<(QAdd, QMul)>::new());

        // d(a * x^2) = 2a*x dx; `a` sorts before `x` in ElementaryRewriter's
        // structural order (symbols compare by name), so the coefficient is
        // `2 * a * x`, not `2 * x * a`.
        let expr = sc(ElementaryExpr::Mul(vec![a(), pow(x(), 2)]));
        assert_eq!(
            f.rewritten_expr(d(expr)),
            wedge(vec![sc(ElementaryExpr::Mul(vec![c(2), a(), x()])), dx()])
        );

        // d(a) = 0: `a` is not a chart coordinate.
        assert_eq!(f.rewritten_expr(d(sc(a()))), sc(c(0)));
    }

    #[test]
    fn d_only_sees_chart_coordinates() {
        // d(x^2 + y^2) = 2x dx + 2y dy in the (x, y) chart...
        let expr = || sc(ElementaryExpr::Add(vec![pow(x(), 2), pow(y(), 2)]));
        let xy_chart =
            GradedCommutativeRewriter::new(xy(), ElementaryRewriter::<(QAdd, QMul)>::new());
        assert_eq!(
            xy_chart.rewritten_expr(d(expr())),
            DifferentialForm::Add(vec![
                wedge(vec![sc(ElementaryExpr::Mul(vec![c(2), x()])), dx()]),
                wedge(vec![sc(ElementaryExpr::Mul(vec![c(2), y()])), dy()]),
            ])
        );

        // ...but only 2x dx in the (x, z) chart: `y` is a parameter there,
        // so its whole term drops.
        let xz_chart =
            GradedCommutativeRewriter::new(xz(), ElementaryRewriter::<(QAdd, QMul)>::new());
        assert_eq!(
            xz_chart.rewritten_expr(d(expr())),
            wedge(vec![sc(ElementaryExpr::Mul(vec![c(2), x()])), dx()])
        );
    }

    #[test]
    fn chart_order_governs_canonical_order_and_sign() {
        // chart (y, x): position 0 is y, position 1 is x -- differential(0)
        // is "dy", differential(1) is "dx", by chart position, not name.
        let yx = || Chart::<Plane>::new([Symbol::new("y"), Symbol::new("x")]);
        let dy = || yx().differential(0).unwrap();
        let dx = || yx().differential(1).unwrap();
        let f = GradedCommutativeRewriter::new(yx(), ElementaryRewriter::<(QAdd, QMul)>::new());

        // d(x*y) = x dy + y dx: term order follows chart position, unlike
        // the (x, y) chart used everywhere else in this file, where
        // position order and alphabetical order coincide.
        assert_eq!(
            f.rewritten_expr(d(sc(ElementaryExpr::Mul(vec![x(), y()])))),
            DifferentialForm::Add(vec![wedge(vec![sc(x()), dy()]), wedge(vec![sc(y()), dx()])])
        );

        // dx \wedge dy = -(dy \wedge dx): position 1 sorts after position 0.
        assert_eq!(
            f.rewritten_expr(wedge(vec![dx(), dy()])),
            wedge(vec![sc(c(-1)), dy(), dx()])
        );
    }
}
