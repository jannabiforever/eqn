use eqn_algebra::field::Field;
use eqn_algebra::ring::RingElem;
use eqn_core::rewriter::Rewriter;
use eqn_core::symbol::Symbol;

use crate::{Elementary, ElementaryExpr};

// ================================================================================
// Normalization engine
// ================================================================================

/// A single factor of a term: a symbol, an elementary function applied to a
/// (normalized) argument, or a normalized sum raised to a negative power
/// (e.g. the `(x + 1)` in `(x + 1)^-1`).
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq)]
enum Atom<F: Field> {
    Symbol(Symbol<F::Domain>),
    Fn(Elementary, ElementaryExpr<F>),
    Sum(ElementaryExpr<F>),
    Integral(Symbol<F::Domain>, ElementaryExpr<F>),
}

impl<F: Field> Atom<F> {
    fn into_expr(self) -> ElementaryExpr<F> {
        match self {
            Atom::Symbol(s) => ElementaryExpr::Symbol(s),
            Atom::Fn(k, a) => ElementaryExpr::Fn(k, Box::new(a)),
            Atom::Sum(e) => e,
            Atom::Integral(wrt, inner) => ElementaryExpr::integral(wrt, inner),
        }
    }
}

struct Term<F: Field> {
    coeff: RingElem<F>,
    factors: Vec<(Atom<F>, isize)>,
}

impl<F: Field> Term<F> {
    fn one() -> Self {
        Self {
            coeff: F::one(),
            factors: vec![],
        }
    }

    fn negated(mut self) -> Self {
        self.coeff = F::negate(self.coeff);
        self
    }

    fn mul(&self, other: &Self) -> Self {
        Self {
            coeff: F::multiply(self.coeff.clone(), other.coeff.clone()),
            factors: self.factors.iter().chain(&other.factors).cloned().collect(),
        }
    }

    fn into_expr(self) -> ElementaryExpr<F> {
        let mut factors: Vec<ElementaryExpr<F>> = self
            .factors
            .into_iter()
            .map(|(atom, e)| {
                let base = atom.into_expr();
                if e == 1 {
                    base
                } else {
                    ElementaryExpr::Pow {
                        base: Box::new(base),
                        exponent: e,
                    }
                }
            })
            .collect();
        if factors.is_empty() || self.coeff != F::one() {
            factors.insert(0, ElementaryExpr::Const(self.coeff));
        }
        match factors.len() {
            1 => factors.pop().unwrap(),
            _ => ElementaryExpr::Mul(factors),
        }
    }
}

impl<F: Field> ElementaryExpr<F> {
    /// Structural order used for canonical sorting: a total order up to
    /// `==`. Constants that differ are ordered by their `Debug` text, which
    /// is arbitrary but total and keeps `Ord` off the domain.
    fn cmp_structural(&self, b: &Self) -> std::cmp::Ordering {
        use std::cmp::Ordering;

        use ElementaryExpr::*;

        const fn rank<F: Field>(e: &ElementaryExpr<F>) -> u8 {
            match e {
                Const(_) => 0,
                Symbol(_) => 1,
                Pow { .. } => 2,
                Fn(_, _) => 3,
                Mul(_) => 4,
                Add(_) => 5,
                Neg(_) => 6,
                D { .. } => 7,
                Integral { .. } => 8,
            }
        }

        match (self, b) {
            (Const(s), Const(o)) if s == o => Ordering::Equal,
            (Const(s), Const(o)) => format!("{s:?}").cmp(&format!("{o:?}")),
            (Symbol(s), Symbol(o)) => s.cmp(o),
            (
                Pow {
                    base: sb,
                    exponent: se,
                },
                Pow {
                    base: ob,
                    exponent: oe,
                },
            ) => sb.cmp_structural(ob).then(se.cmp(oe)),
            (Fn(sk, sa), Fn(ok, oa)) => sk.cmp(ok).then_with(|| sa.cmp_structural(oa)),
            (Mul(s), Mul(o)) | (Add(s), Add(o)) => s
                .iter()
                .zip(o)
                .map(|(i, j)| i.cmp_structural(j))
                .find(|c| *c != Ordering::Equal)
                .unwrap_or(s.len().cmp(&o.len())),
            (Neg(s), Neg(o)) => s.cmp_structural(o),
            (D { wrt: sw, inner: si }, D { wrt: ow, inner: oi })
            | (Integral { wrt: sw, inner: si }, Integral { wrt: ow, inner: oi }) => {
                sw.cmp(ow).then_with(|| si.cmp_structural(oi))
            }
            (a, b) => rank(a).cmp(&rank(b)),
        }
    }

    /// Expands the tree into its term list: linearity, `Mul` cartesian product,
    /// integer powers, elementary-function constant folding and `exp \circ log`
    /// cancellation, and `D` via [`Self::derivative`]. The result is not yet
    /// sorted or merged; that is [`Term::canonical`]'s job.
    fn terms(self) -> Vec<Term<F>> {
        match self {
            ElementaryExpr::Const(c) => vec![Term {
                coeff: c,
                factors: vec![],
            }],
            ElementaryExpr::Symbol(s) => vec![Term {
                coeff: F::one(),
                factors: vec![(Atom::Symbol(s), 1)],
            }],
            ElementaryExpr::Neg(x) => x.terms().into_iter().map(Term::negated).collect(),
            ElementaryExpr::Add(xs) => xs.into_iter().flat_map(Self::terms).collect(),
            ElementaryExpr::Mul(xs) => xs.into_iter().fold(vec![Term::one()], |acc, x| {
                let rhs = x.terms();
                acc.iter()
                    .flat_map(|a| rhs.iter().map(move |b| a.mul(b)))
                    .collect()
            }),
            ElementaryExpr::Pow { base, exponent } => base.pow_terms(exponent),
            ElementaryExpr::Fn(kind, arg) => arg.fn_terms(kind),
            ElementaryExpr::D { wrt, inner } => inner.derivative(&wrt).terms(),
            ElementaryExpr::Integral { wrt, inner } => inner.integral_terms(wrt),
        }
    }

    /// `self^n` as a term list. `n == 0` is one; `n > 0` is repeated
    /// multiplication; `n < 0` inverts (single-term base only -- a genuine sum
    /// stays an opaque [`Atom::Sum`] factor, since a field has no general
    /// `(a + b)^-1` law). Panics if `self` normalizes to zero, matching
    /// [`Field::invert`]'s contract on `ZERO`.
    fn pow_terms(self, n: isize) -> Vec<Term<F>> {
        let b = Term::canonical(self.terms());

        if n == 0 {
            return vec![Term::one()];
        }
        if n > 0 {
            let mut acc = vec![Term::one()];
            for _ in 0..n {
                acc = acc
                    .iter()
                    .flat_map(|a| b.iter().map(move |c| a.mul(c)))
                    .collect();
            }
            return acc;
        }

        match b.as_slice() {
            [] => panic!("division by zero"),
            [t] => {
                let inv = F::invert(t.coeff.clone());
                let mut coeff = F::one();
                for _ in 0..n.unsigned_abs() {
                    coeff = F::multiply(coeff, inv.clone());
                }
                let factors: Vec<(Atom<F>, isize)> =
                    t.factors.iter().map(|(a, e)| (a.clone(), e * n)).collect();
                let term = Term { coeff, factors };
                // A Sum atom must only ever carry a negative exponent; negating
                // n here can flip an already-negative Sum exponent positive
                // (e.g. inverting (x+1)^-1), so re-expand instead of keeping it
                // as an opaque atom.
                if term
                    .factors
                    .iter()
                    .any(|(a, e)| matches!(a, Atom::Sum(_)) && *e > 0)
                {
                    term.into_expr().terms()
                } else {
                    vec![term]
                }
            }
            _ => vec![Term {
                coeff: F::one(),
                factors: vec![(Atom::Sum(Self::from_terms(b)), n)],
            }],
        }
    }

    /// `kind(self)` as a term list: folds the four boundary values
    /// (`exp 0 = 1`, `log 1 = 0`, `sin 0 = 0`, `cos 0 = 1`) and cancels
    /// `exp \circ log` and `log \circ exp`; otherwise stays one opaque
    /// [`Atom::Fn`] factor.
    fn fn_terms(self, kind: Elementary) -> Vec<Term<F>> {
        use Elementary::{Cos, Exp, Log, Sin};

        let a = Self::from_terms(Term::canonical(self.terms()));
        match (kind, a) {
            (Exp, ElementaryExpr::Const(c)) if c == F::zero() => vec![Term::one()],
            (Log, ElementaryExpr::Const(c)) if c == F::one() => vec![Term {
                coeff: F::zero(),
                factors: vec![],
            }],
            (Sin, ElementaryExpr::Const(c)) if c == F::zero() => vec![Term {
                coeff: F::zero(),
                factors: vec![],
            }],
            (Cos, ElementaryExpr::Const(c)) if c == F::zero() => vec![Term::one()],
            (Exp, ElementaryExpr::Fn(Log, u)) => u.terms(),
            (Log, ElementaryExpr::Fn(Exp, u)) => u.terms(),
            (k, a) => vec![Term {
                coeff: F::one(),
                factors: vec![(Atom::Fn(k, a), 1)],
            }],
        }
    }

    /// An antiderivative of `self` in `wrt` as a term list: zero for the
    /// integrand zero, and otherwise one opaque [`Atom::Integral`] factor
    /// on the normalized integrand.
    fn integral_terms(self, wrt: Symbol<F::Domain>) -> Vec<Term<F>> {
        match Term::canonical(self.terms()) {
            terms if terms.is_empty() => Vec::new(),
            terms => vec![Term {
                coeff: F::one(),
                factors: vec![(Atom::Integral(wrt, Self::from_terms(terms)), 1)],
            }],
        }
    }

    /// Symbolic differentiation on the raw tree (no normalization -- `terms`
    /// normalizes the result afterwards). Symbols are independent variables:
    /// `d(other symbol)/dx = 0`.
    pub(crate) fn derivative(self, wrt: &Symbol<F::Domain>) -> Self {
        use ElementaryExpr::*;

        match self {
            Const(_) => Const(F::zero()),
            Symbol(s) => Const(if s == *wrt { F::one() } else { F::zero() }),
            Neg(u) => Neg(Box::new(u.derivative(wrt))),
            Add(v) => Add(v.into_iter().map(|u| u.derivative(wrt)).collect()),
            // Leibniz: d(a_1 * ... * a_n) = sum_i a_1 * ... * (d a_i) * ... * a_n.
            // Every summand is its own product, so the factor list is cloned
            // once per summand; that is the size of the output.
            Mul(v) => Add((0..v.len())
                .map(|i| {
                    let mut factors = v.clone();
                    factors[i] = v[i].clone().derivative(wrt);
                    Mul(factors)
                })
                .collect()),
            Pow { base, exponent } => {
                let d_base = (*base.clone()).derivative(wrt);
                let coeff = if exponent < 0 {
                    F::negate(F::from_usize(exponent.unsigned_abs()))
                } else {
                    F::from_usize(exponent.unsigned_abs())
                };
                Mul(vec![
                    Const(coeff),
                    Pow {
                        base,
                        exponent: exponent - 1,
                    },
                    d_base,
                ])
            }
            Fn(Elementary::Exp, u) => {
                let du = (*u.clone()).derivative(wrt);
                Mul(vec![Fn(Elementary::Exp, u), du])
            }
            Fn(Elementary::Log, u) => {
                let du = (*u.clone()).derivative(wrt);
                Mul(vec![
                    Pow {
                        base: u,
                        exponent: -1,
                    },
                    du,
                ])
            }
            Fn(Elementary::Sin, u) => {
                let du = (*u.clone()).derivative(wrt);
                Mul(vec![Fn(Elementary::Cos, u), du])
            }
            Fn(Elementary::Cos, u) => {
                let du = (*u.clone()).derivative(wrt);
                Mul(vec![Neg(Box::new(Fn(Elementary::Sin, u))), du])
            }
            D { wrt: wrt2, inner } => inner.derivative(&wrt2).derivative(wrt),
            // The fundamental theorem in the variable of integration, and
            // differentiation under the integral sign in any other.
            Integral { wrt: wrt2, inner } if wrt2 == *wrt => *inner,
            Integral { wrt: wrt2, inner } => Integral {
                wrt: wrt2,
                inner: Box::new(inner.derivative(wrt)),
            },
        }
    }

    /// Rebuilds an expression from a canonical term list. Never produces `Neg`
    /// or `D`: a negated term shows up as a negative constant coefficient.
    fn from_terms(mut ts: Vec<Term<F>>) -> Self {
        match ts.len() {
            0 => ElementaryExpr::Const(F::zero()),
            1 => ts.pop().unwrap().into_expr(),
            _ => ElementaryExpr::Add(ts.into_iter().map(Term::into_expr).collect()),
        }
    }

    /// Normalizes in place: expands to a term list and rebuilds the canonical
    /// sum-of-products form.
    fn normalize(&mut self) {
        let taken = std::mem::replace(self, ElementaryExpr::Add(Vec::new()));
        *self = Self::from_terms(Term::canonical(taken.terms()));
    }
}

impl<F: Field> Atom<F> {
    /// Structural order over atoms: symbols by name, functions by kind then
    /// argument, sums structurally. Atoms that are not `==` tie only when
    /// constants in them share their `Debug` text; [`Term::canonical`] then
    /// keeps their insertion order, and merges by `==`, never by this
    /// comparator.
    fn cmp_structural(&self, b: &Self) -> std::cmp::Ordering {
        const fn rank<F: Field>(a: &Atom<F>) -> u8 {
            match a {
                Atom::Symbol(_) => 0,
                Atom::Fn(_, _) => 1,
                Atom::Sum(_) => 2,
                Atom::Integral(..) => 3,
            }
        }

        match (self, b) {
            (Atom::Symbol(s), Atom::Symbol(o)) => s.cmp(o),
            (Atom::Fn(sk, sa), Atom::Fn(ok, oa)) => sk.cmp(ok).then_with(|| sa.cmp_structural(oa)),
            (Atom::Sum(s), Atom::Sum(o)) => s.cmp_structural(o),
            (Atom::Integral(sw, si), Atom::Integral(ow, oi)) => {
                sw.cmp(ow).then_with(|| si.cmp_structural(oi))
            }
            (a, b) => rank(a).cmp(&rank(b)),
        }
    }
}

impl<F: Field> Term<F> {
    /// Lexicographic order over a term's factor list: [`Atom::cmp_structural`]
    /// on each atom, then the exponent, then length.
    fn cmp_structural(&self, b: &Self) -> std::cmp::Ordering {
        use std::cmp::Ordering;

        self.factors
            .iter()
            .zip(&b.factors)
            .map(|((aa, ae), (ba, be))| aa.cmp_structural(ba).then(ae.cmp(be)))
            .find(|c| *c != Ordering::Equal)
            .unwrap_or(self.factors.len().cmp(&b.factors.len()))
    }

    /// Sorts each term's factors by [`Atom::cmp_structural`] and merges the
    /// factors whose atoms are `==`, dropping exponent zero. Then sorts
    /// terms by [`Self::cmp_structural`] and merges the terms whose factor
    /// lists are `==`, dropping coefficient zero. A factor or a term is
    /// looked for among all those the comparator ties with it, so two that
    /// are `==` merge even with one that only ties in between.
    fn canonical(ts: Vec<Self>) -> Vec<Self> {
        let mut ts: Vec<Self> = ts
            .into_iter()
            .map(|mut t| {
                t.factors.sort_by(|(a, _), (b, _)| a.cmp_structural(b));
                let mut merged: Vec<(Atom<F>, isize)> = Vec::new();
                for (atom, exp) in t.factors {
                    let like = merged
                        .iter_mut()
                        .rev()
                        .take_while(|(last, _)| last.cmp_structural(&atom).is_eq())
                        .find(|(last, _)| *last == atom);
                    match like {
                        Some((_, last_exp)) => *last_exp += exp,
                        None => merged.push((atom, exp)),
                    }
                }
                merged.retain(|(_, e)| *e != 0);
                t.factors = merged;
                t
            })
            .collect();

        ts.sort_by(Self::cmp_structural);
        let mut out: Vec<Self> = Vec::new();
        for t in ts {
            let like = out
                .iter_mut()
                .rev()
                .take_while(|last| last.cmp_structural(&t).is_eq())
                .find(|last| last.factors == t.factors);
            match like {
                Some(last) => last.coeff = F::add(last.coeff.clone(), t.coeff),
                None => out.push(t),
            }
        }
        out.retain(|t| t.coeff != F::zero());
        out
    }
}

// ================================================================================
// Formatter
// ================================================================================

/// Canonicalizes [`ElementaryExpr`]s: linearity, integer powers (including
/// negative, i.e. division), elementary-function folding, and symbolic
/// differentiation (`D` never survives). The canonical form is a sum of
/// terms `coeff \cdot \prod atom_i^e_i`, factors and terms sorted structurally
/// with like ones collected.
///
/// # Mental model
///
/// The expansion of an expression into a sum of monomials in "atoms" (a
/// symbol, an elementary function of a normal form, an inverted sum, an
/// unevaluated integral), with
/// the constants of the field collected in front. Everything that
/// can be decided from the laws of a field and the derivatives of the four
/// functions is decided by reaching this form, so equal expressions meet at
/// the same tree.
///
/// # Why this shape
///
/// Differentiation is part of the rewriter, not a separate pass, so a
/// derivative in the middle of an expression is evaluated with the rest and
/// `D` never survives into a normal form. The form is canonical for the
/// identities the rewriter applies and no further: an equality it does not
/// show is not a proof of inequality, and it applies `exp(log(x)) = x` and
/// `x x^-1 = 1` without stating where they hold.
///
/// # Examples
///
/// Equality of functions is equality of normal forms, so it can be
/// asserted:
///
/// ```
/// use eqn_algebra::number::{QAdd, QMul};
/// use eqn_analysis::ElementaryExpr;
/// use eqn_analysis::rewriter::ElementaryRewriter;
/// use eqn_core::rewriter::Expression;
///
/// type Expr = ElementaryExpr<(QAdd, QMul)>;
/// let rewrite = |src: &str| {
///     src.parse::<Expr>()
///         .unwrap()
///         .rewritten(&ElementaryRewriter::new())
/// };
///
/// // Expansion and collection.
/// assert_eq!(rewrite("(x + y)^2 - (x - y)^2"), rewrite("4 x y"));
/// // Powers of a symbol add, negative ones included.
/// assert_eq!(rewrite("x^3 x^-1"), rewrite("x^2"));
/// // A derivative is evaluated in place.
/// assert_eq!(rewrite("x D(exp(x^2), x)"), rewrite("2 x^2 exp(x^2)"));
/// ```
///
/// The normal form is not a decision procedure. Unrelated trees stay
/// different:
///
/// ```
/// use eqn_algebra::number::{QAdd, QMul};
/// use eqn_analysis::ElementaryExpr;
/// use eqn_analysis::rewriter::ElementaryRewriter;
/// use eqn_core::rewriter::Expression;
///
/// type Expr = ElementaryExpr<(QAdd, QMul)>;
/// let rewrite = |src: &str| {
///     src.parse::<Expr>()
///         .unwrap()
///         .rewritten(&ElementaryRewriter::new())
/// };
///
/// assert_ne!(rewrite("sin(x)"), rewrite("cos(x)"));
/// ```
///
/// # See also
///
/// [`Rewriter`] for the trait, [`ElementaryExpr`] for what it rewrites, and
/// [`ElementaryExpr::integrated`] for the integrals it leaves in place.
/// `eqn_diffgeom::rewriter` takes one of these as the canonicalizer of its
/// 0-forms.
#[derive_where::derive_where(Default)]
pub struct ElementaryRewriter<F: Field> {
    _marker: std::marker::PhantomData<F>,
}

impl<F: Field> ElementaryRewriter<F> {
    /// The rewriter for expressions over `F`.
    pub fn new() -> Self {
        Self::default()
    }
}

impl<F: Field> Rewriter for ElementaryRewriter<F> {
    type Expr = ElementaryExpr<F>;

    fn rewrite_expr(&self, expr: &mut Self::Expr) {
        expr.normalize();
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::number::{QAdd, QMul};

    use super::*;

    type Expr = ElementaryExpr<(QAdd, QMul)>;

    fn expr(src: &str) -> Expr {
        src.parse().unwrap()
    }

    fn rewrite(src: &str) -> Expr {
        ElementaryRewriter::new().rewritten_expr(expr(src))
    }

    #[test]
    fn integer_powers() {
        assert_eq!(rewrite("x x^-1"), expr("1"));
        assert_eq!(rewrite("x^0"), expr("1"));
        assert_eq!(rewrite("x^3 x^-1"), expr("x^2"));
    }

    #[test]
    fn expands_and_collects_a_square() {
        // Constant term sorts first (0 factors), then coeff*x (1 factor,
        // exponent 1), then x^2 (1 factor, exponent 2) -- canonical order is
        // by factor list, shortest/lowest exponent first.
        assert_eq!(rewrite("(x + 1)^2"), expr("1 + 2 x + x^2"));
    }

    #[test]
    fn distinct_sums_with_equal_structure_do_not_merge() {
        // Both factors are `Sum`s that compare Equal under cmp_structural
        // (constants always tie), but they are not Eq, so they must survive
        // as two separate factors, not collapse into one or cancel.
        assert_eq!(
            rewrite("(x + 1)^-1 (x + 2)^-1"),
            expr("(1 + x)^-1 (2 + x)^-1")
        );
    }

    #[test]
    fn like_terms_merge_across_terms_that_differ_in_a_constant_only() {
        for (src, normal) in [
            ("exp(2 x) + exp(3 x) - exp(2 x)", "exp(3 x)"),
            (
                "sin(2 x) - sin(3 x) + sin(5 x) + sin(3 x)",
                "sin(2 x) + sin(5 x)",
            ),
            ("exp(2 x) * exp(3 x) / exp(2 x)", "exp(3 x)"),
            ("exp(2 x) * exp(3 x) - exp(3 x) * exp(2 x)", "0"),
            ("1 / (x + 2) + 1 / (x + 3) - 1 / (x + 2)", "1 / (x + 3)"),
            (
                "Int(exp(2 x^2), x) + Int(exp(3 x^2), x) - Int(exp(2 x^2), x)",
                "Int(exp(3 x^2), x)",
            ),
        ] {
            assert_eq!(rewrite(src), rewrite(normal), "{src}");
        }
    }

    #[test]
    fn the_normal_form_does_not_depend_on_the_order_of_terms_and_factors() {
        for (one, other) in [
            ("exp(2 x) + exp(3 x)", "exp(3 x) + exp(2 x)"),
            ("exp(2 x) * exp(3 x)", "exp(3 x) * exp(2 x)"),
            (
                "sin(x / 2) cos(2 x) + cos(x / 2)",
                "cos(x / 2) + cos(2 x) sin(x / 2)",
            ),
            ("1 / (x + 2) + 1 / (x - 2)", "1 / (x - 2) + 1 / (x + 2)"),
            ("1 / ((x + 2) * (x + 3))", "1 / ((x + 3) * (x + 2))"),
            ("log(x + 10) log(x + 9)", "log(x + 9) log(x + 10)"),
        ] {
            assert_eq!(rewrite(one), rewrite(other), "{one}");
        }
    }

    #[test]
    fn elementary_function_folding() {
        assert_eq!(rewrite("exp(log(x))"), expr("x"));
        assert_eq!(rewrite("exp(0)"), expr("1"));
        assert_eq!(rewrite("log(1)"), expr("0"));
        assert_eq!(rewrite("cos(0)"), expr("1"));
    }

    #[test]
    fn derivatives() {
        assert_eq!(rewrite("D(x^2, x)"), expr("2 x"));
        assert_eq!(rewrite("D(sin(x), x)"), expr("cos(x)"));
        assert_eq!(rewrite("D(x y, x)"), expr("y"));
        assert_eq!(rewrite("D(x y, y)"), expr("x"));
        assert_eq!(rewrite("D(log(x), x)"), expr("x^-1"));
        assert_eq!(rewrite("D(exp(2 x), x)"), expr("2 exp(2 x)"));
        assert_eq!(rewrite("D(sin(x)^2, x)"), expr("2 sin(x) cos(x)"));
        assert_eq!(rewrite("D(D(x^3, x), x)"), expr("6 x"));
        assert_eq!(rewrite("D(5, x)"), expr("0"));
    }

    #[test]
    fn derive_agrees_with_the_d_route() {
        use eqn_algebra::differential::DifferentialRing;

        type Ring = crate::ElementaryFunctionRing<(QAdd, QMul)>;

        let rewriter = ElementaryRewriter::new();
        let x = Symbol::new("x");

        assert_eq!(
            rewriter.rewritten_expr(Ring::derive(expr("x"), &x)),
            expr("1")
        );
        assert_eq!(
            rewriter.rewritten_expr(Ring::derive(expr("sin(x)"), &x)),
            rewrite("D(sin(x), x)")
        );
    }

    #[test]
    fn differentiation_is_additive_satisfies_leibniz_and_commutes() {
        use eqn_algebra::differential::DifferentialRing;
        use eqn_algebra::ring::SemiRing;

        type Ring = crate::ElementaryFunctionRing<(QAdd, QMul)>;

        let rewriter = ElementaryRewriter::new();
        let normal = |e| rewriter.rewritten_expr(e);
        let samples = ["3", "x^2 y", "sin(x y)", "exp(x) + y", "log(x) cos(y)"].map(expr);
        let (x, y) = (Symbol::new("x"), Symbol::new("y"));

        for a in &samples {
            for b in &samples {
                assert_eq!(
                    normal(Ring::derive(Ring::add(a.clone(), b.clone()), &x)),
                    normal(Ring::add(
                        Ring::derive(a.clone(), &x),
                        Ring::derive(b.clone(), &x)
                    ))
                );
                assert_eq!(
                    normal(Ring::derive(Ring::multiply(a.clone(), b.clone()), &x)),
                    normal(Ring::add(
                        Ring::multiply(Ring::derive(a.clone(), &x), b.clone()),
                        Ring::multiply(a.clone(), Ring::derive(b.clone(), &x)),
                    ))
                );
            }
            assert_eq!(
                normal(Ring::derive(Ring::derive(a.clone(), &x), &y)),
                normal(Ring::derive(Ring::derive(a.clone(), &y), &x))
            );
        }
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
            "x x^-1",
            "x^0",
            "x^3 x^-1",
            "(x + 1)^2",
            "(x + 1)^-1 (x + 2)^-1",
            "exp(log(x))",
            "exp(0)",
            "log(1)",
            "cos(0)",
            "D(x^2, x)",
            "D(sin(x), x)",
            "D(x y, x)",
            "D(log(x), x)",
            "D(exp(2 x), x)",
            "D(sin(x)^2, x)",
            "D(D(x^3, x), x)",
            "D(5, x)",
        ];
        for input in inputs {
            assert_idempotent(&ElementaryRewriter::new(), expr(input));
        }
    }

    #[test]
    #[should_panic(expected = "division by zero")]
    fn inverting_zero_panics() {
        rewrite("0^-1");
    }

    #[test]
    fn inverting_an_inverse_sum_expands() {
        // Inverting an already-inverted sum flips its exponent back
        // positive, which must expand rather than survive as a Sum atom
        // with a positive exponent.
        let input = "((x + 1)^-1)^-2";
        assert_eq!(rewrite(input), rewrite("(x + 1)^2"));
        assert_idempotent(&ElementaryRewriter::new(), expr(input));
    }
}
