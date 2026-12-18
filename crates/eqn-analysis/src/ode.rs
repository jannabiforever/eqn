use eqn_algebra::field::Field;
use eqn_core::symbol::Symbol;
use eqn_poly::constant_coefficients::ExponentialMonomial;
use eqn_poly::constant_coefficients::inhomogeneous::ExponentialPolynomial;

use crate::{Elementary, ElementaryExpr};

impl<F: Field> ElementaryExpr<F> {
    /// The function `x^j e^{r x}` of `x` that the exponential monomial
    /// with the degree `j` and the rate `r` stands for, as a solution of
    /// a linear differential equation with constant coefficients.
    pub fn exponential_monomial(monomial: &ExponentialMonomial<F>, x: &Symbol<F::Domain>) -> Self {
        let variable = Self::Symbol(x.clone());
        let exponent = Self::Mul(vec![Self::Const(monomial.rate.clone()), variable.clone()]);
        // NOTE: degrees are orders of differential operators, far below
        // `isize::MAX`.
        let power = variable.pow(monomial.degree as isize);
        Self::Mul(vec![power, Self::elementary(Elementary::Exp, exponent)])
    }

    /// The function `\sum_r p_r(x) e^{r x}` of `x` that the exponential
    /// polynomial stands for: the sum of its exponential monomials with
    /// their coefficients.
    pub fn exponential_polynomial(sum: &ExponentialPolynomial<F>, x: &Symbol<F::Domain>) -> Self {
        let terms = sum.terms().iter().flat_map(|(rate, p)| {
            let coefficients = p.coefficients().iter().enumerate();
            coefficients.map(move |(degree, c)| {
                let rate = rate.clone();
                let monomial = ExponentialMonomial { degree, rate };
                Self::Mul(vec![
                    Self::Const(c.clone()),
                    Self::exponential_monomial(&monomial, x),
                ])
            })
        });
        Self::Add(
            std::iter::once(Self::Const(F::zero()))
                .chain(terms)
                .collect(),
        )
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::field::fraction::{Fraction, FractionField};
    use eqn_algebra::number::{QAdd, QMul};
    use eqn_core::quotient::Quotient;
    use eqn_core::rewriter::{Expression, Rewriter};
    use eqn_poly::Polynomial;
    use eqn_poly::ore::{Differentiation, OrePolynomial};
    use eqn_poly::univariate::{Univariate, UnivariateRing};

    use super::*;
    use crate::rewriter::ElementaryRewriter;

    type Rationals = (QAdd, QMul);
    type Expr = ElementaryExpr<Rationals>;
    type D = Differentiation<FractionField<UnivariateRing<Rationals>>>;

    fn characteristic(src: &str) -> Univariate<Rationals> {
        Univariate::try_from(src.parse::<Polynomial<Rationals>>().unwrap()).unwrap()
    }

    /// The operator with the characteristic polynomial `p`.
    fn operator(p: &Univariate<Rationals>) -> OrePolynomial<D> {
        OrePolynomial::new(
            p.coefficients()
                .iter()
                .cloned()
                .map(|c| Quotient::new(Fraction::integral(Univariate::constant(c))))
                .collect(),
        )
    }

    /// `a_0 y + a_1 y' + ... + a_n y^{(n)}` for the coefficients of `p`.
    fn image(
        p: &Univariate<Rationals>,
        y: Expr,
        x: &Symbol<<Rationals as eqn_algebra::ring::SemiRing>::Domain>,
    ) -> Expr {
        let mut derivative = y;
        let mut terms = Vec::new();
        for a in p.coefficients() {
            terms.push(Expr::Mul(vec![Expr::Const(a.clone()), derivative.clone()]));
            derivative = Expr::d(x.clone(), derivative);
        }
        ElementaryRewriter::new().rewritten_expr(Expr::Add(terms))
    }

    #[test]
    fn every_solution_of_a_constant_coefficient_equation_is_annihilated() {
        let x = Symbol::new("x");
        for src in [
            "x - 2",
            "x^2 - 3 x + 2",
            "x^3 - 3 x^2 + 3 x - 1",
            "(x + 1)^2 (2 x - 1)",
            "x^2 (x - 1)",
            "(x^2 + 1) (x - 3)",
        ] {
            let p = characteristic(src);
            let solutions = operator(&p).exponential_solutions().unwrap();
            assert!(!solutions.basis.is_empty());
            for monomial in &solutions.basis {
                let y = Expr::exponential_monomial(monomial, &x);
                assert_eq!(
                    image(&p, y, &x),
                    "0".parse().unwrap(),
                    "{src}: {monomial:?}"
                );
            }
        }
    }

    #[test]
    fn the_solution_of_an_initial_value_problem_satisfies_it_as_an_expression() {
        let x = Symbol::new("x");
        let rewriter = ElementaryRewriter::new();
        let one = || characteristic("1").eval(<Rationals as eqn_algebra::ring::SemiRing>::zero());
        let forcing = ExponentialPolynomial::term(one(), characteristic("x"));
        for src in ["x - 2", "x^2 - 3 x + 2", "x^2 - 2 x + 1", "x^2 (x - 1)"] {
            let p = characteristic(src);
            let operator = operator(&p);
            let solutions = operator.exponential_solutions().unwrap();
            let particular = operator.particular_solution(&forcing).unwrap();
            let values = vec![one(); solutions.dimension];
            let solution = solutions
                .function_with_initial_values(&particular, &values)
                .unwrap();
            let y = Expr::exponential_polynomial(&solution, &x);
            assert_eq!(
                image(&p, y.clone(), &x),
                rewriter.rewritten_expr("x exp(x)".parse().unwrap()),
                "{src}"
            );
            let at_zero = rewriter.rewritten_expr(y.substituted(x.clone(), &"0".parse().unwrap()));
            assert_eq!(at_zero, "1".parse().unwrap(), "{src}");
        }
    }

    #[test]
    fn a_double_root_gives_the_exponential_and_x_times_it() {
        let x = Symbol::new("x");
        let solutions = operator(&characteristic("x^2 - 4 x + 4"))
            .exponential_solutions()
            .unwrap();
        let rewriter = ElementaryRewriter::new();
        let found: Vec<Expr> = solutions
            .basis
            .iter()
            .map(|monomial| rewriter.rewritten_expr(Expr::exponential_monomial(monomial, &x)))
            .collect();

        assert_eq!(
            found,
            ["exp(2 x)", "x exp(2 x)"].map(|src| rewriter.rewritten_expr(src.parse().unwrap()))
        );
    }
}
