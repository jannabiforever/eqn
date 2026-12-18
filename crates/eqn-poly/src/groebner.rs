//! Ideals of a polynomial ring over a field, presented by their reduced
//! Groebner bases, which Buchberger's algorithm computes.

use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::fmt;
use std::marker::PhantomData;

use eqn_algebra::field::Field;
use eqn_algebra::ring::RingElem;
use eqn_core::set::Set;

use crate::{Monomial, Polynomial};

mod fglm;

// ================================================================================
// Monomial orders
// ================================================================================

/// A monomial order: a total order on monomials in which `1` is least and
/// that multiplication preserves, `a \le b \implies ac \le bc`. Symbols are
/// compared in their own order, the least symbol being the greatest
/// variable.
pub trait MonomialOrder {
    /// How `a` compares with `b`.
    fn compare<D: Set>(a: &Monomial<D>, b: &Monomial<D>) -> Ordering;
}

/// The lexicographic order: the exponents of the greatest variable decide,
/// then those of the next. A Groebner basis in it eliminates variables.
pub struct Lex;

impl MonomialOrder for Lex {
    fn compare<D: Set>(a: &Monomial<D>, b: &Monomial<D>) -> Ordering {
        a.lex_cmp(b)
    }
}

/// The degree reverse lexicographic order: the total degree decides, and
/// among monomials of one degree the greater is the one with the smaller
/// exponent in the least variable where they differ.
pub struct DegRevLex;

impl MonomialOrder for DegRevLex {
    fn compare<D: Set>(a: &Monomial<D>, b: &Monomial<D>) -> Ordering {
        let symbols: BTreeSet<_> = a.0.keys().chain(b.0.keys()).collect();
        a.total_degree().cmp(&b.total_degree()).then_with(|| {
            symbols
                .into_iter()
                .rev()
                .map(|s| b.exponent(s).cmp(&a.exponent(s)))
                .find(|ordering| ordering.is_ne())
                .unwrap_or(Ordering::Equal)
        })
    }
}

impl<D: Set> Monomial<D> {
    /// The sum of the exponents.
    fn total_degree(&self) -> usize {
        self.0.values().map(|e| e.get()).sum()
    }

    /// The least common multiple.
    fn lcm(&self, other: &Self) -> Self {
        let mut lcm = self.0.clone();
        for (s, &e) in &other.0 {
            lcm.entry(s.clone())
                .and_modify(|exponent| *exponent = e.max(*exponent))
                .or_insert(e);
        }
        Self(lcm)
    }
}

// ================================================================================
// Division by several polynomials
// ================================================================================

impl<F: Field> Polynomial<F> {
    /// The term `coefficient \cdot monomial`.
    fn term(monomial: Monomial<F::Domain>, coefficient: RingElem<F>) -> Self {
        [(monomial, coefficient)].into_iter().collect()
    }

    /// The leading monomial in the order `O` and its coefficient, or
    /// `None` for the zero polynomial.
    fn leading_term_in<O: MonomialOrder>(&self) -> Option<(Monomial<F::Domain>, RingElem<F>)> {
        self.clone()
            .into_terms()
            .filter(|(_, coefficient)| *coefficient != F::zero())
            .max_by(|(m, _), (n, _)| O::compare(m, n))
    }

    /// The scalar multiple with leading coefficient one; zero stays zero.
    fn monic<O: MonomialOrder>(self) -> Self {
        match self.leading_term_in::<O>() {
            Some((_, lead)) => Self::constant(F::invert(lead)) * self,
            None => self,
        }
    }

    /// A remainder of `self` on division by `divisors`: a polynomial
    /// congruent to `self` modulo the ideal they generate, none of whose
    /// monomials is divisible by a leading monomial of a divisor.
    fn remainder<O: MonomialOrder>(self, divisors: &[Self]) -> Self {
        let leading: Vec<_> = divisors
            .iter()
            .filter_map(|divisor| Some((divisor, divisor.leading_term_in::<O>()?)))
            .collect();
        let (mut rest, mut remainder) = (self, Self::zero());
        while let Some((monomial, coefficient)) = rest.leading_term_in::<O>() {
            let step = leading.iter().find_map(|(divisor, (m, c))| {
                let quotient = monomial.checked_div(m)?;
                let scale = F::multiply(coefficient.clone(), F::invert(c.clone()));
                Some(Self::term(quotient, scale) * (*divisor).clone())
            });
            match step {
                Some(multiple) => rest = rest + -multiple,
                None => {
                    let term = Self::term(monomial, coefficient);
                    rest = rest + -term.clone();
                    remainder = remainder + term;
                }
            }
        }
        remainder
    }

    /// The S-polynomial of `self` and `other`, both nonzero: the
    /// combination that cancels their leading terms at the least common
    /// multiple of their leading monomials.
    fn s_polynomial<O: MonomialOrder>(&self, other: &Self) -> Self {
        let (m, a) = self.leading_term_in::<O>().expect("a nonzero polynomial");
        let (n, b) = other.leading_term_in::<O>().expect("a nonzero polynomial");
        let lcm = m.lcm(&n);
        let left = lcm.checked_div(&m).expect("a monomial divides an lcm");
        let right = lcm.checked_div(&n).expect("a monomial divides an lcm");
        Self::term(left, F::invert(a)) * self.clone()
            + -(Self::term(right, F::invert(b)) * other.clone())
    }
}

// ================================================================================
// Ideals
// ================================================================================

/// The ideals of `F[x_1, ..., x_n]` over a field `F`. An ideal is held by
/// its reduced Groebner basis in the monomial order `O`, which is unique,
/// so equality of values is equality of ideals.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq)]
pub struct PolynomialIdeal<F: Field, O: MonomialOrder> {
    basis: Vec<Polynomial<F>>,
    #[derive_where(skip)]
    _order: PhantomData<O>,
}

/// The reduced basis between angle brackets, `<x^2 - y, y^2 - 1>`, and
/// `<0>` for the zero ideal.
impl<F: Field, O: MonomialOrder> fmt::Display for PolynomialIdeal<F, O>
where
    RingElem<F>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let basis: Vec<String> = self.basis.iter().map(Polynomial::to_string).collect();
        if basis.is_empty() {
            f.write_str("<0>")
        } else {
            write!(f, "<{}>", basis.join(", "))
        }
    }
}

impl<F: Field, O: MonomialOrder> PolynomialIdeal<F, O> {
    /// The ideal generated by `generators`.
    pub fn generated_by(generators: impl IntoIterator<Item = Polynomial<F>>) -> Self {
        let basis = generators
            .into_iter()
            .filter(|generator| *generator != Polynomial::zero())
            .collect();
        Self {
            basis: Self::reduced(Self::completed(basis)),
            _order: PhantomData,
        }
    }

    /// The reduced Groebner basis: its leading monomials generate the
    /// leading monomials of the ideal, each element is monic, and no
    /// monomial of one is divisible by the leading monomial of another.
    /// The elements come in increasing order of their leading monomials.
    pub fn basis(&self) -> &[Polynomial<F>] {
        &self.basis
    }

    /// The normal form of `polynomial` modulo the ideal: the one
    /// polynomial congruent to it none of whose monomials is a leading
    /// monomial of the ideal. Two polynomials are congruent exactly when
    /// their normal forms are equal.
    pub fn reduce(&self, polynomial: Polynomial<F>) -> Polynomial<F> {
        polynomial.remainder::<O>(&self.basis)
    }

    /// Whether `polynomial` lies in the ideal.
    pub fn contains(&self, polynomial: Polynomial<F>) -> bool {
        self.reduce(polynomial) == Polynomial::zero()
    }

    /// Whether the ideal is strictly smaller than the ring. Over an
    /// algebraically closed field, that is whether its generators have a
    /// common zero.
    pub fn is_proper(&self) -> bool {
        !self.contains(Polynomial::one())
    }

    fn leading_monomial(polynomial: &Polynomial<F>) -> Monomial<F::Domain> {
        polynomial
            .leading_term_in::<O>()
            .expect("a basis holds no zero polynomial")
            .0
    }

    /// Buchberger's algorithm: adjoins the nonzero remainders of
    /// S-polynomials until every S-polynomial has remainder zero.
    fn completed(mut basis: Vec<Polynomial<F>>) -> Vec<Polynomial<F>> {
        let mut leading: Vec<_> = basis.iter().map(Self::leading_monomial).collect();
        let mut pending: BTreeSet<(usize, usize)> = (0..basis.len())
            .flat_map(|j| (0..j).map(move |i| (i, j)))
            .collect();
        let pair = |i: usize, j: usize| (i.min(j), i.max(j));

        while let Some(&(i, j)) = pending.iter().min_by(|&&(a, b), &&(c, d)| {
            O::compare(&leading[a].lcm(&leading[b]), &leading[c].lcm(&leading[d]))
        }) {
            pending.remove(&(i, j));
            let lcm = leading[i].lcm(&leading[j]);
            // NOTE: Buchberger's criteria. Coprime leading monomials give
            // an S-polynomial with remainder zero, and so does a pair whose
            // lcm is divisible by a third leading monomial once both pairs
            // with that third element have been treated.
            let coprime = lcm == leading[i].clone() * leading[j].clone();
            let chained = (0..basis.len()).any(|k| {
                k != i
                    && k != j
                    && lcm.checked_div(&leading[k]).is_some()
                    && !pending.contains(&pair(i, k))
                    && !pending.contains(&pair(j, k))
            });
            if coprime || chained {
                continue;
            }
            let remainder = basis[i].s_polynomial::<O>(&basis[j]).remainder::<O>(&basis);
            if remainder != Polynomial::zero() {
                pending.extend((0..basis.len()).map(|k| (k, basis.len())));
                leading.push(Self::leading_monomial(&remainder));
                basis.push(remainder);
            }
        }
        basis
    }

    /// The reduced Groebner basis of the ideal a Groebner basis generates.
    fn reduced(basis: Vec<Polynomial<F>>) -> Vec<Polynomial<F>> {
        let leading: Vec<_> = basis.iter().map(Self::leading_monomial).collect();
        // NOTE: an element whose leading monomial is divisible by another's
        // is redundant; of two with the same leading monomial the first
        // stays.
        let mut minimal: Vec<_> = basis
            .into_iter()
            .enumerate()
            .filter(|(i, _)| {
                !leading.iter().enumerate().any(|(k, m)| {
                    k != *i && leading[*i].checked_div(m).is_some() && (*m != leading[*i] || k < *i)
                })
            })
            .map(|(_, polynomial)| polynomial)
            .collect::<Vec<_>>();
        for i in 0..minimal.len() {
            let mut others = minimal.clone();
            let own = others.remove(i);
            minimal[i] = own.remainder::<O>(&others).monic::<O>();
        }
        minimal.sort_by(|a, b| O::compare(&Self::leading_monomial(a), &Self::leading_monomial(b)));
        minimal
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::number::{QAdd, QMul};
    use eqn_algebra::ring::RingExpr;

    use super::*;

    type Rationals = (QAdd, QMul);
    type P = Polynomial<Rationals>;

    fn poly(src: &str) -> P {
        src.parse::<RingExpr<Rationals>>().unwrap().into()
    }

    fn ideal<O: MonomialOrder>(generators: &[&str]) -> PolynomialIdeal<Rationals, O> {
        PolynomialIdeal::generated_by(generators.iter().copied().map(poly))
    }

    fn monomial(src: &str) -> Monomial<<Rationals as eqn_algebra::ring::SemiRing>::Domain> {
        poly(src).leading_term_in::<Lex>().unwrap().0
    }

    const CYCLIC_3: [&str; 3] = ["x + y + z", "x*y + y*z + z*x", "x*y*z - 1"];
    const SAMPLES: [&str; 6] = ["1", "x", "y^2", "x*z", "x^2*y", "y*z^3"];

    fn assert_is_a_monomial_order<O: MonomialOrder>() {
        for a in SAMPLES.map(monomial) {
            assert_ne!(O::compare(&Monomial::ONE, &a), Ordering::Greater);
            for b in SAMPLES.map(monomial) {
                assert_eq!(O::compare(&a, &b), O::compare(&b, &a).reverse());
                for c in SAMPLES.map(monomial) {
                    assert_eq!(
                        O::compare(&a, &b),
                        O::compare(&(a.clone() * c.clone()), &(b.clone() * c))
                    );
                }
            }
        }
    }

    #[test]
    fn an_ideal_prints_as_its_reduced_basis() {
        assert_eq!(
            ideal::<Lex>(&CYCLIC_3).to_string(),
            "<z^3 - 1, y^2 + y*z + z^2, x + y + z>"
        );
        assert_eq!(
            ideal::<DegRevLex>(&["x^2 - y", "x*y - 1"]).to_string(),
            "<y^2 - x, x*y - 1, x^2 - y>"
        );
        assert_eq!(ideal::<Lex>(&["x", "x + 1"]).to_string(), "<1>");
        assert_eq!(ideal::<Lex>(&[]).to_string(), "<0>");
    }

    #[test]
    fn lex_and_degrevlex_are_monomial_orders() {
        assert_is_a_monomial_order::<Lex>();
        assert_is_a_monomial_order::<DegRevLex>();
    }

    #[test]
    fn the_two_orders_disagree_on_monomials_of_one_degree() {
        let (xz, yy) = (monomial("x*z"), monomial("y^2"));
        assert_eq!(Lex::compare(&xz, &yy), Ordering::Greater);
        assert_eq!(DegRevLex::compare(&xz, &yy), Ordering::Less);
    }

    #[test]
    fn the_circle_of_radius_root_two_meets_the_diagonal_where_y_squared_is_one() {
        assert_eq!(
            ideal::<Lex>(&["x^2 + y^2 - 2", "x - y"]).basis(),
            [poly("y^2 - 1"), poly("x - y")]
        );
    }

    fn assert_every_s_polynomial_reduces_to_zero<O: MonomialOrder>(generators: &[&str]) {
        let ideal = ideal::<O>(generators);
        for f in ideal.basis() {
            for g in ideal.basis() {
                assert!(ideal.contains(f.s_polynomial::<O>(g)));
            }
        }
    }

    #[test]
    fn s_polynomials_of_a_basis_reduce_to_zero() {
        for generators in [
            &CYCLIC_3[..],
            &["x^2 + y^2 - 1", "x - y"],
            &["x^2*y - 1", "x*y^2 - x"],
            &["x^3 - 2*x*y", "x^2*y - 2*y^2 + x"],
        ] {
            assert_every_s_polynomial_reduces_to_zero::<Lex>(generators);
            assert_every_s_polynomial_reduces_to_zero::<DegRevLex>(generators);
        }
    }

    #[test]
    fn an_ideal_contains_its_generators_and_their_combinations() {
        let ideal = ideal::<DegRevLex>(&CYCLIC_3);
        for generator in CYCLIC_3 {
            assert!(ideal.contains(poly(generator)));
        }
        assert!(
            ideal.contains(
                poly("x^2 - y") * poly(CYCLIC_3[0]) + poly("z^3 + 7") * poly(CYCLIC_3[2])
            )
        );
        assert!(!ideal.contains(poly("x")));
        assert!(ideal.is_proper());
    }

    #[test]
    fn the_ideal_does_not_depend_on_how_it_is_generated() {
        let expected = ideal::<Lex>(&CYCLIC_3);
        assert_eq!(
            ideal::<Lex>(&[CYCLIC_3[2], CYCLIC_3[0], CYCLIC_3[1]]),
            expected
        );
        assert_eq!(
            ideal::<Lex>(&[
                CYCLIC_3[0],
                CYCLIC_3[1],
                CYCLIC_3[2],
                "(x + y + z)*(x - 3) + 2*(x*y*z - 1)",
                "0",
            ]),
            expected
        );
        assert_eq!(
            PolynomialIdeal::<Rationals, Lex>::generated_by(expected.basis().iter().cloned()),
            expected
        );
    }

    #[test]
    fn polynomials_without_a_common_zero_generate_the_whole_ring() {
        let ideal = ideal::<Lex>(&["x*y - 1", "x", "y^2 + 3"]);
        assert_eq!(ideal.basis(), [poly("1")]);
        assert!(!ideal.is_proper());
    }

    #[test]
    fn the_zero_ideal_contains_only_zero() {
        let ideal = ideal::<Lex>(&[]);
        assert!(ideal.contains(poly("0")));
        assert!(!ideal.contains(poly("x")));
        assert_eq!(ideal.reduce(poly("x^2 + 1")), poly("x^2 + 1"));
    }

    #[test]
    fn reduction_is_a_congruence_for_both_ring_operations() {
        let ideal = ideal::<DegRevLex>(&CYCLIC_3);
        let samples = ["x^3 + y", "x*y*z + z^2", "y^4 - x*z", "7", "x + y + z + 1"].map(poly);
        for a in &samples {
            assert_eq!(
                ideal.reduce(ideal.reduce(a.clone())),
                ideal.reduce(a.clone())
            );
            for b in &samples {
                assert_eq!(
                    ideal.reduce(a.clone() + b.clone()),
                    ideal.reduce(ideal.reduce(a.clone()) + ideal.reduce(b.clone()))
                );
                assert_eq!(
                    ideal.reduce(a.clone() * b.clone()),
                    ideal.reduce(ideal.reduce(a.clone()) * ideal.reduce(b.clone()))
                );
            }
        }
    }

    #[test]
    fn a_lex_basis_eliminates_all_but_the_least_variable() {
        let ideal = ideal::<Lex>(&CYCLIC_3);
        let z = eqn_core::symbol::Symbol::new("z");
        assert!(
            ideal
                .basis()
                .iter()
                .any(|g| g.symbols() == BTreeSet::from([z.clone()]))
        );
    }

    #[test]
    fn a_basis_vanishes_at_the_common_zeros_of_the_generators() {
        let generators = ["x*y - 2", "x - y + 1"];
        for point in [["x - 1", "y - 2"], ["x + 2", "y + 1"]] {
            let at_point = ideal::<Lex>(&point);
            for g in ideal::<Lex>(&generators).basis() {
                assert!(at_point.contains(g.clone()));
            }
            for g in ideal::<DegRevLex>(&generators).basis() {
                assert!(at_point.contains(g.clone()));
            }
        }
    }
}
