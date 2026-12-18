//! Change of monomial order for an ideal whose quotient algebra has finite
//! dimension over the field, by the linear algebra of Faugere, Gianni,
//! Lazard and Mora in place of a second run of Buchberger's algorithm.

use std::collections::{BTreeMap, BTreeSet};
use std::marker::PhantomData;

use eqn_algebra::field::Field;
use eqn_algebra::ring::RingElem;
use eqn_core::symbol::Symbol;

use super::{MonomialOrder, PolynomialIdeal};
use crate::{Monomial, Polynomial};

impl<F: Field> Polynomial<F> {
    /// The coefficient of `monomial`, zero when it does not occur.
    fn coefficient_at(&self, monomial: &Monomial<F::Domain>) -> RingElem<F> {
        if monomial.is_one() {
            return self.constant.clone();
        }
        self.terms.get(monomial).cloned().unwrap_or_else(F::zero)
    }

    /// `self - scalar \cdot other`.
    fn minus_multiple(self, scalar: &RingElem<F>, other: &Self) -> Self {
        self + -(Self::constant(scalar.clone()) * other.clone())
    }
}

/// A linear relation in the quotient algebra `F[x_1, ..., x_n] / I`:
/// `witness` is a combination of monomials whose normal form modulo `I` is
/// `image`, scaled so that the coefficient of `pivot` in `image` is one.
struct Relation<F: Field> {
    pivot: Monomial<F::Domain>,
    image: Polynomial<F>,
    witness: Polynomial<F>,
}

impl<F: Field, O: MonomialOrder> PolynomialIdeal<F, O> {
    /// The symbols that occur in the basis.
    fn symbols(&self) -> BTreeSet<Symbol<F::Domain>> {
        self.basis.iter().flat_map(Polynomial::symbols).collect()
    }

    /// Whether `monomial` is a leading monomial of the ideal.
    fn leads(&self, monomial: &Monomial<F::Domain>) -> bool {
        self.basis
            .iter()
            .any(|g| monomial.checked_div(&Self::leading_monomial(g)).is_some())
    }

    /// The standard monomials of the ideal `I` in `F[x_1, ..., x_n]`, with
    /// `x_1, ..., x_n` the symbols that occur in the basis: the monomials
    /// in them that are no leading monomial of `I`, in increasing order.
    /// Their classes are a basis of `F[x_1, ..., x_n] / I` as a vector
    /// space over `F`. They are finitely many exactly when `I` has finitely
    /// many zeros in the `x_i` over the algebraic closure of `F`, and then
    /// their number is the number of those zeros counted with multiplicity.
    /// `None` when they are infinitely many.
    pub fn standard_monomials(&self) -> Option<Vec<Monomial<F::Domain>>> {
        let symbols = self.symbols();
        // NOTE: the standard monomials are finitely many exactly when a
        // power of every variable is a leading monomial.
        let bounded = symbols.iter().all(|s| {
            self.basis
                .iter()
                .any(|g| Self::leading_monomial(g).0.keys().eq([s]))
        });
        if !bounded {
            return None;
        }

        let mut standard = BTreeSet::new();
        let mut frontier = vec![Monomial::ONE];
        while let Some(monomial) = frontier.pop() {
            if self.leads(&monomial) || !standard.insert(monomial.clone()) {
                continue;
            }
            frontier.extend(
                symbols
                    .iter()
                    .map(|s| monomial.clone() * Monomial::from(s.clone())),
            );
        }
        let mut standard: Vec<_> = standard.into_iter().collect();
        standard.sort_by(O::compare);
        Some(standard)
    }

    /// The same ideal, held by its reduced Groebner basis in the order
    /// `P`.
    pub fn in_order<P: MonomialOrder>(&self) -> PolynomialIdeal<F, P> {
        match self.standard_monomials() {
            Some(_) => PolynomialIdeal {
                basis: self.converted::<P>(),
                _order: PhantomData,
            },
            None => PolynomialIdeal::generated_by(self.basis.iter().cloned()),
        }
    }

    /// The reduced Groebner basis in the order `P` of an ideal with
    /// finitely many standard monomials.
    ///
    /// The monomials are visited in increasing order of `P`, and the normal
    /// form of each is compared with those of the smaller monomials that
    /// were found independent modulo the ideal. A monomial whose normal
    /// form depends on theirs is the leading monomial of a basis element,
    /// which is the dependence itself; an independent one is a standard
    /// monomial of `P`, and its multiples by the variables are visited
    /// later.
    fn converted<P: MonomialOrder>(&self) -> Vec<Polynomial<F>> {
        let symbols = self.symbols();
        let mut basis = Vec::new();
        let mut leading: Vec<Monomial<F::Domain>> = Vec::new();
        // NOTE: an echelon form. Each image vanishes at the pivots of the
        // relations before it, so one pass in order clears every pivot.
        let mut independent: Vec<Relation<F>> = Vec::new();
        let mut pending = BTreeMap::from([(Monomial::ONE, self.reduce(Polynomial::one()))]);

        while let Some(monomial) = pending.keys().min_by(|a, b| P::compare(a, b)).cloned() {
            let normal_form = pending.remove(&monomial).expect("a pending monomial");
            if leading.iter().any(|m| monomial.checked_div(m).is_some()) {
                continue;
            }
            let mut image = normal_form.clone();
            let mut witness = Polynomial::term(monomial.clone(), F::one());
            for relation in &independent {
                let coefficient = image.coefficient_at(&relation.pivot);
                if coefficient != F::zero() {
                    image = image.minus_multiple(&coefficient, &relation.image);
                    witness = witness.minus_multiple(&coefficient, &relation.witness);
                }
            }
            match image.leading_term_in::<O>() {
                None => {
                    leading.push(monomial);
                    basis.push(witness);
                }
                Some((pivot, lead)) => {
                    let scale = Polynomial::constant(F::invert(lead));
                    independent.push(Relation {
                        pivot,
                        image: scale.clone() * image,
                        witness: scale * witness,
                    });
                    for s in &symbols {
                        pending
                            .entry(monomial.clone() * Monomial::from(s.clone()))
                            .or_insert_with(|| {
                                self.reduce(Polynomial::from(s.clone()) * normal_form.clone())
                            });
                    }
                }
            }
        }
        basis
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::field::PrimeField;
    use eqn_algebra::number::{QAdd, QMul};
    use eqn_algebra::ring::{CommutativeRing, RingExpr, SemiRing};
    use eqn_parser::FromLiteral;

    use super::*;
    use crate::groebner::{DegRevLex, Lex};

    type Rationals = (QAdd, QMul);
    type F5 = PrimeField<5>;

    fn poly<R>(src: &str) -> Polynomial<R>
    where
        R: CommutativeRing,
        RingElem<R>: FromLiteral,
    {
        src.parse::<RingExpr<R>>().unwrap().into()
    }

    fn ideal<F, O>(generators: &[&str]) -> PolynomialIdeal<F, O>
    where
        F: Field,
        RingElem<F>: FromLiteral,
        O: MonomialOrder,
    {
        PolynomialIdeal::generated_by(generators.iter().copied().map(poly))
    }

    const CYCLIC_3: [&str; 3] = ["x + y + z", "x*y + y*z + z*x", "x*y*z - 1"];
    const KATSURA_2: [&str; 3] = [
        "x + 2*y + 2*z - 1",
        "x^2 + 2*y^2 + 2*z^2 - x",
        "2*x*y + 2*y*z - y",
    ];
    const FINITE: [&[&str]; 8] = [
        &CYCLIC_3,
        &KATSURA_2,
        &["x^2 + y^2 - 2", "x - y"],
        &["x^2*y - 1", "x*y^2 - x"],
        &["x^2 + y + z - 1", "x + y^2 + z - 1", "x + y + z^2 - 1"],
        &["x^3", "x*y", "y^2 - x^2"],
        &["x*y - 1", "x", "y^2 + 3"],
        &["y^2 - 4"],
    ];
    const INFINITE: [&[&str]; 4] = [
        &[],
        &["x^2 + y^2 - 1"],
        &["x*z - y^2", "x^3 - z^2"],
        &["x^2 - 1", "(x - 1)*y"],
    ];

    fn assert_changing_the_order_gives_the_basis_in_that_order<F>(generators: &[&str])
    where
        F: Field,
        RingElem<F>: FromLiteral,
    {
        assert_eq!(
            ideal::<F, DegRevLex>(generators).in_order::<Lex>(),
            ideal::<F, Lex>(generators),
            "{generators:?}"
        );
        assert_eq!(
            ideal::<F, Lex>(generators).in_order::<DegRevLex>(),
            ideal::<F, DegRevLex>(generators),
            "{generators:?}"
        );
    }

    #[test]
    fn changing_the_order_gives_the_basis_buchberger_computes_in_that_order() {
        for generators in FINITE.into_iter().chain(INFINITE) {
            assert_changing_the_order_gives_the_basis_in_that_order::<Rationals>(generators);
            assert_changing_the_order_gives_the_basis_in_that_order::<F5>(generators);
        }
    }

    #[test]
    fn changing_to_the_same_order_changes_nothing() {
        for generators in FINITE.into_iter().chain(INFINITE) {
            let ideal = ideal::<Rationals, DegRevLex>(generators);
            assert_eq!(ideal.in_order::<DegRevLex>(), ideal, "{generators:?}");
        }
    }

    #[test]
    fn standard_monomials_are_their_own_normal_forms_and_no_other_monomial_is() {
        for generators in FINITE {
            let ideal = ideal::<Rationals, DegRevLex>(generators);
            let standard = ideal.standard_monomials().unwrap();
            let symbols = ideal.symbols();
            for monomial in &standard {
                let class = Polynomial::term(monomial.clone(), Rationals::one());
                assert_eq!(ideal.reduce(class.clone()), class);
                for s in &symbols {
                    let next = monomial.clone() * Monomial::from(s.clone());
                    let class = Polynomial::term(next.clone(), Rationals::one());
                    assert_eq!(
                        ideal.reduce(class.clone()) == class,
                        standard.contains(&next)
                    );
                }
            }
        }
    }

    #[test]
    fn the_number_of_standard_monomials_does_not_depend_on_the_order() {
        for generators in FINITE {
            assert_eq!(
                ideal::<Rationals, Lex>(generators)
                    .standard_monomials()
                    .map(|standard| standard.len()),
                ideal::<Rationals, DegRevLex>(generators)
                    .standard_monomials()
                    .map(|standard| standard.len()),
                "{generators:?}"
            );
        }
    }

    #[test]
    fn the_cyclic_system_in_three_variables_has_six_zeros_with_multiplicity() {
        let standard = ideal::<Rationals, DegRevLex>(&CYCLIC_3).standard_monomials();
        assert_eq!(standard.map(|standard| standard.len()), Some(6));
    }

    #[test]
    fn a_double_point_counts_twice() {
        let standard = ideal::<Rationals, Lex>(&["y - x^2", "y"]).standard_monomials();
        assert_eq!(standard.map(|standard| standard.len()), Some(2));
    }

    #[test]
    fn the_whole_ring_has_no_standard_monomial() {
        let standard = ideal::<Rationals, Lex>(&["x*y - 1", "x", "y^2 + 3"]).standard_monomials();
        assert_eq!(standard, Some(Vec::new()));
    }

    #[test]
    fn a_curve_has_infinitely_many_standard_monomials() {
        for generators in &INFINITE[1..] {
            assert_eq!(
                ideal::<Rationals, DegRevLex>(generators).standard_monomials(),
                None,
                "{generators:?}"
            );
        }
    }
}
