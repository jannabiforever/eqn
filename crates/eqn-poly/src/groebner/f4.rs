//! Completion of a generating set to a Groebner basis by Faugere's F4: the
//! S-polynomials of one step are reduced together, as the rows of one
//! matrix, by Gaussian elimination.
//!
//! A step of Buchberger's algorithm divides one S-polynomial by the basis.
//! Each division step subtracts a monomial multiple of a basis element, so
//! the whole division is a row reduction in the vector space spanned by the
//! monomials, written one subtraction at a time. F4 names the rows in
//! advance. It lists the monomial multiples of basis elements that the
//! divisions of a batch of S-polynomials can ask for, and then reduces the
//! batch against all of them at once. A row whose leading monomial no
//! listed row had is a new basis element.

use std::cell::OnceCell;
use std::cmp::{Ordering, Reverse};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::marker::PhantomData;
use std::num::NonZeroUsize;
use std::rc::Rc;

use eqn_algebra::field::Field;
use eqn_algebra::ring::RingElem;
use eqn_core::set::Set;
use eqn_core::symbol::Symbol;

use super::MonomialOrder;
use crate::{Monomial, Polynomial};

// ================================================================================
// Monomials by position
// ================================================================================

/// The monomials in a fixed list of symbols that a computation has met,
/// each held once, so a monomial is named by its position and two
/// positions are equal exactly when the monomials are.
struct MonomialIndex<D: Set> {
    symbols: Vec<Symbol<D>>,
    exponents: Vec<Rc<[usize]>>,
    degrees: Vec<usize>,
    monomials: Vec<OnceCell<Monomial<D>>>,
    positions: HashMap<Rc<[usize]>, usize>,
}

impl<D: Set> MonomialIndex<D> {
    fn new(symbols: BTreeSet<Symbol<D>>) -> Self {
        Self {
            symbols: symbols.into_iter().collect(),
            exponents: Vec::new(),
            degrees: Vec::new(),
            monomials: Vec::new(),
            positions: HashMap::new(),
        }
    }

    /// The position of the monomial with the given exponents of the
    /// symbols, in their order.
    fn position(&mut self, exponents: &[usize]) -> usize {
        if let Some(&position) = self.positions.get(exponents) {
            return position;
        }
        let position = self.exponents.len();
        let exponents: Rc<[usize]> = exponents.into();
        self.degrees.push(exponents.iter().sum());
        self.exponents.push(Rc::clone(&exponents));
        self.monomials.push(OnceCell::new());
        self.positions.insert(exponents, position);
        position
    }

    fn position_of(&mut self, monomial: &Monomial<D>) -> usize {
        let exponents: Vec<_> = self.symbols.iter().map(|s| monomial.exponent(s)).collect();
        self.position(&exponents)
    }

    fn monomial(&self, position: usize) -> &Monomial<D> {
        self.monomials[position].get_or_init(|| {
            Monomial(
                self.symbols
                    .iter()
                    .zip(self.exponents[position].iter())
                    .filter_map(|(s, &e)| Some((s.clone(), NonZeroUsize::new(e)?)))
                    .collect(),
            )
        })
    }

    fn degree(&self, position: usize) -> usize {
        self.degrees[position]
    }

    fn divides(&self, divisor: usize, monomial: usize) -> bool {
        self.exponents[divisor]
            .iter()
            .zip(self.exponents[monomial].iter())
            .all(|(d, m)| d <= m)
    }

    fn coprime(&self, a: usize, b: usize) -> bool {
        self.exponents[a]
            .iter()
            .zip(self.exponents[b].iter())
            .all(|(&x, &y)| x == 0 || y == 0)
    }

    /// # Panics
    ///
    /// Panics if an exponent of the product overflows `usize`.
    fn product(&mut self, a: usize, b: usize) -> usize {
        let exponents: Vec<_> = self.exponents[a]
            .iter()
            .zip(self.exponents[b].iter())
            .map(|(&x, &y)| x.checked_add(y).expect("exponent overflow"))
            .collect();
        self.position(&exponents)
    }

    /// `monomial / divisor`, for a divisor that divides it.
    fn quotient(&mut self, monomial: usize, divisor: usize) -> usize {
        let exponents: Vec<_> = self.exponents[monomial]
            .iter()
            .zip(self.exponents[divisor].iter())
            .map(|(&m, &d)| m - d)
            .collect();
        self.position(&exponents)
    }

    fn lcm(&mut self, a: usize, b: usize) -> usize {
        let exponents: Vec<_> = self.exponents[a]
            .iter()
            .zip(self.exponents[b].iter())
            .map(|(&x, &y)| x.max(y))
            .collect();
        self.position(&exponents)
    }
}

// ================================================================================
// Basis elements, critical pairs and rows
// ================================================================================

/// A nonzero polynomial with leading coefficient one, as its monomials from
/// the greatest down and their coefficients.
struct Element<F: Field> {
    monomials: Rc<[usize]>,
    coefficients: Rc<[RingElem<F>]>,
    /// Whether no later element's leading monomial divides this one's.
    active: bool,
}

impl<F: Field> Element<F> {
    fn lead(&self) -> usize {
        self.monomials[0]
    }
}

/// A pair of basis elements whose S-polynomial is still to be reduced.
struct CriticalPair {
    first: usize,
    second: usize,
    lcm: usize,
}

/// A row of the matrix of one step: a monomial multiple of a basis element
/// or a combination of such, as its nonzero columns from the left and
/// their entries. The leftmost column belongs to the greatest monomial.
struct Row<F: Field> {
    columns: Vec<usize>,
    coefficients: Rc<[RingElem<F>]>,
}

/// The rows of one step, in echelon form: a column has at most one row
/// that leads with it.
struct Echelon<F: Field> {
    rows: Vec<Row<F>>,
    /// The row that leads with each column.
    pivots: Vec<Option<usize>>,
    /// The entries of the row being reduced, by column; `None` is zero.
    dense: Vec<Option<RingElem<F>>>,
}

impl<F: Field> Echelon<F> {
    fn new(width: usize) -> Self {
        Self {
            rows: Vec::new(),
            pivots: vec![None; width],
            dense: vec![None; width],
        }
    }

    /// Adjoins a row with leading entry one whose leading column has no
    /// pivot yet.
    fn adjoin(&mut self, row: Row<F>) {
        self.pivots[row.columns[0]] = Some(self.rows.len());
        self.rows.push(row);
    }

    /// `row` minus the combination of the pivot rows that clears every
    /// pivot column right of `from`, scaled to leading entry one; `None`
    /// when nothing is left.
    fn reduced(&mut self, row: &Row<F>, from: usize) -> Option<Row<F>> {
        let first = row.columns[0];
        for (&column, coefficient) in row.columns.iter().zip(row.coefficients.iter()) {
            self.dense[column] = Some(coefficient.clone());
        }
        let mut columns = Vec::new();
        let mut coefficients = Vec::new();
        for column in first..self.dense.len() {
            let Some(entry) = self.dense[column].take() else {
                continue;
            };
            let pivot = self.pivots[column].filter(|_| column >= from);
            let Some(pivot) = pivot.map(|p| &self.rows[p]) else {
                columns.push(column);
                coefficients.push(entry);
                continue;
            };
            let scale = F::negate(entry);
            let tail = pivot.columns.iter().zip(pivot.coefficients.iter()).skip(1);
            for (&target, coefficient) in tail {
                let change = F::multiply(scale.clone(), coefficient.clone());
                let value = match self.dense[target].take() {
                    Some(value) => F::add(value, change),
                    None => change,
                };
                self.dense[target] = (value != F::zero()).then_some(value);
            }
        }
        let lead = coefficients.first()?.clone();
        if lead != F::one() {
            let inverse = F::invert(lead);
            for coefficient in &mut coefficients {
                *coefficient = F::multiply(inverse.clone(), coefficient.clone());
            }
        }
        Some(Row {
            columns,
            coefficients: coefficients.into(),
        })
    }
}

// ================================================================================
// Completion
// ================================================================================

/// A generating set on its way to a Groebner basis in the order `O`: the
/// elements found so far and the critical pairs not yet shown to reduce to
/// zero.
pub(super) struct Completion<F: Field, O: MonomialOrder> {
    index: MonomialIndex<F::Domain>,
    elements: Vec<Element<F>>,
    pairs: Vec<CriticalPair>,
    /// Whether, of the monomials compared so far, none was above one of
    /// greater degree.
    graded: bool,
    _order: PhantomData<O>,
}

impl<F: Field, O: MonomialOrder> Completion<F, O> {
    /// The reduced Groebner basis of the ideal that `generators`, none of
    /// them zero, generate, in increasing order of leading monomials.
    pub(super) fn reduced_basis(generators: Vec<Polynomial<F>>) -> Vec<Polynomial<F>> {
        let symbols = generators.iter().flat_map(Polynomial::symbols).collect();
        let mut completion = Self {
            index: MonomialIndex::new(symbols),
            elements: Vec::new(),
            pairs: Vec::new(),
            graded: true,
            _order: PhantomData,
        };
        let mut generators: Vec<_> = generators
            .into_iter()
            .map(|generator| completion.element(generator))
            .collect();
        generators.sort_by(|a, b| completion.compare(a.lead(), b.lead()));
        for generator in generators {
            completion.adjoin(generator);
        }
        while !completion.pairs.is_empty() {
            completion.step();
        }
        completion.reduced()
    }

    fn compare(&self, a: usize, b: usize) -> Ordering {
        O::compare(self.index.monomial(a), self.index.monomial(b))
    }

    /// Records whether `monomials`, from the greatest down, are also in
    /// order of degree.
    fn observe(&mut self, monomials: impl IntoIterator<Item = usize>) {
        let degrees: Vec<_> = monomials
            .into_iter()
            .map(|monomial| self.index.degree(monomial))
            .collect();
        self.graded &= degrees.is_sorted_by(|a, b| a >= b);
    }

    /// `polynomial`, nonzero, scaled to leading coefficient one.
    fn element(&mut self, polynomial: Polynomial<F>) -> Element<F> {
        let mut terms: Vec<_> = polynomial
            .into_terms()
            .filter(|(_, coefficient)| *coefficient != F::zero())
            .map(|(monomial, coefficient)| (self.index.position_of(&monomial), coefficient))
            .collect();
        terms.sort_by(|(a, _), (b, _)| self.compare(*b, *a));
        self.observe(terms.iter().map(|(monomial, _)| *monomial));
        let inverse = F::invert(terms[0].1.clone());
        Element {
            monomials: terms.iter().map(|(monomial, _)| *monomial).collect(),
            coefficients: terms
                .into_iter()
                .map(|(_, coefficient)| F::multiply(inverse.clone(), coefficient))
                .collect(),
            active: true,
        }
    }

    fn polynomial(&self, element: &Element<F>) -> Polynomial<F> {
        element
            .monomials
            .iter()
            .zip(element.coefficients.iter())
            .map(|(&monomial, coefficient)| {
                (self.index.monomial(monomial).clone(), coefficient.clone())
            })
            .collect()
    }

    /// Adjoins `element` to the basis, with the critical pairs it forms
    /// that the criteria of Gebauer and Moeller do not discard.
    fn adjoin(&mut self, element: Element<F>) {
        let Self {
            index,
            elements,
            pairs,
            ..
        } = self;
        let lead = element.lead();
        // NOTE: a pair whose lcm the new leading monomial divides follows
        // from the two pairs with the new element, unless one of those has
        // the same lcm.
        pairs.retain(|pair| {
            !index.divides(lead, pair.lcm)
                || index.lcm(lead, elements[pair.first].lead()) == pair.lcm
                || index.lcm(lead, elements[pair.second].lead()) == pair.lcm
        });
        let candidates: Vec<_> = elements
            .iter()
            .enumerate()
            .filter(|(_, other)| other.active)
            .map(|(position, other)| (position, index.lcm(lead, other.lead())))
            .collect();
        // NOTE: of the pairs with the new element, one whose lcm another's
        // divides properly follows from that other, and so do all but one
        // of those with the same lcm. A pair with coprime leading
        // monomials reduces to zero, and so does every pair it stands for.
        let mut kept: BTreeMap<usize, Option<usize>> = BTreeMap::new();
        for &(position, lcm) in &candidates {
            let dominated = candidates
                .iter()
                .any(|&(_, other)| other != lcm && index.divides(other, lcm));
            if dominated {
                continue;
            }
            let coprime = index.coprime(lead, elements[position].lead());
            let slot = kept.entry(lcm).or_insert(Some(position));
            if coprime {
                *slot = None;
            }
        }
        let new = elements.len();
        for (lcm, position) in kept {
            let Some(position) = position else { continue };
            pairs.push(CriticalPair {
                first: position,
                second: new,
                lcm,
            });
        }
        for other in elements.iter_mut() {
            other.active &= !index.divides(lead, other.lead());
        }
        elements.push(element);
    }

    /// The active element whose leading monomial divides `monomial`, if
    /// one does.
    fn reducer(&self, monomial: usize) -> Option<usize> {
        self.elements
            .iter()
            .position(|element| element.active && self.index.divides(element.lead(), monomial))
    }

    /// `multiplier` times the element at `position`, with its monomials
    /// in place of columns.
    fn multiple(&mut self, multiplier: usize, position: usize) -> Row<F> {
        let element = &self.elements[position];
        Row {
            columns: element
                .monomials
                .iter()
                .map(|&monomial| self.index.product(multiplier, monomial))
                .collect(),
            coefficients: Rc::clone(&element.coefficients),
        }
    }

    /// Takes the critical pairs with the least lcm, reduces their
    /// S-polynomials together, and adjoins the rows with new leading
    /// monomials.
    fn step(&mut self) {
        let mut pairs = std::mem::take(&mut self.pairs);
        pairs.sort_by(|a, b| self.compare(a.lcm, b.lcm));
        let least = pairs[0].lcm;
        let degree = self.index.degree(least);
        // NOTE: all pairs of the least degree are taken together only
        // while the order has put no monomial above one of greater degree.
        // In an order that does, the pairs of one degree are unrelated,
        // and reducing them together finds elements that the first of
        // them alone would have made unnecessary.
        let count = pairs
            .iter()
            .take_while(|pair| match self.graded {
                true => self.index.degree(pair.lcm) == degree,
                false => pair.lcm == least,
            })
            .count();
        let selected: Vec<CriticalPair> = pairs.drain(..count).collect();
        self.pairs = pairs;

        let halves: BTreeSet<(usize, usize)> = selected
            .iter()
            .flat_map(|pair: &CriticalPair| [(pair.lcm, pair.first), (pair.lcm, pair.second)])
            .collect();
        let rows: Vec<_> = halves
            .into_iter()
            .map(|(lcm, position)| {
                let multiplier = self.index.quotient(lcm, self.elements[position].lead());
                self.multiple(multiplier, position)
            })
            .collect();
        let rows = self.with_reducers(rows);
        let (columns, mut echelon, pending) = self.arranged(rows);
        // NOTE: every leading column of the rows has its pivot by now, so a
        // row that survives reduction leads with a monomial that no
        // multiple of a basis element leads with.
        let mut found = Vec::new();
        for row in pending {
            if let Some(row) = echelon.reduced(&row, 0) {
                found.push(echelon.rows.len());
                echelon.adjoin(row);
            }
        }
        found.sort_by_key(|&row| Reverse(echelon.rows[row].columns[0]));
        for row in found {
            let row = &echelon.rows[row];
            self.adjoin(Element {
                monomials: row.columns.iter().map(|&column| columns[column]).collect(),
                coefficients: Rc::clone(&row.coefficients),
                active: true,
            });
        }
    }

    /// `rows` together with, for each monomial of theirs that a leading
    /// monomial of the basis divides and that no row leads with, the
    /// multiple of a basis element that leads with it, and so on for the
    /// monomials of those multiples.
    fn with_reducers(&mut self, mut rows: Vec<Row<F>>) -> Vec<Row<F>> {
        let mut seen: HashSet<usize> = rows.iter().map(|row| row.columns[0]).collect();
        let mut queue: Vec<usize> = Vec::new();
        for row in &rows {
            queue.extend(
                row.columns
                    .iter()
                    .filter(|&&monomial| seen.insert(monomial)),
            );
        }
        while let Some(monomial) = queue.pop() {
            let Some(position) = self.reducer(monomial) else {
                continue;
            };
            let multiplier = self
                .index
                .quotient(monomial, self.elements[position].lead());
            let row = self.multiple(multiplier, position);
            queue.extend(
                row.columns
                    .iter()
                    .filter(|&&monomial| seen.insert(monomial)),
            );
            rows.push(row);
        }
        rows
    }

    /// The monomials of `rows` from the greatest down, which are the
    /// columns, then the rows written in those columns: one row for each
    /// leading column as the pivots of an echelon form, and the others.
    fn arranged(&mut self, rows: Vec<Row<F>>) -> (Vec<usize>, Echelon<F>, Vec<Row<F>>) {
        let mut columns: Vec<usize> = rows
            .iter()
            .flat_map(|row| row.columns.iter().copied())
            .collect::<HashSet<_>>()
            .into_iter()
            .collect();
        columns.sort_by(|a, b| self.compare(*b, *a));
        self.observe(columns.iter().copied());
        let places: HashMap<usize, usize> = columns
            .iter()
            .enumerate()
            .map(|(place, &monomial)| (monomial, place))
            .collect();
        let mut echelon = Echelon::new(columns.len());
        let mut pending = Vec::new();
        for mut row in rows {
            for column in &mut row.columns {
                *column = places[column];
            }
            if echelon.pivots[row.columns[0]].is_none() {
                echelon.adjoin(row);
            } else {
                pending.push(row);
            }
        }
        (columns, echelon, pending)
    }

    /// The reduced Groebner basis of the ideal the elements generate, once
    /// no critical pair is pending.
    fn reduced(mut self) -> Vec<Polynomial<F>> {
        // NOTE: an element whose leading monomial is divisible by another's
        // is redundant; of two with the same leading monomial the first
        // stays.
        let minimal: Vec<usize> = (0..self.elements.len())
            .filter(|&i| {
                let lead = self.elements[i].lead();
                self.elements[i].active
                    && !self.elements.iter().enumerate().any(|(k, other)| {
                        k != i
                            && other.active
                            && self.index.divides(other.lead(), lead)
                            && (other.lead() != lead || k < i)
                    })
            })
            .collect();
        for (i, element) in self.elements.iter_mut().enumerate() {
            element.active = minimal.contains(&i);
        }
        let unit = self.index.position(&vec![0; self.index.symbols.len()]);
        let rows: Vec<_> = minimal
            .iter()
            .map(|&position| self.multiple(unit, position))
            .collect();
        let rows = self.with_reducers(rows);
        let (columns, mut echelon, _) = self.arranged(rows);
        // NOTE: from the right, so the pivots a row is reduced by are
        // themselves reduced, and one pass clears every pivot column.
        for column in (0..columns.len()).rev() {
            let Some(pivot) = echelon.pivots[column] else {
                continue;
            };
            let row = Row {
                columns: echelon.rows[pivot].columns.clone(),
                coefficients: Rc::clone(&echelon.rows[pivot].coefficients),
            };
            echelon.rows[pivot] = echelon
                .reduced(&row, column + 1)
                .expect("a row keeps its leading entry");
        }
        let mut basis: Vec<_> = minimal
            .iter()
            .map(|&position| {
                let lead = self.elements[position].lead();
                let column = columns
                    .binary_search_by(|&monomial| self.compare(lead, monomial))
                    .expect("a leading monomial is a column");
                let row = &echelon.rows[echelon.pivots[column].expect("a pivot")];
                Element::<F> {
                    monomials: row.columns.iter().map(|&column| columns[column]).collect(),
                    coefficients: Rc::clone(&row.coefficients),
                    active: true,
                }
            })
            .collect();
        basis.sort_by(|a, b| self.compare(a.lead(), b.lead()));
        basis
            .iter()
            .map(|element| self.polynomial(element))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::field::PrimeField;
    use eqn_algebra::number::{QAdd, QMul};
    use eqn_algebra::ring::RingExpr;
    use eqn_parser::FromLiteral;

    use super::*;
    use crate::groebner::{DegRevLex, Lex, PolynomialIdeal};

    type Rationals = (QAdd, QMul);

    /// The graded lexicographic order: the total degree decides, then the
    /// lexicographic order.
    struct DegLex;

    impl MonomialOrder for DegLex {
        fn compare<D: Set>(a: &Monomial<D>, b: &Monomial<D>) -> Ordering {
            let degree = |m: &Monomial<D>| m.0.values().map(|e| e.get()).sum::<usize>();
            degree(a).cmp(&degree(b)).then_with(|| a.lex_cmp(b))
        }
    }

    fn poly<F>(src: &str) -> Polynomial<F>
    where
        F: Field,
        RingElem<F>: FromLiteral,
    {
        src.parse::<RingExpr<F>>().unwrap().into()
    }

    const SAMPLES: [&str; 10] = [
        "x^2 - y",
        "x*y - 1",
        "y^2 + z",
        "x + y + z",
        "x*z - y^2",
        "x^3 - 2*x*y",
        "x^2*y - 2*y^2 + x",
        "z^2 - 3",
        "x*y*z - 1",
        "2*x - 3*y + 1",
    ];
    const CYCLIC_4: [&str; 4] = [
        "a + b + c + d",
        "a*b + b*c + c*d + d*a",
        "a*b*c + b*c*d + c*d*a + d*a*b",
        "a*b*c*d - 1",
    ];
    const KATSURA_3: [&str; 4] = [
        "x + 2*y + 2*z + 2*t - 1",
        "x^2 + 2*y^2 + 2*z^2 + 2*t^2 - x",
        "2*x*y + 2*y*z + 2*z*t - y",
        "y^2 + 2*x*z + 2*y*t - z",
    ];

    /// Pairs and runs of three of the samples, and systems that are
    /// homogeneous, inconsistent, redundant, or of positive dimension.
    fn systems() -> Vec<Vec<&'static str>> {
        let pairs =
            (0..SAMPLES.len()).flat_map(|j| (0..j).map(move |i| vec![SAMPLES[i], SAMPLES[j]]));
        let triples = SAMPLES.windows(3).map(<[_]>::to_vec);
        pairs
            .chain(triples)
            .chain([
                vec![],
                vec!["x^2 + y^2 - 1"],
                vec!["x^2*y - z^3", "x*y^2 - z^3", "x^3 - y^2*z"],
                vec!["x*y - 1", "x", "y^2 + 3"],
                vec!["x - y", "x - y", "2*x - 2*y", "x^2 - y^2"],
                vec!["x*y", "x*z", "y*z"],
                vec!["x^2 - 1", "(x - 1)*(y + z)", "(x + 1)*(y - z)"],
                vec!["x + y + z", "x*y + y*z + z*x", "x*y*z - 1"],
            ])
            .collect()
    }

    fn assert_agrees_with_buchberger<F, O>(generators: &[&str])
    where
        F: Field,
        RingElem<F>: FromLiteral,
        O: MonomialOrder,
    {
        let generators = || generators.iter().copied().map(poly::<F>);
        assert_eq!(
            PolynomialIdeal::<F, O>::generated_by(generators()),
            PolynomialIdeal::<F, O>::generated_by_buchberger(generators()),
            "{:?}",
            generators().collect::<Vec<_>>()
        );
    }

    #[test]
    fn the_completion_gives_the_basis_buchberger_computes_over_the_rationals() {
        for system in systems() {
            assert_agrees_with_buchberger::<Rationals, Lex>(&system);
            assert_agrees_with_buchberger::<Rationals, DegRevLex>(&system);
            assert_agrees_with_buchberger::<Rationals, DegLex>(&system);
        }
    }

    #[test]
    fn the_completion_gives_the_basis_buchberger_computes_over_finite_fields() {
        for system in systems() {
            assert_agrees_with_buchberger::<PrimeField<2>, Lex>(&system);
            assert_agrees_with_buchberger::<PrimeField<2>, DegRevLex>(&system);
            assert_agrees_with_buchberger::<PrimeField<7>, Lex>(&system);
            assert_agrees_with_buchberger::<PrimeField<7>, DegRevLex>(&system);
            assert_agrees_with_buchberger::<PrimeField<7>, DegLex>(&system);
        }
    }

    #[test]
    fn the_completion_gives_the_basis_buchberger_computes_for_cyclic_and_katsura_systems() {
        assert_agrees_with_buchberger::<Rationals, DegRevLex>(&CYCLIC_4);
        assert_agrees_with_buchberger::<Rationals, Lex>(&CYCLIC_4);
        assert_agrees_with_buchberger::<Rationals, DegRevLex>(&KATSURA_3);
        assert_agrees_with_buchberger::<PrimeField<32003>, DegRevLex>(&CYCLIC_4);
        assert_agrees_with_buchberger::<PrimeField<32003>, DegRevLex>(&KATSURA_3);
        assert_agrees_with_buchberger::<PrimeField<32003>, Lex>(&KATSURA_3);
    }
}
