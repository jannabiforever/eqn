//! Blades: the products of distinct generators in increasing order, which
//! are a basis of every Clifford algebra of a free module.

use std::collections::BTreeSet;

use derive_where::derive_where;
use eqn_algebra::module::free::{Vector, VectorAdd};
use eqn_algebra::ring::RingElem;
use eqn_core::set::Set;
use eqn_core::symbol::Symbol;

/// A finite set of generators, standing for the product
/// `e_{i_1} \dots e_{i_k}` of its members in increasing order. The empty
/// blade stands for `1`.
///
/// Which product is meant is not part of the blade: each algebra that has
/// blades as a basis multiplies them by its own rule.
#[derive_where(Clone, Debug, Default, Eq, Ord, PartialEq, PartialOrd)]
pub struct Blade<D: Set>(BTreeSet<Symbol<D>>);

impl<D: Set> Blade<D> {
    /// The number of generators, the degree of the product.
    pub fn grade(&self) -> usize {
        self.0.len()
    }

    /// The generators, in increasing order.
    pub fn generators(&self) -> impl DoubleEndedIterator<Item = &Symbol<D>> {
        self.0.iter()
    }

    /// The greatest generator and the blade of the others, or `None` for the
    /// empty blade.
    pub(crate) fn split_last(mut self) -> Option<(Self, Symbol<D>)> {
        let last = self.0.pop_last()?;
        Some((self, last))
    }

    /// The blade with `generator` added to it.
    pub(crate) fn with(mut self, generator: Symbol<D>) -> Self {
        self.0.insert(generator);
        self
    }

    /// The product of two blades when distinct generators anticommute and a
    /// repeated generator gives zero, as the sign and the blade it is `\pm`
    /// of: `true` when the sign is negative. `None` when the blades share a
    /// generator, since then the product is zero.
    ///
    /// The sign is the parity of the number of pairs `(s, t)` with `s` in
    /// `self`, `t` in `other` and `s > t`, which is the number of swaps that
    /// sort the generators of `self` followed by those of `other`.
    pub(crate) fn wedge(&self, other: &Self) -> Option<(bool, Self)> {
        if !self.0.is_disjoint(&other.0) {
            return None;
        }

        let mut smaller = other.0.iter().peekable();
        let (mut passed, mut inversions) = (0usize, 0usize);
        for s in &self.0 {
            while smaller.next_if(|t| *t < s).is_some() {
                passed += 1;
            }
            inversions += passed;
        }

        let mut merged = self.0.clone();
        merged.extend(other.0.iter().cloned());
        Some((inversions % 2 == 1, Self(merged)))
    }
}

/// The blade of one generator.
impl<D: Set> From<Symbol<D>> for Blade<D> {
    fn from(value: Symbol<D>) -> Self {
        Self(BTreeSet::from([value]))
    }
}

/// The blade of the generators that occur, each once.
impl<D: Set> FromIterator<Symbol<D>> for Blade<D> {
    fn from_iter<I: IntoIterator<Item = Symbol<D>>>(iter: I) -> Self {
        Self(iter.into_iter().collect())
    }
}

/// A finite sum of blades with coefficients in `R`: an element of a
/// Clifford algebra over `R` of the free module on symbols.
pub type Multivector<R> = Vector<R, Blade<RingElem<R>>>;

/// Addition of multivectors.
pub type MultivectorAdd<R> = VectorAdd<R, Blade<RingElem<R>>>;

#[cfg(test)]
mod tests {
    use eqn_core::set::Z;

    use super::*;

    #[test]
    fn blade_products_count_inversions_over_every_pair_of_subsets_of_five_generators() {
        let names = ["a", "b", "c", "d", "e"];
        let blade = |mask: u32| {
            (0..5)
                .filter(|i| mask >> i & 1 == 1)
                .map(|i| Symbol::<Z>::new(names[i]))
                .collect::<Blade<Z>>()
        };

        for left in 0..32u32 {
            for right in 0..32u32 {
                let product = blade(left).wedge(&blade(right));

                if left & right != 0 {
                    assert!(product.is_none());
                    continue;
                }
                let inversions = (0..5)
                    .flat_map(|i| (0..i).map(move |j| (i, j)))
                    .filter(|(i, j)| left >> i & 1 == 1 && right >> j & 1 == 1)
                    .count();

                assert_eq!(product, Some((inversions % 2 == 1, blade(left | right))));
            }
        }
    }

    #[test]
    fn splitting_off_the_last_generator_and_adding_it_back_gives_the_blade() {
        let blade: Blade<Z> = ["a", "c", "b"].into_iter().map(Symbol::new).collect();
        let (rest, last) = blade.clone().split_last().unwrap();

        assert_eq!(last, Symbol::new("c"));
        assert_eq!(rest.grade(), 2);
        assert_eq!(rest.with(last), blade);
        assert!(Blade::<Z>::default().split_last().is_none());
    }
}
