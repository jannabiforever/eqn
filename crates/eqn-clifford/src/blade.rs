//! Blades: the products of distinct generators in increasing order, which
//! are a basis of every Clifford algebra of a free module.

use std::collections::BTreeSet;
use std::fmt::{self, Debug};

use derive_where::derive_where;
use eqn_algebra::module::free::{Vector, VectorAdd};
use eqn_algebra::ring::RingElem;
use eqn_core::symbol::Symbol;
use eqn_parser::{Assoc, Ast, Grammar, Role, ToAst};

/// A finite set of generators, standing for the product
/// `e_{i_1} \dots e_{i_k}` of its members in increasing order. The empty
/// blade stands for `1`.
///
/// Which product is meant is not part of the blade: each algebra that has
/// blades as a basis multiplies them by its own rule.
///
/// # Mental model
///
/// A squarefree monomial in generators that do not commute: a choice of
/// which generators occur, with the order fixed once and for all. With `n`
/// generators there are `2^n` blades, and an element of a Clifford algebra
/// is a combination of them, a [`Multivector`]. The grade is the degree of
/// the monomial.
///
/// # Why this shape
///
/// A blade records which generators occur and nothing about order or sign.
/// A sign belongs to a coefficient and the order is canonical, so one basis
/// serves every algebra of this crate, whatever its form: the exterior
/// algebra and all Clifford algebras differ in how they multiply blades,
/// not in what a blade is. The generators are any ordered type, so
/// blades can be taken over symbols, over the axes of a space, or over
/// indices.
///
/// # Examples
///
/// A blade is built from the generators that occur, in any order, and
/// prints as their product in increasing order:
///
/// ```
/// use eqn_clifford::blade::Blade;
/// use eqn_core::set::Z;
/// use eqn_core::symbol::Symbol;
///
/// let blade: Blade<Symbol<Z>> = ["c", "a", "b"].into_iter().map(Symbol::new).collect();
/// assert_eq!(blade.grade(), 3);
/// assert_eq!(blade.to_string(), "a*b*c");
/// assert_eq!(Blade::<Symbol<Z>>::default().to_string(), "1");
/// ```
///
/// The sign of a product of distinct generators that anticommute is the
/// parity of the permutation that sorts it, and a repeated generator
/// kills the product:
///
/// ```
/// use eqn_clifford::blade::Blade;
///
/// let (negative, blade) = Blade::alternating([3u8, 1, 2]).unwrap();
/// assert!(!negative);
/// assert_eq!(blade.generators().copied().collect::<Vec<_>>(), [1, 2, 3]);
///
/// assert!(Blade::alternating([2u8, 1]).unwrap().0);
/// assert!(Blade::alternating([1u8, 2, 1]).is_none());
/// ```
///
/// # See also
///
/// [`Multivector`] for sums of blades,
/// [`CliffordAlgebra`](crate::algebra::CliffordAlgebra) and
/// [`ExteriorAlgebra`](crate::exterior::ExteriorAlgebra) for the products
/// that use them.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
#[derive_where(Default)]
pub struct Blade<B: Clone + Debug + Ord>(BTreeSet<B>);

impl<B: Clone + Debug + Ord> Blade<B> {
    /// The number of generators, the degree of the product.
    pub fn grade(&self) -> usize {
        self.0.len()
    }

    /// The generators, in increasing order.
    pub fn generators(&self) -> impl DoubleEndedIterator<Item = &B> {
        self.0.iter()
    }

    /// The product of a sequence of generators when distinct generators
    /// anticommute and a repeated generator gives zero, as the sign and the
    /// blade it is `\pm` of: `true` when the sign is negative. `None` when
    /// a generator repeats, since then the product is zero.
    ///
    /// The sign is the parity of the permutation that sorts the sequence.
    pub fn alternating(generators: impl IntoIterator<Item = B>) -> Option<(bool, Self)> {
        generators
            .into_iter()
            .try_fold((false, Self::default()), |(odd, blade), generator| {
                let (flip, blade) = blade.wedge(&Self::from(generator))?;
                Some((odd != flip, blade))
            })
    }

    /// The greatest generator and the blade of the others, or `None` for the
    /// empty blade.
    pub(crate) fn split_last(mut self) -> Option<(Self, B)> {
        let last = self.0.pop_last()?;
        Some((self, last))
    }

    /// The blade with `generator` added to it.
    pub(crate) fn with(mut self, generator: B) -> Self {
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

/// The product of the generators in increasing order, written with `*`,
/// and `1` for the empty blade: `a*b*c`.
impl<B: Clone + Debug + Ord + ToAst> ToAst for Blade<B> {
    fn notation() -> anyhow::Result<Grammar> {
        Grammar::new()
            .infix("*", 2, Assoc::Left)?
            .role("*", Role::Product { commutative: false })
    }

    fn to_ast(&self) -> Ast {
        self.0
            .iter()
            .map(ToAst::to_ast)
            .reduce(|lhs, rhs| Ast::infix("*", lhs, rhs))
            .unwrap_or_else(|| Ast::Number("1".to_owned()))
    }
}

/// The product of the generators, as [`ToAst`] writes it.
impl<B: Clone + Debug + Ord + ToAst> fmt::Display for Blade<B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write_source(f)
    }
}

/// The blade of one generator.
impl<B: Clone + Debug + Ord> From<B> for Blade<B> {
    fn from(value: B) -> Self {
        Self(BTreeSet::from([value]))
    }
}

/// The blade of the generators that occur, each once.
impl<B: Clone + Debug + Ord> FromIterator<B> for Blade<B> {
    fn from_iter<I: IntoIterator<Item = B>>(iter: I) -> Self {
        Self(iter.into_iter().collect())
    }
}

/// A finite sum of blades with coefficients in `R`: an element of a
/// Clifford algebra over `R` of the free module on the generators `B`,
/// which are symbols unless named.
///
/// It is a free module on the blades, so it adds and scales like any
/// vector and prints as a sum of products of generators. The multiplication
/// is not part of the type but of the algebra that holds it.
///
/// ```
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_clifford::blade::{Blade, Multivector};
/// use eqn_core::set::Z;
/// use eqn_core::symbol::Symbol;
///
/// let blade = |names: &[&str]| -> Blade<Symbol<Z>> {
///     names.iter().map(|name| Symbol::new(*name)).collect()
/// };
/// let x: Multivector<(ZAdd, ZMul)> = [
///     (blade(&[]), Z::from(3)),
///     (blade(&["a"]), Z::from(-1)),
///     (blade(&["a", "b"]), Z::from(2)),
/// ]
/// .into_iter()
/// .collect();
///
/// assert_eq!(x.to_string(), "3 - a + 2*a*b");
/// assert_eq!(x.coefficient(&blade(&["a", "b"])), Z::from(2));
/// ```
pub type Multivector<R, B = Symbol<RingElem<R>>> = Vector<R, Blade<B>>;

/// Addition of multivectors.
pub type MultivectorAdd<R, B = Symbol<RingElem<R>>> = VectorAdd<R, Blade<B>>;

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
                .collect::<Blade<Symbol<Z>>>()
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
        let blade: Blade<Symbol<Z>> = ["a", "c", "b"].into_iter().map(Symbol::new).collect();
        let (rest, last) = blade.clone().split_last().unwrap();

        assert_eq!(last, Symbol::new("c"));
        assert_eq!(rest.grade(), 2);
        assert_eq!(rest.with(last), blade);
        assert!(Blade::<Z>::default().split_last().is_none());
    }

    #[test]
    fn the_alternating_product_carries_the_sign_of_the_sorting_permutation() {
        let blade = |generators: &[u8]| generators.iter().copied().collect::<Blade<u8>>();
        assert_eq!(
            Blade::alternating([1u8, 2, 3]),
            Some((false, blade(&[1, 2, 3])))
        );
        assert_eq!(
            Blade::alternating([2u8, 1, 3]),
            Some((true, blade(&[1, 2, 3])))
        );
        assert_eq!(
            Blade::alternating([3u8, 1, 2]),
            Some((false, blade(&[1, 2, 3])))
        );
        assert_eq!(
            Blade::alternating([3u8, 2, 1]),
            Some((true, blade(&[1, 2, 3])))
        );
        assert_eq!(Blade::alternating([1u8, 2, 1]), None);
        assert_eq!(
            Blade::<u8>::alternating([]),
            Some((false, Blade::default()))
        );
    }

    #[test]
    fn multivectors_are_written_as_sums_of_products_of_generators() {
        use eqn_algebra::number::{ZAdd, ZMul};
        use eqn_core::print::ToMath;

        let blade = |names: &[&str]| -> Blade<Symbol<Z>> {
            names.iter().map(|name| Symbol::new(*name)).collect()
        };
        assert_eq!(blade(&[]).to_string(), "1");
        assert_eq!(blade(&["b", "a", "c"]).to_string(), "a*b*c");

        let x: Multivector<(ZAdd, ZMul)> = [
            (blade(&[]), Z::from(3)),
            (blade(&["a"]), Z::from(-1)),
            (blade(&["a", "b"]), Z::from(2)),
            (blade(&["a", "b", "c"]), Z::from(-4)),
        ]
        .into_iter()
        .collect();
        assert_eq!(x.to_string(), "3 - a + 2*a*b - 4*a*b*c");
        assert_eq!(x.latex().to_string(), "3 - a + 2 a b - 4 a b c");
        assert_eq!(Multivector::<(ZAdd, ZMul)>::zero().to_string(), "0");
    }
}
