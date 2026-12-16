---
default: major
---

# Declare derivation laws and move differential rings to `eqn_algebra::differential`

The derivations of a differential ring are now an operator type with its laws declared, like every other structure.

- `Derivation` is a family of unary operations on a domain; `Additive<A>`, `Leibniz<A, M>` and `Commuting` mark its laws.
- `DifferentialRing` names its derivations with `type Derivation` instead of `type Index` and a required `derive`. `derive` is now provided, `DerivationIndex<R>` replaces `R::Index`, and `is_constant` tests `\partial_i a = 0`.
- `DifferentialField` is any differential ring that is a field. `FractionField<R>` of a differential GCD domain is one, by the quotient rule (`QuotientRule<R>`), so `Q(x)` carries `d/dx`.
- New operator types: `PartialDerivative<R>` on `PolynomialRing<R>`, `UnivariateDerivative<R>` on `UnivariateRing<R>` (newly a differential ring), and `ElementaryDerivative<F>` on `ElementaryFunctionRing<F>`.

Breaking: the module moved from `eqn_algebra::ring::differential` to `eqn_algebra::differential`, and implementations of `DifferentialRing` declare a `Derivation` type instead of `Index` and `derive`.
