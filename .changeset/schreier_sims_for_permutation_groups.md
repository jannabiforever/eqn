---
default: minor
---

# Permutation groups by Schreier-Sims

`eqn_algebra::group::permutation_group::PermutationGroup<N>` is a subgroup of `S_N` given by generators and held by a base and a strong generating set, built by the Schreier-Sims algorithm. It answers `order`, `contains`, `elements`, `orbit`, `orbits`, `stabilizer`, `pointwise_stabilizer`, `is_subgroup_of`, `is_normal_in` and `is_abelian`, and `generated_by_with_base` prescribes the first base points.

The conjugacy equation `x a x^-1 = b` is solved inside such a group: `conjugators` returns the whole solution set as the coset `ConjugatorsIn { particular, centralizer }`, and `centralizer` gives `C_G(a)`, both by a backtrack search over the stabilizer chain.
