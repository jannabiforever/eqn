---
default: minor
---

# Gell-Mann matrices and QCD colour factors

`eqn_algebra::lie::gell_mann::GellMann<F, N>` has the generalized Gell-Mann
matrices `lambda_a` and the Hermitian generators `T_a = lambda_a / 2` of
`su(N)`, the constants `f_abc` and `d_abc`, and traces of products of
generators. Every matrix is an integer matrix times one scalar, so the
constants are exact and the field only needs the square roots that
normalizing the diagonal matrices asks for: the new trait
`eqn_algebra::field::SquareRoot` (implemented for `Q` and for
`RealAlgebraic`) says which, and `GellMann::new` returns `None` when one is
missing (`N = 3` needs `sqrt(3)`, so it is `None` over `Q`).

`eqn_physics::color::Color<F, N>` adds the Casimirs `C_F` and `C_A`, the
Dynkin index, and `contracted_trace`, the trace of a product of generators
with equal labels summed over the gluon colours, so
`tr(T^a T^b T^a T^b) = -(N^2 - 1) / (4 N)` is a computed equality.
