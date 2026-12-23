//! Computer algebra in which every algebraic structure is a type, and a
//! rewriter or solver may use only the laws its type declares.
//!
//! This crate is one dependency for the whole library: each module is one
//! `eqn-*` crate under a shorter name, re-exported whole.
//!
//! | Module | Crate |
//! | --- | --- |
//! | [`parser`] | `eqn-parser`: the lexer and grammar shared by every expression type |
//! | [`core`] | `eqn-core`: sets, operators, law markers, expressions, rewriters, solvers |
//! | [`macros`] | `eqn-macros`: derives for sets, operators and law markers |
//! | [`algebra`] | `eqn-algebra`: monoids through fields, modules, domains, group solvers |
//! | [`poly`] | `eqn-poly`: polynomial rings, finite fields, factoring, polynomial solvers |
//! | [`analysis`] | `eqn-analysis`: elementary functions and differentiation (experimental) |
//! | [`diffgeom`] | `eqn-diffgeom`: manifolds and differential forms (experimental) |
//! | [`clifford`] | `eqn-clifford`: Clifford and exterior algebras (experimental) |
//!
//! `analysis`, `diffgeom` and `clifford` are experimental and may break in
//! any 0.x release.
//!
//! ```
//! use eqn::algebra::group::GroupExpr;
//! use eqn::algebra::group::rewriter::AbelianGroupRewriter;
//! use eqn::algebra::number::ZAdd;
//! use eqn::core::rewriter::Expression;
//! use eqn::core::symbol::Symbol;
//!
//! let expr = "x + y - x".parse::<GroupExpr<(ZAdd,)>>().unwrap();
//! assert_eq!(
//!     expr.rewritten(&AbelianGroupRewriter::new()),
//!     Symbol::new("y").into()
//! );
//! ```
//!
//! # Notebooks
//!
//! With the `jupyter` feature, a cell of the Rust Jupyter kernel
//! [evcxr](https://github.com/evcxr/evcxr) that ends in an expression shows
//! it as typeset math, and as plain text where LaTeX is not rendered:
//!
//! ```text
//! :dep eqn = { version = "0.2", features = ["jupyter"] }
//! use eqn::core::print::jupyter::EvcxrDisplay;
//! "x + y - x".parse::<eqn::algebra::group::GroupExpr<(eqn::algebra::number::ZAdd,)>>().unwrap()
//! ```
//!
//! The derives in [`macros`] name `::eqn_core` in the code they
//! generate, so a crate that uses them depends on `eqn-core` directly as
//! well.

#![warn(missing_docs)]

// NOTE: re-exporting whole crates is the one exception to rule 007; see
// `.pattern/007_no_re_exports.md`.
#[doc(inline)]
pub use eqn_algebra as algebra;
#[doc(inline)]
pub use eqn_analysis as analysis;
#[doc(inline)]
pub use eqn_clifford as clifford;
#[doc(inline)]
pub use eqn_core as core;
#[doc(inline)]
pub use eqn_diffgeom as diffgeom;
#[doc(inline)]
pub use eqn_macros as macros;
#[doc(inline)]
pub use eqn_parser as parser;
#[doc(inline)]
pub use eqn_poly as poly;

// NOTE: the workspace README is this crate's page on crates.io, and its
// examples compile as doctests through the facade paths they show.
#[cfg(doctest)]
#[doc = include_str!("../../../README.md")]
pub struct ReadmeDoctests;
