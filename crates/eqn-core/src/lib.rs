// NOTE: to enable proc macro
extern crate self as eqn_core;

pub mod map;
pub mod op;
pub mod quotient;
pub mod rewriter;
pub mod set;
pub mod solver;
pub mod symbol;

// NOTE: the crate README's examples compile as doctests. So do those of
// `eqn-macros`, whose derives only work through this crate.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
pub struct ReadmeDoctests;

#[cfg(doctest)]
#[doc = include_str!("../../eqn-macros/README.md")]
pub struct MacrosReadmeDoctests;
