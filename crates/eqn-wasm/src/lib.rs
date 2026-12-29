//! JavaScript bindings for eqn, through WebAssembly: the structure is
//! chosen first, then the polynomials live in it.
//!
//! # Mental model
//!
//! eqn states a structure as a Rust type, and a generic type cannot cross
//! into JavaScript. So each structure the bindings support is one class,
//! [`Integers`] (`Z` in JavaScript) and [`Rationals`] (`Q`), with a
//! polynomial class beside it ([`IntegerPolynomial`], [`RationalPolynomial`]).
//! `Z.poly("x^2 - 1")` and `Q.poly("x^2 - 1")` are different objects, and
//! `factor` on them gives different answers where the structures differ.
//!
//! # Why this shape
//!
//! The structure is picked by the caller, never guessed from the text, so
//! the philosophy of eqn survives the crossing: `4*x^2 = 1` has no root in
//! `Z` and two in `Q`. A structure chosen while the program runs would need
//! a typed script language, which is a separate design.
//!
//! # Building
//!
//! `crates/eqn-wasm/build.sh web` (or `nodejs`) writes the package to
//! `target/eqn-wasm/`. `demo/index.html` is a page that uses it.

#![warn(missing_docs)]

use eqn_algebra::number::{QAdd, QMul, ZAdd, ZMul};
use eqn_algebra::ring::RingExpr;
use eqn_algebra::ring::domain::GcdDomain;
use eqn_core::print::ToMath;
use eqn_core::solver::{Equation, SolutionSet};
use eqn_core::symbol::Symbol;
use eqn_poly::manipulate::{Collect, Expand, Factor};
use eqn_poly::solver::PolynomialSolver;
use eqn_poly::{Polynomial, PolynomialRing};
use wasm_bindgen::prelude::*;

/// The answer of a solver, as text: what kind of set it is and its elements.
#[wasm_bindgen]
pub struct Solutions {
    kind: &'static str,
    roots: Vec<String>,
    text: String,
}

#[wasm_bindgen]
impl Solutions {
    /// `"finite"`, `"all"` or `"condition"`.
    #[wasm_bindgen(getter)]
    pub fn kind(&self) -> String {
        self.kind.to_string()
    }

    /// The elements of a finite set, each written as the solver's ring
    /// writes it; empty for the other kinds.
    #[wasm_bindgen(getter)]
    pub fn roots(&self) -> Vec<String> {
        self.roots.clone()
    }

    /// The set in braces, `{1/2, -1/2}`.
    #[wasm_bindgen(js_name = toString)]
    pub fn to_text(&self) -> String {
        self.text.clone()
    }
}

macro_rules! structure {
    ($structure:ident, $polynomial:ident, $js_structure:literal, $js_polynomial:literal, $ring:ty) => {
        #[doc = concat!("The structure `", $js_structure, "`: its polynomials and its equations.")]
        #[wasm_bindgen(js_name = $js_structure)]
        pub struct $structure;

        #[wasm_bindgen(js_class = $js_structure)]
        impl $structure {
            /// A polynomial in any number of symbols, as eqn parses it.
            pub fn poly(source: &str) -> Result<$polynomial, JsError> {
                let expr = source
                    .parse::<RingExpr<$ring>>()
                    .map_err(|e| JsError::new(&e.to_string()))?;
                Ok($polynomial { expr })
            }

            /// The solutions of an equation such as `4*x^2 = 1` for one
            /// unknown, among the elements of this structure.
            pub fn solve(equation: &str, unknown: &str) -> Result<Solutions, JsError> {
                let equation = equation
                    .parse::<Equation<RingExpr<$ring>>>()
                    .map_err(|e| JsError::new(&e.to_string()))?;
                let solutions = equation.solve_for(&Symbol::new(unknown), &PolynomialSolver::new());
                let text = solutions.to_string();
                Ok(match solutions {
                    SolutionSet::Finite(values) => Solutions {
                        kind: "finite",
                        roots: values.iter().map(|v| v.to_string()).collect(),
                        text,
                    },
                    SolutionSet::All => Solutions {
                        kind: "all",
                        roots: vec![],
                        text,
                    },
                    SolutionSet::Condition(_) => Solutions {
                        kind: "condition",
                        roots: vec![],
                        text,
                    },
                })
            }
        }

        #[doc = concat!("A polynomial over `", $js_structure, "`.")]
        #[wasm_bindgen(js_name = $js_polynomial)]
        pub struct $polynomial {
            expr: RingExpr<$ring>,
        }

        #[wasm_bindgen(js_class = $js_polynomial)]
        impl $polynomial {
            /// The expression as it was written.
            #[wasm_bindgen(js_name = toString)]
            pub fn to_text(&self) -> String {
                self.expr.to_string()
            }

            /// The expression as LaTeX.
            pub fn latex(&self) -> String {
                self.expr.latex().to_string()
            }

            /// With every product and power multiplied out.
            pub fn expand(&self) -> $polynomial {
                $polynomial {
                    expr: self.expr.clone().expand(),
                }
            }

            /// Grouped by the powers of one symbol.
            pub fn collect(&self, symbol: &str) -> $polynomial {
                $polynomial {
                    expr: self.expr.clone().collect(&Symbol::new(symbol)),
                }
            }

            /// As a unit times a product of irreducible polynomials.
            pub fn factor(&self) -> $polynomial {
                $polynomial {
                    expr: self.expr.clone().factor(),
                }
            }

            /// The greatest common divisor, up to the unit eqn normalizes by.
            pub fn gcd(&self, other: &$polynomial) -> $polynomial {
                let gcd = PolynomialRing::<$ring>::gcd(
                    Polynomial::from(self.expr.clone()),
                    Polynomial::from(other.expr.clone()),
                );
                $polynomial {
                    expr: RingExpr::from(gcd).expand(),
                }
            }

            /// The sum.
            pub fn add(&self, other: &$polynomial) -> $polynomial {
                $polynomial {
                    expr: (self.expr.clone() + other.expr.clone()).expand(),
                }
            }

            /// The difference.
            pub fn sub(&self, other: &$polynomial) -> $polynomial {
                $polynomial {
                    expr: (self.expr.clone() - other.expr.clone()).expand(),
                }
            }

            /// The product.
            pub fn mul(&self, other: &$polynomial) -> $polynomial {
                $polynomial {
                    expr: (self.expr.clone() * other.expr.clone()).expand(),
                }
            }

            /// Whether both denote the same polynomial, however written.
            pub fn equals(&self, other: &$polynomial) -> bool {
                Polynomial::from(self.expr.clone()) == Polynomial::from(other.expr.clone())
            }
        }
    };
}

structure!(Integers, IntegerPolynomial, "Z", "ZPoly", (ZAdd, ZMul));
structure!(Rationals, RationalPolynomial, "Q", "QPoly", (QAdd, QMul));

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn factoring_keeps_the_integer_content_as_a_factor() {
        let z = Integers::poly("2*x^2 - 2").unwrap().factor();
        assert_eq!(z.to_text(), "2*(x + 1)*(x - 1)");
    }

    #[test]
    fn an_identity_is_solved_by_every_value_and_a_contradiction_by_none() {
        assert_eq!(Rationals::solve("x = x", "x").ok().unwrap().kind(), "all");
        assert_eq!(
            Rationals::solve("x = x + 1", "x")
                .ok()
                .unwrap()
                .roots()
                .len(),
            0
        );
    }

    #[test]
    fn four_x_squared_equals_one_has_roots_only_in_the_rationals() {
        assert_eq!(
            Integers::solve("4*x^2 = 1", "x")
                .ok()
                .unwrap()
                .roots()
                .len(),
            0
        );
        assert_eq!(
            Rationals::solve("4*x^2 = 1", "x")
                .ok()
                .unwrap()
                .roots()
                .len(),
            2
        );
    }

    #[test]
    fn the_gcd_of_two_polynomials_divides_both() {
        let a = Integers::poly("x^2 - y^2").unwrap();
        let b = Integers::poly("x^2 + 2*x*y + y^2").unwrap();
        assert!(a.gcd(&b).equals(&Integers::poly("x + y").unwrap()));
    }

    #[test]
    fn a_rational_coefficient_multiplies_through() {
        let half = Rationals::poly("1/2*x + 1").ok().unwrap();
        let product = half.mul(&Rationals::poly("2*x + 4").ok().unwrap());
        assert_eq!(product.to_text(), "x^2 + 4*x + 4");
    }
}
