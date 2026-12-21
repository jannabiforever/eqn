//! Answers one query per line on standard input for `scripts/flint_oracle.py`,
//! which compares the answers with python-flint.
//!
//! `factor` reads a polynomial over Z and prints `OK <unit> | <factor>^<m>
//! ...`. `gcd` reads `<a> ;; <b>` and prints `OK <gcd>`. Polynomials are
//! printed as their coefficients from the constant term up, separated by
//! commas. A query that panics prints `PANIC`.

use std::io::BufRead;
use std::num::NonZeroUsize;

use eqn_algebra::number::{ZAdd, ZMul};
use eqn_algebra::ring::domain::{GcdDomain, UniqueFactorizationDomain};
use eqn_poly::univariate::Univariate;
use eqn_poly::{Polynomial, PolynomialRing};

type Integers = (ZAdd, ZMul);

/// A mode of the harness.
enum Query {
    Factor,
    Gcd,
}

impl Query {
    fn from_argument(argument: &str) -> Self {
        match argument {
            "factor" => Self::Factor,
            "gcd" => Self::Gcd,
            other => panic!("unknown query `{other}`, expected `factor` or `gcd`"),
        }
    }

    fn coefficients(polynomial: Univariate<Integers>) -> String {
        let coefficients: Vec<String> = polynomial
            .coefficients()
            .iter()
            .map(ToString::to_string)
            .collect();
        coefficients.join(",")
    }

    fn answer(&self, line: &str) -> String {
        match self {
            Self::Factor => {
                let polynomial: Polynomial<Integers> = line.parse().unwrap();
                let factorization = PolynomialRing::<Integers>::factor(polynomial);
                let factors: Vec<String> = factorization
                    .factors
                    .into_iter()
                    .map(|(factor, multiplicity): (_, NonZeroUsize)| {
                        format!(
                            "{}^{multiplicity}",
                            Self::coefficients(Univariate::try_from(factor).unwrap())
                        )
                    })
                    .collect();
                format!("{} | {}", factorization.unit, factors.join(" "))
            }
            Self::Gcd => {
                let (a, b) = line.split_once(" ;; ").unwrap();
                let a: Polynomial<Integers> = a.parse().unwrap();
                let b: Polynomial<Integers> = b.parse().unwrap();
                Self::coefficients(
                    Univariate::try_from(PolynomialRing::<Integers>::gcd(a, b)).unwrap(),
                )
            }
        }
    }
}

fn main() {
    let query = Query::from_argument(&std::env::args().nth(1).unwrap_or_default());
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        match std::panic::catch_unwind(|| query.answer(&line)) {
            Ok(answer) => println!("OK {answer}"),
            Err(_) => println!("PANIC"),
        }
    }
}
