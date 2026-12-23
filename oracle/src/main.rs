//! Answers one query per line on standard input for `scripts/flint_oracle.py`,
//! which compares the answers with python-flint and SymPy.
//!
//! The query is the first argument. Each answer starts with `OK`, or is
//! `PANIC` for a query that panics. Univariate polynomials over Z are
//! printed as their coefficients from the constant term up, separated by
//! commas. Every other polynomial is printed in eqn's own syntax.
//!
//! - `factor` reads a polynomial over Z and prints `OK <unit> | <factor>^<m>
//!   ...`. `gcd` reads `<a> ;; <b>` and prints `OK <gcd>`.
//! - `factor-multivariate` reads a polynomial over Z in any symbols and prints
//!   `OK <unit> | <factor> @ <m> ;; <factor> @ <m> ...`. `gcd-multivariate`
//!   reads `<a> ;; <b>` and prints `OK <gcd>`.
//! - `rref` reads `<rows> <columns> <entry> ...` over Q, the entries by rows,
//!   and prints `OK <pivot columns> | <reduced entries> | <kernel>`, the kernel
//!   as vectors of entries separated by `;;`.
//! - `groebner` reads `<order> ;; <generator> ;; ...` over Q, the order `lex`
//!   or `degrevlex`, and prints `OK <basis element> ;; ...`.

use std::io::BufRead;
use std::num::NonZeroUsize;

use eqn_algebra::matrix::Matrix;
use eqn_algebra::number::{Q, QAdd, QMul, ZAdd, ZMul};
use eqn_algebra::ring::domain::{GcdDomain, UniqueFactorizationDomain};
use eqn_poly::groebner::{DegRevLex, Lex, MonomialOrder, PolynomialIdeal};
use eqn_poly::univariate::Univariate;
use eqn_poly::{Polynomial, PolynomialRing};

type Integers = (ZAdd, ZMul);
type Rationals = (QAdd, QMul);

/// A mode of the harness.
enum Query {
    Factor,
    Gcd,
    FactorMultivariate,
    GcdMultivariate,
    Rref,
    Groebner,
}

impl Query {
    fn from_argument(argument: &str) -> Self {
        match argument {
            "factor" => Self::Factor,
            "gcd" => Self::Gcd,
            "factor-multivariate" => Self::FactorMultivariate,
            "gcd-multivariate" => Self::GcdMultivariate,
            "rref" => Self::Rref,
            "groebner" => Self::Groebner,
            other => panic!("unknown query `{other}`"),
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

    fn rows(entries: &str, rows: usize, columns: usize) -> Matrix<Rationals> {
        let entries: Vec<Q> = entries
            .split_whitespace()
            .map(|entry| entry.parse().unwrap())
            .collect();
        assert_eq!(entries.len(), rows * columns);
        Matrix::from_rows(entries.chunks(columns).map(<[Q]>::to_vec).collect())
    }

    fn row_echelon(line: &str) -> String {
        let mut words = line.splitn(3, ' ');
        let rows: usize = words.next().unwrap().parse().unwrap();
        let columns: usize = words.next().unwrap().parse().unwrap();
        let mut matrix = Self::rows(words.next().unwrap_or(""), rows, columns);
        let kernel = matrix.kernel();
        let pivots = matrix.reduce_rows();
        let join = |entries: Vec<&Q>| {
            entries
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(" ")
        };
        let pivots: Vec<String> = pivots.iter().map(ToString::to_string).collect();
        let reduced = join(matrix.rows().iter().flatten().collect());
        let kernel: Vec<String> = kernel
            .iter()
            .map(|vector| join(vector.iter().collect()))
            .collect();
        format!("{} | {reduced} | {}", pivots.join(","), kernel.join(" ;; "))
    }

    fn basis<O: MonomialOrder>(generators: &[&str]) -> String {
        let generators = generators
            .iter()
            .map(|generator| generator.parse::<Polynomial<Rationals>>().unwrap());
        let ideal = PolynomialIdeal::<Rationals, O>::generated_by(generators);
        let basis: Vec<String> = ideal.basis().iter().map(ToString::to_string).collect();
        basis.join(" ;; ")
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
            Self::FactorMultivariate => {
                let polynomial: Polynomial<Integers> = line.parse().unwrap();
                let factorization = PolynomialRing::<Integers>::factor(polynomial);
                let factors: Vec<String> = factorization
                    .factors
                    .into_iter()
                    .map(|(factor, multiplicity)| format!("{factor} @ {multiplicity}"))
                    .collect();
                format!("{} | {}", factorization.unit, factors.join(" ;; "))
            }
            Self::GcdMultivariate => {
                let (a, b) = line.split_once(" ;; ").unwrap();
                let a: Polynomial<Integers> = a.parse().unwrap();
                let b: Polynomial<Integers> = b.parse().unwrap();
                PolynomialRing::<Integers>::gcd(a, b).to_string()
            }
            Self::Rref => Self::row_echelon(line),
            Self::Groebner => {
                let (order, generators) = line.split_once(" ;; ").unwrap();
                let generators: Vec<&str> = generators.split(" ;; ").collect();
                match order {
                    "lex" => Self::basis::<Lex>(&generators),
                    "degrevlex" => Self::basis::<DegRevLex>(&generators),
                    other => panic!("unknown order `{other}`"),
                }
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
