#!/usr/bin/env python3
"""Cross-check eqn against FLINT and SymPy on random problems.

Factoring and gcds of polynomials over Z (one symbol and several), reduced
row echelon forms and kernels of matrices over Q, and reduced Groebner bases
of ideals over Q. FLINT answers all but the Groebner bases, which python-flint
does not expose; SymPy answers those.

Both are only ever oracles here: they are installed from PyPI by the CI job
and never enter the dependency graph of a published crate. The Rust side is
`oracle/`, a separate workspace that answers the queries.

    scripts/flint_oracle.py [--seed N] [--cases N] [--only CHECK ...] [--binary PATH]

Exits nonzero on any mismatch, panic or timeout of eqn.
"""

import argparse
import random
import subprocess
import sys
from collections import Counter

import sympy
from flint import fmpq, fmpq_mat, fmpz_mpoly_ctx, fmpz_poly


def source(poly):
    """The polynomial in eqn's syntax, `x` the only symbol."""
    terms = []
    for i, c in enumerate(poly.coeffs()):
        terms.append(f"({int(c)})" + ("" if i == 0 else "*x" if i == 1 else f"*x^{i}"))
    return " + ".join(terms)


def from_coefficients(text):
    return fmpz_poly([int(c) for c in text.split(",")])


def random_poly(rng, degree, bound):
    coefficients = [rng.randint(-bound, bound) for _ in range(degree + 1)]
    if coefficients[-1] == 0:
        coefficients[-1] = 1
    return fmpz_poly(coefficients)


TIMEOUT = 300
"""Seconds a batch of queries may take before it counts as a failure."""

SYMBOLS = ("x", "y", "z")


def run(binary, mode, queries):
    out = subprocess.run(
        [binary, mode],
        input="\n".join(queries) + "\n",
        capture_output=True,
        text=True,
        check=True,
        timeout=TIMEOUT,
    ).stdout.splitlines()
    assert len(out) == len(queries), f"{mode}: {len(out)} answers for {len(queries)} queries"
    return out


def normalized(poly):
    """The polynomial with positive leading coefficient."""
    return -poly if poly.coeffs()[-1] < 0 else poly


def check_factor(rng, binary, cases):
    polys = []
    for _ in range(cases):
        p = fmpz_poly([rng.choice([1, 1, -1, 2, 6, -12])])
        for _ in range(rng.randint(1, 4)):
            factor = random_poly(rng, rng.randint(1, 5), rng.choice([2, 9, 50]))
            p *= factor ** rng.choice([1, 1, 1, 2, 3])
        polys.append(p)
    bad = 0
    for p, answer in zip(polys, run(binary, "factor", [source(p) for p in polys])):
        if answer == "PANIC":
            print(f"PANIC factor {p}")
            bad += 1
            continue
        unit, rest = answer[3:].split(" | ", 1)
        got = []
        product = fmpz_poly([int(unit)])
        for part in rest.split():
            coefficients, multiplicity = part.rsplit("^", 1)
            factor = from_coefficients(coefficients)
            product *= factor ** int(multiplicity)
            if factor.degree() > 0:
                got.append((tuple(int(c) for c in normalized(factor).coeffs()), int(multiplicity)))
        _, flint_factors = p.factor()
        want = [
            (tuple(int(c) for c in normalized(f).coeffs()), m) for f, m in flint_factors
        ]
        if product != p or Counter(got) != Counter(want):
            bad += 1
            print(f"MISMATCH factor {p}\n  eqn:   {sorted(got)} (product {product})\n  flint: {sorted(want)}")
    return bad


def check_gcd(rng, binary, cases):
    pairs = []
    for _ in range(cases):
        g = random_poly(rng, rng.randint(1, 4), 9)
        a = random_poly(rng, rng.randint(1, 5), 9) * g
        b = random_poly(rng, rng.randint(1, 5), 9) * g
        pairs.append((a, b))
    # Higher degrees and coefficients past a machine word, where a gcd is
    # found by modular reduction and reconstruction, and common contents.
    for _ in range(cases // 5):
        g = random_poly(rng, rng.randint(1, 30), rng.choice([9, 10**6, 2**70]))
        c = fmpz_poly([rng.choice([1, 2, -6, 10**9 + 7])])
        a = random_poly(rng, rng.randint(1, 30), rng.choice([9, 10**6, 2**70])) * g * c
        b = random_poly(rng, rng.randint(1, 30), rng.choice([9, 10**6, 2**70])) * g
        pairs.append((a, b))
    queries = [f"{source(a)} ;; {source(b)}" for a, b in pairs]
    bad = 0
    for (a, b), answer in zip(pairs, run(binary, "gcd", queries)):
        if answer == "PANIC":
            print(f"PANIC gcd {a} ;; {b}")
            bad += 1
            continue
        got = normalized(from_coefficients(answer[3:]))
        want = normalized(a.gcd(b))
        if got != want:
            bad += 1
            print(f"MISMATCH gcd {a} ;; {b}\n  eqn:   {got}\n  flint: {want}")
    return bad


# ------------------------------------------------------------------------
# Polynomials in several symbols over Z
# ------------------------------------------------------------------------


def mpoly_source(terms):
    """The polynomial `{exponents: coefficient}` in eqn's syntax."""
    if not terms:
        return "0"
    parts = []
    for exponents, c in sorted(terms.items()):
        powers = [
            symbol if e == 1 else f"{symbol}^{e}"
            for symbol, e in zip(SYMBOLS, exponents)
            if e > 0
        ]
        parts.append("*".join([f"({int(c)})"] + powers))
    return " + ".join(parts)


def mpoly_terms(text, count):
    """The `{exponents: coefficient}` of a polynomial printed by eqn, in the
    first `count` symbols. The coefficients are integers or fractions."""
    symbols = sympy.symbols(SYMBOLS[:count])
    expression = sympy.sympify(text.replace("^", "**"), locals=dict(zip(SYMBOLS, symbols)))
    polynomial = sympy.Poly(expression, *symbols, domain="QQ")
    return {
        exponents: fmpq(int(c.numerator), int(c.denominator))
        for exponents, c in polynomial.terms()
        if c != 0
    }


def as_terms(poly):
    return {exponents: fmpq(int(c)) for exponents, c in poly.to_dict().items()}


def up_to_sign(terms):
    """The polynomial or its negation, whichever has a positive coefficient
    on its greatest monomial."""
    if not terms:
        return ()
    items = sorted(terms.items())
    sign = 1 if items[-1][1] > 0 else -1
    return tuple((e, sign * c) for e, c in items)


def random_mpoly(rng, ctx, terms, degree, bound):
    """A nonzero polynomial with at most `terms` terms in the symbols of `ctx`
    whose total degree is at most `degree`."""
    count = ctx.nvars()
    poly = ctx.from_dict({(0,) * count: rng.choice([1, -1, 2])})
    for _ in range(terms):
        exponents = [rng.randint(0, degree) for _ in range(count)]
        while sum(exponents) > degree:
            exponents[rng.randrange(count)] = 0
        c = rng.randint(-bound, bound)
        poly += ctx.from_dict({tuple(exponents): c})
    return poly if not poly.is_zero() else ctx.from_dict({(1,) + (0,) * (count - 1): 1})


def random_context(rng):
    return fmpz_mpoly_ctx.get(SYMBOLS[: rng.choice([2, 2, 3])], "lex")


def check_factor_multivariate(rng, binary, cases):
    polys = []
    for _ in range(cases):
        ctx = random_context(rng)
        p = ctx.from_dict({(0,) * ctx.nvars(): rng.choice([1, 1, -1, 3, -10])})
        for _ in range(rng.randint(1, 3)):
            factor = random_mpoly(rng, ctx, rng.randint(1, 3), rng.choice([2, 3]), rng.choice([2, 5]))
            p *= factor ** rng.choice([1, 1, 1, 2])
        polys.append(p)
    bad = 0
    queries = [mpoly_source(as_terms(p)) for p in polys]
    for p, answer in zip(polys, run(binary, "factor-multivariate", queries)):
        ctx = p.context()
        count = ctx.nvars()
        if answer == "PANIC":
            print(f"PANIC factor-multivariate {p}")
            bad += 1
            continue
        unit, rest = answer[3:].split(" | ", 1)
        product = ctx.from_dict({(0,) * count: int(unit)})
        got = []
        for part in filter(None, rest.split(" ;; ")):
            text, multiplicity = part.rsplit(" @ ", 1)
            terms = mpoly_terms(text, count)
            factor = ctx.from_dict({e: int(c) for e, c in terms.items()})
            product *= factor ** int(multiplicity)
            if factor.total_degree() > 0:
                got.append((up_to_sign(terms), int(multiplicity)))
        _, flint_factors = p.factor()
        want = [(up_to_sign(as_terms(f)), m) for f, m in flint_factors]
        if product != p or Counter(got) != Counter(want):
            bad += 1
            print(f"MISMATCH factor-multivariate {p}\n  eqn:   {answer}\n  flint: {flint_factors}")
    return bad


def check_gcd_multivariate(rng, binary, cases):
    pairs = []
    for _ in range(cases):
        ctx = random_context(rng)
        common = random_mpoly(rng, ctx, rng.randint(1, 3), 2, 5) * rng.choice([1, 1, 4, -6])
        a = random_mpoly(rng, ctx, rng.randint(1, 3), 3, 5) * common
        b = random_mpoly(rng, ctx, rng.randint(1, 3), 3, 5) * common
        pairs.append((a, b))
    queries = [f"{mpoly_source(as_terms(a))} ;; {mpoly_source(as_terms(b))}" for a, b in pairs]
    bad = 0
    for (a, b), answer in zip(pairs, run(binary, "gcd-multivariate", queries)):
        if answer == "PANIC":
            print(f"PANIC gcd-multivariate {a} ;; {b}")
            bad += 1
            continue
        got = up_to_sign(mpoly_terms(answer[3:], a.context().nvars()))
        want = up_to_sign(as_terms(a.gcd(b)))
        if got != want:
            bad += 1
            print(f"MISMATCH gcd-multivariate {a} ;; {b}\n  eqn:   {got}\n  flint: {want}")
    return bad


# ------------------------------------------------------------------------
# Matrices over Q
# ------------------------------------------------------------------------


def to_fmpq(text):
    numerator, _, denominator = text.partition("/")
    return fmpq(int(numerator), int(denominator or 1))


def random_matrix(rng):
    """A matrix over Q of small size and often low rank, as a flint matrix."""
    rows, columns = rng.randint(1, 7), rng.randint(1, 7)

    def entry():
        if rng.random() < 0.3:
            return fmpq(0)
        return fmpq(rng.randint(-9, 9), rng.choice([1, 1, 2, 3, 7]))

    rank = rng.randint(0, min(rows, columns))
    left = fmpq_mat(rows, rank, [entry() for _ in range(rows * rank)])
    right = fmpq_mat(rank, columns, [entry() for _ in range(rank * columns)])
    if rank == 0:
        return fmpq_mat(rows, columns)
    full = fmpq_mat(rows, columns, [entry() for _ in range(rows * columns)])
    return full if rng.random() < 0.4 else left * right


def check_rref(rng, binary, cases):
    matrices = [random_matrix(rng) for _ in range(cases)]
    queries = [
        f"{m.nrows()} {m.ncols()} " + " ".join(str(m[i, j]) for i in range(m.nrows()) for j in range(m.ncols()))
        for m in matrices
    ]
    bad = 0
    for m, query, answer in zip(matrices, queries, run(binary, "rref", queries)):
        if answer == "PANIC":
            print(f"PANIC rref {query}")
            bad += 1
            continue
        pivots, reduced, kernel = answer[3:].split(" | ")
        rows, columns = m.nrows(), m.ncols()
        want, rank = m.rref()
        entries = [to_fmpq(e) for e in reduced.split()]
        got = fmpq_mat(rows, columns, entries)
        wanted_pivots = [
            next(j for j in range(columns) if want[i, j] != 0) for i in range(rank)
        ]
        vectors = [[to_fmpq(e) for e in v.split()] for v in kernel.split(" ;; ") if v]
        annihilated = all(
            (m * fmpq_mat(columns, 1, v)).entries() == [0] * rows for v in vectors
        )
        independent = (
            not vectors
            or fmpq_mat(len(vectors), columns, [e for v in vectors for e in v]).rank() == len(vectors)
        )
        pivots = [int(p) for p in pivots.split(",") if p]
        if (
            got != want
            or pivots != wanted_pivots
            or len(vectors) != columns - rank
            or not annihilated
            or not independent
        ):
            bad += 1
            print(f"MISMATCH rref {query}\n  eqn:   {answer}\n  flint: {want} rank {rank}")
    return bad


# ------------------------------------------------------------------------
# Groebner bases over Q
# ------------------------------------------------------------------------

ORDERS = {"lex": "lex", "degrevlex": "grevlex"}


def check_groebner(rng, binary, cases):
    problems = []
    for _ in range(cases):
        ctx = random_context(rng)
        count = ctx.nvars()
        generators = [
            random_mpoly(rng, ctx, rng.randint(1, 3), rng.choice([2, 3]), 4)
            for _ in range(rng.randint(1, count + 1))
        ]
        problems.append((rng.choice(list(ORDERS)), count, generators))
    queries = [
        " ;; ".join([order] + [mpoly_source(as_terms(g)) for g in generators])
        for order, _, generators in problems
    ]
    bad = 0
    for (order, count, generators), query, answer in zip(problems, queries, run(binary, "groebner", queries)):
        if answer == "PANIC":
            print(f"PANIC groebner {query}")
            bad += 1
            continue
        symbols = sympy.symbols(SYMBOLS[:count])
        want = sympy.groebner(
            [sympy.Poly(sympy.sympify(mpoly_source(as_terms(g)).replace("^", "**"),
                                      locals=dict(zip(SYMBOLS, symbols))), *symbols)
             for g in generators],
            *symbols,
            order=ORDERS[order],
            domain="QQ",
        )
        wanted = {
            tuple(sorted((e, fmpq(int(c.numerator), int(c.denominator))) for e, c in
                         sympy.Poly(p, *symbols, domain="QQ").terms()))
            for p in want.exprs
            if p != 0
        }
        got = {
            tuple(sorted(mpoly_terms(text, count).items()))
            for text in filter(None, answer[3:].split(" ;; "))
        }
        if got != wanted:
            bad += 1
            print(f"MISMATCH groebner {query}\n  eqn:   {answer[3:]}\n  sympy: {want.exprs}")
    return bad


CHECKS = {
    "factor": check_factor,
    "gcd": check_gcd,
    "factor-multivariate": check_factor_multivariate,
    "gcd-multivariate": check_gcd_multivariate,
    "rref": check_rref,
    "groebner": check_groebner,
}


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--cases", type=int, default=300, help="cases of each check")
    parser.add_argument("--only", nargs="+", choices=list(CHECKS), help="run just these checks")
    parser.add_argument("--binary", default="oracle/target/release/eqn-oracle")
    args = parser.parse_args()
    rng = random.Random(args.seed)
    total = bad = 0
    for name, check in CHECKS.items():
        if args.only and name not in args.only:
            continue
        cases = args.cases
        try:
            mismatches = check(rng, args.binary, cases)
        except subprocess.TimeoutExpired:
            print(f"TIMEOUT {name}: no answers within {TIMEOUT} s")
            mismatches = cases
        print(f"seed {args.seed} {name}: {cases} cases, {mismatches} mismatches")
        total += cases
        bad += mismatches
    print(f"seed {args.seed}: {total} cases, {bad} mismatches")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
