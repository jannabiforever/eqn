#!/usr/bin/env python3
"""Cross-check eqn against FLINT on random polynomials over Z.

FLINT is only ever an oracle here: it is installed from PyPI by the CI job
and never enters the dependency graph of a published crate. The Rust side is
`oracle/`, a separate workspace that answers the queries.

    scripts/flint_oracle.py [--seed N] [--cases N] [--binary PATH]

Exits nonzero on any mismatch or panic of eqn.
"""

import argparse
import random
import subprocess
import sys
from collections import Counter

from flint import fmpz_poly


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


def run(binary, mode, queries):
    out = subprocess.run(
        [binary, mode],
        input="\n".join(queries) + "\n",
        capture_output=True,
        text=True,
        check=True,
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


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--cases", type=int, default=300)
    parser.add_argument("--binary", default="oracle/target/release/eqn-oracle")
    args = parser.parse_args()
    rng = random.Random(args.seed)
    bad = check_factor(rng, args.binary, args.cases) + check_gcd(rng, args.binary, args.cases)
    print(f"seed {args.seed}: {2 * args.cases} cases, {bad} mismatches")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
