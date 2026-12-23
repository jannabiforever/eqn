---
default: patch
---

# Faster integer gcd

The gcd of two integers uses Lehmer's method, which cuts the work of Q
arithmetic, 40x40 row reduction over Q and polynomial factoring by about
45% in instructions.
