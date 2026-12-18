---
default: patch
---

# Like terms merge when their neighbours differ in a constant only

`ElementaryRewriter` left `exp(2 x) + exp(3 x) - exp(2 x)` and `exp(2 x) exp(3 x) / exp(2 x)` as they were, and gave `exp(2 x) exp(3 x)` and `exp(3 x) exp(2 x)` two different normal forms: functions that differ in a constant of their argument compared as equal in the canonical order, so like terms and like factors were not always next to each other when they were merged. The order now tells such functions apart: the first two rewrite to `exp(3 x)`, and the last two to one normal form.
