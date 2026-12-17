---
default: minor
---

# Differential elimination by Rosenfeld-Groebner

`eqn_poly::rosenfeld_groebner` adds `RadicalDifferentialIdeal`, the radical differential ideal of a system of ordinary polynomial differential equations and inequations, held as an intersection of `RegularDifferentialSystem`s. `generated_by` splits on the initials and separants of autoreduced sets, `contains` decides membership by Ritt's reduction followed by a Groebner basis of the saturated polynomial ideal, and `is_proper` tells whether the system has a solution. With the `Eliminating` ranking the components hold the equations of the lower unknowns alone.
