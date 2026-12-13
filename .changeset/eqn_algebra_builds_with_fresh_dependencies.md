---
default: patch
---

# eqn-algebra builds again in new projects

`eqn-macros` now enables the `syn` feature its derives need. In 0.1.0 it relied on another dependency turning that feature on, so a project resolving `derive-where` 1.7 failed to compile `eqn-algebra` with `unsupported expression; enable syn's features=["full"]`.
