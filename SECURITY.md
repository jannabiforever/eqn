# Security policy

## Supported versions

EQN is pre-1.0 and moves fast. Security fixes go into the newest release of
the newest `0.x` line, and nothing older is patched: if you are on an older
`0.x`, the fix is to upgrade. All crates share one version, so "the newest
release" is the same for every crate.

## Reporting a vulnerability

Please do not open a public issue. Report it privately through GitHub:

1. Open the [Security tab](https://github.com/jannabiforever/eqn/security).
2. Choose **Report a vulnerability** and describe what you found.

Include the crate and version, a minimal input or program that shows the
problem, and what you expected to happen. A report that reproduces in a few
lines is fixed fastest.

EQN has one maintainer, so these are intentions, not guarantees: expect an
acknowledgement within 7 days, a first assessment within 14, and a fix or a
clear plan within 90. The fix ships as a patch release and a published
[GitHub security advisory](https://github.com/jannabiforever/eqn/security/advisories)
that credits you, unless you prefer to stay anonymous.

## What counts

EQN is a library that computes with exact arithmetic. All crates forbid
`unsafe` code (`unsafe_code = "forbid"` in the workspace lints), so memory
unsafety is not expected; one would be reported as a vulnerability.

Report privately when untrusted input can:

- crash the process or exhaust the stack through the parser or a solver on
  input of modest size (the input is much smaller than the work it causes);
- make a call run far longer or use far more memory than its input size
  suggests, where no documented bound explains it;
- make a published crate execute code, read files or reach the network, which
  none of them does.

These are ordinary bugs, so open a public issue instead:

- a wrong answer, or a law that fails on some element (EQN declares and tests
  laws; it does not prove them);
- slowness that matches the algorithm's documented cost, such as factoring
  a huge polynomial.

## Dependencies

CI runs [cargo-deny](https://embarkstudios.github.io/cargo-deny/) on every
pull request and every week, so a RustSec advisory against a dependency, a
yanked crate or an unexpected license fails the build. Dependabot proposes
updates to dependencies and to the GitHub Actions the workflows use.
