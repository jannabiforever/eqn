---
name: readme-writing
description: Write or revise a README for eqn (the workspace README or a per-crate one). Use before touching any README.md, including the v0.1.0 release README.
---

# Writing a README

A README answers, in order, the questions a stranger asks on landing:
what is this, should I care, is it ready, how do I get it, what does using it
look like, where do I go next, and may I use it. Every section answers one of
those questions. A section that answers none of them is cut.

This skill is distilled from three READMEs read in full on 2026-12-13:
[Zed](https://github.com/zed-industries/zed),
[Bevy](https://github.com/bevyengine/bevy) and
[SurrealDB](https://github.com/surrealdb/surrealdb). What each one does well,
and what it costs, is in [reference.md](reference.md). Read it once.

## The skeleton

Use these sections in this order. Skip one only when its question has no
answer yet; never reorder them.

1. **Name and one sentence.** The first sentence says what the project is
   and the one thing that sets it apart. Bevy: "a refreshingly simple
   data-driven game engine built in Rust". Zed: "a high-performance,
   multiplayer code editor from the creators of Atom and Tree-sitter".
   For eqn the distinguishing thing is that the algebra is stated first and
   the rewriter may use only declared laws.
2. **Badges, few.** Only badges that answer a reader's question: crate
   version, docs.rs, CI status, license. No download counters, social
   links, or "built with" badges. Zed has two; SurrealDB has sixteen and the
   README opens with a screen of them.
3. **Why it exists.** One or two short paragraphs, or a list of design
   goals in Bevy's form: a bold keyword, a colon, one sentence. The goals
   let a reader decide whether the project fits them. Contrast with the
   obvious alternative (SymPy for eqn) once, plainly, without disparaging it.
4. **Status.** Bevy's WARNING section is the model: say what is missing,
   how often breaking changes come, and the toolchain requirement, before
   the reader invests. Mark experimental parts as experimental here.
   Known limitations go here or in their own section right after the
   example, never at the bottom.
5. **Install.** One copy-pasteable block per way of getting it. For a
   library, the `Cargo.toml` line or `cargo add` command. No prose between
   the heading and the first command.
6. **A quick look.** The section that sells the project. Use SurrealDB's
   "Quick look" pattern: several short code blocks, each led by one
   sentence that states what the block shows. Each block demonstrates one
   capability, smallest first. Bevy's three-call `App::new()` program is the
   bar for the first one: the least code that does something real.
7. **Where to go next.** A list of links, each with one clause saying what
   the reader finds there (Bevy's Docs section). Crate docs on docs.rs,
   examples, design notes, discussions. The README is the entry point, not
   the manual: Zed's README is 50 lines because the docs live elsewhere.
8. **Layout** (workspaces only). A table of crates with one line each. A
   cell longer than two lines belongs in that crate's own docs.
9. **Building and contributing.** The command that runs the tests, the CI
   gates a contribution must pass, and a link to the contribution rules.
   Zed's licensing section shows the bar: tell a contributor what to do
   when CI fails, not only that it might.
10. **License.** The license name, the file, and one sentence on what it
    means for a contribution.

## Rules for the text

- **Show, then tell.** A claim about behaviour is followed by code that
  shows it, or it is cut. SurrealDB states a feature, then shows the query.
- **Every code block runs.** Examples are compiled, not merely
  syntax-highlighted. In eqn, README examples are doctests (through
  `#![doc = include_str!("../README.md")]` or a test that includes the
  file), so a renamed API breaks the build instead of the README.
- **Never make it lie.** The rule of `.pattern/002_comment_style.md`
  applies to the README with more force, because nobody reviews it when the
  code changes. Leave out test counts, line counts, benchmark numbers
  without a date, "currently", "soon", and lists of things that are "not
  yet" done unless they are linked to an issue. State the concept, which
  does not drift; leave the inventory to the docs.
- **Honest about maturity, without apology.** Say what does not work, in
  the same flat voice as what does. No "unfortunately", no "we hope".
- **No hype.** No "blazingly", "powerful", "seamless", "revolutionary",
  "effortlessly". SurrealDB's README spends most of its length on such
  adjectives; they carry no information a reader can check. A strong claim
  is one the next code block proves.
- **One idea per paragraph, short paragraphs.** Readers scan headings and
  first sentences. Each first sentence must stand alone.
- **Link out, do not duplicate.** Install variants per platform, every
  feature flag, the full API, the roadmap: link to the page that owns them
  (Bevy links its cargo features list; Zed links per-OS build guides).
  Duplicated text drifts apart.
- **ASCII only, math in backticks.** Per eqn's Rule 002: no non-ASCII
  characters. Write `\partial_i x^j = \delta_{ij}` or `F_{p^n}` in inline
  code, because the README is also rendered on docs.rs and crates.io,
  where GitHub's `$...$` math does not render.
- **Absolute links and image URLs, always.** The README is rendered outside
  GitHub too (crates.io, docs.rs), where a relative path such as `LICENSE`,
  `AGENT.md`, `.pattern` or `assets/logo/x.svg` resolves to nothing and the
  link or logo is lost. Write files as
  `https://github.com/<owner>/<repo>/blob/main/<path>`, directories as
  `.../tree/main/<path>`, and images from `https://raw.githubusercontent.com/...`.
  The same holds for any markdown the crates publish or that docs.rs renders.
  Only in-page `#anchors` stay relative.
- **The README is not a changelog, roadmap or design document.** Those
  get their own files and a link.

## eqn specifics

- The voice is the voice of `AGENT.md` and the crate docs: declarative,
  textbook-like, the mathematical object first. "A law the type does not
  declare is a law the rewriter cannot use" is the register to match.
- The first example shows the idea, not a feature: the same expression
  rewritten under two structures with different laws, and the results
  differing. The existing group example does this; keep an example of that
  shape first.
- Later quick-look blocks cover one capability each: factoring a
  polynomial, solving an equation, a finite field, differentiation. Lead
  each with the sentence that names the structure and the law that makes
  the result possible.
- Imports in examples are real paths. If the facade `eqn` crate exists,
  examples use it, so a reader copies one dependency.
- Crates marked experimental in the release spec are marked experimental
  in the status section and in the crates table.

## Checklist before finishing

- [ ] The first sentence says what eqn is and what sets it apart, without
      a superlative.
- [ ] Sections follow the skeleton order; each answers one reader question.
- [ ] At most four badges, each answering a question.
- [ ] Status section names what is experimental and what is missing.
- [ ] Install is one copy-pasteable block.
- [ ] Every code block compiles as a doctest; `cargo test --workspace --doc`
      passes.
- [ ] Every quick-look block is led by one sentence saying what it shows.
- [ ] No number, date or "not yet" that a later commit can falsify without
      touching the README, unless it links to its source.
- [ ] No non-ASCII characters (`grep -nP '[^\x00-\x7F]' README.md` is
      empty).
- [ ] Every link and image is absolute (or an in-page `#anchor`):
      `grep -nE '\]\([^h#]|src="[^h]|srcset="[^h]' README.md` is empty.
      Every link resolves on `main`.
- [ ] Read it as a stranger: after the first screen, do you know what eqn
      is, whether it is ready, and how to try it?
