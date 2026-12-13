---
name: tech-blog-writing
description: Write or revise a technical blog post about eqn: a design essay, a release or launch post for r/rust, This Week in Rust or Hacker News, or a retrospective. Use before drafting any post or its title.
---

# Writing a technical blog post

A technical post earns its readers by making one claim and proving it with
code, numbers or a small example the reader can check. Everything else in
this skill follows from that. The readers it is written for (Hacker News,
r/rust, This Week in Rust) are engineers who read the comments before the
post, look for the weakest claim, and say so in public.

This skill is distilled from thirteen posts that did well on Hacker News and
the comment threads under them, read on 2026-12-13, plus the HN and This
Week in Rust submission guidelines. Per-post notes, scores and links are in
[reference.md](reference.md). Read it once before the first post.

## First decide what kind of post it is

Each kind has a different job and a different shape. Do not mix two in one
post; write two posts.

| Kind | Job | Model posts |
| --- | --- | --- |
| Design essay | Change how the reader thinks about one idea | Parse, Don't Validate; What Color Is Your Function?; The Hunt for the Missing Data Type |
| Launch / release | Tell the reader what exists, whether it fits them, and how to try it | Announcing Alacritty; Zero-cost futures in Rust; A 10x Faster TypeScript; ty 1.0 |
| Retrospective | Report what happened, good and bad, with numbers | Fish 4.0: The Fish of Theseus; Why Discord is switching from Go to Rust |
| Walkthrough | Teach by code, one step at a time | A half-hour to learn Rust |

Before writing, fill in three lines and keep them at the top of the draft
until it is done:

1. **Claim.** One sentence the post exists to defend. "Parse, don't
   validate." "Futures compile down to a state machine with no overhead."
   If it takes two sentences, there are two posts.
2. **Reader.** Who arrives knowing what. For eqn: a Rust programmer who
   knows traits and has used SymPy or Mathematica, and who does not know
   what a quotient ring is.
3. **Evidence.** The code, numbers or example that proves the claim. If
   this line is empty, the post is not ready to write.

## Titles

- **State the subject, or state the thesis.** "Zero-cost futures in Rust"
  names the subject. "Parse, Don't Validate" is the thesis as a slogan.
  Both tell the reader what they will get.
- **A clever title must still name the subject.** "What Color Is Your
  Function?" is a famous title, and the top complaints in its thread were
  still "I had no clue this was about async functions." Puns are fine as
  a prefix ("Fish 4.0: The Fish of Theseus") when the rest names the topic.
- **Launch titles follow one pattern:** name, then category, then the one
  differentiator. "Announcing Alacritty, a GPU-accelerated terminal
  emulator". For eqn: "eqn 0.1: a Rust computer algebra library where the
  laws are part of the type" is the shape; tune the words, keep the shape.
- **A number in the title is a promise.** "A 10x Faster TypeScript" works
  because the post opens a table of six real codebases with 9.1x to 13.5x.
  Never put a number in a title that the body does not measure.
- **No adjectives the reader cannot check.** "Modern", "blazingly fast",
  "powerful", "next-generation". Symbolics.jl's "A Modern Computer Algebra
  System for a Modern Language" drew "the advantage of a modern ecosystem
  is overstated"; Warp's "blazingly fast" drew "no benchmarks".

## Openings

The first two sentences state the problem the reader already has, in their
words. The post's answer comes by the end of the first screen.

- Turon: "One of the key gaps in Rust's ecosystem has been a strong story
  for fast and productive asynchronous I/O." Then why the existing option
  (mio) is too low level. Then the claim.
- Hejlsberg: the value of TypeScript in one sentence, then that it does not
  scale to the largest codebases, then the announcement.
- King opens with a confession ("I've struggled to find a concise, simple
  way to explain...") and gives the thesis in bold in the second paragraph.
  A personal opening works when it leads straight to the claim.
- A launch post may open with a TL;DR (ty 1.0): what it is, what it
  replaces, the headline number. Useful when readers arrive from a link
  aggregator and decide in ten seconds.
- **Avoid the long allegory.** "What Color Is Your Function?" reveals its
  real subject 40% of the way in. It worked for one famous writer; readers
  still complained. Use an analogy in a paragraph, not as the frame.

## Structure

### Design essay

1. The problem, concretely, with the smallest example that shows it.
2. The idea, stated once in one sentence (bold is fine).
3. The idea applied to the same example; the example now works.
4. Why the obvious alternatives fall short. Name them and be fair.
5. What the idea costs, and where it does not apply.
6. The idea in practice: a larger, real case.
7. Recap and related reading, including prior art.

King's post follows this almost exactly, and its HN thread argued about
definitions and prior art, never about whether the examples worked.

### Launch / release post

1. What it is, in one sentence, with the differentiator.
2. Why it exists: the gap, and what the reader used before.
3. A quick look: the smallest real program, then one block per capability.
4. How it works, at the depth of one or two design decisions, each with the
   alternative that was rejected and why (Turon on green threads vs raw mio
   vs futures).
5. Status: what works, what is missing, what is a deliberate non-goal,
   what breaks between versions. Say it plainly and early.
6. Evidence for any performance or correctness claim (see below).
7. How to try it (one command), where the docs are, how to help.

### Retrospective

Sections for the good, the bad and the mistakes, each with specifics (Fish:
"The Gripes", "The Mistakes", "The Good", "The Sad"). Numbers for scale:
commits, contributors, lines before and after, time taken. Readers trust a
retrospective in proportion to what it admits.

## Code and examples

- **Short blocks, each led by one sentence that says what it shows.**
  King's blocks are one to three lines, introduced by "Consider the
  following Haskell type signature:" and followed by a paragraph on what
  changed. Ten lines is long; a full program is the exception.
- **Show the failure, then the fix.** "A half-hour to learn Rust" shows a
  snippet, the compiler error as a comment, then the corrected snippet. For
  eqn the equivalent is the rewrite that is refused because the type does
  not declare the law, then the type that does.
- **Results go in the code, as comments or output.** `// prints "true"`,
  the rewritten expression, the factorization. The reader should not have
  to run it to see the point.
- **Every block compiles.** Copy from a doctest or an example that CI runs,
  against the released version. A broken snippet is the cheapest thing for
  a commenter to find.
- **Real code over pseudo-code.** Pseudo-syntax is acceptable only inside
  an explicit analogy, and must be labeled as such.
- **One idea per block.** If a block needs two explanations, split it.

## Evidence and claims

- **A performance claim needs: what was measured, on what machine,
  against what, and a link to reproduce it.** ty 1.0 links benchmark docs
  pinned to a commit and still got "unlabeled graphs" complaints. Turon
  said the workload was "trivial" before anyone else could; it defused the
  objection. Symbolics.jl promised C++-level speed with no numbers and got
  no credit for it. If there is no benchmark, make no speed claim.
- **Compare fairly or not at all.** Name the competitor's version and
  settings. Readers check whether the baseline was tuned (Discord's Go vs
  Rust thread spent much of its length on the Go baseline). Concede where a
  competitor wins (ty conceded Pyrefly on PyTorch).
- **Name the prior art yourself.** The top comment on "Parse, Don't
  Validate" was that it is "Typed Hungarian notation". Hillel Wayne's post
  was praised because it interviewed four experts and listed every language
  that does have graph types. If the idea has a history, the post that
  cites it looks informed; the post that does not looks naive.
- **Hedge where the evidence is thin, and only there.** "I believe",
  "it seems safe to say" in Turon and King sit next to the claims that are
  arguable. A hedge on every sentence reads as having no claim at all.
- **Do not generalize past the sample.** Hillel's thread: "the article is
  too quick with its conclusions". Four interviews support "here is why
  these four think so", not "here is why".

## What HN readers punish

Each of these drew the top criticism in at least one thread in
reference.md.

- Marketing adjectives and "platform" language (Warp, ty's "most
  sophisticated ... in the world").
- Features described in the present tense that are "coming soon" (Warp).
- Speed claims without a benchmark (Symbolics.jl, Warp).
- Sign-up, email, license checks or telemetry to try a tool (Warp,
  Symbolica's phone-home license check). eqn has none; say so if relevant.
- Ambiguous openness: "open" for source-available software (Symbolica:
  "it's not open source" was the top thread). State the license in one
  plain sentence. eqn is open source; name the license.
- Missing features presented as philosophy. Alacritty's "no scrollback,
  use tmux" was the most argued point in its thread. A non-goal is fine;
  give the reason and expect pushback, and do not hide a missing feature
  behind one.
- A strong opening with a weak ending ("Good rant, but ... such a shallow
  conclusion").
- Unclear charts: unlabeled axes, images without numbers in the text.
- Claiming novelty for an old idea.

And what they reward, in the same threads: concrete detail, the author
answering in the comments and conceding real points (Alacritty's author:
"This decision was expected to be polarizing"; Symbolica's author published
a price after being asked), a balanced account of costs (Fish), and code
that teaches something even to a reader who never uses the project.

## Tone

- First person, peer to peer. "I" or "we", never "the user will love".
- Plain declarative sentences. A dry joke is welcome (Fish's "note to
  editor: find an actual award"); jokes do not replace content.
- Concede limits in the same flat voice as strengths: no "unfortunately",
  no apology.
- Full paragraphs. HN's launch guidance asks for paragraphs over bullet
  lists of features.

## Endings

End with something the reader can do or read next: a recap of the claim in
one paragraph and related reading (King), concrete ways to contribute and
where to talk (Turon, Symbolics.jl), or the one-command way to try it. Do
not end with "we hope you're as excited as we are".

## Where the post goes

- **Hacker News.** A blog post is submitted as a normal story, with its own
  title. "Show HN" is only for something people can run, so a Show HN for
  eqn links the repository or docs, not the post, and the author adds a
  first comment: what it is, the backstory, what is different, plainly,
  no marketing. Since 2026 HN's launch guidance says the text should be
  written by hand, not by an LLM. A Claude draft is therefore input for the
  person, never the text that is posted. Do not ask anyone to upvote or
  comment. Be around for the first hours to answer.
- **r/rust.** Post the link with a short self-written comment on what it
  is and what feedback is wanted. Check the subreddit's sidebar rules on
  the day of posting; they were not verified when this skill was written.
- **This Week in Rust.** Project and release news is no longer accepted by
  pull request: the editors pick it from r/rust, so posting there is the
  submission. A design essay can go by pull request to the draft under
  "Observations/Thoughts", and a code-heavy tutorial under "Rust
  Walkthroughs". Link text is the page title; canonical URL without
  tracking parameters. Articles written by an LLM must be disclosed.
- One post per venue per release. Do not repost the same link to HN unless
  something significant changed.

## eqn specifics

- **The first design post defends one claim:** a law the type does not
  declare is a law the rewriter cannot use. Everything in it serves that.
- **Lead with the example from the README:** the same expression rewritten
  under two structures with different laws, giving different results. Then
  show the refusal: a rewrite that needs commutativity on a type that does
  not declare it.
- **Prior art to name before a commenter does:** Axiom/FriCAS categories
  (algebraic structures as a type hierarchy, decades old; a commenter in
  the Symbolics.jl thread suggested building on it), Haskell type classes
  with laws that are not checked, Lean/mathlib where laws are proved, and
  SymPy's assumptions system. Say what eqn takes from each and how it
  differs: laws are declared and tested, not proved. eqn is not a proof
  assistant; say so in the post.
- **No speed claims against SymPy, FLINT or Symbolica** unless a benchmark
  exists, is reproducible, and is linked.
- **Status:** v0.1, analysis and differential geometry crates experimental,
  breaking changes expected in 0.x. Link the issues and milestone instead
  of listing what is missing in prose that will go stale.
- **Math notation:** write the structure first, then the law, then the
  result. Use plain text or code formatting for formulas so the post
  renders the same on every platform it is cross-posted to.

## Checklist before handing a draft over

- [ ] The claim, reader and evidence lines are filled in, then removed.
- [ ] The title names the subject; any number in it is measured in the body.
- [ ] The first two sentences state a problem the reader has.
- [ ] Every code block compiles against the released version and is led by
      one sentence saying what it shows.
- [ ] At least one block shows a failure and then the fix.
- [ ] Every performance claim names what, where, against what, with a link.
- [ ] Prior art is named, with what is different.
- [ ] Status, missing features and non-goals are stated plainly and early.
- [ ] The license is stated in one sentence (launch posts).
- [ ] No unverifiable adjective: grep for modern, powerful, blazing,
      seamless, revolutionary, effortless, simply, just.
- [ ] The ending gives the reader something to do or read.
- [ ] Read the draft as the most skeptical commenter: what is the first
      reply? Answer it in the post, or cut the claim.
- [ ] For HN or r/rust: the person writes the submission text and the first
      comment themselves.
