# Three READMEs, read closely

Read from each project's default branch on 2026-12-13. The projects will
change their READMEs; the lessons below are about structure, not wording.

## Zed (50 lines)

Structure: title, 2 badges, one sentence, screenshot, then Installation,
Developing Zed, Contributing, Licensing, Sponsorship.

What it does well:

- **The one sentence carries credibility.** "A high-performance,
  multiplayer code editor from the creators of Atom and Tree-sitter." The
  reader learns the category, the two differentiators, and why to trust
  it, in one line.
- **A picture instead of a feature list.** For an application the
  screenshot is the quick look.
- **Brevity by delegation.** Install, build-per-OS and contribution details
  are each one link. The README never competes with the docs.
- **Honest gaps with a pointer.** "Other platforms are not yet available:
  Web (tracking discussion)". The "not yet" is safe because it links to
  where its status lives.
- **Contributor troubleshooting.** The licensing section tells a
  contributor exactly what to change when the license check fails in CI.
- **Plain disclosure.** Sponsorship says who receives the money and that
  there are no perks.

What it costs: nothing on how to use the editor once installed; it relies
entirely on the website.

## Bevy (131 lines)

Structure: logo, 5 badges, What is Bevy?, WARNING, Design Goals, About,
Docs, Community, Contributing, Getting Started, Fast Compiles, Cargo
Features, Thanks, License.

What it does well:

- **"What is Bevy?" as a heading, answered in one sentence**, then
  "free and open-source forever".
- **The WARNING section, second.** Early stage, missing features, sparse
  docs, a breaking release about every three months, migration guides that
  may not be easy, MSRV close to latest stable. "Use only if you are
  willing to work in this environment." The reader can stop here with no
  time lost. This is the model for a 0.x library.
- **Design goals as a scannable list.** Six bold keywords (Capable, Simple,
  Data Focused, Modular, Fast, Productive), each with one sentence. They
  are values, so they stay true across releases.
- **Annotated links.** Every docs link says what it is for: "The best place
  to start learning Bevy", "great for digging into specific concepts".
- **The smallest real program.** A `main` of three chained calls that
  opens a window, after a two-command way to run an example.
- **The license section explains the choice** and links the reasoning,
  then states the contribution terms.

What it costs: Getting Started sits below Community and Contributing, so a
first-time user scrolls past contributor material to reach code.

## SurrealDB (464 lines)

Structure: hero image, 16 badges in three rows, a row of social
icons, What is SurrealDB?, key features, Contents, Features checklist,
Documentation, Getting started (SDK logos), Cloud, Installation per
platform, Quick look, Why SurrealDB? (ten illustrated subsections),
Community, Contributing, Security, License.

What it does well:

- **Quick look.** About ten short SurrealQL blocks, each led by one
  sentence ("Store dynamically computed fields which are calculated when
  retrieved."). Each block proves one capability. This is the strongest
  section of the three READMEs and the pattern to borrow.
- **Install per channel, one command each,** with the nightly and beta
  variants as a second command under the same heading.
- **A Security section** that says where to report a vulnerability instead
  of opening a public issue.
- **The license section** separates which code is under which license.

What it costs:

- **Two screens before any content.** Badges for downloads in five
  ecosystems and five social networks answer no question a new reader has.
- **The same feature list three times**: key features, the Features
  checklist, and the Why SurrealDB? subsections, each in different words.
- **Adjectives instead of evidence** in the Why section ("effortlessly",
  "no pain", "ready for production in minutes not months"). None of it can
  be checked, and the Quick look already showed the real capabilities.
- **Image-heavy headings** (an SVG per heading) that do not render in
  every viewer and make the source hard to edit.
- A "coming soon" (GraphQL) inside prose, with no link, which goes stale.

## What the three agree on

| Question the reader asks  | Zed                 | Bevy                  | SurrealDB              |
| ------------------------- | ------------------- | --------------------- | ---------------------- |
| What is it?               | First sentence      | First sentence        | First paragraph        |
| Should I care?            | Screenshot          | Design goals          | Key features           |
| Is it ready?              | "Not yet" + link    | WARNING section       | (implied by Cloud)     |
| How do I get it?          | One link per OS     | Setup guide + command | One command per OS     |
| What does use look like?  | Screenshot          | Minimal program       | Quick look snippets    |
| Where next?               | Docs links          | Annotated docs links  | Docs links             |
| May I use it?             | License + CI help   | License + reasoning   | License per component  |

The skeleton in SKILL.md is this table's rows in order, taking from each
project the column where it is strongest: Zed's brevity and first sentence,
Bevy's status section, design goals and annotated links, SurrealDB's quick
look and install blocks.
