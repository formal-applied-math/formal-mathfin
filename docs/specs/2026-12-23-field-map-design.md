# The field, in issues and on the blueprint

Status: adopted in outline 2026-12-23; ruin theory is the pilot. This spec carries out uses 3, 4, 5 and 7 of
the [literature atlas](2026-11-25-literature-atlas-design.md) (candidates, issues, open problems, data) and
the map layer of the [research program](2026-12-09-research-program-design.md).

## What it is for

1. A list of the results, definitions and open questions of mathematical finance, each with its place, its
   sources and what it builds on. The list is the blueprint and the issues. There is no third list.
2. A road to each of them: what has to be proved or defined first.
3. The organization of the library checked against how the field itself connects.
4. A place to start for every new paper: what it can build on, and what is missing.

## What the sources hold

Estimates from a random 6,000 of the 24,754 papers, read as plain text (2026-12-23):

| | arXiv (11,978) | other open access (12,776) |
|---|---|---|
| papers with a numbered result | 58% | 47% |
| theorems and propositions | 49,000 | 51,000 |
| lemmas and corollaries | 32,000 | 29,000 |
| definitions | 17,000 | 15,000 |

These count every appearance. The same theorem is restated in many papers, and how many distinct results there
are is not known; the pilot measures it for one area.

**The old papers are the gap.** The collection is wide and recent. Of the 355 works its papers cite at least
100 times, it holds 29. Black–Scholes 1973, Heston 1993 and Delbaen–Schachermayer 1994 are not in it.

## Reading the mathematics exactly

| Source | How it is read | Trust |
|---|---|---|
| arXiv, written in TeX | arXiv's HTML page: every formula carries the author's LaTeX, every theorem and proof is a marked block. `robots.txt` allows it at one page every 15 s, about 50 hours for all | the author's own text |
| arXiv, PDF only; journals; scans | OCR (Marker) | checked before use, below |
| a classic we cannot get | the statement as later papers and books restate it, with the original cited | marked "read from a later source" |

Of 40 random arXiv papers older than December 2023, 32 have a usable HTML page. Of the 470 arXiv papers placed
in ruin theory and insurance, 440 have one. In those the reader (`mathfin_corpus.statements`) found 3,855
theorems, propositions, lemmas and corollaries, all but two with their number; 2,948 with a proof, and 1,979
linked to another statement of the paper by the author's own references. In 170 of the proofs the author marks
no end, so the reader stops at the next heading or statement; the record says so.

**How often the reader is wrong** (100 results compared with the papers, 2026-12-23). No formula in a statement
was wrong. Some numbers differ from the printed ones, because arXiv's HTML numbers a few papers differently. The
first 60 showed proofs that were missed, given to a definition, or left inside the statement. After the repair,
a fresh 40 had two missed proofs, one bare reference read as a proof (now marked as such) and none given to the
wrong result. The error rate of the OCR is still to be measured.

**OCR is measured before it is trusted.** It is run on arXiv papers whose LaTeX we have, and its error rate per
formula is reported. An OCR statement reaches an issue only after a second reading against the image of the page.

**The old papers, in order:** free copies of the works cited most (326 of the 1,026 looked up have one, 103 are
on arXiv); then another version of the same work, such as a working paper, a thesis or an author's page; then
restatements. There is no journal subscription. Each of the 1,026 is cited by at least 50 papers of the
collection, so its theorems can usually be read in several of them. A statement read this way needs two
independent sources that agree on its hypotheses and conclusion. The issue names them, credits the original, and
keeps `needs:reading` until someone checks the original.

## One record per family of results

The private index keeps every statement and proof in full, with paper, version, number and page. Most papers
may not be republished, so the public record is written in our words, and quotes only papers whose licence
allows it.

- **A node and an issue** for each family: one head theorem, and the variants the literature has of it. Mathlib,
  Formal Conjectures and matheconlib were looked at (2026-12-23), and none formalizes every variant. The node
  states the head. A definition, a conjecture or an open question that stands alone is a family of one.
- **The variants** are a table in the issue, each with its source and one mark: *follows* from the head or from
  another variant; *own proof*, a target of its own when someone takes it; *replaced* by a later result, which is
  named; *not taken*, with the reason. A variant gets its own node when its proof is started or another node
  uses it.
- **Lemmas that serve one theorem** are listed in that theorem's issue, not given their own. The blueprint keeps
  its rule that a node is a landmark, a joint or a shared definition.
- **`uses`** comes from the authors' references, inside the paper and across papers, then is read by a person or
  an agent before it becomes an edge.

## Every result has an issue, ready or not

The issue says how far the result is. The label is computed from the node's `uses` and written by
`blueprint-sync` like the `area:` labels, so it moves by itself when a definition lands.

| Label | Meaning |
|---|---|
| `needs:definition` | an object in the statement is not in the library or in Mathlib |
| `needs:result` | the statement can be written, and a result it builds on is not proved |
| `needs:reading` | the statement has not been checked against its source |
| none of these | everything it builds on is proved |
| `open-problem` | not proved in the literature |

`status:ready` stays a person's decision. An issue carries the statement, its sources with page and number, what
it needs, what needs it, and when it is done. Each area has a tracking issue. Work is chosen by how many other
results wait for a node.

The frontier file is split by area (`docs/blueprint_frontier/<area>.toml`) before it grows, and the tree draws
an area's unproved results only when the area is opened. Issues are opened one area at a time, because everyone
who watches the repository is notified of each.

## Open problems

[UnsolvedMath](https://huggingface.co/datasets/ulamai/UnsolvedMath) (Ulam AI, 17,614 published problems) is the
model. What we take from it:

- stable identifiers, and a duplicate that points to the record it repeats;
- the source's wording kept beside the cleaned statement (ours stays private when the licence requires it);
- five difficulty levels, and collections (a survey, a workshop, an author's list);
- a status with its date and its evidence: a published solution, or a claim nobody has refereed;
- solved problems stay on the list.

Our catalogue has the identifiers, the dates and the sources already. It gains the difficulty level, the
collection, the kind of evidence and the duplicates.

1,340 papers mention an open problem or question and 1,090 a conjecture. Each is a lead. It becomes a record
after a search for a later solution, and only if it states a mathematical question.

## A base for new papers

Given a paper, `coverage` lists each statement with the library's declaration for it, or what is missing, and
writes a starting project that imports `MathFinLib` at a fixed release. It uses the same index and matching, so it
comes after the pilot.

## The pilot: ruin theory

`risk/insurance` has 9.8% of the literature and 0.5% of the library's entries. 2,497 papers are placed in it, 470
on arXiv, so it also tests the OCR.

1. Read the 470 (440 are read, 2026-12-23), and repair the OCR run, which converted nothing in December.
2. Measure: 100 random statements compared with the PDF by two independent readers; OCR against LaTeX.
3. Group the statements into families, and have two readers judge a sample of the groups. The first three, on
   ruin probabilities, cover 29 variants: 2 in the library, 10 that follow, 14 with their own proof, 2 replaced
   and 1 not taken.
4. Write the nodes, the `uses` edges and the issues of the area, and the open questions as catalogue records.
5. Compare the area's shape with the library's modules, and write down what should move.

**Exit:** the error rates are reported; every distinct theorem of the area's ten founding works is in a family or is
listed with the reason it is in none; the area's issues are open with their labels. The next areas are dynamic
choice and market microstructure, the two next largest gaps, if the error rates allow it.
