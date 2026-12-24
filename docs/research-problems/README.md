# Mathematical-finance research problems

This catalogue records precise research questions in mathematical finance, each with a
self-contained statement, dated sources and a resolution search. It is written for a researcher
choosing a problem and for an agent looking for well-posed open questions. The records are in
[problems.json](problems.json); the table below summarises them. The
[issue index](https://github.com/formal-applied-math/mathfinlib/issues/177) is the discussion
entry point.

## Which artefact owns what

Four artefacts concern mathematics the library has not proved. Each has one job.

| Artefact | What it holds | Owns |
|---|---|---|
| [problems.json](problems.json) (`MF-OP-NNN`) | Open problems of the field, as dated records | the question, its mathematical status, its sources |
| [`docs/blueprint_frontier.toml`](../blueprint_frontier.toml) | The [frontier](../glossary.md#frontier): results and definitions the library intends to prove or build, stated in words | the plan for the library |
| [`MathFinLibFrontier/`](../../MathFinLibFrontier.lean) | Lean statements of either kind, each closed by `sorry` | the formal statement |
| [open-problems.md](../open-problems.md) | The earlier survey and the pool of unverified candidates | leads not yet admitted |

The links run as follows. A record's `formalization.lean_statement` carries `blueprint`, the label
of the frontier node that names the question; `needs`, the labels of frontier definitions that
must exist before the question can be stated in Lean; and, once it is stated, `lean`, the name of
the theorem in `MathFinLibFrontier/`. The frontier node carries the same name in its own `lean`
field. `tests/test_research_problems.py` checks every link in both directions.
`MathFinLibFrontier` is a library target of `lakefile.lean` and a default target, so a plain
`lake build` elaborates it and prints one `declaration uses 'sorry'` warning per statement. The
umbrella `MathFinLib` does not import it, and the axiom audits do not see it.

## How a problem is admitted

A problem enters as a record with these parts.

- A statement that stands alone: the objects, the hypotheses and the question, with
  `statement_origin` saying whether it is a source's own question or a formulation of a stated
  extension or residual case.
- Sources, each with a locator, a role and a finding. The newest source that treats the question
  as open is dated in `review.latest_openness_evidence_date`.
- A resolution search: the queries run, the nearby results checked, and the conclusion. It covers
  arXiv, the web and GitHub, where some papers appear first: the ID of the record and three to five
  searches on its key words, with their date. GitHub does not search inside PDF files, so the
  record says what was searched, never that no other proof exists. The search date `review.checked_at` never refreshes the date of the evidence.
- A `blueprint` node on the frontier. A question the frontier does not yet name gets a frontier
  entry first.

A question without a proof-or-counterexample form, such as a debate or a programme, is not
admitted. A question whose Lean statement is not yet possible is admitted all the same:
`lean_statement.status` records that, and it never decides whether a problem is catalogued.

## What the statuses mean

`mathematical_status` is a claim about the field:

- `open`: a scoped question with dated supporting evidence and a resolution search.
- `resolution_reported`: a paper claims to settle it and this catalogue has not checked the
  proof. The record says so and stays at this status until the claim is checked.
- `solved`: a resolution supported by the recorded evidence. A faithful kernel-checked proof
  qualifies.

`formalization.status` and `formalization.lean_statement.status` are claims about this
repository, independent of the first. A known theorem can need formalization, and an open
conjecture can have a formal statement. `lean_statement.status` is one of:

- `stated`: a `sorry`-closed theorem in `MathFinLibFrontier/`, named in `lean` and by the record's
  `blueprint` node. A proof of the theorem, or of its negation where the record says so, settles
  the problem.
- `statable`: every object exists in the library and the statement is not yet written.
- `blocked`: the frontier definitions in `needs` do not exist yet. They are what the library
  builds next; `python3 -m tools.verify.research_problems needs` ranks them.
- `not_a_proposition`: the question asks for a theory, hypotheses or a criterion. `needs` lists
  the objects candidate answers use.
- `proved`: the record is solved and the proof is in `MathFinLib/`, named in `declarations`.

## How to propose a problem

Open an issue labelled `open-problem` and `status:research`, with the statement, the sources and
the searches run, and a body line `Blueprint: <label>` naming the frontier node it advances. The
`status:research` label keeps it outside the `status:ready` implementation queue. The
maintainers add the record to `problems.json` after review. A lead that has no source asserting
openness belongs in the earlier survey until it has one. When a formalization task is scoped,
open a linked `type:proof` issue.

## How a solution is recorded

A solution to a stated problem is a proof of the `MathFinLibFrontier` theorem. It moves into
`MathFinLib/`, is tagged in `MathFinLib/Blueprint.lean` under the frontier label, and the frontier
entry is deleted. The pinned statement moves unchanged to `Catedra/<ID>/Challenge.lean`, beside
`Catedra/<ID>/Solution.lean`, which restates it and proves it from the `MathFinLib` theorem:
`lake comparator` (`comparator/<ID>.json`, `.github/workflows/comparator.yml`) checks that the two
state the same theorem, every month as well as at delivery. The record then becomes `solved` with its
Lean declarations listed, its `history` gains the date and reason, and the record is never
removed. A solution that arrives as a paper without a Lean proof is recorded as
`resolution_reported` until it is checked.

Who proved what is part of the record:

- Before a record becomes `solved`, the search for earlier proofs is run again, GitHub included
  (`tests/test_research_problems.py`), and every comment on the pull request and on the issue of
  the problem is read just before the merge. A claim of an earlier proof is settled first.
- The first written proof is a source with its author, its date and a link to the exact version,
  also when the Lean proof was found without it. `credit` in the record names that author and the
  author of the Lean proof, each with a link, and the website shows both. The record also says
  whether the proof on paper was checked here or only its statement compared.
- "First" and "new" are written only with the search that supports them.

IDs are permanent. The record and its issue are
updated together.

## Catalogue

Last literature review: 2026-11-19 (round 6, [audit](audit-2026-11-19.md)). MF-OP-004, MF-OP-010 and
MF-OP-012 were reviewed again on 2026-12-23, and MF-OP-019 was added that day. Of the nineteen records
six are open questions, four have a reported resolution that is not checked here (MF-OP-003,
MF-OP-009, MF-OP-010 and MF-OP-018), and nine have a proof in this library. Of MF-OP-010 the
aggregation half is proved here. Two are stated in Lean, closed by `sorry`, in
`MathFinLibFrontier/OpenProblems/`: MF-OP-016 and MF-OP-019. An `open` status records a
sourced assessment as of its review date. The [first audit](audit-2026-10-21.md) explains the
first batch.
A [note on MF-OP-005](semistatic-entropy-obstruction.md) gives a two-date example whose only
calibrated equivalent martingale measure has infinite entropy.

| Stable ID | Problem | Mathematics | Lean in this repository | Needs | Issue |
|---|---|---|---|---|---|
| MF-OP-001 | Pathwise uniqueness for the square-root rough-Heston variance equation | open | blocked | `def:stochastic-volterra-equation` | [#326](https://github.com/formal-applied-math/mathfinlib/issues/326) |
| MF-OP-002 | Physical Stefan uniqueness when jumps accumulate at time zero | open | blocked | `def:supercooled-stefan-solution` | [#327](https://github.com/formal-applied-math/mathfinlib/issues/327) |
| MF-OP-003 | Relaxed equilibrium existence with action-dependent diffusion under time inconsistency | resolution reported | not one proposition | `def:relaxed-controlled-diffusion` | [#328](https://github.com/formal-applied-math/mathfinlib/issues/328) |
| MF-OP-004 | Integrable Schrödinger potentials for continuum SPX/VIX calibration | solved | proved | — | [#329](https://github.com/formal-applied-math/mathfinlib/issues/329) |
| MF-OP-005 | A semistatic FTAP for calibrated equivalent martingale measures with finite entropy | open | not one proposition | — | [#330](https://github.com/formal-applied-math/mathfinlib/issues/330) |
| MF-OP-006 | Convexity of the American-put exercise boundary for 0 <= q <= r | solved | proved | — | [#175](https://github.com/formal-applied-math/mathfinlib/issues/175) |
| MF-OP-007 | Explicit semialgebraic certificate for the full SVI no-butterfly domain | solved | proved | — | [#174](https://github.com/formal-applied-math/mathfinlib/issues/174) |
| MF-OP-008 | Uniqueness of the one-period Gaussian Kyle equilibrium | solved | proved | — | [#537](https://github.com/formal-applied-math/mathfinlib/issues/537) |
| MF-OP-009 | Does the expected signature determine the law of the signature of Brownian motion stopped at a domain exit time? | resolution reported | blocked | `def:path-signature`, `def:brownian-signature` | [#545](https://github.com/formal-applied-math/mathfinlib/issues/545) |
| MF-OP-010 | Robust American hedging duality for non-càdlàg payoffs under semimartingale-characteristic uncertainty | resolution reported | blocked | `def:nondominated-model` | [#546](https://github.com/formal-applied-math/mathfinlib/issues/546) |
| MF-OP-011 | A mimicking Markov martingale for every peacock, Markov for the raw filtration | solved | proved | — | [#547](https://github.com/formal-applied-math/mathfinlib/issues/547) |
| MF-OP-012 | Uniqueness for the Zakai equation of singular-control filtering when control jumps accumulate | solved | proved | — | [#548](https://github.com/formal-applied-math/mathfinlib/issues/548) |
| MF-OP-013 | The optimal local control on the free boundary of the dividend problem for n ≥ 2 insurers | open | not one proposition | — | [#549](https://github.com/formal-applied-math/mathfinlib/issues/549) |
| MF-OP-014 | The duality l(L^∞) = E' for the robust multi-period binomial model | solved | proved | — | [#550](https://github.com/formal-applied-math/mathfinlib/issues/550) |
| MF-OP-015 | The k^{3/2} correction to the right tail of absorbed SABR for ρ < 0 | solved | proved | — | [#551](https://github.com/formal-applied-math/mathfinlib/issues/551) |
| MF-OP-016 | Complete mixability of the uniform law on a convex body of ℝ^d for n ≥ d + 1 | open | stated (`sorry`) | — | [#552](https://github.com/formal-applied-math/mathfinlib/issues/552) |
| MF-OP-017 | Complete mixability of absolutely continuous laws on a bounded interval for all large n | solved | proved | — | [#553](https://github.com/formal-applied-math/mathfinlib/issues/553) |
| MF-OP-018 | When do the sums with given marginals have a smallest element in convex order? | resolution reported | not one proposition | — | [#554](https://github.com/formal-applied-math/mathfinlib/issues/554) |
| MF-OP-019 | Pathwise uniqueness for a diffusion in the unit ball with weak mean reversion | open | stated (`sorry`) | — | [#1012](https://github.com/formal-applied-math/mathfinlib/issues/1012) |

### Who solved what

- MF-OP-004: first public written account by [Zhouding Liu](https://github.com/ffxrqyzby954-create/SPX-VIX-Integrable-Schrodinger-Potentials/commit/7ba591123e8d746ac93c58099f3b38d4f7d8c2cc); Lean proof by [axknxla](https://github.com/formal-applied-math/mathfinlib/pull/946).
- MF-OP-006: Lean proof by [Robert Martin](https://github.com/formal-applied-math/mathfinlib/blob/main/MathFinLib/Models/BlackScholes/American/Stopping/Regularity/PhysicalBoundaryConvexity.lean).
- MF-OP-007: Lean proof by [Robert Martin](https://github.com/formal-applied-math/mathfinlib/blob/main/MathFinLib/Models/ModelFree/SVI/Certificate/DomainFormula.lean).
- MF-OP-008: first public written account by [Monteiro and Tourky](https://cbe.anu.edu.au/researchpapers/econ/wp708.pdf); earlier Lean proof by [Ali Shehral](https://github.com/shehral/kyle-uniqueness-lean) (3 November 2026); Lean proof in this library by [Alfredo Garcia](https://github.com/formal-applied-math/mathfinlib/pull/740).
- MF-OP-011: first public written account by [Zhouding Liu](https://zenodo.org/records/25405693); Lean proof by [axknxla](https://github.com/formal-applied-math/mathfinlib/blob/main/MathFinLib/Probability/Martingales/Kellerer/RawFiltration.lean).
- MF-OP-012: first public written account by [Zhouding Liu](https://github.com/ffxrqyzby954-create/Calvia-Ferrari-Zakai-Equation-Uniqueness/commit/500b5b24b0676744e7ed110e0b7cdfd0894cd7ff); Lean proof by [axknxla](https://github.com/formal-applied-math/mathfinlib/pull/945).
- MF-OP-014: Lean proof by [axknxla](https://github.com/formal-applied-math/mathfinlib/blob/main/MathFinLib/Models/Binomial/RobustDuality.lean).
- MF-OP-015: first public written account by [Zhouding Liu](https://github.com/ffxrqyzby954-create/Absorbed-SABR-Right-Tail/blob/ad7f69ca31f19b5b78493f81362445575390a37e/SABR.pdf); Lean proof by [axknxla](https://github.com/formal-applied-math/mathfinlib/pull/910).
- MF-OP-017: first public written account by [Shmalo](https://zenodo.org/records/24070253); Lean proof by [Raphael Coelho](https://github.com/formal-applied-math/mathfinlib/blob/main/MathFinLib/Risk/CompleteMixability/LargeN.lean).

The searches of MF-OP-006, 007, 008 and 017 were extended to GitHub on 23 December 2026, after they
were marked solved. That is how Ali Shehral's proof was found. For MF-OP-014 the searches found no
earlier proof.

## Record conventions

- IDs are permanent. Reordering, a revised title, or a solution never changes an ID.
- `statement` contains Markdown and LaTeX; `statement_origin` distinguishes an
  author's question from a formulation of a stated extension or residual case.
- `area` and `tags` describe the subject. `difficulty` stays `unassessed` unless
  a named assessment supports it. The GitHub `difficulty:hard` label describes
  the expertise required, not a calibrated estimate of how hard the problem is.
- `mathematical_status` and `formalization.status` answer different questions.
  A known theorem can need formalization; an open conjecture can have a formal statement.
- Every source has a locator, role, and finding. `review.checked_at` is the search
  date; `latest_openness_evidence_date` is the date of the actual source. A new
  search never silently refreshes an old openness assertion.
- `known_results`, `nearby_results_checked`, and `resolution_searches` record the
  boundary of the claim and make later reviews reproducible.
- `history` retains status changes. Solved entries remain in the catalogue.
  `resolution_reported` records an unchecked claim, regardless of how it was produced.
  A faithful kernel-checked proof qualifies as solved.
- `formalization.lean_statement` says whether the question can be stated in Lean against the
  library: `stated` (a `sorry`-closed theorem in `MathFinLibFrontier/`, named in `lean` and by the
  record's `blueprint` node), `statable`, `blocked` (by the frontier nodes in `needs`),
  `not_a_proposition` (the question asks for a theory, hypotheses or a criterion; `needs` lists
  the objects candidate answers use), or `proved`. It never decides whether a problem is
  catalogued. A blocked problem stays, and its `needs` are what the library builds next:
  `python3 -m tools.verify.research_problems needs` ranks them, and
  `tests/test_research_problems.py` keeps the links real.
- The cátedra's fields (`docs/specs/2026-11-20-catedra-design.md`, `tools/verify/catedra.py`):
  `formalization.lean_statement.pinned` is the merge that pinned a statement (`commit`, `pr`) and
  `statement_sha256`, the hash of its text, so a statement changes only through a pull request
  that says why and updates the hash; `review.referee` is the Referee's verdict on faithfulness
  (`verdict`, `date`, `comment`). Every stated problem has a comparator config
  `comparator/<ID>.json`. `python3 -m tools.verify.catedra check` holds them, and the attempt log.
- The attempt log, [attempts.jsonl](attempts.jsonl), has one row per chair run, successes and failures
  alike: `date`, `chair`, `model` (the id the evidence names, else null), `target` (a record id
  or `#<issue>`), `issue`, `outcome` (`statement`, `verdict`, `plan`, `proof`, `partial` for a
  conditional theorem or a reduction, `numerics`, `counterexample`, `gap` for a gap found in a
  claimed proof, `nothing` for a run that produced nothing usable), `tokens` (null when not
  recorded), `link` and a short factual `note`. A record holds no attempt count: it is read off
  the log (`python3 -m tools.verify.catedra status <ID>`). Rows before 2026-12-09 were
  backfilled from the issue comments, the pull requests, the discovery experiments' commits and the
  foundry's run telemetry (a `cal-bk-N` target there is issue `#N`); a
  field the evidence does not give is null. A human contributor's proof is not a chair run and
  has no row.
- A partial result (a conditional theorem, a reduction, numerics) is an attempt: it goes on the
  issue and in the log, never into `known_results` or the status
  (`docs/specs/2026-12-09-research-program-design.md` §5).
- `python3 -m tools.verify.catedra next` names the next chair for every open record and every
  open `status:ready` issue that is no record's own.
- The scheduled runner, [catedra.yml](../../.github/workflows/catedra.yml), runs one chair a day
  headless on a GitHub runner: `catedra pick` chooses the least-attempted Lean work item (a
  question worked on paper waits for a session), `catedra brief` gives the chair its task, and
  `catedra log` writes its row. A verified source change opens a draft for review.
  Partial results leave only a note and a row on the `catedra/log` branch. Two consecutive
  partial or empty attempts by a chair retire that pairing from automatic selection until
  a new step or an explicit retry. Work already claimed by an open PR stays reserved.
  A crash, a missing result or a malformed report delivers
  nothing and fails the run, as does an empty queue. A chair out of turns is logged as
  `nothing`. A failed run comments on the open issue "cátedra runner is failing", and the next
  green run closes it (§5 of the design, "The runner reports only what happened").
- The [private Codex queue](../../tools/replay/README.md) runs scoped library improvements
  against fixed downstream uses. Its author and reviewers work in separate snapshots.
  It can leave a reviewed patch for the maintainer and has no publishing step.
- `issue_number` and `issue_url` connect records to GitHub. This table is a summary of the JSON.

The organization draws on [Ulam AI's UnsolvedMath](https://huggingface.co/datasets/ulamai/UnsolvedMath):
stable IDs, mathematical statements, subject metadata, provenance, and dated reviews.
The records here were researched independently; no Ulam problem text was imported.

The [older survey](../open-problems.md) retains additional leads. Its unreviewed entries are not
part of this dated batch.
