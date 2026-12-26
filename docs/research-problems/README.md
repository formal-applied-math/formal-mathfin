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

MF-OP-006 and MF-OP-007 predate the comparator convention. Their library theorems are listed
below. Each subsequent solved record has an `archive_sha256` for the archived Lean source and the
named comparator goals. The catalogue gate checks it and both files. Run
`python3 -m tools.verify.catedra hash <ID>` to display the archive digest when reviewing a change.
The record’s history describes whether a pin existed before the proof.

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

Last literature review: 2026-12-25 (round 7, [audit](audit-2026-12-25.md)), which added MF-OP-020 to
MF-OP-119 from the questions that papers call open. MF-OP-001 to MF-OP-018 were reviewed on
2026-11-19 ([audit](audit-2026-11-19.md)), and MF-OP-002, MF-OP-004, MF-OP-010 and MF-OP-012 again in
December 2026. Of the 119 records 77 are open questions, 28 have a reported resolution that is not
checked here, and fourteen have a proof in this library. Of MF-OP-010 the aggregation half is proved here.
One is stated in Lean, closed by `sorry`, in `MathFinLibFrontier/OpenProblems/`: MF-OP-016. An `open`
status records a sourced assessment as of its review date. The [first audit](audit-2026-10-21.md)
explains the first batch.
A [note on MF-OP-005](semistatic-entropy-obstruction.md) gives a two-date example whose only
calibrated equivalent martingale measure has infinite entropy.

| Stable ID | Problem | Mathematics | Lean in this repository | Needs | Issue |
|---|---|---|---|---|---|
| MF-OP-001 | Pathwise uniqueness for the square-root rough-Heston variance equation | open | statable | — | [#326](https://github.com/formal-applied-math/mathfinlib/issues/326) |
| MF-OP-002 | Physical Stefan uniqueness when jumps accumulate at time zero | resolution reported | blocked | `def:supercooled-stefan-solution` | [#327](https://github.com/formal-applied-math/mathfinlib/issues/327) |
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
| MF-OP-019 | Pathwise uniqueness for a diffusion in the unit ball with weak mean reversion | solved | proved | — | [#1012](https://github.com/formal-applied-math/mathfinlib/issues/1012) |
| MF-OP-020 | Pathwise uniqueness for the density SPDE of one-dimensional super-Brownian motion | resolution reported | blocked | `def:branching-density-spde` | [#1360](https://github.com/formal-applied-math/mathfinlib/issues/1360) |
| MF-OP-021 | Sharp range of pathwise uniqueness for the stochastic heat equation with stable branching | resolution reported | blocked | `def:branching-density-spde` | [#1358](https://github.com/formal-applied-math/mathfinlib/issues/1358) |
| MF-OP-022 | Continuity of all stochastic convolutions and finite variation of the integrator | open | statable | — | [#1359](https://github.com/formal-applied-math/mathfinlib/issues/1359) |
| MF-OP-023 | Non-uniqueness for Brownian mean-field equations with drift E h(X_t) and unbounded h | open | statable | — | [#1362](https://github.com/formal-applied-math/mathfinlib/issues/1362) |
| MF-OP-024 | Stationary solutions of the Langevin equation when the noise has only finite log-moments | open | statable | — | [#1363](https://github.com/formal-applied-math/mathfinlib/issues/1363) |
| MF-OP-025 | Efficient couplings of geometric Brownian motions with positive relative drift | open | statable | — | [#1364](https://github.com/formal-applied-math/mathfinlib/issues/1364) |
| MF-OP-026 | Lower bounds for adaptive strong approximation of SDEs with fractional Sobolev drift | open | blocked | `def:adaptive-brownian-approximation` | [#1365](https://github.com/formal-applied-math/mathfinlib/issues/1365) |
| MF-OP-027 | Integrable solutions of backward equations whose generator is almost linear in z | open | statable | — | [#1366](https://github.com/formal-applied-math/mathfinlib/issues/1366) |
| MF-OP-028 | Pathwise uniqueness for Filipović's discounted square-root model | resolution reported | statable | — | [#1369](https://github.com/formal-applied-math/mathfinlib/issues/1369) |
| MF-OP-029 | Signature asymptotics recover the length of a tree-reduced path | resolution reported | blocked | `def:path-signature` | [#1371](https://github.com/formal-applied-math/mathfinlib/issues/1371) |
| MF-OP-030 | Uniqueness of the calibrated local-stochastic volatility model from a deterministic spot at large volatility ratios | open | blocked | `def:calibrated-lsv-solution` | [#1372](https://github.com/formal-applied-math/mathfinlib/issues/1372) |
| MF-OP-031 | Uniqueness for the calibrated model with a two-valued volatility factor | resolution reported | blocked | `def:calibrated-lsv-solution` | [#1373](https://github.com/formal-applied-math/mathfinlib/issues/1373) |
| MF-OP-032 | Moments of the rough Bergomi price under positive spot-volatility correlation | open | blocked | `def:rough-bergomi-model` | [#1374](https://github.com/formal-applied-math/mathfinlib/issues/1374) |
| MF-OP-033 | Exponential moments of the log price under faster than linear Gaussian volatility | open | statable | — | [#1375](https://github.com/formal-applied-math/mathfinlib/issues/1375) |
| MF-OP-034 | Martingale property and price moments under Volterra volatility with exponential growth | open | blocked | `def:gaussian-volterra-process` | [#1376](https://github.com/formal-applied-math/mathfinlib/issues/1376) |
| MF-OP-035 | Strict local martingality in rough log-normal volatility with quadratic drift | resolution reported | blocked | `def:rough-lognormal-sv` | [#1377](https://github.com/formal-applied-math/mathfinlib/issues/1377) |
| MF-OP-036 | Strict positivity of rough log-normal volatility | open | blocked | `def:rough-lognormal-sv` | [#1378](https://github.com/formal-applied-math/mathfinlib/issues/1378) |
| MF-OP-037 | Martingale property of the four-factor path-dependent volatility price | open | blocked | `def:four-factor-pdv` | [#1379](https://github.com/formal-applied-math/mathfinlib/issues/1379) |
| MF-OP-038 | Negative moments of the integrated conditional variance in the Jacobi model | open | blocked | `def:jacobi-volatility` | [#1380](https://github.com/formal-applied-math/mathfinlib/issues/1380) |
| MF-OP-039 | Densities of Feller random measures and square-integrable kernels | open | blocked | `def:feller-random-measure` | [#1381](https://github.com/formal-applied-math/mathfinlib/issues/1381) |
| MF-OP-040 | Convex order of realized variance for Lévy processes with asymmetric jumps | open | statable | — | [#1382](https://github.com/formal-applied-math/mathfinlib/issues/1382) |
| MF-OP-041 | The Fukasawa threshold of raw SVI lies strictly above the positivity boundary | resolution reported | statable | — | [#1383](https://github.com/formal-applied-math/mathfinlib/issues/1383) |
| MF-OP-042 | Does a ceiling on the eigenvalues change the horizon for relative arbitrage on the simplex? | open | statable | — | [#1384](https://github.com/formal-applied-math/mathfinlib/issues/1384) |
| MF-OP-043 | What is the critical horizon for relative arbitrage in entropy-volatile markets? | resolution reported | statable | — | [#1386](https://github.com/formal-applied-math/mathfinlib/issues/1386) |
| MF-OP-044 | Is there one arbitrage strategy for all volatile three-stock markets below the quadratic horizon? | resolution reported | statable | — | [#1387](https://github.com/formal-applied-math/mathfinlib/issues/1387) |
| MF-OP-045 | Do finite-horizon optimal arbitrages converge to the robust growth-optimal wealth without extra conditions? | open | statable | — | [#1388](https://github.com/formal-applied-math/mathfinlib/issues/1388) |
| MF-OP-046 | Does every non-exploding principal eigenfunction measure belong to the robust growth class? | open | statable | — | [#1389](https://github.com/formal-applied-math/mathfinlib/issues/1389) |
| MF-OP-047 | Is the drift term of a concave portfolio generating function a covariation when the market has a deflator? | open | statable | — | [#1390](https://github.com/formal-applied-math/mathfinlib/issues/1390) |
| MF-OP-048 | Is the law of the rank volatility stabilized market model unique? | open | blocked | `def:rank-based-diffusion` | [#1391](https://github.com/formal-applied-math/mathfinlib/issues/1391) |
| MF-OP-049 | Can a rank-based diffusion have a strong solution after three particles collide? | open | blocked | `def:rank-based-diffusion` | [#1392](https://github.com/formal-applied-math/mathfinlib/issues/1392) |
| MF-OP-050 | Is the capital distribution curve of the pure hybrid market always convex? | open | blocked | `def:rank-based-diffusion` | [#1393](https://github.com/formal-applied-math/mathfinlib/issues/1393) |
| MF-OP-051 | Are the necessary conditions on the behavioural parameters also sufficient in discrete time? | open | blocked | `def:prospect-theory-value` | [#1395](https://github.com/formal-applied-math/mathfinlib/issues/1395) |
| MF-OP-052 | Does delayed linear-feedback trading stay solvent up to the necessary gain threshold? | resolution reported | statable | — | [#1397](https://github.com/formal-applied-math/mathfinlib/issues/1397) |
| MF-OP-053 | Exponential convergence of the Bass gradient flow in dimension two and higher | resolution reported | blocked | `def:bass-functional` | [#1396](https://github.com/formal-applied-math/mathfinlib/issues/1396) |
| MF-OP-054 | Do projections decide convex order between a Gaussian and a mixture of three or more Gaussians? | resolution reported | statable | — | [#1398](https://github.com/formal-applied-math/mathfinlib/issues/1398) |
| MF-OP-055 | Does the best two-date martingale coupling also dominate earlier averaging dates? | open | statable | — | [#1399](https://github.com/formal-applied-math/mathfinlib/issues/1399) |
| MF-OP-056 | Integrable potentials for the martingale Schrödinger bridge without the separation assumption | open | blocked | `def:martingale-schrodinger-bridge` | [#1400](https://github.com/formal-applied-math/mathfinlib/issues/1400) |
| MF-OP-057 | Is C-monotonicity sufficient for optimality when the weak transport cost is upper semicontinuous? | open | blocked | `def:weak-transport-c-monotone` | [#1402](https://github.com/formal-applied-math/mathfinlib/issues/1402) |
| MF-OP-058 | Stability of minimal solutions of the drift-controlled supercooled Stefan problem | open | blocked | `def:drift-controlled-stefan-solution` | [#1401](https://github.com/formal-applied-math/mathfinlib/issues/1401) |
| MF-OP-059 | Continuity of the minimal supercooled Stefan solution under shifts of the initial capital | resolution reported | blocked | `def:supercooled-stefan-solution` | [#1403](https://github.com/formal-applied-math/mathfinlib/issues/1403) |
| MF-OP-060 | Uniqueness of physical solutions of the supercooled Stefan problem with common noise | open | blocked | `def:common-noise-stefan-solution` | [#1404](https://github.com/formal-applied-math/mathfinlib/issues/1404) |
| MF-OP-061 | Does a bounded bailout budget matter in the large-system limit when banks are interconnected? | open | blocked | `def:bailout-particle-system` | [#1405](https://github.com/formal-applied-math/mathfinlib/issues/1405) |
| MF-OP-062 | Do continuously affine transition functions of semimartingales have finite variation? | open | blocked | `def:continuously-affine-transition` | [#1406](https://github.com/formal-applied-math/mathfinlib/issues/1406) |
| MF-OP-063 | Is the set of periodic functions with a continuous stochastic convolution of first Baire category? | open | statable | — | [#1407](https://github.com/formal-applied-math/mathfinlib/issues/1407) |
| MF-OP-064 | Is the worst-case exercise measure of a two-date American option unique under martingale transport? | open | blocked | `def:two-date-american-transport-value` | [#1409](https://github.com/formal-applied-math/mathfinlib/issues/1409) |
| MF-OP-065 | Are the exercise boundaries of American Asian calls ordered across averaging methods? | open | blocked | `def:american-floating-asian-value` | [#1410](https://github.com/formal-applied-math/mathfinlib/issues/1410) |
| MF-OP-066 | What is the shape of the annuity-purchase stopping region before the sign change? | open | blocked | `def:annuity-purchase-problem` | [#1411](https://github.com/formal-applied-math/mathfinlib/issues/1411) |
| MF-OP-067 | Can every dividend barrier fail to be optimal in the dual model with a level-dependent cost? | open | blocked | `def:dual-dividend-problem` | [#1412](https://github.com/formal-applied-math/mathfinlib/issues/1412) |
| MF-OP-068 | Does a shortfall-minimising hedge of a game option exist in the Black–Scholes model? | open | blocked | `def:game-option-shortfall` | [#1413](https://github.com/formal-applied-math/mathfinlib/issues/1413) |
| MF-OP-069 | Is an optimal stopping equilibrium of a diffusion under model ambiguity a strong equilibrium? | open | blocked | `def:stopping-equilibria` | [#1414](https://github.com/formal-applied-math/mathfinlib/issues/1414) |
| MF-OP-070 | Is the American put represented by a European payoff? | open | blocked | `def:representable-american-payoff` | [#1415](https://github.com/formal-applied-math/mathfinlib/issues/1415) |
| MF-OP-071 | Is the optimal shouting boundary of the shout put monotone in time? | open | blocked | `def:shout-put-value` | [#1416](https://github.com/formal-applied-math/mathfinlib/issues/1416) |
| MF-OP-072 | Are the American put on the maximum and call on the minimum monotone in correlation? | open | blocked | `def:two-asset-american-value` | [#1417](https://github.com/formal-applied-math/mathfinlib/issues/1417) |
| MF-OP-073 | Does Picard iteration converge to the American put exercise boundary? | open | statable | — | [#1418](https://github.com/formal-applied-math/mathfinlib/issues/1418) |
| MF-OP-074 | Is the exercise boundary of a swing put with refraction monotone between deadlines? | open | blocked | `def:refracted-swing-value` | [#1420](https://github.com/formal-applied-math/mathfinlib/issues/1420) |
| MF-OP-075 | Integrable decomposition of the claim cone under transaction costs | open | blocked | `def:bid-ask-market` | [#1419](https://github.com/formal-applied-math/mathfinlib/issues/1419) |
| MF-OP-076 | Arbitrage of the first kind for fractional Brownian motion with superlinear frictions | open | blocked | `def:fractional-brownian-motion`, `def:superlinear-friction-market` | [#1421](https://github.com/formal-applied-math/mathfinlib/issues/1421) |
| MF-OP-077 | Closedness of liquidation values in the bid-ask model without condition (E) | open | blocked | `def:bid-ask-market` | [#1422](https://github.com/formal-applied-math/mathfinlib/issues/1422) |
| MF-OP-078 | Which price processes exclude arbitrage without borrowing or short selling? | open | not one proposition | — | [#1423](https://github.com/formal-applied-math/mathfinlib/issues/1423) |
| MF-OP-079 | Consistency of multi-maturity call quotes under a bounded bid-ask spread | open | not one proposition | `def:consistent-quotes-with-spread` | [#1424](https://github.com/formal-applied-math/mathfinlib/issues/1424) |
| MF-OP-080 | Completeness from a unique local martingale measure for a non-tradable numéraire | open | statable | — | [#1426](https://github.com/formal-applied-math/mathfinlib/issues/1426) |
| MF-OP-081 | Martingale approximation of càdlàg sticky processes without enlarging the space | open | blocked | `def:conditional-full-support` | [#1425](https://github.com/formal-applied-math/mathfinlib/issues/1425) |
| MF-OP-082 | Finite logarithmic utility of an insider with progressive advance information | open | blocked | `def:advance-information-filtration` | [#1427](https://github.com/formal-applied-math/mathfinlib/issues/1427) |
| MF-OP-083 | Which power-law impact and power-law decay admit no price manipulation? | resolution reported | not one proposition | `def:nonlinear-propagator-cost` | [#1428](https://github.com/formal-applied-math/mathfinlib/issues/1428) |
| MF-OP-084 | Uniqueness of the exponential-utility Nash equilibrium in the liquidation game | open | blocked | `def:liquidation-game` | [#1429](https://github.com/formal-applied-math/mathfinlib/issues/1429) |
| MF-OP-085 | Critical transaction cost in the two-trader impact game for positive definite kernels | resolution reported | blocked | `def:transient-impact-game` | [#1430](https://github.com/formal-applied-math/mathfinlib/issues/1430) |
| MF-OP-086 | Infinite-horizon market impact equilibria away from the critical transaction cost | open | blocked | `def:transient-impact-game` | [#1431](https://github.com/formal-applied-math/mathfinlib/issues/1431) |
| MF-OP-087 | Is the equilibrium of the thin risk-sharing market unique when several betas exceed one? | open | statable | — | [#1432](https://github.com/formal-applied-math/mathfinlib/issues/1432) |
| MF-OP-088 | Is the Nash equilibrium of the risk-sharing game unique with three or more participants? | open | blocked | `def:risk-sharing-game` | [#1433](https://github.com/formal-applied-math/mathfinlib/issues/1433) |
| MF-OP-089 | Does more volatility lower the value of optimal selling when the drift is unknown? | open | statable | — | [#1434](https://github.com/formal-applied-math/mathfinlib/issues/1434) |
| MF-OP-090 | Does a positive drift keep the optimal number of contest prizes at least the target rank? | open | blocked | `def:risk-taking-contest` | [#1435](https://github.com/formal-applied-math/mathfinlib/issues/1435) |
| MF-OP-091 | Are the trading boundaries with consumption monotone in transaction costs on both sides? | open | blocked | `def:finite-horizon-consumption-with-costs` | [#1436](https://github.com/formal-applied-math/mathfinlib/issues/1436) |
| MF-OP-092 | Are the equitable share prices of a natural tontine with mixed cohorts unique? | open | blocked | `def:mixed-cohort-tontine` | [#1437](https://github.com/formal-applied-math/mathfinlib/issues/1437) |
| MF-OP-093 | Does a limit-order-book equilibrium with fat-tailed values need enough competing insiders? | open | blocked | `def:glosten-insider-equilibrium` | [#1438](https://github.com/formal-applied-math/mathfinlib/issues/1438) |
| MF-OP-094 | Does equalising the claims lower the finite-time ruin probability? | resolution reported | statable | — | [#1439](https://github.com/formal-applied-math/mathfinlib/issues/1439) |
| MF-OP-095 | Is a belief-dependent threshold optimal for bounded-rate dividends with an unknown drift? | open | statable | — | [#1440](https://github.com/formal-applied-math/mathfinlib/issues/1440) |
| MF-OP-096 | Is the market depth in Kyle's model with stochastic liquidity a true martingale? | resolution reported | blocked | `def:kyle-depth-dual` | [#1441](https://github.com/formal-applied-math/mathfinlib/issues/1441) |
| MF-OP-097 | Is the incomplete Radner equilibrium with exponential utilities unique? | open | blocked | `def:radner-equilibrium` | [#1442](https://github.com/formal-applied-math/mathfinlib/issues/1442) |
| MF-OP-098 | Does the Stigler-Luckock order book have an invariant law on its competitive window? | open | blocked | `def:stigler-luckock-model` | [#1443](https://github.com/formal-applied-math/mathfinlib/issues/1443) |
| MF-OP-099 | Do the risk of a position and of its negative bound the risk of its absolute value? | open | statable | — | [#1444](https://github.com/formal-applied-math/mathfinlib/issues/1444) |
| MF-OP-100 | Does scenario-based pooling monotonicity imply the same for senior tranches without continuity? | open | blocked | `def:distortion-riskmetric` | [#1445](https://github.com/formal-applied-math/mathfinlib/issues/1445) |
| MF-OP-101 | Is the inf-convolution of Lambda values at risk under capacities again a Lambda value at risk? | solved | proved | — | [#1446](https://github.com/formal-applied-math/mathfinlib/issues/1446) |
| MF-OP-102 | What is the optimal rate of the plug-in estimator of a q-regular risk measure? | open | statable | — | [#1449](https://github.com/formal-applied-math/mathfinlib/issues/1449) |
| MF-OP-103 | Does every Pareto optimal allocation minimise a weighted sum of signed Choquet integrals? | open | blocked | `def:distortion-riskmetric` | [#1451](https://github.com/formal-applied-math/mathfinlib/issues/1451) |
| MF-OP-104 | Is continuity in probability at each time enough for a risk measure with one discounting process? | open | blocked | `def:risk-measure-for-processes` | [#1454](https://github.com/formal-applied-math/mathfinlib/issues/1454) |
| MF-OP-105 | Do set-valued systemic value at risk and expected shortfall fail to be jointly elicitable? | solved | proved | — | [#1453](https://github.com/formal-applied-math/mathfinlib/issues/1453) |
| MF-OP-106 | Is every conditionally elicitable functional a component of an elicitable vector? | open | statable | — | [#1455](https://github.com/formal-applied-math/mathfinlib/issues/1455) |
| MF-OP-107 | Do quantile mixtures enlarge the aggregation set for decreasing densities? | resolution reported | blocked | `def:aggregation-set` | [#1456](https://github.com/formal-applied-math/mathfinlib/issues/1456) |
| MF-OP-108 | Do the law-determined norm inequalities imply complete mixability? | resolution reported | blocked | `def:law-determined-norm` | [#1458](https://github.com/formal-applied-math/mathfinlib/issues/1458) |
| MF-OP-109 | Do negatively associated joint mixes have exchangeable versions? | resolution reported | blocked | `def:joint-mix`, `def:negative-association` | [#1460](https://github.com/formal-applied-math/mathfinlib/issues/1460) |
| MF-OP-110 | Diversification order for absolute values of skewed one-stable risks | open | blocked | `def:stable-law`, `def:usual-stochastic-order` | [#1459](https://github.com/formal-applied-math/mathfinlib/issues/1459) |
| MF-OP-111 | Value-at-Risk superadditivity for independent infinite-mean Pareto losses with different tail indices | resolution reported | statable | — | [#1461](https://github.com/formal-applied-math/mathfinlib/issues/1461) |
| MF-OP-112 | Stochastic dominance of St. Petersburg portfolios | resolution reported | blocked | `def:usual-stochastic-order` | [#1463](https://github.com/formal-applied-math/mathfinlib/issues/1463) |
| MF-OP-113 | Which positive stable laws are convex transforms of a Cauchy variable? | open | blocked | `def:stable-law`, `def:super-cauchy` | [#1462](https://github.com/formal-applied-math/mathfinlib/issues/1462) |
| MF-OP-114 | Does the PELVE curve determine the tail? | resolution reported | blocked | `def:pelve`, `def:regular-variation` | [#1464](https://github.com/formal-applied-math/mathfinlib/issues/1464) |
| MF-OP-115 | Asymptotic independence: from the uniform law on a star-shaped set to the homothetic density | open | blocked | `def:asymptotic-independence`, `def:homothetic-density` | [#1466](https://github.com/formal-applied-math/mathfinlib/issues/1466) |
| MF-OP-116 | Is the comonotone copula the only singular copula invariant under lower-tail conditioning? | open | blocked | `def:truncation-invariant-copula` | [#1465](https://github.com/formal-applied-math/mathfinlib/issues/1465) |
| MF-OP-117 | Sign and monotonicity of primary-excess correlations in split credibility | solved (finite counterexample to monotonicity) | proved | — | [#1467](https://github.com/formal-applied-math/mathfinlib/issues/1467) |
| MF-OP-118 | Do the comonotonic bounds of a lognormal annuity cross only once? | open | blocked | `def:comonotonic-annuity-bounds` | [#1468](https://github.com/formal-applied-math/mathfinlib/issues/1468) |
| MF-OP-119 | Does equal conditioning of signed and unsigned networks characterise balance? | solved | proved | — | [#1469](https://github.com/formal-applied-math/mathfinlib/issues/1469) |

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
- MF-OP-019: Lean proof by [axknxla](https://github.com/formal-applied-math/mathfinlib/blob/main/MathFinLib/Probability/Brownian/SDE/UnitBallUniqueness.lean).
- MF-OP-101: Lean proof by [Raphael Coelho](https://github.com/formal-applied-math/mathfinlib/blob/main/MathFinLib/Risk/LambdaValueAtRisk.lean). The answer is no, when the agents hold different beliefs.
- MF-OP-105: Lean proof by [Raphael Coelho](https://github.com/formal-applied-math/mathfinlib/blob/main/MathFinLib/Risk/SystemicRiskSets.lean). The answer is yes: the conjecture holds, with an aggregation that counts failures.
- MF-OP-117: Lean proof by [Raphael Coelho](https://github.com/formal-applied-math/mathfinlib/blob/main/MathFinLib/Insurance/SplitCredibility.lean). The counterexample uses three claim sizes and two risk classes. It settles monotonicity for distinct claims in this model. The density case, the sign and Hong’s separate conjecture on aggregate losses remain outside the proof.
- MF-OP-119: Lean proof by [Raphael Coelho](https://github.com/formal-applied-math/mathfinlib/blob/main/MathFinLib/Risk/SignedNetworkBalance.lean). The answer is negative, by an example.

The searches of MF-OP-006, 007, 008 and 017 were extended to GitHub on 23 December 2026, after they
were marked solved. That is how Ali Shehral's proof was found. For MF-OP-014, MF-OP-019,
MF-OP-101, MF-OP-105, MF-OP-117 and MF-OP-119 the searches found no earlier proof.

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
- The runner, [catedra.yml](../../.github/workflows/catedra.yml), runs one chair headless on a GitHub
  runner when somebody starts it (the one agent on a schedule is the issue solver, `tools/solver/`):
  `catedra pick` chooses the least-attempted Lean work item (a
  question worked on paper waits for a session), `catedra brief` gives the chair its task, and
  `catedra log` writes its row. A run that changed the repository opens a pull request; one that
  did not adds its row to the `catedra/log` branch, whose single pull request collects them.
  `catedra ending` decides first: a crash, a missing result or a malformed report delivers
  nothing and fails the run, and so does an empty queue; a chair out of turns is logged as
  `nothing`. A failed run comments on the open issue "cátedra runner is failing", and the next
  green run closes it (§5 of the design, "The runner reports only what happened").
- `issue_number` and `issue_url` connect records to GitHub. This table is a summary of the JSON.

The organization draws on [Ulam AI's UnsolvedMath](https://huggingface.co/datasets/ulamai/UnsolvedMath):
stable IDs, mathematical statements, subject metadata, provenance, and dated reviews.
The records here were researched independently; no Ulam problem text was imported.

The [older survey](../open-problems.md) retains additional leads. Its unreviewed entries are not
part of this dated batch.
