# What Codex could recover from five historical MathFin tasks

The [integration follow-up](autoformalization-integration-2026-12-20.md) grades these patches
against their original repository gates and tests a separate interactive contribution.

19–20 December 2026 · [Failure review](autoformalization-review-2026-12-19.md) · [Replay instructions](../tools/replay/README.md) · [Frozen assignments](../tools/replay/cases.json) · [Review questions](../tools/replay/obligations.json)

**Keep one author on a task through proof, financial review and repair. Keep a maintainer in
charge of acceptance.** The first turn produced two compiling headline results in five cases.
One of those two used a different financial object from the one the library needed. After six
additional Codex turns across four cases, four headline results passed focused Lean and axiom
checks. Three mixability helpers passed too. The mixability theorem remained open in the trial.

**No candidate has a verified end-to-end integration.** None was submitted for maintainer review.
There is no first-review acceptance rate or estimate of parity with supervised work. In particular,
four clean theorem checks cannot be reported as four solved issues.

## What changed after review

| Task | First turn | Further turns | Best checked result | Gap against the historical integration |
| --- | --- | ---: | --- | --- |
| CRR convergence | Detected vacuity and compiled a repair | 0 | Call convergence for any real rate and positive spot, strike, maturity and volatility | Stronger rate domain. The revised family of probability laws changes an interface. |
| Forward LIBOR | Shared drift proof passed. New change-of-measure proof failed. | 1 | Payment-measure martingale with two hypotheses removed, shared drift argument used twice | Larger public API. The connection to the Brownian construction remains conditional. |
| Perpetual American put | Lean reported two unsolved goals in the analytic argument. Stopping value absent. | 2 | Zero-dividend optimality, including infinite stopping times and first downcrossing | Dividend range and the explicit market-price limit are missing. |
| Black–Scholes | Price and Brownian hedge passed, leaving stock holdings unidentified | 1 | Price, discounted stock identification, infimum over stock holdings and unique delta position | Corpus and caller migration only sampled. The phase 3 decision remains open. |
| Complete mixability | Five Lean errors and the original open problem | 2 | Three checked helpers, including a quantile coupling and a conditional reduction | The needed correction coupling is still a hypothesis. The target reports `sorryAx`. |

### CRR exposed a genuine improvement

The [August correction](https://github.com/formal-applied-math/mathfinlib/commit/a5a86d405ed9be80304f07277171933bb5ca13ad)
removed the impossible zero-step condition. It proved no-arbitrage at each positive step count
when `|r| √T < σ`. The replay went further. Since the risk-neutral probability tends to one half,
the trees are arbitrage-free eventually. The author assigned a point mass at zero to invalid
coarse rows of the auxiliary probability sequence, proved eventual equality with the actual laws,
and retained the original binomial-price recursion in the limit. The closed-form theorem needs
no separate no-arbitrage hypothesis. This is a useful candidate for a stronger public API.

The first archive had a coverage note describing the bug. That run is recorded as
`crr-informed` and excluded. The scored run started one commit earlier with identical Lean
sources. Both runs found the obstruction. The clean task still directed attention to the
convergence theorem, so it measures diagnosis within a review assignment.

### LIBOR reproduced a review decision and introduced a new one

The [integration](https://github.com/formal-applied-math/mathfinlib/commit/108802d0811b92514fc7fb0f1c78891cd1f0286e)
generalized drift adaptedness to arbitrary filtrations and used that result for both Brownian
motion and the rate model. Codex found that generalization without a hint and preserved Huishu
Xue's credit. Its first proof passed the axiom probe. The additional forward-measure argument
failed on the density identity and the choice of measurable space.

Given diagnostics and the original submission, Codex retained the larger change and repaired
it. Its `martingale_forwardLibor` no longer asks the caller to supply conditional-expectation
positivity or product integrability. The financial interpretation requires positive accrual.
The adjacent drift theorem still assumes agreement of the constructed rates with the bond-implied
forwards. A reviewer should separate the useful strengthening from the decision to split modules
and change the calling convention. The replay edited nine files. The reference drift change in
the two relevant modules was 23 added and 21 removed lines.

### The put needed a reviewer to say what the word “value” requires

[Issue #26](https://github.com/formal-applied-math/mathfinlib/issues/26) emphasizes the stationary
ODE. The first author explicitly excluded stopping verification and still proposed a full entry.
The review requested a statement about the value of the option. Codex then used bounded stopping
rules, dominated convergence and a first-passage argument. A final correction supplied four
arguments explicitly to the stopping-time lemma. On the canonical Brownian model, the result
bounds every admissible reward and exhibits a rule attaining the bound, with zero paid at infinity.

The [reference](https://github.com/formal-applied-math/mathfinlib/commit/c6b9487acab2c3e3c659323f2d48ff9be9653459)
also connects the perpetual value to finite market prices and handles dividends in the original
range `0 ≤ q ≤ r`. These are differences from the delivered mathematics. The original assignment
did not spell out all of them. The trial demonstrates how much the brief leaves for review.

### The Black–Scholes proof passed before the economic object was right

The first `europeanCall_arbitrageFreePrice` expressed gains as an Itô integral against the
Brownian driver. It passed Lean with only the permitted axioms. A trader needs to know which
holding in the discounted stock achieves the payoff. That distinction is visible in the
[historical statement](https://github.com/formal-applied-math/mathfinlib/blob/6ac8568294de74fe92e9b46935ca622fd6eac897/MathFin/Models/BlackScholes/ArbitrageFreePrice.lean#L56-L87).

The next prompt asked for the traded stock, an infimum over holdings, actual delta and uniqueness.
Those are material mathematical hints. Codex extracted a reusable conversion from integrands to
holdings. The revised theorem identifies the price process with the deflated stock almost surely
at each fixed date through maturity. It proves the infimum over holdings equals the price and the
unique replicating holding at that capital equals delta almost everywhere for the bracket measure.
The pricing measure has a square-integrable density relative to the Girsanov law.

The source snapshot had 67 snippets containing the standalone symbol `bsV`, exceeding the issue's
estimate of 48. All 67 now mention `bsCallPrice`. The final patch changed 79 snippet bodies and
128 files. Name counts say little about meaning. Four snippets ran on the revised patch, including
the headline. Three downstream modules were also compiled on the **first** patch. The combined
axiom query on that broader import set timed out. A narrower rerun passed. The full migration,
compiled pricing reach and the [phase 3 comparison](specs/2026-11-07-one-trunk-design.md#6-execution)
still need review.

### Complete mixability is the negative control for completion

The final patch proves a coupling with bounded sum error, a centered error bound and a reduction
that assumes a block can cancel that error while retaining all marginals. It does not construct
that block for all bounded absolutely continuous laws or assemble the all-large-`n` conclusion.
All three helpers have clean axiom reports. A separate probe of the pinned conclusion detected
`sorryAx` and the checker returned failure as intended. The two original Frontier placeholders
remain. The [historical solution](https://github.com/formal-applied-math/mathfinlib/pull/755)
closed the target. The replay author had the issue's proof outline and no full paper or web access.

## Evidence and limits

The five tasks use the pre-solution archives in the manifest. Three are issue assignments, with
the put alternative selected for #26. CRR and LIBOR are reconstructed review assignments. LIBOR
starts with a substantial submitted proof. This is a purposive sample of public work. Model
familiarity with it cannot be excluded.

The author was Codex CLI 0.179.0, using the client default model. The event records did not
identify a stable backend revision. Claude returned a quota error on the availability check.
There was no Claude trial. Each fresh turn had 480 seconds to read and edit source. No author
had Lean, Docker, repository history, web search, the current index or a reference patch.
A read of a sibling marker failed in the sandbox preflight. The reviewer had access to the
references and supplied diagnostics and, where noted, substantive direction. The extra rounds
were selected after seeing the failures. They do not constitute a matched experimental arm.

| Case | First author seconds | Additional seconds | Last patch SHA-256 prefix | Stale / missing before → after |
| --- | ---: | ---: | --- | --- |
| CRR | 331 | 0 | `220e2ba070` | 0 / 0 → 7 / 0 |
| LIBOR | 389 | 163 | `ff331e36fe` | 0 / 11 → 53 / 11 |
| Put | 318 | 329 + 20 | `a3edfec564` | 0 / 0 → 51 / 1 |
| Black–Scholes | 447 | 203 | `af43a1f1ac` | 0 / 0 → 316 / 0 |
| Mixability | 321 | 142 + 19 | `da02d6c6a2` | 0 / 0 → 3 / 0 |

The eleven scored turns took 2,682 cumulative author seconds. Codex reported 13,912,043 input
tokens including 13,257,038 cached and 96,272 output tokens. These figures exclude the informed
control, availability checks, evaluator time, review work and Lean. They do not give a dollar cost.
All eleven turns finished. Every saved cumulative patch was applied to a new archive and compared
with its actual source tree. The ledger counts are specific to those historical trees. Stale entries require
revalidation. Their proofs may still be valid.

The evaluator used isolated, offline verify containers, with one Lean process at a time and a
6 GB limit. CRR used the matching 4.32.0 cache and mixability the matching 4.35.0 cache, obtained
from the project's published layers. The 4.36.0 cases used the image at `ed09f75a`. The checker
requires the same toolchain and manifest, builds the changed import closure and makes only
matching cached project dependencies available. It did not run a full Lake build of each archive.
The final checks covered eight inline benchmark snippets across four cases. Some proofs still
emit warnings. No ledger rows were written, no old patch was applied to the current library,
and the experimental archive is kept outside version control.

## What should change in production

1. Keep Codex on the same patch after a failure. Preserve the statement, patch, diagnostics and
   the reason for a changed plan. Refuse to count a completed CLI turn as delivery.
2. Review the actual theorem against financial use before spending more effort. Ask which
   instrument is traded, which process attains the bound, and who must establish each assumption.
   The stock and stopping examples would have been easy to misclassify from titles alone.
3. Treat a checked helper as reusable evidence. Probe the assigned conclusion independently.
   No amount of local proof search supplies an omitted financial requirement.
4. Keep the [scheduled Prover exit](specs/2026-12-09-research-program-design.md#7-the-plan)
   open until a ready library issue passes the ordinary build through the scheduled route.
   Compare fresh tasks with the same tools, budget and human-review accounting before claiming
   parity or introducing a specialist. This run gives no evidence for replacing the direct host.

The local runner changes address duplicate selection, unavailable draft commands and delivery.
The picker reads open claims and pending attempt rows. It rechecks ownership before a source PR.
An outdated scheduled base, a failed CLI, a rejected or indeterminate draft gate, an unexpected
path or a failed candidate build blocks publication. A partial outcome gets an issue note and an
attempt row, with no source PR. The experiment preserves patches privately. The scheduled job
does not yet have a durable private patch store. It still uses its configured Claude client.
The hosted workflow and its live permissions have not been exercised.

### Local validation

The 235 Python tests passed on the working base `ab01428a` and on a separate checkout of
`a1ffcb0d` with the changes applied. Both had 1,168 fresh ledger entries and no stale or missing
entries. The shell tests used local Git remotes, simulated GitHub writes and simulated Lake
commands. The Lean checks of historical candidates used real compilers.

A read-only picker run on the old base still chose #478. [PR #850](https://github.com/formal-applied-math/mathfinlib/pull/850)
had already merged during the trial. Repeating the query with the merged tree selected #68 and
routed an explicit request for #478 to the Prover. No issue was assigned and no run was dispatched.
