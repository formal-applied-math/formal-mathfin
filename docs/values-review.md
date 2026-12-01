# Values review — the upgrade engine (not a pass/fail gate)

The mechanical gates (`tests/test_values.py`, `AxiomAudit*.lean`, the
verification ledger, the CI gates in `build.yml`) enforce everything a
machine can check. This protocol covers what a machine cannot: the eight
judgment lenses that define the repo's quality bar. Its output is **not a
pass/fail stamp** — a green "8/8 PASS" checkmark is exactly how a library
quietly settles into being a *fine* dump. The lenses are read as
**gradients**: for each, where is the work strongest (the exemplar to
propagate) and what is the next concrete **upgrade** that raises its ceiling?
Each review produces a ranked backlog of value-aligned upgrades and the
upgrades executed that session — and the session's job is to *do the top
ones*. The **pipeline enforces the cadence** (not a quality threshold):
`tests/test_values.py::test_values_review_is_current` fails when the corpus
has grown more than 12 entries past the last recorded review. A regex cannot
check "beautiful"; it can check "nobody refreshed the backlog."

Reviews before November 2026 are in [`archive/values-review-2026-05-to-10.md`](archive/values-review-2026-05-to-10.md).

## The eight lenses

1. **Inspired math quality** — each result earns its place: a structural
   fact or a clean mechanism, not bookkeeping dressed as a theorem.
2. **Mathlib / BrownianMotion (Degenne) coherence** — consume the libraries'
   machinery, never re-derive it; choose the canonical upstream API; no thin
   wrappers around single upstream lemmas.
3. **Zero slop** — no opaque discharges where a certificate-shaped proof
   exists, no ring-fallback hiding the conceptual step, no duplicated
   sub-derivations, no dead hypotheses.
4. **Architectural ingenuity** — the decomposition is the right shape: each
   lemma carries one idea, the pieces compose so future results get cheaper,
   nothing is proved at the wrong level of generality.
5. **First principles** — conclusions are derived from honest hypotheses;
   no hypothesis secretly contains the conclusion; no theorem that is its
   own definition unfolded.
6. **Mathlib / BrownianMotion idiomatic register** — naming, hypothesis
   style, namespace and `variable` discipline, statement shapes a Mathlib
   reviewer would accept.
7. **Concept clarity** — every docstring tells the honest mathematical
   story (what is proved, from what, what is *not* claimed); a strong
   probabilist reads the statement and says "yes, that is the theorem."
8. **Beautiful, elegant math** — the proof is the obviously-right argument
   once seen; the writeup neither obscures a beautiful idea nor dresses up
   a trivial one.

## Protocol

- **When**: at the close of any session that adds or changes proof content;
  at latest every 12 corpus entries (the CI ratchet's slack — one session's
  growth).
- **How**: at least three independent review agents, the lenses split among
  them, reading the work and its context (read-only; never running Lean) —
  then **adjudicated by the maintainer** against the settled doctrine (the
  wrapper taxonomy, the two-tower direction) and `grep`-confirmed usage,
  because panel agents lacking that context systematically over-escalate
  (calling a consumed rewrite-handle "slop") or under-escalate (all-green
  sycophancy). For each lens, name the current **exemplar** (the bar to
  propagate) and the next **upgrade** (the gradient). Genuine slop uncovered
  is fixed in-session; larger upgrades become ranked backlog items with
  owners (usually a future session's opening move). Each item is filed as an
  issue before the entry is recorded and ends with its outcome tag: `[#N]`,
  later `[done: <where>]` or `[retired: <why>]`
  (`tools/verify/review_backlog.py`, gated by
  `test_every_review_backlog_item_has_an_outcome`).
- **The standing first pass — read the prose against its own statement.**
  Before the lenses, for everything the session touched: does the docstring,
  the corpus `description`, or the doc paragraph claim more than the Lean
  says? This is not a hypothetical failure. On 2026-08-07 five corpus
  entries described the stochastic term as `∫₀ᵀ f_x(s,B_s) dB_s` while
  stating only `∃ gfx`; the README's landmark table rendered
  `ito_formula_unrestricted` as an integral identity when the theorem proves
  only that a residual is a continuous local martingale; and four more
  descriptions claimed a textbook theorem (`L^p` convergence, existence *and*
  uniqueness, general `σ(s)`, uniqueness of a bounded classical PDE solution)
  where the entry delivered a narrower result. Nobody wrote a false claim on
  purpose — the prose described the theorem everyone had in mind and the
  statement quietly said less.
  The mechanical half is two gates in `test_values.py`:
  `test_prose_does_not_outrun_statement` (an `∃`-statement whose witness is
  never pinned down while the prose writes the integral that would pin it
  down) and `test_reduced_core_description_discloses_scope` (a `reduced_core`
  `description` must say what the entry does not deliver). The judgment half
  stays here, and it is the larger half: `description` is published in the HF
  dataset and documented as "natural-language mathematical statement", so it
  is an outward-facing claim, not a private note. Where an entry's
  `description` states the **textbook target** rather than the delivered
  result, the delivered scope must be explicit in the same field, not left to
  `formalization_scope`.
  **Machine ordering: tried and retired.** On 2026-09-18 a TypeSafe Jev
  classifier (`tools/verify/prose_sweep.py`, now in git history) scored every
  `description` against its statements to order this pass. It earned its keep
  once, on an unread backlog: before that day's corrections, 16 of the 23
  entries it scored above 0.7 were genuine mismatches. Its blind spot was a
  conclusion assumed as a structure field, which the `reduced_core` gate now
  covers. Against the prose of two review rounds it found nothing real, and it
  was retired by its own rule at the second ("the Greeks state genuine higher
  derivatives"). Revive it only for a large unread backlog, never to read a
  change's own prose.
  **Higher derivatives are stated with `deriv`.** An entry named for a
  higher-order sensitivity states it for the price itself:
  `HasDerivAt (deriv V) …`, or `s ↦ deriv (V s) y` for a mixed partial. It does
  not state the derivative of an explicit lower-order formula such as a delta
  `Φ(d₁)` or a vega `S·ϕ(d₁)·√τ`. `hasDerivAt_deriv_of_eventually`, or
  `hasDerivAt_deriv_param_of_eventually` for a mixed partial
  (`Probability/Analysis/DerivOfDeriv.lean`), makes the formula-level result a
  statement about the price, once the formula is shown to be the lower
  derivative near the point. The Greeks family has stated genuine higher derivatives since
  2026-09-18. An entry that still differentiates a formula says so in its
  description ("stated as the S-derivative of …"). It cites the entry or lemma
  that identifies the formula with the lower-order derivative, and it never
  names the higher derivative as though one theorem stated it.
  **Names are labels, not claims.** An entry's `name` may label the result it
  targets; it may not assert a property the entry does not deliver
  ("Existence and Uniqueness" on a uniqueness entry, "Convexity" where only a
  second derivative is stated).
- **Junk values, inside the first pass.** For every price, expectation, probability or rate the
  session's prose names: does the statement carry the condition that makes the Lean term mean it
  (integrability, a non-zero denominator, `≠ ∞`, a non-null conditioning event)? Where it does not,
  the term may be Lean's totalized `0` and the prose describes nothing. The rule and the library's
  cases are in [`design.md`](design.md#2-a-junk-value-never-gets-a-financial-meaning).
- **Record**: append a review block below, headed
  `## YYYY-MM-DD — corpus <N> — <one-line title>` (the freshness test parses
  the date and the `corpus <N>` count anywhere in the heading; a
  `commit <sha>` provenance segment is optional — older entries carry it,
  working-tree entries omit it). Record (i) the **upgrades executed** this
  session, (ii) the refreshed **ranked backlog** of value-aligned upgrades,
  and (iii) the evidence/context (mechanical floor, panel findings confirmed
  or dissolved). This is a record of **direction, not a grade** — there is no
  PASS line to award; the failure mode the model guards against is a review
  that finds nothing to improve.

## Review log


## 2026-12-01 — corpus 939, modules 905 — shared stochastic integrals and the Heston generator

Three independent source reviews examined the declaration-index duplicates, the two stochastic
calculus entries outside the program map, and the relation between the Heston state and a traded
asset. Comparing the elaborated types identified three Picard results already available on the
same predictable space. The callers now use those results from `SDEExistence`. The common
filtration still needs its own stochastic hypotheses. The energy estimates used by the CIR
construction retain their original domain.

The two-driver Itô formula and the filtration lift both depend on the terminal Itô operator for
the supplied filtration. That operator is the shared blueprint definition. For the market
connection, restrict the two integral kernels of a Heston state to each shorter horizon. When
a traded asset realizes the exponential of its log-spot, the maturity derivative of the
log-asset characteristic function is the library's backward generator applied to the affine
transform. This identifies a distribution under the given law. A pricing-measure result would
also require the market's deflated-asset martingale condition.

One remaining opportunity is to factor the deterministic band-energy estimates shared by
the CIR stability and Picard arguments while preserving the different stochastic operators.

## 2026-11-29 — corpus 939, modules 906 — reconcile Heston with v2.1.0

Three independent read-only reviewers examined the merged tree against upstream `f8477b53`.
The two upstream benchmark files retain their released entries alongside the four PR entries.

* **Mathematical quality and first principles.** The release proves a guarded complex Riccati
  solution and its real-strip specialization. The candidate constructs the state and identifies
  its terminal law. Agreement on the open real moment strip does not identify the complex
  logarithm for every characteristic frequency. The PDE entry now describes its own scope.
* **Elegance.** The linear denominator is controlled by a Gram barrier. The trap proof instead
  controls a branch of the logarithm. The strict unit-disk bound on the trap ratio is sufficient
  for the right-half-plane argument. It need not hold for all admissible Heston parameters.
* **Library coherence and architecture.** Upstream treats a pair of processes with one driver,
  continuous coefficients and time-dependent tests. The candidate's mixed variation is for two
  independent drivers on a common filtration. The filtration lift and the extra covariance
  argument have distinct consumers. A next integration task is to factor shared deterministic
  derivative and convergence lemmas.
* **Economy and idiom.** The shared stochastic-integral uniqueness proof is used on both
  filtrations. The older scalar time-measure and continuous-version helpers are candidates for
  migration to the canonical time measure and Hausdorff-valued version agreement theorem.
* **Concept clarity.** The coverage row and module descriptions now distinguish the guarded trap
  coefficients, the stochastic transform, and the two Itô scopes. The characteristic-function
  blueprint tag is reserved for the merge as requested by the maintainer.

Local disposition and ranked follow-up: the merge preserves both upstream trap entries and
the candidate's stochastic-transform entries, reconciles their descriptions, and rebuilds
the affected targets. (1) For stochastic-calculus maintenance, consolidate continuous-version
agreement against the Hausdorff-valued lemma and migrate its callers. (2) For probability
maintenance, assess a shared time measure and filtered weighted-variation API.
(3) For the Heston analytic layer, compare the trap and linear flow on specified complex
branch domains if a consumer needs this representation; this is outside the requested
characteristic-function review.
