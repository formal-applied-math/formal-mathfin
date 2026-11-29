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

## 2026-11-29 — corpus 936, modules 822 — the Piterbarg backlog cleared: Gulisashvili's class as a structure, the null events known at the horizon, the widths in between, a law with a density for a scale with sharp rises

Scope: on request, everything the two entries below had left open. That is item 7 of the entry
of 2026-11-28 (corpus 934), the six items of the entry of 2026-11-28 (corpus 936), and the notes
that the final read of that entry had declined. No new module and no new entry. The edits are to
`Pricing/Market.lean`, `Pricing/RevealedMarket.lean`, `Pricing/RevealedMarketNotIntegrable.lean`,
`Models/ModelFree/MarketImpliedVol.lean`, `Models/ModelFree/PiterbargConjecture.lean`,
`Probability/Laws/ExpMomentIndices.lean`, `SpreadAtoms.lean`, `SharpRises.lean`,
`TriplingScale.lean`, `CallTransform.lean` and `Probability/Dependence/CorrelationFallacies.lean`,
to `Blueprint.lean` (a new node, `def:stock-price-model`, and three statements) and
`AxiomAudit.lean`, to eight corpus entries and to `docs/coverage.md`.

Before any Lean was written, each of the seven items was designed by a read-only scout on a
different model from the author's (eight scouts: the widths took two), and a second reader was
set to refute each design. None was refuted. Two designs were changed afterwards by the author:
the bounds for narrow and for wide intervals are stated with an `ε` of slack on the exponent, so
that together they give the tail index for positive widths with an exponential rate, on a scale
that gains a vanishing fraction of its height over the intervals; and the stretch after a sharp
rise over which the scale gains at most `1` is found from an infimum, with no appeal to the
continuity points of a monotone function. Then a panel of five read-only reviewers on the
committed tree, one lens each: the prose of the laws modules; the prose of the market modules and
of the blueprint; the prose of the corpus and the docs; the mathematics and the Lean of every new
or changed declaration; the record. Each had a second reader set to refute its findings. 70
findings: no false Lean statement, 5 to fix at once, one of them refuted, 43 to fix, two of them
refuted, 22 notes.

### The standing first pass: prose against statement

The failure of the earlier rounds came back in a milder form. No sentence states a necessity that
no theorem proves; what the panel found is hypotheses dropped from summaries, and one equivalence
written over a lemma that proves one direction.

The four findings to fix at once that stand:

- The "Main results" bullet of `forall_piterbargFormula_iff_hasNoSharpRises` stated the
  equivalence with no hypothesis on the scale. The theorem asks a scale that is nondecreasing and
  nonnegative on `(0, ∞)` and dominates the logarithm, and it quantifies over the maturities
  `T > 0`. The bullets of the two refutation theorems had the same gap. The three now carry their
  hypotheses.
- "For a family of measures of total mass at most `1`", twice in `ExpMomentIndices.lean`, over an
  instance that says total mass `0` or `1`. The two lemmas now ask `κ n univ ≤ 1`, which is what
  their proofs use, and the sentence is true.
- `docs/blueprint_nodes.json`, a generated file, was not regenerated with the commit of the
  round. It named two deleted declarations and a renamed one, it lacked the new node, and a gate
  failed on it. Regenerated.
- The draft of this record said that a tag of the entry below had been edited. It had not been;
  it is now.

The fifth, "for every scale with sharp rises" in the module docstring of
`PiterbargConjecture.lean`, was refuted: that docstring states formula (55) for a positive
increasing scale that dominates the logarithm, and the sentence is inside that frame. It carries
the hypotheses now all the same.

The rest of what the panel found in the prose:

- Hypotheses dropped from summaries. Positive widths, and the gain of the scale over the
  intervals, in the summaries of `SpreadAtoms.lean` and of `docs/coverage.md`. `n + 1 ≤ w (x n)`
  in six docstrings on `expAtomLaw`, which can be the zero measure without it. "A multiple"
  where the lemma asks a positive one, "above `1 + c`" where it asks an exponent `q ≥ 0`,
  `T > 0` in the sentence of `MarketImpliedVol.lean` on the existence theorem, and "for every
  law" where the two indices are compared for a finite measure on the nonnegative reals.
- "Having them at every date is absolute continuity", over a lemma that proves one direction.
  It reads "gives" now.
- "With the null events of `P`" for a condition that is two-sided, in a file that uses the same
  phrase for a one-sided one. The two-sided uses read "the same null events as".
- "Known at some date", in a docstring and in a description that ships, for a hypothesis at
  every date.
- "Refutes Piterbarg's formula in a market of Gulisashvili's class", the headline of a theorem
  at a rate of any sign. It reads "in a stock-price model", and names the class where `r ≥ 0`.
- "A term" for a proof that was a tactic block of seven `have`s and one `exact`. The proof is a
  term now.
- "The laws with `c ≤ 0` are one law", with no lemma. `TriplingScale.spreadLaw_of_nonpos`.
- "The two agree", in a corpus scope, of the calls asked at every strike and at large strikes,
  with no lemma. It is a theorem now, the last item of the first upgrade below.
- An entry name without its `c ≥ 0`; a description clause, `p̃_w = 1`, that no conjunct of its
  snippet carries, now attributed to the entries that prove it; a blueprint sentence that made
  the condition on the quote necessary without the integrability it needs.

### Upgrades executed

- **Gulisashvili's class as a structure** (item 7 of the entry of corpus 934).
  `Market.IsStockPriceModel M Q r x₀` in `Pricing/Market.lean`: the money-market numéraire, a
  pricing measure at every horizon, `x₀ > 0`, the start at `x₀` almost surely, a nonnegative
  asset, calls worth something at every positive maturity. The sign of the rate and the start in
  every scenario are not in it; the statements that need them say so. Its API is what the proofs
  derived again and again: `price_pay_obs` (the asset delivered at any date is worth `x₀`),
  `measure_lt_asset_ne_zero` (positive calls make the asset exceed every level with positive
  probability) and `exists_isLargeStrikeImpliedVol`, which therefore needs no hypothesis on the
  support. The existence theorem, the two refutation theorems, the criterion and the statement of
  record are stated through it, and so are their four corpus snippets; the snippet
  `stock_price_model_thm` unfolds the structure, so the dataset says what it asks. The entry
  below had dissolved this ("the precedent spells the conditions out"): the scout's count was nine
  copies of the block, five in Lean and four in snippets, and four derivations repeated from it.
  The bundle asks the calls at every strike, where his class asks large strikes. That asks no
  more, and after the panel it is a theorem: under the money-market numéraire and a pricing
  measure the price of a call is nonincreasing in the strike
  (`Market.IsPricingMeasure.antitone_price_europeanCall`), so the numéraire, the pricing measure
  at every horizon, the start and the sign of the asset, with calls of every positive maturity
  that are worth something at arbitrarily large strikes, give the bundle
  (`Market.IsStockPriceModel.of_frequently_price_europeanCall_pos`, the fourth conjunct of
  `stock_price_model_thm`).
- **The null events known at the horizon** (backlog 1). `Market.isPricingMeasure_revealed_iff`
  has no hypothesis on the measure: a measure prices the revealed market up to `T` exactly when
  it is a probability measure, it and the reference measure have the same null events among the
  events known at `T`, `D` is integrable on `{θ ≤ T}` and has the quoted means.
  `Market.absolutelyContinuous_trim_revealedSpace_iff` reads the condition on the null events on
  `{θ ≤ T}` and on `{T < θ}`. At every horizon the conditions add up to equivalence on the whole
  σ-algebra (`Market.isEquivProbMeasure_of_forall_isPricingMeasure_revealed`), so
  `forall_isPricingMeasure_revealed_iff` and its nonnegative form lost their hypotheses on the
  measure (a probability measure, absolutely continuous both ways) and gained the equivalence as
  a conclusion. The theorem with full equivalence, `isPricingMeasure_revealed`, is kept: its
  hypothesis is now known to be necessary.
- **One fair sign** (backlog 2). `MathFin.rademacher` is Mathlib's `bernoulliMeasure 1 (-1)` at
  `1/2`. The five lemmas about it are proved again from Mathlib's lemmas for that law, and no
  statement that mentions it changed. It stays in the maintainer's module, whose header is
  untouched.
- **One mixture** (backlog 3). `expMixture w x κ` and `expMixtureLaw w x κ` in
  `ExpMomentIndices.lean`, for a family `κ` of measures on any measurable space; `expAtomLaw` and
  `expSpreadLaw` are its instances for Dirac masses and for uniform laws. The total mass, the
  normalisation, the finiteness of a lower integral, the almost-sure lemma, absolute continuity,
  positive mass and dominated integrability are proved once. Two hypotheses went with the
  duplication: the positivity of the widths in `integrable_expSpreadLaw_of_abs_le` and the
  measurability of the set in `expAtomLaw_ne_zero_of_mem`. After the panel the two upper bounds
  ask `κ n univ ≤ 1`, and the three lemmas on the normalised law ask a finite total of the
  masses where they asked `n + 1 ≤ w (x n)`.
- **The widths in between** (backlog 4). For positive atoms with `w (x n) ≥ n + 1`, positive
  widths and a scale that is nondecreasing and nonnegative on `(0, ∞)` and gains a vanishing
  fraction of its height over each interval: if the widths are, for every `ε > 0`, eventually at
  most `exp (−(c − ε) · w (x n))` and frequently at least `exp (−(c + ε) · w (x n))`, the tail
  index of the spread law is `min (p̂, max (1 + c, 0))`
  (`tailExpMomentIndex_expSpreadLaw_eq_min`). The upper half is new
  (`lintegral_tail_expSpreadLaw_eq_top`, `tailExpMomentIndex_expSpreadLaw_le_ofReal`, on
  `mul_le_lintegral_call_expSpreadLaw`, the calc that sat inside the proof for widths bounded
  below; that bound, `tailExpMomentIndex_expSpreadLaw_le_one`, is now the case `c = 0`). The
  lower half asks the gain as a fraction where it asked a gain of at most `1`. Under the same
  conditions on the scale, positive widths that are eventually below `exp (−c · w (x n))` for
  every `c` keep the tail index of the atoms
  (`tailExpMomentIndex_expSpreadLaw_eq_of_forall_eventually_le_exp`, added after the panel). On
  the tripling scale the two laws of the entry below are the ends of one family:
  `TriplingScale.spreadLaw c`, widths `min (1/2) (exp (−c · w (n + 1)))`, with tail index
  `min (3, 1 + c)` for `c ≥ 0`, and the `limsup` of the implied volatility is
  `1 / √(2 T · min (3, 1 + c))` (`TriplingScale.limsup_impliedVol_spreadLaw`).
  `TriplingScale.halfCellLaw` is `spreadLaw 0` and the old `spreadLaw` is `spreadLaw 2`.
- **The existence theorem as a term** (backlog 5). `Market.asset_revealed_zero_of_pos` and
  `Market.asset_revealed_nonneg`, beside the two lemmas of the entry below, and
  `integral_max_zero_pos_iff` for the quote. `Market.exists_isStockPriceModel_map_asset_eq`, the
  new name of `Market.exists_isPricingMeasure_forall_maturity`, is a term: seven `have`s that
  name the data, and one anonymous constructor. At the commit of the round it was still a tactic
  block that closed with one `exact`, and the panel caught the word.
- **A law with a density for a scale with sharp rises** (backlog 6). For a scale that is
  nondecreasing and nonnegative on `(0, ∞)` and dominates the logarithm,
  `exists_expMomentIndex_lt_tailExpMomentIndex_of_not_hasNoSharpRises`: if the scale has sharp
  rises, there is a probability law with a density, all moments and unbounded support, with
  indices `1` and more than `1`. For `ε ≤ 1` a sharp rise persists over a stretch to the right
  (`exists_forall_lintegral_exp_lt`), and a nondecreasing scale gains at most `1` between two
  points of a short stretch (`exists_forall_le_add_one_of_monotoneOn`), so the atoms can be put
  where the masses can be spread. `exists_atoms_tailExpMomentIndex_ge` takes a property the
  atoms are to have. The necessity half of the criterion now refutes the formula with a law that
  has a density, and the equivalence of the two indices uses the same law.
- **The notes the final read had declined.** `expMomentIndex_eq_one_of_integrable_exp_iff` asks
  the equivalence for the exponents in `ℝ≥0` only. `integrable_pow_of_integrable_exp_scale`, a
  lemma about one scale that asked every exponent below `1`, is replaced by
  `integrable_pow_of_integrable_exp_mul_of_tendsto_div_log`: one positive exponent, any scale that
  dominates the logarithm. `Market.setIntegral_ite_of_le` takes the quote implicitly, like its
  companion. The tag of item 6 of the entry of corpus 934 names the two laws as they are called
  now, and the half cells as those to the right of the atoms `n + 1`.

### Lens gradients

1. **Inspired math.** Exemplar: `tailExpMomentIndex_expSpreadLaw_eq_min`. The tail index of the
   spread law is the smaller of that of the atoms and one plus the rate of the widths; the two
   ranges of the entry below are its ends. Next: one statement with
   `Filter.liminf (−log (δ n) / w (x n))` in place of `c`, of which this theorem and the one for
   widths below every exponential would be the cases of a finite and of an infinite value
   (backlog 1).
2. **Coherence.** Exemplar: `rademacher` on `bernoulliMeasure`, with Mathlib's lemmas doing the
   computing. Next: the law in a module of its own under `Probability/Laws/`, so that
   `Markets/Microstructure/RollSpread.lean` does not import the Gaussian modules for a fair sign
   (backlog 2).
3. **Zero slop.** Exemplar: the two hypotheses that left with the duplicated lemmas. Next: none
   found this round.
4. **Architecture.** Exemplar: `Market.IsStockPriceModel` in `Pricing/Market.lean`, below both
   the module that builds such markets and the module that reads their implied volatility. Next:
   none found this round.
5. **First principles.** Exemplar: `Market.isEquivProbMeasure_of_forall_isPricingMeasure_revealed`.
   The equivalence that the theorem at every horizon assumed is a consequence of its conclusion.
   Next: none found this round.
6. **Idiomatic register.** Exemplar: `exists_forall_le_add_one_of_monotoneOn`, an infimum where
   the design had a countable set of discontinuities. Next: none found this round.
7. **Concept clarity.** Exemplar: the docstring of `Market.IsStockPriceModel`, which says what
   the bundle leaves out, and cites the theorem by which asking every strike asks no more. Next:
   none found this round.
8. **Elegance.** Most beautiful: the family `spreadLaw c`. One parameter moves the `limsup` from
   the value of Piterbarg's formula to that of the counterexample. Next: power scales
   `w x = x ^ γ`, as before.

Dissolved:
- "Weaken `absolutelyContinuous_of_forall_trim_revealedSpace` to the natural dates, which is all
  its proof uses": its caller holds the hypothesis at every date, and the statement at every date
  is the one the criterion and the description speak of. The natural dates would be read back
  through a cast at the call site.
- "Weaken `tendsto_atTop_of_natCast_add_one_le` to `n ≤ a n`": every caller holds
  `n + 1 ≤ w (x n)`, the standing hypothesis of the file, and the weaker form would have no
  caller.
- "One home for the uniform law on an interval as a probability measure"
  (`isProbabilityMeasure_cond_Ioc` in `SpreadAtoms.lean`, written inline in
  `RevealedMarket.lean`): each is one application of Mathlib's
  `cond_isProbabilityMeasure_of_finite`, and a shared lemma would need a module below both for
  one line.
- "Drop the field `initial_pos` of `Market.IsStockPriceModel`, which follows from the others":
  kept as a field. The paper states `x₀ > 0` among its standing assumptions, and a reader of the
  structure sees a positive initial price without a derivation. The constructor from calls at
  large strikes derives it and does not ask it.
- "`TriplingScale.spreadLaw c` for `TriplingScale.spreadLaw` in a parenthesis of
  `docs/coverage.md`": refuted by its second reader. The parenthesis cites declarations by name.

### Ranked backlog

The items of the entry of 2026-11-26 stand as recorded there.

1. One statement for the tail index of `expSpreadLaw` in terms of
   `Filter.liminf (−log (δ n) / w (x n))`, with `tailExpMomentIndex_expSpreadLaw_eq_min` and
   `tailExpMomentIndex_expSpreadLaw_eq_of_forall_eventually_le_exp` as its cases (S). [retired: not filed, the tracker of the canonical repository is out of reach from this branch; for the maintainer to file at merge]
2. `MathFin.rademacher` in a module of its own under `Probability/Laws/`, so that
   `Markets/Microstructure/RollSpread.lean` does not import the Gaussian modules for a fair sign.
   The header of a module that holds a maintainer's definition is the maintainer's to settle
   (S). [retired: not filed, the tracker of the canonical repository is out of reach from this branch; for the maintainer to file at merge]

### A final read, after the fixes

Two more read-only reviewers on the tree after the fixes, each with a second reader on its
findings: the new declarations of the fix pass, with the docstrings of the laws modules; and
every changed sentence elsewhere, in the market modules, the blueprint, the corpus and
`docs/coverage.md`. 14 findings and no false Lean statement: none to fix at once, seven to fix,
seven notes, none refuted. All are applied.

- Four of the seven are the failure of the first pass again, in sentences written during the
  fix pass: a hypothesis dropped from a summary. The sentence on widths below every exponential
  in the module docstring of `SpreadAtoms.lean` lacked the two conditions on the scale. The two
  summaries of the new constructor, in `docs/coverage.md` and in a corpus scope, lacked the
  numéraire and the other conditions. The summary of the widths theorem in `docs/coverage.md`
  lacked its conditions on the atoms and on the scale.
- A corpus description wrote "at strikes above every level" for a hypothesis that asks some
  strike above every level. A scope's "Not covered" named widths that statement (vi) of the same
  entry covers.
- `Market.IsPricingMeasure.antitone_price_europeanCall` proved the monotonicity of the payoff
  inline. It cites the library's `antitone_call_payoff` now.
- From the notes: the constructor asked `x₀ > 0`, which follows from its other hypotheses (a
  call struck at a nonnegative level is worth at most the asset, whose price is `x₀`), and no
  longer does; a blueprint sentence cites the three declarations it combines; "whatever `c`" in
  a docstring that is about `c ≤ 0`; a line of 110 characters and an orphan line.

### Evidence

The mechanical floor, on the final tree: `lake build` of every default target (9970 jobs), the
blueprint export, the declaration index and `lake lint`, in the verify image; the ratchet with the
index metrics and `decl_index check`, with no count rising; `decl_diff` of the final declaration
index against that of `main`: 292 added, 6 removed, none renamed, no statement changed;
`scripts/lean-check.sh` on the twenty-five new or edited content modules; the host tests; and the
ledger, after the daemon re-verified the 120 rows that the edits of the round had restaled, none
failing. The curated `AxiomAudit.lean` pins forty-three declarations of the batch, nine of them
new (`Market.IsStockPriceModel`, `Market.IsStockPriceModel.exists_isLargeStrikeImpliedVol`,
`Market.IsStockPriceModel.of_frequently_price_europeanCall_pos`,
`Market.absolutelyContinuous_trim_revealedSpace_iff`,
`Market.isEquivProbMeasure_of_forall_isPricingMeasure_revealed`,
`tailExpMomentIndex_expSpreadLaw_eq_min`,
`tailExpMomentIndex_expSpreadLaw_eq_of_forall_eventually_le_exp`,
`exists_expMomentIndex_lt_tailExpMomentIndex_of_not_hasNoSharpRises`,
`integrable_pow_of_integrable_exp_mul_of_tendsto_div_log`) and two under a new name
(`Market.exists_isStockPriceModel_map_asset_eq`,
`TriplingScale.tailExpMomentIndex_spreadLaw_zero`). The three snippets that the fixes changed
were checked against the final oleans before the ledger ran. The pipeline passed on the tree of
the first commit of the round, where the gate on `docs/blueprint_nodes.json` was the one thing
red, and again on the final tree.

Not run, as before: `blueprint_issues check`, which needs the canonical tracker, and the kernel
replay. CI: a manual dispatch of `lean-build.yml` on the branch was refused again on 2026-11-29
(`403 Resource not accessible by integration`), and the repository of the pull request still has
no workflow run at all. The label `def:stock-price-model` joins the five of the batch, and the
six need their `Blueprint:` lines in the pull request that delivers them.

The reviewers read and did not compile; each change they proposed was compiled here before it
was kept.

## 2026-11-28 — corpus 936, modules 822 — the rest of the Piterbarg backlog: a revealed value without integrability, laws with a density, the initial price in one place

Scope: items 3, 4, 6 and 8 of the backlog of the entry below, on request. Two new modules,
`Probability/Laws/SpreadAtoms.lean` and `Pricing/RevealedMarketNotIntegrable.lean` (820 → 822),
two new entries, `mf-tripling-scale-spread-laws` and `mf-revealed-value-market-integrability`
(934 → 936), and edits to `RevealedMarket`, `OneDateMarket`, `Pricing/Market.lean`,
`ExpMomentIndices`, `TriplingScale`, `PiterbargConjecture`, `MarketSDF`, `Superhedging`,
`BlackScholes/Market.lean` and `Credit/MertonMarket.lean`.

Before any Lean was written the design was read by two verifiers (the criterion at a horizon with
its example; the spread laws, both indices computed again by hand) and two scouts (the call sites
of the initial price; the Mathlib lemmas the proofs would use). Then a panel of six read-only
reviewers on the working tree, one lens each: the mathematics of the revealed market; the
mathematics of the spread laws; the Lean against the house style; the prose of the Lean files;
the prose of the corpus and the docs; the record, that is, counts, names and the backlog. They
ran on a different model from the author's, and a second reader was set to refute each must-fix
finding. 99 findings: no false Lean statement, 11 to fix at once, none of them refuted, 51 to
fix, 18 upgrades, 19 notes.

### The standing first pass: prose against statement

The eleven must-fix findings are five sentences and one failure: a necessity, or a generality,
that no theorem states. It is the failure the outside review of 2026-11-27 named first in this
batch ("the gap needs the atoms"), written again while proving that remark wrong.

- "It does need the mass to sit close to the points where the scale has just risen" (module
  docstring of `SpreadAtoms.lean`) and "it needs the mass to sit just above the ramps" (the
  description of `mf-tripling-scale-spread-laws`, which ships in the dataset). What is proved is
  two ranges of widths, one that keeps the tail index and one that brings it to `1`. The half
  cells also begin at the top of each ramp, and they close the gap. Both sentences now state the
  two ranges and say that the widths in between are not treated.
- "A nonnegative value is then integrable", after a sentence about one horizon (the blueprint
  statement of `thm:revealed-market`). The theorem asks every horizon, and at one horizon the
  claim is false: a time that never comes before `T` leaves the value free.
- "It has the quoted mean over every event of the first coordinate" (the docstring and the scope
  of the example). The whole space is such an event, and the point of the example is that the
  mean does not exist there. The proof computes it over the events `{t < θ ≤ T}`, and the prose
  now says so.
- "The general statements are in `SpreadAtoms.lean` for any scale nondecreasing on `(0, ∞)`,
  atoms with `w(x_n) ≥ n + 1` and positive widths" (scope). Each statement had further
  hypotheses. The entry now states the two general bounds as (iv) and (v), with theirs.

The rest of what the panel found in the prose:

- "For `t ≤ T`" in six places, where the dates are nonnegative and the time of revelation is any
  measurable function; read over the reals the "only if" is false. Now `0 ≤ t ≤ T`.
- A `Q` that its paragraph never called a probability measure equivalent to the reference
  measure, which the "if" direction needs.
- "Would need the scale to be continuous from the right at the atoms" (a scope's "Not covered"):
  a third necessity. The clause is gone.
- "The law on the ramps, with a density" for a law whose mass lies just past the ramps, and "the
  mass then sits where the scale is a line" as what separates the two laws. Both sit on a line;
  the width separates them.
- "The rest of that backlog is closed" with item 7 open; "it exhibits the law" of an existential
  statement; a bullet that put the refuting market in the paper's class at every real rate;
  "exceeds the strike" for the value grown at the rate; "stay above" for a bound that holds
  frequently.
- The junk value of `expSpreadLaw`: the docstring did not say that the measure is zero when the
  total mass is infinite, or that an interval of width `δ_n ≤ 0` loses its mass.

### Upgrades executed

- **A revealed value without integrability** (backlog 8). `Market.isPricingMeasure_revealed_iff`:
  a probability measure equivalent to the reference measure prices the market up to `T` exactly
  when `D` is integrable on `{θ ≤ T}` and has the quoted mean over each `{t < θ ≤ T}`. Up to `T`
  the market is that of the value frozen at `T`, which is integrable, so the theorem with
  integrability applies to it and `IsPricingMeasure.congr` carries the measure over; no second
  martingale argument is written.
- **Integrability from the negative part.** The proof for a nonnegative value used the sign only
  to bound the positive part, so the hypothesis of
  `Market.integrable_of_isPricingMeasure_revealed_of_negPart` is an integrable negative part,
  and the nonnegative case is its corollary. From the panel.
- **The hypothesis shown to be needed.** `Market.exists_isPricingMeasure_revealed_not_integrable`:
  under the uniform law on `(0, 1]` and a fair coin, the time `1/|u|` and the value `s₀ ± θ`. It
  is not the example of the entry below (a time with values `1, 2, …`): one measurable time on a
  product space lets `setIntegral_prod_mul` do the computation. It has its own module, so that
  `Bernoulli` and `NonIntegrable` do not reach the modules downstream of `RevealedMarket.lean`.
- **Laws with a density** (backlog 6). `expSpread w x δ` is the series of the masses times
  Mathlib's uniform laws `volume[|Ioc (x n) (x n + δ n)]`, and `expSpreadLaw` its normalisation
  by the total mass of the atoms. Three general bounds:
  `tailExpMomentIndex_expSpreadLaw_le`, `min_le_tailExpMomentIndex_expSpreadLaw` and
  `tailExpMomentIndex_expSpreadLaw_le_one`. On the tripling scale `TriplingScale.spreadLaw` has
  the indices `1` and `3` and `TriplingScale.halfCellLaw` has `1` and `1`. The statement of
  record, `exists_not_piterbargFormula`, is now for the law with a density, and says that the
  scale violates (57); the corpus sentence that claimed it had no conjunct behind it.
- **Three hypotheses that were not used.** `tailExpMomentIndex_expSpreadLaw_le_one` asked a
  finite mean, atoms that go to infinity and a scale that tends to infinity. With the call
  prices as lower integrals none is needed:
  `lintegral_tail_eq_top_of_frequently_mul_exp_le_lintegral_call`, along any strikes where the
  scale tends to infinity. The statement with Bochner integrals along all strikes is now its
  instance. `lintegral_tail_expSpreadLaw_lt_top` lost the positivity of the widths.
- **The initial price in one place** (backlog 3).
  `IsPricingMeasure.integral_deflator_mul_asset_of_ae_eq` beside `price_pay_obs_of_ae_eq`, and
  four sites through them: `IsPricingMeasure.integral_sdf_mul_asset` (`MarketSDF.lean`),
  `IsPricingMeasure.mem_martingaleProbVectors`, `integrable_integral_discounted_pathAssets` and
  `integral_eq_of_isPricingMeasure_oneDate`. `BlackScholes.ae_asset_zero_eq` replaces two copies
  of their premise, in the Black–Scholes market and in Merton's firm.
- **The product market in lemmas** (backlog 4). `Market.map_asset_revealed_prod` and
  `Market.price_europeanCall_revealed_prod_pos`, from which the existence theorem is assembled.
- **Lifted.** `expMomentIndex_eq_one_of_integrable_exp_iff` (three callers) and
  `aemeasurable_of_monotoneOn_Ioi`; `lintegral_tail_mono` and
  `lintegral_tail_lt_top_of_lt_tailExpMomentIndex`; `Market.setIntegral_ite_of_le` and
  `Market.setIntegral_ite_of_ge`, the split of `{s < θ}` written once where two proofs had it;
  `TriplingScale.limsup_impliedVol_of_tailExpMomentIndex_eq`, the step from the index `3` to
  `1/√(6T)` for both laws; `integrable_pow_law` through the lemma that gives the moments of the
  spread law.

### Lens gradients

1. **Inspired math.** Exemplar: `Market.isPricingMeasure_revealed_of_integrableOn`. Freezing the
   value at the horizon turns a theorem with a hypothesis into one without it. Next: the same
   criterion for a measure equivalent to the reference measure only on the events known at the
   horizon, which is all that `IsPricingMeasure` asks (backlog 1).
2. **Coherence.** Exemplar: `expSpread` on `ProbabilityTheory.cond`, and the coin of the example
   on `bernoulliMeasure`; neither is written by hand. Next: one fair sign in the library, where
   `MathFin.rademacher` is `(δ₁ + δ₋₁)/2` by hand (backlog 2).
3. **Zero slop.** Exemplar: the three hypotheses dropped above. Next: the lemmas that
   `expAtomLaw` and `expSpreadLaw` each prove for themselves (backlog 3).
4. **Architecture.** Exemplar: the example in its own module. Next: the same item; the two laws
   are one mixture, of Dirac masses and of uniform laws.
5. **First principles.** Exemplar: a theorem where the entry below had "the integrability is
   needed" in prose. Next: the widths between the two ranges, about which nothing is known here
   (backlog 4).
6. **Idiomatic register.** Exemplar:
   `lintegral_tail_eq_top_of_frequently_mul_exp_le_lintegral_call`, stated along a filter of
   strikes. Next: `Market.exists_isPricingMeasure_forall_maturity` as a term, which the entry
   below asked for and the two lemmas only half deliver (backlog 5).
7. **Concept clarity.** Exemplar: the module docstring of `SpreadAtoms.lean` after the fix: two
   ranges of widths, each with its theorem, and one sentence for what is not treated. Next: a
   `Prop` for Gulisashvili's class when a sixth statement repeats it (item 7 of the entry below).
8. **Elegance.** Most beautiful: the value frozen at the horizon. Next: power scales
   `w x = x ^ γ`, as before.

Dissolved:
- "State the criterion with `θ ⁻¹' Set.Ioc s t`": the module writes its events as
  `{ω | t < θ ω}` throughout, and the split is now in one lemma.
- "Derive `integral_eq_of_isPricingMeasure_revealed` from the identity on `{s < θ ≤ t}` by
  monotone convergence": the same length as the dominated convergence it would replace.
- "Drop the conjunct `IsProbabilityMeasure P` of the example, which the pricing measure implies":
  kept, the statement then says what `P` is without a second lemma.
- "Derive the finite mean inside `tailExpMomentIndex_expSpreadLaw_eq_expMomentIndex`": moot, the
  mean is no longer a hypothesis.
- "Generalise `TriplingScale.limsup_impliedVol` and add no second name": two reviewers asked for
  the core lemma and the statement for the law with a density beside it, and a corpus entry
  cites the atomic statement by name. The core and both instances are there.

### Ranked backlog

Item 7 of the entry below stands, with its trigger not fired (it is done in the round of 2026-11-29,
recorded above); the items of the entry of
2026-11-26 stand as recorded there.

1. `Market.isPricingMeasure_revealed_iff` for a probability measure equivalent to the reference
   measure on the events known at the horizon only: the trimmed measures of `IsPricingMeasure`,
   in both directions (M). [done: `Market.isPricingMeasure_revealed_iff` with no hypothesis on the measure, the two conditions on the trimmed measures being on the right of the equivalence, read on `{θ ≤ T}` and `{T < θ}` by `Market.absolutelyContinuous_trim_revealedSpace_iff`; at every horizon, `Market.isEquivProbMeasure_of_forall_isPricingMeasure_revealed`; in the round of 2026-11-29 recorded above]
2. One fair sign: `MathFin.rademacher` (`Probability/Dependence/CorrelationFallacies.lean`) as
   Mathlib's `bernoulliMeasure 1 (-1)`, or replaced by it at its callers (S). [done: `MathFin.rademacher` is `bernoulliMeasure 1 (-1)` at `1/2`, in the round of 2026-11-29 recorded above]
3. One weighted mixture under `expAtomLaw` and `expSpreadLaw`, masses `exp (−w (x n))` times a
   family of probability measures, so that the total mass, the normalisation, the finiteness
   lemma and the almost-sure lemma are proved once (M). [done: `expMixture` and `expMixtureLaw` in `Probability/Laws/ExpMomentIndices.lean`, with `expAtomLaw` and `expSpreadLaw` as instances, in the round of 2026-11-29 recorded above]
4. The tail index of `expSpreadLaw` for widths between `exp (−c · w (x n))` and a positive
   constant (M). [done: `tailExpMomentIndex_expSpreadLaw_eq_min` for widths with an exponential rate, `tailExpMomentIndex_expSpreadLaw_eq_of_forall_eventually_le_exp` for widths below every exponential, and `TriplingScale.tailExpMomentIndex_spreadLaw` for the family `TriplingScale.spreadLaw c`, in the round of 2026-11-29 recorded above]
5. `Market.exists_isPricingMeasure_forall_maturity` as a term: the start and the nonnegativity of
   the revealed asset under a product measure as lemmas, beside the two of this round (S). [done: the theorem, renamed `Market.exists_isStockPriceModel_map_asset_eq`, is a term over `Market.asset_revealed_zero_of_pos`, `Market.asset_revealed_nonneg` and `integral_max_zero_pos_iff`, beside the two lemmas of this round, in the round of 2026-11-29 recorded above]
6. A law with a density that separates the indices of an arbitrary scale with sharp rises, from
   `exists_atoms_tailExpMomentIndex_ge` and `min_le_tailExpMomentIndex_expSpreadLaw` (M). [done: `exists_expMomentIndex_lt_tailExpMomentIndex_of_not_hasNoSharpRises`, in the round of 2026-11-29 recorded above]

### A final read, after the fixes

Four more read-only reviewers on the tree after the fixes: the prose of the Lean files; the prose
of the corpus and the docs; every new or changed declaration, statement and proof, with its edge
cases; the record. Each had a skeptic on its findings. 33 findings and no false Lean statement:
every new theorem is true as written in the edge cases they tried (a width `δ n ≤ 0`, `c < −1`, a
time with negative values, `T = 0`, a first factor that is not a finite measure), and every
hypothesis is used except a finiteness instance on `Market.setIntegral_ite_of_ge`, which
`lake lint` flagged in the same hour.

- Three to fix at once. Two are one sentence, "the general statements, for any scale and any
  atoms, are in `SpreadAtoms.lean`", in the module docstring of `TriplingScale.lean`: the same
  failure once more, in a sentence written before the first panel and missed by it. The third is
  the two ledger rows that were not yet written.
- Nineteen to fix, two of them already applied when the skeptics read. Hypotheses dropped from
  summaries: "no hypothesis on `D`" where the value is still measurable; a bullet on the three
  `limsup` lemmas without the numéraire and `T > 0`; "a value of that law is revealed" where the
  discounted value `e^{−rT} X` is; a snippet docstring without the class of measures of its
  third conjunct; a scope that said "the function is eventually bounded", which no declaration
  concludes. All applied.
- Eleven notes, six applied.

Dissolved: "weaken `expMomentIndex_eq_one_of_integrable_exp_iff` to exponents in `ℝ≥0`" (its three
callers hold the equivalence over the reals); "state `integrable_pow_of_integrable_exp_scale`
with `0` interior to the `integrableExpSet`" (both callers hold integrability for every `p < 1`);
"rename the helper lemmas `setIntegral_frozen_…`" (nothing in the Lean is called frozen; the
names say what the statements are).

### Evidence

The mechanical floor, on the final tree: `lake build` of every default target (9970 jobs), the
blueprint export, the declaration index and `lake lint`, in the verify image; the ratchet with the
index metrics and `decl_index check`, with no count rising; `decl_diff` of the final declaration
index against that of `main`, built in this session from a worktree of `30b8116`: 234 added, 6
removed, none renamed, no statement changed; `scripts/lean-check.sh` on the twenty-four new or
edited content modules; the host tests; and the ledger, after the daemon re-verified the 116 rows
that the edits of the round had restaled and wrote the two new ones, none failing. The curated
`AxiomAudit.lean` pins thirty-four declarations of the batch, ten of them new
(`Market.isPricingMeasure_revealed_iff`,
`Market.integrable_of_isPricingMeasure_revealed_of_negPart`,
`Market.exists_isPricingMeasure_revealed_not_integrable`,
`Market.limsup_impliedVol_eq_of_tailExpMomentIndex_eq`,
`lintegral_tail_eq_top_of_frequently_mul_exp_le_lintegral_call`,
`min_le_tailExpMomentIndex_expSpreadLaw`, `tailExpMomentIndex_expSpreadLaw_eq_expMomentIndex`,
`TriplingScale.tailExpMomentIndex_spreadLaw`, `TriplingScale.tailExpMomentIndex_halfCellLaw`,
`TriplingScale.limsup_impliedVol_spreadLaw`), and the four snippets that are new or changed were
checked against the final oleans. The first run of the pipeline, on the tree before the final
read, failed `lake lint` on the unused instance named above; the run on the final tree passed.

Not run, as before: `blueprint_issues check`, which needs the canonical tracker, and the kernel
replay. CI: a manual dispatch of `lean-build.yml` on the branch was refused
(`403 Resource not accessible by integration`), and the repository of the pull request still has
no workflow run at all. The reviewers read and did not compile; each change they proposed was
compiled here before it was kept.

## 2026-11-28 — corpus 934, modules 820 — Piterbarg's formula after an outside review: an atom at zero, markets of the paper's class, what the atoms are for

Scope: the revision of the batch of 2026-11-26 (below) that answers a review of its pull request.
One new module, `Pricing/RevealedMarket.lean`, one new entry, `mf-revealed-value-market` (corpus
933 → 934), and edits to `SharpRises`, `ExpMomentIndices`, `TriplingScale`, `MarketImpliedVol`,
`PiterbargConjecture` and `Pricing/Market.lean`.

The outside review (2026-11-27, of the head `219f115`) confirmed the mathematics and listed four
gaps: a wrong inequality in the comment that opens `SharpRises.lean`; sufficiency stated for an
asset that is positive almost surely, where the problem allows `X_T = 0` with positive
probability; refuting markets that were one-date markets, which meet the paper's class `PF_∞` at
one maturity only; and a corpus sentence saying that the gap between the indices needs the atoms.

Then a panel on the revised tree: seven read-only reviewers, one lens each (the first two gaps;
fidelity to the paper's class; the mathematics of the new module, derived again by hand; the Lean
of the revision against the house style; the prose of the Lean files; the prose of the corpus and
the docs; the fourth gap, computed, with the quantifiers of the statements of record). They ran
on a different model from the author's. 39 findings: no false statement, 19 to fix now, 17 notes,
3 upgrades. A first attempt of the panel the day before was cut off by a usage limit before any
reviewer reported; nothing of it was used.

### The standing first pass: prose against statement

From the outside review:

- `SharpRises.lean` explained that the tail integral of the atomic law is finite for every
  `p < 1 + ε` by `A_p(x) ≤ e^{(p−1)w(x)}·A_1(x)`. For `p < 1` that bound goes the other way; there
  `A_p ≤ A_1` because `w ≥ 0`, which is what `max q 1` does in the proof. The comment and the
  scope of the entry now give both cases.
- "The gap needs the atoms at the top of the ramps" claimed a necessity that nothing proves. In
  this construction the mass sits at the tops; each atom spread over a short enough interval to
  its right gives a law with a density whose indices are still at most `1` and at least `3`, and
  the same masses spread over `[n, n + 1/2]` have equal indices. A reviewer of the panel
  computed both for the actual scale. Neither is formalized, and the three places that mention
  them say so. (Both are theorems since the round recorded above: `TriplingScale.spreadLaw` and
  `TriplingScale.halfCellLaw`.)

From the panel, each a summary that said more, or less, than its statement:

- Five summaries of sufficiency dropped the positive price of the asset delivered at `T`: two
  bullets of the module docstring of `PiterbargConjecture.lean`, the criterion's blueprint
  statement and two snippet docstrings. Without it the asset could vanish identically.
- "Calls worth something at every maturity" in five places, where the statements have every
  positive maturity; at maturity `0` a call struck above the spot is worth nothing.
- The blueprint title of the criterion still said "in every market" over a statement about the
  markets of one class.
- Two "Main results" bullets: one dropped the finite mean and the unbounded support of the law,
  the other dropped `T > 0` and read an existential as a universal.
- "The first four are Gulisashvili's standing assumptions" counted the bullet that names the
  terminal law, which is a property of the witness.
- The docstring of `expMomentIndex` still said the law is carried by `(0, ∞)`.
- The entry on the two indices was named "for Every Law"; for a law that charges the negative
  reals the equivalence is false. The name now carries the class.
- A scope called `p̃ = ∞` a standing assumption of the paper; it is the hypothesis of Section 4.
  Another cited `IsLargeStrikeImpliedVol.eventuallyEq`, which the proof does not use.
- The two entries that now speak of the paper's class cited Section 4 only; the class is in
  Section 1.
- "An independent uniform time before `T`": the time is uniform on `(0, T]`.

Found while applying them: the module docstring said that Gulisashvili's theorem and the
equivalence with the equality of the indices are stated for a nonnegative asset; only the
sufficiency of (57) asks it.

### Upgrades executed

- **An atom at zero.** `tailExpMomentIndex_le_expMomentIndex` takes a finite measure on the
  nonnegative reals: an atom at `0` adds `exp (q · w 0)` times its mass to the exponential moment
  and nothing to the tail integral, one more constant in the pointwise bound and a singleton in
  the measurability of `w`. `Market.piterbargFormula_of_hasNoSharpRises` and
  `Market.piterbargFormula_id` take an asset that is nonnegative at `T` and a positive price of
  the asset delivered at `T`.
- **The class of the conjecture in both equivalences.** For the indices: laws on the nonnegative
  reals with all moments finite and unbounded support, which are exactly the laws of an
  admissible `X_T` (`expAtomLaw_Ioi_ne_zero` gives the support of the refuting law at three
  sites, two of which derived it by hand). For the markets: the money-market numéraire at a rate
  `r ≥ 0`, a pricing measure up to every horizon, an asset that starts almost surely at a
  constant `x₀ > 0` and is nonnegative at every date, and calls of every positive maturity worth
  something. The panel found the first version of this class wider than the paper's in two
  places, every real rate and nonnegativity only almost surely; an equivalence over a wider
  class says less in the direction that matters, so both were narrowed. Sufficiency at every
  real rate and for an almost surely nonnegative asset stays as its own theorem.
- **The market of a value revealed at a random time.** `Pricing/RevealedMarket.lean`: the
  discounted price is the quote until a time `θ` and the value `D` from `θ` on; an event is
  known at `t` when it contains `{t < θ}` or misses it. Under `∫_{t<θ} D dQ = s₀·Q{t < θ}` the
  price at `t` is a version of `𝔼_Q[D | 𝓕_t]` (`Market.ae_eq_condExp_revealedSpace`), so the
  pricing measure costs `martingale_condExp`, `Martingale.congr_ae` and
  `martingale_min_of_martingale`. For a value independent of the time the condition is Fubini's
  theorem (`Market.isPricingMeasure_revealed_prod`, stated for the market itself, on any first
  factor), and `Market.exists_isPricingMeasure_forall_maturity` realises every law on the
  nonnegative reals with a finite mean and unbounded support at a maturity `T > 0`.
- **Nonnegative in every scenario.** The market reveals the positive part of the coordinate,
  which is the coordinate itself almost surely, so the statements say `∀ t ω, 0 ≤ S_t ω` and the
  scopes lost a caveat.
- **The one-date market is the deterministic case.** `Market.revealedFiltration_const` and
  `Market.asset_revealed_eq_asset_oneDate`: a revelation at a date `τ` has the information of
  `Market.oneDate` and, up to `τ`, its asset. The module is not a second market beside the
  first; what is still double is the proof (backlog 2).
- **Out with their only use.** `Market.exists_isPricingMeasure_asset_eq`, the one-date
  realisation of a law, and `IsPricingMeasure.price_pay_obs_pos_of_ae_pos` are deleted; both
  were added by the first version of this batch.
- **The spot where it belongs.** `IsPricingMeasure.price_pay_obs_of_ae_eq` sits beside
  `price_pay_obs` in `Pricing/Market.lean`, for any asset and any date up to the horizon. Its
  first version was in a `Models/` module, for one asset at the horizon, under a name that read
  as "the asset is zero".
- **Interfaces.** `revealedFiltration_apply` replaces two `change` lines; the bridge lemma is
  named for both of its sides.

### Lens gradients

1. **Inspired math.** Exemplar: `Market.ae_eq_condExp_revealedSpace`. One observation carries
   the module: an event known at `t` meets `{t < θ}` in nothing or in all of it. Next: the
   converse, that a pricing measure at every horizon forces the condition on the quote, which
   makes `isPricingMeasure_revealed` an equivalence as the one-date market has (backlog 1).
2. **Coherence.** Exemplar: `Market.isPricingMeasure_revealed`, three library lemmas and no
   martingale property proved by hand. Next: `IsPricingMeasure.congr` for markets that agree up
   to the horizon, and `isPricingMeasure_oneDate` as its instance at a deterministic date
   (backlog 2).
3. **Zero slop.** Exemplar: the two lemmas deleted with their only use, and
   `expAtomLaw_Ioi_ne_zero` in place of three derivations. Next: the inline copies of "priced at
   its initial price, which is a constant", beginning with `MarketSDF.integral_sdf_mul_asset`,
   through `price_pay_obs_of_ae_eq` (backlog 3).
4. **Architecture.** Exemplar: `Market.isPricingMeasure_revealed_prod`, an explicit statement
   about the market under the existential one. Next: the law at the maturity and the positive
   calls of that market as lemmas, so that the existence proof assembles them (backlog 4).
5. **First principles.** Exemplar: `forall_piterbargFormula_iff_hasNoSharpRises` after the
   narrowing: every hypothesis of the class is one of the paper's, and the refuting market of
   the proof meets each. Next: the start at `x₀` in every scenario, by a time of revelation
   that takes its values in `(0, T]` (backlog 5).
6. **Idiomatic register.** Exemplar: `revealedSpace`, a σ-algebra given by its three closure
   proofs as terms. Next: the four-bullet proof of the existence theorem, which the lemmas of
   backlog 4 shorten to a term.
7. **Concept clarity.** Exemplar: the sentence of the module docstring that says what the
   information is: everything is known where the value has been revealed, and nothing is
   distinguished where it has not. Next: the two remarks on atoms as theorems (backlog 6).
8. **Elegance.** Most beautiful: the atom at zero. The problem's wider class costs one summand
   and one singleton, because the tail integral over `(0, x)` is empty at `x = 0`. Next: power
   scales `w x = x ^ γ` satisfy (57), item 11 of the entry below, still the only family of
   scales the formula is known to hold for besides the identity.

Dissolved:
- "Name `x₀` as the Black–Scholes spot in the existential statements": it follows from two of
  their conjuncts by `price_pay_obs_of_ae_eq`, and the descriptions say it; a derived conjunct
  would lengthen five statements.
- "Bundle the class in a `Prop` structure": the library spells such hypotheses out
  (`exists_market_of_isNormalizedCallPrice`), and a snippet must restate its statement in full.
  To revisit at a sixth use (backlog 7).
- "Define `oneDate` through `revealed`": after `τ` the one-date asset stays at its value, which
  the revealed market does not reproduce when `r ≠ 0`, and five modules unfold the definition.
  The definition stays; its theorem can become an instance (backlog 2).
- "Write the exact indices `1` and `3` for the law with a density": the reviewer's computation
  gives them, but nothing formal does, and the weaker "at most `1` and at least `3`" is what the
  argument of the outside review shows. (Delivered by the round recorded above:
  `TriplingScale.expMomentIndex_spreadLaw` and `TriplingScale.tailExpMomentIndex_spreadLaw`.)
- "`simpa` for the transport of the support along the law": the folded form did not compile, a
  preimage against a set-builder; a goal-directed rewrite of two lines replaced the ladder.
- "The class is too narrow or too wide for the admissible `X_T`": checked by the panel. The
  laws of an admissible `X_T` are exactly the laws on the nonnegative reals with all moments and
  unbounded support, one inclusion by `PF_∞` and the other by the existence theorem.

### Ranked backlog

Items 1 to 6, 8 and 10 to 12 of the entry of 2026-11-26 stand as recorded there; its items 7 and
9 are delivered by this revision.

1. `integral_eq_of_isPricingMeasure_revealed`: a pricing measure at every horizon, with `D`
   integrable, has `∫_{t<θ} D dQ = s₀·Q{t < θ}` for every `t` (the martingale property on
   `{s < θ}`, then dominated convergence) (S). [done: `Market.integral_eq_of_isPricingMeasure_revealed` and the equivalence `Market.forall_isPricingMeasure_revealed_iff` in `Pricing/RevealedMarket.lean`, later the same day]
2. `IsPricingMeasure.congr` in `Pricing/Market.lean` for two markets with the same reference
   measure, filtration and numéraire whose assets agree up to `T`; then `isPricingMeasure_oneDate`
   from `isPricingMeasure_revealed` at a deterministic date, and `deflatedStep`,
   `deflated_oneDate_min` deleted (M). [done: `Market.IsPricingMeasure.congr` in `Pricing/Market.lean`, with `Market.isPricingMeasure_oneDate` derived through it and the date step deleted too, later the same day]
3. `MarketSDF.integral_sdf_mul_asset` and the other inline derivations of the initial price of a
   traded asset through `IsPricingMeasure.price_pay_obs_of_ae_eq` (S). [done: four sites through `IsPricingMeasure.price_pay_obs_of_ae_eq` or its integral form `IsPricingMeasure.integral_deflator_mul_asset_of_ae_eq`, in `MarketSDF.lean`, `Superhedging.lean`, `BlackScholes/Market.lean` and `OneDateMarket.lean`, in the round recorded above]
4. The law at the maturity and the positivity of the calls of the revealed market under a
   product measure, as lemmas beside `isPricingMeasure_revealed_prod` (S). [done: `Market.map_asset_revealed_prod` and `Market.price_europeanCall_revealed_prod_pos` in `Pricing/RevealedMarket.lean`, in the round recorded above]
5. The refuting market with `S_0 = x₀` in every scenario: the time of revelation clipped to
   `(0, T]`, which asks `isPricingMeasure_revealed_prod` for a measurable function of the second
   coordinate (S). [done: `Market.exists_isPricingMeasure_forall_maturity` with `∀ ω, S_0 ω = x₀`, on `Market.isPricingMeasure_revealed_prod` for a measurable time on any second factor, later the same day]
6. The two remarks on atoms as theorems: a law with a density on the tripling scale whose
   indices are `1` and `3`, and equal indices for the masses spread over `[n, n + 1/2]` (M). [done: `TriplingScale.spreadLaw 2` and `TriplingScale.spreadLaw 0` (the half cells to the right of the atoms `n + 1`, `n : ℕ`; `spreadLaw 0` was `halfCellLaw` until 2026-11-29), on the general bounds of `Probability/Laws/SpreadAtoms.lean`, in the round recorded above]
7. A `Prop` for Gulisashvili's class, if a sixth statement repeats its five conditions (S). [done: `Market.IsStockPriceModel` in `Pricing/Market.lean`, with the five statements and their four snippets stated through it, in the round of 2026-11-29 recorded above; done on request, before the trigger fired]
8. The integrability hypothesis of the converse, settled in Lean. For a nonnegative value it
   follows: a pricing measure at every horizon has `∫_{θ≤n} D dQ` bounded in `n`, so
   `D ≥ 0` is integrable (`AECover.integrable_of_integral_bounded_of_nonneg_ae` along
   `{θ ≤ n}`). For a value of both signs it cannot be dropped: the panel's example as a
   theorem (M). [done: `Market.isPricingMeasure_revealed_iff`, `Market.integrable_of_isPricingMeasure_revealed_of_negPart` and `Market.exists_isPricingMeasure_revealed_not_integrable`, in the round recorded above, with another example than the panel's]

### Evidence

The mechanical floor, on the final tree: `lake build` of every default target (9968 jobs), the
blueprint export, the declaration index, `lake lint`, the ratchet with the index metrics and
`decl_index check`, all in the verify image; the host tests; and the ledger, after the daemon
re-verified the 116 rows that the new lemma in `Pricing/Market.lean` and the edits to the modules
of the batch had restaled. No ratchet count rises. The curated `AxiomAudit.lean` pins twenty-two
declarations of the batch, four of them new (`Market.ae_eq_condExp_revealedSpace`,
`Market.isPricingMeasure_revealed`, `Market.exists_isPricingMeasure_forall_maturity`,
`exists_market_not_piterbargFormula_of_lt`), and the four changed snippets were checked against
the final oleans.

Not run: `blueprint_issues check`, which needs the canonical tracker; the kernel replay, a
monthly job; and CI, since the repository of the pull request has no workflow run at all. The
label `thm:revealed-market` joins the four of the batch, and the five need their `Blueprint:`
lines in the pull request that delivers them.

The reviewers read and did not compile; every change they proposed was compiled here before it
was kept, and the `simpa` form named above did not survive. All nineteen fix-now findings were
applied. Of the notes, those on wording were applied too; the rest, with the three upgrades, are
in the backlog or among the dissolved items, each with its reason.

### Later the same day: three items of the backlog, delivered

Items 1, 2 and 5 of the backlog above, on request.

- **The condition on the quote is necessary.** `Market.integral_eq_of_isPricingMeasure_revealed`:
  a measure that prices the revealed market up to every horizon, for which `D` is integrable, has
  `∫_{t<θ} D dQ = s₀·Q{t < θ}` for every `t`. The event `{t < θ}` is known at `t`, so the price
  at every later date `n` has the integral of the quote over it, and the price at `n` tends to
  `D`, dominated by `|D| + |s₀|`. With `isPricingMeasure_revealed` it is an equivalence,
  `Market.forall_isPricingMeasure_revealed_iff`, as the one-date market has.
- **The one-date market is an instance.** `Market.IsPricingMeasure.congr` in `Pricing/Market.lean`:
  two markets with the same reference measure and information whose deflated assets agree up to
  the horizon have the same pricing measures up to it. `Market.isPricingMeasure_oneDate` is now
  the theorem of the revealed market at a deterministic date, carried over by it. The information
  of the one-date market is defined as `revealedFiltration` at the constant time, so the bridge
  lemma for the filtrations of the review above is gone with the second construction. Deleted
  with the old proof and the old definition: `Market.deflatedStep`, `Market.deflated_oneDate_min`,
  `Market.dateStep` and its three lemmas; `Market.deflated_oneDate_of_lt` and
  `Market.deflated_oneDate_self` say what the first two said. `OneDateMarket.lean` imports
  `RevealedMarket.lean` and no longer `TimeChange.lean`.
- **The start at `x₀` in every scenario.** `Market.isPricingMeasure_revealed_prod` takes a time of
  revelation that is a measurable function of the second coordinate, on any second factor. The
  refuting market reads its time on the second coordinate where that lies in `(0, T]` and takes
  `T` elsewhere, so `∀ ω, S_0 ω = x₀`. The three existence theorems say so; the class of the
  criterion keeps the start almost sure, which is the paper's own assumption.

A panel of four read-only reviewers read the change (the mathematics of the converse; the
transfer lemma and the one-date market; the start and the statements that carry it; the Lean):
20 findings, no false statement, 9 to fix now, 3 upgrades, 8 notes. One reviewer built the
example that shows the integrability of `D` is needed for a value of either sign: a time with
values `1, 2, …` and, on `{θ = k}`, `D = s₀ ± a_k` by a fair coin with `∑ p_k a_k = ∞`.

Prose against statement, from the panel: "the call pays at least where" had no object and now
says that the call pays a positive amount there; the Fubini identity in a docstring used a `θ` it
had not introduced; "exactly when" in the module docstring of `OneDateMarket.lean` holds for
`τ > 0` only, which the converse's own docstring said and the paragraph did not (it predates this
work); a docstring said "a market of Gulisashvili's class" at every real rate.

Applied from the panel beyond the wording: the definition of `dateFiltration` named above, which
two reviewers reached independently, one as a fix and one as an upgrade; the product lemma on any
second factor; `tendsto_nhds_unique_of_eventuallyEq` and `tendsto_atTop_of_eventually_const` in
place of a limit assembled by hand; `convert … using 2` in the transfer lemma in place of the
market written out field by field; the clipped time named once through an `obtain`; three
redundant imports dropped.

Dissolved: "weaken the filtration hypothesis of `IsPricingMeasure.congr` to agreement up to the
horizon". It is true, since past the horizon the frozen asset is known, but no caller has
filtrations that differ there, and the proof would rebuild the martingale past the horizon
instead of reusing it.

The gradients move with the delivery. Inspired math: next is the converse for a nonnegative value
without the integrability hypothesis (backlog 8). Coherence: next is backlog 3. First principles:
next is the reviewer's example as a theorem, so that the hypothesis of the converse is shown to be
needed and not only said to be (backlog 8 too).

After the panel, on the last read of the prose: the scope of `mf-revealed-value-market` said that
the converse "needs" an integrable value with nothing formal behind the word. It now gives the
example and says that it is not formalized, and lists the nonnegative case under "Not covered".

Evidence, on the final tree: `lake build` of every default target (9968 jobs), the blueprint
export, the declaration index and `lake lint`, in the verify image; the ratchet with the index
metrics and `decl_index check`, with no count rising; the host tests; `scripts/lean-check.sh` on
the eighteen new or edited content modules; and the ledger, after the daemon re-verified the 149
rows that the edits to `Pricing/Market.lean`, `Pricing/OneDateMarket.lean`,
`Probability/Martingales/TimeChange.lean` and the modules of the batch had restaled, none
failing. The curated
`AxiomAudit.lean` pins twenty-four declarations of the batch, two of them new
(`Market.forall_isPricingMeasure_revealed_iff`, `Market.IsPricingMeasure.congr`), and the four
changed snippets were checked against the final oleans. Not run, as above: `blueprint_issues
check`, the kernel replay and CI. The reviewers read and did not compile; each change they
proposed was compiled here before it was kept.

## 2026-11-26 — corpus 933, modules 819 — Piterbarg's formula: Gulisashvili's theorem, the criterion and a counterexample, read before they land

Scope: the answer to the survey candidate "Piterbarg's conjecture on the implied-volatility
lim sup when all moments are finite". Nine entries (corpus 924 → 933) and ten new modules:
`LogDominated`, `UnitCellGluing`, `CallTransform`, `ExpMomentIndices`, `SharpRises`,
`TriplingScale`, `LargeStrikeBounds`, `ImpliedVolLargeStrike`, `MarketImpliedVol`,
`PiterbargConjecture`. Six existing modules were edited: `Pricing/Market.lean`,
`Pricing/OneDateMarket.lean`, `PriceBounds.lean`, `ImpliedVolatility.lean`, `NormalTail.lean`,
`MarketCallPrice.lean`.

What is proved: Gulisashvili's formula `limsup I(K)·√w(K)/log K = 1/√(2T·p̂_w)` for every scale
nondecreasing on `(0, ∞)` with `w(K)/log K → ∞`; formula (55), his form of Piterbarg's conjecture,
holds in a market exactly when `p̃_w = p̂_w`, and in every market whose asset has all moments
finite exactly when the scale satisfies his condition (57); and for one continuous, strictly
increasing scale and one law the `limsup` is `1/√(6T)` where (55) gives `1/√(2T)`.

Two rounds of independent reading. Before the Lean was final, nine agents attacked the
mathematics (numerics, the library's objects, conventions, Mathlib, the literature, fidelity to
the source, the analysis, the theory). On the finished tree, four read-only reviewers took two
lenses each (1+2, 3+4 with the prose pass, 5+6, 7+8): 88 findings, 39 to fix now, 30 upgrades,
19 dissolved, adjudicated below.

### The standing first pass: prose against statement

- The first counterexample stood on `u·3^⌊u⌋`, a scale with jumps, with the atoms on the jumps.
  The first round found that the two indices then depend on which value the scale takes at a
  jump: for the left-continuous version `p̃_w = 3` and there is no gap. The scale is now
  continuous, each jump replaced by a ramp, and `continuous_scale` is a conjunct of the
  statement of record.
- "This file proves his theorem and settles the conjecture" claimed Piterbarg's own conjecture.
  What is decided is formula (55), Gulisashvili's adaptation; Piterbarg's working paper was not
  available. The sentence now says that, and `coverage.md` lists the unqualified claim under
  "not to be said".
- Nothing in the tree said that the preprint itself closes Section 4 with a scale of flats and
  ramps, (63)–(65), for which (57) fails. It is the nearest thing in the source to the
  counterexample, so the reader must be told: the scale is a relative of his; the law on it, and
  the statement that (55) then fails, are what the preprint does not have. Said now in
  `TriplingScale.lean`, `PiterbargConjecture.lean`, four corpus scopes and `coverage.md`. No
  entry claims the counterexample is new in print: the journal version, the 2012 monograph and
  Lucic (2025) were seen only through search-result summaries of their abstracts, and none was
  read. The survey record of the problem already sketches the counterexample, as unverified;
  the scope of the counterexample entry says so.
- "Gulisashvili's condition is necessary for Piterbarg's formula" dropped "for every law"; a
  single law can satisfy the formula on a scale with sharp rises.
- The limits paragraph named the counterexample's market as one-date. The refuting markets of
  the necessity half are the same construction; the paragraph now says every refuting market.
- The locator for the implied volatility of a call pricing function was "Section 2"; it is
  Section 1 of arXiv v1. The other locators (Lemma 4.1, Theorem 4.2, Lemma 4.3, Remark 4.5,
  (50)–(57), (63)–(65)) were counted in the TeX.
- `HasNoSharpRises` was described as "most of the height gained on a short stretch"; any fixed
  fraction suffices.
- The counterexample's `limsup` was stated for any measure with that law and described as a
  market statement. It is now derived from Gulisashvili's formula and takes a pricing measure;
  the description says so.
- Junk values. `piterbargValue` is `0` at `p = ∞` only for `T > 0`; the docstring says it.
  `expMomentIndex` is `0` when `w` is not measurable for the law, and `expAtomLaw` is the zero
  measure when the masses are not summable; both docstrings say it. `PiterbargFormula` clips
  the quotient with `ENNReal.ofReal`, which changes nothing eventually under
  `IsLargeStrikeImpliedVol`. The real `limsup` of the record equals a positive number, so it is
  not the junk value of an unbounded function. `Market.not_piterbargFormula_of_lt` takes any
  measure; its docstring says the reading is a pricing measure.
- The entry for the tripling scale described continuity, positivity, moments and support that
  its snippet did not state; the snippet now carries each as a conjunct. One aside that no Lean
  statement backs (masses spread over `[n, n + 1/2]` give equal indices) is marked "not
  formalized".

### Upgrades executed

- **One trunk for the `limsup`.** `limsup_impliedVol_eq_piterbargValue` is stated once, at the
  Black–Scholes level, for a rate `ℓ ∈ [0, ∞]` and in `ℝ≥0∞`. Gulisashvili's formula for a market
  is its reading at `ℓ = p̂_w`, and the real `limsup` for `0 < ℓ < ∞` follows through
  `limsup_eq_of_limsup_ofReal_eq`. Before, the same theorem was assembled twice from the
  one-sided lemmas, in two encodings. Four copies of a normalisation block and two mirrored
  continuity arguments are gone; the latter are now `le_piterbargValue_of_forall_lt` and
  `piterbargValue_le_of_forall_gt`.
- **The counterexample from the theorem.** `TriplingScale.limsup_impliedVol` is Gulisashvili's
  formula at the tail index `3`. It was proved beside the formula from the same two call
  bounds. `integral_call_law_le` is deleted.
- **Lemma 4.1 with both halves.** `lintegral_tail_eq_top_of_frequently_mul_exp_le_integral_call`
  is the half that sat inline in `tailExpMomentIndex_law`, whose proof is now one term. The other
  half, `frequently_exp_le_integral_call`, replaces the paper's integration by parts by a cut of
  the strikes at the levels of the call price, which asks no regularity of the scale.
- **The criterion on the conjecture's class.** Both equivalences quantify over laws with all
  moments finite, so the law that refutes a scale with sharp rises is of the class the statement
  is about. Sufficiency without the moments stays as
  `Market.piterbargFormula_of_hasNoSharpRises`.
- **A scale that satisfies (57).** `hasNoSharpRises_of_eventually_le_sub_one`,
  `hasNoSharpRises_id` and `Market.piterbargFormula_id`: the formula holds in the scale of
  exponential tails. Before, `HasNoSharpRises` had no positive instance, and an unsatisfiable
  condition would have left both equivalences green.
- **Interfaces.** `not_hasNoSharpRises_iff` (two consumers unfolded the definition by hand);
  `TriplingScale.not_hasNoSharpRises_scale`; `frequently_exp_le_integral_call` takes
  `p : ℝ≥0` like the rest of the index API; the level-set lemma takes an eventual hypothesis;
  `tendsto_bsd1_curve_div_sqrt` and `tendsto_bsd2_curve_div_sqrt` replace a conjunction;
  `piterbargValue` takes `T : ℝ` as `bsV` does and sits beside the Black–Scholes lemmas.
- **Growth facts lifted.** `eventually_pow_le_exp_mul_of_tendsto_div_log` and
  `eventually_le_exp_mul_of_tendsto_atTop` in `LogDominated.lean` replace six inline detours
  through a logarithm.
- **Mathlib consumed.** `Real.summable_exp_nat_mul_of_ge` at seven sites that carried a
  `(n + 1) ^ 0` factor; `exists_measure_pos_of_not_measure_iUnion_null`;
  `StrictMonoOn.le_iff_le` where two proofs went by contradiction;
  `Filter.Tendsto.atTop_mul_atTop₀`; `Contracts.integral_call_sub_put` where parity was
  re-derived.
- **The call transform of a law has a module.** `CallTransform.lean`: positivity, the limit at
  large strikes (without a finite measure), Lipschitz continuity, Tonelli for a tail integral.
  `isNormalizedCallPrice_integral_call` consumes the limit; its verbatim copy of the proof is
  gone.
- **Prices through the trunk.** Every price in the batch is `Market.price`
  (`price_entries_off_trunk` unchanged). The money-market price formulas are in
  `Pricing/Market.lean` for any payoff, with the one-date lemmas derived; `bsV_le_S` is derived
  from the sharper `bsV_le_mul_Phi_bsd1`.
- **Existence where it is true.** `Market.IsPricingMeasure.existsUnique_impliedVol` asks a
  nonnegative asset, so the markets of Roper's converse are covered; the Black–Scholes
  `existsUnique_impliedVol` lost a redundant hypothesis and is titled for the open interval.

### Lens gradients

1. **Inspired math.** Exemplar: `forall_tailExpMomentIndex_eq_expMomentIndex_iff` with its engine
   `exists_atoms_tailExpMomentIndex_ge`. One idea, which the source does not have: put the atoms
   where the scale has just risen, so that the atom cancels `exp (w)` while the inner integral
   sees only what lies below. Next: the scale-free statement
   `I(K) ∼ log K / √(2T·log (1 / C(K)))`, from which the paper starts (backlog 1).
2. **Coherence.** Exemplar: `mul_gaussianPDFReal_le_bsV`, the lower bound read off the library's
   own vega through Mathlib's mean value inequality; no Gaussian integral is recomputed. Next:
   the Black–Scholes side in the `(k, w)` coordinates of `ForwardSmile`, and one
   small-total-volatility limit shared with `tendsto_bsV_payoff` (backlog 2, 3).
3. **Zero slop.** Exemplar: `Market.not_piterbargFormula_of_lt`, a two-line term from the upper
   half and strict monotonicity of the value. Next: the level-set bound as a statement about
   the law alone, `∫ C(u)^{−θ} ρ(u, ∞) du < ∞` for `θ < 1` (backlog 4).
4. **Architecture.** Exemplar: `limsup_impliedVol_eq_piterbargValue`, the trunk of which the
   market formula and the real `limsup` are readings. Next: the tail integral and the market of
   a law as named objects, and the record stated for every market with that law (backlog 5, 6).
5. **First principles.** Exemplar: `exists_not_piterbargFormula`. It asserts `∃ I` beside
   `∀ I`, pins the three properties of its market, and no hypothesis contains its conclusion.
   Next: sufficiency for a nonnegative asset, the generality in which existence is proved
   (backlog 7).
6. **Idiomatic register.** Exemplar: `eventually_impliedVol_le` after the pass, one `le_iff_le`
   and a five-step `calc`. Next: `gaussianPDFReal_zero_one_apply`, for eight inline unfoldings
   of the standard normal density library-wide (backlog 8).
7. **Concept clarity.** Exemplar: the module docstring of `TriplingScale.lean`, two bullets that
   each name which height of the scale an index reads. Next: the counterexample inside the
   paper's class `PF_∞`, a price process with calls worth something at every maturity
   (backlog 9).
8. **Elegance.** Most beautiful: `Market.piterbargFormula_iff`. Once Gulisashvili's formula is
   there, the conjecture is the injectivity of the value in the index, and the proof is one
   `rw`. Next: the bound `bsV − (S − Ke^{−rT})⁺ ≤ S·σ√T` in place of the trichotomy of
   `tendsto_bsV_sigma_nhdsGT_zero` (backlog 3).

Dissolved:
- "State the growth condition as `Real.log =o[atTop] w`": `w K / log K → ∞` is the paper's
  condition and carries the sign; `w = −id` satisfies the little-o form.
- "`PiterbargFormula` is only ever negated" and "the record is vacuous": the formula holds in
  the scale `w x = x`, and the record asserts an implied volatility beside the universal claim.
- "The nonnegativity of the scale is a dead hypothesis": only necessity uses it, and it is the
  paper's standing assumption.
- "`lintegral_lintegral_Ioo` re-proves Mathlib's layer cake": that lemma needs a locally
  integrable integrand and returns a Bochner integral; the consumers need the `ℝ≥0∞` form.
- "(57) differs from the paper's (`ε > 0` against `0 < ε < 1`), and nondecreasing weakens its
  increasing": the two forms agree under the standing hypotheses, and the paper's own example is
  constant on stretches.
- "Write `Real.exp (-(r * T))` in the new lemmas of `Pricing/Market.lean`": they keep
  `-r * T`, the form of the file's own `deflator_of_numeraire_exp` and of the one-date statements
  they generalise. `integrable_asset_of_numeraire_exp` stays on `Market Unit` like its sibling
  `integrable_asset`.

### Ranked backlog

Already tracked: an earlier smile item ("the `σ → 0` limit, then an `impliedVol` function, then
Lee's moment formula", #317) has its first clause delivered (`tendsto_bsV_sigma_nhdsGT_zero`,
`existsUnique_impliedVol`); the frontier node `thm:implied-vol-existence` records the entry as
its `core`.

1. The scale-free limit `I(K)·√(log (1 / C(K))) / log K → 1/√(2T)`, from the two one-sided
   lemmas at the scale `log (1 / C)` once they are stated as eventual implications; the trunk
   and the `liminf` dual then follow from it (M). [retired: not filed, the tracker of the canonical repository is out of reach from this branch; for the maintainer to file at merge]
2. The Black–Scholes side in the library's log-moneyness coordinates: `bsd1` as `dpl` at every
   rate, with the zero-rate lemma an instance, and the two large-strike bounds on `blackForm`
   beside `BlackFormTail.lean` (M). [retired: not filed, the tracker of the canonical repository is out of reach from this branch; for the maintainer to file at merge]
3. One small-total-volatility limit upstream of `tendsto_bsV_sigma_nhdsGT_zero` and
   `tendsto_bsV_payoff`, through the time-value bound `bsV − (S − Ke^{−rT})⁺ ≤ S·σ√T`; the
   bracket of `existsUnique_impliedVol` factored out, so that bisection converges for every
   price strictly inside the bounds (M). [retired: not filed, the tracker of the canonical repository is out of reach from this branch; for the maintainer to file at merge]
4. `∫_{K₀}^∞ C(u)^{−θ} ρ(u, ∞) du < ∞` for `θ < 1` as a lemma of `CallTransform.lean`;
   `lintegral_tail_lt_top_of_integral_call_le` is then Tonelli and one comparison (S). [retired: not filed, the tracker of the canonical repository is out of reach from this branch; for the maintainer to file at merge]
5. `tailExpIntegral ρ w p` as a named object (the expression is written out fourteen times),
   and the argument order of the two indices settled against `integrableExpSet w ρ` (S). [retired: not filed, the tracker of the canonical repository is out of reach from this branch; for the maintainer to file at merge]
6. The market of a law as an object (`Market.ofLaw`), `expAtomLaw` as Mathlib's
   `Measure.tilted` or with its API on a finite total mass, and the statement of record for every
   market whose asset at `T` has the law (S). [retired: not filed, the tracker of the canonical repository is out of reach from this branch; for the maintainer to file at merge]
7. Sufficiency of (57) for a nonnegative asset: `tailExpMomentIndex_le_expMomentIndex` with an
   atom at `0` (S). [done: `tailExpMomentIndex_le_expMomentIndex` and `Market.piterbargFormula_of_hasNoSharpRises` for a nonnegative asset, revision of 2026-11-28]
8. `gaussianPDFReal_zero_one_apply` in `StandardNormal.lean` and its eight sites; the Chernoff
   bound of `Phi_neg_le_exp` through Mathlib's `HasSubgaussianMGF` (S). [retired: not filed, the tracker of the canonical repository is out of reach from this branch; for the maintainer to file at merge]
9. The counterexample in the class `PF_∞`: a price process with the tripling law at `T` whose
   calls are worth something at every maturity (the discounted asset jumps from its mean to its
   terminal value at an independent uniform time) (M). [done: `Market.exists_isPricingMeasure_forall_maturity` in `Pricing/RevealedMarket.lean`, and `exists_not_piterbargFormula` stated for a market of the class, revision of 2026-11-28]
10. `Dupire.continuous_callSurface` from `continuous_integral_call`, `abs_call_payoff_sub_le`
    and `convexOn_integral_call` moved to `CallTransform.lean`, and Roper's
    `lintegral_call_of_tail` through `lintegral_Ioi_measure_Ioi`: three modules of other authors
    whose docstrings name where the lemmas live (S). [retired: not filed, the tracker of the canonical repository is out of reach from this branch; for the maintainer to file at merge]
11. Power scales `w x = x ^ γ` satisfy (57); `eventually_exp_le_bsV_curve` shortened by taking
    the limit of `(d / √w)²` and one absorption lemma (S). [retired: not filed, the tracker of the canonical repository is out of reach from this branch; for the maintainer to file at merge]
12. The literature: read the journal version (Int. J. Theor. Appl. Finance 15(3), 2012), the
    2012 monograph and Lucic (2025) for the necessity of (57) and a counterexample, then correct
    the survey candidate record, which writes the formula with `√(log K)` (S). [retired: not filed, the tracker of the canonical repository is out of reach from this branch; for the maintainer to file at merge]

### Evidence

The mechanical floor, on the final tree: `lake build` of every default target, the blueprint
export, the declaration index, `lake lint`, the ratchet with the index metrics and
`decl_index check`, all in the verify image; the host tests; and the ledger, after the daemon
re-verified the 221 rows that the edits to `Pricing/Market.lean`, `PriceBounds.lean`,
`ImpliedVolatility.lean`, `NormalTail.lean` and `MarketCallPrice.lean` had restaled or that
were new. No ratchet count rises, and `chain_beyond_r3_permille` goes from 284 to 282. The
curated `AxiomAudit.lean` pins eighteen declarations of the batch at
`[propext, Classical.choice, Quot.sound]`, and the nine snippets were checked against the final
oleans.

Not run: `blueprint_issues check`, which needs the canonical tracker, and the kernel replay, a
monthly job. The four labels this batch tags (`def:exp-moment-index`,
`thm:implied-vol-large-strike`, `thm:piterbarg-criterion`, `thm:piterbarg-counterexample`) need
their `Blueprint:` lines in the pull request that delivers them.

The reviewers read and did not compile; every change they proposed was compiled here before it
was kept. Most fix-now findings were applied in the session. Those that were not (the density
lemma, the moves in three other authors' modules, the `expAtomLaw` API, the exponent form in
`Pricing/Market.lean`, the survey candidate record) are in the backlog or among the dissolved
items, each with its reason. One proposal was wrong as written: dropping `with hD` in
`mul_gaussianPDFReal_le_bsV` broke a `linarith` that reads the equation, so the scan for unused
`set … with` names is not a test of use.

## 2026-11-25 — corpus 921, modules 808 — the recorded backlog cleared: every item done, filed or retired

Scope: every ranked-backlog item recorded in this file, 326 across 57 entries. Ten workstreams
worked them in parallel on runners and merged onto `backlog/integ`. The outcome of each item is
tagged at its end, and `test_every_review_backlog_item_has_an_outcome` (with
`tools/verify/review_backlog.py`) keeps it that way:
- 179 are done, each tag naming where it landed;
- 134 point to an issue, 40 of them filed in this wave (#593–#632), each with a `Blueprint:` line;
- 13 are retired, each with its reason.

Corpus 919 → 921: the down-and-out image form split out of the BGK entry, as a reduced core, and
SSVI's tail condition, in full. Five new modules (`IndepPast`, `IdentDistribSum`, `DriftPath`,
`BarrierReflection`, `SSVI`). The `MathFin/` diff is +3.9k / −2.5k across 127 files, mostly
refactors toward one object per idea. All nine `maxHeartbeats` bumps are gone (ratchet 9 → 0).

### The standing first pass: prose against statement

- `TenorGrid.piecewiseLinear` was "linear interpolation between adjacent nodes"; only the node
  values are proved, so the docstring says the linearity is by construction (backlog 7 asks for
  the theorem).
- `integral_abs_sum_le_of_identDistrib` was titled Wald's bound. It is the triangle inequality
  plus one `L¹` norm per summand; it is now titled for what it says. The Wald step stays with
  the Poisson count in `CompoundPoissonCVaR`.
- The Markowitz diversification iff as the backlog wrote it is false: with shorting,
  `V_min < σ₁²` holds iff `ρ ≠ σ₁/σ₂`. `portfolioVarTwo_gt_min` proves the true statement, and
  the tag says so.
- `kellyMarket_numeraire_portfolio`'s "first order only" disclaimer is gone because it stopped
  being true: its stationarity now comes from `kelly_isLocalMaxOn` (Kelly's inequality), not the
  first-order formula. The statement is unchanged.
- The new entries' descriptions were read against their snippets (the image form's positivity
  hypotheses, SSVI's `θφ(1+ρ) < 4` as raw SVI's `b(1+ρ) < 2`). No overclaim.

### Upgrades executed

These were done in this wave; the per-item tags carry the declaration names.
- **One object per idea, built by the wave:**
  - independence from the past, which Girsanov and the jump-diffusion both use
    (`Probability/Dependence/IndepPast.lean`; `ExpMartingaleQBrownian` −330 lines);
  - the discrete market along a time change, with the binomial market an instance
    (`DiscreteMarket.ofTimeChange`);
  - the reflection factor of the barrier formulas (`barrierReflection`);
  - the compound sum (`compoundSum`);
  - the exponential law proved once (`ExpMin.lean`);
  - the Student-t law as `ProbabilityTheory.studentT`;
  - the in-measure lemmas of the Itô tower (`LocalisationInMeasure`);
  - the bundle `Market.IsFiniteComplete`.
- **Theorems the backlog asked for:**
  - Kelly optimality and the pricing-measure ≤ superhedging bound on `Market`;
  - key-rate durations summing to the effective duration on any tenor grid;
  - the par-strip bootstrap;
  - best affine prediction by orthogonality;
  - the compound-Poisson stop-loss recursion;
  - jump-diffusion independent increments;
  - binomial replication of path-dependent contracts;
  - the CRR put limit;
  - SSVI as raw SVI.
- **Added at merge, from the final gates:**
  - the SVI smile in a market: a market whose normalised calls are the smile satisfies
    Durrleman's condition (`durrleman_nonneg_of_isPricingMeasure`), and an SSVI slice satisfies
    `θφ(1+ρ) < 4` (`ssvi_tail_of_isPricingMeasure`), which ties both SVI entries to the trunk;
  - Kelly's inequality derived from the first-order condition (`kelly_foc` along
    `(0, y − f*)`), so the Kelly criterion stays on the tree;
  - the fourth-moment facts as `MemLp` API (`MemLp.integrable_pow_four`, `integrable_cube_mul`,
    `integrable_mul_cube`, `integrable_sq_mul_sq`, `integral_add_pow_four`), and four
    Mathlib-shaped private lemmas inlined.
- **The panel's merge fixes:**
  - The wave had added `OnePeriodVector.twoStep` beside `Market.twoStepFiltration`. Two
    reviewers found it independently. It is now one `Filtration.twoStep`, beside
    `Filtration.comp` in `Probability/Martingales/TimeChange.lean`.
  - Deriving `swap_preserves_invariant` from the constant-mean pool had added `0 < y` to an
    identity that holds for every `y`; the algebraic proof is back. The instance lemmas still
    tie the two pools together, and `hasDerivAt_swapOutput_zero` is derived.
  - The stop-loss lemmas took `AEMeasurable S` beside `Integrable S`; the redundant hypothesis
    is gone, and the lattice entry's snippet is stronger.
  - `parBootstrap_reprices` needs only its own denominator.
  - The `compoundSum_apply` docstring, a `↦`, and the LP contract's results list.
- **Integration fixes:**
  - Two workstreams had each proved `iIndepFun_of_indep_past`; the two copies are now one.
  - A golfed state-price proof met the new `vecMul` form of `portfolioCost`.
  - `KeyRateDuration`'s deprecated `if_pos`/`if_neg` and its two unused `DecidableEq`
    instances.

### Lens gradients

The panel: four independent read-only reviewers, two lenses each (1+2, 3+4 with the prose
pass, 5+6, 7+8), on the merged tree; adjudicated below.

1. **Inspired math.** Exemplar: `iIndepFun_of_indep_past`, one peel-the-maximum induction that
   replaced two bespoke independence arguments. Next: the superhedging joint as an equality in
   the complete case (backlog 1).
2. **Coherence.** Exemplar: `ProbabilityTheory.studentT` beside `gaussianReal` and
   `cauchyMeasure`, anchored by `studentT_one`. Next: the in-measure lemmas and independence
   from the past offered upstream (backlog 6, 9).
3. **Zero slop.** Exemplar: `price_pay_le_superhedgingPrice`, a three-step chain with an honest
   junk-value docstring. Next: the key-rate numéraire built from the nodes, not in a proof
   (backlog 8).
4. **Architecture.** Exemplar: `DiscreteMarket.ofTimeChange`, with `toMarket` and the binomial
   market as instances. Next: one binomial path representation; `wordWeight`/`wordSpot` beside
   `spotPath` is a third (backlog 10).
5. **First principles.** Exemplar: `mem_martingaleProbVectors`, whose deterministic start is
   exactly what it consumes. Next: the drift sums stated pathwise (backlog 5).
6. **Idiomatic register.** Exemplar: `hasIndepIncrements_of_indep_past`, a bare term with minimal
   classes. Next: the one-period names (backlog 11).
7. **Concept clarity.** Exemplar: `barrierReflection`, defined once and grep-confirmed in three
   formula families. Next: `compoundSum` where a reader would look (backlog 2).
8. **Elegance.** Most beautiful: `ssviVariance_eq_variance`, whose content is one radicand
   identity. Next: its proof as that identity alone, and the partial-time barrier forms through
   `barrierReflection` (backlog 3, 4).

Dissolved:
- "Rename the `Horizon` suffix": each suffixed object has an all-times twin with the bare name,
  and the docstrings now state the convention.
- "Remove `iSup_rpow_of_monotone`": it waits on upstream `ENNReal.rpow_iSup` (#315).
- "`exists_seq_tendsto_ae_comp` is a thin wrapper": it has five consumers.

### Ranked backlog

1. The superhedging joint as an equality in a complete finite market; `Market.IsFiniteComplete`
   beside the finite-market FTAP; `martingaleProbVectors` over any finite index (M). [#633]
2. `compoundSum` and its model-free facts in `Probability/Jumps/CompoundSum.lean` (S). [#634]
3. The partial-time barrier closed forms through `barrierReflection` (S). [#635]
4. `ssviVariance_eq_variance` as one radicand identity; the `ρ² = 1` slice in the docstring (S). [#636]
5. `tendsto_sum_mul_driftPath_sub` with its hypotheses at the fixed path (S). [#637]
6. `tendstoInMeasure_of_tendsto_integral_abs` over a normed group; both in-measure lemmas
   upstream (S). [#638]
7. `TenorGrid.piecewiseLinear`'s linearity between nodes as a theorem; shorter `rate_update` (S). [#639]
8. The key-rate deterministic numéraire defined from the nodes (S). [#640]
9. Independence from the past upstream; the Brownian conditional moments from Mathlib if it has
   them (S). [#641]
10. One binomial path representation: `wordWeight`/`wordSpot` and `spotPath` (M). [#642]
11. `isEMM_one_iff` named for what it relates; the three notions called EMM sorted in one
    sentence (S). [#643]

### Evidence

Each workstream finished on a green umbrella build (`MathFin MathFinExamples MathFinTest`) of its
own branch. Each tried every item with runner builds before filing it: an item became FILE only
after about two iterations failed to converge, and its half-done Lean was reverted. The merged
tree had one more umbrella build and the blueprint export on a runner, then the ledger sweep and
`build.yml`. Renamed declarations moved every caller, with no aliases; the release notes list
them.

## 2026-11-25 — corpus 917, modules 801 — the eleven-PR wave of 2026-11-25, brought onto the library's objects before it lands

Scope: pull requests #558 and #577–#586, merged on `integ/2026-11-25`. Eleven corpus entries
(906 → 917; full 866 → 871, reduced cores 22 → 28) and ten modules: the Ho–Lee bond price,
contango and basis convergence, the strict American put premium, the forward-start call, the
Balancer constant-mean pool and its priced position, Black–Scholes scaling invariance and the
Broadie–Glasserman–Kou discrete barrier shift, Jarrow–Yildirim and the average-strike
conditioning bound; the numéraire density as a Radon–Nikodym derivative; a security policy and
a pin-bump policy. This entry replaces the one #583 carried for its own two modules, whose
heading overstated the corpus by five.

### The standing first pass: prose against statement

- The contango module, its blueprint node and coverage said `BlackScholes/Dividends.lean`
  gives the same forward; it names none. The prose now says the commodity reading is the FX
  formula, not a separate derivation, that its continuous `δ` and `TheoryOfStorage`'s additive
  `Y` are unbridged, and (in the published `description`) that the curve is the
  deterministic-rate forward, not a futures price.
- The Balancer `description` claimed the reserves identity, which the snippet did not prove;
  the snippet now carries it as a conjunct. `price_constantMeanPayoff`'s docstring no longer
  reads as conditional: it is an unconditional unfolding.
- The American put docstring tied the general strict premium to `r > 0`; only the
  deep-in-the-money strictness needs it. A published `reference` field carried an authoring
  note about local files; removed.
- The forward-start prose called its payoff the first of its kind in the language (true today,
  aging tomorrow); dropped. The Risk column's pages are marked as Hull's citation, not checked.
- The average-strike docstring asserted, unreferenced, that the two-moment approximation is
  biased low; dropped. The Ho–Lee scope no longer says its kernel variance is proved there.

### Upgrades executed

- **One Brownian kernel.** Ho–Lee had re-defined the kernel `T − u`, its `L²` element and
  `T³/3` beside `VasicekZeroMeanReversionLimit`'s; it now uses those.
- **One total-variance step.** `bsV_eq_totalVarianceCall` is derived from the new
  `bsV_timeScale`; the Black caplet's `blackCaplet_sqrt_variance` moved from Jarrow–Yildirim
  to `Black76.lean`, beside `blackCaplet`.
- **Facts beside their object.** The six `ptDownOutCall` lemmas moved from the BGK module to
  `PartialTimeBarrierOption.lean`, where `ptDownOutCall` lives.
- **Lifts.** `scaled_increment_law` (the standardized Brownian increment is standard normal)
  in `BSCallHypFromBrownian.lean`, replacing a 15-line block of the forward-start proof; the
  American put module's thrice-written deep-in-the-money step and twice-written one-period
  continuation each became one lemma.
- **The Balancer entry** now proves the reserves identity its description claimed. Moving the
  blueprint tag onto that identity was tried and undone: the identity reaches no other node,
  and the island count rose to 1. The tag stays on `price_constantMeanPayoff` (backlog 11).
- `SECURITY.md` names every workflow that pushes with `contents: write` and says no workflow
  runs on `pull_request_target`; the pin-bump page drops a stale corpus size.

- **From the panel**: `blackCaplet_sqrt_variance` now consumes `bsd1_timeScale` and
  `bsd2_timeScale` (all three panellists who read `Black76.lean` flagged the hand re-derivation
  behind a `ring_nf`); the deep-in-the-money European closed form reuses the lifted one-period
  lemma instead of re-deriving it inline; the contango snippet states its sign facts at every
  maturity `T > 0`, as its description says, not at `T = 1`; the Balancer description says
  its price conjunct is the market's price unfolded; the contango description says the
  no-arbitrage derivation lives in `FxForwardParity.lean`; `JarrowYildirim.lean` writes `↦`.

### Lens gradients

The panel: four independent read-only reviewers, two lenses each (1+8, 2+6, 3+5, 4+7), on the
merged tree after the per-PR fixes; adjudicated below.

1. **Inspired math.** Exemplar: `expSum_pos_iff_of_root`, the single crossing of a signed
   exponential sum, which is what makes the Gaussian closed form of the conditioning bound
   possible. Thin: contango is `Real.exp` monotonicity, BGK proves a definition and a
   continuity limit, `ScalingInvariance`'s homogeneity trio is lemma-grade. Each is one corpus
   entry and says what it is. Next: the BGK shift compared with discrete monitoring on the
   binomial barrier market (backlog 7).
2. **Coherence.** Exemplar: Ho–Lee's `bondPrice_eq`, one `.trans` onto the Wiener moment lemma
   and the shared kernel; `jyZcCaplet_price` through `value_caplet_black76`. Next: the
   constant-product pool as an instance of the constant-mean one (backlog 1).
3. **Zero slop.** Exemplar: `bsV_eq_totalVarianceCall` in four lines through `bsV_timeScale`.
   Next: the American put's two near-mirror 35-line `calc` branches in
   `americanPrice_premium_mul_weight_le` (backlog 9).
4. **Architecture.** Exemplar: `ScalingInvariance` as its own module, consumed from
   `ModelFree/`, `Forwards/` and the barrier files. Next: `mf-bgk-discrete-barrier-shift`
   bundles five claims; split the `ptDownOutCall` facts from the BGK shift (backlog 8).
5. **First principles.** No `full` entry hides a reduced core; the JY `hZ` lognormal index is
   the real assumption and is disclosed; `hcond` is the defining property of a conditional
   mean, not the conclusion. Exemplar: `value_forwardStartCall`, a derivation through
   independence of the increment. Next: `hcond` from the Brownian model (backlog 6).
6. **Idiomatic register.** Exemplar: `ScalingInvariance`'s hypotheses, `c ≠ 0` or `0 < c`
   exactly where each is needed. Next: generic names in broad namespaces (`MathFin.expSum`,
   `condBoundCall`, JY's `quad2_nonneg`), the Balancer file's `variable` instances forcing nine
   `omit`s, `Real.one_le_exp` over `exp 0` rewriting (backlog 10).
7. **Concept clarity.** Exemplar: `mf-balancer-invariant`, description matching snippet clause
   by clause. Next: the JY and BGK descriptions run to 2–3k characters with a notation glossary
   in a published field; lead with the claim (backlog 8).
8. **Elegance.** Most beautiful: `americanPrice_premium_supermartingale`, three lines (the `max`
   adds a nonnegative term and the one-period price is affine). Ugliest: the 120-line double
   induction beside it, whose idea is that same step iterated along a path (backlog 9).

Dissolved: "eight contango corpus entries" and "`price_constantMeanPayoff` as an entry" (each is
one conjunct of one entry); "the numéraire lemmas have no consumer" (issue #323 asked for them
as named API for the change between two numéraire measures); retitling
`thm:futures-basis-convergence` (`F(T) → S` as time to maturity vanishes is the textbook basis
convergence on a deterministic curve, and the statement now says futures are not covered).

### Ranked backlog

1. Constant-product AMM as the `n = 2`, `w = 1/2` instance of the constant-mean pool:
   `swap_preserves_invariant`, `hasDerivAt_swapOutput_zero` derived, not re-proved (M). [done: `swapOut_two_eq_swapOutput`, `hasDerivAt_swapOutput_zero` from constant-mean; `swap_preserves_invariant` stays algebraic (true for every `y`)]
2. Jarrow–Yildirim's `quad2_nonneg`/`quad3_nonneg` stated through `Matrix.PosSemidef`, or one
   bridge to it, joining the PSD vocabulary of `Choice/Portfolio` (S). [done: `posSemidef_jyCorrMatrix`]
3. `condBoundCall_one_fixing_eq_marketPrice` restated as `S` times the price of
   `forwardStartCall 1 t T`, the payoff #585 reified, instead of a rescaled vanilla call (S). [done: `value_forwardStartCall_div` (forward-start call form)]
4. `fxForward` read as the carry forward (a carry name, or a stated generality), and a bridge
   from its continuous yield to `TheoryOfStorage`'s additive convenience yield (S–M). [done: `continuousYieldAmount`, `storageForward_continuousYield_iff`]
5. The GBM ratio decomposition `S_T = S_{t₁}·bsTerminal 1 r σ (T − t₁) …` as a lemma shared by
   the forward-start, chooser and vanilla path proofs; `pathAssets_nonneg`; the dividend-yield
   forward start (M). [done: `pathAssets_eq_mul_bsTerminal`, `value_forwardStartCall_div`]
6. The Jarrow–Yildirim SDE step (the real-rate drift shift and `V(0,T)`), `hcond` from the
   Brownian model for discrete fixings, the exact YoY caplet, a tightness statement for the
   conditioning bound (#583's backlog, carried) (L). [#605, #606]
7. The reflection step and `β = −ζ(1/2)/√(2π)` behind the BGK shift
   (`thm:barrier-lookback-closed-forms`), and its comparison with discrete monitoring on
   `Binomial/BarrierMarket` (L). [#52]
8. Split `mf-bgk-discrete-barrier-shift` into the `ptDownOutCall` image form and scaling and
   the BGK shift and limit; shorten the JY and BGK descriptions to claim first (S). [done: split: `mf-barrier-down-out-image-form` (reduced_core, scope disclosed)]
9. `americanPrice_premium_mul_weight_le` as one step lemma (weight `q` or `1 − q`) iterated on
   a path word; `BinomialNoArb.one_le_u`; a market-level deep-in-the-money corollary (M). [done: `BinomialNoArb.one_le_u`, the market corollary, `wordWeight` iteration]
10. Register pass: the Asian helpers into their own namespace, `integrable_exp_mul_gaussianPDFReal`
    via `integrable_exp_mul_gaussianReal`, the Balancer `variable` instances, the contango sign
    proofs as `mul_pos_iff_of_pos_right`/`mul_eq_zero_iff_right`, `tendsto_bgkDownBarrier` by
    `Tendsto` combinators, `absolutelyContinuous_numeraireMeasure` for the converse direction (S). [done: `MathFin.AsianAverageStrike`, `tendsto_bgkDownBarrier`]
11. A Balancer landmark with content that joins the tree: a priced statement at the pool's own
    spot price, through `eval_constantMeanPayoff_eq_reserves` and `price_constantMeanPayoff`,
    to carry the `thm:balancer-invariant` tag in place of the unfolding (S). [done: `price_constantMeanPayoff_eq_hodl`]

### Evidence

One read-only review per pull request against CLAUDE.md, all eight "ready after small fixes";
then the four-reviewer lens panel above on the fixed tree. A security pass over every diff: no
workflow, tool, script, lakefile or pin file touched; no `#eval`, `run_cmd`, `initialize`, IO,
custom syntax, `unsafe`, `extern` or new axiom in any added Lean or snippet; every added import
is MathFin or Mathlib; no bidirectional-text or zero-width characters. Ledger rows restored only
where the recorded input hash equals the merged tree's; the rest re-verified on runners. One
umbrella `lake build` and the blueprint export on a runner, then `build.yml`.

## 2026-11-19 — corpus 903, modules 790 — one concept, one object: the seven duplicates of the trunk table tied or removed

Scope: the branch `claude/inspiring-curie-fpg212`. It clears the `concept_duplicates` count of
`tools/verify/trunk.toml` (7 → 0) and gives `Contracts.bondPrice` a home in `Pricing/`. It adds no
corpus entry, and it does not touch the three counts main went red on in the 2026-11-18 merge
(`private_mathlib_shaped`, `corpus_off_blueprint`, `price_entries_off_trunk`), which are another
session's. Three read-only reviewers split the lenses: the first pass; lenses 2, 4 and 5; lenses
1, 3, 6, 7 and 8. Their findings were adjudicated against the code and the declaration index.

### The standing first pass: prose against statement

- The new `DeterministicMarket` docstring said "the library has one bond price". `HJMModel.bond`,
  `vasicekBondV` and the market's own assets are not tied to `Contracts.bondPrice`. It now says
  the bond price is canonical and names the three formulas tied to it.
- The coupon and key-rate ties were called "this bond price at a deterministic curve". They are sums
  of cash flows times it, the key-rate price with one curve per cash flow; the prose says so.
- Junk values: both ties hold for every yield or key rate, but the curve `(1 + y)^{−⌊u⌋}` is a
  discount curve only for `y > −1` (at `y = −1` it is a totalized `0` after date `0`). The docstrings keep
  the identity general and say when `P(0, tᵢ)` is a bond price.
- The survival tie wrote `ₜpₓ` with the age in the duration slot, and called a ratio a probability
  where `T < t` makes it exceed `1`. It now writes `_{T−t}p_t` for `T ≥ t`, and notes that the
  hypothesis on the law can be met only for `h₀ > 0`.
- `Caplet.lean` said, with no theorem, that the bond price at `0` is the zero curve. It is now
  `bondPrice_zero_eq_zeroCurve`.
- `SharpeFOCDerivation` lost its only pointer to what `V(w)` is when `varianceTwo` went; item 1 now
  names `portfolioVarTwo`. Its "`V > 0` regime" was a hypothesis `V ≠ 0`; it now says `V ≠ 0`.

### Upgrades executed

- **The bond price in the trunk's layer.** `Contracts.bondPrice`, `bondPrice_deflator_eq_priceAt`
  and the new `bondPrice_deterministic` (a deterministic discount `D` gives `P(t, T) = D T / D t`,
  one `condExp_const`) live in `Pricing/BondPrice.lean`, which `Caplet` imports. With them,
  `bondPrice_zero_eq_zeroCurve` and `Market.priceAt_pay_one_of_numeraire`: a deterministic numéraire
  `f` prices the unit payment at `t` at `f t / f T`.
- **`zcb` is the bond price under a constant rate** (`Rates.bondPrice_exp_eq_zcb`) and the market's
  price at `t` of one unit paid at `T` when the numéraire is `e^{rt}` (`Rates.priceAt_pay_eq_zcb`,
  an instance of the numéraire lemma). The definition stays the formula on real dates: the market
  clock is `ℝ≥0`, and seventeen corpus entries reach `zcb`, many on real dates (yields, durations,
  FRAs, DeFi accrual). Redefining it would narrow them, so `prices_off_trunk` does not move. The panel concurred; the `zcbFormula`
  rename of spec §9.2 waits for the rates limb.
- **Coupon bonds.** `bondPriceKeyRate_eq_sum_bondPrice`, and `bondPriceDisc_eq_sum_bondPrice` as its
  flat case, a term (`bondPriceKeyRate_const` is `rfl`).
- **Margrabe is the Black–Scholes call at zero rate** (`margrabePrice_eq_bsV`), with no hypotheses:
  at rate `0` the two `d₁` agree by `ring`. The first version carried two positivity hypotheses
  inherited from the Garman route; the panel caught them.
- **The SVI Black call is `bsV`** (`blackCall_eq_bsV`, formerly `blackCall_eq_bsSmile`). The old
  statement was definitionally this one through `bsSmile`, but the index reads uses from statements
  and proof terms, and `simp` had unfolded `bsV` out of both.
- **Survival.** `survivalFunction_div_eq_survivalProbability` (memorylessness: `S_τ(T) / S_τ(t)` is
  `e^{−h₀(T−t)}` for an exponential lifetime) and `survive_eq_survivalProbability` (`_{T−t}p_t`).
- **`varianceTwo` removed**, an alias of `portfolioVarTwo` with the weight first. Its lemmas are
  `portfolioVarTwo_eq_sum_mul_marginalVar` and `hasDerivAt_portfolioVarTwo`, in `portfolioVarTwo`'s
  argument order, the derivative stated of `portfolioVarTwo σ₁ σ₂ ρ` itself.

### Lens gradients

- **Inspired math.** Exemplar: `bondPrice_deterministic`, one fact that makes three formulas
  instances of the canonical price. Next: the key-rate price as a market price on one curve.
- **Coherence.** Exemplar: `Market.priceAt_pay_one_of_numeraire`, from `deflator_of_numeraire` and
  the bond price. Next: the constant-hazard ties through Mathlib's `expMeasure` (`HasLaw`) rather
  than a hand-written CDF.
- **Zero slop.** The instructive item is the Margrabe hypotheses: inherited from a general route,
  dead at the special point.
- **Architecture.** Exemplar: the bond price moved to the layer it belongs to, so the deterministic
  bond market reaches it without importing the Black-76 caplet stack. Next: the deterministic market's asset
  at every date as an instance of the numéraire lemma.
- **First principles.** Exemplar: `priceAt_pay_eq_zcb`, whose only hypothesis is the numéraire.
  Weak spot: the coupon ties quantify over a measure and information that a deterministic curve
  makes irrelevant.
- **Idiom.** The derivative is stated of the function, not of an eta-expanded lambda.
- **Concept clarity.** Next: `marginalVarOne`, `marginalVarTwo` are `marginalVariance` of `covTwo`;
  "Two" means "two assets" in one name of the file and "asset 2" in the next.
- **Beauty.** Next: `zcb_div_zcb`, the exponential ratio both the bond and the survival ties prove
  inline; `survivalProbability h` and `zcb h` are one function (#320).

### Ranked backlog

1. Re-found the rates limb (spec §5, §9): `zcb` renamed `zcbFormula`, the duration and convexity
   entries restated about the price, after the Phase 3 gate (L). [#593]
2. The key-rate price as a market price on one discount curve, under `Set.InjOn t s` (S–M). [done: `bondPriceKeyRate_eq_price_deterministicMarket`]
3. The constant-hazard survival ties stated with `HasLaw τ (expMeasure h₀) P` (S). [done: `measure_le_of_hasLaw_expMeasure`; the survival bridges take `HasLaw τ (expMeasure h₀)`]
4. One `(k, w)`-coordinates lemma, `ForwardSmile.blackForm_eq_bsV` for `0 < w`, with
   `bsCallSmile_eq` and `blackCall_eq_bsV` as instances (S). [#318]
5. `marginalVarOne`, `marginalVarTwo` as `marginalVariance` of `covTwo`, with a `[[duplicate]]` row
   for marginal variance (M). [done: `marginalVariance_covTwo_zero`, `_one`; `marginalVarOne`/`Two` removed]
6. `sharpeSqTwo_critical_iff_crossProduct_FOC` through `sharpeSqTwo_deriv_numerator_factored`
   instead of a forty-line ladder (S). [done: `sharpeSqTwo_critical_iff_crossProduct_FOC` through `HasDerivAt.unique`]
7. `zcb_div_zcb`, and `survivalProbability` routed through the one constant-rate discount (#320) (S). [#320]
8. The deterministic bond market's asset at every date from `Market.priceAt_pay_one_of_numeraire`
   (S); names `margrabe_eq_bsVGarman` → `margrabePrice_eq_bsVGarman`,
   `survive_eq_survivalFunction_ratio` → `survive_eq_survivalFunction_div` (S). [done: renames `margrabePrice_eq_bsVGarman`, `survive_eq_survivalFunction_div`]

### Evidence

`lake build` of every default target (9929 jobs) and `lake lint` green in the verify image; the
declaration index built on the branch: `concept_duplicates` 7 → 0, `chain_beyond_r3_permille`
288 → 286, both baselines lowered; no other count moved (main's three red counts are unchanged).
`decl_diff` against main: 13 added, 4 removed (the alias, its two lemmas under their old names,
`blackCall_eq_bsSmile`), 4 statements changed (the Sharpe theorems, `varianceTwo` → `portfolioVarTwo`).
The ledger rows whose inputs changed were re-verified through the lean-repl daemon. Renames for the
release notes: `SVI.blackCall_eq_bsSmile` → `SVI.blackCall_eq_bsV`, `varianceTwo_eq_w_dot_Sigma_w` →
`portfolioVarTwo_eq_sum_mul_marginalVar`, `hasDerivAt_varianceTwo` → `hasDerivAt_portfolioVarTwo`;
`varianceTwo` removed.

## 2026-11-18 — corpus 901, modules 788 — the November contributed wave, brought onto the library's objects before it lands

Scope: the branch `review/pr-wave-final`, twenty-one open pull requests reworked against the
practices before merging. Adam Kiezun's insurance, credibility, reserving, stopping, credit and
execution work (#510–#529), Yang Ye's (#502, #515, #523, #525) and #500. Two are held: #524, an
executable `Option ℚ` evaluator of the chain ladder, and #501, whose zero-maturity value at
`γ = 0` is `log(0/0)`. Three frontier nodes are delivered (`thm:life-insurance-epv`,
`thm:thiele-reserve`, `thm:buhlmann-credibility`), the life table enters `thm:survival-model`'s
core, and one landmark is new (`thm:mack-chain-ladder`). Three read-only reviewers split the lenses: the first pass;
lenses 2, 4 and 5; lenses 1, 3, 6, 7 and 8.

### The standing first pass: prose against statement

- No definite overclaim; seven borderline phrasings fixed:
  - `OvernightCompounding` and `CondExpCallJensen` stated an ordering of forward- and
    backward-looking caplets. Only `E[(E[X|m] − L)⁺] ≤ E[(X − L)⁺]` is proved; the identification of
    the fixed rate with a conditional expectation is not, and both docstrings now say so.
  - `StopLossGap` said the transform is convex and affine across the gap; the theorem is the
    identity at the two ends. The prose says that, and that expected shortfall is the objective's
    least value only for `α ∈ (0, 1)`.
  - `survive_lifeTable` lost its `0 < l x` hypothesis in the rework; its docstring now says the
    ratio is a probability when `l x > 0` and both sides are `0` otherwise.
  - The Thiele factor was "the probability of surviving" with no `μ ≥ 0`; it is a survival factor,
    a probability when `μ ≥ 0` (docstring, blueprint node, corpus description).
  - The discrete Almgren–Chriss rate "tends to `√(c/η)`": not proved, now said.
  - `sqrt_bsTerminal` gave "the mean of any square-root claim"; it is the square root of a
    lognormal terminal price.
  - `mf-smile-black-form-tail-iff`'s scope carried porting residue (issue numbers, heartbeat
    hygiene) into the published dataset; it now states the scope.
- Junk values, found in the rework rather than the panel: the reworked #501 had dropped the
  `γ ≠ 0` guard from `hestonA_at_zero`, making the terminal value at `γ = 0` hold through
  `log(0/0) = 0`. Reverted; the guard stays.

### Upgrades executed

- **Objects, not sequences.** `A = 1 − dä` was stated on a bare sequence with summability
  assumed. It is now on the survival function of a lifetime (`wholeLife_epv_eq`): term insurance is
  the CDS protection leg at recovery `0`, the pure endowment a payment on survival, and summability
  is derived. The life table goes through `Measure.ofWeights` (150 lines to 25); the two-life
  annuities through `Contract.value_payFlows_add_sub` (120 lines to 25 each); Thiele's factor is
  discount times conditional `hazardSurvival`.
- **The bridge that was there.** Bühlmann credibility is Sharpe's single-index model: the class
  mean is the factor, the shocks are uncorrelated (`covariance_latentMean_shock`), so
  `Var X̄ = a + s²/n` is `variance_singleIndex_portfolio` at equal weights, and the credibility
  premium is the least-squares predictor with slope `MathFin.beta` (`integral_sq_affine_le`,
  `Choice/Portfolio/RegressionBeta.lean`). The contributed 1340-line sum manipulation is gone; the
  layer edge Insurance → Choice is declared.
- **General statement, old one an instance.** The stop-loss recursion holds across any gap in the
  law (`integral_max_sub_add_of_gap`), the lattice and the Rockafellar–Uryasev increment are its
  instances; the derivable `S ≥ 0` hypothesis is gone. `gaussian_call_formula` sits in the Gaussian
  layer and `bachelier_call_formula` is its instance; the SVI tail condition is the Black-form
  tail condition at the SVI variance (one Mills argument, not two); the conditional-Jensen call
  bound serves calendar arbitrage and the overnight caplet.
- **A connection built, not waited for.** The chain ladder (#516, #517) was triangle algebra with
  nothing beneath it. Mack's model supplies it: with `E[C_{j+1} | 𝓕_j] = f_j C_j`, the prediction
  `(∏_{k∈[m,N)} f_k) C_m` of the ultimate is `E[C_N | 𝓕_m]`, the reference measure is an EMM of the
  prediction process (`IsMackRow.isEMM_chainPrediction`, so a pricing measure of the run-off
  market), and the claims development result has conditional mean zero (Merz–Wüthrich). The
  completion of a triangle is this prediction with the selected factors
  (`chainComplete_eq_chainPrediction`); `Insurance/ChainLadder.lean`.
- **Parallel objects removed.** `nelsonSiegelZeroRate` (the limit is now on `nssYield`), the
  `SqrtTerminal` module (into `Forward`), `thieleFactor` as a bare exponential, a forward-measure
  detour around a deterministic discount, about 40 public Almgren–Chriss helpers (the discrete
  optimum is the continuous path sampled at the discrete rate `cosh κ̃Δ = 1 + cΔ²/2η`), and about
  4000 lines of contributor tests in `MathFinTest/`, which holds the README and manual checks.
- **After the merge: the index ratchets, met by connections.** main's first `build` on the wave
  rose three index counts the branch never computed (they run only there). Each was met by a
  theorem rather than a baseline. Expected shortfall of an arithmetic loss is the least
  Rockafellar–Uryasev value on the lattice (`isLeast_rockafellarUryasev_lattice`), so the stop-loss
  recursion rests on `thm:rockafellar-uryasev`. Whole-life insurance and the annuity-due are limits
  of term `Contract.value`s (`tendsto_value_termInsurance`), which puts that entry on the trunk.
  The volatility swap is priced under the forward measure of a stochastic bank account
  (`volSwapValue_forwardMeasure`), a genuine use of `forwardMeasure_price`, unlike the
  deterministic-discount detour removed above. `chainPrediction` is a definition node
  (`def:chain-ladder-prediction`), the joint of the completion and Mack's model. The
  Nelson–Siegel–Svensson decay-limit entry left the corpus: it touched no node, and its theorem
  stays in the library. Of the six Mathlib-shaped private lemmas, two one-liners were inlined and
  four genuine facts (the product-weight sums of an iid vector, the scaled-profile boundary-value
  solution) became public under names that say what they prove.
- **The last two of the wave, landed on their neighbours.** #501's zero-maturity transform was a
  standalone module whose headline lemma dropped the `γ ≠ 0` guard through `log(0/0) = 0`. It
  now lives beside the vanishing vol-of-vol limit: `hestonTransform_terminal` needs only `γ ≠ 0`
  (it had carried the strip), and at maturity the transform is the moment of the point mass at
  the log-spot, the zero-variance member of the Black–Scholes family the limit reaches
  (`hestonTransform_terminal_eq_mgf_dirac`). #524's exact rational chain ladder sits in
  `ChainLadder.lean` with a soundness theorem that needs no hypothesis (a returned value is the
  real completion, and on unobserved cells Mack's prediction by the selected factors), and a
  worked reserve in `MathFinExamples` evaluates a triangle in the kernel and certifies it in `ℝ`.

### Lens gradients

- **Inspired math.** Exemplar: the discrete Almgren–Chriss path as the continuous one at a modified
  rate. Next: the cost as a quadratic form, so "cross terms vanish iff stationary" is polarisation.
- **Coherence.** Exemplar: `CondExpCallJensen`, an instance of `ConvexOn.map_condExp_le` consumed
  twice. Next: Bühlmann's draws as `Measure.pi` with the mixture as a kernel, replacing the
  hand-rolled `Fin n → Ξ` sums.
- **Zero slop.** The instructive item is the junk value the rework itself introduced at `γ = 0`.
- **Architecture.** Exemplar: the spread call reduced to the one-name Gaussian call through
  `hasLaw_linear_gaussianPair`. Next: `value_payFlows_add_sub` from `value_payFlows_sub`.
- **First principles.** Exemplar: the credibility factor as a regression slope. Next: the
  best-affine-predictor proof as Pythagoras (the residual is uncorrelated with `X`).
- **Idiom.** The surface is clean; the debt is structural: the Thiele proof is a 25-step have
  ladder, and `OvernightCompounding` computes a power integral inline.
- **Concept clarity.** Exemplar: the `StopLossGap` docstring after the first pass. Next:
  `SampledRules`' stopping proof inside a structure field.
- **Beauty.** Exemplar: `ae_notMem_Ioo_of_lattice`, one `filter_upwards`.

### Ranked backlog

1. The integrating-factor reserve lemma: `u ↦ (∫ᵤᵀ G + c)/exp(−∫₀ᵘ λ)` has derivative
   `λV − G/S`; Thiele becomes an instance (M). [done: `hasDerivAt_integral_div_exp_neg_integral`; `hasDerivAt_thieleReserve` its instance]
2. Bühlmann on `Measure.pi` and a kernel mixture, independence from Mathlib (M). [#601]
3. Thiele's discrete recursion (#84) on the same factor (S–M). [#84]
4. Mack's other two assumptions: independent accident years make `f̂_j` unbiased given the
   past columns, and the variance assumption gives the standard error of the reserve (M–L). [#594]
5. `∫₀ᵃ (u/L)^p = a^{p+1}/(L^p (p+1))` lifted out of `OvernightCompounding` (S). [done: `integral_div_rpow`]
6. `value_payFlows_add_sub` as a corollary of `value_payFlows_sub` (S). [done: `Contract.value_payFlows_add`]
7. A compound-Poisson instance of the stop-loss recursion with lattice severities, joining
   `CompoundPoissonCVaR` (S–M). [done: `integral_max_sub_succ_mul_compoundPoisson`, `isLeast_rockafellarUryasev_compoundPoisson_lattice`]
8. The best affine predictor by orthogonality (S); `SampledRules`' stopping set as a named lemma (S). [done: `integral_residual_mul_affine`, `integral_sq_affine_eq_add`; the stopping set is `le_sampleTimes_iff`]

### Evidence

`pytest` green on the branch apart from the blueprint export, the ledger rows and this review
before it was written; architecture and the host-side ratchets green (no layer violation, no
module unused). The index ratchets were not computed on the branch, and main went red on three of
them; see the last upgrade above.
`lean-build` of the default targets with the blueprint export and the runner ledger sweep of the
stale rows are the branch's CI; every reworked module and new corpus entry was built and checked
locally first, one Lean process at a time.

## 2026-11-16 — corpus 883, modules 779 — the RiO panel's second reading, and the wave it asked for

Scope: #506 and #507 (merged 2026-11-15 and 16) and the branch `feat/rio-panel-2` that answers the
panel. The panel: three read-only reviewers in the roles of a researcher in arbitrage theory, one
in volatility and numerics, and one in risk and decision theory. They read the program tree
regenerated from main's declaration index after #507, judged it fresh, then compared it with their
2026-11-15 reports item by item. That is lenses 1, 2, 4 and 7 read from outside; the first pass
and lenses 3, 5, 6 and 8 on the new Lean were the session's own.

### The standing first pass: prose against statement

- Titles that said more than the statement, fixed: `thm:vasicek-bond-pde` ("Vasicek bond price"
  for a check that `A·e^{−Br}` solves the PDE), `thm:fissler-ziegel` (one member of the family is
  proved strictly consistent, not the characterisation), `thm:euler-allocation` (Gaussian only),
  `thm:kelly-criterion` (a first-order condition), `thm:risk-parity-foc` (assumes the condition).
- A title that said less: `thm:dmw-ftap` read "(one asset)" for a theorem on a general probability
  space with no integrability hypothesis.
- `thm:cone-separation` claimed the simplex-separation root as its own; that root now sits under
  `thm:stiemke`, the node whose declaration the first FTAP actually uses.
- `thm:market-call-surface` said Dupire's equation is not restated for a market. It is now
  (`thm:market-dupire`), and the sentence is gone.
- New prose read against its statements: the market Carr–Madan node and entry say "expectation"
  for the left side (the payoff language has no general `f(S_T)` contract), a bounded strike
  range holding `S_T` almost surely, and zero rates; the market Dupire node says "under a
  probability measure" (no pricing measure is assumed) and that the price-surface derivatives are
  hypotheses; the Heston node now states the explicit transform and that no market link is proved.

### Upgrades executed

- **The fundamental theorems on the trunk.** The equivalent martingale measure, the FTAP family,
  the no-arbitrage core and the discrete and continuous market adapters moved from the
  `valuation/general` branch to the trunk (`docs/taxonomy.toml`); the branch is now *arbitrage
  pricing*: state prices, replication and completeness, superhedging duality, parity, the American
  price. The trees family no longer claims `Pricing.FTAP`. Three FTAP frontier nodes moved with
  them.
- **Distinct FTAP edges, from proofs.** `ftap_two` takes its measure from `ftap_discrete`, so the
  second theorem uses the first; `exists_pos_dual_of_disjoint_stdSimplex` is tagged as Stiemke's
  lemma, which the first theorem uses. The three FTAP nodes no longer share one use list.
- **Superhedging duality** sits in arbitrage pricing (its module is placed there), with the joint
  to risk kept: its proof runs through the coherent representation.
- **Carr–Madan as prices.** `Market.IsPricingMeasure.integral_eq_carrMadan`: under a pricing
  measure of a unit-numéraire market, `𝔼_Q[f(S_T)]` is cash, the forward and the market's put and
  call prices weighted by `f''`, by Fubini on a bounded strike range. The pathwise identity is
  drawn among the analysis tools (`tools/verify/tree_map.toml`); the variance-swap and semistatic
  frontier nodes now build on the market statement.
- **Dupire for a market.** `Market.dupire_price_europeanCall` states Dupire's formula for the
  market's own call prices when its asset is an Itô process under `Q`.
- **Heston.** `thm:heston-pde` now tags the explicit transform (`hestonTransform_pde`, no
  Riccati hypothesis) instead of the hypothesis version.
- **Joints.** Dropped `thm:log-utility-acceptance` (a counterexample) and
  `thm:hedged-position-risk` (a perfect hedge carries no risk); added `thm:esscher-premium-is-price`,
  a premium principle that is a price.
- **Tower summit.** A `[[tower]]` may name its summit; the American put tower shows
  `thm:bs-american-market`, not the dominance bound that won the old alphabetical tie-break.

### Panel verdicts, second reading

| | fixed since 11-15 | still standing |
|---|---|---|
| arbitrage | scoped FTAP and superhedging titles; the semimartingale gap labelled | EMM and FTAPs off the trunk, superhedging under risk, identical FTAP edges (all three addressed above); Black–Scholes formula nodes do not touch the EMM; tool vocabulary |
| volatility | American and smile branches; forwards split from rates; scoped Black–Scholes, Heston, Dupire, Black-76 titles | Heston, Dupire, Carr–Madan not markets (the last two addressed above); Heston CF, SABR, general Dupire, HJM drift on the frontier; no numerics |
| risk | scoped titles; Fissler–Ziegel proved; vocabulary of the risk branches | Kusuoka, Delbaen, von Neumann–Morgenstern, Lundberg, comonotonic additivity on the frontier; collective risk theory has no proved node; weak joints (addressed above) |

All three judged the tree clearly better and more honest than on 11-15; none judged it a map of
their whole field yet.

### Lens gradients

- **Inspired math.** Exemplar: the market Carr–Madan, a pathwise Taylor identity becoming a
  statement about prices by one Fubini. Next: the unbounded strip with the moment conditions of
  Carr and Lee.
- **Coherence.** Exemplar: the second FTAP now consumes the first. Next: the Black–Scholes call
  formula through `Market.price` under the Girsanov measure, so `thm:bs-call` uses the EMM.
- **Zero slop.** The integrability lemma that two files would have needed is one public lemma
  (`Market.IsPricingMeasure.integrable_asset`), not a second private copy.
- **Architecture.** The trunk now carries the theorems that justify it, not only its objects.
- **First principles.** Exemplar: Stiemke's lemma as the named engine of Harrison–Pliska.
- **Idiom.** The Fubini step is a local `have` generic in the strike measure and the option
  payoff, used for the put and the call alike.
- **Concept clarity.** Next: the reading guide and the vocabulary (socket, joint, island, R3), held
  until the organization pass is exhausted, by the maintainer's order.
- **Beauty.** Exemplar: the domination `|φ(y, K)| ≤ |y| + |K|` that serves both legs.

### Ranked backlog

1. A Heston market: the CIR variance process and the two-dimensional Itô formula, then the price
   of `e^{u log S_T}` as the transform (L; blocks `thm:heston-cf` as a market statement). [#99]
2. `thm:bs-call` and `thm:margrabe` through the EMM (M). [#291]
3. A first proved node in collective risk theory: premium principles or Cramér–Lundberg (M). [done: #459]
4. Kusuoka, Föllmer–Schied on `L^∞`, von Neumann–Morgenstern, Lundberg (L each). [#78]
5. Kyle's equilibrium (M). [#106]
6. Frontier nodes for numerics: Monte Carlo pricing, finite differences, Longstaff–Schwartz (S). [#614, #615, #616]
7. Comonotonic additivity and the distortion representation (M). [#75]
8. The reading guide, the vocabulary and the 3,798-theorems-versus-entries count (M; last). [done: `docs/glossary.md`, `docs/onboarding.md`]

### Evidence

- `lean-build.yml` run 43814075174 (with the blueprint export): the whole library green. The run
  before it caught a missing `Mathlib.MeasureTheory.Integral.Prod` import in
  `CarrMadanMarket.lean` and an `ω` binder that `open scoped ContDiff` makes a token.
- The ledger sweep re-verified the changed entries and `mf-carr-madan-market`.
- The first PR builds caught a long line and a chain-reach rise, 290 → 291 per mille. Nothing had
  moved away from the spine. Moving the FTAP family onto the trunk took 19 theorems that were
  within three hops out of the denominator. The fix was a real connection, not a baseline change:
  `premiumLeg_const_intensity` and `protectionLeg_const_intensity` state the time-varying CDS legs
  at constant intensity in terms of the risky annuity. This brings five constant-intensity Cox
  theorems within three hops (back to 290). `corpus_off_blueprint` fell 295 → 294.

## 2026-11-12 — corpus 870, modules 769 — one-asset DMW, Black–Scholes uniqueness and ten contributed modules, read before they land

Scope: the integration branch `v2/integrate-2026-11-12`. Two frontier nodes delivered:
`thm:dmw-ftap` for one asset (`Pricing/FTAP/OneAssetDMW.lean`, on a rewritten
`Pricing/FTAP/DensityPasting.lean`) and `thm:bs-arbitrage-free-price`
(`Probability/Brownian/MartingaleMeasureUniqueness.lean`, `Models/BlackScholes/PricingMeasureUnique.lean`).
Ten pull requests from Yang Ye (#432–#467): trinomial and willow lattices, piecewise-linear and
natural-spline interpolation, FX smile quotes, SABR chain-rule Greeks, the continuous lookback, the
shout floor, Marchenko–Pastur edges and concentrated-liquidity VaR. Each was reviewed against the
practices before merging, then joined to the library. 17 corpus entries are new and 9 changed.
Three read-only reviewers split the lenses: the first pass; lenses 2, 4 and 5; lenses 1, 3, 6, 7
and 8.

### The standing first pass: prose against statement

- Faithful as written: the DMW, uniqueness, willow, FX, lookback and quotes-to-market entries.
- Fixed:
  - `mf-natural-cubic-spline-exists-unique` and its module bullet said the glued spline is C². The
    theorem gives slope matching at the interior pillars (C¹) and natural ends; no glued function
    and no `ContDiff` statement. Its sibling entry already said so.
  - The shout-floor docstrings gave the market's ATM put price as `e^{qτ}·g(τ)`; it is `g(τ)`.
  - The uniqueness module title and the blueprint node said "every pricing measure"; the theorem
    covers densities square-integrable under the Girsanov measure (and bounded ones against μ), and
    only the restriction to 𝓕_T is identified. The README says the same now.
  - "Equivalent to μ" where `IsPricingMeasure` (mutual absolute continuity on 𝓕_T) is meant.
  - The trinomial node and entry said "if and only if" for the "if" direction; the converse is now
    in the snippet and named in the node.
  - `mf-piecewise-linear-arbitrage-free-interpolation` still said nothing extends the interpolant;
    it now points to `mf-quotes-market-realisation`.
  - The Marchenko–Pastur entry called a conjunction a bridge; the link that exists is the average
    eigenvalue theorem, and the entry says so.
  - README counts and the reduced-core list (21, with the interpolation and the lookback).
- The branch's own merge damage, found by the first pass: a union merge of `Blueprint.lean` brought
  back two tags the reviewers had deleted (`thm:willow-beta-identity`, `thm:cubic-spline-moments-unique`).
  Union resolution is now limited to append-only files.

### Upgrades executed

- **One pasting trunk.** `ConditionalOnePeriodFTAP` asked for a bounded one-period density with
  conditional mean one, which an arbitrage-free market need not have (`ΔS = ±1` with
  `P(ΔS = 1 | 𝓕ₜ) = u` forces `1/(2u)`). `IsOnePeriodDensity` is now the unnormalised weight in
  `[0, 1]` that is fair against bounded 𝓕ₜ-measurable variables under the already-weighted measure;
  `DensityPasting` composes such weights backwards and normalises once
  (`exists_isEMM_of_onePeriodDensities`). One asset supplies the weight
  (`OneAsset.exists_onePeriodDensity`), so `Market.noArbitrage_iff_exists_isPricingMeasure` holds
  with no hypothesis; for `d` assets the hypothesis is now true as stated.
- **Contributed modules joined to the trunk**: arbitrage-free quotes are a market's call prices
  (`exists_market_of_isArbitrageFreeQuotes`, via Roper's converse); the trinomial law is a pricing
  measure of the one-date market iff its exponential moment is `s₀e^{rτ}`; the willow chain has the
  second and cross moments of a pre-Brownian motion; the SABR Greeks are derivatives of the
  Black–Scholes market price; concentrated-liquidity VaR is the VaR of contract revaluations. The
  ratchet `price_entries_off_trunk` had risen by three; it is back at its baseline.
- **Duplicates folded**: the put price by parity from the call (the parallel physical-measure proof
  is gone); `bsd1_eq_dpl` once in `ForwardSmile` for three sites; the generic Black–Scholes chain
  rules moved to `HigherGreeks` with `DifferentiableAt` signatures.
- **Lifted**: the balancing weight (`balanceWeight`), `NoArbitrageAt.of_absolutelyContinuous`,
  `exists_memLp_two_withDensity_of_bdd` (a bounded density is an L² density against `Z·μ` when
  `1/Z` is integrable), `processToLpPredictable_neg`, `Measure.ofWeights_absolutelyContinuous_of_pos`.
- **Junk value**: the lookback bound held at `r = 0` only through a division by zero; it now assumes
  `r ≠ 0`.
- **Slop**: junk Mathlib imports in four contributed files, gratuitous `classical`, hand-rolled
  `obtain … rfl` and duplicated arguments in the DMW proof, essays in docstrings, four unguarded
  `#print axioms` lines.

### Lens gradients

- **Inspired math.** Exemplar: the one-asset DMW, which found that the textbook conditional step is
  stronger than the theorem and that unnormalised weights are the primitive. Next: the `d`-asset
  weight by measurable selection.
- **Coherence.** Exemplar: the uniqueness pair consumes martingale representation, the isometry and
  the π-λ theorem without reproving any of them. Next: `integral_mul_condExp` upstream.
- **Zero slop.** The merge-induced resurrection above is the instructive one: a gate-green tree that
  had silently undone a review.
- **Architecture.** Exemplar: the pasting trunk serving both theorems. Next: the knot-based APIs
  (spline, interpolant, quotes) share no interface.
- **First principles.** Exemplar: `lattice_variance_lower_bound` (`n(n−1) ≥ 0` gives the variance
  floor). Next: the trinomial step as an extension of the CRR tree.
- **Idiom.** The contributed files now follow the checklist; the willow marginals still reimplement
  `Matrix.vecMul` entrywise.
- **Concept clarity.** Exemplar: the DMW and uniqueness module docstrings (counterexample, plan,
  scope). Next: `bsV_eq_closedForm` keeps its name though the premise of its docstring was false.
- **Beauty.** Exemplar: `exists_integrable_equivalent`, the `exp(−Σ‖Sₙ‖)` reweighting.

### Ranked backlog

1. Bachelier and time-dependent volatility uniqueness from `trim_eq_of_martingale_withDensity` (S–M). [#624]
2. Black–Scholes uniqueness for an arbitrary equivalent density by localisation (L). [#607]
3. The `d`-asset conditional weight, closing `thm:dmw-ftap` in general (#313, L). [#313]
4. A shared knot interface for `CubicSplineSmile`, `CallPriceInterpolation` and the quotes (M). [#619]
5. Willow marginals through `Matrix.vecMul`; the willow step law as a bivariate normal coupling (M). [#620]
6. The Marchenko–Pastur law as a measure with the edges as its support (L), or a narrower module. [#608]
7. The v3 VaR at the empirical price quantile (full revaluation through monotonicity) (M). [#629]
8. A shout-option `Contract` on the American stopping substrate (L). [#609]
9. `bsV_eq_closedForm` retired in favour of unfolding `bsV` at its three users (S). [retired: `bsV_eq_closedForm` no longer exists]

### Evidence

`lake build` of every default target, the blueprint export and the declaration index green
(the umbrella build caught one name clash, `balance`, now `balanceWeight`); `pytest` green apart
from the ledger rows, which the runner sweep re-verified (388 entries whose imports changed);
ratchets lowered: chain beyond three hops 389 → 382 ‰, corpus off the blueprint 298 → 297; prices
off the trunk back at 171; two private Mathlib-shaped spline helpers made public under the names of
what they prove (`sum_fin_ite_const_le`, `sum_fin_ite_val_eq`).

### Backlog executed the next day (on main)

- **1, in part.** Bachelier: a pricing measure with a nonnegative density in `L²(μ)` agrees with
  `μ` on `𝓕_T` and prices the call at the Bachelier formula
  (`Bachelier.trim_eq_of_isPricingMeasure_withDensity`, `mf-bachelier-pricing-measure-unique-l2`).
  The increment of `S₀ + σW` is the Itô integral of the constant `σ`, now a lemma of its own
  (`exists_itoIntegral_const`, the case `f(t, x) = σx` of the time-dependent Itô formula).
  Time-dependent volatility is left: the clocked market's martingale property holds only at the
  clock times `v(t)`, and the uniqueness argument needs every time in `[0, v(T)]`. That needs a
  continuous clock with `v(0) = 0`, and the hypothesis is not decoration. A clock that jumps
  reveals a one-period lognormal step at once, and that step has many pricing measures.
- **9.** `bsV_eq_closedForm` is gone; its three users unfold `bsV`, and the prose that cited it
  says so.

## 2026-11-11 — corpus 849, modules 755 — the wave's sockets and connectors, read before they land

Scope: the v2 wave of 2026-11-11 (`v2/wave-2026-11-11`), seven workstreams integrated on one branch
and verified once. Sockets (a family theorem whose statement names `Market.IsPricingMeasure`) for
rates (`Models/Rates/DeterministicMarket.lean`), volatility
(`Models/LocalVol/TimeDependentVol.lean`), jumps (`Models/Jumps/Market.lean`), credit (`Models/Credit/MertonMarket.lean`) and insurance
(`Insurance/EsscherPremium.lean`, `Insurance/AnnuityValue.lean`), on the new one-date market
(`Pricing/OneDateMarket.lean`). Bachelier as a market. The American summit
(`Models/Binomial/AmericanSnell.lean`, `Models/BlackScholes/American/Summit.lean`). The model-free
connector (`Models/ModelFree/MarketCallPrice.lean`, `SVI/MarketRealisation.lean`). The choice
connectors: the market's stochastic discount factor, Hansen–Jagannathan and CAPM from it, and
marginal utility as an sdf (`Choice/Portfolio/MarketSDF.lean`,
`Choice/Portfolio/StochasticDiscountFactor.lean`, `Choice/Utility/MarketMarginalUtility.lean`).
`Probability/Laws/FiniteWeights.lean` replaces `finiteLaw`. 23 corpus entries are new or changed.
Three read-only reviewers split the lenses:
- the first pass;
- lenses 2, 4 and 5;
- lenses 1, 3, 6, 7 and 8.

### The standing first pass: prose against statement

- Twenty of the twenty-three entries are faithful, each with its narrowing in the same field
  (Bachelier "μ itself, not constructed", the binomial Snell envelope as the recursion only, the
  Esscher market "built to quote the loss at that premium").
- Fixed:
  - `Models/Jumps/Market.lean` said "the market is incomplete". It proves two pricing measures
    that price a call differently. It now says that, and that non-replicability is not proved. The
    tag "incomplete market" is gone.
  - `Choice/Utility/MarketMarginalUtility.lean` and the blueprint node
    `thm:log-optimal-numeraire-one-period` said "log-optimal" and "growth-optimal" for a portfolio
    that is only stationary, and called the sdf "the density of the pricing measure" (it is the
    density times the deflator). Both are fixed, and the entry `mf-log-optimal-sdf-numeraire` is
    renamed "A Stationary Log Portfolio Is the Numéraire Portfolio in One Period".
  - `mf-expected-utility-integral` and its blueprint node claimed the finite-measure form, which
    is a sibling lemma the snippet does not state.
  - `mf-deterministic-bond-market-pricing-measure` said "under any probability measure" where the
    snippet states the reference measure. The post-maturity convention moved to the scope.
  - `mf-bond-portfolio-value-is-market-price` and `DeterministicMarket.lean` said the immunization
    and key-rate formulas "are values of contracts". It is the values they differentiate.
  - The four market-sdf entries did not say that the numéraire at time 0 is a constant (a
    hypothesis of every statement).
  - `mf-esscher-premium-is-price` now marks `esscherPremium_eq_price` as not restated.
- Disclosed: the one-date socket is a calibration. A measure prices `Market.oneDate` when it is
  equivalent to `P` and has mean `s₀ e^{rτ}`, so a family's socket there certifies routing, and
  its content is the family's own moment identity. `OneDateMarket.lean` now says so.

### Upgrades executed

- `Market.deflator_of_numeraire` and `Market.deflator_of_numeraire_exp` (`Pricing/Market.lean`):
  a deterministic numéraire gives the deflator `f 0 / f t`, and `e^{rt}` gives `e^{−rt}`. The
  Black–Scholes, clocked-volatility and one-date `deflator_*` lemmas are now one-line instances
  instead of three copies of the same `simp only` chain.
- The four `try` hedges in `OneDateMarket.lean` and `EsscherPremium.lean` are gone. The two
  filtration lemmas rewrite through `twoStepFiltration_zero`/`_one`, and the `smul_eq_mul` step
  fires because Mathlib's `integral_tilted` and `integrable_tilted_iff` are stated with `•`.
- The prose corrections above.

### Lens gradients

- **Inspired math.** The exemplar is `esscherPremium_eq_price` with
  `isPricingMeasure_insuredMarket_tilted`: the actuary's premium principle is the arbitrage price
  under Mathlib's `tilted`. The next upgrade is to state the Esscher result without the
  calibration: the Esscher parameter is the only tilt for which the quote equals the premium.
- **Coherence.** The exemplar is `Measure.integral_ofWeights`: one lemma under expected utility,
  state-price pricing and discrete VaR, built from Mathlib's `integral_finsetSum_measure` and
  `sum_smul_dirac`. The next upgrade is the bridge `M.sdf Q T ω = M.statePrice Q T ω / P{ω}` on
  a finite space, so the finite Euler equation and the market sdf are one statement.
- **Zero slop.** The exemplar is the four-line core of
  `capm_from_market_equilibrium_of_discountFactor`. The next upgrade covers the hand-rolled
  `MemLp`/integrability blocks in `BachelierMarket.lean` and `MertonMarket.lean`, replaced by
  `MemLp.pos_part` and one `IsPricingMeasure.integrable_deflator_mul_of_le`.
- **Architectural ingenuity.** The exemplar is `Market.oneDate`: the two-step filtration
  time-changed along the date, so one construction serves jumps and insurance. The next upgrade is
  one constructor for a market with a deterministic numéraire, of which `oneDate`,
  `Bachelier.market`, `TimeDepVol.market` and `deterministicMarket` are instances.
- **First principles.** The exemplar is `JumpDiffusion.exists_isPricingMeasure_price_call_ne`:
  two pricing measures, two prices, a socket doing real work. The next upgrade is to say which of
  the sockets are calibrations in every family docstring, not only in `OneDateMarket.lean`.
- **Idiomatic register.** The exemplar is `IsNormalizedCallPrice.of_eqOn` in structure-`where`
  form. The next upgrade is a `variable` bundle (or a structure) for the finite one-period market
  hypotheses that `MarketMarginalUtility.lean` repeats verbatim in four theorems, and
  `abbrev Market.terminalPayoff`.
- **Concept clarity.** The exemplar is the `OneDateMarket.lean` header (what the model is, what
  the initial price is, what the families supply). The next upgrade is to split `merton_market`,
  a four-conjunct statement with the Girsanov measure retyped twenty times, into named lemmas.
- **Beautiful math.** The exemplar is `expectedUtility_univ_real_eq_integral`: expected utility
  is the integral against the lottery, from one two-line lemma. The next upgrade is
  `price_oneDate_eq_integral` for any payoff of the asset at `τ`, so that the call and the claim
  on the asset are instances.

### Ranked backlog

1. A deterministic-numéraire `Market` constructor, with `price_pay_of_numeraire`. The Merton and
   `bondPortfolioValue_eq_price` deflator blocks and `price_europeanCall_of_numeraire_eq_one` (a
   pricing fact in `ModelFree/`) become instances. [done: `Market.lean`]
2. Move `stronglyMeasurable_deflator` to `Pricing/Market.lean`. Lift the `trim`/`withDensity` core
   shared by `IsPricingMeasure.integral_rnDeriv_mul` (`MarketSDF.lean`) and
   `exists_isEquivProbMeasure_trim_eq` (`EquivMeasure.lean`) into one change-of-measure lemma on a
   sub-σ-algebra. [done: `Market.lean`]
3. The bridge from `sdf` to `statePrice` on a finite space (Coherence above). [done: `MarketSDF.lean`]
4. Integrability: `MemLp.pos_part` in Bachelier and one integrability lemma under a pricing
   measure for Merton and the market sdf. [done: `Market.IsPricingMeasure.integrable_deflator_mul_asset`]
5. Split `merton_market` and `bondPortfolioValue_eq_price` into named lemmas. [done: `merton_market` from four named lemmas]
6. The hypothesis bundle in `MarketMarginalUtility.lean`. [done: `Market.IsFiniteComplete`]
7. Move Glosten–Milgrom's hand-written finite law onto `Measure.ofWeights`. Decide whether
   `ofWeights` stays in Mathlib's `MeasureTheory.Measure` namespace or is upstreamed. [done: `gmMeasure` as `Measure.ofWeights`]
8. Fold `americanPrice_eq_snellEnvelope`, a one-line wrapper, into the binomial Snell module, and
   rename `American/Summit.lean` after its content. [done: `Summit.lean`]
9. The Esscher uniqueness statement (Inspired math above). [done: `esscherPremium_strictMonoOn`, `isPricingMeasure_insuredMarket_tilted_iff_eq`]

### Backlog executed the same day (`v2/backlog-2026-11-11`)

1. In part. `Market.price_eq_value_of_numeraire`, and `price_europeanCall_of_numeraire_eq_one`
   moved to `Pricing/Market.lean`; the bond-portfolio deflator blocks are instances. The
   constructor was not built: redefining the four markets through it would rewrite their `simp`
   proofs for no new content. Merton's numéraire is not deterministic, so its blocks stay.
2. Done. `trim_withDensity_rnDeriv_trim` and `integral_rnDeriv_trim_mul` (`EquivMeasure.lean`)
   carry both former proofs; `stronglyMeasurable_deflator` is in `Pricing/Market.lean`.
3. Done. `IsPricingMeasure.sdf_mul_real_singleton`: `sdf(ω) P{ω}` is the state price of `ω`
   when the singletons are known at `T`.
4. In part. Bachelier's `MemLp` block is one `MemLp.pos_part` chain; Merton's integrability is
   not lifted.
5. Done. `merton_market` and `bondPortfolioValue_eq_price` are conjunctions of named lemmas.
6. Done as a `variable` block. The `terminalPayoff` abbreviation was tried and dropped: goals in
   the abbreviation and lemmas in `portfolioPayoff` defeat `rw`.
7. Done. Glosten–Milgrom's law is `Measure.ofWeights`; `ofWeights` stays in Mathlib's namespace
   as an upstream candidate.
8. Done. `americanPrice_eq_snellEnvelope` is in `Binomial/American.lean` (the Snell module would
   close an import cycle); `Summit.lean` is `AmericanPutMarketBound.lean`.
9. In part. `isPricingMeasure_insuredMarket_tilted_iff`: for `T > 0`, the `h'`-tilt prices the
   insured market exactly when its premium is the quote, from the new converse
   `Market.integral_eq_of_isPricingMeasure_oneDate`. Uniqueness of the parameter (strict
   monotonicity of the premium) is not proved.
## 2026-11-10 — corpus 830, modules 740 — the layered-trunk merge into the SABR chain-rule-Greeks branch

Scope: no new proof content. The branch merged the layered trunk (origin/main through the
tree-measured phase) and was brought back over the corpus gates: the module re-placed in its
layer, the audit pin and formalization counts regenerated, docstrings re-checked against the doc
standard, the benchmark citations resolved against the shared bibliography. The corpus delta past
the last recorded review (817) is the trunk's own 13 entries, covered by the trunk-side reviews of
2026-11-08; the branch's own two entries below were re-read now.

### The standing first pass: prose against statement

- `mf-sabr-atm-chain-rule-delta`: the description says the chain rule for the Black call with
  strike held fixed at `K = f`, spot `s` moving, the vol re-marked along the ATM backbone —
  exactly the theorem's `HasDerivAt (fun s ↦ bsV f 0 (sabrATMVol s ⋯) s tex)` shape, and the
  module docstring explicitly says this is *not* eq. 3.9 restricted to `K = f` (the fixed-strike
  smile derivative, whose `0/0` ATM factor is unresolved here). Faithful.
- `mf-sabr-atm-chain-rule-vega`: the companion statement differentiated in `α` only; the
  description matches, including the note that this case needs no smile-fix.
- The module docstring's "what is proved and what is not" block stays the exemplar for scope
  disclosure: it names the unresolved `x''(0)`, names the convention the proved quantity follows,
  and says the two curves' slopes differ at `f = K`.

### Evidence

pytest green after the merge except the ledger rows the trunk move restaled (a stale-scope sweep
re-verifies them on this branch); doc-standard hard problems zero; ratchet at baseline; audit pin
regenerated (990 guards).

## 2026-11-08 — corpus 817, modules 731 — the one trunk, phases 0–2, read before it lands

Scope: the one-trunk work since the RiO review (#450, #451; branches `v2/phase2c-horizon` and
`v2/phase2d-black-scholes`). `Market`, `IsPricingMeasure` (equivalence on `𝓕 T` only), `price` and
`priceAt` (`Pricing/Market.lean`) and `Contract.value` with a stochastic deflator
(`Pricing/Value.lean`). Three markets on it: discrete (`Pricing/DiscreteMarket.lean`), binomial
(`Models/Binomial/Market.lean`) and Black–Scholes (`Models/BlackScholes/Market.lean`).
Superreplication and gains-neutral measures as instances (`Pricing/MarketCompleteness.lean`). The
support lemmas: `MartingaleFrozen`, `EquivMeasure`'s gluing lemma and `TimeChange`. 13 new corpus
entries. Three read-only reviewers split the lenses:
- the first pass with lenses 7 and 8;
- lenses 2, 3 and 6;
- lenses 1, 4 and 5.

### The standing first pass: prose against statement

- Twelve of the thirteen entries are faithful. `gir-market-superreplication-price` named
  `M.price Q c` for a merely gains-neutral `Q`, never shown to be a pricing measure of `M`, and
  its description said the market was "driven additively by `B`", which nothing in the statement
  says. This is the junk-value case. The theorem now takes `M.𝓕 T = 𝓕ᴮ_T` and
  `M.IsPricingMeasure T μ` and concludes `M.IsPricingMeasure T Q` alongside the price identity. The
  description says when the hypothesis on `μ` holds (a Bachelier-type market, not Black–Scholes
  under its physical measure).
- Module docstrings, fixed:
  - `Market.lean` said the change of numéraire "changes the pricing measure". Only the price
    identity is proved, and the docstring now says that `Q^N` being a pricing measure is not proved.
  - `Market.lean` said "a measure equivalent everywhere is one" without the martingale condition.
  - `Binomial/Market.lean` led with "the pricing measure is unique". It is unique on the
    information at the horizon, and the lead now says so.
  - `MarketCompleteness.lean` did not say that "the market driven by `B`" means its deflated asset
    is `B`.
  - `BlackScholes/Market.lean` said "Brownian motion" for a pre-Brownian hypothesis.
  - `DiscreteMarket.lean` had a stale title and a stale model count.
  - `Value.lean` said `value` integrates against "a pricing measure".
- Dissolved on adjudication:
  - the claim that the Black–Scholes pricing-measure proof re-proves `deflated_market` inline (it
    rewrites through `B^θ`, not `W`, so the lemma does not apply);
  - the claim that `Value.lean`'s "no theorem here needs `IsEMM`" is stale (it is true);
  - the claim that the Wald exponential has no Itô representation in the library
    (`discountedGBM_eq_itoIntegral`, `constDoleans_sub_one_mem_range`).

### Upgrades executed

- `Market.superReplicationPrice_eq_price` restated with a genuine pricing measure (above).
- `Martingale.congr_ae` (an adapted a.e.-equal copy of a martingale is one) and
  `Market.stronglyAdapted_deflated`, the general lemmas the Black–Scholes pricing measure needed, in
  the general modules rather than inline.
- The seven docstring corrections above.

### Lens gradients

- **Inspired math.** The exemplar is `IsPricingMeasure` with `of_trim_eq` and
  `exists_isEquivProbMeasure`: the Föllmer–Schied notion, lossless in both directions. The next
  upgrade is a trunk notion of strategy: `Market.NoArbitrage` with self-financing gains, so that the
  three FTAPs are statements about a `Market` rather than about raw data or a parameter condition.
- **Coherence.** The exemplar is `martingale_min_iff` and `martingale_min_of_trim_eq`, general and
  consumed thinly by the trunk. The next upgrade is one `Martingale.integral_eq` lemma replacing the
  seven re-derivations of "a martingale has constant mean".
- **Zero slop.** The exemplar is the module docstrings' "not proved" disclosures. The next upgrade
  covers the duplicated blocks in `Binomial/Market.lean` (the two `map_flips` bullets, the two
  `crrUpProb` casts, `hgrid`/`hfl`), the duplicated `hS₀` shim and the `D ≡ 1` residue in
  `DiscreteMarket.lean`.
- **Architectural ingenuity.** The exemplar is the time change: the discrete market and the tree
  become markets on `ℝ≥0` by `Filtration.comp`. The next upgrade is one `Market.ofDiscrete` along a
  step `h` with a numéraire, of which `toMarket` and `Binomial.market` are both instances.
- **First principles.** The exemplar is the Black–Scholes uniqueness gap, stated as a gap. The next
  upgrade is `exists_isEquivProbMeasure` under `SigmaFinite (P.trim _)` instead of
  `IsFiniteMeasure P`.
- **Idiomatic register.** The exemplar is `exists_isEquivProbMeasure` as a two-line term. The next
  upgrade is `trim_eq_trim_iff` and `isProbabilityMeasure_of_trim_eq`, replacing four hand-rolled
  `Measure.ext`/`trim_measurableSet_eq` blocks.
- **Concept clarity.** The exemplar is `Market.lean`'s header (definition, then why `𝓕 T`, then
  when the total `price` is a price). The next upgrade is to state `IsPricingMeasure` through
  `IsEquivProbMeasure (P.trim _) (Q.trim _)` instead of a bare `ac`/`ac'` pair.
- **Beautiful math.** The exemplar is the gluing lemma `exists_isEquivProbMeasure_trim_eq` (weight
  `P` by `d(Q|m)/d(P|m)`). The next upgrade is the Black–Scholes keystone itself (#452).

### Ranked backlog

1. Black–Scholes uniqueness among pricing measures with an `L²` density (#452, phase 3). The route:
   under the Girsanov measure the deflated asset is `S₀ + ∫ σS dB^θ`
   (`discountedGBM_eq_itoIntegral`), so `pricesGainsAtZero_of_density` applies. The filtration of
   `B^θ` against that of `W` is the step to settle first. The `L¹`-density case (localisation) stays
   on the frontier. [done: `trim_eq_of_isPricingMeasure_withDensity`]
2. `Market.NoArbitrage` / self-financing gains on the trunk, with the discrete, binomial and
   Black–Scholes FTAPs as instances (phase 5 or after v2.0). [done: `Market.NoArbitrage` with the finite-space and one-asset FTAPs (`MarketFTAP.lean`)]
3. `Market.ofDiscrete` with a numéraire and a step, merging `toMarket` and `Binomial.market`. This
   also opens the short-rate limb: `Market.ofShortRate`, with `value_fixedFlows_vasicek`/`hullWhite`/
   `gsr` restated as `Market.price` (#453). [#598]
4. `bondPrice` and `HasBondPrice` over a `Market` (`priceAt`), retiring the parallel definition
   (#453). [done: `BondPrice.lean`]
5. `Martingale.integral_eq`, `trim_eq_trim_iff` and `isProbabilityMeasure_of_trim_eq`, with their
   callers migrated, as upstream candidates alongside `Martingale.congr_ae`, `Filtration.comp` /
   `Martingale.comp` / `of_comp` and `exists_isEquivProbMeasure_trim_eq`. [retired: the three lemmas were never kept; `Market.IsPricingMeasure.of_trim_eq` covers the use]
6. Binomial API friction: derive `hq` from `hna`, use `T = N h` as the single grid hypothesis, and
   derive `BinomialNoArb` from `hQ` in `trim_eq_of_isPricingMeasure`. [#630]
7. `Market.superPrice` over the set of pricing measures, convex and monotone, for the risk,
   insurance and incomplete jump limbs (#454, #456, #459). [#599]
8. A Mathlib-style home for `integral_abs_sum_le_of_identDistrib` (`Risk/CompoundPoissonCVaR.lean`),
   and the mean-based domination there in place of `2ⁿ`.


Entries from 2026-06-29 (corpus 302, the whole-repo review below) onward use the **upgrade-driven model**
(per-lens exemplar → next upgrade; upgrades executed + ranked backlog). Earlier entries are historical
PASS / PASS-WITH-NOTES verdicts, kept as-is — the transition itself was an upgrade to lens 4 (the review
should *generate work*, not certify "OK"). [done: `Probability/Analysis/IdentDistribSum.lean`, mean-based domination]

## 2026-11-08 — corpus 817, modules 732 — the trunk's first sockets and three dualities, read before they land

Scope: `v2/choice-utility-state-prices` (#473) with what it brings from main besides #474,
whose trunk review is recorded separately (#470, #472, #476). There are 13 new corpus entries,
from these modules:
- `Pricing/Market` (the price system and the `𝓕 T` glue);
- `Models/Binomial/Market` (the first socket);
- `Pricing/DiscreteMarket`;
- `Choice/Utility/StatePriceDensity` and `Choice/Performance/KellyNumeraire`;
- `Risk/Superhedging`, `Risk/ExpectedShortfall` (the representing set);
- `Risk/CompoundPoissonCVaR`.

Two read-only reviewers split the lenses: the first pass with lenses 1–4, and lenses 5–8.

### The standing first pass: prose against statement

Five overclaims, all fixed in this session:
- **The ES representing-set description** went on, "hence ES is the least upper bound, and by
  the dual representation the greatest value, of ∑ qᵢLᵢ over that set". The entry proves the set
  equality only. The least-upper-bound is `expectedShortfall_isLUB_representingSet`, and the
  greatest value is taken over densities, not over these `q`. The sentence is gone.
- **`Pricing/Market`, two dropped qualifiers.**
  - "the price in every market with that law" holds for fixed-dated contracts, which is all
    that `price_eq_of_map_observation_eq` covers.
  - "nothing is lost" needs a finite `P` (`exists_isEquivProbMeasure`).
- **Superhedging.** "implied by no arbitrage" needs at least one state (`[NeZero N]`).
- **Kelly.**
  - The fair-odds probabilities were called "unique", which is not stated.
  - The module said the state-price form is absent, but `kelly_statePrices` in the same file
    gives it.

The panel also showed that one *scope disclosure* overstated an obstruction. `Superhedging` and
two corpus scopes said the duality needs Minkowski–Weyl, which is absent from the pinned
Mathlib. It does not:
- `coherentRisk_isLUB` (`AcceptanceSet`) represents any coherent risk measure on a finite space
  with no closedness hypothesis;
- the superhedging price is coherent;
- its representing set is exactly the martingale probability vectors. Trading gains `±θ·z` are
  acceptable at zero cost, and a vector that prices them at zero is a martingale vector.

The duality is being proved on `v2/risk-convex` (backlog 1), and that branch corrects the
prose.

### Lenses: exemplar, then the next upgrade

1. **Inspired math.**
   - Exemplar: the horizon glue (`IsPricingMeasure` on `𝓕 T`, with `exists_isEquivProbMeasure`
     and `of_trim_eq`).
   - Next: the superhedging duality above, and the ES representing set stated in Mathlib's
     measure order (`Q ≤ (1−α)⁻¹ • P`), which removes the null-atom case split and extends
     beyond finite spaces.
2. **Coherence.**
   - Exemplar: `Binomial/Market` consumes `Martingale.comp`/`of_comp`, `Filtration.comp` and
     `integral_trim`.
   - Next: `portfolioPayoff`, `SuperReplicates` and their `Finset.sum_comm` swaps are
     `Matrix.vecMul` (`add_vecMul`, `smul_vecMul`, `dotProduct_vecMul`).
   - `integral_abs_sum_le_of_identDistrib` is a general `IdentDistrib` lemma living in a Risk
     file, and belongs in `Probability/`.
3. **Zero slop.**
   - Exemplar: `Superhedging`, where every lemma is used and the `sInf` junk value is documented.
   - Next:
     - `DiscreteMarket` repeats the floor-zero block in `value_forward` and
       `value_europeanCall_sub_put` (extract `discreteAssets_zero`);
     - `∑ i ∈ range (N ω), X i ω` is written ten times across `CompoundPoissonCVaR` and
       `CompoundPoissonMGF` (a shared `compoundSum`).
4. **Architecture (one trunk).**
   - Exemplar: `DiscreteMarket.toMarket` with `isPricingMeasure_toMarket_iff`, which puts the
     finite FTAP on the trunk.
   - Next:
     - `Binomial.market` builds a floor filtration by hand and repeats the `of_comp` argument.
       Generalise `toMarket` to a step and a numéraire, and make the binomial market an instance.
     - The superhedging and utility theorems never mention `Market`. Their joints are
       `M.price Q c ≤ superhedgingPrice` (risk × valuation) and "marginal utility weighted by
       `p` is a pricing measure of a finite `Market`" (choice × valuation). These are K4 and K6
       of the chain design.
5. **First principles.**
   - Exemplar: `StatePriceDensity` derives the density from Fermat on the budget set, with no
     concavity assumed.
   - Next: `kelly_statePrices` takes the Kelly first-order condition from the closed form.
     Proving `f*` is a local maximum of `portfolioUtility` for `log` (concavity) and calling
     `exists_statePrices_of_isLocalMaxOn` makes it "the log-optimal portfolio has density p/W",
     which is K5.
6. **Idiomatic register.**
   - Exemplar: the `SuperReplicates.mono/add_const/smul/add` dot-notation transport lemmas.
   - Next, the golf list from the panel:
     - `hθ ▸ hw₀.ne'` for a nested `have`;
     - `fin_cases ω <;> simp` for three duplicated blocks;
     - a redundant `ℝ` cast;
     - shadowed anonymous `have`s in `of_trim_eq`;
     - `portfolioCost` as `portfolioPayoff` of one row.
7. **Concept clarity.**
   - Exemplar: `Superhedging`'s docstring opens with its non-claims.
   - Next: the hypothesis list of the stationary-point theorems is retyped four times. An
     `IsStationary` bundle would show that the first-order condition is the only analytic
     input.
8. **Elegance.**
   - Exemplar: each coherence axiom of the superhedging price is a two-line transport through
     `sInf`.
   - Next:
     - cash invariance, homogeneity and subadditivity are one fact (`SuperReplicates` is a convex
       cone in `(Y, x, θ)`), not three `linarith` proofs;
     - in `exists_eq_smul_of_forall_cost_eq_zero`, "a functional vanishing on `ker cost` is a
       multiple of `cost`" is `LinearMap.ker_le_ker_iff`-shaped, with no `k₀`.

### Ranked backlog

1. **The superhedging duality** by `coherentRisk_isLUB`, with no Minkowski–Weyl (on
   `v2/risk-convex`). [done: `AcceptanceSet.lean`]
2. **The joints over `Market`**:
   - K4: utility state prices are a pricing measure;
   - K6: price ≤ superhedging price;
   - K5: Kelly from optimality, not from the formula.

   These are the choice workstream after #473. [done: `kelly_log_le`, `kelly_isLocalMaxOn`, `Market.IsPricingMeasure.price_pay_le_superhedgingPrice`]
3. **One discrete market.** `Binomial.market` as an instance of a stepped `toMarket`. [done: `DiscreteMarket.ofTimeChange`; `Binomial.market` an instance]
4. **`Matrix.vecMul`** for portfolio payoffs, and `compoundSum`. [#625]
5. **The golf list** of lens 6, and the `discreteAssets_zero` extraction. [done: `discreteAssets_zero`, `kellyWeights_pos`, the golf list]

## 2026-11-07 — corpus 804, modules 725 — the RiO foundations, read before they land

Scope: `feat/rio-foundations`, six foundation results, each with a seam into the contracts
layer:
- the Black–Scholes delta hedge (`DeltaHedge`, `BlackScholesHedge`, `BlackScholesSelfFinancing`);
- the SDE Picard fixed point on every horizon (`SDEExistence`, `BlackScholesSDE`);
- Girsanov for the filtration with bounded predictable `θ` (`GirsanovFiltered`,
  `BlackScholesPhysical`);
- stochastic Fubini and the HJM bundle (`StochasticFubini`, `StochasticFubiniIto`, `HJM`,
  `HJMBond`);
- the Dalang–Morton–Willinger reduction and pasting (`NoArbitrageLocal`, `DensityPasting`,
  `DalangMortonWillinger`, `DiscreteMarket`);
- the Itô product rule (`ItoProductRule`).

There are 23 new corpus entries. Three read-only reviewers split the lenses:
- the first pass with lenses 7 and 8;
- lenses 2, 3 and 6;
- lenses 1, 4 and 5.

### The standing first pass: prose against statement

Most of the new prose states its hypotheses where it should: `ConditionalOnePeriodFTAP`,
`hprice`, `T' < T`, `t ≤ H`, and "almost sure per date, not pathwise". The pass found three
patterns of overclaim.

- **Names that promise what the scope retracts.**
  - "The delta hedge is self-financing" (entry name, blueprint title, module title): the entry
    states the self-financing *equation* as an integral identity, with no strategy predicate.
  - "SDE strong solution: existence and uniqueness": the entry proves a unique fixed point of the
    Picard map in `L²`, with no continuous adapted representative.
  - "the hedge pays the call": what is proved is that the call price formula tends to the payoff.

  All are renamed to what they deliver. `DeltaHedge` loses the "self-financing strategy" tag.
- **Quantifier order.** `exists_isEMM_parity` bound the strike and the maturity before `∃ Q`,
  while its prose read "one `Q` for every strike and maturity". The Lean statement is now the
  stronger `∃ Q, IsEMM … ∧ ∀ K τ, …`, which the proof already gave, so the prose is true.
- **Dropped qualifiers.**
  - The Girsanov landmark and README wrote `B_t + ∫₀ᵗ θ` for what is an adapted modification of
    `B_t + ∫₀^{t∧T} θ`.
  - The HJM sentences omitted the deterministic time-0 curve (`hdet`).
  - `GirsanovFiltered` promised continuous paths without the continuity hypothesis.
  - `StochasticFubini` listed the Lévy integral beside the two instances that exist.
  - The DMW descriptions said "inner-product space F" without noting that the hypothesis is the
    conditional FTAP only for `F = ℝ^d`.
  - The density-pasting node omitted the adapted integrable price.

  All are restated.

**Taxonomy.** `mf-hjm-fixed-flows` was `full` while assuming `E[D(tᵢ)] = P(0,tᵢ)`, the identity
the HJM drift condition is for. Given it, the theorem is the model-agnostic zero-curve valuation.
It is now `reduced_core`, like the two entries that assume the conditional one-period FTAP.

Junk values: `HJMModel.bankAccount` and `discount` integrate the short rate `f(s,s)`, which the
bundle did not assume integrable. A non-integrable short rate made the discount factor
`exp 0 = 1`. The bundle now carries `shortRate_integrable` (design.md §2).

### Upgrades executed

- **One physical-value theorem for every contract.**
  - New: `value_physical_eq_riskNeutral`. Under the Girsanov measure of `(m − r)/σ`, any
    fixed-dated contract observed in `[0, H]` has, on the physical asset, its value on the
    risk-neutral asset of `B^θ`.
  - The call, chooser and geometric-Asian theorems were three copies of one `value_congr_ae`
    spine; they are now its instances.
  - It is the blueprint node `thm:physical-measure-pricing` and a corpus entry
    (`mf-bs-physical-contract-value`).
- **No advertised dependency that is not used.** `BlackScholesSelfFinancing` imported
  `ItoProductRule` and its docstring called the proof "the product rule". The proof is Itô's
  formula for `e^{rt}x`. The import is gone and the docstring says what the proof does.
- **The coherence findings, executed on a branch before landing:**
  - `Payoff.obsTimes` was the same recursion as the new `Payoff.obsList`, so there is one
    primitive.
  - `HasOnePeriodDensity` and `LocalEMMDensities` stated the same five per-period conditions
    twice; they now share `IsOnePeriodDensity`.
  - Predictability of time, of the Brownian path and of constants was re-derived at four sites;
    one Foundations lemma each now covers them.
  - `HJMModel.integratedRate` replaces three copies of the integrated short rate.
  - `eval_congr`'s six identical cases are one or-pattern.
  - The redundant `hρa`/`hρc` hypotheses of the product-rule additivity lemmas are gone.
  - The moved `timeMeasure_Ioc_eq_interval` is in house style.

### Ranked backlog

1. **Consumers for three foundations.** The product rule, stochastic Fubini and the
   any-horizon fixed point are each used only by their corpus entries.
   - Derive the self-financing equation from `ito_product_rule_process` with the
     finite-variation factor `e^{rt}`, which removes the second `timeCap` bookkeeping, or the
     discounted-stock representation `e^{−rt}S_t = S₀ + ∫ σ e^{−rs}S_s dB_s`.
   - `pathAssets_eq_picardSolution`: GBM is the unique Picard fixed point. Then the contract
     model is the SDE's solution, not a convention.
   - `HJMModel.expected_discount_eq_bond_zero` from the drift condition `α = σ σ*` via
     `stochFubini_ito`, which retires `hprice`. [#603, #604]
2. **`IsSelfFinancing` as a predicate.** A structure on `(Δ, ψ)`: predictable, value
   `ΔS + ψ`, and the self-financing equation. Then `europeanCall_hedge_isSelfFinancing`
   instantiates it, the hedge value equals `C(t, S_t)` as a corollary, and the physical and HJM
   seams can reuse it. Link it to `ContinuousMarket.SimpleStrategy`. [#597]
3. **`conditionalOnePeriodFTAP_of_finite_filtration`.** For `𝓕 t` generated by finitely many
   atoms of positive mass, apply `ftap_one_period_vector` per atom and paste. This makes
   `exists_isEMM_of_noArbitrage` unconditional on countable `Ω`, and gives `DiscreteMarket` an
   unconditional instance. Also connect the CRR tree as a `discreteAssets` model with its EMM,
   since the DiscreteMarket seam is the weakest of the six. [#313]
4. **The delta hedge beyond the call.**
   - `heat_solution_itoIntegral_rep`: `f(t, B_t) = f(0,0) + ∫ f_x dB` for `f_t + ½f_xx = 0`, of
     which the call hedge is an instance.
   - The put hedge by parity.
   - The identity up to `T` by localisation at `τ_n ↑ T` in place of `timeCap`. [#623]
5. **Random physical drift.** `value_europeanCall_physical` with a predictable drift `m_t`. It
   is the case the predictable-`θ` Girsanov theorem exists for and that the constant-`θ` seam
   does not exercise. It needs a `pathAssets` with drift integral. [#600]
6. **Unify the two constant-`θ` Girsanov measures.** `ZTpred` of a constant is
   `exp(−θB_T − ½θ²T)`; prove it, and `GirsanovConstantTheta` becomes an instance. [done: `ae_ZTconst_eq_wald`, `constGirsanovMeasure_eq_withDensity_wald`]
7. **Name checks for scope words.** Extend `test_prose_does_not_outrun_statement` to entry
   names: "self-financing", "strong solution", "existence and uniqueness", "replicat" beside a
   "Not proved" clause naming the same notion. [done: `test_scope_words_in_names_are_not_disclaimed`]

## 2026-11-06 — corpus 779, modules 710 — library practices (#439), read before it lands

Scope: #439, the library-practices program (`docs/specs/2026-11-05-library-practices-design.md`):
the declaration index, one ratchet, one host-side library model, one doc standard on every module,
one bibliography, `MathFin/Init.lean`, the blueprint ↔ issues link, and the debt the index found.
Three read-only reviewers: the lemmas this branch made public (lenses 2, 3, 6), the Lean structure
it changed (`IsEMM`, the twelve removed duplicates, the `pricing` set, the renames; lenses 1, 4,
5), and 85 rewritten module docstrings against their statements (lenses 7, 8 and the first pass).
Their findings were adjudicated against the code, executed, and built before the branch landed.

### The standing first pass: prose against statement

The doc standard put a `## Main results` list in every module, about 170 of them written this
session, which is a great deal of new prose to read against statements. Seven bullets said more
than the theorem: a balance equation over abstract reals read as a hazard-model theorem
(`cdsFairSpread_TV_cash_flow_balance`); a conditional-expectation identity as "is a martingale"
(`condExp_itoProcessCLM_min`); the binomial representation without its second martingale's
nondegeneracy and `0 < q < 1`; the jump-diffusion martingale criterion without `S₀ ≠ 0` and
integrable `e^J`, and its MGF without `∫ e^{θx} dν < ∞` (the junk-value case); a consistency
witness read as a nontrivial density, where it is `Q = μ`; and a one-period zero-mean identity as
a martingale. All are restated. One flagged bullet was dismissed: the Glosten–Milgrom average does
go through `integral_condExp`. Seven modules still had bare name lists under Main results (`Cox`,
`HullWhiteCalibration`, `Bootstrapping`, `CMS`, `UniswapMechanics`, `MarshallOlkin`,
`ConvexDuality`); they are bullets now, hypotheses included. Beyond the bullets:
`martingale_comp_monotone` claimed to be the sampling bridge of the forward FTAP, which uses
`IsEMM.sampled`, and the `pricing` set promised discounting and forward-price lemmas it never held.

### Upgrades executed

- **One-liners inline, upstream by name.** The index's count of Mathlib-shaped private lemmas went
  193 → 0, but the first resolution made every one public, and the coherence panel found 52 thin
  wrappers, 9 upstream copies and 4 duplicates among them. Publishing a one-liner trades a hidden
  helper for a public wrapper. 26 are gone: 23 written inline (`by positivity`, `fun_prop`,
  `rw [abs_div, abs_two]`, `.pos_part`, …), `hasDerivAt_const_mul` and
  `intervalIntegral.continuous_primitive` called by name, and `absolutelyContinuous_of_pos`
  folded into `eq_empty_of_pos_singleton`. 34 stay, each for a stated reason (a rewrite handle in
  `rw` lists, an upstream lemma outside the file's imports, an ascription longer than the lemma).
  The spec and `decl_index.mathlib_shaped_private` now name the three resolutions.
- **One `L²` increment.** `memLp_increment` (`GaussianMoments`, beside `hasLaw_increment`): for
  any two times, `B t − B s ∈ L²(μ)`. It replaces `WienerIntegralL2.memLp_increment_two` (on a
  `StepIndex`) and `PointwiseBracket.memLp_increment` (with an order hypothesis it never used).
- **The `pricing` set holds what grind can use.** `mertonTerm_parity` and `margrabe_parity` were
  tagged with no example. Pinned, both failed: each is stated as a difference (`call − put = …`),
  so grind's only pattern is that difference, which a rearranged goal never contains. Both are
  untagged, and the set's description now says what it holds (parity on the closed forms, the
  trees' risk-neutral probabilities).
- **Renames finished.** `memLp_uncurry_trim_T` → `memLp_uncurry_trimMeasure`,
  `assembly_isometry_T` → `norm_itoAssemblyHorizon` (their objects were renamed in this branch);
  `max_zero_sub_eq_self` (a Mathlib alias) → `max_zero_sub_max_neg_zero_eq_self`, the name the
  rest of the library uses.

Confirmed and fine: the one `IsEMM` over `[LinearOrder ι]` (no restated ℕ or ℝ≥0 lemma survives),
the twelve duplicates went to the copies every user imports, the `PointwiseBracket` increment
merge, and the `TwoState`/`MultiState`/`Horizon` renames.

### Ranked backlog

1. **The Brownian increment kernels at `IsFilteredPreBrownian`.** Mean zero and variance of an
   increment given `𝓕_s` are derived inline in `squareSubTime_isMartingale`, again in
   `PointwiseBracket.condExp_increment_eq_zero`/`_sq`, and a third time in
   `integral_sq_increment`. State `IsFilteredPreBrownian.condExp_increment_eq_zero` and `_sq`
   once, and make the others instances. [done: `condExp_increment_eq_zero`, `condExp_increment_sq`]
2. **The exponential survival function, once.** `expMeasure_real_Ioi` (`MarshallOlkin`),
   `expMeasure_Ioi` (`ExpMin`, its `ofReal` form) and `expClock_Ioi`/`_Iic` (`Cox`, at rate 1)
   state it three times; the survivor belongs in a module the other two import. [done: `expMeasure_real_Ioi`, `expMeasure_Iic` in `ExpMin.lean`; Cox's clocks are corollaries]
3. **The kept wrappers.** The six chain-rule shims in `WeakForwardUniqueness` are
   `HasDerivAt.cos`/`.sin` of `hasDerivAt_const_mul` plus `congr_deriv (by ring)`;
   `martingale_norm_submartingale` and `iSup_rpow_of_monotone` are BrownianMotion's
   `Martingale.submartingale_norm` and `ENNReal.rpow_iSup` once `DoobLpMaximalInequality` imports
   it; the four `Lp.const` helpers in `MartingaleRepresentation` vanish if constants are written
   `Lp.const 2 μ c`; `convexOn_inv_shift` is `convexOn_zpow (-1)` after a translation. Each needs
   Lean in the loop. [done: `hf.submartingale_norm`, `convexOn_zpow`; `iSup_rpow_of_monotone` waits on `ENNReal.rpow_iSup` upstream (#315)]
4. **`IsEMM.sampled` and `sampledFiltration` at a monotone `t : κ → ι`**, beside the already
   general `IsEMM.increment`; and the vector, general-`Ω` form of `isEMM_one_iff_onePeriod`, which
   retires the hand-built two-step filtration in `noArbitrage_of_isEMM`. [done: `sampledFiltration` over monotone times; `OnePeriodVector.isEMM_one_iff`; `OnePeriodVector.twoStep`]
5. **First principles.** `emm_unique_of_complete` uses only `IsEquivProbMeasure` of its `IsEMM`
   argument; state it there. [retired: `IsEMM` kept as the argument type, recorded in `MarketCompleteness.lean`]
6. **Names.** `OnePeriodVector.IsEMM` shadows the unified `IsEMM` inside its namespace; the
   `Horizon` suffix next to unsuffixed `trimMeasure`/`itoIsometry` hides which objects are the
   horizon ones; `band_overlap_real`, `min_gt_iInter` and `upperPartialMoment_sub` say nothing
   about their statements; the MatrixSignature `toQuadraticForm'` lemmas are upstream candidates
   that will collide when Mathlib adds them. [done: five renames (`OnePeriodVector.IsCentringMeasure`, …)]
7. **Merton and Margrabe parity in price form.** `bsP_eq_bsV` states the put as a function of the
   call, which gives grind a pattern; restate `mertonTerm_parity` and `margrabe_parity` the same
   way and tag them, with a pinned example each. [done: `mertonTerm_parity`, `margrabe_parity` in price form in the `pricing` grind set, pinned]
8. **The nine heartbeat bumps** (89 to 614 lines each): one lemma per idea, with Lean in the loop. [done: all nine `maxHeartbeats` bumps gone (ratchet 0)]

## 2026-11-05 — corpus 779, modules 709 — the backlog closed on main, read before it lands

Scope: #418, the CDS half of #367 and the backlogs of the two 2026-11-04 entries, in four areas
(pricing and FTAP, fixed income, the Itô stack, risk and the American put) worked in parallel and
merged into one tree. Two read-only reviewers read the merged diff; their findings were executed
before it reached main, each change built, the final no-argument build and lint green.

### The standing first pass: prose against statement

A new corpus description cited `mf-ftap-discrete-complete` (existence of an EMM) as the discrete
instance of "replication pins the pricing measure", whose instance is `mf-ftap-two-discrete`; the
Brownian half named no entry. The tree-Snell entry called the general envelope "the smallest
supermartingale above the payoff", which the Lean proves only at the exercise times and the horizon.
The CDS protection contract was "the contract whose value is `Cox.protectionLeg`", true under the
Cox default time at a flat rate; the general value is an identity of Bochner integrals, which now says
both sides are `0` off integrability. In the Itô stack, ten docstrings still named the threaded
hypotheses the bundle replaced (`hMeq`, `hMadap`) or narrated stage layouts that had moved, and one
"stated once" was false (a third `lp_two_norm_sq` sat in `WienerIntegralL2`). All restated; three
bridges rows had their new sentences in the status column (and one an unescaped `|` that split the
table since 2026-11-04), repaired.

### Upgrades executed

- **Replication pins the measure, once.** `ReplicationPricing.measure_eq_of_replicates`: two
  gains-neutral measures agree on every event whose indicator is replicated. The finite market's
  `IsEMM.measure_eq_of_isCompleteMarket` and the Brownian `measure_eq_of_pricesGainsAtZero` are its
  instances (2026-11-04 backlog 7), and the private copies in `MarketCompleteness` are gone.
- **The hedge is priced by the contract.** `exists_hedge_eq_value`: in the complete tree the capital
  of the replication of a European contract is its `Contract.value` (lens 1 of 2026-11-04).
- **The tree's Snell envelope is a Mathlib `Supermartingale`**, frozen at the horizon (lens 2).
- **A payment at a random time.** `Contract.payAtHit` pays at Mathlib's `hittingAfter` on the
  observed path, so CDS protection is a contract paying at default: worth `(1 − R)·𝔼[D(τ)1{τ ≤ T}]`,
  `Cox.protectionLeg` under the Cox time, the limit of the grid legs (#367). `Contract.FixedDated`
  carries the one restriction a random date brings: integrability is proved for fixed-date contracts.
- **The forward measure in Foundations**, the Wiener forward-measure law beside the Wiener integral,
  so the GSR bond price no longer imports a timing-adjustment file; the GSR put at `σ₁ = σ₂` is the
  Vasicek put (`valueDisc_bondPut_gsr_self`).
- **The drift stack's hypotheses as two structures.** `IsAdaptedIntegrand` (δ adapted, continuous,
  bounded) and `IsAdaptedItoDrift` extending it with the version `M`, with a named integrand; five
  arguments threaded through about 25 theorems and their callers become one. `clm_band_energy` sits
  beside `itoProcessCLM_norm_sq` and is Pythagoras for the martingale; the two-band split is one
  `setIntegral_Ioc_prod_add`; `lp_two_norm_sq` is stated once; `stepSum_pow4_le` is its own module.
- **Risk.** Covariance Cauchy–Schwarz from the library's Hölder lemma, in Foundations; Gaussian VaR
  subadditivity a corollary, a third discriminant derivation deleted. `DiscreteVaR` takes a
  `StdSimplex`, built with a new `StdSimplex.prod` (absent from Mathlib, an upstream candidate).

Closed as already done, the boxes stale: the freeze lemma, `SimpleStrategy.toDiscrete`,
`bond_mul_capletPayoff`, `SwapModel` through `HasBondPrice`, the CDS mesh limit,
`martingale_iff_setIntegral_eq` at a σ-finite filtration (Mathlib still has only the ℕ-indexed form).
Declined with reason: the `itoProcessCLM` density proofs (the engine's own is irreducible, the
corollary already one line); a C² preamble bundle (its files carry different hypothesis subsets);
the classical track's `Coe` (`Tangency` needs it) and canonical restatements (inlining them
re-threads the parameter list).

### Ranked backlog

1. `stepSum_pow4_le`: 500 lines at `maxHeartbeats 1600000`, now in its own module but still one
   proof; one lemma per idea (the Young dominations as a Hölder `MemLp.integrable_mul` step, `hY4mem`)
   should drop the heartbeat bump. [done: `stepSum_pow4_le` split into one lemma per idea]
2. The CDS premium leg as a contract: the tower has no continuous payment stream. [done: `Credit.lean`]
3. `snellAux_supermartingale`'s pathwise clause, kept because `bermudanPrice_snell_minimal` and a
   benchmark state pathwise hypotheses; restate them a.e. and drop it. [#631]
4. `Probability/Analysis/FiniteMeasureCauchySchwarz` now also holds covariance lemmas under
   `IsProbabilityMeasure`; `StdSimplex.prod` and `lp_two_norm_sq` are upstream candidates. [#315]

## 2026-11-04 — corpus 773, modules 703 — the pin bump (BrownianMotion 497e5e2, Mathlib e91b128), read before it lands

Scope: the port to Lean v4.35.0, Mathlib e91b128 and BrownianMotion 497e5e2. One read-only
reviewer read the whole diff against the new upstream API; nothing blocked. Its findings were
executed before the push, each change built, the final no-argument build green.

### Upgrades executed

- **Upstream absorbs the library's copies.** `HasLaw.integrable`, `.memLp` and
  `.integrable_fun_comp` replace five Gaussian, Student-t and Rademacher integrability lemmas and the
  private map-form `integrable_exp_mul_of_map_eq_gaussianReal`; `isLocalMartingale_congr_ae` replaces
  the American put's own path-congruence lemma; `List.signVariations` replaces `signVariationsList`;
  the upstream instance replaces `isProbabilityMeasure_map_const_mul`; `gaussianReal_const_mul` and
  `gaussianReal_map_neg` replace hand-built scalings in `BernoulliMixture` and `BivariateNormalCDF`.
- **The predictable-`L²`-is-product-`L²` block, once** (2026-11-04 wave backlog, item 6). Eleven
  hand-rolled `eLpNorm_trim` rewrites are Mathlib's `memLp_of_memLp_trim`; the six `Lp` cases are one
  `ItoIntegralCLM.memLp_prod_of_lp`, and `PointwiseBracket`'s private copy is gone.
- **Probability vectors, one spelling.** The convex-separation roots take "no nonnegative `v` with
  `∑ v = 1` lies in `C`", so FTAP I's two proofs lose their `generalize` ritual; `Convexity.StdSimplex`
  stays where a statement ranges over the simplex (`representingSet_worstCase`).
- **Indistinguishability stated as such.** `brownianInteriorRule_ito_representation` concludes `≡ᵐ` in
  the orientation its caller needs, and the manual flips in `StochasticIntegralCharacterisation`
  are `.symm`.

### Ranked backlog

1. `DiscreteVaR`: bundle the probability vector so `hq₀ hq₁` stop being threaded. Skipped in the
   port: `StdSimplex` has no product constructor for `jointQ`, and `PMF` would put every explicit
   cdf lemma behind `ENNReal.toReal`. The right move is probably a small product lemma for
   `StdSimplex`, upstreamable. [done: `DiscreteVaR.lean`]
2. `MarkovPathMeasure` keeps `unfold; infer_instance`, because `inferInstanceAs` times out in `whnf`
   there. The definition wants an `instance` lemma of its own, as `referenceIntensity` now has. [done: `instance : IsProbabilityMeasure`]

## 2026-11-04 — corpus 773, modules 703 — the backlog wave, read before it lands

Scope: the four maintainer branches that close the 2026-10-31 backlog, merged with the five
contributor PRs into one integration branch so the corpus is swept once: `feat/snell-ftap2` (one
Snell envelope, FTAP II for the finite market and the tree), `feat/aput-coherence` (the American-put
grid and sampling layer), `feat/ito-stack-c2` (the 4000-line `ItoFormulaAdaptedDrift` split by stage,
the Itô-isometry files on one kernel, the American-put Itô chain at C²) and `feat/gsr-bond-put` (#367's
GSR bond put as a contract value). Three read-only reviewers, one per area; their findings were
executed before the merge, not backlogged, by two fixers and the maintainer, each change built.

### The standing first pass: prose against statement

The overclaims were of two kinds. Dropped hypotheses: FTAP II stated as "complete iff the EMM is
unique" without `𝓕 T = ⊤`, which the completeness-to-uniqueness direction needs; the tree's Snell
envelope "the discounted Bermudan price at every time" for a statement at `k ≤ N`, almost surely; the
README's FTAP bullet without its hypotheses; "and both hold" attached to an iff it does not belong to.
Prose that outlived a refactor: the split Itô modules kept the monolith's stage headers, each
narrating an assembly that now lives elsewhere (`ItoDriftMartingaleKill` described the whole proof
and proved one lemma); "the one envelope of the library" while the tree's `snell` keeps its own
recursion, tied to the general envelope only almost surely; a bridges row naming the deleted
`FiniteBellman`; a roadmap naming a branch and calling CMS "next" after #419. All restated to what is
proved; `aeStoppingValue` (a bare `sSup`) gained the junk-value sentence `stoppingValue` carries.

### Upgrades executed

- **Duplicates of Mathlib and of the library, deleted.** In the Itô stack:
  `integral_abs_mul_le_L2L2` was `integral_abs_mul_le_sqrt_mul_sqrt`; `pow3_add_le` was `add_pow_le`;
  the private `1/(n+1)` null sequence was `tendsto_one_div_add_atTop_nhds_zero_nat`; the hand-rolled
  `L²` triangle inequalities and `sqIntegral_of_Lp` went to the `Lp` norm; `continuous_of_dominated`,
  `Even.pow_abs`, `sq_le_sq'`, `Set.Disjoint.set_prod_left` replace their re-proofs; the
  independence step "compose with a power, integrate the product" is one `IndepFun.integral_mul_comp`,
  used by the moment bounds and the quadratic-variation and Poisson isometry files;
  `expectation_pathIntegral_eq` is stated almost surely, absorbing its `_of_ae` twin.
- **A module that was a corollary, dissolved.** `ItoDriftMartingaleKill` proved the martingale
  congruence three times; the hypothesised `M` is now a Mathlib `Martingale` once (`martingale_M`),
  and the kill lemma is `integral_inner_sub_eq_zero` at `F = ℝ`.
- **The Gaussian bond put, once.** `valueDisc_bondPut_wiener` carries the plumbing for any
  integrated short rate in Wiener representation `R T = M T + c T·∫ g_T dB` (integrable discount
  factor, forward measure a probability measure, the put by `valueDisc_bondPut_gaussian`); the
  Hull–White and GSR puts, which repeated 25 lines of it, are now its instances, and Vasicek is
  Hull–White at constant forcing. `vasicekBondB_pos` replaces two inline proofs. The Hull–White caplet
  gets the corpus entry its Vasicek and GSR siblings had.
- **Snell and FTAP.** The tree's Snell envelope agrees with the general one
  (`snell_ae_eq_snellEnvelope`, now a corpus entry and a bridges row); the Doob decomposition of the
  envelope moves to `Probability/Discrete/SnellDoobDecomposition` in namespace `MathFin` (it never needed the
  American put); the `*_bellman` lemma names follow the object they are about (`snellEnvelope`);
  FTAP II's 45-line `by_contra` ladder is two lemmas in `ConvexSeparation` (a nonzero annihilator of a
  proper subspace, on Mathlib's `Submodule.exists_le_ker_of_lt_top`; a positive perturbation); one
  `BinomialNoArb.exists_nnreal_crrUpProb` in `Models/Binomial/Model` replaces a repeated block; `gridTime_mono`
  replaces three cast inequalities; implicit `hq` arguments that every caller named became explicit.

### Lens gradients

1. Inspired math. Exemplar: `isCompleteMarket_of_unique`. Next: `isCompleteMarket_horizonSpot` names no
   hedge; tie its `(x, φ)` to `pathPV_eq_value_add_gains`, so `x` is a `Contract.value`.
2. Coherence. Exemplar: `snell_ae_eq_snellEnvelope`. Next: the tree's `snell` as a Mathlib
   `Supermartingale` under `coinFlipMeasure`, dropping its pathwise clause where a.e. suffices.
4. Architecture. Exemplar: `valueDisc_bondPut_wiener`. Next: `stepSum_pow4_le` (500 lines, run at
   `maxHeartbeats 1600000`) as its own module, "the fourth moment of a bounded adapted Brownian sum".
6. Idiomatic register. Exemplar: the stage modules without their `omit` lists. Next: one
   `IsAdaptedItoDrift` bundle for the seven hypotheses every drift-stack lemma re-threads.
8. Beauty. Exemplar: the kill lemma as a one-line corollary. Next: the GSR put at `σ₁ = σ₂` is the
   Vasicek put (`gsrShortRateV_self`), stated and proved as such.

### Ranked backlog

1. The CDS half of #367: a pay-at-a-stopping-time combinator and the mesh limit of the grid legs. [done: `Core.lean`]
2. `isCompleteMarket_horizonSpot`'s hedge as a contract value (lens 1). [done: `BinomialCompleteMarket.lean`]
3. `stepSum_pow4_le` in its own module; the `IsAdaptedItoDrift` bundle (lenses 4, 6). [done: `ItoStepSumFourthMoment.lean`]
4. `hasLaw_forwardMeasure_wienerIntegralLp` beside the Wiener integral, so `GSRBondPriceAt` stops
   importing a timing-adjustment file for a Wiener fact; the GSR–Vasicek bridge (lens 8). [done: `WienerIntegralForwardMeasure.lean`]
5. `lp_two_norm_sq` stated twice (`PoissonCompensatedIntegralOperator`, `ItoIntegralL2`); the band
   split argument still repeated between `ItoDriftIncrementEnergy` and `ItoDriftWeightedIsometry`. [done: `LpMulIsometry.lean`]
6. The predictable-`L²`-is-product-`L²` block, four times across the Girsanov and drift-process files
   (found by the pin-bump port). [done: `ItoIntegralCLM.memLp_prod_of_lp`]
7. Unjoined twins: `measure_eq_of_pricesGainsAtZero` (Brownian market) and
   `measureReal_eq_of_replicates` (finite market) are one argument without a theorem linking them.

Closed from earlier backlogs: one Snell envelope (2026-10-31, item 2); FTAP II for the tree (item 7);
the split of `ItoFormulaAdaptedDrift` (item 8); the C³ chain at C² (item 4); #423's two squeeze
scaffolds as one lemma (2026-11-04, item 4). [done: `ReplicationPricing.lean`]

## 2026-11-04 — corpus 756, modules 687 — five contributor PRs, read at the raised merge bar

Scope: Yang Ye's five open PRs (#325 Haug barriers, #423 Vasicek κ → 0, #427 American exercise
approximations at their degenerate boundary, #428 removable singularities in Heston and SABR, #429
weak uniqueness for the constant-coefficient forward equation), read by three independent reviewers
and then by the maintainer. The bar since v1.8.0 is coherence, integration and elegance, not only
honest prose: a contribution consumes the objects the library already has, connects to them through
a proved theorem (an instrument with a price is a `Contract` whose `value` is that price), and leaves
no parallel scaffolding behind. Each PR carried a self-review entry written to clear the cadence
gate; those are replaced by this one.

### The standing first pass: prose against statement

Every PR had sentences stronger than its Lean, all in the same direction: a transcribed closed form
described as a price or as "the standard" object. #325: the binary vanilla leg called "a genuine
price" by a theorem that only multiplied `bboB1_eq_Phi_bsd2` by `e^{−rT}`; "the closed-form instance
of `knockIn_add_knockOut_eq_vanilla`" for an identity not derived from it; "the standard down-and-out
closed form" for an expression with no Lean name. #423: the κ → 0 limit's description named the
driftless model the separate cross-check entry identifies. #427: a hypothesis said to "fail" for puts
where Lean proves only that the r = 0 equation has no positive root; "divides by zero" and "jointly
necessary" asserted without proof. #428: integral identities stated for closed forms that never
mention an integral; a Riccati-profile limit described as the Heston expectation. #429: the same
hypothesis-difference sentence repeated in six places.

### Upgrades executed

- **#325, integration through the contracts tower.** `value_digitalCall_eq_bboB1`: the Black–Scholes
  value of `Contracts.digitalCall K T` is the binary parity's vanilla leg `e^{−rT}·B₁`, through
  `Contracts.BlackScholes.value_digitalCall`; it replaces the restating theorem. `ptDownOutCall`
  names the full-life down-and-out closed form, so both partial-time theorems state against one
  object instead of a four-line expression written four times; `e₁`/`e₂` are `bsd1`/`bsd2`. Prose
  says "counterpart", not "instance", and the README's limitation paragraph shrank to what is proved.
- The other four PRs get their reviewers' blocking and coherence findings in their own maintainer
  commits before merge: #428 drops `integral_vasicekDeterministic` and its entry for
  `HullWhiteCalibration.integratedMean_const`; #427 consumes `continuous_gaussianPDFReal` instead of
  five inline re-proofs and drops its release-metadata edits; #429 replaces `IsWeakForwardFlow` and
  the inline `hgate` block of `gyongy_mimicry_gated` by one predicate, so the Gyöngy theorem consumes
  what the uniqueness theorem is about, and the module is renamed for what it proves.

### Lens gradients

2. Coherence. Exemplar: #428's Heston limit, which writes `hestonA` as an integral through
   `hasDerivAt_hestonA` and avoids the 2κθ/ξ² cancellation entirely. Next: the reflection factor
   `(H/S)^{2μ}` is defined twice (`bboHS2mu`, `ptHSmu`) and once more implicitly in Heynen–Kat.
4. Architecture. Exemplar after the rework: Gyöngy consuming the weak-forward predicate. Next: a
   non-vacuity witness — the Gaussian flow `s ↦ N(bs, vs)` satisfies the predicate — which is the
   bridge from the Itô side.
8. Beauty. Exemplar: #423's `abs_vasicekBondV_sub_le`. Next: #429's cos/sin Volterra pair is the real
   and imaginary part of one complex linear ODE; solving it identifies the flow, `ρ_s = ρ_0 ∗ N(bs, vs)`,
   a stronger theorem with a shorter proof.

### Ranked backlog

1. The barriers as contracts: a payoff on a path event, so the transcribed knock-out closed forms can
   be stated as values once the reflection principle is derived rather than assumed. [#52]
2. #429's flow identification through one complex ODE (lens 8 above). [#613]
3. One reflection factor `(H/S)^{2μ}` for the binary, partial-time and Heynen–Kat barriers. [done: `barrierReflection` (`BarrierReflection.lean`)]
4. #423's two squeeze scaffolds as one lemma ("`|f κ − L| ≤ C|κ|` near 0⁺ gives the limit"). [done: `tendsto_nhdsGT_zero_of_abs_sub_le`]

## 2026-10-31 — corpus 742, modules 678 — elegance: does each headline proof read as its argument

Scope: lens 8 alone, at the maintainer's bar ("mathematical highest quality … and beauty"), over the
headline theorems of the coherence wave (#370–#411), plus the Jamshidian/Hull–White work (#367) this
entry ships with. The maintainer's reading took five proofs (`value_eq_of_attained`, the classical
supermartingale, `condExp_exp_wienerIntegralLp`, `IsEquivProbMeasure`,
`binomial_martingale_representation`); three read-only reviewers took the rest (risk measures and the
American put; pricing and the FTAP; stochastic calculus), each theorem judged *exemplary*, *sound but
obscured* or *wrong shape*, with every proposed rewrite adjudicated before it was accepted.

### Upgrades executed

- **Jamshidian as one Gaussian step.** `HasBondPrice.valueDisc_bondPut_gaussian`: under the
  T₀-forward measure a bond `a·e^{−βr}` with `r` Gaussian is lognormal, the put is a Black put, and
  the mean of the lognormal is `P(0,T₁)/P(0,T₀)` by the tower property
  (`HasBondPrice.integral_bond_forward`), with no algebra on the affine coefficients. Hull–White and
  Vasicek puts and caplets are instances; Vasicek is Hull–White at constant forcing.
- **One bond-price-at-t argument.** `condExp_exp_neg_integratedRate` is the lifted body of
  `vasicekBondPrice_condExp`; its only model input is the identity between the deterministic parts,
  so the Hull–White price is a three-line instance (`HullWhite.integratedMean_sub`).
- `HasBondPrice` factored out of `BondModel`: the bond-price facts, without the forward rate, are all
  the put needs.

### The standing first pass: prose against statement

The five new entries were read against their Lean: each says the underlying is hypothesised to be the
bond price a.s., the put pays at T₀, and the caplet entries say they are not Black-76 caplets (the
Vasicek forward rate is a shifted lognormal, a remark, not a theorem). No overstatement found.

### Lens gradients

8. Beauty, the panel's verdicts. Exemplary, leave them: `ftap_discrete`,
   `noArbitrage_horizonSpot_iff`, `bermudanPrice` and `bermudanCallPrice_eq_binomialPrice`, the CDS
   and cap values, `value_chooser` and parity, `itoIntegralCLM := itoIntegralL2 ∘ bandExtend` with
   its cross-horizon consistency, the adapted Girsanov proof (12 lines, one idea per transport lemma),
   and the proof of `martingale_of_setIntegral_eq`. Sound but obscured: Lévy's characterization (the
   stopped pair spelled out ~25 times, one localisation recipe three times), the local Itô formula (a
   9-hypothesis preamble twice, path continuity re-proved), the Itô process (`itoProcessCLM` is `rfl`
   to the infinite-horizon process defined after it, which re-proves its four properties), and in
   pricing the freeze-at-T step inlined in both FTAP directions, the `q`/`hq1`/`hqcrr` plumbing, the
   caplet identity buried in its proof. Rejected as not buying clarity: a second coherence structure
   (the #384 decision), an abstract Markov predicate, an `exerciseStep` abbreviation, and a new
   `IsBrownianOn` beside BrownianMotion's `IsPreBrownianReal` / `IsFilteredPreBrownian`.

### Ranked backlog

1. Invert the Itô process architecture: infinite-horizon engine first,
   `itoProcessCLM := itoProcessL2Inf.comp (bandExtend T)`, the terminal identities from
   F_T-measurability; two of three density proofs go (in flight, `polish/stochastic-elegance`). [done: `ItoIntegralProcessGeneral.lean`]
2. `IsLocalMartingale.martingale_stoppedProcess_of_bound` and `.exists_martingale_eqOn` lifted; the
   local Itô formula a corollary; stopped-process lemmas out of `LevyCharacterization` (in flight). [done: `BoundedLocalMartingale.lean`]
3. The freeze lemma for both FTAP directions; `SimpleStrategy.toDiscrete`, so
   `isEMM_noArbitrageSimple` applies the discrete theorem. [done: `ContinuousMarket.lean`]
4. `bond_mul_capletPayoff`, so the caplet is tower + identity; `integral_discount_mul_eq_forward`
   replacing the inline forward-measure step in `Caplet.lean`. [done: `Caplet.lean`]
5. `crrUpProbNN : ℝ≥0`; `martingale_iff_setIntegral_eq` at `[SigmaFiniteFiltration μ 𝒢]`. [done: `MartingaleSetIntegral.lean`]
6. The Girsanov conclusions through `IsFilteredPreBrownian`; VaR subadditivity from lifted
   `covariance_le_sqrt_variance_mul` / `sqrt_variance_add_le`. [done: `FiniteMeasureCauchySchwarz.lean`]
7. GSR (two-piece volatility): its own `kernelRestrict` identity before `condExp_exp_neg_integratedRate`
   applies; `bondPrice_vasicek` from `bondPrice_hullWhite`. [done: `GSRBondPriceAt.lean`]

### Evidence

Reviewer claims about Mathlib/BrownianMotion checked against the pinned sources: Mathlib has only
`martingale_of_setIntegral_eq_succ` (ℕ-indexed), so the general lemma stays; BrownianMotion has
`IsFilteredPreBrownian` (`Gaussian/BrownianMotion.lean:284`), so no parallel Brownian predicate.
Jamshidian branch: ledger sweep green on all 12 shards, fresh 742/742.

## 2026-10-31 — corpus 725, modules 669 — the coherence wave, read again after it landed

Scope: everything the coherence audit (#357–#368) changed, #370–#404: about 250 files, 60 parallel
developments folded into instances. The question was the maintainer's: "we might have broken values in
this big refactor". Collapsing a proof into an instance can quietly add a hypothesis, weaken a
conclusion, leave prose describing the old theorem, or swap a conceptual argument for one that merely
compiles, and most of these proofs were written by agents and checked only by CI. Four read-only
reviewers split the tree (stochastic foundations; the American put; binomial, contracts, fixed income
and Black–Scholes pricing; risk measures with a corpus-wide prose pass over the 72 entries whose text or
code changed), each diffing statements at `a944c6c` against main.

### Upgrades executed

- **Nothing was weakened that mattered, and the losses that did occur are restored.** Every changed
  public statement was diffed. Two lost generality: `isCoherentRiskMeasure_neg_iff` required full support
  in both directions where only the converse uses it, and the Gaussian ES/CVaR lemmas assumed positive
  variances. #402 splits the first (`IsCoherentRiskMeasure.positions_of_neg`, any finite measure) and
  drops the second (a Gaussian of variance zero is a.s. constant). Many statements got stronger in the
  wave: Itô unrestricted from C³ to C^{1,2}, Lévy's characterization from `reduced_core` to `full`,
  `emm_implies_no_arbitrage` F-valued over a horizon, `varianceSwap_fairStrike` as the integral of the sum.
- **One verification theorem for the American put** (#404). `PutEnvelope` (#400) and `PutWaiting` (the
  price dominates its own Gaussian evolution) are the two facts both the classical and the actual track
  produce, and the supermartingale is proved once from them; the PDE and dynamic programming are its two
  suppliers. `value_eq_of_attained` states the two halves of "the price is the value" once: the
  supermartingale bounds every rule, and a rule attaining `∫ U 0` is optimal. The classical theorems are
  instances. The actual track is the dual rather than an instance: given a supermartingale and a contact
  rule, attaining the initial value and the contact-stopped process being a martingale are equivalent,
  and the classical track proves one direction while the actual track proves the other. That equivalence
  is the mathematics the two tracks were circling.
- **`IsEquivProbMeasure`** (#403): the probability-plus-mutual-absolute-continuity condition was a field
  prefix of three `IsEMM` structures under two naming schemes and an anonymous conjunction returned by
  three theorems named `…_isEquivProbMeasure`. One structure now, extended by all three.
- **One set-integral martingale lemma** (`MeasureTheory.martingale_of_setIntegral_eq`, E-valued, any
  preorder index) and the one-step martingale-transform lemmas once over any index.
- **One SVI derivative chain** from `HasDerivAt (variance p) (slope p k) k`, its five `sigmaZero_` twins
  deleted; `bermudanCallPrice_eq_binomialPrice` for every exercise set, the American call its `univ` case.
- **Twins removed**: `measurable_eval_natFiltration` (Mathlib's `Filtration.stronglyAdapted_natural`),
  `multi_period_FTAP_marginals`, `stockNumeraireMeasure`, `ContinuousMarket.increment_*`.

### The standing first pass: prose against statement

#401 fixed what the pass found. Six `mf-gaussian-*` entries described `ring`/`linarith` identities on
real parameters as satisfying the coherent-risk axioms; they now say what they are, and the two
"subadditive" entries are named for the closed form. Stale scopes: `sc-thm-7.1.1` (C³, mollification),
`mart-thm-2.6.7`, a Merton entry citing an entry the wave deleted, the CDS grid, `mf-american-ge-european`
(its `BinomialNoArb`). The README, `architecture.md`, `mathematical-architecture.md` and `AxiomAudit.lean`
still said C³ and "Lévy reduced". Junk values now disclosed: `forwardMeasure` (`∫ 1/B` is 0 off
integrability; its docstring also claimed equivalence to `Q`, which it does not prove), `Payoff.rpow` at
a negative base, `stoppingValue` on an empty or unbounded class. `ItoFormulaUnrestricted.lean` held the
cutoff, not the formula; it is `ItoFormulaCutoff.lean`.

### Lens gradients

1. Inspired math: exemplar `value_eq_of_attained` and the attained ⇔ martingale duality, now one
   theorem (`expectedReward_eq_initial_iff_stopped_martingale`, executed after this review).
2. Coherence: exemplar `IsEquivProbMeasure` extended by every `IsEMM`; next, the binomial `snell` and
   `finiteBellman` are two unconnected Snell envelopes — one in `Foundations/`, the other its instance.
3. Zero slop: exemplar `classicalCandidate_norm_le` replacing a six-line block at nine sites; next, the
   C³ chain under `planeGenerator_eq_partials` (now C²) carried down to C².
4. Architecture: exemplar `PutEnvelope` + `PutWaiting` as the interface between the PDE and the stopping
   problem; next, three sampled grid filtrations as views of one sample-along-a-schedule construction.
5. First principles: exemplar `positions_of_neg` for any finite measure; next, `stockNumeraire_exercise_probability`
   as a value of `numeraireMeasure`, not an integral against its density.
6. Idiomatic register: exemplar the explicit `𝓕 P` in `IsEMM`/`NoArbitrageSimple` (40 named-argument
   sites gone); next, the 124 `convert!` in `AmericanPut/`.
7. Concept clarity: exemplar the six parameter-identity entries saying what they are; next, corpus
   entries for `valueAtRisk_of_hasGaussianLaw` / `expectedShortfall_of_hasGaussianLaw`, cited only in
   scope strings.
8. Beauty: exemplar the American call as the `E = univ` case of a statement for every exercise set;
   next, CDS mesh convergence, so the grid legs converge to `Cox.cdsLosses` and the last grid/continuous
   twin pair is one object.

### Ranked backlog

1. The attained ⇔ martingale equivalence as one theorem (American put), and `aeAmericanPutValue` through
   `stoppingValue`. [done: `OptimalStoppedMartingale.lean`]
2. `snell` and `finiteBellman` as one Snell envelope in `Foundations/`. [done: `SnellEnvelope.lean`]
3. CDS: pay-at-a-stopping-time combinator and mesh convergence of the grid legs. [done: `DefaultTimeMesh.lean`]
4. The C³ chain under `planeGenerator_eq_partials` at C²; the explicit canonical parameters left in
   `ActualSmoothFit` and `CanonicalPrice`. [#621]
5. One sampled-filtration construction; `GridSampling`'s dominated-convergence block from
   `OrderedSampling`; `rounded_time_stopping` from `toGridIndexRule`/`toPhysicalRule`. [done: `GridSampling.lean`]
6. Discrete `IsEMM` F-valued, so `isEMM_noArbitrageSimple` is `.sampled.noArbitrage`; Brownian and
   Poisson isometry kernels unified; the Wiener integral a corollary rather than a construction. [done: `WienerIntegralIto.lean`]
7. FTAP II for the tree, after `IsEMM.eq_horizonMeasure`. [done: `MultiPeriodFTAP.lean`]
8. Split the 5000-line `ItoFormulaAdaptedDrift.lean`. [done: #416]

### Evidence

Panel claims adjudicated against `git grep` before acting: `bermudan_sandwich`, called dead, is cited by
`benchmarks/binomial.json` and stays; "eight inlined set-integral martingale proofs" were mostly
single-pair `condExp` identities, not martingale structures, so the lemma lands at three sites, not
eight; the inflation `hP` the wave added ties `forwardMeasure`'s normaliser to the bond price and is
correct; `lowerExpectedShortfall` stays Fissler–Ziegel's definition, since the reflection identity needs
a finite mean. A coercion from the solution structures to `PutEnvelope p` cannot exist (the target does
not determine `k` and `b`). Every branch: ledger fresh 725/725, sweep and build green before merge.

## 2026-10-29 — corpus 713, modules 656 — stochastic discount factors, and bonds in the Gaussian short-rate models

Scope: the rates tower's first step into contracts, after #287. Four entries were added to `contracts.json` (all `full`); corpus 709 → 713. One module was added: `Models/Rates/ShortRate.lean`.

### Upgrades executed

- **The stochastic discount factor generalises `value`, definitionally.** `Contract.valueDisc` discounts each outcome by its own path `t ↦ D t ω`. The deterministic `value` is the constant case by `rfl` (`valueDisc_const`), so no existing theorem is restated.
- **One model-free theorem, three instances.** A fixed schedule sees a stochastic `D` only through its zero curve `𝔼[D t]` (`valueDisc_fixedFlows_eq_value`). Vasicek, Hull–White and GSR are one-line instances that consume the bond prices in `FixedIncome/`.
- **Integrability is not a hypothesis of the instances.** It follows from the bond price being nonzero (`Integrable.of_integral_ne_zero`), so the model theorems carry only their models' assumptions.

### The standing first pass: prose against statement

- The README sentence first stated the zero-curve theorem for `D = e^{−∫r}` with no integrability hypothesis. The theorem is for any `D` that is integrable at the payment dates, and the README now says so. The bond instances name `e^{−∫r}`.
- One `formalization_scope` credited another module with deriving the integrated Vasicek rate from the SDE. It now says only what this entry uses: the Wiener representation.
- Every instance names the measure as the pricing measure with no change of measure, and GSR restricts to dates after the volatility switch, as `gsrBondPrice_eq` does.

### Lens gradients

- **Inspired math.** Next: a floating leg under a stochastic `D`, the floating rate observed at the reset date. Valuing it needs `P(t, T)` at `t > 0` for these models, which the library does not have: the conditional Laplace transform of the integrated rate.
- **Concept clarity.** Next: the par swap rate as a forward swap rate under the annuity numéraire, once the floating leg exists.

### Ranked backlog

1. `P(t, T)` for the Gaussian short-rate models, as a conditional expectation, and the floating leg on it. [done: `VasicekBond.lean`]
2. The binomial forward as an instance of `value_forward_of_martingale`. [done: `value_forward_of_martingale`]
3. Lévy's characterization (#179), blocked on BM's Doob–Meyer. [done: `full`]

### Evidence

The module and the four snippets pass in the daemon as combined files. `AxiomAuditGen` is regenerated, and `formalization.yaml` is fresh. The ledger rows are verified on GitHub runners, and the rows that only one side of the merge changed are restored by input hash. The full build is CI's.

## 2026-10-29 — corpus 708, modules 655 — the Itô integral as a local martingale, Itô's formula as an identity of processes

Scope: the first two stochastic-calculus items of #346. Three entries were added to `stochastic_calculus.json` (all `full`); corpus 705 → 708. Four modules were added: `ItoIntegralLocalisedLocalMartingale`, `ItoIntegralPredictableRiemann`, `ItoIntegralLocalisedPredictable` and `ItoFormulaAdaptedProcess`, all in `Foundations/`.

### Upgrades executed

- **Degenne's local martingale, not a local definition.** The headline is `IsLocalMartingale` from BrownianMotion, for the null-augmented Brownian filtration (`augFiltration`), which its càdlàg-on-every-path requirement forces. The localizing sequence is the exit times of the clipped integrand, and each stopped process is a `Martingale` by BM's `stoppedProcess_indicator`. BM's Doob–Meyer, `sorry` at the pin, is not on the path.
- **`ExitTime` generalised, not copied.** The exit-time lemmas now take a measurable process instead of the one they were written for (`isStoppingTime_exitTime_of_measurable`, `isLocalizingSequence_exitTime_of_measurable`), and `ItoFormulaUnrestrictedLocMart` consumes them instead of keeping its own copies.
- **Itô's formula is now about processes.** The fixed-time limits in probability (`ito_formula_adapted_unbounded_le`) and the Riemann–Stieltjes convergence of the predictable integral are glued at every `t` by `ae_forall_eq_of_continuousOn`. The `C²` case is the `f_t = 0` instance, not a separate proof.

### The standing first pass: prose against statement

- Every description says the filtration is the natural, uncompleted one for the hypotheses and the null-augmented one for the local-martingale conclusion; the statements take `natFiltration` and conclude for `augFiltration`.
- "Up to indistinguishability" is what the statements give: an `∃ X` agreeing with the integral almost surely at every `t ∈ [0, T]` at once, not the integral itself.
- The README limitation that said Itô's formula for an Itô process does not cover `eˣ` or `x²` is replaced: it now names what is still missing (a semimartingale not built from `B`, and a QV process for a general continuous local martingale).

### Lens gradients

- **Mathlib/Degenne coherence.** Exemplar: the conclusion is BM's `IsLocalMartingale`. Next: state the integral for a general continuous local martingale integrator once BM's Doob–Meyer is proved upstream.
- **First principles.** Next: Lévy's characterization (#179). It needs a QV process for an arbitrary continuous local martingale, and so it waits on the same upstream theorem.

### Ranked backlog

1. Stochastic discount factors in `Contract.value` (the rates tower's step into contracts). [done: `Value.lean`]
2. Lévy's characterization (#179), blocked on BM's Doob–Meyer. [done: `LevyCharacterization.lean`]
3. Itô's formula with a random `F₀`-measurable starting point. [#595]

### Evidence

Every new module passes in the daemon, with 0 sorries. `AxiomAuditGen` is regenerated and `formalization.yaml` is fresh. The new and stale ledger rows are verified on GitHub runners (`ledger-sweep.yml`). The full build is CI's.

## 2026-10-29 — corpus 705, modules 651 — the contract in any model, bonds and swaps, and the risk of a position

Scope: the three contracts items after the binomial hedge. Nine entries were added to `contracts.json` (all `full`); corpus 696 → 705. Three modules were added: `Pricing/Parity.lean`, `Contracts/Instruments/FixedIncome.lean` and `Risk/ContractRisk.lean`.

### Upgrades executed

- **Model-free first, models as instances.**
  - The forward and put–call parity are proved in any model whose discounted price is a martingale started at `S₀` with `D(0) = 1` (`value_forward_of_martingale`, `value_europeanCall_sub_put_of_martingale`).
  - The put's integrability follows from the underlying's, so neither option carries an integrability hypothesis.
  - `BlackScholes.value_forward` is now an instance of `value_forward_of_integral`, not a separate computation.
- **The library's fixed-income prices are contract values.** A fixed schedule is one recursive contract (`fixedFlows`). `bondPriceDisc` and `annuityValue` are its present values at a yield and on the flat curve. The payer swap's floating leg telescopes to `P(T₀) − P(Tₙ)`, so the swap's value is `payerSwapValue` and its zero is `parSwapRate`, both consumed from `FixedIncome/`.
- **Risk reads the contract, not a new random variable.**
  - `Contract.loss` is the price paid less the path PV.
  - The book bound is `expectedShortfall_add_le` read through `pathPV_both`.
  - The hedged binomial seller's zero risk is the replication identity `pathPV_eq_value_add_gains` read pointwise.
  - The two constant-loss lemmas the proofs needed (`valueAtRisk_const`, `expectedShortfall_const`) went to `Risk/ValueAtRisk.lean`, the module they are about.

### The standing first pass: prose against statement

- The parity entries and the README landmark name both normalizations the statement takes (`X 0 = S₀`, `D 0 = 1`) and say no integrability hypothesis is needed. The statement has none.
- The swap entries say "deterministic curve" and "the floating coupons are fixed by the curve". The legs take `P : ℝ≥0 → ℝ`, a function of time only.
- The risk entries name the measure the risk is taken under (`P`, any probability measure) and say it need not be a pricing measure.

### Lens gradients

- **Architectural ingenuity.** Exemplar: one martingale lemma prices the forward in every model, and Black–Scholes reduces to it. Next: the binomial forward as the same instance.
- **Inspired math.** Next: a stochastic discount factor `D : ℝ≥0 → Ω → ℝ`, so that floating legs observe a rate instead of reading a curve. That is the rates tower's step into contracts.
- **Concept clarity.** Next: the swap's par rate stated as the forward swap rate of a contract measure (the annuity numéraire), once the discount factor is stochastic.

### Ranked backlog

1. Stochastic discount factors in `Contract.value`, starting from the Vasicek and Hull–White zero-coupon bonds (#287). [done: #287]
2. The binomial forward as an instance of `value_forward_of_martingale`. [done: `value_forward_of_martingale`]
3. Expected shortfall of a hedged position in Black–Scholes under discrete rebalancing (a nonzero bound, not zero). [#610]

### Evidence

Every new module and the nine snippets pass in the daemon (the snippets as combined files inlining the unbuilt modules). `AxiomAuditGen` is regenerated (840 guards), and `formalization.yaml` is fresh. The new and stale ledger rows are verified on GitHub runners (`ledger-sweep.yml`). The full build is CI's.

## 2026-10-29 — corpus 696, modules 648 — seven contributed PRs, brought into the library's graph

Scope: seven PRs from Yang Ye (#270 #271 #277 #281 #342 #343 #344), merged into one integration branch with merge commits, then maintainer follow-ups. The batch adds 25 entries (all `full`), for a corpus of 671 → 696. Seventeen modules arrive: Student-t VaR and ES, exposure measures, DVA, bond and FX forwards, key-rate duration, clean and dirty price, loan amortization, relative drawdown, SABR, Gyöngy and Dupire, Heston, CIR as a sum of squared OU processes, and PSD Cauchy–Schwarz. The contributed `Foundations/ExpAffine.lean` was folded into Heston, and `Foundations/CIRSquaredOU.lean` moved to `FixedIncome/`. #325 (barrier closed forms) is held; see backlog item 1.

### Upgrades executed

- **Consumed, not reproved.**
  - The PSD Cauchy–Schwarz drops a 65-line expansion for Mathlib's `LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le` on `Matrix.toBilin'`.
  - The CIR-as-squared-OU mean now reads the OU law from `vasicekShortRate_hasLaw_gaussian` instead of recomputing it, and moves to `FixedIncome/` beside the Vasicek tower.
  - DVA is stated through the expected negative exposure it mirrors (`dva_eq_integral_expectedNegativeExposure`).
- **One graph.**
  - Heston's ρ-shifted Riccati coefficient is tied to the CIR Riccati solution (`hestonGamma_eq_cirGamma`), so the Heston module connects to the rates tower rather than standing alone.
  - The contributed exp-affine helpers live in Heston, their one consumer.
- **Junk values named.**
  - PFE is redefined as the value-at-risk of `max(V, 0)`, so it is a quantile by construction (`potentialFutureExposure_eq_max`).
  - Discount-at-yield statements carry `0 < 1 + y`.
- **Fields that did no work were removed.** `BoundedItoProcess` was a structure with unused fields; it is now `BoundedCoeffData`, holding only what Gyöngy's argument reads.

### The standing first pass: prose against statement

All 25 new descriptions were read against their statements. Each disclosure the statement forces is in its description:

- the SABR derivation and the SABR dynamics are not formalized, and σ_ATM > 0 is assumed;
- the Heston process is not constructed;
- Dupire assumes the surface's regularity and does not prove that a local-vol diffusion exists;
- key-rate durations are not defined, only the partials;
- KKT necessity is not proved;
- the CIR SDE itself is not proved.

The contributed prose lost its process residue, its "cross-checked" claims and its chapter citations that did not match.

### Lens gradients

- **Mathlib coherence.** Exemplar: Cauchy–Schwarz as a three-line consumer of the bilinear-form lemma. Next: the Student-t law as a Mathlib-shaped `ProbabilityTheory.studentT` with the Cauchy case as a lemma, which the module's interface already suggests.
- **Architectural ingenuity.** Exemplar: the Heston–CIR bridge. Next: the Heston characteristic function as `E[e^{u log S_T}]` once a Heston process exists. That needs CIR existence, which is upstream work.
- **Concept clarity.** Next: key-rate durations as a tenor-indexed curve with interpolation, not one node per cash flow.

### Ranked backlog

1. #325 back with the reductions named on the PR (partial time → full barrier at `t₁ = T`; binary → `bs_cash_or_nothing_formula`). [done: #325]
2. Key-rate durations on a tenor grid. [done: `TenorGrid`, `sum_keyRateDuration_eq_effectiveDuration`, `TenorGrid.piecewiseLinear`]
3. The Student-t law upstream. [done: `ProbabilityTheory.studentT` (renamed from `studentTMeasure`)]

### Evidence

The daemon checks of every follow-up file pass: `KeyRateDuration`, `CIRSquaredOU`, `Heston`, `GyongyMimicry`, `Dupire`, `PosSemidefCauchySchwarz`. `AxiomAuditGen` is regenerated (822 guards). `formalization.yaml` is fresh. The Python gates pass except the ledger rows for the new entries, which are verified on GitHub runners (`ledger-sweep.yml`). The full build is CI's.

## 2026-10-29 — corpus 671, modules 631 — the binomial value is the cost of its hedge

Scope: replication in the tree, then stated for a contract. Two entries were added, `mf-binomial-european-replication` and `mf-contract-binomial-hedge` (both `full`); corpus 669 → 671. One module was added, `Models/Binomial/EuropeanReplication.lean`.

### Upgrades executed

- **The layering rule held.** The tree facts are in `Binomial/`: the two one-step martingales, the nondegeneracy of a node, and the replication theorem. The `Contracts` file gets only the statement that mentions a contract. That statement is a three-line proof: rewrite the value to the tree price, then use the replication identity.
- **Consumed, not reproved.** The strategy comes from `binomial_martingale_representation`, which the library already had for a general one-step martingale. This batch supplies the two martingales it needs: the discounted tree value (`binomialPrice_succ`) and the discounted spot (`crrUpProb_mul_up_add`).

### The standing first pass: prose against statement

- Both descriptions say "European payoffs of the terminal spot / the underlying at T only", and both statements take `g (S_N)` (via `hg`).
- "Predictable" is glossed as "`H_k` depends only on the first `k` flips", which is `PathAdaptedAt k (H k)`.
- The replication entry says the identity holds "along every coin-flip path", with no measure; the statement is `∀ ω`.

### Lens gradients

- **Inspired math.** Exemplar: the value is shown to be a price twice over, as an expectation and as a hedge's cost. Next: the self-financing portfolio as an object (cash plus `H_k` shares) whose terminal wealth is the payoff, rather than the gains sum alone.
- **Concept clarity.** Next: the strategy is existential. The explicit delta `(V_up − V_down) / (S̃_up − S̃_down)` would make the hedge readable.

### Ranked backlog

1. The explicit delta-hedge formula for the strategy. [done: `hedgeRatio_discountedTreeValue`]
2. Path-dependent payoffs: replication for a contract paying a function of the whole path up to `N`. The model map is already a genuine path. [done: `binomial_replication_of_pathAdaptedAt`, `Binomial.pathPV_eq_value_add_gains_of_obs`]
3. The American case: the Snell envelope's hedge with consumption (`Models/Binomial/SnellEnvelope.lean`). [#612]

### Evidence

`lake build` is green through the daemon's startup build. Both new snippets and the curated `AxiomAudit.lean` pass in the daemon. `AxiomAuditGen` is regenerated (795 guards). `formalization.yaml` is fresh. The Python gates pass. Of the five ledger rows the batch made stale or new, three were verified locally; the daemon then hit its memory cap, and the last two were verified on GitHub runners (`ledger-sweep.yml`, run 40815552039), leaving 671 fresh, 0 stale, 0 missing.

## 2026-10-29 — corpus 669, modules 630 — every worked example has a model

Scope: the realization gap that #340 was closed with. One entry was added, `mf-gaussian-pair-any-moments` (`full`); corpus 668 → 669.

### Upgrades executed

- **The abstraction lifted, not repeated.** Both examples needed a Gaussian pair with given moments. It is one definition in the library, `gaussianPair` in `Probability/Gaussian/BivariateNormalCDF.lean`, not two constructions in two example files. It is built on the Cholesky pair the file already had. Its law is Mathlib's instances for linear images and translates, and its moments are Mathlib's affine variance and covariance lemmas applied to the pair's.
- **No vacuous checks left.** `Book.isRealization_gaussianPair` realizes every book, and `sample_checked` in the risk report now opens with the witness. `AssetPair.exists_returns` does the same for the minimum-variance variance clause. The "no realization is constructed" disclosures are replaced by what is now true.

### The standing first pass: prose against statement

- The new description says the variances need `r² ≤ 1` and that the law and the covariance hold for every `r`, which matches the lemmas' hypotheses.
- "So every two-asset Gaussian model has a realization": "two-asset" is in the claim, and the statement is about `Fin 2`.

### Lens gradients

- **Coherence.** Exemplar: four lemmas, each a few Mathlib lemmas applied to existing ones. Next: Mathlib's `multivariateGaussian` on `EuclideanSpace ℝ (Fin 2)` is still not identified with `bivariateNormalLaw` (the file says so).
- **Concept clarity.** Next: `AssetPair` still carries no validity fields, so `exists_returns` takes `ρ² ≤ 1` as a hypothesis where a `Book` gets it from `corr_mem` (carried over from the earlier block, item 8).

### Ranked backlog

1. The `n`-asset version: a Gaussian vector with any mean and positive semidefinite covariance, as the image of `stdNormalVec` under a square root of the covariance, for a multi-position risk report. [#602]
2. Validity fields on `AssetPair`, matching `Book`. [done: `AssetPair` carries `vol₁_pos`, `vol₂_pos`, `corr_mem`]

### Evidence

`lake build` is green through the daemon's startup build, including `MathFinExamples`. `AxiomAuditGen` is regenerated (793 guards). `formalization.yaml` is fresh. The Python gates pass. The 27 ledger rows the edit to `BivariateNormalCDF` made stale were re-verified, partly locally and the rest on GitHub runners (`ledger-sweep.yml`, runs 40811435597 and 40812292912, the first losing one shard to a broken Mathlib cache download), leaving 669 fresh, 0 stale, 0 missing.

## 2026-10-28 — corpus 668, modules 630 — one contract, two models: the binomial tree

Scope: a second model for the contracts tower (`Models/Binomial/Binomial.lean`) and a bridge between the two models (`Models/Binomial/BinomialLimit.lean`). Four entries were added, all `full`; corpus 664 → 668. The maintainer asked, mid-batch, that `Contracts/` not carry what belongs elsewhere, and that request shaped the result.

### Upgrades executed

- **The contracts layer translates, and the model's facts live with the model.** The first draft put the spot's measurability and bound, a risk-neutral measure with its instance, and the CRR up-probability's range in the contracts file. Now:
  - `measurable_spotPath` and `abs_spotPath_le` are in `Models/Binomial/PathMeasure.lean`;
  - the measure is the existing `coinFlipMeasure q` with `crrUpProb u d ρ = q`, in the shape `binomialPrice_eq_integral_coinFlipMeasure` already uses, so there is no new definition;
  - `crrProb_mem_Icc` is in `Models/Binomial/CRRConvergence.lean`.

  The rule is now in the tower spec: a `Contracts` file proves only statements that mention a `Payoff` or a `Contract`.
- **One proof where there were two.** `crrProb_mem_Icc` replaces two identical inline proofs in `Models/Binomial/CRRCharFun.lean`.
- **A general lemma in place of per-instrument ones.** `Contract.integrable_pathPV_of_bounded`: in a bounded model every contract is integrable. It gives `Payoff.measurable_eval` its first consumer, and the binomial capped call composes with no integrability lemma of its own.
- **A namespace per model.** `Contracts.BlackScholes` and `Contracts.Binomial`, so one instrument's value has the same name in each model. `bsAssets` became `BlackScholes.assets`.
- **A step length in the model.** The contract `europeanCall K T` is one term priced in every tree, whatever the number of steps. That is what lets `tendsto_binomial_value_europeanCall` state the CRR limit for one instrument in two models instead of for two pricing functions.

### The standing first pass: prose against statement

- The binomial descriptions say "only `q ∈ [0, 1]` is assumed, not no-arbitrage", which is true of every theorem except `value_forward`, and that one says no-arbitrage.
- The limit's description names its one extra hypothesis (`|r| √T < σ`) and its limits: the call only, no rate.
- "A genuine path, so a path-dependent instrument already has the model it needs": the module says so, and the scope fields say path-dependent payoffs are not priced here.

### Lens gradients

- **Inspired math.** Exemplar: the limit theorem, in which the contract stays fixed and only the model moves. Next: the put's limit, and a path-dependent instrument in the tree (backlog 1, 3).
- **Coherence.** Exemplar: `value_pay_eq_binomialPrice` is `binomialPrice_eq_integral_coinFlipMeasure` read through `Contract.value_pay`, with nothing reproved.
- **Zero slop.** Exemplar: the inline duplicate in `CRRCharFun` is gone. Next: `Contracts/Instruments/CallPayoff.lean` is a pure real identity filed under a model's directory (backlog 4).
- **Architectural ingenuity.** Exemplar: the bridge is its own file, so neither model imports the other.
- **Concept clarity.** Next: every statement repeats the triple `(Q, D, X)`. A `Model` structure would make the "same contract, other model" story visible in the types (backlog 5).

### Ranked backlog

1. The put and the digital through the same limit. `tendsto_integral_put` is already in `CRRCharFun`. [#618]
2. Value = hedge cost in the tree: a contract's binomial value is the initial cost of its replicating strategy (`binomial_martingale_representation`, `binomial_replicatingPortfolio_unique`). This is the next item of the contracts plan. [done: `Binomial.pathPV_eq_value_add_gains`, `Binomial.exists_hedge_eq_value`]
3. A path-dependent instrument priced in the tree, such as a barrier digital through `Models/Binomial/BarrierReflection.lean`. [done: `BarrierMarket.lean`]
4. Move `cappedCall_eq_bull_spread` out of `BlackScholes/` to a model-free payoff-identity module, so that `Instruments/Options` imports nothing from a model's directory. [done: `CallPayoff.lean`]
5. A `Contracts.Model` structure bundling the pricing measure, the discount and the model map. [retired: superseded by `Market` (`Pricing/Market.lean`)]
6. Model-free parity (carried over from the previous block, item 1). [done: `Parity.lean`]

### Evidence

`lake build` is green through the daemon's startup build, including both axiom audits and `MathFinExamples`. `AxiomAuditGen` is regenerated (789 guards). `formalization.yaml` is fresh. The Python gates pass. The ledger re-verified the 20 entries whose inputs changed, locally through the daemon, leaving 668 fresh, 0 stale, 0 missing.

## 2026-10-28 — corpus 664, modules 628 — the library applied: six worked examples (#334–#339)

Scope: six worked applications in `MathFinExamples/Applications/`, each ending in one `sample_checked` statement: put–call parity on quotes, a binomial tree, a Gaussian risk report, a bootstrapped curve, default correlation in a credit pool, and a minimum-variance portfolio. Also the library gaps they exposed. Two entries were added (`qrm-es-tail-mean`, `qrm-one-factor-default-covariance`, both `full`); corpus 662 → 664. Three read-only reviewers read the diff, split by lens:
- prose against statement (the standing first pass);
- coherence, slop and idiom (2, 3, 6);
- mathematics, architecture and elegance (1, 4, 5, 7, 8).

Every finding acted on was confirmed against the code.

### Upgrades executed

- **Parity through the contract layer.** `Contracts.forward`, `pathPV_europeanCall_eq_put_add_forward` and `value_europeanCall_eq_put_add_forward`. The path identity is Mathlib's `max_zero_sub_max_neg_zero_eq_self`, not a case split. `value_forward` gives the forward's Black–Scholes value.
- **One integrability idiom.** `integrable_europeanCall_pathPV` is now public and two lines: the positive part of an integrable `S_T − K`, needing only the Gaussian driver. It replaces a private 25-line domination ladder in `CappedCall.lean` that took a full `BSCallHyp`. The put and forward lemmas are its siblings.
- **ES is the tail mean without atoms.** `measureReal_valueAtRisk_lt` and `expectedShortfall_eq_setIntegral_tail`: with a continuous CDF the tail has mass exactly `1 − α`, and the Acerbi–Tasche correction vanishes.
- **The one-factor model is a Bernoulli mixture, as a lemma.** `oneFactor_bernoulliMixture` returns the five mixture hypotheses for `Q = p(F)`, `Uᵢ = Φ(εᵢ)`. Before, they were inlined in one proof. `oneFactor_measureReal_iInter_default` and the new `oneFactor_measureReal_inter_default_sub_mul` (default covariance `= Var(p(F))`) are now the generic theorems after `oneFactor_default_iff`. The first draft of the covariance theorem had copied the generic proof line for line.
- **A witness, not just a universal.** The four coordinate lemmas of `stdNormalFactors` (`OneFactorCopula.lean`) are public, and the credit example's check exhibits a realization of its model.
- **The library's theorem, not a re-proof.** The binomial example cites `binomialPrice_callPut_parity`; its hand-written `parity` duplicated it.
- **ES diversification by coherence.** The risk report proves ES subadditivity from `expectedShortfall_add_le`, at every level and for any integrable losses. Only VaR goes through the Gaussian closed form at `α ≥ 1/2`, which is the instructive contrast with `VaRSuperadditivity.lean`.
- **Register.** `trans_eq` in place of `rw`/`exact` pairs; `sample_df` passed whole; snake_case theorem names (`gaussian_loss_report`, `defaultCorrelation_eq_and_nonneg`).
- **The contract is not the model, in the module layout too.** `Models/BlackScholes/BlackScholes.lean` had defined the instruments as well as pricing them, and `Contracts/CappedCall.lean` mixed a definition with a price. Now:
  - `Core`, `Adapted` and `Pricing` hold the language, its measurability and the model-agnostic value (with `Contract.value_pay`, formerly private to the model file);
  - `Instruments/Options` holds the instruments, what they pay and parity in any model;
  - `Models/BlackScholes` holds one model and the prices in it.

  The axis is in the path. The next instrument goes beside `Instruments/Options`, and the next
  model beside `Models/BlackScholes`.

### The standing first pass: prose against statement

- **An arbitrage the Lean does not state.** The parity check said the negative cost "is an arbitrage". It proves only `parityGap < 0`, with the forward costed at `S₀ − K e^{−rT}` by definition. Replication is not formalized, and the prose now says so.
- **One story that was two.** The binomial example's CRR limit is for a separate market (σ = 20%, r = 5%), not the sample tree (u = 1.1, d = 0.9), which is not a CRR tree.
- **A hypothesis the prose dropped.** "The combined ES at any level" against a theorem assuming `α ≥ 1/2`. It is now true as stated, by the coherence route above.
- **Three points called a curve.** "Every forward rate is positive": the check covers three discount factors and defines no forward rate.
- **Vacuity, disclosed.** The risk report and the minimum-variance portfolio quantify over realizations whose existence is unproved. Both now say so in "What it does not". The credit example now exhibits one.
- **Smaller.** Lemmas listed under "what the library supplies" but unused (`crrUpProb_mem_Ioo`, the closed forms in the parity example). Numeric remarks not marked as unproved. A corpus description claiming nonnegativity its statement does not contain. "Joint" for a marginal probability. An integrability hypothesis missing from a module bullet.

### Lens gradients

- **Inspired math.** Exemplar: bootstrapping's uniqueness, `eq_df` (the only curve that reprices the strip). Next: strict positivity of the default correlation when `ρ > 0` (backlog 3), the one-factor content that every mixture lacks.
- **Coherence.** Exemplar: `oneFactor_bernoulliMixture`. Next: `value_forward` from `HasLaw Z (gaussianReal 0 1)` alone; `discounted_terminal_eq_S0` asks for `BSCallHyp` it does not use.
- **Zero slop.** Exemplar: the integrability lemmas are one term each. Next: the `max (x − K) 0 = max (K − x) 0 + (x − K)` split survives inside `binomialPrice_callPut_parity`.
- **Architectural ingenuity.** Exemplar: parity is proved once, at the payoff level, and priced by the forward. Next: `bs_put_call_parity` re-derived from it, so the library keeps one parity proof.
- **First principles.** Next: parity's inconsistency for every pricing measure under which the discounted underlying has mean `S₀`, not only for Black–Scholes (backlog 1).
- **Idiomatic register.** Next: σ-parametrized Gaussian VaR/ES corollaries; the `(s²).toNNReal` shim in `gaussian_loss_report` says the library wants them.
- **Concept clarity.** Next: one sheet shape. Five examples use `sources : List String`, while the capped call uses `Clause` with a locator. `AssetPair` carries no validity fields.
- **Beautiful math.** Exemplar: the risk report's two diversification theorems side by side, one by coherence and one by Gaussianity.

### Ranked backlog

1. Model-free parity: the forward's value from `E[e^{−rT} S_T] = S₀` alone, so the quote check rules out every such pricing measure, not just Black–Scholes. It belongs with the next contracts batch (strategies, notes, swaps). [done: `Parity.lean`]
2. Existence of a realization for the Gaussian book and the minimum-variance pair, by an affine image of `stdNormalVec` (`Probability/Gaussian/BivariateNormalCDF.lean`), about 40 lines, shared by both. *Done 2026-10-29: `gaussianPair`, on the Cholesky pair rather than `stdNormalVec`.* [done: `BivariateNormalCDF.lean`]
3. Credit: `ρ > 0 → ρ_D > 0` (`p` is strictly monotone and `F` has no atoms); `ρ_D` in closed form through `N₂(z, z; ρ)`. [done: `injective_oneFactorPD`, `IsModel.defaultCorrelation_eq_bivariateNormal`, `_pos`]
4. Binomial: tie the hedge to `binomial_replicatingPortfolio_unique` (the only arbitrage-free price), and make the sample tree a CRR tree. [done: `MathFinExamples/Applications/BinomialTree.lean` is a CRR tree; `TreeSheet.hedge_unique`]
5. Bootstrapping: certify the whole curve (`df (n + 1) = df n / 1.03` for the flat tail), and lift `eq_df` into `Models/Rates/Bootstrapping.lean`. [done: `parBootstrap`, `parBootstrap_reprices`, `parBootstrap_unique`]
6. Minimum variance: `w ≠ w* → var > V_min`, and the diversification condition `V_min < min(σ₁², σ₂²) ⟺ ρ < min(σ₁/σ₂, σ₂/σ₁)` as a library theorem. [done: `portfolioVarTwo_gt_min`; the iff as written is false (it holds iff `ρ ≠ σ₁/σ₂`)]
7. Lift `gaussian_loss_report`, σ-form, into `Risk/GaussianExpectedShortfall.lean`; state the tail mean as a set average `⨍`. [done: `riskReport_of_hasLaw_gaussianReal`]
8. One sheet record shape across the examples. [done: `MathFin.Examples.Provenance`, extended by eight sheets]

### Evidence

`lake build` is green through the daemon's startup build, including `MathFinExamples`. `AxiomAuditGen` is regenerated. `formalization.yaml` is fresh. The Python gates pass. The ledger re-verified every entry whose inputs changed: the last six on GitHub runners (`ledger-sweep.yml`, run 40801914937), leaving 664 fresh, 0 stale, 0 missing.

## 2026-10-28 — corpus 662, modules 628 — the unbounded Itô integral, adapted (#346, item 1)

Scope: the first item of #346. No entries were added. `sc-ito-integral-continuous-adapted-unbounded` gains two theorems: adaptedness and horizon independence. `localItoIntegral t` now reads, on each path, the clipped integral at the least integer bounding the path on `[0, t]`, not on `[0, T]`. Three read-only reviewers read the diff, split by lens:
- prose against statement, first principles and concept clarity (5, 7);
- mathematics, architecture and elegance (1, 4, 8);
- coherence, slop and idiom (2, 3, 6).

None found a wrong statement, a dead hypothesis or a circularity. Every finding acted on was confirmed against the code.

### Upgrades executed

- **Indistinguishability up to a random time.** `ae_forall_eq_of_continuousOn_of_antitone`: two processes with continuous paths that agree at each time on a shrinking event `A t` agree, almost surely, at every `t` with `ω ∈ A t`. The proof approaches `t` from the left through `Ioo 0 t ∩ D`. It makes `ae_clipItoMod_eq` time-local, which is what the adapted gluing needs.
- **The modification lemma takes Degenne's shape.** `ae_forall_eq_of_continuousOn` took an event `A`, but its two remaining callers passed `A := univ` and unwrapped `mem_univ`. It now takes `Y t =ᵐ[μ] Y' t`, as BrownianMotion's `indistinguishable_of_modification_on` does, and is a corollary of the antitone lemma. `ae_itoContinuousMod_eq_of_le` is now a single term. `ae_forall_eq_of_tendstoInMeasure` composes it with `tendstoInMeasure_ae_unique` and serves both horizon independence and the bounded case. All three lemmas are stated for a general target (`T2Space`, or `EMetricSpace` for the last), not just `ℝ`.
- **One measurability lemma.** `measurableSet_forall_abs_le_of_countable` is shared by `tendsto_measure_compl_abs_le` and the new `measurableSet_forall_abs_le`, which closes with `MeasurableSet.congr`.
- **A countable index.** `measurable_apply_countable`, for `ω ↦ f (n ω) ω`, takes any countable index with measurable singletons, which is what its callee needs. It is the first step of Mathlib's `Measurable.find`.
- **#346 item 4, done.** `tendsto_measure_compl_abs_le_of_stronglyAdapted` takes a `StronglyAdapted` process. It replaces the `hm` helper in `ito_formula_adapted_unbounded_le` and the inline copy in the Riemann-sum characterisation. Eight other copies of the boilerplate remain in older modules.
- **Register.** `ae_localItoIntegral_eq` now indexes pairs as `(n, n + k)` instead of a `rcases … absurd` branch. The closure step is now a term.

### The standing first pass: prose against statement

- **Wrong index.** The module docstring said that on the event "σ stays in `[−N, N]`" the integrands `clip n σ` and `clip N σ` are the same. It is the event for `n`, up to `t`.
- **A missing ingredient.** "The level at `t` reads `σ` only on `[0, t]`, so the integral is adapted" omitted the predictability of each `M^N`. The docstring now also says what the gluing buys. Reading the level on `[0, T]` gives the same process up to indistinguishability, but one not shown adapted. The adaptedness itself holds on every path, for the uncompleted filtration.
- **A dropped hypothesis.** The localisation module's bullet called two limits in measure "the same path" without continuity, which would make it only a modification.
- **Overstated scope.** The entry's scope said the antitone lemma gives agreement "at every time". It gives agreement at every time at which the event holds. The architecture doc said "the same on every horizon". The statement is: for `T ≤ T′`, indistinguishable on `[0, T]`.
- **Junk values.** The description now says that past `T` the values are not the integral, though adaptedness holds at every time.

### Lens gradients

- **Inspired math.** Exemplar: the time-local `ae_clipItoMod_eq`, which is the mathematical content of the gluing. Next: the local-martingale property (backlog 1).
- **Coherence.** Exemplar: `ae_forall_eq_of_continuousOn`, now Degenne-shaped. Next: upstream `measurable_apply_countable` as the first step of `Measurable.find`, and the closed-interval indistinguishability lemma (#315).
- **Zero slop.** Exemplar: one countable-set measurability proof where there were two. Next:
  - `ItoFormulaUnrestricted.indistinguishable_on_stochInterval` is the antitone lemma with `A t = {t ≤ σ}`, proved by hand on all of `ℝ≥0`;
  - an all-time form of the antitone lemma would make it a corollary;
  - `ae_eq_through_positive_time`, in the American-put stopping module, is its strict relative.
- **Architectural ingenuity.** Exemplar: `LocalisationInMeasure` now carries the whole toolkit for gluing at a random level. Next: make `ae_localItoProcess_eq` time-local once stopping times consume it. Until then its callers would gain more threading than it saves.
- **First principles.** Exemplar: the antitone lemma assumes no measurability of the events.
- **Idiomatic register.** Next: Mathlib order for names (`continuous_clip`), carried over from the last review.
- **Concept clarity.** Next: a horizon-free integral on `ℝ≥0`, glued across `T ∈ ℕ` by `ae_localItoIntegral_eq_of_le`, so that `T` leaves the public API.
- **Beautiful math.** Exemplar: horizon independence proved by noting that both integrals are limits of the same Riemann sums.

### Ranked backlog

1. The local-martingale property. It needs four things:
   - `τ_N = inf{t : |σ_t| ≥ N}` as a stopping time for the raw natural filtration. The open-set hitting-time lemma needs right-continuity, so prove it directly with `measurableSet_forall_abs_le` and compactness.
   - The fact that σ stays in `[−N, N]` on `[0, s]` for `s ≤ τ_N`. This fails at `s = 0` when `|σ₀| > N`, so either take an `Ico` form of `ae_clipItoMod_eq` or prove the integral is `0` at time `0`.
   - A repair on `augFiltration`, as `itoLocalMod` does, because Degenne's `IsLocalMartingale` needs every path càdlàg.
   - Freezing past `T`. [done: #346]
2. A horizon-free integral on `ℝ≥0`, and the adaptedness of `localItoProcess`. [#611]
3. Predictability of `localItoIntegral`, since the level `t ↦ pathLevel t` is left-continuous. [done: `isStronglyPredictable_localItoIntegral`]
4. Rederive `indistinguishable_on_stochInterval` from an all-time antitone lemma. [done: `LocalisationInMeasure.lean`]
5. The rest of #346: predictable integrands; the one-variable stack as corollaries; the `unifPart` simp lemmas with #308; the eight remaining copies of the adapted-measurability boilerplate. [#346]

### Evidence

`lake build` is green through the daemon's startup build. `AxiomAuditGen` is regenerated (782 guards). `formalization.yaml` is fresh. The ledger re-verified the four entries whose inputs changed: 662 fresh, none stale or missing.

## 2026-10-28 — corpus 662, modules 628 — Itô's formula for adapted coefficients, localised (#309)

Scope: the branch closing #309. Four entries came in, all `full`: the formula for every `C²` `f` at
each fixed `t ≤ T`, for `f(t, x)`, the Itô integral of an unbounded continuous adapted integrand,
and the formula along an Itô process with unbounded coefficients. Corpus 658 → 662. Three
read-only reviewers read the diff against main, split by lens:
- mathematics (lenses 1, 5, 8);
- architecture and concept clarity (4, 7);
- coherence, slop and idiom (2, 3, 6).

Every finding acted on was confirmed against the code and adjudicated here. The mathematics
reviewer found no dead hypotheses and no circularity.

### Upgrades executed

- **The `C²` formula is a corollary.** All three reviewers found the same slop. `ito_formula_adapted_local` re-derived, with its own cutoff (`exists_bddDeriv_eqOn_Icc` and a private copy of `abs_mul_le_of`), the space localisation that `ito_formula_adapted_td_local` already carries out. Its `_le` step was a line-for-line copy of the time-dependent one. `ito_formula_adapted_local_le` is now the `f_t = 0` case of `ito_formula_adapted_td_local_le`, as `ito_formula_adapted_unbounded_C2_le` already was. About 150 lines are gone, and so is `ItoFormulaAdaptedLocal`: its horizon lemmas and the bounded-`f'` identification moved into `ItoFormulaAdaptedTD`.
- **The layering is right side up.** The construction of the integral (`ItoIntegralLocalised`) imported a formula module, and opened its namespace, only to get eight generic lemmas. Those lemmas now live in `Probability/Martingales/LocalisationInMeasure`, which imports only Mathlib:
  - limits in measure are local, in both directions;
  - continuous paths stay bounded with probability tending to `1`;
  - continuous processes that agree at each time agree as paths.

  The three convergence-in-measure lemmas are stated for any `EDist` or `EMetricSpace` target, not only `ℝ`. `ae_eq_of_tendstoInMeasure_of_eqOn` now uses Mathlib's `TendstoInMeasure.comp` directly instead of the `exists_seq_tendsto_ae_comp` wrapper.
- **Upstream lemmas consumed.** `ae_localItoIntegral_eq_itoContinuousMod` used the local lemma with `fun _ _ _ ↦ rfl`, the same sequence on both sides, which is Mathlib's `tendstoInMeasure_ae_unique`. It now cites `tendstoInMeasure_ae_unique`. Three `.congr (fun _ ↦ EventuallyEq.rfl) h` calls are `TendstoInMeasure.congr_right`.
- **One technique, one route.** `ae_itoContinuousMod_eq_of_le` applied Degenne's lemma on `[0, t)` and then handled the endpoint separately. It is now one call to `ae_forall_eq_of_continuousOn` on `[0, t]`, as the integral's own uniqueness proof already did.
- **`pathLevel` is an `sInf`.** It no longer needs `classical` or a proof argument, and `abs_le_pathLevel` now needs continuity only on `[0, T]`.
- **Register.** One `by exact` became a term, two `rw … at h; exact h.le` became `simpa`, and one `exact_mod_cast` became `Nat.cast_le.2`.

### The standing first pass: prose against statement

- **"Every `t ≤ T`" for a statement at each fixed `t`.** This appeared in the README, the architecture doc, and two entry names (now "…, at Each Fixed Time"); four descriptions now say "each". The same prose also read "every `t`" as the formula holding for all `t` at once, which it does not.
- **An undisclosed limitation.** `localItoIntegral` reads, on each path, the clipping level of the whole path on `[0, T]`, so its value at `t` is not shown adapted. Before, the entry's description disclosed only the missing local-martingale property. The description, the scope and the module docstring now say so, and the definition's docstring says it is the integral on `[0, T]` only.
- **A hypothesis that is not there.** The integral entry's scope listed `b` among the continuous adapted inputs; the integral has no `b`.
- **Construction misdescribed.** The README said the integral is "built as the limit in probability" of its Riemann sums. It is built by clipping and is shown to be that limit.
- **Smaller.** The architecture doc named theorems by module, not by namespace. The new module docstring called its path lemma Degenne's, though it is an analogue proved independently. The TD docstring dropped "continuous" from the hypothesis on `f'` and the restriction to `[0, T]`.

### Lens gradients

- **Inspired math.** Exemplar: the Itô integral of an unbounded continuous integrand with no stopping times, glued from the clipped integrals by locality of limits in measure. Next: an adapted gluing (below), which would make it a local martingale.
- **Coherence.** Exemplar: `ae_forall_eq_of_continuousOn`, three lines on Mathlib's `EqOn.of_subset_closure` and `ae_ball_iff`. Next, upstream:
  - to BrownianMotion: `indistinguishable_of_modification_on` for a separable set;
  - to Mathlib: `ae_eq_of_tendstoInMeasure_of_eqOn`, the local form of `tendstoInMeasure_ae_unique`.
- **Zero slop.** Exemplar: the `C²` formula as `f_t = 0`. Next: the same move for the one-variable stack on main. `ito_formula_adapted_against` and `ito_formula_of_tendsto` repeat the time-dependent pair with one term fewer, including the subsequence extraction and the integrability block.
- **Architectural ingenuity.** Exemplar: `LocalisationInMeasure`, one neutral home for the event-wise localisation that three modules use. Next: a `tendsto_measure_compl_abs_le` for adapted processes with continuous paths. It would remove the `((hadap s).mono ((natFiltration hBmeas).le s)).measurable` boilerplate, which appears ten times in seven files.
- **First principles.** Next: the bounds `hbt` and `hbx` of `ito_formula_adapted_td_against` are used only on `[0, T]`.
- **Idiomatic register.** Next: Mathlib order for names (`continuous_clip`, not `clip_continuous`), in a library-wide pass.
- **Concept clarity.** Exemplar: the module docstrings now say which reading of `∫ f'(X) dM` each theorem uses and where the two agree. Next: the measurability API for `localItoIntegral` and `localItoProcess`.
- **Beautiful math.** Next: the formula as an identity of processes, for all `t` at once almost surely, from the continuity of both sides.

### Ranked backlog

1. Adapted localisation: clip at the level of the path on `[0, t]`, not on `[0, T]`. Then `localItoIntegral` is adapted and consistent across horizons, and the local-martingale property follows. [done: `stronglyAdapted_localItoIntegral`, `ae_localItoIntegral_eq_of_le`]
2. Relax the integral's inputs to predictable integrands with almost surely continuous paths, so that `∫ f_x dM = ∫ f_x σ dB` becomes an almost-sure identity. [done: `predItoIntegral`, `ae_predItoIntegral_eq_localItoIntegral`]
3. The one-variable Itô stack as corollaries of the time-dependent one. [done: #360]
4. Base-module tidies, batched because they re-verify most of the stochastic corpus (#308):
   - move `continuous_clampM` next to `clampM`, and derive `measurable_clampM` from it;
   - replace the inline copy in `GirsanovPredictableTheta`;
   - add `@[simp]` lemmas `unifPart_zero` and `unifPart_self`; the first is proved by hand fourteen times in nine files. [#308]
5. Upstream: the separable-set indistinguishability lemma to BrownianMotion, and the local uniqueness of limits in measure to Mathlib (#315). [#315]
6. The formula as an identity of processes. A random start and several Brownian motions both wait on filtration generality. [#595]
7. A bridge to `ItoFormulaUnrestricted`'s residual reading of the formula for functions of Brownian motion.

Items 1–4 are filed as #346, which also points to #308 and #315. [done: `ito_formula_unrestricted` via `exists_localMartingale_ito_formula`]

### Evidence

`lake build` is green through the daemon's startup build (9,392 jobs), with `AxiomAudit` and `AxiomAuditGen` (780 guards) passing. The ledger re-verified every entry whose inputs changed: 662 fresh, none stale or missing. The python gates pass (62 passed, 1 skipped). `AxiomAuditGen` and `formalization.yaml` are regenerated.

## 2026-10-21 — corpus 657, modules 625 — the coherence pass: every module connected

Scope: the whole library, read for coherence, mathematical and financial, after the #248–#284
batch. The question was whether it still grows as one formalization program or has started to
grow around itself. The finding was the second, in one specific way: growth had started to go
around the corpus. The values gates audit what the corpus cites, so a module nothing cites is
invisible to them. Forty-one modules imported nothing from the library and nothing imported
them; forty-seven more were imported by nothing and cited by no entry. They were honest, and they
connected to nothing. Around them: `Foundations/` held models (pricing from Brownian motion,
the Monte Carlo pricer, LSV, Hull–White calibration), seven encodings of an equivalent martingale
measure had no bridge between them, and `EMMSet` did not require equivalence; rates and credit
were priced under a measure the library never built, "risk-neutral" in prose only; ten modules
were empty re-exports; the roadmap mixed strategy with a phase log, and the corpus was filed by
chapters of a textbook that no longer described most of it. The maintainer's direction: build
the bridges, do not quarantine.

### Upgrades executed

- **One graph, enforced.** `tests/test_architecture.py`: every module imports a library module
  or is imported by one, and is imported by a module or cited by an entry; `Foundations/`
  imports only `Foundations/`. `STAGING` admits a module only against an open issue, and it is
  empty. Modules that joined a foundation to a model moved to `Bridges/`, models to their
  sections; the ten stubs are deleted. The review cadence now counts modules too
  (`REVIEW_SLACK_MODULES = 15`), and this heading carries the count it reads.
- **A bridge for every island.** 113 entries (110 `full`, 3 `reduced_core`), two replaced;
  corpus 544 → 657 (658 with the entry below); 20 modules added, 10 deleted, 615 → 625. What
  each bridge proves is in `docs/coverage.md` ("Every module connected") and
  `docs/bridges.md`.
- **Rates under a measure the library constructs.** One Wiener bond-price lemma for Vasicek,
  Hull–White and GSR (#287, first half); the Vasicek short rate and bond price under the
  Girsanov measure `Q_λ` (#288); the Hull–White `S`-forward measure, with the futures–forward gap
  of the short rate (#68, instantaneous rate only).
- **One EMM.** `OnePeriodVector.IsEMM` is the canonical one-period notion; the scalar,
  multi-state, two-state, discrete and sampled continuous notions are proved equivalent to it or
  restrict to it. `EMMSet` is `martingaleProbVectors`.
- **Statements replaced, not reworded.** `PDEFromIto`'s algebraic restatements of the
  Black–Scholes PDE are replaced by the heat equation of the discounted call in the Brownian
  coordinate; `MargrabeGrounding`'s existential theorems now exhibit their measure, and
  `margrabe_exchange_price` proves Margrabe's formula as an expected payoff; the CMS "adjustment"
  lemmas are Jensen gaps and are named so; `ItoFormulaAdaptedDrift` is in its namespace with
  its continuity hypothesis weakened to almost sure (#290).
- **Docs.** `docs/status.md` (one page), `docs/roadmap.md` (strategy only; the phase log is in
  `docs/archive/`), the corpus split by area.

### The standing first pass: prose against statement

Five read-only reviewers read the 115 new or replaced entries against the statements they cite,
and every docstring the pass changed. 96 entries were accurate as written. The rest, four older
entries they cite, and 35 docstrings needed fixes, all applied. By kind:
- **A factor wrong.** The Girsanov shift of `σ∫g dB` in the Vasicek bond entry and docstring
  was off by `σ`.
- **A measure read as the pricing measure.** "Risk-neutral" where the measure is the given one
  (the Vasicek bond, the Wiener bond lemma, basket moments, the GBM log return, the binomial path
  measure, the PDE coordinate); a `μ`-expectation called "the price under `μ`" where `μ` is the
  real-world measure.
- **A different object.** `gaussianLimit` called Wiener measure: it is the pre-Brownian
  projective limit on the product space `ℝ≥0 → ℝ`. The one-factor pair law attributed to the
  copula, which lives on `[0, 1]ⁿ`.
- **A name that claims coverage.** "The Merton model" for `JumpDiffusionHyp`, of which the
  Gaussian-jump `MertonHyp` is not an instance: now "Merton-type". "Affine bond prices solve the
  PDE" for a closed form not shown to be the price.
- **A stronger mode.** "Does not move" for an a.s. statement; "a martingale" for one
  unconditional identity (the chooser, Glosten–Milgrom beliefs); a CLT listed as almost sure
  convergence; purged cross-validation stated for the whole fold where the theorem is pairwise,
  with the roles of the spans swapped; the two-asset risk-parity portfolio "the only one" where
  the theorem is long-only.
- **A hypothesis or convention not disclosed.** Zero recovery in the LHP tranche limit;
  `Real.log` equal to `log|x|` at nonpositive wealth in the log-utility acceptance set; `0 < d`
  in `BinomialNoArb`; a rate per block, not per period; a nonempty span.
- **An understatement now false.** CreditMetrics "calibration not included" and Uniswap v3
  "saturation not formalized", both proved today.
- **Locators.** Föllmer–Schied "Thm 1.55" and "Thm 1.6" could not be corroborated and are §1.2
  everywhere; AMLCR §2.4 is §§2.3–2.4; a JKB section and an AFML subsection are dropped to the
  chapter; Bagaria's notes are cited where his examples are used.

### Lens gradients

- **Inspired math.** Exemplar: `margrabe_exchange_price`, Margrabe's formula as an expected
  payoff by splitting off an independent residual. Next: compose it with
  `exchangeOption_numeraire_price`, so the `S²`-numéraire statement is a theorem (#291).
- **Coherence.** Exemplar: `vasicekBondPrice_girsanov`, the market price of risk through one
  Wiener lemma and one constructed measure. Next: `eq_bivariateNormalLaw` from Mathlib's
  `IsGaussian.ext_covarianceBilinDual` (#293); a covariance lemma for Wiener integrals, so the
  prose that reads `⟪f, g⟫` as a covariance cites one (#297).
- **Zero slop.** Next: reuse `integrable_bsCall_payoff` in `BarrierParity` and `Lookback` (#291);
  one exponential-kernel integral for the three Vasicek kernels (#297).
- **Architectural ingenuity.** Next: one law for the one-factor model, so every default identity
  transfers in one rewrite (#293); a neutral `LognormalHyp`, with `BSCallHyp` an instance (#298).
- **First principles.** Next: utility acceptance on positive wealth (#295); the chooser's Markov
  step derived from `JumpDiffusionProcess.condExp_comp` (#291); `MertonHyp` an instance of
  `JumpDiffusionHyp` (#298).
- **Idiomatic register.** Next: `HullWhite.integratedRate` is the short rate and should be named
  so (#297); Markowitz on `Sg *ᵥ w` (#299).
- **Concept clarity.** Next: the CreditMetrics joint migration matrix (#293); purged
  cross-validation at the σ-algebra level (#299); conditional attainment for the Snell envelope
  (#301).
- **Beautiful math.** Next: component VaR as the gradient, with the Euler allocation from
  homogeneity (#295).

### Ranked backlog

1. The Student-t law, then VaR and ES at it (#285, carried) — delivered 2026-10-29 (#270). [done: `StudentT.lean`]
2. Gaussian EPE and PFE at the law, then collateralized EPE (#287, second half). [done: #287]
3. Margrabe under the `S²`-numéraire measure; the chooser's step derived (#291). [#291]
4. One-factor credit: one law, heterogeneous thresholds, recovery, joint migration (#293). [#293]
5. Utility acceptance on positive wealth; component VaR as a gradient (#295). [#295]
6. Rates: the Wiener covariance lemma, Hull–White names, one kernel lemma, the `Q_λ` capstone
   (#297). [#297]
7. `MertonHyp` as a `JumpDiffusionHyp`; a neutral lognormal hypothesis (#298). [#298]
8. Markowitz necessity, N-asset risk parity, purged cross-validation jointly (#299). [#299]
9. The one-period FTAP from the vector theorem; positive state prices for the forward (#300). [#300]
10. Snell conditional attainment; the Poisson specs retired (#301).

Also open from the pass: Stulz and Heynen–Kat as expected payoffs (#292), Marshall–Olkin's
correlation and first-to-default (#294), and the DeFi pieces with no bridge yet (#296). Two
leads were rejected as having no honest bridge: SA-CCR against Stulz (a shared quadratic form,
no finance) and the insurance module against the premium principles (shared prose only). The
backlogs of earlier reviews that had no issue are filed in the tracker, which is the one backlog
(`docs/status.md`).

After the panel, one entry was added and read against its statement: `mf-better-of-two-closed-form`
(#57), a re-export of `integral_betterOfTwo`, which the pass had proved and nothing cited as a
`full` entry. Corpus 658. [#301]

### Evidence

`lake build` is green locally (9,381 jobs; the only `sorry` warnings are upstream BrownianMotion
and `Challenge.lean`), with `AxiomAudit` and `AxiomAuditGen` (771 guards) passing. The ledger
re-verified every entry whose inputs changed: 658 fresh, none stale or missing. The python gates
pass, `tests/test_architecture.py` included. `AxiomAuditGen`, `formalization.yaml` and the
blueprint are regenerated at corpus 658. The Mathlib cache and the image registry were not
reachable from this session, so the build ran from source; CI on the pushed tree is the
canonical check.

## 2026-10-21 — corpus 544 — the batch from Yang Ye, #248–#284: thirty merged, six held

Scope: the thirty-six open pull requests by Yang Ye (@leafyoung), all drafts, each green on its own
head. Thirty are merged with their commits intact; the adjustments below are follow-up commits on
the merged tree. Seven corpus entries come in (Schwartz futures, two CreditMetrics, two calendar
arbitrage, two SA-CCR), all `full`; corpus 537 → 544. Five read-only reviewers split the batch by
topic (the #244 follow-ups; options; rates; risk and credit; the mixed batches). Each finding that
was acted on was confirmed by grep or by reading the statement, and adjudicated here.

### Held, not merged

- **#275** re-exported two theorems of Mathlib's `Archive` (the birthday problem). It has no finance
  content, is the first non-`module` content file, and would have leaked the Archive's global
  `MeasureSpace (Fin n → Fin m)` instance into every `import MathFin`. The library depends on
  Mathlib and BrownianMotion only.
- **#284** recorded the contributor's own review process: an integration branch, local agent
  rules, local copies of the sources. Its counts were not main's, and some of its claims were false
  by the time it was read.
- **#270** named a Student-t VaR and ES, but no Student-t law is built or used:
  `studentTValueAtRisk μ σ xα := μ + σ·xα` is `gaussianVaR` with the quantile left free.
- **#271** was bookkeeping: `runningMax` is Mathlib's `partialSups`, and the Sharpe scale law is
  `sharpeRatio_scale_invariant`.
- **#277** stated `rfl`, `field_simp` and `Finset.sum_comm` identities as the clean price, bond and
  FX forwards, loan schedules and key-rate durations.
- **#281** transcribed Hagan et al.'s eq. 2.18 as a definition; its theorems were `div_pos` and the
  definition at `t = 0`.

The same review dropped, from merged pull requests: from #272, four modules (Gaussian exposure
profiles, collateralized exposure, DVA, FVA) whose theorems were `rfl`, `ring` or `max_le_max`
restatements and whose prose claimed an expectation nothing stated; and from #273, the defaultable
bond, which was `mgf_id_gaussianReal` at `−1` with the model only in prose.

### The standing first pass: prose against statement

The batch's prose was careful about scope in most files; the overclaims were concentrated.
- **A benchmark description outran its statement.** `mf-schwartz-futures-price` said `ln S_T`
  "solves the same mean-reverting SDE"; the entry proves the futures price for the Wiener
  representation, and the SDE bridge is cited.
- **A false generality claim.** `calendar_free_iff` called its statement "strictly more general
  than the economic setting". Its hypothesis `hw : ∀ k t, 0 < w k t` quantified over every real
  `t`, which with monotonicity on `ℝ` excludes every surface with `w → 0` as `t → 0⁺`, `w = σ²t`
  included: the flat Black–Scholes surface, and the case issue #104 names. The first round
  disclosed this; the second restated all three theorems and both entries on `t > 0`
  (`MonotoneOn … (Ioi 0)`, positivity there only), so `w = σ²t` is covered and `full` is
  honest.
- **A misclassification, and the first correction overclaimed.** #279 classed the SA-CCR effective
  notional as a `reduced_core` "only structurally analogous" to Basel's formula. In fact its
  two-bucket form is Basel's CRE52.57 interest-rate effective notional with one bucket empty
  (`1.4 = 2·0.7`, `0.6 = 2·0.3`). The first round of this review made the entry `full` on that
  ground; the second prose pass caught that this, too, claimed more than the Lean, since CRE52.57
  has three buckets and was never defined. `effNotionalIR` now defines the three-bucket formula,
  the entry proves `effNotionalIR_le_abs_add`, and `effNotionalIR_third_zero` and
  `effNotionalIR_second_zero` prove the reductions; `full` is honest. The README sentence #279
  added is gone.
- **Checks the Lean does not perform.** Heynen–Kat and Stulz claimed to be "cross-checked against"
  QuantLib and Rmetrics; Heynen–Kat said in–out parity is not a theorem (it is
  `knockIn_add_knockOut_eq_vanilla`) and pointed to a reflection argument `BarrierParity` does not
  contain.
- **Monotonicity read off a sign.** #261's prose said the call is worth less under a higher
  dividend yield while proving only the sign of a formula; `antitone_bsVDiv_q` and
  `monotone_bsPDiv_q` now prove it.
- **Smaller.** #250's title promised a forward smile the file never defines. `VasicekMarketPriceOfRisk`
  did not say its tilted measure reproduces the terminal marginal only and is not the risk-neutral
  measure. #268 called a single obligor's threshold migration a Gaussian copula. #260 stated the
  `ρ = −1` case and the `ρ²` dependence as if proved. Uniswap v3's "virtual" reserves were the real
  ones (whitepaper eq. 2.2). Several equation and page numbers named no source (#253); one cited the
  wrong author and title (#252). The source behind most of them is S. Bagaria, *Notes on Fixed
  Income Derivative Pricing* (lecture notes), now cited in one form; where the PR history did not
  name it, published references replace the numbers.
- References to the contributor's process (review rounds, an integration branch, a question for
  the maintainer, build-plan labels) are gone from shipped docstrings, and #278's own entry in this
  log is not merged: its `corpus 541` heading parses and would have moved the freshness anchor.

### Upgrades executed

- **One `bivariateNormalCDF`.** #262 and #266 each defined `MathFin.bivariateNormalCDF`, and the
  combined tree would not have built. TrancheLoss and the Gaussian copula consume
  `Probability/Gaussian/BivariateNormalCDF`; `posPart_Phi_sub_Phi` lives there once.
- **Consume, don't copy.** Component VaR on main's `marginalVariance` and
  `sum_riskContribution_eq_variance`; `integral_defaultDensity_zero` is
  `Cox.defaultDensity_antideriv`; GSR's bond price on a public antiderivative of `VasicekBondPrice`
  (it had shipped a known duplicate); `IndepFun.exp_mul` in place of two hand-built independence
  steps; one stationary-variance limit, `tendsto_vasicekSDEVariance_atTop` in `VasicekSDE`, for
  Schwartz (OUSpectral's private copy deleted).
- **A theorem where the prose had one.** The Poisson–Gamma mixture is now an iterated integral
  against `poissonMeasure` (it was the Gamma MGF at `z − 1`); `heynenKatA_rho_zero` factors the
  two-asset barrier into a one-asset price times a barrier factor; the dividend-yield
  monotonicity above; the subadditivity failure stated for the library's `valueAtRisk`.
- **Definitions are not results.** Deleted `rfl` and substitution theorems
  (`borrowRate_utilization`, `kirkSpreadPrice_eq_bsVGarman`, `fisher_identity`, two YoY
  corollaries, five forward-skew corollaries, `indexLinkedPrice_eq`, the `portfolioPgf` product,
  wrappers of `Submonoid.pow_mem`, `Matrix.charpoly_fin_two` and Mathlib's `condExp` API).
- **Names.** Mathlib order throughout (`hasDerivAt_…`, `continuous_…`, `tendsto_…`, `…_nhdsNE_…`);
  Ziegel spelled right in every identifier; the file `UniswapCurveMechanics` is `UniswapMechanics`,
  since Curve is not formalized; `OUSpectral` moved to `Foundations/`.
- The #244 follow-ups (#254–#257) close that review's backlog items 1 and 2 and part of 3: the
  expectation identity holds for the constructed process with no hypothesized `M`, for `B` with
  every path continuous (`itoDrift_expectation_identity_adaptedItoProcess`), and the bootstrap
  induction is stated at the
  prefix it is fed and instantiated with the FRA and swap strips.

### The second prose pass

At the maintainer's direction — claims of proof without Lean behind them, and disagreements
between Lean and prose, are not traded for coverage — a second, independent panel of six read
every docstring of the 59 modules the batch added or changed, the seven new entries, and this
batch's docs, against the statements, after the fixes above. Two mechanical checks ran first:
every name cited in backticks resolves to a declaration in MathFin, Mathlib or BrownianMotion
(`abs_le`, generated by `to_additive`, and the names of Solidity contracts and a QuantLib class are
the only non-matches), and every prose edit left the comment-stripped Lean unchanged. The pass
changed prose in 50 Lean files. What it found, by kind:
- **Hypotheses missing from the prose** — the most common: `κ ≠ 0` or `κ > 0`, `c ≠ 0`,
  `T₀ > 0`, `σ, S, K > 0`, `ρ² ≤ 1`, `η² = 1`, positivity of reserves, `debt > 0`, adjacent noise
  draws independent.
- **Readings stated as results.** An expectation under a given measure read as "the futures
  price" or "risk-neutral"; a defined closed form called "the price"; a Bayes ratio called a
  conditional expectation; `ouGen` called the OU generator; "solves the SDE" for a Wiener
  representation. Each is now labelled as a reading or an identification the library cites.
- **Unstated lemmas.** Covariance `ρ²` of the copula, triangularity of `ouGen`, uniqueness of the
  impermanent-loss reserves and of the kink point, continuity of Aave's kinked rate, maximality of
  the ratio-test step, the AM–HM half of the TWAP remark: each is now said to be unproved.
- **Names that claim more.** `kkt_optimizer_unique_of_posDef` (it states uniqueness of KKT
  points) is `kkt_point_unique_of_posDef`; the `…_uncond` theorems, which need `hBcont`, are
  `itoDrift_expectation_identity_adaptedItoProcess` and `…_of_adaptedItoProcess`, in
  `ItoFormulaAdaptedDriftConstructed`; `quadraticSqSum_tendsto_uncond` (which still assumes the
  hypothesized `M`) is `quadraticSqSum_tendsto'`; `AverageUniqueness`, which never defines the
  average, is `LabelUniqueness`.
- **Two corrections of this review's own first round.** The SA-CCR entry, made `full` in round
  one, claimed CRE52.57 while proving a two-term form: `effNotionalIR` now defines the three-bucket
  formula and the entry proves its bound. The calendar entries, disclosed in round one, are now
  restated on `t > 0`.
- **Main, outside the batch.** `VasicekSDEGaussian` and `mf-vasicek-sde-terminal-gaussian` said
  the terminal law is derived "from the SDE"; what is derived is the law of the Wiener
  representation, and that it solves the SDE is cited. The prose and the entry now say so.

### Lens gradients

- **Inspired math.** Exemplar: `integral_posPart_oneFactorPD_sub`, the LHP tranche loss read as a
  conditional probability and consumed by dominated convergence along main's large-pool limit.
  Next: the Student-t law (anchored at `ν = 1` to Mathlib's `cauchyMeasure`), so #270's VaR and ES
  can be stated at a law.
- **Coherence.** Exemplar: `covariance_rollPriceChange`, Roll's bid–ask bounce covariance, built
  entirely on Mathlib's covariance and independence API. Next: `BivariateNormalCDF` on Mathlib's
  `IsGaussian` and `multivariateGaussian`, with a `BivariateGaussianHyp` instance.
- **Zero slop.** Next: one Wiener-integral bond-price lemma for Vasicek, Hull–White and GSR; one
  `(k, w)` Black form for SVI, the local skew and calendar arbitrage; one linear-growth bound
  (four copies).
- **First principles.** Next: the Vasicek market-price-of-risk Girsanov density, which needs the
  joint law of `(B_T, ∫₀ᵀ e^{−κ(T−s)} dB_s)`; Kirk grounded against a lognormal pseudo-asset.
- **Idiomatic register.** Generic names in root `MathFin` (`uniqueness`, `qpObj`, `kFromPhi`) and two
  lemmas in Mathlib's `ProbabilityTheory` namespace should move into their modules' namespaces.

### Ranked backlog

1. The Student-t law, then VaR and ES at it (#285; reopens #270) — delivered 2026-10-29 (#270). [done: #270]
2. `BivariateNormalCDF` on Mathlib's Gaussian API; the copula bridged to the one-factor default
   model, with one parametrization of `ρ` (#286). [done: `BivariateNormalCDF.lean`]
3. One Wiener-integral bond-price lemma (Vasicek, Hull–White, GSR); Gaussian EPE and PFE stated at
   the law once (#259's `expectedExposure_gaussian`), then collateralized EPE under a margin period
   (#287). [done: #287]
4. Calendar arbitrage: generalize the martingale step to any convex payoff, and connect the
   `t > 0` statements to the local-variance characterisation. [#318]
5. The Vasicek Girsanov density with `vasicekBondB` as a covariance (#288); the Cox protection leg
   as an expectation, `cox_cdf_timeVarying` with `integral_indicator_Iic_eq` (#289). [done: `Cox.lean`]
6. Retire or demote the conditional route of `ItoFormulaAdaptedDrift`, now that
   `_of_adaptedItoProcess` reduces it to `hBcont`; its 26 root names into a namespace (#290). [done: #290]
7. The real theorems behind #277 and #281 (forward prices from `forward_price_from_no_arbitrage`,
   #108; key-rate durations as a derivative identity, #69; the SABR `K → f` limit and backbone law,
   #100), if those PRs come back. [#100]

### Evidence

`lake build` and `lake lint` are green on runners for the merged tree after each round (the
first round's fixes, then the second pass's `effNotionalIR`, the calendar restatement and the
renames). The ledger sweep re-verified every entry whose inputs changed: 544 fresh, none stale or
missing. The python gates pass, including `tests/test_attribution.py` with full history;
`.mailmap` maps Yang Ye's second address. `AxiomAuditGen` and `formalization.yaml` are
regenerated at corpus 544.

After the batch, BrownianMotion moved from `0d5b6eb` to `a7ad7af`, its master: six commits, of
which the only Lean change reorders the variables of four lemmas in `Auxiliary/Martingale.lean`,
none cited here. Its master pins the same Mathlib (`0434c03`), Lean (`v4.33.0-rc1`) and every
shared dependency as this library, so Mathlib does not move. The ledger was re-verified in full
(all 544 entries) at the new pin. Mathlib master (Lean `v4.36.0-rc1`) was checked for the gaps
the library fills itself — the `tanh` derivative, the Gamma MGF and convolutions, `erf`/`erfinv`
and `Φ⁻¹`, the Hermite ODE, `Lᵖ` dominated convergence, Riemann sums, the Student-t law — and
none is filled there yet.

## 2026-10-15 — corpus 537 — #245: the CIR loadings solve their term-structure equations

Scope: `Models/Rates/CIRRiccati` by Alfredo Garcia (@oxarbitrage), merged with its two commits
intact, and its two `full` entries, `mf-cir-bond-loading-riccati` and `mf-cir-bond-level-loading`.
CI ran green on the pull request, and `build.yml` ran on the merged tree. A first single-reader pass
found nothing beyond one golf; the three-agent panel the protocol asks for (lenses 1, 5 and 8;
2 and 4; 3, 6, 7 and the first pass) found the rest, each finding confirmed by grep before it was
applied.

### Standing first pass: prose against statement

No overclaims. The module docstring, the docstrings, both descriptions and both scopes state the
two equations, `B(0) = A(0) = 0`, the hypotheses (`κ² + 2σ² > 0` for `B`, `σ ≠ 0` for `A`), and
that the bond price `𝔼[exp(−∫₀ᵀ r_s ds)]` is not derived. The two reductions the docstrings name
hold: with `x = e^{γT} − 1`, `D² − 2κxD − 2σ²x² = (γ² − κ² − 2σ²)x² + 4γ²e^{γT}` and
`(κ + γ)D/2 − (γ + κ)γe^{γT} = (κ² − γ²)x/2`. Both hypotheses are also necessary: at `κ = σ = 0`,
`B` is `0/0 = 0` while the equation demands `B' = 1`, and `σ ≠ 0` is needed unless `κθ = 0`. Two
gaps in clarity, both fixed: nothing said that `cirBondA` is the log of the factor `vasicekBondA`
and Brigo–Mercurio call `A`; and `docs/coverage.md` used `D(T)` undefined and named
`vasicekDeterministic_solves_ODE`, the mean-rate equation, as the parallel, where the Vasicek
counterpart of `B` is `vasicekBondB`.

### Upgrades executed

- **Names.** `cirBondB_hasDerivAt` and `cirBondA_hasDerivAt` are now `hasDerivAt_cirBondB` and
  `hasDerivAt_cirBondA`: Mathlib's order, and that of every other `FixedIncome` module and of the
  sibling `hasDerivAt_riccatiCoeff`. The names ship in the published dataset, so they changed before
  a release. `κ`, which only the conclusion determines, is explicit in the `A` lemma.
- **One derivation each.** Both proofs derived `D′`, `γ² = κ² + 2σ²` and `γ > 0`; these are now
  `hasDerivAt_cirDenom`, `cirGamma_sq` and `cirGamma_pos`, and the derivative of `t ↦ e^{γt}` is one
  private lemma. The `field_simp` and `linear_combination` steps are unchanged.
- `hF`'s `have := …; simpa using this` is `simpa using …`, and the curated `AxiomAudit` entry is
  dated and states its hypotheses.
- The copyright lines of `CIRRiccati` and of `PricePathDrift` (#228) named the maintainer, copied
  from a neighbouring header. Both now name their author, which `tests/test_attribution.py` checks.

### Lens gradients

- **Inspired math.** Exemplar: `hasDerivAt_cirBondB` holds at every real `T`, for either sign of `κ`
  and at `σ = 0`; `full` sits where `mf-vasicek-deterministic-ode` and `mf-mm-riccati` do, and the
  descriptions state their scope. Next: `V(τ, r) = exp(A − B·r)` solves the CIR bond equation
  `∂_τV = κ(θ − r)∂_rV + ½σ²r∂²_rV − rV` with `V(0, ·) = 1`. That is calculus, not Feynman–Kac; the
  two entries are its two halves, and it is the interface #63 needs.
- **Coherence.** Exemplar: Mathlib's derivative calculus only, each proof closed by one certificate
  that uses `γ² = κ² + 2σ²` once. Reusing `riccatiCoeff` would be a contortion: CIR's `B` is a
  time-shifted reparametrisation of it that needs `σ ≠ 0` (the Möbius form
  `2 tanh(γT/2) / (γ + κ tanh(γT/2))`), so the direct proof stays. Next: the bridge
  `cirBondB κ 0 = vasicekBondB κ`, true for every `κ`, in `Bridges/` so that this module keeps its
  Mathlib-only import.
- **First principles and elegance.** The closed forms are verified, not derived. Next:
  `u = e^{−(κ+γ)T/2} D / (2γ)` solves `u'' + κu' − ½σ²u = 0` with `u(0) = 1` and `u'(0) = 0`; then
  `B = (2/σ²) u'/u` and `A = −(2κθ/σ²) log u`, so `A' = −κθB` is a `const_mul` corollary and `B`'s
  equation is one linearization lemma whose other instance is `riccatiCoeff`.
- **Architecture.** `cirBondA κ θ 0` is a junk value, while as `σ → 0` the loading tends to the
  deterministic `−θ(T − vasicekBondB κ T)`. So #63 should define its `A` as the integral
  `∫₀ᵀ (½a₀B² − b₀B)` rather than adopt this closed form; uniqueness for its system can reuse the
  Grönwall lemma `SDEUniqueness` already uses.
- **Idiomatic register.** Left as they are, since no Lean was in the loop: `hfun … := rfl` with
  `rw`, `unfold cirDenom at *` where `at hD ⊢` would do, and a `hF0` that may be unused.

### Ranked backlog

1. The bond equation for `exp(A − B·r)`, and CIR as the first non-Gaussian instance of #63. [done: `AffineTermStructurePDE.lean`]
2. Derive the loadings through `u`; `A' = −κθB` then follows from `HasDerivAt.log`. [#302]
3. The `σ = 0` bridge to `vasicekBondB`, in `Bridges/`. [done: `cirBondB_zero_vol`]
4. A first consumer: the CIR forward curve, through `rate_eq_neg_log_deriv`. [#302]
5. The remaining golf in the two proofs, with `lean-check` in the loop. [#302]

## 2026-10-14 — corpus 535 — #244: the Itô–drift expectation, Hull–White, Monte Carlo, Cox, CMS, bootstrapping

Scope: the eight modules of #244 by Yang Ye (@leafyoung), merged with its three commits intact:
`Probability/Brownian/Ito/ItoDriftExpectation`, `ItoFormulaAdaptedDrift`, `ItoIntegralCrossHorizon`,
`HullWhiteCalibration`, `MonteCarloPricer`, and `Models/Credit/Cox`, `CMS`, `Bootstrapping` — about
10.5k lines. No corpus entries; the corpus stays at 535. CI never ran on the pull request
(workflows from a first-time contributor wait for approval), so `build.yml` was run on the merged
tree. Three read-only agents read the prose against the statements (Hull–White and Monte Carlo;
Cox, CMS and bootstrapping; the three Itô files) and checked usage and duplication by grep; each
finding was confirmed against the source before it was applied.

### Getting it to build

- `ItoFormulaAdaptedDrift` declared `expectation_pathIntegral_eq` a second time and re-proved the
  constant-coefficient identity as `itoDrift_expectation_identity`; the umbrella imports both
  modules, so the root failed. It now imports `ItoDriftExpectation`.
- Seven signatures relied on `autoImplicit` (`B`, `S_0`, `K`, `E`, `hB`), which this library turns
  off. Each now binds what the elaborator used to insert.
- `lake lint`: one underscore def (`cdsFairSpread_TV`, now `cdsFairSpreadTV`) and seven unused
  arguments. Four theorems redeclared hypotheses their section already `include`d, so they took them
  twice and their callers passed them twice; three binders were never used. Without `v ≤ T`,
  `mul_trueIncr_expect_eq_zero` now holds for every `u ≤ v`.

### Standing first pass: prose against statement

All findings are applied.
- **A conditional headline.** `itoDrift_expectation_identity_adapted` assumes `M`, a
  `natFiltration`-adapted version of the Itô integral (`=ᵐ` at every `t`), and `X = c + ∫β + M` with
  every path continuous, which forces every path of `M` to be continuous. No lemma in the library
  supplies such an `M` for general `δ`: the continuous modification is continuous only almost surely,
  and the everywhere-continuous one is adapted only to `augFiltration`. The prose called `X` "defined
  (not hypothesized)" and the result the expectation form for "a genuine Itô process".
- **Definitions read as theorems.** The Hull–White short rate and its integral are Wiener
  representations by definition — the SDE and the time-order swap are modelling bridges, as
  `VasicekBondPrice` says of its own. The Cox CDS legs are defined integrals, never tied to the default
  time. The CMS headline is Jensen's inequality for any nonnegative `W` under `Qᴬ`, not the convexity
  adjustment `𝔼^{T_p}[S_T] − S₀`.
- **A false claim and a false mathematical aside.** Monte Carlo consistency was said to cover
  antithetic pairs, which are not pairwise independent; a vector-valued CLT was said to "compose
  coordinate-wise".
- **A vacuity risk, disclosed.** The bootstrap induction quantifies its hypotheses over every prefix
  list with fixed brackets; the file's FRA and swap roots move with the prefix, so no instrument here
  is shown to meet them. The module had called the self-repricing of the curve machine-checked.
- Smaller: Hull–White's `mean` states the deterministic part, not `𝔼[r_t]`; its affine form is the
  time-0 one; `reprices_curve` needs `r₀ = f(0,0)`; Mathlib does have interval Fubini (the obstacle
  was the triangle). CMS strip weights are positive only when `P₀ + C > 0`, which the identity does
  not assume. Cox's results need a continuous, everywhere-positive intensity and `t ≥ 0`, and its
  mixing identity is Fubini with no default time in it. The cross-horizon module's "no lemma relates
  two horizons" overlooked the infinite-horizon process. "`f ∈ C³`" was three times differentiable
  with bounded derivatives.
- References outside the repository (a workspace pin, a "mission", a "research addendum", design
  dispatches, `GyongyScratch.lean`), to names that do not exist (`itoProcX`, `stepIncrSq_le`, a
  `DiscreteIto` namespace), and two "documented remaining gaps" documented nowhere are gone.

### Upgrades executed

- One copy of the stage-1 Fubini and of the constant-coefficient identity, in `ItoDriftExpectation`.
- Dead code removed: `cmsStrip_weight_pos`, two threshold bridges and an unused `have` in
  `Bootstrapping`, and two unused hypotheses of `Cox.defaultSurvival_const`.
- `ring` → `ring_nf` where only `ring`'s fallback closed the goal.

### Lens gradients

- **Coherence.** Exemplar: `MonteCarloPricer` consumes Mathlib's strong law and CLT instead of
  re-deriving them. Next: `Bootstrapping`'s bisection engine duplicates `Probability/Analysis/Bisection`
  verbatim, so two `bisectMid` constants sit under the umbrella; Hull–White's kernel, its `L²` lemmas
  and the short-rate law duplicate `VasicekSDEGaussian`; `driftPrim` and its lemmas duplicate
  `AdaptedDrift.driftPath`, and `abs_driftPath_sub_le` is declared both in `MathFin` and in
  `MathFin.AdaptedDrift`; Cox's `riskyAnnuity_eq` repeats Hull–White's `integral_exp_neg_eq_bondB`,
  and its exponential tail is a fourth copy.
- **Architecture.** `ItoFormulaAdaptedDrift` proves the expectation form from the discrete formula,
  in about 6k lines; for the process the library constructs it would be a short corollary of
  `ito_formula_adapted`, centering and Fubini. Its 26 public names sit in root `MathFin`.
- **Zero slop.** Nine `maxHeartbeats` raises, six of them at 1.6M (main had two, at 1M and 800k); dead
  private code in the adapted file (`crossTerminal_isometry`, `errorIncr_sq_eq_band`, …); put/call
  pairs in Monte Carlo that one payoff-generic lemma would cover; `calibMean` is `mean_eq_forward`
  under a stronger hypothesis.
- **Idiomatic register.** `mconsist`, `mMeq_frozen`, theorem names in lowerCamelCase
  (`incrementEnergy`, `calibMean`), `fraRoot_agrees_with_pin`; `taylorRemainderSum_tendsto` still
  takes `hBmeas` twice.

### Ranked backlog

1. **Make the adapted headline unconditional**: construct a `natFiltration`-adapted, everywhere
   continuous `M` (or restate over `augFiltration`), or prove the expectation form as a corollary of
   `ItoFormulaAdapted.ito_formula_adapted` and retire the conditional route. [done: `ItoFormulaAdaptedDriftConstructed.lean`]
2. **Bootstrapping**: state the induction's hypotheses at the prefix the recursion feeds in,
   instantiate `boot` with the FRA and the swap, and switch to `Probability/Analysis/Bisection`. [done: `Bootstrapping.lean`]
3. **Dedupe** against `VasicekSDEGaussian`, `AdaptedDrift`, a shared exponential-discount lemma, and
   one payoff-generic Monte Carlo consistency and CLT. [#320]
4. **CMS**: the change of measure from `Qᴬ` to the payment-date forward measure, for the adjustment
   itself; until then, consider renaming `cms_adjustment_nonneg`. [#303]
5. **The adapted file**: its own namespace, the dead code, and the heartbeat raises. [done: #290]
6. **Benchmark entries** for the headline results — the contributor asked whether rows are wanted. [done: the headline corpus entries (`mf-ito-drift-expectation-constructed` and others)]

## 2026-10-08 — corpus 535 — the variance swap on one process, under one measure

Scope: corpus 530 → 535, one rung, the first two items of the corpus-530 backlog.
`mf-jump-diffusion-terminal-law`, `mf-jump-diffusion-log-contract-on-process`,
`mf-jump-diffusion-log-contract-below-discrete-swap`, `mf-black-scholes-log-contract-discrete-swap`
and `mf-merton-log-contract-variance` added; `mf-jump-diffusion-variance-swap-vs-log-contract`
restated on the process. One read-only reviewer read the prose against the statements and
re-derived the five formulas by hand; all hold. One CI run went red, on two elaboration details
recorded below.

### Standing first pass: prose against statement

All findings are applied.
- **A cross-reference to the wrong statement.** The Black–Scholes entry cited
  `mf-variance-swap-equivalence` for the finite-`n` realized variance, which that entry does not
  state; it now cites `expected_bsLogPrice_equipartition_sum`, proved separately on `ℝ` time, and
  the limit.
- **The sign of the bias without `Λ > 0`.** `integral_jumpBias_nonpos` and `integral_jumpBias_neg`
  bound `E[e^J − 1 − J − J²/2]`, the bias per unit of `2Λ`; the module doc and coverage called it
  the bias, which is `0` at `Λ = 0`, and dropped the moment-generating-function hypothesis of the
  strict lemma.
- **Merton called a corollary on the process.** `mertonJump_logContract_variance` is a statement
  about the law; no Merton `JumpDiffusionProcess` is constructed. Umbrella, curated audit, roadmap
  and bridges now say "at the level of the law".
- **A pointer in the wrong direction**: coverage sent readers to the next section for one above,
  and still listed the log contract on the process as not covered.
- Wording: "agree" for "agree in the limit"; "the fair strike" now disclosed as an interpretation
  with no swap contract formalized; `F` defined where used; "crash jumps" replaced by
  `Λ > 0` and `ν{J < 0} ≠ 0` wherever it was a claim; "per unit time" for "scaled as a variance
  rate"; "the measure `P`" for "a measure `P`" in an incomplete market.

### Upgrades executed

- **One process, one measure.** The pricing measure is a hypothesis, the martingale property of
  `e^{−rt}Se^{X_t}`, which `martingale_iff` turns into the drift; the law of `X_T`
  (`JumpDiffusionProcess.hasLaw`) carries the law-level log contract to the process. The
  corpus-530 headline mixed a law-level contract with the realized variance of a process of free
  drift; that theorem is gone, replaced by the process statements.
- **The identity at every `n`, not only the limit.** The log contract minus the expected realized
  variance per unit time is the jump bias less `(b + ΛE[J])²T/(n + 1)`; the limit and the sign
  results at every sampling frequency are corollaries of it.
- **The sign of the bias as facts about `ν`** (`integral_jumpBias_nonpos`, `integral_jumpBias_neg`),
  which `jumpDiffusion_logContract_le_variance` and `_lt_variance` now consume instead of proving
  it inline.
- **The two models in Lean.** Black–Scholes through the Brownian bridge (`Λ = 0`), and Merton's
  Gaussian jumps through `integral_exp_mertonJump` and `mertonJump_compensated`.
- `JumpDiffusionProcess.integral_exp` is read off the law of `X_t` instead of its own a.e.
  argument.
- **Red run, recorded in `docs/patterns.md`.** A constant `2 * Λ * ∫ …` with no real-valued leaf
  elaborated in `ℝ≥0`; and a section's instance variable is not included in a theorem whose
  statement omits one of its parameters (the filtration), so that parameter is now explicit.

### Lens gradients

- **First principles.** Exemplar: the pricing measure as a hypothesis on the process.
  Next: the Esscher measure on the process, the case this rung discloses as not covered.
- **Coherence.** Exemplar: Black–Scholes as the `Λ = 0` case on the process. Next: one partition
  shared with the Black–Scholes files on `ℝ` time, so `expected_bsLogPrice_equipartition_sum`
  becomes a corollary too.
- **Concept clarity.** Exemplar: the finite-`n` identity names both biases, the jumps' and the
  sampling's. Next: the realized variance itself, not only its expectation.

### Ranked backlog

1. **Non-concentration.** `Var[RV_n] → ΛE[J⁴]T` (independence of the increments, `κ⁽⁴⁾(0)`), the
   reason the `L²` theorem of `VarianceSwapDriftImmunity` has no constant counterpart with jumps. [#304]
2. **One partition** for both realized variances (`unifPart` in a light Foundations file). [#307]
3. **The Esscher measure on the process**, after which the variance swap under it follows from
   this rung with the tilted characteristics. [#134]
4. Carried over from corpus 530: `HasLaw.integrable_comp`; weaker moment hypotheses; Carr–Madan
   under the law; the ForMathlib staging. [#304]

## 2026-10-08 — corpus 530 — convexity in the strike, and variance swaps with jumps

Scope: corpus 517 → 530, two rungs.
- Convexity in the strike (corpus 522): `mf-call-price-convex-in-strike`,
  `mf-jump-diffusion-density-positive`, `mf-jump-diffusion-call-convex-strike`,
  `mf-black-scholes-call-strictly-convex-strike` and `mf-merton-call-strictly-convex-strike`. New
  file `Models/Jumps/JumpDiffusionStrikeConvexity.lean`.
- Variance swaps with jumps (corpus 530): `mf-log-contract-any-law`,
  `mf-jump-diffusion-log-return-mean`, `mf-jump-diffusion-log-return-variance`,
  `mf-jump-diffusion-log-contract`, `mf-jump-diffusion-log-contract-jump-bias`,
  `mf-jump-diffusion-log-contract-downward-jumps`, `mf-jump-diffusion-realized-variance` and
  `mf-jump-diffusion-variance-swap-vs-log-contract`. New files `Models/Jumps/JumpDiffusionMoments.lean`
  and `Models/Jumps/JumpDiffusionVarianceSwap.lean`.

Four read-only reviewers: one on the strict-convexity rung, acted on in its own commit, and three on
the variance-swap rung (lenses 1, 3 and 8 with a mathematical-finance referee; lenses 2, 4 and 6;
the prose against the statements, which also read the strict-convexity fixes). None found an error
in a Lean statement; each identity was re-derived by hand. One CI run went red in the period, on a
dot chain missing an opening parenthesis; `docs/patterns.md` records it.

### Standing first pass: prose against statement

All findings are applied.
- **"Disagree" was claimed and not proved.** The headline entry was named "With Jumps the Variance
  Swap and the Log Contract Disagree"; its docstring said the swap "is not the log contract", the
  module title said the log contract "no longer prices the variance", and `VarianceSwap.lean` said
  the gap is "no longer half the variance". The statement gives the limit `2ΛE[g(J)]`,
  `g(x) = eˣ − 1 − x − x²/2`, which is `0` when `Λ = 0`, and, `g` having the sign of `x`, also
  for some two-sided jump laws with `Λ > 0` (`ν = pδ₁ + (1 − p)δ₋₁` at `p ≈ 0.377`). The entry is
  now "With Jumps the Log Contract Misses the Variance Swap by the Jump Bias", the prose says
  "differs by", and the strict claim is proved where it holds (below).
- **"Exceeds by" and "above by" a quantity that is `≤ 0` in the main case**, crash jumps: two
  docstrings, a description, coverage, and the curated audit, whose comment contradicted itself.
  Now "differs from … by" or "minus … is".
- **"Below" for a `≤`**, in the coverage safe wording and the headline description. Now "at most",
  and "strictly below" only under the hypotheses of the strict theorem.
- **"Fine partitions" where only equipartitions are proved**, and the module doc did not say that
  `JumpDiffusionProcess` is a hypothesis structure.
- **Which measure.** "The law of `X_T` under a pricing measure" passed over incompleteness: a
  pricing measure that moves `Λ` or `ν`, such as Esscher's, is not covered, since `X` shares `σ`,
  `Λ` and `ν` with the contract. And "the realized variance does not depend on the drift" is false
  at finite `n`; only the limit is drift-free. Both are now said.
- **"No replication argument is formalized"** overlooked the pointwise Carr–Madan strip
  (`carrMadan_log_spanning`). Now: the strip exists, its expectation under the jump law does not.
- **The roadmap's next step was false.** "Realized variance in `L²` as in
  `VarianceSwapDriftImmunity`": with jumps `E[(RV_n − c)²] → ΛE[J⁴]T > 0` for every constant `c`,
  since `Var[RV_n] = (n + 1)·Var[Y_h²]` and `Var[Y_h²] = ΛE[J⁴]h + O(h²)`. The `L²` limit is the
  random quadratic variation `σ²T + Σ_{i≤N_T} J_i²`. Coverage and the roadmap now say so, instead
  of sending a session after a false statement.
- **"Is worth" and "prices" under an arbitrary law**, in an entry that says no model is assumed.
  Now "expected payoff", the forward value when the law is a pricing law.
- **Cumulants are not moments.** "The moments are the derivatives of the cumulant generating
  function": the mean and the variance are; the second moment follows from them.
- **"A term of third order in the jump sizes"** is a gloss that fails for large jumps. Now "whose
  integrand vanishes to third order at `0`".
- **Bridges** cited row labels that exist nowhere ("Lévy-exponent rung", "Process row") and dropped
  hypotheses (`E|Y|` and `E[e^Y]` finite, `S > 0`, the moment-generating function near `0`).
- **The strict-convexity rung.** Its reviewer found that the two proofs of the sign of the
  lognormal density, presented as independent, share their root (`ϕ ≥ 0`, inside
  `bs_call_formula`), that `StrikeGreeks` claimed a dependency that does not exist, and stale
  prose; all fixed in that rung's commit. Left over, and fixed here: `ConvexPricingFunctional`
  still derived implied-PDF nonnegativity "in the limit" of its finite-state statements and called
  the state prices a law (they are a finite measure, so is `StrikeConvexity`'s "finitely supported
  law"); `StrikeGreeks` had the sign of the digital's strike derivative backwards;
  `architecture.md` listed Breeden–Litzenberger as load-bearing on `ConvexPricingFunctional`,
  which only `PricingKernel` imports; `docs/patterns.md` said "three" scales twice beside "four".
- **A correction to the corpus-517 record.** Its first-principles gradient said that integration
  against a law preserving convexity was "formalized nowhere". Mathlib's
  `integral_convexOn_of_integrand_ae` existed; `convexOn_integral_call` is now that lemma applied
  to the payoff.

### Upgrades executed

- **The strict claim, where it is true.** `Real.exp_lt_quadratic_of_neg` (`strictMonoOn_of_deriv_pos`
  with `Real.add_one_lt_exp`) and `jumpDiffusion_logContract_lt_variance`: if `Λ > 0`, `J ≤ 0` and
  `ν{J < 0} ≠ 0`, the log contract is strictly below the variance per unit time
  (`integral_pos_iff_support_of_nonneg_ae`). The downward-jumps entry states both inequalities.
- **Law-level facts in the law's file.** The transfer of exponential moments (an inclusion of
  `integrableExpSet`s, with `interior_mono` for the interior), the cgf near `0`,
  `hasDerivAt_jumpDiffusionExponent` and the forward at the compensated drift
  (`integral_exp_jumpDiffusionIncrementLaw_of_compensated`) moved to `JumpDiffusionProcess.lean`.
  `JumpDiffusionIdentifiability` and `JumpDiffusionEsscher` dropped their inline copies of the
  transfer, which they could not import from the swap file, and `JumpDiffusionIncompleteness` its
  copy of the forward computation.
- **The moments in their own file, on Mathlib's tools.** `JumpDiffusionMoments.lean` states the
  cumulants per unit time as facts about `κ` (`deriv_jumpDiffusionExponent_zero`,
  `iteratedDeriv_two_jumpDiffusionExponent_zero`), with `τ` taken out by Mathlib's
  `deriv_mul_const_field` and `iteratedDeriv_mul_const_field`. The variance is
  `variance_tilted_mul` at `0` and the second moment `variance_eq_sub`, replacing two routes that
  ran the same rewrite chain through `iteratedDeriv_two_cgf` and `iteratedDeriv_two_cgf_eq_integral`.
- **The gap as a lemma.** `integral_logContract_of_integral_exp`: when the forward is the mean, the
  log contract's expected payoff is `rτ − E[Y]`, which the prose had claimed;
  `jumpDiffusion_logContract` is that plus the mean.
- **The library's hypothesis convention.** `hb : b = r − σ²/2 − Λ(E[eᴶ] − 1)` (and `hc` in the
  process theorem), as in `JumpDiffusionOptionPrices`, instead of the compensated drift written
  into the law eight times; `r` and `σ` are now inferred. `hν1` is dropped where `J ≤ 0` implies it
  (`integrable_exp_of_ae_nonpos`).
- **The equipartition skeleton, lifted.** `integral_sum_comp_increment_equipartition`: for any
  process whose increment laws depend only on their length, `E[∑ f(ΔX)] = (n + 1)·∫ f dμ(T/(n + 1))`.
  The realized variance is the case `f = y²`. Only the increment laws are used, which the old proof
  showed and its statement hid. One `hstep` serves the two order facts, and a dead `have` is gone.
- **Register.** `simpa using` for `have`, `norm_num at`, `exact` (twice); `filter_upwards` and
  `interior_mono` for the eventually-membership boilerplate; `Tendsto.const_add` for a
  constant-limit `have`; the two pointwise facts of `integral_logContract` stated as its docstring
  names them.
- **Sources.** Broadie & Jain (2008), on jumps and discrete sampling in variance swaps, is cited by
  the realized-variance and swap entries.
- Declined, with reasons:
  - `unifPart` as the partition: `QuadraticVariationL2` is a heavy import for a law-level file. Its
    API goes to a light Foundations file first (backlog).
  - A `MathFin/ForMathlib/` staging for the root-namespace `Real.exp_*_quadratic_*` and
    `StrictConvexOn.smul`: the directory does not exist yet (backlog).
  - `HasLaw.integrable_comp`, a Mathlib gap with five hand-rolled uses: a change of its own across
    those five files (backlog).
  - A `logContract` definition: the corpus statements would stop being self-contained.

### Lens gradients

- **Inspired math.**
  - Exemplar: one mechanism, `κ` as the cumulant generating function per unit time, gives the mean
    and the variance as `κ'(0)τ` and `κ''(0)τ`, the jump-diffusion form of
    `variance_id_gaussianReal`.
  - Next: the non-concentration `Var[RV_n] → ΛE[J⁴]T`, the reason the Black–Scholes `L²` theorem
    has no constant counterpart with jumps.
- **Coherence.**
  - Exemplar: `variance_tilted_mul` and `variance_eq_sub` consumed instead of a re-derived chain.
  - Next: the `Λ = 0` and Merton cases in Lean, which today are prose links to
    `VarianceSwapEquivalence` and Merton's model.
- **Zero slop.**
  - Exemplar: the lifted skeleton; three upstream files lost inline copies.
  - Next: `HasLaw.integrable_comp`.
- **Architecture.**
  - Exemplar: facts about the law live in the law's file, where every consumer can import them.
  - Next: one uniform partition for the Black–Scholes and jump-diffusion realized variances.
- **First principles.**
  - Exemplar: the forward-mean defect `e^{−rτ}E[e^Y] − 1` is a term of the model-free formula, not
    a hypothesis.
  - Next: the log contract on the process, with the martingale property of the discounted price as
    the hypothesis and `martingale_iff` deriving the drift; "which measure" then becomes a
    hypothesis instead of prose.
- **Idiomatic register.**
  - Exemplar: the hypothesis convention matched across the jump layer.
  - Next: deep dot chains written with `|>.`, the remedy `docs/patterns.md` gives for the red run.
- **Concept clarity.**
  - Exemplar: the realized-variance description: the finite-`n` formula, the limit, the drift, the
    Black–Scholes case and the hypothesis disclosure each trace to the statement.
  - Next: the sign of the bias for two-sided jump laws, whose leading term `(Λ/3)E[J³]` ties the
    log contract to the skew.
- **Beautiful math.**
  - Exemplar: `jumpDiffusion_logContract_le_variance`: the bias identity, a pointwise inequality and
    `integral_nonpos_of_ae`. The argument is the statement.
  - Next: the headline for one process under one measure (backlog 1).

### Ranked backlog

1. **The log contract on the process.** Hypothesis: `t ↦ e^{−rt}Se^{X_t}` is a `P`-martingale.
   `martingale_iff` gives the drift; `h.law 0 T` and `h.zero` give the law of `X_T`. The headline
   becomes "log contract − `E_P[RV_n]/T` → bias, `< 0` for crash jumps" for one process under one
   measure. [done: `JumpDiffusionVarianceSwap.lean`]
2. **The `Λ = 0` and Merton cases in Lean.** For Brownian motion, through
   `IsFilteredPreBrownian.jumpDiffusionProcess`: the realized variance, and log contract minus
   realized variance → `0`. For `ν = N(m, δ²)`: `σ² + 2Λ(e^{m+δ²/2} − 1 − m)` against
   `σ² + Λ(m² + δ²)`. [done: `IsFilteredPreBrownian.logContract_realizedVariance`, `mertonJump_logContract_variance`]
3. **Non-concentration.** `Var[RV_n] → ΛE[J⁴]T` from the independence of the increments
   (`IndepFun.variance_sum`, `HasLaw.variance_eq`) and `κ⁽⁴⁾(0) = ΛE[J⁴]`; hence no constant `L²`
   limit when `Λ > 0` and `ν ≠ δ₀`. [#304]
4. **One partition.** `unifPart` and its API in a light Foundations file. The Black–Scholes
   equipartition files and this one are then restated on it through
   `integral_sum_comp_increment_equipartition`. [#307]
5. **`HasLaw.integrable_comp`** and its five consumers. [#306]
6. **Weaker hypotheses.** The mean from `E|J| < ∞` and the variance from `E[J²] < ∞` (Wald and
   compound-Poisson moments). This admits heavy-tailed crash laws in the downward-jumps theorem. [#304]
7. **Carr–Madan under the law.** The expectation of `carrMadan_log_spanning` under the
   jump-diffusion law: the price of the log contract as an option portfolio. [#304]
8. Carried over from corpus 517:
   - the lognormal law first class (`gaussianReal_map_mul_exp`);
   - Merton's density in log-return form;
   - pricing any claim against the density;
   - `0 < mertonTerminalPDF` and an open-set positivity instance;
   - upstream to Mathlib through a ForMathlib staging, now also with
     `Real.exp_le_quadratic_of_nonpos`, `Real.exp_lt_quadratic_of_neg` and `StrictConvexOn.smul`. [#304]

## 2026-10-08 — corpus 517 — Merton's series in the strike, kinks, and the law of the price

Scope: corpus 506 → 517, three rungs.
- Merton's digital and density (corpus 509): `mf-merton-strike-derivatives`,
  `mf-jump-diffusion-merton-digital` and `mf-jump-diffusion-merton-density`. New file
  `Models/Jumps/MertonStrikeGreeks.lean`.
- Kinks (corpus 513): `mf-call-strike-differentiable-iff-no-atom`,
  `mf-jump-diffusion-call-differentiable-iff`, `mf-jump-diffusion-call-kink` and
  `mf-cash-digital-strike`.
- The law of the price as a measure (corpus 517): `mf-price-law-change-of-variables`,
  `mf-jump-diffusion-price-law`, `mf-black-scholes-price-law` and `mf-merton-price-law`.

Three read-only reviewers, one per rung; the third also read the prose of the fixes made for the
second. None found an error in the Lean. Five CI runs went red in the period, all on elaboration
details, each now in `docs/patterns.md`: a `:= by` followed by a term, an anonymous constructor
under a type ascription, `zero_le` taking its argument implicitly, `rw` blind inside a
beta-redex, and an order lemma elaborated for dot notation before its carrier was known.

### Standing first pass: prose against statement

All findings are applied unless marked otherwise.
- **Merton's digital needs the compensated drift; the prose named none.** The module doc of
  `MertonStrikeGreeks.lean` and the description of `mf-merton-strike-derivatives` read as if the
  digital identity held at any drift. They now say which identity needs which drift.
- **Two docstrings dropped `k > −1`**, which their statements require.
- **A bare definition carried a model claim.** The docstring of the Poisson mixture of lognormal
  formulas called it "the density of the price"; that is a theorem about Gaussian jumps, so the
  docstring now points to it, and the definition is `mertonTerminalPDF` after its summands.
- **"On the neighbourhood k > 0 of K"** used the jump mean `k` for the strike variable. Now
  "(0, ∞)".
- **A scope cited a lemma its entry did not state.** `mf-merton-strike-derivatives` now states the
  strike derivative of the digital series as a conjunct.
- **Four outward-facing descriptions became false when the kink rung landed.** "With `σ ≠ 0` there
  are no atoms" fails at `τ = 0`, where the law is `δ₀` and the call has a kink at `S`. And the
  left strike derivative, described as "not formalized", now is. All four now state `τ > 0` or
  point to the kink entries.
- **A non sequitur.** "The identity holds at every drift because `r` enters the series only through
  `d₂`" gave the wrong reason. The density does not involve `r`, and every drift is the
  compensated drift for `r = b + σ²/2 + Λk`. Fixed in the docstring, the description and coverage.
- **The kink safe wording dropped the finite mean.** Without it the Bochner call price is
  identically `0` and both claims fail.
- **"A kink there" pointed at `bτ`**; the kink is at the strike `Se^{bτ}`. The same paragraph
  implied one-sided strike derivatives stated for `jumpDiffusionCallPrice`. They follow from the
  general lemmas applied to `Seʸ` and are not stated; a description in the digital entry made the
  same slip and is fixed.
- **"Merton's density integrates to one" rested on a fact proved nowhere.** The Lean integrates
  `ofReal` of the formula, which reads negative values as `0`. `mertonTerminalPDF_nonneg` now
  exists, and both price-law entries state nonnegativity as a conjunct.
- **A stale pointer.** `BreedenLitzenberger.lean` still said the integration to one was not
  stated; it points to `lintegral_lognormalTerminalPDF_eq_one`.
- **"The change of variables back to the log-return is not formalized"** read as contradicting the
  change-of-variables entry. What is missing is the log-return form of Merton's mixture.
- **Hypotheses dropped in the docs**: `τ > 0`, `σ > 0` and the drift–rate relation, in coverage,
  bridges, the roadmap, the curated audit and the umbrella comment.

### Upgrades executed

- **Breeden–Litzenberger for Merton's series, by uniqueness of derivatives.** The series is
  differentiated twice in the strike, and the digital, the density and the law of the price are
  read off the jump-diffusion's derivatives. No Gaussian convolution is computed.
- **The series is built on the named summand.** `mertonDigitalPrice` mixes `bsCashDigital`, whose
  strike Greek `hasDerivAt_bsCashDigital_K` is new. The private `hasDerivAt_bsV_KK` is gone:
  `hasDerivAt_deriv_bsV_K` is that Greek negated.
- **The density identity holds at every drift**, not only at the compensated one.
- **One tool per idea.**
  - The call price factors once, `jumpDiffusionCallPrice_eq_mul_integral`; it was restated
    inside two proofs.
  - The call payoff's `1`-Lipschitz bound is one lemma, `abs_call_payoff_sub_le`; it was derived
    three times in one file.
  - The mass of an image law is one lemma, `lintegral_eq_one_of_map_eq_withDensity`; it was two
    `calc` blocks.
- **Consumed rather than rebuilt.** `tendsto_neg_nhdsGT`, `generalize` and a term for
  `{X ≥ K} = {X > K} ∪ {X = K}`. `map_mul_exp_withDensity` dropped a sign hypothesis it never
  used, so it holds for any `f`.
- **Mathlib's naming.** `lintegral_lognormalTerminalPDF_eq_one` and
  `lintegral_mertonTerminalPDF_eq_one`, as `lintegral_gaussianPDF_eq_one`.
- Declined, with reasons:
  - `differentiableAt_smul_iff` for the discount factor. It needs the function in `c • f` form
    and an `Invertible` instance, and Mathlib never consumes it.
  - A golf of the atom lemma. Its `by_cases` reads clearly and the golf would cost a CI cycle.

### Lens gradients

- **First principles.**
  - Exemplar: the kink comes from the law, the no-jump atom, not from a formula.
  - Next: `BreedenLitzenberger.lean` calls its convexity chain (payoff convex, so price convex,
    so density nonnegative) a consistency loop. Its second step, that integration against a law
    preserves convexity, is formalized nowhere. Formalized for every law, the sign of the density
    follows from the payoff instead of the closed form.
- **Coherence.**
  - Exemplar: the digital, the density and the law of the price are read off one call series.
  - Next: the lognormal law as a Gaussian change of variables (`gaussianReal_map_mul_exp`), so the
    Black–Scholes law stops depending on option pricing. `lognormalTerminalPDF_change_of_variables`
    would then be its cross-check.
- **Generality.**
  - Exemplar: differentiability in the strike iff no atom, for any law.
  - Next: strict convexity in the strike wherever the law charges every interval. Positivity of
    the jump-diffusion density then gives it for any jump law.
- **Idiomatic register.** The five elaboration details above are recorded in `docs/patterns.md`.

### Ranked backlog

1. **Strict convexity in the strike, and convexity for every law** (started this session).
   - Integration preserves the convexity of the payoff, for every law: this closes the loop above.
   - Strictly convex wherever the law charges every interval.
   - For the jump-diffusion with `σ ≠ 0` and `τ > 0`, for any jump law; for Black–Scholes and
     Merton through the existing identifications. [done: `JumpDiffusionStrikeConvexity.lean`]
2. **The lognormal law, first class.** `gaussianReal_map_mul_exp`, its pointwise identity with
   `lognormalTerminalPDF`, and the law of `bsTerminal ∘ Z` under `BSCallHyp`. [#304]
3. **Merton's density in log-return form**, from `jumpDiffusionIncrementLaw_apply` and
   `gaussianReal_conv_gaussianReal`. This is an independent check of the uniqueness-of-derivatives
   identification, and the density half of the corpus-506 backlog item 1. [#304]
4. **Pricing any claim against the density**, then Carr–Madan replication of a `C²` payoff from
   calls and puts weighted by `g''(K)`. [#304]
5. **The price law on the process** (`hasLaw_price`), in Mathlib's `HasPDF` vocabulary; with it,
   the lognormal marginal of Brownian motion through `jumpDiffusionProcess_brownian`. [#304]
6. **Parameters.** `lintegral_mertonTerminalPDF_eq_one` stated in the formula's own parameters (any
   `r`, any jump count), and one time type across the `lognormalTerminalPDF` siblings. [#304]
7. Carried over:
   - characteristic functions instead of moment-generating functions;
   - the Esscher parameter for steep jump laws;
   - upstream to Mathlib, now with `differentiableAt_integral_call_iff` and
     `lintegral_eq_one_of_map_eq_withDensity`;
   - the process-level Esscher measure, `compoundPoissonMeasure` and the semigroup. [#305]

## 2026-10-08 — corpus 506 — digital options and Breeden–Litzenberger with jumps

Scope: corpus 500 → 506, two rungs.
- Digital options (corpus 503): `mf-call-strike-derivative`,
  `mf-jump-diffusion-digital-strike-derivative` and `mf-jump-diffusion-digital-black-scholes`. New
  file `Models/Jumps/JumpDiffusionDigital.lean`; `Models/ModelFree/CallSpreadDigital.lean` gains the
  general strike derivative `hasDerivAt_integral_call`.
- The density (corpus 506): `mf-jump-diffusion-density`, `mf-breeden-litzenberger-jump-diffusion`
  and `mf-black-scholes-lognormal-density`. New file `Models/Jumps/JumpDiffusionDensity.lean`.

One read-only reviewer read both rungs: prose against statement, coherence and the mathematics. It
found no error in the Lean proofs. The density rung's first build failed in four places, on the
parsing of integral notation and on implicit arguments (see Idiomatic register below).

### Standing first pass: prose against statement

All findings are applied.
- **The digital entry's description said the law has no atoms; its statement did not.** The
  no-atom lemma is now a conjunct of the statement.
- **"At an atom the left derivative is `−μ{X ≥ K}`"** (module doc of `CallSpreadDigital.lean`) is
  not formalized, and is now marked so.
- **The second-difference identity was stated without its hypotheses** in the module bullet and
  the docstring of `secondDifferenceMeasure`. It holds where `ν` has the exponential moments of
  orders `u ± s` and `u`.
- **"`Λ` and `ν` are not determined separately"** read as a non-identifiability theorem. The iff
  says what is proved: `Λ` and `ν` enter only through `Λν` off `0`.
- **The Black–Scholes readings dropped the drift.** The digital `e^{−rτ}Φ(d₂)` and the lognormal
  density hold at the drift `r − σ²/2`; two entry names, two docstrings and an umbrella comment
  now say so.
- **"The pricing law" at the compensated drift** is now "a pricing law (Merton's measure)": the
  incompleteness entry shows that compensated laws are not unique.
- **"One fact in the library"** (the strike derivative and the Gaussian integral of the digital)
  overstated what is proved: two derivations of one value, which agree.
- **The Breeden–Litzenberger entry called `f(log(K/S))/K` the density of the price** while stating
  only the second strike derivative of the call. It now also states the strike derivative of the
  digital, which says that `f(log(K/S))/K` is the derivative of the distribution function of the
  price at `K`. That is the sense of "density" here; the coverage section lists the measure
  identity as not covered.
- **"The Poisson mixture of normal densities of Merton (1976), for any jump law."** For a general
  jump law the mixture is over the jump count and the jump sizes; the Poisson mixture of normal
  densities is the lognormal case.
- **The identifiability qualifier was missing** in the curated audit comment, the bridges row and
  the roadmap: the theorem is for jump laws whose moment-generating function is finite near `0`.
- **The corpus-500 backlog item 1 recorded a factoring that was not done.** Corrected in place.

### Upgrades executed

- **One module per kind of fact.** `JumpDiffusionDensity.lean` holds the facts about the law and
  imports only the price process. `JumpDiffusionDigital.lean` holds the option prices and imports
  it. The first draft put Breeden–Litzenberger in the density file, which then imported the option
  layer it did not need.
- **No atoms as a corollary of the density.** The digital rung proved it directly: given the
  jumps, at most one Gaussian sample gives a value (`Measure.prod_apply_symm`, subsingleton
  preimages). With the density it is Mathlib's `nullSingletonClass_withDensity`.
- **The Black–Scholes values are derived, not computed.** The digital `e^{−rτ}Φ(d₂)` and
  `lognormalTerminalPDF` are read off `HasDerivAt.unique` against `hasDerivAt_bsV_K` and
  `breedenLitzenberger`. So `breedenLitzenberger`'s formula is now known to be the density of the
  price, which that theorem alone did not show.
- **One strike-derivative lemma.** `hasDerivAt_integral_call` (any law with no atom at the
  strike) serves the jump-diffusion call, and through it the Black–Scholes digital.
  `hasDerivAt_measureReal_Ioi_withDensity` (any law with a density) serves the second derivative.

### Lens gradients

- **First principles.**
  - Exemplar: the density is derived from the canonical model. Given the jumps, the log-return is
    an affine image of the Gaussian sample, so the law is a mixture of Gaussian laws.
  - Next: the law of the price as a measure with a density on `(0, ∞)`, so that "the density of
    the price" is a statement about a measure and not a derivative strike by strike.
- **Coherence.**
  - Exemplar: `breedenLitzenberger` and `breedenLitzenberger_jumpDiffusion` are second
    derivatives of one call price function, compared by uniqueness.
  - Next: Merton's series for the digital and the density, from the Gaussian mixture
    `jumpDiffusionIncrementLaw_apply`, mirroring the call's series.
- **Generality.**
  - Exemplar: the two lemmas behind the rung hold for any law, not only for jump-diffusions.
  - Next: the call price is differentiable at `K` iff the law has no atom there. Then with
    `σ = 0` the jump-diffusion call price has a kink at `K = Se^{bτ}`.
- **Idiomatic register.**
  - The body of `∫` absorbs a following subtraction, and an implicit argument that occurs only in
    the conclusion is not assigned by `have h := …`. Both are recorded in `docs/patterns.md`, with
    the uniqueness-of-derivatives pattern.
  - `push Not` replaces the deprecated `push_neg`.

### Ranked backlog

1. **Merton's series for the digital and the density.** For Gaussian jumps,
   `D = e^{−rτ}∑ₙ pₙ Φ(d₂ⁿ)` and `f = ∑ₙ pₙ φ(·; bτ + nm, σ²τ + nδ²)`, from
   `jumpDiffusionIncrementLaw_apply` and the Gaussian sums of `MertonModel`. [done: `JumpDiffusionDigital.lean`]
2. **The left derivative and the kink.** `C` is differentiable at `K` iff `μ{X = K} = 0`; with
   `σ = 0` the jump-diffusion call price is not differentiable at `Se^{bτ}`. [done: `differentiableAt_jumpDiffusionCallPrice_strike_iff`]
3. **The law of the price has the density `K ↦ f(log(K/S))/K` on `(0, ∞)`.** [done: `jumpDiffusionIncrementLaw_map_mul_exp`]
4. Carried over from the corpus-500 review:
   - characteristic functions instead of moment-generating functions;
   - the Esscher parameter for steep jump laws;
   - `secondDifferenceMeasure_eq_of_eventuallyEq`, once a second proof needs it;
   - upstream to Mathlib: `measure_eq_of_mgf_id_eventuallyEq` and
     `ofReal_integral_exp_smul_tilted`, now with `hasDerivAt_integral_call` and
     `hasDerivAt_measureReal_Ioi_withDensity`;
   - the process-level Esscher measure, `compoundPoissonMeasure` and the semigroup. [#315]

## 2026-10-08 — corpus 500 — incompleteness at one date: two equivalent compensated laws, two call prices

Scope: corpus 496 → 500. Three new files: `Models/ModelFree/CallSpreadDigital.lean`,
`Models/Jumps/JumpDiffusionIdentifiability.lean` and `Models/Jumps/JumpDiffusionIncompleteness.lean`.
`Probability/Laws/Esscher.lean` gains:
- the finite-measure form of local MGF uniqueness;
- two lemmas on the tilted domain;
- the unnormalized Esscher transform.

`Models/Jumps/JumpDiffusionEsscher.lean` gains the Lévy-measure form of the transform. The new
entries are:
- `mf-call-spread-digital`;
- `mf-call-prices-determine-law`;
- `mf-jump-diffusion-identifiability`;
- `mf-jump-diffusion-incompleteness`.

Five existing jump entries now point at the incompleteness entry instead of saying incompleteness
is not formalized.

One read-only reviewer looked at the first green state. It covered prose against statement, plus
the coherence and mathematics lenses. It found no error in the Lean. These check out:
- the second-difference identity;
- the direction "drift off compensated ⇒ `θ ≠ 0`";
- every cited Mathlib name.

Three CI rounds failed before that state, on parse and elaboration details (see Idiomatic
register below).

### Standing first pass: prose against statement

Eleven findings; three were must-fix. All are applied, and the first is fixed by proof:

- **"The Merton measure's law is equivalent to the physical law (not formalized)" is false at
  `σ = 0`.** The theorem allowed `σ = 0`. There the physical law has an atom at `bτ` (no jumps),
  and a change of drift moves that atom. The theorem now assumes `σ ≠ 0` and concludes that both
  laws are equivalent to the physical law (`jumpDiffusionIncrementLaw_absolutelyContinuous`, below).
- **Two coverage sentences dropped the hypothesis that the physical drift is off the compensated
  one.** When the drift is compensated, `θ = 0` is the only Esscher parameter, because the Esscher
  map is strictly increasing. The two laws then coincide.
- **A corpus scope stated a false lemma**: "two finite measures whose moment-generating functions
  agree near 0 are equal". Mathlib's `mgf` is `0` outside the integrable set. So `Cauchy(0, 1)` and
  `Cauchy(0, 2)` have the same `mgf` everywhere. The lemma needs the function finite near `0`.
- **"Finite moments of orders 1 and 1 + θ"** reads as `E|J|` and `E|J|^{1+θ}`. The Lean uses the
  exponential moments `∫ eˣ dν` and `∫ e^{(1+θ)x} dν`.
- **The intermediate-date and power-claim entries** said that at one date two compensated laws
  price a call differently. These entries are set at the compensated physical drift. There the
  theorem's hypothesis fails, and both laws are the physical one. They now say two things:
  non-uniqueness for the process is not formalized; and compensated laws at one date are already
  not unique.
- **"The law determines the jumps" and "the uniqueness half of Lévy–Khintchine"** claimed more than
  the `(b, Π)` part for a given `σ`. The full uniqueness also gives `σ²` and needs no moment
  conditions. And `Λ` and `ν` are not determined separately.
- **"With jumps, the compensated drift does not determine option prices."** For given
  `(σ, Λ, ν)` it does. Now: the martingale condition on the forward does not determine option
  prices, since it can be met by moving the drift or by tilting the jumps.
- **The bridges row** had three faults:
  - its `[0, 1]` attribution was half wrong: `bull_call_spread_payoff_le` gives only `≥ 0`;
  - it had two cells in a four-column table;
  - it cited MRT.2 for a uniqueness that MRT.2 itself disclaims. CHAIN.2 delivers it, under a
    square-integrable density.
- Smaller fixes:
  - the one-sided-derivative wording of `mf-call-spread-digital`;
  - missing hypotheses: `∫ e^{ux} dν < ∞` for the Lévy–Khintchine form of `κ`, the three moments
    of `mgf_id_withDensity_coshKernel`, and "with a finite forward";
  - two stale lists of users, in `Esscher.lean` and `JumpDiffusionEsscher.lean`.

### Upgrades executed

- **Roadmap item 2, by two identification theorems rather than by comparing mixtures.** The
  roadmap expected a strict comparison of the two Merton mixtures. Instead, two reusable facts are
  proved and composed:
  - call prices determine the law: the first-order Breeden–Litzenberger, for any law with a finite
    forward;
  - the law at one date determines the drift and the Lévy measure off `0`, for a given `σ`.

  The Esscher transform multiplies the Lévy measure by `e^{θx}`, so the two compensated laws
  differ once `θ ≠ 0`.
- **Incompleteness about equivalent laws.** The theorem now says what incompleteness means at one
  date: there are two laws that price a call differently, each equivalent to the physical law and
  each with forward `e^{rτ}`.
  - The Merton law's equivalence is static Girsanov on the Gaussian factor. On the canonical model
    a change of drift moves the standard normal sample, and the moved Gaussian is the Esscher tilt
    of `N(0, 1)` (`gaussianReal_tilted_const_mul`, the tilt behind
    `gaussianReal_withDensity_esscher`).
  - Compensation is stated on the laws, as `∫ eʸ = e^{rτ}`, not on their characteristics.
- **One uniqueness lemma, now for finite measures.** `measure_eq_of_mgf_id_eventuallyEq` now has
  three users: the Esscher transform, the Brownian characterization (through
  `measure_eq_of_mgf_id_eq`) and the kernel measures `2(cosh(sx) − 1)·Λν` of the identifiability
  proof. The zero measure is the only new case.
- **The unnormalized Esscher transform, lifted.** `ofReal_integral_exp_smul_tilted` states
  `(∫ e^f dμ)·μ.tilted f = e^f·μ` for a measure on any space; Mathlib does not have it. The
  Lévy-measure form `smul_tilted_eq_withDensity` is now `Λ` times it, a one-line rewrite.
- **The spread bound is one Mathlib lemma.** `abs_max_sub_max_le_abs` (the call payoff is
  `1`-Lipschitz in the strike) replaces a hand-rolled two-sided bound. The first draft cited the
  strike-antitone face `bull_call_spread_payoff_le` for half of the bound. `CallSpreadDigital.lean`
  no longer imports `Spreads.lean`.
- **One encoding of nontrivial jumps.** The incompleteness theorem takes `0 < Λ` and `ν ≠ δ₀`, as
  `jumpDiffusionCallPrice_impliedVol_gt` does. It derives `ν{0}ᶜ ≠ 0` inside, with Mathlib's
  `hasLaw_dirac_of_ae_eq`.
- **The tilted domain is named once.** `eventually_integrable_exp_add_mul` and
  `zero_mem_interior_integrableExpSet_tilted` replace the inline neighbourhood argument in
  `jumpDiffusionIncrementLaw_tilted`, and they also serve the incompleteness proof.

### Lens gradients

- **First principles.**
  - Exemplar: incompleteness is derived, not asserted. Call prices determine the law. The law
    determines the Lévy measure. The Esscher transform visibly changes the Lévy measure. A change
    of drift is a Gaussian tilt.
  - Next: the `σ²` half of identifiability.
- **Coherence.**
  - Exemplar: the local-uniqueness lemma has three users, and the static Girsanov tilt of
    `GaussianGirsanov` returns as the change of drift of a jump-diffusion law.
  - Next: the Black–Scholes strike derivative `hasDerivAt_bsV_K` and the cash-or-nothing price
    `bs_cash_or_nothing_formula` are two closed-form computations of one fact.
    `tendsto_call_spread` states that fact in general, once it has a left limit and a derivative
    where `μ{X = K} = 0`.
- **Generality.**
  - Exemplar: `tendsto_call_spread` holds for any integrable random variable under a finite
    measure, and `ofReal_integral_exp_smul_tilted` holds on any space.
  - Next: identifiability is stated for one `σ` and for jump laws with exponential moments near
    `0`. Characteristic functions would remove the moment conditions.
- **Idiomatic register.**
  - `interior_subset (s := integrableExpSet id ν)` follows Mathlib's own idiom. Without the named
    set, first-order approximation solved the membership at the type `Prop`.
  - Two parse errors this round: `e₊` and `hΠ`. The characters `₊`, `₋` and `Π` cannot appear in
    identifiers.
  - All three are recorded in `docs/patterns.md`.

### Ranked backlog

1. **The law determines `σ²` too.** The second differences of `κ` equal `σ²s²` plus the
   moment-generating function of the kernel measure. Adding the point mass `σ²s²·δ₀` to the kernel
   measure makes both sides moment-generating functions of finite measures. Evaluating the
   identified measures at `{0}` then gives `σ₁² = σ₂²`. With that,
   `jumpDiffusionIncrementLaw_eq_iff` holds with different `σ`'s. First factor out the step "the
   kernel measures agree" as its own lemma, which both halves use. Executed after this review:
   `secondDifferenceMeasure` carries the atom, and the one identification gives `σ²` (at `{0}`)
   and `Π` (off `0`); `mf-jump-diffusion-identifiability` now states `b₁ = b₂ ∧ σ₁² = σ₂² ∧ Π₁ = Π₂`.
   The factoring was not done: the identification is one `have` (`hM`) inside the proof, used by
   both halves, and it has no other user yet. It becomes a lemma
   (`secondDifferenceMeasure_eq_of_eventuallyEq`) when a second proof needs it. [done: `secondDifferenceMeasure`, `jumpDiffusionIncrementLaw_eq_iff`]
2. **The left limit and the strike derivative.** Show that `(C(K) − C(K + h))/h → μ{X ≥ K}` as
   `h ↑ 0`. Then `C` is differentiable at `K`, with derivative `−μ{X > K}`, when `μ{X = K} = 0`.
   Together with `hasDerivAt_bsV_K` this gives the Black–Scholes digital without the closed form. [done: `CallSpreadDigital.lean`]
3. **Characteristic functions instead of moment-generating functions.** The characteristic
   function of the law is `exp(τψ)`. Its second differences give the characteristic function of
   `2(1 − cos(sx))·Λν`, and `Measure.ext_of_charFun` finishes. This is the full compound-Poisson
   Lévy–Khintchine uniqueness, and the incompleteness theorem would no longer need `h0`. [#626]
4. **The existence of the Esscher parameter for steep jump laws.** Suppose the moment-generating
   function of `ν` is finite on an open interval and blows up at its ends (Kou). Then the Esscher
   map is unbounded at the ends of its domain, and the intermediate value theorem applies there. [#627]
5. **The integrable set of a tilt.**
   `integrableExpSet id (μ.tilted (θ * ·)) = (· + θ) ⁻¹' integrableExpSet id μ`, by Mathlib's
   `integrable_tilted_iff`. Then `zero_mem_interior_integrableExpSet_tilted` is a preimage. [done: `Esscher.lean`]
6. **Upstream to Mathlib:** `measure_eq_of_mgf_id_eventuallyEq` (Mathlib's `ComplexMGF.lean` has a
   TODO for it) and `ofReal_integral_exp_smul_tilted`. [#315]
7. Carried over:
   - the process-level Esscher measure;
   - one Gaussian exponential-moment lemma;
   - `WienerExponentialTotality`'s fibres;
   - `compoundPoissonMeasure` and the semigroup. [#306]

## 2026-10-08 — corpus 495 — the Esscher transform: one tilt, one identification, three users

Scope: corpus 490 → 495. `Probability/Laws/Esscher.lean` and `Models/Jumps/JumpDiffusionEsscher.lean`
are new. Two refactors make existing code consume them: `gaussianReal_withDensity_esscher` in
`Models/BlackScholes/GaussianGirsanov.lean`, and the Gaussian identification in
`Probability/Brownian/ExpMartingaleQBrownian.lean`. One compensated-drift criterion was lifted into
`Models/Jumps/JumpDiffusionProcess.lean`. Entries: `mf-jump-diffusion-esscher-transform`,
`mf-jump-diffusion-esscher-pricing`, `mf-merton-esscher-pricing`,
`mf-black-scholes-esscher-pricing` and `gir-gaussian-esscher-tilt`.

Two read-only reviewers looked at the first green state: one on prose against statement, one on
proof quality with the coherence and mathematics lenses. Neither found a mathematical error or a
dishonest hypothesis. One CI round failed: `simp` could not split the cast
`↑(Λ * jumpMoment ν θ)`. The cause was the anonymous constructor in `jumpMoment` (below).

### Standing first pass: prose against statement

Twelve findings, all applied:

- **An Esscher parameter "exists without jumps" was asserted with no Lean statement.** Lean only
  showed that the tilt at `θ₀ = (r − b − σ²/2)/σ²` moves the drift to `r − σ²/2`. Now
  `jumpDiffusionExponent_zero_esscher` proves `κ(θ₀ + 1) − κ(θ₀) = r` at jump rate `0`, and
  `mf-black-scholes-esscher-pricing` exports it together with the price.
- **"One exponential tilt for Girsanov, Brownian motion and jumps"** was wrong for Brownian motion:
  the characterization shares only the identification by moment-generating function, not the
  tilt. The headings now say so.
- **An identity claim without a proof-term edge.** The audit comment and `leaps.md` said the
  jump-diffusion transform uses the Gaussian tilt. `jumpDiffusionIncrementLaw_tilted` does not;
  the tilt's users in the jump layer are the no-jump tilt and Merton's tilted jumps.
  `gir-gaussian-esscher-tilt` said two results derive from it; there are three.
- **The incompleteness caveat** was attached to statements that allow `Λ = 0`, which is
  Black–Scholes. It is now qualified with `Λ > 0`, as in the Laplace-exponent review.
- **`κ` outside its domain.** The tilted exponent is `jumpDiffusionExponent` at every `u`, and it
  is the Laplace exponent where `∫ e^{(u+θ)x} dν < ∞`. `jumpMoment` is the Bochner integral.
- Smaller fixes:
  - the Merton entry now defines `ν`;
  - in the no-jump entry, the tilted law is now marked as a step in the proof;
  - `Esscher.lean` names, for each user, the lemma it uses;
  - Gerber–Shiu is phrased as choosing a pricing measure, not as a change of measure on a
    process;
  - `GaussianGirsanov`'s docstring named a nonexistent `BSCallHyp.of_physical`, and still called
    process-level Girsanov "gated on Itô" although the library has had it since 2026-07;
  - the roadmap's incompleteness item needs `θ ≠ 0`: at `θ = 0` the Esscher law is the physical
    law.

### Upgrades executed

- **One home for the tilt.** `Probability/Laws/Esscher.lean` holds:
  - the tilted moments: Mathlib's `integral_exp_tilted` at linear exponents, also in `mgf` form;
  - identification by moment-generating function, `measure_eq_of_mgf_id_eq`, lifted to a
    probability law against any finite measure;
  - the Gaussian tilt `N(m, v) ↦ N(m + θv, v)`.

  The static Girsanov change of measure is now the case `N(0, 1)` of the Gaussian tilt. Its
  separate pdf proof (`gaussian_esscher_pdf`) was used nowhere else and is removed. The
  Brownian characterization's inline complex-MGF argument became one call.
- **The jump-diffusion transform.** When the jump law has every exponential moment, the tilted
  log-return law is the jump-diffusion law of the tilted characteristics; their Laplace exponent is
  `κ(u + θ) − κ(θ)`. The Esscher condition is the criterion `κ(1) = r` for that exponent.
  `compensated_iff_exponent_one` is now the one copy of that criterion; the discounted-price
  martingale criterion uses it as well. The Esscher price is a price function of the tilted
  characteristics (`integral_call_tilted_eq_jumpDiffusionCallPrice`), so Merton's formula, and
  Merton's 1976 series for lognormal jumps (`mertonJump_tilted`), come from existing results.
  Without jumps it is the Black–Scholes price at an explicit Esscher parameter.
- **Build hygiene and register.** `jumpMoment` now uses `NNReal.mk`. Built with `⟨_, _⟩`, it
  unfolded to a bare subtype term, which `ℝ≥0` simp lemmas (`NNReal.coe_mul`, `NNReal.coe_mk`)
  cannot match; Mathlib's NNReal docstring warns about exactly this. A `coe_jumpMoment` simp
  lemma replaces the local `rfl` workaround. Other changes:
  - minimal typeclasses: `[IsFiniteMeasure μ']`, `[NeZero ν]`;
  - `integrable_exp_mul_tilted_const_mul` takes only the two moments it uses;
  - `Eq.symm` puts the measure with known moments in the identifying slot, so three `have`s
    disappear.

### Lens gradients

- **Coherence.** Exemplar: three consumers of one identification lemma, and static Girsanov as
  literally the `N(0, 1)` case of the tilt the jump layer uses. Next: the pdf twin
  `exp_mul_gaussianPDFReal_zero_one` (`Probability/Gaussian/StandardNormal.lean`) feeds the Black–Scholes
  `Φ(d₁)` through the stock numéraire. That is the Gaussian tilt on a half-line: under `Q^(S)`,
  `Z ~ N(σ√T, 1)`, the tilt at `θ = 1`.
- **First principles.** Exemplar: the Esscher condition is a structural identity (the
  compensated drift of the tilted characteristics), not a computation. Next: existence and
  uniqueness of the Esscher parameter for `σ ≠ 0`. `θ ↦ κ(θ + 1) − κ(θ)` is continuous
  (`continuous_mgf`), strictly increasing and unbounded both ways, so `Continuous.surjective`
  applies.
- **Generality.** The every-moment hypothesis is forced by global MGF uniqueness and excludes
  Kou's double-exponential jumps. Next: local uniqueness (`Measure.ext_of_mgf_id_eq` from
  `0 ∈ interior (integrableExpSet id μ)` and equality of the MGFs near `0`, by the identity
  theorem on the common strip). Mathlib's `ComplexMGF.lean` anticipates it in a TODO; it would
  admit every `θ` in the interior of the jump law's MGF domain.

### Ranked backlog

1. **The Esscher parameter exists and is unique** for `σ ≠ 0` and jump laws with every
   exponential moment. Executed after this review: `existsUnique_esscher`,
   `mf-jump-diffusion-esscher-parameter` (corpus 496). [done: `existsUnique_esscher`]
2. **Local MGF uniqueness**, upstreamable: Kou's jumps enter the Esscher layer and the corpus
   disclaimer goes. Executed after this review: `measure_eq_of_mgf_id_eventuallyEq`; the transform
   and pricing entries now assume only a moment-generating function finite near `θ` (and, for
   pricing, at `1 + θ`). [done: `Esscher.lean`]
3. **Formal incompleteness at one date**: the Esscher law and the Merton measure (same jump law,
   compensated drift) are both compensated but give different call prices for some strike when
   `θ ≠ 0`. Executed after this review: `exists_call_esscher_ne_merton`,
   `mf-jump-diffusion-incompleteness` (corpus 500), with both laws equivalent to the physical law
   for `σ ≠ 0`. [done: `exists_call_esscher_ne_merton`]
4. **One Gaussian exponential-moment lemma.** `∫ e^{sx} dN(m, v)` is still read off
   `mgf_id_gaussianReal` by hand in `BrownianMartingale`, `GaussianSmoothing`, `CRRCharFun` and
   `GaussianGirsanov`. Then the pdf twin above. [#306]
5. **`WienerExponentialTotality`'s one-dimensional fibres** could consume
   `measure_eq_of_mgf_id_eq` (finite measures on both sides, `mgf_id_map`). [done: `setIntegral_eq_zero_of_iSup_comap` through `Measure.ext_of_charFunDual`]
6. Carried over: the process-level Esscher measure; `compoundPoissonMeasure` and the convolution
   semigroup; `κ` in Mathlib's `mgf` vocabulary (it would restale the jump corpus). [#305]

## 2026-10-08 — corpus 490 — the Laplace exponent: one moment-generating function, from first principles

Scope: corpus 486 → 490, `Models/Jumps/JumpDiffusionExponent.lean` (new) and the moment section of
`Models/Jumps/JumpDiffusionProcess.lean`; entries `mf-jump-diffusion-{scaling,levy-exponent,
exponential-martingales,power-claim-every-date}`. One read-only reviewer covered compile risk,
prose against statement and the mathematical and coherence lenses. It found no mathematical error,
no open compile risk (the one CI failure, a stuck `Mul` instance in a measurability term, was
already fixed) and no dishonest hypothesis.

### Standing first pass: prose against statement

- **"The market is incomplete"** was attached to statements that allow `Λ = 0`, the complete
  Black–Scholes model, and nothing about incompleteness is formalized. In the power-claim and the
  put and call intermediate-date descriptions, in coverage and in the roadmap (two of the
  sentences predate this phase), it now says that with jumps the market is in general incomplete
  (not formalized here), and without jumps it is Black–Scholes.
- **"These are Wald's martingales"** had no proof-term edge, and the bridges row dropped `b = 0`,
  `σ = 1`. The text now says `κ(θ) = θ²/2` is the exponent of the Wald martingales and both
  families rest on `martingale_exp_sub_of_indep_increments`, which is a proof-term fact.
- **`κ` outside its domain.** The definition's docstring and the bridges row presented
  `𝔼[e^{θY}] = e^{κ(θ)τ}` without `∫ e^{θx} dν < ∞`; where that integral is infinite the Bochner
  integral is `0` and `κ(θ)` is junk. "Moments of every order" is now qualified everywhere.
- **"Lévy exponent"** names the Fourier exponent `ψ` in the usual terminology; the real-argument
  `κ` is the Laplace exponent, the cumulant generating function per unit time. Renamed in prose
  and in the entry name (the id stays).
- Smaller: `dμ_τ(y)` written out; "every date" → "each date `t ≤ T`, almost surely"; the
  power-claim entry cited `κ(1) = r` to an entry that states the drift condition (now
  `martingale_iff_exponent_one`); "the jumps change only the jump law" replaces "changes the
  jump sizes alone", which hid that `b` and `σ` scale too; the roadmap's Next list had dropped
  the open `compoundPoissonMeasure` item.

### Upgrades executed

- **The moment re-rooted.** The θ = 1 moment of the log-return was derived from the pricing
  identity `discounted_terminal`, and the first version of this phase recovered every other order
  from it by scaling. Now `JumpDiffusionHyp.mgf_logReturn` computes the moment-generating function
  at every `θ` directly: the Gaussian one (Mathlib's `mgf_gaussianReal`, `mgf_const_mul`) times the
  compound-Poisson one (`compoundPoisson_mgf_of_indepFun`, the actuarial aggregate-loss MGF,
  stated at every order and until now used only at `1`), by independence (`IndepFun.mgf_add'`).
  The θ = 1 lemmas, at the law level and on the canonical model, are corollaries, and
  `integral_exp_logReturn` is deleted.
- **Mathlib's vocabulary.** `mgf_id_jumpDiffusionIncrementLaw` and
  `cgf_id_jumpDiffusionIncrementLaw` (`cgf id μ_τ θ = κ(θ)τ`) make "cumulant generating function
  per unit time" a theorem.
- **Scaling** (`jumpDiffusionMeasure_map_jumps`, any measurable map of the jumps, from
  `Measure.map_prod_map` and `Measure.infinitePi_map_pi`) carries the process statement
  `JumpDiffusionProcess.const_mul`, and through it the exponential martingales as the
  discounted-price criterion of `θX`: one lemma for Wald, the discounted price and the family.
- **Power claims** go through `condExp_comp`, the one route for payoffs at a date.
- Build hygiene: a `Mul` instance stuck because `measurable_pi_apply`'s domain was not yet known
  (fixed by composing through `measurable_const_mul θ`); two no-op `beta_reduce`s and an unused
  simp argument removed; `infinitePi_map_pi`'s measure pinned.

### Lens gradients

- **First principles.** Exemplar: `mgf_logReturn`, a moment from the model's independence
  structure instead of from a price. Next: a `compoundPoissonMeasure` so that the law is a
  convolution and the semigroup `μ_s ∗ μ_t = μ_{s+t}` can be stated.
- **Coherence.** Exemplar: the actuarial compound-Poisson MGF now feeds the jump-diffusion law at
  every order. Next: the Esscher transform through Mathlib's `Measure.tilted`.
- **Concept clarity.** Exemplar: `κ` named as what it is, the Laplace exponent, with its domain
  stated. Next: a proof-term edge from the `Λ = 0` bridge to Wald's statement, if it can be made
  without proving Wald twice.

### Ranked backlog

1. **The Esscher transform** at the law level: `(μ_τ).tilted (θ * ·)` is the jump-diffusion law
   with drift `b + θσ²`, rate `Λ∫e^{θx}dν` and jump law `ν.tilted (θ * ·)`, identified by the
   moment-generating function (a law with every exponential moment is determined by it, Mathlib's
   complex MGF); then the Esscher condition `κ(θ + 1) − κ(θ) = r` and Esscher prices as Merton's
   formula for the tilted jump law. Drafted. [done: `JumpDiffusionEsscher.lean`]
2. **Formal incompleteness**: tilting the Gaussian and jump parts separately under the one
   compensator constraint gives a family of martingale laws with different call prices. [done: `exists_call_esscher_ne_merton`]
3. **`compoundPoissonMeasure` and the convolution semigroup** (carried from backlog 2 of the
   corpus-486 review), then the construction of the process with jumps. [#305]
4. A Wald proof-term edge from `IsFilteredPreBrownian.jumpDiffusionProcess 0 1`, weighed against
   proving Wald twice. [done: `ExpMartingaleIndepIncrements.lean`]

## 2026-10-08 — corpus 486 — the jump-diffusion process: prices at every date, and one tool per idea

Scope: corpus 461 → 486, in two rounds.

- First round (461 → 480):
  - `Models/Jumps/JumpImpliedVol.lean` (jumps lift the implied volatility);
  - `Models/Jumps/JumpDiffusionCanonical.lean` (the model exists; the price depends only on the
    expected jump count and the jump law);
  - `Models/Jumps/JumpDiffusionProcess.lean` and `Probability/Jumps/ExpMartingaleIndepIncrements.lean`
    (the price process; martingale exactly at the compensated drift);
  - `Models/Jumps/JumpDiffusionOptionPrices.lean` (prices at every date);
  - `Models/BlackScholes/GaussianSmoothing.lean` and `Models/Jumps/JumpDiffusionMerton.lean` (Merton's
    series from the general route).
  - 19 entries: `mf-bs-call-strictly-convex-in-spot`, `mf-bs-call-tends-to-spot-high-vol`,
    `mf-implied-vol-exists-above-reference`, `mf-jump-diffusion-call-strict-bounds`,
    `mf-jump-diffusion-implied-vol-above-sigma`, `mf-compound-poisson-implied-vol-above-sigma`,
    `mf-jump-diffusion-{model-exists,call-law-invariance,log-return-mgf}`,
    `mf-jump-diffusion-discounted-price-martingale`, `mart-exp-indep-increments`,
    `mf-jump-diffusion-{price-parity,put-intermediate-date,call-intermediate-date}`,
    `mf-jump-diffusion-{merton-intermediate-date,implied-vol-every-date}`,
    `mf-bs-gaussian-smoothing`, `mf-merton-from-general-jump-law`,
    `mf-jump-diffusion-merton-1976-every-date`.
- Coherence round (480 → 486), after the request to link the new jump work to the rest of the
  library:
  - `Models/Jumps/JumpDiffusionBrownian.lean` (new): Brownian motion with drift is the process
    without jumps;
  - Merton's model exists (`mertonHyp_canonical`);
  - one conditional freezing lemma in `Probability/Analysis/IndepFreezing.lean`, consumed by the American
    put and by the jump process;
  - the Wald martingale derived from the exponential-martingale lemma.
  - 6 entries: `mf-jump-diffusion-brownian-no-jumps`, `mf-bs-formulas-every-date`,
    `gir-risk-neutral-drift-unique`, `mf-merton-model-exists`, `ce-conditional-freezing-lemma`,
    `mf-jump-diffusion-payoff-every-date`.

Two panels of three read-only agents each, split as prose against statement, proof quality
(lenses 2, 3, 6) and mathematics (lenses 1, 4, 5, 8): the first at corpus 480, the second at 486 on
the coherence round. Neither found a mathematical error or a dishonest hypothesis.

### Standing first pass: prose against statement

First panel (18 items, applied in the coherence round's first commit):

- **"Lévy process"** was claimed for `JumpDiffusionProcess`, whose fields carry no path regularity.
  It now says the increments are those of a Lévy process, with no path regularity assumed.
- **"Price" at every drift.** At a drift other than the compensated one, `P` is not a martingale
  measure, so the conditional value is only a `P`-conditional expectation. Every price claim now
  names the compensated drift. The second panel sharpened this: the jump-diffusion market is
  incomplete, so even there it is an arbitrage-free price under `P`, not *the* price.
- **"Every model-level result can be met"**, while `MertonHyp` had no witness and every
  `JumpDiffusionHyp` theorem needs `∫ eˣ dν < ∞`. Narrowed then; `MertonHyp` is now witnessed
  (`mertonHyp_canonical`).
- **`Λ` meant two things**, the expected jump count of the single-date model and the rate of the
  process. Both were called "intensity". Single-date prose says "expected jump count", process
  prose says "rate".
- **"At every date"** read as one null set for all dates and strikes. The statements are per
  strike and per date `t < T`, almost surely; the prose says so.
- Also: "any jump law" without non-degeneracy; unverifiable "ch. 11" citations; the Wald martingale
  called "the Gaussian case" of the exponential-martingale lemma with no proof-term edge (true now,
  by derivation); stale "not covered" lines.

Second panel (6 fix-now, 7 nits, all applied):

- **"No such process is constructed"** survived in three scopes after the Brownian bridge
  constructed it without jumps. Those entries allow `Λ = 0`, so it was false. Each now says it is
  constructed only without jumps.
- **"Continuous-time FTAP, converse"** named the entry proving that the risk-neutral drift is the
  only martingale drift. The FTAP's converse is a different theorem (an equivalent martingale
  measure implies no arbitrage). Renamed.
- The roadmap called the Wald martingale "proved separately" after it was derived. It said the
  every-date put and call each lost their sign hypotheses (the put keeps `S₀ ≥ 0`). It said the
  Girsanov change of measure shares the exponential-martingale lemma (only for constant `θ`).
- **`map_restrict_prodMk_of_indep`'s docstring** said restricting to `s` keeps the law of `Y`. On
  `s` it is `P(s)` times that law; normalized by `P(s)`, i.e. given `s`, the claim holds. The
  docstring now says that.
- "Conditions on `Λ` and `ν` alone" left out the hypotheses on `S₀, K, σ, T`; two safe wordings
  dropped the compensated drift or `t < T`; "intensity" leftovers (two more, in the older
  `mf-merton-dominance` and `mf-merton-classic-display` descriptions, went with the build repair);
  the Brownian Black–Scholes entry claimed the put price function's formula "also proved" without
  stating it (now stated); "Theorem 5.1.6" for Saporito's Remark 5.1.6; a citation of a
  never-existing `condExp_payoff`.

### Upgrades executed

- **One conditional freezing lemma.** `condExp_comp_prodMk_of_indep` (Shreve's independence
  lemma) in `Probability/Analysis/IndepFreezing.lean`: for `X` measurable for `𝒢` and `Y` independent of
  `𝒢`, `𝔼[g(X, Y) | 𝒢] = ∫ g(X, y) d(law Y)(y)` for integrable, Banach-valued `g`. On each event
  of `𝒢` the joint law is a product (`map_restrict_prodMk_of_indep`), so Fubini gives the same
  integral over every such event. Mathlib conditions only on `σ(X)` (through `condDistrib`).
  - The bounded, real-valued `AmericanPut/Stopping/IndependentKernel.lean` is deleted, and the
    American put's Brownian transitions consume the general lemma.
  - On the process, `JumpDiffusionProcess.condExp_comp_prodMk`:
    `𝔼[g(X_t, X_T − X_t) | 𝓕_t] = ∫ g(X_t, y) dμ_{T−t}(y)`. Its case `condExp_comp` covers
    European payoffs. The put and call are instances: the call's 50-line put–call detour through
    linearity of `condExp` is gone, the put drops `K ≥ 0`, and the call drops `S₀, K ≥ 0`.
- **The Brownian bridge.** Brownian motion with drift is a `JumpDiffusionProcess` without jumps,
  witnessed on the constructed Brownian motion. The process results then give the Black–Scholes
  formulas at every date before maturity, and "only `r − σ²/2` is a martingale drift" (the converse
  of `discountedGBM_isMartingale`).
- **Merton's model exists** (`JumpDiffusionHyp.toMertonHyp`, `mertonHyp_canonical`). Merton's
  series comes from the general route (Gaussian smoothing), with the put series.
- **The Wald martingale is derived**: the exponential martingale of `αB`
  (`martingale_exp_sub_of_indep_increments`), so 75 lines of hand-rolled pull-out go. The first
  FTAP, constant-`θ` Girsanov and the jump-diffusion martingale property now rest on one lemma.
- **Mathlib consumed instead of re-proved:**
  - count–size independence of the canonical model by `indepFun_iff_hasLaw_prodMk_prod`; the
    repo's `indepFun_comp_of_measurePreserving` is deleted;
  - `HasLaw.identDistrib`;
  - `IsPreBrownianReal.eval_zero_ae_eq_zero` for `B₀ = 0` in the Brownian bridge, as the American
    put already does.
- **Duplication removed:**
  - "a function of the Brownian increment is independent of the past" stated once
    (`IsFilteredPreBrownian.indep_comap_of_eq_comp_increment`, on Mathlib's
    `comap_le_comap_of_eq_comp`), for the Wald martingale and the Brownian bridge;
  - price-function parity from the finite-state payoff identity `max_sub_max_neg`;
  - `JumpDiffusionProcess.isProbabilityMeasure` and `integral_exp` derived, so six statements drop
    `[IsProbabilityMeasure P]`;
  - `jumpDiffusionLogReturn` named;
  - `measurable_sum_range_prod`, `integral_exp_compensatedJumpPart` and
    `integral_lt_integral_of_ae_le_of_not_ae_eq` stated once;
  - the non-strict spot convexity and tangent bound follow from the strict ones;
  - `mertonTerminal_eq_jumpDiffusionTerminal` (`rfl`) checks the docstring claim "Merton's
    terminal price is the `κ = kΛ` case". Nothing consumes it yet, so it is not a proof-term edge;
    a single definition is backlog 1.
- **Second panel, proof quality** (13 findings on the coherence round):
  - It found a build break first. Brownian independence is stated for the function difference
    `X t - X s`, so `ring` saw `(X t - X s) ω` as an atom at both new "function of the
    increment" sites. The lifted lemma takes the pointwise identity `Z ω = f (X_t ω − X_s ω)`, so
    the difference never appears.
  - Applied: the lifted lemma; Mathlib's `eval_zero_ae_eq_zero`; the `simpa … using` fold in
    `condExp_comp`.
  - Kept: price-function parity cites `max_sub_max_neg`, the finance name of Mathlib's
    `max_zero_sub_max_neg_zero_eq_self`, so the jump-diffusion parity and the finite-state parity
    cite one identity. The real unification is one model-free parity (backlog 8).
  - Deferred (backlog 8): a `bsTerminal_standardize` step shared by the two no-jump price
    functions; `show`s that restate the goal; orienting `hi` in `map_restrict_prodMk_of_indep`;
    `Integrable.of_bound`; `mertonJump_compensated`'s `b = X → b = Y` shape; the put via `bsP`.

### Lens gradients

- **Inspired math.**
  - Exemplar: `jumpDiffusion_impliedVol_gt`. Strict Jensen over the strictly convex Black–Scholes
    price, plus implied-volatility existence: compensated non-degenerate jumps lift the implied
    volatility above `σ`, at every strike, for any such jump law.
  - Next: the Lévy exponent at every `θ` and the convolution semigroup, so that the jump-diffusion
    is a process and not a family of single-date laws.
- **Coherence.**
  - Exemplar: `condExp_comp_prodMk_of_indep`, one lemma feeding the American put and the jump
    process, filling a gap next to Mathlib's `condDistrib` version.
  - Next: route the remaining hand-frozen conditional expectations through it (backlog 4), and
    upstream it.
- **Zero slop.**
  - Exemplar: `condExp_call`, now a payoff and its integrability.
  - Remaining:
    - two private `condExp_func_increment`s (BrownianMartingale, PointwiseBracket);
    - put–call parity proved four ways;
    - Merton's series proved twice (backlog 1).
- **Architecture.**
  - Exemplar: put and call as instances of `condExp_comp`, which is the process case of the
    Foundations lemma; Wald from the general exponential martingale.
  - Next: one law-level model (`JumpDiffusionHyp` as a `HasLaw` against the canonical measure),
    and the law and process layer moved below `BlackScholes/`.
- **First principles.**
  - Exemplar: `martingale_iff` derives the compensated drift as the only martingale drift; the
    process structure is witnessed without jumps, and `MertonHyp` is witnessed.
  - Next: the process with jumps (`Λ > 0`), a witness for `PoissonRandomMeasure`, and a jump
    pricing measure derived from the physical one, as `BSCallHyp.exists_of_physical` does.
- **Idiomatic register.**
  - Exemplar: the section order `{m mΩ : MeasurableSpace Ω}`, Mathlib's `{m m0}` convention. It
    was learned the hard way: a later-declared `m` became the preferred instance.
  - Next: `IsJumpDiffusion`-style naming for the Prop-valued structure, strict-implicit `⦃s t⦄`
    binders, and splitting `jumpDiffusionHyp_canonical`'s conjunction.
- **Concept clarity.**
  - Exemplar: `mf-jump-diffusion-implied-vol-every-date`, which pins the quantifier scope, the
    domain of uniqueness and the existence gap in the outward-facing field.
  - Next: an implied-volatility function, so that the smile can be stated.
- **Elegance.**
  - Exemplar: `map_restrict_prodMk_of_indep`. Restricting to an event keeps the product
    structure, and the conditional lemma follows in about twenty lines.
  - Next: `squareSubTime_isMartingale` as freezing plus the Gaussian second moment, about 15 lines
    in place of 150.

### Ranked backlog

1. **One model.** Drop `JumpDiffusionHyp.J_meas` (`IdentDistrib` gives a.e.-measurability;
   `iIndepFun.map_fun_eq_infinitePi_map₀'`, `mgf_sum_of_identDistrib₀`) and prove
   `JumpDiffusionHyp ↔ HasLaw (Z, N, J) (jumpDiffusionMeasure Λ ν) Q`. `MertonHyp` becomes the
   Gaussian case, `merton_{call,put}_formula` and `merton_discounted_terminal` become corollaries,
   and `mertonStd` and the per-count lemmas go. [done: #305]
2. **The Lévy exponent and the semigroup.**
   - A `compoundPoissonMeasure Λ ν` in Foundations, with
     `μ_τ = N(bτ, σ²τ) ∗ compoundPoissonMeasure (Λτ) ν` and `mgf μ_τ θ = exp(τκ(θ))`. This
     replaces the inverted `integral_exp_logReturn ← discounted_terminal` dependency.
   - The Esscher–Wald family `exp(θX_t − tκ(θ))` as martingales for every `θ`.
   - `μ_s ∗ μ_t = μ_{s+t}`, pushed from Mathlib's `poissonMeasure_conv_poissonMeasure`. [#305]
3. **Construct the process with jumps.**
   - Kolmogorov extension of the semigroup, independent of the Brownian motion, plus "independent
     increments ⇒ `JumpDiffusionProcess` for the natural filtration".
   - This witnesses `Λ > 0` and, for finite `ν`, the Poisson random measure. [#305]
4. **Route the hand-frozen conditional expectations** through `condExp_comp_prodMk_of_indep`:
   - `squareSubTime_isMartingale` and both `condExp_func_increment`s;
   - the pointwise bracket, the simple Doléans exponential (about 110 lines re-proving the
     freezing of `exp(c·Δ)`, with one domination bound proved twice) and the `Q`-Brownian
     exponential martingale;
   - `condExp_exp_eq_of_indep_increment`, which then drops `hD_int` (it follows from the other
     hypotheses).
   - Then a `HasLaw Y μ P` form of the freezing lemma (the process-level lemma becomes one line),
     and one Fubini step for `integral_comp_prodMk_of_indepFun` and the freezing lemma. [#306]
5. **An exponential-Lévy abstraction** carrying the generic results:
   - `condExp_comp`, the martingale criterion and the restart property;
   - a bridge to Mathlib's `HasIndepIncrements`;
   - the converse bridge `JumpDiffusionProcess … 0 1 0 ν ⇒ IsFilteredPreBrownian`. [done: `JumpDiffusionProcess.hasIndepIncrements`, `.isFilteredPreBrownian`]
6. **Esscher for jumps.**
   - `JumpDiffusionHyp` under a pricing measure derived from the physical measure.
   - The compensator condition gives a one-parameter family of martingale measures, which is
     incompleteness made formal. [done: `compensated_tilted_iff`, `existsUnique_esscher`]
7. **The smile.** The `σ → 0` limit, then an `impliedVol` function, then Lee's moment formula. [#317]
8. **Smaller items:**
   - one model-free put–call parity, from which the four existing parities follow;
   - "American put ≥ Black–Scholes put" at `q = 0`, a cheap edge between the two towers;
   - the American put's `brownianLogState_isGaussianMarkov` as the rate-0 `condExp_comp`, and
     `brownian_condExp_transition` taking integrability and measurability as hypotheses (its
     bound and continuity supply only those);
   - the second panel's deferred proof nits (above);
   - upstream candidates: the conditional freezing lemma,
     `integral_lt_integral_of_ae_le_of_not_ae_eq`, tangent-line forms of convexity,
     `indepFun_prodMk_of_indepFun_prodMk`, `poissonMeasure_zero` (out of `BlackScholes/`
     meanwhile). [#628]

## 2026-10-08 — corpus 461 — the jump-diffusion axis: Merton derived, its Greeks, any jump law

Scope: the session's jump-diffusion work, corpus 447 → 461.

- `Probability/Analysis/IndepFreezing.lean` (new): the freezing lemma, its countable form, integrating out
  a countable variable, re-associating mutual independence.
- `Probability/Analysis/AffineMinorant.lean` (new): Jensen's inequality through a supporting line.
- `Probability/Jumps/CompoundPoissonMGF.lean`: the MGF with a random claim count.
- `BlackScholes/MertonModel.lean` (new): Merton's prices derived from the terminal law.
- `Models/Jumps/MertonGreeks.lean` (new): delta, gamma, vega and the shape of the price (#129).
- `Models/Jumps/JumpDiffusionMixing.lean` (new): the mixing formula, dominance, the compensator,
  Merton's formula for a general jump law.
- 14 entries: `ce-freezing-lemma`, `mf-compound-poisson-mgf-random-count`,
  `mf-merton-{call,put}-formula`, `mf-merton-discounted-terminal`,
  `mf-merton-{delta,gamma,vega}`, `mf-merton-call-convex-in-spot`,
  `mf-merton-call-increasing-in-vol`, `mf-jump-diffusion-{mixing-formula,call-dominates-bs,compensator}`,
  `mf-merton-general-jump-law`.

Three read-only agents: prose against statement; proof quality (lenses 2, 3, 6); the mathematics
(lenses 1, 4, 5, 8). The prose and mathematics reviewers read `JumpDiffusionMixing` before its
restructure, the proof-quality reviewer read the working tree during it. None found a
mathematical error or a dishonest hypothesis.

### Standing first pass: prose against statement

- `mf-merton-discounted-terminal` was named "the Compensator Is the Risk-Neutral Drift", and its
  docstring said the same. The theorem is `𝔼[e^{−rT}S_T] = S₀` at maturity with `−kΛ` built in:
  no martingale property, no uniqueness. It is now "the Compensated Discounted Terminal Price Has
  Mean S₀", and uniqueness, for any jump law, is cited to `discounted_terminal_eq_iff`.
- Coverage and roadmap said the compound-Poisson MGF went through the Poisson-count lemma, and
  that conditioning on a count, once written out "in three places", was now one lemma. The MGF
  did not use it, and `PoissonMaxima` still conditions by hand. The first is now true (the MGF
  goes through the generalized lemma); the second is stated.
- The general-law prose called `Q` "the pricing measure" for every drift correction `κ`; it is one
  only at the compensator. Now "a probability measure `Q`", with the compensator case named.
- `JumpDiffusionHyp`'s docstring called its fields "`MertonHyp`'s independence hypotheses", and
  the module called Merton "the Gaussian case". `MertonHyp`'s jumps are only a.e.-measurable, so
  it is not an instance and no lemma connects the two. Both now say so.
- An equation number. The new prose called the general formula Merton (1976), eq. (16), while
  `mf-merton-classic-display` gives eq. (16) to the `Λ′ = Λ(1 + k)` series. The paper could not
  be retrieved here to settle it, so the new prose cites no number (backlog 8).
- Smaller. The vega docstring never stated its conclusion. `mertonStd` and
  `mertonTerminal_eq_bsTerminal` claimed a law for a definition and for a pointwise identity. The
  put description showed a series proved only for the call. Three `MertonModel` descriptions
  lacked their hypotheses. The compound-Poisson scope said the expectation "is not defined"
  without `hint` (it is `+∞`, which the Bochner `mgf` records as `0`). Coverage still listed "jump
  laws other than lognormal" as not covered. `ce-freezing-lemma` said the conditional form is not
  proved, while `condExp_independent_kernel` proves a bounded case; that is now disclosed.

### Upgrades executed

- **One route through the jump part.** `indepFun_prodMk_of_indepFun_prodMk` (a rotation of the
  triple product of laws) turns the model's `N ⟂ (Z, J)` and `Z ⟂ J` into `Z ⟂ (N, J)`. Each
  model-level result is then the single-jump-part theorem at `Y = −κ + ∑_{i<N} Jᵢ`: the
  compensator in two rewrites (through the compound-Poisson MGF at 1), and Merton's general
  formula as the freezing lemma on jointly integrable data. Four per-count lemmas and a sign
  hypothesis on `S₀` went away.
- **Jump risk is never free, for any compensated jump law, in one Jensen step.**
  `le_integral_of_affine_le` with `bsV_spot_tangent_le`; Mathlib's `ConvexOn.map_integral_le`
  needs a closed domain. `MertonDominance`'s 13-rewrite Jensen floor is now one application of it.
  With `jumpDiffusion_call_le`, `C_BS(S₀) ≤ C ≤ S₀`.
- `integral_comp_of_hasLaw_of_countable` replaces the Poisson-named lemma: nothing in it used the
  Poisson law.
- Payoff integrability as positive parts of integrable functions (`Integrable.pos_part`),
  dropping `hS_0`, `hK`, `hY` and an `IsFiniteMeasure`.
- `integral_discounted_bsTerminal`: the discounted forward computed once.
- Probability instances derived from the law hypotheses on fifteen statements.
- Greeks: strict monotonicity and convexity in the spot and monotonicity in `σ` became theorems
  (`mertonVega_pos` had claimed monotonicity in its docstring).
- Small: `mgf_range_sum_of_iid` through `mgf_congr_of_identDistrib`; the Merton call series
  summable by `hasSum_integral_poissonMeasure`; `congr_deriv` for a `convert`.

### Lens gradients

- **Inspired math.** Exemplar: the mixing formula; a jump is a change of spot. Next: strict
  Black–Scholes convexity in the spot, so that for non-degenerate jumps every implied volatility
  exceeds `σ`, the smile's first consequence.
- **Coherence.** Exemplar: `indepFun_prodMk_of_indepFun_prodMk`, law algebra on
  `indepFun_iff_map_prod_eq_prod_map_map` filling a Mathlib gap. Next: upstream it, with the
  Poisson pgf and a Tonelli form of the freezing lemma.
- **Zero slop.** The Greeks prove each term bound twice, and the Merton layer has three copies of
  the pgf at `1 + k` (backlog 3).
- **Architecture.** `MertonModel` and the general route share no code (backlog 1).
- **First principles.** Exemplar: `JumpDiffusionHyp` leaves `κ` free and derives the compensator
  as the only root. Gap: nothing shows the hypotheses are satisfiable (backlog 5).
- **Idiomatic register.** The Greeks' hypothesis orders differ (`_spot` against `_sigma`);
  `PoissonPgf.` is a topic namespace; the Poisson weight `rexp (-Λ) * Λ ^ n / n !` is written out
  about fifty times.
- **Concept clarity.** Exemplar: `MertonHyp`'s "(N of (Z, J), Z of J, the Jᵢ of each other)".
  Next: proof-term edges for the cross-file prose, starting with "Merton is the Gaussian case".
- **Elegance.** Exemplar: `JumpDiffusionHyp.discounted_terminal`, the compensator read off the
  compound-Poisson MGF at 1 in three rewrites.

### Ranked backlog

1. **Collapse the Merton towers.** Weaken `JumpDiffusionHyp.J_meas` to a.e.-measurability
   (`mgf_sum₀`, the measurability `IdentDistrib` carries) so that `MertonHyp` is an instance, and
   prove Gaussian smoothing of a Black–Scholes price, `𝔼[C_BS(Se^G; σ)] = C_BS(Se^{m+v/2};
   √(σ² + v/T))` for `G ∼ N(m, v)`. `merton_call_formula` and `merton_discounted_terminal` become
   corollaries, and `mertonStd` goes. [done: `JumpDiffusionMerton.lean`]
2. `bsV_spot_strictConvexOn`, then implied volatility above `σ` for non-degenerate compensated
   jumps. The Greeks' shape theorems then hold for any jump law by integrating the Black–Scholes
   shape. [done: `SpotConvexity.lean`]
3. MertonGreeks: extract the gamma and vega term bounds (each proved twice), `gcongr` for the
   `mul_le_mul` chains, `positivity` for the `n = 0` terms; one `hasSum_weights_mul_mertonSpot` in
   MertonJumpDiffusion for the three pgf-at-`1 + k` copies. [done: `mertonGamma_summand_le`; the vega bound inlined as two `mul_le_of_le_one_right` steps]
4. The put, and put–call parity for any jump law:
   `C − P = S₀e^{−κ + Λ(𝔼[e^J] − 1)} − Ke^{−rT}`. [done: `JumpDiffusionOptionPrices.lean`]
5. A witness that `JumpDiffusionHyp` and `MertonHyp` are satisfiable (`exists_hasLaw_indepFun`).
   It is also how model-level theorems transfer to `mertonCallPrice` as a function. [done: `JumpDiffusionCanonical.lean`]
6. Foundations housekeeping:
   - the compound-Poisson random sum as one structure (assumed three times: CompoundPoissonMGF,
     PoissonMaxima, JumpDiffusionHyp);
   - `hasLaw_sum_range_gaussianReal` and the i.i.d. and compound MGFs moved to Foundations;
   - a Tonelli freezing lemma (a nonnegative `F` needs only section integrability);
   - `PoissonMaxima` routed through `integral_comp_of_hasLaw_of_countable`;
   - the bounded conditional freezing lemma (`IndependentKernel`) generalized into Foundations,
     with `integral_pair_of_indep_bounded` onto `integral_comp_prodMk_of_indepFun`. [#305]
7. Black–Scholes bridges:
   - one public `bsV`-expectation bridge in PriceBounds, replacing its private one and
     `integral_bsCall_payoff_eq_bsV`;
   - `bsV_nonneg_of_pos` into PriceBounds and `measurable_bsV_spot` into PDE;
   - `continuous_Phi` tagged `@[fun_prop]`.

   Deferred: PDE and PriceBounds re-verify most of the corpus. [done: `measurable_bsV_spot` to `PDE.lean`, `bsV_nonneg_of_pos` to `PriceBounds.lean`]
8. Check Merton (1976)'s equation numbers against the paper. `mf-merton-classic-display` cites
   eq. (16) for the `Λ′` series; recollection puts that at (19) and the general formula at (16). [#306]
9. The characteristic function of the log-price (Lévy–Khintchine at a fixed date) and Kou's
   compensator: lower value per effort until a Fourier-pricing consumer exists.

Dissolved:

- `Pi.le_def.mpr fun n ↦ …` → `fun n ↦ …`. Definitionally equal, but a lambda against a
  non-syntactic `≤` is an elaboration risk for no gain.
- `hasLaw_sub_div_of_gaussianReal` through `gaussianReal_div_const`. The same length, and its
  `.mk` proof terms would have to match syntactically.
- The vega `hfun` through `simp_rw`: style only. [#58]

## 2026-10-05 — corpus 447 — Itô's formula for adapted coefficients (B5)

Scope: `Probability/Brownian/Ito/ItoFormulaAdapted.lean` and the entry `sc-ito-formula-adapted`; corpus
446 → 447. Also `Probability/Brownian/Ito/AdaptedDrift.lean` (#237), which was owed a panel.

Three read-only agents: prose against statement, proof quality, and the mathematics. They read a
first version that asked for `f ∈ C³` with `f‴` bounded and stated the stochastic integral
through an existential.

### Standing first pass: prose against statement

- The description and docstrings said "a Brownian motion with continuous paths" and coefficients
  "continuous in time". The hypotheses are continuity of every path, of `B`, `σ` and `b`. Now
  said in the description, the snippet, the module docstring and the scope.
- The module's proof sketch named in-measure lemmas for "mean square" and "`L¹`" convergence.
  Reworded: in measure, from the stronger mode proved upstream.
- `adaptedItoProcess`'s docstring promised continuous paths with no hypotheses. It now names the
  lemma and its hypotheses, and says the process is meant for `t ≤ T`.
- The reference cited Karatzas–Shreve 3.3.3 bare. It now says which special case.
- The remainder lemma's docstring said "finite quadratic variation" and "`f ∈ C³`" for a
  statement about one sequence of partitions and pointwise derivatives. Rewritten with the lemma.
- `AdaptedDrift`: "on every path where the weight is continuous" hid that the weight is a bounded
  deterministic function. Reworded. Its module docstring cited a spec step; removed.
- The spec still listed B5 as in progress and a `ito_formula_adapted_local` that does not exist.

### Upgrades executed

- **`C²` instead of `C³`.** The remainder is bounded through the modulus of continuity of `f''`
  on the compact range of the path (`abs_discreteTaylorRemainder_le_of_abs_sub_le`), which is
  what the spec had planned. `f‴` and two hypotheses are gone.
- **No existential in the headline.** The integrand is `processToLpPredictable` of the bounded
  predictable process `f'(X)·σ`; the form against `M` is kept as `ito_formula_adapted_against`.
- **A path-level lemma, `ito_formula_of_tendsto`**, carries the discrete formula, the remainder
  and the uniqueness of limits. The main proof is three limits in measure, one extraction, and
  an application.
- `adaptedItoProcess` takes the integrand class, not `σ` and three proofs about it.
- `tendstoInMeasure_riemannStieltjes` takes the process up to modification, as the quadratic
  variation lemma already did; integrability on `(0, T]` comes from compactness, with no bound.

### Lens gradients

- **Inspired math / first principles.** Exemplar: nothing probabilistic happens after the
  subsequence is chosen. Next: B6. Every consumer named in the spec applies `exp`, so this
  theorem alone unblocks none of them.
- **Concept clarity.** Exemplar: the statement reads as the textbook's at time `T`. Next: every
  `t ≤ T`, then indistinguishability. The horizon is built into `itoContinuousMod T`, so this is
  not an application of the theorem at horizon `t`.
- **Coherence / architecture.** The in-measure forms of B2 and of the Riemann–Stieltjes brick,
  and three small helpers, sit in the new module. They belong with their bricks.
- **Honesty of B2.** `tendsto_weighted_qv_adapted` asserts `∫|…| → 0` with no measurability of
  `X`, so for a non-measurable `X` it says nothing. `hX_meas` belongs in that statement.

### Ranked backlog

1. **B6**: stop `X` at its exit from `[−N, N]` and apply `ito_formula_of_tendsto` on the stopped
   path. [done: `ItoFormulaAdaptedTD.lean`]
2. **Every `t ≤ T`, then the identity of processes**: decouple the partition endpoint from the
   horizon in the bricks. [done: #309]
3. **Time-dependent `f(t, x)`** through `discrete_ito_formula_2d`. [done: `ItoFormulaAdaptedTD.lean`]
4. **Relocate**: the in-measure lemmas into `AdaptedQuadraticVariation` (with `hX_meas` added to
   the `L¹` statement) and `AdaptedRiemannStieltjes`; the remainder lemmas into
   `ItoFormulaRemainder`; one home for the three copies of "subsequence converging almost
   surely" and of "`L¹` gives in measure" (`GirsanovPredictableTheta`). [done: the in-measure lemmas in `LocalisationInMeasure`]
5. **`unifPart_self` and `unifPart_zero`** as lemmas; they are re-proved inline about twenty
   times. [done: `UnifPart.lean`]
6. `AdaptedDrift`: split the path-level section from the adapted one (six `omit mΩ`), prove the
   Riemann–Stieltjes limit once in `DriftRiemannConvergence`, and say how `driftPath` relates to
   `driftContinuousMod`. [done: `DriftPath.lean`, `ae_trimMeasure_of_ae_prod`]
7. The SVI backlog of the block below, unchanged. [#318]

## 2026-10-05 — corpus 446 — the SVI tail condition and butterfly-freeness

Scope: `Models/ModelFree/SVI/TailCondition.lean`, `Models/ModelFree/CallPriceFunction.lean`,
`Probability/Gaussian/NormalTail.lean`, and the entry `mf-svi-butterfly-free-sign-formula`; corpus
445 → 446.

Two panels of three read-only agents. The first read a version that proved only `d₊ → −∞ ⟺
b(1+ρ) < 2` and one direction of the call limit, and found that the name "butterfly-free" was not
earned. The module was then extended and the second panel (prose against statement, proof
quality, the mathematics) read the result.

### Standing first pass: prose against statement

- First version: the entry and three docs attributed "butterfly-freeness as in Gatheral–Jacquier's
  Lemma 2.2" to a statement with convexity of the call where the lemma has `g ≥ 0`; the two are
  proved equivalent only for `σ > 0`. Now said in the entry scope, the coverage note and the
  README limitations, and the theorem heading no longer names the lemma.
- A README limitations line still said the converse of the large-strike limit was unproved after
  it was proved. Rewritten to the gap that remains: the law is not constructed.
- The module docstring said the large-strike limit "is" the condition `d₊ → −∞`. The file proves
  both equivalent to `b(1+ρ) < 2` for raw SVI and nothing more general. Reworded.
- A sentence I added, that a left-wing slope above `2` is allowed because it puts mass at zero,
  was false: a slope above `2` forces `C ≡ 1`, and only equality gives an atom. Removed; the
  docstring now says only that the left wing gets no atom of its own.
- `docs/open-problems.md` dropped the parameter conjuncts of `fullCertificateFormula_iff` and
  called the `σ = 0` formula "equivalent" to `g ≥ 0`. Both fixed.
- `IsNormalizedCallPrice` was described as "the properties of the map `K ↦ 𝔼[(S − K)⁺]`".
  Neither direction of that correspondence is proved, and the docstring now says so.

### Upgrades executed

- **The entry now proves what its name says.** Added: `(1 − K)⁺ ≤ C ≤ 1`, `C → 1` at strike `0`,
  monotonicity, the converse `C → 0 ⟹ b(1+ρ) < 2` by the Mills bound, and the capstone
  `butterflyFreeFormula_iff_isNormalizedCallPrice`.
- **General facts lifted out of the SVI file**: `ConvexOn.antitoneOn_Ioi_of_le`,
  `IsNormalizedCallPrice` with the constructor `of_convexOn` (from Roper's conditions alone), and
  the normal-tail lemmas. Three `Φ` lemmas that duplicated `Probability/Gaussian/NormalQuantile.lean` were
  deleted.
- `σ ≥ 0` dropped from the tail theorems (the bound uses `b|σ|`); the slope-at-least-two case is an
  eventual lower bound on `d₊`, reused by both converses.

### Lens gradients

- **Inspired math / first principles.** Exemplar: the boundary slope `b(1+ρ) = 2` is settled by
  the same two-line bound as the interior, with no appeal to Lee's moment formula. Next: the tail
  lemma is not about SVI. For any positive total variance, `C → 0 ⟺ d₊ → −∞`, since
  `−d₋ ≥ √(2k)`; SVI should be a corollary.
- **Concept clarity.** Exemplar: `IsNormalizedCallPrice.of_convexOn` separates Roper's conditions
  from their consequences. Next: the structure has no instance from a random variable.
- **Coherence / architecture.** The normal-tail lemmas sit in a new module because moving them
  into `StandardNormal.lean` and `RockafellarUryasev.lean` restales most of the corpus.

### Ranked backlog

1. **Finish B5** (unchanged): Taylor remainder, assembly, and the review of `AdaptedDrift`. [done: `ItoFormulaAdapted.lean`]
2. **Lift the tail lemma off SVI**: generalise `blackPlus` / `logBlackCall` over `w : ℝ → ℝ` and
   prove `C → 0 ⟺ d₊ → −∞` for any positive variance. [done: `BlackFormTail.lean`]
3. **Ground `IsNormalizedCallPrice`**: the easy direction (`S ≥ 0`, `𝔼 S = 1` gives the
   structure), then Roper's converse through `StieltjesFunction` on `−C'₊`. [done: `MarketCallPrice.lean`]
4. **The left wing**: `IsNormalizedCallPrice (bsSmile p) → b(1 − ρ) ≤ 2`, and the mass at zero. [#318]
5. **Fold `NormalTail` into its natural homes** at the next toolchain bump, when the whole ledger
   re-verifies anyway; move `strictAntiOn_of_convex_antitone_no_flat_tail` next to
   `ConvexOn.antitoneOn_Ioi_of_le`. [#318]
6. Split `eventually_le_blackPlus` into its two conclusions; SSVI as an evaluation of the formula. [done: SSVI (`SSVI.lean`, `mf-ssvi-tail-condition`); the first half was moot]

## 2026-10-04 — corpus 445 — the SVI polynomial-sign certificate, ported (#174)

Scope: Robert Martin's ButterflyFreeSVI development, 42 modules ported to
`MathFin/BlackScholes/SVI/` with statements unchanged, and three entries in
`benchmarks/svi_certificate.json`; corpus 442 → 445. Also `Probability/Brownian/Ito/AdaptedDrift.lean` (#237),
which had no panel of its own and is covered by the B5 backlog below.

Three read-only review agents: two read every module docstring against its file (A–M, N–Z); the
third read the corpus entries against their theorems, checked Durrleman's formula, the fixity of
the sign formula, hygiene, conventions and the licence. The parent adjudicated.

### The standing first pass — prose against statement

- Sixteen of the 38 module docstrings the port added outran or misdescribed their statements, and
  all are corrected. The pattern was dropped hypotheses: "no critical point with a negative value"
  for "no critical point `c > 0`", missing "nonconstant" and `f ≠ 0`, degree bounds, and twice a
  sign-variation difference called a signature. They had been written from declaration names.
- "Butterfly-free" in the headline entry's name, id and description outran the theorem, which
  proves positive variance and convexity in strike with no tail condition. The source's own proof
  review says to call it the Durrleman / strike-convexity certificate. Renamed
  `mf-svi-strike-convexity-sign-formula`, with the missing tail condition stated.
- "The semialgebraic description #174 recorded as open": existence is Tarski–Seidenberg, so the
  claim is the explicit quantifier-free construction. The description now names its atoms and says
  the formula is not expanded.
- The provenance note called the upstream repository Apache-2.0. It carries no licence file; the
  grant is the author's comment on #174. Reworded.
- `docs/open-problems.md` still listed #174 as active, and `coverage.md` and the README did not
  mention the port. Updated.

### Upgrades executed

- The definitions the corpus rests on (`Params`, `variance`, `slope`, `curvature`, `durrleman`)
  have docstrings; `durrleman` says it is meaningful only where the variance is positive.
- Six proofs adapted to the pin without changing a statement: Mathlib's `sigNeg` is no longer
  unfoldable from outside, so its uses go through `sigPos_neg`; two `simp` closes became explicit.

### Exemplars

- `weightedTraceForm_signature`: Hermite's identity for any nonzero real polynomial, repeated
  roots and conjugate pairs handled on the quotient, with no squarefreeness.
- `SignFormula` with `SignProgram.toFormula`: the certificate is a tree over
  `MvPolynomial (Fin 5) ℝ` with no parameter argument, so "fixed finite formula" is a type fact.

### Ranked backlog

1. **Finish B5**: the Taylor remainder in probability and the assembly, as in the previous block;
   review `AdaptedDrift` with it. [done: #309]
2. **The tail condition** on top of the strike-convexity formula: the call tends to `0` at large
   strikes iff the strict wing slope `b(1+ρ) < 2`, which would make the set butterfly-free. [done: `TailCondition.lean`]
3. **Make the formula inspectable**: a theorem listing or bounding its atoms, or a computable
   mirror of `certificateFormula`. [#318]
4. **Port hygiene** (lens 6): scope `maxHeartbeats`, `maxRecDepth` and `open scoped Classical` to
   the declarations that need them; drop the redundant `public import Mathlib` lines; docstrings
   for the remaining definitions (`numerator`, `rootVariance`). [#318]
5. **Ask upstream for a LICENSE file.** [done: `docs/sources.md` licence]
6. **Carried.** The earlier 2026-10-04 and 2026-10-03 backlogs stand. [retired: a pointer to the earlier backlogs, each item tagged there]

## 2026-10-04 — corpus 442 — B5's first-order term: Riemann–Stieltjes sums against an Itô integral

Scope: two steps toward B5 of the adapted-coefficient Itô formula.
- #235 relaxed `tendsto_weighted_qv_process` and B2 to weights with almost surely continuous
  paths (`tendsto_weighted_qv_process_of_ae_continuous`).
- `Probability/Brownian/AdaptedRiemannStieltjes.lean`: for `M = φ●B` and a bounded predictable weight `w`,
  `∑ₖ w(tₖ)ΔMₖ → ∫ w dM` in mean square, through dominated convergence in `L²(⟨M⟩)`. One entry,
  `sc-riemann-stieltjes-against-ito`; corpus 441 → 442.

Three read-only review agents: (1, 5, 7) plus the standing first pass; (2, 3, 6, 4, 8); and one
asked only whether B5's assembly can consume the two results as stated. The parent adjudicated and
executed the fixes below before opening the PR.

### The standing first pass — prose against statement

Six findings, all fixed:
- Both results asked the weight for almost sure continuity on all of `ℝ≥0`. The library proves
  `itoContinuousMod` continuous on `[0, T]` only, so B5's weight `f'(X)`, `f''(X)` did not meet the
  hypothesis the spec said it met. Both now ask for continuity on `[0, T]`
  (`ContinuousOn … (Set.Icc 0 T)`), which is all the proofs use: `tendsto_uncurry_stepσ` takes
  `ContinuousWithinAt`, and `exists_continuous_version_of_ae_continuousOn` stops the weight at `T`.
- "`∫ w dM = ∫ φ·w dB`" was stated outright in the module header, `coverage.md` and the spec, while
  the theorem took the class `χ` of `φ·w` as a hypothesis nobody discharged.
  `coeFn_mulLI_weightLp` now constructs it.
- "The sums converge" was no single statement: it took the convergence of step integrals composed
  with their identification as sums. `tendsto_integral_sq_riemannStieltjes_sub` states it, in the
  mean-square form B2 uses, and the entry's scope item disclosing the gap is gone.
- The description read as if the limit lived in `L²(⟨M⟩)`. Reworded.
- `reference` said "against a continuous `L²` martingale". `M` is `φ●B`, one class per time.
- `abs_uncurry_stepσ_le` said the step process "takes a value of `θ`", false at `n = 0`.

### Upgrades executed

- **Zero slop (lens 3).** The ε–δ block of the adapted Riemann bridge is two lemmas,
  `abs_uncurry_stepσ_le` and `tendsto_uncurry_stepσ`, shared by the bridge and the new module.
- **Idiom (lens 6).** `MeasurableSet.himp` for the implication set, `coeFn_weightLp` in place of
  unfolding the definition, dot notation and `trans_lt` in the extracted lemma.
- **First principles (lens 5).** `tendsto_uncurry_stepσ` assumes continuity at the one point it
  uses, within `[0, T]`.

Adjudicated rather than executed: the same ε–δ block sits in four more files, and the right home
for it is beside `cell_collapse` (backlog 2). That touches core modules, so it is a sweep.

### Exemplars

- The route through `L²(⟨M⟩)`: continuity of the integral against `M` plus dominated convergence
  removes freezing, and with it every regularity demand on the driver.
- `ae_bracketMeasure_of_ae_forall` consumed with `measurableSet_tendsto_fun`: the convergence set
  is predictable, which is exactly what moves "almost every path" to "`⟨M⟩`-almost everywhere".

### Ranked backlog

1. **Finish B5** (lens 4), in this order. `driftContinuousMod` continuous on `[0, T]` almost
   surely, copying `itoContinuousMod_continuousOn` over `drift_ae_eventually_sup_lt`. The drift
   part of the first-order term, a pathwise Riemann sum. The Taylor remainder in probability, from
   `∑|Rₖ| ≤ ρ(maxₖ|ΔXₖ|)·∑(ΔXₖ)²` and `tendsto_qv_adapted`; `tendsto_ito_remainder` is for `B`
   only, but `abs_discreteTaylorRemainder_le` is reusable. The assembly, with
   `itoContinuousMod_modification` at the partition times and `tendstoInMeasure_ae_unique`.
   `X₀` must be `𝓕₀`-measurable. [done: `DriftProcessModification.lean`]
2. **One cell-sum convergence lemma beside `cell_collapse`** (lenses 4, 8):
   `∑ⱼ 𝟙_{(tⱼ,tⱼ₊₁]}(s)·g(tⱼ) → g(s)` for `g` continuous at `s` from the left, by squeezing the left
   endpoint. `ItoIntegralRiemannBridge`, `ItoIntegralRiemannBridgeTD`, `WeightedQuadraticVariation`
   and `DriftRiemannConvergence` each carry the ε–δ block. Left-continuity is the natural class for
   a predictable weight. [#308]
3. **`weightLp` and `integrandLp`** (lens 2). Two constructors for the class of a process in
   `L²(⟨M⟩)`; bridge them through `integrandLp_eq`, or state the limit as `sIntegral`, so the
   first-order term joins the characterised integral. [#632]
4. **Lift three repeated steps** (lens 3): `Lp` convergence from dominated convergence
   (`tendsto_toLp_of_dominated_convergence`, also in `StochasticIntegralCharacterisation`);
   "cross the weight, split on `φ = 0`" into `LpMulIsometry`; and `MemLp.of_bound` for a bounded
   predictable process against any finite predictable measure. [#308]
5. **`itoIntegralAgainst_stepSP`** beside `itoIntegralAgainst_elementary` (lens 8), and the cell
   decomposition of `stepσ` beside `stepσ`, so the new module stops importing the freezing module. [#307]
6. **Carried.** The 2026-10-03 backlogs stand, except item 2 of the corpus-441 one, done in #235
   and here. [retired: a pointer to the earlier backlogs, each item tagged there]

## 2026-10-03 — corpus 441 — the quadratic variation of an Itô process with adapted σ (B1, B2)

Scope: steps B1 and B2 of the adapted-coefficient Itô formula
(`docs/specs/2026-07-05-adapted-ito-formula-design.md`).
- `Probability/Brownian/Ito/AdaptedStochasticIntegralFreezing.lean` (B1): the freezing defects
  `Dₖ = ΔMₖ − σ(tₖ)ΔBₖ` of `M = σ●B` are orthogonal and sum to the error of the frozen Riemann–Itô
  sum, so `∑ₖ ‖Dₖ‖² → 0`.
- `Probability/Brownian/AdaptedQuadraticVariation.lean` (B2): `∑ₖ w(tₖ)(ΔXₖ)² → ∫₀ᵀ wσ² ds` in `L¹` for
  `X = X₀ + A + σ●B`, and the unweighted `∑ₖ (ΔXₖ)² → ∫₀ᵀ σ² ds`. One entry,
  `sc-thm-7.4.5-adapted`; corpus 440 → 441.

Three read-only review agents split the lenses: (1, 5, 7) plus the standing first pass; (2, 3, 6);
and (4, 8). The parent adjudicated and executed the fixes below before opening the PR.

### The standing first pass — prose against statement

Nine findings, all fixed:
- The spec's open question for B5 had its premise backwards. It said the continuous modification of
  `σ●B` is not adapted to the natural filtration. `itoContinuousMod_isStronglyPredictable` proves it
  predictable for that filtration; what it lacks is continuity on every path
  (`itoContinuousMod_continuousOn` gives almost-sure continuity on `[0, T]`). So B5 needs the
  weighted quadratic variation relaxed to almost-sure continuity, not an augmented filtration. The
  error came from `ItoProcessPredictable`'s module docstring, which contradicted the theorem seventy
  lines below it; fixed there too.
- The snippet and `coverage.md` called the weighted form the input of the Itô formula's
  second-order term. Its own hypotheses exclude that formula's weight `f''(X)`, for the reason
  above. Both now say so.
- The spec's plan said one estimate serves both B2 and B5's first-order term. B1 landed unweighted,
  and `∑ₖ ‖Dₖ‖² → 0` gives only `‖∑ₖ wₖDₖ‖ ≤ C_w√n·(∑ₖ ‖Dₖ‖²)^{1/2}`; B2 escapes this because each
  of its freezing terms carries a factor `ΔMₖ`. The status section now says what B5 needs instead.
  The plan's integrand also had `w²` for `w_{⌊s⌋ₙ}²`.
- The roadmap's dated note gave the continuous modification as the reason adapted Itô is no longer
  gated, without saying that B5 still needs the relaxation. It now does.
- "A Lipschitz drift path" in the description, the module docstring and `coverage.md`: `hA` has one
  constant for every `ω`, a bounded drift rate. Said so in all three.
- `A` is not assumed measurable. For a non-measurable drift the Bochner integrals take the junk
  value `0` and the theorem says nothing. Now disclosed in the module docstring, the entry's scope
  and `coverage.md`. Adding the hypothesis would make it dead in both theorems; it belongs with the
  `TendstoInMeasure` interface that uses it (backlog 1).
- `sc-thm-7.4.5` pointed to the new entry as "the form ⟨X⟩_T = ∫σ²". That entry builds no bracket,
  so it now says "the equipartition limit".
- The spec's B3 row said "mostly done", citing `pricePathDrift`, whose Itô part is the `Lp`
  representative at each time, with no path regularity. It now says "partly done" and names
  `itoContinuousMod`.
- The spec said `docs/hjm-program.md` §5 assumes this formula. §5 names the constant-coefficient
  `ito_formula_expBrownian`, which does not reach D1's adapted `Y`. Reworded.

### Upgrades executed

- **Coherence (lens 2).** Cauchy–Schwarz in expectation is now one lemma in
  `FiniteMeasureCauchySchwarz.lean`, `integral_abs_mul_le_sqrt_mul_sqrt`, read off Mathlib's
  `integral_mul_norm_le_Lp_mul_Lq`. `sq_integral_le_measureReal_mul` (six call sites) and the
  probability form `integral_abs_le_sqrt_integral_sq` are its `g ≡ 1` cases, which retires a
  separate 25-line Hölder assembly. `disjoint_cells` was Mathlib's
  `Monotone.pairwise_disjoint_on_Ioc_succ` and is deleted. The bounded-weight-times-`L²` step is
  Mathlib's `memLp_top_of_bound` with `MemLp.mul'`. `‖g‖² = ∫ g²` is the library's
  `lp_two_norm_sq`, not a fourth copy.
- **Zero slop (lens 3).** `sum_cellIntegrand` and its a.e. computation are gone: `sum_freezingDefect`
  telescopes the process (`Finset.sum_range_sub`, `itoProcessCLM_zero_time`,
  `itoProcessCLM_terminal_eq`) and assembles the frozen increments by linearity. The weight bound
  `|wσ²| ≤ C_w C²`, proved twice, is one lemma. The Brownian term is no longer restated through the
  `L¹` bound's calc, a terminal `ring_nf` is `congr 1; ring`, and the rate algebra moved into the
  bound lemma, so the limit needs no `congr'`. Redundant `0 ≤ C` hypotheses left the two
  Brownian-term lemmas.
- **Idiom (lens 6).** Bare terms for the square and product bounds, `trans_eq` for two-step calcs,
  `simpa … using` for the sign of the drift constant, `Finset.sum_le_card_nsmul`,
  `NNReal.coe_le_coe` in place of a cast, one `variable` block in the freezing module, the drift
  hypotheses in an outer section that the unweighted corollary reuses, and unused `open scoped`
  dropped.
- **Inspired math and clarity (lenses 1, 7).** The identity `∑ₖ ‖Dₖ‖² = ‖∫σ dB − ∑ₖ σ(tₖ)ΔBₖ‖²` is a
  named theorem (`sum_norm_sq_freezingDefect`) rather than a rewrite inside the limit. The module
  docstring says which hypotheses each part uses: only the Brownian term needs the weight's
  adaptedness and path continuity, which puts B5's relaxation in one lemma.

Adjudicated rather than executed: one agent asked for `hA_meas` plus a `TendstoInMeasure` corollary
now. The hypothesis would be dead in the two `L¹` theorems, so the corollary waits for B5, which
will fix the form it consumes (backlog 1). Exposing `coe_stepSP` and adding the `unifPart`
endpoint lemmas edit core modules that restale about thirty entries, so they are one sweep
(backlog 4), not part of this PR.

### Exemplars

- `sum_norm_sq_freezingDefect` with `tendsto_sum_norm_sq_freezingDefect`: the freezing estimate is
  recognised rather than proved. Orthogonality makes the defect energy equal to the frozen
  Riemann–Itô error, and B4 finishes.
- The B2 split: the martingale's quadratic variation becomes the Brownian weighted quadratic
  variation with weight `wσ²`, whose fourth moments are Gaussian, so no BDG bound is needed.
- `abs_mul_sq_sub_le`: the pointwise algebra done once, with an explicit `linarith` certificate.

### Ranked backlog

1. **B2 by difference of squares, with the interface B5 consumes** (lenses 8, 3, 5). Write
   `aₖ = ΔXₖ`, `bₖ = σ(tₖ)ΔBₖ`, `eₖ = aₖ − bₖ = ΔAₖ + Dₖ`. Then
   `E|∑ₖ wₖ(aₖ² − bₖ²)| ≤ C_w(∑ₖ ‖eₖ‖²)^{1/2}(∑ₖ ‖aₖ + bₖ‖²)^{1/2}`, with
   `∑ₖ ‖eₖ‖² ≤ 2Cₐ²T²/n + 2∑ₖ ‖Dₖ‖² → 0` and the second factor bounded. The drift stops being a
   special case, `abs_mul_sq_sub_le` and most of the integrability bookkeeping go, and the general
   lemma (weighted quadratic variation is stable under an `ℓ²(L²)`-negligible perturbation) also
   serves B6 and covariation. It needs `A` measurable, so it is where `hA_meas` and the
   `TendstoInMeasure` form arrive. [#308]
2. **Relax the weight's path hypothesis** to almost-sure continuity, or almost-sure continuity at
   almost every time, in `tendsto_weighted_qv_process`, B2 and B4 (lens 4). The fluctuation term
   never uses continuity and the Riemann term is dominated convergence. This admits B5's weight
   `f''(X₀ + A + itoContinuousMod)` and B6's stopped integrands `𝟙_{[0,τ]}σ`. [#346]
3. **B5's first-order term through the integral against `M`** (lens 4).
   `∑ₖ f'(X_{tₖ})ΔMₖ = ∫ (step) dM` (`itoIntegralAgainst_simpleProcess`), and the isometry against
   `M` with dominated convergence in `L²(⟨M⟩)` gives `∫ f'(X) dM = ∫ f'(X)σ dB`. That is B4 for the
   measure `⟨M⟩` in place of `trim_T`, and `simpleAssemblyOfMeasure ν` already takes a general `ν`.
   The alternative is orthogonality of the weighted defects `wₖDₖ` via
   `itoIntegralCLM_smulAdapted`. [done: `AdaptedRiemannStieltjes.lean`]
4. **The partition and step-process API** (lenses 2, 3). `unifPart_zero`,
   `unifPart_self (hn : n ≠ 0)` and `unifPart_succ_sub` beside `unifPart`, replacing about sixteen
   inline copies of the endpoint facts and five of the cell length. And one public `coe_stepSP`
   beside `stepSP`: it is private in `ItoIntegralLocality`, verbatim in
   `ItoIntegralRiemannBridgeAdapted`, and `uncurry_cellStep` is a third copy. [#307]
5. **One "bounded weight × `L²`" step** (lens 3). `WeightedQuadraticVariation` (twice),
   `ItoFormulaC2`, `ItoFormulaTD` and `ItoIntegralRiemannBridgeAdapted` repeat what
   `memLp_top_of_bound` with `MemLp.mul'` gives in a line.
   `GirsanovPredictableTheta.integral_sqrt_le_sqrt_integral` is `integral_abs_le_sqrt_integral_sq`
   at `f = √D`. [#308]
6. **Generalities proved at call sites** (lens 4). `norm_sq_increment_le` holds for any a.e.-bounded
   integrand and belongs beside `norm_sq_increment_eq_bracket`; its band computation is item 6 of
   the previous review. `inner_freezingDefect_eq_zero` is an instance of "Itô integrals of
   disjointly supported integrands are orthogonal". Pythagoras for a finite orthogonal family
   belongs in a general module, or Mathlib. `cellIncrement` belongs in the freezing module, where
   the defect statements could use it. [#308]
7. **Index by `Fin n`** (lens 6). `(Finset.range n).attach`, inherited from `stepσ`, leaks into
   public statements and forces the `sum_attach` shuffles. [#307]
8. **Carried.** The 2026-10-03 (corpus 440) backlog stands; nothing on it was touched. [retired: a pointer to the corpus-440 backlog, each item tagged there]

## 2026-10-03 — corpus 440 — the BrownianMotion bump, the IsStochasticIntegral instance, and stale gap claims

Scope: three merged PRs.
- #230 bumps BrownianMotion 314f04a → 0d5b6eb. Lean and Mathlib are unchanged and no source
  changed. It corrects prose the bump made false (the continuous-modification docstring) and five
  places that still said #196 waited for a stable pin.
- #231 corrects the `mf-compound-poisson-mgf` description, which understated its proof, and the
  market-making docstrings and `docs/patterns.md`, which said Mathlib has no matrix `tanh`, no
  matrix-valued differentiation and no matrix-exponential calculus.
- #232 adds `Probability/Brownian/Ito/StochasticIntegralCharacterisation.lean`: the integral against `M = φ●B`
  is an `IsStochasticIntegral` (BrownianMotion, J. van Winden) for `M` stopped at `T`. One entry,
  `sc-ito-is-stochastic-integral`; corpus 439 → 440; closes #196.

Three read-only review agents split the lenses: (1, 2, 4); (5, 7) plus the standing first pass;
and (3, 6, 8). The parent adjudicated and executed the fixes below in one follow-up PR.

### The standing first pass — prose against statement

Ten findings, all fixed:
- "An extension in the upstream sense need not be `L²`-continuous", in six places. The uniqueness
  theorem itself shows every extension agrees with the isometric integral on the common domain.
  What is true, and what defeats the density argument, is that continuity is not *assumed*. The
  prose now says so.
- The reason given for defining the domain up to indistinguishability was the incompleteness of
  the natural filtration. That is wrong: `𝟙_{V×N}`, with `V` not Borel and `N` a nonempty null set,
  is indistinguishable from `0` and not jointly measurable, whatever the filtration. Incompleteness
  matters only in `ae_bracketMeasure_of_ae_forall`, whose docstring had it right. Fixed in the
  module doc, `IsPredictableVersion`, `coverage.md` and the entry's scope.
- The module paraphrased `IsStochasticIntegral` as "any two extensions agree". It says that `I`
  agrees with each extension.
- "Degenne's characterisation" in the entry's name, the module title and the docs. The predicate
  is J. van Winden's, in Degenne's package; it is now "BrownianMotion's". The entry's `reference`
  already named van Winden.
- "Bounded predictable processes by uniform approximation": `approxBounded` converges pointwise
  under a bound. Now "bounded pointwise approximation".
- "Mathlib has no dominated form" of `L^p` convergence holds only for `p ≠ 1`
  (`tendsto_lintegral_norm_of_dominated_convergence`), and the library already reaches `L²` through
  BrownianMotion's `uniformIntegrable_of_dominated_singleton` and Vitali. Both are now said, with
  what the new lemma adds: `p < 1` and infinite measures.
- `CompoundPoissonMGF`'s module and theorem docstrings still claimed `𝔼[exp(tS)]` for a random `N`
  and called the conditioning step "standard"; #231 had fixed only the corpus description. Both now
  state the mixture form and say that the conditioning on `N` is not formalised.
- A stale sentence in `MatrixMarketMakingRiccati` ("the pin carrying none") contradicted #231's own
  correction.
- The entry's scope did not say that the domain and the driver are `L²` objects, the textbook
  localised domain not covered, and that no maximality of the domain is claimed. Added.
- `cadlagModif` is adapted only if its right-continuous filtration is also complete (a nit).

### Upgrades executed

- **Coherence and zero slop (lenses 2, 3).** Seven re-derivations now consume the library's own
  lemmas: `ae_fst_mem_Ioc_trimMeasure` (the hand-computed time bound and the separate time-origin
  argument become one `ae_fst_mem_Ioc_bracketMeasure`), `MemLp.toLp_congr`, `MemLp.toLp_add` and
  `MemLp.toLp_const_smul` (both definitional), `Lp.tendsto_Lp_iff_tendsto_eLpNorm''`,
  `tendstoInMeasure_of_tendsto_Lp`, and BrownianMotion's `measurableSet_predictable_univ_prod` with
  `Measurable.indicator` for the initial band.
- **Zero slop (lens 3).** Gone: a `toMeasurable` detour (`Measure.prod_prod` takes arbitrary sets),
  an unused `with` binding, a duplicate filter, a no-op `omit`, and the `|·|`/`‖·‖` round trips (the
  band lemmas now take a norm bound). The opaque `all_goals first` discharge in the truncation step
  is now an indicator truncation, bounded by `norm_indicator_le_norm_self` twice.
- **Elegance (lens 8).** The initial-band identity is derived from the band identity at `i = 0`,
  the two integrands agreeing `⟨M⟩`-a.e., instead of being re-proved.
- **Idiom (lens 6).** The `L^p` lemma is `tendsto_eLpNorm_sub_of_dominated_convergence`, with
  Mathlib's hypothesis names, and no longer assumes `p ≠ 0`.
- **Concept clarity (lens 7).** The uniqueness section says the argument never uses `M`, and why
  the indicators are cut at a time `K`. `integrator` says the predicate reads it only through
  increments, almost surely, so its representatives do not matter. `sIntegral` says its name echoes
  upstream `SIntegral`.

### Exemplars

- `Agree.of_tendsto`: both extensions pass to the limit in measure, and limits in measure are a.e.
  unique. These few lines are why no `L²` continuity is needed.
- `ae_bracketMeasure_of_ae_forall`: one bridge from "indistinguishable" to "`⟨M⟩`-a.e.", its
  predictable-set hypothesis sitting exactly where the uncompleted filtration bites.
- `sIntegral_ae_eq_of_isRiemannStieltjesExtension`: the version dominates its own truncations.
- `domain`: the smallest set the predicate allows, closed under indistinguishability by
  construction and under nothing else.

### Ranked backlog

1. **Lift the uniqueness half to BrownianMotion** (lenses 4, 2, 5; all three agents). The
   `Uniqueness` section uses only the extension fields of both integrals and the generation of the
   predictable σ-algebra by rectangles. The general theorem: two Riemann–Stieltjes extensions for
   the same `Y` and `𝓕` agree a.s. on every common-domain process with a predictable version.
   Corollary: an extension whose domain consists of such processes is an `IsStochasticIntegral`.
   It needs `Filtration.generateFrom_predictableRectangles` upstream, of which MathFin's
   `generateFrom_predictableRect` is the natural-filtration case. `isStochasticIntegral` then
   shrinks to a few lines and `IsOtherExtension` disappears. [#315]
2. **Modification invariance, and the instance for the continuous `M`** (lenses 1, 7).
   `IsStochasticIntegral` sees `Y` only through a.e. increments at fixed times, so it is unchanged
   when `Y` is replaced by a modification (a short BrownianMotion lemma). Then restate the headline
   for `t ↦ itoContinuousMod … (min t T)`, the `M` a probabilist means. [#315]
3. **Upstream the `L^p` dominated convergence to Mathlib** (lens 2), generalised to countably
   generated filters as `tendsto_integral_filter_of_dominated_convergence` is. Route Mathlib's
   `tendsto_approxOn_Lp_eLpNorm` and MathFin's two Vitali call sites (`L2MartingaleConvergence`,
   `LpContinuousMartingaleConvergence`) through it. [#315]
4. **A functional monotone-class theorem** (lenses 8, 4). Mathlib has none, and the Dynkin →
   simple → bounded chain here is its proof specialised. State it once — a submodule containing
   the π-system's indicators and closed under bounded pointwise limits — with or after item 1. [#315]
5. **Structure and names** (lens 6), folded into item 1: `IsPredictableVersion` as a structure over
   Mathlib's `IsStronglyPredictable`; `Agree` as a `Submodule`; `band` and `bottomBand`
   abbreviations; `cut` renamed `restrictIic`; `induction … using MeasurableSpace.induction_on_inter`
   syntax; partial unions through `Set.accumulate`. [#315]
6. **One "trim → product null set" lemma** (lens 3). The trim-then-`prod_prod` computation is
   written out by hand across the Itô tower (`ItoIntegralLocality`, `ItoIntegralL2Dense` twice,
   `ItoIntegralCLM`, `DriftProcessModification`), and the time-origin fact twice. [done: `ae_trimMeasure_of_ae_prod`, cited in `AdaptedDrift.lean`]
7. **#231 follow-through** (lens 2): define `matrixRiccatiCoeff` as `hÂ.cfc (riccatiCoeff · T t)`. [#321]
8. **Carried.** The 2026-10-01 backlog stands. The next depth leap is the adapted-coefficient Itô
   formula (#48; the 2026-07-05 spec's B1, B2, B5 and B6, the rest of it having landed since). [retired: a pointer; the adapted-coefficient Itô formula landed in #309, the two-process one is #48]

## 2026-10-01 — corpus 438 — quantitative risk management: quantiles, VaR for every law, ES for every integrable loss, copulas, extremes, the ASRF limit

Scope: 30 new modules and `benchmarks/quantitative_risk_management.json` (65 entries, all `full`).
They are drawn from McNeil–Frey–Embrechts (2015) and the QRM Exercise Book (Hofert–Frey–McNeil
2020).
- The base layer is `Probability/Laws/Quantile.lean`, the generalized inverse CDF, which Mathlib lacks.
- `valueAtRisk` and `expectedShortfall` are defined for every law. Rockafellar–Uryasev, ES
  coherence, Acerbi–Tasche and the dual representation are proved for every integrable loss.
- Further results: the Gaussian ES closed form from the old Gaussian R–U file; VaR by bisection;
  VaR superadditivity (Bernoulli, infinite-mean Pareto, a Gaussian pair iff α < 1/2);
  elicitability (pinball loss for VaR, a three-law counterexample for ES); expectiles; the
  standard-deviation principle; copulas and Sklar (continuous margins); Hoeffding's covariance
  identity; Marshall–Olkin with the first-to-default link; GEV/GPD domains of attraction and the
  Poisson–GPD maximum; Bernoulli mixtures; the ASRF quantile as the limit of portfolio VaR;
  Gaussian VaR/ES-optimal portfolios being Markowitz portfolios; the equicorrelation floor; and
  the square-root-of-time rule for GBM log-losses.

Six forked sub-agents wrote most of the leaf modules and the parent integrated them. Three
read-only review agents split the lenses: (1, 2, 4); (5, 7) plus the standing first pass; and
(3, 6, 8). The parent adjudicated.

### The standing first pass — prose against statement

Ten definite overclaims were found, and all are fixed:
- `qrm-rockafellar-uryasev` and the `isLeast_rockafellarUryasev` docstring said "attained at
  `VaR_α`". `IsLeast (range …)` says only that the minimum is attained. The minimizer is
  `rockafellarUryasev_valueAtRisk`, now cited. "Every law" became "every integrable loss" in the
  name and the module title.
- `qrm-es-dual-representation` said the maximum is "attained by a function of X". The statement
  gives *some* `D`. That fact moved to the scope, as a remark about the proof.
- `qrm-basel-irb-formula` claimed "the Basel IRB risk-weight formula". The theorem proves the
  ASRF worst-case default rate. The entry is renamed, and `VasicekIRB.lean` now says what it does
  not model: LGD, expected-loss subtraction, the maturity adjustment and the 12.5 scaling.
- The `qrm-large-portfolio-lln` scope said "Glivenko–Cantelli-style uniform" convergence. It is
  pointwise convergence at every point simultaneously, almost surely.
- `expectedShortfall_isLUB_representingSet` said the dual representation "identifies" the ADEH
  representing set. That identification is not proved, and the docstring now says so.
- Four descriptions stated a value proved by a neighbouring lemma, not by their own statement:
  the FtD spread `λ₁+λ₂+λ₃`, the HHI identity, the exponential VaR, and Gaussian coherence "for
  the levels risk managers use". Each now cites the lemma or states the narrower fact.
- The `qrm-es-adeh-representation` snippet carried a stray `[IsProbabilityMeasure P]` binder
  before `P` was bound. It elaborated only because the daemon's REPL auto-binds implicits.

Judgment calls were taken as proposed:
- the quantile-convergence hypothesis is phrased as a unique quantile;
- "no scoring function" is relative to finite expected scores;
- the names "square-root-of-time … log-losses" and "additive for monotone functions of a common
  factor";
- the witness of the Gumbel MDA is named;
- `α ∈ (0, 1)` is stated where it was missing.

### Upgrades executed

- **Coherence (lens 2) and architecture (lens 4).** Duplicated quantile facts now live once, in
  `Probability/Laws/Quantile.lean`:
  - `quantile_eq_iff`, moved from `RiskClosedForms`;
  - `quantile_expMeasure`, now at general rate, replacing a private rate-1 copy in
    `GeneralizedPareto`;
  - `uniformIoo_Iic`, replacing four proofs that uniform `(0,1)` gives `Iic c` mass `c`, in
    `Quantile`, `Copula` and `BernoulliMixture`.
- **Coherence (lens 2).** `VasicekIRB`'s negated-factor law is now Mathlib's `gaussianReal_neg`,
  not a hand-rolled pushforward. The reviewer's other "re-derived" claim, the preimage form of
  `HasLaw.measureReal_eq`, did not hold: Mathlib's lemma is for set-builder events. The adapter
  stays, with a docstring saying why. `Set.Ioi_union_left` does not exist at the pin.
- **Zero slop (lens 3).** Removed the dead private `integrable_max_sub'` (`Expectile.lean`), plus
  the no-op tactics and unused-variable warnings the sub-agents left. Every new module builds
  without warnings.
- **Concept clarity (lens 7).** `HoeffdingCovariance` now points to `Copula.lean` for the
  Fréchet–Hoeffding bounds, where it had said they were "not proved".

### Exemplars

- `quantile_le_iff` (`Probability/Laws/Quantile.lean`): one Galois connection, from which every VaR
  property is read off. It needs no case analysis for atoms or flat stretches.
- `expectedShortfall_add_le`: subadditivity is the Rockafellar–Uryasev objective at
  `VaR_X + VaR_Y` plus `(a + b)⁺ ≤ a⁺ + b⁺`.
- `expectedShortfall_mono_level`: monotonicity in the level falls out of the dual
  representation, because raising `α` relaxes the density bound.
- `tendsto_valueAtRisk_oneFactorLossFraction`: the ASRF quantile as a genuine limit theorem.
  The chain is Etemadi's strong law, the empirical CDF, quantile convergence, and VaR equivariance.

### Ranked backlog

1. **One discriminant Cauchy–Schwarz** (lenses 3, 4; two agents). It is derived three times:
   `covariance_le_sqrt_mul_sqrt`, `sqrt_portfolioVarN_add_le`, and a strict form in
   `VaRSuperadditivity`. Lift `(∀ t, 0 ≤ a t² + b t + c) → b ≤ 2√a√c` to `Foundations`. Then
   `sqrt_variance_add_le` becomes the two-asset case of `sqrt_portfolioVarN_add_le`. [done: `FiniteMeasureCauchySchwarz.lean`]
2. **Quantile convergence under convergence in distribution** (lens 1, 2). Use Mathlib's
   Portmanteau theorem. The a.s. version follows, and the ASRF limit then holds in distribution. [#319]
3. **The positive-part identity `max t 0 = t + max (−t) 0`** (lens 3). It is case-split four times
   (`Expectile`, `Elicitability` ×2, `ExpectedShortfall`). Use one lemma from Mathlib's posPart API. [#319]
4. **Tail-integrability helper** `integrableOn_valueAtRisk_Ioo` (lens 6). The
   `(integrableOn_valueAtRisk hX).mono_set (Ioo_subset_Ioo_left hα.1.le)` term appears about
   eight times. [#319]
5. **`Expectile` via `StrictAnti`** (lens 8). Prove `strictAnti_expectileGap` once. Uniqueness,
   the `hset` characterization and `expectile_mono` then become `injective` / `le_iff_le`,
   replacing five `nlinarith` calls. [#319]
6. **Small lifts.**
   - `Phi_eq_iff` belongs in `NormalQuantile`.
   - `cdf_map_eq_measureReal` and `measure_Iio_quantile_le` belong in `Quantile`.
   - Make the Gaussian VaR of a `HasGaussianLaw` variable public. It is now duplicated between
     `VaRSuperadditivity` and `GaussianRiskMarkowitz`.
   - Prove `medianShortfall_eq_valueAtRisk` through `quantile_le_iff`, not by unfolding `sInf`.
   - Add a named `correlation` (written inline four times). (The transfer lemma
     `IsCoherentRiskMeasure → IsCoherentRisk` became the removal of `IsCoherentRisk`, #364:
     one structure, `IsCoherentRiskMeasure`.) [#319]
7. **Breadth still open from the triage.**
   - Sklar's theorem for general margins (the distributional transform).
   - The Clayton copula as a measure (gamma frailty).
   - Fisher–Tippett–Gnedenko and Pickands–Balkema–de Haan.
   - Uniform (Glivenko–Cantelli) convergence of the empirical CDF.
   - Expectile closed forms (Ex. 8.14) and coherence for α ≥ 1/2.
   - Identifying the ADEH representing set of ES with the bounded densities. [#319]

## 2026-09-25 — corpus 373 — Girsanov: jointly independent increments under Q

Scope: `isQBrownianMotion_of_expMartingale` now concludes `HasIndepIncrements` on `[0,T]` where it
concluded independence of two increments at a time (`increments_iIndepFun_of_expMartingale`,
`hasIndepIncrements_of_expMartingale`), and the four Girsanov entries (`gir-const-theta-qbm`,
`gir-simple-adapted`, `gir-thm-9.1.8`, `gir-thm-9.1.8-predictable`) state it. They stay `full`,
revising the criterion recorded the same day in `docs/coverage.md`, which counted path continuity
as part of the gap. The review widened the change to the seven structure entries that encoded
"independent increments" the same pairwise way. Three read-only review agents split the lenses:
(1, 2, 4); (5, 7) plus the standing first pass; and (3, 6, 8). The authoring agent adjudicated. The
local slot has no Lean, so the GitHub runners were the checker; the refactor broke two rewrites,
fixed from the build log. There were no blockers.

### The standing first pass — prose against statement

- **The change's own prose overclaimed in six places**, all fixed:
  - `docs/coverage.md` said the previous section's gap was closed. That section names two, and
    path continuity is still open. Its status paragraph said the entries derive the
    finite-dimensional law; they derive three properties that fix it, an implication Mathlib
    proves on `ℝ≥0` (`HasIndepIncrements.isPreBrownianReal_of_hasLaw`) and the library does not
    restate for `[0,T]`. It also conditioned on `𝓕_{t_n}` where `𝓕_{t_{n−1}}` is meant.
  - The `AxiomAudit.lean` section header still read "`B^θ` is a `Q`-Brownian motion".
  - In four descriptions "on [0, T]" bound only the last property, and `N(0, t−s)` increments
    are false past `T`.
  - `gir-thm-9.1.8-predictable` and the README wrote the process as `B_u + ∫₀ᵘθ ds`. The Lean
    states the result for an adapted modification of it.
  - `sc-thm-9.1.8` called the bounded results stronger than its assumed field. They hold on
    `[0,T]` only, and for the opposite sign convention.
  - "The finite-dimensional law of a Q-Brownian motion" is that of a standard Brownian motion;
    it does not depend on Q.
- **Older prose**, fixed:
  - `docs/bridges.md` and `docs/mathematical-architecture.md` called the result "a genuine
    `Q`-Brownian motion". The roadmap's 2026-07-05 and 2026-07-10 updates do too. Being dated
    records, they stay as written, and a new phase entry records the correction.
  - Three Lean docstrings and the blueprint's Brownian-motion node credited `IsPreBrownianReal`
    to Degenne's package. It is in Mathlib.
- **Encodings behind "faithful" claims.** `bm-def-5.1.1` and `cv-poisson-def`, whose scopes say
  "Faithful Lean encoding", stated independence of two increments at a time. `bm-def-5.1.1` was
  also indexed by `ℝ`, so its increment law constrained negative times. Both now use
  `HasIndepIncrements` on `ℝ≥0`. Five structure specifications with the same pairwise field
  (`bm-thm-5.1.7`, `bm-cor-5.3.4`, `bm-thm-5.3.5`, `sc-thm-9.1.1`, `sc-thm-9.1.8`) now use
  `HasIndepIncrements` too.

### Upgrades executed

- **Coherence (lens 2), all three agents.** The corpus has one notion of independent increments,
  Mathlib's `HasIndepIncrements`, wherever it states one. `IsExpQMartingale.adapted` is Mathlib's
  `StronglyAdapted`, the predicate Degenne's `IsFilteredPreBrownian` uses.
- **Zero slop (lens 3), all three agents.** Removed:
  - the pairwise lemmas `increments_indepFun_of_expMartingale` and `Btheta_increments_indepFun`,
    which had no consumers (pairwise independence is `iIndepFun.indepFun` of the joint
    statement);
  - eight re-derivations of `Measurable (Y u)`, now `IsExpQMartingale.measurable`;
  - the second proof that the variance is nonnegative (the law lemma takes the variance as a
    parameter);
  - dead `have`s and `set … with` in the induction;
  - the `mgf_id_gaussianReal` / `0 * a` entry ramp repeated at the three callers of
    `map_eq_gaussianReal_of_mgf`, which now takes the MGF in the shape they produce and ends in
    `simpa`.
- **First principles (lens 5).** The two copies of the AM–GM integrability block are one
  Cauchy–Schwarz lemma, `integrable_exp_mul_exp`, via `MemLp.integrable_mul`: the certificate that
  shows why.
- **Elegance (lens 8).** `increments_iIndepFun_of_expMartingale` is a three-step calc, where it
  was a nine-`have` ladder: the joint characteristic function equals that of a Gaussian linear
  combination at `1`, which is the product of the marginals. That is the Cramér–Wold shape.
- **Concept clarity (lens 7).** The docstrings say the zero start is restated, not derived, and
  that independence from the past `𝓕_s` is not claimed. The descriptions tell the like-for-like
  story: `B` is assumed pre-Brownian, and `B^θ` gets the finite-dimensional laws of a Brownian
  motion. Nothing about paths is assumed or concluded.

### Exemplars

- The `IsExpQMartingale` abstraction. The four Girsanov theorems got the stronger conclusion
  through statement-only edits; their proofs did not change.
- The calc in `Y_increments_mgf_range`: the tower property in four named Mathlib steps
  (`integral_condExp`, `condExp_mul_of_stronglyMeasurable_left`, `integral_mul_const`,
  `Finset.prod_range_succ`), the textbook proof line for line.
- `hasIndepIncrements_of_expMartingale`: Mathlib's predicate, proved in Mathlib's idiom (`of_nat`,
  `iIndepFun_iff_finset`, `iIndepFun.precomp`).

### Ranked backlog

1. **Independence from the past, and the filtered conclusion** (lenses 1, 4, 5; all three agents).
   - The deterministic conditional MGF already gives `Y_t − Y_s ⟂ 𝓕_s`. For `A ∈ 𝓕_s`, the
     increment's MGF under `Q[·|A]` is Gaussian, so `map_eq_gaussianReal_of_mgf` and `Indep_iff`
     give independence. That is the "conditional MGF ⟹ independence" lemma Mathlib lacks.
   - A second, process-agnostic lemma would follow: adapted with increments independent of the
     past implies `HasIndepIncrements`, by a set-level induction.
   - Together they would retire the MGF induction and the characteristic-function computation
     (about 170 lines). They would also strengthen the conclusion to the `IsFilteredPreBrownian`
     shape that textbook Girsanov states. [done: `hasIndepIncrements_of_indep_past` (`Probability/Dependence/IndepPast.lean`)]
2. **Path continuity under a continuous `B`** (lens 5). Under `IsBrownianReal B μ`, every drift
   here is Lipschitz in `t` for each `ω`, and `Q ≪ μ`, so `B^θ` has a.s. continuous paths. State
   the predictable case for the drift `∫₀ᵘθ ds` itself via the modification transfer. The two
   Theorem 9.1.8 entries would then deliver Definition 5.1.1 on `[0,T]`. [done: `GirsanovFiltered.lean`]
3. **Make the finite-dimensional gloss a statement** (lenses 2, 7).
   - `HasIndepIncrements.isGaussianProcess` gives `IsGaussianProcess (fun t : Set.Iic T ↦ Y t) Q`
     in a few lines, since `Set.Iic` has `OrderBot`.
   - Add the mean and the covariance `min s t`, or a horizon-restricted
     `isPreBrownianReal_of_hasLaw`, which is a candidate for upstream. [done: `IsExpQMartingale.isGaussianProcess`, `covariance_eq`]
4. **The fixed-`Q` characterization in upstream vocabulary** (lens 1).
   `(∀ T, IsExpQMartingale Q 𝓕 Y T) → IsPreBrownianReal Y Q`, via
   `HasIndepIncrements.isPreBrownianReal_of_hasLaw`. With backlog 1 this becomes
   `IsFilteredPreBrownian`: the exponential-martingale characterization of Brownian motion. [done: `ExpMartingaleBrownian.lean`]
5. **`Fin` indexing** (lenses 4, 6, 8; two agents). State the MGF lemma for
   `t : Fin (n+1) → ℝ≥0`, the shape of both `HasIndepIncrements` and `iIndepFun_iff_charFun_pi`.
   That removes the `dite` extension `c` and the finset re-bounding. [retired: moot after the `IsBrownianOn` restatement]
6. **Names** (lenses 6, 7; all three agents).
   - `isQBrownianMotion_of_expMartingale` and the `Btheta_*isQBrownianMotion*` theorems assert
     the continuity-inclusive notion, now that Mathlib separates `IsPreBrownianReal` from
     `IsBrownianReal`.
   - The private `Y_…` and `linComb` lemmas embed a variable name.
   - Rename after backlog 3 settles what the conclusion is called. [done: `isBrownianOn_of_expMartingale` (renamed from `isQBrownianMotion_of_expMartingale`)]
7. **Upstream candidates** (lens 2).
   - The pairwise corollary for non-adjacent increments, `HasIndepIncrements.indepFun_sub_sub'`
     (Mathlib has only the adjacent case).
   - A public `map_eq_gaussianReal_of_mgf`, a special case of Mathlib's MGF-uniqueness TODO. [#315]
8. **Older duplication** (lens 3).
   - `integrable_expY` and `integrable_exp_Y_increment` repeat a law-transfer chain that
     `mgf_pos_iff` shortens.
   - `condExp_expY` and `condExp_Y_increment` repeat the `exp(aY − ½a²t)` factoring.

Adjudicated down:
- The Gaussian-vector route to independence (`HasGaussianLaw.iIndepFun_of_covariance_eq_zero`).
  It needs joint Gaussianity plus a covariance computation, so two agents found it longer.
- Trimming the hand-written `(t k : ℝ)` casts. They keep separately elaborated statements
  syntactically aligned for `rw`. [done: `integrable_expY_sub`, the factorisation inlined as `sub_eq_neg_add` and `Real.exp_add`]

## 2026-09-18 — corpus 373 — bisection converges to the implied volatility

Scope: the new `MathFin/Probability/Analysis/Bisection.lean` (the bisection method and
its convergence at a threshold); `MathFin/Models/BlackScholes/BisectionIV.lean` (the
Black–Scholes instance, `impliedVol_bisection_converges`, corpus entry
`mf-impliedvol-bisection`); `bsV_continuousOn_sigma` in `ImpliedVolatility.lean`;
and the narrowed description of `mf-impliedvol-bracket`. Three read-only review
agents split the lenses: (1, 2, 4); (5, 7) plus the standing first pass; and
(3, 6, 8). The authoring agent adjudicated and ran all Lean serially. There were
no blockers.

### The standing first pass — prose against statement

- The session started from an overclaim. `mf-impliedvol-bracket`'s description
  and `BisectionIV`'s module docstring called an IVT existence-and-uniqueness
  lemma "the bisection-method correctness statement" and said a bracket
  "suffices for convergence". Convergence is now proved, and the old
  description says what its lemma proves.
- The panel caught four more gaps in the new prose, all fixed:
  - The outward prose did not state where the index starts. The Lean counts
    from `n = 0`, Burden–Faires from `p₁`, so an unindexed `/2ⁿ⁺¹` reads as
    twice the true accuracy.
  - "Needs only strict monotonicity" left out that the root is an input. A
    strictly increasing `f` with a jump can straddle `C` with no root, and the
    midpoints then converge to the jump.
  - "The only implied volatility" was too strong: `implied_volatility_unique`
    covers positive ones only.
  - Numerical Recipes was cited for implied volatility, which it does not treat.

### Upgrades executed

- **Coherence (lens 2), flagged by all three agents.** `impliedVol_bracket_exists`
  re-derived Mathlib's open-interval IVT through two `lt_iff_lt` legs. It now
  consumes `intermediate_value_Ioo`, so continuity gives existence and strict
  monotonicity gives only uniqueness, the split its docstring describes.
- **Right generality (lenses 4, 5, 6; checklist item 7), flagged by two
  agents.** The trap uses only that `σ` is the threshold of `f` against `C`
  (`f x < C ↔ x < σ` on the bracket), so `StrictMonoOn` over-assumed. The core
  now takes the threshold hypothesis, and the step's two branches are the
  equivalence's two directions. Strict monotonicity is the instance
  (`hmono.lt_iff_lt`). `mapsTo_bisectStep` also lost an `hσ` derivable from the
  trap.
- **Architecture (lens 4).** The generic method moved to
  `Probability/Analysis/Bisection.lean`, which imports only Mathlib, so a quantile or VaR
  consumer need not import Black–Scholes.
- **Zero slop (lens 3), flagged by two agents.** `bsV`'s continuity in `σ` was
  derived twice. It is now `bsV_continuousOn_sigma`, used by
  `bsV_strictMonoOn_sigma` and by the headline, whose two BS inputs now both
  read `….mono hpos`.
- **Concept clarity (lens 7).** The headline proves its own "the":
  `∀ σ' > 0, bsV σ' = C_obs → σ' = σ` is one of its conjuncts.
- **Elegance (lens 8).** Halving is now a one-step lemma
  (`bisectStep_snd_sub_fst`) iterated by a forward `rw` chain, the same shape as
  the trap → `bisect_mem`.

### Exemplars

- `bisect_mem`: the invariant, `Set.MapsTo.iterate` and the base case in one
  line.
- `bisect_snd_sub_fst`: stated with no hypotheses, exactly as general as it is
  true.
- `tendsto_bisectMid`: checklist item 13 verbatim, a single squeeze term.

### Ranked backlog

1. **The textbook bisection theorem** (lenses 1, 7, 8; two agents). For every
   `f`, the step preserves the straddle `{I | f I.1 < C ∧ C ≤ f I.2}`, the same
   `MapsTo.iterate` shape. With continuity, the nested endpoints converge to
   *a* root at the same rate. That is Burden–Faires Thm 2.1, with no
   monotonicity, and the threshold theorem becomes the corollary that names
   the root. [#317]
2. **Implied volatility from no-arbitrage alone** (lens 5). Replace the bracket
   hypothesis with `C_obs ∈ ((S − Ke^{−rT})⁺, S)`. This needs the limits of
   `bsV` as `σ → 0⁺` and as `σ → ∞`, which MathFin does not have yet. The result
   would be that every arbitrage-free call price has a unique implied
   volatility, and bisection finds it. [#317]
3. **VaR by bisection** (lens 1). The threshold form would cover a
   right-continuous CDF at its quantile (`F x < α ↔ x < VaR_α`) without
   continuity or strictness. Land it together with that consumer in
   `RiskMeasures/`. [done: `ValueAtRiskBisection.lean`]
4. **Safeguarded Newton** (lens 4). `mapsTo_bisectStep` uses only that the split
   point lies in the bracket.
   - Extract a split at any interior point.
   - State the a-posteriori bound `|mid − σ| ≤ (bₙ − aₙ)/2`.
   - A Newton–bisection hybrid then inherits the enclosure.
   - `NewtonConvergence`'s basin induction would read better as a
     `MapsTo.iterate` too. [#317]
5. **Naming** (lens 6). `impliedVol_bracket_exists` is generic in `f`. A
   Mathlib-register name would change the corpus snippet, so defer it to the
   entry's next touch.

Adjudicated down: generalizing the codomain to a `LinearOrder` (the threshold
form already covers that) and a `StrictAntiOn` variant (bisect `-f` instead). [#317]

## 2026-09-06 — corpus 371 — American put option boundary geometry (#175)

Three review agents split the eight lenses: proof architecture and upstream
coherence (1, 2, 4), statement semantics and contribution metadata (5, 7),
and proof presentation and register (3, 6, 8). This was a source review, not
an independent replay of the source project's kernel audit. The authoring
agent adjudicated the findings and handled all native Lean checks serially.

### Exemplars and executed upgrades

- **Inspired mathematics / beautiful mathematics:** the straight-line pricing
  comparison and three-point maximum argument derive the interval property;
  it is not supplied as an assumption. The documentation now explains that
  mechanism before pointing readers to the geometric conclusion.
- **Upstream coherence / first principles:** rewards use MathFin's explicit
  GBM and the actual stopping-time supremum on the constructed completed
  Brownian space. Added `AEHorizonValue` to the port and curated axiom guards
  for its two equivalences, so the relation between pointwise and almost-sure
  horizon bounds is available to consumers rather than left implicit.
- **Architecture:** preserved the stopping-definition, normalization,
  comparison, interval, and geometric layers. Deliberately excluded the
  separate classical-regularity development from this contribution.
- **Zero slop / idiomatic register:** all 173 ported proof bodies match the
  pinned source after namespace, module, and comment normalization. Fixed a
  generated `## Result` label that accidentally named prose as a declaration;
  curated the result maps of the six principal entry-point modules. Adopted
  MathFin's public-module convention without changing mathematical proofs.
- **Concept clarity:** benchmark statements name the concrete stopping
  boundary and the exact five scalar parameter inequalities. Documentation
  distinguishes geometric convexity from classical curvature and does not
  claim universality over arbitrary Brownian probability-space representations.
  Fixed the YAML generator's default textbook attribution for this new source
  using explicit `metadata.alignment_source`, with a regression test preserving
  the legacy fallback for existing entries.

### Ranked follow-up upgrades

1. **Named usual-filtration Brownian certificate** (probability API follow-up):
   expose the existing process and conditional-transition facts through the
   upstream Brownian-motion predicate for the completed usual filtration.
   This would make semantic inspection easier; the review did not identify
   a mathematical defect in the current route. [#596]
2. **Reusable analytic core** (architecture follow-up): extract general
   parabolic three-point and rectangle lemmas from the financial namespace
   where they would serve independent applications. [#219]
3. **Broader API curation** (documentation follow-up): replace remaining
   mechanically selected module-result lists with intentional public API maps.
   The main semantic dependency spine is documented already.

Verification results for the port are recorded in
[`american-put-boundary.md`](american-put-boundary.md) and the generated
verification ledger; the source project's historical audit is not counted
as a new full-proof-closure replay for this port. [retired: all 172 American modules already list curated results; the one gap fixed]

## 2026-08-07 — corpus 351 — martingale representation on the Brownian filtration, and continuous-time completeness

Scope: the nine-task program behind `Foundations/{BrownianCylinderGeneration, ItoIntegralLocality,
DoleansStepRepresentation, WienerExponentialTotality, MartingaleRepresentation, MarketCompleteness}`,
its cleanup pass, and the corpus work that landed with it. Corpus 348 → **351** (320 `full`,
18 `library_wrapper`, 13 `reduced_core`, 0 placeholder); `gir-thm-9.3.4` moved `reduced_core → full`.

Protocol deviation, named as the last round named its own: this was not a three-agent panel at the
close. It was eleven scoped review passes, one or two per task, plus this closing read of the shipped
modules against the program record. Every pass was independent and adversarial — several overturned an
implementer's claim, one overturned the controller's own strategy — but each saw a single task. Nobody
read the program whole until now, which is why the recurring cross-task pattern below took nine tasks to
become visible. Re-run the panel at the next proof session.

Per-lens **exemplar → next upgrade**:

- **1 Inspired math.** *Exemplar:* the re-framing that made the theorem cheap. Issue #49 had filed
  representation as a consequence of the adapted-integrand Itô formula. It is not one. Surjectivity of
  an isometry onto a closed subspace is a *totality* statement about its range, and the whole proof is
  an orthogonal decomposition — no Itô formula for `f(∫θ dB)`, no pathwise quadratic variation. Second
  exemplar, one floor down: `itoIntegralCLM_restrictAfterCLM`, "restricting an integrand to `(u,T]`
  removes exactly the past of its integral," which is what turns the *terminal* identity an Itô formula
  hands out into an identity for an inner increment. That single lemma is what lets a Doléans
  exponential over a partition be assembled at all. *Upgrade (HIGH):* the theorem proves `φ` exists and
  is unique and never says what it is. Two routes were named here, #182 (Clark–Ocone) and #183 (the
  localized Itô formula's integrand). **#183 landed 2026-08-07** and reaches the capability for claims
  the Itô formula already covers — `discountedGBM_eq_itoIntegral` now states `gfx =ᵐ [σ·Ŝ(·)]`, a
  stated delta. It does *not* touch the representation's `φ` for a general `L²` claim, which is what
  #182 is for; the upgrade stays HIGH on that half.
- **2 Coherence.** *Exemplar:* `Measure.ext_of_charFunDual` consumed as Cramér–Wold in one step, and
  `condExpL2` used through the Hilbert API because it is *definitionally*
  `Submodule.orthogonalProjectionOnto` — neither argument is re-derived in finance clothing.
  *The finding, and it is the headline:* three separate general lemmas landed in application files and
  each had to be moved. `itoIntegralCLM_simpleAssemblyHorizon` existed in **three** copies; the locality
  facts sat in `DoleansStepRepresentation` when `ItoIntegralLocality` exists to hold them;
  `itoProcessCLM_zero_time` and `integral_itoIntegralCLM` sat in `MartingaleRepresentation` when
  `ItoIntegralProcessGeneral` is their floor. Three in one program is a rate. *Upgrade (HIGH):* ask the
  placement question at **dispatch**, not at review — a task brief that names the destination file for
  each general fact it expects to produce. #185 clears the residue (`mulBddCLM` vs the older hand-rolled
  `truncCLM`, `inner_eq_integral_mul` inlined at seven sites, an MGF-to-Gaussian-law block written three
  times in `ExpMartingaleQBrownian`).
- **3 Zero slop.** *Exemplar:* four specified statements turned out false or underivable and every one
  was reported rather than forced through. `coeFn_smulAdapted` as drafted was false (`(t,ω) ↦ Z ω` is
  not predictable for merely `𝓕_a`-measurable `Z`; the repair multiplies by `𝟙_{a<t}·Z`, which is a
  generating predictable rectangle and a bonus total CLM). Two statements in `WienerExponentialTotality`
  were missing `IsPreBrownianReal B μ` and were false without it, with a counterexample sharp enough to
  distinguish the *right* one (`B ≡ Z`, time-constant but random) from a wrong one that fails for the
  wrong reason (`B ≡ 0` collapses `𝓕_T` to `⊥`). And `constDoleans_sub_one_eq_itoIntegral` was reported
  first as "unprovable" and corrected to "not derivable from the exported API" — the weaker, true claim.
  Then the strengthening: `hF1` was a hypothesis `eq_zero_of_orthogonal_stepDoleans` did not need, and it
  was **dropped from the public signature**, not underscored. A second instance,
  `stepDoleans_sub_one_mem_range`'s `(_hs0 : s 0 = 0)`, was underscored to clear a `lake lint` error and
  logged as #184 — the underscore being the tell that it silences the linter and leaves the theorem
  weaker than what was proved. The final whole-branch review ruled it fix-now rather than issue-later,
  on the grounds that it was a *new* declaration, so the branch would have introduced the very defect
  this review ranks HIGH. Dropped in `6530fae`; the hypothesis was inert (`stepDoleansExp … 0` is the
  empty product, and the worker `stepDoleans_aux` never took it).
- **4 Architectural ingenuity.** *Exemplar:* the crown is stated as **surjectivity of an isometry the
  library already had**, not as a bespoke theorem. `itoIsometryCentered` corestricts `itoIntegralCLM`
  to `centeredBrownianL2 := lpMeas 𝓕ᴮ_T ⊓ (ℝ ∙ 1)ᗮ`, `itoIsometryCentered_surjective` closes it, and
  `itoIsometryEquiv` is one `LinearIsometryEquiv.ofSurjective` call. So `itoIntegralCLM` gains a
  structure theorem and the library gains no parallel construction. The codomain's *definition* is the
  mathematical content. *Upgrade (MED):* `mulBddCLM` was extracted mid-proof as the general operator
  (bounded multiplication on `L²`, arbitrary measure) and instantiated twice in the same file, which is
  the right instinct — but it sits **above** the special case it should absorb. The extraction and the
  DAG placement are the same question, asked once (see lens 2).
- **5 First principles.** *Exemplar:* `PricesGainsAtZero` is hypothesised and then *guarded*.
  `pricesGainsAtZero_self` proves `μ` satisfies it, so nothing downstream is vacuous;
  `pricesGainsAtZero_of_gains_martingale` derives it from the textbook condition. The header states
  plainly which step of the textbook second-FTAP proof is hypothesised (EMM ⟹ gains are a fair game,
  which needs `∫ φ dS`) and which is proved. Elsewhere the same discipline: `𝔼[∫₀ᵀ φ dB] = 0` is proved
  one floor down rather than assumed, and `M 0` being a.e. constant is the representation read at
  `t = 0` rather than a hypothesis. And the corpus flip is the anti-smuggle — `gir-thm-9.3.4` was a
  `Prop`-structure whose conclusion was a bundled field read off by projection, and it is now the real
  theorem. *Upgrade (MED):* the two guards are never **composed**. Guard 1 is proved directly, so the
  file never exhibits guard 2's hypothesis triple as inhabited. Routing `pricesGainsAtZero_self` through
  the guard makes it load-bearing, and wants the general-integrand Itô process bundled as a `Martingale`
  — an object worth having on its own. #186.
- **6 Idiomatic register.** *Exemplar:* `omit [IsProbabilityMeasure μ]` applied exactly where the callee
  does not need it, verified against the callees rather than cargo-culted; and the `have`-binder rule
  becoming *binding in the plan* after it recurred, instead of being re-raised per task. *Upgrade
  (MED):* the two `lake lint` failures on underscored `def` names landed in consecutive rounds because
  the first fix swept the reported instance and not the class. The class is real and discoverable
  without CI: every other `_T` def in this tower (`itoIsometry`, `trimMeasure`, `itoIntegralCLM`,
  `simpleAssemblyHorizon`, `itoAssemblyHorizon`, `timeMeasureHorizon`) lives in a sub-namespace, and
  `MartingaleRepresentation` declares only `namespace MathFin`. Either sub-namespace it or record the
  rule where an author reads it before pushing.
- **7 Concept clarity.** *Exemplar:* the docstrings record the **amendments in the artifact**, not only
  in session reports. `WienerExponentialTotality`'s "why the hypotheses are what they are" carries the
  counterexample that forced `hB`, and says why the obvious counterexample fails.
  `ItoIntegralLocality`'s header opens with "the definitional wrinkle it has to survive" and states the
  falsity that was discovered mid-task. `MarketCompleteness` says which `IsEMM` fields the corollary
  consumes (`isProb`, `ac`) and that `martingale` rides along unused so the statement stays in the
  vocabulary a reader looks it up under. A reader learns the mathematics *and* what it cost.
  *The counterweight, and it is not small:* the `## Result` section that `CONTRIBUTING.md:103` requires
  was missing from four of the six new modules. Root cause is worth stating flatly — implementers were
  pointed at an exemplar file that also omits it. The exemplar beat the written rule four times before
  anyone checked the rule, and when the cleanup pass went to fix it, the *destination* file for the
  lemma moves (`ItoIntegralProcessGeneral`) had none either. The drift is older than this program.
  *Upgrade (HIGH, cheap):* make it mechanical. `tests/test_router.py` already enforces
  `@[expose] public section` on every `module`-header file; a `## Result` presence check is the same
  gate and would have caught five files.
- **8 Beautiful math.** *Exemplar:* the sentence the whole theorem reduces to. `z ⊥ range`, so
  `∫ z·D = ∫ z·(D−1) + ∫ z = 0` for every step Doléans `D`: the first term dies because `D−1` is in the
  range, the second by centering, and totality kills `z`. Alongside it, the observation that the
  totality theorem needs no centering hypothesis at all, because the family already contains the
  constant `1` (take `h ≡ 0` over one cell, where every factor is `exp 0`). *Upgrade (MED):* the
  argument's shape is only tested in one dimension. Step B of the totality proof is already stated over
  an arbitrary `Fintype ι` and pushes into `ℝ^ι`, so it generalizes to a vector driver for free; the
  Doléans rung does not, because of the cross terms. #180 is where we find out whether the decomposition
  was the right shape or the convenient one.

**Upgrades executed this session (the program).**

1. **Three general-lemma relocations** (lens 2/4): the three-way `itoIntegralCLM_simpleAssemblyHorizon`
   dedup to one definition site; the locality facts into `ItoIntegralLocality`; `itoProcessCLM_zero_time`
   (now public `@[simp]`) and `integral_itoIntegralCLM` into `ItoIntegralProcessGeneral`.
2. **A spurious hypothesis removed from a public signature** (lens 3/5): `hF1` gone from
   `eq_zero_of_orthogonal_stepDoleans`, which is strictly stronger than what was specified.
3. **The crown stated as a structure theorem** on an existing isometry, plus the bundled
   `itoIsometryEquiv` (lens 4).
4. **`mulBddCLM`** extracted as the general bounded-multiplication operator over an arbitrary measure
   (lens 2/4); **dead API deleted** (`itoIntegralCLM_smulAdapted_mem_range`, zero consumers after the
   route changed) (lens 3).
5. **`PricesGainsAtZero` guarded rather than asserted**, with the hypothesis-minimal
   `measure_eq_of_pricesGainsAtZero` as the public form and `emm_unique_of_complete` as its corollary
   (lens 5).
6. **`## Result` sections** added to five files, including the pre-existing gap in
   `ItoIntegralProcessGeneral` (lens 7); `inner_eq_integral_mul` hoisted public.
7. **`gir-thm-9.3.4` `reduced_core → full`** — a `Prop`-structure projection replaced by the theorem
   (lens 5).
8. **`patterns.md`** gained the 2026-08-06 batch in-flight, not batched at the end, and `roadmap.md`
   gained the localized-Itô-integrand gap as a standing known gap (lens 7).

**Refreshed ranked backlog.**

1. **[HIGH] Ask the placement question at dispatch.** Three general lemmas in the wrong file in one
   program, and the sharpest data point is self-directed: the third copy of
   `itoIntegralCLM_simpleAssemblyHorizon` was found because **this file had already recorded it** as a LOW
   item on 2026-07-10 (`docs/values-review.md:433`) and nobody acted on it for four weeks. The review
   model's stated failure mode is a review that finds nothing to improve. The subtler one is a review
   that finds it, ranks it, writes it down, and then does not do it. Concrete form: task briefs name the
   destination file for each anticipated general fact, and LOW backlog items get an issue number instead
   of a bullet. #185 clears the current residue.
2. **[HIGH] The underscore is a signal, not a fix.** *(#184, executed before merge in `6530fae` — the
   final whole-branch review ruled it fix-now, since `stepDoleans_sub_one_mem_range` is a new
   declaration and shipping it would have introduced the defect this item names.)* Dropping
   `(_hs0 : s 0 = 0)` was the second instance of the class in six weeks (the first was
   the 2026-07-31 spurious division guards, `docs/patterns.md:1031`), and both times a public signature
   shipped a theorem weaker than the one proved, past every gate. The 2026-07-31 necessity prober only
   runs on foundry drafts. Hand-authored `MathFin/` has no equivalent, and a `_`-prefixed binder in a
   **public** signature is a cheap, precise trigger for one.
3. **[HIGH, cheap] A `## Result` presence gate** in `tests/test_router.py`, beside the
   `@[expose] public section` check. Five files were caught by hand this session; the written rule lost
   to an exemplar four times in a row, which is what a written rule does when nothing checks it.
4. **[MED] Compose the `PricesGainsAtZero` guards** (#186), which needs the general-integrand Itô
   process as a bundled `Martingale`. The bundle is the object every "the gains process is a martingale"
   statement wants to be stated on, so the cost is not sunk in this one file.
5. **[MED] Name the integrand.** ~~#183 (the localized Itô formula's four-theorem chain)~~ **executed
   2026-08-07** — the whole chain down to `discountedGBM_eq_itoIntegral` now states
   `gfx =ᵐ [σ·Ŝ(·)]`, so the diffusion coefficient of the discounted price is sayable. This panel's
   qualification is what settled it: `roadmap.md` had deferred #183 for want of a consumer, and the
   note here was that the absence of a consumer was partly an artifact of Task 3 *rearranging itself
   to avoid needing it*. It was. Two things the deferral had not priced in: the naming conjunct
   already existed one rung down (`ito_formula_td_L2_bddDeriv_explicit`) behind a forgetful wrapper,
   and five corpus entries were already *describing* the named integrand in prose while stating only
   `∃ gfx` — so this was a fidelity repair, not only a capability. **Still open: #182** (`L¹`/`H¹`
   plus Clark–Ocone), which is what names the *representation's* `φ` for a general claim; #183 names
   the Itô *formula's* integrand, a different and weaker thing.
6. **[MED] The vector driver** (#180), gated on the two-process Itô formula (#48). Half the argument
   already generalizes; the Doléans rung is where the cross terms bite.
7. **[MED] The second-FTAP converse** (#181), and behind it the missing `∫ φ dS` that would let `IsEMM`
   supply `PricesGainsAtZero` outright instead of hypothesising it.
8. *(Carried from prior panels, unchanged:)* the discrete general-Ω multi-period **DMW crown**; the
   general **2D covariation Itô** tower (#48); **Girsanov L²/Novikov**; and hoisting the private
   std-normal Gaussian MGF to a shared home, now sharpened by #185's third item, which is the same fact
   written three times in `ExpMartingaleQBrownian`.

**Evidence / context.** Mechanical floor green: `lake build MathFin` + `lake lint` clean with no
`#guard_msgs` failures, `ledger status` 351/351 fresh, 42/42 python gates, `AxiomAuditGen` 304 → **308**
guards, five curated axiom pins whose messages were *observed* against the daemon rather than guessed,
four `@[blueprint]` nodes. The honesty rule the reviews extracted is now enforced in prose:
`emm_unique_of_complete` is **not** the unconditional second FTAP — `IsEMM` contributes `isProb` and
`ac`, and the fair-game step is a hypothesis. The wording that passes is "uniqueness of the pricing
measure on the Brownian filtration, for measures that price the traded gains at zero." Issue #49 was
closed against the landed commits and split; #179 carries `sc-thm-9.1.1` alone, with what it actually
needs.

**A note on the shape of this round.** Two failures in this program had the same structure, and the pair
is more instructive than either. A `sorry`-typecheck verified that a signature *elaborates* and was read
as verifying that it says what was meant, which is how two theorems shipped without the hypothesis that
makes them true. An isolation probe verified that `obtain ⟨ψ,hψ⟩ := hy` *elaborates* and was read as
licensing the edit, which is how a cosmetic pass broke the build on hypothesis lifetime — both the
implementer and its reviewer read `id hy` as noise. Both are a green check answering a different
question than the one asked, and in each case the check was real, cheap, and honestly run. `patterns.md`
now records the pair. The generalizable form: when a probe comes back green, say out loud which property
it established, and compare that sentence to the property at risk.

## 2026-07-31 — corpus 348 — open-PR review round: the spurious-guard class

Scope: the eight open PRs, not a new proof program. Deviation from protocol worth naming — this
round was adjudicated by a single reviewer rather than a three-agent panel, so treat the per-lens
gradients below as one reading, and re-run the panel at the next proof session.

**Upgrades executed.**

1. **Lens 3 (zero slop) + lens 5 (first principles) — the headline.** All four autoform PRs for
   #161/#162 shipped a **division guard the theorem does not need**: `0 < ∑ r⁻` on gain-to-pain
   nonnegativity, `∑ b ≠ 0` on upside-capture homogeneity. In Lean `x / 0 = 0`, so `div_nonneg`
   over two nonneg sums and `mul_div_assoc` both discharge unconditionally. Neither issue asked
   for the guard — the drafter added it. Both dropped; the merged statements are strictly
   stronger than what was drafted. This is the *dead-hypothesis* failure mode, and it is the one
   the kernel cannot see: a weaker theorem type-checks exactly as happily as a strong one.
2. **Lens 2 (coherence).** `gainToPain` restated on Mathlib's `posPart`/`negPart` (`r⁺`, `r⁻`)
   instead of open-coded `max _ 0`. That is not cosmetic: it is what makes
   `posPart_sub_negPart` available, and hence `one_le_gainToPain_iff`.
3. **Lens 1 (inspired math).** `0 ≤ gainToPain` is bookkeeping — it says a quotient of
   nonnegatives is nonnegative and nothing about finance. `one_le_gainToPain_iff` (the ratio
   clears 1 exactly when `0 ≤ ∑ r`) is the statement that makes the definition worth having, and
   it is where a positivity hypothesis is genuinely load-bearing. Added alongside.
4. **Lens 4 (architecture).** Four PRs created four new one-lemma modules
   (`GainToPain`, `PerformanceRatios`, `UpCapture`, `PerformanceRatiosExtended`) when both issues
   named `Choice/Performance/RatiosExtended.lean`, beside the four ratios they belong with. Consolidated
   into one change in that module; four duplicate PRs closed.
5. **Lens 4 again, on the two stale outside PRs (#36, #38).** Both had sat six weeks with
   review feedback unaddressed and had gone stale against the pin bump; finished in-session
   rather than closed. Two placement/derivation calls beyond the original submissions: *speed*
   moved out of `Models/BlackScholes/PDE.lean` into `HigherGreeks.lean` beside vanna/volga/charm, since
   gamma is literally the quotient `ϕ(d₁)/(S σ √τ)` and speed is one quotient rule off it; and
   *caplet-floorlet parity* is now `swaption_payer_receiver_parity` **applied**, not the same
   `Phi`-symmetry argument run twice — `blackCaplet_eq_blackPayerSwaption` says why (the caplet
   is the payer swaption with the accrual factor in the annuity slot). The submitted `rfl`-backed
   price entries were dropped rather than allowlisted, keeping `DEFINITIONAL_RFL_ALLOWLIST`
   empty. Note the pin interaction: the original proof used `HasDerivAt.mul`, which no longer
   elaborates against the goal's instances on Mathlib 81a5d257 — `HasDerivAt.div` with a pinned
   expected type does, and is the conceptually right rule anyway.
6. **Lens 6 (idiomatic register).** `upCapture_scale_invariant` renamed `upCapture_smul`: the
   claim is degree-one homogeneity, and `_scale_invariant` is already taken in this namespace by
   Sortino/Treynor/IR, which genuinely *are* invariant (`f (c • x) = f x`). Scalar leg stated as
   `c • p`. Also removed: unused `open MeasureTheory ProbabilityTheory` / `open scoped NNReal
   ENNReal BigOperators` in every draft, and an `@[simp]` attached to an `example` (a no-op).

**Ranked backlog — all four executed the same day (2026-07-31).** Recorded as a
backlog first, then built; kept here in the original order with what shipped.

1. **A necessity prober in the foundry gate chain.** ✅ `probe/strengthen.py`, wired
   into `vibe_prove._cmd_gate` (`NECESSITY=0` disables). **The first writing of this
   item was wrong and the correction is the interesting part.** It said "delete each
   binder and re-elaborate; anything that still compiles was decorative" — but that
   pass already existed (`autoformalize.strengthen_candidate`, keyed on
   unused-variable warnings), and neither it nor a deletion probe catches the observed
   cases, because both drafts genuinely *use* the guard (`have hden := h.le`;
   `field_simp [h]`). No warning fires, and deleting the binder just breaks the proof.
   The distinction that matters is **used by this proof** vs **needed by this
   theorem**, and only re-proving without it can tell them apart. What shipped: a free
   elaboration filter (a binder the signature depends on never reaches the prover),
   then a fixed tactic sweep on what survives — daemon-only and zero tokens, because
   the gate phase holds the Lean slot while the vibe harness is down — accepted only
   on a full re-gate. Open limit, stated: a fixed sweep will miss hypotheses whose
   removal needs a real proof.
2. **`AxiomAuditGen` misses bundle-shaped proof terms.** ✅ #171. The extractor now
   walks each declaration's proof body, bounded by the next declaration so the
   proof-position scope holds. 284 → **304** guards; the two FRA names moved out of
   the curated headliner file into the generated one. The other 18 were constants
   already load-bearing in proof position that had simply never been pinned —
   `bs_pde_holds`, `hasDerivAt_bsV_SS`, `newtonSeq_tendsto_root` among them, which is
   the more sobering half of the finding.
3. **`formalization.yaml`'s disclosure pinned to a retired pipeline.** ✅ #171, and
   *not* by renaming. The drafter and model list are read off the corpus's own
   per-entry provenance, so the sentence cannot outlive the pipeline it describes.
   Output today is unchanged — all four autoform entries really were magistral-drafted
   and keep that attribution — while an entry recorded drafter-agnostically no longer
   inherits it. What the disclosure should say once a Claude-drafted entry lands is
   still R's call; the generator just stops asserting what the corpus does not record.

   > **Correction (2026-08-04).** "All four autoform entries really were
   > magistral-drafted" was wrong, and wrong when written. Magistral left the drafter on
   > **2026-07-27** (foundry `17ac296`); `mf-performance-gain_to_pain` and
   > `mf-performance-upside_capture` landed **2026-07-31**, so they cannot have been
   > drafted by it. They carried `magistral-autoform` only because provenance was
   > stamped at ENQUEUE rather than by the stage that ran — the exact defect
   > `assemble.py::sanitize_provenance` was built to stop, added too late for entries
   > already merged. The review checked that the generator derived its claim from the
   > corpus, and did not check whether the corpus itself was true. Both markers are now
   > scrubbed to `autoform`; #66/#85 (2026-07-18, genuinely Magistral-era) keep theirs.
   > The generator also over-generalized: it named one drafter beside the TOTAL count,
   > crediting Magistral with all four. It now tallies per drafter, with a regression
   > test (`test_the_disclosure_does_not_generalize_one_drafter_to_every_entry`).
4. **`patterns.md`: fold in the guard rule.** ✅ 891aec8, beside the existing
   sign-check and natural-generality rules, plus two repair-table rows earned the same
   day (a `convert` on `HasDerivAt` left an instance-equality goal after the v4.32.0
   pin moved `HasDerivAt.mul` under a June-era proof; and the `√τ`-cancellation move).

**Also shipped in the foundry the same day** (`docs/upgrade-backlog.md` R–V, 465 tests
green): placement now honours the issue's `location:` line — `assemble.splice_into_module`
merges declarations into an existing module, which is what makes honouring it safe,
since the old failure was a whole-file write deleting the module's theorems; a
ground-truth duplicate backstop that asks GitHub rather than trusting a mutable state
file; a provenance sanitizer at the corpus boundary plus four migrated queue entries;
and emit hygiene (post-gate `trim_unused_opens`, inert attributes on `example`,
implicit type binders).

**Evidence / context.** Mechanical floor green throughout: full `lake build` 8981 jobs on the
integrated tree, `ledger status` 348/348 fresh (every new entry re-verified through the daemon at
the v4.32.0 pin, plus the siblings the edited modules restaled), 31/31 python gates,
`AxiomAuditGen` byte-fresh at 304 guards. Note the pin interaction that would otherwise have
pushed main red: every one of the eight open PRs was built against the pre-#168 toolchain, so all
of them carried stale entry hashes.

**A note on the shape of this round.** Three of the four backlog items were found by *reading the
pipeline's shipped artifacts back against the issues that seeded them* — not by reviewing new
proof content. The corpus grew by 7 entries; the durable output was four gates and a corrected
belief about which one was missing. Worth repeating when the merge queue next backs up.

## 2026-07-16 — corpus 335 — multi-asset matrix Riccati (BEGV Prop 2) via spectral reduction

`Markets/Microstructure/MatrixMarketMakingRiccati` (M1 abstract matrix Riccati `a' = a·a − Â·Â` solved in closed
form for any Hermitian `Â`; M2 market-making instantiation `A' = 2·A·D₊·A − (γ/2)·cov`), + 2 `full`
entries `mf-mm-matrix-{riccati,value}` (corpus 333 → **335**). **Mechanical floor green:** `lake build
MathFin` + `lake lint` (8869 jobs), ledger fresh at 335, both bench-checks green, `AxiomAudit` +
`AxiomAuditGen` axioms-clean (`[propext, Classical.choice, Quot.sound]`), `test_router`/`values`/`ledger`
pass. Reviewed by an opus code-review (mergeable) **and** a 3-agent read-only values panel (8 lenses
split), maintainer-adjudicated below.

Per-lens **exemplar → next upgrade** (gradient, not a grade):

- **1 Inspired math.** *Exemplar:* `hasDerivAt_matrixRiccatiCoeff` on `matrixRiccatiCoeff_spectral_sq`
  — the spectral-reduction idea (define the solution already-diagonalised `U·diag(riccatiCoeff λᵢ)·Uᴴ`,
  so the matrix ODE collapses to n scalar ODEs already proven) sidesteps BOTH missing pieces at the pin
  (matrix `tanh` and `Matrix.exp` differentiation) with one move. *Upgrade (MED):* the `T→∞` matrix
  ergodic limit `matrixRiccatiCoeff hÂ T 0 → Â` (per-eigenvalue `tanh→1`), gated on the absent
  `tanh`-at-`atTop` limit.
- **2 Coherence.** *Exemplar:* `matrixRiccatiCoeff_spectral_sq` uses Mathlib's own spectral-computation
  idiom verbatim (`rw [hÂ.spectral_theorem, ← map_mul, diagonal_mul_diagonal, conjStarAlgAut_apply]`);
  panel grep-confirmed all seven upstream APIs canonical against the checkout, and the scalar
  `riccatiCoeff` is the one source of the `tanh` derivative, consumed matrix-side. *Upgrade (MED):*
  extract a `conj_diagonal_mul` private helper — the conjugated-diagonal-square collapse is derived
  twice (`_spectral_sq` for `Â²`, inline `hsq` for `a·a`).
- **3 Zero slop.** *Exemplar:* the ODE derivative-equality discharged by one certificate-shaped `rw`
  chain (`rw [hsq, matrixRiccatiCoeff_spectral_sq hÂ, ← hU, ← sub_mul, ← mul_sub, ← diagonal_sub]`) — the
  conceptual step (both sides are `U·diag(…)·Uᴴ`) is *visible*. Forbidden-tactic grep: none. No dead
  hypotheses — `cov` is deliberately **not** assumed symmetric/PSD (the algebra doesn't need it), so the
  theorem is the honestly-general conditional.
- **4 Architectural ingenuity.** *Exemplar:* M2's derivative is literally
  `(((hasDerivAt_matrixRiccatiCoeff …).const_mul Dm).mul_const Dm).const_smul (1/2)` — M1 does all the
  calculus, M2 pays only change-of-variables algebra; combined with cross-module reuse of the single-asset
  scalar `riccatiCoeff` as the diagonal core. *Upgrade (MED → HIGH once a 2nd matrix consumer lands):*
  the global `attribute [instance] Matrix.linftyOp…` (the L∞ norm commitment) is declared in a leaf
  finance module — correct today (grep confirms MathFin has no other matrix-analytic usage, so no
  diamond) but at the wrong altitude; hoist it + `matrixRiccatiCoeff_spectral_sq` into a shared
  `Foundations/Matrix…` prelude so the finance leaf *imports* the commitment.
- **5 First principles.** *Adjudicated headline — the "Â by hypothesis" charge is HONEST, not a smuggle.*
  M2's `hÂsq : Â·Â = γ•(S·cov·S)` is `t`-free constant-matrix algebra; the conclusion is a `HasDerivAt`
  in `t` — the hypothesis cannot be the conclusion unfolded. It defers only matrix-sqrt *existence* (a
  separable fact); the theorem proves "for any witnessing `Â`, the change of variables solves the
  Riccati," consistent with the accepted single-asset `valueFunction_satisfies_approxHJ` (A/B/C by
  hypothesis, `full`). The anti-smuggle: `matrixRiccatiCoeff_spectral_sq` **derives** `Â²=U·diagλ²·Uᴴ`
  from `spectral_theorem` rather than positing it. *Exemplar:* that lemma. *Upgrade (HIGH):* prove the
  PSD matrix-sqrt existence `∃ Â, Â.IsHermitian ∧ Â·Â = γ•(S·cov·S)` for `cov` PSD — turns "Â assumed"
  into "Â constructed," retiring the sole deferred algebraic caveat (needs Mathlib Hermitian/PSD CFC).
- **6 Idiomatic register.** *Exemplar:* `set … with` discipline — every `with` is consumed by a later
  `rw` (`hU`/`hS`/`hDm`), and the one that shouldn't have it (`set a := …`, line 211) had it **removed
  this session**. *Upgrade (LOW, repo-wide):* the `=>`→`↦` sweep — a standing convention item, not to be
  fragmented file-by-file.
- **7 Concept clarity.** *Exemplar:* the module Scope block's `Â`-clause (a probabilist sees exactly
  which object is assumed and that it is the paper's own construction). *Upgrade (LOW):* tighten
  `roadmap.md` "formalizes BEGV Prop 2" → "the matrix-Riccati **core** of BEGV Prop 2" (Prop 2 also
  carries `B`/`C` + the verification).
- **8 Beautiful math.** *Exemplar:* `matrixRiccatiCoeff_spectral_sq`'s three-rewrite `← map_mul`
  collapse — two conjugated diagonals become one conjugated product-of-diagonals, the "why the reduction
  works" certificate in one line. *Upgrade (MED–HIGH):* make `conjStarAlgAut U (diagonal (riccatiCoeff∘λ))`
  the **primary** definition (terminal ⇒ `map_zero`, `a·a` ⇒ one-step `map_mul`, ODE ⇒ push the
  continuous `⋆`-alg-hom through `d/dt`) — the elegant unification the module is 90% toward.

**Upgrades executed this session:** (i) dropped the unused `set … with ha` (lens 6, from the code
review); (ii) added norm-independence + prose-`tanh` clarity clauses to the §1 docstring — `L∞` is
MathFin's instance choice, not a mathematical restriction (finite-dim ⇒ norms equivalent ⇒
norm-independent), and no matrix `tanh` object is built in Lean (lens 7, Panel C); (iii) distilled the
reusable technique batch into `docs/patterns.md` (spectral reduction, operator-norm matrix `HasDerivAt`,
`diagonalLinearMap` lift, positive-diagonal collapses, ℕ-vs-ℝ smul trap) in-flight (lens 2/7). **Panel
suggestion DISSOLVED on adjudication:** the proposed `simpa only [Function.comp_def] using …` fold of the
`hD` lift (lens 6 checklist) breaks the build — the goal needs `exact` to bridge the operator-norm
`AddCommGroup` (only *defeq* to the default `Matrix.addCommGroup`), which `simpa`'s syntactic
post-simp match cannot; reverted, with an in-code comment recording why (the panel lacked the
instance-defeq context — the exact over-escalation the protocol's adjudication step guards against).

**Refreshed ranked backlog (top)** — *re-ranked on maintainer reflection; the earlier draft over-weighted
within-the-Riccati refinements. Governing decision (see the roadmap "Direction" note): these two entries are
a finished **flag-plant** (first matrix-analytic finance), NOT a market-making build-out. The Riccati is the
LQ-**approximation** view; the fundamental structure is the exact Hopf–Cole/GLFT linearisation. So:*

- **Stop the Riccati drill.** The items that only deepen the *approximation* — `B`/`C` coefficients, PSD
  matrix-sqrt existence ("Â constructed" not "Â assumed"), the `T→∞` matrix ergodic limit — are **deprioritised**
  (do not pick these up as opening moves; they grow a satellite island, not the spine).
- **The honest deep target *if* we return to market making** is the **exact linearisation** (the Hopf–Cole
  reduction of the Avellaneda–Stoikov HJB to a linear ODE system / matrix exponential — the structural gem the
  Riccati approximates), a real project gated on matrix-exponential calculus (absent at the pin) — *not* more
  Riccati refinement.
- **Cheap in-module hygiene, only if the file is touched again** (not worth a dedicated pass): extract
  `conj_diagonal_mul` (DRY the conjugated-square collapse, derived twice); add `mmMatrixValueCoeff_isHermitian`
  consuming the orphaned `matrixRiccatiCoeff_isHermitian`; and — the one architectural item worth doing before a
  *second* matrix consumer lands — hoist the L∞ norm-policy instance + `matrixRiccatiCoeff_spectral_sq` into a
  shared matrix prelude so the finance leaf imports the norm commitment instead of declaring it.
- **The real leverage is the depth spine** (Itô → Girsanov → FTAP), where results compound: the discrete
  general-Ω multi-period **DMW FTAP** crown, the general **2D covariation Itô** tower, and **Girsanov L²/Novikov**.
  *(Carried:)* Appendix-A jump (Brémaud–Jacod) point-process Girsanov — a candidate only because it wires into
  the existing change-of-measure engine; and hoisting the private std-normal Gaussian-MGF to a shared home.

## 2026-07-12 — corpus 330 — continuous first-FTAP frame (meaning 1), DS-shaped for meaning 2

The model-agnostic continuous-market EMM frame (`Pricing/ContinuousMarket` + the `Q = P`
Black–Scholes instance in `ContinuousFTAP`): six commits, all axiom-clean (`AxiomAudit` +
`AxiomAuditGen` green), ledger fresh at 330, `lake build` green. Reviewed per-task (opus on the crux
forward theorem); this is the close-of-session gradient read, not a PASS stamp.

- **Coherence (lens 2/4) — the session's spine.** The forward theorem and the discrete
  `emm_implies_no_arbitrage` genuinely SHARE the closing primitive `ae_zero_of_nonneg_of_integral_zero`
  (nonneg + `∫=0` ⟹ null), each supplying its own zero-integral. The first cut extracted a
  *martingale-shaped* core the continuous side never used — caught in-session, re-split to the honestly
  shared shape. The proof CONSUMES Mathlib's bilinear `condExp` pull-out
  (`condExp_bilin_of_stronglyMeasurable_left` + `innerSL ℝ`) rather than reproving it (the general-`F`
  pull-out, not a scalar fallback).
- **Architectural ingenuity (lens 4).** `IsEMM` is stated *on a process* — exactly the object DS
  produces — so meaning 2 is an additive extension (new strategy class + theorem), not a rewrite; the
  frontier is a docstring'd marker, not vaporware. Sub-namespaced `MathFin.ContinuousMarket` per the
  `OnePeriod`/`OnePeriodVector` variant pattern (a name collision the build gate caught, the isolated
  daemon missed).
- **First principles / honesty (lens 5/7) — the headline.** The BS instance uses `Q = P` because the
  physical-measure Girsanov EMM `Q ≠ P` is *intrinsically bounded-horizon* (`Q = withDensity Z_T` is a
  martingale measure only on `[0,T]`); rather than freeze a process or fake a full-horizon claim, the
  scope is stated plainly in the theorem docstring, the benchmark scope text, and the plan, and the
  horizon-aware EMM is tracked as explicit backlog. The orphaned `martingale_comp_monotone` (unused by
  the direct proof) had its docstring corrected from "the bridge" to an honest standalone-lemma framing
  (user decision: keep + benchmark).
- **Concept clarity (lens 7).** `docs/patterns.md` was elevated to a first-class citizen (user
  directive): the session's reusable pointers — the bilinear pull-out, `Martingale`-is-a-bare-`And`
  accessors, the shared-vanishing-primitive lesson — were distilled in-flight, folded into the proof
  commit, not deferred.

**Upgrades executed this session:** lifted the genuinely-shared no-arbitrage primitive (lens 2/4);
delivered the general forward continuous FTAP via the direct term-by-term route (lens 5/8); made
`patterns.md` a standing first-class artifact (lens 7).

**Refreshed backlog (top):** (1) **horizon-aware EMM** (`IsEMM`-on-`[0,T]` or a stopped price) so the
Girsanov change-of-measure EMM `Q ≠ P` becomes a first-class instance — the natural meaning-1.5 next
step; (2) the **discrete general-Ω multi-period DMW crown** (the nearer FTAP summit, one rung below
DS); (3) **meaning 2** proper: NFLVR, general admissible strategies / `∫φ dS`, the closedness-of-K
(Kreps–Yan) converse; (4) still open from prior panels — the general **2D covariation Itô** tower and
hoisting the private std-normal Gaussian-MGF to a shared home.

## 2026-07-11 — corpus 324 — finance-breadth sprint (Asian / barrier / quanto / compound-Poisson)

A four-deliverable finance-breadth sprint, all axiom-clean (`AxiomAuditGen` green), ledger fresh,
`lake build` green (8864 jobs). `mathematical_finance` is now **224/225 full**. The unifying values
angle was **coherence (lens 2/4): each deliverable cashes in a foundational asset that was previously
built but under-consumed**, rather than adding standalone bookkeeping:

- **(A) n-date geometric-Asian** (`Models/BlackScholes/AsianGeometricN`): generalizes the two-date driver law
  to arbitrary `n` via the same Wiener step-kernel + Brownian-covariance route, then reduces the
  geometric average to *one effective BS driver* (`bsTerminal Ŝ₀ r σ_G T`) and prices it through
  `bs_call_formula` — the Margrabe move. Makes `wienerIntegralLp_stepIndicator` (WG.3, built 2026-07-08)
  load-bearing for a real exotic price, not just the two-date law.
- **(B) binomial barrier/lookback** (`Models/Binomial/BarrierReflection`): consumes the **stranded**
  `reflectionPrincipleEquivBelow` (PathReflection's own docstring flagged "the `Fintype.card` identity is
  … not separately stated here") — the exact "stranded generic" theme the 2026-07-10 panel named. Ships
  the counting identity **and** the substantive running-maximum law `#{max ≥ a} = 2·#{end>a} + #{end=a}`.
- **(C) Girsanov-grounded quanto** (`Models/BlackScholes/QuantoGrounding`): upgrades `mf-quanto-correction-factor`
  from a *definitional* identity (the `−ρσ_Sσ_FX` drift baked into `quantoForward`) to a **derivation** —
  the cross-term emerges from an FX Esscher tilt + independent-normal decomposition + the Gaussian MGF.
  First-principles lens (5): the correction is now *earned* from the correlation.
- **(D) compound-Poisson MGF** (`Probability/Jumps/CompoundPoissonMGF`): flips `mf-compound-poisson-mgf`
  `reduced_core → full`, replacing the algebraic shell `e^{−λ}e^{λM}=e^{λ(M−1)}` with the real
  composition — the n-claim iid-sum MGF (`iIndepFun.mgf_sum`) integrated against the Poisson pgf.

**Honesty note (lens 5/7):** the fourth intended item, the fully general **2D Itô formula**
(`sc-thm-7.5.2`), stays `reduced_core`. Its continuous-time covariation form (`∫ ∂_xy f d⟨X,Y⟩`) is a
summit-scale tower, not a breadth item — recorded as a depth-track item, not forced or faked.

**Refreshed backlog (top):** (1) the general **2D covariation Itô** tower (unlocks `sc-thm-7.5.2` +
multi-asset basket/spread rigorously); (2) hoist the private `integral_exp_mul_stdNormal` (std-normal MGF)
to a shared Gaussian-MGF home — it is re-derived across QuantoGrounding / Vasicek / Asian; (3) the
arithmetic-Asian price (needs a lognormal-sum approximation, genuinely harder than geometric); (4) carry
the barrier maximal-distribution to an actual knock-in/knock-out *option price* summed over a payoff.

## 2026-07-11 — corpus 319 — executed backlog #1: adapted Girsanov grid→generic wiring

The top HIGH item from the 2026-07-10 panel, done. `GirsanovAdaptedTheta`'s uniform-partition density
moment lemmas (`sq_integral_Zn_le`, `memLp_Zn_two`, `quad_integral_Zn_le`, `integrable_Zn_four`,
`measurable_Zn`) now instantiate the partition-generic `SimpleDoleansMoments` tower directly (`Zⁿ` *is*
`simpleDoleansExp` at `s = unifPart T n`; the grid's `unifPart T n n = T` supplies the generic's
`T ≤ s N` coverage; `n = 0` is the constant-`1` density). The literal `sq_mul_le_half_add_pow4`
duplicate and the now-orphaned `driftSqSum_le` / grid `simpleDoleansExp_scaled_eq` are deleted.
**Net −102 lines**, one file, crown untouched (name-preserving re-exports), axiom-clean, ledger fresh
(the 2 crown entries re-verified).

**Two refinements of the panel's plan, found in execution.** (1) The ~180-line estimate was optimistic:
the `Dn`/`fn` drift-exponential and mixed-product lemmas are KEPT, not routed — their grid proofs bound
the drift for *all* `n` via `simpleDriftUnif_abs_le`, strictly more general than the generics'
`hNT : T ≤ s N` coverage requirement, so routing them would *regress* (an `n = 0` special case for no
gain). (2) No `simpleStochSum = riemannσ` / `simpleQuadVar = driftSqSum` bridges were needed — the moment
lemmas route directly. Remaining top backlog: the generic Riemann-bridge core, the Taylor-remainder
hoist, the marshalled-prologue dedup, and the pricing/portfolio items.

## 2026-07-10 — corpus 319 — whole-repo style sweep + 8-lens values panel (243 files)

**Scope**: a full-repo pass, not a single-theorem review. Two tracks. (1) A **mechanical/idiomatic
house-style sweep** across all 243 `MathFin/*.lean` files: `fun … =>` → `fun … ↦` (4318 arrows, 180
files); 28 unused `set … with h` handles dropped; 7 `have h := e; simp only […] at h; exact h` folded
to `simpa`; 45 gratuitous `classical` removed (each individually confirmed to still elaborate without
it; 7 load-bearing kept). The ~104 `exact_mod_cast` and ~50 explicit `↑` were reviewed and
**deliberately kept** — genuine numeric casts and ℝ→ℂ coercions the elaborator needs, load-bearing not
slop. (2) A **whole-corpus 8-lens values panel**: four independent read-only review agents (Itô/
martingale tower · Girsanov/FTAP/SDE/processes · pricing · portfolio/risk/actuarial + cross-cutting
naming/docstrings), maintainer-adjudicated against grep-confirmed usage and a green `lake build`. The
panels were rigorous — each shipped an over-escalation-filtered section (false positives explicitly
cleared: `crr_drift_limit_h` is a benchmark handle; the Greeks/PDE "duplication" is false;
`GaussianGirsanov` is a distinct Esscher lane; no `full` benchmark is `rfl`-backed) — and **converged**
across agents on the same top coherence debt.

**The dominant, repo-wide finding** (four agents, independently): *generic Mathlib-shaped lemmas
duplicated or stranded in specialised files.* The exemplar of the fix is
`Probability/Martingales/UnifIntegrableL2.lean` — it names the exact Mathlib gap it fills, states fully generic
theorems, gives certificate-shaped proofs, and is consumed by all three Girsanov files. It is the home
every "trapped-generic" lemma below wants.

**Upgrades executed this session:**
- **(lens 2/4) Hoisted `memLp_two_of_subseq_ae_of_sq_bound` to `UnifIntegrableL2`** beside its pair
  `tendsto_setIntegral_of_subseq_ae_of_sq_bound`, and retrofitted the continuous `memLp_ZT_two` from a
  hand-rolled ~44-line `lintegral`/`liminf` Fatou argument to a 6-line application. (Backlog #2, closed.)
- **(lens 2/3) Deduped `tendstoInMeasure_congr_left`** — byte-identical in `SimpleProcessPartition` and
  `GirsanovAdaptedTheta` — into a single generic `UnifIntegrableL2` theorem consumed by all four sites.
- **(lens 7) Honest `PathReflection` docstring** — softened the "headline cardinality theorem" overclaim
  to state what the file delivers (the bijection + IVT direction), naming the `Fintype.card` identity as
  the unstated corollary.
- Plus the mechanical/idiomatic sweep above (arrows · set-handles · simpa-folds · classical).

**Refreshed ranked backlog** (fresh whole-repo panel; owners = future opening moves):

*Foundations coherence (highest ROI — the dominant theme):*
1. **[HIGH] Wire `GirsanovAdaptedTheta`'s grid lemmas through `SimpleDoleansMoments`.** 1:1 generic
   superset confirmed (incl. the literal `sq_mul_le_half_add_pow4` duplicate); needs 2 bridges
   (`simpleStochSum (unifPart)=riemannσ`, `simpleQuadVar=driftSqSum`) + an `n=0` special-case +
   **name-preserving re-exports** so the crown `Btheta_isQBrownianMotion_adapted` stays untouched.
   ~180–200 net lines removed. Risk LOW via re-exports (MED-HIGH if done naively). The dedicated
   next-session item; supersedes old backlog #1.
2. **[MED-HIGH] Lift one generic Riemann-bridge core.** `ItoIntegralRiemannBridge{,Adapted,TD}` re-roll
   structurally identical `memLp_riemann*`/`itoSimple_step*`/`itoIntegralCLM_step*` for φ(B)/θ/φ(t,B);
   one generic adapted-bounded-multiplier core, three instantiations. Feeds the Itô summits + adapted crown.
3. **[MED] Hoist the 3 pure-analysis Taylor lemmas** (`abs_sub_le_of_hasDerivAt`, `abs_taylor1_le`,
   `abs_discreteTaylorRemainder_le`) to a generic mean-value module; the order-2 remainder re-inlines the
   order-1 ladder byte-identically — build it *on* order-1.
4. **[MED] Dedup the marshalled-convergence prologue** (`tendstoInMeasure_marshalDrift` vs `_marshalQuadVar`,
   ~22 identical lines incl. `hD0`) into a private `slice_energy_facts` helper. (Old backlog #3.)
5. **[LOW] Small dedups/relocations:** `isCadlag_of_continuous` (triplicated private), `memLp_increment_two`
   (dup), the `itoIntegralCLM_simpleAssemblyHorizon` name-clash, and trapped-generics
   `continuous_uncurry_of_bdd_partials` / `continuous_timeMeasure_primitive` / `Lp_real_two_norm_sq` →
   generic homes.

*Pricing:*
6. **[MED] CRR one-step identity `p·u+(1−p)·d=eʳ` proved 5×** → route the 3 inline `field_simp;ring` bodies
   + 1 alias through the canonical `crrUpProb_mul_up_add` (`Models/Binomial/Model.lean`).
7. **[MED] ZCB and constant-hazard Credit** (`exp(-(r·(T-t)))`, byte-identical) → route `zcb_pos` /
   `survival_pos` through the `ExponentialDiscount` principle they claim to instance; share a constant-rate core.
8. **[MED] Greeks:** promote `hasDerivAt_bsd1_sigma_clean` public + add `hasDerivAt_exp_neg_mul` in `PDE.lean`,
   retiring ~13 re-inlined `d/dx exp(−x·c)` micro-derivations; complete `PathReflection` by stating the
   `Fintype.card` corollary.
9. **[LOW] `exp(−r)·exp(r)=1`** re-derived ~14× across the Binomial cluster → one shared helper; SnellEnvelope
   minimality proved twice (verify the corollary is shorter first); trim `Call.lean`'s un-machine-checked
   numeric-audit docstring.

*Portfolio / Risk / Actuarial:*
10. **[MED-HIGH] Portfolio quadratic-form primitives.** `marginalVariance`/`portfolioVariance`/`portfolioReturn`
    are defined in the application-named `CAPMEquilibrium.lean` yet consumed as generics, and `portfolioVarN`
    is the same form with swapped args — extract to `Portfolio/Primitives.lean`, standardise the `(s,kernel,w)`
    order, and have `CAPMEquilibrium` import them.
11. **[MED] Risk-parity two-tower gap.** `RiskParityFOC`'s docstring promises a bridge no lemma delivers; add
    `riskParityWeightTwo_isRiskParity` mirroring the proven `tangentTwo_isTangentPortfolioN`.
12. **[LOW] Relocate Lundberg/compound-Poisson** out of `Insurance/Mortality.lean` into `Insurance`/`RuinTheory`
    (and into that file's `## Results` block); fix the `isLundbergAdjustmentCoefficient` casing; standardise the
    covariance-kernel name (`Sg`); drop `let`-in-statement (`RiskParity`, `TangentPortfolio`).

**Evidence/context**: whole-repo `lake build MathFin` green covering the sweep + the executed upgrades;
`exact_mod_cast`/`↑` reviewed-and-kept (not churned); over-escalations filtered per-agent. Cross-cutting
naming/docstring verdict: **excellent** — `Is*` predicates, `hasDerivAt_*`, honest `Scope`/`What is not in
this file` blocks, no overclaims; the one structural blemish is the Portfolio-primitive layer (#10).

## 2026-07-10 — corpus 319 — bounded-PREDICTABLE-θ Girsanov: `B^θ` is a `Q`-Brownian motion (Rung 1)

**Scope**: the whole new `Probability/Brownian/Girsanov/GirsanovPredictableTheta.lean` (the bounded-predictable-θ assembly,
`Btheta_isQBrownianMotion_predictable_of_bdd`, corpus `gir-thm-9.1.8-predictable` **full**, 318→319 /
285→286 full), plus the two generic moment bounds added to `GirsanovSimpleDoleansMoments.lean`
(`sq_integral_simpleDoleans_le`, `memLp_simpleDoleans_two`) and `driftContinuousMod_stronglyAdapted`
in `DriftProcessPredictable.lean`. Reviewed by **two independent panel agents** (slop/idiom/coherence;
architecture/clarity/first-principles/inspired/elegance), read-only, then maintainer-adjudicated against
`grep`-confirmed usage and the green `lake build` (8860 jobs) + axiom-clean audit + fresh ledger. The
panels were **not sycophantic** and **converged** on the same top slop (the strongest signal it is real):
both independently confirmed a **byte-identical ~25-line prologue** duplicated between
`tendstoInMeasure_marshalDrift` and `tendstoInMeasure_marshalQuadVar`. Over-escalation was filtered:
`clampM_marshalMult_abs_le` (a consumed 10× rewrite-handle) and the `memLp_simpleDoleans_two` inline
domination (a necessary verbose mirror; both `MemLp` and `∫≤M` are genuinely independent engine inputs)
were checked and cleared, not flagged.

**Upgrades executed this session** (during authoring, before the panel):
- **(lens 4/2) one generic Fatou-`L²` principle, consumed twice.** `memLp_two_of_subseq_ae_of_sq_bound`
  (uniform 2nd moment + one a.e.-subsequence ⟹ limit ∈ `L²`) is proved once and instantiated for *both*
  the Doléans density (`memLp_ZTpred_two`) and the mixed-time product (`memLp_gpred_one`) — the limit-side
  argument the continuous file (`memLp_ZT_two`) still hand-rolls once, factored here into a reusable lemma.
- **(lens 2) the partition-generic back half feeds two consumers.** The `SimpleDoleansMoments` uniform
  L⁴/L² bounds serve *both* the set-integral engine's `M` (`sq_integral_mixedProduct_le`) and the Fatou
  limits (`sq_integral_simpleDoleans_le`) — one abstract `(s,c)` back half, no grid-vs-marshalled fork.
- **(lens 3) dead code removed pre-merge.** `sq_integral_driftExp_le` was written for a `memLp_contD_two`
  route later dissolved by Fatou-on-the-product; deleted before merge rather than left as an orphan.
- **(lens 5/7) faithful benchmark statement.** The public `Btheta_isQBrownianMotion_predictable_of_bdd`
  obtains its `L²` approximating sequence internally (`exists_approxSeq`), so the corpus entry's hypotheses
  are the honest ones (bounded predictable θ), with no approximating-sequence artefact leaking into the
  statement.

**Refreshed ranked backlog** (owners = a future session's opening move; the top two are the highest-ROI
coherence upgrades and pair naturally):
1. **[HIGH, coherence] Wire the adapted case through `SimpleDoleansMoments`.** `GirsanovAdaptedTheta.lean`
   still hand-rolls `simpleDoleansExp_{neg,scaled}_eq` / `sq_mul_le_half_add_pow4` (a *literal* duplicate of
   `GirsanovSimpleDoleansMoments.lean:286`) / `driftSqSum_le` / `sq_integral_Zn_le` / `quad_integral_Zn_le`
   / `memLp_Zn_two` / `integrable_{Zn,Dn}_four` — the grid-specialisation the generic tower now subsumes.
   Add `simpleStochSum = riemannσ` / `simpleQuadVar = driftSqSum` bridges and delete ~10 grid lemmas; the
   `SimpleDoleansMoments` sub-namespace name-clash is the visible symptom, and it dissolves with the merge.
2. **[HIGH, coherence] Hoist `memLp_two_of_subseq_ae_of_sq_bound` to `UnifIntegralL2.lean`** (beside its
   pair `tendsto_setIntegral_of_subseq_ae_of_sq_bound`). It sits in the *downstream* predictable file, so
   the continuous `memLp_ZT_two` — the identical `lintegral`/`liminf` argument — *cannot* consume it (file
   order). Move it upstream, retrofit both `memLp_ZT_two` and `memLp_ZTpred_two`, delete ~40 duplicated lines.
3. **[MED, slop] Dedup the marshalled-convergence prologue.** `tendstoInMeasure_marshalDrift` vs
   `_marshalQuadVar` share a byte-identical `θhat`/`W`/`D`/`hDnn`/`hDint`/`hD0`/`hg_prod`/`hg_slice` block.
   Extract a private `slice_energy_facts (W) (g)` returning `(hDnn, hDint, hg_slice)` (generic in the step
   sequence and the `Lp` integrand); `hD0` stays per-caller (marshalled-specific). ~25 lines removed.
4. **[MED, architecture] Internalise `V`/`hV`.** The approximating sequence threads through 9 internal
   declarations and leaks into `Btheta_isQBrownianMotion_predictable`, yet the conclusions are
   `V`-independent and `driftContinuousMod` already canonicalises via `(approxSeq …).choose`. Mark the
   `V`-taking versions `private` (or thread `(exists_approxSeq …).choose` internally) and expose only the
   `_of_bdd` form. The `(μ := μ)` pinning itself is correct (`BthetaPred` genuinely depends on μ via the
   trim-space representative) — keep it.
5. **[LOW, coherence] `continuous_clampM`.** `stronglyMeasurable_clampM_marshalMult` re-derives
   `Continuous (clampM C)` via `unfold clampM; fun_prop`; add `continuous_clampM` next to `measurable_clampM`
   (`ItoIntegralBrownian.lean:73`) and consume it. Also drop the dead `set … with h` names
   (`hr`/`hθhat`/`hW` in the two convergence lemmas).
6. **[LOW, clarity] μ-independent benchmark corollary.** Optionally restate the headline on the honest
   `B_u + ∫₀ᵘθ ds` (via the `driftContinuousMod_eq_setIntegral` a.e.-bridge) so the corpus statement does
   not carry the trim-space representative. Defensible reuse today; the docstrings are already honest.

**Evidence/context**: mechanical floor green (`lake build` 8860 jobs, `AxiomAuditGen` pins
`Btheta_isQBrownianMotion_predictable_of_bdd` at the three standard axioms, ledger fresh, router+ledger
tests pass). The two HIGH items are the same coherence debt from the other direction (generic-vs-grid
duplication + a limit-side lemma stranded downstream) and are best done together as the next session's
opening move on the continuous file.

## 2026-07-09 — corpus 318 — continuous bounded-adapted-θ Girsanov: `B^θ` is a `Q`-Brownian motion (Track-α closes)

**Scope**: `Probability/Brownian/Girsanov/GirsanovAdaptedTheta.lean` (the α4 assembly, `Btheta_isQBrownianMotion_adapted`)
and the α5 flip of `gir-thm-9.1.8` `reduced_core → full` (corpus 318 unchanged — an entry flipped, not
added: 284→285 full, 16→15 reduced). Reviewed by **two independent panel agents** (slop/idiom/coherence;
architecture/clarity/first-principles), read-only, then maintainer-adjudicated against `grep`-confirmed
usage and the green `lake build`. The panel was **not sycophantic** — both enumerated the clean dimensions
explicitly, and their findings **converged** on the same structural slop (the strongest signal that it is
real). Over-escalation was filtered: the two nlinarith clusters were checked individually (three are
genuinely linear, three genuinely nonlinear), and the biggest refactor was scoped to the backlog rather
than rushed before merge.

**Upgrades executed this session:**
- **(lens 2/3) `memLp_ZT_one` deleted a full Fatou proof.** It re-proved `Z_T ∈ L¹` by the same
  `lintegral`-`liminf` argument as `memLp_ZT_two` (`Z_T ∈ L²`). On the probability measure `μ`, `L² ⊆ L¹`:
  moved `memLp_ZT_two` above it and replaced the ~35-line body with
  `(memLp_ZT_two …).mono_exponent (by norm_num)` — the canonical upstream `MemLp.mono_exponent` (the repo's
  own `Bachelier.lean` idiom), consumed instead of a hand-rolled second Fatou.
- **(lens 3/8) linarith for the three linear density discharges.** The `Zⁿ`-side `p`-moment bounds
  (`sq_integral_Zn_le`, `memLp_Zn_two`, `quad_integral_Zn_le`, `integrable_Zn_four`) reduce — after the
  stochastic exponent `riemannσ` cancels — to a linear multiple of `driftSqSum ≤ C²T`; switched
  `nlinarith [driftSqSum_le …] → linarith`. This makes "which step is nonlinear" self-documenting: the
  `Dⁿ`-side bounds keep `nlinarith` because they genuinely form the product `a²·u ≥ 0`.
- **(lens 3/4) shared per-path Doléans convergence.** `tendsto_fn_ae_subseq` re-inlined the exact
  `exp ∘ (−riemannσ − ½·driftSqSum)` reconstruction already in `tendsto_Zn_ae_subseq`. Extracted
  `tendsto_simpleDoleansExp_of_tendsto_riemannσ` (one per-`ω` lemma); both consumers apply it.
- **(lens 4/7) the curated `AxiomAudit.lean` now tells the whole arc.** Added a Track-α section pinning the
  reusable abstraction `isQBrownianMotion_of_expMartingale` plus all three regimes
  (`Btheta_isQBrownianMotion` const → `Btheta_simple_isQBrownianMotion` simple →
  `Btheta_isQBrownianMotion_adapted` continuous), with the const→simple→continuous narrative — the storied
  headliner file now records the marquee arc, not just the generated exhaustive audit.

**Per-lens read (exemplar → next upgrade):**
1. **Inspired math** — exemplar: the **spine-free** route — pass the *simple* exponential-martingale
   identity to the limit rather than build a continuous Doléans stochastic exponential and prove it a
   martingale (the Novikov crux the tower cannot yet reach). Upgrade: the fully-general L²/progressive-θ
   under Novikov (`sc-thm-9.1.8`).
2. **Mathlib/Degenne coherence** — exemplar: consuming `isQBrownianMotion_of_expMartingale` (charFun chain
   ONCE), `MemLp.mul`, `tendsto_of_subseq_tendsto`, and now `MemLp.mono_exponent`. Upgrade: two Mathlib-shaped
   lemmas (`tendstoInMeasure_congr_left`, `sq_mul_le_half_add_pow4`) are parked in the Girsanov file and want
   their honest homes (`UnifIntegrableL2` / a general-inequalities spot; check Mathlib first).
3. **Zero slop** — exemplar: the three deduplications executed above. Outstanding: the simple-Doléans
   `p`th-moment bound is written ~4× in this file (and a 5th time in `GirsanovSimpleTheta`) — backlog #1.
4. **Architectural ingenuity** — exemplar: the a.e.-subsequence engine keeps exp/product composition at the
   a.e. level (where `Continuous.comp`/`·` are free), sidestepping the `TendstoInMeasure` algebra Mathlib
   lacks. Upgrade: hoist the `p`-moment Novikov brick and the `contDrift` basics to shared modules so future
   Girsanov/SDE/Feynman–Kac work consumes rather than rebuilds them (backlog #1, #2).
5. **First principles** — exemplar: the `reduced_core` structure spec is *replaced* by a real derivation
   from bounded-adapted-continuous hypotheses; no hypothesis contains the conclusion. Nothing outstanding
   beyond the Novikov generalization.
6. **Idiomatic register** — exemplar: `contDoleansExp`/`contDrift`/`BthetaCont` mirror the simple-θ
   `simpleDoleansExp`/`simpleDrift`; `riemannσ`/`driftSqSum` lowercase (no capital Σ); `variable`/`omit`
   discipline. No upgrade outstanding.
7. **Concept clarity** — exemplar: docstrings state the spine-free strategy and name what is *not* used (no
   adapted-integrand Itô formula, no Novikov); both panel agents found zero overclaims. No upgrade outstanding.
8. **Beautiful math** — exemplar: reading the martingale field as a mixed-time product and passing it through
   the engine, with the AM–GM `2D²Z² ≤ D⁴+Z⁴` (`sq_mul_le_half_add_pow4`) as the clean route-A combiner — no
   `rpow`/Cauchy–Schwarz square roots. Nothing outstanding.

**Ranked backlog:**
1. **The `p`th-moment Novikov brick.** State once in `SimpleDoleansExponential.lean`:
   `∫ (E^{−c})^p ≤ Real.exp ((p²−p)/2·K²·T)` (+ a `MemLp … p` corollary), off `simpleDoleansExp_scaled_eq`.
   Collapses `sq_integral_Zn_le`/`quad_integral_Zn_le`/`memLp_Zn_two`/`integrable_Zn_four` here and the `hZT2`
   block in `GirsanovSimpleTheta.integrable_expBthetaSimple_mul_density` to one-liners — the reusable moment
   bound any future Novikov regime needs. Medium-large. *(Owner: next Girsanov/Novikov session's opening move.)*
2. **Relocate the `contDrift` API.** `contDrift` + `contDrift_zero`/`_abs_le`/`stronglyMeasurable_contDrift`
   are process-agnostic facts about `∫₀ᵘθ ds`; move to `DriftRiemannConvergence` (or a `ContinuousDrift`
   module) so SDE existence/uniqueness and Feynman–Kac get a ready bounded-adapted-drift API.
3. **Hoist the withDensity transport + generic lemmas.** `setIntegral_withDensity_ofReal` (the AEMeasurable
   variant) belongs beside its measurable twin in `ChangeOfMeasure.lean`, consumed by both engines;
   relocate `tendstoInMeasure_congr_left` and `sq_mul_le_half_add_pow4` to their Mathlib-shaped homes.
4. **`martingale_Zn` extraction.** The `_Zn` cluster (`measurable_Zn`/`integrable_Zn`/`integral_Zn_eq_one`)
   re-instantiates the `E^{−c}` martingale ~6×; extract one `martingale_Zn` and derive the three off it
   (fold with backlog #1, which reshapes these signatures anyway).
5. **`sc-thm-9.1.8`** — the strictly-more-general L²/progressive-θ under Novikov (unbounded), still
   `reduced_core`; needs Novikov + a progressively-measurable integrand realization.

**Evidence/context.** corpus 318 (gir-thm-9.1.8 flipped `reduced_core → full`); full `lake build` green
(8857 jobs pre-upgrade; the three in-file upgrades re-verified on the warm daemon, 0 sorries, 0 warnings);
gates green; ledger 318 fresh; AxiomAuditGen byte-fresh + the curated `AxiomAudit` Track-α section builds
(all four pins axioms-clean `[propext, Classical.choice, Quot.sound]`). Panel convergence on the `p`-moment
duplication (both agents, independently) is the session's clearest signal; it is backlogged, not rushed.

## 2026-07-08 — corpus 318 — finance breadth: Vasicek bond, T-forward measure, geometric-Asian lognormality

**Scope**: the finance-delivery push — `Models/Rates/VasicekBondPrice.lean`,
`Models/Rates/ForwardMeasure.lean`, `Probability/Brownian/Wiener/WienerIntegralIndicator.lean`,
`Models/BlackScholes/AsianGeometric.lean` (corpus `mf-vasicek-bond-price`, `mf-forward-measure-spot`,
`mf-asian-geom-driver-gaussian`; 315→318, all `full`). Reviewed self-critically against the green
`lake build` (8854 jobs) and `grep`-confirmed usage — not a sycophantic panel. **Recon-first paid off
twice**: CVaR's Rockafellar–Uryasev variational theorem + the coherence quartet were found ALREADY COMPLETE
(`gaussianCVaR_isLeast_ruObjective`), so not rebuilt; and `FeynmanKacHeatEquation` only *assumes* `B 0 = 0`
(never derives it), confirming this session's `brownian_start_zero` (zero-start from `IsPreBrownianReal` via
`∫ B_0² = 0`) is a genuine addition, not a re-derivation.

**Upgrade executed this session (lens 3, zero slop — de-duplication):** `VasicekBondPrice.lean` had the
kernel-integral derivation (`∫ g² = V(T)`) and the centred-Wiener-law step duplicated *verbatim* across
`vasicekIntegratedRate_hasLaw_gaussian` and `vasicekBondPrice_eq`. Extracted three single-source private
lemmas — `vasicekIntegratedKernelLp_integral_sq`, `vasicekBondV_nonneg`, `vasicekWienerLaw` — consumed by
both. ~20 lines of duplicated sub-derivation removed; the Vasicek Gaussian law now has one home.

**Per-lens read (exemplar → next upgrade):**
1. **Inspired math** — exemplar: the "sum/integral of Brownian values = one Wiener integral of a
   deterministic step kernel" mechanism, shared by the Vasicek integrated rate (smooth kernel) and the
   geometric-Asian driver (indicator kernel). Upgrade: the n-date geometric-Asian (Finset covariance sum).
2. **Mathlib/Degenne coherence** — exemplar: `wienerIntegralLp_stepIndicator` consumes
   `LinearMap.extendOfNorm_eq` (extension-agrees-on-generators) rather than re-proving agreement. The
   HasLaw a.e.-transfer is hand-rolled `⟨aemeasurable.congr, (map_congr).symm.trans map_eq⟩`; a named
   `HasLaw.congr` pays off only at ≥2 consumers (currently 1) — deferred, not slop.
3. **Zero slop** — exemplar: the de-duplication above. Nothing else outstanding (the `integral_add`
   lambda-form boilerplate and `Pi.zero_apply` massaging are Mathlib friction, not slop).
4. **Architectural ingenuity** — exemplar: the crux `wienerIntegralLp_stepIndicator` as a one-idea
   foundational brick that makes n-date basket laws cheap. Upgrade: hoist `brownian_start_zero` from
   private-in-a-finance-file to the crux module (a foundational BM fact currently mislocated) — small.
5. **First principles** — exemplar: the Vasicek bond price is DERIVED from the Gaussian law (the
   hypothesis — the Wiener representation of the integrated rate — does not contain the conclusion). Honest
   gap: the stochastic-Fubini bridge `∫ r = M + σ∫g dB` is CITED, not proved (parity with the OU-solution
   model of `mf-vasicek-sde-terminal-gaussian`). Upgrade: derive it.
6. **Idiomatic register** — exemplar: `vasicekBondB/V/A`, `asianGeom_driver_hasLaw`, naming + `variable`
   discipline. No upgrade outstanding.
7. **Concept clarity** — exemplar: the docstrings state the modelling bridge (Vasicek), the constant-rate
   degeneracy (forward measure: `Q^T = Q`), and the two-date scope (Asian) HONESTLY. No upgrade outstanding.
8. **Beautiful math** — exemplar: reading `(B_s + B_t)/2` as `∫ ½(𝟙_{(0,s]} + 𝟙_{(0,t]}) dB` — the
   obviously-right argument once seen, sidestepping the joint-Gaussian-process apparatus. Nothing outstanding.

**Ranked backlog:**
1. **n-date geometric-Asian price** — extend `asianGeom_driver_hasLaw` to a `Finset` of dates (variance
   `(1/n²)∑∑min(tᵢ,tⱼ)`), then the closed-form geometric-Asian call via `bs_call_formula` at the effective
   vol. Unblocked by the crux; mechanical. *(Owner: next finance session's opening move.)*
2. **Non-degenerate T-forward measure** — the constant-rate ZCB gives `Q^T = Q`; a genuine `Q^T ≠ Q` needs
   a stochastic bond-price *process* as a `Q`-martingale numéraire (bond dynamics absent). Depth item.
3. **Vasicek stochastic-Fubini bridge** — derive `∫₀ᵀ r_s ds = M(T) + σ∫₀ᵀ g dB` (currently the cited
   modelling input), promoting the bond-price derivation from "from-the-Wiener-representation" to
   "from-the-OU-SDE".
4. **Hoist `brownian_start_zero`** — relocate to `WienerIntegralIndicator` (public), the reusable *derived*
   zero-start the repo elsewhere only assumes.

**Evidence/context.** corpus 318; full `lake build` green (8854 jobs); gates 19/19; ledger 318 fresh (the
de-duplication restaled + reverified `mf-vasicek-bond-price`); AxiomAuditGen byte-fresh (all four new
constants axioms-clean `[propext, Classical.choice, Quot.sound]`). Panel over-escalation avoided twice (the
assumed-vs-derived `B_0 = 0`; the 1-consumer `HasLaw.congr` wrapper temptation).

## 2026-07-03 — corpus 312 — SDE strong-solution uniqueness: the L²-energy Grönwall keystone (#19)

**Scope**: `Probability/Brownian/SDE/SDEUniqueness.lean` (new). Executes backlog item 4 of the numéraire review (the
standing SDE #19). Reviewed self-critically against the green `lake build` (8841 jobs,
`REAL_BUILD_EXIT=0`), the pinned Mathlib Grönwall API
(`eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right`), and the repo's own Itô isometry
(`itoProcessCLM_norm_sq`) — not by a sycophantic panel. Two Explore scouts mapped the pin *before* any
Lean was written; the scout confirming **no integral-form Grönwall exists at the pin** is why the
reusable integral form was *built* from the differential one via the FTC primitive.

**Per-lens read (exemplar → next upgrade):**
- **First principles** — *exemplar*: uniqueness is the classical `L²`-energy argument from the ground up
  — `E t ≤ K·∫₀ᵗE` assembled from `(a+b)²≤2a²+2b²`, Cauchy–Schwarz in time, Lipschitz, and Tonelli, then
  closed by Grönwall; the **drift** bound is *derived* (`drift_energy_le`), not assumed. *Next*: derive
  the diffusion isometry bound too, by instantiating `Iσ` with the codebase Itô operator (needs the
  E↔pathwise per-`t` bridge — the same open infrastructure that blocks pathwise existence).
- **Architectural ingenuity** — *exemplar*: the reusable split — a probability-free integral Grönwall
  (`gronwall_zero_of_le_const_mul_integral`, built from Mathlib's differential form), a clean
  energy-method core (`sde_pathwise_uniqueness`), and the structure `IsL2SolutionPair` bundling the
  regularity so the headline theorem stays one hypothesis. *Next*: trim the 11-field structure —
  `stateSqIntervalInt`/`stateSqTimeInt` are Fubini-derivable from `stateSqProdInt`.
- **Concept clarity / idiomatic register** — *exemplar*: "translate to the structure fields" realized as
  its honest meaning — uniqueness becomes a **theorem, not an assumed field**; the prior `reduced_core`
  read the conclusion off a `uniqueness` field by projection (zero derivation). The `isometry` field is
  labeled the sole assumed property of `Iσ` and cited to the proven isometry.
- **Zero slop** — the integral Grönwall does real work (FTC primitive + differential Grönwall), not a
  wrapper; a non-vacuity guard (the zero solution) certifies the field bundle is satisfiable. Green,
  sorry-free, warning-free; axiom-clean `[propext, Classical.choice, Quot.sound]`.

**Upgrades executed this session:** (1) `gronwall_zero_of_le_const_mul_integral` — a reusable
integral-form Grönwall (Mathlib carries only the differential form at this pin); (2) `drift_energy_le` —
the drift energy bound *derived* from Lipschitz `μ` (Cauchy–Schwarz in time + Tonelli), so the drift is
proven, not assumed; (3) `sde_pathwise_uniqueness` — the energy-method Grönwall core; (4)
`IsL2SolutionPair` + `.uniqueness` — the honest field-translation, uniqueness as a derived theorem, with
`sc-thm-8.2.5` flipped **`reduced_core` → `full`**; (5) whole-repo reconcile
(README / coverage / roadmap / AxiomAudit / AxiomAuditGen / ledger 312/0/0).

**Second-pass adversarial audit (same session, two critics + maintainer adjudication):** the panel found
exactly the defects worth acting on, each verified against code before execution: (6)
`sq_integral_le_measureReal_mul` was near-verbatim **duplicated** between `SDEUniqueness` and
`DriftProcessPredictable` (the latter carrying a dead `hf2`) — extracted once to the Mathlib-only leaf
`Probability/Analysis/FiniteMeasureCauchySchwarz.lean`, `public import`ed from both, ~30 duplicated lines + the dead
hypothesis removed; (7) `IsL2SolutionPair` trimmed **11 → 9 fields** — `stateSqIntervalInt` /
`stateSqTimeInt` are Fubini consequences of `stateSqProdInt` (`Integrable.prod_left_ae` /
`integral_prod_right`), now derived inside `drift_energy_le`; (8) two `nlinarith` discharges replaced by
their named certificates (`sq_eq_zero_iff` for `a²=0⇒a=0`; explicit monotonicity + `linarith` for the
Grönwall-constant bound). **Adjudicated down**: the panel's docstring "self-advocacy" flag was only
partly actioned (one redundant restatement trimmed) — the honest-scope notes are the repo's honesty
instrument, not slop; and the `Ici 0` continuity hypothesis of the Grönwall lemma was kept (restricting to
`Icc 0 b` trades a cleaner statement for FTC right-endpoint friction — a borderline call the panel itself
declined to insist on).

**A note on the discipline (honest register):** flipping `sc-thm-8.2.5` to `full` was gated on a real
scope decision — the drift is *concrete*, so it **must** be derived (else the "full" claim is a cheat);
the diffusion `Iσ` is *opaque*, so its isometry **must** stay a labeled hypothesis (a proven property of
the Itô integral). Deriving the drift cost a 4-field regularity bundle. That asymmetry is the honest one
(concrete ⇒ derive; abstract-but-proven ⇒ cite), not a shortcut — and it is why this is the uniqueness
*half* only, existence staying the separately-banked conditional-`E` Picard result.

**Ranked backlog (value-aligned):**
1. **The E↔pathwise per-`t` bridge** — the single piece of open infrastructure blocking *both* pathwise
   SDE existence (`sc-thm-8.2.5` existence half) and a concrete, isometry-derived (hypothesis-free) `Iσ`:
   a continuous-modification value identity for *general* `E`-elements (present only definitionally on
   simple processes today). The genuine multi-session mountain.
2. The *continuous* numéraire-portfolio benchmark (Long/Platen) — carried from the prior review.
3. Relate `numeraireDensity` to `Measure.rnDeriv` (carried).

*(The prior "trim `IsL2SolutionPair`" backlog item was executed this session — see the second-pass audit
above; the CS-lemma duplication it surfaced was also fixed.)*

## 2026-07-03 — corpus 312 — The change of numéraire: the full IV↔I seam (backbone + both directions)

**Scope**: `Pricing/Numeraire.lean` (new) + `Models/BlackScholes/StockNumeraire` + `Models/BlackScholes/ExchangeOption`
+ `Choice/Performance/KellyNumeraire.lean` (new). Reviewed self-critically against the green `lake build` + the
pinned Mathlib change-of-measure API (the `ChangeOfMeasure` engine's
`setIntegral_withDensity_eq_setIntegral_toReal_smul` idiom), not by a sycophantic panel. **This entry
covers the full day's arc**: the backbone was built first, then — executing this same review's ranked
backlog items 1 and 2 in-session — the two seam directions were added.

**Per-lens read (exemplar → next upgrade):**
- **Coherence (Mathlib/Degenne)** — *exemplar*: `changeOfNumeraire` consumes `integral_withDensity_eq_integral_toReal_smul` directly rather than re-deriving transport; the density idiom `ENNReal.ofReal ∘ (real)` + `toReal_ofReal` matches the repo's own `ChangeOfMeasure` engine. *Next*: state the density as an `rnDeriv` / relate to `Measure.rnDeriv` so it plugs into Mathlib's Radon–Nikodym API.
- **Architectural ingenuity** — *exemplar (the session's #1 upgrade)*: the theorem is a **backbone that is consumed**, not an orphan — `stockNumeraireMeasure_eq_numeraireMeasure` proves the hand-rolled BS stock measure *is* the abstract instance, so `Φ(d₁) = Q^(S)(S_T>K)` now stands on the general law. This is the anti-orphan discipline (a Foundations result with a live pricing consumer on day one). *Next*: wire `ExchangeOption` (S²-numéraire) and `GarmanNormalForm` (forward/annuity) as the two further instances — they currently re-derive the change by hand.
- **First principles** — *exemplar*: the proof is the one-line cancellation of `N_T`, with the *no-integrability-needed* observation made explicit (it is a measure-transport identity, true for every claim). *Next*: derive the numéraire-portfolio ⟷ EMM identity from first principles (the deep seam, below).
- **Zero slop** — no wrapper: the abstract theorem does real work (density construction + cancellation) and generalizes three hand-rolled instances. Green, sorry-free, warning-free; axiom-clean `[propext, Classical.choice, Quot.sound]`.

**Upgrades executed this session:** (1) the abstract `changeOfNumeraire` backbone + probability-measure companion; (2) **wired** it into `StockNumeraire` (a consumed backbone); (3) **backlog item 2 (partial)** — `ExchangeOption.exchangeOption_numeraire_price` makes Margrabe's `S²`-numéraire valuation a genuine `changeOfNumeraire` instance; on inspection **Garman is closed-form algebra with no measure**, so it is honestly *not* wireable and none was faked; (4) **backlog item 1** — `Choice/Performance/KellyNumeraire.kellyNumeraire_isRiskNeutral` delivers the numéraire-portfolio ⟹ EMM direction in the discrete Kelly market (the `p`-independence of the GOP-deflated probabilities *is* the Kelly FOC); (5) honest scope framing in every doc (discrete Kelly shadow; continuous Long/Platen still open).

**A note on the discipline (lens 2 + zero-slop):** backlog item 2 was stated this morning as "wire `ExchangeOption` **and** `GarmanNormalForm` as instances." Executing it revealed the premise was half-wrong — only `ExchangeOption` has a measure to wire; `Garman` is post-integration closed form. The honest outcome (one real instance + a documented non-instance) beats forcing a wrapper to hit a self-set target. The backlog is a hypothesis generator, not a checklist to satisfy at the cost of honesty.

**Ranked backlog (value-aligned):**
1. **The *continuous* numéraire-portfolio benchmark** (Long/Platen): deflated prices are `P`-martingales, EMM density `∝ 1/N*`, for a continuous market. Needs a state-price-density / market model absent from the Itô tower — the multi-session mountain behind the discrete Kelly result now delivered.
2. A forward-measure (zero-coupon-bond numéraire) instance in `FixedIncome`, under which forward rates are martingales — the natural third `numeraireMeasure` instance after stock and `S²`.
3. Relate `numeraireDensity` to `Measure.rnDeriv` so the backbone plugs into Mathlib's Radon–Nikodym API (lens-1 coherence upgrade).
4. SDE #19 (the `sc-thm-8.2.5` ℝ-time translation + Grönwall) remains the standing formalization-axis backlog item.

## 2026-07-02 — corpus 309 — SDE Picard: 3-agent values AUDIT + relocation upgrades

**Panel**: three agents — (coherence + idiomatic), (slop + first principles + architecture), (clarity +
inspired + elegant) — on `SDEExistence.lean` (the delivered Picard construction). Each verified findings
against the pinned Mathlib source + the sibling files; cross-checked against the maintainer's own
verification. The panel was genuinely **split** on the operator-bound relocation (agent 1 ranked it low,
agent 2 `[now]`) — resolved by a *verified* fact: the drift CLM's docstring advertised a bound it did not
witness (see below). Verdict: coherence / slop / clarity ceilings already **HIGH** — no in-session slop to
repair (the file is a thin, honestly-derived wiring layer). The upgrades are architecture/placement + clarity.

**Executed this session (all full-build-green, 0-sorry, 8838 jobs).**
1. **Relocated `driftProcessAssembled_norm_le`** → `DriftProcessPredictable` (beside the CLM). Closes a
   VERIFIED broken docstring promise: the drift CLM docstring (`:49`, `:415`) advertised "bounded
   (`‖·‖ ≤ T‖·‖`), all for free" with **no witnessing lemma in the file** — now witnessed and exported.
2. **Relocated `itoProcessAssembled_norm_le`** → `ItoProcessPredictable` (beside its energy identity
   `itoProcessAssembled_norm_sq`), + the `ItoIntegralProcessIsometry` import + a docstring line. `SDEExistence`
   is now pure wiring.
3. **Clarity**: fixed the module docstring's loose "both as operators" — the drift is a genuine CLM
   `E →L E`, the Itô term is element-valued `E → E` (a continuous modification, not a CLM), which is *why* the
   contraction uses `map_sub` for the drift but `itoProcessAssembled_sub` for the Itô term. Surfaced the
   **T-vs-√T asymmetry** where the reader meets it (Cauchy–Schwarz spends time inside each drift slice → full
   `T`; the Itô isometry is flat in `t` → only `√T` survives the outer integral). Folded `lipschitz_sub_const`
   into the decl list.

**Lens reads (exemplar → next upgrade).**
- *Coherence (high)*: consumes `LipschitzWith.compLp` / `norm_compLp_sub_le`, `LinearMap.norm_extendOfNorm_apply_le`,
  `ContractingWith.fixedPoint`, `integral_mono_of_nonneg`, `setIntegral_le_integral` directly. Panel confirmed
  `lipschitz_sub_const` is NOT a re-derivation (no `LipschitzWith.sub_const` at the pin).
- *First principles / elegant (exemplar)*: the `T`/`√T` asymmetry is the a priori SDE estimate made
  structural — each operator bound *derived* from its energy identity, not assumed.

**Ranked backlog (deferred).**
1. **`itoProcessAssembledCLM` via `extendOfNorm`** — retire the ~110 hand-proven `itoProcessAssembled_add`/`_sub`
   lines (`ItoProcessPredictable:215-324`) and let the contraction use `map_sub` uniformly. Deferred:
   `itoProcessAssembled` is deliberately the pathwise-continuous modification for future SDE-path-continuity; a
   CLM's representative need not be that modification (needs an a.e.-agreement lemma). The deepest upgrade.
2. **`timeMeasureHorizon_real_univ` helper** (in `ItoIntegralCLM`, beside `timeMeasureHorizon`) — the 7-lemma total-mass
   `rw` chain is verified-triplicated across the Foundations cluster; collapse each site to one rewrite.
3. **`lipComp`'s `L` → implicit** (consistency with `lipComp_sub_norm_le`); the stronger `opNorm_extendOfNorm_le`
   form of the drift bound; `set δb/δσ` in `picardMap_contraction` (low value — the verbosity is honest).
4. **#19** — the `ℝ≥0`↔`ℝ`-time translation to flip `sc-thm-8.2.5` + a Bielecki all-`T` extension (the mountain).

**Evidence/context.** corpus 309; full `lake build` green (8838 jobs) after the relocations; AxiomAuditGen
byte-unchanged (relocation touched no corpus-cited pin); ledger re-verified (1 restaled entry, the sole
transitive importer).

## 2026-07-02 — corpus 308 — SDE existence: the Picard fixed point in `E` (#16–#18)

**Executed this session.** `MathFin/Probability/Brownian/SDE/SDEExistence.lean` (new, 210 lines, 0-sorry, in the umbrella,
full-build-green 8838 jobs) — the Picard construction for `dX = b(X)dt + σ(X)dB` as a self-map of the
predictable `L²` space `E`, through to the **unique fixed point**: `lipComp` (coefficient composition
`f∘X ∈ E`), `picardMap` (Φ:E→E), the two operator bounds `driftProcessAssembled_norm_le` (`≤T‖·‖`) /
`itoProcessAssembled_norm_le` (`≤√T‖·‖`), `picardMap_contraction` (`‖ΦX−ΦY‖ ≤ (T·L_b+√T·L_σ)‖X−Y‖`), and
`picardMap_exists_unique_fixedPoint` (`∃!`, via `ContractingWith.fixedPoint`). Consumes #14/#15's assembled
operators. The mathematical core of Theorem 8.2.5 — existence **and** uniqueness — is proved.

**Panel**: maintainer self-review (built inline on the warm daemon; each lemma green before the next).

**Lens reads (exemplar → next upgrade).**
- *Mathlib/Degenne coherence (strong)*: no re-derivation — consumes `LipschitzWith.compLp` / `norm_compLp_sub_le`,
  `LinearMap.norm_extendOfNorm_apply_le` (the extendOfNorm operator-norm), `integral_mono_of_nonneg` (dominated
  form, avoids proving LHS integrability), `setIntegral_le_integral`, and `ContractingWith.fixedPoint` directly.
- *Beautiful / first principles (exemplar)*: the estimate's `T·L_b + √T·L_σ` asymmetry is the classical SDE a
  priori bound made structural — the drift contributes the operator norm `T` (Cauchy–Schwarz `∫₀ᵗ`), the Itô term
  `√T` (the isometry's `[0,t]`-energy `≤` full energy). Each bound is *derived* from its energy identity.
- *Zero slop / honesty (holding)*: proofs are certificate-shaped; the result is **stated conditional on
  `T·L_b+√T·L_σ < 1`** (small-horizon) and the module docstring says so plainly — no overclaim as the
  unconditional theorem, and `sc-thm-8.2.5` is left `reduced_core` (not faked).
- *Architecture (one relocation)*: `driftProcessAssembled_norm_le` / `itoProcessAssembled_norm_le` are natural
  companions of their assembled defs — they belong in `DriftProcessPredictable` / `ItoProcessPredictable` (the
  drift keystone's docstring already advertises `‖·‖≤T‖·‖` without a witnessing lemma; relocating closes that gap).

**Ranked backlog (carried + new).**
1. **#19 — the `ℝ≥0`↔`ℝ`-time translation** to `sc-thm-8.2.5` (still `reduced_core`): realize the `E`-fixed-point as a
   pointwise `X : ℝ→Ω→ℝ`, match the Bochner drift to `intervalIntegral ∫ s in 0..t` a.e., instantiate the opaque
   `Iσ` as the real Itô term, prove the per-`t`-a.e. equation + Grönwall uniqueness. The real remaining mountain.
2. **All-`T` extension** — a Bielecki exp-weighted norm on `E` to drop the `< 1` smallness condition (the benchmark
   quantifies all `t ≥ 0`).
3. **Relocate the two operator bounds** into their home files (architecture lens above).
4. **#20 wiring** — benchmark entry + AxiomAudit pins (`picardMap_contraction`, `picardMap_exists_unique_fixedPoint`)
   + AxiomAuditGen + ledger + coverage/docs, at delivery.

**Evidence/context.** corpus **308 unchanged** (a `MathFin/` build — no benchmark entries added); ledger **fresh
308/0/0** (imported by no benchmark snippet); full `lake build` green (8838 jobs), SDEExistence 0-warning 0-sorry.
Committed + pushed `e949194..6521a2d`.

## 2026-07-02 — corpus 308 — SDE-existence keystone II: the drift assembled into `E` (values-upgrade pass)

**Executed this session.** A three-agent upgrade pass on the drift keystone
`Probability/Brownian/Ito/DriftProcessPredictable` (`driftProcessAssembled : E →L E`, the drift term of the Picard
iterate as a bounded operator on the predictable `L²` space; landed `403b6f2`→`0a1a707`, lake-verified).
Six in-session upgrades, all daemon-green (success, zero warnings, zero sorries; 431 lines):
1. *coherence rename* `driftProcessLp` → `driftSimpleProcessLp` (+ `_norm_le`) — it takes a `SimpleProcess`,
   so it now parallels the Itô sibling `itoSimpleProcessLp`/`_norm_le` exactly (file-local, no external refs);
2. *slop* — the triplicated `IsFiniteMeasure (timeMeasure.restrict (Ioc a b))` `haveI` (lines 138/239/264)
   folded into one file-local `instance isFiniteMeasure_timeMeasure_restrict_Ioc`; the three sites now
   resolve it automatically;
3. *concept clarity* — the module docstring rewritten to actually map the file: it had stopped at Part 1
   (predictability) and never named the keystone (the honest-integral bridge, `driftSimpleProcessLp_norm_le`,
   the `driftProcessAssembled` CLM); now a `Part 1 / Part 2` structure lists every deliverable;
4. *inspired core, surfaced* — the header now states the elegant contrast where the reader meets it: the drift
   carries **no randomness in its time-regularity**, so there is **no exceptional null set** and Degenne's
   `…of_leftContinuous` applies to the *raw* `natFiltration` — vs. the Itô side, which applies it
   per-elementary-process to dodge the augmented-filtration friction;
5. *idiomatic register* — `push Not` → `rw [not_le]` (matching the file's other branch); `Finsupp.sum`-unfold
   cleaned to `simp only [driftSimpleProcess, Finsupp.sum]` where the binder blocks `rw`, and dropped entirely
   in `_stronglyAdapted` where the closing `exact` unifies by defeq;
6. *clarity* — a one-line gloss on `driftSimpleProcess` explaining the `((min · t : ℝ≥0) : ℝ)` double coercion
   (the clamp is taken in `ℝ≥0` to line up with `timeMeasure_Ioc_inter`'s endpoints in the bridge).

**Panel**: three agents — (coherence + idiomatic), (slop + first principles + architecture),
(clarity + inspired + elegant). Findings cross-verified against the code before acting (per the
subagents-over-escalate discipline): the sum-unfold fix corrected a reviewer's `rw` suggestion — `rw` cannot
rewrite under the `fun t =>` binder, `simp only` can; and the `_stronglyAdapted` unfold was shown *unnecessary*
(the `exact` closes by defeq), removed rather than kept.

**Lens reads (exemplar → next upgrade).**
- *Coherence (strong)*: no lemma re-proves upstream — the file consumes `isStronglyPredictable_of_leftContinuous`,
  `StronglyMeasurable.limUnder`, `LinearMap.extendOfNorm`, `integral_mul_le_Lp_mul_Lq_of_nonneg`,
  `Finsupp.sum_add_index'` directly and reuses the repo's `simpleAssemblyHorizon` / `memLp_uncurry_trim_T` /
  `lp_two_norm_sq`. **Next:** factor the shared `‖toLp g‖² = ∫ (uncurry g)² ∂prod` computation (inlined here as
  `hnorm` and again in `itoProcessAssembled_norm_sq`) into one lemma both keystones consume.
- *Architectural ingenuity (strong, one open fork)*: the CLM-via-`extendOfNorm` route is cleaner than the Itô
  side's element-valued `toLp` with hand-proven `_add`/`_sub`/`_norm_sq` — linearity, boundedness, and
  predictability all fall out of `E`-membership. **The fork:** `driftContinuousMod` (Part 1) is an *orphan* —
  the CLM never routes through it, and unlike the Itô sibling's `itoContinuousMod_modification` there is no
  bridge tying the abstract CLM output to that pathwise realization. Now documented as a parity / future-use
  track rather than deleted (orphan-reflection rule); the delete-vs-bridge call belongs to #18/#19.
- *Zero slop (holding)*: the one Cauchy–Schwarz helper `sq_integral_le_measureReal_mul` is honestly the
  canonical Hölder (`g = 1`), not a re-proof (confirmed no direct Bochner-`∫` Mathlib lemma exists); its
  rpow-squaring tail is the only ceremony. Remaining duplication is measure-finiteness / `toReal` plumbing.
- *Concept clarity (upgraded this session)*: header now maps the whole file and states the inspired point where
  the reader arrives, closing the "header describes only Part 1" gap all three reviewers flagged.

**Ranked backlog (carried + new).**
1. **The Picard assembly (#16–#20 — the delivery, not a nit)**: `Φ = η + driftProcessAssembled(b∘X) +
   itoProcessAssembled(σ∘X)`; Bielecki-weighted contraction; `ContractingWith.fixedPoint`; Grönwall
   uniqueness; translate to `sc-thm-8.2.5` (still `reduced_core`) and retire the opaque `Iσ`.
2. **`driftContinuousMod` fork resolution** — delete (YAGNI; the CLM route supersedes) *or* earn it with the
   `driftProcessAssembled φ =ᵐ uncurry (driftContinuousMod φ)` bridge; decide when #18/#19 fix whether the
   fixed point's a.s.-path-continuity needs a pathwise drift realization.
3. **Repo-wide plumbing factor** (deferred: touching `ItoIntegralL2` restales the corpus, so batch on a
   GitHub-runner ledger sweep): promote the `IsFiniteMeasure (timeMeasure.restrict (Ioc a b))` instance and add
   a `timeMeasureReal_Ioc : (timeMeasure (Ioc a b)).toReal = b − a` helper into `ItoIntegralL2`, killing ~6
   in-repo copies each; plus the shared `‖toLp g‖²` lemma (from the coherence lens above).
4. **Micro, on next touch**: slim `sq_integral_le_measureReal_mul`'s rpow tail (try `Real.rpow_two` + `sq_abs`);
   unify `driftSimpleProcess_add`/`_smul` onto the closed `Finsupp.sum` form (`_smul` currently detours through
   the integral bridge).

**Evidence/context.** corpus **308 unchanged** (a `MathFin/` upgrade pass — no benchmark entries added, so the
cadence gate is untouched); ledger **fresh 308/0/0** (the file is imported by no benchmark snippet, so the edit
stales nothing); `DriftProcessPredictable.lean` daemon-green. These upgrades are a follow-on to the pushed
keystone (`8660775..0a1a707`), to be committed on top.

## 2026-06-30 — corpus 308 — Phase 2: Girsanov, the EMM as an explicit change of measure

**Executed this session.** The continuous-time EMM is now *constructed*, not assumed:
`Pricing/Girsanov.bs_discounted_isQMartingale` (the Black–Scholes risk-neutral measure as a Girsanov
density tilt, constant θ; the discounted stock a `Q`-martingale on `[0,T]`) standing on a reusable
abstract engine `Probability/Martingales/ChangeOfMeasure.changeOfMeasure_setIntegral_eq` (the Bayes change of
measure: `Z` and `Z·D` `P`-martingales ⟹ `D` a `Q`-martingale). Two new `full` entries; retires the Wald
shortcut of `discountedGBM_isMartingale`.

**Lens reads (exemplar → next upgrade).**
- *Architectural ingenuity* (strong): the deep content is a **general** engine (any density `Z`), with
  Black–Scholes as one instance — so it already covers the constant-θ case and will consume the adapted-θ
  Doléans–Dade exponential *unchanged* once the Itô tower exposes it. The abstraction is the reuse, not
  decoration. **Next:** wire a *second* consumer (e.g. a numéraire change) so the engine's generality is
  visible in the corpus, not just latent.
- *First principles* (strong): no black-box Girsanov — the change of measure is a Bayes pull-out plus a
  martingale set-integral, and the one estimate (mixed-time integrability) is an explicit AM–GM bound,
  not a `positivity`/`fun_prop` incantation.
- *Zero slop / honesty* (holding): the spike proved general adapted θ is **out of reach** in the tower
  (no Itô for `F(∫θ dB)`; QV only in expectation), and the result is scoped and documented as such — no
  overclaim that `gir-thm-9.1.8` (the distributional Girsanov) is done. **Next:** the distributional
  statement is the honest headline once an adapted-integrand Itô formula lands.

**Ranked backlog (carried + new).** (1) adapted-integrand Itô / pathwise QV of `∫θ dB` — unblocks general
Girsanov + `gir-thm-9.1.8` (Itô-tower depth; re-scout upstream Degenne first); (2) superhedging
strong-duality equality — finite-dim Farkas (#39); (3) the numéraire (IV↔I) — a natural *second* consumer
of the change-of-measure engine; (4) the Gaussian CVaR robust form.

## 2026-06-29 — corpus 306 — Phase 1: the convex-duality unification (FTAP = coherent-risk, one Hahn–Banach root)

**Upgrade executed (the headline).** The architecture doc's **#1 unification** — the I↔IV convex-duality
bridge — is now *realized in Lean*, not latent. The shared geometric root lives in `Pricing/Duality/ConvexDuality`
(the cone↔simplex separation `exists_pos_separating_of_cone_disjoint_simplex` + its point↔cone companion
`exists_separating_of_not_mem_cone`, sharing two named atoms `functional_eq_sum_single` /
`functional_nonneg_on_cone`), and four consumers now *stand on it*:
- **pricing**: the FTAP kernel `exists_pos_dual_of_disjoint_stdSimplex` is **re-derived** from the root (a
  subspace = two-sided cone), so "the separating hyperplane is the EMM" is load-bearing, not annotation;
- **risk**: the coherent-risk ADEH representation `coherentRisk_isLUB` (a coherent ρ = sup of expected loss
  over its representing measures), closedness **derived** from the four axioms, not assumed;
- **concrete**: `worstCase_isLUB` (worst-case loss = sup over the whole probability simplex);
- **superhedging**: the `emm_le_superReplication` bound (EMM price ≤ super-replication cost).
**Proved: the FTAP and the coherent-risk representation are the same Hahn–Banach theorem** — the two
most-disconnected towers (pricing ↔ risk) are now one. Four new `full` corpus entries (302→306); axioms-clean.

**Method (a lens-4 / infra note).** Every proof was **spike-validated by the maintainer on the warm daemon
first**, then handed to a transcription subagent under a two-stage (implementer → reviewer) gate. Result:
6 tasks, zero proof rework, every per-task review clean. The novel kernels (the point-from-cone primitive,
the full ADEH `IsLUB` with its `q*`-normalization) were the maintainer's to find; the subagents assembled and
wired. Subagent-driven development adapted to research-grade Lean.

**Per-lens gradient (exemplar → next upgrade).**
- *Inspired math / first principles*: exemplar = the ADEH representation from four axioms + one separation
  primitive (closedness derived). Upgrade = the superhedging **strong** duality (the root-using ≤ direction).
- *Architectural ingenuity / concept clarity*: exemplar = `ConvexDuality` naming the two atoms both separation
  theorems consume — the unification made structural. Upgrade = a capstone enumerating the instances in one place.
- *Coherence*: exemplar = the in-place re-derivation of the FTAP kernel (one proof, no primed duplicate).
- *Zero slop*: the env-linter is restored to a **blocking** per-push gate (build.yml), green via a
  `scripts/nolints.json` baseline that catches *new* findings.

**Refreshed ranked backlog (a future session's opening move).**
1. **Superhedging strong duality** (`superhedge = sup_{EMM}`) — blocked on a finite-dim **Farkas /
   polyhedral-cone closedness** (Mathlib gap at this pin; `PointedCone.isClosed_dual` covers only *dual* cones).
   The genuine root-using direction; highest-value backlog item.
2. **Girsanov (I↔II)** — the next bridge; derive the continuous EMM from the Itô tower (Phase 2).
3. **The lint baseline's 28 grandfathered findings** — 4 genuine dead `_hBmeas` args (drop with the Phase-2
   bundled-`IsBrownianMotion` refactor), 16 deliberate naming (`_T` / `Has…_state`), 8 internal-helper docstrings.
4. **Gaussian CVaR robust form** + **numéraire (IV↔I)** — the continuous-instance and portfolio seams.

**Evidence/context.** corpus 302→306 (4 new `full`), ledger fresh, `lake build` green, AxiomAudit `#guard_msgs`
pins all four new headline theorems to `[propext, Classical.choice, Quot.sound]`. **CI fix embedded in Phase 1**:
the env-linter had been silently breaking `main`'s build (lean-action auto-runs `lake lint` when a `lintDriver`
is configured, and the linter exits 1 on findings) — restored to a green blocking per-push gate via the
`scripts/nolints.json` baseline; `lint.yml` (workflow_dispatch) stays the on-demand inventory.

## 2026-06-29 — corpus 302 — WHOLE-REPO values-upgrade review (program-quality deep dive; first under the upgrade model)

**Scope**: the entire library at corpus 302 (~41.9k lines, 212 modules, 267 full / 18 library_wrapper /
17 reduced_core), commissioned as a standalone session: *given the drastic growth, is the program still
coherent, or sliding toward a low-quality dump — and what are the next upgrades that keep it climbing?*
Deep dive on the eight lenses **individually and as a set**, plus an infrastructure-modernity assessment.
Read each lens as a **gradient**, not a threshold.

**Method**: a three-agent read-only panel (Itô-tower coherence / pricing + reduced_core honesty /
adversarial whole-repo slop sweep), then **maintainer adjudication** against the settled wrapper doctrine,
`grep`-confirmed usage, and mechanical sweeps (`sorry`/`axiom`/`native_decide`/`maxHeartbeats` counts, the
module import graph, orphan cross-reference).

**Baseline / evidence (the floor the upgrades build from — context, not a grade).**
- Mechanical floor clean: 0 `sorry`/`admit` in source (7 hits are comment prose), 0 `axiom` decls (1 grep
  hit is a comment word), 0 `native_decide`, 0 `maxHeartbeats`, 0 true orphans (the 5 import-graph leaves
  — `AxiomAudit`, `AxiomAuditGen`, `Blueprint`, `Blueprint/Export`, `Examples` — are deliberate
  `globs := .andSubmodules` harnesses). `autoImplicit false`; `@[expose] public section` gate-enforced.
  19/19 pytest, ledger 302/302. Lean's default build-time linters run green.
- **The panel's "BLOCKING slop" escalations mostly DISSOLVED on adjudication**, which is the reassuring
  signal: `Phi_def := rfl` is used 4× as a `rw` handle (idiomatic, not bookkeeping); the survival `rfl`
  is a *declared* cross-domain coherence bridge ("**not** new finance"); the `GreekSigns` delta one-liners
  complete a documented catalogue; the four `_pos := Real.exp_pos _` are domain positivity API over
  `noncomputable def`s; `ItoLemma` is consumed by `GBMLogMoments`/`PDEFromIto`; the strong/weak Itô pair
  is both load-bearing. Each flag violated one lens *in isolation* but satisfied the lens **system**. The
  pricing agent's opposite failure (all-green sycophancy) was equally discounted. Net: the discipline is
  holding — this is the *baseline*, not an end state.

**Per-lens: exemplar (the bar to propagate) → next upgrade (the gradient).**
1. **Inspired math** — exemplar: the Summit-C localization (`ito_formula_unrestricted`, a genuine
   `IsLocalMartingale`). *Upgrade*: the general **adapted-coefficient** (random-integrand) Itô formula —
   the open frontier that retires the last "bounded / exp-growth" caveat.
2. **Mathlib/Degenne coherence** — exemplar: `VasicekSDEGaussian` consuming the Wiener-integral tower.
   *Upgrade*: make the two-tower bridge **plural** — route a second pricing family (a barrier/lookback, or
   a CIR/Heston short rate) through the Itô tower, so the bridge is structural rather than exemplary.
3. **Zero slop** — exemplar: the certificate-shaped `nlinarith` convention. *Upgrade* **[EXECUTED]**: wire
   the env-linter (`lake lint` → Batteries `runLinter`, advisory CI) so `unusedArguments` /
   `unusedHavesSuffices` / `synTaut` mechanize this lens instead of human eyes. *Next*: triage its first
   inventory into fixes + a `nolints.json` baseline.
4. **Architectural ingenuity** — exemplar: hoisting `StandardNormal` out of pricing to fix a layering
   inversion. *Upgrade* **[EXECUTED, this review]**: the review model itself — from pass/fail to an
   upgrade engine. *Next structural*: the Itô-tower naming layer (`_T`/`_Infinite`/`_TD`) is debt; do it as
   a deliberate tower-consolidation (a rename restales the whole ledger, so batch it with real work).
5. **First principles** — exemplar: the reduced_core honesty taxonomy + the definitional-`rfl` tripwire.
   The seven sampled reduced_core entries (SDE existence, Lévy, Girsanov, martingale representation,
   Novikov, strong Markov, 2D Itô) are honest specification-level encodings. *Upgrade*: promote one
   reduced_core sub-core (e.g. Lévy or martingale representation) from spec-encoding to a *derived*
   statement.
6. **Idiomatic register** — exemplar **[NEW, this session]**: consuming Batteries' `runLinter` via
   `lintDriver` rather than re-implementing it. *Upgrade*: from the env-linter inventory, fix or `nolint`
   each `simpNF` / `defLemma` / `dupNamespace` finding.
7. **Concept clarity** — exemplar: the `GreekSigns` table + the honest verification-vs-derivation
   docstrings. *Upgrade*: rename the two stale "deferred" doc filenames to their CLOSED status; let
   `docBlame` surface public decls missing docstrings and fill the load-bearing ones.
8. **Beautiful math** — exemplar: the heat-kernel-carries-the-BS-PDE route; the time-clamp
   drift-adaptedness argument. *Upgrade*: an "elegant proofs" tour in `Examples.lean` that *propagates*
   the obviously-right-once-seen arguments — beauty is also raised by being shown.

**The lenses AS A SET (the meta-ask).** Three bands: **honesty** (3, 5, 7 — largely machine-enforceable;
the env-linter extends lens-3's reach), **taste** (1, 4, 8 — irreducible human/agent judgment, what the
review cadence protects), **coherence** (2, 6 — semi-mechanizable). The built-in tensions are *resolved
doctrinally*, which is why the panel's surface findings dissolved: lens-2 *no thin wrappers* vs lens-7
*name the concept* → the wrapper taxonomy; lens-8 *minimal* vs lens-3 *no opaque discharge* → the
certificate-shaped `nlinarith`; lens-1/4 *earn-its-place / right-generality* vs over-engineering → *every
headline theorem has a consumer*. The upgrade model makes each lens **point somewhere** instead of
settling at a checkmark.

**Upgrades EXECUTED this session.**
- *(honesty machinery — lens 3/7)* Fixed the values-freshness gate's stale anchor: `REVIEW_HEADER_RE`
  required a `commit <sha>` the 7 newest entries had dropped, so it tracked corpus 292 (gap 10) while real
  reviews sat at 302. Loosened to parse `date … corpus N`; now anchors to 302 (gap 0). A freshness gate
  reading the wrong line is the one place slop had reached the dump-prevention machinery itself.
- *(lens 3 + 6)* Wired the advisory env-linter — lakefile `lintDriver := "batteries/runLinter"` +
  `lintDriverArgs := #["MathFin"]`, and `.github/workflows/lint.yml` (`workflow_dispatch`, advisory).
- *(lens 4 — the review itself)* Reframed this protocol from pass/fail verdict to value-aligned upgrade
  engine (this entry, and the doctrine + Protocol above).

**Ranked upgrade backlog (next moves, highest leverage first).**
1. **Triage the env-linter's first CI inventory** — fix genuine dead-args (e.g. confirm/clear
   `bsV_gamma_pos`'s `_hK`), `nolint` the deliberate conventions into `scripts/nolints.json`, then promote
   `lint.yml` to PR-advisory (`continue-on-error`).
2. **General adapted-coefficient Itô formula** (lens 1) — the standing open frontier.
3. **Second two-tower bridge** to a new pricing family (lens 2).
4. **Itô-tower naming-consolidation** pass, batched with structural work (lens 4/6).
5. **Promote one reduced_core sub-core** from spec-encoding to derived (lens 5).
6. **Rename the stale "deferred" docs**; fill load-bearing `docBlame` gaps (lens 7).

This review records a **direction, not a grade**. The discipline is intact across both towers; the work is
to keep climbing, not to certify "OK."

## 2026-06-29 — corpus 302 — Summit C in Degenne's `IsLocalMartingale` typeclass (the wrapper completed)

**Scope**: `Probability/Brownian/Ito/ItoFormulaUnrestrictedLocMart.lean` (new — `driftPrimitive_stronglyMeasurable`
[the drift primitive `D_t = ∫₀ᵗ drift` is `𝓕_t`-measurable via time-clamping + Carathéodory +
`StronglyMeasurable.integral_prod_right`], `residual_stronglyMeasurable` [`M` adapted], and
`ito_formula_unrestricted` [the genuine `IsLocalMartingale M`]), the docstring updates to
`ItoFormulaUnrestricted.lean` (the wrapper is no longer "deferred"), and corpus entry
`sc-ito-formula-unrestricted-islocalmartingale` (`full`).

**Panel**: two independent reviewers across the eight lenses.

**Verdict: 8/8 PASS** — no blocking findings.

- **The headline question — is `IsLocalMartingale M` genuine or overclaimed?** Both reviewers traced
  the `IsLocalMartingale → Locally → ∃ τ, IsLocalizingSequence ∧ ∀ N, p(stopped)` unfolding and
  confirmed the proof discharges it honestly: the localizer is the **real** exit-time sequence
  `σ_N = min(τ_N, N)` (not the trivial const-`⊤`), the reference martingale `Z` is the genuine
  stopped truncated martingale, the target `Y`'s martingale identity is transferred via
  `condExp_congr_ae` + `Z`'s identity + the all-time agreement `indistinguishable_on_stochInterval`,
  and adaptedness is real (`residual_stronglyMeasurable`). No `sorry`/cheat; axioms-clean
  `[propext, Classical.choice, Quot.sound]` (confirmed pinned).
- **Math / coherence / ingenuity / first principles**: the time-clamp drift-adaptedness argument
  (`min s t ≤ t` ⇒ each slice `𝓕_t`-measurable; Carathéodory joint measurability; `integral_prod_right`)
  is correct; the `letI : MeasurableSpace Ω := natFiltration hBmeas t` sub-σ-algebra switch is sound
  and well-commented (slice facts proved with `mΩ` ambient, then the product/integral lemmas
  re-pointed); consumes the right Mathlib/Degenne lemmas (`stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable`,
  `Martingale.stoppedProcess_indicator`, `StronglyAdapted.stoppedProcess_indicator`, `isStable_isCadlag`,
  `stoppedProcess_eq_of_le/ge`) without reproving; the `untopA` `WithTop`/`ℝ≥0` boundary handling is
  necessary friction, not a workaround.
- **Slop / idiom / clarity / beauty**: all three lemmas load-bearing, no unused hypotheses, idiomatic
  combinators, the Itô identity discharged "by construction" (`simp only [hM]; ring`), the martingale
  transfer a clean symmetric `=ᵐ` calc. Two tiny dedup observations (the `IsCadlag`-from-continuous
  constructor appears twice; `M`'s definition/continuity is re-derived because the upstream
  `ito_formula_unrestricted_local` packages `M` existentially) — both non-blocking, the latter forced
  by the existential seam.
- **One stale-language nit (fixed before commit)**: the Strategy *intro* in `ItoFormulaUnrestricted.lean`
  still said the typeclass packaging "is deferred", contradicting the (already-updated) bullet that
  says it is complete. Reworded to point at `ito_formula_unrestricted`.

**Net**: Summit C is now complete in **both** the explicit local-martingale form
(`ito_formula_unrestricted_local`) and Degenne's `IsLocalMartingale` typeclass
(`ito_formula_unrestricted`). The deferred piece is genuinely done; no overclaiming remains.

## 2026-06-29 — corpus 301 — Summit C: the unrestricted-`C³` Itô formula via stopping-time localization (explicit local-martingale form)

**Scope**: `Foundations/ItoFormulaUnrestricted.lean` (new — the double cutoff `fTrunc N` with its
six chain-rule `HasDerivAt` lemmas + constant bounds on the compact square + two joint-continuity
facts; `continuous_timeMeasure_primitive`; `abs_le_N_of_le_exitTime`; `sigmaSeq` /
`isLocalizingSequence_sigma`; the cut-inactivity helpers; `ito_formula_unrestricted_local`; and the
indistinguishability crux `indistinguishable_on_stochInterval`), the refactor of
`ItoIntegralProcessLocalMartingaleInfinite.lean` (exposing the global `Martingale` via
`exists_continuous_martingale_modification_infinite`, with the local-martingale corollary derived
from it), and corpus entry `sc-ito-formula-unrestricted-local` (`full`).

**Panel**: two independent reviewers across the eight lenses.

**Verdict: 8/8 PASS** after one blocking fix.

- **Blocking finding (fixed before commit)**: *both* reviewers independently flagged the module-header
  "Strategy" docstring's "Assembly" stage as an **overclaim** — it described the
  `stoppedProcess_indicator → Locally → IsLocalMartingale` typeclass machinery as if realized in the
  file ("…i.e. `IsLocalMartingale M`"), when the shipped theorem delivers the **explicit** local-martingale
  form (localizing sequence + per-`N` continuous true martingales `Mₙ` agreeing with `M` on
  `{t ≤ σ_N}`). Every other honesty surface (theorem name `ito_formula_unrestricted_local`, theorem
  docstring, `AxiomAudit` prose, corpus `formalization_scope`) was already scrupulously honest. The
  header was rewritten to describe the explicit form and to mark the typeclass wrapper as **deferred**
  (staged by `indistinguishable_on_stochInterval`, blocked only on drift-integral adaptedness).
- **Inspired math / coherence / ingenuity / first principles**: both reviewers verified the chain rule
  for all six truncated partials, the compact-square bounds, the exit-time confinement (closed-exterior
  + boundary left-continuity), the drift collapse, and the indistinguishability lemma — no errors. The
  "time cut is essential" reasoning (a general `C³` `f` has `t`-derivatives unbounded over `t ∈ ℝ`, so
  the localizer is capped at `N`) is correct and subtle. Consumes `ito_formula_td_process`, the newly
  exposed global martingale, `Set.EqOn.of_subset_closure`/`closure_Iio'` without reproving; the
  infinite-file refactor is clean. The explicit-residual `M` design (Itô identity by construction,
  continuity free) is elegant.
- **Zero slop / idiom / clarity / beauty**: no dead code, no unused hypotheses (all six `HasDerivAt`
  + seven continuities consumed), idiomatic `HasDerivAt`/`Continuous` combinators, sensible naming.
  `indistinguishable_on_stochInterval` is unused by the shipped theorem but justified under the
  orphan/future-use doctrine (the documented foundation of the deferred wrapper) — its docstring was
  augmented to say so. `continuous_timeMeasure_primitive` is genuinely new (no duplicate).

**Honesty note**: the delivered result is the continuous-local-martingale property in *explicit form*
— the full mathematical content of Summit C. The Degenne-`IsLocalMartingale`-typeclass packaging is
*deferred* (open frontier), blocked only on the parametrized-integral adaptedness of `M`; this is
recorded consistently across the file, `AxiomAudit`, the corpus scope, `docs/coverage.md`, and
`docs/archive/roadmap-history.md`. No overclaiming remains.

## 2026-06-28 — corpus 300 — Brownian exit times: the first localizing sequence

**Scope**: `Probability/Brownian/ExitTime.lean` (new — `exitTime`, `exists_rat_time_below`,
`exitTime_le_iff`, `exists_le_abs_eq_iInter_iUnion`, `isStoppingTime_exitTime`,
`exitTime_mono`/`exitTime_monotone`, `exitTime_tendsto_top`, capstone
`isLocalizingSequence_exitTime`); umbrella import; curated `AxiomAudit` pins
(`isStoppingTime_exitTime`, `isLocalizingSequence_exitTime`) + regenerated `AxiomAuditGen`.
Entry `sc-exit-times-localizing-sequence` (`full`). Two-agent panel
(inspired / coherence / architecture / first-principles ; zero-slop / idiom / clarity / beauty).

| lens | verdict |
| --- | --- |
| inspired math quality | PASS |
| Mathlib / Degenne coherence | PASS |
| zero slop | PASS |
| architectural ingenuity | PASS |
| first principles | PASS |
| idiomatic register | PASS |
| concept clarity | PASS |
| beautiful, elegant math | PASS |

**Blocking findings**: none.

**Checks that mattered**: the closed-exterior design is load-bearing, not laziness — the panel
verified `IsClosed.csInf_mem` is the pivot (the `sInf` of the closed hit-set is *attained*), so
`{τ_N ≤ i}` is genuinely the attained-`sInf` event, measurable in `𝓕_i` **without** right-continuity;
the open-exterior `{N < |x|}` route would only characterize `{τ_N < i} ∈ 𝓕_{i⁺}` (Blumenthal), which
the raw Brownian filtration does not provide. The from-scratch `exitTime_le_iff` is necessary, not a
reproval: Mathlib's `hittingAfter_le_iff` needs `[WellFoundedLT ι]`, which `ℝ≥0` lacks. The module
**consumes** the right Mathlib lemmas (`hittingAfter`, `NNReal.lt_iff_exists_rat_btwn`,
`IsCompact.exists_isMaxOn`, `WithTop.tendsto_nhds_top_iff`, `Filtration.mono`,
`measurable_eval_natFiltration`) — nothing reproved; the backward measurability direction is a
compact-max (`IsCompact.exists_isMaxOn`), not a Bolzano–Weierstrass subsequence. Automation is
targeted (`linarith`/`positivity`/one `simpa`), no `simp`/`grind` obfuscation; no
`sorry`/`admit`/`native_decide`/uncertificated `nlinarith`. Corpus entry honest: `full` re-export,
no overclaiming — the unrestricted-`C²` Itô formula it enables is named as the open Summit-C
frontier, not claimed. Axioms-clean (`[propext, Classical.choice, Quot.sound]`), confirmed by the
`#print axioms` guards in the 8813-job green build.

**Recorded actions**: none blocking. Next session — Summit C Stages 2–4: the time+space truncation
of a general `C³` `f` (via `SmoothTrunc.cut` in **both** arguments → `ito_formula_td_process`), then
the `Locally` / `Martingale.stoppedProcess_indicator` assembly stopping the truncated martingales at
these exit times.

## 2026-06-28 — corpus 299 — Itô's lemma as a process (semimartingale decomposition)

**Scope**: `Probability/Brownian/Ito/ItoFormulaProcess.lean` (new — `ito_formula_td_process`,
`exists_fullHorizon_extension`); the witness-exposure strengthening of
`ItoIntegralRiemannBridgeTD.itoIntegralCLM_of_bdd_cont_td`; the `_explicit` core +
thin wrapper refactor of `ItoFormulaTD.ito_formula_td_L2_bddDeriv`; the extraction of
`itoProcessCLM_terminal_eq` into `ItoIntegralProcessGeneral`. Entry `sc-ito-formula-td-process`
(`full`). Two-agent panel (coherence + architecture + first-principles; zero-slop + idiom +
clarity + beauty/inspired).

| lens | verdict |
| --- | --- |
| inspired math quality | PASS |
| Mathlib / Degenne coherence | PASS |
| zero slop | PASS |
| architectural ingenuity | PASS |
| first principles | PASS |
| idiomatic register | PASS |
| concept clarity | PASS |
| beautiful, elegant math | PASS |

**Blocking findings**: none.

**Checks that mattered**: the "no Markov property, no PDE" claim is literally true — the
import closure is `ItoFormulaTD` + `ItoIntegralProcessLocalMartingaleInfinite` only, no
Feynman–Kac/heat-kernel/Markov module is reachable; the stochastic term is built analytically
through the Riemann↔CLM bridge, the continuity/local-martingale structure through the existing
`[0,∞)` tower (Degenne maximal inequality + Borel–Cantelli), *not* a semigroup. The crux
`M_t =ᵐ itoProcessL2Inf t F` is genuinely derived (terminal-explicit at horizon `t` →
witness restriction `restrictToBand t F = gfxₜ` → horizon consistency), nothing circular. The
witness-exposure is a **one-conjunct** strengthening returning the bridge's already-built `toLp`
witness (`MemLp.coeFn_toLp _`), not a second copy of the bridge — the minimality is the tell of
the right abstraction. Both the `_explicit`/wrapper split and the `itoProcessCLM_terminal_eq`
extraction are pure dedups (verified against the diffs: zero proof duplication; both have two real
consumers). The full `C^{1,2}`-with-bounds package is genuinely needed (forwarded to the terminal
formula's 2D Itô–Taylor remainder), not vestigial. Scope honest: bounded-derivative base, general
**adapted** coefficients named as the open frontier. Axioms-clean
(`[propext, Classical.choice, Quot.sound]`).

**Recorded actions**:
1. *(done in this commit)* cleared the panel's three cosmetic nits — dropped the unused
   `with hm`/`with hh` bindings on two `set`s, tightened the `exists_fullHorizon_extension`
   docstring (`restrictToBand T F =ᵐ g` is a stated consequence, not the returned conjunct),
   restored the trailing newline on `benchmarks/stochastic_calculus.json`.

## 2026-06-28 — corpus 298 — the Itô formula reaches a general (constant-coefficient) Itô process

**Scope.** New `Probability/Brownian/Ito/ItoFormulaItoProcess.lean` (`ito_formula_itoProcess`: the Itô formula
`f(X_T) − f(X₀) =ᵐ itoIntegralCLM gfx + ∫₀ᵀ (f'(X)·b + ½f''(X)·σ²) ds` for `X_t = X₀ + b·t + σ B_t`
and a general `C³` exponential-growth `f`); the coherence refactor lifting three `SmoothTrunc`
lemmas (`cut_eq_id_of_abs_le`, `cutD1_eq_one_of_abs_lt`, `phi'_eq_one_of_lt`) into
`ItoFormulaLocalized.lean` (with `cut_eventually_id` refactored to consume the first); and the
**re-derivation of `ito_formula_gbm` as the `f = S₀·exp` specialization** of the new general
theorem. Corpus entry `sc-ito-formula-ito-process` (`full`, axioms-clean
`[propext, Classical.choice, Quot.sound]`).

**Panel.** Two independent reviewers, eight lenses.

| lens | verdict |
|---|---|
| inspired math | PASS |
| Mathlib/Degenne coherence | PASS |
| zero slop | PASS |
| architectural ingenuity | PASS |
| first principles | PASS |
| idiomatic register | PASS |
| concept clarity | PASS |
| beautiful, elegant math | PASS |

**Blocking findings**: none. The panel verified the new theorem is a genuine generalization (not a
parallel rebuild) — it instantiates the shared `ito_formula_td_localized` exactly as GBM does, with
the *right new abstraction* (`hfbd` over an arbitrary exp-growth `h ∘ affine`, then `hbound` for the
coefficient), no dead `have`s (the GBM review's dead `hM0` is not repeated), the two-term `f_tt`
bound handled cleanly, and the constant-coefficient scope stated honestly (adapted coefficients named
as the open frontier). The refactor is behavior-preserving.

**Top recommendation, executed in-session.** The panel flagged one substantive coherence debt the new
theorem *created*: `ito_formula_gbm` was now a ~130-line near-clone of its own generalization. Per the
repo's anti-parallel-rebuild and cleanup-pass values, this was fixed before close — `ito_formula_gbm`
is re-derived as the `f = S₀·exp`, `X₀ = 0`, `b = m−σ²/2` specialization (`obtain` + `simp [zero_add]`
+ `ring`, ~15 lines), deleting ~130 lines of duplicated bound/derivative apparatus and establishing
the clean hierarchy `ItoFormulaLocalized → ItoFormulaItoProcess → ItoFormulaGBM`.
`discountedGBM_eq_itoIntegral` still consumes `ito_formula_gbm` unchanged.

**Verdict: PASS.** Zero blocking findings; the one coherence debt is paid. corpus 298, axioms-clean.

## 2026-06-28 — corpus 297 — the Itô tower reaches pricing: GBM decomposed by the Itô integral

**Scope.** New proof content in `Probability/Brownian/Ito/ItoFormulaGBM.lean`: `ito_formula_gbm` (the GBM
Itô decomposition `Ŝ(T) − Ŝ(0) =ᵐ itoIntegralCLM gfx + ∫₀ᵀ m·Ŝ ds` via time-localization),
`discountedGBM_eq_itoIntegral` (the `m=0` pure-Itô-integral specialization), and the plateau-slope
lemma `SmoothTrunc.phi'_eq_one_of_lt`. Corpus entries `sc-ito-formula-gbm`, `sc-discounted-gbm-ito`
(both `full`, axioms-clean `[propext, Classical.choice, Quot.sound]`).

**Panel.** Two independent reviewers, four lenses each.

| lens | verdict |
|---|---|
| inspired math | PASS |
| Mathlib/Degenne coherence | PASS |
| zero slop | PASS (after fix) |
| architectural ingenuity | PASS |
| first principles | PASS |
| idiomatic register | PASS |
| concept clarity | PASS |
| beautiful, elegant math | PASS |

**Blocking findings**: one, **fixed before this verdict** — a dead `have hM0 : 0 ≤ S.M₀` (never
referenced; the value bound `hDbd` needs only `abs_nonneg`/`cut_bdd`) was deleted. Also applied a
clean non-blocking dedup: the GBM-value joint continuity, copy-pasted across the three partial
continuity arguments, is now factored into a single `hScont` (each partial is `(const)·Ŝ`).

**Checks that mattered.** (1) This is the **first pricing-ward consumer of the analytic Itô
tower** — closing the standing two-tower disconnect on the Itô side: GBM is now decomposed by the
*genuine* `itoIntegralCLM`, not the algebraic `ItoLemma`/`PDEFromIto` tower or the Wald
exponential. (2) The route is the *classic* one and the right idea, not a hack: the GBM value is
`t`-exponential (`exp(a·t)`, `a=m−σ²/2`), which fails the localized formula's `t`-uniform
exp-in-`x` growth, so the formula is applied to the **time-localized** exponent
`S₀ exp(a·φₙ(t)+σx)` (`φₙ=cut`, `n=⌈T⌉₊`) — identity on `[0,T]`, globally bounded off it — and the
cutoff is *invisible in the statement*, eliminated at `T`, `0`, and a.e. `s≤T` by
`hcut_id`/`hcutD1_one`. (3) The `m·Ŝ` drift is *derived*: on `[0,T]` `φₙ=id`, `φₙ'=1`, so the
localization drift `(m−σ²/2)·Ŝ` plus the Itô correction `½σ²·Ŝ` collapse to `m·Ŝ` by `ring`; the
`m=0` corollary shows the cancellation that makes the discounted increment a pure Itô integral.
(4) Coherence: every derivative is a real `HasDerivAt` combinator, every bound a `cutDi_bdd`, every
continuity a `continuous_cut(D1)` — nothing reproved; the only new fact, `phi'_eq_one_of_lt`, is
the minimal honest addition (`at_zero₁` gives unit slope only at `0`; the plateau needs it on all
`|y|<1`, from `id_near` + `HasDerivAt.unique`). The `hbound`/`hDbd`/`hlinx` helpers factor the
common "coef ≤ Cs, ×Ŝ ⇒ ≤ C·exp" / value-bound / clean-`x`-derivative patterns at the right
register.

**Recorded follow-up (non-blocking).** Both reviewers noted `hcut_id`/`hcutD1_one` duplicate the
core of `SmoothTrunc.cut_eventually_id`; extracting them as `SmoothTrunc.cut_eq_id_of_abs_le` /
`cutD1_eq_one_of_abs_lt` in `ItoFormulaLocalized.lean` (and relocating `phi'_eq_one_of_lt` beside
the other `SmoothTrunc` lemmas) would dedup the shared `rw [cut, id_near]; field_simp`. Deferred to
avoid a full rebuild of the localized file and its dependents for a cosmetic coherence gain.

**Verdict: PASS.** Zero blocking findings outstanding; corpus 297, axioms-clean.

## 2026-06-28 — working tree (uncommitted) — corpus 295 — localized (exponential-growth) time-dependent Itô formula: the rung-3 unlock to GBM

**Scope.** New proof content in `Probability/Brownian/Ito/ItoFormulaLocalized.lean` (`SmoothTrunc`,
`abs_le_of_expGrowth_deriv`, `fCut`/`cutoff_bddDeriv`, `pathIntegral_expGrowth_memLp`,
`boundary_tendsto_L2`, `drift_tendsto_L2`, headline `ito_formula_td_localized`),
`Probability/Brownian/BrownianExpMoment.lean` (Brownian marginal exponential moments), and the
strict generalization+exposure of `WeightedQuadraticVariation.tendsto_riemann_continuous`
(global → local `[0,T]` bound) and `measurable_pathIntegral` (drop the uniform bound). Corpus
entry `sc-ito-formula-localized` (`full`, axioms-clean `[propext, Classical.choice, Quot.sound]`).

**Panel.** Two independent reviewers, four lenses each.

| lens | verdict |
|---|---|
| inspired math | PASS |
| Mathlib/Degenne coherence | PASS |
| zero slop | PASS-WITH-NOTES |
| architectural ingenuity | PASS |
| first principles | PASS |
| idiomatic register | PASS |
| concept clarity | PASS |
| beautiful, elegant math | PASS-WITH-NOTES |

**Blocking findings**: none.

**Checks that mattered.** (1) The localization recovers the limit integrand by the Itô
**isometry** (two-way: forward to bound `aₙ`, backward to make `(gfxₙ)` Cauchy) +
completeness + CLM continuity — never an explicit trim-L² realization of `s ↦ f_x(s,B_s)`;
the elegant route. (2) `pathIntegral_expGrowth_memLp` gets its L² bound by Fatou over
left-endpoint Riemann sums + discrete Cauchy–Schwarz × the per-marginal exponential moment —
**no Tonelli, no joint measurability** — which is strictly more than `memLp_pathIntegral_process`
and the honest way to avoid the Carathéodory wall the rest of the tower carefully sidesteps.
(3) The result is *derived*, not assumed: `boundary_tendsto_L2`/`drift_tendsto_L2` target the
**true** `f` (boundary `f(T,B_T)−f(0,B_0)`, drift `f_t+½f_xx`), and the conclusion is the
genuine Itô identity. (4) The single extra cost vs the bounded engine — joint continuity of
`f_t` — is disclosed honestly in the file/headline/corpus docs: the per-variable `HasDerivAt`
hyps give only *separate* differentiability, and exp-growth (unlike a global derivative bound,
which feeds `continuous_uncurry_of_bdd_partials`) does not supply joint continuity. (5)
Consumes the right Mathlib/Degenne machinery throughout (`ContDiffBump` antiderivative,
Gaussian MGF, `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`,
`Finset.sum_mul_sq_le_sq_mul_sq`, `lintegral_liminf_le`, the existing `itoIntegralCLM_norm`
isometry and `tendsto_norm_toLp_sub'` bridge); the WQV change is backward-compatible (the
in-file callers still compile) and genuinely needed by the new lemma.

**Recorded actions.**
1. *(done in this review)* removed dead code the panel found — an unused `have h1` (drift
   integrand bound, `nlinarith` re-derives it) and two unused `hM1 : 0 ≤ S.M₁` (only `M₁²`,
   structurally nonneg, is ever used).
2. *(done in this review)* replaced two trivial-monotonicity `nlinarith`s in `cutD2_bdd`/
   `cutD3_bdd` with the named `le_mul_of_one_le_right`; fixed two deprecated
   `integrable_finset_sum`/`integral_finset_sum` → `…finsetSum`.
3. *(nit, accepted)* `SmoothTrunc.cont₁/cont₂` are derivable from the `hasDeriv` fields; kept
   as a convenience (consumed in four places). `pathIntegral_expGrowth_memLp`'s `0 ≤ K`
   precondition is unused by the proof (K² absorbs the sign) but kept as honest API for the
   bound constant.
4. *(nit, open)* the "reaches GBM/Black–Scholes" applicability claim has no consumer wiring it
   to a pricing module yet — tracked on the roadmap open frontier (the Itô formula against an
   Itô process `∫ f'(X) dX`).



The first time the deep analytic Itô tower feeds a pricing module at the
*integral-law* level (not the drift-algebra level). Two new files:
`MathFin/Probability/Brownian/Wiener/WienerIntegralGaussian.lean` proves the distributional
fact the isometry construction left open — a deterministic-integrand Wiener
integral is Gaussian, `μ.map (wienerIntegralLp B hB T f) = gaussianReal 0 ‖f‖²`
(`wienerIntegralLp_map_eq_gaussianReal`) — by the characteristic-function
route: simple-process Gaussianity (`IsGaussianProcess.of_isGaussianProcess` on
the scaled-increment family + `HasGaussianLaw.map_eq_gaussianReal`, mean 0 from
`IsPreBrownianReal.integral_eval`, variance the Itô isometry
`wiener_assembly_isometry`), lifted to all `L²` by a `|t|`-Lipschitz
characteristic-function bound (`Real.norm_exp_I_mul_ofReal_sub_one_le` + an
`L¹ ≤ L²` estimate on the probability space) feeding `DenseRange.induction_on`,
then `Measure.ext_of_charFun`. Its consumer
`MathFin/Models/Rates/VasicekSDEGaussian.lean` (`vasicekShortRate_hasLaw_gaussian`)
makes the Vasicek SDE terminal law a *theorem*:
`r_T = mean + σ ∫₀ᵀ e^{−κ(T−s)} dB_s ~ N(vasicekSDEMean, σ²(1−e^{−2κT})/(2κ))` —
variance pinned by the FTC integral `∫₀ᵀ e^{−2κ(T−s)} ds` (`vasicekKernel_integral_sq`,
antiderivative `e^{−2κ(T−s)}/(2κ)`), affine transport via
`gaussianReal_const_mul`/`gaussianReal_const_add`. Retires `VasicekSDE.lean`'s
"stated, not derived". Corpus entries `sc-wiener-integral-gaussian`,
`mf-vasicek-sde-terminal-gaussian` (both `full`); corpus 292 → 294, 257 → 259 full.
lake build 8821 jobs (0 errors, 0 sorries; only Degenne-package `sorry` + benign
unused-section-variable warnings); ledger 294/294 fresh; AxiomAudit +
AxiomAuditGen pin both headlines at `[propext, Classical.choice, Quot.sound]`.

Review panel (focused, the 8 lenses + a dedicated mathematical-honesty pass):
**PASS, no blocking findings.** Honesty pass confirmed: the FTC integral is the
claimed value; `κ > 0` (and the weaker `0 ≤ κ` / `κ ≠ 0` in the helpers) are
genuinely necessary, not vacuous; the charFun density argument is gap-free (no
`convert`/`simp` papering over a step); the scope claim (deterministic integrand)
matches what the theorem delivers. Coherence: consumes the upstream Gaussian /
charFun / affine-map API throughout, reproving nothing. The review's one
non-blocking note — a private `lpTwoNormSq` helper duplicating the (private)
`Lp_real_two_norm_sq` in `WienerIntegralL2.lean` — was **resolved**: the
foundational lemma was de-privatised and is now consumed directly, with the
duplicate deleted (no copy). Honest scope: the *deterministic*-integrand case;
the genuinely-random-integrand localized Itô formula remains the open frontier.

## 2026-06-27 — commit 913f969 — corpus 292 — the [0,∞) unbounded-horizon Itô integral as a continuous local martingale

The `[0,∞)` crown of the continuous-time Itô tower. New files
`MathFin/Probability/Brownian/Ito/ItoIntegralProcessL2Infinite.lean` (the `L²` process
`itoProcessL2Inf`, the `SimpleProcess` clamp `clampSP` + horizon consistency
`itoProcessL2Inf_eq_itoProcessCLM`) and
`MathFin/Probability/Brownian/Ito/ItoIntegralProcessLocalMartingaleInfinite.lean` (the per-horizon
gluing + the headline `exists_continuous_localMartingale_modification_infinite`); the
`[0,T]` follow-on (`…LocalMartingaleGeneral.lean`) strengthened to also expose per-horizon
`StronglyMeasurable[augFiltration]`. Corpus entry `sc-ito-infinite-local-martingale`
(`full`); `sc-ito-general-local-martingale` updated to the strengthened conclusion. lake
build 8819 jobs (0 warnings, 0 sorries); ledger 292/292 fresh; AxiomAudit pins the headline
at `[propext, Classical.choice, Quot.sound]`.

Three-agent panel (lenses split 1·2·8 / 3·6·7 / 4·5):

| lens | verdict |
|------|---------|
| inspired math quality | PASS |
| Mathlib / BrownianMotion coherence | PASS |
| zero slop | PASS |
| architectural ingenuity | PASS |
| first principles | PASS |
| idiomatic register | PASS |
| concept clarity | PASS (one note, fixed in this commit) |
| beautiful, elegant math | PASS |

**Blocking findings**: none.

**Checks that mattered**: the result is *not* a degenerate witness —
`itoProcessL2Inf t f = E[∫₀^∞ f dB | 𝓕_t]` is a genuine CLM composition and its martingale
property is the honest conditional-expectation tower (not assumed); the glued process is
`0` only off a co-null set (an honest a.e.-modification, not a cheat trivializing
continuity/martingale); the three conclusions (modification at *every* `t`,
everywhere-continuous on all of `ℝ≥0`, real `IsLocalMartingale`) are each derived, none
degenerate; no hidden hypotheses beyond `IsPreBrownianReal` + measurability + pathwise
continuity of `B`. The `clampSP` `SimpleProcess` truncation genuinely preserves
`𝓕(left-endpoint)`-measurability (drop intervals starting past `T`, clamp surviving right
endpoints — *not* both, which would break it); `clampSP_value_sum` factors the three
agreement statistics into one principled identity rather than triplicated case-work. The
key architectural win — horizon-independent integrand ⇒ *global* martingale ⇒ no clamp in
step 4 (vs. the `min·T` clamp of the `[0,T]` follow-on) — is real and load-bearing. No
reproving of Mathlib/Degenne lemmas; `monoMeasureLp` is a clean upstream candidate (Mathlib
has `MemLp.mono_measure`, no packaged CLM), not wrapper-slop.

**Recorded actions**:
1. *(done in this commit)* the `[0,T]` theorem docstring now enumerates the new 4th
   conjunct `(iv) StronglyMeasurable[augFiltration i]` (panel concept-clarity note).
2. *(nit, accepted)* `isCadlag_of_continuous` is re-derived in the `[0,∞)` file because the
   `[0,T]` copy is `private`; a shared public helper is a fold-in for the next touch.
3. *(nit, open)* `monoMeasureLp` is a genuine Mathlib-upstream candidate; route it through
   the BM-upstream triage when that window opens.

## 2026-06-26 (IV) — the general-integrand Itô process as a continuous local martingale (the IsLocalMartingale follow-on) — corpus 291

New file `MathFin/Probability/Brownian/Ito/ItoIntegralProcessLocalMartingaleGeneral.lean`
(augmentation core + the assembly) + corpus entry `sc-ito-general-local-martingale`
(`full`). Upgrades the gate (III) to Degenne's local-martingale interface:
`exists_continuous_localMartingale_modification` — an everywhere-continuous process
`X` that is a modification of `itoProcessCLM T t φ` for `t ≤ T`, has continuous paths
for **every** `ω`, and is a genuine `IsLocalMartingale` for the **null-augmented**
Brownian filtration `𝓕ᴮ ⊔ 𝓝`. Degenne's `Martingale.IsLocalMartingale` needs paths
càdlàg for every `ω`, forcing the everywhere-continuous representative; on a null set it
can only be repaired while staying adapted if the filtration carries the null sets —
hence the augmentation, whose cond-expectation invariance (`condExp_sup_nulls`) transfers
the L² martingale property to the repaired process.

**Panel**: three independent agents — (math correctness + first principles
[adversarial]), (Mathlib/Degenne coherence + zero slop + idiomatic register),
(skeptic: honest scope + concept clarity + no-overclaim).

| lens | verdict |
|---|---|
| inspired math quality | PASS |
| Mathlib/BrownianMotion coherence | PASS (blocking finding fixed in this commit) |
| zero slop | PASS |
| architectural ingenuity | PASS |
| first principles | PASS |
| idiomatic register | PASS |
| concept clarity | PASS (notes fixed in this commit) |
| beautiful, elegant math | PASS |

**Blocking findings**: one, **fixed in this commit**. The coherence reviewer caught that
`exists_ae_eq_of_sup_nulls` hand-rolled a `MeasurableSpace M` (sets `=ᵐ` an `m₁`-set) that
**is** Mathlib's `eventuallyMeasurableSpace m₁ (ae μ)` — an anti-wrapper reproof of a named
Mathlib construction. Rewritten to consume `eventuallyMeasurableSpace` +
`le_eventuallyMeasurableSpace` directly (the theorem statement, genuinely new, is unchanged);
`condExp_sup_nulls` and the null-augmented filtration were confirmed genuinely absent upstream
(no Mathlib/Degenne "completed filtration" constructor; BM has only the `IsComplete` predicate).

**Notes addressed** (non-blocking, fixed): the "usual conditions" phrasing overclaimed (the
construction adds the **completeness** half only — null sets — not right-continuity); reworded
across the module/`nullsAlg`/`augFiltration` docstrings + the two benchmark scopes. The theorem
docstring mis-cited `condExp_sup_nulls` for *adaptedness* (adaptedness comes from `G ∈ 𝓝`;
`condExp_sup_nulls` transfers the *martingale* property) — corrected, and the "[0,T]" framing
clarified (the martingale property holds **globally** on `ℝ≥0` via the `min · T` freeze; only
the modification clause is horizon-scoped). Scope "impossible" → "not achievable"; "consumes" →
"is built to consume".

**Checks that mattered**:
- **No mathematical hole** (full adversarial trace of all five concerns). The two cruxes
  (`exists_ae_eq_of_sup_nulls`, `condExp_sup_nulls`) are true and correctly proven; the
  `by_cases i ≤ T` martingale-identity transfer at clamped indices `min i T ≤ min j T` is valid
  in both branches (L² identity for `i ≤ T`; cond-exp of an already-`𝓕_i`-measurable terminal
  value for `T < i`); the `min · T` clamp genuinely yields a **global** martingale without
  needing values past `T` (the standard "freeze a `[0,T]` martingale" device, not degenerate).
- **The `IsLocalMartingale` is genuine, not vacuous**: it is obtained by first proving the
  strictly stronger `Martingale` (everywhere-continuous, frozen past `T`) and downgrading via
  `Martingale.IsLocalMartingale` (Degenne's `Locally.of_prop` with the constant `τ ≡ ⊤`). The
  result therefore *under*-claims relative to what is proved.
- **The null augmentation earns its keep** exactly at adaptedness: the good set `G = Nᶜ` is
  co-null but **not** `natFiltration`-measurable, so `𝓝` is what keeps the everywhere-continuous
  representative adapted (`stronglyMeasurable_of_tendsto` on the pointwise limit of
  `G.indicator`(simple integrals), each `natFiltration`-measurable, `G ∈ 𝓝`).
- **Axioms-clean** `[propext, Classical.choice, Quot.sound]` (AxiomAudit pin); `lake build`
  green (8817 jobs); ledger 291/291 fresh; pytest 19/19.

## 2026-06-26 (III) — continuous modification of the general-integrand Itô process (the gate) — corpus 290

New file `MathFin/Probability/Brownian/Ito/ItoIntegralProcessContinuousModification.lean`
(13 declarations) + corpus entry `sc-ito-general-continuous-modification`
(`full`). The first pathwise-regularity result for the **general** integrand:
`exists_continuous_modification_itoProcess` — the L²-valued process
`itoProcessCLM T t φ` has a pathwise-continuous modification on `[0,T]`
(modification a.e. at every `t ≤ T` + a.s. continuous paths). The
tower→pricing gate.

**Panel**: three independent agents — (coherence + idiomatic + slop),
(soundness [adversarial] + ingenuity + first principles), (skeptic: integrity
+ honesty + concept clarity).

| lens | verdict |
|---|---|
| inspired math quality | PASS |
| Mathlib/BrownianMotion coherence | PASS |
| zero slop | PASS |
| architectural ingenuity | PASS |
| first principles | PASS |
| idiomatic register | PASS |
| concept clarity | PASS (blocking finding fixed in this commit) |
| beautiful, elegant math | PASS |

**Blocking findings**: one, **fixed in this commit**. All three reviewers
independently flagged the **module docstring** (`:16-17`, `:27-28`) stating the
modification is "packaged as a continuous (hence local) martingale" and "is a
continuous L² martingale — hence an `IsLocalMartingale`" — content the file does
**not** prove (it delivers only the modification + pathwise continuity). The
gating benchmark `formalization_scope` was already honest (defers
`IsLocalMartingale`); only the in-file prose overstated. Reworded to describe the
continuous modification as the *input* the localized calculus will consume, with
the `IsLocalMartingale` packaging an explicit follow-on (it needs paths càdlàg for
every `ω`, hence an augmented filtration / "usual conditions" that `natFiltration`
does not carry — B3 sidesteps this only because the *simple* process is continuous
and adapted for every `ω`).

**Checks that mattered**:
- **No mathematical hole** (full adversarial trace). The constants are exact:
  per-term tail `μ(Aₙ) ≤ εₙ⁻¹·2·2⁻ⁿ = 2·(2/3)ⁿ` (summable), uniform tail
  `dist (fₙ) X ≤ (3/4)ⁿ/(1−3/4) = 4·(3/4)ⁿ` (the `dist_le_of_le_geometric_of_tendsto₀`
  output, no off-by-one). The **two-rate coupling** is the crux and is valid:
  Borel–Cantelli needs `Σ εₙ⁻¹·2⁻ⁿ < ∞`, uniform-Cauchy needs `Σ εₙ < ∞`; with
  `εₙ = (3/4)ⁿ ∈ (½,1)ⁿ` both converge. Index shifts (`summable_nat_add_iff N`,
  `tendsto_add_atTop_nat n`, `hN (k+n)` justified by `N≤n≤k+n`) carry no off-by-one.
- **Coherence**: nothing upstream reproved. Degenne's `maximal_ineq_norm` is
  applied **directly in continuous time** (right-continuity from B3) — better than
  the spec's planned continuous-sup→countable-sup reduction. Non-redundant *and
  stronger*: Degenne's general càdlàg modification (`exists_modification_isCadlag`)
  is `sorry`-backed; the L²+Doob route yields a genuinely **continuous** version.
- **Integrity**: `sorry`-free, axiom-clean. `AxiomAudit.lean` pins
  `itoContinuousMod_modification` / `_continuousOn` / `exists_continuous_modification_itoProcess`
  to exactly `[propext, Classical.choice, Quot.sound]`; the whole 13-lemma chain feeds
  the capstone, so the clean print certifies the chain (including the consumed
  `maximal_ineq_norm`). The `full` claim is honest: the headline is the genuine
  "continuous modification exists" statement (both clauses about the same `X`,
  non-vacuous comparison target), faithfully 1:1 re-exported; the benchmark scope
  correctly discloses the `[0,T]` horizon and defers `[0,∞)` / localized-Itô /
  `IsLocalMartingale`.
- **Elegance win (recorded)**: the implementation uses weak-(1,1) + `L¹ ≤ L²` (one
  monotonicity step, never squares the L² norm) where the spec proposed weak-(2,2)
  with `εₙ = 2^{-n/2}`. Cleaner first-principles math; keep it.

**Recorded actions**:
1. *(done this commit)* docstring honesty fix — the blocking finding above.
2. *(done this commit)* idiom: `field_simp` → explicit `inv_mul_cancel₀ hε.ne'`
   for `ε⁻¹·(ε·x) = x`; `nlinarith [pow_nonneg …]` → `linarith [pow_nonneg …]` (the
   goal `a + a·2⁻¹ ≤ 2a` is linear in the atom `a = (2⁻¹)ⁿ`).
3. *(done this commit)* `omit hB in` on the `itoContinuousMod` def, making its
   non-dependence on the pre-Brownian property explicit (matches the file's `omit`
   discipline; `include` did not force `hB` into the def, but the marker is honest).
4. *(nit, open)* minor duplication: the `Iic T = Icc 0 T` conversion (×2) and the
   `(V−W).val = V.val − W.val := rfl` + `itoSimpleProcess_sub` point-linearity
   (×2). Fold into helpers on next touch; consider relocating `itoSimpleProcess_sub`
   beside `_add`/`_neg` in the B1a module for reuse.
5. *(deferred, scoped)* the `IsLocalMartingale` framing needs augmented-filtration
   ("usual conditions") infrastructure that `natFiltration` lacks — a separate
   deliverable, honestly disclosed in the benchmark scope and the module docstring.

## 2026-06-26 (II) — d-asset one-period FTAP: reduced_core → FULL — corpus 289

**Scope**: dropping the non-redundancy hypothesis from the **d-asset** one-period FTAP, this
session. `Pricing/FTAP/FTAPOnePeriodVector.lean` was generalised from
`Y : Ω → EuclideanSpace ℝ (Fin d)` to a discounted return valued in any **finite-dimensional**
real inner-product space `F` (the `ℝᵈ` market is the instance `F = EuclideanSpace ℝ (Fin d)`),
and the coercivity/minimiser machinery was rebuilt around the **gains kernel**
`N = gainsKernel = {θ : ⟪θ,Y⟫ = 0 a.e.}`: the softplus potential is constant along `N` and
coercive on `Nᗮ`, so it is minimised over `Nᗮ` and — being `N`-translation-invariant — a
minimiser there is **automatically global** over all of `F`. This discharges the old `hndg`
assumption entirely; the first-order-condition lemma and the whole Esscher/`withDensity` EMM
block are reused verbatim. The corpus entry `mf-ftap-one-period-vector` is now **`full`**
(254 full + 18 wrappers = 272/289 delivery-ready, 17 reduced cores). Library green
(`lake build` 8814 jobs), axioms-clean (`[propext, Classical.choice, Quot.sound]`), ledger
289/289 fresh, pytest 19/19, zero warnings/sorries.

| lens | verdict |
| --- | --- |
| inspired math quality | PASS |
| Mathlib/BrownianMotion coherence | PASS |
| zero slop | PASS |
| architectural ingenuity | PASS |
| first principles | PASS |
| idiomatic register | PASS |
| concept clarity | PASS (after fix) |
| beautiful, elegant math | PASS |

**Panel**: three independent review agents, lenses grouped (1+4+5+8 / 2+3+6 / clarity+faithfulness),
reading the module, the corpus entry, and `coverage.md` read-only against the pinned Mathlib (no Lean
run — the daemon held the local Lean slot). Initial outcome **2 PASS + 1 BLOCK**.

**Honesty — the "full" claim, verified clean**: the headline `ftap_one_period_vector` carries
**only** `Measurable Y` — no integrability, no boundedness, no non-redundancy. `NoArbitrage` is the
genuine textbook NA; `IsEMM` carries true equivalence (`Q ≪ P` **and** `P ≪ Q`), `Integrable Y Q`,
and `∫ Y ∂Q = 0`. The redundant-everything case (`Nᗮ = ⊥ ⟺ Y =ᵐ 0`) is handled explicitly
(`Q = P`); redundant directions are absorbed by the `Nᗮ`-minimisation + `N ⊔ Nᗮ = ⊤` decomposition,
with `N ⊓ Nᗮ = ⊥` (via `inner_right_of_mem_orthogonal`) keeping the `Nᗮ`-coercivity honest.
`FiniteDimensional F` is the d-asset model itself (Föllmer–Schied 1.6), not a narrowing. The panel
confirmed no hidden hypothesis sneaks the restriction back in.

**Coherence / ingenuity**: no reproved lemma — the orthogonal-complement API (`isCompl_orthogonal`,
`sup_orthogonal_of_hasOrthogonalProjection`, `inner_right_of_mem_orthogonal`,
`closed_of_finiteDimensional`, `orthogonal_orthogonal`, `bot_orthogonal_eq_top`), extreme-value,
Fermat, and differentiation-under-the-integral are all consumed upstream. Generalising to abstract
`F` is the **minimal-interface** move (the proof uses only the inner product + finite-dimensionality,
never a coordinate basis), making `ℝᵈ` and even the scalar `ℝ` free instances; the verbatim reuse of
the FOC + `withDensity` block is good factoring.

**Blocking finding (remediated before this verdict)**: the corpus entry's **metadata** prose (`name`
"…Non-Redundant", `description`, and especially `formalization_scope` "…NARROWER… assumes the market
is NON-REDUNDANT… the redundant-asset generalisation… remain out of scope") still described the
pre-upgrade reduced core, flatly contradicting the `full` status flipped one field above — a
restriction-in-disguise surfaced in metadata, exactly what the values gate exists to catch. Plus
`coverage.md` listed the now-closed d-asset case as an open follow-on. All synced to the full theorem.

**Recorded actions**:
1. *(done this verdict)* Corpus `name` / `description` / `formalization_scope` for
   `mf-ftap-one-period-vector` rewritten to the full statement; `coverage.md` live-status +
   open-follow-ons line corrected (only the general-Ω multi-period DMW remains open).
2. *(done this verdict)* `set F`/`F'` in `hasDerivAt_potential_dir` renamed to `Φ`/`Φ'` (they
   shadowed the market type `F`); two unused `set N := … with hN` binders dropped; the scalar sibling
   `FTAPOnePeriod.lean`'s `## Scope` (which still called the d-asset case open) repointed at the
   now-complete `ftap_one_period_vector`.
3. *(done — follow-up commit)* The `isEquivProbMeasure_withDensity` cross-file dedup is landed: new
   shared module `Probability/Martingales/EquivMeasure.lean` (a measurable, strictly-positive, normalised density
   → equivalent probability measure: `IsProbabilityMeasure` ∧ `Q ≪ P` ∧ `P ≪ Q`), consumed at all
   **four** sites (the two `FTAPOnePeriodVector` densities + the two scalar `FTAPOnePeriod` densities),
   each `obtain ⟨…⟩ := isEquivProbMeasure_withDensity P … ; rw [← h…def] at …`. Term-preserving
   extraction, net −~40 lines of duplicated ritual; the helper bundles four Mathlib lemmas consumed
   four times (a real abstraction, not a thin wrapper — zero-slop / coherence). lake build 8815 jobs,
   ledger 289/289 fresh, pytest 19/19, axiom-clean.
4. *(noted, kept)* "Esscher" stays the project's chosen label for the softplus/logistic construction
   (the density is the bounded logistic `σ`, not the raw exponential tilt); the body shows `σ`
   explicitly, so no reader is misled.

**The actual crown still open**: the general-Ω **multi-period** DMW (L⁰-cone closedness + measurable
selection), unchanged by this rung.

## 2026-06-26 — commit bc9a258 — corpus 289

**Scope**: the **d-asset** one-period FTAP (Föllmer–Schied Thm 1.6, non-redundant
markets), this session. New proof content: `Pricing/FTAP/FTAPOnePeriodVector.lean`
(~580 lines) — the vector model (`NoArbitrage`, `IsEMM` over `EuclideanSpace ℝ (Fin d)`),
the forward direction, the **softplus potential** `f(θ)=∫ log(1+exp⟪θ,Y⟫)` with its
logistic derivative, differentiation under the integral (`hasDerivAt_potential_dir`),
coercivity (`exists_pos_lower_bound`), the global minimiser (`exists_global_min_potential`),
the first-order condition (`integral_logistic_smul_eq_zero`), the integrable Esscher-EMM
core, the bounded-density reduction, and the biconditional `ftap_one_period_vector`; one
`reduced_core` corpus entry (`mf-ftap-one-period-vector`). Library green (`lake build`
8814 jobs), axioms-clean (`[propext, Classical.choice, Quot.sound]`), ledger 289/289 fresh,
pytest 19/19.

| lens | verdict |
| --- | --- |
| inspired math quality | PASS |
| Mathlib/BrownianMotion coherence | PASS |
| zero slop | PASS |
| architectural ingenuity | PASS |
| first principles | PASS |
| idiomatic register | PASS |
| concept clarity | PASS |
| beautiful, elegant math | PASS |

**Panel**: three independent review agents, lenses grouped (1+2+8 / 3+4+5 / 6+7), reading
`FTAPOnePeriodVector.lean` read-only against the pinned Mathlib (no Lean run — the daemon
held the local Lean slot).

**Honesty — the headline checks, verified clean**: the backward direction **constructs**
the EMM, never posits it. The Esscher density `z = σ⟪θ₀,Y⟫` is the first-order condition of
a genuine optimisation: the softplus potential is convex and finite on all of `ℝᵈ` (the
`log(1+exp)` tempering avoids the exponential-moment restriction of the classical Esscher
tilt while keeping `σ ∈ (0,1)` for a uniform `L¹` domination), coercivity comes from the
**attained** unit-sphere minimum of `g(θ)=∫⟪θ,Y⟫⁺` (genuinely needing both no-arbitrage —
applied to `−θ` — and non-redundancy), the minimiser exists by compactness, and its FOC
`∫ Y·σ⟪θ₀,Y⟫ = 0` is real differentiation under the integral
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le` + `IsLocalMin.hasDerivAt_eq_zero`,
scalarised per direction then assembled via `inner_self_eq_zero` — strictly less machinery
than a Fréchet-derivative route). Nothing is a definitional `rfl`. Non-redundancy enters
**only** the coercivity step (one `apply hndg`), is honestly the `reduced_core` narrowing,
and is named in the module `## Scope`, the theorem docstring, and the corpus scope.

**Coherence / ingenuity checks**: no reproved lemma — parametric differentiation, Fermat,
extreme-value, Lipschitz, inner/integral, and `withDensity` APIs are all consumed upstream.
`lipschitzWith_integral_inner` is a clean reusable abstraction ("averaging a 1-Lipschitz
function of `⟪θ,Y⟫` is `(∫‖Y‖)`-Lipschitz"), consumed for both the potential and the
positive-gain average so continuity falls out of Lipschitz for free. The integrable-core →
reduction → biconditional layering and the single `d = 0` empty-market split (at the first
point `Nonempty (Fin d)` is needed) are the right shape.

**Blocking findings**: none.

**Recorded actions**:
1. *(done this verdict)* Module `## Scope` now lists **non-redundant** among the
   restrictions and the **redundant** one-period d-asset case (quotient by the gains kernel)
   among the open follow-ups — the panel's one substantive clarity gap (the narrowing was
   stated everywhere except its dedicated Scope block).
2. *(done this verdict)* Intro wording sharpened: `z = σ⟪θ₀,Y⟫` is the unnormalised **weight**;
   its normalisation `z/E[z]` is the EMM density.
3. *(done this verdict)* Dead `with hz` binder dropped (the unused-variable linter does not
   flag `set … with`).
4. *(considered, deferred)* The "equivalent probability measure from a strictly-positive
   normalised density" block (`IsProbabilityMeasure` + `Q≪P` + `P≪Q` via `withDensity`)
   recurs ~3× across this file and the scalar `FTAPOnePeriod.lean`. Both panellists flagged a
   shared `isEquivProbMeasure_withDensity` helper. It is a **cross-file** dedup of ritual (the
   densities — logistic Esscher vs `(1+‖Y‖)⁻¹` tempering — differ), judged a non-blocking
   cleanup-pass opportunity; deferred to a dedicated cross-file pass so the two FTAP files
   move together.
5. *(noted, kept)* Three `classical` (lines 278/393/471) read defensively; standard idiom,
   removability unconfirmed without a compile. Kept.

## 2026-06-25 — commit a5197ee — corpus 288

**Scope**: the general-Ω one-period Fundamental Theorem of Asset Pricing
(Föllmer–Schied Thm 1.55 / one-period Dalang–Morton–Willinger), shipped this session.
New proof content: `Pricing/FTAP/FTAPOnePeriod.lean` — the scalar L⁰ model
(`NoArbitrage`, `IsEMM` with mutual absolute continuity), the forward direction
`noArbitrage_of_isEMM`, the balancing-density core `exists_isEMM_of_pos_tails`
(EMM `Q = P.withDensity (λ·𝟙_{Y≥0} + μ·𝟙_{Y<0})`, weights solved so `Y` is fair), the
scalar no-arbitrage dichotomy + integrable backward `exists_isEMM_of_noArbitrage_integrable`,
the integrability-dropping reduction `exists_isEMM_of_noArbitrage` (equivalent
`P̃ = P.withDensity (1+|Y|)⁻¹/κ`), and the biconditional
`ftap_one_period : NoArbitrage ↔ ∃ EMM`; one `full` corpus entry
(`mf-ftap-one-period-general`). Library green (`lake build` 8813 jobs), axioms-clean
(`[propext, Classical.choice, Quot.sound]`), ledger 288/288 fresh, pytest 19/19.

| lens | verdict |
| --- | --- |
| inspired math quality | PASS |
| Mathlib/BrownianMotion coherence | PASS |
| zero slop | PASS |
| architectural ingenuity | PASS |
| first principles | PASS |
| idiomatic register | PASS |
| concept clarity | PASS |
| beautiful, elegant math | PASS |

**Panel**: three independent review agents, lenses grouped (1+2+8 / 3+4+5 / 6+7),
reading `FTAPOnePeriod.lean` read-only against the pinned Mathlib (no Lean run — the
daemon held the local Lean slot).

**Honesty — the headline checks, verified clean**: the backward direction genuinely
**constructs** the EMM, never posits it. `exists_isEMM_of_pos_tails` builds
`Q = P.withDensity (ofReal Z)` with `Z = λ·𝟙_{Y≥0} + μ·𝟙_{Y<0}`, the weights **solved**
from the fairness + normalisation 2×2 system (`D = −c·P(s) + a·P(sᶜ)`, `λ = −c/D`,
`μ = a/D`), with `D > 0` proved by a genuine case-split on `P(s)=0`; `∫Z=1` and `∫Z·Y=0`
are then *derived* (`field_simp; ring` bottoming out in the chosen weights, not a
definitional `rfl` — the `test_values.py` rfl-tripwire does not fire). The scalar
dichotomy (`θ=±1` annihilates a one-signed `Y`) upgrades the weak tail inequalities to
strict via `integral_eq_zero_iff_of_nonneg_ae` on the restricted measure — real
measure-theoretic work. Mutual absolute continuity `Q ~ P` is established from the
strictly-positive density on **both** sides (`withDensity_absolutelyContinuous` / `…'`),
never assumed. Scope honest in module docstring + corpus `formalization_scope` +
`coverage.md`: one period, one scalar asset, arbitrary Ω; the general-Ω **multi-period**
DMW (measurable selection) and the d-asset case named as open.

**Coherence / ingenuity checks**: library consumption is clean — no reproved lemma. The
one bespoke helper `hsplit` (`∫ Z·g = λ·∫_s g + μ·∫_sᶜ g`) is the problem-specific
two-region decomposition over `integral_add_compl`, not a re-derivation of additivity.
The elementary Föllmer–Schied route (bounded-density reduction + scalar dichotomy +
balancing `withDensity`) is the inspired choice: it avoids Hahn–Banach / Kreps–Yan
precisely because the one-period scalar case makes the EMM *explicit* — the verified
contrast with the finite-Ω sibling `ftap_discrete`, which *does* route through
`exists_pos_dual_of_disjoint_stdSimplex`. The 5-theorem decomposition cuts at the right
joints: `exists_isEMM_of_pos_tails` is a reusable quantitative core knowing nothing of
no-arbitrage; integrability is dropped in a separate, conceptually-orthogonal reduction
rather than inlined.

**Blocking findings**: none.

**Recorded actions**:
1. *(done this verdict)* Dead `with hsdef` binders removed from both
   `exists_isEMM_of_pos_tails` and `exists_isEMM_of_noArbitrage_integrable`
   (`set s := … with hsdef` where `hsdef` was never referenced — a dead hypothesis, the
   panel's one concrete slop flag).
2. *(done this verdict)* Down-weight renamed `m → μ` (`lam`/`mu` for `λ`/`μ`) so the
   up/down symmetry the docstrings describe is literal in the source — flagged by two
   panellists (idiomatic register + elegant math).
3. *(considered, kept)* The two sign-asymmetric contrapositive tail blocks (`{Y≥0}`
   direct, `{Y<0}` via `−Y`) and the ~6-line `withDensity`-⇒-equivalent-probability
   boilerplate shared by the two existence theorems. Both panellists judged a `wlog` /
   shared `equivProbOfDensity` abstraction below the threshold where factoring pays (the
   sign-flip is genuine math; the boilerplate is over two differently-named densities at
   the only two sites). Kept; revisit if a third site appears.
4. *(nit, kept)* `exists_isEMM_of_noArbitrage`'s docstring states `κ = ∫ w ∈ (0,1]` while
   the proof establishes/uses only `0 < κ` (upper bound true but unused). Kept as honest
   exposition of the object — proving an unused `κ ≤ 1` would itself be slop.

## 2026-06-25 — commit 74e94b6 — corpus 287

**Scope**: the finite-Ω Fundamental Theorem of Asset Pricing (Harrison–Pliska /
finite Dalang–Morton–Willinger), shipped this session to public `main`. New proof
content: `Pricing/Duality/ConvexSeparation.lean` (the separating-dual kernel
`exists_pos_dual_of_disjoint_stdSimplex`); `Pricing/FTAP/FTAPMultiState.lean`
backward direction + biconditional `hasEMM_multi_iff_not_hasArbitrage`;
`Pricing/FTAP/FTAPDiscrete.lean` (the multi-period model `NoArbitrage`/`IsEMM`, both
directions, `ftap_discrete : NoArbitrage ↔ ∃ EMM`); two `full` corpus entries
(`mf-ftap-discrete-complete`, `mf-ftap-single-period-complete`). Also a build-env fix
(`7b15319`, warm REPL daemon on v4.31 — infra, not proof content). Library green,
axioms-clean, ledger 287/287 fresh, pytest 19/19.

| lens | verdict |
| --- | --- |
| inspired math quality | PASS |
| Mathlib/BrownianMotion coherence | PASS-WITH-NOTES |
| zero slop | PASS-WITH-NOTES |
| architectural ingenuity | PASS |
| first principles | PASS |
| idiomatic register | PASS |
| concept clarity | PASS-WITH-NOTES |
| beautiful, elegant math | PASS-WITH-NOTES |

**Panel**: four independent review agents, lenses paired (3+6 / 2+4 / 5+7 / 1+8),
reading the new files read-only (no Lean run — the daemon held the local Lean slot).

**Honesty — the headline checks, verified clean**: the backward direction genuinely
**constructs** the EMM from no-arbitrage (gains subspace disjoint from the simplex →
`geometric_hahn_banach_compact_closed` → strictly-positive dual → `PMF` measure → the
one-step martingale property via `ae_eq_condExp_of_forall_setIntegral_eq`) — `Q` is
built, never posited. `IsEMM.mart`'s one-step-up-to-`T` form is the **faithful**
finite-horizon object (`S` genuinely need not be a `Q`-martingale past `T`); it is
proved via the textbook set-integral condExp characterisation and consumed
substantively by the forward telescoping, so the biconditional is non-trivial both
ways. The full-support hypothesis `∀ ω, 0 < P {ω}` is standard finite-state hygiene
(makes `~P` ≡ full support and `ᵐ[P]` ≡ pointwise), not a trivialiser, and is not
droppable without a messier theorem. Scope stated honestly in three places (module
docstrings, corpus `formalization_scope`, `coverage.md`) — "finite case of DMW"; the
general-Ω multi-period crown (L⁰-closedness + measurable selection) is named as open.

**Coherence / ingenuity checks**: `martingaleTransform_add`/`_smul` are genuinely new
(Mathlib has only `martingalePart` linearity for the Doob decomposition — a different
object; no `martingaleTransform` upstream). The separating-dual kernel is consumed by
**both** the single-period multi-state and the multi-period scalar backward
directions — genuine reuse at the right altitude. The forward-direction overlap with
`FTAP.emm_implies_no_arbitrage` is **not** a missed factoring: the honest
finite-horizon one-step `IsEMM` is strictly weaker than the all-time `Martingale` the
abstract forward (and `martingaleTransform_isMartingale`) require, so no shared core
is extractable without weakening the theorem — the hand telescoping is forced and
correct. The global-separation architecture is decisively the elegant route for
finite Ω (vs per-atom backward induction + gluing).

**Blocking findings**: none.

**Recorded actions**:
1. *(done this verdict)* Stale public-doc claims corrected — all three **under**-stated
   the work after this session: `README.md` (FTAP line said "multi-state forward" →
   now multi-state biconditional + multi-period finite-Ω biconditional),
   `FTAPMultiState.lean` module header (said "forward direction / backward not attempted
   here" → "both directions"), `FTAPTwoState.lean` cross-ref (mis-cited
   `NoArbitrageDerivations` for the general forward → `FTAPMultiState`).
2. *(done this verdict)* The "full-support ⇒ null set empty" reasoning, written twice in
   `FTAPDiscrete.lean` (`gains_disjoint_stdSimplex` + `exists_isEMM_of_noArbitrage`),
   extracted to one `private lemma eq_empty_of_pos_singleton` consumed at both sites.
3. *(considered, kept)* `FTAPDiscrete.lean`'s file-wide
   `set_option linter.unusedSectionVars false` (the repo's only such suppression; house
   style is `omit … in`). Switching needs **five** `omit` clauses — the two algebraic
   lemmas, the span-induction, and `gains_disjoint`/`noArbitrage_of_isEMM` all use
   heterogeneous subsets of the rich shared `variable` context — noisier than one
   suppression. Kept with an explanatory comment; revisit if the file is split.
4. *(nit, open)* `ConvexSeparation.lean:84–101` hand-rolls "a linear functional equals
   the coordinate-sum of its standard-basis values" + a sign-flip `calc`; correct but
   ~12 lines more verbose than a `Pi.basisFun`/`Finset.sum_pi_single` collapse. Sharpen
   on next touch of the file.

## 2026-06-24 — commit 4e921c4 — corpus 285

**Scope**: the v4.31 toolchain bump + full-library port (branch
`bump-bm-mathlib-4.31`: ~36 MathFin files across the BrownianMotion `d6f23da`
+ Mathlib `v4.31.0` + toolchain `v4.31.0` co-bump) and the lint-cleanup commit
`4e921c4`. Mechanical drift-fixing — no new theorems, no benchmark entries added
(corpus unchanged at 285). Library green (8810 jobs), axiom-clean.

| lens | verdict |
| --- | --- |
| inspired math quality | PASS |
| Mathlib/BrownianMotion coherence | PASS |
| zero slop | PASS |
| architectural ingenuity | PASS |
| first principles | PASS |
| idiomatic register | PASS |
| concept clarity | PASS |
| beautiful, elegant math | PASS-WITH-NOTES |

**Panel**: three independent review agents, lenses split (2+3 / 4+5+6 / 1+7+8),
reading `git diff origin/main...HEAD -- MathFin/` read-only (no Lean run — the
ledger build held the one local Lean slot).

**Statement integrity (the port's #1 risk) — verified clean**: every changed
`theorem`/`lemma`/`def` signature is exactly one of (a) `IsPreBrownian` →
`IsPreBrownianReal` rename, (b) instance binder `[hB]` → explicit `(hB)` +
`include`/`omit hB in` (same hypothesis, v4.31-mandated since it is now a `Prop`),
or (c) a definitionally-equal reformulation (`max (t-s)(s-t)` ↔ `nndist ↑t ↑s`,
`B t - B s` ↔ `fun ω => B t ω - B s ω`). No hypothesis dropped, no conclusion
weakened, no measure/variance changed to a non-equal value. Deprecations migrated
1:1 to the non-deprecated upstream lemma (`measure_sdiff`, `FunLike.coe_*`,
`apply_sup'_eq_sup'_comp`, `zero_le`, unqualified CLM `*_apply`) — consumed, not
wrapped. The cleanup removed only provably-dead tactic arms + a no-op `change` +
unused simp args; no live step lost. Docstrings updated in lockstep (incl. the
`@[blueprint]` spine); exhaustive grep found zero surviving `IsPreBrownian` or
deprecated-name references in changed files.

**Blocking findings**: none.

**Benchmark corpus**: the ledger sweep surfaced that the port had been
library-only — 20 benchmark snippets (the inline re-exports in `benchmarks/*.json`)
still used the v4.30 API. All 20 were ported: explicit `(hB : IsPreBrownianReal …)`
threading with `hB` as the re-exported lemma's first argument, and the BM-API
renames (`IsPreBrownian.isMartingale`→`IsPreBrownianReal.isMartingale`,
`memHolder_mk`/`mk` now on `IsPreBrownianReal`). `bm-prop-5.1.2` was the one that
looked like a removed constructor (`IsGaussianProcess.isPreBrownian_of_covariance`)
but is in fact *absorbed into Mathlib* as `IsGaussianProcess.isPreBrownianReal_of_covariance`
(`Mathlib.Probability.BrownianMotion.Basic`) — same min-covariance characterization,
so it stays a faithful one-line library_wrapper. All **285** ledger entries now
re-verify fresh under the v4.31 pins (`lake env lean` per snippet); pytest 19/19.

**Recorded actions (non-blocking, next-session tidy)**:
1. *(nit)* `Probability/Brownian/Ito/ItoIntegralBrownian.lean:251` — `riemannFn` `def` sits under
   an active `include hB` with no `omit hB in`, so it carries a vacuous `hB` argument
   (harmless; build green). Inconsistent with the file's own `omit hB in` discipline;
   one-line fix deferred (it touches `riemannFn`'s callers, so out of scope for a
   mid-finalize edit on the memory-constrained box).
2. *(minor)* `Models/BlackScholes/StrikeGreeks.lean:136/141` — `hasDerivAt_bsV_K` declares
   two side conditions for `K·σ·√τ` (`≠ 0` and `0 <`); `field_simp` may not need both.
   No unused-variable warning fired (both are referenced), so it is at most a
   functional redundancy — confirm with a build which (if either) is droppable.
3. *(nit)* the `nndist ↑t ↑s = (t-s)` bridge is hand-inlined ~7× (QuadraticVariationL2,
   BrownianMartingale, ItoFormulaRemainder, WienerIntegral); orientations differ per
   site, but a shared helper would DRY it.
4. *(nit)* the `convert … <;> try rfl` / `<;> first | rfl | ring` module-instance-diamond
   closer idiom is marginally noisier than the pre-bump closers — the honest minimal
   response to the v4.31 elaborator (drives the lone PASS-WITH-NOTES on lens 8), not
   obfuscation. The `StrikeGreeks` rewrite to `congr_deriv` + named value lemmas is a
   net clarity gain.

**Verdict: PASS-WITH-NOTES** — a faithful mechanical port that preserves every
statement and improves coherence (current API) and one proof's legibility; the only
blemishes are cosmetic idiom noise and one vacuous-binder nit, none blocking.

## 2026-06-23 — commit 2e23025 — corpus 285

**Scope**: D1 — covariation of Itô integrals (the bilinear Itô isometry).
`Probability/Brownian/Ito/ItoIntegralCovariation.lean` + umbrella import, 4 AxiomAudit pins,
benchmark `sc-ito-covariation-bilinear-isometry` (full), roadmap/coverage notes.
The `[0,T]` Itô CLM is bundled as a `LinearIsometry` (`itoIsometry`);
polarization (`LinearIsometry.inner_map_map`) gives `⟪∫φ dB, ∫ψ dB⟫ = ⟪φ, ψ⟫`
(`inner_itoIntegralCLM`); `L2.inner_def` unfolds the μ-side to the expectation
form `𝔼[(∫φ dB)(∫ψ dB)] = ⟪φ, ψ⟫` (`covariation_itoIntegralCLM`); the diagonal
`φ = ψ` recovers the isometry (`variance_itoIntegralCLM`).

**Panel**: three agents — (Mathlib/Degenne coherence + idiomatic register + zero
slop), (concept clarity + first principles + honest scope), (inspired/beautiful
math + architectural ingenuity + AxiomAudit honesty floor).

| lens | verdict |
|---|---|
| inspired math quality | PASS |
| Mathlib/BrownianMotion coherence | PASS |
| zero slop | PASS |
| architectural ingenuity | PASS |
| first principles | PASS |
| idiomatic register | PASS |
| concept clarity | PASS |
| beautiful, elegant math | PASS |

**Blocking findings**: none.

**Checks that mattered**: the Mathlib lemmas (`LinearIsometry.inner_map_map`,
`L2.inner_def`, `RCLike.inner_apply`, `conj_trivial`, `real_inner_self_eq_norm_sq`,
`ContinuousLinearMap.coe_coe`) were each cross-checked against ledger-verified
sibling files that use them identically; nothing of B1's isometry is reproved
(the bilinear law is pure polarization of `itoIntegralCLM_norm`); the bundled
`LinearIsometry` is novel in the repo (no other `→ₗᵢ[` for the Itô integral) and
is the genuine reusable artifact, not a wrapper-to-inline; `mul_comm` in the
`simpa` is load-bearing, not masking a mismatch (sibling `ItoIntegralL2Dense`
confirms `⟪x,y⟫_ℝ` reduces second-argument-first under this pin); `[IsProbabilityMeasure μ]`
is genuinely required (the CLM needs it; `IsPreBrownian` does not imply it);
`full` status is correct (multi-step composition over a bundled definition, not a
one-line wrapper, not a definitional `rfl`); the RHS is honestly the inner product
`⟪φ, ψ⟫` (the `= ∫ φψ d(trim) = 𝔼∫₀ᵀ φψ ds` chain is a true explanatory gloss, not
a literal Lean claim); the `[0,∞)` analog is honestly deferred; the 4 AxiomAudit
pins are correct and complete at `[propext, Classical.choice, Quot.sound]` (no
`sorry`/`sorryAx`).

**Recorded actions**:
1. *(done in this commit)* docstring polish from panel nits — the predictable
   `trim` measure is described as a `.trim` (not `Measure.restrict`), and the
   `variance_` name is justified in-docstring (the Itô integral is centered, so
   its second moment is its variance).
2. *(open, next session)* **D2** — the general-integrand local martingale — is
   gated on a pathwise continuous-modification of the B1b integral (Doob
   L²-maximal inequality → a.s.-uniform limit of the simple approximants), a
   multi-session build; it is the load-bearing prerequisite for localizing the
   Itô formula (`ito_formula_td_L2_bddDeriv`, presently bounded-derivative only)
   to unbounded/GBM coefficients — the analytic-tower → pricing-tower bridge.
3. *(open)* the `[0,∞)` bilinear analog lands cheaply once a named
   full-trim-measure def is exposed in `ItoIntegralL2Dense.lean`.

## 2026-06-13 — commit 839dd06 — corpus 283

**Scope**: Summit B / B3 — the elementary Itô integral as a continuous local
martingale (the localization entry point). `MathFin/Probability/Brownian/Ito/ItoIntegralProcessLocalMartingale.lean`
(`itoSimpleProcess_pathContinuous`, `itoSimpleProcess_isLocalMartingale`), corpus
entry `sc-ito-simple-process-local-martingale`.

**Panel**: two agents — (A) slop / coherence / first-principles / idiom, with an
explicit no-sorry-dependency audit; (B) does-it-earn-its-place / continuity-hypothesis
honesty / scope honesty / stale docs.

**Findings & resolution**:
- **BLOCKER (honesty, stale docs)** — `docs/archive/roadmap-history.md` still read "Next: **B3**"
  as future work, and `docs/coverage.md`'s live-status block was stale (corpus
  280 / 263-ready, pre-B2). Both updated to record B2+B3 as delivered (corpus
  283 / 266-ready); `docs/blueprint.md` frontier note extended with the B3
  localization bridge.
- **MINOR (earns-its-place / clarity)** — the module docstring led with the
  "localization entry point" headline, foregrounding the (trivial) local-martingale
  weakening over the genuine new content. Reordered to lead with the **pathwise
  continuity** as the result and present the local martingale as its consequence
  and the upstream-coherence bridge.

**The earns-its-place judgment (both agents)**: the local-martingale statement is
mathematically a one-line weakening of B1a's true `L²` martingale
(`Martingale.IsLocalMartingale`). It clears the bar because the genuine content is
`itoSimpleProcess_pathContinuous` — the **first sample-path regularity result** in
a tower that was otherwise entirely `L²`/in-measure — and the local-martingale is
the honest, canonical framing that connects the integral to Degenne's localization
machinery (the gateway for SDE/Lévy/Girsanov). **Continuity-hypothesis honesty**:
PASS — taking `∀ ω, Continuous (B · ω)` as a hypothesis is the standard pathwise
setting (`IsPreBrownian` fixes only the finite-dim laws; a continuous version
exists by Kolmogorov–Chentsov), stated honestly in three places; consuming
Degenne's KC construction is infeasible for an arbitrary `IsPreBrownian B`.
**No-sorry audit**: PASS — `#print axioms` is `[propext, Classical.choice,
Quot.sound]`; the `isStable_submartingale` `sorry` in upstream `LocalMartingale.lean`
is provably off the `Martingale.IsLocalMartingale` proof path. **Coherence**: PASS —
pure consumption (B1a + `Martingale.IsLocalMartingale` + `itoSimpleProcess_apply`);
the private `isCadlag_of_continuous` is justified plumbing (no `Continuous → IsCadlag`
exists upstream; `IsCadlag` is Degenne-only). **Scope**: PASS — `full` justified,
no overclaim (simple integrands, continuity assumed).

**Verdict: PASS** (one stale-doc blocker + one docstring minor, both fixed). Build
8726 jobs green, axioms-clean; ledger 283/283 fresh; pytest 19.

## 2026-06-13 — commit 6bd9477 — corpus 282

**Scope**: Summit B / B2 — the unbounded-horizon `[0,∞)` Itô integral as a
continuous linear isometry. `MathFin/Probability/Brownian/Ito/ItoIntegralL2Dense.lean`
(`itoIntegralL2`, `itoIntegralL2_norm`), corpus entry
`sc-ito-infinite-horizon-isometry`, plus de-privatising
`ItoIntegralCLM.setIntegral_eq_zero_of_orthogonal_pred` for reuse. Closes the
σ-finite density gap recorded in `docs/archive/ito-integral-clm-deferred.md`.

**Panel**: three agents over the eight lenses (slop / idiom / clarity;
coherence / first-principles / architecture; inspired / elegant / honesty).

**Findings & resolution** (all fixed before this verdict):
- **BLOCKER (clarity/honesty)** — `ItoIntegralCLM.lean`'s module docstring still
  declared the unbounded-horizon CLM "left gated … not required by any
  downstream pricing module." Now false on both counts (it is built, and this
  file de-privatises a CLM lemma to serve it). Rewritten to point at
  `ItoIntegralL2Dense` and name the consumed bridges.
- **MINOR (slop/idiom)** — five implementation-detail helpers (`iocSP`,
  `uncurry_iocSP_eq`, `inner_simpleAssembly_iocSP`, `itoOrthRect`,
  `aezeroOfOrth`) leaked into the public namespace, against the repo convention
  (only the density theorem + CLM + isometry are public, as in
  `ItoIntegralCLM`/`WienerIntegralL2`). Marked `private`.
- **MINOR (clarity)** — module doc said B2 "removes the horizon bound from
  `itoIntegralCLM`"; it is a sibling CLM reusing that file's density
  machinery, not a direct extension. Reworded.
- **MINOR (honesty, stale docs)** — `docs/coverage.md`, `docs/blueprint.md`,
  `docs/archive/roadmap-history.md`, and the deferred-doc header still listed the
  infinite-horizon variant as open/future. All updated to record B2 as
  delivered; the deferred doc carries a `CLOSED 2026-06-13` stamp.

**Coherence / first principles / architecture** — PASS, unanimous. Pure
consumption of the finite-horizon layer (the `predictableRect` π-system reused
verbatim, T-independent) + Degenne `SimpleProcess` + Mathlib `extendOfNorm` /
`Lp.ae_eq_zero_of_forall_setIntegral_eq_zero`; nothing of the π-system or the
isometry is reproved. The σ-finite-exhaustion argument (per-frame `g =ᵐ 0` via
the finite-horizon lemma, then a null-cover patch over `{0}×univ`) is sound and
formally tight, and is the right architecture — reduce the σ-finite case to the
already-proven finite case rather than rebuild density from scratch (and it
sidesteps the upstream elementary-set π-system gap the deferred doc anticipated
needing). `full` status justified: a genuine theorem, axioms-clean, AxiomAudit-pinned.

**Verdict: PASS** (one blocker + minors, all fixed). Build 8725 jobs green,
axioms-clean; ledger 282/282 fresh; pytest 19.

## 2026-06-12 — commit 867d265 — corpus 281

**Scope**: the deferred per-`t` Itô isometry, now closed —
`MathFin/Probability/Brownian/Ito/ItoIntegralProcessIsometry.lean` (`itoProcessCLM_norm_sq`:
`‖(φ●B)_t‖² = ∫_{(0,t]×Ω} φ² d(trimMeasure T)` `= ∫₀ᵗ E[φ_s²] ds`, for every
predictable `φ ∈ L²([0,T])` and `t ≤ T`) — plus the de-privatisation of the generic
`lp_two_norm_sq` in `ItoIntegralL2` (reused, not copied) and 1 new `full` corpus entry
`sc-ito-general-time-isometry`. This is the refinement B1b openly deferred (the
band-over-trimmed-measure computation).

**Panel**: 3 independent agents — two splitting the eight lenses
(coherence/slop/idiomatic/first-principles; inspired/architecture/clarity/beauty), one
completeness/faithfulness critic (snippet ⊨ theorem, no circularity, AxiomAudit honesty,
de-dup). Read-only, no Lean.

**Per-lens verdicts — all PASS**:
1. *Inspired math* — the L²-energy law that makes the Itô integral an isometric
   embedding at every `t`, not only the terminal; the load-bearing fact behind
   quadratic-variation / hedging-error analysis in continuous time.
2. *Mathlib/Degenne coherence* — consumes B1a's `itoSimpleProcess_isometry_time`, the
   repo's `integral_rectTerm_mul` / `trimMeasure_eq_restrict` / `simpleAssemblyHorizon`, and
   Mathlib's `DenseRange.equalizer` / `integral_trim` / `eLpNorm_indicator_le`. The one
   hand-built object `truncCLM` is justified: Mathlib has only the *constant*-indicator
   `indicatorConstLp` and no `Lp→Lp` restriction CLM (confirmed by loogle search).
3. *Zero slop* — every helper load-bearing; stepping-stones `private`; the generic
   `lp_two_norm_sq` de-duplicated rather than copied (the very concern that triggered
   this round). [fix applied: `integral_rectTerm_mul_band` made `private`.]
4. *Architectural ingenuity* — reduce the per-`t` isometry to a band-restricted *simple*
   isometry, then transfer by density through `truncCLM`; reuses the SAME
   `simpleAssemblyHorizon` dense embedding, so the bridge to B1a is definitional.
5. *First principles* — no circularity (`truncCLM_norm_sq` assumes no isometry; the
   simple case is B1a + Fubini + the pure-ℝ overlap identity), and the statement is the
   genuine isometry — RHS a real integral against the predictable Lebesgue⊗μ measure, not
   `‖x‖²=‖x‖²` in disguise.
6. *Idiomatic register* — `mkContinuous` CLM, `DenseRange.equalizer` + `congrFun`,
   `filter_upwards … rw [show …]`, `omit … in` placement — all match the adjacent
   `ItoIntegralProcessGeneral` / CLM files.
7. *Concept clarity* — docstrings name the key identity and state honest scope. [fixes
   applied: the `truncCLM` docstring no longer flatly calls itself "the orthogonal
   projection" (only norm-`≤1` is formalised) and now states the *squared*-norm isometry;
   the `ItoIntegralProcessGeneral` module docstring updated from "deferred" to "proved in
   the companion module".]
8. *Beautiful, elegant math* — the reconciliation `band_overlap_real` (B1a's
   per-endpoint-`∧t` overlap form = the joint-overlap-`∩(0,t]` form, both measuring
   `(p.1,p.2]∩(q.1,q.2]∩(0,t]`) gets its own named lemma with the "why" in prose.

**Blocking findings**: none (3-agent consensus).

**Recorded actions**:
1. *(done this round)* de-privatised `ItoIntegralL2.lp_two_norm_sq` and deleted the
   temporary in-file copy — the generic `‖g‖² = ∫ g²` now has a single home and three
   consumers across two files.
2. *(done this round)* `integral_rectTerm_mul_band` → `private`; `truncCLM` docstring
   sharpened (orthogonal-projection qualification + squared-norm statement).
3. *(open, non-blocking)* `∫₀ᵗ E[φ_s²] ds` as an *explicit* Lean term (the Fubini split
   of the product integral) is described in prose but not formalised as a standalone
   corollary — a cheap future add if a consumer needs it.

Cold `lake build` 8724 jobs green, axioms-clean; ledger 281/281 fresh; router/values
pytest green.

## 2026-06-12 — commit 5f41a11 — corpus 280

**Scope**: this session's Summit B / B1b deliverable —
`MathFin/Probability/Brownian/Ito/ItoIntegralProcessGeneral.lean` (the **general-integrand**
Itô integral `(φ●B)_t = ∫₀ᵗ φ dB` for `φ ∈ L2Predictable[0,T]` as a continuous L²
martingale on `[0,T]`: `itoProcessCLM` via `extendOfNorm` along `simpleAssemblyHorizon`,
the definitional bridge to B1a, the key identity `(φ●B)_t = condExpL2 𝓕_t
(∫₀ᵀ φ dB)`, a.e.-adaptedness, the L² martingale property, the contraction
`‖(φ●B)_t‖ ≤ ‖φ‖`, the terminal isometry `‖(φ●B)_T‖ = ‖φ‖`, and L²-continuity) plus
its 3 new `full` corpus entries (`sc-ito-general-martingale` /
`-terminal-isometry` / `-l2-continuity`). The explicit per-t isometry
`E[(φ●B)_t²] = ∫₀ᵗ E[φ²] ds` is deliberately deferred (the band-over-trimmed-measure
computation) — openly flagged.

**Panel**: 3 independent agents, the eight lenses split among them, reading the new
file + its dependencies + the corpus prose (read-only, no Lean).

**Per-lens verdicts — all PASS**:
1. *Inspired math* — the L² Itô integral of a *general* predictable integrand as a
   continuous L² martingale; closes the density gap B1a left (simple integrands
   only). The load-bearing fact behind continuous-time pricing/hedging.
2. *Mathlib/Degenne coherence* — pure consumption: `condExpL2` +
   `MemLp.condExpL2_ae_eq_condExp`, `mem_lpMeas_iff_aestronglyMeasurable`,
   `condExp_condExp_of_le`, `DenseRange.equalizer`, `TendstoUniformly.continuous`,
   `eLpNorm_condExp_le`, plus B1a + `itoIntegralCLM`. The consumed surface was
   verified to exist upstream; nothing reproved.
3. *Zero slop* — every declaration load-bearing; the two helpers
   (`condExp_itoSimple_eq`, `itoIntegralCLM_simpleAssemblyHorizon`) earn their place
   (no upstream duplicate; each discharges a real `extendOfNorm_eq`/martingale
   obligation, not a thin wrapper).
4. *Architectural ingenuity* — `itoProcessCLM := itoProcessLM.extendOfNorm
   simpleAssemblyHorizon` reuses the exact recipe that builds `itoIntegralCLM`, making
   the bridge to B1a definitional (`rfl` after `extendOfNorm_eq`); the key identity
   collapses martingale/adaptedness/contraction/terminal-isometry into corollaries
   of ONE identity; the t-uniform contraction reused for
   continuity-via-`TendstoUniformly`. No simpler architecture found by the panel.
5. *First principles* — derived from B1a's martingale + the condExp tower + the
   terminal isometry + the real `simpleAssemblyHorizon_denseRange`; no hypothesis
   smuggles the conclusion (`hBmeas`, T-boundedness are honest side-conditions).
6. *Idiomatic register* — disciplined `simp only` (always an explicit lemma list),
   `calc`/`filter_upwards`, B1a-consistent naming (`_norm_le`, `_isMartingale`,
   `_eq_condExpL2`, `_l2_continuous`), no hammer/omega/native_decide.
7. *Concept clarity* — statements + per-theorem docstrings model-grade (after the
   blocking fix below).
8. *Beautiful/elegant math* — the key identity is the spine; the five properties
   read off as short corollaries; the `(μ := μ)` ascriptions are load-bearing
   (implicit-`variable` disambiguation), not noise.

**Blocking finding (fixed before this verdict)**:
- The file-level docstring (lines 16-17) overclaimed the **deferred** per-t
  isometry `E[(φ●B)_t²] = ∫₀ᵗ E[φ²] ds` as delivered, contradicting the file's own
  theorems (only the contraction + terminal isometry are proved) and the honest
  corpus prose. **Fixed** in 5f41a11: the header now states the contraction +
  terminal isometry and marks the per-t isometry as the deferred refinement — the
  `.lean` header brought back into sync with the (already-honest) corpus JSON.

**Recorded actions / non-blocking notes**:
1. *(nit, open)* `condExp_itoSimple_eq` overlaps in content with the inline
   `hT'eq`/`hcond` block inside `itoSimpleProcessLp_norm_le` (the same
   B1a-martingale-to-terminal fact, once as an inequality-feeder, once as a
   reusable `=ᵐ`). Defensible (distinct downstream shapes); a future tidy could
   route the bound through the extracted lemma. Cosmetic — next touch of the file.
2. *(scope, accepted)* the per-t isometry is the genuine remaining gap (the file
   proves the L²-energy law only as the one-sided contraction off the horizon,
   exact at the terminal); openly flagged in the header + all 3 corpus scopes. The
   band-over-trimmed-measure computation (a `restrict`∘`trim`∘`prod` rectTerm
   integral mirroring `simpleProcessL2_norm_sq`) is the B1b follow-up / B2.

## 2026-06-10 — commit c288861 — corpus 277

**Scope**: this session's B1a deliverable — `MathFin/Probability/Brownian/Ito/ItoIntegralProcessMartingale.lean`
(the elementary Itô integral as a *process*: adaptedness, the conditional martingale-difference,
the martingale property, the time-indexed isometry, L²-continuity) plus its 3 new `full` corpus
entries `sc-ito-simple-process-{martingale,isometry,l2-continuity}`. Machine gates green before the
panel (cold build 8709 jobs, pytest 19, ledger 277).
**Panel**: three independent agents — (zero slop + idiomatic register), (Mathlib/Degenne coherence
+ concept clarity), (the four judgment lenses: inspired / architecture / first principles / elegance).

| lens | panel verdict | after fixes |
|---|---|---|
| inspired math quality | PASS | PASS |
| Mathlib/BrownianMotion coherence | PASS-WITH-NOTES | PASS |
| zero slop | PASS-WITH-NOTES | PASS |
| architectural ingenuity | PASS | PASS |
| first principles | PASS | PASS |
| idiomatic register | PASS-WITH-NOTES | PASS |
| concept clarity | PASS-WITH-NOTES | PASS |
| beautiful, elegant math | PASS | PASS |

**Blocking findings**: none.

**The convergent finding (all three reviewers, non-blocking)**: `condExp_adapted_mul_increment` —
the conditional martingale-difference — was framed as "the crux" but `itoSimpleProcess_isMartingale`
does not call it (it applies the same set-integral characterisation directly per `𝓕_s`-set), leaving
the lemma as unconsumed, over-sold public surface. **Resolved by reframing, not refactoring**: the
direct set-integral martingale proof is cleaner than routing through the condExp tower, and the lemma
legitimately *completes the conditional/unconditional API pair* with the public
`integral_adapted_mul_increment` (and is the natural form the gated Girsanov/Lévy/martingale-rep
cluster will consume). Fixed: the module docstring and the lemma's own docstring now state it is the
reusable conditional sibling, with the martingale established directly; the benchmark scope matches.

**Other fixes (minor, this round)**:
- The isometry docstring + benchmark scope implied the proof *delegates* to `itoSimple_sq_integral`;
  reworded to "mirrors" its structure, with the terminal isometry *mathematically recovered* (not a
  proof step) when `t` is past every right endpoint.
- Corpus `sc-ito-simple-process-martingale` called the martingale "the defining property" → "a
  fundamental property" (the L²-limit/isometry construction is the standard "defining" one).
- Documented the deliberate coercion-after-min ascription at the isometry RHS (prevents a future
  "cleanup" that would break the `rect_increment_pairing` match).

**Checks that mattered**: the truncated-isometry "rectangle past `t`" case is genuinely correct
(both the term and the overlap factor vanish — `min(t,·) ≤ t ≤ max(t,·)`), not a fudge; the
√-Hölder continuity bound honestly *bounds* (Cauchy–Schwarz over the finite support + the
single-increment isometry `integral_adapted_sq_mul_increment_sq`) rather than *computes* — no
spurious cross-term claim, and the docstring says so; `clamped_increment_eq`'s `grind` close is over
an exhaustive 16-way `le_total` split; the three `full` re-exports carry genuine proofs (no
rfl-tripwire), axioms-clean.

**Recorded actions (non-blocking, next cleanup pass)**:
1. `memLp_truncated_term` (private, this file) duplicates the per-term case split of
   `ItoIntegralProcess.memLp_itoSimpleProcess`; hoist it public into `ItoIntegralProcess.lean` and
   reimplement the loop body via it (~15 lines, removes the drift).
2. `hVL2` (`∀ p, MemLp (V.value p) 2 μ`) is re-derived identically in the martingale and continuity
   proofs; hoist to one `have`/private lemma.
3. Four `funext ω; by_cases h : ω ∈ s <;> simp [h]` indicator steps have direct Mathlib lemmas
   (`Set.indicator_one_mul` / `_mul_left`); fold on next touch.

## 2026-06-09 (round 6) — WHOLE-REPO values review — corpus 274

**Scope**: at the user's request, a second full-repo panel two days after round 5 — **eight
reviewers, one per lens**, with the round-5-unreviewed delta (`c3a3498`/`d2cb7bd`/`3a25518`/`bde8f24`)
reviewed in full and the whole-repo budget pointed at the **long tail** (Actuarial / DeFi /
Performance / Portfolio / FixedIncome / Futures / Binomial / RiskMeasures + older Foundations),
since the FK/Itô/Merton headliners had four recent reviews. Machine gates green before the panel
(19 pytest, ledger 273/273).

| lens | panel verdict | after fixes |
|---|---|---|
| inspired math quality | BLOCKING (2) | PASS |
| Mathlib/BrownianMotion coherence | PASS-WITH-NOTES | PASS |
| zero slop | PASS-WITH-NOTES | PASS |
| architectural ingenuity | PASS-WITH-NOTES | PASS |
| first principles | BLOCKING (1) | PASS |
| idiomatic register | PASS-WITH-NOTES | PASS |
| concept clarity | BLOCKING (1, same as first-principles') | PASS |
| beautiful, elegant math | PASS-WITH-NOTES | PASS |

**Blocking findings (3, all fixed this round):**

1. **`sc-thm-8.2.5` was uninhabitable** (first principles + concept clarity, found *independently*
   by two reviewers; then machine-confirmed by a daemon-checked refutation
   `SDEExistenceUniqueness → False`). The round-5 follow-up rewrite (`3a25518`) quantified the
   uniqueness candidate's diffusion integral `IσY` freely, so every process discharges the solution
   premise by taking its own residual as the "integral" — the field collapses to "every process
   started at `η` equals `X`", refuted inside any inhabitant by `Y := X + t`. The spec encoded a
   contradiction; `unique_strong_solution` was a theorem about an empty type. **Fix**: an opaque
   integral-**operator** encoding `Iσ : (ℝ → Ω → ℝ) → ℝ → Ω → ℝ`, consumed as `Iσ X` (solution)
   and `Iσ Y` (uniqueness premise) — candidates genuinely pinned to the same equation; the
   uniqueness conclusion scoped to `0 ≤ t` (the synthesizer found the unscoped `∀ t` conclusion
   left candidates free at negative times — a second uninhabitability the panel itself missed);
   a `: Prop` ascription (register corroboration); and an **in-snippet inhabitant `example`**, so
   non-vacuity is machine-guarded permanently. Corollary corrections in `coverage.md`.
2. **`Models/Rates/Vasicek.lean` claimed an unproved limit theorem** ("limiting value `r(∞) = θ`" —
   no `Tendsto` existed in FixedIncome). **Fixed in the strong direction**:
   `vasicekDeterministic_tendsto_mean` added (exponential mean reversion, consuming `hκ` exactly
   as the docstring advertised), making the claim true rather than deleting it.
3. **`Choice/Performance/RatiosExtended.lean` claimed an unproved `Var(R_p − R_b)` expansion** for
   `trackingErrorSq`. **Fix**: de-claimed — the def is the model definition, the variance-level
   identity honestly out of scope; `trackingErrorSq_self`'s "decomposition" header retitled.

**Fixed minors (the round's main wave):**

- *PricingKernel recomposed* (3 lenses converged): `statePricesTwoState` is now **defined** as
  `e^{−rT} · emmWeight{Up,Down}` — the Phase-37 weights, newly **named** in `FTAPTwoState` and
  consumed by `emm_of_signs` — and `pricingKernelTwoState` is defined as the two-state
  `statePricePricing` instance, so `_linear`/`_bond`/`_nonneg` genuinely consume `StatePrices`
  and the "via state-price linearity" docstring describes the actual proof (the round-5-era
  "via Greeks" fiction class, eliminated structurally). Phantom Results name fixed; `⟨0, by omega⟩`
  statement literals → vector literals. `FTAPTwoState`'s own Results list had two more phantom
  names (`signs_of_noArbitrage`, `ftap_two_state`) — rewritten with an honest not-formalized note.
- *FTAPMultiState*: misleading "backward direction" title fixed (the file proves the **forward**
  direction); the zero-consumer constructor-adapter `hasEMM_multi_of_candidate` (bold-titled
  "Backward FTAP" over an anonymous-constructor application) deleted; closing `linarith` → the
  pointed `h_sum_pos.ne' h_zero`.
- *VarianceSwapEquivalence*: split `(T ≠ 0) + (0 ≤ T)` merged to the memorable `(hT : 0 < T)`
  (+ snippet); intro-docstring normalization inconsistency fixed.
- *André's reflection principle wired* (the round's inverted-weight repair): `PathReflection.lean`'s
  stale "the hitting-time bijection is downstream work" de-staled (the bijection was *in the file*),
  Results list completed, and the counting form wired as **`mf-reflection-principle-counting`**
  (`Nat.card_congr` over `reflectionPrincipleEquivBelow`) with a curated AxiomAudit pin — the
  library's best long-tail mathematics now has corpus existence.
- *Coherence cites*: `herfindahl_card_inv_le_of_sum_one` now consumes Mathlib's
  `sq_sum_le_card_mul_sum_sq` (was hand-reconstructed; a pre-existing dead `have` went with it);
  `net_premium_principle := (eq_div_iff hA).symm`; `max_sub_max_neg :=
  max_zero_sub_max_neg_zero_eq_self` (kept under its finance name as the file's conceptual pivot,
  with the upstream cite documented).
- *Register*: `annuityDueValue` → `annuityDue_closed_form` (+ snippet); `IsBLPosteriorMean_unique`
  → dot-notation `IsBLPosteriorMean.unique`; CAPM's `a = b ↔ a − b = 0` anti-shape replaced by a
  real `jensenAlpha` def + `jensenAlpha_eq_zero_iff := sub_eq_zero`; DeFi `swap_output_lt_y`
  strengthened from `lt ∨ y = 0` to the honest `0 < y ⟹ lt` (named product certificate);
  `cml_decomposition_unique`'s misnomer resolved by **adding the uniqueness direction**
  (`cml_weight_unique := (eq_div_iff hσ_t).mpr`) so the entry's name became true — the snippet now
  exports recovery ∧ uniqueness.
- *Spectral*: the title promised monotonicity that did not exist — the real `spectralRisk_mono`
  added (the file's first contentful inequality); Results list fixed.
- *Stale-docstring batch*: 8 phantom identifiers fixed across DriftLimit / ForwardRate / CAPM(3) /
  Markowitz / MarkowitzLagrangian / SharpeFOCDerivation (+ American's loose `BinomialModel` ref,
  CAPMEquilibrium cross-ref; the Markowitz bullet also claimed positivity hypotheses the lemma
  does not take).
- *Corpus honesty*: `mf-compound-poisson-mgf` demoted `full` → `reduced_core` (the exp-algebra core
  of the named MGF identity — the taxonomy's own definition; the Kelly-demotion pattern one notch
  above `rfl`, exactly what the judgment layer exists to catch); `mf-credit-spread-time-avg-hazard`
  upgraded honestly (the definitional spread identity now *paired with* the substantive FTC
  recovery `hazard_eq_neg_log_deriv_survival`, both exported, the scope note splitting
  definitional-vs-derived); `gir-thm-9.1.7`'s scope note now states exactly what the L¹-bound
  field does and does not encode (no `θ`, no `B`, not Novikov's condition) + Doléans–Dade spelling;
  10 scope notes' stale "toolchain v4.18.0" → pin-stable wording; `mart-thm-2.6.7`'s pre-strip
  "inlined helper" provenance fixed; `mf-cds-fair-spread` abstract-annuity-factor disclosure.
- *Docs*: `bridges.md` `||`-merged rows 42/40 split (the Phase-40 row had been invisible in
  rendered markdown since 2026-05-30); row 42's wrong "discrete-Lagrangian" gloss and its mention
  of the deleted adapter fixed; the CondExpJensen audit row annotated **DELETED** (it said "NOT
  duplicate" about a file deleted as a duplicate); `ConvexPricingFunctional` got its missing
  catalogue row (53a, recording its layering exception); `blueprint.md`'s prose walk caught up to
  the generated spine (4 sections: FK heat flow, Markov path law, **BS PDE from Feynman–Kac**,
  Merton dominance, + cross-link from the Itô 🚧 section); `roadmap.md`'s same-day-stale "next
  candidates" fixed; `patterns.md` now declares the canonical `exp (-(r * τ))` form for new files;
  `coverage.md` live-status pointer + the 8.2.5 round-6 correction note; **README's Reproducibility
  pins were ALL stale** (toolchain rc1→rc2, Mathlib `f23306…`→`c87cc97…`, BM `16d15e…`→`fa590b1…`)
  — a panel miss caught in the follow-up sweep, fixed.
- *Repo hygiene*: the tracked-but-gitignored `docs/superpowers/specs/…` design spec untracked
  (`git rm --cached`; the dir is deliberately private); `docs/README.md`'s links into that dir
  removed and a `values-review.md` row added.

**Declined / corrected reviewer claims**: lens 3's "tracked stale HF snapshot jsonl" was wrong on
git status — the jsonl is untracked (local-only, no public exposure); the genuinely tracked-but-
ignored file was the reorg spec (fixed above). Elegance refactors of sound, heavily-reviewed proofs
were deferred with sketches recorded rather than churned (below), per the panel's own
keep-deferred recommendations.

**Recorded actions (deferred, owner = next session touching those files):**
1. *(elegance, sketched in the panel reports)* `NewtonConvergence` mirrored case duplication
   (~30 lines) → one `abs_integral_le_sq` helper; `SharpeFOCDerivation`'s 4× spelled-out derivative
   numerator → rewrite-through-factorization (~50→15 lines); `UtilityDerivation` have-pyramid →
   `calc` (+ canonical `ConcaveOn` hypothesis).
2. *(slop, catalogued)* dedup pairs: `ItoIntegralRiemannBridge`/`TD` (accepted-debt class, fold
   with the SimpleProcess/L2Predictable unification); `Immunization`/`ConvexityImmunization`
   shared weighted-exponential-sum `HasDerivAt` skeleton; `integrable_payoff_mul_d{t,x}K` stays
   deferred (fold when the general-`g` FK PDE lands); `MertonClassicDisplay`'s twice-proved
   rate-shift identity → private lemma.
3. *(elegance, assessed and closed)* the exp-sign convention split is **accepted permanently**;
   the canonical form for new files is now in `patterns.md`.
4. *(slop, Lean-gated)* dead `set … with` bindings: the two reviewers' static lists disagree
   (8 vs 7, overlap 4) — itself proof the item needs per-case Lean confirmation; batch into
   sessions already touching those files.
5. *(register, recorded)* `HasEMM_*_state` hybrid casing kept (coherent in-repo family);
   finance-acronym name parts (`_FOC`, `_SML`, `_QV_`) kept; ASCII-vs-unicode subscript census
   recorded; `swap_output_*` family naming; `VasicekSDE`/`MertonAmericanCallTree` `exp_zero`-show
   one-liners; `Phi_neg`'s `Iio_ae_eq_Iic` polish.
6. *(infrastructure, noted)* `AxiomAuditGen` pins only head-position constants of snippet proofs —
   compound proofs (`Nat.card_congr (…)`, anonymous constructors) contribute nothing; the
   reflection keystone is pinned in the **curated** audit instead. Consider a generator extension.
7. *(corpus, judgment note)* the long-tail trivia cluster (`mf-tracking-error-self`,
   `mf-triangle-arbitrage-unique`, `mf-log-forward-bsTerminal`, `mf-sortino-translation`) stays
   honest-but-thin `full`; upgrade toward the real theorems when those files are next touched.

**Positive exemplars recorded by the panel**: `Choice/Portfolio/CovariancePSD` (the docstring's story IS
the certificate), `Models/Forwards/Black76Greeks` (structural reduction made visible),
`Risk/RockafellarUryasev` (certificate-first elegance), `Risk/UtilityDerivation`
(the coherent axioms given content from a primitive), `Models/ModelFree/CarrMadan` (the model
upstream-coherence note), `Models/Credit/KMVMerton` (structural-identity honesty),
`pp-prop-3.3.6`'s scope note (the model reduced_core disclosure), and the snippet corpus's
mechanically perfect import discipline (0 blanket-Mathlib violations in 235 MathFin-importing
snippets).

**Verdict**: **PASS after fixes** — all three blockers repaired and machine-verified (the 8.2.5
refutation AND the repaired spec's inhabitant were both daemon-checked; the inhabitant ships
inside the snippet as a permanent non-vacuity guard). Net: corpus 273 → **274**
(+`mf-reflection-principle-counting`), **full 239** (−1 compound-poisson demotion, +1 reflection
wire), wrappers 18, reduced 17, delivery-ready **257**/274. lake build **8708 jobs green**,
MathFin sorry-free, axiom-clean (generated audit regenerated + a new curated pin); ledger
**274/274 fresh**; **19 pytest gates green**. Shipped alongside: the repo-presentation upgrade
(README landmark-results table + how-verification-works section + the stale Reproducibility pins
fixed; GitHub description/topics; docs index repaired).

## 2026-06-08 (round 5) — WHOLE-REPO values review — corpus 270

**Scope**: at the user's request, a full-repo panel (not just the Feynman–Kac keystone) — **six**
reviewers: two deep on the keystone tower, plus one each on `MathFin/Foundations/`, the pricing modules
(`BlackScholes`/`Futures`/`Binomial`/`FixedIncome`/`Portfolio`/`Performance`/`RiskMeasures`/`Actuarial`/`DeFi`),
the benchmark corpus (all 270 entries), and `docs/` + repo-meta.

**Headline**: the library is in **excellent shape**. No forbidden tactics anywhere; no proof smuggling;
no `rfl`/`trivial`-in-disguise `full` entry; every `library_wrapper` is a genuine Mathlib/Degenne
re-export; the `full`/`wrapper`/`reduced` split (236/18/16) is **honest**; coherence with the pinned
Mathlib/Degenne is real (no reproving of pinned lemmas); the Itô-formula ladder and the FK keystone are
principled, not redundant; `RockafellarUryasev`, the BS "magic identity" Greeks, Merton dominance, and the
dividend-Greek reparametrization are genuinely elegant. **The findings are honesty-of-claims drift (stale
docs/docstrings after the keystone landed) + a few pre-existing orphans + minor faithfulness/nits — no
blocking findings.**

**Applied this round** (public-facing honesty, no rebuild): README counts → 270/236/254/16, "What's not
done" corrected (dropped the now-`full` time-dependent Itô; Markov 6→5), the FK→BS-PDE keystone surfaced
in "What's covered"; CITATION.cff 251→254; `sc-thm-9.2.1` scope note (metadata **and** in-snippet)
de-staled — the "~300–500 lines left as upstream work" claim was false (that infra is built and consumed
by `sc-bs-pde-feynman-kac`); coverage.md round record. **PASS 2** (Lean rebuild) then fixed the
keystone-tower docstring drift: `PDEFromFeynmanKac` ("Only step 4 remains" → step 4 is the capstone;
"(until now consumed by nothing)" → load-bearing; wrong `Foundations.` qualifier on opened lemmas; step
numbering) and `FeynmanKacHeatEquation` (three stale "deferred heat-PDE direction" notes — the work is in
the file; the "Main results" block now lists `hasFDerivAt_heatKernel` + the `feynmanU` derivatives/heat
equation; the `heatKernel_t_eq_half_y_y` docstring, which wrongly said "not consumed" when
`feynmanU_heat_equation` consumes it) — all now honest that the keystone is complete and the heat flow
load-bearing.

**Orphans — REFLECTED, kept** (per the user's "always reflect if orphans will be used later", which
flipped a too-aggressive "delete"):
- `hasDerivAt_feynmanU_t` has zero *code* consumers (only docstring mentions) but is **kept public**: it
  is the `∂_t` building block the still-open fully-general-`g` PDE + uniqueness will consume, and it
  completes the natural `∂_t / ∂_x / ∂_xx` heat-flow API triple. Privating it would be wrong.
- The 3 `unfold;ring` lemmas in `PDEFromIto.lean` (`bsItoDrift_eq_itoDrift2D`,
  `bsItoDrift_no_time_eq_itoDrift`, `bs_pde_lhs_eq_drift_minus_rV`) are **kept**: they are the named
  coherence bridges that file exists to state (the bespoke BS drift *is* the general 1D/2D Itô drift
  specialised; the PDE LHS = drift − rV), carrying real conceptual content, and the file's own deferred
  martingale-route continuation (discounted price is a `Q`-martingale ⟹ driftless) consumes them. Not slop.

**Deferred, prioritized** (catalogued so nothing is lost — a clean follow-up cleanup):
- *[Lean, umbrella] Foundations orphan modules* (~700 lines, zero consumers): `VarianceSwapEquivalence`
  (a literal re-export anti-wrapper), `StochasticInterval` (the abandoned upstream-PR body), `PricingKernel`,
  `FTAPMultiState` → wire to a benchmark or delete. (`PricingFromBrownian` is intentional BM-grounding — keep.)
- *[corpus] `sc-thm-8.2.5`* (reduced_core): the SDE structure encodes a Lebesgue `∫σ ds`, not Itô `∫σ dB`
  (the `B` parameter is dead) → use an opaque adapted stochastic-integral field, mirroring `sc-thm-7.5.2`.
  `sc-thm-9.2.1` name/description state the full PDE+uniqueness (disclosed in scope) → optionally narrow.
- *[docs] roadmap.md / bridges.md / blueprint.md*: log the FK round, add the FK→BS-PDE bridge row, and
  regenerate the blueprint spine (tag the keystone `@[blueprint]`); `feynman-kac-growth-deferred.md` add a
  "superseded — a kernel-differentiation FK route landed" note.
- *[style, declined/deferred]*: ~159 `Real.` qualifiers under `open Real` — **declined** (the file
  consistently qualifies; low-value, high-churn, disambiguation-fragile); the `integrable_payoff_mul_d{t,x}K`
  / `curve_*` boilerplate dedup; 8 dead `set … with h…_def` binding names; 9 honestly-labeled re-export
  shim files; DeFi `internalPrice`/`arbitragePresent` + a `Choice/Performance/Ratios` docstring word.

**Verdict**: PASS. No blocking findings; the proofs across the whole repo are sound, elegant, and honest.
The remaining work is honesty-drift cleanup + pre-existing orphan housekeeping, fully catalogued above.

**Follow-up execution (2026-06-09)** — the catalogued deferred items above were executed (housekeeping of
panel-vetted "wire or delete" items, no fresh mathematical content, so no new panel):
- *docs*: the FK round logged in `roadmap.md` (new phase), `bridges.md` (the "FK" bridge row), and
  `feynman-kac-growth-deferred.md` (SUPERSEDED banner — its "deferred, not needed ever" kernel-
  differentiation route is exactly what shipped).
- *corpus faithfulness*: `sc-thm-8.2.5` SDE diffusion `∫σ ds` (dead `B`) → opaque adapted Itô integral
  `IσX`, mirroring `sc-thm-7.5.2`. Stays `reduced_core`, now faithful.
- *orphans, reflected per [[feedback_orphan_future_use]]*: `FTAPMultiState` (Phase 42 forward),
  `PricingKernel` (Phase 53 butterfly), and `VarianceSwapEquivalence` (Phase 45 equivalence) **wired** to
  new `full` corpus entries (`mf-ftap-multi-state-forward` / `mf-pricing-kernel-butterfly` /
  `mf-variance-swap-equivalence`); the literal anti-wrapper `varianceSwap_equivalence` removed (subsumed by
  the genuine two-functional theorem). `StochasticInterval` **kept** — Degenne #440 upstream-PR body,
  two-AxiomAudit-anchored, named `ElementaryPredictableSet` gap in the deferred Itô-CLM record.
- *blueprint*: the keystone `bsV_satisfies_bs_pde_via_feynmanKac` + the kernel heat equation
  `feynmanU_heat_equation` are now `@[blueprint]` spine nodes (curated AxiomAudit guards added; spine
  regenerated — the FK tower links into the existing `bsCall` node).

Net: corpus 270 → **273**, full 236 → **239**, delivery-ready **257**/273, 16 reduced. lake build 8708
jobs axiom-clean; AxiomAuditGen 226 guards; ledger 273/273 fresh; 19 gate tests green. Still-open
(unchanged): the fully-general continuous-`g` FK PDE + uniqueness; variable-coefficient FK (local-vol/
Heston) on the general-Itô layer; the Markov renewal/spectral cluster; P1 the CRR→BS error-constant paper.

## 2026-06-08 (round 4) — the keystone complete: BS PDE from Feynman–Kac — corpus 269

**Scope**: step 4 — `bsV_satisfies_bs_pde_via_feynmanKac`: the Black–Scholes PDE
`−∂_τV + ½σ²S²∂_SSV + rS∂_SV − rV = 0` derived *independently* from the Feynman–Kac representation,
closing the two-tower gap. Plus `hasDerivAt_bsV_SS_fk` (Gamma via FK) and the two integrability helpers
(`integrable_payoff_mul_d{t,x}K`). The whole chain — `hasFDerivAt_heatKernel → hasDerivAt_heatKernel_comp
→ hasDerivAt_feynmanU_comp → {Δ,Γ,Θ Greeks} → the PDE` — is now consumed end-to-end; `feynmanU` is
load-bearing for the PDE.

**Panel**: one adversarial reviewer (try-to-refute + no-smuggling audit), synthesised with Opus judgment.
**No blocking findings.** Verified the proof is honest: it genuinely rests on `feynmanU_heat_equation`
(the kernel identity `∂_t K = ½ ∂_xx K`) + the exact drift cancellation (`U_x` coeff
`−(r−σ²/2)−½σ²+r = 0`, `U_xx` coeff `−½σ²+½σ²=0`), with the DCT/uniform-domination content living in the
already-proved `hasDerivAt_feynmanU_comp` — no smuggling.

**Findings applied** (2): dropped an unused `with hc₀`; docstring clarified that the hard
differentiability work is in `feynmanU_comp` and `feynmanU_heat_equation` is only the algebraic kernel
identity. **Declined**: (a) the reviewer's "`hSne` is dead" — false, it is used by the final `field_simp`
to clear the `S`-powers (kept); (b) the reviewer's idiom suggestion `simp only []`→`dsimp only` —
*tried and reverted*: `dsimp only` does **not** beta-reduce the `feynmanU_heat_equation` `h z`-redex here
(it broke the build), so `simp only []` is the correct tactic. **Deferred**: the ~10-line copy-paste
between `integrable_payoff_mul_d{t,x}K` (a future unified skeleton); and **benchmark wiring** — the public
keystone theorem is not yet cited by a corpus entry (the only substantive open item; adding one triggers
an axiom-audit regen + ledger, deferred at this budget) — flagged as the immediate follow-up.

**Verdict**: PASS — the four-step keystone (kernel heat equation → FK price representation → discounted
heat flow → PDE) is complete, sound, axiom-clean. lake build green, 19 pytest, ledger 269/269 fresh.

## 2026-06-08 (round 3) — ∂_τ landed (Theta via Feynman–Kac) — corpus 269

**Scope**: the Black–Scholes `τ`-derivative via Feynman–Kac — the result that defeated several prior
attempts (the uniform domination kept hitting Lean's 200k-heartbeat `nlinarith`/`whnf` wall). The
four-step tower (all green): `hasFDerivAt_heatKernel` (heat kernel jointly Fréchet-differentiable) →
`hasDerivAt_heatKernel_comp` (curve chain rule) → `hasDerivAt_feynmanU_comp` (∂_τ of the FK function) →
`hasDerivAt_bsV_tau_fk` (the price's Theta). The breakthrough: **(1)** isolate the polynomial bracket
bounds (`curve_sq_ratio_le` / `curve_abs_ratio_le`) as standalone lemmas with the moving denominator
replaced by the constant `v₀` — in isolation `nlinarith` elaborates (the inline failure was the
`whnf`/`isDefEq` blow-up on a single mega-constant, not the math); **(2)** dominate by a **sum of two
Gaussian-moment envelopes** (one per kernel-derivative term), never a single mega-constant.

**Panel**: one adversarial reviewer (try-to-refute "net improvement"), synthesised with Opus judgment.

**Findings applied** (2): (a) **[blocking]** the `PDEFromFeynmanKac` module docstring still declared the
`τ`-derivative "deferred … the same nlinarith/heartbeat wall" — now false (`hasDerivAt_bsV_tau_fk` is
proved); rewritten to the honest status (Theta landed, only the step-4 PDE assembly remains); (b)
[minor slop] an unreduced beta-redex `(fun ξ => …) z` in `bsV_tau_fk`'s stated value → `max (e^z−K) 0`.

**Findings accepted / declined**: `hasDerivAt_bsV_tau_fk` is private with no consumer yet — accepted as
an in-progress Greek awaiting the step-4 PDE assembly, exactly as the already-committed
`hasDerivAt_bsV_S_fk` (Delta) was; the `sc-thm-9.2.1` benchmark scope-note overclaim ("~300–500 lines
upstream") is now mildly stale but left untouched (editing a benchmark re-stales the ledger + forces an
axiom-audit regen for a narrative note; flagged for a future benchmark pass). All other lenses PASS
(inspired math, idiomatic register, Mathlib coherence, elegance, concept clarity, architectural
ingenuity — the one genuinely-2D ingredient `hasFDerivAt_heatKernel` makes a single chain rule available).

**Verdict**: PASS. `feynmanU` is now load-bearing for the Black–Scholes time-derivative; the C¹ tower is
fully consumed. Lean: `lake build` green (no MathFin errors), 19 pytest, ledger 269/269 fresh,
axiom-clean. Remaining for the full keystone: `∂_SS` via FK + the PDE-operator assembly (step 4).

## 2026-06-08 (round 2) — parametric unification — corpus 269

**Scope**: the parametric unification of the heat-kernel differentiate-under-the-integral lemmas in
`Probability/Gaussian/FeynmanKacHeatEquation` — new skeleton `hasDerivAt_integral_mul_kernelFamily` + extracted
`heatKernel_temporal_le` / `sq_sub_div_le` / `integrable_payoff_mul_heatKernel`, with `hasDerivAt_phi`
and `hasDerivAt_feynmanU_{t,x,xx}` refactored to route through it (net ≈ −55 lines); the
`exp_mul_heatKernel` docstring made honest. The timed-out ∂_τ tower (the heat kernel's joint Fréchet
derivative + its curve derivative + `feynmanU_comp`) was *validated* but **removed**: its uniform
domination hits the 200k-heartbeat wall — the same obstacle as the earlier brute force — so it was kept
zero-orphan rather than shipped behind a `maxHeartbeats` discharge (which would itself be slop).

**Panel**: three reviewers — (1) zero-slop / idiomatic register / Mathlib coherence; (2) elegance /
concept clarity / architecture; (3) adversarial abstraction audit (try to refute "net improvement").
**No blocking findings — all three judged it a net improvement.**

**Findings applied** (3): (a) stale cross-ref in `heatKernel_shift_le` (`hasDerivAt_phi` →
`heatKernel_temporal_le`); (b) `integrable_payoff_mul_heatKernel` docstring overclaim ("every
diff-under-integral lemma" → the `_t`/`_x` lemmas, since `_phi` uses the Gaussian-integrability route
and `_xx` a first-derivative integrand); (c) **[adversarial, deepest]** the temporal polynomial-ratio
bound `|w²−s|/(2s²) ≤ 2(w²+3t/2)/t²` was still duplicated verbatim (modulo `y` vs `z−x`) between
`hasDerivAt_phi` and `_t` — extracted as the private `sq_sub_div_le`, so the shared estimate is now
named and the per-lemma dominations are genuinely distinct (making the skeleton docstring's claim true).

**Findings declined** (with reason): "remove the named `hs_pos`" — load-bearing via `positivity`'s
context search, removing it breaks the build; param-lemma arg reorder + skeleton rename — subjective
idiom not worth touching four green call sites; restore "Cameron–Martin" to the `exp_mul_heatKernel`
title — honesty wins (it is the completing-the-square real-analysis identity, *not* the measure change;
the Cameron–Martin/Girsanov connection stays in the body); `_xx`'s interleaved `?_` argument
ergonomics — an honest, accepted cost (its base point is a first-derivative integrand, not a raw
kernel product, so it cannot use `integrable_payoff_mul_heatKernel`).

**Verdict**: PASS. The unification is elegant, fully consumed (4 callers + shared helpers), and reduces
duplication without hiding the genuinely-distinct dominations. Lean: `lake build` green (no MathFin
errors), 19 pytest pass, ledger 269/269 fresh, axiom-clean.

## 2026-06-08 — commit 3beb170 — corpus 269

**Scope**: the Feynman–Kac → BS-PDE *keystone core* — step 1 (kernel-side heat equation
`∂_t U = ½ ∂_xx U` for sub-Gaussian payoffs, in `Probability/Gaussian/FeynmanKacHeatEquation`: the
completing-the-square mean-shift, the sub-Gaussian envelope, the spatial kernel bound, three
diff-under-integral derivatives, the `feynmanU_heat_equation` identity) + the bridge
`bsV_eq_discount_feynmanU` (bsV = discounted heat flow, making `feynmanU` load-bearing for pricing)
and Delta-via-FK `hasDerivAt_bsV_S_fk` (in `Models/BlackScholes/PDEFromFeynmanKac`). The full `∂_τ`/PDE
assembly is deferred (its brute-force domination is infeasible — see below).
**Panel**: three Sonnet reviewers (coherence+idiomatic · zero-slop+architecture ·
inspired-math+first-principles+clarity+beauty) reading the diff, + Opus synthesis and judgment.

| lens | verdict |
|---|---|
| inspired math quality | PASS |
| Mathlib/BrownianMotion coherence | PASS-WITH-NOTES |
| zero slop | PASS-WITH-NOTES |
| architectural ingenuity | PASS-WITH-NOTES |
| first principles | PASS |
| idiomatic register | PASS-WITH-NOTES |
| concept clarity | PASS-WITH-NOTES |
| beautiful, elegant math | PASS-WITH-NOTES |

**Blocking finding (fixed in this commit's follow-up)**: `PDEFromFeynmanKac` carried ~112 lines of
orphaned, never-consumed `∂_τ` domination scaffolding (`hasDerivAt_kernelCurve`, `heatKernel_curve_le`,
`integrable_tau_bound`) — machinery for a brute-force differentiate-under-the-integral that
heartbeat-times-out and is being abandoned for a leaner route. Removed (recoverable from `3beb170`);
the file now holds only the FK representation, the bridge, and the FK-Delta, with an honest module
docstring.

**Recorded actions (deferred to the next FK round, batched to avoid re-staling the ledger)**:
1. *(top priority — leaner + elegant + architecture; all three panels)* `hasDerivAt_phi`,
   `hasDerivAt_feynmanU_t/_x/_xx` are the same dominated-convergence proof at different parameters;
   unify into ONE parametric `hasDerivAt_feynmanU_param` (≈200 → ≈100 lines).
2. failing 1, extract the verbatim-duplicated `heatKernel_temporal_le`, polynomial-bound, and
   `hFt_int` blocks as shared private helpers (≈35 lines).
3. *(concept clarity)* `exp_mul_heatKernel` docstring over-claims "Cameron–Martin mean shift" — it is
   the completing-the-square identity (the *analytic core* of the shift, not the measure-change
   theorem); retitle honestly.
4. *(idiomatic)* `open Real` is declared but `Real.` is qualified ~200×; drop it.
5. *(architecture)* `callPayoff_continuous`/`le_exp` are call-payoff facts → `Models/BlackScholes/Call.lean`.
6. *(zero slop)* `hasDerivAt_feynmanU_xx`'s closing `linarith [show … ring]` should mirror `_x`'s
   clean `calc … ring`.

**Declined (Sonnet suggestions overruled on the math)**:
- "compose `hasDerivAt_kernelCurve` from the `∂_t` + `∂_y` partials" — wrong: the curve moves both
  kernel arguments, so total = sum-of-partials ONLY under joint differentiability, which the
  partial-`HasDerivAt`s do not provide; the from-scratch differentiation of the explicit kernel is
  the correct route.
- "`heatKernel_shift_le` without variance-widening (same-`t` bound)" — false: `K(t,z−x)/K(t,z−x₀)`
  is unbounded in `z`; widening to `2t` is essential for the domination.

**Verdict**: the keystone core is sound, honest, and largely elegant — the inspired ideas
(kernel-side differentiation, the mean-shift, the heat-equation collapse) are present and correct.
The first-try slop (the duplicated diff-under-integral template; the brute-force `∂_τ` scaffolding) is
the natural debris of a large climb: the scaffolding is removed here, the duplication is scheduled for
a parametric pass.

## 2026-06-07 — commit 321eb4f — corpus 269

**Scope**: commit `321eb4f` — `bsV_eq_feynmanU` (the Feynman–Kac representation of
the Black–Scholes call price) in the new bridge module
`MathFin/Models/BlackScholes/PDEFromFeynmanKac.lean`, plus its umbrella import. This is
step 2 of the Feynman–Kac → BS PDE keystone (which makes the previously
consumer-less `Foundations.FeynmanKacHeatEquation.feynmanU` load-bearing for
pricing); steps 1 (kernel-side heat equation), 3 (change of variables) and 4
(assembly) remain in progress.
**Panel**: three Sonnet agents on the mechanical lenses — (coherence + idiomatic
register), (zero slop + dead-code/forbidden-text), (architecture + first-principles
+ docstring fidelity) — and Opus on the judgment lenses (inspired math, first
principles, concept clarity, beauty).

| lens | verdict |
|---|---|
| inspired math quality | PASS |
| Mathlib/BrownianMotion coherence | PASS-WITH-NOTES |
| zero slop | PASS |
| architectural ingenuity | PASS |
| first principles | PASS |
| idiomatic register | PASS |
| concept clarity | PASS (after the fix below) |
| beautiful, elegant math | PASS |

**Blocking findings**: one, fixed before this verdict. The theorem docstring's
"Proof chain" described a *two-step* route (`feynmanU_eq_integral_of_map` with
`B = id` over `gaussianReal 0 (σ²τ)`, then a **separate** `integral_map` rescale)
that was never written: the actual proof is a *single* `feynmanU_eq_integral_of_map`
with `B = (σ√τ · ·)` over the standard normal, the variance rescale discharged as
its hypothesis `hmap`. The docstring — the concept-clarity instrument — was
rewritten to describe the one-step proof that exists.

**Checks that mattered**: all four hypotheses are consumed (`hS` via
`Real.exp_log` and the `BSCallHyp` constructor; `hK`/`hσ` via `BSCallHyp`; `hτ`
via `Real.sq_sqrt` and `BSCallHyp`) — no dead binders; forbidden-text scan clean
(no `sorry`/`native_decide`/`?`-tactics/etc.); the statement is a genuine identity,
not a disguised `rfl` (the closed-form `bsV` and the integral `feynmanU` are
definitionally distinct) and not vacuous; it consumes the canonical upstream API
(`gaussianReal_map_const_mul`, `feynmanU_eq_integral_of_map`, `bs_call_formula`,
`HasLaw.id`) with no thin wrappers or re-derivations; the NNReal-coercion block and
the two `neg_mul` reconciliations are load-bearing glue, not slop; correct
file/layer (a `BlackScholes/` bridge over the Foundations FK layer) at the right
generality (the concrete call payoff baked in, not over-abstracted).

**Declined reviewer flags** (with reason):
1. *(minor)* "redundant `public import MathFin.Models.BlackScholes.Call`" — declined: this
   file directly consumes `bs_call_formula`/`bsTerminal`/`BSCallHyp`, so the
   explicit import is correct direct-dependency hygiene; the file's transitive-import
   comment scopes only the Mathlib base, not directly-used modules.
2. *(minor)* "`NNReal.coe_mk` is deprecated" — declined: the pinned-Mathlib build is
   warning-clean, so this is the documented public-Mathlib-newer-than-pin artifact
   (the same class as the `abs_sub` false positive in the `14ca008` review).
3. *(nit)* "'until now consumed by nothing' is stale" — declined: "until now
   consumed by nothing, becomes load-bearing" is self-consistent and correct.

**Recorded actions**:
1. *(minor, out of scope — future cleanup)* the exp-sign convention mismatch
   between `Call.lean` (`Real.exp (-r * T)`) and `PDE.lean` (`Real.exp (-(r * τ))`)
   forces two cosmetic `neg_mul` reconciliations in this file; unify the convention
   in a pass over the lower BS modules.

## 2026-06-07 — commit 14ca008 — corpus 269

**Scope**: commit `14ca008` — Summit A′ (the time-dependent Itô formula:
three new Foundations modules + the process-weight generalization of
`WeightedQuadraticVariation`), the Kelly n-period iid model re-promotion,
and the wiring (`sc-thm-7.1.2` + `mf-kelly-n-periods-linearity` → `full`,
AxiomAudit Summit A′ section, blueprint spine node, docs).
**Panel**: three agents — (coherence + idiomatic), (slop + first principles
+ architecture), (clarity + inspired math + beauty).

| lens | verdict |
|---|---|
| inspired math quality | PASS |
| Mathlib/BrownianMotion coherence | PASS-WITH-NOTES |
| zero slop | PASS-WITH-NOTES |
| architectural ingenuity | PASS |
| first principles | PASS |
| idiomatic register | PASS-WITH-NOTES |
| concept clarity | PASS-WITH-NOTES |
| beautiful, elegant math | PASS |

**Blocking findings**: none.

**Checks that mattered**: the boundary-cancellation algebra of the named-limit
core was verified symbolically — the discrete 2D identity makes the unbounded
`f(T,B_T) − f(0,B₀)` cancel, so "the L² estimate only ever sees three
vanishing terms" is literally true, not prose; the Kelly repair is genuine
first principles (`integral_log_kellyReturnMeasure` *computes* the two-point
integral, `kellyGrowth_n_periods` is real linearity of expectation over
`Measure.pi` — no step is `rfl`); a dead-hypothesis sweep over every new
public theorem found every binder consumed (including both joint-continuity
hypotheses of the CLM theorem); every `nlinarith` carries certificate hints
(the `(u+v+w)² ≤ 3(u²+v²+w²)` step via the three cross-difference squares);
no Mathlib lemma yields joint continuity from bounded one-variable partials,
so the corner-split Lipschitz route of `continuous_uncurry_of_bdd_partials`
is canonical, and `tendsto_riemann_L2_process` duplicates no Mathlib
Riemann-DCT result (bespoke `NNReal` `timeMeasure`); the `sc-thm-7.1.2`
snippet matches `ito_formula_td_L2_bddDeriv` hypothesis-for-hypothesis, and
the unbounded-coefficient gap is named everywhere it matters.

**Fixed before this verdict** (triaged minor, fixed in `14ca008`):
1. `integral_increment_sq` duplication — the TDRemainder copy re-derived
   `ItoIsometryAdapted.integral_increment_sq` at the bare `MathFin` namespace
   (a latent ambiguity trap since `ItoFormulaTD` opens that namespace);
   deleted, the call site consumes the existing lemma, the genuinely-new
   `integrable_increment_sq` companion stays.
2. Three dead nonneg `have`s in `tendsto_ito_remainder_td` left by the
   memLp hoist (self-caught pre-panel, confirmed by the panel's sweep).
3. `tendsto_riemann_continuous` had been widened to public with a docstring
   claiming the Itô layers consume it — they consume the L² wrappers;
   reverted to `private` with the honest description.
4. `docs/blueprint.md` BS-PDE section still called `sc-thm-7.1.2` "still
   `reduced_core`"; rewritten to the bounded-regime status (the deferral
   argument stands: the BS value function's Γ is unbounded as `S → 0`).
5. Kelly horizon-binder drift (`T : ℕ` vs the file's new `n : ℕ` register)
   in `kelly_n_periods_deriv_at_kelly` + its benchmark snippet.

**Recorded actions**:
1. *(minor, DONE same day — consolidation follow-up commit)*
   increment-second-moment fact consolidated: `ItoIsometryAdapted` now
   imports `WienerIntegralL2` (acyclic) and `integral_increment_sq` /
   `integral_two_increment` are one-step instances of
   `covariance_increment_aux` (diagonal and shared-start), `hBmeas` dropped
   from both signatures as dead; module docstring's stale "(non-`module`)
   file" re-derivation apology rewritten. The `SimpleProcess`/`L2Predictable`
   unification remains the only deferred item of that paragraph.
2. *(minor, DONE same day — same commit)* the Term-II scaffolding hoist
   completed: private `measurable_pathIntegral` + `abs_pathIntegral_le` are
   the single home of the path-integral measurability/bound, consumed by
   `tendsto_riemann_L2_process`, the new per-`n` companion
   `integrable_riemann_defect_sq`, and `memLp_pathIntegral_process`;
   `tendsto_weighted_qv_process` lost its 19-line duplicate block.
3. *(nit, RESOLVED — no action at this pin)* `abs_sub` is **not** deprecated
   in the pinned Mathlib: it is the live `to_additive` companion of
   `theorem mabs_div` (`Algebra/Order/Group/Abs.lean:81`), and the bridges
   elaborate with zero deprecation warnings. The reviewer's claim was a
   newer-Mathlib artifact — the documented public-loogle-vs-pin caveat.
   Re-check at the next toolchain bump.
4. *(nit, accepted)* `coverage.md`'s "pre-re-audit historical record" line is
   deliberately stale provenance; the panel flagged it, the file already
   frames it as such — no action.
5. *(nit, DONE same day — same commit)* `PoissonCounting`'s two unused-`hr`
   warnings (pre-existing, surfaced by the consolidation rebuild) pruned as
   a dead-positivity cascade: three private Gamma-CDF calculus lemmas
   (`hasDerivAt_gamma_antideriv`, `integral_gammaPDFReal_sub_succ`,
   `integral_gammaPDFReal_one`) never needed `0 < r` — the telescoping
   antiderivative identities are formal algebra; public signatures
   untouched.

## 2026-06-06 — commit f1b0dcd — corpus 269

**Scope**: commits `9db04f8` (Merton dominance + classic display + Markov
path law), `aec693d` (values-gates round), `f1b0dcd` (HF publish CI) — four
new Lean modules, one bridge lemma, the enforcement tooling.
**Panel**: three agents — (coherence + idiomatic), (slop + first principles
+ architecture), (clarity + inspired math + prose honesty).

| lens | verdict |
|---|---|
| inspired math quality | PASS |
| Mathlib/BrownianMotion coherence | PASS |
| zero slop | PASS |
| architectural ingenuity | PASS |
| first principles | PASS |
| idiomatic register | PASS |
| concept clarity | PASS-WITH-NOTES |
| beautiful, elegant math | PASS |

**Blocking findings**: none.

**Checks that mattered**: `bsV_spot_tangent_le` duplicates no Mathlib
support-line lemma (it is the delta-substituted form, needing the
closed-form Greek); the Markov factorization is genuinely derived (base
case computes through `traj_map_frestrictLe` + `partialTraj_self` +
`piUnique`; inductive step through the comp-product marginal recursion —
no step smuggles the conclusion); `mertonCallTerm_eq_bsV`'s trivial proof
is a feature (it validates the definition is the BS value, and two modules
consume it); "jump risk is never free" is an exact gloss of the inequality
under its hypotheses; the classic display matches Merton (1976) eq. (16)
weights/rates/vols precisely; the converse direction of the Markov
characterization is nowhere claimed.

**Recorded actions**:
1. *(done in this commit)* corpus-iteration was triplicated across
   `axiom_audit_gen.py` / `hf_dataset.py` / `ledger.py` — extracted
   `tools/verify/corpus.py`; the two new tools now share it. `ledger.py`
   deliberately untouched (verified load-bearing hashing code) — fold into
   its next structural pass.
2. *(nit, open)* `MertonClassicDisplay.lean` docstring: "absorbs the jump
   factor" is terse about the mechanism (the rate-shift identity supplies
   it two paragraphs later); sharpen on next touch of the file.
3. *(nit, accepted)* the rfl-tripwire's tail regex is documented
   "good enough" in-file; a Lean-aware scanner is not worth its weight while
   the catch rate is this good (1 for 1 on first run).

## 2026-09-18 — corpus 373 — higher derivatives are stated for the price

Executes backlog item 1 of the block below ("the backlog round"). Twenty corpus entries now
state the derivative of the price, not of a formula for a lower-order derivative: the 17
Greeks-family entries, `sc-bs-pde`'s gamma conjunct and the zero-coupon duration and
convexity. Three read-only review agents split the lenses (1, 2, 4), (5, 7) with the standing
first pass, and (3, 6, 8). The authoring agent adjudicated and ran all Lean serially.

### The standing first pass — prose against statement

- **The change's own prose had five errors**, all fixed:
  - The ConvexityImmunization header said "duration" and "convexity" where the hypotheses
    match duration-times-value and convexity-times-value. With `P_A ≠ P_L` those differ.
  - The StrikeGreeks header asserted strict signs, and a put sign, that the library does not
    prove.
  - Two docstrings were labelled "Strike convexity" over a second derivative, which is the
    protocol's own example of a name that asserts too much.
  - The HigherGreeks header credited the wrong transport lemma for vanna and charm.
  - The DigitalGreeks header attributed δ_asset to the magic identity, which nothing in that
    file uses.
- **Older prose**, fixed:
  - `lognormalTerminalPDF_nonneg` claimed the convexity route and a probability density.
  - `bsV_gamma_pos` claimed strict convexity in spot.
  - `mf-bond-2nd-immunization` described Redington's condition as `≥`, which is strict.
  - `mf-breeden-litzenberger` called a density formula "the law of S_T".
  - ConvexPricingFunctional, architecture.md, open-problems.md and patterns.md still cited
    formula lemmas for claims about the price.
- **The same failure, outside the family.** `mf-zcb-duration` and `mf-zcb-convexity` stated
  cancellation identities, `(c·B)/B = c`, and were described as `−∂_r B/B` and `∂²_r B/B`.
  Both now carry `deriv`.
- **A proof that did not use its premise.** `lognormalTerminalPDF_nonneg_via_strike_convexity`
  is named for the convexity route. Its convexity step was an unused `have`: the sign came
  from `gaussianPDFReal_nonneg`, and was then divided back out. `open-problems.md` listed the
  route as "already proved". It now takes the sign from the convexity, and the BL header says
  that the convexity is itself proved from the sign, so the two routes close a loop.

### Upgrades executed

1. **`Probability/Analysis/DerivOfDeriv.lean`** (lenses 2, 4). This is the missing adapter between how
   Mathlib produces second derivatives and how it consumes them. It has three lemmas:
   - `hasDerivAt_deriv_of_eventually`, whose hypothesis shape is Mathlib's own;
   - `hasDerivAt_deriv_param_of_eventually`, the mixed-partial twin;
   - `deriv_deriv_nonneg_of_convexOn`, the converse of `convexOn_of_deriv2_nonneg'`, lifted
     out of the Breeden–Litzenberger proof.

   The first two are one term each and hold over any nontrivially normed field and normed
   space.
2. **Twenty genuine statements** (lenses 5, 7). Each is two arguments to item 1.
3. **Names** (lenses 6, 7):
   - Formula lemmas consumed only in their own file are private.
   - `hasDerivAt_bsV_SS`, shared across three files, is renamed `hasDerivAt_Phi_bsd1_S` for
     what it states. `hasDerivAt_bsV_SSS`, which Black-76 still consumes, keeps its name
     until backlog item 2 retires that use.
   - `breedenLitzenberger`, `almgrenChrissPath_satisfies_EL` and
     `bondPortfolio_immunization_second_order` now label the genuine theorems.
     Breeden–Litzenberger is `hasDerivAt_deriv_bsV_K` with the value read as a density, and
     its formula lemma is gone.
4. **Coherence** (lens 2):
   - `bsV_strike_convexOn` and `bsV_spot_convexOn` lost four private transport helpers.
   - `PDEFromFeynmanKac`'s hand-rolled transport is now a call to item 1.
   - `deriv2_bsV_eq_exp_neg_rT_pdf` is retired.
5. **Zero slop** (lens 3):
   - Dead hypotheses dropped: volga's `_hK`, and Almgren–Chriss's `sinh(κT) ≠ 0` on three
     lemmas. Under `x / 0 = 0` the degenerate closed form is the zero path.
   - The duplicated `h_inner` block is now one private lemma.
   - Seven formula proofs lost a `have … exact h`, a `convert … field_simp` or a
     `convert … <;> rfl`.
   - The immunization step now reads `congr_deriv (sub_eq_zero_of_eq h_match_conv)`, where
     `rw; ring` hid it.
6. **Register** (lens 6):
   - `(eventually_gt_nhds h).mono` at all 14 sites. Mathlib uses `eventually_gt_nhds` 11
     times and `eventually_of_mem (Ioi_mem_nhds _)` never.
   - `.of_forall` is eta-reduced.
   - `deriv^[2]` hypotheses close as `(sign).trans_eq h.deriv.symm`, not `show … ▸`.
7. **Protocol.** The "derivatives of an explicit expression" rule is replaced by its
   successor. `patterns.md` records the lemma, the idiom and the naming scheme
   `hasDerivAt_<outer>_deriv_<f>_<inner>`.
8. **The prose sweep is retired, by its own rule.** It was run against every description
   changed since the previous review: these 18 and the two bisection entries. None scored
   above 0.7, and the top three (0.49, 0.45, 0.38) read as narration, such as "since the put
   and call deltas differ by a constant". `tools/verify/prose_sweep.py` and its tests are
   removed, and the protocol paragraph records what the sweep found while it ran.

Adjudicated down:
- `theorem` vs `lemma`: dismissed. The split consistently marks headline results against
  supporting formulas.
- Merging the two transport lemmas into one: dismissed, since it would make unification
  harder.
- Term-mode chain rules for the PDE and Bachelier gamma formulas: tried, and they fail to
  elaborate. `S` is the first argument of `bsd1` and `bachelierD`, so `?h S =?= bsd1 S …` is
  not first-order, and the expected type reaches the composition before `Phi` is known. They
  stay a `have` plus `congr_deriv`. Charm's variable is the last argument, so its chain rule
  is a term.

### Ranked backlog

| rank | item | owner |
|---|---|---|
| 1 | **Redington's theorem proper.** Two steps: state the surplus second derivative unconditionally (value `Conv_A − Conv_L`), then apply Mathlib's `isLocalMin_of_deriv_deriv_pos`. Under matched duration-times-value and `Conv_A > Conv_L` this gives `IsLocalMin (A − L) r`, the result `mf-bond-2nd-immunization` now says it lacks | unassigned |
| 2 | **Push the discount factor through at the `deriv` level** for Black-76 and BS-Merton: `deriv_const_mul_field'`, then `.const_mul` on the BS genuine gamma and speed. This retires `_FF`, `_FFF`, `bsVDiv_SS` and the Black-76 speed's `mul_div_assoc` bridge. `hasDerivAt_bsV_SSS` can then go private | unassigned |
| 3 | **GreekSigns for the price.** State the signs as `0 < deriv (deriv V) S`, plus the strike version, and drop `bsV_gamma_pos`'s dead `_hK`. Then prove strict convexity in spot and strike with `strictConvexOn_of_deriv2_pos'` | unassigned |
| 4 | **The same transport elsewhere**, when next touched: `ConvexitySensitivity.hasDerivAt_bondPriceDisc_secondDeriv`; `FeynmanKacHeatEquation.hasDerivAt_feynmanU_xx`, where a genuine `∂_t u = ½∂_xx u` closes part of sc-thm-9.2.1's gap; and the hand-rolled `deriv` identifications in `AmericanPut/`. Also `deriv2_comp_neg` re-derives Mathlib's `iteratedDeriv_comp_neg` | unassigned |
| 5 | `mf-breeden-litzenberger` is `mf-bsV-KK-deriv` with its value read as a density. It earns a separate entry only once it identifies the law of `S_T` | unassigned |
| 6 | Upstream `DerivOfDeriv` to Mathlib, after settling the name against `hasDerivAt_deriv_iff`'s stem | unassigned |

### Evidence/context

Mechanical floor:
- The native default `lake build` passed (9215 jobs), including `AxiomAuditGen.lean` (333
  guards) and `AxiomAudit.lean`.
- The only MathFin warning is `DownsideMetrics`', which #225 fixed on main.
- `pytest` passed 52/52 in the verify container.
- Each changed snippet elaborated with no errors, warnings or `sorry`: the twenty entries and
  `sc-bs-pde-feynman-kac`, whose module changed.
- The 94 restaled ledger rows are re-verified on runners by `ledger-sweep.yml`
  (`scope: stale`). The bot's ledger commit on this branch is the record.

Lean ran through a single slot throughout. The daemon was OOM-killed once at its 6 GB cap
after about fifteen checks, and the six snippets it dropped were re-checked with fresh
`lake env lean` processes.

## 2026-09-18 — corpus 372 — the backlog round: the Greeks rule, names that assert, and a dropped guard

Executed against the ranked backlog of the block below, in its order: items 1–5 landed, item 6
belongs to the next review. Single reviewer; no agent panel.

### Upgrades executed

1. **The Greeks rule, decided once and applied across the family.** Seventeen entries — every
   gamma, vanna, volga, charm and speed, the two strike second-derivatives, Breeden–Litzenberger,
   the bond second derivative, Almgren–Chriss and `sc-bs-pde` — differentiate an explicit
   lower-order expression while their descriptions named the higher derivative of the price. The
   rule, now in the protocol: say what is differentiated, cite the entry or lemma that identifies
   the expression, and name the higher derivative only as that composition. Every member had a
   citable source. Reading them turned up two claims beyond the derivative:
   `mf-bsV-KK-deriv` asserted `≥ 0` and convexity in strike, neither stated, and
   `mf-breeden-litzenberger` called a formula definition "the risk-neutral PDF of S_T". The
   module lemma `hasDerivAt_bsV_SS` has the same shape — named for `∂²V/∂S²`, stating
   `∂_S Φ(d₁)` — so the Lean upgrade belongs at the source (backlog 1).
2. **`herfindahl_card_inv_le_of_sum_one` drops `s.Nonempty`.** The budget `∑ w = 1` forces it
   (`Finset.nonempty_of_sum_ne_zero`), and the corpus signature follows: the spurious-guard class
   of 2026-07-31, in library code this time.
3. **Snippet docstrings, the same reading.** Of the 58 entries touched in these two rounds, 26
   carry docstrings and 17 needed the correction their descriptions had. The structure
   specifications' were the worst: `gir-thm-9.1.7`'s promised "a progressively measurable
   integrand θ … and a witness that the Doléans–Dade exponential … is a true martingale" with no θ
   in the structure; `sc-thm-9.1.8`'s called a mean-one density "the Doléans–Dade exponential of
   θ · B"; `sc-thm-9.1.1`'s called an expected squared-increment limit "⟨X⟩_t = t". Each now says
   it is a statement-level specification, and every conclusion field reads "the textbook
   conclusion, assumed".
4. **Names that assert.** Thirteen renamed, found by pointing the sweep at the 98 names that make
   a claim and reading the top of its ranking. `sc-thm-8.2.5` was still "Existence and Uniqueness
   of SDE Solutions" six weeks after its description was narrowed to uniqueness; "American =
   European", "Continuous Local Martingale", "iid Exponential", "Convexity in Strike", "⟹ EMM"
   and "L2 Martingale" each asserted more than the statement; two autoformalized entries were
   still named after the issues that seeded them ("Add the gain-to-pain ratio and prove it is
   nonnegative"). The rule — names are labels, not claims — is now in the protocol.
5. **The sweep's short-name collisions.** Definitions are indexed by qualified name, resolved
   through the snippet's `open`s, and skipped when still ambiguous: a wrong definition misleads
   more than a missing one. The question also learned the Greeks rule — a conclusion attributed
   to composing with a named entry or lemma is a citation — without which five of the rewritten
   Greeks read as overclaims. Re-measured: 16 of 17 labeled pairs ordered correctly and none of
   the 17 fixes above 0.5; on the corpus at `4eaa424`, 16 of the 23 entries above 0.7 genuine.

Also: `markov_chains.json` stores `\u`-escaped JSON, and the previous round wrote five
descriptions into it as raw unicode; re-escaped. And `ledger-sweep.yml` gained a `scope: stale`
dispatch input, because this round's 18 restaled rows had to be re-verified on runners — the one
local Lean slot was held by two other sessions throughout.

### Ranked backlog

| rank | item | owner |
|---|---|---|
| 1 | **The Greeks upgrade in Lean.** One congruence lemma — `HasDerivAt f (g y) y` for `y` near `x` and `HasDerivAt g g' x` give `HasDerivAt (deriv f) g' x` — then restate the 17 family entries, and `hasDerivAt_bsV_SS` at the source, as genuine higher derivatives, as `sc-bs-pde-feynman-kac` already does. Retires the rule above | unassigned |
| 2 | The sweep reads `description` only, so the docstring reading of item 3 covered the 58 entries touched here, not the other 314 snippets. Point it at docstrings (one more state field) and run it once | unassigned |
| 3 | Keep or retire the sweep at the next review, by the protocol's rule | next reviewer |

### Evidence/context

Mechanical floor: `pytest` 59/59 in-container. No Lean ran locally: the lemma names in the new
`herfindahl` proof were confirmed against the pinned Mathlib sources, and the 18 restaled rows
are re-verified on runners by `ledger-sweep.yml` (`scope: stale`), whose shards also build the
library — the bot's ledger commit on this branch is the record. Sweep, final state: 372 scored,
5 above 0.7, all read as false alarms (three narrate the proof; `bm-def-5.1.1` is a definition
entry and `mf-bull-call-spread-payoff-le` restates its payoff inequality).

## 2026-09-18 — corpus 372 — the standing first pass, machine-ranked: every `reduced_core` description now says what it is

Scope: prose only — 35 corpus `description`s, README's two `reduced_core` lines, one
`coverage.md` paragraph — plus a new gate and an advisory tool. No proof content or snippet
code changed, so no ledger input moved. The question behind the round was whether a cheap
classifier could order the standing first pass; TypeSafe's Jev (`jev-1.13.0`) was piloted for
that. Single reviewer; no agent panel.

### The standing first pass — prose against statement

**The largest finding needed no model.** All thirteen `reduced_core` descriptions stated the
textbook theorem each entry is named after. Twelve of those entries are structure
specifications — the conclusion is a field, read back by projection, so nothing is derived:
the Brownian reflection principle, nowhere differentiability and the LIL, Novikov, five
Markov-chain results, the general Girsanov, the 2-D Itô formula, Lévy's characterisation. The
thirteenth, `pp-prop-3.3.6`, derives the *first* interarrival law and claimed the iid
sequence. `formalization_scope` said all of this; `description`, the field that heads the HF
record, said none of it. The 2026-08-07 round corrected fifteen textbook-framed descriptions
and none of these — the status looked like disclosure enough, and a status is not prose. Two
were wrong as well as unproved: `mc-thm-1.4.32` claimed almost-sure convergence for a
structure with no probability measure in it, and `sc-thm-7.5.2`'s second-order terms
integrate against `ds`, not `d⟨X⟩`. `sc-thm-9.1.8` still carried the "Kept reduced_core until
brick α4" paragraph that round had removed from its sibling. By lens 5 these entries are the
case "a hypothesis secretly contains the conclusion", honest only while the prose says so. All
thirteen now name their form (STRUCTURE SPECIFICATION, FIRST-ARRIVAL form), say what the Lean
states, and end on what is not derived; `test_reduced_core_description_discloses_scope` fails
all thirteen at `4eaa424` and passes now.

**The model's part.** Jev scores each `description` against its snippet's statements and the
MathFin definitions they name. On 17 descriptions this repo had already corrected (9966f6c,
fbc9190, 33cd561, 48cb004, df3cea7), the overclaiming version outscored its fix 16 times; the
exception, `mf-crr-gaussian-limit`, is an under-claim. On the corpus, 25 entries scored above
0.7; read by hand, 15 were genuine mismatches, 2 borderline and 8 false alarms, five of them
descriptions that narrate the proof. It caught what no regex here reads: `mf-no-arb-forward-price`
named `F = S₀/DF` over an `∃! F`; `mf-merton-1973-no-early-exercise` asserted American =
European, which nothing in the entry states; `mf-first-to-default-spread` claimed default
correlation "only lowers" the spread — unproved, and true only under positive dependence.
It also missed most of the `reduced_core` class — four of thirteen above 0.7 in the first run —
because a structure spec's statement contains the textbook conclusion verbatim and the text
matches. That class is a gate for exactly that reason.

Corrected in `full` entries (22):

- *a consequence the statement does not carry, stated as proved* — `mf-crr-prob-half` and
  `mf-crr-drift-quotient` (the variance and drift limits), `mf-newton-raphson-fixed-at-root`
  (the `(1/2)ⁿ` rate), `mf-vega` (positivity), `mf-herfindahl-cauchy-schwarz` (the equality
  case), `mf-macaulay-modified-discrete` (`−dP/dy`), `mf-worstcase-risk-representation`
  (coherence), `mf-merton-1973-no-early-exercise`, `mf-kelly-numeraire-emm` (closed forms,
  `p`-independence, normalisation), `mf-kelly-n-periods-foc` (optimality, where the statement is
  the first-order condition), `mf-first-to-default-spread`, `sc-ito-simple-process-local-martingale`
  (path continuity), `mf-cvar-rockafellar-uryasev` (where the minimum is attained);
- *an object named where the statement leaves it existential* — `mf-no-arb-forward-price`,
  `sc-ito-formula-unrestricted-local`, and `sc-ito-formula-unrestricted-islocalmartingale` (one
  of the eight first read as narrative: it names the localizer its statement keeps inside a
  typeclass);
- *a hypothesis stated stronger than the theorem needs* (the 48cb004 class) —
  `mf-joint-stdev-triangle`, `mf-bond-2nd-immunization`;
- *a misreading* — `mf-kelly-fraction-zero-iff` and `mf-kelly-fraction-pos-iff` read
  `p(b+1) = 1` as zero expected log-growth; it is zero edge;
- *proved in the module, not in the entry* — `mf-vnm-expected-utility` (completeness,
  transitivity);
- *a stale term* — `mf-ftap-one-period-vector` still said "Esscher / minimal-divergence" after
  c7db914 renamed the construction a logistic tilt in the module.

### Upgrades executed

* 35 descriptions (13 `reduced_core`, 22 `full`); README's two `reduced_core` lines, which
  called twelve structure specifications "honest special cases"; the `coverage.md` Kelly
  paragraph.
* `test_reduced_core_description_discloses_scope` (lens 7, made mechanical where it can be).
* `tools/verify/prose_sweep.py` — advisory, stdlib, cached, pinned model — and
  `tests/test_prose_sweep.py`, which pins its statement extraction. Five extraction defects in
  the pilot each presented as a finding: a second theorem unread, `(μ := μ)` ending a
  statement, a `let` binding cutting the conclusion off, an `example` unseen, a `class` in a
  comment read as a definition.
* Protocol: the standing-first-pass bullet names both gates, the sweep, its blind spot and its
  retirement rule.

### Ranked backlog

| rank | item | owner |
|---|---|---|
| 1 | **The Greeks' "derivative of an explicit expression" pattern.** `mf-bs-put-gamma` proves `∂_S(Φ(d₁) − 1) = ϕ(d₁)/(Sσ√τ)` and is described as `∂²P/∂S²`; `mf-almgren-chriss-EL` differentiates an explicit `X′` and is described as `X″ = κ²X`. Each is right by composition with a result the entry does not state. Decide the house rule once — accept "composition with a named library theorem" in the protocol, or disclose — and apply it across the family, not to the two the sweep surfaced | unassigned |
| 2 | `herfindahl_card_inv_le_of_sum_one` assumes `s.Nonempty`, which `∑ w = 1` already implies (an empty sum is `0`) — the spurious-guard class of 2026-07-31, found in passing. Drop and re-prove; one ledger row re-verifies | unassigned |
| 3 | The same reading for the snippet docstrings of the 35 entries — `mf-kelly-numeraire-emm`'s still says "the GOP-deflated measure is the EMM". Code edits, so each re-verifies in the ledger | unassigned |
| 4 | Entry `name`s that assert what the entry does not prove — `mf-merton-1973-no-early-exercise` is named "American = European for Non-Dividend Call" | unassigned |
| 5 | The sweep's definition index keys on the short name, so the `IsEMM`/`NoArbitrage` variants collide; that is two of the eight standing false alarms (`mf-ftap-one-period-{vector,general}`). Render definitions through the elaborator or the foundry's scout index — or leave it and let the retirement rule decide | unassigned |
| 6 | Keep or retire the sweep at the next review, by the protocol's rule | next reviewer |

### Evidence/context

Mechanical floor: `pytest` 57/57 in-container; `ledger status` 372/372 fresh (the ledger hashes
snippet code, modules and pins — `description` is not an input); no Lean run, since no proof
content changed. Sweep, final state: 372 scored, 8 above 0.7, all read as false alarms — three
narrate the proof, two are the name collision above, and three are faithful on a close read (a
definition entry, a payoff restatement, a uniqueness corollary of strict monotonicity); of the
35 corrected entries one scores above 0.7, the collision case. The committed tool renders
definitions slightly differently from the pilot, so it was re-measured on its own pipeline: 17
of 17 labeled pairs ordered correctly, and on the corpus at `4eaa424` 27 entries above 0.7, 20
of them shared with the pilot's 25 (16 genuine, 2 borderline, 9 false alarms by the readings
above). The pilot's scratch artefacts (the labeled pairs, per-version results) are not
committed; `python3 -m tools.verify.prose_sweep --json OUT` regenerates scores against the
corpus as it now stands.

## 2026-09-08 — corpus 370 — the open-PR round: two outside contributions, one merged

Scope: the two open pull requests, #211 (Glosten–Milgrom, oxarbitrage) and #212 (American put
exercise-boundary log-convexity, robertmartin8). A three-agent panel with the eight lenses split
three ways — 1/2/4, 5/7 + the standing prose-vs-statement first pass, and 3/6/8 — read both
branches, and the maintainer adjudicated. #211 merged (corpus 369 → **370**) with the prose fixes
below; #212 was not merged and carries a posted change request.

**Standing first pass, and it fired on both.** #211's `quote_eq_zero_of_null` docstring asserted
that `p = 1` "has to be excluded" — but `spread_pos_of_model` *derives* `p ≤ 1` and
`spread_pos_witness` admits equality, and at `p = 1` with `0 < θ < 1` both trade events carry
positive mass (`μ B = θ`). A docstring contradicting a theorem three declarations below it, in a
file whose whole subject is a missing hypothesis. Fixed, along with the same ellipsis in the module
header and the coverage entry. Its `description` also attributed the missing `0 < θ < 1` to "the
usual statement of the result" — a claim about Glosten–Milgrom (1985) rather than about issue
#107's checkbox — and carried neither of the two scope limits (the quotes are *posited* as
conditional expectations, not derived from zero expected profit; the sell event is `Bᶜ`, so no
no-trade outcome). `description` and `formalization_scope` are the only fields the HF export ships,
so a limit that lives only in the PR body does not exist. Both now in `description`.

The #212 finding is the sharper one and is recorded here because it generalises: the PR proves
convexity on `0 ≤ q ≤ r`, and `docs/open-problems.md` Tier 1 §1 lists `0 < q < r` as **open**. The
word "open" appears nowhere in anything the PR adds. Merging it would have left the repo asserting,
in two published documents, both that the problem is open and that it is proved. **A contribution
that resolves one of our own listed open problems has to say so, in the field that ships** — and
the disclosure that matters there (ported, AI-assisted, unrefereed) lives in `metadata.provenance`,
which the HF export drops.

Per-lens, briefly.

- **1 Inspired math.** *Exemplar:* #211's `spread_junk_at_corner` — it does not merely exclude the
  bad corner, it machine-checks what the corner *returns*: the entire `V_H − V_L`, the largest
  spread possible, at the one point where the true spread is `0`, because `0/0 = 0`. A missing
  hypothesis turned from an assertion into evidence. *Upgrade:* #212's `LineIntervalConvexity` gets
  convexity of `b` with no derivative of `b` at all — that argument should be lifted out of the
  finance namespace.
- **2 Coherence.** *Exemplar:* #211 consumes `cond_apply`, `cond_eq_inv_mul_cond_mul`,
  `cond_add_cond_compl_eq`, `measure_inter_add_sdiff` and reinvents no Bayes; `cond_toReal_eq` is a
  genuine type-crossing seam, not a wrapper — it needs no nonzero-denominator hypothesis because
  both sides degenerate together. *Upgrade:* rebuild `gmMeasure` on `PMF.ofFintype`/`toMeasure`,
  which supplies `IsProbabilityMeasure` as an instance and deletes three lemmas.
- **3 Zero slop.** *Exemplar:* #211 derives `p ≤ 1` from `measure_mono (H ∩ I ⊆ H)` and `μ H ≠ 0` in
  `postSell_eq` from the trade probability itself — two hypotheses dropped rather than shipped, the
  one failure no gate here can see. *Upgrade:* `buy_denom_pos`/`sell_denom_pos` still take `0 < p`
  where `0 ≤ p` suffices; only drop-and-reprove finds it.
- **4 Architecture.** *Upgrade:* #211's `variable` block is fighting the file — `[IsProbabilityMeasure μ]`
  is used by 5 of ~21 declarations and `omit`-ed 11 times, while `[IsFiniteMeasure μ]` is written
  per-declaration. A `section` boundary does by construction what `omit` is doing by subtraction.
- **5 First principles.** *Exemplar:* `GlostenMilgromModel.lean` — a six-point space discharging
  every hypothesis of `spread_pos_of_model` **symbolically in `θ` and `p`**, not at one convenient
  point, so `spread_pos_witness` states the conclusion with no measure-theoretic hypothesis in front
  of it. This is the anti-vacuity doctrine executed by an outside contributor, and it is the bar.
  *Counter-example, from #212:* `DividendPutSolution`, a 17-field `Prop`, is never shown inhabited
  anywhere in that port, and ~30 modules of conditional results hang off it.
- **6 Idiomatic register.** *Upgrade:* `(θ p : ℝ≥0∞)` should be implicit in #211 — the `_ _` at the
  call sites is Lean saying so; `gmInf` reads as *infimum*.
- **7 Concept clarity.** *Exemplar:* #211's four-stage header, which states the two modelling
  conventions up front and explains what the additive `ℝ≥0∞` form buys ("it is the *proofs*, not the
  statements"). *Upgrade:* the repo has no convention for a contribution that touches
  `open-problems.md`; #212 showed we need one.
- **8 Beautiful math.** *Exemplar:* `payoff = V_L + 1_H·(V_H − V_L)` — in the *difference* of two
  conditional integrals the constant cancels and the scale factors out in one `ring`, leaving
  exactly the belief movement. The economic content falls out of a definitional choice.

### Ranked backlog

1. **Decide the house rule for contributions that touch `docs/open-problems.md`** — what a
   machine-checked-but-unrefereed resolution may claim in `description`, and how the register
   records it. #212 is blocked on this and it will recur. [done: `docs/research-problems/README.md`]
2. **Export `metadata.provenance` in the HF dataset** (`tools/verify/hf_dataset.py`). The 2026-08-07
   round published `formalization_scope` because shipping the claim while withholding the
   disclosure is this repo's named failure. Provenance is now the disclosure that matters and it
   does not ship. [#322]
3. **#211 register follow-ups** — fix the `variable` block rather than `omit`-ing 11 times; make
   `{θ p}` implicit; weaken `buy_denom_pos`/`sell_denom_pos` to `0 ≤ p`; restate the model
   hypotheses in `ℝ` via `μ.real`, collapsing the six `gmMeasure_…` bridges and three twin proof
   pairs; rename `gmInf`. [done: `GlostenMilgrom*` restated on `μ.real`, the bridges and twins removed (#622)]
4. **Give market microstructure one home** — `Foundations/{MarketMakingRiccati,
   MatrixMarketMakingRiccati, AlmgrenChriss}` are the same theme as the new `Execution/`, and the
   README already lists them in one bullet across two directories. [#321]
5. **`docs/bridges.md` has no entry for the Foundations→`Execution/` seam**, and would have fallen
   six entries behind had #212 landed. The catalogue is only useful if PRs update it. [retired: `Foundations/` is gone (the v2 layers)]
6. **Note for the next round:** CI runs `lake lint`, `lake build` does not. #212 was green natively
   and red in CI on 172 missing definition docstrings plus one dead `[IsFiniteMeasure P]`. The
   contributing guide should say `lake build && lake lint` in the checklist, not `lake build`. [done: `CONTRIBUTING.md` checklist]

## 2026-08-28 — corpus 369 — the backlog round: the bracket is adapted, and compensates `M²`

Executed against the previous round's ranked backlog, in its order. Items 1, 3 and 5 landed;
items 2, 4 and 6 were assessed and deliberately not attempted, each with a stated reason
(`docs/archive/roadmap-history.md` carries the reasons); item 7 stays conditional by its own terms.

Reviewed by this session against the eight lenses; single-reviewer, no agent panel.

### The standing first pass — prose against statement

The previous round's headline caveat was "`bracketRep` is **not** claimed adapted", written into
five artifacts. It is now false, and each was rewritten to say what *is* still out — no pathwise
quadratic variation, no bundled `Martingale` structure, no Doob–Meyer — rather than simply
deleted. The dated records (the 2026-08-27 roadmap phase and this file's 2026-08-27 entry) were
left as they were: they record what was open *then*, and editing them would make the history
claim knowledge it did not have.

Checked in the overstating direction on the new claims. `condExp_sq_sub_bracket` is the
conditional-expectation identity, not `Martingale (fun t ω ↦ M_t ω ^ 2 − ⟨M⟩_t ω) 𝓕 μ` — the
`Lp`-valued `M` supplies only a.e. adaptedness — so no artifact says "is a martingale" without the
qualifier, and the corpus `name` states the identity rather than the slogan. `bracketProcess` *is*
now `Adapted`, which is a genuine strengthening and is claimed as one; note that `Adapted` in this
scope means `Measurable[𝓕 i]`, with `StronglyAdapted` the strongly-measurable variant — the
statement proved is the measurable one.

And in the understating direction: the previous round's `condExp_bandGen_second_moment` docstring
said the two right-hand sides "agree by inspection … not proved here". `bracketRep_bandGen` now
proves it, so that sentence became an understatement and was replaced.

### Upgrades executed

* **The blocker was re-derived rather than accepted** (first principles, architectural
  ingenuity). "Predictability does not give progressive measurability at this pin" was recorded as
  a scope decision; it is true as stated but it is not the obstruction. The obstruction dissolves
  once the statement is made *local*: predictable sets traced onto a band `(a,b] × Ω` are
  `Borel(ℝ≥0) ⊗ 𝓕_b`-measurable, because on a generator the **left** endpoint decides. A standing
  scope note is a hypothesis about difficulty, and this round is the second in a row where
  re-deriving one paid for itself.
* **The trace is a σ-algebra, so no `MeasurableSet` induction was needed** (idiomatic register).
  Constructing `traceAlg : MeasurableSpace (ℝ≥0 × Ω)` — the sets whose band-intersection is
  measurable — turns the whole statement into `generateFrom_le` over the predictable generators,
  which is the repo's existing idiom (`ItoIntegralL2Dense.itoOrthRect` reads the same way). The
  first draft used `induction hS with | basic … | compl …` and did not elaborate.
* **The instance-swapping step was factored out rather than worked around**
  (`measurable_integral_section`, stated over a bare type with a bare `m`). `letI : MeasurableSpace
  Ω := 𝓕 b` is unusable while any `μ`- or `mΩ`-typed term is in scope; isolating the one step that
  needs it into a lemma with neither made it a two-line proof.
* **The one caveat the previous round shipped was retired** (`bracketRep_bandGen`), so the witness
  and the general theorem are now the same statement rather than the same shape.
* **The blueprint spine grew by the two nodes this axis was missing**
  (`thm:conditional-bracket`, `thm:bracket-compensator`); the graph is regenerated, not hand-drawn.

### Concerns recorded, not resolved

* The gradient on lens 8 is unchanged and now sharper: `⟨M⟩` is `∫φ²`, and calling it *the*
  quadratic variation still requires the partition limit (backlog item 1 below). The compensator
  identity makes the naming much more defensible — a compensator of `M²` is what `⟨M⟩` is *for* —
  but it is not the same theorem as `[M] = ⟨M⟩`.
* `M² − ⟨M⟩` cannot be packaged as `Martingale` while `M` is `Lp`-valued. The workaround exists in
  the library (`MarketCompletenessInPrice.pricePathCondExp` rebuilds the process from `μ[· | 𝓕_t]`
  to get pointwise adaptedness); applying it here is backlog item 2 and would make the slogan
  literally true in Lean.

### Ranked backlog

| rank | item | owner |
|---|---|---|
| 1 | **Pathwise quadratic variation**: identify `bracketProcess` with a limit of sums along partitions — what would make "bracket" mean `[M]` rather than `∫φ²`. Multi-phase: needs an approximation argument along partitions for a general `L²` integrand, which the tower does not yet supply | unassigned |
| 2 | Package `M² − ⟨M⟩` as a bundled `Martingale` by rebuilding `M` from `μ[· \| 𝓕_t]`, as `pricePathCondExp` does — turns the identity into the slogan | unassigned |
| 3 | #199 — collapse `simpleAssemblyHorizon` (carried; assessed this round as a high-regression pure refactor that should not ride with proof work) | unassigned |
| 4 | #194 — drift term in the Itô-process price (carried; belongs to the HJM seam) | unassigned |
| 5 | Lift `lpNorm_sq_eq_lintegral_enorm_sq` to `LpMulIsometry` when a second consumer appears (carried) | unassigned |

### Evidence/context

Mechanical floor: `lake build MathFin MathFin.Blueprint blueprint_export` (9013 jobs) + `lake lint`
green in-container with the daemon down; `pytest` 50/50; `axiom_audit_gen --write` at 329 guards
and byte-stable; `formalization_yaml --write` regenerated; blueprint regenerated from
`blueprint_export` (35 nodes + 1 declared frontier); ledger 369/369 fresh; no `sorry`. Two new curated `AxiomAudit` pins
(`bracketProcess_adapted`, `condExp_sq_sub_bracket`).

Process note carried forward: every Lean iteration this round ran as `lake build <module>` with the
daemon down — 3–4 s per cycle for a leaf module against 10+ minutes in the memory-bound daemon.

## 2026-08-27 — corpus 368 — the bracket is conditional, and the route that was dropped

`PointwiseBracket.condExp_band_second_moment` closes the rung part 1 opened:
`μ[(M_b − M_a)² | 𝓕_a] =ᵐ μ[⟨M⟩_b − ⟨M⟩_a | 𝓕_a]` for `M = φ●B` on `[0,T]` and `a ≤ b ≤ T`, with
the bracket increment `bracketRep`, the ω-wise `∫_a^b φ_u(ω)² du` of the `Lp` class's own
predictable representative. One corpus entry, `sc-bracket-conditional` (`full`); 367 → 368.

Reviewed by this session against the eight lenses; no multi-agent panel was run (agents were out
of scope for the session), so the judgment below is single-reviewer and should be read as such.

### The standing first pass — prose against statement

Five places said the conditional form "stays unclaimed": `docs/coverage.md`, `docs/leaps.md`
(prose and the landmark table), `docs/mathematical-architecture.md`, and `docs/bridges.md`'s
`CHAIN` row. Each was true when written and is false now; each was rewritten to point at the
theorem rather than deleted, so the record of what was open *when* still reads correctly.

The module docstring needed more than an update. Its `## Route` section described the pair
identity / density / ε-extension as settled design — for a proof that now does not exist. Prose
describing an unwritten proof is the same failure in a different tense, so the section was
replaced by the route actually taken, and by an honest account of what the landed part-1 material
is now *for*.

Checked in the understating direction too (the 2026-08-17 lesson): the theorem's right-hand side
is `μ[bracketRep | 𝓕_a]`, a conditional expectation, and every description says exactly that. It
is not a weakening of the textbook statement — classically the bracket increment is
`𝓕_b`-measurable and the conditional expectation is the assertion — but the *reason* differs here
(this file does not prove `bracketRep` adapted at all), and `formalization_scope` records that
difference rather than letting the shared shape hide it.

### Upgrades executed

* **The route was replaced, not implemented** (architectural ingenuity, first principles,
  beautiful math). The design of record was polarise → generators → density → ε, roughly 800
  lines, of which about 200 were already written. It was dropped on a two-line observation: a
  conditional-expectation identity *is* an identity of `𝓕_a`-set integrals, and on such a set
  `𝟙_F` is a bounded `𝓕_a`-measurable factor — so `itoIntegralCLM_smulAdapted`, the locality
  lemma built for the *first* moment, folds it back inside one Itô integral, and `𝟙_F² = 𝟙_F`
  makes the square free. Both sides then meet at `∫_{(a,b]×F} φ²`, one by the isometry and one by
  Tonelli. About 200 lines, and the proof states the reason rather than grinding it out.
* **Half-finished work was deleted rather than finished** (zero slop). `condExp_pair_overlap` —
  nested and partial overlaps, three increment splits, four kernel applications — is not in the
  tree. Nothing would have consumed it.
* **The dropped route's landed half was kept *and given consumers*** rather than left orphaned:
  `condExp_increment_sq_of_adapted` reaches a case the general theorem cannot (it asks only that
  the coefficient be integrable against the increment, where feeding one through an `L²(trim_T)`
  integrand requires it bounded), and `condExp_bandGen_second_moment` is the reading on the
  integrands one can write down, consuming `eval_bandGen`.
* **Each a.e. argument stays on its native side** (idiomatic register, concept clarity):
  representatives are compared under `trim_T`, and ω-sections are taken only of one explicitly
  written integrand (`bandSq`), never of an `Lp` class — so the Fubini-on-null-sets detour that
  "for a.e. ω, for a.e. u" would have forced never appears.
* **A duplicated computation was lifted in the cleanup pass**: the four-line indicator case
  analysis and the restrict-intersect rewrite each appeared twice, and became `bandSq_section` and
  `restrict_timeMeasureHorizon`.
* **The one orphan was given a consumer rather than kept or deleted.** `bandGen_support` (the
  generator vanishes before its left endpoint) was the dropped route's entry point and had no
  reader. It is exactly the hypothesis `ItoIntegralLocality`'s time-locality consumes, so adding
  its mirror `bandGen_support_after` pins the elementary integral as a *process*: `0` up to `c`
  (`itoProcessCLM_bandGen_eq_zero`) and the explicit `Z·(B_d − B_c)` from `d` on
  (`itoProcessCLM_bandGen_eq_increment`). That in turn let `condExp_bandGen_second_moment` be
  restated on the *increment* `M_b − M_a` rather than on the terminal integral, so its left-hand
  side is now literally `condExp_band_second_moment`'s — which is what makes it a witness that the
  abstract identity says the classical thing here, rather than a differently-shaped sibling. It
  stays an *independent* derivation, because the step that would make it a corollary — evaluating
  `bracketRep` on this integrand as `Z²·(d−c)` — is not formalised; that gap is stated in the
  docstring and is backlog item 3.

### Concerns recorded, not resolved

* The gradient on lens 8 that this round does *not* move: `bracketRep` is an integral of a chosen
  representative, and "bracket" is still a name for it. What would earn the name in full is the
  partition-limit identification; that is backlog item 2, and until it lands the honest reading is
  "the conditional second moment is the expected `∫φ²`", not "`⟨M⟩` is the quadratic variation".

### Ranked backlog

| rank | item | owner |
|---|---|---|
| 1 | The **adapted** bracket process: `t ↦ ∫₀ᵗ φ_s² ds` progressively measurable, so the increment is `𝓕_b`-measurable and `M² − ⟨M⟩` can be stated as a martingale | unassigned |
| 2 | **Pathwise quadratic variation**: identify `bracketRep` with a limit of sums along partitions — what would make "bracket" mean `[M]` rather than `∫φ²` | unassigned |
| 3 | Evaluate `bracketRep` on a band generator (`= Z²·(d−c)`), which turns `condExp_bandGen_second_moment` from an independent witness into a corollary — needs the trim→product→ω-section a.e. transfer | unassigned |
| 4 | #199 — collapse `simpleAssemblyHorizon` (carried) | unassigned |
| 5 | Regenerate `docs/blueprint.md` (carried) | next session |
| 6 | #194 — drift term in the Itô-process price | unassigned |
| 7 | Lift `lpNorm_sq_eq_lintegral_enorm_sq` to `LpMulIsometry` when a second consumer appears (carried) | unassigned |

### Evidence/context

Mechanical floor: `lake build MathFin` (9000 jobs) + `lake lint` green in-container with the
daemon down; `pytest` 50/50; `axiom_audit_gen --write` at 328 guards and byte-stable;
`formalization_yaml --write` regenerated; ledger 368/368 fresh; no `sorry`. One new curated
`AxiomAudit` pin (`PointwiseBracket.condExp_band_second_moment`).

Process note worth carrying: the daemon was the wrong tool for this file. At ~600 lines of measure
theory it walks the REPL into its 6 GB cap, and a check that should take minutes takes ten and then
dies and silently retries; the same file builds in 4–15 s under `lake build` with the daemon down.
The iteration loop for the second half of this session was `lake build` + `lake lint`, which is
also the gate that counts (`autoImplicit false`, where the daemon has it true — two identifier
errors in this work were invisible to the daemon and hard errors in the build). Recorded in
`docs/patterns.md`.

## 2026-08-25 — corpus 367 — the pointwise bracket rung, part 1: conditional kernels and band generators

New Foundations depth, no corpus growth: `Probability/Martingales/PointwiseBracket` starts the rung above
#200 — the *conditional* second moment `μ[(M_b−M_a)² | 𝓕_a] = μ[ωise ∫_a^b ⇑φ² du | 𝓕_a]`, which
`bracketMeasure` (integrating ω out) cannot state. Landed: the four conditional Brownian kernels
(increment zero-mean; squared increment → elapsed time; tower+pull-out upgrades to `𝓕_a`-adapted
coefficients) and the single-band generators (`bandGen`, built on Degenne-side `stepSP`) with
representative (`coeFn_bandAssembly`), support, and explicit-increment evaluation (`eval_bandGen`).

### The standing first pass — prose against statement

The module docstring states exactly what is proved and names the three unlanded steps (pair
identity / density / extension) as recorded design, not results. No headline identity is claimed
yet — deliberately, since claiming it in prose before the Lean exists is precisely the failure
mode this pass exists for.

### Design decisions worth recording

* **The generator is `stepSP`'s assembly, not an `smulAdapted` wrapper**: the first draft wrapped
  a constant-one band in `smulAdapted`, which double-scales by the coefficient; `ItoIntegralBrownian.stepSP`
  already packages the single-band process with its explicit evaluation (`itoSimple_stepSP`), so the
  wrapper (and an entire Finsupp-surgery detour through `iocSPHorizon`) deleted itself.
* **The tower property needed a σ-finiteness shim**: `condExp_condExp_of_le` wants
  `SigmaFinite (μ.trim hm)` for natural-filtration sub-σ-algebras; supplied as a private instance
  (`isFiniteMeasure_trim` + `toSigmaFinite`). Instances with explicit leading binders are invisible
  to typeclass search — the shim's binders had to be implicit.
* **K3/K4 carry `_hprob : IsProbabilityMeasure μ` explicitly**: their proofs consume the shim, so
  the probability instance must be in scope even though the statements don't mention it.

### Ranked backlog

| rank | item | owner |
|---|---|---|
| 1 | Pointwise bracket part 2: pair identity (disjoint/nested/partial cases via kernels + increment splitting), then density (`setIntegral_eq_zero_of_orthogonal_pred` + clip trick) and ε-extension to the headline conditional form | next session |
| 2 | #199 — collapse `simpleAssemblyHorizon` (carried) | unassigned |
| 3 | Regenerate `docs/blueprint.md` (carried) | next session |
| 4 | #194 — drift term in the Itô-process price | unassigned |
| 5 | Lift `lpNorm_sq_eq_lintegral_enorm_sq` to `LpMulIsometry` when a second consumer appears | unassigned |

### Evidence/context

Mechanical floor: `lake build` (9004 jobs) + `lake lint` green in-container (daemon down);
pytest 24/24; `axiom_audit_gen --write` byte-stable (327 guards); ledger 367/367 fresh (no corpus
change — the new module is not yet corpus-referenced); module checks 0 errors / 0 warnings /
0 sorries via daemon at `LEAN_ELAB_TIMEOUT=900`.

## 2026-08-24 — corpus 367 — the bracket earns its name (#200)

A one-issue proof session: `ItoIntegralAgainstMartingale.norm_sq_increment_eq_bracket` proves
`𝔼[(M_b − M_a)²] = ⟨M⟩((a,b] × Ω)` — the unconditional second moment of an increment equals the
bracket measure of its time band — with `itoIntegralCLM_bandRestrict` extracted from
`itoIntegralAgainst_elementary` (which now consumes it; it is wanted exactly twice). No corpus
growth: 367 entries, statuses unchanged.

### The standing first pass — prose against statement

The new docstrings state an *unconditional* identity and name what is not proved: no pathwise
quadratic variation, no conditional refinement. The module docstring, the `bracketMeasure`
def-docstring, and `docs/leaps.md` were all moved off "motivation, not a formalised
identification" onto "earned at the level of expectations, conditional form unclaimed" — checked
against the statement (`‖·‖²` on `L²(μ)` is indeed the second moment). The witness check
(standing since last round) was applied: neither new theorem introduces a hypothesis, so there
is nothing to exhibit.

One honest-scope observation recorded rather than papered over: at this tower's generality the
bracket measure integrates `ω` out, so the identity cannot distinguish a random bracket
`∫_a^b φ(s,·)² ds` from its expectation. That is exactly why the conditional refinement
(`𝔼[(M_b−M_a)² | 𝓕_a] = 𝔼[⟨M⟩_b − ⟨M⟩_a | 𝓕_a]`) stays out — it would force the pointwise,
adapted bracket process, which this file does not construct.

### Upgrades executed

- **#200 closed** (lens 1 + lens 5): the definition's name is now backed by the theorem the
  name was borrowed for, in the exact form the tower supports.
- **A duplicated derivation deleted**: `itoIntegralAgainst_elementary`'s inline band step became
  `itoIntegralCLM_bandRestrict`; net code shrank while adding a theorem.
- **A reusable idiom surfaced as a private lemma** (`lpNorm_sq_eq_lintegral_enorm_sq`):
  `‖W‖²_{L²} = (∫⁻ ‖W‖ₑ² ∂ν).toReal`, the bridge by which a second moment meets a measure of a
  set. Kept private until a second consumer exists — if #194 or any QV work needs it, lift it to
  `LpMulIsometry`.

### Ranked backlog out of this round

| rank | item | owner |
|---|---|---|
| 1 | Pointwise bracket process `t ↦ ∫₀ᵗ φ_s² ds` (adapted, increasing) + the conditional second-moment identity — the rung above #200 | unassigned |
| 2 | #199 — collapse `simpleAssemblyHorizon`, fixing the dependency direction | unassigned |
| 3 | Regenerate `docs/blueprint.md` (carried; the chain-rule tower edges are still missing) | next session |
| 4 | #194 — drift term in the Itô-process price | unassigned |
| 5 | Audit `trim_T`-specific lemmas for hidden measure-genericity (carried) | unassigned |
| 6 | #202 / #201 — small infra (ledger abort reporting; compose project-name collision) | infra slot |

### Evidence/context

Mechanical floor: `lake build MathFin` + `lake lint` green in-container (daemon down); pytest
24/24; `axiom_audit_gen --write` byte-stable (327 guards); ledger re-verified — 4 stale entries
(the downstream consumers of the changed module), all OK via the daemon, 367/367 fresh.

## 2026-08-17 — corpus 358 — coherence pass over the chain-rule tower

A review round that produced code. No corpus growth: the session's subject was what the previous
round *asserted* rather than proved, and what it duplicated.

### The standing first pass — prose against statement

The previous round ran this pass and corrected two overclaims. It missed a third, and this round
found it:

**`bracketMeasure` was named for a theorem the library does not have.** The module docstring said
"`M` is a continuous `L²` martingale whose bracket is `d⟨M⟩ = φ² ds ⊗ dμ`". The repo constructs no
quadratic variation of `M`, and pathwise continuity lives in a different module. `bracketMeasure`
is *defined* as `φ²·trim_T`; "bracket" is a name. The docstrings and `docs/leaps.md` now say that
in as many words, and point at what *is* proved — the isometry, and `bracketMeasure_mulLI`.

The lesson is about the pass itself, not the sentence. **A definition's name is a claim, and the
first pass was reading theorem statements against docstrings — not definition names against the
theory they borrow from.** A name is the most-repeated claim in a library: it appears at every call
site, and it is the one thing a reader takes on trust. Add definitions to the pass.

Conversely, one disclaimer came *out* honestly: `ItoIntegralAgainstMartingale`'s "the summed version
is not stated" paragraph was deleted because the summed version is now a theorem, not because the
wording softened.

### The finding the gate stack structurally cannot see

`PricingMeasureL2Density`'s theorems hypothesised `Martingale (pricePath …) 𝓕 Q`. `Martingale`
requires `Adapted` — `StronglyMeasurable[𝓕 t]` pointwise. `pricePath` is assembled from `Lp`
classes, whose representatives are strongly measurable for the *ambient* σ-algebra and only **a.e.**
measurable for the filtration. So nothing in the repo — not even `μ` — was known to satisfy that
hypothesis. The theorems were true, axiom-clean, `lake lint`-clean, ledger-fresh, and possibly
**vacuous**.

Every gate passed them, and no gate could have failed them: each one asks whether the proof is
sound, and this is a question about whether the *hypothesis is inhabited*. It is the exact dual of
the 2026-07-31 spurious-guard finding — that round found hypotheses the theorem did not need; this
one found a hypothesis nothing was known to meet.

The repo already knew this instinct: `MarketCompleteness.pricesGainsAtZero_self` exists for no other
reason. The price-side counterpart was simply not written. It is now
(`exists_density_price_martingale`), and the statements moved onto an abstract adapted `S` agreeing
a.e. with the price — which is the form `ContinuousMarket.IsEMM` had used all along, for exactly
this reason. **Instantiating an abstract-process hypothesis with an `Lp`-valued process is the
regression to watch for.**

*Proposed standing check, cheap:* for every new hypothesis of the form "X is a martingale / is
adapted / satisfies P", ask whether the repo exhibits one. If not, either produce a witness or say
in the docstring that none is known. This is a five-minute question and it caught a live one.

### Upgrades executed

- **A duplicated proof deleted by generalising to the widest measure** (lens 3, lens 4).
  `uncurry_ae_eq_sum_rectTerm` had been restated against a second measure with four load-bearing
  lines copied verbatim. The only fact used is that the measure charges the time origin nothing —
  not finiteness, not the product structure, **not even the σ-algebra**. Generalising over the
  `MeasurableSpace` as well as the measure is what let a *trimmed* measure reuse it, and is the part
  that is easy to miss.
- **A definition deduplicated toward the smaller signature** (lens 3). `rectTerm` and
  `elemIntegrand` were the same function. The dedupe direction is not seniority — it is toward the
  definition with fewer irrelevant parameters. `elemIntegrand` mentions neither driver nor
  filtration, so it is now the primitive and `rectTerm` its `rfl`-equal instance. Closed #197.
- **The uniqueness clause now names no stochastic integral** (lens 1, lens 7).
  `itoIntegralAgainst_unique_of_riemannStieltjes` takes agreement with the written-out sums
  `∑ₚ V(p)·(M_{p.2} − M_{p.1})`. A characterisation whose hypothesis mentions the object being
  characterised is a weaker thing than it looks, and the previous round said so honestly rather than
  fixing it. Closed #195.
- **A derivable hypothesis deleted from five theorems and the corpus** (lens 3). `hDmeas :
  Measurable ⇑D` is `(Lp.stronglyMeasurable D).measurable` — a fact the same tower used four times
  elsewhere. It had shipped into `gir-pricing-measure-density`'s published statement. `hD` also went
  from pointwise to a.e., which is what makes it satisfiable for a class you did not construct.
- **The construction shown closed under itself** (lens 8). `sqWeight_sqWeight` — densities multiply —
  gives `bracketMeasure_mulLI`: `d⟨ψ●M⟩ = ψ² d⟨M⟩`. Two lines of content for the statement that the
  tower does not need a new construction at each level.
- **Three deferrals filed rather than silently dropped** (#199, #200, #201), each with the reason it
  was not done in-session.

### The lenses, as gradients

1. **Inspired math.** *Exemplar:* `d⟨ψ●M⟩ = ψ² d⟨M⟩` proved by observing that `withDensity`
   composes. *Upgrade (HIGH):* the bracket is still only a name — #200 makes it earn one via
   `𝔼[(M_b − M_a)²] = ⟨M⟩((a,b]×Ω)`, which is reachable from the isometry today.
2. **Coherence.** *Exemplar:* `martingale_condExp` and `martingale_const` consumed rather than
   re-derived; the adapted price is Mathlib's conditional expectation, not a bespoke object.
   *Upgrade (MED):* `simpleAssemblyHorizon` is now a special case of `simpleAssemblyOfMeasure` with a
   worse proof (#199) — the dependency runs the wrong way and wants a downward move.
3. **Zero slop.** *Exemplar:* three deletions this round (a copied proof, a duplicate definition, a
   derivable hypothesis) and no additions that lacked a consumer. *Upgrade (MED):* the corpus still
   carries `formalization_scope` prose that repeats module docstrings nearly verbatim; one of them
   should be the source.
4. **Architectural ingenuity.** *Exemplar:* generalising a lemma over its `MeasurableSpace` so a
   trimmed measure can consume it. *Upgrade (MED):* the same question is owed of the other
   `trim_T`-specific lemmas in `ItoIntegralCLM` — how many are secretly measure-generic?
5. **First principles.** *Exemplar:* the vacuity finding came from asking what `Martingale` actually
   requires, rather than from any tool. *Upgrade (HIGH):* make the witness question a standing check,
   per the proposal above.
6. **Idiomatic register.** *Exemplar:* `bracketMeasure_mulLI` is a bare proof term — forced, since
   both `rw` and `show` fail on a `def`-vs-`sqWeight` motive, and also correct by house style.
   *Upgrade (LOW):* three `rw [thedef]` sites were fixed reactively this round; a grep for
   `rw [` immediately followed by a local `def` name would find the rest before the build does.
7. **Concept clarity.** *Exemplar:* the module docstring now states what `bracketMeasure` is and is
   not, in the place a reader meets it. *Upgrade (MED):* `docs/blueprint.md` has not been regenerated
   since the tower landed; the new uniqueness edge is not in the graph.
8. **Beautiful math.** *Exemplar:* the price's adapted version is not a repair — `μ[X | 𝓕_t]` is the
   *right* object, and the `Lp` process was always the convenient shadow of it. *Upgrade (MED):*
   `pricePathCondExp` and `ItoIntegralProcessContinuousModification.itoContinuousMod` are two
   modifications of the same process built for different reasons; whether the continuous one is
   adapted, and so subsumes this one, is not known and is worth asking.

### Ranked backlog out of this round

| rank | item | owner |
|---|---|---|
| 1 | Witness check as a standing pass (lens 5) — five minutes, caught a live vacuity | next session |
| 2 | #200 — let `bracketMeasure` earn its name | unassigned |
| 3 | #199 — collapse `simpleAssemblyHorizon`, fixing the dependency direction | unassigned |
| 4 | Regenerate `docs/blueprint.md` (lens 7) | next session |
| 5 | Audit the other `trim_T`-specific lemmas for hidden measure-genericity (lens 4) | unassigned |
| 6 | #201 — compose project-name collision (infra; schedule with a pin bump) | unassigned |

## 2026-08-16 — corpus 358 — the Itô chain rule, the integral against a price, and the pricing measure

### The standing first pass — prose against statement

Two claims in this session's own prose outran their statements and were corrected before the work
was committed, both caught by reading the docstring back against the theorem rather than by any gate:

1. `ItoIntegralAgainstMartingale`'s module docstring said uniqueness pins the map among "continuous
   linear maps agreeing with those sums". It does not: `itoIntegralAgainst_unique` takes agreement
   with `itoIntegralAgainstCLM` **on simple processes**, and the Riemann–Stieltjes identity is proved
   for a *single band*. The docstring now says exactly that, and says the summed version over a
   general simple process is not stated — only the `Lp` decomposition it would follow from. The same
   disclosure is in `sc-ito-integral-band`'s `formalization_scope`.
2. `PricingMeasureL2Density` presented `|𝔼_Q[X]| ≤ ‖X‖‖D‖` as if it were a lemma of the file.
   Continuity actually comes from `innerSL` being a CLM. Reworded to say so.

A third correction is not prose but its structural cousin: `measure_eq_of_density` carried `Q ≪ μ`
beside the density hypothesis, which *derives* it. That is the spurious-guard class from the
2026-07-31 round, and it was removed rather than shipped — the theorem now takes only what it needs.

Every other new `description` and `formalization_scope` was read against its statement. The scopes
state, in the same field as the claim: that square-integrability of the density is not removable by
this argument; that the price is driftless; that `σ ≠ 0` a.e. is used; that only `complete ⟹ unique`
is delivered; and that `Q = μ` holds **on `𝓕ᴮ_T`** and says nothing off it.

### Upgrades executed

- **The seam is finished, not merely extended.** Leap 5 shipped with a named hypothesis on top of it,
  and six documents recorded the same missing primitive. `PricesGainsAtZero` is now a *conclusion*
  under a square-integrable density (lens 5: the hypothesis no longer secretly contains the
  conclusion — it is derived from `S` being a `Q`-martingale).
- **A hypothesis weakened instead of an argument duplicated** (lens 3). The design called for porting
  a 150-line π-λ induction to a second measure. The core only used *integrability*, so the weight
  moved into the integrand (`h := f²·g`, which is `L¹` and generally not `L²`) and the core's
  hypothesis was restated. One argument, two consumers, no copy — directly against the standing
  backlog item on duplicate statements.
- **A spurious hypothesis found by exposure** (lens 3). De-privatising `increment_integrable` put it
  in front of `lake lint`, which showed it never used `IsProbabilityMeasure` — nor `IsFiniteMeasure`.
  The binder is gone.
- **The nondegeneracy hypothesis is the sharp one** (lens 1). Replication in the price needs only
  `σ ≠ 0` a.e., not a uniform lower bound, because the bracket-weighted norm rescales:
  `‖ψ‖²_{L²(⟨S⟩)} = ∫(φ/σ)²σ² = ‖φ‖²`. A uniform bound would have been a real restriction on the
  model, and was the obvious thing to assume.
- **An upstreaming candidate isolated** (lens 2). The `p = 2` multiplication isometry
  `L²(f²·ν) →ₗᵢ L²(ν)` is absent from Mathlib at *any* `p` (verified: `withDensitySMulLI` is `p = 1`,
  where density and multiplier coincide; loogle finds nothing for `eLpNorm`/`withDensity`). It lives
  in its own file, stated generically, tagged as an upstreaming candidate.

### The lenses, as gradients

1. **Inspired math.** *Exemplar:* the whole integral against `M` obtained by transport — the isometry
   and the domain fall out, and the from-scratch route's hardest step (the conditional bracket
   identity) is never needed. *Upgrade (MED):* the same transport should give the integral against
   any `M` whose bracket is absolutely continuous with a *named* density, once a second such `M`
   exists; today `φ●B` is the only producer, so the generality has no consumer and was correctly
   not built.
2. **Coherence.** *Exemplar:* `SimpleProcess.coe_bounded`, `uncurry_ae_eq_sum_rectTerm` and
   `measurable_afterFactor` were consumed rather than re-derived; `rectTerm` turned out to be
   literally our `elemIntegrand`. *Upgrade (HIGH):* Degenne's `IsRiemannStieltjesExtension` /
   `IsStochasticIntegral` is the right frame for our uniqueness clause and exists only on
   `v4.33.0-rc1`. Instantiating it at the next **stable** pin would replace a bespoke
   uniqueness-by-density with the ecosystem's characterisation.
3. **Zero slop.** *Exemplar:* the `dite` in `bandLp`, which makes the summand total so the `Finset`
   sum is over a non-dependent function — the alternative was threading membership proofs through a
   dependent sum. *Upgrade (MED):* `elemIntegrand` and `ItoIntegralL2.rectTerm` are the same
   function under two names. One should be defined as the other, or one retired.
4. **Architectural ingenuity.** *Exemplar:* one density theorem serves both the uniqueness clause of
   layer (a) and the limit argument of layer (c) — the structural reason this route was chosen over
   the alternatives, and it held. *Upgrade (MED):* `bracketMeasure` is a `def` that neither instance
   search nor `rw` unfolds, which cost a `haveI` at one call site and a type ascription at another.
   Either make it reducible or give it the small API (`_eq`, the instance in both forms) that stops
   the friction recurring.
5. **First principles.** *Exemplar:* the pricing-measure argument uses **no stochastic integration
   under `Q`** — band, sum, density, and a martingale-increment lemma that predates the phase.
   *Upgrade (LOW):* the driftless price is an honest restriction, not a hidden one, but the drift
   extension is what would let the same argument speak about a general Itô-process price.
6. **Idiomatic register.** *Exemplar:* `mulLM` / `mulLI` split the linear map from its isometry
   exactly as the tower's own `itoProcessLM` / `itoProcessCLM` do. *Upgrade (LOW):* `lake lint`
   rejected `simpleAssembly_ν`; it was renamed rather than added to `nolints.json`, which is the
   right call, but the file's siblings (`simpleAssemblyHorizon`, `iocSPHorizon`) are all exemptions. The
   convention should be settled one way.
7. **Concept clarity.** *Exemplar:* "defining `∫ψ dM` by a formula proves nothing on its own; what
   earns the name is the elementary identity" — the docstring states the epistemic status of its own
   construction. *Upgrade (MED):* `ItoIntegralAgainstMartingale` is now ~380 lines carrying the
   construction, the band identity, the decomposition and uniqueness. Splitting the band/decomposition
   half into its own file would keep the daemon loop fast and the reading order clearer.
8. **Beautiful math.** *Exemplar:* "the weight moves into the integrand" — one sentence, and a
   150-line port evaporates. *Upgrade (MED):* the same move may retire other weighted-space work
   before it is written; it deserves to be the first thing tried whenever a measure-change appears in
   a hypothesis rather than a conclusion.

### Ranked backlog

1. **[HIGH, carried — now three rounds] Run the actual three-agent panel, or amend the protocol.**
   This round did not run it either: the maintainer reviewed alone. Three consecutive deviations is
   no longer an exception, it is the actual practice, and the protocol should either be enforced or
   rewritten to describe what is really done. Recommend amending it to "maintainer review, with a
   panel required for whole-repo rounds" — that is honest and still keeps the panel where it earns
   its cost. [retired: later reviews ran the panels]
2. **[HIGH, carried] A duplicate-statement detector.** This round produced a new instance to find:
   `elemIntegrand` vs `ItoIntegralL2.rectTerm`, the same function twice
   ([#197](https://github.com/formal-applied-math/formal-mathfin/issues/197)). A normalise-and-hash pass
   over definition bodies would have caught it in seconds. [done: #197]
3. **[MED] Instantiate Degenne's `IsStochasticIntegral`** at the next stable pin, retiring the
   bespoke uniqueness clause (lens 2). Blocked on `v4.33.0` leaving RC —
   [#196](https://github.com/formal-applied-math/formal-mathfin/issues/196). [done: `StochasticIntegralCharacterisation.lean`]
4. **[MED] The summed band identity** ([#195](https://github.com/formal-applied-math/formal-mathfin/issues/195))**.** State `∫ V dM = ∑ᵢ Vᵢ·(M_{tᵢ₊₁} − M_{tᵢ})` for a general
   simple process, which the `Lp` decomposition now makes routine, and restate
   `itoIntegralAgainst_unique` against written-out Riemann–Stieltjes sums — the form the docstring
   currently has to disclaim. [done: #195]
5. **[MED] The drift term** ([#194](https://github.com/formal-applied-math/formal-mathfin/issues/194)), `S = S₀ + ∫b ds + (σ●B)`, reusing `DriftProcessModification`. It is what
   the HJM bond dynamics (#146–#150) need, and it generalises this phase's price. [done: `PricePathDrift.lean`]
6. **[MED] Give `bracketMeasure` its API** so the `def`-opacity friction stops recurring (lens 4). [done: #200]
7. **[LOW] Upstream the general-`p` multiplication isometry** `L^p(‖f‖ᵖ·ν) →ₗᵢ L^p(ν)` (lens 2). [#315]
8. *(Carried, unchanged:)* Clark–Ocone (#182); the vector driver (#180); the second-FTAP converse
   (#181), which this phase narrows the gap to but does not touch; the discrete general-Ω DMW crown;
   the 2D covariation Itô tower (#48); Girsanov `L²`/Novikov. [#182]

### Evidence

Mechanical floor: `lake build MathFin` + `lake lint` green; `pytest` 48/48; ledger 358/358 fresh
(31 entries re-verified after the `ItoIntegralCLM`/`ContinuousMarket` edits, then 5 new rows, zero
failures); `AxiomAuditGen` regenerated at 318 guards; seven new curated axiom pins, all
`[propext, Classical.choice, Quot.sound]`; no `sorry`; `formalization.yaml` regenerated.

Not a panel finding but worth recording as method: the daemon's readiness signal lied twice in this
session — `docker compose logs | grep READY` matched a **stale** READY from before a restart, and a
`lean-check` against it returned nothing. The only sound check remained the functional one (poll
`lean-check` until it answers), which is what the daemon memory already says. The cheap signal is
cheap because it is wrong.

## 2026-08-07 — corpus 351 — naming the Itô integrand, and a systematic prose-vs-statement audit

Scope: the `#183` chain (`ItoFormulaTD`/`…Localized`/`…ItoProcess`/`…GBM`), the follow-on audit the
user asked for after two prose overstatements turned up in one day, and the `ItoFormulaCLM` /
`ItoIntegralRiemannBridge` work that audit forced. Corpus **351**, unchanged — no entries added,
seven strengthened or corrected. This is a single-reviewer pass, not the three-agent panel; the panel
is still owed at the next proof session (carried from the last round, which owed it too — see the
backlog).

### Upgrades executed

1. **The Itô chain names its integrand** (#183, PR #189). Every rung from `ito_formula_td_L2_bddDeriv`
   to `discountedGBM_eq_itoIntegral` states `gfx =ᵐ [the integrand]`, ending at `σ·Ŝ(·)`.
2. **The `C²` sibling, found by the audit, not by the issue.** `sc-thm-7.1.1` had exactly the same
   defect one tower over: its description wrote `∫₀ᵗ f'(B_s) dB_s` while the statement said `∃ gf'`.
   Fixed by carrying the conjunct through `itoIntegralCLM_of_bdd_cont → ito_formula_L2_bddDeriv →
   _mk`. The TD bridge had exposed the identification since it was written; the untimed one never did.
3. **Two forgetful wrappers merged away.** `ito_formula_td_L2_bddDeriv_explicit` + its conjunct-dropping
   wrapper are one theorem now.
4. **`ae_fst_mem_Ioc_trimMeasure` existed six times.** One private lemma in `ItoIntegralLocality`,
   four inline `have`s (`ItoIntegralRiemannBridge`, `…TD`, `…Adapted`, `SimpleProcessPartition`), and
   the public one I added *yesterday* in `ItoIntegralCLM` without noticing the other five. All five
   duplicates retired.
5. **Four descriptions corrected** where they claimed the textbook theorem and the entry delivered
   less: `cm-thm-4.3.10` (`L^p` convergence not delivered — a.s. along ℕ plus in-measure in real time
   is), `sc-thm-8.2.5` (uniqueness only, not existence), `sc-thm-7.4.5` (constant `σ`, not `σ(s)`),
   `sc-thm-9.2.1` (the Feynman–Kac identification, not uniqueness of a bounded classical solution).
6. **The gate**: `test_values.py::test_prose_does_not_outrun_statement`, plus the standing first pass
   in this file's protocol and in `CLAUDE.md`.

### The lenses, as gradients

**1 Inspired math.** *Exemplar:* the identification argument. `L²` convergence gives a.e. convergence
only along a subsequence, which reads like a weakness and is exactly enough — and the pointwise input
is not analysis at all, just the observation that the truncation goes inert at each point once
`n ≥ |B|`. The `L²` membership of `f_x(·,B)` then falls *out* of the identification instead of being
its prerequisite. *Upgrade (MED):* `ae_eq_of_tendsto_Lp_of_tendsto` is `private` with one consumer.
The second consumer promotes it; if a third appears it wants a real home and a Mathlib-shaped name.

**2 Coherence.** *The finding, and it is the headline again.* Last round's headline was three general
lemmas stranded in application files. This round: the *same* fact written six times, and I added the
sixth. The last round's own recorded lesson did not prevent it, because nothing looks for duplicates —
I wrote a lemma without grepping for its statement first. *Upgrade (HIGH):* a duplicate-statement
detector. A cheap version — normalise whitespace on each `have h : <prop> := by` and each lemma
conclusion, hash, report collisions across files — would have caught all five. This is the highest-value
item on the backlog because it is the one failure this repo keeps repeating.

**3 Zero slop.** *Exemplar:* `discountedGBM_eq_itoIntegral`'s proof is four lines and every one is the
mathematical step. *Finding, fixed:* the `hsupp` copies were slop by the strict definition —
"duplicated sub-derivations". *Upgrade (LOW):* `ito_formula_itoProcess` now mixes a bulleted goal with
an unbulleted one after `refine ⟨gfx, ?_, ?_⟩`. Idiomatic, but the file would read better with both
bulleted; costs a re-indent, worth folding into the next touch.

**4 Architectural ingenuity.** *Exemplar:* the conjunct rides the existing `∃` rather than spawning a
parallel `_explicit` tower — six statements got stronger and no new names appeared. *Upgrade (MED):*
`ito_formula_expBrownian` is strengthened and has no consumer at all, corpus or library. Keep it (it
is the pedagogical rung), but it is the kind of thing that should be *either* consumed *or* deleted
within a phase or two.

**5 First principles.** *Exemplar:* nothing in the chain is assumed; each rung derives its conjunct
from the rung below, and `cutoff_bddDeriv` derives it from a theorem that already knew it. *Finding,
open:* `sc-thm-9.1.8` is honestly labelled `reduced_core` and its docstring says "specification", but
its hypothesis is a structure (`GirsanovGeneral`) that bundles what the conclusion reads off. That is
the reduced-core shape working as intended and disclosed — but it is worth stating plainly in the
entry that the structure is the hypothesis, since "specification" is doing quiet work.

**6 Idiomatic register.** *Exemplar:* `{mα : MeasurableSpace α}` as a plain implicit, matching
Mathlib's own measure-theory convention — which is *why* our helper composes with a trim measure at
all; instance-implicit would have synthesized `Prod.instMeasurableSpace` and failed. *Upgrade (LOW):*
`ae_fst_mem_Ioc_trimMeasure` is a mouthful; a Mathlib reviewer would want
`trimMeasure.ae_fst_mem_Ioc` or similar once it has a namespace worth dotting into.

**7 Concept clarity.** *This is the round's weak lens, and the reason the user asked for the audit.*
Six separate places said more than their Lean did. The pattern is not carelessness, it is structural:
prose is written to describe the theorem the author has in mind, and when the statement lands weaker,
nothing re-reads the prose against it. *Upgrade (executed, partial):* the mechanical gate and the
standing first pass. *Upgrade (HIGH, open):* **`description` has two incompatible jobs.** For 36
entries it is the textbook target; for the rest it is the delivered result; nothing marks which, and it
is published in the HF dataset. Either split the field (`textbook_statement` vs `description`) or
require every textbook-framed description to carry its delivered scope inline — the four I corrected
now do, ad hoc. 225 of 351 entries carry no docstring at all, so for those `description` is the *only*
prose and carries the whole weight.

**8 Beautiful math.** *Exemplar:* "the truncation is eventually inert at every point, and an `L²` limit
is an a.e. limit along a subsequence" — two sentences, no estimates, and the theorem falls out.
*Upgrade (MED):* the same eventually-inert observation should retire domination arguments elsewhere in
the localization files; `boundary_tendsto_L2` and `drift_tendsto_L2` still do dominated convergence
where pointwise eventual-constancy may be available.

### Ranked backlog

1. **[HIGH] A duplicate-statement detector** (lens 2). Six copies of one fact, and the round that
   recorded the lesson still produced the sixth. Normalise-and-hash lemma conclusions and `have`
   propositions; report cross-file collisions. Owner: next session's opening move. [done: `decl_index.py` duplicate-statement ratchet]
2. ~~**[HIGH] Split or discipline `description`**~~ **executed 2026-08-07.** One job: `description`
   states the theorem as the entry proves it. All 36 textbook-framed descriptions read against their
   statements — **15, i.e. 42%, overstated**, including a sign error (`mart-prop-2.5.5`), a stale
   description contradicting its own `full` status (`gir-thm-9.1.8`), a multivariate claim delivered
   in 1-D (`dist-thm-B.1.2-affine`), and `[B,B]_t = t` where the L¹-mean is what holds
   (`sc-thm-6.1.1`). Structural cause found and fixed: `formalization_scope` — the honest per-entry
   disclosure — existed on every entry and was **not** exported while `description` was, so the claim
   shipped and the disclosure stayed home. Both are published now. *Residual (LOW):* nothing
   mechanically checks a description against its statement; that is judgment and stays with the
   standing first pass. [done: 2026-08-07, `formalization_scope` exported]
3. **[HIGH, carried] Run the actual three-agent panel.** Two rounds running have deviated — last round
   ran eleven scoped passes, this round is a single reviewer. Both deviations were reasonable and both
   were the same deviation. The next proof session runs the panel or the protocol should be amended to
   say what we actually do. [retired: later reviews ran the panels]
4. **[MED] #182 — Clark–Ocone**, naming the *representation's* `φ`. #183 named the Itô formula's
   integrand; this is the harder and more valuable half, and it is what "state the delta of a general
   claim" actually needs. [#182]
5. **[MED] Audit the remaining 32 textbook-framed descriptions** (lens 7). I checked the five highest-
   risk and corrected four. The rest are unread against their statements. [done: all 36 textbook-framed descriptions read on 2026-08-07]
6. **[MED] Retire dominated convergence where eventual-inertness suffices** (lens 8). [retired: superseded by the ratchet counts]
7. *(Carried, unchanged:)* compose the `PricesGainsAtZero` guards (#186); the vector driver (#180);
   the second-FTAP converse (#181); the discrete general-Ω multi-period DMW crown; the 2D covariation
   Itô tower (#48); Girsanov `L²`/Novikov. [#186]

### Evidence

Mechanical floor: `lake build MathFin` + `lake lint` green; pytest 6/6 in `test_values.py` including
the new gate, full suite green; ledger re-verified; axiom pins hold; `AxiomAuditGen` byte-fresh at 308
guards.

The new gate was negative-controlled rather than trusted: reverting the three naming conjuncts in a
scratch copy made it fail with exactly those three ids. Its first draft did *not* have that property —
it accepted any `=ᵐ` after the `∃`, including the main identity, and so passed `sc-thm-7.1.1`, the very
entry the audit was chasing. A gate that cannot fail on the defect it was written for is worse than no
gate, because it launders the defect as checked.

**Checks that dissolved**: `gir-pricing-measure-unique` (prose says "uniqueness", statement is
`Q A = μ A` for arbitrary measurable `A` — that *is* the uniqueness); `mf-fixedincome-fra` ("the unique
fixed rate" is delivered by the `↔`); `mf-cash-or-nothing` / `mf-asset-or-nothing` (the "iff" is in the
payoff's definition, not a claimed equivalence); `pp-thm-3.3.5` (same); `sde-picard-existence-uniqueness`
(`∃!` on the Picard fixed point, and the docstring identifies fixed point with solution);
`sc-thm-9.1.8` (the `∃ v` *is* pinned, through a coercion the first regex could not see);
`mart-thm-2.4.6` (Doob `L^p`, description matches).
