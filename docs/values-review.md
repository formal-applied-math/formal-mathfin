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

## 2026-12-05 — corpus 1004, modules 949 — the second wave: the first wave's backlog, one market per model, the HJM bond at a fixed time

Four readers, two lenses each (1+8, 2+6, 3+5, 4+7), read `w2/integration`: main with five workstream
branches merged. They are probability (#713, #716), models (#717, #715), Itô (#714 and step one of
#700), market and rates (#300, #642, #706, #718, part of #598 and #320), and the HJM chain (#146,
#147, part of #148). The jumps branch (#712, #626, #628, #641) landed later and had a fifth reader
with all eight lenses. No reader found lost content or a hypothesis that hides the conclusion.
The questions put to them were settled as follows:
- The call greeks' `deriv` forms need strict positivity, and nothing true about the price is lost:
  at `K = 0`, `τ = 0` or `σ = 0` the old statements were signs of formulas that are not derivatives
  there.
- `hasEMMMultiState_iff_exists_isEMM` without `[NeZero N]` and `[IsProbabilityMeasure P]` is a true
  generalisation: at `N = 0` both sides are false.
- The jump-diffusion identifiability and incompleteness theorems lose `h₁`, `h₂` and `h0` as true
  generalisations, and Merton's put–call parity is no longer circular.
- `MonotonePutSolution` is the right bundle, since time monotonicity is not a theorem of the bare
  structure.
- `pv` is the function that builds the module instance `pvₗ` needs.

### The standing first pass

Thirteen places said more than their statement or named something stale; all were fixed.
- **Corpus descriptions (4).**
  - `mf-ftap-multi-state-measure-form` said the two FTAPs are shown to agree; the proof uses
    neither.
  - `mf-hjm-expected-discount` did not say that its determinism hypothesis, holding for every `s`,
    makes `F` vanish from `t` on, nor that no model is shown to satisfy all its hypotheses.
  - `mf-merton-put-call-parity` described its proof route as its statement; it states the series
    identity.
  - `mf-market-coupon-bond-vasicek` now says the price does not depend on the bonds' maturities.
- **Docstrings (9).**
  - `constantRateFactor` said `zcbFormula` and `survivalProbability` "are this function" while
    each kept its own body; it is now true by definition (upgrade 2).
  - `HJMLogBond` (two places) called the fixed-time identification of the bracket open, although
    `HJMLogBondDynamics` proves it.
  - `HJMDiscountExpectation` (two places) gains the same determinism clause as its entry.
  - `FTAPMultiState` said "any probability `P`" for a lemma that needs only a measure charging
    every state.
  - `ItoIntegralCLM` had a broken sentence.
  - `IndepLimit` named the right-continuity theorem in the wrong namespace.
  - `MertonJumpDiffusion` listed `mertonTerm_parity` as a main result with no caller; it is a
    member of the `pricing` grind set.

### Upgrades executed

1. **One market per model.** `vasicekMarket` is `Market.ofShortRate` at the Vasicek integrated
   rate, with one bond.
   - `isPricingMeasure_vasicekMarket` is now the general theorem.
   - The closed form `A(T−t)e^{−B r_t}` is a theorem about the market's asset
     (`vasicekMarket_asset_ae_eq`), not a second definition.
   - `price_fixedFlows_vasicek` moves to `VasicekMarket`, so the general market imports nothing
     Vasicek.
2. **One constant-rate factor.** `zcbFormula` and `survivalProbability` are defined as
   `constantRateFactor`, the core of #320, and `intervalIntegral_exp_neg_mul` is now four lines
   through `integral_comp_mul_left` and `integral_exp`.
3. **The Gaussian moment.** `BlackScholesStockHedge` cites `mgf_gaussianReal` again, where the
   term fits. `integral_exp_mul_of_hasLaw_gaussianReal` stays: it is the integral form #306 asked
   for, and its seven callers rewrite with it.
4. **The HJM coupon bond.** `value_fixedFlows_hjm_of_driftCondition` drops `hprice`, so the
   expected-discount entry reaches the pricing functional.

| Lens | Exemplar in this wave | Next upgrade |
| --- | --- | --- |
| Inspired math | `nullAugmentation_rightCont`: independence passes to the limit along `𝓝[>] s`, and path continuity supplies the limit. | The deterministic-volatility HJM hypotheses derived from `F`, and a Ho–Lee model. [#721] |
| Upstream coherence | `ConvolutionMoments`: the jump-diffusion and CRR moments read off Mathlib's `integral_conv` and `variance_add_prod`, and the CRR bounded-support tower goes. | The Monte Carlo estimator on `IdentDistrib`, in `Probability/`. [#722] |
| Zero slop | `americanPrice_premium_spotPath_le`: `wordWeight`, `wordSpot` and five word lemmas give way to `spotPath` and `Finset.prod`. | Each `≈`/`mk` pair stated once, and `pv` private. [#706] |
| Architecture | `Contract.Static.valueₗ`: value is a linear map on the module of static classes, and the add and sub ladders collapse. | The natural-filtration restatements in `ItoIntegralProcessGeneral` go, and consumers cite the filtered lemmas. [#700] |
| First principles | `hasEMMMultiState_iff_exists_isEMM` through the singleton masses, with neither FTAP. | One Poisson mixing lemma, with the call and the put as its instances. [#725] |
| Lean conventions | `Payoff.call` and `put` as abbreviations, so the caplet and the European call share one parity lemma. | `indep_increment_natural` through a finite-sets-to-`⨆` lemma and a sorted-partition helper. [#305] |
| Claim clarity | `HJMDiscountExpectation`: every hypothesis is listed as not derived, with what fails without determinism. | The put greeks as derivatives, and the price's monotonicity stated. [#723] |
| Mathematical elegance | `jumpDiffusionIncrementLaw_eq_iff` through characteristic functions: shorter and stronger than the second-difference route. | `Market.ofDiscrete`, with `Binomial.market` as its instance. [#598] |

### Ranked backlog

1. The integrability hypotheses of the HJM expected discount derived for a deterministic `F`, and the
   Ho–Lee model as a witness that they hold together. [#721]
2. The natural Itô formulas and SDE as instances at `natFiltration` (step two), and the twelve
   natural restatements of filtered lemmas retired. [#700]
3. One Poisson mixing lemma for the jump-diffusion call and put. [#725]
4. The put greeks as signs of `deriv bsP`; `MonotoneOn` and `AntitoneOn` of the price. [#723]
5. The Monte Carlo strong law and CLT for identically distributed independent draws, in
   `Probability/`. [#722]
6. The `≈`/`mk` parity pairs stated once (the `mk` form); `pv` and its lemmas private. [#706]
7. One `Market.ofDiscrete`, with `Binomial.market` as its instance. [#598]
8. `indep_increment_natural` in three lemmas; the jump diffusion with `Λ > 0`, which needs a
   Kolmogorov extension of the convolution semigroup. [#305]
9. `eq_zero_of_continuous_of_exp_eq_one` lifted to the continuous logarithm of a characteristic
   function. [retired: one consumer, until Lévy–Khintchine uniqueness in general needs it]
10. `memLp_id_of_ae_abs_le` replaced by `MemLp.of_bound` at its call sites.
    [retired: four callers share the norm rewrite it carries]

## 2026-12-05 — corpus 1000, modules 943 — ten workstreams, the towers as layers, and the corpus at a thousand

Four readers, two lenses each (1+8, 2+6, 3+5, 4+7), read `wave/integration`: main with ten
workstream branches merged. Those are the tooling (#201, #202, #322), the market and rates refactors
(caps and floors as contracts, `vasicekBondFormula`), the SVI tower (`RealRoots/` lifted to
`Probability/Analysis/`), the model-limb refactors (Greek homes, Redington, matrix Riccati by `cfc`),
the American put tower (the parabolic toolkit lifted to `Probability/Analysis/Parabolic/`, the
Stopping folders), the Itô stack (#700: the natural integral as an instance of the filtered one),
stochastic Fubini for the integral process and the deterministic HJM drift condition (#444, #151),
and jumps and ruin (the compound-Poisson law, the Lévy law of the jump-diffusion increment, the
compensated claims martingale, the continuous-time Lundberg bound). The American-put and SVI corpus
files became `american_options.json` (24 entries) and `volatility_smile.json` (21), each one cell
of the taxonomy. No reader found lost content or a hypothesis that hides the conclusion. The flagged
restatements hold up: `bm-doob-maximal-grid` squares `‖sup‖₂ ≤ 2√t` into `∫⁻ sup² ≤ 4t`, the form
BrownianMotion's maximal inequality produces; the DeFi lemmas' `hK`/`hLR` are `BSCallHyp`'s
`K_pos` moved out of the bundle when the lemmas moved to `LognormalHyp`.

### The standing first pass

Twenty-four places said more than their statement or named something gone; all were fixed.
- **Corpus descriptions and scopes (19).** `mf-compensated-claims-martingale` claimed the surplus
  mean, which is in the module, not the entry. `mf-hjm-vasicek-volatility-drift` claimed the
  integrated volatility as a statement; the proof computes it (`starVol_of_exp_vol`). The two DeFi
  entries now name the drift their `LognormalHyp` carries. `mf-strike-strip-tail-bounds` had lost
  the pricing-measure clause that bounds the terminal in `[L, U]`. `mf-snell-duality` said which
  martingale attains the infimum; the entry states only that one does.
  `mf-cramer-lundberg-continuous-time-ruin-bound` named a module lemma as the entry's.
  `mf-bond-price-duration-market` and `mf-bond-price-convexity-market` now say the price is
  `Market.price` under any probability measure. `mf-hazard-curve-bootstrap` names the second
  admissible curve its snippet exports, and `mf-cds-grid-accrual-cs01` says the immediate-default
  value holds for any horizon `T`. Four
  `black_scholes` scopes named a module that moved; four Itô scopes (`sc-thm-9.1.8`,
  `sc-ito-formula-td-process`, `sc-ito-formula-adapted`, `sc-ito-general-time-isometry`) named
  lemmas earlier refactors retired.
- **Docstrings (4).** `CompensatedClaims` wrote the claims sum to `N_t` inclusive and called its
  martingale "the one the ruin bound stops"; `SnellDuality` (two places) said which martingale
  attains the bound instead of "the proof attains it at".
- **Docs (1).** `bridges.md` named `pathPV_fixedFlows_zcb` after its rename.

### Upgrades executed

1. `IsKnots` is gone for Mathlib's `StrictMonoOn x (Set.Iic n)`. The two spline entries are back to
   main's `∀ i < n, x i < x (i + 1)` and convert with `strictMonoOn_Iic_of_lt_succ`.
2. `formProd` is Mathlib's `QuadraticMap.prod`, and `formSignature_prod` goes through
   `Equivalent.prod`. `MathFin.sign` is `SignType.sign`.
3. The local-minimum second-derivative test is the local-maximum one by negation.
4. `BSCallHyp extends LognormalHyp`, and the hand-written conversions are gone. `bs_put_call_parity`,
   `nthMoment_terminal` and `expected_terminal_eq_forward` hold under `LognormalHyp`, for any strike,
   and the `K = 1` placeholders in two lognormal modules are gone. The `LognormalHyp` docstring says
   what the bundle asserts, and that `μ` labels the statements that use it.
5. `crrProb` is an abbreviation of `crrUpProb` at the CRR parameters. `crr_one_step_martingale`
   restated `crrUpProb_mul_up_add_of_lt` and is deleted; its entry cites the lemma.
6. `nullsAlg` and its two lemmas sit in `Probability/Dependence/IndepLimit` beside
   `indep_sup_nullsAlg`, so the dependence layer no longer imports the Itô stack.
7. The SVI, Stopping and Boundary folders are chains with no backward import (5, 13 and 5 folders),
   declared in `layers.FOLDER_ORDERS` with a reason each and checked by
   `test_tower_folders_import_in_their_declared_order`. `Boundary/Comparison/` holds the nine
   comparison modules, and `docs/american-put-boundary.md` names each folder's role.
8. "Actual" is "canonical" across the Stopping tower: nineteen declarations and the module titles,
   with `ExpiryWindow` retitled. Modules named after their folder are renamed (`Brownian/Germ`,
   `Verification/VerificationPrinciple`, `Obstacle/ParabolicTests`).
9. The compound-Poisson modules lose a dead `variable` line and write the rate `Λ` throughout. The
   `StochasticFubiniProcess` and `payFlows_add_equiv` docstrings name the declaration and state what
   is proved.
10. The aggregate-claims mean is now Wald's identity rather than the derivative of the cumulant
    generating function, and that left `thm:cramer-lundberg-claims` with no recorded edge. Wald's
    identity for a Poisson count (`IsCompoundPoisson.integral_compoundSum`) is now the node
    `thm:compound-poisson-wald`. It is a landmark, and the joint where the claims mean meets the
    jump-diffusion compensator, so the blueprint's island count is back to 0.
11. The PR build's index step found three counts above baseline, and each fix is a connection.
    Two new rates entries reached a price formula without the pricing functional, so each now
    states its market form as well. Redington's local minimum holds for `Market.price`
    (`price_surplus_isLocalMin`, with first-order immunization through the shared
    `price_surplus_eq`), and the Vasicek bond under `Q_λ` is the value of `zeroCouponBond T`
    (`value_zeroCouponBond_vasicek_girsanov`). `def:black-scholes-law` moves to `LognormalHyp`, the
    law its statement describes. `IsLundbergAdjustmentCoefficient` becomes a node: it is the object
    of the existence entry and a hypothesis of the ruin bound. The two private lemmas with
    Mathlib-only statements are now local `have`s.

| Lens | Exemplar in this wave | Next upgrade |
| --- | --- | --- |
| Inspired math | `compoundPoissonMeasure_conv`: the semigroup law in one `ext_of_charFun`, the count frozen by Mathlib's `iIndepFun.charFun_map_fun_finsetSum_eq_prod`. | The jump-diffusion mean through `integral_id_compoundPoissonMeasure`, so the law is the one route. [#712] |
| Upstream coherence | `simpleAssemblyOfMeasure` (`Filtered/CommonPredictable`): the embedding lifted to any finite predictable measure, the horizon one an instance. | The real-root algebra at its generality beside Mathlib's `RuleOfSigns`. [#716] |
| Zero slop | `isLeast_integral_sup_sub`: the Snell duality as `IsLeast`, the weak half reused. | The `_T` name fragments of the filtered stack. [#714] |
| Architecture | The parabolic toolkit in `Probability/Analysis/Parabolic/`, importing only `MathFin.Init`. | The natural Itô formulas and the natural SDE as instances of the filtered ones. [#700] |
| First principles | `bsV_gamma_pos`: a sign of `deriv (deriv fun s ↦ bsV …)`, not of a formula. | Rho, the strike derivative and theta the same way. [#717] |
| Lean conventions | `InverseSquareTail`: minimal hypotheses, a docstring per lemma. | The time-monotone put solution as one structure, `canonicalPrice` on `ℝ≥0`. [#715] |
| Claim clarity | `Canonical/ContactRule` and `Price`: what is built, what is not assumed. | The usual-conditions theorem for any filtered Brownian motion, not the canonical one. [#713] |
| Mathematical elegance | `integral_eq_half_sq_iff`: both sides vanish at `T = t` with the same derivative. | `starDrift` through `intervalIntegral`, so the ℝ≥0 clamp layer goes. [#151] |

### Ranked backlog

1. The jump-diffusion mean and integrability through the compound-Poisson law;
   `variance_id_compoundPoissonMeasure` stays only if a caller appears. [#712]
2. The natural Itô formulas (`ItoFormulaLocalized`, `ItoFormulaAdaptedTD`, the two-factor ones) and
   the natural Picard SDE as instances at `natFiltration`; `LipschitzSDE`, `SDEGlobal` and
   `JointItoFormula` get docstrings that say what filtration they use. [#700]
3. `indep_comap_of_tendsto` for any `HasOuterApproxClosed` Borel target along a countably generated
   filter; `brownian_usual_filtered` for any filtered pre-Brownian motion with continuous paths. [#713]
4. The filtered stack's `_T` names in Mathlib's register. [#714]
5. `hmono` bundled once in `Boundary/`; `canonicalPrice` on `T : ℝ≥0`. [#715]
6. The `RealRoots/` lemmas at their generality; the parabolic second-derivative tests in dot
   notation. [#716]
7. The remaining Black–Scholes greek signs as derivatives of `bsV`. [#717]
8. The HJM clamp layer through `intervalIntegral`. [#151]
9. `Contract.Static` consumed: caps, floors and `payFlows_add_equiv` as equations in the module of
   static classes, and one of `pv`, `pvₗ`. [#706]
10. The caplet as the call payoff on an observed rate. [#718]
11. `iIndepFun.integrable_exp_mul_sum₀` and the `Matrix.toQuadraticForm'` lemmas are upstream-shaped.
    [retired: Mathlib declines AI-authored pull requests; they stay in MathFin at Mathlib's shape]
12. `exists_isLundbergAdjustmentCoefficient` through a downward-closed `integrableExpSet` lemma.
    [retired: the interior bookkeeping is ten lines and the lemma would have one use]

## 2026-12-04 — corpus 981, modules 936 — consuming upstream, and one base for the two Itô stacks

Four readers, two lenses each (1+8, 2+6, 3+5, 4+7), read the integrated tree: main with
`refactor/consume-upstream-duplicates` and `refactor/ito-stack-dedup` merged. The first moves
callers to BrownianMotion's `Martingale.indexComap`, derives the Gaussian moments from its
`centralMoment_two_mul_gaussianReal`, deletes `OptionalSamplingInequality` for its
`Submartingale.stoppedValue_min_ae_le_condExp_nat`, and cuts the Itô stack out of Lévy's imports. The
second puts what the natural and the common-filtration Itô stacks share in `Ito/IntegralBase.lean`
and deletes four natural modules and thirteen declarations whose general versions exist. No reader
found lost content or an added hypothesis: each deleted statement has a counterpart with the same
conclusion, under `IsFilteredPreBrownian` in place of `IsPreBrownianReal`, which
`IsPreBrownianReal.isFilteredPreBrownian` supplies.

### The standing first pass

Twelve places named a deleted module or declaration, or said something no longer true, and all
were fixed.
- **Corpus scope (6).** `mf-snell-optional-sampling` named the deleted module and lemma. Five scopes
  in `binomial`, `black_scholes`, `contracts` and `no_arbitrage` named `Martingale.comp`,
  `Martingale.of_comp` or `Filtration.comp`.
- **Docstrings (4).** In `IntegralBase`: a garbled sentence on `timeMeasure`; a session label ("B1a")
  and a private lemma cited as the source of an identity; and "below" and "above" pointing at
  modules that moved. `PoissonCompensatedIntegralOperator` named the deleted `ItoIntegralL2`.
- **`coverage.md` (2).** Two dated notes described `mart-thm-2.3.6` as derived in the deleted
  module, with no word that it was since removed.

### Upgrades executed

1. Even Gaussian moments are one lemma, `integral_pow_two_mul_gaussianReal`
   (`∫ x^(2n) dN(0,v) = vⁿ (2n − 1)!!`), and the fourth and sixth moments are its instances. After
   the review, the odd moments are one lemma too, `integral_pow_two_mul_add_one_gaussianReal`, a
   symmetry argument, with the third moment its instance (about 25 lines to 8).
2. `mart-thm-2.3.6` is a `library_wrapper` of BrownianMotion's optional sampling inequality, and says
   so. `SnellDoobDecomposition` uses the same lemma.
3. `Filtration.comp` and `Martingale.comp` are gone for upstream `indexComap`.
   `Martingale.of_indexComap` keeps the converse with the same hypotheses.
4. `IntegralBase` holds the time axis, the elementary integrand, the natural filtration and the small
   lemmas both Itô stacks cite. `ItoIntegralL2`, `ItoIntegralProcess`, `ItoIntegralProcessMartingale` and
   `ItoIntegralProcessLocalMartingale` are deleted, and so are the continuous-modification and
   predictability copies.
5. After the review, the provenance lines that sat in the middle of thirteen `Common*` module
   docstrings are `## Provenance` sections, with the notices kept.

| Lens | Exemplar in this wave | Next upgrade |
| --- | --- | --- |
| Inspired math | `integral_pow_two_mul_gaussianReal`: four moment proofs become one fact. | The moments of `N(m, v)` from the centered ones, by the binomial theorem. |
| Upstream coherence | `condExp_stoppedValue_le_snellEnvelope`: one `.congr` of upstream optional sampling. | The natural Itô stack as an instance of the filtered one. [#700] |
| Zero slop | `GaussianMoments`, where the local moment derivations are gone. | The twelve natural/common pairs left after this wave. [#700] |
| Architecture | `IntegralBase`, a root both stacks import and neither owns. | `CommonStopping` imports the natural client `Filtered/ItoFormulaTime`. [#700] |
| First principles | The four `rfl` bridges in `CommonLift` add no hypothesis. | Use them to restate the natural objects, or remove them. [#700] |
| Lean conventions | `integral_pow3_gaussianReal` in four lines, by `gaussianReal_map_neg`. | Narrow `IntegralBase`'s inherited imports (`WittVector.IsPoly` and four more). |
| Claim clarity | The scope of `mart-thm-2.3.6`: the upstream lemma, the `τ ⊓ σ = σ` step, the date. | Each natural Itô module says where its deleted declarations went. [#700] |
| Mathematical elegance | `Martingale.of_indexComap`: `suffices` and `rintro k rfl`, with no rewriting. | The cast blocks in the fourth and sixth moments as one `simp` call. |

### Ranked backlog

1. The natural Itô stack as an instance of the filtered one. Left after this wave: `ItoIntegralLocality`
   beside `CommonLocality`, `ItoIntegralHorizonDense` beside `CommonPredictable`,
   `ItoIntegralProcessIsometry` beside `CommonProcessIsometry`, `stepSP`, `itoSimple_stepSP` and
   `itoSimple_sum` in `ItoIntegralBrownian`, `itoContinuousMod_modification` in both continuous
   modules, and `condExp_itoSimple_eq`. Then the `ItoIntegralL2` namespace, now in `IntegralBase`,
   gets a name, the unused `_hBmeas` arguments go, and `CommonStopping` stops importing a natural
   client. [#700]
2. Narrow the imports of `IntegralBase`, which carries the unrelated leaves (`WittVector.IsPoly` and
   four more) that a plain `lake shake` left in `ItoIntegralL2`, when #700 renames it. [#700]
3. The odd Gaussian moments as one lemma.
   [done: `integral_pow_two_mul_add_one_gaussianReal` in `GaussianMoments`]
4. The `σ ≤ τ` corollary of upstream optional sampling, named once. It has one use in the library,
   and the corpus snippet restates its own statement.
   [retired: a named corollary for one use would be a wrapper]
5. The provenance lines in the `Common*` docstrings as `## Provenance` sections, notices kept.
   [done: thirteen `Filtered/Common*` modules]

## 2026-12-04 — corpus 981, modules 940 — the contract atlas and static parity

Four readers, two lenses each (1+8, 2+6, 3+5, 4+7), read main at the merge of #705: static
equivalence, nine contracts and their parities, the coupon-bond prices on the zero-coupon bond, ten
blueprint nodes and five corpus entries. Every finding was checked against the code before anything
changed. Four were dismissed:
- the straddle's docstring already writes `|S_T − K| = max (S_T − K) (K − S_T)`, which is what the
  theorem states;
- row 36 of the atlas names a family of contracts, and its `targets` field lists the down barriers
  that are missing;
- a lemma that splits a value over an equivalence would only compose `value_eq_of_equiv` and
  `value_both`;
- `Market.price_eq_of_equiv` is the market form that the static-parity node cites.

One finding came from the adjudication and from no reader: the butterfly's hypothesis `0 ≤ h` was
dead.

### The standing first pass

Ten places said more than their statement, and all were fixed.
- **Blueprint statements (4).**
  - `def:black-scholes-law` said `Z` drives the terminal stock. `BSCallHyp` holds positivity and the
    law of `Z` only; the theorems that use it define the stock.
  - `def:crr-risk-neutral-probability` called `(e^r − d)/(u − d)` a probability with no condition.
    It is one under `0 < d < e^r < u` (`crrUpProb_mem_Ioo`).
  - `def:gaussian-value-at-risk` and `def:gaussian-expected-shortfall` gave the definitions
    hypotheses they do not carry. They are total formulas, and the theorems make them the VaR and
    the ES.
- **Docstrings (4).**
  - `value_europeanCall_eq_put_add_forward` cited a lemma that #705 deleted.
  - `value_boxSpread` said "no hypothesis" of a statement whose sides are prices only when the
    deflator is integrable. The equality needs none, and the docstring now says which.
  - `Market.price_butterfly_nonneg` also holds for the junk `0`, and now says so.
  - The coupon-bond prices called `(1 + y)^{−t}` a discount factor at every `y`. At `1 + y = 0` it
    is Lean's `0⁻¹ = 0`.
- **Descriptions (2).**
  - `mf-contract-butterfly-price-nonneg` led with the pathwise fact, which the snippet does not
    state. It now states the price, and why no integrability is assumed.
  - `mf-contract-box-spread-bond` now separates the equality, which needs no hypothesis, from the
    prices on each side.

### Upgrades executed

1. **The box spread is proved from put–call parity.** `boxSpread_equiv` chains
   `europeanCall_equiv_put_add_forward` at both strikes through `Contract.both_congr` and
   `Contract.scale_congr`, which had no caller, and ends with `ring` on the two forwards. Its
   docstring had always described that argument; the proof re-derived the scalar identity instead.
2. **`strangle_equiv`.** For `K₁ ≤ K₂`, a strangle pays the distance from `S_T` to the band
   `[K₁, K₂]`. The definition had no theorem.
3. **One zero-coupon price under annual compounding.** `zcbPriceDisc` is the value of
   `zeroCouponBond` on the yield's curve. `bondPriceDisc` and `bondPriceKeyRate` are sums over it,
   so the point-mass scaffolding is written once. `value_zeroCouponBond` moved from the static hedge
   to `Pricing/Value.lean`, where the bond prices and the hedge both cite it.
4. **The butterfly's dead hypothesis.** `butterfly_payoff_nonneg` kept `K₁ ≤ K₃` "for API
   stability", although midpoint convexity is symmetric in the two strikes. As a result #705's
   `pathPV_butterfly_nonneg` and `Market.price_butterfly_nonneg` carried a dead `0 ≤ h`. All three
   lose it: the butterfly is nonnegative for either sign of its wing, and `mf-butterfly-payoff-nonneg`
   states the stronger result. The pathwise proof is now its certificate,
   `(mul_nonneg hD hb).trans_eq (by ring)`, in place of `nlinarith`.
5. **Names.** `Contract.value_congr` is now `Contract.value_eq_of_equiv`, and `Market.price_congr`
   is now `Market.price_eq_of_equiv`. Beside `Contract.value_congr_ae`, which varies the model, a
   reader took the old name for that lemma's exact form. No alias is left.
6. **The strength of `≈`.** Core's docstring now says that `≈` quantifies over every discount
   function, which is stronger than a no-arbitrage equivalence needs.

| Lens | Exemplar in this wave | Next upgrade |
| --- | --- | --- |
| Inspired math | `Contract.setoid` with `Contract.value_eq_of_equiv`: the model-free notion, carried to every model by one `simp only`. | Contracts up to `≈` as a module, with value and price linear on it (#706). |
| Upstream coherence | Put–call parity in every model is two rewrites, `value_eq_of_equiv` then `value_both`. | The cap–floor parity in models, with the black-76 floorlet as a contract value (#707). |
| Zero slop | `cap_sub_floor_equiv`: one `sum_congr`, with the parity identity as its certificate. | `payFlows` linear up to `≈`, so that per-flow parities stop re-expanding `pathPV_payFlows` (#706). |
| Architecture | Every new node joins the tree through proof edges; `thm:put-call-parity` uses `thm:static-parity`. | The rates contracts in `Contracts/Instruments`, and the butterfly lemmas beside the butterfly (#708). |
| First principles | `value_boxSpread` needs no hypothesis because the equality is pathwise. | The bond prices stated about the market price (#593). |
| Lean conventions | `Contract.setoid`, `both_congr` and `scale_congr` are short, term-mode and Mathlib-shaped. | The quotient's `Quotient.map₂` and `Quotient.map` from those two congruences (#706). |
| Claim clarity | The docstring of `Market.price_butterfly_nonneg` says why it needs no integrability and what it does not state. | The Black–Scholes price as the call's price, total at `τ = 0` (#452). |
| Mathematical elegance | `boxSpread_equiv` is put–call parity at `K₁` less put–call parity at `K₂`. | Every parity in the atlas as a linear identity among classes (#706). |

### Ranked backlog

1. Contracts up to static equivalence as an `ℝ`-module, with value and price linear on it and
   `payFlows` linear up to `≈`. [#706]
2. The rates prices stated about the market price: `zcb` becomes `zcbFormula`, and duration and
   convexity are stated about `bondPrice`. `zcbPriceDisc` is the step this review took. [#593]
3. The Black–Scholes price as the call's price, total at `τ = 0`, with the closed form a theorem for
   `σ, τ > 0`. `box_spread_identity` then follows from `value_boxSpread`. [#452]
4. The cap–floor parity in models, and `value_floorlet_black76`. [#707]
5. One home for the rates contracts and the butterfly lemmas (M3 of the atlas spec). [#708]

## 2026-12-03 — corpus 976, modules 940 — fifteen contributed results and the continuous Doob inequality

Four readers, two lenses each (1+8, 2+6, 3+5, 4+7), read the integrated tree: main with the fifteen
pull requests #670 and #674–#687, already fixed once after per-PR reviews, and Anoop R. Menon's
continuous-time Doob Lᵖ inequality from MindFormal. Their findings were checked against the sources
before anything changed. One reading was accepted in a different form. The `Haug2007` line in
`Market.lean`'s References is there because the higher-Greek snippets import `Market` for the market
price, and the citation gate assigns an entry's sources to every module it imports. The line now says
so, and #693's market-price corollary removes the reason for it.

### The standing first pass

Fifteen places said more than their statement, and all were fixed.
- **Names (3).** `mf-merton-two-equation-calibration` is existence only, so "Determine" became
  "Admit". `mf-mixed-hazard-jensen` proves the weak inequality with a strictness dichotomy, not
  "survives better". `mf-jy-inflation-identification` proves a one-horizon mean shift, not a drift.
- **Descriptions and scope (3).**
  - `mf-aggregate-claims` gives the moments at a fixed date, not of the process.
  - `mf-ou-semigroup` constructs no OU process. The semigroup is a kernel integral equal to `𝔼 f(X)` for
    any `X` with the law.
  - The scope of `mf-inflation-two-measures` gave a wrong reason for avoiding the covariance.
    Mathlib's `covariance` needs no import from `Choice`.
- **Docstrings (7).**
  - `jumpToDefaultBuyer` is a definition unfolded, not derived from a contract.
  - The opening of `MixedHazardJensen` claimed a strict inequality.
  - `ouSemigroup_comp` is Chapman–Kolmogorov for the kernel, not the Markov property.
  - Merton's closed form is separate from its market form.
  - `hazardSurvival_twoSegments` is a worked curve.
  - In Jarrow–Yildirim, `Pr0T` is the `Qʳ`-mean of `1/Bʳ`, not "the real bond price".
  - The Cramér–Lundberg blueprint statement named a variance that its tagged declaration does not
    prove.
- **`coverage.md` (2).** The OU opening, and "Not proved: the put's Greeks", which read as if
  nothing in the library proved them.

### Upgrades executed

1. The discrete Doob inequality is now the ℕ instance of the continuous one. `maximal_ineq_Lp` and the
   Lᵖ dominator rest on `Submartingale.lintegral_iSup_le_rpow_le`, Anoop R. Menon's proof, ported,
   which proves BrownianMotion's two `sorry`ed statements. The discrete module went from 1174 lines
   to 204. `IsFilteredPreBrownian.lintegral_iSup_le_sq_le` gives `𝔼[sup_{s≤t} |B_s|²] ≤ 4t`.
2. The OU semigroup of #683 now meets a process. `VasicekOUSemigroup.lean` (entry
   `mf-vasicek-ou-semigroup`) proves `𝔼 f(r_T − θ) = P_T f(r₀ − θ)` for the Vasicek short rate, and
   proves that `ouVar` is `vasicekSDEVariance`.
3. #680's martingale half was claimed in prose but never stated. It returns to the frontier as
   `thm:compensated-claims-martingale`. MindFormal's Brownian family, reflected SDEs and reflected OU law
   join it as `def:brownian-family`, `thm:reflected-sde-solution` and `thm:reflected-ou-half-normal`.
4. Register fixes:
   - one heat-kernel shift lemma, public in `FeynmanKacHeatEquation`, with the OU copy deleted;
   - `hasDerivAt_ouMean` in place of three copies;
   - `ouVar` monotonicity by `gcongr`;
   - `beta_reduce` for six `simp only []`;
   - `Real.toNNReal_mul` for a ten-line case split;
   - `integrable_exp_of_hasGaussianLaw` moved beside the Gaussian MGF;
   - generic names moved into namespaces (`Martingale.integral_stoppedValue_eq_zero`, `MixingJensen`,
     `StripTail`);
   - `↦` throughout.

| Lens | Exemplar in this wave | Next upgrade |
| --- | --- | --- |
| Inspired math | `Submartingale.lintegral_iSup_le_rpow_le`: weak type to strong type `p` by layer cake, Tonelli and Hölder; one proof gives discrete and continuous Doob and the Lᵖ dominator. | The Snell duality as one min–max theorem (#690). |
| Upstream coherence | `integral_vasicekShortRate_eq_ouSemigroup` joins the new semigroup to the Vasicek law in six lines. | The OU semigroup on Mathlib's `gaussianReal` (#688). |
| Zero slop | `MertonCalibration.lean` says what it does not prove and is recorded as `reduced_core`. | One setup bundle for the LVR statements (#697). |
| Architecture | `hasDerivAt_deriv_of_eventually` turns each higher Greek into a formula lemma plus a three-line transport. | `bsGamma` and `bsVolga` beside `bsVega` (#693). |
| First principles | `value_cdsBuyerAccrual_eq_zero_iff`: the par spread is a ratio of legs, and the contract's value vanishes exactly there. | Posited objects derived: jump to default (#692), the Merton volatility relation (#691), the quanto tilt (#694). |
| Lean conventions | `brownian_var_sum` and `brownian_cov_sum` come straight from Mathlib's covariance lemmas. | The OU `calc` chains under one domination lemma (#688). |
| Claim clarity | `StrikeStripTail.lean` pairs every statement with what is only a reading of it. | The strip-tail description as one headline claim (#699). |
| Mathematical elegance | `IsFilteredPreBrownian.lintegral_iSup_le_sq_le`: `p = 2`, constant `4`, `𝔼B_t² = t`. | One Doob statement shape for the grid and the continuum (#690). |

### Ranked backlog

1. The OU semigroup on Mathlib's Gaussian measure: Chapman–Kolmogorov from
   `gaussianReal_conv_gaussianReal`, the FeynmanKac lemmas under a growth hypothesis in place of the
   `_bdd` copies, and one generator. [#688]
2. One Itô integral per filtration, with the natural-filtration and common-filtration integrals as
   instances. This is MindFormal's shape. [#700]
3. Doob and Snell: one maximal-inequality shape, and the duality as one theorem. [#690]
4. The Merton calibration: derive the equity-volatility relation, and prove uniqueness of the
   calibrated pair. [#691]
5. CDS on the grid: jump to default from the contract, the mesh hypotheses, the bootstrap entry's
   witness. [#692]
6. Quanto: the FX tilt as a change of numéraire, and the shared mean-one algebra. [#694]
7. Gaussian building blocks: the Wiener-representation law, once, and the Gaussian-pair regressions in
   `Probability/Gaussian/`. [#689]
8. Black–Scholes Greeks: `bsGamma` and `bsVolga`, one σ-derivative of `d₁`, the market-price
   corollary. [#693]
9. Aggregate claims under `L²` claim sizes, with the cumulants from the jump-diffusion moments. [#696]
10. LVR: one pool value, one setup bundle, the rebalancing value from Itô. [#697]
11. Mixing Jensen: one statement with its equality case, and the integrated intensity as a
    `lintegral`. [#695]
12. The pricing-kernel gap: a covariance corollary on Mathlib's `covariance`, and names that match.
    [#698]
13. Strike-strip tails: one integrability bound, the tail lemma in analysis, the White reference. [#699]
14. The CRR digital limit through `Contract.value`, with no-arbitrage derived. [#701]
15. Jarrow–Yildirim from the SDEs: tie `Bʳ` to a real short rate, and give the drift at every `t`.
    [#605]
16. MindFormal's Brownian family, reflected SDEs and reflected OU law, ported with their author.
    [#702]
17. The compensated Cramér–Lundberg claims as a martingale. [#127]

## 2026-12-02 — corpus 955, modules 923 — American stopping rules under kernel replay

The 4.36 replay stalled on three proofs that unfolded concrete stopping rules.
For `classicalContactRule_contact`, the pointwise argument now takes a time
function, a bound by maturity, and the zero-gap hypothesis. It applies to the
first-contact rule as a single step. For `delayedGridPrice_le_american`,
the Snell value identity turns the goal into an upper bound on the supremum.
Every sampled rule satisfies the bound by `expectedReward_le_value`, and
`cappedGridTime_ceil` identifies the common horizon. In `optimalGridRule_attains_value`,
the physical and discrete payoffs agree by definition for an arbitrary grid rule.
Applying that equality to the Snell rule preserves the public statement and keeps
the kernel from expanding the rule under the integral. The three public theorems
retain their hypotheses and conclusions.

## 2026-12-01 — corpus 955, modules 923 — the December contributed results

Three independent readers compared the statements and their public descriptions, then traced
the proofs to the objects and results already used by the library. The correlated Bernoulli
table earns its place through its two CRR marginals. Both markets now use the same time change,
finite-prefix observation map and notion of adaptedness. For independent draws from a fixed law on a nonempty finite discrete alphabet, the
probability-weighted node sum is a version of the conditional expectation. The guarded Newton proposal earns
its enclosure through the bisection step. Its guaranteed rate remains linear per iteration.

The Monte Carlo payoff has the stated derivative almost surely and an integrable Lipschitz
bound justifies differentiation under expectation. The gamma swap uses the same market strip
and the constructed Itô drift identity to price its bounded-forward floating leg. The Vasicek
contract price uses the same Itô rate path as its SDE at each fixed time. The Heston proof
compares the principal logarithm with the global Riccati flow at every characteristic frequency.

| Review lens | Example from the integrated proofs | Improvement made in this review |
| --- | --- | --- |
| Mathematical quality | The gamma curvature `1/S` gives both the option-strip weights and the Itô drift. | Identified the normalized strip with the expected floating leg of a bounded driftless forward. |
| Upstream coherence | Mathlib's product-law projection gives the finite-prefix distribution. | Both CRR models now use that projection. |
| Proof economy | Uniqueness of the Riemann-sum limit identifies the Wiener and Itô drivers. | The finite funding error estimate now requires only a nonnegative intensity. |
| Architecture | The probability layer supplies one filtration and node average for both trees. | Both asset markets use the same time change, and both Itô filtrations use the same L² restriction operator. |
| First principles | The funding recursion telescopes and its mesh error is bounded by discounted defaults. | Proved convergence to the existing Cox annuity and gave the coupon's default convention. |
| Lean conventions | `eqOn_of_quadratic_riccati` uses derivative hypotheses and `Set.EqOn`. | Used it for both the real-strip coefficients and the characteristic-axis coefficients. |
| Claim clarity | `exists_admissible_impliedCorrelation_iff` gives the sharp admissible interval. | Distinguished signed pair sums from convex averages and specified the clustering benchmark. |
| Mathematical elegance | One integrable unit-stock payoff controls all spot perturbations. | Used it to differentiate under expectation after removing the null strike event. |

### Ranked upgrades

1. Connect risk backtesting to the losses that generate the observations. Independent daily
   losses generate the exception indicators by thresholding at each marginal quantile.
   [done: `valueAtRisk_exceptionCount_binomial`]
2. Consume the pricing and analysis results at the point where their hypotheses suffice.
   The APT proof obtains integrability from the pricing measure, Monte Carlo delta consumes
   the asset-or-nothing valuation, and market bisection consumes the continuous threshold
   theorem. [done: `ArbitragePricingTheory`, `MonteCarloGreeks` and `ImpliedVolExistence`]
3. State what the model identifies. An arbitrary variance observation solves a real affine
   equation, and the specified independence benchmark fixes a particular transition law.
   The dispersion theorem handles zero correlation exposure explicitly. The finite funding roll
   converges to the existing Cox annuity. [done: `exists_correlation_of_sq_sum_eq` and
   `tendsto_fundedUnitRoll`]
4. Use the same band energy for the Heston stability estimate and the arbitrary-horizon Picard
   theorem. Removing the second construction also removed its repeated iteration bounds.
   [done: `SDEExistence.bandEnergy` and `picardMap_exists_unique_fixedPoint_any_horizon`]
5. Extend the shared finite-prefix path law to the remaining product-measure pricing
   calculations in the two trees. [done: `Probability.Discrete.FiniteProductPaths`]



## 2026-12-01 — corpus 935, modules 839 — stable Lean and Mathlib 4.36.0

Three reviewers examined the martingale bounds and event proofs, their use of the stable Mathlib
API, and the dependency manifests. The discrete martingale convergence entry retains the given
pointwise bound by a finite constant. Taking the supremum supplies Mathlib's new hypothesis.
The continuous-time result uses the same argument on the discrete sample. For a Brownian
modification, equality almost everywhere at the two fixed times gives equality of increment
preimages and their intersections with events in the past.

### Ranked backlog

1. Keep the Hölder factor in `ℝ≥0∞` throughout the finite-supremum proof. The domination
   theorem retains the direct restricted-norm bound because its two families take values in
   different normed groups. [done: BrownianMotion's `UniformIntegrable`]
2. Derive equality or inclusion of events almost everywhere directly from the corresponding
   pointwise relation. [done: `IsFilteredPreBrownian.congr`, `not_indepFun_mul` and the Doob–Meyer mesh bound]
3. Record the provenance of the stable BrownianMotion and LeanArchitect revisions and update
   the finite-sum integral citation. [done: dependency pins, pin history and variance-swap bridge]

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

The December integration above subsequently connected CIR stability to the same band energy
and the arbitrary-horizon Picard theorem.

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

### Public name changes after the 4.36 upstream review

| Retired MathFin declaration | Mathlib replacement |
| --- | --- |
| `MeasureTheory.LpDominator.iSup_rpow_of_monotone` | `ENNReal.iSup_rpow_of_nonneg hp g` for a nonnegative exponent, or `ENNReal.iSup_rpow_of_pos hp g` for a positive exponent |
| `MathFin.tendsto_sin_div_one` | `Real.tendsto_sin_div_nhdsNE_zero` |
| `MathFin.OnePeriodVector.lipschitzWith_posPart` | `MeasureTheory.Lp.lipschitzWith_pos_part` |

Three reviewers checked the four callers and their surviving statements. In the Doob proof,
`1 < p` gives `0 < p` for the power of a supremum. Monotonicity of the running maximum
enters at the next step, when `lintegral_iSup'` interchanges the supremum and the integral.
The CRR characteristic-function proof uses Mathlib’s punctured sine limit twice. The
one-period FTAP uses Mathlib’s Lipschitz bound for the positive part inside its integral.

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

## 2026-11-28 — corpus 935, modules 839 — RiO integration

Three independent read-only reviewers examined proof candidate `9442b533`, its Lean statements,
the benchmark snippets and their public descriptions. Their assignments covered lenses 1/5/8,
2/3/6 and 4/7. The third reviewer also checked proof clarity and Lean idiom independently.
The candidate built all seven default targets and exported 192 proved blueprint nodes. The follow-up
index review connected finite lottery preferences to state-price pricing and reused the existing
clipping bound. The rebuilt map has 197 proved nodes and no disconnected component.

### Findings and changes

- **Mathematical quality and first principles.** The return times in `FiniteMarkovChain` form an
  additive submonoid. Schur’s theorem at gcd one gives all sufficiently large return times, and
  connecting paths then give a common positive matrix power. The ergodic proof bounds mixed
  moments under the law started at a fixed state. Its centring constant is the stationary mean.
  The von Neumann–Morgenstern proof constructs a utility from indifferent mixtures and proves
  positive-affine uniqueness, including constant preferences.
- **Upstream coherence and idiom.** The simplex mixture uses `convexCombPair` and exposes its
  weights with a simplification lemma. The finite-chain module now documents how its predicates
  compare with Mathlib’s. Its reachability test allows a zero-step diagonal return. The two
  upstream matrix structures include nonnegativity, which the row-stochasticity assumption
  supplies separately in this library.
- **Proof clarity and elegance.** In `measure_three_increments_le`, independence turns the
  three-increment probability into a product. Three one-increment estimates then give the cubic
  bound. For static hedging, normalization preserves value before the compiler identifies the
  two-call spread. In `StaticHedge.eval_inf` the identity for the sum of the maximum and minimum
  replaces an order split and two polynomial calculations.
- **Architecture and concept clarity.** `Market.IsPricingMeasure.price_pay_eq_smile` composes
  pathwise replication with integrability supplied by the pricing measure. Its landmark now
  links the deterministic-numéraire theorem. The benchmark fixes the payoff before stating the
  existence of its normalized smile. The static-hedge entry names the nonnegative terminal spot
  hypothesis. The stock hedge equals delta almost everywhere for the bracket measure, and its
  identification with the discounted stock holds almost surely at each fixed time.
- **Other public claims corrected.** The autocall’s title includes the maturity redemption and the
  instrument description locates the protection test at maturity. The Dupire landmark gives the
  interior-time and volatility regularity assumptions for pointwise recovery. An unnormalized
  finite-measure integral is labeled weighted utility. The Lundberg zero-root docstring specifies
  probability-law normalization. The Heston result remains an ODE/PDE statement under explicit
  complex-root conditions. The coefficient comparison uses real moment parameters in `(0,1)`.

### Ranked backlog

1. Derive almost-sure time averages from excursions for irreducible positive recurrent chains,
   including periodic chains. Reconcile the two return-time conventions when exposing the
   finite-chain results through Mathlib’s matrix predicates. [#21]
2. Pass the Brownian change of measure to the limit under Novikov’s condition. The terminal
   density has unit mean, while independent increments under that density remain to prove. [#311]
3. Derive independent exponential interarrivals from the counting-process law, then connect the
   embedded insurance walk to ruin in continuous time. [#22]
4. Identify the replicating holding of a general claim by Clark–Ocone. [#182]
5. Express coherent-risk representing measures and the one-period martingale probability vectors
   on the standard simplex. [#478]
6. For the contract pricing trunk, express the autocall first-hit predicate directly through
   `hittingAfter` and normalize the compiler output for the min/max form of a capped call. [#450]
7. Prepare the renewal, primitive-matrix, localized-integral agreement, convergence-in-measure
   and exponential-MGF lemmas for upstream use. [#315]
8. Extend the pricing and blueprint coverage through actual theorem dependencies. The static
   hedge priced by a market is the pattern to extend. [#450]

## 2026-11-28 — corpus 928, modules 876 — Heston on the updated main branch

Three independent read-only reviewers examined the combination of the Heston candidate with
main at `9f1c0ab5`, focusing on the changed stochastic dependencies, prior review scope,
and the descriptions published with the benchmarks.

* **First principles and mathematical quality.** The state predicate records the SDE, and the
  construction supplies a witness before identifying its law. The natural-filtration CIR integral
  lifts to the common past by density. Continuity gives a single event for all times, which matters
  when stopping. A useful subsequent interface would expose common-filtration pathwise uniqueness
  directly for two state witnesses.
* **Elegance.** The Gram-barrier proof prevents the denominator from vanishing even at endpoint
  correlations. A continuous logarithm along the flow would be the next step toward a specific
  complex little-trap branch. The maintainer identified the existing characteristic function as
  the intended contribution to issue 99 and indicated blueprint tagging at merge.
* **Coherence, architecture and economy.** Joint kernels use the upstream stochastic-integral
  predicate. The new main also has a Hausdorff-valued continuous-version agreement lemma in
  `LocalisationInMeasure` and a convergence-in-measure lemma for L¹ differences. Candidates for
  consolidation include the two scalar continuous-version lemmas, the copy of Lebesgue time on
  the nonnegative reals, and the weighted quadratic variation proofs for the two filtrations.
  These findings concern proof reuse; the common-filtration lift has mathematical consumers.
* **Concept clarity and idiom.** The two-state benchmark needs pathwise time continuity of drift
  and diffusion; the published description and coverage row now include that condition. The
  deterministic PDE node and the principal-log candidate module now distinguish the proved
  characteristic function from the remaining logarithm comparison. The ordinary CIR construction
  leaves the rough Volterra problem MF-OP-001 open. The unrestricted time-dependent two-state
  blueprint is also open.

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
- "Remove `iSup_rpow_of_monotone`" was deferred at this pin. Mathlib 4.36 supplied the replacement (see the December 1 review).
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

## 2026-11-24 — corpus 910, modules 858 — Heston characteristic function

Three independent read-only reviewers examined the stochastic integration, transform and
corpus interfaces in the local issue 99 candidate. The following decisions concern this branch.

* **Mathematical quality.** The stopped characteristic function has an integrable unit bound.
  The next analytic step is to compare its coefficients with a specified complex logarithm
  along the characteristic axis, including the degenerate-root cases.
* **Library coherence.** The terminal integral of joint predictable kernels satisfies
  BrownianMotion's stochastic-integral characterization. The review found a second scalar
  driver record at the input. The revision uses the library's filtered scalar driver directly;
  joint future independence remains an input of the Brownian pair.
* **Proof economy.** The curry-to-L² identity has a consumer in the two-state formula.
  The natural and common filtrations previously repeated the same monotone-class uniqueness
  argument. The candidate now specializes one generic proof and retains the old public
  statements. The next cleanup is to audit the remaining elementary-process convenience lemmas.
* **Architecture.** The CIR construction uses the isometry for lifting kernels to a larger
  filtration. The process-domain and class-selector generalization lets the native bracket
  integral and the joint integral share the same representation. The L² and pathwise layers
  should continue to be compared at the level of their actual kernel domains.
* **First principles.** The characteristic-function theorem constructs an SDE state and
  identifies its law at all real frequencies. The existing common-filtration uniqueness theorem
  could also be exposed on the state predicate once a caller needs it.
* **Idiomatic interfaces.** The all-time spatial formula places every time inside the
  almost-sure event. A future general two-process formula should reuse the predictable product
  kernel and identify its representative directly.
* **Concept clarity.** The two-state benchmark now spells out the function and coefficient
  restrictions. The real-strip comparison concerns deterministic transforms at zero terminal
  variance weight. The unrestricted time-dependent two-process formula remains a frontier item.
* **Elegance.** The Gram-barrier argument rules out zeros of the linear-flow denominator at
  endpoint correlations as well. A continuous logarithm of that denominator is a natural
  intermediate result for the classical little-trap representation.

A read-only follow-up on the revised stochastic layer found one shared uniqueness argument and
no remaining scalar driver object alongside `IsFilteredPreBrownian`. A baseline-to-candidate
Lean comparison checked the 41 original public declarations of the natural-filtration module.
Forty expanded types printed identically. For the remaining type, the displayed compiler-generated
proof of a numeral instance changed; the exact original statement elaborated with the new theorem.

The two-state benchmark names the bounded-derivative, two-driver theorem it actually derives.
Its full status applies to that restricted result. The one-driver frontier theorem with general
time-dependent testing and the specific complex-axis little-trap branch are separate tasks.
This local review does not record an upstream maintainer decision.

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
connector (`Models/ModelFree/MarketCallPrice.lean`, `SVI/Market/MarketRealisation.lean`). The choice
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
- **Renames finished.** `memLp_uncurry_trimMeasureT` → `memLp_uncurry_trimMeasure`,
  `norm_itoAssemblyT` → `norm_itoAssemblyHorizon` (their objects were renamed in this branch);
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
   Lean in the loop. [done: `hf.submartingale_norm`, `convexOn_zpow`; the December 1 review records the Mathlib replacement for `iSup_rpow_of_monotone`]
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
