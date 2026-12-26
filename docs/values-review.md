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

### Public use across all eight lenses

Trace each foundational result to a named theorem in a worked application. Check what a user
can derive after importing only `MathFinLib`, which definitions they can reuse and what extra
hypotheses they need. Record any missing mathematical step or use of a second representation.
Read the proof and the stated scope even if the compiled check already finds a client in that
area. An unrelated call, a copied statement or an API test does not demonstrate the result.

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

## 2026-12-25 — corpus 1586, modules 1886 — the entries without a place on the tree, and the follow-ups of the review

The branch carries out the follow-ups of the last two reviews (#1102) and gives a place on the tree to
the corpus entries that had none, by a theorem that uses them or by folding them into the entry that
contains them. It includes the LIBOR market model of Huishu Xue (#1340). Three reviewers split the
eight lenses on the joined branch: prose, first principles and clarity; coherence, slop and register;
inspired and beautiful mathematics, architecture and use. No statement is contradictory. The findings
below were fixed on the branch unless they appear under next work.

- **Inspired math.** Convex order on the line is the order of the call prices at a common mean. With
  Strassen's theorem, two laws are the marginals of a martingale step exactly when the calls are
  ordered (`exists_martingaleKernel_iff_callTransform_le`). The identity behind it had been proved for
  Dupire's formula and used there only.
- **Beautiful math.** The first default of independent names adds the hazard curves, whatever the
  curves are. The entry had assumed exponential times. A callable convertible bond is worth the value of
  the game between its holder and its issuer, with the two stopping rules named.
- **Architectural ingenuity.** The verification theorems and the comparison of viscosity solutions speak
  of one equation, so a smooth value is the only bounded viscosity solution. A stochastic Volterra
  equation with a singular kernel has a solution, for Lipschitz coefficients. An intensity gives a
  compensator, and the Snell envelope of a scheduled exercise has one.
- **Coherence.** The survival curve had two definitions and has one, `survivalFromIntensity`. The log
  contract had its own notion of Brownian motion, on real time and without independence; it uses
  Mathlib's now. The namespaces `FilteredIto.Common…`, named after files that are gone, are one
  namespace.
- **First principles.** The ratios of performance ask for square-integrable returns. For others Mathlib's
  variance is zero by convention, and their invariance would say nothing.
- **Prose against statement.** The tree said that the LIBOR model prices every caplet by Black's formula;
  the theorem asks for a positive variance and strike, and the tree says so. Weights on states were
  called a pricing measure without being one. Two texts left out the condition under which the
  convertible bond is a game.
- **Zero slop.** Two parallel branches had changed one signature and one lemma's place, and the joined
  tree did not compile; a reviewer found the first by reading. Every joined branch is compiled as a whole
  before its review from now on.
- **Credit.** The LIBOR files keep their author's commits and headers. A lemma of axknxla moved to a file
  whose header names them. All folded entries were the maintainer's.

### Next work in order

1. Worked examples for execution, Volterra equations, Kou prices and the LIBOR model. [#1344]
2. The Esscher tilt of a Kou law is a Kou law. [#1345]
3. Volterra equations: more kernels, a random forcing, a shorter existence proof. [#1343]
4. The LIBOR model as a market, and game options in a finite complete market. [#1349]
5. Adapted schedules for the mean cost of execution, and the limit of the discrete optimum. [#1347]
6. Netting any finite family of trades lowers the SA-CCR exposure. [#1346]
7. Payoffs with a kink, stochastic Fubini at all times, local time continuous in the level. [#1348]
8. Shared steps that still have two proofs, and general lemmas in model files. [#1342]

## 2026-12-25 — corpus 1584, modules 1870 — the clean-up of the calculus, and entries that prove their name

The branch finishes the clean-up of the stochastic calculus and raises the standard of the corpus, the
examples and the landmarks. Four reviewers split the eight lenses on the joined branch: prose against
statement, first principles, coherence and register, architecture and examples. No statement is
contradictory and none is weaker than the one it replaces. The findings below were fixed on the
branch unless they appear under next work.

- **First principles.** A solution of a semimartingale equation has drivers with an integral, by
  definition. Before, on a filtration that is not complete, the integral could be the process `0` by
  convention, and `X = J` would have solved every equation. The binomial entry says that exactly one
  probability is fair and, apart from that, that every claim is replicated; as one statement it said
  less.
- **Architectural ingenuity.** One differentiability hypothesis, `HasC12On`, serves every Itô formula,
  with jumps and without. The local integral is one local martingale on the half-line, and the
  integral of a locally bounded integrand is a case of it. The dependence of the indifference price on
  the risk aversion uses two facts on attained maxima with a penalty, and says so.
- **Coherence.** The kernel `e^{−κ(T−s)}` and its variance were proved for the Vasicek model and again
  for the Ornstein–Uhlenbeck density. They are one file in the probability layer. The bound of a
  Gaussian density and the predictability of the clock had two proofs each.
- **Concept clarity.** The notes on distortion risk measures explain why value-at-risk and expected
  shortfall are distortions; they had said that this was not proved. The notes on the first contact
  time explain why it is optimal.
- **Prose against statement.** Three descriptions left out a hypothesis. Five rows of the migration
  guide named a replacement that does not state the removed result; each names the library lemma now.
  Three worked examples claimed a little more than they proved, and prove it now.
- **Credit.** One removed entry was by Yang Ye and says something no other entry does; it is back.
  Three others of theirs were folded into more general ones after they agreed on #1024.

### Next work in order

1. The optimality of the first contact for every set of exercise dates, so that the Bermudan and the
   American statements are one. [#1102]
2. Itô's formula for one state on an open set, with a short name for its differentiability
   hypothesis. [#1102]
3. A pricing measure equivalent up to the horizon only, for self-financing portfolios. [#1102]
4. The second name of the American exercise boundary in `MarketPrice.lean`. [#1102]

## 2026-12-25 — corpus 1606, modules 1871 — local time, viscosity solutions, flows and the Malliavin derivative

The branch joins sixteen contributed pull requests, ten by axknxla and six by Yang Ye. One reader took
each. Three reviewers then split the eight lenses on the joined branch. No theorem is false or vacuous.
The findings below were fixed on the branch unless they appear under next work.

- **Inspired math.** Alexandrov's theorem serves twice: in Ishii's lemma, which gives the comparison
  of viscosity solutions, and in the uniqueness of risk contributions at almost every portfolio. Local
  time gives the Itô–Tanaka–Meyer formula and the time value of a call. The Malliavin derivative gives
  one weight for the delta of every Lipschitz payoff. The solution of a stochastic differential
  equation is differentiable in its start, and with that the Feynman–Kac solution is constructed.
- **Architectural ingenuity.** The class of functions that defines the Malliavin derivative is larger
  than the usual one. The smooth functions of compact support give the same operator
  (`graph_malliavinDeriv_eq_closure_hasCompactSupport`), so it is the derivative of the textbooks. A
  stochastic Volterra equation may have its own kernel for each component. Two worked examples on the
  Heston model needed one step, that its price depends on the parameters and the start only. It is a
  theorem of the library now (`Heston.price_eq_of_solvesSDE`).
- **Coherence.** Several facts had two proofs, among them the change to an exponentially tilted law, a
  function whose integrals over half-lines vanish, and the uniqueness of a law with a given transform.
  Each has one now. A lemma on linear maps and two on the continuous part of the covariation moved to
  the files of their subject. The definition that only named the payoff of a gap option is gone.
- **First principles.** The entry on the derivative of the mean asks for one derivative of the
  coefficients instead of two. An option on a put has exactly one critical price when the first strike
  is below the discounted second one. The bond that converts into nothing is worth the straight
  defaultable bond in the game. The time value of a call says that the local time is integrable.
- **Prose against statement.** One sentence said that the Feynman–Kac solution is unique for a payoff
  with a kink, where its existence is not proved. One entry named another for a hypothesis which that
  one does not have. Each of the new docstrings says what is not proved: the existence of viscosity
  solutions, of a Volterra solution with a singular kernel, and of jumps of infinite variation.
- **Credit.** Every commit keeps its author. axknxla is named in the header of the market file, whose
  measure for a tilted law comes from their proof. The notes on contributors list the new results.

### Next work in order

1. One Hamilton–Jacobi–Bellman equation for the verification theorems and for the comparison of
   viscosity solutions, and then the value function as the solution. [#1102]
2. A stochastic Volterra equation with a singular kernel that has a solution. [#1102]
3. A market with a complete filtration, so that the time value of a call applies to a market the
   library builds. [#1102]
4. The delta and the pricing equation for a payoff with a kink. [#1102]

## 2026-12-25 — corpus 1575, modules 1810 — limits of the tree, laws of Brownian motion, and Poisson measures

The branch joins fifteen contributed pull requests, by axknxla, Yang Ye and Aleksey Salkutsan. Three
reviewers split the eight lenses over the first twelve, and one reader took each of the last three. No
theorem is false or vacuous, and no header names a wrong author. The findings below were fixed on
the branch unless they appear under next work.

- **Inspired math.** The American put of the binomial tree converges to the Black–Scholes American
  put, over all stopping rules. The whole path of the log-price converges, by Donsker's invariance
  principle. Every martingale of a Brownian filtration has a stochastic integral, with no second
  moment asked. The Burkholder–Davis–Gundy inequalities, the law of the iterated logarithm and the
  existence of Poisson random measures are proved.
- **Architectural ingenuity.** The value of stopping Brownian motion with drift depends on nothing
  but its law. This was proved for the put. It is now stated for any bounded continuous reward
  (`stoppingValue_logState_eq`), and the equality of the American put for the raw and the usual
  filtration is a corollary, with no condition on the strike or the rate.
- **Coherence.** That the integrand of a square-integrable martingale is square integrable had a
  proof of its own, 75 lines long. It is the case `p = 2` of the moment inequality. The law of a copula,
  the constant hazard and the measurability of a sum over a random number of marks each had a second
  copy.
- **First principles.** The representation of integrable claims says which part is unique, in the
  corpus entry as well as in the library.
- **Prose against statement.** The default probability of a loan is between 0 and 1 where the density
  of the pool loss is given a credit meaning. The criterion for the revealed market is an equivalence
  and reads as one. The counterexample to Piterbarg's formula names whose formula it is and what it
  refutes. The limit of the path does not claim more for discontinuous functionals than it proves.
- **Credit.** Aleksey Salkutsan holds the copyright of the downside metrics, at their request. The
  notes on contributors list the new results.

### Next work in order

1. One convergence argument for the three limits of the binomial tree. [#1077]
2. The iterated explicit finite-difference scheme is stable. One step is monotone and bounded
   already. [#615]
3. The mixture density of the Ornstein–Uhlenbeck equation is the law of its solution. [#1079]
4. Small repetitions. [#1078]

## 2026-12-25 — corpus 1545, modules 1769 — one Itô integral

Three reviewers split the eight lenses and read the branch after it compiled. No theorem is false or
vacuous. Four more compared the statements that were removed since v3.1.0 with what replaced them. The
findings below were fixed on the branch unless they appear under next work.

- **Architectural ingenuity.** The Itô integral for a Brownian motion on its own filtration was a
  second development beside the one for any filtration. It is gone, and the integral on the Brownian
  filtration is a case of `itoIntegralCLM`. The bracket, the Riemann sums, stochastic Fubini, the
  characterisation of the integral and Girsanov's theorem hold for any filtration now. There was also
  a second operator that cuts an integrand to a time interval; `CommonLocality.bandRestrict` is the one
  that stays.
- **First principles.** The integral up to `T` reads the integrand on `(0, T]` only. So the continuous
  version of the integral on `[0, ∞)` is glued from the versions on `[0, n]`, by the lemma that also
  serves the local integral and the martingale isometry (`exists_continuous_version_of_forall`). The
  statement now also says that the version starts at zero.
- **Inspired math.** The conversion had dropped that the half-line integral is a martingale at every
  time, not only for its continuous version. It is back, with the conditional expectation formula it
  rests on.
- **What the last refactors removed.** No main theorem was lost, but five results had no replacement
  that proves as much. They are stated again on the present objects: the fixed point of a Volterra map
  (`Volterra.existsUnique_fixedPoint_of_volterra`), Riemann sums on equal steps for an unbounded
  integrand (`tendstoInMeasure_riemannσ_localItoMod`), the Heston transform on the closed strip, as a
  local martingale and at a stopping time (`IsHestonState.integral_transform_stopped`), the loss of a
  constant-product pool for a geometric Brownian price, and the integral past its horizon. The Heston
  identity now asks `κθ ≥ 0`, and the pool result asks `L ≥ 0` and the null sets at time zero.
- **Prose against statement.** Thirty rows of the migration notes named a replacement that asks for
  more or proves less than the old statement, or were missing. They say now what changed. Descriptions
  that spoke of the natural filtration say "any filtration" where the statement takes one.

### Next work in order

1. The mean of Itô's formula for square-integrable coefficients, and the second moment of the
   reflected solution: they held for the earlier objects and are not stated for the present ones.
   [#1083]
2. State the Heath–Jarrow–Morton model for any filtration. It is on the Brownian filtration. [#951]
3. The small lemmas that repeat Mathlib or BrownianMotion: delete ours and use theirs. [#1022]

## 2026-12-24 — corpus 1545, modules 1779 — one Itô formula

Three reviewers split the eight lenses and read the branch after it compiled. No theorem is false or
vacuous. The findings below were fixed on the branch unless they appear under next work.

- **Architectural ingenuity.** The library had several families of Itô formulas for one Brownian motion
  on its own filtration, with remainder estimates of their own. They are gone. The formula is proved
  once, for predictable coefficients and finitely many Brownian motions, and the case `X = B` holds on
  any filtration. The chain rule for `f(t, X_t)` with one process is `HasItoDifferential.comp_time`,
  and the product rule is an instance of the rule for two processes.
- **First principles.** `f(t, B_t) - f(0, B_0) - ∫ (f_t + ½ f_xx) ds` was a local martingale for the
  filtration with the null sets added. It is one for the filtration itself, because a continuous
  adapted process that is a local martingale for a larger filtration is one for the smaller
  (`isLocalMartingale_of_le_filtration`). The American put used the larger filtration and
  descended at the end. It works on the Brownian filtration throughout, and the larger
  one is deleted.
- **Coherence.** The mean of `f(X_τ)` had three proofs. It has one,
  `HasItoDifferential.integral_comp_eq`, which now also gives the integrability of `f(X_τ)` and asks
  nothing of the filtration. That a Brownian motion is zero at time zero was proved beside Mathlib's
  own statement of it.
- **Inspired math.** Itô's formula with an `L²` stochastic term holds at every time up to the horizon,
  for any square-integrable integrand, where it was stated at the horizon for a bounded one. The
  density with constant volatility names its integrand. The density that makes the increments of one
  period fair comes with their integrability.
- **Prose against statement.** Some rows of the migration notes named a replacement that proves less
  than the removed entry. They say now what is no longer stated. Two descriptions omitted that the
  Brownian paths are continuous.
- **Zero slop.** Eleven entries are removed in favour of the general ones, with about 14,600 lines of
  the library.

### Next work in order

1. One name for the integral against a Brownian motion: the integral on the natural filtration is the
   general one on that filtration. [#951]
2. Itô's formula on `[0, ∞)` in one statement: the local martingale, equal on each horizon to the local
   Itô integral of `f_x(·, B)`. [#951]
3. The pathwise formulas and the formula with jumps ask for `f` in the older class `IsC12On`. Convert
   them to `HasC12On`. [#951]
4. The statements with a long list of derivative hypotheses take one hypothesis on `f` instead. [#951]

## 2026-12-24 — corpus 1554, modules 1814 — finance models on one Itô differential, second part

Three reviewers split the eight lenses and read the branch after it compiled. No theorem is false or
vacuous. One corpus entry had become weaker in the conversion and is restored. The findings below were
fixed on the branch unless they appear under next work.

- **Architectural ingenuity.** The Black–Scholes and the Bachelier model each proved that their pricing
  law is unique. The reason is one: a price with the Itô differential `dS = ψ dB`, `ψ` without zeros,
  is a martingale under a single law on the Brownian filtration
  (`trim_eq_of_martingale_of_hasItoDifferential`). Both models are now a few lines. They need only that
  the volatility is not zero, and for Black–Scholes that the initial price is not.
- **Inspired math.** The short rate is a process on each path and solves its equation. The integrated
  rate in the bond price is its integral over time, by integration by parts
  (`mf-hull-white-rate-equation`). Gyöngy's theorem concludes that the two processes have the same laws,
  from the uniqueness of the forward equation, where it gave the means of test functions before.
- **Prose against statement.** Twenty-seven descriptions and scopes said that the short-rate equation is
  cited and not proved. They say now that it is proved for constant volatility and continuous Brownian
  paths. The entries on Dupire's formula and the gamma swap did not mention that the paths of the
  Brownian motions are continuous.
- **Coherence.** The integrated rate of the model without drift was defined beside the Ho–Lee rate, of
  which it is the case of zero drift. The Doléans density of a constant had two proofs. The
  exponential step after the horizon is stated for any filtration.
- **Concept clarity.** The one Itô process of the library had no node on the blueprint. It has one,
  `def:ito-differential`, and the models rest on it there too.
- **Proof economy.** The older drift operator, the density-restricted uniqueness theorems and the
  second construction of the short rate are gone. The library is about 2,500 lines shorter.

### Next work in order

1. Delete the older Itô formulas and state their entries with `HasItoDifferential`; then one name for the
   integral against a Brownian motion. [#951]
2. The existence and uniqueness of the pricing law is written twice, for a pricing measure and for a local
   one, in both models. [#951]
3. The driver of a constant market price of risk is a Brownian motion of any filtration, not only of
   the natural one. The uniqueness theorem gives the pricing law of a local volatility model with
   positive volatility. [#951]

## 2026-12-24 — corpus 1555, modules 1815 — Itô's formula for continuous semimartingales, and the Poisson integral

Three reviewers split the eight lenses and read the branch. No theorem is false or vacuous. The findings
below were fixed on the branch unless they appear under next work.

- **Inspired math.** Itô's formula for a function of time and of finitely many continuous semimartingales
  is written with stochastic integrals against the processes and against their covariations, so no
  decomposition has to be chosen. The compensated Poisson integral of a bounded predictable process is
  the stochastic integral of the theory of semimartingales.
- **Prose against statement.** The texts said that the two Poisson integrals agree without the
  conditions on the integrand, and that integrands with marks are sums of the ones here, which nothing
  proves. They state now what is proved. The example on default protection says that a payment of `1` at
  the first event rests on a fact which is not proved.
- **First principles.** The mean and the second moment of the integral stood without its integrability,
  and an integral that does not exist has the value `0` in Lean. `memLp_stochInt_compensatedProcess`
  is part of the entry now.
- **Proof economy.** The integral over a box of times and marks is Fubini's theorem and went through a
  Stieltjes measure. The probability of no jump in a set was proved inside an example. It is
  `PoissonRandomMeasure.measureReal_count_eq_zero`, and the example uses it twice in place of a limit.
- **Coherence.** That a continuous process is its own process of left limits was proved in three files.
  It is stated once, beside the definition of the left limits.
- **Public use.** `DefaultSwapGain.lean`: at the fair premium the variance of the gain on default
  protection is the probability of a default before the maturity.

### Next work in order

1. A Poisson random measure exists for every σ-finite intensity, no two jumps share an instant, and the
   number of jumps with a mark in a set of finite intensity is a Poisson process. [#1050]
2. State the entries that still use the older Brownian integral with `stochInt`, and remove that
   integral. [#951]

## 2026-12-24 — corpus 1546, modules 1809 — finance models on one Itô differential

Three reviewers split the eight lenses and read the branch after it compiled. They found no false or
vacuous theorem. The delta hedge, simple strategies, the change of numéraire, loss-versus-rebalancing,
Merton's equity and the bond market each had their own notion of a price process and of its gain. They
are stated now with `HasItoDifferential` and one notion of a self-financing portfolio. The findings
below were fixed on the branch unless they appear under next work.

- **Architectural ingenuity.** All three reports met at one missing rule. Hold `φ` in the assets and put
  the rest of `X` in the bank account: this is self-financing if and only if `X` moves by the gains of
  the assets and the interest on the rest (`isSelfFinancingPortfolio_residual_iff`). The Black–Scholes
  hedge and the rebalancing strategy of a pool are the case of one asset. The delta hedge of a pricing
  function is now a differential of the price, and the hedge follows from the rule.
- **First principles.** The hedge is self-financing on the closed interval up to the maturity. It asks
  only that the price be positive with constant volatility: the drift may be random and there may be
  several Brownian motions. The settlement at the expiry was a separate module and is gone.
- **Prose against statement.** A docstring said that a rebalancing strategy exists, and the module
  proved its uniqueness only. `exists_isRebalancingValue` is the existence, and it is in the corpus
  entry. The module on delta hedging claimed stochastic volatility; it says now that the pricing
  function depends on the time and the prices, and what that covers.
- **Proof economy.** Constant holdings were proved by hand twice beside a lemma with no user, and the
  exponential of an integral was differentiated twice. Each has one proof
  (`isSelfFinancingPortfolio_elim_const`, `exp_setIntegral_Ioc_eq_one_add`). Two processes with the same
  differential differ by their initial values (`HasItoDifferential.ae_forall_sub_eq`), which replaces a
  subtraction written out by hand. The loss of a pool with a concave value is not negative without any
  hypothesis on the volatility.
- **Public use.** `NumeraireChange.lean` takes the call hedge to shares of the stock, and has holdings
  that are self-financing although the interest on the debt alone is not integrable.

### Next work in order

1. State the short-rate models and the remaining users of the older integral with
   `HasItoDifferential`, and remove that integral. [#951]
2. A market form of `IsSelfFinancing` that ties the measure and the filtration of the Brownian family
   to those of the market. [#951]
3. One finite-variation argument for the two theorems that a local martingale has no drift, and one
   lemma that a measurable function of time is predictable. [#1022]
4. Reindexing of a portfolio, so that a traded asset can be the numéraire of a `Market`. [#951]
5. Retire `ItoProductRule.lean`, `gbm_solves_sde` and `europeanCall_hedge_in_price`, or connect them.
   [#951]

## 2026-12-24 — corpus 1546, modules 1804 — one theory of stochastic differential equations

Three reviewers split the eight lenses and read the branch after its first form. Three others then read
it for economy, for the statements and for the prose, and one more read the last corrections. No false
or vacuous theorem was found. The library had a vector theory of these equations and, beside it, a
scalar theory in `L²`, one for the square-root equation, one for the Heston state and one for the
reflected equation, each with its own notion of solution. There is one notion now, `IsSDESolution`, on
any filtration and for finitely many Brownian motions, and it is the same as an Itô differential with a
start. The branch is about six thousand lines shorter than what it replaces.

- **Architecture.** Iteration, pasting and Grönwall's inequality are in files of their own
  (`PicardIteration.lean`, `Pasting.lean`, `Gronwall.lean`). The Lipschitz and the reflected equation
  had an iteration each, and share this one. The Lipschitz, the Hölder and the Heston equation share the
  step from one interval and one kind of start to all of them.
- **Mathematical quality.** The scalar theorem is for a Lipschitz drift and a diffusion coefficient with
  Hölder exponent 1/2, with several Brownian motions: existence for all time, uniqueness and comparison
  of two solutions. The Lipschitz equation in one dimension and the square-root diffusion are cases.
- **First principles.** The Heston equation has one law of the solution for each law of the start, for
  all real parameters. Before, the library had a solution for admissible parameters and compared two
  solutions only on one probability space. Nothing said that the price of a payoff is a function of the
  parameters.
- **One Feynman–Kac formula.** It is stated for an Itô process, a rate that is a process, and a solution
  that is smooth before the horizon only. The formulas for a diffusion, for a Lipschitz equation, for
  the Heston model and for the bond with a Cox–Ingersoll–Ross rate are cases. The characteristic
  function of the Heston model and that bond price are cases of one exponential-affine transform.
- **Concept clarity.** Texts that said "the solution" where a filtration must contain the null sets say
  so. The Heston pricing equation is written with one operator, `hestonOperator`.
- **Credit.** The existence and uniqueness of the square-root equation and of the Heston state were
  Granville Gu's, and the vector theory axknxla's. Their arguments carry the general theorems, and the
  headers of the new files name them.
- **Public use.** Seven applications use the new theorems from `import MathFinLib`. In
  `HestonTwoDesks.lean` two desks simulate the model on different probability spaces and quote the same
  price.

### Next work in order

1. State the finance models that still use the older integral for `HasItoDifferential`, and remove that
   integral. [#951]
2. The discounted Heston asset is a true martingale, so that `E[S_T] = S₀ e^{(r−q)T}`. [#889]
3. A solution of the reflected equation from a start without a second moment. [#947]
4. Coefficients that are only locally Lipschitz, with an explosion time. [#947]
5. The averages of `SteklovAverage.lean` for functions with values in a normed space. [#947]

## 2026-12-24 — corpus 1546, modules 1823 — one stochastic calculus, first step

Three reviewers split the eight lenses and read the branch twice, before and after the corrections. No
false theorem was found in either reading. This step joins the integral built from the isometry with the
general integral of #1019, ties each notion of an Itô process to `HasItoDifferential`, and leaves one
exit time of an open set, capped at a horizon. The findings below were fixed on the branch unless they
appear under next work.

- **Architecture.** For a Brownian motion with continuous paths the two integrals are proved equal
  (`IsIntegralOperator.localItoMod_ae_eq`), and a process with an Itô differential is, up to the horizon,
  a continuous semimartingale (`HasItoDifferential.exists_isSemimartingaleDecomposition`). A theorem on
  the general integral now applies to the Brownian one. Until now nothing tied them.
- **Mathlib and BrownianMotion.** The library had its own closed and half-open intervals up to a
  stopping time. They are BrownianMotion's `stochIcc 0 τ` and `stochIoc 0 τ` now. Hitting times are
  Mathlib's `hittingAfter`.
- **Proof economy.** The exit times written by hand for the American put (from the contact set, from a
  rectangle, from the interior), for the perpetual put and in the local Itô formula are one, `exitCap`.
  Its adapted form is one stopping rule (`exitRule`). `BrownianIntegral.lean` proved the locality of the
  integral a second time and now cites it.
- **First principles.** The first form of `exists_isLocalMartingale_localItoMod_ae_eq` said nothing for
  some integrands: a rate `1/t` on a null set is predictable and locally bounded, and no horizon gives
  it a finite energy on every path. The theorem now speaks of every version of the integrand, and
  `IsLocallyBounded.exists_pathwiseSquareIntegrable` shows that a version with finite energy exists.
- **Concept clarity.** The texts said "almost every path" where a theorem asks every path, left out the
  null sets at time zero, and forgot the paths that start outside the set when they described an exit
  time. They state the hypotheses now.
- **Mathematical quality.** The class of functions for Itô's formula in time and space (`HasC12On`) asks
  for the time derivative on the interior of the set only, so the set can be a closed interval of time.
- **Credit.** Lemmas on hitting times by axknxla and on stochastic intervals by Granville Gu moved to
  other files. The first draft of those files named the maintainer alone. Both name their authors now.
- **Public use.** `SemimartingaleGains.lean` uses both results from `import MathFinLib`: a stock given by
  its Itô differential has gains, discrete rebalancing converges to them, and for a Brownian motion they
  are the Itô integral.

### Next work in order

1. One theory of stochastic differential equations: the square-root equation, the Heston state and the
   Lipschitz equation in one coordinate as cases of `SolvesSDE`. [#951]
2. Remove the older integrals that know the filtration of the Brownian motion only, and state their
   consumers for `HasItoDifferential`. [#951]
3. One class of functions for Itô's formula. `IsC12On` remains for the formula along one path and the
   formula with jumps, and four statements still list the derivatives one by one. [#951]
4. Itô's formula for a continuous semimartingale with the general integral, along any partitions. [#951]
5. Public uses for `exitRule`. [#1025]

## 2026-12-24 — corpus 1544, modules 1823 — the whole library, entry by entry, and the general stochastic integral

This review covered the whole library. Every corpus entry on main was read against its Lean statement,
the modules were read by area, and the new modules of #1019 by axknxla (the general stochastic integral
and duality) were read by five reviewers. Then a panel of three split the eight lenses over the corrected
tree. The findings below were fixed on this branch unless they appear under next work.

- **First principles.** Seven published entries had hypotheses that nothing satisfies, so they proved
  nothing. Four asked for the number of arrivals at negative times too (`pp-thm-3.3.5`,
  `pp-thm-3.3.9`, `pp-thm-3.3.10`, `mf-poisson-merged-arrivals`). Three asked for a market with the
  numéraire `(1 + y)^⌊t⌋` at every real yield, and at `y = -1` it is zero
  (`mf-bond-price-duration-market`, `mf-key-rate-market-price`, `mf-bond-price-convexity-market`). An
  eighth, `mf-black-scholes-pricing-measure-unique-bounded`, asked for a pricing measure with a bounded
  density, which exists only when the drift is the interest rate. It and `mf-poisson-merged-arrivals` are
  gone, because another entry covers them. The other six are restated, and the library shows an object
  that satisfies the new hypotheses. No earlier gate or review had seen this. The way to
  find it is to put the edge values into each hypothesis that starts with "for all".
- **Concept clarity.** 234 of the 1493 entries have a new description or scope note. About half named a
  file or lemma that is gone, or told the history of the entry. 35 claimed more than the
  statement, 31 left out a hypothesis, and 44 did not say that the result is one line of algebra.
- **Mathematical quality.** The two-fund theorem is new, for random returns with a positive definite
  covariance matrix, and with the proof that the two funds exist. The exercise boundary of the American
  put has a positive second derivative. The Gaussian risk formulas are about losses with that law and no
  longer about two real functions.
- **Architecture.** A market with two states is a market with finitely many states and has no
  definitions of its own. One notion says that a process counts arrivals (`IsArrivalCount`), and the
  theorems on Poisson streams and on ruin use it.
- **Proof economy.** The affine rule for Gaussian risk had four special cases with their own proofs, and
  the mean of a martingale gain was computed twice in #1019. Each has one proof now.
- **Mathlib and BrownianMotion.** #1019 states Émery's topology, σ-martingales and the vector integral on
  BrownianMotion's predictable σ-algebra and on Mathlib's `Martingale`. The reviewers found no copy of
  a result of either in it.
- **Credit.** The deletion of an old module had removed the note that its statement of the Itô drift comes
  from Tamás Nagy's work. The note is back, in the module that has the statement now. Whoever deletes a
  module has to move its references with its content.
- **Elegance.** The two-state theorem is one weight function and one condition on signs
  (`hasEMMMultiState_two_iff`). It is the argument to imitate.
- **Public use.** The two-fund theorem has an application, a fund house that needs two funds
  (`TwoFunds.lean`). Eight results still have none.

### Next work in order

1. One integral and one Itô process, from the general integral of #1019. [#951]
2. The steps that the general integral leaves: Girsanov for a measure that is only absolutely continuous,
   one second fundamental theorem, one theory of the indifference price. [#1020]
3. An example for each list of assumptions that has none. [#1023]
4. Entries that prove less than their name. [#1024]
5. One proof for each result, by area. [#1022]
6. The Gaussian short rate with a volatility that is constant on pieces, once. [#1021]
7. Landmarks and worked applications that are missing. [#1025]

## 2026-12-23 — corpus 1483, modules 1728 — the integral with jumps, control, optimal portfolios and superhedging

Four independent reviews split the eight lenses over the 50 entries and the new modules of fourteen
pull requests by axknxla (#926, #929, #930, #932, #933, #934, #936, #937, #938, #939, #940,
#941, #942, #944), on the merged tree. The findings below were fixed on this branch unless they
appear under next work. No statement was found to say something false.

- **Mathematical quality.** The integral of a predictable locally bounded process against every
  semimartingale, jumps included, is the center of the group: its rules, the quadratic covariation,
  Itô's formula, the bracket and Burkholder's inequality all start from it. The next best is a pair on
  one-period portfolios. For a strictly concave utility bounded above, an optimal one exists exactly
  when there is no arbitrage. The marginal utility there is a pricing density if all portfolios nearby
  have finite expected utility, and a counterexample shows that the condition matters.
- **Concept clarity.** This is where most findings were. Fifteen entries left out a hypothesis or named
  a stronger theorem than they prove: the strict concavity in the theorem on cosets, a positive
  strike, a filtration that contains the null sets, a positive wealth and horizon in Merton's problem, a
  formula that holds at each time and not at all times at once.
- **Proof economy.** The Itô formula with predictable coefficients proved again that a time integral is
  adapted and continuous and that the clock is predictable. It uses `DriftPath.lean` and
  `WienerIntegralIto.lean` now. The cut-off of an integrand at a stopping time was proved twice and is
  `PathwiseSquareIntegrable.stopFactor_mul`.
- **Architecture.** Measurability of the power utility sat with Merton's problem and is with the
  utility. Two structures were called `IsItoProcess`, one private; that one is `IsItoSystem`.
- **Mathlib and BrownianMotion.** The dual formula for the relative entropy had its easy half proved
  twice. The library has several words for an interval that ends at a stopping time, one of them
  BrownianMotion's. That is next work.
- **Credit.** Modules that took over older code name both authors on both header lines.
- **Elegance.** One convex function, `√(1 + x²)`, controls the integral against every local martingale
  (`isIntegrator_of_isLocalMartingale`). It is the argument to imitate.
- **Public use.** Merton's theorem and the optional decomposition had no worked application. The first
  says now what a wrong fraction of stocks costs (`WrongFraction.lean`), the second what the seller of a
  call at the upper price keeps (`CallUpperPrice.lean`).

### Next work in order

1. Agreement of the integral with jumps with the older integrals, and Itô's formula for continuous
   semimartingales in that notation. [#951]
2. One notion of an Itô process, and one word for an interval that ends at a stopping time. [#951]
3. Contracts and portfolios that are defined twice, and credit payments at default with a random
   intensity. [#951]

## 2026-12-23 — corpus 1433, modules 1679 — the Zakai equation, robust Snell envelopes and Schrödinger potentials

Three independent reviews split the eight lenses over the 20 entries and the new modules of six pull
requests by axknxla (#925, #928, #935, #943, #945, #946), among them the Lean proofs for MF-OP-004,
MF-OP-012 and the aggregation half of MF-OP-010. The findings below were fixed on this branch unless
they appear under next work. No statement was found to say something false.

- **Credit.** Zhouding Liu's preprints are the first public written accounts of the three answers. The
  Lean proofs are by axknxla, later and independent. The records, the entries, the map and the modules
  say so in the same words, and that the proofs in the preprints were not checked here.
- **First principles.** The moving-frame identity asked for a path of finite variation that follows from
  the first hypothesis. The hypothesis is gone. The entry on the American price dropped the property
  that makes the process a Snell envelope at every stopping time. It states it now.
- **Concept clarity.** About a dozen sentences left out a hypothesis that the theorem has: nonempty families,
  countably many assets, laws relative to which entropy is finite, schedules of finite variation, the
  means that a smile must have.
- **Mathlib and BrownianMotion.** An optional time is a stopping time of the right-continuous filtration
  (`isOptional_iff_isStoppingTime_rightCont`). The library had both notions and no link.
- **Proof economy.** The dyadic time after a random time was defined twice, with the same two bounds.
  One definition is left (`dyadicAfter`), and the older proof of thirty lines is ten.
- **Architecture.** The map tagged a corollary of the closedness theorem that no proof uses. It tags the
  theorem that the calibration uses, `exists_change_tendsto_measurable`.
- **Register.** The lemmas on optional processes are named `isOptionalProcess_*`, apart from those on
  optional times.
- **Elegance.** The energy identity for the Zakai equation removes the whole control by a moving frame,
  so the jump times never enter. It is the argument to imitate.

### Next work in order

1. An explicit solution of the Zakai equation, and one notion of an Itô process. [#948]
2. A path space that satisfies the rules of a concatenation, and a worked exponential hedge on an
   infinite space. [#948]
3. Shorter proofs of the kernel estimates, and one heat kernel. [#948]

## 2026-12-23 — corpus 1413, modules 1636 — Lipschitz equations, ruin bounds, Carr–Madan and tranche correlation

Three independent reviews split the eight lenses over the 16 entries and the new modules of six pull
requests by two contributors (#916, #921, #922, #924, #927, #931). The findings below were fixed on
this branch unless they appear under next work. No statement was found to say something false.

- **Credit.** An earlier Lean proof of the uniqueness of the Kyle equilibrium (MF-OP-008), by Ali
  Shehral, has been public since 3 November 2026. We missed it, because our searches had not covered
  GitHub. The record, the map, the entry and the module name it now, before the proof in this library
  by Alfredo Garcia. The searches of MF-OP-006, 007 and 017 were extended in the same way and found no
  proof that we had missed. Every solved record names the author of the Lean proof, and of the first
  written account where there is one.
- **Mathematical quality.** The theory of Lipschitz equations is complete in the usual sense: existence
  and uniqueness for any start, Yamada–Watanabe, the Markov property, and a price that is a function of
  the state (`Market.priceAt_ae_eq_value_solutionKernel`). The SDE landmark was the L² fixed point. It is
  `IsLipschitzCoeff.exists_unique_solvesSDE` now.
- **Mathlib and BrownianMotion.** The half-line integral in Plackett's identity was a dominated
  convergence argument by hand. It is `integral_Iic_of_hasDerivAt_of_tendsto'`.
- **Proof economy.** The bound `φ ≤ 1/√(2π)` was proved twice, and the derivative of the conditional
  density twice. Each is one lemma. The derivative of a tranche in the correlation repeated the one of
  the stop-loss. It is the difference of two stop-losses.
- **Architecture.** The mean of the conditional default probability was proved from the bivariate
  normal distribution. It is the smoothing of `Φ` over a Gaussian, which sat in a file on dividends and
  has its own module now (`NormalSmoothing.lean`).
- **First principles.** A solution on `[0, ∞)` is a solution up to an exit time
  (`SolvesSDE.isSolutionIn`). The bridge asked for a start on every path and existence gave it almost
  surely. `IsLipschitzCoeff.exists_solvesSDE_forall_start` closes the gap.
- **Concept clarity.** `SDEPathwise.lean` named the wrong definition as the textbook solution. A text on
  tranches said more about the regimes in between than is proved. Two texts called MF-OP-018 open after
  a preprint had reported an answer.
- **Elegance and public use.** The equations have worked applications. Carr–Madan, the tranche theorem
  and the ruin bound in continuous time have none yet.

### Next work in order

1. One theory of stochastic differential equations with a scalar interface, and uniqueness in law for
   CIR and Heston. [#947]
2. A wider regime for the tranche theorem, and public examples for Carr–Madan, tranches and ruin. [#947]
3. A test that compares the text on an open problem with the status in its record. [#947]

## 2026-12-23 — corpus 1397, modules 1616 — the absorbed SABR process and its right tail

Three independent reviews split the eight lenses over the two entries, the 15 new modules and the
worked application of two pull requests by one contributor (#909, #910). A fourth reader compared the
statement of MF-OP-015 with its source and found that it asks the authors' question. The findings
below were fixed on this branch unless they appear under next work.

- **Mathematical quality.** A catalogued conjecture is settled. For absorbed SABR with `ρ < 0`, minus
  the logarithm of the right tail is `c₋ k² + c_{3/2} k ^ (3 / 2) + O(k ^ (4 / 3))`
  (`sabr_right_tail`, MF-OP-015). The process it speaks of exists and is pathwise unique
  (`exists_isAbsorbedSABR`, `IsAbsorbedSABR.ae_eq`), and the definition assumes nothing about
  integrability or the law. The rate of growth of a moment depends on the ratio of forward to
  volatility alone, and both bounds come from it.
- **Mathlib and BrownianMotion.** The σ-algebra of a family of processes as a supremum was proved
  again. It is `MeasurableSpace.comap_process_pi`.
- **Proof economy.** Gronwall's inequality for the time measure was proved in the Heston files with a
  power series, and a special case again for Volterra paths. It is one short lemma in
  `VolterraPicard`, from the bound on iterated integrals (`gronwall_timeMeasure`). Two hypotheses of
  the exit form of Dynkin's formula were one hypothesis at two points (`generator_congr`). Seven lemmas
  that nothing used are gone.
- **Architecture.** The upper and the lower bound each defined an exponential in time times a power of
  the radius. It is one function with one rate (`timeMoment`, `hasIto_timeMoment`).
- **First principles.** `HasIto` computes a generator by algebra from the noise of each factor, so no
  proof expands a second derivative by hand. The estimate that makes the subsolution work was one
  long computation. It is a lemma about four rates (`product_drift_nonneg`).
- **Lean idiom.** The main theorem asked for proofs inside its own statement. They are hypotheses now.
- **Concept clarity.** The text says why the orders `l ± 1` appear, and which two errors balance at
  `k ^ (4 / 3)`. The map called the solution weak, a word with another meaning there. A name that said
  "support" for a set that is not one is `domain`.
- **Elegance and public use.** The example compares a far digital call with the first term of the
  expansion alone. That term was called a quote. It is an estimate of the tail, and the example says
  that its figures are the size of one term and not a bound on the error.

### Next work in order

1. Exit times stated once, the discounted product from `HasIto.mul`, and general lemmas moved to
   general files. [#912]
2. Absorbed CEV from the same ordinary equation, the forward as a supermartingale, and a smaller
   error in the tail. [#912]

## 2026-12-23 — corpus 1395, modules 1601 — robust duality, Kellerer's theorem and the worst value-at-risk

Three independent reviews split the eight lenses over the nine entries, the 18 new modules and the
three worked applications added since the previous record. They came with four pull requests by two
contributors (#896, #897, #902, #905). A fourth reader compared the statement of MF-OP-014 with its
sources and found that it asks the authors' question. The findings below were fixed on this branch
unless they appear under next work.

- **Mathematical quality.** Two catalogued open problems are settled. A weakly continuous peacock in
  finite dimension has a martingale that is Markov for its raw filtration
  (`IsPeacock.exists_isMarkovMartingale`, MF-OP-011, after Liu). The duality `l(L^∞) = E'` in the
  robust binomial model holds on some extension exactly when all laws are purely atomic
  (`RobustBinomialModel.hasLInftyDuality_tfae`, MF-OP-014).
- **Mathlib and BrownianMotion.** The extension of a measure to a completed σ-algebra was built by
  hand. It is now Mathlib's completion, restricted. The independence of a coin-flip history and the
  next flip was proved again from the product measure. It now follows from the flip filtration.
- **Proof economy.** A density with values in `[0, 1]` was constructed in two modules, the law of a
  mixed one-step prior in three proofs, and the duality for atomic laws in three. Each is one lemma
  (`exists_withDensity_eq_of_le`, `smul_add_smul_mem_binomialPriors`,
  `IsExtension.hasLInftyDuality`). Both results on Bernoulli mixtures use one lemma that conditions
  on the mixing variable (`measureReal_prodMk_mem_eq_integral`).
- **Architecture.** That spreading a law away from its mean raises it in convex order was proved
  inside an example. It is a library lemma (`ConvexOrder.map_add_smul_sub_mono`).
- **First principles.** Strassen's and Kellerer's theorems were stated in one direction. The converses
  are Jensen's inequality and are now proved (`convexOrder_iff_exists_martingaleKernel`,
  `isPeacock_of_martingale`).
- **Lean idiom.** The expected shortfall is the mean of the tail law, a fact with a name
  (`integral_tailLaw`) and no longer a step inside a proof.
- **Concept clarity.** The coverage note said that the worst value-at-risk at the level `α` itself has
  the same supremum. The two-loan example refutes it: at exactly 99% no joint law needs capital, and
  one unit is needed just above (`valueAtRisk_two_loans_nonpos`). The finite-pool law says that the
  model with correlation `ρ` is the case `0 ≤ ρ < 1`. The signal example says that its positive answer
  is on the completion.
- **Elegance and public use.** The three applications price every basket call of a joint surface with
  one Markov martingale, find the capital that two loans can need together, and decide when an
  unmodelled signal breaks the robust duality.

### Next work in order

1. Compositions of a set of laws with a set-valued universally measurable kernel, for any model with
   multiple priors: convexity, atoms and marginals are proved inside the binomial model. [#539]
2. Liu's theorem for any ordered time set, and his criterion for càdlàg paths. [#906]

## 2026-12-23 — corpus 1386, modules 1582 — the integral, several drivers, and one theorem for each foundation

Three independent reviews, for the mathematics, the reuse of existing results and the architecture,
covered the 37 entries, the 40 new modules and the seven worked applications of the second
foundations round. They read each topic when it was finished and then the whole tree. The findings
below were fixed on this branch unless they appear under next work.

- **Mathematical quality.** The library has the stochastic integral of a predictable locally bounded
  process against a continuous semimartingale: existence, uniqueness whatever the decomposition,
  dominated convergence, and left-point sums (`IsSemimartingaleDecomposition.exists_integral`). It
  rests on a bracket for every continuous local martingale, the limit of sums of squared increments,
  with no Doob–Meyer decomposition (`exists_isLocalBracket`).
- **Mathlib and BrownianMotion.** The new bracket had its own exit times beside `exitTime`, with four
  lemmas proved again. They are gone. BrownianMotion's bound on simple processes and Mathlib's
  iterated stopping lemmas replace local ones.
- **Proof economy.** Linearity of the integral was proved by approximation, twice. A continuous
  martingale is determined by its terminal value, so it follows from linearity of the `L²` integral
  (`ae_forall_eq_zero_of_martingale_of_terminal`). Uniqueness of the pricing law with one Brownian
  motion repeated the proof for several and is now an instance.
- **Architecture.** Representation and completeness with one driver are the case of one driver of the
  theorems for several. The covered-parity theorems follow from one forward theorem for any
  market. The interval form of a local martingale is moved to the half-line by one lemma.
- **First principles.** The predicates for the integral said nothing when the integrand is not
  locally bounded: many processes satisfied them. Local boundedness is now part of the definition,
  and the theorems no longer ask for it. The first put example defined the price as the expectation it
  was meant to prove. It now starts from the closed formula.
- **Lean idiom.** A local bracket extends an increasing process, so its path properties are inherited.
- **Concept clarity.** Three docstrings, the map and the scope of Lévy's theorem still said that no
  quadratic variation is constructed. The text on stochastic differential equations claimed more than
  the scalar theorem. The gains in `IntegralGains` are integrals under one pricing law, and the
  entry says so.
- **Elegance and public use.** A solution of the pricing equation for a kinked payoff is a martingale
  up to maturity, and the put example reads a one-year premium between 7.9 and 8 from it. The
  Riemann-sum theorem asks only for an adapted left-continuous integrand.

### Next work in order

1. Quadratic variation and left-point sums along any partitions, one construction of the `L²`
   integral, and Itô's formula for semimartingales. [#898]
2. Separable volatilities in Heath–Jarrow–Morton, and general holdings as integrals against the
   prices. [#899]
3. When the supremum over the laws representing a coherent risk measure is attained. [#900]

## 2026-12-22 — corpus 1347, modules 1541 — one theorem per idea across the tree

Three independent reviews, for the mathematics, the architecture and the sources, covered the 17
entries, the four modules and the seven worked applications added after the previous record,
together with the nodes that were joined, moved and folded. The findings below were fixed on this
branch unless they appear under next work.

- **Mathematical quality.** Risk after hedging has one duality: the least coherent risk over a
  space of zero-cost gains is the largest expected loss over the laws that both price the gains and
  represent the risk measure (`hedgedRisk`). Superhedging is its worst case, and the private
  separation argument that superhedging had is gone.
- **Mathlib and BrownianMotion.** The bounded Girsanov theorems were proved beside the Novikov
  ones. They are now instances. Two lemmas that only restated others were deleted.
- **Proof economy.** Integrability of a discounted bond put was argued in the swaption theorem and
  again in its example. It is one lemma (`HasBondPrice.integrable_discount_mul_bondPut`).
- **Architecture.** The value-at-risk and expected-shortfall optimality theorems follow from one
  statement about any functional equal to the mean plus a multiple of the deviation. The hedge
  ratio in the example is a library theorem for every such risk measure.
- **First principles.** Those optimality theorems assumed Gaussian losses and used only finite
  variance. The dividend price under a new numéraire assumed four conditions beyond the one it
  needs: the ratio of the numéraires is a martingale. The CAPM derives the tangency it used to
  assume.
- **Lean idiom.** Jamshidian's decomposition is a fact about antitone functions
  (`max_sub_sum_eq_sum_max_sub`), stated with no model. The Hull–White swaption applies it.
- **Concept clarity.** Two Girsanov entries said path continuity is proved for every pre-Brownian
  motion. It is proved when the paths of `B` are almost surely continuous. The Picard bound was
  stated for the norm and holds for its square. Two superhedging entries still called the duality
  unproved. Section numbers in McNeil, Frey and Embrechts and in Brigo and Mercurio were corrected.
- **Elegance and public use.** The swaption example was struck where its lower bound was zero. It
  is now struck at 3 %. The hedge example says for which risk measures its ratio is optimal.

### Next work in order

1. Hedged risk over a cone of gains, the upper price as a named risk measure, and coherence of the
   superhedging price from the duality alone. [#869]
2. The elliptical case, order lemmas with no user, and one statement of the shifted Brownian
   motion. [#870]

## 2026-12-22 — corpus 1330, modules 1537 — quoted claims, attainability and discrete hedging

Three independent reviews covered the 19 entries, the new modules and the 17 worked
applications added from `8b5233a5` through `6d8b5d07`: trading with quoted claims, attainability
on a general probability space, the call hedge rebalanced on a grid, and the general lemmas made
public. The 32 entries before them (corpus 1279 to 1311) are the next record. The findings
below were fixed on this branch unless they appear under next work.

- **Mathematical quality.** The best argument is the tilted delta: under the law weighted by the
  squared stock the call delta is a submartingale, so the hedge error is bounded with no gamma
  estimate near expiry. The inequality it needs, `E[(Y − X)²] ≤ E[Y²] − E[X²]` for
  `0 ≤ X ≤ E[Y | m]`, is now a lemma of its own (`integral_sq_sub_le_of_le_condExp`).
- **Mathlib and BrownianMotion.** Two martingale facts were written twice, once for real
  processes and once for vectors, or once on finite states and once in general. A mixture of
  martingale laws (`Martingale.smul_add_measure`) and a small affine change of measure
  (`Martingale.affineTilt`) are each stated once, for Banach-valued processes.
- **Proof economy.** The grid decomposition of the hedge loss into gamma and remainder said only
  that `a = b + (a − b)`, and is gone. The orthogonality of the grid cells now cites the
  library's Pythagoras lemma. The bound on the delta and the null set at expiry are named once.
- **Architecture.** Positive homogeneity and subadditivity give convexity on any set closed under
  the two operations, so the risk measures on integrable losses use the same statement as the
  functionals on a whole space.
- **First principles.** The expected-shortfall bound came from Cauchy–Schwarz on the raw second
  moment. Centring the stress density gives `ES ≤ E[L] + √(α/(1−α)) · sd(L)` for every
  square-integrable loss (`expectedShortfall_le_integral_add_sqrt_variance`), so the example
  needs 650 rebalancing dates where it had 667. The prices of an unattainable claim form an open
  set whether or not they are bounded (`isOpen_emmPriceRange_of_not_predictablyReplicates`).
- **Lean idiom.** A process stopped at a finite stopping time is measurable when the time has
  countable range. The earlier statement asked for a finite set of dates.
- **Concept clarity.** One sentence claimed too much: that daily data are worth two observations
  at the ends. The theorem gives the law of one estimator. Two documents still called the
  jump-diffusion process a hypothesis after its construction. Locators in Nutz, Wiesel and Zhao,
  in Delbaen and Schachermayer and in Black and Scholes were corrected, and the hedge entries now
  say that their sources do not state the bound.
- **Elegance and public use.** One example priced the digital it had been given as a quote. It
  now prices a call that is not quoted, and the quotes fix its value at 1/8.

### Next work in order

1. Attainability with capital known at the start, prices over the measures that integrate the
   claim, and one proof of the price split. [#865]
2. The delta through expiry, and the hedge bound for convex payoffs. [#866]
3. Semistatic trading over any number of dates, and the indifference equation for any space of
   gains. [#867]
4. Move the claim-count construction, the mean-variance condition and two inequalities from the
   worked applications into the library. [#868]

## 2026-12-22 — corpus 1311, modules 1515 — utility and exponential hedging over traded gains

Three independent reviews covered the 32 entries, the ten modules and the five applications added
from `69d55ed0` through `8b5233a5`: expected utility maximised over a space of gains, the log
optimum, and exponential hedging with its indifference prices. The findings below were fixed on
this branch unless they appear under next work.

- **Mathematical quality.** Csiszár's Pythagorean identity was hidden in a uniqueness proof. It is
  now the theorem (`exists_pricingMeasure_klDiv_pythagorean`): one pricing law `R` splits
  `KL(Q‖P)` into `KL(Q‖R) + KL(R‖P)` for every other. Existence and uniqueness of the
  minimum-entropy law, and the bid and ask around its expectation, follow from it.
- **Mathlib and BrownianMotion.** Uniqueness of the optimal wealth repeated by hand the midpoint
  argument of `StrictConcaveOn.eq_of_isMaxOn`. Strict concavity of expected utility is now stated
  (`strictConcaveOn_expectedUtility`) and Mathlib's lemma does the rest.
- **Proof economy.** Three proofs bounded the attainable wealths above a payoff under a positive
  pricing vector. The compactness is one lemma about the gains
  (`isCompact_wealthsFromGains_inter_Ici`), used by utility, exponential hedging and
  superhedging.
- **Architecture.** General facts about attainable wealth, CARA utility and entropic risk were
  private where they were first needed. They are public in the module of their object.
- **First principles.** Selling `a` units at risk aversion `γ` costs `a` times the unit price at
  `aγ`. The finite states and the pricing vector that statement assumed had no part in it. It
  holds for any measure and any space of gains.
- **Lean idiom.** An equivalent martingale measure charges every state the physical law charges:
  one lemma where there were two.
- **Concept clarity.** Nine entries cited the wrong section of Föllmer and Schied, and four
  descriptions left out the full support or the positive pricing vector without which they are
  false. The bid and ask entry chose its pricing law after the claim, and now has one law for all
  claims and all risk aversions.
- **Elegance and public use.** Four examples described an optimum their public theorem did not
  state. Each now proves that the payoff it names is optimal, and the dual law of the unhedged
  digital is given with its probability, `4/5`.

### Next work in order

1. One finite fundamental theorem for scalar and vector prices, and one log-optimality theorem
   behind the Kelly portfolio. [#865]
2. Monotonicity and convexity of the seller's price in the claim, and a primary source for
   exponential indifference prices. [#867]

## 2026-12-20 — corpus 1279, modules 1505 — pricing laws, funded trading and stress measures

Three independent reviews covered the 23 new and 17 changed entries from
`effe60e0` through `69d55ed0`, the supporting proofs and public applications.
The interval includes Andreas Löffler's perpetual valuation work and Yang Ye's
dependence and option calculus results. Maintainer changes include the
Gordon specialization, the adaptedness proof, transport of derivatives to
contract prices and the worked examples. The original authors and their
copyright notices remain on the contributed modules.

- **Mathematical quality.** The two-quote financing example uses the same
  15% WACC at two candidate prices. The adjusted condition selects one of
  them. The exit example computes the averages on the atoms directly.
  Identifying those averages with conditional expectations requires the
  observation filtration and the two probability laws.
- **Mathlib and BrownianMotion.** The digital uses the Gaussian law of a
  Brownian coordinate and the natural filtration. The null-state exercise
  example now uses the existing two-step filtration. The two proofs of
  integrability on a compact trading interval can use a common lemma.
- **Proof economy.** The perpetual adjustment follows from Löffler's
  single-period argument once the continuation residual vanishes. The
  interval-product split and deterministic transversality argument are
  still repeated in the debt and perpetual valuation files.
- **Architecture.** The common stochastic integral supports both the
  stock-and-bank hedge and the scheduled share purchase. The transfer of
  linearity to continuous modifications can also serve Heston and reflected
  equations. The credit examples should exercise the difference between
  absolute continuity at valuation and on the full path space.
- **First principles.** Delbaen's representation follows by separation,
  checking the sign on events and normalizing the separating density.
  Bounded convergence under each law gives the converse. The stress examples
  now show that weak limits and mixtures belong to the full family of
  representing densities. The benchmark specifies the almost-sure
  sequential formulation and the three equivalences it covers.
- **Lean idiom.** The Black-76 proof now uses the logarithm of a product
  directly. The positive-density calculations for Delbaen and Kreps–Yan
  still have a common part that belongs with the separation argument.
- **Concept clarity.** The share position is marked to market at the
  endpoint of the interval. The call hedge formulas are for dates before
  expiry. Terminal settlement uses the positive-part payoff. The
  expected-shortfall citation now identifies Exercise 8.2(a) for the
  dual formula and credits the maximal-family argument to the library.
- **Elegance and public use.** The three-asset quadratic form detects
  incompatible quotes even when all pairs fit separately. A joint Gaussian
  construction would make sufficiency explicit at a singular boundary.
  The digital examples derive an agreed price, a hedge, and a positive
  capital requirement. A proof-term reference alone cannot establish why
  the called result was needed.

### Next work in order

1. Share the indicator test and density normalization between the risk
   and separation proofs. Extend the comparison to continuity along
   increasing bounded losses. [#478]
2. Use one continuous-modification argument for the integrated strategies
   and stochastic equations. [#700]
3. Put the pre-expiry hedge and terminal settlement on the same discrete
   rebalancing grid and quantify the shortfall. [#610]
4. Establish the bond-financing result with a stochastic forward curve
   and nonzero loading. [#597]

## 2026-12-20 — corpus 1256, modules 1482 — exercise, residual values and local integrals

Three independent reviewers read the changes through `effe60e0` and the
13 additional benchmark statements. They checked the public uses against the
statements before assessing the eight lenses. This was a source review.
The combined build, ledger, blueprint export and compiled client checks were
still pending at review time.

- **Mathematical quality.** Replication of the terminal Doob martingale
  supplies a hedge at every earlier date. The first eligible contact
  requires zero consumption through that date. Statewise conclusions use
  positive mass on every nonempty event in the terminal information.
  The corresponding almost-sure identities should be available before
  imposing support.
- **Mathlib and BrownianMotion.** The energy-stopped integral uses the
  existing predictable kernels and a conversion to Mathlib stopping times.
  The budget applies on every path. The finite stop and the horizon cap
  still require conversions at the boundary of the two APIs.
- **Proof economy.** The residual martingale is the difference of values
  with identical conditional payment terms. The finite conditional sum
  identity should require only integrable payments and the tower property.
- **Architecture.** Scheduled exercise now consumes market completeness
  and the Snell decomposition. Its predictable-part sign argument also
  applies to the unrestricted Snell problem and belongs with the general
  discrete Doob decomposition.
- **First principles.** Truncated conditional values transfer convergence
  in probability between the laws. The subjective supermartingale premise
  supplies monotonicity. The revised corpus states this premise explicitly.
  The perpetuity has unbounded relative likelihoods but deterministic
  payments. It illustrates the theorem without testing necessity of its
  hypotheses.
- **Idiomatic use.** Conditional uniqueness and absolute continuity of the
  restricted measures give agreement of marks under the scenario law.
  The exposure statement separates valuation and scenario integrability.
  The PFE interpretation uses interior confidence levels. Interpreting a
  default-loss integral as CVA requires a pricing law and integrability.
- **Concept clarity.** The payment schedule identity uses agreement of
  information at valuation. The economic reading additionally requires
  observability at each payment date. The numbered valuation recursion
  cites the June 2026 author draft. Separate blueprint nodes now name the
  individual compensator properties, fundamental value recursion,
  continuation limit and transversality criterion.
- **Elegance and use.** On a continuous state path all sufficiently large
  cutoffs give the same stochastic term throughout a compact interval.
  The example now states this integral identity. A self-financing
  interpretation requires specifying which exposures can be traded.
  The two new FTAP headlines still lacked worked public proofs at this
  snapshot. The canonical Black–Scholes example now acknowledges the
  general pricing theorem.

### Next work in order

1. Prove the remaining exercise and consumption consequences from a
   common predictable-part sign argument. [#612]
2. Identify the predictable cutoff limit with the integral of the
   uncut gradient and include a clock coordinate. [#595]
3. Give the discounted trading interpretation of the integral in a
   market with predictable holdings. [#597]
4. Extend the Brownian representation to the joint natural filtration. [#180]

## 2026-12-20 — corpus 1243, modules 1480 — trading gains, valuation and conditional laws

Three independent readers reviewed the mathematics, architecture and sources
from `e0788da2` through `e383cf7b`. This was a source review. The panel
found problems in the public examples and their verification as well as in
the wording of the results.

- **Mathematical quality.** The finite-date second FTAP reconstructs the
  next set of signals from cash and trades in basis directions. The support
  bound explains how an unbounded claim can have a bounded replicating
  strategy in this setting. Completeness concerns the information on which
  the measures agree. A client should expose what happens to information
  outside that filtration.
- **Upstream reuse.** Extension by zero identifies the finite-horizon
  integral with the full filtered operator. The natural filtration and
  enlarged filtrations then use the same isometry. The remaining duplication
  lies in the stopping-time interfaces at the localization step.
- **Proof economy.** The Brownian pricing error reduces to pairing the
  unhedged residual with the density change. The finite-state pricing
  perturbation can share the affine density construction. The deterministic
  stopped formula still took an initial-radius bound after the random-start
  proof made that premise redundant.
- **Architecture.** The market theorems use the existing deflator and
  filtration. The finite optional decomposition produces adapted withdrawals.
  The exercise hedge requires predictable withdrawals. Its general argument
  should represent the Doob martingale and use its predictable compensator.
- **First principles.** The continuous-price FTAP separates a cone of
  localized trading gains. Its proof controls intermediate losses before
  taking limits. The trading class, path continuity and terminal information
  matter. A separate issue arises when exposure uses a scenario law that
  charges a pricing-null event. The comparison of fixed marks still holds,
  but changing their conditional versions may change the measured risk.
- **Library idiom.** `IsPricingMeasure.replicates_terminalClaim_onGrid`
  takes its filtration and assets from the market. The comparison between
  funded wealth and deflated gains for a schedule of payments belongs at
  that same market interface.
- **Clarity and attribution.** A law pricing the DCF gains need not price
  the market's other traded assets. The three-state call hedge borrows
  half a unit of cash. A rational-grid exit can miss an isolated touch.
  The descriptions now specify these points and the mandatory Bermudan
  terminal payment. The general martingale limit credits Robert Martin's
  bounded argument. The separation and switching steps cite Yan, Stricker
  and Kabanov alongside the later FTAP treatments.
- **Elegance and public use.** Different couplings of one default law and
  one exposure distribution isolate the covariance correction. That is the
  standard for a worked proof. The panel found missing uses of both new FTAP
  headlines and a stale limitation in the Black–Scholes example. It also
  identified the need to check client axioms independently of theorem use
  and to stage historical releases with the correct package name.

### Next work in order

1. **Brownian representation.** Lift the finite-driver energy identity to
   representation on the joint natural filtration. [#180]
2. **Trading.** Relate hedges to self-financing holdings in the stock and
   numéraire. [#597]
3. **Integration.** Relate the completion of trading gains to integration
   against continuous semimartingales. [#503]
4. **Jumps.** Establish the scope of the general locally bounded extension
   separately from continuous-path NFLVR. [#505]

## 2026-12-20 — corpus 1184, modules 1406 — perpetual payments, dependence and option values

Three independent readers compared the statements and proofs on the combined tree with
the submissions and their sources. Andreas Löffler contributed the perpetual DCF and
financing results in #857. Yang Ye contributed the dependence results in #858 and the
option calculus in #859. The three histories and original copyright notices are intact.
The integration work includes the contract-price results and the worked applications.

- **Mathematical quality.** The same payment can be valued under two laws by
  cancelling its contribution at a finite cutoff. Löffler's termwise theorem does that
  before taking limits. The additional step worth testing is the failure of a change of
  law to preserve vanishing continuation in his exit model.
- **Library reuse.** Ye's attainability proof uses covariance monotonicity and the
  extremal joint distribution functions. Future applications should preserve the
  distinction between the two marginal laws and a specified Gaussian coupling.
  The added option proofs share the library's price formulas and Garman valuation.
- **Proof economy.** The put gamma proof transports equality on a neighbourhood,
  which also works for the derivative of the contract price. The benchmark previously
  repeated the spot-limit transport. It now calls the named price theorem.
  The perpetual adjustment now uses the one-period result with zero remainder
  once the two continuation limits have supplied proportionality.
- **Architecture.** The determinant criterion is a matrix result. Its consequence for
  square-integrable returns consumes the covariance theorem in the portfolio library.
  The reverse direction, constructing a joint law from a positive semidefinite matrix,
  would require a separate argument.
- **First principles.** The financing family separates ordinary and adjusted
  discounting. Its recursion works for signed values, but obtaining a return by
  division requires a nonzero value. The one-period residual is part of a decomposition.
  Interpreting it as an infinite-horizon continuation needs proof.
- **Lean interface.** The put Greeks now use the same contract as the pricing
  theorem. This includes a derivative of the actual derivative for gamma. The carry
  identity needs only nonnegative maturity at the price level. Differentiating the
  formulas needs a positive interior point.
- **Concept clarity.** The five dependence statements distinguish the parameter
  domain of the FGM copula, positive lognormal scales in the ordered bounds and
  nonzero scales in the Gaussian formula. The rank calculation does not imply
  invariance under general changes of margins. The DCF references point to the
  checked author draft. Its Problems 1.8 and 1.10 motivate, respectively, the
  zero-flow calculation and the nonuniqueness question.
- **Elegance.** The Black–Scholes identity moves the normal tail estimate across
  the two cash legs. The resulting limit is for the absolute price difference.
  The proof uses the library's Mills bound. Roper's strike condition is a related
  result with a different limiting variable.

The application proofs make the economic questions explicit. `PerpetuityValuation`
sums the exit-model payments to 1 and 2 at date zero. `MarketValueFinancing`
compares two quotes with the same weighted cost of capital.
`DependenceCalibration` rejects three quotes even though each pair calibrates.
`BlackScholesCalculus` obtains a synthetic forward’s spot delta and gamma and
checks the terminal boundary in the dated forward example.

### Work in order

1. Put the three option benchmark conclusions on the contract values.
   [done: mf-bs-calculus-remainders]
2. Separate the coupling restrictions and give the assumptions of each formula.
   [done: mf-rank-correlation-attainable and LognormalCorrelation]
3. Distinguish the local financing correction, the choice of continuation and
   the explicit atom expectations. [done: MilesEzzellResidual and docs/coverage.md]

## 2026-12-20 — corpus 1173, modules 1387 — portfolio choice and risk

Three independent readers examined the mathematical hypotheses, the organization of
proofs, and the literature and attribution. The review changed several statements in
the corpus. The count and the status of the entries are unchanged.

- **Mathematical quality and first principles.** The loss at a perfect hedge is
  constant. Expected shortfall bounds the mean for every integrable loss, and equality
  forces constancy even for a law with atoms. Together with strictness of the two-asset
  variance bound this gives uniqueness without a Gaussian assumption. A derivative of
  standard deviation at zero would be unjustified. The tests exercise both a singular
  Gaussian portfolio below the median and opposite positions in a fair coin.
- **Reuse and architecture.** The fixed-mean Gaussian risk proof uses the covariance
  form of the Markowitz first-order condition. With varying mean, Yang Ye’s
  `pricedReturn_le_of_kkt` supplies the comparison at a calibrated risk penalty. His
  component VaR and single-index calculations now meet the library’s variance
  contributions and covariance beta. The two routes from an affine discount factor
  and from squared Sharpe stationarity use the same CAPM theorem. The discount-factor
  result permits arbitrary weights. In the scalar Gaussian model with a noisy view,
  the Black–Litterman posterior mean is the conditional expectation and minimizes
  the mixed-estimation loss. The variance identity remains algebraic.
- **Proof economy and idiom.** The scalar and market Kelly proofs share the same
  state wealths and derivative. The deflated bet price follows from the market result.
  For a fixed fraction over independent repetitions, the log of the product is
  evaluated only with positive multipliers. `IsMinOn` and `HasFDerivAt` express the
  optimization and the risk gradient using Mathlib’s APIs.
- **Clarity and elegance.** The standard normal expected shortfall coefficient is
  positive at every interior level. Its density formula explains why the restriction
  to levels above the median belongs to the VaR comparison. Hofert, Frey and McNeil’s
  Exercise 8.6 concerns elliptical VaR. The Gaussian ES extension uses the formula
  in the hint to Exercise 8.17. The capital market line now distinguishes a signed
  multiple of volatility from the standard deviation of an actual return.
  The upper comparison in Tadese and Drapeau (2020), Proposition 3.1, follows by
  comparing call payoffs at two strikes. Neither ordering of the expectile and
  the quantile is assumed.

### Next work in order

1. **Portfolio risk.** Realize arbitrary positive semidefinite covariances in the
   Gaussian risk report. Exercise the singular case alongside the portfolio
   first-order conditions. [#602]
2. **Dynamic choice.** Move from one-period numéraire pricing to the continuous-time
   deflated-price statement. Fixed-fraction repetition leaves this question open. [#45]
3. **Risk representation.** The stress densities for expected shortfall provide a
   concrete example for the general Fatou-continuous representation problem. [#478]

## 2026-12-20 — corpus 1173, modules 1386 — events on a whole path

Three independent readers reviewed first principles, mathematical organization, sources
and attribution. They checked the independence hypotheses, barrier signs, positive
domains and what happens on exceptional paths. Three more entries now have a derivation
from the model. The corpus has 1136 full proofs, 19 wrappers and 18 reduced cores.

- **First principles and clarity.** For Poisson arrivals, positivity of every waiting
  time almost surely rules out the spurious zero from converting an infinite arrival
  time to a real number. One event of probability one suffices for all dates. It also
  makes ruin measurable in the completion. The positive adjustment root is a hypothesis.
  The separate existence theorem needs net profit, a finite MGF near a positive test
  point and a crossing of the adjustment equation there.
- **Reuse and proof structure.** The proof pairs the two independent sequences using
  Mathlib's finite product laws. Independence at each individual index would be too weak.
  Arrival times only use the count path's information, a fact that applies to any random
  element independent of that path. Insurance uses it for the whole claim sequence.
  Both continuous-time arguments now point to the embedded walk in the blueprint.
- **Mathematical quality and elegance.** The barrier calculation fixes the stock path
  at its carry. Changing the discount of a single payment then gives the dividend case
  by the same reflection proof. Both vanilla terms in the image formula are contract
  values. The strike restriction and the distinction between discrete and continuous
  monitoring remain explicit.
- **Idiom and scope.** Yang Ye transcribed the Heynen–Kat formula. Raphael Coelho's
  factorization at zero correlation now has a path valuation under independence.
  The earlier rational-time description of hitting a closed set handles touches of the
  barrier between observation dates. One sign change gives both barrier directions.
  The hypothesis is independence of the terminal normal driver from the second path.
  Zero covariance in isolation would not suffice.

### Next work in order

1. **Barrier valuation.** The independent case of #767 is proved. The remaining
   two-asset frontier needs the joint law of a terminal value and a running extremum
   for correlated drivers. The valuation work belongs with the existing path model. [#767]
2. **Asian pricing.** Use the Gaussian regression to control the multiple-fixing
   error by conditional variance. Keep the estimate with its pricing application. [#606]
3. **Inflation.** Derive the two-date payment law and its convexity correction under
   the forward measure in the Jarrow–Yildirim model. [#605]

## 2026-12-20 — corpus 1173, modules 1382 — contract values and the limits of the formulas

Three independent readers checked the mathematics, the organization of the proofs and
the sources and credit. The review changed both the proofs and the scope reported here.

- **First principles and reuse.** Yang Ye's Gaussian regression supplies set integrals
  for the Asian payoff. Equality of the means cancels the linear part of the positive
  part, leaving half the mean absolute error. The market proof uses the pricing measure
  for integrability. The one-fixing equality is with the forward-start value at the
  actual spot. In HJM, fixed payments stay within the horizon of the hypotheses.
- **Architecture and elegance.** Barrier parity uses a single payment valuation.
  Yang Ye's two-factor Gaussian calculation now evaluates a unit-payment contract.
  Huishu Xue's inflation driver construction supplies the terminal index and account
  laws. Valuing the two bonds under their respective measures gives the curve form of
  the caplet. An annuity due and yearly death benefits use the same conditional law,
  including atoms at payment dates.
- **Mathematical scope.** The all-degree OU result uses Yang Ye's generator identity,
  polynomial Gaussian integration by parts and the Vasicek transition. The proof works
  even at zero time. The OU composition argument now needs only bounded measurable
  payoffs. The contraction transports a uniform generator limit through a second
  transition. The separate smooth-payoff result uses linear growth to justify the
  pointwise limit and deterministic-time Dynkin formula. The zero-strike Stulz contract and the limit of the positive-strike
  formula are separate statements. The CIR and floating lookback expressions carry
  formula names while their valuation identities are outstanding.
- **Credit and language.** The new arguments extend Andreas Löffler's DCF development.
  The review caught the change of measure in the continuation condition. The divergence
  of the discounted sums and the deterministic time-varying termwise theorem strengthen
  the entries. Both remain reduced against the draft. Its Assumption 1.4 is under Q.
  The corpus now lists 1133 full results, 19 library wrappers and 21 reduced cores.

The compiled inventory covers 62 claim values, 27 representations and 25 groups of
related encodings. The audit checks occurrences in statements and detects ungrounded
cycles. New tests cover proof-only links, missing endpoints and price names embedded
in longer names. The inventory still needs human judgment about the hypotheses.

### Next work in order

1. **Asian pricing (#606).** Derive a usable conditional-variance estimate for the
   multiple-fixing gap from the same regression.
2. **Stochastic calculus (#40).** Coordinate with the contributor working on the
   density process. The missing step is the conditional identity between two dates.
3. **Inflation (#605).** Connect the forward-index dynamics to the joint path
   construction and derive the two-date convexity inputs in the same model.

## 2026-12-19 — corpus 1168, modules 1372 — dividends, forward LIBOR, and historical VaR

Three independent source reviewers read the six contributions from Yang Ye, Huishu Xue and
Code-yD. The integration keeps their commits and original attributions. The maintainer
consolidated the shared valuation and probability steps and checked the corpus prose.

- **First principles and Mathlib reuse.** The LIBOR martingale under the payment measure
  reduces its set integrals to the same difference of discounted payments. The new
  `AdaptedDrift.stronglyAdapted_driftPath` puts the Riemann-sum argument on the supplied
  filtration, with the Brownian natural-filtration theorem as a specialization.
- **Architecture and elegance.** The proportional-dividend forward and spot conditions
  use state-price pricing. The proportional-dividend call uses its scaled terminal law
  and `bs_dividends_call_eq_bsDivCallPrice` for the continuous-yield value.
- **Concept clarity and register.** A decreasing loss transform reverses the finite empirical
  quantile, with the upper quantile at the complementary level. The Uniswap specialization
  uses its existing clamped contract payoff, including ties and level one.
- **Scope and provenance.** The corpus statements cover dividend parity, the first derivatives
  of the spot-and-strike proxy and its Gaussian continuation formula, and two expectation
  identities for a calibrated futures curve. Hull supplies the log-price dynamics and the
  calibration target. The continuous-time level and drift are the library’s derivation.

The next LIBOR step is to identify the two constructed Brownian rate paths with a single bond
model, then extend the construction along a tenor. The next dividend step is the first
sensitivity of the liquidator continuation using the canonical call value at signed spots.

## 2026-12-16 — corpus 1163, modules 1366 — shared valuation for trees, exercise, digitals, barriers and bonds

### Upgrades executed

- The Arrow–Debreu map supplies the CRR step. The one-step formula and finite-tree
  induction retain their original hypotheses and conclusions.
- A stopping rule selects an actual single cashflow. The normalized American put
  uses this price in stock and log stock, and Martin's exercise geometry transfers
  through equality with the Brownian stopping problem.
- Reflection prices the whole-life down-and-out contract with a lower barrier at
  or below the strike. The digital Greeks and positive-maturity Vasicek PDE
  differentiate the corresponding contract or market values.

### Lens gradients

1. Inspired math. The barrier price uses an identity of reflected terminal laws.
   Reuse the same integration against the maximum or minimum for the lookback [#54].
2. Mathlib and BrownianMotion. The hitting-event proof uses closed-set first
   passage, almost-sure continuity and a null-measurable integral. [done: ContinuousBarrierPrice]
3. Zero slop. Both digitals reuse their Gaussian closed forms and the local
   equality calculus used for vanilla Greeks. [done: DigitalGreeks]
4. Architecture. The same cashflow evaluator handles a fixed claim and exercise
   selected by a stopping rule. Continue the migration of the other price families [#450].
5. First principles. The flat-rate zero-coupon bond is a ratio of unit-cashflow
   values. Signed dates and the original discount formula follow by exponential
   subtraction. [done: ZCB]
6. Idiomatic register. A terminal law is transported with the integral-map API,
   and the PDE uses eventual equality only for its maturity derivative. [done: VasicekMarketPDE]
7. Concept clarity. The full barrier benchmark states its strike branch and
   monitoring schedule. Hull is cited for the digital prices and the Greek
   derivatives are proved from those formulas. [done: continuous-down-out-call and DigitalGreeks]
8. Elegance. Constant equilibrium specializes the two-factor Schwartz market to
   the original one-factor delivery price. [done: SchwartzOneFactor]

## 2026-12-16 — corpus 1161, modules 1364 — path laws, empirical regression and strike Greeks

Three readers reviewed the source contributions and their connections to the library.
The integrated theorems retain Yang Ye's commits and credit. The Markov proof uses
Mathlib's shared projective limit for i.i.d. draws. The SABR proof concerns the
printed smile and its rate-zero Black–Scholes value. The empirical result concerns a
fixed basis at one decision date.

| Lenses | Upgrade executed |
| --- | --- |
| Inspired math and elegance | The positivity of Hagan's derivative gives strict monotonicity and both sign facts. |
| Upstream coherence and zero slop | The empirical normal equations use Mathlib's orthogonal-projection uniqueness. The constant-kernel law serves both coin and paired flips. |
| Architecture and first principles | The law-level call transform supplies the spread limits and strike derivatives. The jump call still gets its value from the one-date market. |
| Lean conventions and concept clarity | The positivity criterion uses only integrability of the payoff. The diagonal SABR limit is stated for call values with the spot fixed. |

### Ranked backlog

1. Share the path-law construction and retain the one-date jump pricing route. [done: MarkovPathMeasure.lean and JumpDiffusionDigital.lean]
2. Formalize the empirical backward recursion across decision dates. [#616]
3. Carry the remaining parametric prices through the shared pricing functional. [#450]

## 2026-12-16 — corpus 1158, modules 1363 — jump prices and the upper pricing bound

The panel traced the call, put and digital to the one-date market, with the same increment
law and payoff for arbitrary model parameters. The compensated-law theorem supplies the
pricing measure for that reference-law specialization. The analytic Merton series and its
put and digital counterparts retain their original domains. The general Esscher result is
the Poisson mixture under the tilted jump law.

| Lenses | Upgrade executed |
| --- | --- |
| Inspired math and elegance | Separating a point above martingale prices from the finite return–payoff hull gives a superhedge. An upper-expectation theorem then supplies finite-state coherence. |
| Upstream coherence and zero slop | The new proofs use Mathlib's compact convex hull, strict separation and order isomorphisms. A single one-date payment lemma evaluates three payoff specializations. |
| Architecture and first principles | The upper and lower prices use the shared market price. The finite grid, insured loss and Esscher call use it with proved bounds. The Brownian result uses the dominated gains-neutral family. |
| Lean conventions and concept clarity | Price-range bounds and integrability are explicit. The series definitions now end in `Formula`, and the jump incompleteness statements specify positive spot and strike. |

This work builds on Raphael Coelho's one-date jump market and Pavel Gusev's connection of the
one-date market to the revealed-market framework. The formula renames retain the original
theorems, histories and literature references.

### Ranked backlog

1. Value the jump options in the one-date market and retain the Gaussian-jump series as formulas. [done: JumpDiffusionOptionPrices.lean and JumpDiffusionDigital.lean]
2. Connect the upper price to the superhedging proofs and derive finite-state coherence from duality. [done: UpperPrice.lean and Superhedging.lean, #599]

## 2026-12-16 — corpus 1157, modules 1362 — default loss, tree prices and simulation

Three reviewers read the mathematics, upstream reuse, architecture and provenance. The claim
pass checked that CVA uses a product pricing law and an integrable loss for its price interpretation.
The CRR limit assumes pricing measures for sufficiently fine trees, with existence proved for
full-support i.i.d. physical flip laws. The one-step CRR corpus entry states the weighted-return
identity.

| Lenses | Upgrade executed |
| --- | --- |
| Inspired math and elegance | Adam Benenson's Fourier estimate controls the price under each pricing measure and gives the limit at the canonical Black–Scholes call price. |
| Upstream coherence and zero slop | Call and put second moments use one Gaussian integral. The Monte Carlo proofs reuse Mathlib's positive part in `L²` and the library's discounted-forward identity. |
| Architecture and first principles | Pricing uses the same cashflow interpreter for the default loss and for European calls. Payment requires an attained default by maturity. At unit exposure the loss has the path value of the existing CDS protection leg. |
| Lean conventions and concept clarity | The hazard CDF at zero supplies almost-sure nonnegativity. The credit atlas identifies the observed-exposure theorem and records the remaining conditional-exposure construction. |

Yang Ye's CVA and simulation modules retain their original attribution. The unchanged Cox
protection-leg proof by Raphael Coelho now sits with the other default-density evaluations.

### Ranked backlog

1. Price the default-contingent loss and connect its Gaussian evaluation to the contract value. [done: CVA.lean, #462]
2. Share the Monte Carlo moment and discounted-forward arguments. [done: MonteCarloPricer.lean, #320]
3. Connect upper prices over pricing measures to the existing superhedging results. [#599]

## 2026-12-16 — valuation, replication and residual risk on the FTAP branch

This review covers the pre-rename tree at `805ca325` with 1193 corpus entries and 1435 modules.

Three independent read-only reviewers compared the statements, proofs and library
boundaries. The standing prose pass distinguished law equality on terminal information
from equality on the ambient space, the two-sided bound in bounded replication from
the lower bound in admissible hedging, and a unique terminal gain from unique holdings.
The Black–Scholes comparison is almost sure at each fixed date for `priceAt`. The
admissible call hedge tracks the discounted formula simultaneously up to expiry and
delivers the payoff at expiry.

- **Inspired mathematics.** In `BrownianClaim` the part of the claim that cannot be
  hedged separates two equivalent martingale laws. Retaining the norm of stopped
  exposures sharpened that construction to the exact least price-sensitivity bound.
- **Upstream coherence.** The optional integral argument uses the existing Brownian
  construction. The countable support selection now uses Mathlib's
  `Measure.exists_ae_subset_biUnion_countable` and works for an s-finite measure.
- **Zero slop.** The squared-error identity accounts for residual, capital and gain
  separately. The three proofs that test a portfolio against a constant, an orthogonal
  integral or a density now share `inner_portfolio_eq_zero`.
- **Architecture.** The finite-date converse uses the existing predictable strategy
  and martingale transform. The market results use `onGrid`, `price`, `priceAt` and
  the canonical Black–Scholes prices. Brownian portfolios reuse `IsVarianceOptimal`
  and the bracket-weighted stock integral.
- **First principles.** The common bound on expectations of a lower-bounded claim
  follows by a countable mixture. For Brownian portfolios, integrating the squared
  claim kernel on the uncovered region gives the exact minimum error. The countable
  selection is independent of the claim.
- **Idiomatic Lean.** `IsEquivProbMeasure.comp` packages change of reference law.
  The constant-pairing identity has moved to the real `L²` lemmas with only a finite
  measure assumption.
- **Concept clarity.** The price interval for bounded claims is separated from the
  possible upper-endpoint attainment for claims bounded below. Trading limits and
  unconditional sums of terminal Itô gains have separate hypotheses in [the guide](ftap.md).
- **Elegance.** For a stopped residual integral its inner product with the original
  integral equals its squared norm. Fatou's lemma gives bounded tests with norms
  arbitrarily close to the original. A pair of opposite affine density changes then
  suffices for both price disagreement and the sharp lower bound.

### Ranked backlog

1. Identify the continuous-path trading limits with admissible stochastic integrals
   against the semimartingale, retaining the loss bound. [#503]
2. Extend the first fundamental theorem to locally bounded prices with jumps. [#505]
3. Give the sharp price bound for a specified Brownian claim in terms of the minimum
   root-mean-square hedging error. [done: BrownianClaim.lean]
4. Express the error on the uncovered region and share the portfolio pairing argument.
   [done: BrownianHedge.lean and BrownianPortfolio.lean]
5. Use the upstream essential union and share the real constant-pairing identity.
   [done: CountableSpanning.lean and LpMulIsometry.lean]

## 2026-12-16 — corpus 1156 — Black–Scholes prices on the contract and hedging towers

Three independent read-only reviewers checked the mathematics, the library boundaries and the
provenance. They separated the inputs of the closed-form theorem from the market and uniqueness
hypotheses. They also checked that stock agreement is almost sure at each fixed date and that
uniqueness ranges over every stock holding in the stated bracket-`L²` class.

- **Mathematical quality and first principles.** The same capital appears under the pricing
  measure, in the infimum over stock holdings, and in the terminal delta hedge. At zero maturity
  and zero volatility the values come directly from the discounted payoff.
- **Reuse, architecture and idiom.** Multiplication by nonzero stock volatility and the Itô
  chain rule transport the attainable gains. Contract law invariance, payoff congruence and
  measurability supply the market bridge. The canonical put uses the same contract parity as
  the market put. The formula module has no dependency on valuation or PDE calculus.
- **Proof clarity and scope.** The headline uses the existing pure replication uniqueness and
  the separate delta identification. Price-level derivatives use equality in a neighbourhood.
  The retained formula entries include the real-parameter box spread, the high-volatility
  formula limit on arbitrary real spots, and formula-based numerical schemes.
- **Credit.** Raphael Coelho authored the moved formula blocks and the canonical-price pilot.
  Yang Ye's market spot-sensitivity contribution remains in `CallSpot.lean`, and the charm
  entry credits Mert Unsal's original Lean derivation. Black and Scholes and Shreve are cited
  for the mathematical results underlying the library's joined statement.

Of the 78 existing snippets citing the old call or put formula names, 50 now state a canonical
price explicitly. The base declaration index counted 38 of those entries as outside the pricing
functional. The updated proof dependencies of all 38 reach `Contracts.HasCashflows.value`.
For the 50 entries, declaration heads grew from 24,741 to 25,323 characters after
normalizing whitespace and removing comments. The corresponding proof bodies added 114 lines
and removed 56. The migrated statements preserve their original conclusions under the original
hypotheses, and the few stronger statements follow from the same or weaker hypotheses.

### Ranked backlog

1. Use the existing contract interpretation at the join between the actual market payoff and the
   stock integral. [done: ArbitrageFreePrice.lean]
2. Give the put a canonical market price through the shared contract parity identity.
   [done: Market.lean]
3. Move the local derivative transfers onto the canonical price, including the higher Greeks,
   and keep the formula domains explicit. [done: PriceGreeks.lean]

## 2026-12-16 — corpus 1155, modules 1358 — late-maturity convexity and the Pick obstruction

The reviewers traced the remaining results in #796 to Robert Martin's pinned Lean
development. The late-maturity certificate shares the right-tail bound with the classical
put comparison. The canonical boundary's analyticity excludes affine segments once the
secant argument gives convexity. The Pick proof places positive-mixture approximation in
the analysis layer and uses the existing rate transform and canonical balance equation.
Both statements use the actual market exercise boundary with explicit financial hypotheses.

### Ranked backlog

1. State the sufficient convexity deadline in physical units and transport both chord
   inequalities to the market boundary. [done: PhysicalTailConvexity.lean]
2. Trace the low-rate obstruction from the transform sign to the two normalized market gaps.
   [done: Boundary/CompleteMonotonicity.lean]
3. Name the retained late-maturity declarations for their price or boundary expression.
   [done: LateMaturity/]
4. Use the same secant comparison for the classical and late-maturity proofs, and the same
   exponential remainder bound for the log and stock gap estimates.
   [done: LineIntervalConvexity.lean and ExponentialRemainder.lean]
5. Reuse analyticity of the frequency-to-rate map in both continuation arguments.
   [done: `pickRate_analyticAt`]

## 2026-12-15 — corpus 1150, modules 1328 — joint regularity of the American put price

Three read-only reviewers traced the remaining proofs in #796 to Martin's pinned Lean
development. The price-regularity proof combines spatial smooth fit, a quadratic contact
increment, and a vanishing continuation trace for the time derivative. The discounted
comparison shares the moving-strip maximum argument and the endpoint derivative uses
Mathlib's local-maximum theorem on a tangent direction. The public statement uses the
canonical market price with the original stopping-price proof credited to Robert Martin.

### Ranked backlog

1. Connect Martin's joint `C¹` result to the normalized American put market price.
   [done: `canonicalMarketPrice_contDiffOn_one`]
2. Port the high-dividend late-maturity convexity certificate and use the canonical
   boundary theorem to exclude affine segments. [#796]
3. Connect the Pick obstruction for the canonical gaps to the shared Laplace and
   resolvent transforms. [#796]

## 2026-12-15 — corpus 1149, modules 1315 — grid pricing and finite superhedging

The grid FTAP provides a full-support pricing vector. Mixtures with it approach
the boundary of the fair weights and preserve the asset pricing equations.
The one-period centring theorem interprets each positive vector as a market
pricing measure. A terminal payoff span forces those weights to coincide in
the complete case.

### Ranked backlog

1. Place finite-market completeness and excess returns in Pricing so the
   superhedging and utility results share them. [done: FiniteMarket.lean]
2. State the pricing and hedging equality for arbitrary finite asset and state
   types. [done: Market.superhedgingPrice_isLUB_price_onGrid]
3. Identify the buy-and-hold superhedging cost with the common market price
   when terminal assets span the states. [done: price_pay_eq_superhedgingPrice]

## 2026-12-15 — corpus 1148, modules 1313 — joint pricing on a fixed grid

Three independent read-only reviewers traced the grid theorem to the sampled deflated
vector and the terminal information of the original filtration. The coordinate theorem
uses Mathlib's projection, conditional-expectation, and integrability lemmas. Unit-index
markets still use the same constructor and cash-flow interpreter. The two-asset test
checks that separate fair probabilities do not supply a common measure.

### Ranked backlog

1. Generalize the existing discrete market constructor and migrate the scalar callers.
   [done: DiscreteMarket.toMarket and Market.onGrid]
2. Express the vector martingale condition as coordinatewise martingality under one measure.
   [done: martingale_euclidean_iff]
3. State the benchmark for finitely many assets and check the joint-arbitrage example.
   [done: mf-market-ftap and MathFinLibTest/MarketFTAP.lean]

## 2026-12-15 — corpus 1149, modules 1316 — firm income tax and debt valuation

Three read-only reviewers compared Andreas Löffler's proofs with the June author
draft and the existing DCF tower. The debt-interest derivation is the model's
first-principles link to FTAP. It uses known full repayment and the existing
gains martingale theorem to recover the interest rule. The finite-cutoff
Fernández identity keeps the terminal debt balance visible. This explains the
debt-policy limit in the perpetual result separately from firm transversality.

### Ranked backlog

1. Scope the Miles–Ezzell corpus claim to the forward default-free case and repair
   the draft's equation locators and bibliography. [done: DCF contribution integration]
2. Trace the debt-interest theorem and the Miles–Ezzell result into the DCF blueprint.
   [done: thm:dcf-risk-free-debt-interest and thm:dcf-miles-ezzell]
3. Apply the existing risk-neutral transversality predicate to debt and use the
   interval-product identity for discount normalization. [done: TaxShield.lean]
4. Use the shared finite iteration directly for the three cash-flow and value pairs.
   [done: TaxedValuation.lean]

## 2026-12-15 — corpus 1148, modules 1313 — the Black–Scholes call's spot dependence

The actual market price gives the date-zero payoff and, at positive maturity
within the Girsanov horizon, its established delta and gamma. The strict
convexity corpus statement expresses both convexity and the tangent bound
directly on the market price.
Yang Ye's delta theorem retains its attribution in the new owner module.

### Ranked backlog

1. Put the market delta beside the spot price properties and narrow the
   derivative-ladder import. [done: CallSpot.lean and SpotDerivativeLadder.lean]
2. State spot convexity and the strict tangent on the priced call.
   [done: mf-bs-call-strictly-convex-in-spot]
3. Complete the link from terminal replication to the Black–Scholes market price. [#452]

## 2026-12-15 — corpus 1148, modules 1313 — integrable DCF and conditional market pricing

Dalang–Morton–Willinger's bounded-density measure preserves reference-law
integrability of the payments and values. The conditional market price uses
the contract's remaining payments and its cutoff continuation. This separates
the gain paid before the valuation date from the ex-payment value using the
existing conditional-expectation functional.

### Ranked backlog

1. Use the bounded-density witness with integrable cash flows and values.
   [done: noArbitrage_discountedGains_iff_exists_riskNeutral_of_integrable]
2. Reuse the discounted-payments integrability argument in the gains bridge
   and the conditional market-price equality. [done: integrable_discountedPayments]
3. Connect finite-cutoff DCF to the contract it represents in the market.
   [done: priceAt_eq_of_discountedGains]

## 2026-12-15 — corpus 1149, modules 1313 — calibrated semistatic trading

The stock leg reuses the traded-gains theorem. The terminal law prices the
static leg by the pushforward integral. The research note gives a bounded
countable example whose unique equivalent calibrated martingale measure
has infinite relative entropy. A read-only mathematical review confirmed
the row transition probabilities, calibration constraints and entropy sum.

### Ranked backlog

1. Use the existing martingale transform and pricing measure notion.
   [done: Semistatic.lean]
2. Test the forward implication in the corpus and record the entropy obstruction.
   [done: mf-calibrated-semistatic-no-arbitrage and semistatic-entropy-obstruction.md]
3. Characterize finite-entropy feasibility by a trading criterion. [#330]


## 2026-12-14 — corpus 1148, modules 1312 — American put hypertranscendence integration

Three read-only reviewers traced Robert Martin's proof to the existing Brownian stopping
boundary and to the pinned source note. The integration retains the original commits and
distinguishes the four-parameter boundary theorem from the expiry-continuous classical contract. The market
interpretation prices the option on the ex-dividend spot using the traded total-return stock.

| Lenses | Integration |
| --- | --- |
| Inspired math and first principles | The stationary cap works for nonnegative dividends by bounding the intrinsic branch at its join. Analyticity supplies the smoothness field of the classical solution in the regime of that contract. |
| Coherence and zero slop | The cap proof and its quadratic roots serve both developments. The two full-line Laplace transforms share one definition, and the parabolic barrier comparison supplies both terminal estimates. |
| Architecture and elegance | The proof folders distinguish the balance identity, the edge estimates, the wall continuation, the packet analysis and the conclusion for the Brownian boundary. Generic algebra and analysis have dependency paths below the model. |
| Lean conventions and claim clarity | The roadmap distinguishes the density result from the compact finite-zero theorem. The corpus and bibliography delimit the relation to Yan's boundary conjecture and retain Martin's credit. |

### Ranked backlog

1. Consolidate the stationary cap and terminal barrier comparisons. [done: StationaryPutCap.lean and Hopf.lean]
2. Assemble the existing classical solution at the actual canonical price. [done: DividendSolution.lean]
3. Use the library's Fourier characters and convolution, and put the time variable in the
   same polynomial encoding from the local predicate to the headline. [done: Fourier, Transfer.lean]
4. Track the separate results in Martin’s pinned source, each with its own corpus
   statement.
   - `physical_strict_recovery` proves strict convexity of both physical boundaries on the open
     interval after an explicit maturity deadline for every nonnegative dividend yield. It would
     extend the current late-maturity branch.
   - `canonicalPrice_contDiffOn_one` proves joint spatial and time `C¹` regularity of the
     normalized stopping price at positive maturities when `0 ≤ h ≤ k`. It belongs with the
     spatial and temporal regularity of that price.
   - `canonical_not_cm_low_rate` rules out complete monotonicity of the two normalized gaps on
     every nonnegative tail when `0 ≤ h ≤ k ≤ 1/529` and `k > 0`. The stock-boundary assertion
     itself has a separate parameter range in `stock_boundary_not_cm_extended`. [#796]


## 2026-12-14 — corpus 1146 — strict American put premium on the discounted-strike strip

Three read-only reviewers traced Yang Ye's continuous put result through Black–Scholes
market pricing and the existing American stopping tower. The source commits remain in the merge.

| Lenses | Integration |
| --- | --- |
| Inspired math and elegance | The strip condition places the discounted strike below immediate exercise. The European strike bound gives the strict comparison directly. |
| Upstream coherence and zero slop | The proof uses the existing discounted strike bound and the existing threshold membership theorem. The normalized boundary positivity is documented at its original declaration. |
| Architecture and first principles | The blueprint connects the priced inequality to `Market.price` and `americanPutValue`. The binomial theorem retains its own node. |
| Lean conventions and claim clarity | The corpus exports the Girsanov market inequality on the strip, with its process and time hypotheses. The general exercise-region result is a companion theorem with its pointwise bound premise. |

### Ranked backlog

1. Reuse the discounted-strike bound and threshold membership. [done: PremiumStrict.lean]
2. Align the priced corpus statement with its proof and connect it to the pricing and stopping
   declarations. [done: american_options.json and the continuous premium blueprint node]


## 2026-12-13 — corpus 1114, modules 1250 — the American put boundary is analytic and hypertranscendental

Three readers read `feat/american-put-hypertranscendence` in the working tree. The lenses were
split 1+5+8, 2+6+3, and 4+7 with the standing first pass.

The change ports AmericanPutConvexity at `5dabcb0`, pruned to the 189 modules that the headline
proof uses, and adds one corpus entry, `mf-american-put-boundary-hypertranscendental`. Its
theorem, `brownianUsualExerciseBoundary_hypertranscendental`, takes only `0 < K`, `0 < r`,
`0 ≤ q` and `0 < σ`. For the constructed boundary `B` it proves three things:
- `0 < B < K`;
- `B` and `log (B / K)` are analytic on `(0, ∞)`;
- on each compact set, a nonzero complex polynomial in time and the derivatives of either has
  finitely many zeros.

A documentation pass came first and rewrote every module docstring to the doc standard. After the
panel, a fourth reader executed the fixes below, and the maintainer then pruned the port to the
headline's dependency closure.

### The standing first pass

The headline docstring, its blueprint statement and the corpus `description` match the statement.
Readers traced the first-principles chain down through `physical_finite_zeros`,
`canonical_hypertranscendence`, `market_exists` and `canonical_hyper_of_spectrum`. No
`DividendPutSolution`, axiom or assumed PDE solution enters it.

Junk value: `exerciseThreshold` is an `sSup`, so it is `0` on an empty or unbounded set. The
headline's first conjunct `0 < B ∧ B < K` rules that out, so `log (B / K)` means what the prose
says.

The documentation pass corrected about thirty docstrings that said more than their statements.
Examples:
- `canonical_stock_hypertranscendence` was called "unconditional". It is a statement about a formal
  power series.
- `edge_root_cancel` claimed `C²` regularity in general. It proves `ContDiffAt` at a single point.
- `canonical_hyper_of_spectrum` omitted its `Rep` hypothesis.
- `WallCore`'s module title named a result the module does not contain.

The panel added three more corrections:
- The corpus `description` now says, in the same field, that the corollary over `ℂ(τ)` follows by
  clearing denominators and is not stated in Lean.
- The headline docstring called the boundary the "largest" exercising spot. It is a supremum.
- `docs/american-put-boundary.md` said the library asserts no classical derivatives of the
  boundary. It now states the analyticity result and its scope.

| Lens | Exemplar | Next upgrade |
|---|---|---|
| Inspired math | `LocallyHypertranscendental.finite_on_compact`: the identity theorem turns "no ODE on an interval" into finitely many zeros on compacts. | Move the model-free arithmetic (`EscapesFiniteFields`, `Reduction`, `Fresh`) out of the `AmericanPut.Hyper` namespace. [#796] |
| Mathlib coherence | The headline is stated on the library's own `brownianUsualExerciseBoundary`. | Derive Maturity's `speed`/`beta`/`gamma` from `positiveRoot`/`negativeRoot`; `PacketData.conv` as Mathlib's `convolution`; one two-sided Laplace transform (`PacketData.lap`, `EdgeData.edgeLaplace`). [#796] |
| Zero slop | No `maxHeartbeats`, `native_decide` or linter suppression in the port. | `QuantitativeHopf.terminal_linear_lower_of_barrier` repeats the first part of `Hopf.terminal_hopf_of_barrier`; make the latter a consequence. [#796] |
| Architecture | `QuantitativeHopf` carries no model vocabulary. | Split the flat `Hypertranscendence/` folder (165 modules) along its namespaces (`Wall`, `Packet`, Edge, Balance); give `Geometry/` a name that says late maturity; move generic analysis (`HalfPlane`, `VerticalFourier`, `EdgeData`'s Tauberian theorem) out of `Models/`. [#796] |
| First principles | The headline's hypotheses are four positivity conditions. | Assemble the canonical price into a `DividendPutSolution`, now that analyticity supplies `boundary_smooth`; that settles the conditional track's vacuity. [#796] |
| Idiomatic register | Sub-namespaces nest under `MathFinLib.…`; no root pollution. | The `canonical_*` prefix against the library's head-symbol naming; short public names (`band`, `gap`, `wave`, `tilt`, `q`); 46 uses of deprecated `if_pos`/`if_neg`. [#796] |
| Claim clarity | Conditional modules name their conditions (`Window`). | A roadmap of the proof chain and a glossary of the Wall/Packet/Edge vocabulary. [#796] |
| Elegance | `Transfer.lean`: a differentially algebraic series has coefficients in a finitely generated field, and the stock series escapes every such field (`EscapesFiniteFields`). | State `LocallyHypertranscendental` in the headline's `Option`-indexed polynomial form, which removes the `optionEquivLeft` bridge in `Statement.lean`. [#796] |

### Upgrades executed

1. **Pruned to the headline's closure.** A Lean script collected every constant the two headline
   theorems use transitively. The port then kept only those:
   - 109 modules removed, about 707 declarations, and 42.6k lines cut to 25.4k.
   - The ported standalone results went with them. These include the C¹ price, tail convexity
     past a deadline for every `q`, the Pick obstruction to complete monotonicity, and the
     maturity-shift independence results.
2. **The superseded conditional route was removed before the prune.**
   `canonical_hyper_of_sheets` and `canonical_hyper_of_transform` had no consumers, and nothing
   built their `TraceLaw`.
3. **Duplicates retired, callers moved.** Six pairs with identical statements kept one copy each,
   among them `weak_carry` over `canonical_exercise_ceiling`.
4. **Dead hypotheses dropped.** Fifteen theorems carried a hypothesis their proofs never used,
   kept alive with `have _ :=` or a `(_ : …)` binder. The hypotheses are gone and the callers
   restated.
5. **Names that misled.**
   - Maturity's `logPrice`/`stockPrice` were boundaries, not prices; they are now
     `maturityLogBoundary`/`maturityStockBoundary`.
   - `Wall.Data.mp` and `Wall.Data.Regime.shift` had short names that collided with identifiers in
     unrelated corpus snippets. They are now `mass_pos` and `control_shift`.
6. **Lint.** Structure fields have docstrings, and `lake lint` passes.

### Ranked backlog

All in #796, ranked:
1. Make the canonical price a `DividendPutSolution`. [#796]
2. Restructure: split `Hypertranscendence/` into subfolders, rename `Geometry/`, and move the
   generic analysis and arithmetic to `Probability/Analysis`. [#796]
3. The Mathlib and library parallels: the perpetual roots, convolution, the Laplace transform,
   and the Fourier character in `CauchyWindow`. [#796]
4. `QuantitativeHopf` and `Hopf` on one barrier lemma. [#796]
5. One encoding of differential polynomials. [#796]
6. Register: the `canonical_*` prefix, short public names, and the deprecated if-lemmas.
   [#796]
7. A roadmap section and a vocabulary glossary for the proof chain. [#796]
8. Reinstate the pruned standalone results that deserve corpus entries, each with its entry. The
   candidates are tail convexity for `q > r`, the C¹ price and the Pick obstruction; they are in
   the source repository at `5dabcb0`. [#796]



## 2026-12-14 — corpus 1145, modules 1115 — shared time integration and zero-rate delivery pricing

The panel traced the time-axis change of variables to one proof and read the Schwartz–Smith
benchmark against the one-date market. This pass retained one declaration for the log-spot
mean and migrated HJM callers to the canonical time-integral theorem. The Monte Carlo
description now states the integrability and positive-variance hypotheses. The contributor
list identifies Huishu Xue's arbitrary-date extension of the Ho–Lee bond price alongside
the original time-zero result credited to WorldianAI.

| Lenses | Work to carry forward |
| --- | --- |
| Inspired math and elegance | The time-integral conversion is a change of variables along the nonnegative-real inclusion. The Gaussian exponential moment gives the spot-delivery value. |
| Upstream coherence and zero slop | The HJM, Itô, and drift-uniqueness statements share the time-integral proof. The Vasicek kernel facts live next to their ordinary integral. |
| Architecture and first principles | The one-date market theorem evaluates the receipt of spot. The exported theorem also identifies the pricing measure. |
| Lean conventions and claim clarity | The existing drift API differentiates the actual expectation at positive time. The extension to all real times has its own derivative statement. |

### Ranked backlog

1. Remove the repeated time-integral conversion and move the callers to the canonical name. [done: TimeMeasureIntegral.lean]
2. Replace the definitional pricing conjunct with the actual market-price and pricing-measure identities. [done: SchwartzSmith.lean and the two-factor corpus entry]

## 2026-12-14 — corpus 1145, modules 1114 — discounted cash flow and the FTAP

Three source reviewers traced the discounted gains, fixed-measure uniqueness, and the
constant-cost counterexample through the library. This integration uses the existing
Dalang–Morton–Willinger theorem and separates finite-horizon measure existence from
conditional continuation and transversality. The blueprint now names cost of capital,
finite DCF valuation, Gordon–Shapiro under transversality, and termwise valuation
agreement. The bridge also covers a known and integrable payment at date zero. The
blueprint links follow the proof through the shared finite continuation theorem, the
product-path conditioning lemma, and the stated transversality predicate. The existing
arbitrage-pricing cell points to the gain-process FTAP application. The binomial and
trinomial instances remain in the tree family. The corpus locates Theorems 1.1, 2.2,
and 2.3 in the authors' dated draft and labels the two narrower perpetual entries
as reduced cores.

| Lenses | Work to carry forward |
| --- | --- |
| Inspired math and elegance | Discounted ex-payment value and cumulative distributions form the gains process. Its martingale equation cancels the already-known payments. |
| Upstream coherence and zero slop | The i.i.d. path-law API now specializes the varying-law version. Deflated pricing with a cutoff specializes the same conditional DCF iteration at zero rates. The conditional-density identities live in the probability layer. |
| Architecture and first principles | DMW supplies a measure for the bounded one-asset example. The EMM gives the conditional valuation with the continuation term still present. |
| Lean conventions and claim clarity | The corpus checks both constant-cost recursions in the counterexample. The infinite-horizon uniqueness statement fixes the measure and needs transversality. |

### Ranked backlog

1. Connect bounded dividend-paying assets and conditional DCF to the existing FTAP. [done: DiscountedGains.lean and the DCF blueprint]
2. Reuse the single finite conditional valuation under deflation and share the product-law conditional expectation. [done: ContinuationValue.lean, DeflatedTransversality.lean and FiniteProductPaths.lean]
3. Use the underlying process type and the canonical risk-neutral transversality predicate directly. [done: DCF modules and benchmark signatures]

## 2026-12-14 — corpus 1037, modules 1000 — DCF gains bridge and headline corpus

Three independent source reviewers read the local draft, splitting the lenses
1+5+8, 2+4+6, and 3+7. Standing first pass: the bridge assumes an equivalent
probability measure Q (P need not itself be a probability measure), deterministic
positive gross rates, and adapted integrable cash flows and values. Its conclusion
is a Q-almost sure recursion, not existence or uniqueness of prices, nor a general
FTAP converse. The new corpus wrappers preserve every hypothesis of their sources.

- **Inspired math, first principles, elegance:** cancellation of known cumulative
  payments and the account recurrence explain the bridge; the next upgrade would
  let the finite-horizon valuation theorem consume an EMM directly.
- **Coherence, architecture, idiom:** reuse the existing discount denominator,
  process alias and EMM. The reverse implication now calls
  `IsEMM.of_condExp_succ` rather than rebuilding the horizon martingale.
  This links the new module to the existing FTAP.
- **Zero slop, concept clarity:** the finite version of Theorem 2.3 and constant
  cost counterexample were already present; no duplicate entries were added.
  Clarified the probability-measure and almost-sure claims and that payments begin
  at date one. The new wrappers cite library results directly.

Ranked backlog:
1. Verify the bridge and all four new snippets in the pinned environment, including
   axiom guards and the ledger; do not report proof success until then.
2. Consider a finite-horizon valuation corollary consuming the already established
   EMM bridge (future DCF session); avoid duplicating the pricing recursion.
3. Introduce insolvency-free one-period debt separately, with risk-free interest
   and changes in principal distinguished (future capital structure session).

Executed: prose corrections, canonical EMM constructor and no duplicate corpus
entries. The source panel is not a pinned Lean check; maintainer adjudication and
runner verification remain open.

## 2026-12-10 — corpus 1033, modules 999 — DCF claims and integration

Scope: the DCF contribution on `feat/dcf`, its seven entries in `benchmarks/dcf.json`,
and the integration with the current `main`. Three independent read-only reviewers examined
the statements, assumptions, examples, API boundaries, and prose. Their lenses covered
inspired math, upstream coherence, zero slop, architecture, first principles, idiomatic
register, claim clarity, and elegance. A separate source audit checked the six terminal
modules against their benchmark consumers. No reviewer ran Lean.

### Standing first pass and findings

No confirmed overclaim was found in the seven benchmark descriptions or scopes. The
two-period and binomial results characterize a given value process rather than constructing
one; the risk-neutral recursion remains an assumption; and the perpetual equivalence
distinguishes equivalence of measures from equality of conditional expectations. The
counterexample keeps risk-neutral transversality, the subjective residual, and the
discounted-payment limit as separate conclusions.

The six terminal modules have substantive benchmark consumers: `CostOfCapital`,
`Transversality`, `CashFlowChangeOfMeasure`, `ValuationEquivalence`, `GordonGrowth`, and
`ConstantCostCounterexample`. The seven entries also exercise the three binomial examples.
The benchmark generator’s exhaustive axiom audit was regenerated for this corpus. Its
header records 1424 MathFinLib constants and 30 upstream constants. Generated coverage is not,
by itself, execution of Lean’s axiom checks.

The panel found no duplicate DCF theorem implementation or DCF-specific proof gap in the
reviewed modules. The discrete-time module boundary is coherent: these results use
filtration, conditional-expectation, and martingale machinery without claiming a
Brownian-motion result. Two possible extensions remain optional: an explicit value-process
witness for the two-period example, and a decision about which foundational DCF imports the
umbrella should expose directly. Neither is needed to make the current benchmark API usable,
and neither changes the current claims.

### Lens gradients

| Lens | Exemplar confirmed in source | Next concrete upgrade |
| --- | --- | --- |
| Inspired math | `ConstantCostCounterexample` exhibits global equivalence while risk-neutral and subjective transversality differ. | A separate two-period existence witness would complement the current characterization. |
| Upstream coherence | DCF composes the filtration, conditional-expectation, and martingale APIs without importing a parallel Brownian construction. | Keep any continuous-time bridge as a separately stated extension. |
| Zero slop | The change-of-measure result avoids division by random cash flow or conditional expectation. | Revisit the public API import boundary only if a caller needs a direct dependency. |
| Architecture | One-period valuation feeds continuation, finite sums, proportional values, and the perpetual results. | Preserve the distinction between assumptions, finite-horizon conclusions, and transversality. |
| First principles | Terminal value, measure equivalence, integrability, and transversality are explicit hypotheses where used. | Add no existence or positivity assumptions to results that do not require them. |
| Idiomatic register | The DCF module headers now list their public results, references, and controlled tags. | Keep the doc-standard and line-length checks in the change loop. |
| Claim clarity | All seven benchmark descriptions disclose characterization versus existence and the relevant measure/horizon. | Read each future corpus description against its exact snippet statement. |
| Elegance | Gordon growth separates the geometric multiplier limit from the residual condition. | Retain that decomposition in future perpetual-valuation consumers. |

### Ranked backlog for this integration

1. Consume the six terminal DCF modules in substantive benchmarks. [done: `benchmarks/dcf.json`]
2. Regenerate the exhaustive axiom audit from the merged benchmark corpus. [done: `MathFinLib/AxiomAuditGen.lean`]
3. Ensure DCF module documentation has its required sections/tags and wrap long lines.
   [done: DCF module docs; `tools/verify/doc_standard.py` and ratchet check]

## 2026-12-09 — corpus 1011, modules 966 — DCF consumers and honest scope

Scope: fork PR #1 on `feat/dcf`, starting at `947ac39b0e67911aa55f82b9bf6f21d520431776`.
Three independent read-only agents reviewed the added DCF modules, the varying-law extension
of `FiniteProductPaths`, their existing consumers, and the seven new `benchmarks/dcf.json`
entries. The lenses were split 1+5+8, 2+3+6, and 4+7. All three subsequently read the new
benchmark descriptions against their statements. No reviewer ran Lean. The repair agent
checked the panel's claims against source and caller searches; this synthesis is offered
for maintainer adjudication, not a claim that the maintainer has approved it.

### Standing first pass and upgrades executed

The new benchmarks preserve the existing hypotheses. The two-period values characterize
any process satisfying `ValuationInputs` with zero terminal value; they do not construct
such a process. The binomial entry does not assert global equivalence of distinct iid laws.
The counterexample consumes global equivalence, risk-neutral transversality, failure of
subjective residual decay, and the chronological discounted-payment limit together.
The finite equivalence entry states almost-sure termwise equality within the horizon.

Four prose corrections were confirmed and made without changing statements or proofs:

- The risk-neutral pricing recursion is imposed on a value process; by itself it does not
  determine a unique process without terminal or transversality conditions.
- `cashFlowValueMultiplier_nonneg` assumes nonnegative gross costs and concludes only
  nonnegativity. Its consumer separately proves the payoff multiplier is nonzero.
- The arbitrary-deflator identities do not assume positive `B`. Their documentation now
  distinguishes these algebraic identities from a financial money-market interpretation.
- The economic interpretation of `costOfCapital` requires integrable total payoff as well
  as nonzero current value; the definition itself is totalized.

Module headers now list their definitions/results, references, and subject tags. Five
long lines were wrapped. The exhaustive axiom audit and formalization reports were
regenerated from the expanded corpus. No ratchet or test baseline was raised.

### Lens gradients

| Lens | Exemplar confirmed in source | Next concrete upgrade |
| --- | --- | --- |
| Inspired math | The counterexample proves global equivalence through countable support, rather than confusing it with finite-prefix equivalence. | Consume its four substantive conclusions together; done in the counterexample benchmark. |
| Upstream coherence | Binomial proportional valuation reuses `spotPath`, `PathAdaptedAt.integrable`, and the general DCF theorem; growth-adjusted cash flows use Mathlib's `martingale_nat`. | In a separately scoped proof refactor, specialize the iid path API from the varying-law engine. |
| Zero slop | `conditionedOnePeriod` exposes scalar pull-out, congruence, the tower property, and additivity; the private proportional-payoff helper has two real callers. | Consolidate the duplicated iid/varying-law product-path proof bodies in that same future refactor. |
| Architecture | `valuationWithContinuation` feeds subjective, risk-neutral, and infinite-horizon valuation. | Consider one general finite-cutoff pricing lemma for it and `deflated_price_finite`, which currently perform parallel inductions. |
| First principles | `ValuationInputs` bundles integrability, observability, and nonzero denominators; perpetual equivalence explicitly assumes subjective transversality. | Make the arbitrary-deflator scope explicit; done in the DCF and FTAP documentation. |
| Idiomatic register | Discount-denominator identities are direct Mathlib proof terms; `ValuationInputs` centralizes recurring hypotheses. | In a later polishing session, express the last trinomial martingale step directly with the symmetric conditional identity. |
| Concept clarity | Termwise equivalence is distinguished from equality of sums, and no Q-to-P transfer of transversality is inferred. | Keep conditional characterization distinct from value-process existence; done in both example benchmark descriptions. |
| Elegance | Gordon growth separates the geometric multiplier limit from the residual condition; finite and perpetual equivalence share the proportional-value engine. | Preserve that decomposition in consumers and descriptions; the finite benchmark does so. A future explicit two-period value witness would complement the characterization. |

### Ranked backlog for this repair

1. Correct prose that exceeded the stated hypotheses and conclusions (lenses 5 and 7).
   [done: DCF/CostOfCapital, RiskNeutralValuation, ValuationEquivalence, Transversality; FTAP/Transversality]
2. Give all six terminal modules substantive consumers and audit every cited headline result
   (lenses 1, 4 and 8). Elaboration remains subject to the verification record below.
   [done: benchmarks/dcf.json and generated MathFinLib/AxiomAuditGen.lean]
3. Consolidate the product-path and finite-cutoff proof engines, golf the trinomial step,
   or add a two-period existence witness. These are future design options, not changes
   authorized by this repair's explicit preservation constraint; no upstream issue was filed.
   [retired: excluded from this repair because existing mathematical statements, assumptions and proofs must remain unchanged]

### Evidence and limits

Source searches confirmed the shared-engine callers above. A suspected Bayes duplication
was not confirmed: the existing finite-horizon martingale change-of-measure API is not the
same discrete conditional-expectation identity. The review did not identify a necessary
mathematical correction. A comment-stripped, whitespace-normalized comparison against the
starting commit confirms identical existing Lean code, excluding the regenerated audit.
Verification evidence is retained in the branch history and pull request #1 discussion.
This panel record is not a kernel-verification claim or an all-lenses pass grade.

## 2026-12-14 — corpus 1134, modules 1095 — variance reduction and deterministic volatility forecasts

The panel checked the unit of comparison in the antithetic variance result and the exact
GARCH and EWMA statements exported by the risk benchmark.

| Lenses | Work to carry forward |
| --- | --- |
| Inspired math and elegance | Reflection covariance controls variance of the antithetic pair. Completing the square gives the regression optimum for a control variate and a futures hedge. |
| Upstream coherence and zero slop | Both estimators use `sampleMean`. A common probability module supplies the variance expansion and its optimum. |
| Architecture and first principles | EWMA is the GARCH recursion at zero intercept. The geometric forecast limit enters Gaussian VaR through the existing scaling theorem. |
| Lean conventions and claim clarity | Half the variance compares one pair with one crude draw. The GARCH wrappers state deterministic recurrences on supplied squared returns. |

### Ranked backlog

1. Share the residual variance proof and clarify the comparison at equal evaluations. [done: VarianceRegression.lean and the Monte Carlo entry]
2. Exercise all three deterministic forecast identities in the benchmark. [done: GarchEwma.lean and the volatility forecast entry]

## 2026-12-14 — corpus 1132, modules 1092 — contract pricing and affine term structure

The integration review traced the pricing statements through the existing cashflow and rate
APIs. The scope pass corrected the public descriptions of the recovery, swap, and dividend
results. The stage-chain check now verifies dependency order on the graph-derived chain.

| Lenses | Work to carry forward |
| --- | --- |
| Inspired math and elegance | Ho–Lee reuses the existing affine bond factor after translating the time argument of the short-rate drift. |
| Upstream coherence and zero slop | The dividend schedule uses deterministic-market cashflows, and the swap strip uses the existing parity result at each date. |
| Architecture and first principles | The treasury recovery timing equality cancels discounting pathwise. The market-value split starts from the effective rate `r + λ·L`. |
| Lean conventions and claim clarity | The parity strip and fixed coupon legs have different schedules. The shifted-strike formula uses an imposed cum-dividend asset law. |

### Ranked backlog

1. Reconcile the swap, credit, and dividend coverage with their hypotheses and exported statements. [done: module docstrings and corpus metadata]
2. Derive order from imports and test that each dependency precedes its consumer. [done: layers.py and test_architecture.py, #795]

## 2026-12-14 — corpus 1128, modules 1089 — complete mixability and perpetual exercise

The integration review traced the two mixability proofs and the perpetual stopping argument
through the existing coupling and finite-horizon pricing APIs. The coverage now gives the
parameter range of the perpetual formula, records the triangle case of MF-OP-016, and states
where the self-similar proof takes a weakly convergent subsequence.

| Lenses | Work to carry forward |
| --- | --- |
| Inspired math and elegance | The finitely checked cell tables give exact marginals, while compactness closes the constant-sum condition. |
| Upstream coherence and zero slop | Products and affine maps preserve the existing joint mix. The perpetual upper bound uses the stationary cap already proved for finite horizons. |
| Architecture and first principles | The self-similar coupling construction is independent of the triangle geometry. Optimality follows by sending the horizon of the bounded hitting rule to infinity. |
| Lean conventions and claim clarity | The triangle uses integer weights checked by the kernel. The perpetual statement uses positive strike and spot and the restriction `0 ≤ q ≤ r`. |

### Ranked backlog

1. Generalize the existing stationary-cap comparison before reusing it in the boundary hypertranscendence proof. [#796]
2. Align the parallelotope and triangle scope notes and record the subsequence argument. [done: Parallelotope.lean and the MF-OP-016 record]

## 2026-12-12 — corpus 1125, modules 1085 — Strong Markov and Brownian first passage

Three readers checked the filtered Brownian hypotheses, the full restarted-path law and the
single-increment first-passage statement. The finite hitting-time lemma uses the closed-set
hitting characterization already shared by Brownian exit times and Black–Cox default.

| Lenses | Work to carry forward |
| --- | --- |
| Inspired math and elegance | Countable stopping times use fixed-time independence on each event `τ = t`. The dyadic approximants carry that independence to the finite-dimensional laws of the restarted path. |
| Upstream coherence and zero slop | Mathlib's joint measurability theorem gives the measurable restart, and BrownianMotion supplies the starting value almost surely. |
| Architecture and first principles | The filtered pre-Brownian interface gives fixed-time independence. The first-passage theorem consumes the resulting Strong Markov property. |
| Lean conventions and claim clarity | The first-passage law uses a positive time and the increment is stated as a CDF identity for one increment. |

### Ranked backlog

1. Use the restarted Brownian law and the closed-set hitting API to identify one first-passage increment. [done: FirstPassage.lean, #788]

## 2026-12-12 — corpus 1122, modules 1081 — one cashflow interpreter for Monte Carlo pricing

The claim pass read both limits against their statements. Almost-sure consistency uses the
integrable discounted payoff and pairwise independence. The CLT uses square integrability,
mutual independence, and the variance under the pricing measure. Exact Black–Scholes simulation
uses the Girsanov terminal law.

| Lens | Work to carry forward |
| --- | --- |
| Inspired math | A simulated payoff law identifies the mean and the CLT variance with the model's actual discounted payoff. |
| Upstream coherence | `IdentDistrib` transports the integrability and variance, and the existing sample mean supplies both limits. |
| Zero slop | The Black–Scholes calls and puts specialize the same measurable-payoff theorem. |
| Architecture | `HasCashflows.value` evaluates both a syntactic `Contract` and a `TerminalClaim`. |
| First principles | A measurable payoff is evaluated from terminal assets, and the Black–Scholes terminal law is derived under the pricing measure. |
| Lean conventions | The contract instance preserves ordinary constructor elaboration and the public contract valuation equation. |
| Claim clarity | The theorem uses a true variance and exact draws. Estimating error bars from simulated data requires further work. |
| Mathematical elegance | The law identity lets the simulation and market use different probability spaces. |

### Ranked backlog

1. Bring an arbitrary measurable European payoff into the shared cashflow pricing functional and derive its two Monte Carlo limits. [done: Pricing/MonteCarlo.lean, #776]

## 2026-12-12 — corpus 1120, modules 1078 — calibration, jumps, tranche quotes and return samples

The claim pass checked the drift and volatility actually proved for Merton equity, the two
separate Bates independence assumptions, the tranche quantifier over all real strikes, and the
two identities exported by the backtest benchmark.

| Lens | Work to carry forward |
| --- | --- |
| Inspired math | A positive integrating factor makes the scalar Merton calibration residual strictly increasing. |
| Upstream coherence | The Bates terminal characteristic function combines the Heston state transform and the compound-Poisson jump law. |
| Zero slop | Tranche spreads and log-return call spreads share the same right-limit argument for equality of tails. |
| Architecture | The tranche result follows the contract value through the call-spread payoff to the loss law. |
| First principles | The strict Gaussian tail-moment bound supplies the sign in the calibration proof, and the equity volatility comes from the Itô equation. |
| Lean conventions | The shared call-spread lemma states tail equality under finite measures at one strike. |
| Claim clarity | Bates gives a terminal characteristic function. The performance benchmark exposes only the sample Sharpe bridge and the CAGR log identity. |
| Mathematical elegance | Equality of tranche spreads passes to digital tails as the width shrinks. |

### Ranked backlog

1. Connect the terminal Bates law to option prices through Carr–Madan. [#137]
2. Share the first-order call-spread law argument across tranche and log-return pricing. [done: CallSpreadDigital.lean, #741]

## 2026-12-12 — corpus 1117, modules 1074 — Gaussian exercise tilt and correlated rates

The exercise calculation concerns a normalized static Gaussian weight. The bond pricing
calculation uses the Wiener representation of an integrated short rate. The benchmark states
the shifted exercise probability, the discount expectation, and the coupon-bond value.

| Lenses | Work to carry forward |
| --- | --- |
| Inspired math and elegance | The orthogonal rotation leaves the squared length of the Gaussian loadings unchanged. |
| Coherence and architecture | The coupon result consumes the existing scheduled cash flows and short-rate discount. |
| Zero slop and Lean conventions | Both Gaussian integrals consume one squared-loading identity. |
| First principles and claim clarity | The static density and the modeled short-rate price have distinct inputs. The proof treats the Wiener representation as a hypothesis. |

### Ranked backlog

1. State the Gaussian exercise result for its actual normalized weight and share its normalization argument. [done: GaussianExerciseTilt.lean, #770]

## 2026-12-12 — corpus 1116, modules 1072 — credit timing, population stopping and the spot ladder

The independent readers checked the stated payoffs, measures, stopping rules and benchmark scopes.
Black–Cox now describes the default time as an infimum, with attainment on continuous paths. The
CDS coverage distinguishes the signed deterministic quadrature bound from a valid hazard model.

| Lens | Work to carry forward |
| --- | --- |
| Inspired math | The population Longstaff–Schwartz policy converges in value under approximation of the Snell continuation values. |
| Upstream coherence | The closed-set hitting lemma uses Mathlib's `hittingAfter`; the KMV proof consumes the existing log-ratio bridge. |
| Zero slop | One countable rational event suffices for both filtration measurability and null measurability. |
| Architecture | Exit-time localization and Black–Cox default share a hitting-time argument. |
| First principles | The CDS convergence witnesses follow from the quantitative mesh estimates, including zero horizon. |
| Lean conventions | The Black–Scholes polynomial recurrence determines the next coefficient at its exact degree. |
| Claim clarity | Population regression advances #616 under the stated approximation hypotheses. Its simulated regression step stays on the frontier. |
| Mathematical elegance | The derivative and the constant part cannot contribute at the new top degree, so the leading coefficient changes sign at each step. |

### Ranked backlog

1. Derive simulated-path regression convergence for the Longstaff–Schwartz policy. [#616]
2. Connect the Black–Cox default CDF to the maturity-only KMV model. [#94]
3. Express mesh convergence through explicit loss and annuity bounds. [done: DefaultTimeMesh.lean, #772]

## 2026-12-12 — corpus 1114, modules 1070 — CRR call rate, shared knots and inflation caplet

Three independent readers reviewed this wave. The claim pass checked the CRR cutoff and
constant against the Lean statement, the preserved spline and quote hypotheses, and the
lognormal-law and bond-pricing assumptions in the inflation caplet.

| Lens | Work to carry forward |
| --- | --- |
| Inspired math | Fourier inversion bounds the put uniformly in its log strike. Put–call parity transfers the bound to calls. |
| Upstream coherence | `forwardMeasure_price` and `black_futures_formula` price the caplet directly from the index law. The old `value_caplet_black76` route in the historical review used a contract with placeholder dates. |
| Zero slop | The spline and call interpolant share `Knots.node_mono` and `Knots.restrict`. |
| Architecture | The signed-row Fourier estimates live in Probability. The put estimate lives in Pricing and the CRR calibration in Models. |
| First principles | The CRR calibration derives no-arbitrage from the explicit cutoff for every real rate. The caplet retains its bond-price and lognormal-law hypotheses. |
| Lean conventions | The CRR variance and drift bounds sit beside the existing limit lemmas, and moving the parameter definitions preserves their public names. |
| Claim clarity | The CRR bound concerns the European call and is uniform over positive spot. The caplet remains a reduced core with free positive log variance. |
| Mathematical elegance | The CRR put and call share an error through parity, so the lattice spectrum is estimated only once. |

### Ranked backlog

1. Derive the inflation index law and its variance from the rate and index dynamics. [#605]
2. Replace the duplicated spline and quote knot assumptions with a shared structure. [done: Knots.lean, #777]

## 2026-12-10 — corpus 1113, modules 1061 — CDS grid bounds and convergence (#692)

Scope: the remaining annuity derivative hypothesis and convergence-from-explicit-bounds
items after PRs 719 and 726. Three read-only agent reviewers covered all eight lenses:
statement/first principles/elegance (1, 5, 8), upstream API/idiom (2, 3, 6), and
architecture/prose (4, 7). These are same-family provisional reviews, adjudicated by the
implementing agent; maintainer review remains for a future PR. No reviewer ran Lean.

### Prose against statement

The annuity hypothesis is exactly the absolute derivative
`|r + h(z)| exp(-r*z) S(z) <= K`. The equivalence preserves rate-hazard cancellation;
no nonnegative-hazard or nonnegative-mesh premise was added. Loss convergence retains an
arbitrary real horizon: a supplied grid itself implies a nonnegative endpoint. Both
convergence witnesses use positive compact bounds, including zero derivatives and maturity.
The existing corpus statements and statuses are unchanged. Their scope text now identifies
the explicit bound and its module rather than the removed uniform-continuity proof route.

### Lens gradients and executed upgrades

- **1 and 8:** the quantitative estimate now supplies the convergence witness; the cell
  proof uses the single ordered segment already present in the grid hypotheses.
- **2 and 6:** the proof consumes Mathlib's mean-value bound and compact boundedness directly,
  with the existing grid, default density, and CDS leg definitions.
- **3:** duplicated integral-to-leg calculations disappear from the convergence proofs,
  along with the unused uniform-continuity scaffold and unnecessary ordering case split.
- **4:** explicit leg bounds live in `DefaultTimeMesh`, before their convergence consumers.
  `DefaultTimeAccrual` imports them; the already-public survival monotonicity theorem stays
  beside its sole accrual consumer.
- **5:** compact boundedness constructs a positive derivative constant before quantifying
  over grids. No target error estimate or convergence witness is assumed.
- **7:** the old raw-hypothesis caller, exact cancellation at `h = -r`, and the empty
  zero-horizon grid exercise the stated domain in `MathFinLibTest/CreditGrid.lean`.

### Ranked upgrades and dispositions

1. Derive both mesh witnesses from the existing explicit error bounds, and express the
   annuity derivative exactly without strengthening it. [done: `DefaultTimeMesh.lean`]
2. Correct the stale loss-limit benchmark narrative and the locations of the explicit
   estimates. [done: `benchmarks/contracts.json`, `benchmarks/credit.json`, `docs/coverage.md`]
3. Preserve the zero-horizon and cancellation interfaces at actual callers.
   [done: `MathFinLibTest/CreditGrid.lean`]
4. Move and golf the already-public `hazardSurvival_antitone` helper.
   [retired: its sole consumer remains in `DefaultTimeAccrual`; neither remaining issue
   obligation requires that ownership change or proof rewrite.]

## 2026-12-10 — corpus 1114, modules 1063 — population Longstaff-Schwartz

Three source readers covered lenses 1/5/7, 2/4/6, and 3/8 after implementation.
They read the two new modules, their Snell and stopping-value consumers, and the corpus
and blueprint claims. The reviews used native Codex, were same-family and provisional,
and did not execute Lean. Earlier implementation helpers also reviewed their contributions;
those readings are not counted as independent reproduction.

Before publication, three fresh read-only native reviewers repeated the lenses after the
current-main transplant and private-helper repair. They confirmed the population scope;
one found a bibliography merge delimiter, another qualified the generic recursion
interpretation to probability spaces. Both findings were repaired. These reviews remain
same-family and provisional.

### The standing first pass

The population claim is separate from the full sampling frontier in issue 616. The theorem
constructs a feasible policy, identifies its value as the conditional expectation of its
realized stopped reward, and proves expected-payoff convergence under approximation of the exact Snell
continuations. It does not assume convergence of the approximate policies. The corpus
entry explicitly excludes empirical least squares, joint sampling/basis limits, in-the-money
regression, a derived Markov-state instance, and convergence of stopping times or cashflows.

Three prose repairs matter: projection identification needs a finite measure; regression
spaces must be measurable at the decision date; and the two regression responses have
equal fitted projections, not necessarily equal random-variable values. These qualifications
now appear at their standalone claims.

### Exemplars and gradients

| Lens | Exemplar | Next upgrade |
|---|---|---|
| 1. Inspired mathematics | Continuation-closure approximation suffices; full-information density is a corollary. | Expose the finite-basis value-error bound. |
| 2. Library coherence | Mathlib supplies projection convergence, contraction, and nested projection composition. | Allow general orthogonally complemented spaces in the projection engine. |
| 3. Zero slop | The four-case exercise inequality includes boundary ties. | Keep one consumed proof of each projection identity. |
| 4. Architecture | Actual cashflows connect the recursion to `StoppingRule` and `stoppingValue`. | Move generalized Snell regularity to the Snell API. |
| 5. First principles | Feasibility, integrability, and policy convergence are derived. | Discharge continuation approximation in a concrete Markov model. |
| 6. Idiomatic register | Equality for selected regressions, a.e. equality for conditional cashflows. | Reuse canonical indicator and projection rewrites. |
| 7. Concept clarity | Population, empirical, and in-the-money variants are distinguished. | Keep the full frontier open through the sampling extension. |
| 8. Elegant mathematics | A tie-safe value estimate combines with projection continuity. | State the resulting quantitative backward error propagation. |

### Upgrades executed

- Replaced full-filtration density in the headline by approximation of the exact continuations.
- Strengthened `regression_condExp` to equality and consumed it in `regression_future_payoff`,
  removing the repeated nested-projection argument.
- Removed the unused regression-density specialization; the public value-density corollaries
  remain and derive measurable-space containment from density.
- Applied Mathlib conditional-expectation addition and indicator lemmas directly in the
  stopped-payoff proof, removing the one-use private piecewise wrapper.
- Corrected the standalone scope statements and retained the full Longstaff-Schwartz frontier.
- Qualified the generic `valueAux` interpretation to probability spaces, where its
  connection to actual conditional stopped rewards is proved.

### Ranked backlog

1. **Finite-basis error bound.** Owner: the next Longstaff-Schwartz proof contribution. Expose
   `error_i <= 2 * error_(i+1) + projection_bias_i` and its finite-horizon sum. [#616]
2. **Markov-state application and sampling.** Owner: the next contributor to the full frontier.
   Derive continuation measurability and basis approximation in a concrete state model, then
   prove the empirical-regression limit separately. [#616]
3. **Reusable regularity and projection API.** Owner: a focused Longstaff-Schwartz API follow-up.
   Generalize Snell Lp preservation beside the Snell definitions and let the projection engine
   use `HasOrthogonalProjection`; keep finite-dimensional regression in the algorithm theorem. [#616]

## 2026-12-10 — corpus 1114, modules 1064 — Merton calibration and derived equity volatility

Three independent read-only Codex readers covered lenses 1+5+8, 2+3+6, and 4+7 with the
standing prose-versus-statement pass. These were same-family source reviews, not independent
compiler executions or cross-family acceptance. The contribution extends the existing
calibration existence theorem and actual Black-Scholes market for issue #691.

The first pass checked positivity before normalization, physical versus pricing measures,
initial scalar versus state-dependent equity volatility, and the fixed-cutoff almost-sure
quantifier. The physical equation uses the original Brownian driver and the actual market
asset; its explicit normalized coefficient occurs inside `predItoIntegral`. The unique pair
is stated through the actual market price and initial `equityVolatility`.

### Upgrades executed

- A positive centered Gaussian tail second moment supplies the strict Mills inequality;
  an integrating factor proves uniqueness without a raw-residual monotonicity hypothesis.
- The physical coefficient is derived directly through the existing Itô process and call
  derivatives; equivalence of measures is not used as an unproved SDE-transfer shortcut.
- The existing `delta_mul_diffusion` is public and consumed by the new physical proof.
  The Gaussian shift and decay consume the existing library and Mathlib identities.
- The corpus has separate short statements for unique calibration and physical dynamics,
  with model-assisted provenance. The former reduced-core disclosure is replaced by the
  exact positive-domain theorem, and cutoff wording follows the Lean quantifiers.

### Lens gradients

| Lens | Current exemplar | Next opportunity |
|---|---|---|
| Inspired mathematics | Truncated-normal variance supplies the positive forcing term. | Use the same sign in calibration sensitivity. |
| Library coherence | Actual market, Itô process and Girsanov driver are reused. | Share call regularity when an external consumer needs it. |
| Zero slop | Density shift and undiscounting consume existing identities. | Keep later coefficient calculations on these identities. |
| Architecture | Tail moments lead through the existing calibration curve to market uniqueness. | Expose the residual derivative at a root for an implicit-function consumer. |
| First principles | Neither equity dynamics nor positive tail variance is assumed. | Preserve these derivations in later structural-credit models. |
| Idiomatic register | `∃!` describes the actual price and normalized coefficient. | Place generic call regularity in the Black-Scholes API when generalized. |
| Concept clarity | Initial calibration and the later process are distinct in both corpus entries. | Add an initial process-coefficient rewrite when a downstream proof needs it. |
| Elegant mathematics | A positive integrating factor keeps the original reduction intact. | Reuse the mechanism if another scalar calibration needs it. |

### Ranked backlog

1. Connect the calibrated scalar to the initial normalized model coefficient, and state the
   physical equation in its own corpus snippet. [done: calibration_existsUnique_market_equityVolatility and mf-merton-equity-dynamics]
2. Remove duplicated supporting calculations by consuming the existing delta identity,
   Gaussian shift and Gaussian decay theorem. [done: MertonEquityDynamics, MertonCalibrationUniqueness and GaussianPartialMoments]
3. Align fixed-cutoff and residual-monotonicity prose with the statements, preserving prior
   authorship and adding Huishu Xue's contribution. [done: module docstrings, corpus metadata and coverage]
4. Broaden call regularity and expose calibration sensitivities in this contribution.
   [retired: these APIs are deferred until a downstream consumer requires them; the issue 691 obligations do not require them]

## 2026-12-10 — corpus 1115 — general European Monte Carlo pricing

Scope: issue #614 and its authorized extension to measurable terminal claims. Three fresh,
read-only native source reviews split lenses 2/4/6, 1/5/8 and 3/7. They ran no Lean. These are
same-family provisional reviews, with no independently attested provider identity. The final
reader compared the original issue with the declarations, expanded types and axiom transcript.
The full build, lint, ten-declaration audit, declaration index and ratchet pass. All audited
foundations are `propext`, `Classical.choice` and `Quot.sound`. All 354 affected corpus snippets
reverified, all 1115 ledger rows are fresh, and all 211 Python tests pass with zero skips.
The branch-mode blueprint/issue check passes; label drift is left to merge-time automation.

### Upgrades executed and lens gradients

- Lenses 1, 4 and 5: one `HasCashflows.value` interprets both existing contracts and arbitrary
  measurable `TerminalClaim` payoffs. The exemplar is the actual-law connection: Girsanov and
  Brownian scaling identify the simulated stock with the physical market asset under its pricing
  measure, then transport L2, mean and variance. Call and put use the general theorem.
- Lenses 2 and 6: reuse `IdentDistrib`, the existing sample mean and probability limit theorems.
  The canonical normal sequence space now supplies a compiled downstream example. Constructor
  inference, partial pricing functions, abstract claim types and a sine payoff are checked.
- Lens 3: `Contract.value_eq_integral` replaces repeated interpreter unfolds at the existing
  callers. The two short undiscounting proofs already use `MemLp.const_mul`; a local wrapper
  around exponential cancellation would obscure that mechanism without improving the API.
- Lens 7: the general theorem's variance is explicitly discounted. Blueprint prose distinguishes
  the companion Black-Scholes results, and the unrestricted initial-spot statement describes a
  simulated terminal law without claiming lognormality for nonpositive initial spot. The coverage
  page explains direct function payoffs and links to the checked examples.
- Lens 8: expectation and variance identification are law-invariance arguments; no closed-form
  option-price integration is repeated. The next broader direction is vector payoffs using a
  joint terminal law, not merely marginal laws.

### Ranked backlog

1. General measurable claim representation and common market pricing, advancing #614.
   [done: `Contracts/Claim.lean`, `Pricing/MonteCarlo.lean`]
2. Stabilize old valuation proof callers and check both claim representations downstream.
   [done: `Contract.value_eq_integral`, `MathFinLibTest/TerminalClaim.lean`]
3. Construct the sampler in an example and correct the two prose scope mismatches.
   [done: `MathFinLibTest/TerminalClaim.lean`, `Blueprint.lean`, `MonteCarloMarket.lean`, `docs/coverage.md`]
4. A local nonzero-scalar L2 wrapper solely to share two cancellation calculations.
   [retired: the pinned `MemLp.const_mul` is already consumed; no additional thin wrapper]
5. Joint-vector pricing and a broader cleanup of the existing Black-Scholes L2 hypotheses.
   [retired: outside this scalar European contribution; no separate issue opened during local work]

## 2026-12-10 — corpus 1113, modules 1061 — the big run: the Brownian family, reflected SDEs, jumps, the ready issues

Six readers read `w/integration` at `bbfb1884`, two per half, with the lenses split 1+5+8, 2+6+3 and
4+7 with the standing first pass. Half A was Probability and Pricing; half B was Models, Risk, Choice,
Insurance and Markets. A seventh reader, with all eight lenses, read the reflected-SDE branch, which
landed after the panel started. The change merges about thirty agent branches:
- Granville Gu's independent pair grown into a Brownian family, and the J-driver Itô formula
  (#702, crediting Anoop R. Menon's MindFormal for the design);
- the scalar reflected SDE at a zero floor, the reflected OU law;
- Feynman–Kac for a Brownian family, for the library's SDE solution and for Heston;
- the jumps work (#305 and its neighbours);
- Dalang–Morton–Willinger for several assets;
- the ready formalizer issues of `catedra next`.

### The standing first pass

Each place below said more than its statement, and each was fixed:
- **CAPM.** `CAPMEquilibrium` called itself a first-principles derivation of CAPM from
  equilibrium. The tangency of the market portfolio is a hypothesis, and market clearing is not
  formalised. The docstring now says so.
- **Callable bonds.** `BermudanClaims` said the callable bond is the straight bond less the call.
  No theorem says that.
- **Distortion risk.** `DistortionRisk` said VaR and ES *are* distortions, with a convention at
  odds with `Spectral.esSpectrum`. Coverage listed the same claim as not proved.
- **The Kyle propagator.**
  - The module, its blueprint node and the corpus entry said Kyle's equilibrium impact "is" a
    manipulation-free propagator.
  - The statement now keeps the equilibrium (measurability, best response, efficiency) and adds
    only the constant kernel at its slope.
  - The prose calls the propagator reading an interpretation.
- **Numéraires.** `changeOfNumeraire_numeraireMeasure` was "price invariance". It is measure
  transport with no martingale condition.
- **Completeness.** `emm_unique_of_complete` gives uniqueness of gains-neutral measures, stated on
  `IsEMM`, whose martingale field it never reads.
- **Three blueprint tags.**
  - `thm:expected-utility-risk-aversion` claimed Arrow–Pratt, dominance and acceptance sets, and
    `thm:risk-measure-families` claimed expectiles and entropic convexity. Neither tagged
    declaration reaches those results. `thm:margrabe-numeraire` carried a sentence on the chooser.
  - Each now states its declaration, and names the rest as proved beside it, not through the node.
- **The SDE fixed point.**
  - `thm:sde-strong-solution` was titled "existence and uniqueness of solutions" on the L² Picard
    fixed point.
  - It is retitled. The four frontier nodes that needed a continuous adapted solution now use
    `thm:sde-continuous-solution`.
- **The one-asset weight.** `OneAssetDMW` said the one-period weight *is* `E[X⁻|m]/(E[X⁺|m] +
  E[X⁻|m])`, but the statement asserts only existence. That is `exists_isOnePeriodDensity` at
  `F = ℝ`, and nothing consumed the module once the one-asset theorem became the general one's
  case, so it was retired (see the upgrades).
- **Corpus names and descriptions (nine).**
  - Two entry names were changed because the statements are narrower:
    - `pp-thm-3.3.9` and `pp-thm-3.3.10` are now named for the fixed-time marginal they prove.
    - `sc-ito-family-localised` is Dynkin's formula; its martingale part is an integrable
      mean-zero variable, not an identified integral.
  - Six descriptions or scopes were corrected:
    - `sc-feynman-kac-sde-solution` asserted existence and uniqueness that belong to another
      entry.
    - `mf-model-free-variance-strip` called the strip the fair variance. That needs continuous
      paths.
    - `mf-markowitz-n-psd` stated an equality its snippet does not.
    - `mf-entropic-risk-gaussian-dual` named a maximiser its statement does not.
    - The `sc-feynman-kac-variable-coefficient` scope covered local volatility without the bounded
      feedback it needs.
    - The `sc-sde-existence-any-horizon` scope pointed at a stale node.
  - `mf-marchenko-pastur-edges` now opens by saying nothing probabilistic is proved.
- **Small residue.**
  - `SliceShape` quoted "the issue's text".
  - `ExpMartingaleQBrownian` was tagged with Lévy's characterisation; it proves the MGF one.
  - `ReflectedLipschitzSDE` listed a theorem that does not exist.
  - The Snell coverage section denied the Bermudan section below it.

### Upgrades executed

1. **Duplicates retired, callers moved, no alias.**
   - The Gaussian tilt `gaussianReal_withDensity_esscher` is the `v = 1` case of
     `gaussianReal_withDensity_exp`, now in `Laws/Esscher.lean`.
   - The `N(c, T)` tails moved to `Gaussian/StandardNormal.lean`, and the private copy in
     `MonteCarloGreeks` is gone.
   - `stoppedValue_natCast` had four inline proofs and is now one lemma.
   - `OneAsset.noArbitrage_iff_exists_isEMM` was the general Dalang–Morton–Willinger at `F = ℝ`
     and is gone; `mf-dmw-one-asset` cites the general theorem. The rest of `OneAssetDMW`, the
     one-period weight by balancing conditional means, asserted only what
     `exists_isOnePeriodDensity` gives at `F = ℝ` and had no consumer; the module is retired.
   - Doob's L² bound up to a band (`ItoBandMaximal`) copied `lintegral_enorm_path_le` with one
     parameter changed. The `CommonPathCLM` lemmas now take the horizon, and the module is gone.
   - `hasLaw_neg_gaussianReal` and `integrable_id_of_norm_le_one` were wrappers over Mathlib and
     are gone.
2. **Weaker parallels derived from the stronger theorem.**
   - The mean-square ergodic theorem (`MarkovErgodic`) had its own Cesàro argument under
     aperiodicity. It is now dominated convergence on the almost-sure theorem, aperiodicity is
     dropped, and eight helpers are deleted.
   - `tendsto_quantile_of_tendsto_ae` is now `tendsto_quantile_of_tendstoInDistribution` through
     Mathlib's convergence in measure, with `continuousAt_quantile_iff` proved once.
   - The directional VaR derivative is the gradient composed with a line.
   - The scalar reflected Picard map is the `Unit` coordinate of the vector one, and its 60-line
     bridge is gone.
   - The Black–Cox strict and non-strict barrier theorems share one rewrite.
3. **Register.**
   - Unused `set … with` bindings were dropped in eleven places; `LeeMomentFormula`'s `hD` stays,
     because `linarith` reads it.
   - `measureReal_withDensity_ofReal` lost a `1 *` left by its proof.
   - A dead `first | … | …` branch was removed.
   - `VolterraPicard` has its own namespace.
4. **The tree is one again.** The merges left five proved nodes tied to nothing. Four are joined
   by theorems their proofs use, and one tag was removed:
   - CIR through the Riccati pair, which the bond PDE and the forward curve now consume; the affine
     bond PDE is its own joint.
   - The compensated-Poisson integral is a martingale bounded in L² through the isometry-extension
     kernel it shares with the Wiener, Itô and Itô–Lévy isometries.
   - Panjer: the mean of the recursion's mass function is Wald's mean.
   - Poisson interarrivals: `IsPoissonProcess` is the shared definition, and Wald's identity along
     the process joins it to `thm:compound-poisson-wald`.
   - The compound exchange-rate tag had no honest bridge and was removed (#296).
5. **One fix declined.** `certaintyEquivalent_eq_of` was given an integrability hypothesis its
   proof never reads, included so the unused-binder count would not see it. It was reverted. The
   junk value is in `certaintyEquivalent` itself, which is backlog.

| Lens | Exemplar in this wave | Next upgrade |
| --- | --- | --- |
| Inspired math | `MarkovAlmostSure`: the ergodic theorem for a finite chain with no strong Markov property, from the Poisson equation and a bounded-increment strong law. | A general bounded-increment martingale SLLN, Mathlib-shaped. [#763] |
| Upstream coherence | `isGreatest_entropicRisk_dual` reads Gibbs' inequality off Mathlib's `klDiv` and `Measure.tilted`. | ES and VaR as `distortionRisk`, one coherence proof for the spectral family. [#763] |
| Zero slop | `CovariancePSD`: the Markowitz form PSD in three lines on `variance_sum'`. | `JumpDiffusionMoments`: one cumulant lemma by induction for the copied third and fourth derivative ladders. [#763] |
| Architecture | `isGreatest_choquet`: one greedy-algorithm lemma gives coherence for every submodular capacity. | One trunk for Feynman–Kac: `adaptedItoProcess` as an `ItoProc` of a one-member family, `FeynmanKacDiffusion` an instance. [#763] |
| First principles | `noArbitrage_iff_exists_isEMM` for several assets replaces the `reduced_core` entry that assumed the one-period theorem. | `∫ φ dS`, so `IsEMM` supplies `PricesGainsAtZero` and completeness gives EMM uniqueness outright. [#763] |
| Lean conventions | `MertonSpread`, `SurvivalForce`: short terms, no have-ladders. | A two-GBM driver bundle for the four-hypothesis block repeated in nine statements. [#763] |
| Claim clarity | `PropagatorNoManipulation`: each claim paired with its lemma, and a section on what is not proved. | One landmark per result on the risk and utility nodes; the chooser on its own node. [#763] |
| Mathematical elegance | `IsRegulator` is the Skorokhod problem, the running maximum its solution, uniqueness `eq_regulatorCM`, and the reflected SDE a Picard fixed point on it. | The vector reflected SDE with floors and caps (#702). |

### Ranked backlog

All in #763, ranked:
1. `∫ φ dS`, so `IsEMM` gives `PricesGainsAtZero`: the second FTAP in continuous time. [#763]
2. Feynman–Kac on one trunk. [#763]
3. ES, VaR and spectral risk as distortions. [#763]
4. The Poisson process as the claim count, with the increment law that restores process-level
   superposition and thinning. [#763]
5. `certaintyEquivalent` carrying existence and integrability. [#763]
6. The two-GBM driver bundle. [#763]
7. The jump-diffusion cumulants by induction. [#763]
8. The survival aliases and Thiele. [#763]
9. The reflected layer's grids and regulator transcription. [#763]
10. The variance-optimal hedge on Mathlib's projection. [#763]
11. `OneAssetDMW`'s explicit weight. [retired: the module is removed; an explicit one-asset weight returns only as a statement that names the formula]
12. Smaller register items. [#763]
13. Larger mathematics: CAPM from market clearing, multi-period Kyle, the callable bond as
    straight less Bermudan, the vector reflected SDE (#702). [#763]

## 2026-12-09 — corpus 1027, modules 987 — MF-OP-017: complete mixability for all large n

Three readers, the lenses split 1+5+8, 2+6+3, and 4+7 with the standing first pass, read
`feat/mf-op-017`. It proves that an absolutely continuous law on a bounded interval is `n`-completely
mixable for all large `n` (Wang's Open Problem 7). The theorem is Shmalo's (2026), and `lake
comparator` checks the proof against the pinned statement. The step for laws with a uniform piece is
new: a quantile grid, a rotation of the circle and half-interval pairs replace his linear tilts.

### The standing first pass

Nine places said more than their statement, and all were fixed.
- **The record (2).** The repository-proof finding and the review's conclusion said the proof
  "settles the conflict" between Yin–Zhu's claimed counterexample and Shmalo. Nobody here has read
  Yin–Zhu's example, and the proof rules out only absolutely continuous counterexamples.
- **The corpus entry (2).** The description said it "checks his theorem", and the scope disclosed
  only the missing threshold. Shmalo's Theorem 1.1 also covers laws with a nonzero absolutely
  continuous part; both fields now say only the absolutely continuous case is proved.
- **Docstrings and coverage (5).**
  - `LargeN` said the even counts come from splitting pairs. They come from adding two odd mixes.
  - `LargeN` did not say that Shmalo's Theorem 1.1 proves more than the file.
  - `Pairing` said "a nonzero absolutely continuous part"; the lemma assumes `F ≪ volume`.
  - `UniformPiece` and the coverage section said every coupling is an explicit map with no
    measurable selection. That holds for the uniform-piece step before the random cyclic shift.
    Splitting the pairs uses a disintegration.
- **One phrase was checked and dissolved.** `UniformPiece`'s "nothing else is assumed about `G`"
  follows a sentence that says `G` is carried by an interval, so it was right. It now reads "no
  density bound is assumed".

### Upgrades executed

1. **The root module documents what it holds.** `CompleteMixability.lean` now carries
   `JointlyMixable` and its API and the uniform law on an interval for every `n ≥ 2`, and its
   docstring lists them.
2. **The headline reads as mathematics.** The docstring of
   `eventually_completelyMixable_of_absolutelyContinuous` states the theorem and that the threshold is
   not explicit, instead of "MF-OP-017, solved".
3. **Register.** Three unused `set … with` bindings were dropped (a fourth, which looked unused, feeds
   `linarith` and stays), a stray rename of
   `Measure.smul_apply` in untouched code was reverted, and thirteen lines over 100 characters were
   wrapped (the ratchet holds `long_lines` at `0`).
4. **No private copies of upstream.** The index ratchet found 33 private lemmas with Mathlib-only
   statements and one duplicate instance. `map_comp_fst/snd`, `integral_prod_fst/snd`,
   `finset_sum_apply` and an `ae_iff` step now call Mathlib (`measurePreserving_fst/snd`,
   `integral_fun_fst/snd`); the uniform law on `(0, 1)` is the library's instance, and the one on
   `(0, 1]` joined it in `Probability/Laws/Quantile.lean`. The rest are genuine facts, now public
   under names that say what they prove (`exists_measurable_param_of_kernel`,
   `abs_sum_sub_le_of_monotoneOn`, `map_uniformIoo_affine`, `sum_fin_ite_lt`, …).

| Lens | Exemplar in this wave | Next upgrade |
| --- | --- | --- |
| Inspired math | `jointlyMixable_of_uniform_piece`: a rotation pair absorbs any shortfall up to a whole multiple of `2H`, and half-interval pairs absorb that multiple exactly. | The absorber as its own lemma, out of the 110-line ladder of `jointlyMixable_core`. [#754] |
| Upstream coherence | `exists_uniform_le_conv_self` takes the overlap of a set with its translates from Mathlib's quantitative Steinhaus theorem. | One rotation of the circle from `AddCircle` translation invariance, for the three copies. [#754] |
| Zero slop | The new files consume `quantile`, `hasLaw_quantile` and `integral_eq_setIntegral_quantile`, and start no parallel quantile development. | The public uniform-law and carried-by-an-interval lemmas moved out of `UniformPiece`, beside the quantile. [#754] |
| Architecture | `JointlyMixable.of_average_snoc`: the cyclic-shift symmetrisation, general and isolated in `Average`. | The general probability (kernel as a quantile, the extended quantile, the uniform laws) in `Probability/Laws/`. [#754] |
| First principles | `QuantileGrid`: a rotated grid replaces Shmalo's random bijection, and the error telescopes cell by cell. | The Riemann-sum bound for monotone functions (now public) through Mathlib's sum–integral comparison. [#754] |
| Lean conventions | Every new module has Mathlib's docstring layout, with references keyed to the bibliography. | The joint-mix API in its own module, `CompletelyMixable` as joint mixability of one law pinned in `MathFinLibTest/`. [#754] |
| Claim clarity | The corpus scope names what is not proved: the threshold, Shmalo's bound, the nonzero-absolutely-continuous-part case. | A consumer: the convex-order minimum for large `n`. [#754] |
| Mathematical elegance | `eventually_completelyMixable_of_absolutelyContinuous`: three lemmas composed in twenty lines. | Shmalo's Theorem 1.1 in full, if the Steinhaus step needs only a nonzero absolutely continuous part. [#754] |

### Ranked backlog

All in #754: the absorber lemma and the split of `UniformPiece`; one circle rotation; the general
probability moved to `Probability/Laws/` (now public, still in the mixability modules); the
monotone Riemann-sum bound through Mathlib's sum–integral comparison; the joint-mix module; a consumer through convex order; Shmalo's Theorem 1.1 in
full.

## 2026-12-09 — corpus 1026, modules 982 — the fourth wave: Kyle uniqueness, the call transform, the Greeks from the payoff, and the zero-drift theorem at the Itô process

Three readers, the lenses split 1+5+8 with the standing first pass, 2+3+6, and 4+7, read `w4/integration`:
- **#740**, the uniqueness of the one-period Gaussian Kyle equilibrium (MF-OP-008). The theorem is
  Monteiro and Tourky's and the Lean proof is Alfredo Garcia's, checked by `lake comparator`.
- **Eight private copies of general lemmas retired**, which had held #739's ratchet.
- **The third wave's backlog**:
  - the money-market bundle (#729);
  - `bsSpotPoly` as a polynomial and the differentiated PDE at every order (#730);
  - the call transform of a law (#734), with the copies in the contributed `ExpMoment/` files routed
    through it;
  - the Greek signs from the payoff through the terminal flow (#316);
  - file-level stage chains (#738).
- **The first step of #154**: the Itô process is a local martingale iff its drift vanishes, at
  `localItoProcess`.
- **The American put and SVI towers tagged on the blueprint**, with a frontier node for the smooth
  boundary that the classical-solution results assume.
- **#735**: the journal version of Gulisashvili's paper was read against the preprint. Its Section 5
  is the preprint's Section 4, and (5.5) and (5.7) are (55) and (57). It proves sufficiency only, as
  the preprint does. Lucic (2025) is cited beside it. The 2012 book is still unread.

### The standing first pass

Eight places said more than their statement, and all were fixed.
- **Corpus (1).** `mf-kyle-equilibrium-unique` credited Monteiro and Tourky only for the
  characterization, not for the uniqueness theorem itself.
- **Docstrings and blueprint prose (7).**
  - `SpotDerivativeLadder` said `P_j` has degree `j`, but only `natDegree ≤ j` is proved [#747].
  - `callTransform` said every statement about it carries `Integrable id ρ`. That holds only for
    statements that read it as a price.
  - `kyleEquilibrium_unique` did not say that the profits in its hypothesis are expected profits and
    not a junk `0`. Efficiency gives `p` linear growth, so `p(x + U)` is integrable.
  - Four blueprint titles over statements that assume a classical solution read as facts about the
    price: time monotonicity, boundary monotonicity, the speed of the boundary, and obstacle
    comparison. Each now names its hypothesis.
- **One phrase was checked and dissolved.** `CallPayoff`'s "the second, read in the spot, is the put
  payoff" is right, since swapping spot and strike gives the put. It now says that.

### Upgrades executed

1. **The smooth contract is a node.** `def:american-put-smooth-solution` tags
   `DividendPutSolution`. The seven statements that assume a classical solution with a smooth
   boundary hung from the continuous-boundary definition, so the graph had no edge to their real
   hypothesis; it has one now. The frontier node `thm:american-put-smooth-boundary` (the canonical
   price is such a solution) uses it, cites Friedman (1975), and says what it would transfer to the
   canonical boundary: comparison, near-expiry behaviour, curvature and speed.
2. **One waypoint folded.** `thm:svi-certificate-call-convexity` (σ > 0) is the special case of
   `thm:svi-sigma-zero-certificate` (σ ≥ 0), so it was not tagged. The panel proposed folding nine to
   twelve more of the thirty tower nodes. Each was kept, for one of three reasons:
   - it has several consumers: the waiting inequality has six, the Dirichlet existence five, and
     time monotonicity and boundary monotonicity each feed three or four of the curvature results;
   - it is a named result: the verification theorem, the comparison principle, near-expiry
     behaviour, the strictly decreasing boundary, the variance condition of raw SVI;
   - it joins two encodings the corpus uses: an SSVI slice is a raw SVI slice.
3. **No private Mathlib-shaped lemma.** Four of them appeared in `SpotDerivativeLadder`, the ratchet
   the third wave held at `0`:
   - an unused coefficient identity was deleted;
   - the recursion step and the other coefficient identity folded into their one caller;
   - the chain rule for a polynomial family of bounded degree along a curve is public as
     `hasDerivAt_eval_comp_of_hasDerivAt_coeff`.
4. **An unused `rfl` lemma deleted.** `callTransform_eq` was `rfl` and had no caller.

| Lens | Exemplar in this wave | Next upgrade |
| --- | --- | --- |
| Inspired math | `SpotDerivativeLadder`: one recursion, `P_{j+1} = P_j' − (X + (j+1)w)P_j`, absorbs the chain rule through `d₁` and the power rule, lands on the Hermite recursion at `w = 0`, and the width derivative closes the PDE at every order. | The degree and leading coefficient of `P_j`, and a corollary read off the polynomial. [#747] |
| Upstream coherence | `lintegral_Ioi_measure_Ioi`: the call transform as a tail integral, through Mathlib's layer cake `lintegral_eq_lintegral_meas_lt` and one shift. | The law form of the call transform primary, the variable forms through `callTransform_map`. [#743] |
| Zero slop | `lintegral_tail_lt_top_of_integral_call_le` (`ExpMoment/Indices`): a ninety-line dyadic estimate replaced by one call to the call transform's tail bound. | One payoff-to-price transfer lemma for the twin monotone and antitone flow lemmas. [#747] |
| Architecture | `Probability/Analysis/CallPayoff` → `Probability/Laws/CallTransform` → `Pricing`: the payoff with no measure, the law, the price. | The unit numéraire as `IsMoneyMarket 0` everywhere, and a named `isMoneyMarket` per model. [#742] |
| First principles | `kyleEquilibrium_unique`: no linearity, monotonicity, continuity or integrability assumed of the strategy or the price; monotonicity comes from optimality, integrability from efficiency. | Rho as the pathwise derivative of the payoff under the flow, not the derivative of the closed form. [#747] |
| Lean conventions | `Market.IsMoneyMarket` with `of_numeraire_eq_one`: a one-field bundle, every `_of_numeraire_exp` lemma moved to it. | One scoped Gaussian notation for the four files that each define `γ`, `ρ`, `ν` locally. [#746] |
| Claim clarity | `ItoProcessLocalMartingale`: the scope says which version of the process, on which horizon, for which filtration, and why Degenne's `IsLocalMartingale` forces the choice. | `Probability/Martingales` free of `Brownian/Ito` imports, so the move is structural and not only a folder name. [#744] |
| Mathematical elegance | `convexOn_bsV_S`: a convex payoff composed with the affine flow and integrated by `integral_convexOn_of_integrand_ae`, with no formula for the price. | `convexOn_comp_bsTerminal` through `ConvexOn.comp_affineMap`. [#747] |

### Ranked backlog

1. The discounted bond of an HJM model as a local martingale iff the drift condition. It needs a
   regularity bundle beside `HJMModel`, the bridge from `itoProcessCLM` to `localItoIntegral`, and
   the strengthened `predItoIntegral`. [#154]
2. The unit numéraire as `IsMoneyMarket 0` in the fourteen statements that still write it out, and
   a named `isMoneyMarket` for the Black–Scholes, clocked-volatility, one-date and revealed markets.
   [#742]
3. The Greeks from the payoff, finished: one transfer lemma, `ConvexOn.comp_affineMap`, rho
   pathwise, the degree of `P_j`. [#747]
4. The call transform as the one API for its properties, and the five remaining copies. [#743]
5. One Gaussian smoothing derivative, with `hasDerivAt_feynmanU_x` as an instance of
   `GaussianShift`; one Gaussian notation; the first-order condition named. [#746]
6. `Probability/Martingales` without `Brownian/Ito` imports. [#744]
7. Stage chains derived from the import graph. [#745]
8. Gulisashvili's 2012 book, for a converse of his Lemma 5.2 and the Section 6 remark. [#735]

## 2026-12-07 — corpus 1024, modules 974 — the third wave: five contributed results, the second wave's backlog, and the foundations of the HJM chain

Four readers, two lenses each (1+8, 2+6, 3+5, 4+7), read `w3/integration`: main with five contributed
pull requests and the maintainer's fixes on them (#728 the Piterbarg formula, #704, #720, #724 and
#727), the second wave's backlog (#722, #723, #725), the uniqueness of the semimartingale
decomposition, and the program tree's tower cards. Two branches landed later and had a reader each
with all eight lenses: Ho–Lee as an HJM model with the integrability hypotheses derived (#721), and
the jointly measurable versions that make stochastic Fubini for the Itô process unconditional.
Before the panel, #728 had its own referee, who judged the statements faithful to Gulisashvili
(arXiv:1007.5353) with corrections to prose only, and a literature check that found no earlier
resolution of formula (55) but did not read his 2012 book [#735]. The contributed modules were
reorganised at merge:
- #728: the `LargeStrike/` and `ExpMoment/` folders, `IsStockPriceModel` in its own module, the
  unit-numéraire lemmas as the `r = 0` case of the money-market ones, `bsd1_eq_dpl` from
  `bsd1_eq_neg_sub`, and a bridge from the canonical implied volatility.
- #720: the `asrfQuantile` limits through `asrfQuantile_eq_oneFactorPD`, and the KMV shift moved to
  the Models layer.
- #724: `coeFn_detEmbed` lifted into `WienerIntegralIto` in place of a parallel proof, and the
  forward-measure law reproved from the new rule.
- #727: the spot mean named for what it is, and the χ factor on `HullWhite.shortRate`.
- #704: the differentiated PDE stated with `iteratedDeriv`.

### The standing first pass

Twenty places said more than their statement; all were fixed.
- **Corpus (4).**
  - `sc-finite-variation-local-martingale` described a decomposition theorem the entry does not
    restate, and now says every path is continuous and of locally bounded variation.
  - `mf-schwartz-smith-two-factor` ended its scope on a dangling phrase.
  - `mf-hjm-holee-expected-discount` gave the seam as the short-rate price `𝔼[exp(−∫₀ᵀ r)]`; it is
    the time-0 price stated through `HoLee.bondRate`, the Wiener representation of `∫₀ᵀ r`.
  - `mf-hjm-expected-discount` said "from the drift condition alone" for a theorem that keeps the
    drift integrability and the joint measurability of the stochastic term, and its name said
    deterministic volatility where two of its theorems assume only a deterministic integrated
    volatility.
- **Docstrings and blueprint prose (13).**
  - `DriftUniqueness` and `thm:local-martingale-iff-zero-drift` were titled for an Itô process; the
    statement is abstract in the martingale and not yet instantiated to `localItoProcess` [#154].
  - `FiniteVariationLocalMartingale` said "constant" for a theorem that says "vanishes", and its
    node did not say which companion needs the complete filtration.
  - `PiterbargConjecture` said it decides formula (55) without the hypotheses the criterion takes
    (`w` nondecreasing and nonnegative on `(0, ∞)`, `w / log → ∞`, `r ≥ 0`).
  - `thm:piterbarg-counterexample` carried a note on what the author read; it stays in the entry's
    scope, where it bounds the claim.
  - `MonteCarlo` said antithetic pairs fall outside both parts; they fit both as pair averages.
  - `GreekSigns` said every sign is of a derivative of the price; the call delta is stated on its
    formula `Φ(d₁)`.
  - `HJMHoLee` (two places) stated the seam against `∫₀ᵀ r` and without "at time 0".
  - `HJMDeterministicVol` (two places) said "no integrability hypothesis" where two remain.
  - `HJMDiscountExpectation` said the corollary assumes no integrability hypothesis.
  - `StochasticFubiniProcess` and `thm:stochastic-fubini-process` stated the existence of versions
    without the representatives, the continuous Brownian paths and "for almost every `u`".
- **Docs (3).** `docs/coverage.md` and `docs/hjm-program.md` (two places) carried the same HJM and
  Fubini overstatements.

### Upgrades executed

1. **Mathlib and BrownianMotion in place of hand-rolled lemmas.**
   - `Continuous.integrableOn_Ioc` replaces two copies of the same integrability lemma
     (`DriftUniqueness`, `Heston/SDEStability`).
   - Coordinate measurability for `processSigma` is `comap_measurable` composed with evaluation,
     and `processSigma_eq`, a copy of BrownianMotion's `MeasurableSpace.comap_process`, goes.
   - The Schwartz–Smith kernel mass is `integral_exp_neg_mul_sub`, in place of a twenty-line
     fundamental-theorem computation.
   - The Black–Scholes rate monotonicity is Mathlib's `monotone_of_deriv_nonneg` and
     `antitone_of_deriv_nonpos`.
2. **Register.** Dead `set … with` equations, the `_b_` names and a missing docstring.
3. **Tower cards.** No doubled period after a reason, and the remainder is labelled "modules in no
   stage".
4. **One lemma where two branches wrote one each.** `coeFn_detEmbed` lives in `WienerIntegralIto`
   with the general statement (any almost-everywhere representative) that the HJM branch needed,
   and its four callers cite it.

The two later readers' exemplars: `HJM.hoLee`, an `HJMModel` with every field discharged, which
shows the bundle's hypotheses consistent; and `itoPathCLM`, the Itô integral as a continuous linear
map into `L²(Ω; C([0,T]))` with Doob's constant `2`.

| Lens | Exemplar in this wave | Next upgrade |
| --- | --- | --- |
| Inspired math | `forall_piterbargFormula_iff_hasNoSharpRises`: the decay of call prices fixes the implied-volatility `limsup`, so formula (55) is exactly the agreement of two moment indices, and they separate exactly when the scale has sharp rises. | The Greek signs from a monotone or convex payoff through the Black–Scholes flow, with the formula-level lemmas as corollaries. [#316] |
| Upstream coherence | `MonteCarlo.sampleMean_tendsto_ae`: the estimator on Mathlib's `strong_law_ae_real` and `IdentDistrib`, consumed by the Black–Scholes pricer and the quantile seed. | The call transform of a law as one named object, for its ~55 inline copies. [#734] |
| Zero slop | `jumpDiffusion_eq_integral_of_bs`: one mixing lemma over `(f, g)`, with the call and the put as one-line instances. | One money-market bundle for the eighteen hand-written `exp (r t)` numéraires. [#729] |
| Architecture | `Market.IsStockPriceModel` with `price_pay_of_numeraire_exp`: the money-market price stated once, and the one-date market an instance of the revealed market. | The Piterbarg cluster as one argument: the construction beside its consumer, the revealed-market node split. [#732] |
| First principles | `Market.isPricingMeasure_revealed_iff`: an iff at one horizon with no hypothesis on `Q` and none on `D`, and a proof that integrability is not automatic. | The Wiener numéraire drift rule with `B₀` defined, not assumed. [#731] |
| Lean conventions | `asrfQuantile_eq_oneFactorPD`: one substitution, after which six limits are one line each. | `bsSpotPoly` as a polynomial, tied to `Polynomial.hermite`. [#730] |
| Claim clarity | `FiniteVariationLocalMartingale`: the docstring names the route, why each hypothesis is there, and what is not claimed. | The zero-drift theorem at `localItoProcess`, the HJM drift condition proper. [#154] |
| Mathematical elegance | `ae_eq_zero_of_martingale_of_variation_le`: martingale increments are orthogonal, so `𝔼[N_t²]` is at most the variation times the mean largest increment, which dominated convergence sends to `0`. | Antithetic variates as a corollary of the estimator, with the variance comparison. [#736] |

### Ranked backlog

1. The Piterbarg cluster as one argument: the counterexample construction beside its consumer,
   `PiterbargFormula.lean`, the revealed-market node split, `tailExpIntegral` and `Market.ofLaw`
   named, `initial_pos` a theorem, a Black–Scholes witness of the class. [#732]
2. `Market.IsMoneyMarket` for the hand-written money-market numéraires. [done: `Market.IsMoneyMarket`]
3. The zero-drift theorem instantiated to `localItoProcess`, in the `ds ⊗ dP` form, with
   `DriftPath` and `DriftUniqueness` out of `Brownian/Ito`. [#154]
4. The Wiener numéraire drift rule with `B₀` defined; `stoppedKernel` as a continuous linear map; one
   measurable-path bundle. [#731]
5. `bsSpotPoly` as a `Polynomial`, the Hermite identity at `w = 0`, and the differentiated PDE for
   every order. [done: `hasDerivAt_iteratedDeriv_bsV_pde`]
6. The call transform of a law as a named object; `abs_call_payoff_sub_le` below `Probability/Laws`.
   [done: `Probability/Laws/CallTransform.lean`]
7. The large-strike analysis carried from the contributor's notes: the scale-free limit, the
   `blackForm` bounds, one small-volatility limit. [#733]
8. The Greek signs from the pricing functional, and one naming scheme for the monotonicity lemmas.
   [done: `PayoffFlow.lean`]
9. Antithetic variates, a CLT node, the pricer out of the Probability namespace. [#736]
10. The Schwartz–Smith futures price in the market at zero rate, and the log-spot mean on real
    time. [#737]
11. The one-factor limits as weak convergence of the loss law, and the `ρ → 1` end as one
    statement. [#293]
12. `LocallyBoundedVariationOn.sub`, `isLocalMartingale_sub` and the convex-set monotone helper
    upstream. [#315]
13. Gulisashvili's 2012 book, the journal version and Lucic (2025), read for a prior resolution of
    (55). [#735]
14. File-level stage chains on the tower cards. [done: `layers.FILE_ORDERS`]
15. `HJMModel.ofDetVol`, the model of a deterministic volatility, with Ho–Lee and Vasicek as
    instances. [#157]
16. The Ho–Lee bond price at `t > 0`, and the Itô integral of a deterministic kernel as one
    Wiener-integral statement in place of the step bookkeeping for the constant. [#156]
17. `f(t,t)` of the Ho–Lee HJM model satisfies the Ho–Lee SDE, tying `bondRate` to a short-rate
    process. [#155]
18. The all-`t` log-bond dynamics through `stochFubini_exists_versions`. [#148]
19. One `L¹ ≤ L²` lemma for the two the branches wrote, the general norm and measurability lemmas
    out of the Fubini and Itô files into an Analysis module. [#138]
20. `hφψ` almost everywhere in `u` in `stochFubini_exists_versions` and `stochFubini_ofCLM`. [#144]
21. `Real.exp` against `rexp` and `√` against `Real.sqrt` within a file, `contDiff_bsSpotPoly j 5`
    where `1` suffices, a repeated `identDistrib` lambda in `MonteCarloPricer`, and bare `nlinarith`
    calls in the spread-law modules: register nits, none hiding an argument.
    [retired: each is touched when its module is next opened]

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
   `Equivalent.prod`. `MathFinLib.sign` is `SignType.sign`.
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
| Architecture | The parabolic toolkit in `Probability/Analysis/Parabolic/`, importing only `MathFinLib.Init`. | The natural Itô formulas and the natural SDE as instances of the filtered ones. [#700] |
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
    [retired: Mathlib declines AI-authored pull requests; they stay in MathFinLib at Mathlib's shape]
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

| Retired MathFinLib declaration | Mathlib replacement |
| --- | --- |
| `MeasureTheory.LpDominator.iSup_rpow_of_monotone` | `ENNReal.iSup_rpow_of_nonneg hp g` for a nonnegative exponent, or `ENNReal.iSup_rpow_of_pos hp g` for a positive exponent |
| `MathFinLib.tendsto_sin_div_one` | `Real.tendsto_sin_div_nhdsNE_zero` |
| `MathFinLib.OnePeriodVector.lipschitzWith_posPart` | `MeasureTheory.Lp.lipschitzWith_pos_part` |

Three reviewers checked the four callers and their surviving statements. In the Doob proof,
`1 < p` gives `0 < p` for the power of a supremum. Monotonicity of the running maximum
enters at the next step, when `lintegral_iSup'` interchanges the supremum and the integral.
The CRR characteristic-function proof uses Mathlib’s punctured sine limit twice. The
one-period FTAP uses Mathlib’s Lipschitz bound for the positive part inside its integral.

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
4. Identify the replicating holding of a general claim by Clark–Ocone. [#886]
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
`BarrierReflection`, `SSVI`). The `MathFinLib/` diff is +3.9k / −2.5k across 127 files, mostly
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

Each workstream finished on a green umbrella build (`MathFinLib MathFinLibExamples MathFinLibTest`) of its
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
   exactly where each is needed. Next: generic names in broad namespaces (`MathFinLib.expSum`,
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
    `Tendsto` combinators, `absolutelyContinuous_numeraireMeasure` for the converse direction (S). [done: `MathFinLib.AsianAverageStrike`, `tendsto_bgkDownBarrier`]
11. A Balancer landmark with content that joins the tree: a priced statement at the pool's own
    spot price, through `eval_constantMeanPayoff_eq_reserves` and `price_constantMeanPayoff`,
    to carry the `thm:balancer-invariant` tag in place of the unfolding (S). [done: `price_constantMeanPayoff_eq_hodl`]

### Evidence

One read-only review per pull request against CLAUDE.md, all eight "ready after small fixes";
then the four-reviewer lens panel above on the fixed tree. A security pass over every diff: no
workflow, tool, script, lakefile or pin file touched; no `#eval`, `run_cmd`, `initialize`, IO,
custom syntax, `unsafe`, `extern` or new axiom in any added Lean or snippet; every added import
is MathFinLib or Mathlib; no bidirectional-text or zero-width characters. Ledger rows restored only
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
  premium is the least-squares predictor with slope `MathFinLib.beta` (`integral_sq_affine_le`,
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
  4000 lines of contributor tests in `MathFinLibTest/`, which holds the README and manual checks.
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
  worked reserve in `MathFinLibExamples` evaluates a triangle in the kernel and certifies it in `ℝ`.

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
one bibliography, `MathFinLib/Init.lean`, the blueprint ↔ issues link, and the debt the index found.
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
  envelope moves to `Probability/Discrete/SnellDoobDecomposition` in namespace `MathFinLib` (it never needed the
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

## 2026-12-19 — Rates, SVI and pricing coherence — corpus 1173, modules 1379

Three read-only reviewers compared the contribution histories, Lean statements,
module boundaries and literature with the combined tree. The maintainer
integration adopted the findings below.

- Scope and concept clarity. The Jarrow–Yildirim integration derives prices from
  the pathwise index at the two fixings, and identifies the common-filtration
  level and forward dynamics as the remaining part of #605. The SVI corpus
  states the admissibility assumptions for the fixed slice and its single
  normalized maturity. The Delbaen connector states the representation
  direction and checks the risk axioms on a one-state probability space (#478).
- Coherence and architecture. The Brownian-coordinate hedge, implied-volatility
  inversion, Asian lower bound and jump mixtures use the canonical vanilla
  values. The normalized Black formula sits below both the tilted Dupire smile
  and SVI. Their variance-density comparison lives where both are available.
- Reuse and first principles. The rates changes use the existing Hull–White bond
  formula, conditional Bayes theorem and short-rate deflator. The Gaussian
  inflation options read the underlying through the European call contract.
  The tenor-grid formulas use the same grid as the existing duration results.
- Register and economy. The generic strict-monotone bisection argument serves
  the analytic and contract price. Put bounds and box parity follow from
  the canonical put–call parity. The SVI natural variance gate reuses the
  same equivalence in both orientations.
- Authorship and sources. Yang Ye's SVI reparametrizations, fixed-slice results
  and market realizations retain their original commits and file credit. The
  three rates contributions retain Huishu Xue's history and use Andreas
  Löffler's existing Bayes work. The four Delbaen attempts retain their
  automation records. The integration adds the one-state witness and
  reconciles the statements, citations, and module placement.

The contract atlas records the continuous CDS, structural credit spread,
Black-76, Stulz and LP valuation links. Closed forms remain available with
explicit links to the regimes where they are contract values. The pricing
audit tracks those links and the present values. Premium loadings and terminal
payoffs have their own mathematical roles.
