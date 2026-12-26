# Convexity of the American put exercise boundary

Reference page for the American put results in `MathFinLib/Models/BlackScholes/American/`. In the
constant-parameter Black–Scholes model, with strike `K > 0`, risk-free rate `r > 0`, volatility
`σ > 0` and dividend yield `0 ≤ q ≤ r`, the early-exercise boundary of the American put is convex in
the time to expiry `τ > 0`, in two forms: its logarithm is convex, and the boundary itself is
strictly convex.

These are chord-inequality statements. A later development, described in
[Analyticity and hypertranscendence](#analyticity-and-hypertranscendence), proves that for every
`q ≥ 0` the boundary is real analytic at positive times, so it has classical derivatives of every
order, and that it satisfies no algebraic differential equation. The
[late-maturity result](#late-maturity-convexity-and-complete-monotonicity) gives strict chord
convexity of both boundaries beyond a sufficient deadline for every `q ≥ 0`.

[`open-problems.md`](open-problems.md) (Tier 1, §1) records the case `0 < q < r` as open in the
literature and these theorems as covering it. Convexity was known at `q = 0`
(Chen–Chadam–Cheng–Saunders and Ekström). For `q > r` convexity on the whole positive-maturity
axis fails near expiry. The statements below include both endpoints `q = 0` and `q = r`.

## Statements

Import `MathFinLib.Models.BlackScholes.American.Stopping.Regularity.PhysicalBoundaryConvexity`. The declarations
are in the namespace `MathFinLib.BlackScholes.AmericanPut.Stopping`, and each has exactly the
hypotheses `0 < K`, `0 < r`, `0 ≤ q`, `q ≤ r`, `0 < σ`.

```lean
theorem brownianUsualLogBoundary_convexOn {K r q σ : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hqr : q ≤ r) (hσ : 0 < σ) :
    ConvexOn ℝ (Ioi 0)
      (fun τ : ℝ => Real.log (brownianUsualExerciseBoundary K r q σ τ.toNNReal / K))

theorem brownianUsualStockBoundary_strictConvexOn {K r q σ : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hqr : q ≤ r) (hσ : 0 < σ) :
    StrictConvexOn ℝ (Ioi 0)
      (fun τ : ℝ => brownianUsualExerciseBoundary K r q σ τ.toNNReal)
```

The boundary is analytic in positive time, and `deriv_deriv_brownianUsualExerciseBoundary_pos`
(`Hypertranscendence/Boundary/DividendSolution.lean`) gives `0 < B''(τ)` under the same hypotheses.

`τ.toNNReal` makes the function total; the domain is strictly positive real time, where the
conversion does not change time. Corpus entries: `mf-american-put-log-boundary-convex` and
`mf-american-put-stock-boundary-strict-convex`
([`benchmarks/american_options.json`](../benchmarks/american_options.json)). The module
also proves strict decrease and local Lipschitz continuity of the boundary. The cases `q = 0` and
`q + σ²/2 ≤ r` need no statement of their own: both lie inside `0 ≤ q ≤ r` (the known convexity
at `q = 0` is the case `q = 0` of these theorems).

`aeAmericanPutValue_eq` and `aeExerciseThreshold_eq` (`Stopping/Value/AEHorizonValue.lean`) show that
allowing stopping times bounded by the horizon only almost surely gives the same value and
threshold, by clipping on the exceptional null set.

## Definitions: which boundary is convex

The files below are under `MathFinLib/Models/BlackScholes/American/Stopping/`, in the subfolder
for their role. The folders form a chain: a module imports from its own folder or an earlier one
(`layers.FOLDER_ORDERS`, checked by `tests/test_architecture.py`).

1. `Value/`: the stopping value, its reward and the exercise region, with no model.
2. `Grid/`: sampling of stopping rules on finite exercise grids.
3. `Verification/`: the verification toolkit: first contact, the Itô formula on the plane,
   localization times, the verification principle and optimal stopped martingales.
4. `Heat/`: heat-kernel analysis: heat flow as a Brownian expectation and the heat equation on a
   moving boundary.
5. `Brownian/`: the constructed Brownian model, its filtration extensions and transition kernels.
6. `Classical/`: the classical free-boundary candidate, its PDE and its comparison with the
   linear and smooth prices.
7. `Localization/`: the localized Brownian verification of the classical candidate, up to
   the contact martingale.
8. `UsualFiltration/`: the value for the usual (completed, right-continuous) Brownian filtration,
   its supermartingale property and its continuity in maturity.
9. `Canonical/`: the canonical price and its first geometry (positivity, exercise region, contact
   rule).
10. `HeatPricing/`: the heat-equation transform of the price and its Dirichlet problem.
11. `Bermudan/`: finite exercise-grid values, their Bellman recursion and convergence.
12. `Optimality/`: optimality of the first-contact rule, the mean-value property of the price and
    its smooth test functions.
13. `Regularity/`: regularity of the canonical price and of its exercise boundary (smooth fit,
    continuity, expiry behaviour, convexity), and the rate at which waiting costs value.

`PremiumIntegral.lean`, beside the folders, uses that rate for the early-exercise premium as an
integral over the exercise region and for the integral equation of the boundary.

The folders of `Boundary/` are likewise a chain: `Problem/` (the contract with a continuous
exercise boundary), `Obstacle/` (obstacle comparison and the near-expiry barrier), `Monotonicity/`
(time monotonicity of the boundary), `Comparison/` (the ODE and PDE comparison argument) and
`Speed/` (strict boundary speed and the stock-convexity conclusion). `Models/ModelFree/SVI/`
runs `Parametrisation/`, `Certificate/`, `Durrleman/`, `SigmaZero/`, `Market/`.
The general parabolic toolkit the proofs
use (the maximum principle, the terminal Hopf lemma, the three-point bound, positivity
propagation, convexity from line intervals) lives in `MathFinLib/Probability/Analysis/Parabolic/`.

* `Value/Reward.lean` and `Value/AmericanValue.lean`, with the stopping rules of
  `MathFinLib/Probability/Martingales/StoppingRule.lean`, define the value `americanPutValue` as a
  supremum of expected discounted put payoffs over all stopping times of the filtration bounded by
  the horizon. The stock is geometric Brownian motion with drift `r − q` and volatility `σ`, and
  discounting uses `r`. No exercise grid replaces the supremum.
* `UsualFiltration/UsualBrownianValue.lean` instantiates the value with the constructed Brownian process, the
  completed Gaussian measure and its completed, null-augmented, right-continuous natural
  filtration. `brownianUsualExerciseBoundary` is the `exerciseThreshold` of that value, the
  supremum of the payoff-contact stock prices in `[0,K]` (`Value/ExerciseRegion.lean`).
* `Canonical/Price.lean` and `Canonical/StrictExerciseGeometry.lean` specialise to strike one and
  volatility `√2`. `Regularity/PositiveExerciseBoundary.lean` proves a positive lower bound before
  defining `canonicalLogBoundary`, so the logarithm does not mask a zero threshold.
* `Regularity/LogConvexity.lean` proves `canonicalLogBoundary_convexOn` from the canonical stopping
  price, and `Regularity/BoundaryPhysicalUnits.lean` identifies the physical and canonical
  boundaries from price normalisation and payoff contact.

The result is for the explicitly constructed Brownian space and filtration; it does not quantify
over arbitrary probability-space representations of Black–Scholes.

## Proof sketch

Normalise `x = log(S/K)` and `t = σ²τ/2`, with `k = 2r/σ²`, `h = 2q/σ²` and `α = k − h − 1`. For a
decreasing line `ℓ(t) = d − ct`, construct a solution of the pricing equation
`p̂(x,t) = f(x − ℓ(t)) − eˣ g(x − ℓ(t))`. The two constant-coefficient ODE profiles treat the
constant and exponential parts of the payoff separately, and their initial conditions impose value
matching and smooth fit on the line. A nonnegative forcing term, using `k ≥ h`, makes `p̂` dominate
the payoff below the strike.

Dividing the price difference by the positive profile `f` removes the zero-order term from its
parabolic equation. A Riccati identity gives the initial difference interval-shaped positive
superlevel sets, and a three-point maximum argument preserves that property: at a violating
maximum the three spatial first derivatives vanish, so the drift drops out and the time-derivative
signs contradict one another. A terminal rectangle barrier then excludes a boundary contact
between two times when the canonical boundary lies below the comparison line. This interval property,
the near-expiry estimate and the monotonicity of the boundary give the chord inequality for the
logarithm. A separate no-flat-tail barrier gives strict decrease, and strict convexity of the
exponential gives strict convexity of `B`.

## Analyticity and hypertranscendence

Import `MathFinLib.Models.BlackScholes.American.Hypertranscendence.Boundary.Statement` (namespace
`MathFinLib.BlackScholes.AmericanPut.Hyper`). With only the hypotheses `0 < K`, `0 < r`, `0 ≤ q` and
`0 < σ`, so with no upper bound on the dividend yield,
`brownianUsualExerciseBoundary_hypertranscendental` proves three things about the same boundary
`B(τ) = brownianUsualExerciseBoundary K r q σ τ.toNNReal` as above:

- `0 < B(τ) < K` for `τ > 0`, which puts `B / K` in the domain of the real logarithm;
- `B` and `log (B / K)` are real analytic on `(0, ∞)`;
- for `f = B` or `f = log (B / K)`, every `n`, and every nonzero complex polynomial `P` in `n + 2`
  variables, the function `τ ↦ P(τ, f(τ), f'(τ), …, f⁽ⁿ⁾(τ))` has finitely many zeros on each
  compact subset of `(0, ∞)`.

The third point is the finite-zero form of hypertranscendence. That neither function satisfies an
algebraic differential equation over `ℂ(τ)` on an open interval follows by clearing denominators;
this corollary is not stated separately. The case `q = 0`, `2r = σ²` is the exercise-boundary
assertion of Conjecture 8.2 of [Yan](references.bib) (`YanInverseFirstPassage`). Corpus entry:
`mf-american-put-boundary-hypertranscendental`. Blueprint node:
`thm:american-put-boundary-hypertranscendental`.

The proof combines the canonical stopping price with late-maturity estimates.

- `Stopping/Smoothness/` holds time-increment and temporal Lipschitz estimates for the canonical
  price. `LateMaturity/` holds the long-maturity boundary estimates and the physical rescaling.
- `Hypertranscendence/Foundation/` defines the normalized gap and its rate transform. The
  formal recurrence and differential relations live under `Probability/Analysis/AlgebraicSeries/`.
- `Balance/` turns the stopping problem into an integral identity. `Wall/` applies the generic
  heat-kernel continuation in `Probability/Analysis/Parabolic/MovingBoundary/` to the inverse of
  the deterministic boundary gap, which gives the time at which the boundary reaches a level.
- `Edge/` applies the square-root Tauberian theorem from `Probability/Fourier/Tauberian/`.
  `Packet/` applies the localization in `Probability/Fourier/SpectralPackets/` to the
  successive spectral thresholds. Differentiation multiplies leading coefficients by their
  frequencies, and convolution gives multiplication of the corresponding formal series.
- `Boundary/` combines the arguments. Reduction modulo large primes produces coefficients
  outside every finitely generated field. The obstruction then passes to the physical
  boundary, and analyticity gives finitely many zeros on compact sets.

In the market interpretation, the traded stock reinvests dividends. The put payoff evaluates
the ex-dividend spot by multiplying the traded stock by `exp (-q * t)`. The completed Brownian
measure is a pricing measure for that market, and the market's American price equals the
stopping value. The market boundary therefore satisfies the same theorem. Without dividends,
`americanPrice_market_dividendPutSolution` says that the put in `BlackScholes.market`, at any
physical drift, is priced by the same classical solution.
[`Boundary/MarketStatement.lean`](../MathFinLib/Models/BlackScholes/American/Hypertranscendence/Boundary/MarketStatement.lean)

The first spectral singularity and its large-time expansion have antecedents in
[Hedenmalm's analysis](https://doi.org/10.1016/j.jmaa.2005.03.082). The full proof and formal
development are documented in [Martin's dated research note](https://github.com/robertmartin8/AmericanPutConvexity/blob/5dabcb0a3c4988d05079d1fe40fc4634218ac69e/docs/hypertranscendence.md).
The terminal linear barrier estimate and Hopf derivative estimate share a comparison proof in
`Probability/Analysis/Parabolic/Hopf.lean`.

## Joint price regularity

For normalized rates `k > 0` and `0 ≤ h ≤ k`, `canonicalMarketPrice_contDiffOn_one`
gives joint `C¹` regularity in log spot and time to expiry at every positive maturity,
including the exercise boundary. Spatial smooth fit gives a flat intrinsic premium at
contact. Quadratic bounds on its time increments and comparison with a stationary barrier
give a zero trace for the continuation time derivative. The result is on the canonical
market price through its equality with the stopping value.
[Martin’s pinned Lean proof](https://github.com/robertmartin8/AmericanPutConvexity/blob/5dabcb0a3c4988d05079d1fe40fc4634218ac69e/AmericanPutConvexity/Stopping/ActualPriceC1.lean#L81-L84)

## Late-maturity convexity and complete monotonicity

`physical_strict_recovery` gives a strict chord
inequality for the exercise boundary and its logarithm relative to the strike at times
`τ > physicalDeadline r q σ`. It assumes `K,r,σ > 0` and `q ≥ 0`. The deadline is zero
for `q ≤ r`. For larger yields the secant comparison uses the exponential gap bound and
the perpetual floor. Analyticity excludes equality on any affine segment.
[Martin’s explicit deadline theorem](https://github.com/robertmartin8/AmericanPutConvexity/blob/5dabcb0a3c4988d05079d1fe40fc4634218ac69e/AmericanPutConvexity/Geometry/TailUsual.lean#L53-L63)

In the normalized problem, `realBoundaryGaps_not_completelyMonotoneFrom_lowRate`
subtracts the perpetual boundary and its logarithm from the corresponding stock and log
boundaries. If `0 < k ≤ 1/529` and `0 ≤ h ≤ k`, each gap fails complete monotonicity on
every closed tail starting at `T ≥ 0`. A sequence of finite positive exponential sums
gives the Pick sign required by complete monotonicity. The canonical gap transform violates
that sign at the first sheet. The stock gap adds an analytic correction to the log-gap
transform and has the same obstruction.
[Martin’s low-rate theorem](https://github.com/robertmartin8/AmericanPutConvexity/blob/5dabcb0a3c4988d05079d1fe40fc4634218ac69e/AmericanPutConvexity/Hyper/PickBoundary.lean#L61-L66)

## Scope

The classical boundary-geometry results use `Boundary.DividendPutSolution`. For
`0 ≤ h ≤ k` and `0 < k`, `canonicalPrice_dividendPutSolution` combines the continuous
contract of the stopping value with positive-time analyticity of its log boundary,
as proposed by Robert Martin in the
[port review](https://github.com/formal-applied-math/mathfinlib/issues/796).
`normalizedExistence` gives the canonical zero-dividend witness. The expiry-continuity
condition in the classical contract retains the dividend restriction. The stationary cap
comparison and the hypertranscendence theorem use `0 ≤ h`.

The exercise-boundary calculus (`ExerciseGeometry`) and near-expiry bound (`NearExpiry`)
use the weaker `ContinuousBoundaryPutSolution`. The time increments and their strict positivity (`TimeIncrement`,
`IncrementPositivity`) and the absence of a flat tail (`StrictBoundarySpeed`) are stated on
`MonotonePutSolution`, a `ContinuousBoundaryPutSolution` bundled with its price's monotonicity in
time. That monotonicity is proved by the classical comparison
(`DividendPutSolution.price_monotoneOn`) and, for the stopping value, by the stopping argument
(`canonicalPrice_clamped_monotone_time`). The identification theorem in
`Stopping/Classical/ClassicalBridge.lean` states what is needed to transfer a curvature result from another classical price to the
Brownian stopping value. The hypertranscendence theorem follows the stopping construction
directly.

## Verification

`lake build` is the canonical check. The generated axiom audit (`MathFinLib/AxiomAuditGen.lean`) and
`MathFinLib/AxiomAudit.lean` pin the axioms of `brownianUsualLogBoundary_convexOn`,
`brownianUsualStockBoundary_strictConvexOn`, `aeAmericanPutValue_eq` and
`aeExerciseThreshold_eq` to `[propext, Classical.choice, Quot.sound]`. Some BrownianMotion modules
carry `sorry` warnings; none is a dependency of these four theorems. This is an axiom audit, not a
kernel replay of the full closure. The generated audit also pins
`brownianUsualExerciseBoundary_hypertranscendental` to the same three axioms; no `sorry`,
`native_decide` or raised `maxHeartbeats` occurs in the modules it depends on. The three corpus
entries are tracked by the verification ledger.

## Provenance

Ported from Robert Martin's
[AmericanPutConvexity](https://github.com/robertmartin8/AmericanPutConvexity), Apache-2.0, with the
manuscript *Log-convexity of the exercise boundary of an American put option*; the modules carry
Martin's name in their headers. The author reports that the proof and formalization were substantially
AI-assisted (ChatGPT-6 Pro (Astra) for the proof, Fable 5.1 for checking, gpt-6-astra-high in
Codex for the Lean). Those reports are provenance, not independent review or verification
evidence. See [`sources.md`](sources.md).

The analyticity and hypertranscendence modules are ported from the same repository at commit
`5dabcb0`, with the manuscript *Hypertranscendence of the American put exercise boundary*
(`MartinAmericanPutHypertranscendence`). The proof and the original formalization were also
substantially AI-assisted, by 6.3 Astra and Fable 5.2. The port to this library's toolchain,
which covered API renames, Mathlib drift, documentation and pruning to what the headline uses, was
done with Claude (Anthropic).
