/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, Raphael Coelho
-/
module

import MathFinLib.Probability.Martingales.DominatedLimit
public import
  MathFinLib.Models.BlackScholes.American.Stopping.Localization.BrownianLocalVerification

/-!
# Bounded martingale limits and stopping-rule approximation

Preserve the conditional expectation identities by dominated convergence on
earlier measurable events. This is the limit step for interior stopping times
approaching first contact; no martingale property is assumed for the limit.

## Main results

* `stoppedCandidate_martingale_of_rule_limit`: for a `DividendPutSolution`, continuous adapted
  paths, `0 ≤ K`, `0 ≤ r`, and stopping rules `θn n` converging almost surely to `θ`, if the
  classical candidate stopped at each `θn n` is a martingale, so is the one stopped at `θ`.

## Tags

bounded martingale limits, dominated convergence, stopping-rule approximation,
conditional expectation, martingale, MSC 60G40, MSC 60G44
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open MeasureTheory ProbabilityTheory Set Filter Boundary
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}

theorem stoppedCandidate_martingale_of_rule_limit {W : ℝ≥0 → Ω → ℝ}
    {k h K r q σ S : ℝ} {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {T : ℝ≥0}
    (hp : DividendPutSolution k h p b) (hadapt : Adapted 𝓕 W)
    (hpaths : ∀ ω, Continuous (fun t => W t ω)) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (θ : StoppingRule 𝓕 T) (θn : ℕ → StoppingRule 𝓕 T)
    (hθ : ∀ᵐ ω ∂P, Tendsto (fun n => (θn n).time ω) atTop (𝓝 (θ.time ω)))
    (hmart : ∀ n, Martingale (fun t ω => classicalCandidate W K r q σ S p T
      (min t ((θn n).time ω)) ω) 𝓕 P) :
    Martingale (fun t ω => classicalCandidate W K r q σ S p T (min t (θ.time ω)) ω) 𝓕 P := by
  have hb : ∀ t ω, ‖classicalCandidate W K r q σ S p T t ω‖ ≤ K :=
    classicalCandidate_norm_le hp.toPutEnvelope W hK hr T
  apply Martingale.of_dominated_limits
    (stoppedClassicalCandidate_stronglyAdapted hp hadapt hpaths θ) hmart
    (fun _ ↦ ⟨fun _ ↦ K, integrable_const K, fun _ ↦ ae_of_all _ fun ω ↦ hb _ ω⟩)
  intro t
  filter_upwards [hθ] with ω hω
  exact ((classicalCandidate_continuous hp.toPutEnvelope hpaths T ω).tendsto
    (min t (θ.time ω))).comp (tendsto_const_nhds.min hω)

end MathFinLib.BlackScholes.AmericanPut.Stopping
