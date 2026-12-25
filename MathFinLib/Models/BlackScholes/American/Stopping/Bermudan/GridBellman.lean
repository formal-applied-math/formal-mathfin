/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Bermudan.GridReindexing
public import MathFinLib.Models.BlackScholes.American.Stopping.Canonical.ContactRule
public import MathFinLib.Probability.Discrete.DiscreteStoppingValue

/-! # Snell envelope (the Bellman recursion) and attained optimality on physical exercise grids

## Main definitions

* `optimalGridRule`: the Snell first-contact rule for the grid rewards, carried back to physical
  grid times.
* `canonicalOptimalGridRule`: the optimal grid rule of the canonical model (strike `1`, rates `k`
  and `h`, volatility `√2`, spot `exp x`, horizon `T`) at grid step `gridStep n`.
* `canonicalOptimalGridTime`: the exercise time of the canonical optimal grid rule.

## Main results

* `gridReward_adapted`, `gridReward_integrable`: for an adapted `W`, the grid reward is adapted
  to `cappedGridFiltration`; for measurable `W` and `0 ≤ K`, `0 ≤ r`, `0 ≤ S` it is integrable.
* `gridValue_eq_integral_snellEnvelope`: for measurable adapted `W`, `0 ≤ K`, `0 ≤ r`,
  `0 ≤ S` and `0 < δ`, the grid American put value is the expected Snell envelope at index `0`.
* `optimalGridRule_attains_value`: under the same hypotheses, the expected put reward at
  `optimalGridRule` equals the grid American put value.
* `canonicalOptimalGridRule_payoffs_tendsto`: for `0 ≤ k`, the expected payoffs of the canonical
  optimal grid rules converge to `canonicalPrice k h x T` as the grid is refined.

## Tags

Snell envelope, Bellman recursion, exercise grid, optimal grid rule, Bermudan American put,
MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
  {W : ℝ≥0 → Ω → ℝ}

theorem gridReward_adapted (ha : Adapted 𝓕 W) (K r q σ S : ℝ) (T δ : ℝ≥0) :
    Adapted (cappedGridFiltration 𝓕 T δ) (gridReward W K r q σ S T δ) := by
  intro i
  have hw := ha (min ((i : ℝ≥0)*δ) T)
  unfold gridReward putRewardAt putReward MathFinLib.gbmValue
  dsimp only
  fun_prop

theorem gridReward_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : Measurable W.uncurry) {K r q σ S : ℝ}
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hS : 0 ≤ S) (T δ : ℝ≥0) (i : ℕ) :
    Integrable (gridReward W K r q σ S T δ i) P :=
  putReward_integrable hW P hK hr hS measurable_const

/-- The Snell first-contact rule for the grid rewards, carried back to physical grid times. -/
noncomputable def optimalGridRule (P : Measure Ω) (ha : Adapted 𝓕 W)
    (K r q σ S : ℝ) (T : ℝ≥0) {δ : ℝ≥0} (hδ : 0 < δ) : StoppingRule 𝓕 T :=
  (snellRule (P := P) (gridReward_adapted ha K r q σ S T δ) ⌈T/δ⌉₊).toPhysicalRule hδ

theorem optimalGridRule_mem_grid (P : Measure Ω) (ha : Adapted 𝓕 W) (K r q σ S : ℝ) (T : ℝ≥0)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    optimalGridRule P ha K r q σ S T hδ ∈ StoppingRule.valuedIn 𝓕 T (exerciseGrid T δ) :=
  StoppingRule.toPhysicalRule_mem_grid _ hδ

variable {P : Measure Ω} [IsProbabilityMeasure P] {K r q σ S : ℝ} {T δ : ℝ≥0}

theorem gridValue_eq_integral_snellEnvelope (hW : Measurable W.uncurry) (ha : Adapted 𝓕 W)
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hS : 0 ≤ S) (hδ : 0 < δ) :
    gridAmericanPutValue P 𝓕 W K r q σ S T δ =
      ∫ ω, snellEnvelope P (cappedGridFiltration 𝓕 T δ) Set.univ
        (gridReward W K r q σ S T δ) ⌈T/δ⌉₊ 0 ω ∂P := by
  rw [gridValue_eq_discreteValue P W K r q σ S hδ]
  exact stoppingValue_eq_integral_snellEnvelope (gridReward_adapted ha K r q σ S T δ)
    (gridReward_integrable hW hK hr hS T δ) _

omit [IsProbabilityMeasure P] in
private theorem integral_toPhysicalRule_eq_gridReward
    (η : StoppingRule (cappedGridFiltration 𝓕 T δ) ⌈T / δ⌉₊) (hδ : 0 < δ) :
    (∫ ω, putReward W K r q σ S (η.toPhysicalRule hδ).time ω ∂P) =
      ∫ ω, gridReward W K r q σ S T δ (η.time ω) ω ∂P := rfl

theorem optimalGridRule_attains_value (hW : Measurable W.uncurry) (ha : Adapted 𝓕 W)
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hS : 0 ≤ S) (hδ : 0 < δ) :
    (∫ ω, putReward W K r q σ S (optimalGridRule P ha K r q σ S T hδ).time ω ∂P) =
      gridAmericanPutValue P 𝓕 W K r q σ S T δ := by
  let ha' := gridReward_adapted ha K r q σ S T δ
  exact (integral_toPhysicalRule_eq_gridReward (P := P) (snellRule (P := P) ha' _) hδ).trans
    ((snellRule_attains_value ha' (gridReward_integrable hW hK hr hS T δ) _).trans
      (gridValue_eq_discreteValue P W K r q σ S hδ).symm)

theorem optimalGridRule_payoffs_tendsto (hW : Measurable W.uncurry) (ha : Adapted 𝓕 W)
    (hpaths : ∀ ω, Continuous (fun t => W t ω))
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hS : 0 ≤ S) :
    Tendsto (fun n => ∫ ω, putReward W K r q σ S
      (optimalGridRule P ha K r q σ S T (gridStep_pos n)).time ω ∂P)
      atTop (𝓝 (americanPutValue P 𝓕 W K r q σ S T)) := by
  have he : (fun n => ∫ ω, putReward W K r q σ S
      (optimalGridRule P ha K r q σ S T (gridStep_pos n)).time ω ∂P) =
      (fun n => gridAmericanPutValue P 𝓕 W K r q σ S T (gridStep n)) :=
    funext (fun n => optimalGridRule_attains_value hW ha hK hr hS (gridStep_pos n))
  rw [he]
  exact gridValue_tendsto_americanValue hW hpaths hK hr hS gridStep_pos gridStep_tendsto_zero

/-- The optimal grid rule of the canonical model (strike `1`, rates `k` and `h`, volatility
`Real.sqrt 2`, spot `Real.exp x`, horizon `T`) at grid step `gridStep n`. -/
noncomputable def canonicalOptimalGridRule (k h x : ℝ) (T : ℝ≥0) (n : ℕ) :
    @StoppingRule (ℝ≥0 → ℝ) (completedMeasurableSpace gaussianLimit) ℝ≥0 _
      brownianUsualFiltration T :=
  @optimalGridRule (ℝ≥0 → ℝ) (completedMeasurableSpace gaussianLimit)
      brownianUsualFiltration brownian
    (completedMeasure gaussianLimit) brownianUsual_adapted 1 k h (Real.sqrt 2) (Real.exp x)
    T (gridStep n) (gridStep_pos n)

/-- The exercise time of the canonical optimal grid rule. -/
noncomputable def canonicalOptimalGridTime (k h x : ℝ) (T : ℝ≥0) (n : ℕ) : (ℝ≥0 → ℝ) → ℝ≥0 :=
  @StoppingRule.time (ℝ≥0 → ℝ) (completedMeasurableSpace gaussianLimit) ℝ≥0 _
    brownianUsualFiltration T (canonicalOptimalGridRule k h x T n)

theorem canonicalOptimalGridRule_payoffs_tendsto {k h : ℝ} (hk : 0 ≤ k) (x : ℝ) (T : ℝ≥0) :
    Tendsto (fun n => ∫ ω, putReward brownian 1 k h (Real.sqrt 2) (Real.exp x)
      (canonicalOptimalGridTime k h x T n) ω ∂completedMeasure gaussianLimit)
      atTop (𝓝 (canonicalPrice k h x (T : ℝ))) := by
  let μ := completedMeasure gaussianLimit
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  have hh := optimalGridRule_payoffs_tendsto (P := μ) (𝓕 := brownianUsualFiltration)
    (K := 1) (r := k) (q := h) (σ := Real.sqrt 2) (S := Real.exp x) (T := T)
    brownian_completed_measurable brownianUsual_adapted continuous_brownian
    (by norm_num) hk (Real.exp_pos x).le
  convert! hh using 1
  simp only [canonicalPrice_eq_brownianUsualAmericanPut, Real.toNNReal_coe,
    brownianUsualAmericanPut]
  rfl

end MathFinLib.BlackScholes.AmericanPut.Stopping
