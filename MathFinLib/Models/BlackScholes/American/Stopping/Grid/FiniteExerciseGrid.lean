/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, axknxla
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Grid.GridSampling
public import MathFinLib.Models.BlackScholes.American.Stopping.Value.MaturityTruncation
public import MathFinLib.Models.BlackScholes.American.Stopping.Grid.SampledRules

/-! # Finite exercise grids within the original continuous-time model

Upward rounding, capped at maturity, preserves stopping-time admissibility. The capped grid
`cappedGridTime T δ` samples the filtration (`cappedGridFiltration`), a rule is read on the sampled
filtration by `StoppingRule.toGridIndexRule` and back in physical time by
`StoppingRule.toPhysicalRule`, and rounding up is the composite of the two: its admissibility is
that of the sampled rule, not a separate argument. No Brownian law, usual-filtration property or
PDE solution is needed here.

## Main definitions

* `cappedGridTime`: the `i`-th grid time `i*δ`, capped at the horizon `T`.
* `exerciseGrid`: the finite set of exercise times `cappedGridTime T δ i` for `i ≤ ⌈T/δ⌉₊`.
* `cappedGridFiltration`: the continuous filtration sampled at the capped grid times.
* `StoppingRule.toGridIndexRule`: a rule read as a rule for `cappedGridFiltration`, indexed by the
  first capped grid time at or after `θ.time ω` and bounded by `⌈T/δ⌉₊`.
* `StoppingRule.toPhysicalRule`: a rule for `cappedGridFiltration` read back in physical time,
  stopping at the capped grid time `cappedGridTime T δ (η.time ω)`.
* `StoppingRule.roundUp`: the rule `θ` rounded up to the next multiple of `δ` and capped at
  maturity: the rule sampled on the capped grid and read back in physical time.

## Main results

* `zero_mem_exerciseGrid`: `0` is an exercise-grid time.
* `maturity_mem_exerciseGrid`: for `0 < δ`, the maturity `T` is an exercise-grid time.
* `StoppingRule.roundUp_mem_grid`, `StoppingRule.le_roundUp`: for `0 < δ`, the rounded-up rule
  takes values in the grid and is never earlier than `θ`.
* `StoppingRule.roundUp_time_tendsto`: for positive meshes `δ n → 0`, the rounded-up time of each
  path tends to `θ.time ω`.
* `integral_roundUp_tendsto`: for bounded rewards which are right-continuous in time, the expected
  reward at the rounded-up rules tends to that at `θ`.

## Tags

exercise grid, Bermudan rule, rounding up, stopping time admissibility, sampled filtration,
MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

/-- The `i`-th grid time `i*δ`, capped at the horizon `T`. -/
def cappedGridTime (T δ : ℝ≥0) (i : ℕ) : ℝ≥0 := min ((i : ℝ≥0)*δ) T

theorem cappedGridTime_mono (T δ : ℝ≥0) : Monotone (cappedGridTime T δ) :=
  (gridTime_mono δ).min monotone_const

theorem cappedGridTime_ceil (T : ℝ≥0) {δ : ℝ≥0} (hδ : 0 < δ) : cappedGridTime T δ ⌈T/δ⌉₊ = T :=
  min_eq_right ((div_le_iff₀ hδ).mp (Nat.le_ceil (T/δ)))

/-- The finite set of exercise times `cappedGridTime T δ i = min ((i : ℝ≥0)*δ) T` for
`i ≤ ⌈T/δ⌉₊`. -/
noncomputable def exerciseGrid (T δ : ℝ≥0) : Finset ℝ≥0 :=
  (Finset.range (⌈T/δ⌉₊+1)).image (cappedGridTime T δ)

theorem zero_mem_exerciseGrid (T δ : ℝ≥0) : 0 ∈ exerciseGrid T δ :=
  Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _),by simp [cappedGridTime]⟩

theorem maturity_mem_exerciseGrid (T : ℝ≥0) {δ : ℝ≥0} (hδ : 0 < δ) :
    T ∈ exerciseGrid T δ :=
  Finset.mem_image.mpr ⟨⌈T/δ⌉₊,Finset.mem_range.mpr (Nat.lt_succ_self _),cappedGridTime_ceil T hδ⟩

variable {Ω : Type*} [MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {T δ : ℝ≥0}

/-- The continuous filtration sampled at the capped grid times `min (i*δ) T`: the sampled
filtration `ContinuousMarket.sampledFiltration` along `cappedGridTime T δ`. -/
def cappedGridFiltration (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (T δ : ℝ≥0) :
    Filtration ℕ ‹MeasurableSpace Ω› :=
  ContinuousMarket.sampledFiltration 𝓕 (cappedGridTime_mono T δ)

/-- A rule read as a rule for `cappedGridFiltration`, indexed by `gridIndex θ δ` and bounded by
`⌈T/δ⌉₊`: the first capped grid time at or after `θ.time ω`. -/
noncomputable def _root_.MathFinLib.StoppingRule.toGridIndexRule (θ : StoppingRule 𝓕 T)
    (hδ : 0 < δ) :
    StoppingRule (cappedGridFiltration 𝓕 T δ) ⌈T/δ⌉₊ where
  time := gridIndex θ δ
  stopping := isStoppingTime_sampledFiltration (cappedGridTime_mono T δ) θ (i := gridIndex θ δ)
    fun ω n ↦ by
    rw [gridIndex_le_iff θ hδ, cappedGridTime, le_min_iff, and_iff_left (θ.le_horizon ω)]
  le_horizon := gridIndex_bounded θ

/-- A rule for `cappedGridFiltration` read back in physical time, stopping at the capped grid
time `cappedGridTime T δ (η.time ω)`: `StoppingRule.toSampledRule` along the capped grid, which
ends at the horizon `T`. -/
noncomputable def _root_.MathFinLib.StoppingRule.toPhysicalRule
    (η : StoppingRule (cappedGridFiltration 𝓕 T δ) ⌈T / δ⌉₊) (hδ : 0 < δ) : StoppingRule 𝓕 T :=
  η.toSampledRule.extend (cappedGridTime_ceil T hδ).le

theorem _root_.MathFinLib.StoppingRule.toPhysicalRule_mem_grid
    (η : StoppingRule (cappedGridFiltration 𝓕 T δ) ⌈T / δ⌉₊) (hδ : 0 < δ) :
    η.toPhysicalRule hδ ∈ StoppingRule.valuedIn 𝓕 T (exerciseGrid T δ) := fun ω ↦
  Finset.mem_image.mpr ⟨η.time ω,Finset.mem_range.mpr (Nat.lt_succ_of_le (η.le_horizon ω)),rfl⟩

/-- The rule `θ` rounded up to the next multiple of `δ` and capped at maturity, exercising at
`min ((⌈θ.time ω/δ⌉₊ : ℝ≥0)*δ) T`: the rule sampled on the capped grid and read back in physical
time. -/
noncomputable def _root_.MathFinLib.StoppingRule.roundUp (θ : StoppingRule 𝓕 T)
    (hδ : 0 < δ) : StoppingRule 𝓕 T :=
  (θ.toGridIndexRule hδ).toPhysicalRule hδ

theorem _root_.MathFinLib.StoppingRule.roundUp_time (θ : StoppingRule 𝓕 T) (hδ : 0 < δ) (ω : Ω) :
    (θ.roundUp hδ).time ω = min ((gridIndex θ δ ω : ℝ≥0)*δ) T := rfl

theorem _root_.MathFinLib.StoppingRule.le_roundUp (θ : StoppingRule 𝓕 T) (hδ : 0 < δ) (ω : Ω) :
    θ.time ω ≤ (θ.roundUp hδ).time ω :=
  le_min ((div_le_iff₀ hδ).mp (Nat.le_ceil (θ.time ω/δ))) (θ.le_horizon ω)

theorem _root_.MathFinLib.StoppingRule.roundUp_mem_grid (θ : StoppingRule 𝓕 T) (hδ : 0 < δ)
    (ω : Ω) :
    (θ.roundUp hδ).time ω ∈ exerciseGrid T δ :=
  ((θ.toGridIndexRule hδ).toPhysicalRule_mem_grid hδ) ω

theorem gridStep_tendsto_zero : Tendsto gridStep atTop (𝓝 0) := by
  apply NNReal.tendsto_coe.mp
  simpa only [gridStep,NNReal.coe_inv,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one,
    NNReal.coe_zero,Function.comp_def] using
    (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))

theorem _root_.MathFinLib.StoppingRule.roundUp_time_tendsto (θ : StoppingRule 𝓕 T)
    {δ : ℕ → ℝ≥0} (hδ : ∀ n, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0)) (ω : Ω) :
    Tendsto (fun n => (θ.roundUp (hδ n)).time ω) atTop (𝓝 (θ.time ω)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => θ.time ω+δ n) atTop (𝓝 (θ.time ω)) by
      simpa only [add_zero] using tendsto_const_nhds.add hlim)
    (fun n => θ.le_roundUp (hδ n) ω)
  intro n
  have hceil := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (show (0 : ℝ≥0) ≤ θ.time ω/δ n from zero_le)).le
    (show (0 : ℝ≥0) ≤ δ n from zero_le)
  rw [add_mul,div_mul_cancel₀ _ (hδ n).ne',one_mul] at hceil
  exact (min_le_left _ _).trans hceil

/-- **Rounding a stopping rule up to a fine grid costs little.** Let the rewards `Z t`, `t ≤ T`, be
measurable and bounded by `C`, and let `t ↦ Z t ω` be right-continuous on `[0, T]` for almost every
`ω`. For positive meshes `δ n → 0` the expected reward of the rounded-up rules converges to that of
the rule. -/
theorem integral_roundUp_tendsto {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ} {C : ℝ}
    (hZ : ∀ t ≤ T, Measurable (Z t)) (hC : ∀ t ≤ T, ∀ ω, |Z t ω| ≤ C)
    (hpath : ∀ᵐ ω ∂P, ∀ t ≤ T, ContinuousWithinAt (fun s ↦ Z s ω) (Icc t T) t)
    (θ : StoppingRule 𝓕 T) {δ : ℕ → ℝ≥0} (hδ : ∀ n, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, Z ((θ.roundUp (hδ n)).time ω) ω ∂P) atTop
      (𝓝 (∫ ω, Z (θ.time ω) ω ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C) (fun n ↦ ?_) (integrable_const C)
    (fun n ↦ ae_of_all _ fun ω ↦
      (Real.norm_eq_abs _).trans_le (hC _ ((θ.roundUp (hδ n)).le_horizon ω) _)) ?_
  · have hm : Measurable fun p : ℕ × Ω ↦ Z (cappedGridTime T (δ n) p.1) p.2 :=
      measurable_from_prod_countable_right fun i ↦
        show Measurable (Z (cappedGridTime T (δ n) i)) from hZ _ (min_le_right _ _)
    exact (hm.comp ((θ.toGridIndexRule (hδ n)).measurable_time.prodMk
      measurable_id)).aestronglyMeasurable
  · filter_upwards [hpath] with ω hω
    exact (hω _ (θ.le_horizon ω)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨θ.roundUp_time_tendsto hδ hlim ω, Eventually.of_forall fun n ↦
        ⟨θ.le_roundUp (hδ n) ω, (θ.roundUp (hδ n)).le_horizon ω⟩⟩)

end MathFinLib.BlackScholes.AmericanPut.Stopping
