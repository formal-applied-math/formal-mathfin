/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, axknxla
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Grid.FiniteExerciseGrid
public import MathFinLib.Models.BlackScholes.American.Stopping.Canonical.Price

/-! # Finite exercise-grid values converge to the canonical American supremum

Only exercise opportunities are discretized; the underlying stochastic process
and filtration are unchanged. No optimal-rule or dynamic-programming premise
is needed for this approximation theorem.

## Main definitions

* `gridAmericanPutValue`: the supremum of the expected discounted put reward over the rules that
  exercise only on the grid `exerciseGrid T δ`.
* `canonicalGridPrice`: the finite-grid counterpart of `canonicalPrice`, taken on the completed
  usual Brownian filtration at strike `1`, rate `k` and dividend `h`.

## Main results

* `gridValue_le_value`, `expectedReward_le_gridValue`, `gridValue_nonneg`: for measurable `W`,
  `0 ≤ K`, `0 ≤ r`, `0 ≤ S`, the grid value is at most `americanPutValue`, at least the expected
  reward of every grid rule, and nonnegative.
* `payoff_le_gridValue`, `european_expectation_le_gridValue`: the grid value is at least the
  immediate payoff (if `W 0 = 0` almost surely) and, for `0 < δ`, the European expectation.
* `tendsto_stoppingValue_exerciseGrid`: for bounded rewards which are right-continuous in time and
  positive meshes `δ n → 0`, the values of stopping on the grids tend to the value of stopping at
  any time.
* `gridValue_tendsto_americanValue`: for measurable `W` with continuous paths, the grid values at
  positive meshes `δ n → 0` tend to `americanPutValue`.
* `americanValue_eq_sup_gridValues`: under the same hypotheses, `americanPutValue` is the
  supremum of the grid values at the meshes `gridStep n`.
* `canonicalGridPrice_tendsto`: for `0 ≤ k`, `canonicalGridPrice k h x t n` tends to
  `canonicalPrice k h x t`.

## Tags

Bermudan approximation, exercise grid, American put, discretization, stopping value limit,
MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The rule that exercises immediately, at time `0`, is a grid rule. -/
theorem zero_mem_valuedIn_exerciseGrid (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (T δ : ℝ≥0) :
    StoppingRule.zero 𝓕 T ∈ StoppingRule.valuedIn 𝓕 T (exerciseGrid T δ) :=
  fun _ => zero_mem_exerciseGrid T δ

/-- The rule that always waits until maturity `T` is a grid rule once `0 < δ`. -/
theorem maturity_mem_valuedIn_exerciseGrid (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (T : ℝ≥0)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    StoppingRule.constant 𝓕 T T le_rfl ∈ StoppingRule.valuedIn 𝓕 T (exerciseGrid T δ) :=
  fun _ => maturity_mem_exerciseGrid T hδ

/-- The supremum of the expected discounted put reward over rules that exercise only on the
grid `exerciseGrid T δ`: `stoppingValue` over `StoppingRule.valuedIn 𝓕 T (exerciseGrid T δ)`. -/
noncomputable def gridAmericanPutValue (P : Measure Ω) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (W : ℝ≥0 → Ω → ℝ) (K r q σ S : ℝ) (T δ : ℝ≥0) : ℝ :=
  stoppingValue P 𝓕 (putRewardAt W K r q σ S) T (StoppingRule.valuedIn 𝓕 T (exerciseGrid T δ))

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {W : ℝ≥0 → Ω → ℝ}
  {K r q σ S : ℝ} {T δ : ℝ≥0}

theorem gridValue_le_value (hW : Measurable W.uncurry)
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hS : 0 ≤ S) :
    gridAmericanPutValue P 𝓕 W K r q σ S T δ ≤ americanPutValue P 𝓕 W K r q σ S T :=
  stoppingValue_le ⟨_,zero_mem_valuedIn_exerciseGrid 𝓕 T δ⟩
    fun θ _ ↦ expectedReward_le_value hW hK hr hS θ

theorem expectedReward_le_gridValue (hW : Measurable W.uncurry)
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hS : 0 ≤ S) (θ : StoppingRule 𝓕 T)
    (hθ : θ ∈ StoppingRule.valuedIn 𝓕 T (exerciseGrid T δ)) :
    (∫ ω, putReward W K r q σ S θ.time ω ∂P) ≤ gridAmericanPutValue P 𝓕 W K r q σ S T δ :=
  integral_le_stoppingValue (Z := putRewardAt W K r q σ S)
    (fun η _ ↦ expectedReward_le_strike hW hK hr hS η) hθ

theorem gridValue_nonneg (hW : Measurable W.uncurry)
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hS : 0 ≤ S) :
    0 ≤ gridAmericanPutValue P 𝓕 W K r q σ S T δ :=
  (integral_nonneg (putReward_nonneg W K r q σ S _)).trans
    (expectedReward_le_gridValue hW hK hr hS _ (zero_mem_valuedIn_exerciseGrid 𝓕 T δ))

theorem payoff_le_gridValue (hW : Measurable W.uncurry)
    (hzero : ∀ᵐ ω ∂P, W 0 ω = 0) (hK : 0 ≤ K) (hr : 0 ≤ r) (hS : 0 ≤ S) :
    max (K-S) 0 ≤ gridAmericanPutValue P 𝓕 W K r q σ S T δ := by
  rw [← expectedReward_zero (𝓕 := 𝓕) (T := T) hzero]
  exact expectedReward_le_gridValue hW hK hr hS _ (zero_mem_valuedIn_exerciseGrid 𝓕 T δ)

theorem european_expectation_le_gridValue (hW : Measurable W.uncurry)
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hS : 0 ≤ S) (hδ : 0 < δ) :
    (∫ ω, putReward W K r q σ S (fun _ => T) ω ∂P) ≤ gridAmericanPutValue P 𝓕 W K r q σ S T δ :=
  expectedReward_le_gridValue hW hK hr hS _ (maturity_mem_valuedIn_exerciseGrid 𝓕 T hδ)

/-- **The Bermudan values converge to the American value.** Let the rewards `Z t`, `t ≤ T`, be
measurable and bounded by `C`, and let `t ↦ Z t ω` be right-continuous on `[0, T]` for almost every
`ω`. For positive meshes `δ n → 0` the value over the rules that stop on the grid
`exerciseGrid T (δ n)` converges to the value over all rules bounded by `T`. -/
theorem tendsto_stoppingValue_exerciseGrid {Z : ℝ≥0 → Ω → ℝ} {C : ℝ}
    (hZ : ∀ t ≤ T, Measurable (Z t)) (hC : ∀ t ≤ T, ∀ ω, |Z t ω| ≤ C)
    (hpath : ∀ᵐ ω ∂P, ∀ t ≤ T, ContinuousWithinAt (fun s ↦ Z s ω) (Icc t T) t)
    {δ : ℕ → ℝ≥0} (hδ : ∀ n, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦ stoppingValue P 𝓕 Z T (StoppingRule.valuedIn 𝓕 T (exerciseGrid T (δ n)))) atTop
      (𝓝 (stoppingValue P 𝓕 Z T)) := by
  have hbd (θ : StoppingRule 𝓕 T) : ∫ ω, Z (θ.time ω) ω ∂P ≤ C := by
    refine (Real.le_norm_self _).trans ((norm_integral_le_of_norm_le_const (C := C)
      (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hC _ (θ.le_horizon ω) _))).trans_eq ?_)
    simp
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ Eventually.of_forall fun n ↦ ?_⟩
  · obtain ⟨θ, -, hθ⟩ := exists_lt_of_lt_stoppingValue ha univ_nonempty
    filter_upwards [(integral_roundUp_tendsto hZ hC hpath θ hδ hlim).eventually_const_lt hθ]
      with n hn
    exact hn.trans_le (integral_le_stoppingValue (fun η _ ↦ hbd η) (θ.roundUp_mem_grid (hδ n)))
  · exact (stoppingValue_le ⟨_, zero_mem_valuedIn_exerciseGrid 𝓕 T (δ n)⟩ fun η _ ↦
      integral_le_stoppingValue (fun θ _ ↦ hbd θ) (mem_univ η)).trans_lt hb

/-- **The grid values of the put converge to the American put value**, for all positive meshes
`δ n → 0`. -/
theorem gridValue_tendsto_americanValue (hW : Measurable W.uncurry)
    (hpaths : ∀ ω, Continuous (fun t => W t ω))
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hS : 0 ≤ S)
    {δ : ℕ → ℝ≥0} (hδ : ∀ n, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => gridAmericanPutValue P 𝓕 W K r q σ S T (δ n)) atTop
      (𝓝 (americanPutValue P 𝓕 W K r q σ S T)) :=
  tendsto_stoppingValue_exerciseGrid (C := K)
    (fun _ _ ↦ putReward_measurable hW K r q σ S measurable_const)
    (fun _ _ ω ↦ (abs_of_nonneg (putReward_nonneg W K r q σ S _ ω)).trans_le
      (putReward_le_strike W hK hr hS _ ω))
    (Eventually.of_forall fun ω _ _ ↦
      (putReward_time_continuous hpaths K r q σ S ω).continuousWithinAt) hδ hlim

/-- The limiting value is also the supremum of these genuine finite-grid values.
The sequence need not be monotone, since meshes `1/(n+1)` are not nested. -/
theorem americanValue_eq_sup_gridValues (hW : Measurable W.uncurry)
    (hpaths : ∀ ω, Continuous (fun t => W t ω))
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hS : 0 ≤ S) :
    americanPutValue P 𝓕 W K r q σ S T =
      sSup (range (fun n => gridAmericanPutValue P 𝓕 W K r q σ S T (gridStep n))) := by
  have hb : BddAbove (range (fun n => gridAmericanPutValue P 𝓕 W K r q σ S T (gridStep n))) := by
    refine ⟨americanPutValue P 𝓕 W K r q σ S T,?_⟩
    rintro _ ⟨n,rfl⟩
    exact gridValue_le_value hW hK hr hS
  apply le_antisymm
  · exact le_of_tendsto (gridValue_tendsto_americanValue hW hpaths hK hr hS gridStep_pos
      gridStep_tendsto_zero)
      (Eventually.of_forall (fun n => le_csSup hb ⟨n,rfl⟩))
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨n,rfl⟩
    exact gridValue_le_value hW hK hr hS

/-- The finite-grid counterpart of `canonicalPrice`: `gridAmericanPutValue` on the completed
usual Brownian filtration at strike `1`, rate `k`, dividend `h`, volatility `Real.sqrt 2`,
spot `Real.exp x`, horizon `t.toNNReal` and mesh `gridStep n`. -/
noncomputable def canonicalGridPrice (k h x t : ℝ) (n : ℕ) : ℝ :=
  @gridAmericanPutValue (ℝ≥0 → ℝ) (completedMeasurableSpace gaussianLimit)
    (completedMeasure gaussianLimit) brownianUsualFiltration brownian
    1 k h (Real.sqrt 2) (Real.exp x) t.toNNReal (gridStep n)

theorem canonicalGridPrice_tendsto {k h : ℝ} (hk : 0 ≤ k) (x t : ℝ) :
    Tendsto (canonicalGridPrice k h x t) atTop (𝓝 (canonicalPrice k h x t)) := by
  rw [canonicalPrice_eq_brownianUsualAmericanPut]
  let μ := completedMeasure gaussianLimit
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  exact gridValue_tendsto_americanValue (P := μ) (𝓕 := brownianUsualFiltration)
    brownian_completed_measurable continuous_brownian (by norm_num) hk (Real.exp_pos x).le
    gridStep_pos gridStep_tendsto_zero

end MathFinLib.BlackScholes.AmericanPut.Stopping
