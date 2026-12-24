/-
Copyright (c) 2026 Granville Gu, Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu, axknxla, Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.FiniteMeasureCauchySchwarz
public import MathFinLib.Probability.Brownian.SDE.HolderSolution

/-!
# The square-root diffusion

`dV = κ (θ - V) dt + √V ∑ⱼ βⱼ dBʲ`, the process of Feller that Cox, Ingersoll and Ross use for the
short rate and Heston for the variance. With one Brownian motion and `β = ξ` it is
`dV = κ (θ - V) dt + ξ √V dB`; with several, only `∑ⱼ βⱼ²` enters the law of `V`, and the vector `β`
records how `V` is correlated with other processes driven by the same family. In the Heston model
`β = (ξ, 0)`.

The square root is not Lipschitz at zero, but `(√x - √y)² ≤ |x - y|`, so the equation is one of
those of `HolderSolution.lean`: from every start that is known at time zero there is exactly one
solution on `[0, ∞)`. It is nonnegative when `κ θ ≥ 0` and the start is. The Feller condition
`2 κ θ ≥ ∑ⱼ βⱼ²`, under which `V` does not reach zero, is not needed for any of this.

## Main definitions

* `IsSquareRootDiffusion hB κ θ β T y V`: `V` solves the equation on `[0, T]` from the start `y`.

## Main results

* `sq_sqrt_sub_sqrt_le`: `(√x - √y)² ≤ |x - y|` for all real `x` and `y`.
* `exists_isSquareRootDiffusion`: one process that solves the equation on every `[0, T]`.
* `IsSquareRootDiffusion.ae_forall_eq`: two solutions from one start agree.
* `IsSquareRootDiffusion.ae_forall_nonneg`: the solution is nonnegative.
* `IsSquareRootDiffusion.integrable_driftPath`: the integral of the solution over time has a finite
  mean, for a square-integrable start.

## References

* [J. C. Cox, J. E. Ingersoll and S. A. Ross, *A theory of the term structure of interest
  rates*][CoxIngersollRoss1985]
* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Proposition 5.2.13

## Tags

square-root diffusion, CIR process, Feller diffusion, Cox–Ingersoll–Ross, Heston variance,
strong solution, pathwise uniqueness, MSC 60H10, MSC 60J60
-/

@[expose] public section

noncomputable section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set
open MathFinLib.AdaptedDrift MathFinLib.FilteredIto
open MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal

/-! ### The coefficients -/

/-- **The modulus of continuity of the square root**: `(√x - √y)² ≤ |x - y|`. -/
theorem sq_sqrt_sub_sqrt_le (x y : ℝ) : (√x - √y) ^ 2 ≤ |x - y| := by
  have h1 : |√x - √y| ≤ |√x + √y| :=
    (abs_le.2 ⟨by linarith [Real.sqrt_nonneg x], by linarith [Real.sqrt_nonneg y]⟩).trans
      (le_abs_self _)
  calc (√x - √y) ^ 2 = |√x - √y| * |√x - √y| := by rw [← sq, sq_abs]
    _ ≤ |√x + √y| * |√x - √y| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = |max x 0 - max y 0| := by
      rw [← abs_mul, ← sq_sub_sq, Real.sq_sqrt', Real.sq_sqrt']
    _ ≤ |x - y| := abs_max_sub_max_le_abs x y 0

variable {J : Type*} [Fintype J]

/-- The coefficients of the square-root diffusion are Lipschitz and Hölder. -/
theorem holderCoeff_squareRoot (κ θ : ℝ) (β : J → ℝ) (T : ℝ≥0) :
    HolderCoeff (fun _ v ↦ κ * (θ - v)) (fun _ v j ↦ β j * √v) T (‖κ‖₊ + ‖κ * θ‖₊)
      (∑ j, ‖β j‖₊ ^ 2) where
  measurable_drift := measurable_const.mul (measurable_const.sub measurable_snd)
  measurable_diffusion := measurable_pi_iff.2 fun j ↦ measurable_snd.sqrt.const_mul (β j)
  lipschitz_drift _ _ := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, show κ * (θ - x) - κ * (θ - y) = -κ * (x - y) by ring, abs_mul,
      abs_neg, NNReal.coe_add, coe_nnnorm, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (NNReal.coe_nonneg _)) (abs_nonneg _)
  sum_sq_sub_le _ _ x y := by
    have h (j : J) : (β j * √x - β j * √y) ^ 2 = β j ^ 2 * (√x - √y) ^ 2 := by ring
    simp only [h, ← Finset.sum_mul, NNReal.coe_sum, NNReal.coe_pow, coe_nnnorm, Real.norm_eq_abs,
      sq_abs]
    exact mul_le_mul_of_nonneg_left (sq_sqrt_sub_sqrt_le x y)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  abs_drift_zero_le _ _ := by
    rw [sub_zero, NNReal.coe_add, coe_nnnorm, coe_nnnorm, Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_add_of_nonneg_left (abs_nonneg _)
  sum_sq_zero_le _ _ := by
    simp only [Real.sqrt_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    exact NNReal.coe_nonneg _

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {κ θ : ℝ} {β : J → ℝ} {T : ℝ≥0}
  {y : Ω → ℝ} {V : ℝ≥0 → Ω → ℝ}

/-! ### The process -/

/-- **`V` is a square-root diffusion on `[0, T]`** with speed `κ`, level `θ` and volatility vector
`β`: it solves `dV = κ (θ - V) dt + √V ∑ⱼ βⱼ dBʲ`, `V₀ = y`, for the Brownian family `B`. -/
def IsSquareRootDiffusion (hB : IsBrownianFamily B ℱ μ) (κ θ : ℝ) (β : J → ℝ) (T : ℝ≥0)
    (y : Ω → ℝ) (V : ℝ≥0 → Ω → ℝ) : Prop :=
  IsSDESolution hB (fun _ v _ ↦ κ * (θ - v ())) (fun _ v _ j ↦ β j * √(v ())) T (fun ω _ ↦ y ω)
    fun t ω _ ↦ V t ω

/-- **Existence.** On a filtration that contains the null sets at time zero, from every start that
is known at time zero, there is one process that solves the equation on every `[0, T]`. -/
theorem exists_isSquareRootDiffusion (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (κ θ : ℝ) (β : J → ℝ) (hy : Measurable[ℱ 0] y) :
    ∃ V, ∀ T, IsSquareRootDiffusion hB κ θ β T y V := by
  have hc : IsHolderCoeff (fun _ v ↦ κ * (θ - v)) fun _ v j ↦ β j * √v := fun T ↦
    ⟨_, _, holderCoeff_squareRoot κ θ β T⟩
  have hy' : Measurable[ℱ 0] fun ω (_ : Unit) ↦ y ω := by
    let : MeasurableSpace Ω := ℱ 0
    exact Measurable.of_eval fun _ ↦ hy
  obtain ⟨X, hX, hXy, -⟩ := hc.exists_unique_solvesSDE h0 hB hBc hy'
  exact ⟨fun t ω ↦ X ω t (), (forall_isSDESolution_iff hBc).2 ⟨hX, hXy⟩⟩

namespace IsSquareRootDiffusion

variable {hB : IsBrownianFamily B ℱ μ}

theorem adapted (h : IsSquareRootDiffusion hB κ θ β T y V) : StronglyAdapted ℱ V := fun t ↦
  ((measurable_pi_apply ()).comp (IsSDESolution.adapted h t).measurable).stronglyMeasurable

theorem continuous (h : IsSquareRootDiffusion hB κ θ β T y V) (ω : Ω) : Continuous fun t ↦ V t ω :=
  (continuous_apply ()).comp (IsSDESolution.continuous h ω)

theorem isStronglyPredictable (h : IsSquareRootDiffusion hB κ θ β T y V) :
    IsStronglyPredictable ℱ V :=
  h.adapted.isStronglyPredictable_of_leftContinuous fun ω _ ↦ (h.continuous ω).continuousWithinAt

/-- The solution is integrable over bounded intervals of time, on every path. -/
theorem integrableOn (h : IsSquareRootDiffusion hB κ θ β T y V) (t : ℝ≥0) (ω : Ω) :
    IntegrableOn (fun s ↦ V s ω) (Ioc 0 t) timeMeasure :=
  ((h.continuous ω).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- The solution starts from `y`, almost surely. -/
theorem zero_ae (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T y V) : V 0 =ᵐ[μ] y :=
  (IsSDESolution.zero_ae hBc h).mono fun _ h1 ↦ congrFun h1 ()

/-- A solution on `[0, T]` is one on each shorter interval. -/
theorem mono_horizon (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T y V) {t : ℝ≥0} (ht : t ≤ T) :
    IsSquareRootDiffusion hB κ θ β t y V :=
  IsSDESolution.mono_horizon hBc h ht

/-- `dV = κ (θ - V) dt + ∑ⱼ βⱼ √V dBʲ`. -/
theorem hasItoDifferential (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T y V) :
    HasItoDifferential hB T V (fun s ω ↦ κ * (θ - V s ω)) fun j s ω ↦ β j * √(V s ω) :=
  IsSDESolution.hasItoDifferential hBc (holderCoeff_squareRoot κ θ β T).measurable_drift_unit h ()

/-- **Uniqueness**: two solutions from one start agree on `[0, T]`, almost surely. -/
theorem ae_forall_eq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T y V) {y' : Ω → ℝ} {V' : ℝ≥0 → Ω → ℝ}
    (h' : IsSquareRootDiffusion hB κ θ β T y' V') (hy : y =ᵐ[μ] y') :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, V t ω = V' t ω :=
  ((holderCoeff_squareRoot κ θ β T).indistinguishable hBc h h'
    (hy.mono fun _ h1 ↦ funext fun _ ↦ h1)).mono fun _ h1 t ht ↦ congrFun (h1 t ht) ()

/-- **The square-root diffusion is nonnegative** if its start is and `κ θ ≥ 0`. It may reach
zero. -/
theorem ae_forall_nonneg (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T y V) (hκθ : 0 ≤ κ * θ) (hy : ∀ᵐ ω ∂μ, 0 ≤ y ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ V t ω :=
  (holderCoeff_squareRoot κ θ β T).ae_forall_nonneg hBc
    (fun _ _ ↦ by rwa [sub_zero]) (fun _ _ _ ↦ by rw [Real.sqrt_zero, mul_zero]) h hy

/-- The integral `∫₀ᵗ V ds` has a finite mean, for a square-integrable start. -/
theorem integrable_driftPath (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T y V) (hy : MemLp y 2 μ) {t : ℝ≥0} (ht : t ≤ T) :
    Integrable (driftPath V t) μ := by
  have hnorm (r : ℝ) : ‖fun _ : Unit ↦ r‖ₑ = ‖r‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, pi_norm_const]
  have h1 := (holderCoeff_squareRoot κ θ β T).lintegral_runningSup_sq_ne_top hBc h (by
    simpa only [hnorm] using (memLp_two_iff_lintegral hy.aestronglyMeasurable).1 hy)
  refine ⟨((stronglyAdapted_driftPath_of_isStronglyProgressive
    h.isStronglyPredictable.isStronglyProgressive t).mono (ℱ.le t)).aestronglyMeasurable, ?_⟩
  have h2 (ω : Ω) : ‖driftPath V t ω‖ₑ
      ≤ T * (1 + runningSup (fun s (_ : Unit) ↦ V s ω) T ^ 2) := by
    calc ‖driftPath V t ω‖ₑ ≤ ∫⁻ s in Ioc 0 t, ‖V s ω‖ₑ ∂timeMeasure :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ _ in Ioc 0 t, runningSup (fun s (_ : Unit) ↦ V s ω) T ∂timeMeasure :=
          setLIntegral_mono measurable_const fun s hs ↦ (hnorm (V s ω)).symm.trans_le
            (enorm_le_runningSup (fun s (_ : Unit) ↦ V s ω) (hs.2.trans ht))
      _ = t * runningSup (fun s (_ : Unit) ↦ V s ω) T := by
          rw [setLIntegral_const, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
            ENNReal.ofReal_coe_nnreal, mul_comm]
      _ ≤ _ := by
          refine mul_le_mul' (ENNReal.coe_le_coe.2 ht) ?_
          rcases le_total (runningSup (fun s (_ : Unit) ↦ V s ω) T) 1 with h3 | h3
          · exact h3.trans le_self_add
          · exact (le_self_pow₀ h3 two_ne_zero).trans le_add_self
  refine (lintegral_mono h2).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left measurable_const,
    lintegral_const, measure_univ, mul_one]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,
    lt_top_iff_ne_top.2 h1⟩)

/-- The integral `∫₀ᵗ V ds` is known at time `t`. -/
theorem condExp_driftPath (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T y V) (hy : MemLp y 2 μ) {t : ℝ≥0} (ht : t ≤ T) :
    μ[driftPath V t | ℱ t] = driftPath V t :=
  condExp_of_stronglyMeasurable (ℱ.le t) (stronglyAdapted_driftPath_of_isStronglyProgressive
    h.isStronglyPredictable.isStronglyProgressive t) (h.integrable_driftPath hBc hy ht)

end IsSquareRootDiffusion

end MathFinLib
