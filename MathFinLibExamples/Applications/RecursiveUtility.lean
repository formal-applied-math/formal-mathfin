/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A consumption plan valued with recursive utility

An investor discounts the utility to come at `10 %` a year while it is positive and at `5 %` when it
is negative: the aggregator is `f(c, v) = c − v/20 − max(v, 0)/20`. It is not time-additive expected
utility, since the discount rate depends on the value. What is the plan "consume `1` a year for ten
years" worth? Its utility process is `V_t = 10 (1 − e^{(t − 10)/10})`, so today it is worth between
`6.32` and `6.33`. A plan which consumes at least `1` at all times is worth at least as much, also
when it depends on news: this is comparison for the backward equation.

## Main results

* `constant_plan`: `V_t = 10 (1 − e^{(t − 10)/10})` is a utility process of the constant plan.
* `value_today`: `V_0` lies between `6.32` and `6.33`.
* `more_consumption_is_better`: on a filtration with the predictable representation property, a plan
  consuming at least `1` has at least this utility.

## References

* [D. Duffie and L. G. Epstein, *Stochastic Differential Utility*][DuffieEpstein1992]

## Tags

stochastic differential utility, recursive utility, consumption, discounting, MSC 91B16, JEL D81
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set MathFinLib MathFinLib.FilteredIto
open MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc
  setIntegral_timeMeasure_Ioc_eq_intervalIntegral integrableOn_Ioc_of_continuousOn)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.FilteredIto.CommonPredictable (timeMeasureT)
open scoped NNReal ENNReal

namespace MathFinLib.Examples.RecursiveUtility

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The aggregator: consumption less discounting at `5 %`, and at `10 %` for a positive value. -/
noncomputable def plan (c v : ℝ) : ℝ := c - v / 20 - max v 0 / 20

/-- The utility process of one unit of consumption a year until year ten. -/
noncomputable def util (t : ℝ≥0) : ℝ := 10 * (1 - Real.exp (((t : ℝ) - 10) / 10))

private lemma continuous_util : Continuous util := by
  unfold util
  fun_prop

private lemma lipschitz_plan (c : ℝ) : LipschitzWith (1 / 10) (plan c) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h := abs_max_sub_max_le_abs x y 0
  rw [abs_le] at h
  have h1 := neg_abs_le (x - y)
  have h2 := le_abs_self (x - y)
  simp only [Real.dist_eq, plan]
  push_cast
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- **The utility of the constant plan.** `V_t = 10 (1 − e^{(t − 10)/10})` solves the recursion with
consumption `1` and nothing left at year ten, on any probability space and filtration. -/
theorem constant_plan (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsStochasticDifferentialUtility ℱ μ 10 plan (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ 0)
      (fun t _ ↦ util t) where
  adapted _ := stronglyMeasurable_const
  continuous _ := continuous_util
  lintegral_sq_ne_top := by
    change ∫⁻ _ : Ω, ∫⁻ t in Ioc (0 : ℝ≥0) 10, ‖util t‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞
    rw [lintegral_const, measure_univ, mul_one]
    have h : IntegrableOn (fun t ↦ util t ^ 2) (Ioc 0 10) timeMeasure :=
      integrableOn_Ioc_of_continuousOn (continuous_util.pow 2).continuousOn
    have h1 := h.2
    simp only [HasFiniteIntegral, eNorm_pow] at h1
    exact h1.ne
  integrable_terminal := integrable_const 0
  integrable_aggregator := by
    have hc : Continuous fun t ↦ plan 1 (util t) := by
      have := continuous_util
      unfold plan
      fun_prop
    have h : Integrable (fun t ↦ plan 1 (util t)) (timeMeasureT 10) := by
      unfold timeMeasureT
      exact integrableOn_Ioc_of_continuousOn hc.continuousOn
    exact h.comp_fst μ
  recursion t ht := by
    have h1 : ∀ s ∈ Ioc t 10, plan 1 (util s) = Real.exp (((s : ℝ) - 10) / 10) := by
      intro s hs
      have hs10 : (s : ℝ) ≤ 10 := by exact_mod_cast hs.2
      have he : Real.exp (((s : ℝ) - 10) / 10) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h0 : 0 ≤ util s := by
        unfold util
        linarith
      unfold plan
      rw [max_eq_left h0]
      unfold util
      ring
    have hF (x : ℝ) : HasDerivAt (fun y ↦ 10 * Real.exp ((y - 10) / 10))
        (Real.exp ((x - 10) / 10)) x := by
      have h := (((hasDerivAt_id x).sub_const 10).div_const 10).exp.const_mul 10
      refine h.congr_deriv ?_
      simp only [id_eq]
      ring
    have hint : ∫ s in Ioc t 10, plan 1 (util s) ∂timeMeasure = util t := by
      rw [setIntegral_congr_fun measurableSet_Ioc h1,
        setIntegral_timeMeasure_Ioc_eq_intervalIntegral ht fun x ↦ Real.exp ((x - 10) / 10),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
          ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp ((x - 10) / 10)).intervalIntegrable _ _)]
      simp only [NNReal.coe_ofNat, sub_self, zero_div, Real.exp_zero, util]
      ring
    have e : (fun _ : Ω ↦ (0 : ℝ) + ∫ s in Ioc t 10, plan 1 (util s) ∂timeMeasure)
        = fun _ ↦ util t := by
      funext _
      rw [hint, zero_add]
    change (fun _ : Ω ↦ util t)
      =ᵐ[μ] μ[fun _ : Ω ↦ (0 : ℝ) + ∫ s in Ioc t 10, plan 1 (util s) ∂timeMeasure | ℱ t]
    rw [e, condExp_const (ℱ.le t)]

/-- The plan is worth between `6.32` and `6.33` today. -/
theorem value_today : 6.32 < util 0 ∧ util 0 < 6.33 := by
  unfold util
  rw [NNReal.coe_zero, show ((0 : ℝ) - 10) / 10 = -1 by norm_num]
  have h1 := Real.exp_neg_one_gt_d9
  have h2 := Real.exp_neg_one_lt_d9
  constructor <;> linarith

/-- **More consumption is better.** On a filtration with the null sets and the predictable
representation property, a plan `c` which consumes at least `1` and leaves nothing at year ten has a
utility process at least as large as that of the constant plan. -/
theorem more_consumption_is_better {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} (hrep : HasPredictableRepresentation hB 10)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {c : ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω → ℝ}
    (hf : IsLipschitzDriver ℱ μ 10 (1 / 10) fun t ω v (_ : J → ℝ) ↦ plan (c t ω) v)
    (h : IsStochasticDifferentialUtility ℱ μ 10 plan c (fun _ ↦ 0) V)
    (hc : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT 10, 1 ≤ c t ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ 10, util t ≤ V t ω := by
  have hf₀ : IsLipschitzDriver ℱ μ 10 (1 / 10)
      fun _ _ v (_ : J → ℝ) ↦ plan 1 v := by
    refine isLipschitzDriver_aggregator (f := plan) (c := fun _ _ ↦ (1 : ℝ))
      (fun v ↦ by unfold plan; fun_prop) lipschitz_plan measurable_const ?_
    change ∫⁻ _ : Ω, (∫⁻ _ in Ioc (0 : ℝ≥0) 10, ‖plan 1 0‖ₑ ∂timeMeasure) ^ 2 ∂μ ≠ ∞
    rw [lintegral_const, measure_univ, mul_one, setLIntegral_const, timeMeasure_Ioc]
    exact ENNReal.pow_ne_top (ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top)
  exact (constant_plan ℱ μ).ae_le_of_le hrep h0 hBc
    (fun v a b hab ↦ by simp only [plan]; linarith) hf₀ hf (memLp_const 0) (memLp_const 0) h
    (Filter.EventuallyLE.refl _ _) hc

end MathFinLib.Examples.RecursiveUtility
