/-
Copyright (c) 2026 Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.CorrelatedNoise
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonIntegral

/-!
# Correlated Integral

Rotation of the genuine common-filtration Itô integrals. The identity is
proved on actual increment sums, then extended to all predictable L2 kernels.
The volatility kernel can therefore depend on the variance driver's history
while being integrated against the correlated price driver.

## Main results

* `IsBrownianFamily.itoSimpleLp_rotation`
* `IsBrownianFamily.itoIntegral_rotation`
* `IsBrownianFamily.itoIntegral_correlated`

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

Brownian motion, stochastic integration, MSC 60H05
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto.CommonNoise
open MeasureTheory ProbabilityTheory
open MathFinLib.FilteredIto.CommonIntegral MathFinLib.FilteredIto.CommonPredictable
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B Z : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}

omit [IsProbabilityMeasure μ] in
theorem IsBrownianFamily.itoSimple_rotation (h : IsBrownianFamily ![B, Z] ℱ μ)
    (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (V : SimpleProcess ℝ ℱ) :
    CommonL2.itoSimple (h.linear_brownian a b hab).measurable_eval V =
      a • CommonL2.itoSimple h.left.measurable_eval V +
      b • CommonL2.itoSimple h.right.measurable_eval V := by
  funext ω
  simp only [CommonL2.itoSimple, Finsupp.sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  dsimp [linearNoise]
  ring

theorem IsBrownianFamily.itoSimpleLp_rotation (h : IsBrownianFamily ![B, Z] ℱ μ)
    (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (V : SimpleProcess ℝ ℱ) :
    CommonL2.itoSimpleLp (h.linear_brownian a b hab) (h.linear_brownian a b hab).measurable_eval V =
      a • CommonL2.itoSimpleLp h.left h.left.measurable_eval V +
      b • CommonL2.itoSimpleLp h.right h.right.measurable_eval V := by
  apply Lp.ext
  filter_upwards [
    (CommonL2.memLp_itoSimple (h.linear_brownian a b hab)
      (h.linear_brownian a b hab).measurable_eval V).coeFn_toLp,
    (CommonL2.memLp_itoSimple h.left h.left.measurable_eval V).coeFn_toLp,
    (CommonL2.memLp_itoSimple h.right h.right.measurable_eval V).coeFn_toLp,
    Lp.coeFn_add (a • CommonL2.itoSimpleLp h.left h.left.measurable_eval V)
      (b • CommonL2.itoSimpleLp h.right h.right.measurable_eval V),
    Lp.coeFn_smul a (CommonL2.itoSimpleLp h.left h.left.measurable_eval V),
    Lp.coeFn_smul b (CommonL2.itoSimpleLp h.right h.right.measurable_eval V)]
    with ω hw hb hz hadd hsa hsb
  change CommonL2.itoSimpleLp (h.linear_brownian a b hab)
    (h.linear_brownian a b hab).measurable_eval V ω = _
  rw [hadd, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [show CommonL2.itoSimpleLp h.left h.left.measurable_eval V ω =
    CommonL2.itoSimple h.left.measurable_eval V ω from hb,
    show CommonL2.itoSimpleLp h.right h.right.measurable_eval V ω =
    CommonL2.itoSimple h.right.measurable_eval V ω from hz,
    show CommonL2.itoSimpleLp (h.linear_brownian a b hab)
      (h.linear_brownian a b hab).measurable_eval V ω =
      CommonL2.itoSimple (h.linear_brownian a b hab).measurable_eval V ω from hw]
  exact congrFun (h.itoSimple_rotation a b hab V) ω

/-- The correlated stochastic integral is the corresponding linear combination
of the two independent-driver integrals, for every common predictable L2 kernel. -/
theorem IsBrownianFamily.itoIntegral_rotation (h : IsBrownianFamily ![B, Z] ℱ μ)
    (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (T : ℝ≥0)
    (f : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    itoIntegralCLMT (h.linear_brownian a b hab) T f =
      a • itoIntegralCLMT h.left T f + b • itoIntegralCLMT h.right T f := by
  have he : (fun g => itoIntegralCLMT (h.linear_brownian a b hab) T g) =
      (fun g => a • itoIntegralCLMT h.left T g + b • itoIntegralCLMT h.right T g) := by
    apply (simpleAssemblyT_denseRange (μ := μ) T ℱ).equalizer
      (itoIntegralCLMT (h.linear_brownian a b hab) T).continuous
      (((itoIntegralCLMT h.left T).continuous.const_smul a).add
        ((itoIntegralCLMT h.right T).continuous.const_smul b))
    funext V
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, itoIntegralCLMT_simpleAssembly]
    exact h.itoSimpleLp_rotation a b hab V.val
  exact congrFun he f

theorem IsBrownianFamily.itoIntegral_correlated (h : IsBrownianFamily ![B, Z] ℱ μ)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (T : ℝ≥0)
    (f : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    itoIntegralCLMT (h.correlated_brownian hρ) T f =
      ρ • itoIntegralCLMT h.left T f +
      orthogonalWeight ρ • itoIntegralCLMT h.right T f :=
  h.itoIntegral_rotation ρ (orthogonalWeight ρ) (sq_add_orthogonalWeight_sq hρ) T f

end MathFinLib.FilteredIto.CommonNoise
