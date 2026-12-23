/-
Copyright (c) 2026 Granville Gu, Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.CorrelatedNoise
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonIntegral

/-!
# Correlated Integral

The Itô integral against a unit linear combination of the drivers of a Brownian family is the
same combination of the integrals against the drivers. The identity is checked on increment
sums and extended to every predictable `L²` kernel. The kernel can therefore depend on the
history of all the drivers, as a volatility driven by one of them and integrated against a
correlated one does.

## Main results

* `IsBrownianFamily.itoIntegralCLMT_linearCombination`: the integral against a unit linear
  combination.
* `IsBrownianFamily.itoIntegral_rotation`, `IsBrownianFamily.itoIntegral_correlated`: the cases
  of two drivers.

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

/-- The Itô integral against a unit linear combination of the drivers is the same
combination of the integrals against the drivers. -/
theorem IsBrownianFamily.itoIntegralCLMT_linearCombination {J : Type*} [Fintype J]
    {B : J → ℝ≥0 → Ω → ℝ} (h : IsBrownianFamily B ℱ μ) (c : J → ℝ)
    (hc : ∑ j, c j ^ 2 = 1) (T : ℝ≥0) (f : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    itoIntegralCLMT (h.linearCombination c hc) T f
      = ∑ j, c j • itoIntegralCLMT (h.filtered j) T f := by
  have he : ⇑(itoIntegralCLMT (h.linearCombination c hc) T)
      = ⇑(∑ j, c j • itoIntegralCLMT (h.filtered j) T) := by
    refine (simpleAssemblyT_denseRange (μ := μ) T ℱ).equalizer
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) ?_
    funext V
    simp only [Function.comp_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, itoIntegralCLMT_simpleAssembly]
    have hsimple (ω : Ω) :
        CommonL2.itoSimple (h.linearCombination c hc).measurable_eval V.val ω
          = ∑ j, c j * CommonL2.itoSimple (h.filtered j).measurable_eval V.val ω := by
      simp only [CommonL2.itoSimple, Finsupp.sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    refine Lp.ext ?_
    have hterm : ∀ᵐ ω ∂μ, ∀ j,
        (c j • CommonL2.itoSimpleLp (h.filtered j) (h.filtered j).measurable_eval V.val) ω
          = c j * CommonL2.itoSimple (h.filtered j).measurable_eval V.val ω := by
      refine ae_all_iff.mpr fun j ↦ ?_
      filter_upwards [Lp.coeFn_smul (c j) (CommonL2.itoSimpleLp (h.filtered j)
          (h.filtered j).measurable_eval V.val),
        (CommonL2.memLp_itoSimple (h.filtered j)
          (h.filtered j).measurable_eval V.val).coeFn_toLp] with ω h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul]
      exact congrArg _ h2
    filter_upwards [(CommonL2.memLp_itoSimple (h.linearCombination c hc)
        (h.linearCombination c hc).measurable_eval V.val).coeFn_toLp, hterm,
      Lp.coeFn_finsetSum Finset.univ fun j ↦ c j • CommonL2.itoSimpleLp
        (h.filtered j) (h.filtered j).measurable_eval V.val] with ω h1 h2 h3
    rw [h3, Finset.sum_apply]
    simp only [h2]
    exact h1.trans (hsimple ω)
  simpa only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
    using congrFun he f

/-- The correlated stochastic integral is the corresponding linear combination
of the two independent-driver integrals, for every common predictable L2 kernel. -/
theorem IsBrownianFamily.itoIntegral_rotation (h : IsBrownianFamily ![B, Z] ℱ μ)
    (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (T : ℝ≥0)
    (f : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    itoIntegralCLMT (h.linear_brownian a b hab) T f =
      a • itoIntegralCLMT h.left T f + b • itoIntegralCLMT h.right T f := by
  have hc : ∑ j, ![a, b] j ^ 2 = 1 := by simpa [Fin.sum_univ_two] using hab
  have key (W : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownian W ℱ μ)
      (he : W = fun t ω ↦ ∑ j, ![a, b] j * ![B, Z] j t ω) :
      itoIntegralCLMT hW T f = ∑ j, ![a, b] j • itoIntegralCLMT (h.filtered j) T f := by
    subst he
    exact h.itoIntegralCLMT_linearCombination ![a, b] hc T f
  refine (key _ (h.linear_brownian a b hab) ?_).trans (Fin.sum_univ_two _)
  funext t ω
  simp [linearNoise, Fin.sum_univ_two]

theorem IsBrownianFamily.itoIntegral_correlated (h : IsBrownianFamily ![B, Z] ℱ μ)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (T : ℝ≥0)
    (f : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    itoIntegralCLMT (h.correlated_brownian hρ) T f =
      ρ • itoIntegralCLMT h.left T f +
      orthogonalWeight ρ • itoIntegralCLMT h.right T f :=
  h.itoIntegral_rotation ρ (orthogonalWeight ρ) (sq_add_orthogonalWeight_sq hρ) T f

end MathFinLib.FilteredIto.CommonNoise
