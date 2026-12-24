/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonIntegral
public import MathFinLib.Probability.Analysis.LpMulIsometry
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralBrownian

/-!
# The Itô integral of the constant kernel

For a Brownian motion `W` of a filtration, the Itô integral over `[0,T]` of the constant
integrand `1` is `W_T`, and that of a constant `c` is `c W_T`. The constant is the simple process
of one band, so no continuity of paths is needed.

## Main results

* `itoIntegralCLMT_const_one`: `∫₀ᵀ 1 dW = W_T` almost surely.
* `itoIntegralCLMT_const`: `∫₀ᵀ c dW = c W_T` almost surely.
* `norm_sq_const_one`: the constant integrand has squared norm `T`.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

Brownian motion, stochastic integration, simple process, MSC 60H05
-/

@[expose] public section

noncomputable section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.CommonPredictable
open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLMT itoIntegralCLMT_norm
  itoIntegralCLMT_simpleAssembly)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}

/-- A filtered Brownian motion at time `T` is the integral of the constant kernel `1`. -/
theorem itoIntegralCLMT_const_one (hW : IsFilteredPreBrownian W ℱ μ) (T : ℝ≥0) :
    W T =ᵐ[μ] ⇑(itoIntegralCLMT hW T (Lp.const 2 (trimMeasureT (μ := μ) T ℱ) 1)) := by
  set V : TBoundedSP T ℱ :=
    iocSPT ℱ (zero_le : (0 : ℝ≥0) ≤ T) le_rfl (F := Set.univ) MeasurableSet.univ with hV
  have hconst : simpleAssemblyT (μ := μ) T ℱ V
      = Lp.const 2 (trimMeasureT (μ := μ) T ℱ) 1 := by
    refine Lp.ext ?_
    filter_upwards [ae_simpleAssemblyT_iocSPT (μ := μ) ℱ (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
        (F := Set.univ) MeasurableSet.univ, ae_fst_mem_Ioc_trimMeasureT (μ := μ) T ℱ,
      Lp.coeFn_const 2 (trimMeasureT (μ := μ) T ℱ) (1 : ℝ)] with z h1 h2 h3
    rw [hV, h1, h3, Set.indicator_of_mem (show z ∈ Set.Ioc 0 T ×ˢ Set.univ from
      ⟨h2, Set.mem_univ _⟩), Function.const_apply]
  rw [← hconst, itoIntegralCLMT_simpleAssembly]
  filter_upwards [(FilteredIto.CommonL2.memLp_itoSimple hW hW.measurable_eval V.val).coeFn_toLp,
    ItoIntegralBrownian.eval_zero_ae hW.toIsPreBrownianReal hW.measurable_eval] with ω h1 h2
  refine Eq.trans ?_ h1.symm
  rw [hV, FilteredIto.CommonL2.itoSimple_iocSPT, Set.indicator_of_mem (Set.mem_univ ω),
    show W 0 ω = 0 from h2, sub_zero]

/-- The integral of a constant `c` is `c W_T`. -/
theorem itoIntegralCLMT_const (hW : IsFilteredPreBrownian W ℱ μ) (c : ℝ) (T : ℝ≥0) :
    ⇑(itoIntegralCLMT hW T (Lp.const 2 (trimMeasureT (μ := μ) T ℱ) c))
      =ᵐ[μ] fun ω ↦ c * W T ω := by
  set one := Lp.const 2 (trimMeasureT (μ := μ) T ℱ) (1 : ℝ) with hone
  have h : Lp.const 2 (trimMeasureT (μ := μ) T ℱ) c = c • one := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_const 2 (trimMeasureT (μ := μ) T ℱ) c, Lp.coeFn_smul c one,
      Lp.coeFn_const 2 (trimMeasureT (μ := μ) T ℱ) (1 : ℝ)] with z h1 h2 h3
    rw [h1, h2, Pi.smul_apply, hone, h3]
    simp
  rw [h, map_smul]
  filter_upwards [Lp.coeFn_smul c (itoIntegralCLMT hW T one), itoIntegralCLMT_const_one hW T]
    with ω h1 h2
  rw [h1, Pi.smul_apply, ← h2, smul_eq_mul]

/-- The constant kernel `1` on `(0,T]` has squared norm `T`. -/
theorem norm_sq_const_one (hW : IsFilteredPreBrownian W ℱ μ) (T : ℝ≥0) :
    ‖Lp.const 2 (trimMeasureT (μ := μ) T ℱ) (1 : ℝ)‖ ^ 2 = T := by
  have hW₀ : IsPreBrownianReal W μ := hW.toIsPreBrownianReal
  rw [← itoIntegralCLMT_norm hW T, MathFinLib.lp_two_norm_sq,
    integral_congr_ae (g := fun ω ↦ W T ω ^ 2)
      (by filter_upwards [itoIntegralCLMT_const_one hW T] with ω hω; rw [hω])]
  have hvar := (hW₀.hasLaw_eval T).variance_eq
  rwa [variance_id_gaussianReal, variance_of_integral_eq_zero
    (hW₀.hasLaw_eval T).aemeasurable (hW₀.integral_eval T)] at hvar

end MathFinLib
