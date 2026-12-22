/-
Copyright (c) 2026 Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonLift
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonContinuous
public import MathFinLib.Models.StochVol.Heston.CIRStrong

/-!
# Common CIR

Transfer of the constructed finite-horizon CIR solution to a supplied common
Brownian filtration. Integral compatibility is proved by completion in CommonLift;
the continuous representatives agree simultaneously at every time.

## Main results

* `continuous_integral_natural_lift`
* `exists_cir_on_common_filtration`

## References

* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]

## Tags

Heston model, stochastic volatility, MSC 91G20, JEL G13
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
noncomputable section
namespace MathFinLib.Heston.CommonCIR
open MathFinLib.FilteredIto
open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonLift
open scoped NNReal ENNReal
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}

theorem continuous_integral_natural_lift (hB : IsFilteredPreBrownian B ℱ μ) (T : ℝ≥0)
    (hc : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    (H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hB.measurable_eval))) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      CommonContinuous.itoContinuousMod T hB.measurable_eval (lpLift (natural_le hB) T H) t ω =
        MathFinLib.FilteredIto.CommonContinuous.itoContinuousMod T hB.measurable_eval H t ω
              := by
  apply MathFinLib.FilteredIto.ae_forall_eq_of_continuousOn T
    (CommonContinuous.itoContinuousMod_continuousOn hB T hB.measurable_eval hc _)
    (MathFinLib.FilteredIto.CommonContinuous.itoContinuousMod_continuousOn
      (hB.toIsPreBrownianReal.isFilteredPreBrownian hB.measurable_eval) T hB.measurable_eval hc H)
  intro t ht
  have he := process_commutes (natural_le hB) (hB.toIsPreBrownianReal.isFilteredPreBrownian
        hB.measurable_eval) hB T t H
  have hp := CommonContinuous.itoContinuousMod_modification hB T hB.measurable_eval hc
    (lpLift (natural_le hB) T H) ht
  have hval := hp.trans (Filter.Eventually.of_forall fun ω ↦
    congrArg (fun z : Lp ℝ 2 μ ↦ z ω) he)
  exact hval.trans
      (MathFinLib.ItoIntegralProcessContinuousModification.itoContinuousMod_modification
    hB.toIsPreBrownianReal T hB.measurable_eval hc H ht).symm

/-- An actual nonnegative, predictable, continuous finite-horizon CIR solution
on the common filtration, satisfying its genuine common-filtration integral
equation. Pathwise uniqueness for arbitrary enlarged-filtration competitors is
not asserted by this existence-and-transfer theorem. -/
theorem exists_cir_on_common_filtration (hB : IsFilteredPreBrownian B ℱ μ) (T : ℝ≥0)
    (hc : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    (p : MathFinLib.Heston.Parameters) (hk : 0 ≤ p.kappa) (hθ : 0 ≤ p.theta)
    {v₀ : ℝ} (hv₀ : 0 ≤ v₀) :
    ∃ (V : ℝ≥0 → Ω → ℝ)
      (G H : Lp ℝ 2 (CommonPredictable.trimMeasureT (μ := μ) T ℱ)),
      IsStronglyPredictable ℱ V ∧
      (∀ᵐ ω ∂μ, ContinuousOn (fun t => V t ω) (Set.Icc 0 T)) ∧
      MemLp (Function.uncurry V) 2 (CommonPredictable.trimMeasureT (μ := μ) T ℱ) ∧
      (∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ V t ω) ∧
      (⇑G =ᵐ[CommonPredictable.trimMeasureT (μ := μ) T ℱ]
        fun z => MathFinLib.Heston.cirDrift p (V z.1 z.2)) ∧
      (⇑H =ᵐ[CommonPredictable.trimMeasureT (μ := μ) T ℱ]
        fun z => MathFinLib.Heston.cirDiffusion p (V z.1 z.2)) ∧
      (∀ᵐ ω ∂μ, ∀ t ≤ T, V t ω = v₀ +
        (∫ s in Set.Ioc 0 t, MathFinLib.Heston.cirDrift p (V s ω)
            ∂MathFinLib.ItoIntegralL2.timeMeasure) +
          CommonContinuous.itoContinuousMod T hB.measurable_eval H t ω) := by
  obtain ⟨V, G, H, _hrep, hp, hcV, hm, hnn, hG, hH, heq⟩ :=
    MathFinLib.Heston.exists_cir_strong_solution hB.toIsPreBrownianReal T hB.measurable_eval hc p
          hk hθ hv₀
  have hle := natural_le hB
  have hp' := predictable_mono hle hp
  have hm' : MemLp (Function.uncurry V) 2 (CommonPredictable.trimMeasureT (μ := μ) T ℱ) := by
    apply memLp_iff.mpr
    change eLpNorm (Function.uncurry V) 2
      (((CommonPredictable.timeMeasureT T).prod μ).trim ℱ.predictable_le_prod) < ⊤
    rw [eLpNorm_trim ℱ.predictable_le_prod hp',
      ← eLpNorm_trim (MathFinLib.ItoIntegralL2.natFiltration
            hB.measurable_eval).predictable_le_prod hp]
    exact hm.eLpNorm_lt_top
  have hGm : StronglyMeasurable[(MathFinLib.ItoIntegralL2.natFiltration
        hB.measurable_eval).predictable]
      (fun z : ℝ≥0 × Ω => MathFinLib.Heston.cirDrift p (V z.1 z.2)) :=
    (show Continuous (MathFinLib.Heston.cirDrift p) by
      unfold MathFinLib.Heston.cirDrift
      fun_prop).comp_stronglyMeasurable hp
  have hHm : StronglyMeasurable[(MathFinLib.ItoIntegralL2.natFiltration
        hB.measurable_eval).predictable]
      (fun z : ℝ≥0 × Ω => MathFinLib.Heston.cirDiffusion p (V z.1 z.2)) :=
    (MathFinLib.Heston.continuous_cirDiffusion p).comp_stronglyMeasurable hp
  refine ⟨V, lpLift hle T G, lpLift hle T H, hp', hcV, hm', hnn,
    (coeFn_lpLift hle T G).trans (ae_lift hle T (Lp.stronglyMeasurable G) hGm hG),
    (coeFn_lpLift hle T H).trans (ae_lift hle T (Lp.stronglyMeasurable H) hHm hH), ?_⟩
  filter_upwards [heq, continuous_integral_natural_lift hB T hc H] with ω he hl t ht
  rw [hl t ht]
  exact he t ht

end MathFinLib.Heston.CommonCIR
