/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.DominatedConvergence
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonPathCLM
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoHorizon

/-!
# Doob's inequality for the local Itô integral

For a predictable integrand `σ` with finite energy on every path,

`E[sup_{s ≤ t} |∫₀ˢ σ dB|²] ≤ 4 E ∫₀ᵗ σ² ds`,

in `ℝ≥0∞`: if the right side is infinite nothing is said, and no moment is assumed. The library has
this for the continuous integral of an `L²` kernel (`lintegral_iSup_itoContinuousMod_le`). The local
integral agrees with such an integral up to each energy stop, and Fatou's lemma removes the stops.

`localItoMod` is built on a fixed horizon `T`. For `t ≤ T` an integrand on `[0, T]` is also one on
`[0, t]`, and the two integrals agree almost surely at all times up to `t`
(`localItoMod_eq_of_le_horizon`). So the inequality holds at each `t ≤ T` with the energy up to `t`.

## Main results

* `lintegral_trimMeasureT`, `enorm_toLp_sq`: the norm on the predictable `L²` space as an iterated
  integral.
* `lintegral_iSup_localItoMod_sq_le`: the inequality above.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 1.3.8 and §3.2.D

## Tags

Itô integral, Doob maximal inequality, localisation, change of horizon, MSC 60H05, MSC 60G44
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.FilteredIto.CommonPredictable MathFinLib.FilteredIto.CommonStopping
  MathFinLib.FilteredIto.CommonContinuous MathFinLib.FilteredIto.CommonHorizon
open scoped NNReal ENNReal

namespace MathFinLib.FilteredIto.LocalIto

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B σ : ℝ≥0 → Ω → ℝ} {t T : ℝ≥0}

/-! ### The predictable `L²` norm -/

variable [IsProbabilityMeasure μ]

/-- An integral over the predictable measure space as an iterated integral. -/
theorem lintegral_trimMeasureT {f : ℝ≥0 × Ω → ℝ≥0∞} (hf : Measurable[ℱ.predictable] f) :
    ∫⁻ p, f p ∂(trimMeasureT (μ := μ) T ℱ)
      = ∫⁻ ω, ∫⁻ s in Ioc 0 T, f (s, ω) ∂timeMeasure ∂μ := by
  rw [trimMeasureT, lintegral_trim ℱ.predictable_le_prod hf,
    lintegral_prod_symm _ (hf.mono ℱ.predictable_le_prod le_rfl).aemeasurable, timeMeasureT]

/-- The squared norm of the class of a predictable function. -/
theorem enorm_toLp_sq {E : Type*} [NormedAddCommGroup E] {f : ℝ≥0 × Ω → E}
    (hf : StronglyMeasurable[ℱ.predictable] f)
    (h : MemLp f 2 (trimMeasureT (μ := μ) T ℱ)) :
    ‖h.toLp f‖ₑ ^ 2 = ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖f (s, ω)‖ₑ ^ 2 ∂timeMeasure ∂μ := by
  rw [← lintegral_trimMeasureT (hf.eNorm.pow_const 2), ← ENNReal.rpow_two,
    ← CommonPathCLM.lintegral_enorm_rpow_two_eq]
  refine lintegral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with p hp
  rw [hp, ENNReal.rpow_two]

/-- The energy kernels are dominated by the mean energy of the integrand. -/
theorem enorm_energyKernel_sq_le (hσ : PathwiseSquareIntegrable ℱ T σ) (n : ℕ) :
    ‖energyKernel (μ := μ) hσ n‖ₑ ^ 2
      ≤ ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ s ω‖ₑ ^ 2 ∂timeMeasure ∂μ := by
  have hm : StronglyMeasurable[ℱ.predictable] (energyTrunc T σ n) := hσ.predictable.indicator
    (measurableSet_stochInterval (isStop_energyStop hσ n))
  rw [energyKernel, enorm_toLp_sq hm]
  exact lintegral_mono fun ω ↦ lintegral_mono fun s ↦
    pow_le_pow_left₀ zero_le (eNorm_indicator_le_eNorm_self _ _) 2

/-! ### The inequality -/

private lemma lintegral_iSup_localItoMod_sq_le_horizon (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : PathwiseSquareIntegrable ℱ T σ) :
    ∫⁻ ω, (⨆ s ≤ T, ‖localItoMod hB hσ s ω‖ₑ) ^ 2 ∂μ
      ≤ 4 * ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ s ω‖ₑ ^ 2 ∂timeMeasure ∂μ := by
  let S (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
    (⨆ s ≤ T, ‖itoContinuousMod T hB.measurable_eval (energyKernel (μ := μ) hσ n) s ω‖ₑ) ^ 2
  have hS (n : ℕ) : ∫⁻ ω, S n ω ∂μ ≤ 4 * ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ s ω‖ₑ ^ 2 ∂timeMeasure ∂μ := by
    have h := CommonPathCLM.lintegral_iSup_itoContinuousMod_le hB hB.measurable_eval hBc T
      (energyKernel (μ := μ) hσ n) le_rfl
    simp only [ENNReal.rpow_two] at h
    refine h.trans (mul_le_mul_right ?_ _)
    refine le_trans (pow_le_pow_left₀ zero_le ?_ 2) (enorm_energyKernel_sq_le hσ n)
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (CommonProcessGeneral.itoProcessCLM_norm_le hB T T _)
  have hSm (n : ℕ) : AEMeasurable (S n) μ := by
    obtain ⟨g, hg, hgE⟩ := CommonPathCLM.exists_itoPath hB T hB.measurable_eval hBc
      (energyKernel (μ := μ) hσ n)
    refine (hg.eNorm.pow_const 2).aemeasurable.congr ?_
    filter_upwards [hgE] with ω hω
    refine congrArg (· ^ 2) (le_antisymm
      (CommonPathCLM.enorm_le_of_forall_enorm_le _ fun s ↦ ?_) (iSup₂_le fun s hs ↦ ?_))
    · rw [hω s]
      exact le_iSup₂ (f := fun s (_ : s ≤ T) ↦ ‖itoContinuousMod T hB.measurable_eval
        (energyKernel (μ := μ) hσ n) s ω‖ₑ) (s : ℝ≥0) s.2.2
    · rw [← hω ⟨s, zero_le, hs⟩, ← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((g ω).norm_coe_le_norm _)
  refine lintegral_le_of_ae_eventually_le hSm ?_ hS
  filter_upwards [localItoMod_eq_energyMod hB hBc hσ] with ω hω
  obtain ⟨N, hN⟩ := exists_nat_ge (energy T σ T ω)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : energy T σ T ω < (n : ℝ) + 1 :=
    (hN.trans (Nat.cast_le.2 hn)).trans_lt (lt_add_one _)
  refine pow_le_pow_left₀ zero_le (iSup₂_mono fun s hs ↦ ?_) 2
  rw [hω n s hs (hs.trans (le_energyStop_of_lt hσ n le_rfl hn'))]

/-- **Doob's inequality for the local Itô integral**, up to any time `t` of the horizon. -/
theorem lintegral_iSup_localItoMod_sq_le (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : PathwiseSquareIntegrable ℱ T σ) (ht : t ≤ T) :
    ∫⁻ ω, (⨆ s ≤ t, ‖localItoMod hB hσ s ω‖ₑ) ^ 2 ∂μ
      ≤ 4 * ∫⁻ ω, ∫⁻ s in Ioc 0 t, ‖σ s ω‖ₑ ^ 2 ∂timeMeasure ∂μ := by
  refine le_trans (lintegral_mono_ae ?_)
    (lintegral_iSup_localItoMod_sq_le_horizon hB hBc (hσ.mono_horizon ht))
  filter_upwards [localItoMod_eq_of_le_horizon hB hBc (hσ.mono_horizon ht) hσ ht] with ω hω
  exact pow_le_pow_left₀ zero_le (iSup₂_mono fun s hs ↦ by rw [hω s hs]) 2

end MathFinLib.FilteredIto.LocalIto
