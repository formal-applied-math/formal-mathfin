/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.DominatedConvergence
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonHorizon
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonPathCLM
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoIntegral

/-!
# Doob's inequality for the local Itô integral

For a predictable integrand `σ` with finite energy on every path,

`E[sup_{s ≤ t} |∫₀ˢ σ dB|²] ≤ 4 E ∫₀ᵗ σ² ds`,

in `ℝ≥0∞`: if the right side is infinite nothing is said, and no moment is assumed. The library has
this for the continuous integral of an `L²` kernel (`lintegral_iSup_itoContinuousMod_le`). The local
integral agrees with such an integral up to each energy stop, and Fatou's lemma removes the stops.

`localItoMod` is built on a fixed horizon `T`. For `t ≤ T` an integrand on `[0, T]` is also one on
`[0, t]`, and the two integrals agree almost surely at all times up to `t`. So the inequality holds
at each `t ≤ T` with the energy up to `t`.

## Main results

* `PathwiseSquareIntegrable.mono_horizon`: an integrand on `[0, T]` is one on `[0, t]`.
* `localItoMod_eq_of_le_horizon`: the integrals on `[0, t]` and on `[0, T]` agree up to `t`.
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

/-! ### Change of horizon -/

/-- An integrand on `[0, T]` is an integrand on every shorter interval `[0, t]`. -/
theorem PathwiseSquareIntegrable.mono_horizon (hσ : PathwiseSquareIntegrable ℱ T σ)
    (ht : t ≤ T) : PathwiseSquareIntegrable ℱ t σ where
  predictable := hσ.predictable
  integrable_sq ω := (hσ.integrable_sq ω).mono_measure
    (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht))

/-- **Change of horizon for the local Itô integral.** For `t ≤ T`, almost surely the integral
computed on `[0, t]` agrees with the integral computed on `[0, T]` at all times up to `t`. -/
theorem localItoMod_eq_of_le_horizon [IsProbabilityMeasure μ] (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσt : PathwiseSquareIntegrable ℱ t σ)
    (hσ : PathwiseSquareIntegrable ℱ T σ) (htT : t ≤ T) :
    ∀ᵐ ω ∂μ, ∀ s ≤ t, localItoMod hB hσt s ω = localItoMod hB hσ s ω := by
  have hAgree (n : ℕ) : ∀ᵐ ω ∂μ, ∀ s ≤ t, s ≤ energyStop t σ n ω → s ≤ energyStop T σ n ω →
      itoContinuousMod t hB.measurable_eval (energyKernel (μ := μ) hσt n) s ω
        = itoContinuousMod T hB.measurable_eval (energyKernel (μ := μ) hσ n) s ω := by
    have hρ := (isStop_energyStop hσt n).min_of_isStop (isStop_energyStop hσ n)
    have hKer : ∀ᵐ p ∂(trimMeasureT (μ := μ) t ℱ),
        p.1 ≤ min (energyStop t σ n p.2) (energyStop T σ n p.2) →
        energyKernel (μ := μ) hσt n p
          = restrictKernel htT (energyKernel (μ := μ) hσ n) p := by
      filter_upwards [coe_energyKernel (μ := μ) hσt n,
        coeFn_restrictKernel htT (energyKernel (μ := μ) hσ n),
        ae_mono (trimMeasureT_mono htT) (coe_energyKernel (μ := μ) hσ n)] with p h₁ h₂ h₃ hle
      rw [le_min_iff] at hle
      rw [h₁, h₂, h₃]
      simp [energyTrunc, stochInterval, hle.1, hle.2]
    filter_upwards [continuousMod_eq_until hB hBc hρ hKer,
      itoContinuousMod_restrictKernel hB hBc htT (energyKernel (μ := μ) hσ n)]
      with ω h₁ h₂ s hs hst hsT
    rw [h₁ s hs (le_min hst hsT), h₂ s hs]
  filter_upwards [localItoMod_eq_energyMod hB hBc hσt, localItoMod_eq_energyMod hB hBc hσ,
    ae_all_iff.mpr hAgree] with ω h₁ h₂ h₃ s hs
  obtain ⟨n, hn⟩ := exists_nat_ge (max (energy t σ s ω) (energy T σ s ω))
  rw [max_le_iff] at hn
  have hst := le_energyStop_of_lt hσt n hs (hn.1.trans_lt (lt_add_one _))
  have hsT := le_energyStop_of_lt hσ n (hs.trans htT) (hn.2.trans_lt (lt_add_one _))
  rw [h₁ n s hs hst, h₂ n s (hs.trans htT) hsT, h₃ n s hs hst hsT]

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
