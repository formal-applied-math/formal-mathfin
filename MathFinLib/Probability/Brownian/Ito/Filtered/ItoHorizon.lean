/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoIntegral
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonHorizon

/-!
# The local Itô integral does not depend on the horizon

`localItoMod` is built on a fixed horizon `T`: its kernels live in `L²` of the predictable
`σ`-algebra on `(0, T]`. For `t ≤ T` an integrand on `[0, T]` is also an integrand on `[0, t]`, and
this file shows that the two integrals agree almost surely at all times up to `t`. No moment is
assumed. Before the energy stops of both horizons the two energy kernels are restrictions of the
same process, so the claim follows from the change of horizon for `L²` kernels in `CommonHorizon`.

## Main results

* `PathwiseSquareIntegrable.mono_horizon`: an integrand on `[0, T]` is one on `[0, t]`.
* `localItoMod_eq_of_le_horizon`: the integrals on `[0, t]` and on `[0, T]` agree up to `t`.

## Tags

Itô integral, localisation, change of horizon, MSC 60H05
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.FilteredIto.CommonPredictable MathFinLib.FilteredIto.CommonStopping
  MathFinLib.FilteredIto.CommonContinuous MathFinLib.FilteredIto.CommonHorizon
open MathFinLib.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

namespace MathFinLib.FilteredIto.LocalIto

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B σ : ℝ≥0 → Ω → ℝ} {t T : ℝ≥0}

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
      simp [energyTrunc, mem_stochIcc_zero_coe, hle.1, hle.2]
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

end MathFinLib.FilteredIto.LocalIto
