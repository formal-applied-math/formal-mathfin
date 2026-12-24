/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.ItoFormulaAdaptedProcess

/-!
# Itô's formula for the exponential of an Itô process

Let `B` be a Brownian motion with continuous paths, `σ` and `b` adapted with continuous paths, and
`Y` an adapted process with continuous paths that is almost surely
`exp (x₀ + ∫₀ᵗ b ds + ∫₀ᵗ σ dB)` for all `t ≤ T`. Then, almost surely for all `t ≤ T`,

`Y_t = Y_0 + ∫₀ᵗ Y (b + σ²/2) ds + ∫₀ᵗ σ Y dB`.

The process `Y` is a version of the exponential whose paths are all continuous. The integral
`∫₀ᵗ σ dB` has continuous paths only almost surely, so the exponential itself is not one.

## Main results

* `ito_formula_exp_process`: the formula above.

## References

* [Revuz and Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], Theorem IV.3.3

## Tags

Itô formula, exponential, geometric Brownian motion, stochastic exponential, MSC 60H05, MSC 60H10
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)

namespace MathFinLib
namespace ItoIntegralLocalised

open MeasureTheory ProbabilityTheory Set
open ItoIntegralL2 ItoFormulaAdapted AdaptedDrift
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- **Itô's formula for the exponential of an Itô process.** If `Y` is adapted with continuous
paths and almost surely equals `exp (x₀ + ∫₀ᵗ b ds + ∫₀ᵗ σ dB)` for all `t ≤ T`, then almost
surely for all `t ≤ T`, `Y_t = Y_0 + ∫₀ᵗ Y (b + σ²/2) ds + ∫₀ᵗ σ Y dB`. -/
theorem ito_formula_exp_process (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    {Y b σ : ℝ≥0 → Ω → ℝ}
    (hσa : ∀ t, StronglyMeasurable[(natFiltration hBm t : MeasurableSpace Ω)] (σ t))
    (hσc : ∀ ω, Continuous fun t ↦ σ t ω)
    (hba : ∀ t, StronglyMeasurable[(natFiltration hBm t : MeasurableSpace Ω)] (b t))
    (hbc : ∀ ω, Continuous fun t ↦ b t ω)
    (hYa : ∀ t, StronglyMeasurable[(natFiltration hBm t : MeasurableSpace Ω)] (Y t))
    (hYc : ∀ ω, Continuous fun t ↦ Y t ω) (x₀ : ℝ)
    (hY : ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω = Real.exp (x₀ + driftPath b t ω
      + localItoIntegral (μ := μ) T hBm hσa hσc t ω)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω = Y 0 ω
      + (∫ s in Ioc 0 t, Y s ω * (b s ω + σ s ω ^ 2 / 2) ∂timeMeasure)
      + predItoIntegral (μ := μ) T hBm (isStronglyPredictable_of_bdd_adapted_cont hBm
          (σ := fun s ω ↦ σ s ω * Y s ω) (fun t ↦ (hσa t).mul (hYa t))
          (fun ω ↦ (hσc ω).mul (hYc ω))) t ω := by
  have hI := ito_formula_adapted_unbounded_process hB T hBm hBc hσa hσc hba hbc x₀
    (f := fun _ x ↦ Real.exp x) (f_t := fun _ _ ↦ 0) (f_x := fun _ x ↦ Real.exp x)
    (f_xx := fun _ x ↦ Real.exp x) (fun t x ↦ hasDerivAt_const t (Real.exp x))
    (fun _ x ↦ Real.hasDerivAt_exp x) (fun _ x ↦ Real.hasDerivAt_exp x) continuous_const
    (Real.continuous_exp.comp continuous_snd) (Real.continuous_exp.comp continuous_snd)
  have hXc := ae_continuousOn_localItoProcess hB T hBm hBc hσa hσc hbc x₀
  have hcongr := ae_predItoIntegral_congr hB T hBm hBc
    (itoIntegrand_isStronglyPredictable hB T hBm hBc hσa hσc hba hbc x₀
      (f_x := fun _ x ↦ Real.exp x) (Real.continuous_exp.comp continuous_snd))
    (hXc.mono fun ω hω ↦ (Real.continuous_exp.comp_continuousOn hω).mul (hσc ω).continuousOn)
    (isStronglyPredictable_of_bdd_adapted_cont hBm (σ := fun s ω ↦ σ s ω * Y s ω)
      (fun t ↦ (hσa t).mul (hYa t)) (fun ω ↦ (hσc ω).mul (hYc ω)))
    (ae_of_all _ fun ω ↦ ((hσc ω).mul (hYc ω)).continuousOn) (by
      filter_upwards [hY] with ω hω s hs
      rw [hω s hs.2, mul_comm]
      rfl)
  filter_upwards [hI, hcongr, hY, ae_localItoIntegral_zero hB T hBm hBc hσa hσc]
    with ω hI hc hY h0 t ht
  have htT : t ∈ Icc (0 : ℝ≥0) T := ⟨zero_le, ht⟩
  have hY0 : Y 0 ω = Real.exp x₀ := by
    rw [hY 0 zero_le, h0]
    simp [driftPath]
  have hint : ∫ s in Ioc 0 t, Y s ω * (b s ω + σ s ω ^ 2 / 2) ∂timeMeasure
      = ∫ s in Ioc 0 t, (0 + Real.exp
            (localItoProcess (μ := μ) T hBm hσa hσc x₀ b s ω) * b s ω
          + 1 / 2 * (Real.exp (localItoProcess (μ := μ) T hBm hσa hσc x₀ b s ω) * σ s ω ^ 2))
          ∂timeMeasure := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    change _ = 0 + Real.exp (x₀ + driftPath b s ω + localItoIntegral (μ := μ) T hBm hσa hσc s ω)
        * b s ω + 1 / 2 * (Real.exp (x₀ + driftPath b s ω
          + localItoIntegral (μ := μ) T hBm hσa hσc s ω) * σ s ω ^ 2)
    rw [← hY s (hs.2.trans ht)]
    ring
  rw [← hc t htT, hY0, hint, hY t ht]
  exact hI t htT

end ItoIntegralLocalised
end MathFinLib
