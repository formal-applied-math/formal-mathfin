/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Girsanov.GirsanovPredictableTheta
public import MathFinLib.Probability.Brownian.Ito.Filtered.ConstantIntegral

/-!
# The Girsanov density of a constant

For a constant `θ` the Doléans density `Z_H = exp(−∫₀ᴴ θ dW − ½ ∫₀ᴴ θ² ds)` of Girsanov's theorem
is Wald's exponential `exp(−θ W_H − θ² H/2)`, since the Itô integral of a constant is `θ W_H`.
Adding a function of time alone to a process does not change the filtration that it generates, so
the drift-corrected process `W_u + θ min(u, H)` has the filtration of `W`.

## Main results

* `ZTpred_const_ae_eq`: the density is `exp(−θ W_H − θ² H/2)` almost surely.
* `natFiltration_add_const`: `W_u + c(u)` generates the filtration of `W`.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], 3.5
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 5.2

## Tags

Girsanov theorem, Wald density, exponential martingale, Brownian motion, MSC 60H05, MSC 60J65
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open ItoIntegralL2
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- **A deterministic drift does not change the filtration**: `u ↦ W_u + c(u)` generates the
filtration of `W`. -/
theorem natFiltration_add_const (hWmeas : ∀ t, Measurable (W t)) (c : ℝ≥0 → ℝ) :
    natFiltration (B := fun u ω ↦ W u ω + c u) (fun u ↦ (hWmeas u).add_const (c u))
      = natFiltration hWmeas := by
  have hm (u : ℝ≥0) : Measurable fun ω ↦ W u ω + c u := (hWmeas u).add_const _
  refine le_antisymm (fun t ↦ ?_) fun t ↦ ?_
  · refine iSup₂_le fun s hs ↦ Measurable.comap_le ?_
    exact ((stronglyAdapted_natFiltration hWmeas s).mono
      ((natFiltration hWmeas).mono hs)).measurable.add_const _
  · refine iSup₂_le fun s hs ↦ Measurable.comap_le ?_
    have h := ((stronglyAdapted_natFiltration hm s).mono
      ((natFiltration hm).mono hs)).measurable.sub_const (c s)
    simpa only [add_sub_cancel_right] using h

variable [IsProbabilityMeasure μ]

/-- **The density of a constant is Wald's exponential.** `Z_H(θ) = exp(−θ W_H − θ² H/2)` almost
surely. -/
theorem ZTpred_const_ae_eq (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t)) (θ : ℝ)
    (H : ℝ≥0) :
    ZTpred hW H hWmeas (isStronglyPredictable_const hWmeas θ) (fun _ _ ↦ le_rfl)
      =ᵐ[μ] fun ω ↦ Real.exp (-θ * W H ω - θ ^ 2 * (H : ℝ) / 2) := by
  have hθ : processToLpPredictable (μ := μ) H hWmeas (isStronglyPredictable_const hWmeas θ)
      (fun _ _ ↦ le_rfl) = Lp.const 2 (trimMeasureT (μ := μ) H (natFiltration hWmeas)) θ := by
    refine Lp.ext ?_
    filter_upwards [processToLpPredictable_coeFn (μ := μ) H hWmeas
        (isStronglyPredictable_const hWmeas θ) (fun _ _ ↦ le_rfl),
      Lp.coeFn_const 2 (trimMeasureT (μ := μ) H (natFiltration hWmeas)) θ] with z h1 h2
    rw [h1, h2]
    rfl
  have hI : itoIntPred hW H hWmeas (isStronglyPredictable_const hWmeas θ) (fun _ _ ↦ le_rfl)
      =ᵐ[μ] fun ω ↦ θ * W H ω := by
    rw [itoIntPred, hθ]
    exact itoIntegralCLMT_const (hW.isFilteredPreBrownian hWmeas) θ H
  have hH : timeMeasure.real (Set.Ioc (0 : ℝ≥0) H) = H := by
    rw [measureReal_def, timeMeasure_Ioc, ENNReal.toReal_ofReal (by simp), NNReal.coe_zero,
      sub_zero]
  filter_upwards [ZTpred_ae_eq_contDoleansExp_itoIntPred hW H hWmeas
    (isStronglyPredictable_const hWmeas θ) (fun _ _ ↦ le_rfl), hI] with ω h1 h2
  rw [h1]
  simp only [contDoleansExp, h2, setIntegral_const, hH, smul_eq_mul]
  congr 1
  ring

end MathFinLib
