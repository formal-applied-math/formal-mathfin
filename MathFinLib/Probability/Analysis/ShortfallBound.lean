/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# Equal integrals and asymptotically vanishing shortfall

Take integrable functions with the same integral as a proposed limit. If their
shortfalls tend to zero almost surely and have a common integrable majorant,
then the functions converge in measure. Only the negative parts of the differences
need domination.

## Main results

* `tendstoInMeasure_of_integral_eq_of_shortfall` deduces convergence in measure
  from equal integrals and control of the negative parts.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]

## Tags

convergence in measure, dominated convergence, shortfall, MSC 60G44
-/

@[expose] public section

open Filter
open scoped Topology ENNReal

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {Q : Measure Ω}
  {Z : ℕ → Ω → ℝ} {g B : Ω → ℝ}

/-- Equality of integrals turns a vanishing dominated shortfall into convergence
in measure. The positive parts of the differences can be unbounded. -/
lemma tendstoInMeasure_of_integral_eq_of_shortfall
    (hZ : ∀ n, Integrable (Z n) Q) (hg : Integrable g Q)
    (he : ∀ n, ∫ ω, Z n ω ∂Q = ∫ ω, g ω ∂Q)
    (hB : Integrable B Q) (hb : ∀ n, ∀ᵐ ω ∂Q, g ω - Z n ω ≤ B ω)
    (hs : ∀ᵐ ω ∂Q, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, g ω - ε ≤ Z n ω) :
    TendstoInMeasure Q Z atTop g := by
  let D (n : ℕ) := Z n - g
  have hd (n) : Integrable (D n) Q := (hZ n).sub hg
  have hi (n) : ∫ ω, D n ω ∂Q = 0 := by
    simp only [D, Pi.sub_apply, integral_sub (hZ n) hg, he n, sub_self]
  let F (n : ℕ) (ω : Ω) := ‖D n ω‖ - D n ω
  have hF (n : ℕ) (ω : Ω) : 0 ≤ F n ω := sub_nonneg.mpr (le_abs_self _)
  have ht : Tendsto (fun n ↦ ∫ ω, F n ω ∂Q) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂Q)) := by
    apply tendsto_integral_of_dominated_convergence (F := F) (fun ω ↦ 2 * ‖B ω‖)
      (fun n ↦ ((hd n).norm.sub (hd n)).aestronglyMeasurable) (hB.norm.const_mul _)
    · intro n
      filter_upwards [hb n] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (hF n ω)]
      simp only [F, D, Pi.sub_apply, Real.norm_eq_abs, abs_eq_max_neg]
      apply sub_le_iff_le_add.mpr
      exact max_le (by rw [← abs_eq_max_neg]; linarith [abs_nonneg (B ω)])
        (by linarith [le_max_left (B ω) (-B ω)])
    · filter_upwards [hs] with ω hω
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      filter_upwards [hω (ε / 4) (by linarith)] with n hn
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (hF n ω)]
      simp only [F, D, Pi.sub_apply, Real.norm_eq_abs, abs_eq_max_neg]
      exact sub_lt_iff_lt_add.mpr (max_lt (by linarith) (by linarith))
  have ht' : Tendsto (fun n ↦ ∫ ω, ‖D n ω‖ ∂Q) atTop (𝓝 0) := by
    simpa only [F, integral_sub (hd _).norm (hd _), hi, sub_zero, integral_zero] using ht
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have h := (ENNReal.tendsto_ofReal ht')
  simpa only [eLpNorm_one_eq_lintegral_eNorm (hd _).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (hd _), ENNReal.ofReal_zero, D] using h

end MeasureTheory
