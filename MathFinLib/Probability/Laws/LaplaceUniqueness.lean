/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Laws.Esscher

/-!
# A measure is determined by its Laplace transform on an interval

`measure_eq_of_mgf_id_eventuallyEq` determines a finite measure on `ℝ` by its moment-generating
function near `0`. The transform `∫ e^{−sz}` of a measure on the half line is often known only for
`s > 0`, and the measure need not be finite. The weight `e^{−z}` moves the interval `0 < s < 2` to a
neighbourhood of `0`, and is taken off again at the end.

## Main results

* `measure_eq_of_lintegral_exp_neg`: two measures on `ℝ` with the same finite values of `∫ e^{−sz}`
  for `0 < s < 2` are equal.

## Tags

Laplace transform, uniqueness, exponential tilting, MSC 60E10, MSC 44A10
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-- **A measure is determined by its Laplace transform on an interval**: two measures on `ℝ`, not
assumed finite, with the same finite values of `∫ e^{−sz}` for `0 < s < 2` are equal. Weighted by
`e^{−z}` they are finite measures with exponential moments near `0`. -/
theorem measure_eq_of_lintegral_exp_neg {m m' : Measure ℝ}
    (hfin : ∀ s ∈ Set.Ioo (0 : ℝ) 2, ∫⁻ z, ENNReal.ofReal (Real.exp (-(s * z))) ∂m' ≠ ∞)
    (h : ∀ s ∈ Set.Ioo (0 : ℝ) 2, ∫⁻ z, ENNReal.ofReal (Real.exp (-(s * z))) ∂m
      = ∫⁻ z, ENNReal.ofReal (Real.exp (-(s * z))) ∂m') : m = m' := by
  let f : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.exp (-z))
  have hf : Measurable f := by fun_prop
  have hlap (n : Measure ℝ) (t : ℝ) :
      ∫⁻ z, ENNReal.ofReal (Real.exp (t * id z)) ∂n.withDensity f
        = ∫⁻ z, ENNReal.ofReal (Real.exp (-((1 - t) * z))) ∂n := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hf (by fun_prop)]
    refine lintegral_congr fun z ↦ ?_
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    simp only [id]
    ring
  have hmgf (n : Measure ℝ) (t : ℝ) : mgf id (n.withDensity f) t
      = (∫⁻ z, ENNReal.ofReal (Real.exp (-((1 - t) * z))) ∂n).toReal := by
    rw [mgf, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (by fun_prop), hlap]
  have hint (n : Measure ℝ) {t : ℝ}
      (hn : ∫⁻ z, ENNReal.ofReal (Real.exp (-((1 - t) * z))) ∂n ≠ ∞) :
      t ∈ integrableExpSet id (n.withDensity f) := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), hlap]
    exact hn.lt_top
  have hF (n : Measure ℝ) (hn : ∫⁻ z, ENNReal.ofReal (Real.exp (-(1 * z))) ∂n ≠ ∞) :
      IsFiniteMeasure (n.withDensity f) :=
    isFiniteMeasure_withDensity (by simpa only [f, one_mul] using hn)
  have h1 : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 := by norm_num
  have := hF m' (hfin 1 h1)
  have := hF m (h 1 h1 ▸ hfin 1 h1)
  have hs {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : 1 - t ∈ Set.Ioo (0 : ℝ) 2 :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hnhds : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hw : m.withDensity f = m'.withDensity f := by
    refine measure_eq_of_mgf_id_eventuallyEq (mem_interior_iff_mem_nhds.2 ?_) ?_
    · filter_upwards [hnhds] with t ht
      exact hint m (h _ (hs ht) ▸ hfin _ (hs ht))
    · filter_upwards [hnhds] with t ht
      rw [hmgf, hmgf, h _ (hs ht)]
  have hne (n : Measure ℝ) : (n.withDensity f).withDensity (fun z ↦ (f z)⁻¹) = n :=
    withDensity_inv_same hf (ae_of_all _ fun _ ↦ (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  rw [← hne m, hw, hne m']

end MathFinLib
