/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Fourier.Tauberian.Data
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Bounds for the two edge model tails

The model tails `t^(-3/2)` and `t^(-5/2)` on `[1, ∞)` are measurable and integrable, and both
are bounded by `4 / (1 + t⁺)^(3/2)`. After multiplication by `(1 + t⁺)^(3/2)` the first tends to
`1` and the second to `0` as `t → ∞`.

## Main results

* `edge_model_bounds`: measurability, integrability, the envelope bound and the weighted limit
  `1` for `edgeModel`.
* `edge_model₂_bounds`: the same with weighted limit `0` for `edgeModel₂`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]
## Tags

Tauberian theorem, model tail, asymptotics, American put, MSC 44A10, MSC 35R35, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper

open Filter MeasureTheory Set
open scoped Topology

/-- The cut-off tail `t^(-3/2)` on `[1, ∞)` is measurable and integrable, satisfies
`(1 + t⁺)^(3/2) ‖edgeModel t‖ ≤ 4`, and has weighted limit `1`. -/
theorem edge_model_bounds :
    Measurable edgeModel ∧ Integrable edgeModel ∧
    (∀ t : ℝ, edgeWeight t * ‖edgeModel t‖ ≤ 4) ∧
    Tendsto (fun t : ℝ => (edgeWeight t : ℂ) * edgeModel t) atTop (𝓝 1) := by
  have edge_three_halves {t : ℝ} (ht : 0 < t) :
      t ^ (3/2 : ℝ) = t * Real.sqrt t := by
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add ht,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hrep : edgeModel = (Ici (1 : ℝ)).indicator
      (fun t : ℝ => ((t ^ (-(3/2) : ℝ) : ℝ) : ℂ)) := by
    funext t
    by_cases ht : 1 ≤ t
    · have ht0 : 0 < t := zero_lt_one.trans_le ht
      rw [indicator_of_mem (mem_Ici.mpr ht), edgeModel, ite_eq_left ht,
        Real.rpow_neg ht0.le, edge_three_halves ht0]
    · rw [indicator_of_notMem (show t ∉ Ici (1 : ℝ) from ht), edgeModel, ite_eq_right ht]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrep]
    exact Measurable.indicator (by fun_prop) measurableSet_Ici
  · rw [hrep]
    apply IntegrableOn.integrable_indicator _ measurableSet_Ici
    have hi : IntegrableOn (fun t : ℝ => t ^ (-(3/2) : ℝ)) (Ici 1) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr
        (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one)
    exact hi.ofReal
  · intro t
    by_cases ht : 1 ≤ t
    · have ht0 : 0 < t := zero_lt_one.trans_le ht
      unfold edgeWeight rayWeight edgeModel
      rw [max_eq_left ht0.le, ite_eq_left ht, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), ← edge_three_halves ht0, ← div_eq_mul_inv,
        ← Real.div_rpow (by linarith : 0 ≤ 1+t) ht0.le]
      calc
        _ ≤ (2:ℝ) ^ (3/2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) ((div_le_iff₀ ht0).mpr (by linarith)) (by norm_num)
        _ ≤ (2:ℝ) ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by rw [Real.rpow_two]; norm_num
    · simp [edgeModel, ht]
  · have h := (rayWeight_ratio (3/2) 1).ofReal
    rw [Complex.ofReal_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    unfold edgeWeight edgeModel rayWeight
    rw [ite_eq_left ht, max_eq_left (sub_nonneg.mpr ht), show 1+(t-1) = t by ring,
      edge_three_halves ht0, div_eq_mul_inv, Complex.ofReal_mul]

/-- The cut-off tail `t^(-5/2)` on `[1, ∞)` is measurable and integrable, satisfies the same
envelope bound `4`, and has weighted limit `0`. -/
theorem edge_model₂_bounds :
    Measurable edgeModel₂ ∧ Integrable edgeModel₂ ∧
    (∀ t : ℝ, edgeWeight t * ‖edgeModel₂ t‖ ≤ 4) ∧
    Tendsto (fun t : ℝ => (edgeWeight t : ℂ) * edgeModel₂ t) atTop (𝓝 0) := by
  obtain ⟨hm, hi, hb, ht⟩ := edge_model_bounds
  have hm₂ : Measurable edgeModel₂ := hm.div (by fun_prop)
  have hle (t : ℝ) : ‖edgeModel₂ t‖ ≤ ‖edgeModel t‖ := by
    by_cases h : 1 ≤ t
    · rw [edgeModel₂, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ t)]
      exact div_le_self (norm_nonneg _) h
    · simp [edgeModel₂, edgeModel, h]
  refine ⟨hm₂, hi.mono hm₂.aestronglyMeasurable (Eventually.of_forall hle), ?_, ?_⟩
  · intro t
    have hpos : 0 < edgeWeight t := by
      unfold edgeWeight rayWeight
      exact Real.rpow_pos_of_pos (by linarith [le_max_right t (0 : ℝ)]) _
    exact (mul_le_mul_of_nonneg_left (hle t) hpos.le).trans (hb t)
  · have h := ht.mul (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
    rw [Complex.ofReal_zero, mul_zero] at h
    simpa only [edgeModel₂, Complex.ofReal_inv, div_eq_mul_inv, mul_assoc] using h

/-- The square-root edge weight grows more slowly than `t²`. -/
theorem tendsto_edgeWeight_div_sq_atTop :
    Tendsto (fun t : ℝ => edgeWeight t / t ^ 2) atTop (𝓝 0) := by
  have h := (rayWeight_ratio (3/2) 1).mul
    (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have ht0 : 0 < t := by linarith
  unfold edgeWeight rayWeight
  rw [max_eq_left (sub_nonneg.mpr ht.le), show 1+(t-1) = t by ring,
    show -(1/2 : ℝ) = 3/2 - ((2:ℕ) : ℝ) by norm_num,
    Real.rpow_sub ht0, Real.rpow_natCast]
  have hn := (Real.rpow_pos_of_pos ht0 (3/2 : ℝ)).ne'
  field_simp

end MathFinLib.BlackScholes.AmericanPut.Hyper
