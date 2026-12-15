/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Path
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.RayDiff
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Regular

/-! # A uniform one-sided bound for the wall flux

An upper bound on `D.J (T + t)` by a multiple of `shape t`, uniform in `T ≥ a` for each `a > 0`,
and integrability of the layer integrand of `D.J` under the Lipschitz modulus `D.Lip`.

## Main results

* `Data.J_integ`: under `D.Lip`, for `t > 0` the function `y ↦ ray (y - F t) (t - τ y) * mass y`
  is integrable on `(0, L)`.
* `Data.J_upper`: for `a > 0` there is `C > 0` with `D.J (T + t) ≤ C * shape t` for all
  `T ≥ a` and `t ≥ 0`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

heat flux, one-sided bound, free boundary, heat kernel, MSC 35R35, MSC 35K10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Wall
open Set MeasureTheory

namespace Data
variable (D : Data)

theorem J_integ (hl : D.Lip) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y => ray (y-D.F t) (t-D.τ y) * D.mass y) (Ioo 0 D.L) := by
  have hz (u : ℝ) : ray 0 u = 0 := by simp [ray]
  have h := D.regular_int hl 0 ht
  unfold regular at h
  simpa only [add_zero, hz, sub_zero] using h

private theorem shifted_ray {a T t : ℝ} (ha : 0 < a) (hT : a ≤ T) (ht : 0 ≤ t)
    {d : ℝ} (hd : |d| ≤ D.L) :
    |ray d (T+t)| ≤ (10 * D.L / amp (min a 1)) * shape t := by
  have hpos : 0 < T+t := by linarith
  have hmin := lt_min ha one_pos
  have hmul : min a 1 * (1+t) ≤ T+t := by
    rw [mul_add, mul_one]
    exact add_le_add ((min_le_left a 1).trans hT)
      (mul_le_of_le_one_left ht (min_le_right a 1))
  rw [shape, ← div_eq_mul_inv, div_div]
  have heq : amp (min a 1) * amp (1+t) = amp (min a 1 * (1+t)) := by
    unfold amp
    rw [Real.sqrt_mul hmin.le]
    ring
  rw [heq]
  exact (ray_abs hpos d).trans (div_le_div₀
    (mul_nonneg (by norm_num) D.Lpos.le) (mul_le_mul_of_nonneg_left hd (by norm_num))
    (amp_pos (by positivity)) (amp_mono (by positivity) hmul))

/-- Levels with positive hitting time make a nonpositive contribution to the
flux. The signed initial levels are uniformly separated in time from the wall. -/
theorem J_upper {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ T, a ≤ T → ∀ t : ℝ, 0 ≤ t →
      D.J (T+t) ≤ C * shape t := by
  let B := 10 * D.L / amp (min a 1)
  let A := ∫ y in Ioo 0 D.L, |D.mass y|
  have hA : 0 ≤ A := integral_nonneg (fun _ => abs_nonneg _)
  have hB : 0 < B := div_pos (mul_pos (by norm_num) D.Lpos) (amp_pos (lt_min ha one_pos))
  have hM := D.Mpos
  refine ⟨(D.M + A)*B, by positivity, ?_⟩
  intro T hT t ht
  have hpos : 0 < T+t := by linarith
  have hF := D.pos hpos
  have hL := D.lt hpos
  let R := B * shape t
  have hR : 0 ≤ R := (mul_pos hB (shape_pos ht)).le
  have hmain : ray (D.L - D.F (T+t)) (T+t) ≤ R :=
    (le_abs_self _).trans (D.shifted_ray ha hT ht (abs_le.mpr ⟨by linarith, by linarith⟩))
  let g := fun y => ray (y - D.F (T+t)) (T+t-D.τ y) * D.mass y
  have lower : -R * A ≤ ∫ y in Ioo 0 D.L, g y := by
    by_cases hi : IntegrableOn g (Ioo 0 D.L)
    · unfold A
      rw [← integral_const_mul]
      have hm : IntegrableOn D.mass (Ioo 0 D.L) := D.int
      apply integral_mono_ae (hm.abs.const_mul (-R)) hi
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hneg : -R * |D.mass y| ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR) (abs_nonneg _)
      unfold g
      rcases (D.nonneg y).eq_or_lt with hzero|hτ
      · rw [← hzero, sub_zero]
        have hr : |ray (y - D.F (T+t)) (T+t)| ≤ R :=
          D.shifted_ray ha hT ht (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
        rw [neg_mul]
        exact (neg_le_neg (mul_le_mul_of_nonneg_right hr (abs_nonneg _))).trans
          (by rw [← abs_mul]; exact neg_abs_le _)
      · apply hneg.trans
        rcases le_or_gt (T+t) (D.τ y) with h|h
        · rw [ray_zero (sub_nonpos.mpr h), zero_mul]
        · exact mul_nonneg (ray_nonneg (sub_nonneg.mpr ((D.east hy.1 hpos).mp h).le) _)
            (D.mass_pos hy.1 hτ).le
    · rw [integral_undef hi]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR) hA
  exact (sub_le_sub (mul_le_mul_of_nonneg_left hmain hM.le) lower).trans
    (by unfold R; exact le_of_eq (by ring))

end Data
end MathFin.BlackScholes.AmericanPut.Hyper.Wall
