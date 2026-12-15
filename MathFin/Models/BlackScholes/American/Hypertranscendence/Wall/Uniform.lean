/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Solve
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Velocity
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Flux
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Chart

/-! # Uniform wall speed and displacement away from time zero

Under `D.Model Q`, the normalized velocity `D.V` is continuous on `(0, ∞)` and bounded by a
multiple of `shape t` at times `T + t` with `T ≥ a`. The distance from the wall `F T` to a layer
`y ∈ (F T, L)` is bounded by a multiple of `min (T - τ y) 1`.

## Main results

* `Data.V_cont`: under `D.Model Q`, `D.V` is continuous at every `t > 0`.
* `Data.V_bound`: under `D.Model Q` and `a > 0` there is `C > 0` with
  `|D.V (T + t)| ≤ C * shape t` for `T ≥ a` and `t ≥ 0`.
* `Data.displacement`: under `D.Model Q` and `a > 0` there is `B > 0` with
  `y - F T ≤ B * min (T - τ y) 1` for `T ≥ a` and `y ∈ (F T, L)`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

wall velocity, uniform bound, free boundary, exercise boundary, MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Wall.Data
open Set

variable {D : Data} {Q : ℂ → ℂ}

theorem V_cont (hm : D.Model Q) {t : ℝ} (ht : 0 < t) : ContinuousAt D.V t :=
  (D.J_cont hm.lip ht).div (D.qc.continuousAt.comp (D.cont ht)) (D.qp ht).ne'

theorem V_bound (hm : D.Model Q) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ T, a ≤ T → ∀ t : ℝ, 0 ≤ t →
      |D.V (T+t)| ≤ C * shape t := by
  obtain ⟨b,B,hb,hB,hcharts⟩ := charts hm ha
  obtain ⟨C,hC,hJ⟩ := D.J_upper ha
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  refine ⟨C * B, mul_pos hC hB0, ?_⟩
  intro T hT t ht
  have hTa : a ≤ T + t := hT.trans (le_add_of_nonneg_right ht)
  have hTt := ha.trans_le hTa
  have hinv := (hcharts (T+t) hTa).inv
    (z := (D.F (T+t):ℂ)) (by simpa only [sub_self, norm_zero] using hb.le)
  rw [hm.extends_q, norm_inv, Complex.norm_real, Real.norm_of_nonneg (D.qp hTt).le] at hinv
  rw [V, abs_of_nonneg (div_nonneg (D.J_nonneg hm.exterior hm.lip hTt) (D.qp hTt).le),
    div_eq_mul_inv, mul_right_comm C B]
  exact mul_le_mul (hJ T hT t ht) hinv (inv_nonneg.mpr (D.qp hTt).le)
    (mul_nonneg hC.le (shape_pos ht).le)

private theorem deriv_bound (hm : D.Model Q) {a C : ℝ} (ha : 0 < a)
    (hV : ∀ T, a ≤ T → ∀ t : ℝ, 0 ≤ t → |D.V (T+t)| ≤ C * shape t)
    (t : ℝ) (ht : a ≤ t) : ‖deriv D.F t‖ ≤ C := by
  have htp := ha.trans_le ht
  have hv : |D.V t| ≤ C := by
    simpa only [add_zero, shape, amp, Real.sqrt_one, mul_one, inv_one] using hV t ht 0 le_rfl
  have hexp : Real.exp (-D.ρ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr D.ρpos.le) htp.le)
  rw [(D.velocity hm.exterior hm.lip htp).deriv, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hexp).trans hv

/-- Early levels have a fixed time separation. For the remaining levels,
apply the uniform derivative bound on the whole half-line starting at a/2. -/
theorem displacement (hm : D.Model Q) {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ T, a ≤ T → ∀ y ∈ Ioo (D.F T) D.L,
      y - D.F T ≤ B * min (T - D.τ y) 1 := by
  have hhalf := half_pos ha
  obtain ⟨C,hC,hV⟩ := V_bound hm hhalf
  let B := max C (max D.L (D.L / (a/2)))
  have hCB : C ≤ B := le_max_left _ _
  have hLB : D.L ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hfrac : D.L / (a/2) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hB := hC.trans_le hCB
  refine ⟨B,hB,?_⟩
  intro T hT y hy
  have ht := ha.trans_le hT
  have hp := D.pos ht
  have hy0 := hp.trans hy.1
  have hτ := (D.east hy0 ht).mpr hy.1
  have hL : y - D.F T ≤ D.L := by linarith [hy.2]
  rw [mul_min_of_nonneg _ _ hB.le, mul_one]
  refine le_min ?_ (hL.trans hLB)
  rcases le_or_gt (D.τ y) (a/2) with h|h
  · exact hL.trans (((div_le_iff₀ hhalf).mp hfrac).trans
      (mul_le_mul_of_nonneg_left (by linarith) hB.le))
  have hdiff := (convex_Ici (a/2)).norm_image_sub_le_of_norm_deriv_le
    (fun t ht' => (D.velocity hm.exterior hm.lip (hhalf.trans_le ht')).differentiableAt)
    (deriv_bound hm hhalf hV) (show D.τ y ∈ Ici (a/2) from h.le)
    (show T ∈ Ici (a/2) from h.le.trans hτ.le)
  rw [D.hit hy0 (hhalf.trans h), norm_sub_rev, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hy.1), abs_of_pos (sub_pos.mpr hτ)] at hdiff
  exact hdiff.trans (mul_le_mul_of_nonneg_right hCB (sub_nonneg.mpr hτ.le))

end MathFin.BlackScholes.AmericanPut.Hyper.Wall.Data
