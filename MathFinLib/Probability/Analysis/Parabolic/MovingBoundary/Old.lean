/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Estimates
public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Kernel
public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Uniform
public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Mass

/-! # Bounds on the earlier part of the heat history

Under `D.Model Q`, the old history term `D.old T` satisfies the size and difference bounds of
`Data.OldBound`, uniformly in maturities `T ≥ a` for each `a > 0`.

## Main results

* `Data.old_bound`: under `D.Model Q` and `a > 0` there is `C > 0` with `D.OldBound a C`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

history integral, kernel estimate, contraction estimate, heat kernel, MSC 35R35, MSC 35K10,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall.Data
open Set Filter MeasureTheory
noncomputable section

namespace OldHistory

variable {w d e : ℂ} {u ζ r B C : ℝ}

/-- A nonnegative real time shift cannot shorten a vector in the right half-plane. -/
theorem norm_and_shift_le_norm_add (hw : 0 < w.re) (hu : 0 ≤ u) :
    ‖w‖ ≤ ‖(u:ℂ)+w‖ ∧ u ≤ ‖(u:ℂ)+w‖ := by
  constructor
  · have hsq : ‖w‖^2 ≤ ‖(u:ℂ)+w‖^2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_add]
      nlinarith [mul_nonneg hu hw.le]
    nlinarith [norm_nonneg ((u:ℂ)+w)]
  · have h := Complex.re_le_norm ((u:ℂ)+w)
    rw [Complex.add_re, Complex.ofReal_re] at h
    linarith

private theorem time_amp (hw : 0 < w.re) (hu : 0 ≤ u) :
    amp (‖w‖+u) ≤ 4 * amp ‖(u:ℂ)+w‖ := by
  obtain ⟨h₁,h₂⟩ := norm_and_shift_le_norm_add hw hu
  have h : ‖w‖ + u ≤ 2 * ‖(u:ℂ)+w‖ := by linarith
  have hs : Real.sqrt (‖w‖+u) ≤ 2 * Real.sqrt ‖(u:ℂ)+w‖ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    linarith [norm_nonneg ((u:ℂ)+w)]
  exact (mul_le_mul h hs (Real.sqrt_nonneg _) (by positivity)).trans_eq (by unfold amp; ring)

private theorem disk (hw : 0 < w.re) (hu : 0 ≤ u) :
    min u 1 + small ‖w‖ ≤ 2 * Real.sqrt ‖(u:ℂ)+w‖ := by
  obtain ⟨h₁,h₂⟩ := norm_and_shift_le_norm_add hw hu
  have hm : min u 1 ≤ Real.sqrt ‖(u:ℂ)+w‖ := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact (mul_le_of_le_one_left (le_min hu zero_le_one) (min_le_right _ _)).trans
      ((min_le_left _ _).trans h₂)
  have hs : small ‖w‖ ≤ Real.sqrt ‖(u:ℂ)+w‖ :=
    Real.sqrt_le_sqrt ((min_le_left _ _).trans h₁)
  linarith

private def K (w d : ℂ) (ζ u : ℝ) := kernel ((ζ:ℂ)+d) ((u:ℂ)+w)

private def Estimates (B C : ℝ) : Prop :=
  ∀ {w : ℂ} {ζ u : ℝ}, 0 < w.re → 0 ≤ u → 0 ≤ ζ → ζ ≤ B * min u 1 →
    ∀ {d : ℂ}, ‖d‖ ≤ small ‖w‖ →
      ‖K w d ζ u‖ ≤ C * oldMajor ‖w‖ u ∧
      ∀ {e : ℂ}, ‖e‖ ≤ small ‖w‖ → ∀ {r : ℝ}, 0 ≤ r →
        ‖d-e‖ ≤ r * small ‖w‖ →
        ‖K w d ζ u - K w e ζ u‖ ≤ C * r * oldMajor ‖w‖ u

private theorem estimates (hB : 0 < B) : ∃ C : ℝ, 0 < C ∧ Estimates B C := by
  obtain ⟨C,hC,hK⟩ := kernel_bounds (show 0 < (B+1)*2 by positivity)
  refine ⟨4*C*(B+1), by positivity, ?_⟩
  intro w ζ u hw hu hζ hz d hd
  have hR := hw.trans_le (Complex.re_le_norm w)
  have hV : 0 < ((u:ℂ)+w).re := by simpa using add_pos_of_nonneg_of_pos hu hw
  have hV' := hV.trans_le (Complex.re_le_norm _)
  have hS := small_pos hR
  have hm := le_min hu zero_le_one
  let m := min u 1 + small ‖w‖
  have hm' : 0 ≤ m := add_nonneg hm hS.le
  have hsize {a : ℂ} (ha : ‖a‖ ≤ small ‖w‖) : ‖(ζ:ℂ)+a‖ ≤ (B+1)*m := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hζ]
    unfold m
    linarith [mul_nonneg hB.le hS.le]
  have hdisc {a : ℂ} (ha : ‖a‖ ≤ small ‖w‖) :
      ‖(ζ:ℂ)+a‖ ≤ (B+1)*2 * Real.sqrt ‖(u:ℂ)+w‖ := by
    rw [mul_assoc]
    exact (hsize ha).trans (mul_le_mul_of_nonneg_left (disk hw hu) (by positivity))
  have hratio {r x : ℝ} (hr : 0 ≤ r) (hx : x ≤ r*((B+1)*m)) :
      C*x / amp ‖(u:ℂ)+w‖ ≤ 4*C*(B+1)*r*oldMajor ‖w‖ u := by
    rw [oldMajor, ← mul_div_assoc, div_le_div_iff₀ (amp_pos hV')
      (amp_pos (add_pos_of_pos_of_nonneg hR hu))]
    calc
      _ ≤ C*(r*((B+1)*m)) * (4 * amp ‖(u:ℂ)+w‖) := mul_le_mul
        (mul_le_mul_of_nonneg_left hx hC.le) (time_amp hw hu)
        (amp_pos (add_pos_of_pos_of_nonneg hR hu)).le (by positivity)
      _ = _ := by unfold m; ring
  constructor
  · have hb := hratio zero_le_one (by simpa only [one_mul] using hsize hd)
    rw [mul_one] at hb
    exact (hK hV (hdisc hd) (hdisc hd)).1.trans hb
  · intro e he r hr hre
    refine (hK hV (hdisc hd) (hdisc he)).2.trans (hratio hr ?_)
    rw [add_sub_add_left_eq_sub]
    exact hre.trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left hm).trans (le_mul_of_one_le_left hm'
        (le_add_of_nonneg_left hB.le))) hr)

variable {D : Data} {T P : ℝ}

private def density (D : Data) (T : ℝ) (w d : ℂ) (y : ℝ) :=
  K w d (y-D.F T) (T-D.τ y) * (D.mass y:ℂ)

private def envelope (D : Data) (T : ℝ) (w : ℂ) (y : ℝ) :=
  oldMajor ‖w‖ (T-D.τ y) * |D.mass y|

private theorem density_meas (D : Data) (T : ℝ) (w d : ℂ) : Measurable (density D T w d) := by
  have ht := D.meas
  have hm := D.mass_meas
  unfold density K kernel
  fun_prop

private structure Control (D : Data) (B C P T : ℝ) (w : ℂ) : Prop where
  positive : 0 < T
  half : 0 < w.re
  bounds : Estimates B C
  coeff : 0 < C
  first : D.L - D.F T ≤ B * min T 1
  rest : ∀ y ∈ Ioo (D.F T) D.L, y - D.F T ≤ B * min (T-D.τ y) 1
  atom : oldMajor ‖w‖ T ≤ P * shape ‖w‖
  int : IntegrableOn (envelope D T w) (Ioo (D.F T) D.L)
  mass : (∫ y in Ioo (D.F T) D.L, envelope D T w y) ≤ P * shape ‖w‖

private theorem density_bound (H : Control D B C P T w) (hd : ‖d‖ ≤ small ‖w‖)
    {y : ℝ} (hy : y ∈ Ioo (D.F T) D.L) :
    ‖density D T w d y‖ ≤ C * envelope D T w y ∧
    ∀ {e : ℂ}, ‖e‖ ≤ small ‖w‖ → ∀ {r : ℝ}, 0 ≤ r →
      ‖d-e‖ ≤ r * small ‖w‖ →
      ‖density D T w d y - density D T w e y‖ ≤ C*r * envelope D T w y := by
  have hu := sub_nonneg.mpr ((D.east ((D.pos H.positive).trans hy.1) H.positive).mpr hy.1).le
  obtain ⟨hs,hf⟩ := H.bounds H.half hu (sub_nonneg.mpr hy.1.le) (H.rest y hy) hd
  constructor
  · rw [density, envelope, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  · intro e he r hr hde
    rw [density, density, envelope, ← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hf he hr hde) (abs_nonneg _)

private theorem density_int (H : Control D B C P T w) (hd : ‖d‖ ≤ small ‖w‖) :
    IntegrableOn (density D T w d) (Ioo (D.F T) D.L) := by
  refine (H.int.const_mul C).mono' (density_meas D T w d).aestronglyMeasurable ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioo fun _ hy => (density_bound H hd hy).1

private theorem combine (H : Control D B C P T w) {b : ℂ} {f : ℝ → ℂ}
    (hr : 0 ≤ r) (hb : ‖b‖ ≤ C*r * oldMajor ‖w‖ T)
    (hf : ∀ y ∈ Ioo (D.F T) D.L, ‖f y‖ ≤ C*r * envelope D T w y) :
    ‖(D.M:ℂ)*b - ∫ y in Ioo (D.F T) D.L, f y‖ ≤
      ((D.M+1)*C*P)*r * shape ‖w‖ := by
  have hcr := mul_nonneg H.coeff.le hr
  have hi := norm_integral_le_of_norm_le (H.int.const_mul (C*r))
    (ae_restrict_of_forall_mem measurableSet_Ioo hf)
  rw [integral_const_mul] at hi
  have hb' := hb.trans (mul_le_mul_of_nonneg_left H.atom hcr)
  have hi' := hi.trans (mul_le_mul_of_nonneg_left H.mass hcr)
  apply (norm_sub_le _ _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg D.Mpos.le]
  exact (add_le_add (mul_le_mul_of_nonneg_left hb' D.Mpos.le) hi').trans_eq (by ring)

private theorem size (H : Control D B C P T w) (hd : ‖d‖ ≤ small ‖w‖) :
    ‖D.old T w d‖ ≤ (D.M+1)*C*P * shape ‖w‖ := by
  have h := (H.bounds H.half H.positive.le (sub_nonneg.mpr (D.lt H.positive).le) H.first hd).1
  have hc := combine (b := K w d (D.L-D.F T) T) (f := density D T w d) H zero_le_one
    (by simpa only [mul_one] using h)
    (fun _ hy => by simpa only [mul_one] using (density_bound H hd hy).1)
  rw [mul_one] at hc
  exact hc

private theorem diff (H : Control D B C P T w) (hd : ‖d‖ ≤ small ‖w‖)
    (he : ‖e‖ ≤ small ‖w‖) (hr : 0 ≤ r) (hde : ‖d-e‖ ≤ r * small ‖w‖) :
    ‖D.old T w d - D.old T w e‖ ≤ (D.M+1)*C*P*r * shape ‖w‖ := by
  have h := (H.bounds H.half H.positive.le (sub_nonneg.mpr (D.lt H.positive).le)
    H.first hd).2 he hr hde
  have hc := combine (f := fun y => density D T w d y - density D T w e y) H hr h
    (fun _ hy => (density_bound H hd hy).2 he hr hde)
  rw [integral_sub (density_int H hd) (density_int H he), mul_sub,
    sub_sub_sub_comm] at hc
  exact hc

end OldHistory

open OldHistory in
/-- The initial source and all layers with hitting times before T obey
a common size and displacement bound, uniformly for T bounded away from zero. -/
theorem old_bound {D : Data} {Q : ℂ → ℂ} (hm : D.Model Q) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ D.OldBound a C := by
  obtain ⟨B₀,hB₀,hdisp⟩ := displacement hm ha
  let B := max B₀ (D.L / min a 1)
  have hB : 0 < B := hB₀.trans_le (le_max_left _ _)
  obtain ⟨C,hC,hK⟩ := estimates hB
  obtain ⟨P,hP,hM⟩ := old_mass hm ha
  have control {T : ℝ} (hT : a ≤ T) {w : ℂ} (hw : 0 < w.re) :
      Control D B C P T w := by
    have ht := ha.trans_le hT
    obtain ⟨haM,hi,hbM⟩ := hM T hT ‖w‖ (hw.trans_le (Complex.re_le_norm w))
    refine ⟨ht, hw, hK, hC, ?_, ?_, haM, hi, hbM⟩
    · have hL : D.L ≤ B * min a 1 :=
        (div_le_iff₀ (lt_min ha one_pos)).mp (le_max_right _ _)
      exact (sub_le_self _ (D.pos ht).le).trans
        (hL.trans (mul_le_mul_of_nonneg_left (min_le_min_right _ hT) hB.le))
    · intro y hy
      have hu := sub_nonneg.mpr ((D.east ((D.pos ht).trans hy.1) ht).mpr hy.1).le
      exact (hdisp T hT y hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_min hu zero_le_one))
  have hD := D.Mpos
  refine ⟨(D.M+1)*C*P, by positivity, ?_, ?_⟩
  · intro T hT w d hw hd
    exact OldHistory.size (control hT hw) hd
  · intro T hT w d e hw hd he r hr hde
    exact OldHistory.diff (control hT hw) hd he hr hde

end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall.Data
