/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Estimates
public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Kernel
public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Convolution

/-! # Bounds on the recent part of the history integral

The recent history integral `recent` satisfies the size and difference bounds of `NewBound`.

## Main results

* `new_bound`: for `A > 0` there is `C > 0` with `NewBound A C`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

history integral, kernel estimate, contraction estimate, heat kernel, MSC 35R35, MSC 35K10,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
open Set MeasureTheory
noncomputable section

namespace NewHistory

variable {A D C c M N e : ℝ} {E : Set ℂ} {X Y U V : ℂ → ℂ} {w : ℂ} {s : ℝ}

private def KBound (A D : ℝ) : Prop :=
  ∀ {d e u : ℂ}, 0 < u.re → ‖d‖ ≤ A * Real.sqrt ‖u‖ →
    ‖e‖ ≤ A * Real.sqrt ‖u‖ →
    ‖kernel d u - kernel e u‖ ≤ D * ‖d-e‖ / amp ‖u‖

private def K (X : ℂ → ℂ) (w : ℂ) (s : ℝ) :=
  kernel (hover X w s) (((1-s:ℝ):ℂ) * w)

private def density (X U : ℂ → ℂ) (w : ℂ) (s : ℝ) := K X w s * U ((s:ℂ)*w)
private def major (w : ℂ) (s : ℝ) := fringe ((1-s)*‖w‖) * shape (s*‖w‖)

private theorem radial_bound (hr : Radial E) (hU : Bounded E M U) (hw : w ∈ E)
    (hs : s ∈ Ioo (0:ℝ) 1) : ‖U ((s:ℂ)*w)‖ ≤ M * shape (s*‖w‖) := by
  simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le] using
    hU (hr.seg hw s ⟨hs.1, hs.2.le⟩)

private theorem motion_disk (hc : 0 ≤ c) (hca : c ≤ A) (hX : Motion E c X) (hw : w ∈ E)
    (hs : s ∈ Ioo (0:ℝ) 1) :
    ‖hover X w s‖ ≤ A * Real.sqrt ((1-s)*‖w‖) := by
  have hr := mul_nonneg (sub_nonneg.mpr hs.2.le) (norm_nonneg w)
  have hh : min ((1-s)*‖w‖) 1 ≤ Real.sqrt ((1-s)*‖w‖) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact (mul_le_of_le_one_left (le_min hr zero_le_one) (min_le_right _ _)).trans
      (min_le_left _ _)
  exact (hX hw s hs).trans ((mul_le_mul_of_nonneg_left hh hc).trans
    (mul_le_mul_of_nonneg_right hca (Real.sqrt_nonneg _)))

private theorem kdiff (hD : 0 < D) (hK : KBound A D) (hr : Radial E)
    (hc : 0 ≤ c) (hca : c ≤ A) (hX : Motion E c X) (hY : Motion E c Y)
    (hXY : Motion E e (X-Y)) (hw : w ∈ E) (hs : s ∈ Ioo (0:ℝ) 1) :
    ‖K X w s - K Y w s‖ ≤ D * e * fringe ((1-s)*‖w‖) := by
  have hp := sub_pos.mpr hs.2
  have hh : 0 < (((1-s:ℝ):ℂ)*w).re := by
    simpa [Complex.mul_re] using mul_pos hp (hr.pos hw)
  have hb := hK (d := hover X w s) (e := hover Y w s) hh
    (by
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
      exact motion_disk hc hca hX hw hs)
    (by
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
      exact motion_disk hc hca hY hw hs)
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le] at hb
  have hxy : hover X w s - hover Y w s = hover (X-Y) w s := by
    simp only [hover, Pi.sub_apply]
    ring
  refine hb.trans ?_
  rw [hxy, fringe, ← mul_div_assoc, mul_assoc D e]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hXY hw s hs) hD.le)
    (amp_pos (mul_pos hp ((hr.pos hw).trans_le (Complex.re_le_norm _)))).le

private theorem ksize (hD : 0 < D) (hK : KBound A D) (hr : Radial E)
    (hc : 0 ≤ c) (hca : c ≤ A) (hX : Motion E c X)
    (hw : w ∈ E) (hs : s ∈ Ioo (0:ℝ) 1) :
    ‖K X w s‖ ≤ D * c * fringe ((1-s)*‖w‖) := by
  have h0 : Motion E c 0 := by
    intro v _ r h
    have hm := le_min (mul_nonneg (sub_nonneg.mpr h.2.le) (norm_nonneg v)) zero_le_one
    simpa [hover] using mul_nonneg hc hm
  have hz : K 0 w s = 0 := by simp [K, kernel, hover]
  simpa only [hz, sub_zero] using kdiff hD hK hr hc hca hX h0
    (show Motion E c (X-0) by simpa) hw hs

private theorem density_meas (hr : Radial E) (hx : ContinuousOn X E) (hu : ContinuousOn U E)
    (hw : w ∈ E) :
    AEStronglyMeasurable (density X U w) (volume.restrict (Ioo 0 1)) := by
  have hc : ContinuousOn (fun s : ℝ => (s:ℂ)*w) (Ioo 0 1) := by fun_prop
  have hs : MapsTo (fun s : ℝ => (s:ℂ)*w) (Ioo 0 1) E :=
    fun s h => hr.seg hw s ⟨h.1, h.2.le⟩
  have hh : ContinuousOn (hover X w) (Ioo 0 1) :=
    continuousOn_const.sub (hx.comp' hc hs)
  have ht : ContinuousOn (fun s : ℝ => ((1-s:ℝ):ℂ)*w) (Ioo 0 1) := by fun_prop
  have hm : Measurable (fun p : ℂ × ℂ => kernel p.1 p.2) := by unfold kernel; fun_prop
  exact ((hm.comp_aemeasurable ((hh.prodMk ht).aemeasurable measurableSet_Ioo)).mul
    ((hu.comp' hc hs).aemeasurable measurableSet_Ioo)).aestronglyMeasurable

private theorem density_size (hD : 0 < D) (hK : KBound A D) (hr : Radial E)
    (hc : 0 ≤ c) (hca : c ≤ A) (hX : Motion E c X) (hU : Bounded E M U)
    (hw : w ∈ E) (hs : s ∈ Ioo (0:ℝ) 1) :
    ‖density X U w s‖ ≤ D * (c*M) * major w s := by
  rw [density, norm_mul]
  have hp := mul_pos (sub_pos.mpr hs.2) ((hr.pos hw).trans_le (Complex.re_le_norm _))
  exact (mul_le_mul (ksize hD hK hr hc hca hX hw hs) (radial_bound hr hU hw hs)
    (norm_nonneg _) (mul_nonneg (mul_nonneg hD.le hc) (fringe_pos hp).le)).trans_eq
    (by unfold major; ring)

private theorem density_diff (hD : 0 < D) (hK : KBound A D) (hr : Radial E)
    (hc : 0 ≤ c) (hca : c ≤ A) (he : 0 ≤ e)
    (hX : Motion E c X) (hY : Motion E c Y) (hV : Bounded E M V)
    (hXY : Motion E e (X-Y)) (hUV : Bounded E N (U-V))
    (hw : w ∈ E) (hs : s ∈ Ioo (0:ℝ) 1) :
    ‖density X U w s - density Y V w s‖ ≤ D * (c*N + e*M) * major w s := by
  have hid : density X U w s - density Y V w s =
      density X (U-V) w s + (K X w s - K Y w s) * V ((s:ℂ)*w) := by
    simp only [density, Pi.sub_apply]
    ring
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hp := mul_pos (sub_pos.mpr hs.2) ((hr.pos hw).trans_le (Complex.re_le_norm _))
  refine (add_le_add (density_size hD hK hr hc hca hX hUV hw hs)
    (mul_le_mul (kdiff hD hK hr hc hca hX hY hXY hw hs) (radial_bound hr hV hw hs)
      (norm_nonneg _) (mul_nonneg (mul_nonneg hD.le he) (fringe_pos hp).le))).trans_eq ?_
  unfold major
  ring

private theorem density_int (hi : IntegrableOn (major w) (Ioo 0 1))
    (hD : 0 < D) (hK : KBound A D) (hr : Radial E) (hc : 0 ≤ c) (hca : c ≤ A)
    (hx : ContinuousOn X E) (hu : ContinuousOn U E) (hX : Motion E c X) (hU : Bounded E M U)
    (hw : w ∈ E) : IntegrableOn (density X U w) (Ioo 0 1) :=
  (hi.const_mul (D*(c*M))).mono' (density_meas hr hx hu hw)
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hs => density_size hD hK hr hc hca hX hU hw hs)

private theorem integrate {f : ℝ → ℂ} {P : ℝ} (hp : 0 ≤ P)
    (hi : IntegrableOn (major w) (Ioo 0 1))
    (hb : ‖w‖ * (∫ s in Ioo (0:ℝ) 1, major w s) ≤ C * small ‖w‖ * shape ‖w‖)
    (hf : ∀ s ∈ Ioo (0:ℝ) 1, ‖f s‖ ≤ P * major w s) :
    ‖w * ∫ s in Ioo (0:ℝ) 1, f s‖ ≤ P * (C * small ‖w‖ * shape ‖w‖) := by
  rw [norm_mul]
  have h := norm_integral_le_of_norm_le (f := f) (hi.const_mul P)
    ((ae_restrict_mem measurableSet_Ioo).mono hf)
  rw [integral_const_mul] at h
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
    ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left hb hp))

end NewHistory

open NewHistory

/-- Uniform bounds on the recent history, with separate dependence on motion
of the boundary and on the radial profile multiplying the kernel. -/
theorem new_bound {A : ℝ} (ha : 0 < A) : ∃ C : ℝ, 0 < C ∧ NewBound A C := by
  obtain ⟨D,hD,hk⟩ := kernel_bounds ha
  obtain ⟨C,hC,hi⟩ := radial_convolution
  have hK : KBound A D := fun hr hd he => (hk hr hd he).2
  refine ⟨D*C, mul_pos hD hC, ?_, ?_⟩
  · intro E M c X U hr hM hc hca _ _ hX hU w hw
    obtain ⟨hint,hb⟩ := hi ((hr.pos hw).trans_le (Complex.re_le_norm _))
    exact (integrate (f := density X U w) (w := w) (P := D*(c*M))
      (by positivity) hint hb (fun _ hs => density_size hD hK hr hc hca hX hU hw hs)).trans_eq
      (by ring)
  · intro E M c N e X Y U V hr hM hc hca hN he hx hy hu hv hX hY hU hV hXY hUV w hw
    obtain ⟨hint,hb⟩ := hi ((hr.pos hw).trans_le (Complex.re_le_norm _))
    have h₁ := density_int hint hD hK hr hc hca hx hu hX hU hw
    have h₂ := density_int hint hD hK hr hc hca hy hv hY hV hw
    change ‖w * (∫ s in Ioo (0:ℝ) 1, density X U w s) -
      w * (∫ s in Ioo (0:ℝ) 1, density Y V w s)‖ ≤ _
    rw [← mul_sub, ← integral_sub h₁ h₂]
    exact (integrate (f := fun s => density X U w s - density Y V w s)
      (w := w) (P := D*(c*N+e*M)) (by positivity) hint hb
      (fun _ hs => density_diff hD hK hr hc hca he hX hY hV hXY hUV hw hs)).trans_eq
        (by ring)

end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
