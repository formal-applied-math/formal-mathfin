/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Path
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.ConvolutionBase
public import Mathlib.Tactic.Ring

/-! # Radial integration and restrictions to shorter segments

Properties of the radial integral `travel ρ T V` on a radial set: integrability of its
integrand, linearity, its value on a shorter segment, the form of its radial increments, and a
size bound for it and its increments.

## Main results

* `travel_integrable`: for `V` continuous with `Bounded E M V` on a radial set `E` and `w ∈ E`,
  the integrand of `travel ρ T V w` is integrable on `(0, 1)`.
* `travel_sub`: under the same hypotheses for `V` and `U`,
  `travel ρ T (V - U) w = travel ρ T V w - travel ρ T U w`.
* `travel_segment`: for `s ≥ 0`, `travel ρ T V (s w)` is `w` times the integral of the same
  integrand over `(0, s)`.
* `travel_hover`: for `s ∈ (0, 1)`, the increment `travel ρ T V w - travel ρ T V (s w)` is `w`
  times the integral over `(s, 1)`.
* `travel_est`: for `ρ > 0`, `M ≥ 0`, continuous `V` with `Bounded E M V` on a radial set and
  `w ∈ E`, `‖travel ρ T V w‖ ≤ 2 exp (-ρ T) M min ‖w‖ 1`, and for `s ∈ (0, 1)` the
  increment is at most `2 exp (-ρ T) M min ((1 - s) ‖w‖) 1`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

radial integral, weighted bound, holomorphic extension, MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Wall
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

variable {ρ T M : ℝ} {V U : ℂ → ℂ} {E : Set ℂ} {w : ℂ}

theorem travel_integrable (he : Radial E) (hc : ContinuousOn V E) (hw : w ∈ E)
    (hb : Bounded E M V) :
    IntegrableOn
      (fun s : ℝ => Complex.exp (-(ρ:ℂ) * ((T:ℂ) + (s:ℂ) * w)) * V ((s:ℂ) * w))
      (Ioo 0 1) := by
  let f (s : ℝ) := Complex.exp (-(ρ:ℂ) * ((T:ℂ) + (s:ℂ) * w))
  have hf : Continuous f := by unfold f; fun_prop
  have hV : ContinuousOn (fun s : ℝ => V ((s:ℂ)*w)) (Ioo 0 1) :=
    hc.comp (f := fun s : ℝ => (s:ℂ)*w) (by fun_prop)
      (fun s hs => he.seg hw s ⟨hs.1,hs.2.le⟩)
  have hbound : IntegrableOn (fun s => ‖f s‖ * |M|) (Ioo (0:ℝ) 1) :=
    ((hf.norm.mul continuous_const).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  apply Integrable.mono' hbound ((hf.continuousOn.mul hV).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Pi.mul_apply,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (hb (he.seg hw s ⟨hs.1,hs.2.le⟩)).trans ?_
  exact (mul_le_mul_of_nonneg_right (le_abs_self M) (shape_pos (norm_nonneg _)).le).trans
    (mul_le_of_le_one_right (abs_nonneg M) (shape_le (norm_nonneg _)))

theorem travel_sub {ρ T : ℝ} {V U : ℂ → ℂ} {E : Set ℂ}
    (he : Radial E) (hc : ContinuousOn V E) (hu : ContinuousOn U E)
    {w : ℂ} (hw : w ∈ E) {M : ℝ} (hb : Bounded E M V) (hb' : Bounded E M U) :
    travel ρ T (V-U) w = travel ρ T V w - travel ρ T U w := by
  simp only [travel,Pi.sub_apply,mul_sub]
  rw [integral_sub (travel_integrable he hc hw hb) (travel_integrable he hu hw hb'),mul_sub]

theorem travel_segment (ρ T : ℝ) (V : ℂ → ℂ) (w : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    travel ρ T V ((s:ℂ)*w) =
      w * ∫ r in Ioo (0:ℝ) s, Complex.exp (-(ρ:ℂ)*((T:ℂ)+(r:ℂ)*w)) * V ((r:ℂ)*w) := by
  let f (r : ℝ) := Complex.exp (-(ρ:ℂ)*((T:ℂ)+(r:ℂ)*w)) * V ((r:ℂ)*w)
  have h := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) f s
  rw [zero_mul,one_mul,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hs,integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo,Complex.real_smul] at h
  simp only [f,Complex.ofReal_mul,mul_assoc] at h
  rw [travel, ← h]
  ring

theorem travel_hover (he : Radial E) (hc : ContinuousOn V E) (hw : w ∈ E)
    (hb : Bounded E M V) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    hover (travel ρ T V) w s =
      w * ∫ r in Ioo s (1:ℝ), Complex.exp (-(ρ:ℂ)*((T:ℂ)+(r:ℂ)*w)) * V ((r:ℂ)*w) := by
  have h := travel_integrable (ρ := ρ) (T := T) he hc hw hb
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le).mpr
    (h.mono_set (Ioo_subset_Ioo_right hs.2.le))
  have h₂ := (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mpr
    (h.mono_set (Ioo_subset_Ioo_left hs.1.le))
  have hadd := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  rw [intervalIntegral.integral_of_le hs.1.le,intervalIntegral.integral_of_le hs.2.le,
    intervalIntegral.integral_of_le zero_le_one] at hadd
  simp only [integral_Ioc_eq_integral_Ioo] at hadd
  rw [hover,travel_segment ρ T V w hs.1.le,travel,← hadd,mul_add,add_sub_cancel_left]

private theorem travel_shape {s r : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hr : 0 ≤ r) :
    r * (∫ t in Ioo s (1:ℝ), shape (t*r)) ≤ 2 * min ((1-s)*r) 1 := by
  have h := intervalIntegral.smul_integral_comp_mul_right (a := s) (b := 1) shape r
  rw [one_mul,intervalIntegral.integral_of_le hs',
    intervalIntegral.integral_of_le (mul_le_of_le_one_left hr hs'),
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo,smul_eq_mul] at h
  rw [h,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  have hh : Ioo (s*r) r ⊆ Ioi 0 := fun t ht => (mul_nonneg hs hr).trans_lt ht.1
  apply le_min
  · have hv := setIntegral_mono_on (shape_int.1.mono_set hh)
      (integrableOn_const (C := (1:ℝ)) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ioo
      (fun t ht => shape_le (le_of_lt (hh ht)))
    rw [setIntegral_const,smul_eq_mul,mul_one,Measure.real,Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (mul_le_of_le_one_left hr hs'))] at hv
    linarith [mul_le_of_le_one_left hr hs']
  · rw [mul_one]
    exact (setIntegral_mono_set shape_int.1
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => (shape_pos (le_of_lt ht)).le)
      (Eventually.of_forall hh)).trans shape_int.2

private theorem travel_bound (hr : 0 < ρ) (hm : 0 ≤ M) (he : Radial E)
    (hc : ContinuousOn V E) (hb : Bounded E M V) (hw : w ∈ E)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ‖w * ∫ t in Ioo s (1:ℝ),
        Complex.exp (-(ρ:ℂ)*((T:ℂ)+(t:ℂ)*w)) * V ((t:ℂ)*w)‖ ≤
      2 * Real.exp (-ρ*T) * M * min ((1-s)*‖w‖) 1 := by
  let C := Real.exp (-ρ*T) * M
  have hC : 0 ≤ C := mul_nonneg (Real.exp_pos _).le hm
  have hI := (travel_integrable (ρ := ρ) (T := T) he hc hw hb).mono_set
    (Ioo_subset_Ioo_left hs)
  have hshape : ContinuousOn (fun t : ℝ => shape (t*‖w‖)) (Icc s 1) := by
    unfold shape
    apply ContinuousOn.inv₀
    · unfold amp
      fun_prop
    intro t ht
    exact (amp_pos (add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (hs.trans ht.1) (norm_nonneg _)))).ne'
  have hbnd : IntegrableOn (fun t => C * shape (t*‖w‖)) (Ioo s (1:ℝ)) :=
    ((continuousOn_const.mul hshape).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hint := setIntegral_mono_on hI.norm hbnd measurableSet_Ioo
  have hle : ∀ t ∈ Ioo s (1:ℝ),
      ‖Complex.exp (-(ρ:ℂ)*((T:ℂ)+(t:ℂ)*w)) * V ((t:ℂ)*w)‖ ≤
        C * shape (t*‖w‖) := by
    intro t ht
    have ht0 := hs.trans_lt ht.1
    have hev : ‖Complex.exp (-(ρ:ℂ)*((T:ℂ)+(t:ℂ)*w))‖ ≤ Real.exp (-ρ*T) := by
      rw [Complex.norm_exp,Real.exp_le_exp]
      simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.add_re,
        Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
      exact mul_le_mul_of_nonpos_left (le_add_of_nonneg_right (mul_pos ht0 (he.pos hw)).le)
        (neg_nonpos.mpr hr.le)
    have hv := hb (he.seg hw t ⟨ht0,ht.2.le⟩)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht0.le] at hv
    unfold C
    rw [norm_mul,mul_assoc]
    exact mul_le_mul hev hv (norm_nonneg _) (Real.exp_pos _).le
  have hu := hint hle
  rw [integral_const_mul] at hu
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hu)
    (norm_nonneg w)).trans ?_
  rw [mul_left_comm ‖w‖]
  exact (mul_le_mul_of_nonneg_left (travel_shape hs hs' (norm_nonneg w)) hC).trans_eq
    (by unfold C; ring)

/-- Travel is bounded by the shorter of the radial length and a constant.
The same estimate applies to the terminal part of a ray. -/
theorem travel_est {ρ T M : ℝ} {V : ℂ → ℂ} {E : Set ℂ}
    (hr : 0 < ρ) (hm : 0 ≤ M) (he : Radial E)
    (hc : ContinuousOn V E) (hb : Bounded E M V) {w : ℂ} (hw : w ∈ E) :
    ‖travel ρ T V w‖ ≤ 2 * Real.exp (-ρ*T) * M * min ‖w‖ 1 ∧
    ∀ s ∈ Ioo (0:ℝ) 1, ‖hover (travel ρ T V) w s‖ ≤
      2 * Real.exp (-ρ*T) * M * min ((1-s)*‖w‖) 1 := by
  constructor
  · simpa only [travel,sub_zero,one_mul] using
      travel_bound (T := T) hr hm he hc hb hw (le_refl 0) zero_le_one
  · intro s hs
    rw [travel_hover he hc hw hb hs]
    exact travel_bound hr hm he hc hb hw hs.1.le hs.2.le

end
end MathFin.BlackScholes.AmericanPut.Hyper.Wall
