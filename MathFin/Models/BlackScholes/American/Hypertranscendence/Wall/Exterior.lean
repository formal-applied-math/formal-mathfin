/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Analytic
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.RayLap
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Unique
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The exterior heat identity from Laplace data

If the layer data satisfy the Laplace identity `D.Lap`, they satisfy the exterior heat identity
`D.Exterior`. The identity is proved first at negative positions `x`, through the Laplace
transform of the one-sided heat kernel and uniqueness from a tail of the Laplace transform. It
then extends to all `x < F t` by analytic continuation in space.

## Main results

* `Data.exterior`: `D.Lap → D.Exterior`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

heat identity, Laplace transform, exterior domain, free boundary, MSC 35R35, MSC 35K10,
MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Wall
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

variable {d x z : ℝ}

private theorem full_ray (hd : 0 < d) (hz : 0 ≤ z) :
    Integrable (fun t => Real.exp (-(z^2)*t) * ray d t) ∧
    (∫ t, Real.exp (-(z^2)*t) * ray d t) = Real.exp (-z*d) := by
  let f := fun t => Real.exp (-(z^2)*t) * ray d t
  have he : (Ioi (0:ℝ)).indicator f = f := by
    funext t
    by_cases ht : 0 < t
    · exact indicator_of_mem ht _
    rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from ht), show f t = 0 from by
      simp only [f, ray_zero (not_lt.mp ht), mul_zero]]
  obtain ⟨hi, hv⟩ := ray_lap hd hz
  have hi' := (integrable_indicator_iff measurableSet_Ioi).mpr hi
  change Integrable f ∧ (∫ t, f t) = _
  rw [← he]
  exact ⟨hi', (integral_indicator measurableSet_Ioi).trans hv⟩

private theorem shifted_ray (hd : 0 < d) (hz : 0 ≤ z) (s : ℝ) :
    Integrable (fun t => Real.exp (-(z^2)*t) * ray d (t-s)) ∧
    (∫ t, Real.exp (-(z^2)*t) * ray d (t-s)) = Real.exp (-z*d-z^2*s) := by
  let f := fun u => Real.exp (-(z^2)*u) * ray d u
  have he (t : ℝ) : Real.exp (-(z^2)*t) * ray d (t-s) =
      f (t-s) * Real.exp (-(z^2)*s) := by
    unfold f
    rw [mul_right_comm, ← Real.exp_add]
    ring_nf
  obtain ⟨hi, hv⟩ := full_ray hd hz
  simp_rw [he]
  refine ⟨(hi.comp_sub_right s).mul_const _, ?_⟩
  rw [integral_mul_const, integral_sub_right_eq_self f]
  change (∫ u, Real.exp (-(z^2)*u) * ray d u) * _ = _
  rw [hv, ← Real.exp_add]
  ring_nf

namespace Data
variable (D : Data)

private def layer (D : Data) (x t : ℝ) :=
  ∫ y in Ioo 0 D.L, ray (y-x) (t-D.τ y) * D.mass y

/-- The exponential tilt only lowers the time integral of the absolute
value, so signed layer masses require no extra moment assumption. -/
private theorem layer_integrable (hx : x < 0) (hz : 0 ≤ z) :
    Integrable (Function.uncurry (fun y t =>
      Real.exp (-(z^2)*t) * ray (y-x) (t-D.τ y) * D.mass y))
      ((volume.restrict (Ioo 0 D.L)).prod volume) := by
  let G := fun y t => Real.exp (-(z^2)*t) * ray (y-x) (t-D.τ y) * D.mass y
  have hm : Measurable (Function.uncurry G) := by
    exact ((measurable_const.mul measurable_snd).exp.mul
      (ray_measurable.comp ((measurable_fst.sub measurable_const).prodMk
        (measurable_snd.sub (D.meas.comp measurable_fst))))).mul
          (D.mass_meas.comp measurable_fst)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact (shifted_ray (sub_pos.mpr (hx.trans hy.1)) hz (D.τ y)).1.mul_const (D.mass y)
  · refine D.int.norm.mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hd := sub_pos.mpr (hx.trans hy.1)
    have he (t : ℝ) : ‖Function.uncurry G (y,t)‖ =
        Real.exp (-(z^2)*t) * ray (y-x) (t-D.τ y) * ‖D.mass y‖ := by
      dsimp only [Function.uncurry, G]
      rw [norm_mul, Real.norm_of_nonneg
        (mul_nonneg (Real.exp_pos _).le (ray_nonneg hd.le _))]
    simp_rw [he]
    rw [integral_mul_const, (shifted_ray hd hz (D.τ y)).2,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hd.le).trans
      (mul_nonneg (sq_nonneg _) (D.nonneg y)))

private theorem layer_lap (hx : x < 0) (hz : 0 ≤ z) :
    Integrable (fun t => Real.exp (-(z^2)*t) * D.layer x t) ∧
    (∫ t, Real.exp (-(z^2)*t) * D.layer x t) =
      Real.exp (z*x) * ∫ y in Ioo 0 D.L, Real.exp (-z*y-z^2*D.τ y) * D.mass y := by
  let G := fun y t => Real.exp (-(z^2)*t) * ray (y-x) (t-D.τ y) * D.mass y
  have hg : Integrable (Function.uncurry G) ((volume.restrict (Ioo 0 D.L)).prod volume) :=
    D.layer_integrable hx hz
  have he (t : ℝ) : Real.exp (-(z^2)*t) * D.layer x t = ∫ y in Ioo 0 D.L, G y t := by
    rw [layer, ← integral_const_mul]
    simp only [G, mul_assoc]
  simp_rw [he]
  refine ⟨hg.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hg, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  dsimp only [G]
  rw [integral_mul_const, (shifted_ray (sub_pos.mpr (hx.trans hy.1)) hz (D.τ y)).2,
    ← mul_assoc, ← Real.exp_add]
  ring_nf

private theorem layer_cont (hx : x < 0) : Continuous (D.layer x) := by
  obtain ⟨C, _, hC⟩ := ray_bound (neg_pos.mpr hx)
  unfold layer
  refine continuous_of_dominated
    (F := fun t y => ray (y-x) (t-D.τ y) * D.mass y)
    ?_ ?_ (D.int.norm.const_mul C) ?_
  · intro t
    exact ((ray_measurable.comp ((measurable_id.sub measurable_const).prodMk
      (measurable_const.sub D.meas))).mul D.mass_meas).aestronglyMeasurable
  · intro t
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC (y-x) (by linarith [hy.1]) _) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    apply Continuous.mul _ continuous_const
    rw [continuous_iff_continuousAt]
    intro t
    exact (ray_cont (u := t-D.τ y) (sub_pos.mpr (hx.trans hy.1))).comp
      (f := fun s => (y-x,s-D.τ y)) (by fun_prop)

/-- The Laplace law determines the potential first at negative positions,
then throughout the exterior by analytic continuation in space. -/
theorem exterior (h : D.Lap) : D.Exterior := by
  apply D.exterior_of_negative
  intro t x _ hx
  have hd := sub_pos.mpr (hx.trans D.Lpos)
  let f := fun u => D.M * ray (D.L-x) u - D.layer x u
  have hc : Continuous f := by
    refine Continuous.sub (continuous_const.mul ?_) (D.layer_cont hx)
    rw [continuous_iff_continuousAt]
    intro u
    exact (ray_cont (u := u) hd).comp (f := fun s => (D.L-x,s)) (by fun_prop)
  have hz (u : ℝ) (hu : u ≤ 0) : f u = 0 := by
    have hy (y : ℝ) : ray (y-x) (u-D.τ y) = 0 :=
      ray_zero (sub_nonpos.mpr (hu.trans (D.nonneg _))) _
    simp only [f, ray_zero hu, mul_zero, layer, hy, zero_mul, integral_zero, sub_zero]
  have hi : Integrable f := by
    have h₁ : Integrable (ray (D.L-x)) := by
      simpa using (full_ray hd (le_refl (0:ℝ))).1
    have h₂ : Integrable (D.layer x) := by
      simpa using (D.layer_lap hx (le_refl (0:ℝ))).1
    exact (h₁.const_mul D.M).sub h₂
  have he : ∀ᶠ z : ℝ in atTop, (∫ u, Real.exp (-(z^2)*u) * f u) = 0 := by
    filter_upwards [h, eventually_ge_atTop (0:ℝ)] with z hL hz'
    obtain ⟨h₁, he₁⟩ := full_ray hd hz'
    obtain ⟨h₂, he₂⟩ := D.layer_lap hx hz'
    simp only [f, mul_sub, mul_left_comm (Real.exp _ ) D.M]
    rw [integral_sub (h₁.const_mul D.M) h₂, integral_const_mul, he₁, he₂, ← hL,
      show -z*(D.L-x) = z*x + -z*D.L by ring, Real.exp_add]
    ring
  exact sub_eq_zero.mp (lap_unique hc hz hi he t)

end Data
end
end MathFin.BlackScholes.AmericanPut.Hyper.Wall
