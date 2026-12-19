/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.RayLap
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Concentration of the time kernel at a layer crossing

As the displacement `e` tends to `0` from above, the time density `ray e` concentrates at time
zero. Integrated over a time interval `(a, b)` with `0 < a`, the layer integral
`∫ y in (0, L), ray e (t - τ y) * mass y` therefore converges to the mass of the layers that the
gap crosses during `(a, b)`.

## Main results

* `Data.pulse`: for `0 < a < b`, as `e → 0⁺`,
  `∫ t in (a, b), ∫ y in (0, L), ray e (t - τ y) * mass y → ∫ y in (F b, F a), mass y`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

heat kernel, approximate identity, layer mass, hitting time, MSC 35K10, MSC 35R35, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

variable {a b e : ℝ}

private theorem pulse_scale (he : 0 < e) (x : ℝ) : e^2 * ray e (e^2*x) = ray 1 x := by
  rcases le_or_gt x 0 with hx|hx
  · rw [ray_zero (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx), ray_zero hx, mul_zero]
  have he2 := pow_pos he 2
  rw [ray_eq (mul_pos he2 hx), ray_eq hx, Real.sqrt_mul he2.le, Real.sqrt_sq he.le]
  rw [show -(e^2) / (4 * (e^2*x)) = -((1:ℝ)^2) / (4*x) by field_simp]
  field_simp

private theorem pulse_integral (a b c : ℝ) (he : 0 < e) :
    (∫ t in Ioo a b, ray e (t-c)) =
      ∫ x : ℝ, if e^2*x+c ∈ Ioo a b then ray 1 x else 0 := by
  let f := (Ioo a b).indicator (fun t => ray e (t-c))
  rw [← integral_indicator measurableSet_Ioo, ← integral_add_right_eq_self f c]
  have h := Measure.integral_comp_mul_left (fun t => f (t+c)) (e^2)
  rw [abs_of_pos (inv_pos.mpr (pow_pos he 2)), smul_eq_mul,
    ← div_eq_inv_mul, eq_div_iff (pow_pos he 2).ne', mul_comm] at h
  rw [← h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : e^2*x+c ∈ Ioo a b
  · simp only [f,indicator_of_mem hx, add_sub_cancel_right, ite_eq_left hx,pulse_scale he]
  · simp only [f,indicator_of_notMem hx,ite_eq_right hx,mul_zero]

private theorem pulse_density (he : 0 < e) :
    Integrable (ray e) ∧ (∫ t, ray e t) = 1 := by
  have h : IntegrableOn (ray e) (Ioi 0) ∧ (∫ t in Ioi 0, ray e t) = 1 := by
    simpa using ray_lap he (le_refl (0 : ℝ))
  have hs : (Ioi 0).indicator (ray e) = ray e := by
    apply indicator_eq_self.mpr
    intro x hx
    exact lt_of_not_ge fun hle => hx (ray_zero hle e)
  exact ⟨hs ▸ h.1.integrable_indicator measurableSet_Ioi, by
    rw [← integral_indicator measurableSet_Ioi, hs] at h
    exact h.2⟩

private theorem pulse_bound (a b c : ℝ) (he : 0 < e) :
    (∫ t in Ioo a b, ray e (t-c)) ≤ 1 := by
  have h := pulse_density he
  refine (setIntegral_le_integral (h.1.comp_sub_right c)
    (Eventually.of_forall fun t => ray_nonneg he.le (t-c))).trans_eq ?_
  exact (integral_sub_right_eq_self (ray e) c).trans h.2

private theorem pulse_at {c : ℝ} (hca : c ≠ a) (hcb : c ≠ b) :
    Tendsto (fun e : ℝ => ∫ t in Ioo a b, ray e (t-c)) (𝓝[>] 0)
      (𝓝 (if c ∈ Ioo a b then (1:ℝ) else 0)) := by
  let f (e x : ℝ) := if e^2*x+c ∈ Ioo a b then ray 1 x else 0
  let g (x : ℝ) := if c ∈ Ioo a b then ray 1 x else 0
  have hg : (∫ x, g x) = if c ∈ Ioo a b then (1:ℝ) else 0 := by
    by_cases h : c ∈ Ioo a b <;> simp [g,h,(pulse_density one_pos).2]
  rw [← hg]
  have he : Tendsto (fun e => ∫ x, f e x) (𝓝[>] 0) (𝓝 (∫ x, g x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (ray 1) _ _ (pulse_density one_pos).1
    · filter_upwards with x
      have ht : Tendsto (fun e : ℝ => e^2*x+c) (𝓝[>] 0) (𝓝 c) := by
        have h : Continuous (fun e : ℝ => e^2*x+c) := by fun_prop
        simpa using (h.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
      apply tendsto_const_nhds.congr'
      rcases lt_or_gt_of_ne hca with ha|ha
      · filter_upwards [ht.eventually_lt_const ha] with e he
        simp [g,f,mem_Ioo,not_lt.mpr ha.le,not_lt.mpr he.le]
      rcases lt_or_gt_of_ne hcb with hb|hb
      · filter_upwards [ht.eventually_const_lt ha,ht.eventually_lt_const hb] with e h₁ h₂
        simp [g,f,mem_Ioo,ha,hb,h₁,h₂]
      · filter_upwards [ht.eventually_const_lt hb] with e he
        simp [g,f,mem_Ioo,not_lt.mpr hb.le,not_lt.mpr he.le]
    · filter_upwards with e
      have hr : Measurable (ray 1) := ray_measurable.comp
        (measurable_const.prodMk measurable_id)
      exact (Measurable.ite (measurableSet_Ioo.preimage
        (show Measurable (fun x : ℝ => e^2*x+c) by fun_prop)) hr
        measurable_const).aestronglyMeasurable
    · filter_upwards with e
      filter_upwards with x
      have hx := ray_nonneg (show (0:ℝ) ≤ 1 by norm_num) x
      unfold f
      split <;> simp [Real.norm_of_nonneg hx,hx]
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (pulse_integral a b c he).symm

namespace Data

variable (D : Data)

private theorem pulse_norm (a b y : ℝ) (he : 0 < e) :
    (∫ t in Ioo a b, ‖ray e (t-D.τ y) * D.mass y‖) ≤ ‖D.mass y‖ := by
  simp_rw [norm_mul, Real.norm_of_nonneg (ray_nonneg he.le _)]
  rw [integral_mul_const]
  exact mul_le_of_le_one_left (norm_nonneg _) (pulse_bound a b _ he)

private theorem pulse_fubini (a b : ℝ) (he : 0 < e) :
    Integrable (fun z : ℝ × ℝ => ray e (z.1-D.τ z.2) * D.mass z.2)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo 0 D.L))) := by
  have hm : StronglyMeasurable (fun z : ℝ × ℝ => ray e (z.1-D.τ z.2) * D.mass z.2) := by
    apply Measurable.stronglyMeasurable
    exact (ray_measurable.comp (measurable_const.prodMk
      (measurable_fst.sub (D.meas.comp measurable_snd)))).mul (D.mass_meas.comp measurable_snd)
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with y
    exact (((pulse_density he).1.comp_sub_right (D.τ y)).mul_const (D.mass y)).integrableOn
  · exact D.int.norm.mono' hm.norm.integral_prod_left'.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact D.pulse_norm a b y he)

/-- A pulse measured in a fixed positive time interval selects exactly the
layers crossed there, up to the two null endpoints. -/
theorem pulse (D : Data) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun e : ℝ => ∫ t in Ioo a b, ∫ y in Ioo 0 D.L,
      ray e (t-D.τ y) * D.mass y) (𝓝[>] 0) (𝓝 (∫ y in Ioo (D.F b) (D.F a), D.mass y)) := by
  have hb := ha.trans hab
  let f (e y : ℝ) := ∫ t in Ioo a b, ray e (t-D.τ y) * D.mass y
  let g := (Ioo (D.F b) (D.F a)).indicator D.mass
  have hg : (∫ y in Ioo 0 D.L, g y) = ∫ y in Ioo (D.F b) (D.F a), D.mass y := by
    have hsub : Ioo (D.F b) (D.F a) ⊆ Ioo 0 D.L :=
      Ioo_subset_Ioo (D.pos hb).le (D.lt ha).le
    rw [show g = _ from rfl, setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right hsub]
  rw [← hg]
  have h : Tendsto (fun e => ∫ y in Ioo 0 D.L, f e y) (𝓝[>] 0)
      (𝓝 (∫ y in Ioo 0 D.L, g y)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖D.mass y‖) _ _ D.int.norm
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (volume.ae_ne (D.F a)),
        ae_restrict_of_ae (volume.ae_ne (D.F b))] with y hy hya hyb
      have hta : D.τ y ≠ a := fun h => hya (by rw [← h, D.hit hy.1 (h.symm ▸ ha)])
      have htb : D.τ y ≠ b := fun h => hyb (by rw [← h, D.hit hy.1 (h.symm ▸ hb)])
      have hm : D.τ y ∈ Ioo a b ↔ y ∈ Ioo (D.F b) (D.F a) := by
        rw [mem_Ioo,mem_Ioo,D.before hy.1 ha,D.east hy.1 hb,and_comm]
      unfold f g
      simp_rw [integral_mul_const]
      have hl := (pulse_at hta htb).mul_const (D.mass y)
      by_cases hy' : y ∈ Ioo (D.F b) (D.F a)
      · simpa only [hm,ite_eq_left hy',one_mul,indicator_of_mem hy'] using hl
      · simpa only [hm,ite_eq_right hy',zero_mul,indicator_of_notMem hy'] using hl
    · filter_upwards [self_mem_nhdsWithin] with e he
      exact (D.pulse_fubini a b he).integral_prod_right.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with e he
      filter_upwards with y
      exact norm_integral_le_integral_norm _ |>.trans (D.pulse_norm a b y he)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (integral_integral_swap (f := fun t y => ray e (t-D.τ y) * D.mass y)
    (D.pulse_fubini a b he)).symm

end Data
end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
