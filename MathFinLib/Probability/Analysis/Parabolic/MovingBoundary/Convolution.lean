/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.ConvolutionBase

/-! # A convolution bound uniform in the radial scale

The convolution of the weights `fringe` and `shape` along a segment of length `R`, rescaled to
`(0, 1)`, is bounded by a fixed multiple of `small R * shape R`. The constant does not depend on
`R`.

## Main results

* `radial_convolution`: there is `C > 0` such that for every `R > 0` the function
  `s ↦ fringe ((1 - s) R) * shape (s R)` is integrable on `(0, 1)` and
  `R * ∫ s in (0, 1), fringe ((1 - s) R) * shape (s R) ≤ C * small R * shape R`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

convolution bound, weights, heat kernel, MSC 35K10, MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- Both radial weights are dominated by the derivative of
`8 √r / (1 + √r)`. This primitive controls both endpoints uniformly. -/
private def major (r : ℝ) := 4 / (Real.sqrt r * (1 + Real.sqrt r)^2)

private theorem major_int {R : ℝ} (hR : 0 < R) :
    IntervalIntegrable major volume 0 R ∧
      (∫ r in (0:ℝ)..R, major r) ≤ 8 * small R := by
  let g := fun r : ℝ => 8 * Real.sqrt r / (1 + Real.sqrt r)
  have hc : ContinuousOn g (Icc 0 R) := by
    unfold g
    exact ((continuous_const.mul Real.continuous_sqrt).div
      (continuous_const.add Real.continuous_sqrt)
      (fun r => (by positivity : 1 + Real.sqrt r ≠ 0))).continuousOn
  have hd : ∀ r ∈ Ioo 0 R, HasDerivAt g (major r) r := by
    intro r hr
    have hs := (hasDerivAt_id' r).sqrt hr.1.ne'
    have hp := Real.sqrt_pos.mpr hr.1
    convert! (hs.const_mul 8).div (hs.const_add 1) (by positivity) using 1
    unfold major
    field_simp
    ring
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr
    (intervalIntegral.integrableOn_deriv_of_nonneg hc hd (fun _ _ => by unfold major; positivity))
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hc hd hi]
  simp only [g, Real.sqrt_zero, mul_zero, zero_div, sub_zero, small]
  rcases le_total R 1 with h | h
  · rw [min_eq_left h]
    exact div_le_self (by positivity) (by linarith [Real.sqrt_nonneg R])
  · rw [min_eq_right h, Real.sqrt_one, div_le_iff₀ (by positivity)]
    linarith

private theorem major_scaled {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun s => major ((1-s)*R) + major (s*R)) (Ioo 0 1) ∧
      R * (∫ s in Ioo (0:ℝ) 1, major ((1-s)*R) + major (s*R)) ≤ 16 * small R := by
  obtain ⟨hi,hb⟩ := major_int hR
  have h₁ : IntervalIntegrable (fun s => major (s*R)) volume 0 1 := by
    simpa only [zero_div, div_self hR.ne'] using hi.comp_mul_right (c := R)
  have h₂ : IntervalIntegrable (fun s => major ((1-s)*R)) volume 0 1 := by
    simpa only [sub_zero, sub_self] using (h₁.comp_sub_left 1).symm
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (h₂.add h₁)).mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add h₂ h₁,
    intervalIntegral.integral_comp_sub_left (fun s => major (s*R)) 1,
    sub_self, sub_zero, ← two_mul, mul_left_comm, ← smul_eq_mul R,
    intervalIntegral.smul_integral_comp_mul_right, zero_mul, one_mul]
  linarith

private theorem weight_bounds {r : ℝ} (hr : 0 < r) :
    shape r ≤ fringe r ∧ fringe r ≤ major r := by
  have hs := Real.sqrt_pos.mpr hr
  by_cases h : r ≤ 1
  · have h₁ : Real.sqrt r ≤ 1 := by simpa using Real.sqrt_le_sqrt h
    have he : fringe r = 1 / Real.sqrt r := by
      rw [fringe, min_eq_left h, amp]
      field_simp
    rw [he]
    refine ⟨(shape_le hr.le).trans (one_le_div hs |>.mpr h₁), ?_⟩
    rw [major, div_le_div_iff₀ hs (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show (1 + Real.sqrt r)^2 ≤ 4 by nlinarith) hs.le]
  · have h₁ : 1 ≤ Real.sqrt r := by simpa using Real.sqrt_le_sqrt (le_of_not_ge h)
    rw [fringe, min_eq_right (le_of_not_ge h)]
    constructor
    · rw [one_div]
      exact inv_anti₀ (amp_pos hr) (amp_mono hr.le (by linarith))
    · rw [major, div_le_div_iff₀ (amp_pos hr) (by positivity), amp]
      have h₂ : (1 + Real.sqrt r)^2 ≤ 4*r := by nlinarith [Real.sq_sqrt hr.le]
      nlinarith [mul_le_mul_of_nonneg_left h₂ hs.le]

private theorem amp_compare {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (h : 1+R ≤ 4*r) :
    (amp r)⁻¹ ≤ 8 * shape R := by
  have hs : Real.sqrt (1+R) ≤ 2*Real.sqrt r := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1+R), Real.sq_sqrt hr.le,
      Real.sqrt_nonneg (1+R), Real.sqrt_nonneg r]
  rw [shape, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (amp_pos hr) (amp_pos (by positivity))]
  unfold amp
  nlinarith [mul_le_mul h hs (Real.sqrt_nonneg _) (by positivity)]

private theorem radial_pointwise {u v R : ℝ} (hu : 0 < u) (hv : 0 < v) (he : u+v = R) :
    fringe u * shape v ≤ 8 * shape R * (major u + major v) := by
  have hR := he ▸ add_pos hu hv
  have hm := weight_bounds hu
  have hn := weight_bounds hv
  have hu' := (fringe_pos hu).le.trans hm.2
  have hv' := (fringe_pos hv).le.trans hn.2
  by_cases h : 1+R ≤ 4*(1+v)
  · rw [mul_comm (fringe u)]
    exact mul_le_mul (amp_compare (by positivity : 0 < 1+v) hR h)
      (hm.2.trans (le_add_of_nonneg_right hv')) (fringe_pos hu).le
      (mul_nonneg (by norm_num) (shape_pos hR.le).le)
  · have h₁ : fringe u ≤ (amp u)⁻¹ := by
      rw [fringe, ← one_div]
      exact div_le_div_of_nonneg_right (min_le_right _ _) (amp_pos hu).le
    exact mul_le_mul (h₁.trans (amp_compare hu hR (by linarith)))
      ((hn.1.trans hn.2).trans (le_add_of_nonneg_left hu')) (shape_pos hv.le).le
      (mul_nonneg (by norm_num) (shape_pos hR.le).le)

theorem radial_convolution : ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 0 < R →
    IntegrableOn (fun s => fringe ((1-s)*R) * shape (s*R)) (Ioo 0 1) ∧
    R * (∫ s in Ioo 0 1, fringe ((1-s)*R) * shape (s*R)) ≤ C * small R * shape R := by
  refine ⟨128, by norm_num, ?_⟩
  intro R hR
  let f := fun s : ℝ => fringe ((1-s)*R) * shape (s*R)
  let g := fun s : ℝ => 8 * shape R * (major ((1-s)*R) + major (s*R))
  have hfg (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : ‖f s‖ ≤ g s := by
    have hu := mul_pos (sub_pos.mpr hs.2) hR
    have hv := mul_pos hs.1 hR
    rw [Real.norm_of_nonneg (mul_pos (fringe_pos hu) (shape_pos hv.le)).le]
    exact radial_pointwise hu hv (by ring)
  obtain ⟨hi,hh⟩ := major_scaled hR
  have hg : IntegrableOn g (Ioo 0 1) := hi.const_mul (8 * shape R)
  have hm : Measurable f := by unfold f fringe shape amp; fun_prop
  have hf : IntegrableOn f (Ioo 0 1) :=
    hg.mono' hm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioo).mono hfg)
  refine ⟨hf, ?_⟩
  have h := setIntegral_mono_on hf hg measurableSet_Ioo
    (fun s hs => (le_abs_self (f s)).trans (hfg s hs))
  apply (mul_le_mul_of_nonneg_left h hR.le).trans
  unfold g
  rw [integral_const_mul, mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hh
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (shape_pos hR.le).le)).trans_eq
  ring

end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
