/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Estimates
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp

/-! # Uniform control of the history before the continuation point

Integral and pointwise bounds for the old history majorant
`oldMajor R u = (min u 1 + small R) / (R + u)^{3/2}` by a multiple of `shape R`, uniform in the
radius `R > 0`.

## Main results

* `Data.oldMajor_int`: for `a > 0` there is `C > 0` such that for every `R > 0`,
  `∫ u in (0, a), oldMajor R u ≤ C * shape R` and `oldMajor R u ≤ C * shape R` for `u ≥ a`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

history integral, majorant, weights, heat kernel, MSC 35R35, MSC 35K10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall.Data
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

private theorem oldMajor_integrable {R a : ℝ} (hR : 0 < R) :
    IntegrableOn (oldMajor R) (Ioo 0 a) := by
  have hc : ContinuousOn (oldMajor R) (Icc 0 a) := by
    unfold oldMajor amp
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro u hu
    exact (amp_pos (by linarith [hu.1] : 0 < R+u)).ne'
  exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private theorem oldMajor_small {R a : ℝ} (ha : 0 < a) (hR : 0 < R) (h : R ≤ 1) :
    (∫ u in Ioo 0 a, oldMajor R u) ≤ 2 * Real.sqrt (1+a) + 2 := by
  let g := fun u : ℝ => 2 * Real.sqrt (R+u) - 2 * Real.sqrt R / Real.sqrt (R+u)
  let f := fun u : ℝ => (R + u + Real.sqrt R) / amp (R+u)
  have hg : ContinuousOn g (Icc 0 a) := by
    unfold g
    apply ContinuousOn.sub (by fun_prop)
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro u hu
    exact (Real.sqrt_pos.mpr (by linarith [hu.1] : 0 < R+u)).ne'
  have hd : ∀ u ∈ Ioo 0 a, HasDerivAt g (f u) u := by
    intro u hu
    have hru := add_pos hR hu.1
    have hp := Real.sqrt_pos.mpr hru
    have hs := ((hasDerivAt_id' u).const_add R).sqrt hru.ne'
    convert! (hs.const_mul 2).sub ((hasDerivAt_const u (2*Real.sqrt R)).div hs hp.ne') using 1
    unfold f amp
    field_simp
    ring_nf
    simp only [Real.sq_sqrt hru.le]
    ring
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hg hd
    (fun u hu => div_nonneg (by linarith [hu.1,Real.sqrt_nonneg R]) (amp_pos (add_pos hR hu.1)).le)
  have hb := setIntegral_mono_on (oldMajor_integrable (a := a) hR)
    (hi.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo (by
      intro u hu
      unfold oldMajor small f
      rw [min_eq_left h]
      exact div_le_div_of_nonneg_right (by linarith [min_le_left u 1])
        (amp_pos (add_pos hR hu.1)).le)
  rw [← integral_Ioc_eq_integral_Ioo (f := f), ← intervalIntegral.integral_of_le ha.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hg hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr hi)] at hb
  apply hb.trans
  unfold g
  rw [add_zero, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hR).ne']
  linarith [Real.sqrt_le_sqrt (show R+a ≤ 1+a by linarith), Real.sqrt_nonneg R,
    show 0 ≤ 2 * Real.sqrt R / Real.sqrt (R+a) by positivity]

private theorem oldMajor_below {R u t : ℝ} (ht : 0 < t) (htu : t ≤ R+u) :
    oldMajor R u ≤ 2 / amp t := by
  have hs : small R ≤ 1 := by
    simpa only [small, Real.sqrt_one] using Real.sqrt_le_sqrt (min_le_right R 1)
  exact div_le_div₀ (by norm_num) (by linarith [min_le_right u 1])
    (amp_pos ht) (amp_mono ht.le htu)

private theorem oldMajor_large {R : ℝ} (h : 1 ≤ R) {u : ℝ} (hu : 0 ≤ u) :
    oldMajor R u ≤ 8 * shape R := by
  have hR := zero_lt_one.trans_le h
  apply (oldMajor_below hR (le_add_of_nonneg_right hu)).trans
  have hs : Real.sqrt (1+R) ≤ 2 * Real.sqrt R := by
    nlinarith [Real.sqrt_nonneg R, Real.sqrt_nonneg (1+R), Real.sq_sqrt hR.le,
      Real.sq_sqrt (by positivity : 0 ≤ 1+R)]
  rw [shape, ← div_eq_mul_inv, div_le_div_iff₀ (amp_pos hR) (amp_pos (by positivity))]
  unfold amp
  nlinarith [mul_le_mul (show 1+R ≤ 2*R by linarith) hs
    (Real.sqrt_nonneg _) (by positivity)]

theorem oldMajor_int {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 0 < R →
    (∫ u in Ioo 0 a, oldMajor R u) ≤ C * shape R ∧
      ∀ u, a ≤ u → oldMajor R u ≤ C * shape R := by
  let C := max ((2*Real.sqrt (1+a) + 2) / shape 1) ((2 / amp a) / shape 1)
  let B := max C (8 * (1+a))
  have hB : 0 < B := lt_of_lt_of_le (by positivity) (le_max_right C _)
  refine ⟨B,hB,?_⟩
  intro R hR
  rcases le_total R 1 with h | h
  · have hs := shape_pos zero_le_one
    have hb := mul_le_mul_of_nonneg_left (shape_anti hR.le h) hB.le
    constructor
    · exact (oldMajor_small ha hR h).trans
        (((div_le_iff₀ hs).mp ((le_max_left _ _).trans (le_max_left C _))).trans hb)
    · intro u hu
      exact (oldMajor_below ha (by linarith : a ≤ R+u)).trans
        (((div_le_iff₀ hs).mp ((le_max_right _ _).trans (le_max_left C _))).trans hb)
  · have hb : 8 * (1+a) ≤ B := le_max_right _ _
    constructor
    · have hcomp := setIntegral_mono_on (oldMajor_integrable (a := a) hR)
        ((integrableOn_const (C := 8 * shape R)
          (isCompact_Icc (a:=0) (b:=a)).measure_ne_top).mono_set Ioo_subset_Icc_self)
        measurableSet_Ioo
        (fun u hu => oldMajor_large h hu.1.le)
      rw [setIntegral_const, Real.volume_real_Ioo_of_le ha.le, sub_zero, smul_eq_mul] at hcomp
      apply hcomp.trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (shape_pos hR.le).le
    · intro u hu
      exact (oldMajor_large h (ha.le.trans hu)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (shape_pos hR.le).le)

end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall.Data
