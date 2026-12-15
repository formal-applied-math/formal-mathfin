/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Init
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

/-!
# The complex square root on the closed upper half-plane and real line

## Main results

* `continuousWithinAt_sqrt_sub_affine` gives the closed upper-half-plane trace.
* `contDiffAt_sqrt_real_sub` gives smoothness along a real affine line off zero.
* `I_mul_sqrt_eq_sqrt_neg_of_im_neg` gives the rotation on the lower half-plane.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

complex square root, half-plane, boundary trace
-/

@[expose] public section

namespace MathFin

open MeasureTheory Set Filter Complex
open scoped Topology ComplexOrder ContDiff
noncomputable section

/-- The principal square root is continuous along an affine closed upper half-plane. -/
theorem continuousWithinAt_sqrt_sub_affine (r : ℝ) {e x : ℝ} (he : 0 ≤ e) :
    ContinuousWithinAt
      (fun p : ℝ × ℝ => Complex.sqrt ((r:ℂ) - ((p.2:ℂ) - p.1 * Complex.I)))
      (Ici 0 ×ˢ univ) (e,x) := by
  let W := fun p : ℝ × ℝ => (r:ℂ) - ((p.2:ℂ) - p.1 * Complex.I)
  let F := fun p => (Real.sqrt ((‖W p‖ + (W p).re)/2) : ℂ) +
    (Real.sqrt ((‖W p‖ - (W p).re)/2) : ℂ) * Complex.I
  have hW : Continuous W := by unfold W; fun_prop
  have hF : Continuous F := by unfold F; fun_prop
  refine hF.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ ⟨he, mem_univ _⟩
  filter_upwards [self_mem_nhdsWithin] with p hp
  have him : 0 ≤ (W p).im := by simpa [W] using (show 0 ≤ p.1 from hp.1)
  change Complex.sqrt (W p) = F p
  rw [Complex.sqrt_eq_real_add_ite, ite_eq_left him, one_mul]

/-- The complex square root of a real affine argument is smooth away from zero. -/
theorem contDiffAt_sqrt_real_sub {r x : ℝ} (hne : x ≠ r) :
    ContDiffAt ℝ ∞ (fun t : ℝ => Complex.sqrt ((r:ℂ) - t)) x := by
  have ho : ContDiff ℝ ∞ (fun t : ℝ => (t:ℂ)) := Complex.ofRealCLM.contDiff
  rcases hne.lt_or_gt with h | h
  · have hs : ContDiffAt ℝ ∞ (fun t : ℝ => Real.sqrt (r-t)) x :=
      (contDiffAt_const.sub contDiffAt_id).sqrt (sub_ne_zero.mpr h.ne')
    apply (ho.contDiffAt.comp x hs).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    rw [← Complex.ofReal_sub, Complex.sqrt_of_nonneg
      (by exact_mod_cast (show 0 ≤ r-t from sub_nonneg.mpr (le_of_lt ht))), Complex.ofReal_re]
    rfl
  · have hs : ContDiffAt ℝ ∞ (fun t : ℝ => Real.sqrt (t-r)) x :=
      (contDiffAt_id.sub contDiffAt_const).sqrt (sub_ne_zero.mpr h.ne')
    have hc : ContDiffAt ℝ ∞ (fun t : ℝ => Complex.I * Real.sqrt (t-r)) x :=
      contDiffAt_const.mul (ho.contDiffAt.comp x hs)
    apply hc.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht
    have hpos : 0 ≤ ((t-r:ℝ):ℂ) := by
      exact_mod_cast (show 0 ≤ t-r from sub_nonneg.mpr (le_of_lt ht))
    rw [← Complex.ofReal_sub, ← neg_sub, Complex.ofReal_neg, Complex.sqrt_neg_of_nonneg hpos,
      Complex.sqrt_of_nonneg hpos, Complex.ofReal_re]

/-- On the lower half-plane, multiplication by `I` rotates the principal square root. -/
theorem I_mul_sqrt_eq_sqrt_neg_of_im_neg {w : ℂ} (hw : w.im < 0) :
    Complex.I * Complex.sqrt w = Complex.sqrt (-w) := by
  have hne : w ≠ 0 := by
    intro he
    rw [he,Complex.zero_im] at hw
    exact lt_irrefl _ hw
  have hlog : Complex.log (-w)/2 = (Real.pi : ℂ)/2 * Complex.I + Complex.log w/2 := by
    unfold Complex.log
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hw,norm_neg,Complex.ofReal_add]
    ring
  rw [sqrt_eq_exp hne,sqrt_eq_exp (neg_ne_zero.mpr hne),hlog,
    Complex.exp_add,Complex.exp_pi_div_two_mul_I]

end
end MathFin
