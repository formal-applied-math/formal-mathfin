/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Maturity
public import MathFin.Models.BlackScholes.American.Stopping.Bermudan.AmericanWaiting
public import MathFin.Models.BlackScholes.American.Stopping.Regularity.ContinuationSlice

/-!
# A weak carry bound for every positive maturity

Waiting for a deterministic time and accepting the intrinsic value gives
a lower bound on the option price. At the stopping level the right derivative
of that lower bound is nonpositive.

## Main results

* `weak_carry`: for `k > 0`, `h ≥ 0` and `t > 0`, `h * canonicalStockBoundary k h t ≤ k`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, dividend carry, stopping boundary, MSC 60G40, MSC 35R35,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper

open Stopping Boundary MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

variable {k h t : ℝ}

private lemma heat_intrinsic_lower (x s : ℝ) (hs : 0 ≤ s) :
    1 - Real.exp x * Real.exp s ≤
      brownianHeatFlow putPayoff (2*s).toNNReal x := by
  let u := (2*s).toNNReal
  have hu : (u : ℝ) = 2*s := Real.coe_toNNReal _ (by positivity)
  have hm := mgf_gaussianReal (hasLaw_brownian_eval (t := u)) 1
  have hp : 0 < mgf (brownian u) gaussianLimit 1 := hm.symm ▸ Real.exp_pos _
  have hi := mgf_pos_iff.mp hp
  simp only [mgf, one_mul, one_pow, mul_one, zero_add] at hm hi
  have he : ∫ w, Real.exp (brownian u w) ∂gaussianLimit = Real.exp s := by
    rw [hm, hu]
    ring_nf
  have hlin := (integrable_const (1:ℝ)).sub (hi.const_mul (Real.exp x))
  have hl : (∫ w, 1 - Real.exp x * Real.exp (brownian u w) ∂gaussianLimit) =
      1 - Real.exp x * Real.exp s := by
    rw [integral_sub (integrable_const _) (hi.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul, he]
  rw [← hl]
  have hval : Integrable (fun w => putPayoff (x + brownian u w)) gaussianLimit := by
    simp only [putPayoff, Real.exp_add]
    exact hlin.sup (integrable_const 0)
  apply integral_mono hlin hval
  intro w
  simp only [putPayoff, Real.exp_add]
  exact le_max_left _ _

private lemma carry_wait (hk : 0 ≤ k) (x : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Real.exp (-k*s) - Real.exp x * Real.exp (-h*s) ≤
      canonicalPrice k h x t.toNNReal := by
  have hw := canonicalPrice_wait (h := h) hk s.toNNReal 0 x
  simp only [add_zero, NNReal.coe_zero, Real.coe_toNNReal _ hs, canonicalPrice_initial hk] at hw
  refine le_trans ?_ (hw.trans (canonicalPrice_monotone_time hk x (Real.toNNReal_mono hst)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (heat_intrinsic_lower (x + (k-h-1)*s) s hs) (Real.exp_pos _).le)
  rw [mul_sub, mul_one, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact le_of_eq (by ring_nf)

/-- At every positive maturity the dividend carry at the canonical
stopping boundary is at most the interest on the unit strike. -/
theorem weak_carry (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    h * canonicalStockBoundary k h t ≤ k := by
  let S := canonicalStockBoundary k h t
  have hS : 0 < S := (floor_pos hk h).trans_le (stock_floor hk hh ht)
  have hS1 : S < 1 := by
    have hlt := canonicalStockBoundary_lt_one (k := k) (h := h) hk.le
      (Real.toNNReal_pos.mpr ht)
    rw [Real.coe_toNNReal t ht.le] at hlt
    exact hlt
  have hiff := canonicalPrice_contact_iff (h := h) hk.le (Real.log S)
    (T := t.toNNReal) (Real.toNNReal_pos.mpr ht)
  rw [Real.coe_toNNReal t ht.le] at hiff
  have hcontact := hiff.mpr (Real.exp_log hS).le
  rw [putPayoff, Real.exp_log hS, max_eq_left (sub_nonneg.mpr hS1.le)] at hcontact
  let g (s : ℝ) := Real.exp (-k*s) - S * Real.exp (-h*s)
  have hd : HasDerivAt g (-k - S * (-h)) 0 := by
    have h₁ := ((hasDerivAt_id' (0:ℝ)).const_mul (-k)).exp
    have h₂ := ((hasDerivAt_id' (0:ℝ)).const_mul (-h)).exp
    simpa only [g, Pi.sub_def, mul_zero, Real.exp_zero, mul_one, one_mul] using!
      h₁.sub (h₂.const_mul S)
  have hnonpos : -k - S * (-h) ≤ 0 := by
    apply le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE 0))
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    have hw := carry_wait (h := h) hk.le (Real.log S) hs.1.le hs.2.le
    rw [Real.exp_log hS, hcontact] at hw
    rw [slope_def_field, sub_zero]
    apply div_nonpos_of_nonpos_of_nonneg _ hs.1.le
    apply sub_nonpos.mpr
    simpa only [g, mul_zero, Real.exp_zero, mul_one] using hw
  change h * S ≤ k
  linarith

end MathFin.BlackScholes.AmericanPut.Hyper
