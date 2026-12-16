/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Balance.CanonicalMaster
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.WeakCarry
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Balance.PickKernel

/-!
# The first-sheet sign for dividends at most the rate

A condition on the normalized phase gives a strictly positive imaginary part at the endpoint.

## Main results

* `pick_below`

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups], `Hyper/PickSign.lean`.

## Tags

American put, complete monotonicity, Pick function, Laplace transform, MSC 44A10, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper

open Stopping Set MeasureTheory

/-! # The sign of the first sheet at a purely imaginary argument

At the phase π the explicit exponential has zero imaginary part.
The source and the integrated Taylor remainder then contribute with
the same sign, strictly so for the source.
-/

variable {k h p : ℝ}

private theorem pick_parameters (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k) :
    1 ≤ negativeRootMagnitude k h ∧
      (negativeRootMagnitude k h - 1) * Real.exp (-Real.log (floorBoundary k h)) ≤ negativeRootMagnitude k h := by
  have hb := perpetualExponent_pos (h := h) hk
  have hf := floor_pos hk h
  constructor
  · have ht := mul_nonneg hh hf.le
    rw [balance_floor_gamma hk h] at ht
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ht hb)
  · rw [Real.exp_neg, Real.exp_log hf, ← div_eq_mul_inv, div_le_iff₀ hf]
    apply le_of_mul_le_mul_left _ hb
    rw [← balance_floor_gamma hk h, ← mul_assoc, balance_beta_gamma hk h]
    exact mul_le_mul_of_nonneg_right hhk hf.le

private theorem pick_source_im
    (hpA : p*(-Real.log (floorBoundary k h)) = Real.pi)
    (hs : (qKernel (negativeRootMagnitude k h) ((p:ℂ)*Complex.I - speed k h)
      ((-Real.log (floorBoundary k h) : ℝ) : ℂ)).im < 0) :
    0 < (balanceEntire k h ((p:ℂ)*Complex.I - speed k h)).im := by
  have he : p * Real.log (floorBoundary k h) = -Real.pi := by linarith
  rw [Complex.ofReal_neg] at hs
  rw [balanceEntire, Complex.sub_im, Complex.div_ofReal_im, Complex.exp_im]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.sub_im, Complex.I_im, zero_mul, mul_zero, add_zero, zero_add, mul_one, sub_zero,
    he, Real.sin_neg, Real.sin_pi, neg_zero, zero_div]
  exact sub_pos.mpr hs

private theorem pick_remainder_im (hk : 0 < k) (hh : 0 ≤ h) {A : ℝ}
    (ha : ∀ t, 0 < t → (logGap k h t).re ≤ A)
    (hp : 0 < p) (hpv : p < speed k h)
    (hs : ∀ x : ℝ, 0 ≤ x → x ≤ A →
      (qKernel (negativeRootMagnitude k h) ((p:ℂ)*Complex.I - speed k h) x).im ≤ 0) :
    (remainderTransform k h (negativeRootMagnitude k h) 1 ((p:ℂ)*Complex.I - speed k h)
      ((speed k h ^ 2 + p ^ 2 : ℝ) : ℂ)).im ≤ 0 := by
  let ξ := speed k h ^ 2 + p ^ 2
  let r := (p:ℂ)*Complex.I - speed k h
  have hξ : (ξ:ℂ).re < ((1 + 1 : ℕ) : ℝ) * speed k h ^ 2 := by
    rw [Complex.ofReal_re]
    norm_num [ξ]
    nlinarith
  have hi := qRem_rate_integrable hk hh (negativeRootMagnitude k h) r 1 hξ
  unfold remainderTransform rateTransform
  rw [show Complex.im = RCLike.im (K := ℂ) from rfl, ← integral_im hi]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  let x := canonicalLogBoundary k h t - Real.log (floorBoundary k h)
  have hx : 0 ≤ x := sub_nonneg.mpr (log_floor_strict hk hh ht).le
  have hxA : x ≤ A := by
    simpa [x, logGap, maturityLogBoundary] using ha t ht
  have he : logGap k h t = (x:ℂ) := (Complex.ofReal_sub _ _).symm
  have hq : q (negativeRootMagnitude k h) r 1 = 1 := by simp [q, weight]
  change (rateKernel (fun y ↦ qRem (negativeRootMagnitude k h) r (logGap k h y) 1) ξ t).im ≤ 0
  rw [rateKernel, he, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  simp only [qRem, Finset.Icc_self, Finset.sum_singleton, hq, one_mul, pow_one,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.sub_im, sub_zero,
    zero_mul, add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hs x hx hxA)

theorem pick_first_positive
    (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k)
    (hp : 0 < p) (hpv : p < speed k h) (hpA : p*(-Real.log (floorBoundary k h)) = Real.pi) :
    0 < (firstSheet k h (balanceEntire k h) ((p:ℂ)*Complex.I)).im := by
  obtain ⟨hg,hm⟩ := pick_parameters hk hh hhk
  have hA : 0 < -Real.log (floorBoundary k h) :=
    pos_of_mul_pos_right (hpA.symm ▸ Real.pi_pos) hp.le
  have hs := pick_source_im hpA
    (pick_kernel_strict (v := speed k h) hg hp hA hpA hm)
  have hr := pick_remainder_im hk hh (A := -Real.log (floorBoundary k h))
    (by
      intro t ht
      simp only [logGap, maturityLogBoundary, Complex.sub_re, Complex.ofReal_re]
      linarith [weak_log_neg hk hh ht]) hp hpv
    (fun _ hx hxA ↦ pick_kernel_im hg hp hA hpA hm hx hxA)
  have hξ : (speed k h : ℂ)^2 - ((p:ℂ)*Complex.I)^2 =
      ((speed k h ^ 2 + p ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  rw [firstSheet, hξ, Complex.sub_im, Complex.div_ofReal_im]
  exact sub_pos.mpr (hr.trans_lt (div_pos hs (by positivity)))

/-- A frequency strictly inside the first cut where the imaginary part
has the sign forbidden to a nonnegative mixture. -/
def PickViolation (k h : ℝ) : Prop :=
  ∃ p : ℝ, 0 < p ∧ p < speed k h ∧
    0 < (firstSheet k h (balanceEntire k h) ((p : ℂ)*Complex.I)).im

theorem pick_below (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k)
    (hphase : Real.pi < speed k h * (-Real.log (floorBoundary k h))) :
    PickViolation k h := by
  let p := Real.pi / (-Real.log (floorBoundary k h))
  have hA : 0 < -Real.log (floorBoundary k h) := pos_of_mul_pos_right
    (Real.pi_pos.trans hphase) (speed_pos hk h).le
  have hp : 0 < p := div_pos Real.pi_pos hA
  have hv : p < speed k h := (div_lt_iff₀ hA).mpr hphase
  exact ⟨p, hp, hv, pick_first_positive hk hh hhk hp hv (div_mul_cancel₀ _ hA.ne')⟩

/-- Above the interest rate the effective starting distance A is smaller
than the full distance T. Opposite points in [A,T] contribute with
opposite signs and the more distant one has the greater weight. -/

end

end MathFin.BlackScholes.AmericanPut.Hyper
