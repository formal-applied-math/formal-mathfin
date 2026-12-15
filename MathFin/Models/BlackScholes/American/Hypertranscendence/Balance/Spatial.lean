/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Balance.Data
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.WeakContact
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Spatial integration of the weighted premium equation

For the canonical American put, on the continuation interval the weighted time derivative
of the price minus the mass term is an exact spatial derivative of `balanceFlux`. Smooth fit
reduces the flux at the exercise boundary to the explicit source, and both integrands vanish
to its left, where the time derivative of the price is zero.

## Main results

* `balanceSource_deriv`: the derivative of `balanceSource`.
* `weak_contact_time_deriv`: at or below the exercise boundary the `deriv` of the price in
  time is `0`.
* `balance_spatial`: for `d` at most the boundary, `L > 0`, `t > 0` and an interval-integrable
  density, `∫ x in d..L` of the density equals
  `balanceRate * balanceMass + balanceFlux L t - balanceSource (b t)`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, smooth fit, weighted premium, MSC 35R35, MSC 44A10,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper

open Stopping Set MeasureTheory

variable {k h l d L t x : ℝ}

theorem balanceSource_deriv (hl : 1 < l) (k h x : ℝ) :
    HasDerivAt (balanceSource k h l) (Real.exp (-l*x) * (-k + h*Real.exp x)) x := by
  have h₁ := (((hasDerivAt_id' x).const_mul (-l)).exp).const_mul (k/l)
  have h₂ := (((hasDerivAt_id' x).const_mul (-(l-1))).exp).const_mul (h/(l-1))
  apply (h₁.fun_sub h₂).congr_deriv
  rw [show -(l-1)*x = -l*x + x by ring, Real.exp_add]
  have hl0 : 0 < l := zero_lt_one.trans hl
  have hl1 : 0 < l-1 := sub_pos.mpr hl
  field_simp
  ring

private theorem balanceFlux_deriv (hl : 1 < l) (hk : 0 < k)
    (hz : (x,t) ∈ canonicalContinuationRegion k h) :
    HasDerivAt (fun y => balanceFlux k h l y t)
      (balanceDensity k h l x t -
        balanceRate k h l * (Real.exp (-l*x) * canonicalIntrinsicPremium k h x t)) x := by
  have hu := canonicalIntrinsicPremium_contDiffAt hk.le hz
  have h₁ := (hu.differentiableAt (by norm_num)).hasDerivAt
  have hg : ContDiffAt ℝ 1 (deriv (fun y => canonicalIntrinsicPremium k h y t)) x :=
    hu.derivWithin le_rfl
  have h₂ := (hg.differentiableAt (by norm_num)).hasDerivAt
  have hw := ((hasDerivAt_id' x).const_mul (-l)).exp
  have hF := hw.fun_mul (h₂.fun_add (h₁.const_mul (l+k-h-1)))
  apply (hF.fun_add (balanceSource_deriv hl k h x)).congr_deriv
  have he := canonicalIntrinsicPremium_equation hk.le hz
  have hdt : deriv (canonicalIntrinsicPremium k h x) t =
      deriv (fun s => canonicalPrice k h x s.toNNReal) t :=
    deriv_sub_const (1-Real.exp x)
  rw [hdt] at he
  unfold balanceDensity balanceRate
  rw [he]
  ring

private theorem balanceFlux_cont (hk : 0 < k) (hh : 0 ≤ h)
    (ht : 0 < t) (l : ℝ) : Continuous (fun x => balanceFlux k h l x t) := by
  have hp : Continuous (fun x => canonicalIntrinsicPremium k h x t) :=
    (canonicalIntrinsicPremium_continuous hk.le).comp
      (f := fun x : ℝ => (x,t)) (by fun_prop)
  have hg := weak_gradient_cont hk hh ht
  unfold balanceFlux balanceSource
  fun_prop

/-- At or below the exercise boundary the price attains a global minimum in the time
variable, so its `deriv` in time is `0`. Only this totalized derivative, not time
differentiability at contact, is needed by the integral argument below. -/
theorem weak_contact_time_deriv (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t)
    (hx : x ≤ canonicalLogBoundary k h t) :
    deriv (fun s => canonicalPrice k h x s.toNNReal) t = 0 := by
  apply IsLocalMin.deriv_eq_zero
  exact Filter.Eventually.of_forall fun u =>
    ((weak_contact hk hh ht).mpr hx).le.trans (canonicalPrice_bounds hk.le x u.toNNReal).1

theorem balance_spatial (hk : 0 < k) (hh : 0 ≤ h) (hl : 1 < l)
    (hd : d ≤ canonicalLogBoundary k h t) (hL : 0 < L) (ht : 0 < t)
    (hρ : IntervalIntegrable (fun x => balanceDensity k h l x t) volume d L) :
    (∫ x in d..L, balanceDensity k h l x t) =
      balanceRate k h l * balanceMass k h l d L t + balanceFlux k h l L t -
        balanceSource k h l (canonicalLogBoundary k h t) := by
  let b := canonicalLogBoundary k h t
  let w := fun x => Real.exp (-l*x) * canonicalIntrinsicPremium k h x t
  let f := fun x => balanceDensity k h l x t - balanceRate k h l * w x
  have hb : b < 0 := weak_log_neg hk hh ht
  have hp : Continuous (fun x => canonicalIntrinsicPremium k h x t) :=
    (canonicalIntrinsicPremium_continuous hk.le).comp
      (f := fun x : ℝ => (x,t)) (by fun_prop)
  have hw : Continuous w := (by fun_prop : Continuous (fun x => Real.exp (-l*x))).mul hp
  have hf : IntervalIntegrable f volume d L := hρ.sub ((hw.intervalIntegrable d L).const_mul _)
  have hbL := (hb.trans hL).le
  have hf₁ : IntervalIntegrable f volume d b := hf.mono_set (by
    rw [uIcc_of_le hd,uIcc_of_le (hd.trans hbL)]
    exact Icc_subset_Icc le_rfl hbL)
  have hf₂ : IntervalIntegrable f volume b L := hf.mono_set (by
    rw [uIcc_of_le hbL,uIcc_of_le (hd.trans hbL)]
    exact Icc_subset_Icc hd le_rfl)
  have hleft : (∫ x in d..b, f x) = 0 := by
    rw [← intervalIntegral.integral_zero (a := d) (b := b) (μ := MeasureTheory.volume)
      (E := ℝ)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hd]
    intro x hx
    have hx' : x ≤ b := hx.2
    have hval := (weak_contact hk hh ht).mpr hx'
    have hn : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr (hx'.trans hb.le)
    simp only [f, balanceDensity, weak_contact_time_deriv hk hh ht hx',
      w, canonicalIntrinsicPremium, hval, Boundary.putPayoff, max_eq_left (sub_nonneg.mpr hn)]
    ring
  have hright : (∫ x in b..L, f x) = balanceFlux k h l L t - balanceSource k h l b := by
    have hder : ∀ x ∈ Ioo b L, HasDerivAt (fun y => balanceFlux k h l y t) (f x) x := by
      intro x hx
      apply balanceFlux_deriv hl hk
      have hiff := canonicalPrice_strict_continuation_iff (k := k) (h := h) hk.le x
        (T := t.toNNReal) (Real.toNNReal_pos.mpr ht)
      rw [Real.coe_toNNReal t ht.le] at hiff
      refine ⟨ht, hiff.mpr ?_⟩
      rw [← weak_exp_boundary hk hh ht,Real.exp_lt_exp]
      exact hx.1
    have htrace : balanceFlux k h l b t = balanceSource k h l b := by
      simp only [b, balanceFlux, weak_premium_zero hk hh ht,
        weak_gradient_zero hk hh ht, mul_zero, zero_add]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hbL
      (balanceFlux_cont hk hh ht l).continuousOn hder hf₂, htrace]
  have htotal : (∫ x in d..L, f x) = balanceFlux k h l L t - balanceSource k h l b := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hf₁ hf₂, hleft, hright, zero_add]
  unfold f at htotal
  rw [intervalIntegral.integral_sub hρ
    ((hw.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul] at htotal
  unfold balanceMass
  dsimp only [w,b] at htotal
  linarith

end MathFin.BlackScholes.AmericanPut.Hyper
