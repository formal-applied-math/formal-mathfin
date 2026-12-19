/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Balance.Identity
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Balance.Kernel
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.SharpEdge

/-!
# The master identity of the actual put

For the canonical American put with `0 < k` and `0 ≤ h`, the spatial balance identity gives
the master identity with source `balanceEntire k h`.

## Main results

* `balanceEntire_masterIdentity`: `MasterIdentity k h (balanceEntire k h)`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, master identity, square-root singularity, Laplace transform,
MSC 35R35, MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

open MathFinLib.BlackScholes.AmericanPut.Stopping

namespace MathFinLib.BlackScholes.AmericanPut.Hyper
open Set Filter MeasureTheory Stopping
open scoped Topology ComplexOrder
noncomputable section

variable {k h l a : ℝ}

private theorem balance_exp_algebra (hl : 1 < l) (ha : a < 0)
    (haz : balanceRate k h l = -a) (A D : ℝ) :
    A * (-(1:ℝ)/a * D - 1/(l*(l-1))) =
      (A - A * (D - balanceSource k h l 0)) / a := by
  have h₀ : l ≠ 0 := (zero_lt_one.trans hl).ne'
  have h₁ : l-1 ≠ 0 := (sub_pos.mpr hl).ne'
  have hn := ha.ne
  have hx : 1 + balanceSource k h l 0 = -a / (l*(l-1)) := by
    simp only [balanceSource,mul_zero,Real.exp_zero,mul_one]
    rw [← haz,balanceRate]
    field_simp
    ring
  rw [show A - A * (D - balanceSource k h l 0) = A * (1 + balanceSource k h l 0 - D) by ring,hx]
  field_simp
  ring

private theorem balance_source_real (hk : 0 < k) (hl : 1 < l) :
    balanceEntire k h ((l : ℂ) - negativeRootMagnitude k h) =
      ((Real.exp (l * Real.log (floorBoundary k h)) / perpetualExponent k h -
        Real.exp (l * Real.log (floorBoundary k h)) / perpetualExponent k h *
          (balanceSource k h l (Real.log (floorBoundary k h)) - balanceSource k h l 0) : ℝ) :
            ℂ) := by
  have he := balance_kernel_gap hk h hl 0
  rw [zero_sub,Complex.ofReal_neg] at he
  rw [balanceEntire,sub_add_cancel,he]
  push_cast
  rfl

private theorem balance_rate_real (hk : 0 < k) (hh : 0 ≤ h)
    (hl : 1 < l) (ha : a < 0) (haz : balanceRate k h l = -a) :
    rateTransform 0 (fun t => qKernel (negativeRootMagnitude k h) ((l:ℂ)-negativeRootMagnitude k
      h) (logGap k h t)) a =
      balanceEntire k h ((l:ℂ)-negativeRootMagnitude k h) / a := by
  let d := Real.log (floorBoundary k h)
  let A := Real.exp (l*d) / perpetualExponent k h
  let f := fun t => Real.exp (a*t) * balanceSource k h l (canonicalLogBoundary k h t)
  have hs : 0 < balanceRate k h l := by linarith
  have hi : IntegrableOn f (Ioi 0) := by
    simpa only [f,haz,neg_neg] using balance_source_integrable hk hh l hs
  have he : (∫ t in Ioi (0:ℝ), f t) = 1/(l*(l-1)) := by
    simpa only [f,haz,neg_neg] using canonicalPrice_spatialBalance hk hh l hl hs
  have hkernel (t : ℝ) :
      rateKernel (fun u => qKernel (negativeRootMagnitude k h) ((l:ℂ)-negativeRootMagnitude k h)
        (logGap k h u)) a t =
        ((A * (Real.exp (a*t) * balanceSource k h l d - f t) : ℝ) : ℂ) := by
    unfold rateKernel logGap maturityLogBoundary f A d
    dsimp only
    rw [← Complex.ofReal_sub (canonicalLogBoundary k h t),balance_kernel_gap hk h hl]
    push_cast
    ring
  unfold rateTransform
  simp only [hkernel]
  rw [integral_complex_ofReal, integral_const_mul,
    integral_sub ((integrableOn_exp_mul_Ioi ha 0).mul_const _) hi,
    integral_mul_const, integral_exp_mul_Ioi ha, mul_zero, Real.exp_zero, he,
    balance_source_real hk hl, ← Complex.ofReal_div]
  congr 1
  convert balance_exp_algebra hl ha haz A (balanceSource k h l d) using 1

theorem balanceEntire_masterIdentity (hk : 0 < k) (hh : 0 ≤ h) :
    MasterIdentity k h (balanceEntire k h) := by
  apply masterIdentity_of_real hk hh (balanceEntire_analytic k h)
  intro a ha
  let v := speed k h
  let w := Real.sqrt (v^2-a)
  let l := w - (k-h-1)/2
  have hv : 0 < v := speed_pos hk h
  have hvw : v < w := by
    have hsq := Real.sqrt_lt_sqrt (sq_nonneg v) (show v^2 < v^2-a by linarith)
    rwa [Real.sqrt_sq hv.le] at hsq
  have hc : 1 ≤ negativeRootMagnitude k h := by
    have ht := mul_nonneg hh (floor_pos hk h).le
    rw [balance_floor_gamma hk h] at ht
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ht ((perpetualExponent_pos (h := h) hk)))
  have hl : 1 < l := by
    rw [negativeRootMagnitude_eq_speed_sub] at hc
    unfold l v at *
    linarith
  have hs : 0 ≤ v^2-a := sub_nonneg.mpr (ha.le.trans (sq_nonneg _))
  have haz : balanceRate k h l = -a := by
    have hw : w^2 = v^2 - a := Real.sq_sqrt hs
    unfold balanceRate l
    have he : v^2 = k + ((k-h-1)/2)^2 := speed_sq hk h
    linear_combination hw + he
  have hr : principalRate k h a = (l:ℂ) - negativeRootMagnitude k h := by
    rw [principalRate,← Complex.ofReal_pow,← Complex.ofReal_sub,
        Complex.sqrt_of_nonneg (by exact_mod_cast hs), Complex.ofReal_re]
    rw [negativeRootMagnitude_eq_speed_sub]
    unfold l w v
    push_cast
    ring
  rw [hr]
  exact balance_rate_real hk hh hl ha haz

end
end MathFinLib.BlackScholes.AmericanPut.Hyper
