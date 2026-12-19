/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Packet.Lower
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Edge.Limits
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Balance.PickContinuation
public import MathFinLib.Probability.Analysis.ComplexSqrt

/-!
# The lower trace through the first square-root edge

`start k h` is the first sheet of the continued transform, written in the original rate
coordinate. It is continuous up to the real axis from below and smooth on the first band away
from the edge `speed k h ^ 2`.

## Main definitions

* `start k h z`: `firstSheet k h (balanceEntire k h)` at `√(speed k h ^ 2 - z)`.

## Main results

* `start_eq`: `start` in terms of `balanceEntire`, `principalRate` and `remainderTransform`.
* `slope_ne`: for `0 < k`, `0 ≤ h`, the first sheet has nonzero derivative at `0`.
* `start_cont`: `(e, x) ↦ start k h (x - e i)` is continuous within `e ≥ 0` on the first band.
* `start_smooth`: `start k h` is smooth on the real first band away from `speed k h ^ 2`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

analytic continuation, square-root branch, boundary trace, Laplace transform,
MSC 44A10, MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Packet
open Set Filter
open scoped Topology ContDiff ComplexOrder
noncomputable section

variable {k h : ℝ}

/-- The first sheet, expressed in the original rate coordinate. -/
def start (k h : ℝ) (z : ℂ) :=
  firstSheet k h (balanceEntire k h) (Complex.sqrt ((speed k h:ℂ)^2 - z))

private theorem recover_rate (k h : ℝ) (z : ℂ) :
    pickRate k h (Complex.sqrt ((speed k h:ℂ)^2 - z)) = z := by
  rw [pickRate, Complex.sqrt, Complex.cpow_ofNat_inv_pow, sub_sub_cancel]

theorem start_eq (k h : ℝ) (z : ℂ) :
    start k h z = balanceEntire k h (principalRate k h z) / z -
      remainderTransform k h (negativeRootMagnitude k h) 1 (principalRate k h z) z := by
  have he := recover_rate k h z
  unfold pickRate at he
  rw [start, firstSheet, he, principalRate, sub_eq_neg_add _ (speed k h:ℂ)]

theorem slope_ne (hk : 0 < k) (hh : 0 ≤ h) :
    deriv (firstSheet k h (balanceEntire k h)) 0 ≠ 0 := by
  intro hz
  have hpos := putEdge_pos hk hh
  simp [putEdge, edgeCoefficient, hz] at hpos

private theorem start_sheet (hk : 0 < k) (hh : 0 ≤ h) {z : ℂ}
    (hz : z.re ∈ spectralBand (speed k h ^ 2) 1) :
    AnalyticAt ℂ (firstSheet k h (balanceEntire k h))
      (Complex.sqrt ((speed k h:ℂ)^2 - z)) := by
  have hb : 0 < z.re ∧ z.re < 2 * speed k h ^ 2 := by
    simpa [spectralBand, two_mul] using hz
  apply pick_sheet_analytic hk hh
  · rw [recover_rate]
    exact fun he => hb.1.ne' (by rw [he, Complex.zero_re])
  · rw [recover_rate]
    exact hb.2

theorem start_cont (hk : 0 < k) (hh : 0 ≤ h) {e x : ℝ} (he : 0 ≤ e)
    (hx : x ∈ spectralBand (speed k h ^ 2) 1) :
    ContinuousWithinAt (fun p : ℝ × ℝ => start k h ((p.2:ℂ) - p.1 * Complex.I))
      (Ici 0 ×ˢ univ) (e,x) := by
  have hs := start_sheet hk hh (z := (x:ℂ) - e*Complex.I) (by simpa using hx)
  have hc := continuousWithinAt_sqrt_sub_affine (speed k h ^ 2) (x := x) he
  rw [Complex.ofReal_pow] at hc
  exact ContinuousAt.comp_continuousWithinAt (f := fun p : ℝ × ℝ =>
    Complex.sqrt ((speed k h:ℂ)^2 - ((p.2:ℂ) - p.1 * Complex.I))) hs.continuousAt hc

theorem start_smooth (hk : 0 < k) (hh : 0 ≤ h) {x : ℝ}
    (hx : x ∈ spectralBand (speed k h ^ 2) 1) (hne : x ≠ speed k h ^ 2) :
    ContDiffAt ℝ ∞ (fun t : ℝ => start k h t) x := by
  have hs := start_sheet hk hh (z := (x:ℂ)) hx
  have hc := contDiffAt_sqrt_real_sub hne
  rw [Complex.ofReal_pow] at hc
  exact ContDiffAt.comp (f := fun t : ℝ => Complex.sqrt ((speed k h:ℂ)^2 - t)) x
    (hs.contDiffAt.restrict_scalars ℝ) hc

end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Packet
