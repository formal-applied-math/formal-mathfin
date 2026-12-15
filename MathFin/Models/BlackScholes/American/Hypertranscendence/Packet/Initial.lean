/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Lower
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Edge.Limits
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Balance.PickContinuation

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

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet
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

private theorem root_lower_cont (r : ℝ) {e x : ℝ} (he : 0 ≤ e) :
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

theorem start_cont (hk : 0 < k) (hh : 0 ≤ h) {e x : ℝ} (he : 0 ≤ e)
    (hx : x ∈ spectralBand (speed k h ^ 2) 1) :
    ContinuousWithinAt (fun p : ℝ × ℝ => start k h ((p.2:ℂ) - p.1 * Complex.I))
      (Ici 0 ×ˢ univ) (e,x) := by
  have hs := start_sheet hk hh (z := (x:ℂ) - e*Complex.I) (by simpa using hx)
  have hc := root_lower_cont (speed k h ^ 2) (x := x) he
  rw [Complex.ofReal_pow] at hc
  exact ContinuousAt.comp_continuousWithinAt (f := fun p : ℝ × ℝ =>
    Complex.sqrt ((speed k h:ℂ)^2 - ((p.2:ℂ) - p.1 * Complex.I))) hs.continuousAt hc

private theorem root_real_smooth {r x : ℝ} (hne : x ≠ r) :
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

theorem start_smooth (hk : 0 < k) (hh : 0 ≤ h) {x : ℝ}
    (hx : x ∈ spectralBand (speed k h ^ 2) 1) (hne : x ≠ speed k h ^ 2) :
    ContDiffAt ℝ ∞ (fun t : ℝ => start k h t) x := by
  have hs := start_sheet hk hh (z := (x:ℂ)) hx
  have hc := root_real_smooth hne
  rw [Complex.ofReal_pow] at hc
  exact ContDiffAt.comp (f := fun t : ℝ => Complex.sqrt ((speed k h:ℂ)^2 - t)) x
    (hs.contDiffAt.restrict_scalars ℝ) hc

end
end MathFin.BlackScholes.AmericanPut.Hyper.Packet
