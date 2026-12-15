/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.SheetAnalytic
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.SheetFubini
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.StockRep
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The lower rate sheet from a tail representation

For a rate density of the canonical logarithmic gap, one cutoff works for every positive power.
In the lower half-plane the principal rate is holomorphic and no Cauchy denominator vanishes,
which yields a `RateSheet`.

## Main definitions

* `packetSheet`: the `RateSheet` built from the power transforms with a common cutoff.

## Main results

* `principal_below`: `principalRate k h` is analytic in the lower half-plane.
* `Rep.cutoff`: a representation holds exactly beyond some `D > max T 0`.
* `sheetM_power_eq`: for `m ≥ 1` and `Re z < 0`, the continued transform of the `m`-th power
  equals its rate transform.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

analytic continuation, Laplace transform, Cauchy integral, exercise boundary,
MSC 44A10, MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet

open Set Filter MeasureTheory
open scoped Topology
noncomputable section

variable {k h T D : ℝ} {n : ℕ} {w : ℝ → ℂ}

theorem principal_below {z : ℂ} (hz : z.im < 0) :
    AnalyticAt ℂ (principalRate k h) z := by
  have hslit : (speed k h : ℂ)^2 - z ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    rw [Complex.sub_im, ← Complex.ofReal_pow, Complex.ofReal_im]
    exact (sub_pos.mpr hz).ne'
  have hs : AnalyticAt ℂ (fun y : ℂ => (speed k h : ℂ)^2 - y) z :=
    analyticAt_const.sub analyticAt_id
  exact analyticAt_const.add (hs.cpow analyticAt_const hslit)

/-- Choose a positive cutoff, after which the tail transform agrees exactly. -/
theorem Rep.cutoff {ρ : ℝ} {f : ℝ → ℂ} (hw : Rep T ρ f w) :
    ∃ D : ℝ, T < D ∧ 0 < D ∧ ∀ t : ℝ, D ≤ t → f t = twoSidedLaplace w t := by
  obtain ⟨D,hD⟩ := eventually_atTop.1
    ((eventually_gt_atTop T).and ((eventually_gt_atTop 0).and hw.tail))
  exact ⟨D, (hD D le_rfl).1, (hD D le_rfl).2.1, fun t ht => (hD t ht).2.2⟩

theorem sheetM_power_eq (hk : 0 < k) (hh : 0 ≤ h)
    (hw : Rep T (speed k h ^ 2) (logGap k h) w)
    (hD : T < D) (hD0 : 0 < D) (htail : ∀ t : ℝ, D ≤ t → logGap k h t = twoSidedLaplace w t)
    {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z.re < 0) :
    sheetM (logGap k h ^ m) (convolutionPower w m) D z =
      rateTransform 0 (logGap k h ^ m) z := by
  have hρ : 0 < speed k h ^ 2 := pow_pos (speed_pos hk h) 2
  refine sheetM_eq_rateTransform hρ (hw.toSpectrum.stockPower hρ m) hD hD0 ?_ hz
    (logGap_power_rate_integrable hk hh (hz.trans hρ) hm)
  intro t ht
  rw [Pi.pow_apply, htail t ht]
  exact (stockPower_lap hρ hw.toSpectrum (hD.trans_le ht) m hm).symm

/-- All the power transforms on the principal lower sheet, with a common
cutoff and base point. -/
def packetSheet (hk : 0 < k) (hh : 0 ≤ h) (hn : 1 ≤ n)
    (hw : Rep T (speed k h ^ 2) (logGap k h) w)
    (hD : T < D) (hD0 : 0 < D) (htail : ∀ t : ℝ, D ≤ t → logGap k h t = twoSidedLaplace w t) :
    RateSheet k h n := by
  let z₀ : ℂ := -(n:ℂ) - Complex.I
  have hz : z₀.re < 0 := by
    simp only [z₀, Complex.sub_re, Complex.neg_re, Complex.natCast_re, Complex.I_re, sub_zero]
    exact neg_neg_of_pos (by exact_mod_cast (show 0 < n from hn))
  have him : z₀.im < 0 := by simp [z₀]
  have hρ : 0 < speed k h ^ 2 := pow_pos (speed_pos hk h) 2
  refine {
    U := {z : ℂ | z.im < 0 ∧ z.re < ((n+1:ℕ):ℝ) * speed k h ^ 2}
    connected := ((convex_halfSpace_lt Complex.imLm.isLinear 0).inter
      (convex_halfSpace_lt Complex.reLm.isLinear (((n+1:ℕ):ℝ) * speed k h ^ 2))).isPreconnected
    z := z₀
    mem := ⟨him, hz.trans_le (by positivity)⟩
    neg := hz
    bound := fun _ hx => hx.2
    ne := ?_
    r := principalRate k h
    r_analytic := fun _ hx => principal_below hx.1
    r_germ := EventuallyEq.rfl
    P := fun m => sheetM (logGap k h ^ m) (convolutionPower w m) D
    P_analytic := fun m _ _ _ hx =>
      sheetM_analytic hk hh m hD hD0 (hw.toSpectrum.stockPower hρ m) hρ hx.1
    P_germ := ?_
  }
  · intro z hmem heq
    exact hmem.1.ne (by rw [heq]; rfl)
  · intro m hm _
    filter_upwards [Complex.continuous_re.continuousAt.eventually (gt_mem_nhds hz)] with z hz'
    exact sheetM_power_eq hk hh hw hD hD0 htail hm hz'

end
end MathFin.BlackScholes.AmericanPut.Hyper.Packet
