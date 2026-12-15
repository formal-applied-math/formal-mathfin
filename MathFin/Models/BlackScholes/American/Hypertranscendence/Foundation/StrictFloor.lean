/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Deficit
public import MathFin.Probability.Analysis.Parabolic.SlantedHopf
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Tangency
public import MathFin.Models.BlackScholes.American.Stopping.Canonical.BoundarySemicontinuity
public import MathFin.Probability.Analysis.Parabolic.StrongPositivity

/-! # The perpetual boundary cannot be attained at finite maturity

For `k > 0`, `h ≥ 0` and every positive time `t`, the canonical stock boundary lies strictly
above the perpetual floor `floorBoundary k h`, and likewise for its logarithm. If the boundary met
the floor at time `t`, positivity of the perpetual price deficit would propagate first above
the strike and then across the resulting stationary half-line; the slanted Hopf estimate at the
contact would give a linear lower bound that contradicts tangency. No high-dividend smooth-fit
hypothesis is used.

## Main results

* `stock_floor_strict`: `floorBoundary k h < canonicalStockBoundary k h t` for `t > 0`.
* `log_floor_strict`: `log (floorBoundary k h) < canonicalLogBoundary k h t` for `t > 0`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, perpetual put, strong maximum principle, Hopf lemma,
MSC 35R35, MSC 35K10, MSC 91G20, JEL G13
-/

@[expose] public section

open MathFin.BlackScholes.AmericanPut.Stopping

namespace MathFin.BlackScholes.AmericanPut.Hyper
open Boundary Stopping Set
variable {k h m d a t : ℝ}

private theorem deficit_spread (hk : 0 < k) (hh : 0 ≤ h) (hm : 0 < m)
    (he : k+(k-h-1)*m-m^2=0) (hd0 : d < 0) (hd : Real.exp d = m/(1+m))
    (ha : 0 ≤ a) (hat : a < t) {l y : ℝ} (hl : l < 1) (hy : l < y)
    (hstrip : ∀ x s, l < x → a < s → (x,s) ∈ canonicalContinuationRegion k h)
    (hseed : 0 < deficit k h m d 1 a) : 0 < deficit k h m d y t :=
  positive_later_of_positive_point (U := deficit k h m d) (D := fun _ _ => k-h-1-2*m)
    hat hl hy (deficit_continuous hk).continuousOn
    (fun x s hx hs _ => deficit_smooth hk (hstrip x s hx hs))
    (fun x s hx hs _ => deficit_pde hk he (hstrip x s hx hs))
    (fun _ _ _ _ _ => le_refl _)
    (fun _ _ _ hs _ => deficit_nonneg hk hh hm he hd0 hd (ha.trans hs)) hseed

theorem stock_floor_strict (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    floorBoundary k h < canonicalStockBoundary k h t := by
  let m := perpetualExponent k h
  let d := Real.log (floorBoundary k h)
  have hm : 0 < m := (perpetualExponent_pos (h := h) hk)
  have he : k+(k-h-1)*m-m^2=0 := (perpetualExponent_quadratic (h := h) hk.le)
  have hd : Real.exp d = m/(1+m) := Real.exp_log (floor_pos hk h)
  have hd0 : d < 0 := Real.exp_lt_one_iff.mp
    (hd.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by linarith)))
  have hseed : 0 < deficit k h m d 1 0 := by
    rw [deficit_eq,Real.toNNReal_zero,canonicalPrice_initial hk.le,putPayoff,
      max_eq_right (sub_nonpos.mpr (Real.one_le_exp_iff.mpr zero_le_one)),mul_zero,sub_zero]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr hd0)
  have hpos : 0 < deficit k h m d 1 t := by
    apply deficit_spread hk hh hm he hd0 hd le_rfl ht one_pos one_pos _ hseed
    intro x s hx hs
    rw [canonicalContinuationRegion_eq hk.le]
    have hlt := canonicalStockBoundary_lt_one (k := k) (h := h) hk.le
      (Real.toNNReal_pos.mpr hs)
    rw [Real.coe_toNNReal s hs.le] at hlt
    exact ⟨hs,hlt.trans (Real.one_lt_exp_iff.mpr hx)⟩
  by_contra! hle
  have hstrip (x s : ℝ) (hx : d < x) (hs : t < s) :
      (x,s) ∈ canonicalContinuationRegion k h := by
    rw [canonicalContinuationRegion_eq hk.le]
    refine ⟨ht.trans hs, ((canonicalStockBoundary_antitone hk.le hs.le).trans hle).trans_lt ?_⟩
    exact (Real.exp_log (floor_pos hk h)).symm.trans_lt (Real.exp_lt_exp.mpr hx)
  have hpositive (x s : ℝ) (hx : d < x) (hs : t < s) : 0 < deficit k h m d x s :=
    deficit_spread hk hh hm he hd0 hd ht.le hs (hd0.trans one_pos) hx hstrip hpos
  obtain ⟨c,hc,hl⟩ := slanted_hopf (U := deficit k h m d) (d := d) (D := k-h-1-2*m)
    (show t+1 < t+2 by linarith) (deficit_continuous hk)
    (fun x s hx hs _ => deficit_smooth hk (hstrip x s hx (by linarith)))
    (fun x s hx hs _ => deficit_pde hk he (hstrip x s hx (by linarith)))
    (fun x s hx hs _ => hpositive x s hx (by linarith))
    (deficit_nonneg hk hh hm he hd0 hd (by linarith))
  exact no_linear_deficit (h := h) (t := t+2) hk hm hd hc hl

theorem log_floor_strict (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    Real.log (floorBoundary k h) < canonicalLogBoundary k h t :=
  Real.log_lt_log (floor_pos hk h) (stock_floor_strict hk hh ht)

end MathFin.BlackScholes.AmericanPut.Hyper
