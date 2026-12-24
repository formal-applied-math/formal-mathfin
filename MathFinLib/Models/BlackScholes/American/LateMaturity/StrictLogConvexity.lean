/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Boundary.Brownian
public import MathFinLib.Models.BlackScholes.American.LateMaturity.TailStrict
public import Mathlib.Analysis.Convex.Slope

/-!
# Strict convexity of the canonical log exercise boundary on convexity intervals

For positive rates and nonnegative dividends, analyticity and the positive perpetual
floor preclude affine segments of the strictly decreasing canonical log boundary.
Consequently every convexity interval at positive times is a strict convexity interval.

## Main results

* `canonicalLogBoundary_strictConvexOn_of_convexOn`: strictness on positive-time intervals.

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups], `Geometry/TailNoAffine.lean`.

## Tags

American put, exercise boundary, convexity, analyticity, MSC 35R35, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Geometry

open Set Stopping Hyper
open scoped Topology

private theorem canonicalLogBoundary_ne_affineOn {k h x y c d : ℝ}
    (hk : 0 < k) (hh : 0 ≤ h) (hx : 0 < x) (hxy : x < y) (hc : 0 < c)
    (heq : ∀ t ∈ Icc x y, canonicalLogBoundary k h t = d - c * t) : False := by
  have ha : AnalyticOnNhd ℝ (canonicalLogBoundary k h) (Ioi 0) := fun t ht ↦
    (Complex.reCLM.analyticAt _).comp ((maturityBoundaries_analyticOnNhd hk hh).1 t ht)
  have hline : AnalyticOnNhd ℝ (fun t : ℝ ↦ d - c * t) (Ioi 0) := fun _ _ ↦
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  obtain ⟨u, hxu, huy⟩ := exists_between hxy
  have hlocal : canonicalLogBoundary k h =ᶠ[𝓝 u] (fun t ↦ d - c * t) := by
    filter_upwards [Ioo_mem_nhds hxu huy] with t ht
    exact heq t ⟨ht.1.le, ht.2.le⟩
  have hwhole := ha.eqOn_of_preconnected_of_eventuallyEq hline isPreconnected_Ioi
    (hx.trans hxu) hlocal
  let t := max x ((d - Real.log (floorBoundary k h)) / c) + 1
  have ht : 0 < t := by
    dsimp [t]
    linarith [le_max_left x ((d - Real.log (floorBoundary k h)) / c)]
  have hclock : (d - Real.log (floorBoundary k h)) / c < t := by
    dsimp [t]
    linarith [le_max_right x ((d - Real.log (floorBoundary k h)) / c)]
  have hbelow := (div_lt_iff₀ hc).mp hclock
  have habove := log_floor_strict hk hh ht
  rw [hwhole ht] at habove
  linarith

/-- An interval of convexity of the canonical log boundary at positive maturities is strict. -/
theorem canonicalLogBoundary_strictConvexOn_of_convexOn {k h : ℝ} {S : Set ℝ}
    (hk : 0 < k) (hh : 0 ≤ h) (hS : S ⊆ Ioi 0)
    (hc : ConvexOn ℝ S (canonicalLogBoundary k h)) :
    StrictConvexOn ℝ S (canonicalLogBoundary k h) := by
  let b := canonicalLogBoundary k h
  apply strictConvexOn_of_slope_strict_mono_adjacent hc.1
  intro x y z hx hz hxy hyz
  have hy : y ∈ S := hc.1.ordConnected.out hx hz ⟨hxy.le, hyz.le⟩
  let m := (b y - b x) / (y - x)
  have hdec := canonicalLogBoundary_strictAntiOn_pos hk hh (hS hx) (hS hy) hxy
  have hm : m < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hdec) (sub_pos.mpr hxy)
  by_contra! hbad
  apply canonicalLogBoundary_ne_affineOn hk hh (hS hx) hxy (neg_pos.mpr hm)
    (d := b y - m * y)
  intro t ht
  have htS : t ∈ S := hc.1.ordConnected.out hx hy ht
  change b t = b y - m * y - -m * t
  rcases ht.2.eq_or_lt with rfl | hty
  · ring
  have hlo : m ≤ (b y - b t) / (y - t) := by
    rcases ht.1.eq_or_lt with rfl | hxt
    · exact le_rfl
    exact hc.secant_mono_aux3 hx hy hxt hty
  have he := le_antisymm ((hc.slope_mono_adjacent htS hz hty hyz).trans hbad) hlo
  have he' : b y - b t = m * (y - t) := (div_eq_iff (sub_pos.mpr hty).ne').mp he
  linarith

end MathFinLib.BlackScholes.AmericanPut.Geometry
