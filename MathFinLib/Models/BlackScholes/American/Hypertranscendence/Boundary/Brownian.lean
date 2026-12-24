/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Packet.Physical
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Wall.Law
public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Continuation

/-!
# Hypertranscendence of the optimal exercise boundary

For the canonical American put with normalized rate `k > 0` and dividend yield `h ≥ 0`, this
file assembles the analytic results on the exercise boundary. The gap between the log
exercise boundary and the perpetual level is real analytic on `(0, ∞)`, extends
holomorphically to a half-plane with a uniform vertical bound, and has a spectral
representation above `speed k h ^ 2` for large times. Neither the
boundary nor its logarithm satisfies a nontrivial polynomial differential equation with
polynomial time coefficients on any open interval of positive times.

## Main results

* `Wall.Market.model`: market wall data for `0 < k`, `0 ≤ h` admit a model.
* `logGap_analyticOnNhd`: `logGap k h` is analytic on `(0, ∞)`.
* `logGap_exists_halfPlaneBound`: for large times `logGap k h` agrees with a function with a
  half-plane bound.
* `logGap_exists_spectralDensity`: a spectral representation of `logGap k h` above `speed k h ^ 2`.
* `maturityBoundaries_locallyHypertranscendental`: `maturityLogBoundary k h` and
  `maturityStockBoundary k h` are
  `LocallyHypertranscendental`.
* `maturityBoundaries_analyticOnNhd`: `maturityLogBoundary k h` and `maturityStockBoundary k h`
  are analytic on
  `(0, ∞)`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, hypertranscendence, algebraic differential equation,
real analytic, Laplace transform, MSC 35R35, MSC 12H05, MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

open MathFinLib.BlackScholes.AmericanPut.Stopping

namespace MathFinLib.BlackScholes.AmericanPut.Hyper
open Filter Set MeasureTheory PowerSeries Packet
open scoped Topology ContDiff
noncomputable section

open Wall
variable {k h : ℝ}

/-- The entire continuation of the normalized carrying cost. -/
private def wallCost (k h : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((Wall.drift k h:ℂ)*z) *
    ((k:ℂ) - (h:ℂ) * floorBoundary k h * Complex.exp z) / perpetualExponent k h

theorem Wall.Market.model {D : Wall.Data} (hd : Wall.Market D k h)
    (hk : 0 < k) (hh : 0 ≤ h) : ∃ Q, D.Model Q := by
  refine ⟨wallCost k h,hd.exterior hk hh,hd.lip hk hh,?_,?_⟩
  · intro y
    rw [hd.cost,carry,wallCost]
    push_cast
    rfl
  · unfold wallCost
    fun_prop

theorem logGap_analyticOnNhd (hk : 0 < k) (hh : 0 ≤ h) :
    AnalyticOnNhd ℝ (logGap k h) (Ioi 0) := by
  obtain ⟨D,hd⟩ := market_exists hk hh
  obtain ⟨Q,hm⟩ := hd.model hk hh
  simpa only [hd.gap, realLogGap, Complex.ofReal_sub] using!
    Wall.Data.analytic hm

/-- A holomorphic extension on a full half-plane with a uniform vertical majorant. -/
theorem logGap_exists_halfPlaneBound (hk : 0 < k) (hh : 0 ≤ h) :
    ∃ T G g, 0 < T ∧ HalfPlaneBound G g T (speed k h ^ 2) ∧
      ∀ t : ℝ, T < t → logGap k h t = G t := by
  obtain ⟨D,hd⟩ := market_exists hk hh
  obtain ⟨Q,hm⟩ := hd.model hk hh
  obtain ⟨T,G,g,ht,hb,hg⟩ := Wall.Data.spectrum_bound hm
  refine ⟨T,G,g,ht,hd.rate ▸ hb,?_⟩
  intro t hu
  rw [hg t hu,hd.gap,realLogGap,Complex.ofReal_sub]
  rfl

theorem logGap_exists_spectralDensity (hk : 0 < k) (hh : 0 ≤ h) :
    ∃ T w, 0 < T ∧ Rep T (speed k h ^ 2) (logGap k h) w := by
  obtain ⟨T,G,g,ht,hb,hf⟩ := logGap_exists_halfPlaneBound hk hh
  exact ⟨T,_,ht,hb.packet_rep ((eventually_gt_atTop T).mono hf)⟩

/-- For `0 < k` and `0 ≤ h`, neither the canonical stock exercise boundary nor its logarithm
satisfies, on any open interval of positive times, a polynomial differential equation whose
coefficients are polynomials in time, not all zero. The canonical boundaries come from
Brownian optimal stopping with strike `1`, volatility `√2`, rate `k` and dividend yield `h`. -/
theorem maturityBoundaries_locallyHypertranscendental (hk : 0 < k) (hh : 0 ≤ h) :
    LocallyHypertranscendental (maturityLogBoundary k h) ∧
      LocallyHypertranscendental (maturityStockBoundary k h) := by
  obtain ⟨T,w,_,hw⟩ := logGap_exists_spectralDensity hk hh
  exact maturityBoundaries_locallyHypertranscendental_of_spectrum hk hh (logGap_analyticOnNhd hk
    hh) hw

theorem maturityBoundaries_analyticOnNhd (hk : 0 < k) (hh : 0 ≤ h) :
    AnalyticOnNhd ℝ (maturityLogBoundary k h) (Ioi 0) ∧
      AnalyticOnNhd ℝ (maturityStockBoundary k h) (Ioi 0) := by
  have ha := logGap_analyticOnNhd hk hh
  constructor
  · intro t ht
    have hr := (ha t ht).add (analyticAt_const (v:=(Real.log (floorBoundary k h):ℂ)))
    simpa only [Pi.add_def,logGap,sub_add_cancel] using hr
  · intro t ht
    have hex : AnalyticAt ℝ Complex.exp (logGap k h t) := analyticAt_cexp.restrictScalars
    apply ((analyticAt_const (v := (floorBoundary k h : ℂ))).mul (hex.comp (ha t ht))).congr
    filter_upwards [lt_mem_nhds (show 0<t from ht)] with x hx
    have hxg := stock_gap_eq hk hh hx
    unfold stockGap at hxg
    change (floorBoundary k h : ℂ) * Complex.exp (logGap k h x) = _
    linear_combination -hxg

end
end MathFinLib.BlackScholes.AmericanPut.Hyper
