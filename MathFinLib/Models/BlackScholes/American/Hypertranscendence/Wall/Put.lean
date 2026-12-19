/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Inverse
public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Layers
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Wall.Holder
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.Put
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.Cusp
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Balance.CanonicalMaster
public import MathFinLib.Models.BlackScholes.American.LateMaturity.LateContinuity

/-! # Layer representation for the Brownian exercise boundary

The layer data of the American put in canonical coordinates. For `k > 0` and `h ≥ 0`, the gap is
`realLogGap k h`, the log exercise boundary minus its perpetual limit `log (floorBoundary k h)`. The
rate is `speed k h ^ 2`, the cap is `-log (floorBoundary k h)`, and the cost is `carry k h`. Layer
data with these components exist.

## Main definitions

* `drift k h`: the drift `(k - h - 1) / 2`.
* `carry k h y`: the cost `exp (drift k h * y) * (k - h * floorBoundary k h * exp y) /
  perpetualExponent k h`.
* `Market D k h`: `D` has rate `speed k h ^ 2`, gap `realLogGap k h`, cap
  `-log (floorBoundary k h)`, coefficient `exp (drift k h * L) / perpetualExponent k h` and cost
    `carry k h`.

## Main results

* `market_exists`: for `k > 0` and `h ≥ 0` there are layer data `D` with `Market D k h`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, layer representation, canonical coordinates, MSC 35R35,
MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

open MathFinLib.BlackScholes.AmericanPut.Stopping

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

open Stopping Geometry
variable {k h : ℝ}

/-- The drift `(k - h - 1) / 2` in canonical coordinates. -/
def drift (k h : ℝ) := (k-h-1)/2
/-- The cost `exp (drift k h * y) * (k - h * floorBoundary k h * exp y) / perpetualExponent k h`
  at level `y`. -/
def carry (k h y : ℝ) : ℝ :=
  Real.exp (drift k h * y) * (k - h * floorBoundary k h * Real.exp y) / perpetualExponent k h

/-- The layer data `D` are those of the American put with parameters `k`, `h`: rate
`speed k h ^ 2`, gap `realLogGap k h`, cap `-log (floorBoundary k h)`, coefficient
`exp (drift k h * L) / perpetualExponent k h`, and cost `carry k h`. -/
structure Market (D : Data) (k h : ℝ) : Prop where
  rate : D.ρ = speed k h^2
  gap : D.F = realLogGap k h
  cap : D.L = - Real.log (floorBoundary k h)
  atom : D.M = Real.exp (drift k h * D.L) / perpetualExponent k h
  cost : D.q = carry k h

private theorem carry_zero (hk : 0 < k) (h : ℝ) : carry k h 0 = 1 := by
  simp only [carry,mul_zero,Real.exp_zero,one_mul,mul_one,balance_floor_gamma hk h]
  apply (div_eq_iff ((perpetualExponent_pos (h := h) hk)).ne').mpr
  linarith [balance_beta_gamma hk h]

private theorem carry_pos (hk : 0 < k) (hh : 0 ≤ h) {t : ℝ} (ht : 0 < t) :
    0 < carry k h (realLogGap k h t) := by
  apply div_pos _ ((perpetualExponent_pos (h := h) hk))
  apply mul_pos (Real.exp_pos _)
  rw [realLogGap, Real.exp_sub, Real.exp_log (floor_pos hk h), weak_exp_boundary hk hh ht,
    mul_assoc,mul_div_cancel₀ _ (floor_pos hk h).ne']
  exact sub_pos.mpr (mul_canonicalStockBoundary_lt_rate hk hh ht)

theorem market_exists (hk : 0 < k) (hh : 0 ≤ h) : ∃ D, Market D k h := by
  let F := realLogGap k h
  let L := -Real.log (floorBoundary k h)
  have hp {t : ℝ} (ht : 0 < t) : 0 < F t := sub_pos.mpr (log_floor_strict hk hh ht)
  have ha : StrictAntiOn F (Ioi 0) :=
    fun _ hs _ ht hst => sub_lt_sub_right (canonicalLogBoundary_strictAntiOn_pos hk hh hs ht hst) _
  have hc {t : ℝ} (ht : 0 < t) : ContinuousAt F t :=
    (canonicalLogBoundary_continuousAt_pos hk hh ht).sub continuousAt_const
  have hv : Tendsto F atTop (𝓝 0) := by
    simpa only [sub_self] using!
      (logGap_tendsto_zero hk hh).sub_const (Real.log (floorBoundary k h))
  have hl {t : ℝ} (ht : 0 < t) : F t < L := by
    unfold F L realLogGap
    linarith [weak_log_neg hk hh ht]
  have hL := (hp one_pos).trans (hl one_pos)
  have hr := pow_pos (speed_pos hk h) 2
  obtain ⟨τ,hm,hn,hb,hτ⟩ := inverse_exists hp ha hc hv
  have hi := layer_moment hr hL hm hn hb hp hl (integrableOn_criticalWeight hk hh)
  refine ⟨⟨_,_,Real.exp (drift k h * L) / perpetualExponent k h,F,carry k h,τ,hr,hL,
    div_pos (Real.exp_pos _) ((perpetualExponent_pos (h := h) hk)),hp,hl,ha,hc,hv,?_,carry_zero
      hk h,carry_pos hk hh,
    hm,hn,hb,hτ,hi⟩,rfl,rfl,rfl,rfl,rfl⟩
  unfold carry
  fun_prop

end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
