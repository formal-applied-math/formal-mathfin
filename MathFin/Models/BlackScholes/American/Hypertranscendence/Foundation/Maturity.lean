/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Stopping.Regularity.PositiveExerciseBoundary
public import MathFin.Models.BlackScholes.American.Stopping.Regularity.PositiveExerciseBoundary
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Bounds at large maturities

In the canonical normalization, for `0 < k`, `perpetualExponent k h` is the positive root of
`k + (k - h - 1) m - m ^ 2 = 0`, and `floorBoundary k h = β / (1 + β)`, the perpetual exercise
boundary, is a lower bound for the stock exercise boundary at every positive time (`stock_floor`,
for `0 ≤ h`). The stationary put tail lies above the payoff by a quadratic margin to the right
of its contact point.

## Main definitions

* `speed`, `perpetualExponent`, `negativeRootMagnitude`: `√((k - h - 1) ^ 2 + 4 k) / 2` and
  `speed ± (k - h - 1) / 2`.
* `floorBoundary k h`: `perpetualExponent k h / (1 + perpetualExponent k h)`.
* `maturityLogBoundary`, `maturityStockBoundary`: the canonical log and stock exercise boundaries,
  as complex functions of the maturity.
* `logGap`, `stockGap`: these boundaries minus their perpetual limits `log floorBoundary` and
  `floorBoundary`.

## Main results

* `perpetualExponent_quadratic`: `perpetualExponent k h` solves `k + (k - h - 1) m - m ^ 2 = 0`.
* `stock_floor`: for `0 < k`, `0 ≤ h`, `0 < t`, `floorBoundary k h` is at most the stock boundary.
* `stock_gap_eq`: `stockGap = floorBoundary * (exp logGap - 1)` for `0 < t`.
* `tail_gap`: `exp d * (x - d) ^ 2 / 4 ≤ stationaryPutTail m d x - (1 - exp x)` for `d ≤ x`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, perpetual put, large maturity, exponential convergence,
MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

open MathFin.BlackScholes.AmericanPut.Stopping

namespace MathFin.BlackScholes.AmericanPut.Hyper
open Stopping Boundary Filter Asymptotics
noncomputable section

/-- Half the gap between the two roots of the stationary equation. -/
def speed (k h : ℝ) := (perpetualExponent k h - negativeRoot (h + 1 - k) k) / 2

/-- The magnitude of the lower root of the stationary equation. -/
def negativeRootMagnitude (k h : ℝ) := -negativeRoot (h + 1 - k) k

theorem perpetualExponent_eq_speed_add (k h : ℝ) :
    perpetualExponent k h = speed k h + (k - h - 1) / 2 := by
  unfold speed perpetualExponent positiveRoot negativeRoot
  ring

theorem negativeRootMagnitude_eq_speed_sub (k h : ℝ) :
    negativeRootMagnitude k h = speed k h - (k - h - 1) / 2 := by
  unfold negativeRootMagnitude speed perpetualExponent positiveRoot negativeRoot
  ring

theorem speed_eq_sqrt (k h : ℝ) :
    speed k h = Real.sqrt ((k - h - 1) ^ 2 + 4 * k) / 2 := by
  unfold speed perpetualExponent positiveRoot negativeRoot
  rw [show h + 1 - k = -(k - h - 1) from by ring, neg_sq]
  ring

/-- The perpetual exercise level `perpetualExponent k h / (1 + perpetualExponent k h)`, a floor
  for the stock exercise
boundary. -/
def floorBoundary (k h : ℝ) := perpetualExponent k h / (1 + perpetualExponent k h)
/-- The canonical log exercise boundary, as a complex function of time. -/
def maturityLogBoundary (k h : ℝ) : ℝ → ℂ := fun t => canonicalLogBoundary k h t
/-- The canonical stock exercise boundary, as a complex function of time. -/
def maturityStockBoundary (k h : ℝ) : ℝ → ℂ := fun t => canonicalStockBoundary k h t
/-- The log boundary minus `log (floorBoundary k h)`. -/
def logGap (k h : ℝ) : ℝ → ℂ :=
  fun t => maturityLogBoundary k h t - (Real.log (floorBoundary k h) : ℂ)
/-- The stock boundary minus `floorBoundary k h`. -/
def stockGap (k h : ℝ) : ℝ → ℂ := fun t => maturityStockBoundary k h t - (floorBoundary k h : ℂ)

variable {k h m d x t : ℝ}

theorem speed_pos (hk : 0 < k) (h : ℝ) : 0 < speed k h := by
  rw [speed_eq_sqrt]
  positivity

theorem floor_pos (hk : 0 < k) (h : ℝ) : 0 < floorBoundary k h :=
  div_pos ((perpetualExponent_pos (h := h) hk)) (add_pos one_pos ((perpetualExponent_pos (h := h)
    hk)))

theorem stock_floor (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    floorBoundary k h ≤ canonicalStockBoundary k h t := by
  let d := Real.log (floorBoundary k h)
  have hm := (perpetualExponent_pos (h := h) hk)
  have hd0 : d < 0 := Real.log_neg (floor_pos hk h) (by
    unfold floorBoundary
    exact (div_lt_one (by linarith)).mpr (by linarith))
  have hd : Real.exp d = floorBoundary k h := Real.exp_log (floor_pos hk h)
  have he := canonicalPrice_contact_below_stationary_join hk hh ((perpetualExponent_pos (h := h)
    hk)) hd0 hd
    ((perpetualExponent_quadratic (h := h) hk.le)).ge le_rfl ht.le
  rw [← hd]
  exact (canonicalPrice_contact_iff hk.le d ht).mp he

theorem stock_gap_eq (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    stockGap k h t = (floorBoundary k h : ℂ) * (Complex.exp (logGap k h t) - 1) := by
  have hs := floor_pos hk h
  have hS := hs.trans_le (stock_floor hk hh ht)
  have he : Real.exp (canonicalLogBoundary k h t) = canonicalStockBoundary k h t :=
    Real.exp_log hS
  rw [stockGap, maturityStockBoundary, logGap, maturityLogBoundary,
    ← Complex.ofReal_sub (canonicalLogBoundary k h t),
    ← Complex.ofReal_exp, Real.exp_sub, he, Real.exp_log hs, Complex.ofReal_div, mul_sub, mul_one,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]

private theorem exp_quadratic (hx : 0 ≤ x) :
    1 + x + x^2/4 ≤ Real.exp x := by
  have hsq := pow_le_pow_left₀ (show 0 ≤ x/2+1 by linarith)
    (Real.add_one_le_exp (x/2)) 2
  rw [sq (Real.exp _), ← Real.exp_add, add_halves] at hsq
  nlinarith

theorem tail_gap (hm : 0 < m) (hd : Real.exp d = m/(1+m)) (hx : d ≤ x) :
    Real.exp d * (x-d)^2 / 4 ≤ stationaryPutTail m d x - (1-Real.exp x) := by
  have hs : (1 - Real.exp d) * m = Real.exp d := by
    rw [hd]
    field_simp
    ring
  have hs' : 0 ≤ 1 - Real.exp d := by
    rw [hd]
    exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-m*(x-d))) hs'
  have h₂ := mul_le_mul_of_nonneg_left (exp_quadratic (sub_nonneg.mpr hx)) (Real.exp_pos d).le
  rw [← Real.exp_add, add_sub_cancel] at h₂
  unfold stationaryPutTail
  linarith only [h₁,h₂,congrArg (fun y => y*(x-d)) hs]

end
end MathFin.BlackScholes.AmericanPut.Hyper
