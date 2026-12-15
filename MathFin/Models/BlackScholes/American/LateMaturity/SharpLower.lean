/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.LateMaturity.Dipole

/-! # A quantitative lower bound at the exact exponential and algebraic scales

For `k > 0`, `h ≥ 0` and every `t > 0`, the gap between the canonical log boundary and the log of
the perpetual threshold, `d = log (floorBoundary k h)`, is at least an explicit positive constant
times `tailScale v t = exp (-v² t) (1 + t) ^ (-3/2)`, with `v = speed k h`. The proof compares the
deficit with a heat dipole and bounds the deficit quadratically near `d`.

## Main definitions

* `tailScale`: the scale `exp (-v² t - (3/2) log (1 + t))`.
* `lowerCoeff`: the explicit constant of the lower bound.

## Main results

* `lowerCoeff_pos`: the constant is positive for `m > 0` and `d < 0`.
* `deficit_quadratic`: for `0 < y ≤ L`, `deficit k h m d (d + 2 y) T` is at most
  `4 (m + 1)² e^{2 (m + 1) L} y²`.
* `floor_log_neg`: `log (floorBoundary k h) < 0` for `k > 0`.
* `canonical_sharp_lower`: `lowerCoeff v m d * tailScale v t ≤ canonicalLogBoundary k h t - d`
  with `m = perpetualExponent k h`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

exercise boundary, perpetual put, lower bound, heat dipole, MSC 35K10, MSC 35R35, MSC 91G20,
JEL G13
-/

@[expose] public section

open MathFin.BlackScholes.AmericanPut.Stopping

namespace MathFin.BlackScholes.AmericanPut.Geometry
open Stopping Boundary Hyper
noncomputable section

/-- The scale `exp (-v² t - (3/2) log (1 + t))`, that is `e^{-v² t} (1 + t) ^ (-3/2)`. -/
def tailScale (v t : ℝ) := Real.exp (-(v^2)*t - 3/2 * Real.log (1+t))

/-- The explicit constant in the lower bound for the log-boundary gap. -/
def lowerCoeff (v m d : ℝ) :=
  let L := 1-d
  (seed v d * Real.exp (-(v^2)*L - (1+L)^2 - 3/2*Real.log (1+L) - (1+2*v)*L)) /
    (4*(m+1)^2*Real.exp ((m+1)*(2*L)))

theorem lowerCoeff_pos {v m d : ℝ} (hm : 0 < m) (hd : d < 0) :
    0 < lowerCoeff v m d := by
  unfold lowerCoeff
  exact div_pos (mul_pos (seed_pos v hd) (Real.exp_pos _)) (by positivity)

theorem deficit_quadratic {k m d y L : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hd : d < 0) (he : Real.exp d = m/(1+m)) (hy : 0 < y) (hL : y ≤ L) (h T : ℝ) :
    deficit k h m d (d+2*y) T ≤ (4*(m+1)^2*Real.exp ((m+1)*(2*L)))*y^2 := by
  have exp_quadratic_upper {u : ℝ} (hu : 0 ≤ u) :
      Real.exp u - 1 - u ≤ u^2 * Real.exp u := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
    nlinarith only [h,mul_le_mul_of_nonneg_left h hu]
  have hb : 1-Real.exp (d+2*y) ≤ canonicalPrice k h (d+2*y) T.toNNReal :=
    (le_max_left _ _).trans (canonicalPrice_bounds hk.le _ T.toNNReal).1
  have ht : Real.exp d*(m+1) = m := by rw [he]; field_simp; ring
  let z := (m+1)*(2*y)
  have hz : 0 ≤ z := by unfold z; positivity
  have hu : Real.exp z ≤ Real.exp ((m+1)*(2*L)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  rw [deficit_eq,add_sub_cancel_left]
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_left hb (Real.exp_pos (m*(2*y))).le) _).trans ?_
  rw [mul_sub, mul_one, ← Real.exp_add,
    show m*(2*y)+(d+2*y) = d+z by unfold z; ring,Real.exp_add]
  have hlin : Real.exp d*z = m*(2*y) := by unfold z; rw [← mul_assoc,ht]
  calc
    _ ≤ Real.exp d * (Real.exp z - 1 - z) := by linarith [Real.add_one_le_exp (m*(2*y))]
    _ ≤ Real.exp z - 1 - z := mul_le_of_le_one_left
      (by linarith [Real.add_one_le_exp z]) (Real.exp_le_one_iff.mpr hd.le)
    _ ≤ z^2 * Real.exp z := exp_quadratic_upper hz
    _ ≤ z^2 * Real.exp ((m+1)*(2*L)) := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
    _ = _ := by unfold z; ring

theorem floor_log_neg {k : ℝ} (hk : 0 < k) (h : ℝ) : Real.log (floorBoundary k h) < 0 := by
  rw [← Real.exp_lt_one_iff, Real.exp_log (floor_pos hk h)]
  unfold floorBoundary
  have hm := (perpetualExponent_pos (h := h) hk)
  exact (div_lt_iff₀ (by positivity)).mpr (by linarith)

/-- Unconditional lower estimate for the actual log exercise gap. -/
theorem canonical_sharp_lower {k h t : ℝ} (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    let v := speed k h
    let m := perpetualExponent k h
    let d := Real.log (floorBoundary k h)
    lowerCoeff v m d * tailScale v t ≤ canonicalLogBoundary k h t - d := by
  intro v m d
  let L := 1-d
  let b := canonicalLogBoundary k h t
  let y := b-d
  have hv : 0 < v := speed_pos hk h
  have hm : 0 < m := (perpetualExponent_pos (h := h) hk)
  have hd : d < 0 := floor_log_neg hk h
  have hL : 0 < L := by unfold L; linarith
  have he : Real.exp d = m/(1+m) := Real.exp_log (floor_pos hk h)
  have hy : 0 < y := sub_pos.mpr (log_floor_strict hk hh ht)
  have hB : Real.exp b = canonicalStockBoundary k h t :=
    Real.exp_log ((floor_pos hk h).trans (stock_floor_strict hk hh ht))
  have hb0 : b < 0 := by
    have hlt := canonicalStockBoundary_lt_one (k := k) (h := h) hk.le
      (Real.toNNReal_pos.mpr ht)
    rw [Real.coe_toNNReal t ht.le] at hlt
    exact Real.exp_lt_one_iff.mp (hB.trans_lt hlt)
  have hyl : y ≤ L := by unfold y L; linarith
  have hlow := moving_dipole hk hh hm hv hd he ((perpetualExponent_quadratic (h := h) hk.le))
    (by dsimp only [v, m]; rw [perpetualExponent_eq_speed_add]; ring) ht
    (log_floor_strict hk hh ht)
  let A := 4*(m+1)^2*Real.exp ((m+1)*(2*L))
  have hA : 0 < A := by unfold A; positivity
  have hq : hopfScale v L (seed v d) t * (1+2*v) * y ≤ A * y^2 := by
    have hi := deficit_quadratic hk hm hd he hy hyl h (t+1-b)
    rw [show d + 2*y = b+y by unfold y; ring] at hi
    exact le_trans hlow hi
  have hlin : hopfScale v L (seed v d) t ≤ A*y := by
    have hp : 0 < hopfScale v L (seed v d) t := mul_pos (seed_pos v hd) (Real.exp_pos _)
    apply le_of_mul_le_mul_right _ hy
    rw [mul_assoc A, ← sq]
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hp.le (by linarith)) hy.le).trans hq
  have hlog := Real.log_le_log (show 0 < 1+t+L by positivity)
    (show 1+t+L ≤ (1+L)*(1+t) by nlinarith)
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  change (seed v d * Real.exp (-(v^2)*L - (1+L)^2 - 3/2*Real.log (1+L) - (1+2*v)*L))
    / A * tailScale v t ≤ y
  rw [div_mul_eq_mul_div, div_le_iff₀ hA, mul_comm y]
  apply le_trans _ hlin
  unfold tailScale hopfScale
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (seed_pos v hd).le

end
end MathFin.BlackScholes.AmericanPut.Geometry
