/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Models.ModelFree.SVI.Market.TailCondition
public import MathFin.Models.ModelFree.SVI.Parametrisation.Derivatives
public import Mathlib.Analysis.Convex.Deriv

/-!
# The shape of a raw SVI slice: non-negativity, convexity and linear wings

The raw SVI total variance `w(k) = a + b(ρ(k − m) + √((k − m)² + σ²))` is a smooth convex curve
with two linear wings. For `b ≥ 0` and `ρ² ≤ 1`:

* its minimum value is `a + bσ√(1 − ρ²)`, attained at `k = m − ρσ/√(1 − ρ²)` when `ρ² < 1`, so
  `w ≥ 0` everywhere exactly when `a + bσ√(1 − ρ²) ≥ 0` (`variance_nonneg_iff`);
* it is convex for `σ > 0` (`convexOn_variance`), its second derivative `bσ²/((k − m)² + σ²)^{3/2}`
  being nonnegative;
* its wings are linear, `w(k)/|k| → b(1 + ρ)` as `k → +∞` and `w(k)/|k| → b(1 − ρ)` as
  `k → −∞` (`tendsto_variance_div_abs_atTop`, `tendsto_variance_div_abs_atBot`).

The wing slopes are `b(1 + ρ)` on the right and `b(1 − ρ)` on the left: the issue's text has them
the other way round, against the formula of `variance`. These are the facts about a single slice
that need no price; that the slice is free of butterfly arbitrage is `butterflyFreeFormula_iff` and
the tail condition `b(1 + ρ) < 2` of `TailCondition.lean`.

## Main results

* `variance_ge`: `a + bσ√(1 − ρ²) ≤ w(k)` for `b, σ ≥ 0` and `ρ² ≤ 1`.
* `variance_nonneg_iff`: for `b, σ ≥ 0` and `ρ² < 1`, `w ≥ 0` everywhere iff
  `0 ≤ a + bσ√(1 − ρ²)`.
* `convexOn_variance`: `w` is convex for `b ≥ 0` and `σ > 0`.
* `tendsto_variance_div_abs_atTop`, `tendsto_variance_div_abs_atBot`: the slopes of the wings.

## References

* [Gatheral and Jacquier, *Arbitrage-free SVI volatility surfaces*][GatheralJacquier2014]
* [J. Gatheral, *The Volatility Surface: A Practitioner's Guide*][Gatheral2006]

## Tags

raw SVI, total variance slice, convexity, positive variance, linear wings, smile asymptotics,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin
namespace SVI

open Filter Topology Set

/-- The core inequality: `ρx + √(x² + σ²) ≥ σ√(1 − ρ²)`, since the square of the left side
exceeds `σ²(1 − ρ²)` by `(x + ρ√(x² + σ²))²`. -/
theorem sigma_mul_sqrt_le (σ ρ x : ℝ) (hσ : 0 ≤ σ) (hρ : ρ ^ 2 ≤ 1) :
    σ * Real.sqrt (1 - ρ ^ 2) ≤ ρ * x + Real.sqrt (x ^ 2 + σ ^ 2) := by
  have hu : Real.sqrt (x ^ 2 + σ ^ 2) ^ 2 = x ^ 2 + σ ^ 2 := Real.sq_sqrt (by positivity)
  have hv : 0 ≤ ρ * x + Real.sqrt (x ^ 2 + σ ^ 2) := by
    have h1 : |ρ * x| ≤ Real.sqrt (x ^ 2 + σ ^ 2) :=
      (abs_mul ρ x ▸ mul_le_of_le_one_left (abs_nonneg x) ((sq_le_one_iff_abs_le_one ρ).1 hρ)).trans
        (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg σ)))
    linarith [neg_abs_le (ρ * x)]
  have h2 : (σ * Real.sqrt (1 - ρ ^ 2)) ^ 2 ≤ (ρ * x + Real.sqrt (x ^ 2 + σ ^ 2)) ^ 2 := by
    have : (ρ * x + Real.sqrt (x ^ 2 + σ ^ 2)) ^ 2 - σ ^ 2 * (1 - ρ ^ 2) =
        (x + ρ * Real.sqrt (x ^ 2 + σ ^ 2)) ^ 2 := by linear_combination (1 - ρ ^ 2) * hu
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.2 hρ)]
    nlinarith [sq_nonneg (x + ρ * Real.sqrt (x ^ 2 + σ ^ 2))]
  calc σ * Real.sqrt (1 - ρ ^ 2) = Real.sqrt ((σ * Real.sqrt (1 - ρ ^ 2)) ^ 2) :=
        (Real.sqrt_sq (mul_nonneg hσ (Real.sqrt_nonneg _))).symm
    _ ≤ Real.sqrt ((ρ * x + Real.sqrt (x ^ 2 + σ ^ 2)) ^ 2) := Real.sqrt_le_sqrt h2
    _ = ρ * x + Real.sqrt (x ^ 2 + σ ^ 2) := Real.sqrt_sq hv

/-- **The minimum of the slice.** For `b, σ ≥ 0` and `ρ² ≤ 1`, the total variance is at least
`a + bσ√(1 − ρ²)` at every log-strike. -/
theorem variance_ge (p : Params) (hb : 0 ≤ p.b) (hσ : 0 ≤ p.sigma) (hρ : p.rho ^ 2 ≤ 1) (k : ℝ) :
    p.a + p.b * (p.sigma * Real.sqrt (1 - p.rho ^ 2)) ≤ variance p k := by
  unfold variance
  linarith [mul_le_mul_of_nonneg_left (sigma_mul_sqrt_le p.sigma p.rho (k - p.m) hσ hρ) hb]

/-- The minimum is attained at `k = m − ρσ/√(1 − ρ²)` when `σ > 0` and `ρ² < 1`. -/
theorem variance_eq_min (p : Params) (hσ : 0 < p.sigma) (hρ : p.rho ^ 2 < 1) :
    variance p (p.m - p.rho * p.sigma / Real.sqrt (1 - p.rho ^ 2)) =
      p.a + p.b * (p.sigma * Real.sqrt (1 - p.rho ^ 2)) := by
  have hs : 0 < Real.sqrt (1 - p.rho ^ 2) := Real.sqrt_pos.2 (sub_pos.2 hρ)
  have hs2 : Real.sqrt (1 - p.rho ^ 2) ^ 2 = 1 - p.rho ^ 2 := Real.sq_sqrt (sub_pos.2 hρ).le
  have hu : Real.sqrt ((p.m - p.rho * p.sigma / Real.sqrt (1 - p.rho ^ 2) - p.m) ^ 2 +
      p.sigma ^ 2) = p.sigma / Real.sqrt (1 - p.rho ^ 2) := by
    rw [← Real.sqrt_sq (div_nonneg hσ.le hs.le)]
    congr 1
    field_simp
    rw [hs2]
    ring
  unfold variance
  rw [hu]
  congr 2
  field_simp
  rw [hs2]
  ring

/-- **Non-negativity of the slice.** For `b ≥ 0`, `σ > 0` and `ρ² < 1`, the total variance is
nonnegative at every log-strike exactly when `a + bσ√(1 − ρ²) ≥ 0`. -/
theorem variance_nonneg_iff (p : Params) (hb : 0 ≤ p.b) (hσ : 0 < p.sigma) (hρ : p.rho ^ 2 < 1) :
    (∀ k, 0 ≤ variance p k) ↔ 0 ≤ p.a + p.b * (p.sigma * Real.sqrt (1 - p.rho ^ 2)) :=
  ⟨fun h ↦ variance_eq_min p hσ hρ ▸ h _,
    fun h k ↦ h.trans (variance_ge p hb hσ.le hρ.le k)⟩

/-- **Convexity of the slice.** For `b ≥ 0` and `σ > 0` the raw SVI total variance is convex in
the log-strike: its second derivative `curvature` is `bσ²/((k − m)² + σ²)^{3/2} ≥ 0`. -/
theorem convexOn_variance (p : Params) (hb : 0 ≤ p.b) (hσ : 0 < p.sigma) :
    ConvexOn ℝ univ (variance p) := by
  refine convexOn_univ_of_deriv2_nonneg (fun k ↦ (variance_hasDerivAt p hσ k).differentiableAt)
    ?_ fun k ↦ ?_
  · rw [deriv_variance p hσ]
    exact fun k ↦ (slope_hasDerivAt p hσ k).differentiableAt
  · show 0 ≤ deriv (deriv (variance p)) k
    rw [deriv_variance p hσ, deriv_slope p hσ]
    exact div_nonneg (mul_nonneg hb (sq_nonneg _)) (pow_nonneg (Real.sqrt_nonneg _) 3)

/-- Reflecting the log-strike, `k ↦ −k`, swaps the skew `ρ ↦ −ρ` and the centre `m ↦ −m`. -/
theorem variance_neg (p : Params) (k : ℝ) :
    variance { p with rho := -p.rho, m := -p.m } (-k) = variance p k := by
  have : (-k - -p.m) ^ 2 = (k - p.m) ^ 2 := by ring
  simp only [variance, this]
  ring

/-- **The right wing.** For `b ≥ 0`, `w(k)/|k| → b(1 + ρ)` as `k → +∞`: the variance lies between
its asymptote `a + b(1 + ρ)(k − m)` and the asymptote shifted by `b|σ|`. -/
theorem tendsto_variance_div_abs_atTop (p : Params) (hb : 0 ≤ p.b) :
    Tendsto (fun k ↦ variance p k / |k|) atTop (𝓝 (p.b * (1 + p.rho))) := by
  have hdiv (c : ℝ) : Tendsto (fun k : ℝ ↦ c / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hL : Tendsto (fun k : ℝ ↦ p.b * (1 + p.rho) + (p.a - p.b * (1 + p.rho) * p.m) / k) atTop
      (𝓝 (p.b * (1 + p.rho))) := by
    simpa using (hdiv (p.a - p.b * (1 + p.rho) * p.m)).const_add (p.b * (1 + p.rho))
  have hU : Tendsto (fun k : ℝ ↦ p.b * (1 + p.rho) +
      (p.a - p.b * (1 + p.rho) * p.m + p.b * |p.sigma|) / k) atTop (𝓝 (p.b * (1 + p.rho))) := by
    simpa using (hdiv (p.a - p.b * (1 + p.rho) * p.m + p.b * |p.sigma|)).const_add
      (p.b * (1 + p.rho))
  have hsq : Tendsto (fun k ↦ variance p k / k) atTop (𝓝 (p.b * (1 + p.rho))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with k hk
      rw [le_div_iff₀ hk]
      have e : (p.b * (1 + p.rho) + (p.a - p.b * (1 + p.rho) * p.m) / k) * k =
          p.a + p.b * (1 + p.rho) * (k - p.m) := by field_simp; ring
      linarith [asymptote_le_variance p hb k]
    · filter_upwards [eventually_gt_atTop (max 0 p.m)] with k hk
      have hk0 : 0 < k := (le_max_left _ _).trans_lt hk
      rw [div_le_iff₀ hk0]
      have e : (p.b * (1 + p.rho) + (p.a - p.b * (1 + p.rho) * p.m + p.b * |p.sigma|) / k) * k =
          p.a + p.b * (1 + p.rho) * (k - p.m) + p.b * |p.sigma| := by field_simp; ring
      linarith [variance_le_asymptote_add p hb ((le_max_right _ _).trans hk.le)]
  refine hsq.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [abs_of_pos hk]

/-- **The left wing.** For `b ≥ 0`, `w(k)/|k| → b(1 − ρ)` as `k → −∞`: the right wing of the
reflected slice (`variance_neg`). -/
theorem tendsto_variance_div_abs_atBot (p : Params) (hb : 0 ≤ p.b) :
    Tendsto (fun k ↦ variance p k / |k|) atBot (𝓝 (p.b * (1 - p.rho))) := by
  have h : Tendsto (fun k ↦ variance p k / |k|) atBot (𝓝 (p.b * (1 + -p.rho))) :=
    ((tendsto_variance_div_abs_atTop { p with rho := -p.rho, m := -p.m } hb).comp
      tendsto_neg_atBot_atTop).congr fun k ↦ by simp [variance_neg]
  rwa [← sub_eq_add_neg] at h

end SVI
end MathFin
