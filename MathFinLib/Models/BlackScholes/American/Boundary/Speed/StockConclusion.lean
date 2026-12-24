/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Boundary.Speed.StrictBoundarySpeed

/-!
# Strict stock-boundary curvature, with no extra speed assumption

The classical pricing contract now implies both weak log curvature and
strictly negative speed. These give strictly positive stock curvature in
calendar time and in time remaining. Canonical stopping-value identification is
still a separate obligation; strict logarithmic curvature is not asserted.

## Main definitions

* `remainingTimeBoundary`: the stock-price boundary in time remaining, `E · exp (b (σ² τ / 2))`.

## Main results

* `dividend_stock_curvature`: for a `DividendPutSolution`, `0 < E`, `0 < σ` and `T < expiry`, the
  stock-price boundary `stockBoundary E σ expiry b` has strictly positive second derivative at
  `T`.
* `dividend_remainingTime_curvature`: for `0 < E`, `0 < σ` and `τ > 0`,
  `remainingTimeBoundary E σ b` has strictly positive second derivative at `τ`.
* `dividend_boundary_conclusions`: for a `DividendPutSolution`, `0 < E` and `0 < σ`, one has
  `b' < 0` and `b'' ≥ 0` for all `t > 0`, and strictly positive second derivative of
  `remainingTimeBoundary E σ b` for all `τ > 0`.

## Tags

stock boundary curvature, strict convexity, exercise boundary, remaining time boundary, MSC 35R35,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Boundary

theorem dividend_stock_curvature {k h : ℝ} {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hp : DividendPutSolution k h p b)
    {E σ expiry T : ℝ} (hE : 0 < E) (hσ : 0 < σ) (hT : T < expiry) :
    0 < deriv (deriv (stockBoundary E σ expiry b)) T :=
  Comparison.stock_curvature_of_strict_speed hp (fun _ ht => hp.boundary_deriv_neg ht) hE hσ hT

/-- Stock-price boundary in time remaining: `E*Real.exp (b (σ^2/2*τ))`. -/
noncomputable def remainingTimeBoundary (E σ : ℝ) (b : ℝ → ℝ) (τ : ℝ) : ℝ :=
  E*Real.exp (b (σ^2/2*τ))

theorem dividend_remainingTime_curvature {k h : ℝ} {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hp : DividendPutSolution k h p b) {E σ τ : ℝ}
    (hE : 0 < E) (hσ : 0 < σ) (hτ : 0 < τ) :
    0 < deriv (deriv (remainingTimeBoundary E σ b)) τ := by
  have hfun : remainingTimeBoundary E σ b = fun s => stockBoundary E σ 0 b (-s) := by
    funext s
    simp [remainingTimeBoundary,stockBoundary,normalizedTime]
  have h2 (f : ℝ → ℝ) (x : ℝ) : deriv (deriv f) x = iteratedDeriv 2 f x := by
    rw [iteratedDeriv_eq_iterate]; rfl
  rw [hfun, h2, iteratedDeriv_comp_neg, ← h2]
  simpa using dividend_stock_curvature hp hE hσ (neg_neg_of_pos hτ)

/-- The proposed derivative conclusions together, for the classical pricing
contract. No additional monotonicity, curvature, or strictness input occurs. -/
theorem dividend_boundary_conclusions {k h : ℝ} {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hp : DividendPutSolution k h p b) {E σ : ℝ} (hE : 0 < E) (hσ : 0 < σ) :
    (∀ t, 0 < t → deriv b t < 0) ∧
    (∀ t, 0 < t → 0 ≤ deriv (deriv b) t) ∧
    (∀ τ, 0 < τ → 0 < deriv (deriv (remainingTimeBoundary E σ b)) τ) :=
  ⟨fun _ ht => hp.boundary_deriv_neg ht, Comparison.dividend_log_curvature hp,
    fun _ hτ => dividend_remainingTime_curvature hp hE hσ hτ⟩

end MathFinLib.BlackScholes.AmericanPut.Boundary
