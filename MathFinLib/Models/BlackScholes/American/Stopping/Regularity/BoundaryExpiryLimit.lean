/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.BoundaryContinuity
public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.BoundaryPhysicalUnits

/-! # The canonical exercise boundary tends to the strike at expiry

For `0 < r` and `0 ≤ q ≤ r`, the optimal-stopping exercise boundary of the American put
converges to the strike as time to expiry decreases to zero: `B(τ) → K` as `τ ↓ 0`.

Only this cell is covered. The cells `q > r > 0`, `q < 0`, and negative rates (including the
double-boundary case) are not treated here, because the underlying boundary theory assumes
`0 < r` and `0 ≤ q ≤ r`.

## Main results

* `tendsto_brownianUsualExerciseBoundary_expiry`: for `K, σ > 0`, `0 < r` and `0 ≤ q ≤ r`, the
  exercise boundary `brownianUsualExerciseBoundary K r q σ τ.toNNReal` tends to `K` as `τ ↓ 0`.

## References

* [Andersen and Lake, *Fast American option pricing: the double-boundary case*][AndersenLake2021]
* [Andersen, Lake and Offengenden, *High-performance American option
  pricing*][AndersenLakeOffengenden2016]

## Tags

exercise boundary at expiry, boundary tends to strike, free boundary, American put, dividend yield,
MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Filter Boundary
open scoped Topology

/-- The canonical exercise boundary of the American put converges to the strike `K` at
expiry, `lim_{τ ↓ 0} B(τ) = K`, when `0 < r` and `0 ≤ q ≤ r`. -/
theorem tendsto_brownianUsualExerciseBoundary_expiry {K r q σ : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hqr : q ≤ r) (hσ : 0 < σ) :
    Tendsto (fun τ : ℝ ↦ brownianUsualExerciseBoundary K r q σ τ.toNNReal)
      (𝓝[>] 0) (𝓝 K) := by
  obtain ⟨hk, hh, hhk⟩ := Boundary.normalized_dividend_regime hr hq hqr hσ
  have hcont : ContinuousAt
      (fun τ : ℝ ↦ K * canonicalStockBoundary (normalizedRate r σ) (normalizedRate q σ)
        (σ ^ 2 / 2 * τ)) 0 := by
    refine continuousAt_const.mul (ContinuousAt.comp (g := canonicalStockBoundary _ _) ?_ ?_)
    · simpa using canonicalStockBoundary_continuousAt hk hh hhk le_rfl
    · fun_prop
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [mul_zero, canonicalStockBoundary_initial hk.le, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (brownianUsualExerciseBoundary_eq_scaled_canonical hK hr hq hqr hσ hτ).symm

end MathFinLib.BlackScholes.AmericanPut.Stopping
