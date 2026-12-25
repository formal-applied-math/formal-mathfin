/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, axknxla
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Bermudan.PricePhysicalUnits
public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.PositiveExerciseBoundary

/-! # Physical-unit identification of the canonical exercise boundary

The threshold is identified from payoff contact after exact stopping-price
normalization. No classical solution or boundary smoothness is assumed.

## Main results

* `brownianUsualAmericanPut_eq_payoff_iff`: for `0 < K`, `0 ≤ r`, `0 < σ` and `0 < τ`, the put of
  the usual Brownian space is worth its payoff exactly at the spots `S ≥ 0` up to the exercise
  boundary.
* `brownianUsualExerciseBoundary_eq_scaled_canonical`: under the same hypotheses the exercise
  boundary at remaining time `τ` is `K` times the canonical stock boundary at the normalized rates
  `2r/σ²`, `2q/σ²` and time `σ²/2 * τ`. The dividend yield `q` is any real number.
* `brownianUsualLogBoundary_normalization`: under the same hypotheses, the log of the boundary
  over `K` is the canonical log boundary at those normalized parameters.
* `brownianUsualExerciseBoundary_normalization`: for `0 < r` and `0 ≤ q ≤ r` the boundary is
  `K * exp` of the canonical log boundary at those normalized parameters.

## Tags

physical units, scaling, exercise boundary, payoff contact, normalization, MSC 35R35, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter MeasureTheory ProbabilityTheory Boundary
open scoped NNReal Topology

variable {K r q σ : ℝ}

/-- **The American put equals its payoff exactly at the spots up to the exercise boundary**, at
every positive time to maturity and for every sign of the dividend yield. -/
theorem brownianUsualAmericanPut_eq_payoff_iff (hK : 0 < K) (hr : 0 ≤ r) (hσ : 0 < σ) {S : ℝ}
    (hS : 0 ≤ S) {τ : ℝ≥0} (hτ : 0 < τ) :
    brownianUsualAmericanPut K r q σ S τ = max (K - S) 0 ↔
      S ≤ brownianUsualExerciseBoundary K r q σ τ := by
  let μ := completedMeasure gaussianLimit
  have hz : ∀ᵐ ω ∂μ, brownian 0 ω = 0 := isBrownianReal_brownian.eval_zero_ae_eq_zero
  have hp (S : ℝ) (hS : 0 < S) := brownianUsualAmericanPut_pos (q := q) hK hr hσ hS hτ
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  exact value_contact_iff_le_threshold (P := μ) (𝓕 := brownianUsualFiltration)
    brownian_completed_measurable hz hK hr hp hS

/-- **The exercise boundary in normalized units**: `K` times the canonical boundary at the
normalized rates and the normalized time `σ² τ / 2`. No sign is imposed on the dividend yield. -/
theorem brownianUsualExerciseBoundary_eq_scaled_canonical (hK : 0 < K) (hr : 0 ≤ r) (hσ : 0 < σ)
    {τ : ℝ} (hτ : 0 < τ) :
    brownianUsualExerciseBoundary K r q σ τ.toNNReal =
      K * canonicalStockBoundary (normalizedRate r σ) (normalizedRate q σ) (σ ^ 2 / 2 * τ) := by
  have hk : 0 ≤ normalizedRate r σ := by unfold normalizedRate; positivity
  have ht : 0 < σ ^ 2 / 2 * τ := by positivity
  have hb := (brownianUsualExerciseBoundary_bounds (q := q) (σ := σ) hK.le hr τ.toNNReal).1
  have hc : 0 ≤ K * canonicalStockBoundary (normalizedRate r σ) (normalizedRate q σ)
      (σ ^ 2 / 2 * τ) := mul_nonneg hK.le (canonicalStockBoundary_nonneg hk _)
  have hiff {S : ℝ} (hS : 0 < S) : S ≤ brownianUsualExerciseBoundary K r q σ τ.toNNReal ↔
      S ≤ K * canonicalStockBoundary (normalizedRate r σ) (normalizedRate q σ)
        (σ ^ 2 / 2 * τ) := by
    rw [← brownianUsualAmericanPut_eq_payoff_iff hK hr hσ hS.le (Real.toNNReal_pos.mpr hτ),
      brownianUsualAmericanPut_normalization hK hr hσ hS, Real.coe_toNNReal _ hτ.le,
      ← putPayoff_in_stock_units hK hS, mul_right_inj' hK.ne', canonicalPrice_contact_iff hk _ ht,
      Real.exp_log (div_pos hS hK), div_le_iff₀' hK]
  refine le_antisymm ?_ ?_
  · exact hb.eq_or_lt.elim (fun h ↦ h ▸ hc) fun h ↦ (hiff h).mp le_rfl
  · exact hc.eq_or_lt.elim (fun h ↦ h ▸ hb) fun h ↦ (hiff h).mpr le_rfl

theorem brownianUsualExerciseBoundary_normalization (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q)
    (hqr : q ≤ r) (hσ : 0 < σ) {τ : ℝ} (hτ : 0 < τ) :
    brownianUsualExerciseBoundary K r q σ τ.toNNReal =
      K*Real.exp (canonicalLogBoundary (normalizedRate r σ) (normalizedRate q σ) (σ^2/2*τ)) := by
  obtain ⟨hk,hh,hhk⟩ := Boundary.normalized_dividend_regime hr hq hqr hσ
  rw [brownianUsualExerciseBoundary_eq_scaled_canonical hK hr.le hσ hτ,
    exp_canonicalLogBoundary hk hh hhk (by positivity)]

theorem brownianUsualLogBoundary_normalization (hK : 0 < K) (hr : 0 ≤ r) (hσ : 0 < σ)
    {τ : ℝ} (hτ : 0 < τ) :
    Real.log (brownianUsualExerciseBoundary K r q σ τ.toNNReal/K) =
      canonicalLogBoundary (normalizedRate r σ) (normalizedRate q σ) (σ^2/2*τ) := by
  rw [brownianUsualExerciseBoundary_eq_scaled_canonical hK hr hσ hτ,
    mul_div_cancel_left₀ _ hK.ne', canonicalLogBoundary]

end MathFinLib.BlackScholes.AmericanPut.Stopping
