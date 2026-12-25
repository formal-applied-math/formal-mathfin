/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Models.BlackScholes.BSCallHypFromBrownian
public import MathFinLib.Probability.Brownian.BrownianExpMoment
public import MathFinLib.Probability.Brownian.GeometricBrownianMotion

/-!
# The Black–Scholes asset path

The model maps a Brownian path to the single underlying at every date. This
same model supplies the observations for contracts that read several dates.

## Main definitions

* `pathAssets`: the underlying `S₀ exp((r − σ²/2)t + σ Bₜ)`.

## Main results

* `pathAssets_eq_bsTerminal`: at a positive date the asset is the terminal
  Black–Scholes map applied to the standardised Brownian value.
* `exp_neg_mul_pathAssets`: discounting at the rate `r` lowers the drift by `r`.
* `pathAssets_nonneg`: a nonnegative spot gives a nonnegative path.
* `integrable_rpow_gbmValue`, `integral_rpow_gbmValue`: from a positive spot every real power `p` of
  the asset at a date is integrable, with mean `S₀ ^ p exp((p b + p (p - 1) σ² / 2) t)`.
* `integrable_gbm_pow`: every natural power of the asset at a date is integrable, for any spot.

## References

* [F. Black and M. Scholes, *The Pricing of Options and Corporate Liabilities*][BlackScholes1973].
* [S. E. Shreve, *Stochastic Calculus for Finance II*][ShreveSCFII], §4.5.

## Tags

Black–Scholes, geometric Brownian motion, path-dependent claims, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*}

/-- The Black–Scholes market along a Brownian path as a model map: the single asset is
`S_u = S₀ exp((r − σ²/2)u + σ B_u)` at every time `u`. -/
noncomputable def pathAssets (S_0 r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) : Unit → ℝ≥0 → Ω → ℝ :=
  fun _ u ω ↦ S_0 * Real.exp ((r - σ ^ 2 / 2) * u + σ * B u ω)

/-- The Black–Scholes model map along a path is `gbmValue` at the Brownian coordinate. -/
theorem pathAssets_eq_gbmValue (S_0 r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    pathAssets S_0 r σ B () t ω = gbmValue S_0 r σ t (B t ω) := rfl

/-- Discounting at the rate `r` the geometric Brownian path with drift `m` gives the one with drift
`m − r`. In the risk-neutral model `m = r`, and the discounted stock has no drift. -/
theorem exp_neg_mul_pathAssets (S_0 m r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    Real.exp (-r * t) * pathAssets S_0 m σ B () t ω = pathAssets S_0 (m - r) σ B () t ω :=
  exp_neg_mul_gbmValue S_0 m r σ t (B t ω)

/-- At a positive date `u` the geometric Brownian path is `bsTerminal` of the standardised
Brownian value `B_u / √u`: the `√u` cancels (`bsTerminal_via_brownian`). -/
theorem pathAssets_eq_bsTerminal (B : ℝ≥0 → Ω → ℝ) {u : ℝ≥0} (hu : 0 < (u : ℝ)) (S_0 r σ : ℝ)
    (ω : Ω) :
    pathAssets S_0 r σ B () u ω = bsTerminal S_0 r σ u (B u ω / Real.sqrt u) := by
  simpa [pathAssets] using (bsTerminal_via_brownian B (S_0 := S_0) (r := r) (σ := σ) hu ω).symm

/-- The geometric Brownian path is nonnegative at every date, for a nonnegative spot. -/
theorem pathAssets_nonneg (B : ℝ≥0 → Ω → ℝ) {S_0 : ℝ} (hS₀ : 0 ≤ S_0) (r σ : ℝ) (u : ℝ≥0)
    (ω : Ω) : 0 ≤ pathAssets S_0 r σ B () u ω :=
  mul_nonneg hS₀ (Real.exp_pos _).le

/-- A real power of the asset from a positive spot is one exponential of the Brownian value. -/
private theorem rpow_gbmValue {S : ℝ} (hS : 0 < S) (b σ p t w : ℝ) :
    gbmValue S b σ t w ^ p
      = S ^ p * Real.exp (p * ((b - σ ^ 2 / 2) * t)) * Real.exp (p * σ * w) := by
  rw [gbmValue, Real.mul_rpow hS.le (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc,
    ← Real.exp_add]
  congr 2
  ring

/-- From a positive spot every real power of the asset at a date is integrable. -/
theorem integrable_rpow_gbmValue {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal W Q) {S : ℝ} (hS : 0 < S) (b σ p : ℝ) (T : ℝ≥0) :
    Integrable (fun ω ↦ gbmValue S b σ T (W T ω) ^ p) Q := by
  simp only [rpow_gbmValue hS]
  exact (integrable_exp_mul_eval hB T _).const_mul _

/-- **The moments of geometric Brownian motion**: from a positive spot `S`, the mean of the `p`-th
power of the asset at the date `t` is `S ^ p exp((p b + p (p - 1) σ² / 2) t)`. -/
theorem integral_rpow_gbmValue {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal W Q) {S : ℝ} (hS : 0 < S) (b σ p : ℝ) (T : ℝ≥0) :
    ∫ ω, gbmValue S b σ T (W T ω) ^ p ∂Q
      = S ^ p * Real.exp ((p * b + p * (p - 1) * σ ^ 2 / 2) * T) := by
  simp only [rpow_gbmValue hS]
  rw [integral_const_mul, integral_exp_mul_eval hB, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Every natural power of the asset at a date is integrable, whatever the sign of the spot. -/
theorem integrable_gbm_pow {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal W Q) (S b σ : ℝ) (n : ℕ) (T : ℝ≥0) :
    Integrable (fun ω ↦ gbmValue S b σ T (W T ω) ^ n) Q := by
  have h (ω : Ω) : gbmValue S b σ T (W T ω) ^ n
      = S ^ n * gbmValue 1 b σ T (W T ω) ^ (n : ℝ) := by
    rw [Real.rpow_natCast, ← mul_pow, gbmValue, gbmValue, one_mul]
  simp only [h]
  exact (integrable_rpow_gbmValue hB one_pos b σ n T).const_mul _

end MathFinLib.Contracts.BlackScholes
