/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.BSCallHypFromBrownian
public import MathFinLib.Probability.Brownian.Ito.ItoLemma2D

/-!
# The Black–Scholes asset path

The model maps a Brownian path to the single underlying at every date. This
same model supplies the observations for contracts that read several dates.

## Main definitions

* `pathAssets`: the underlying `S₀ exp((r − σ²/2)t + σ Bₜ)`.

## Main results

* `pathAssets_eq_bsTerminal`: at a positive date the asset is the terminal
  Black–Scholes map applied to the standardised Brownian value.
* `pathAssets_nonneg`: a nonnegative spot gives a nonnegative path.

## References

* [F. Black and M. Scholes, *The Pricing of Options and Corporate Liabilities*][BlackScholes1973].
* [S. E. Shreve, *Stochastic Calculus for Finance II*][ShreveSCFII], §4.5.

## Tags

Black–Scholes, geometric Brownian motion, path-dependent claims, MSC 91G20, JEL G13
-/

@[expose] public section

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

end MathFinLib.Contracts.BlackScholes
