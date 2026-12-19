/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.PDE
public import MathFinLib.Models.BlackScholes.GreekSigns
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Smooth.Flat

/-!
# Spot-direction convexity of the Black–Scholes call

`StrikeConvexity.lean` packages convexity-in-`K` at four scales; this file
is its spot-direction dual at the two scales that make sense for `S`:

1. **Payoff level**, `S ↦ max(S − K, 0)`: the positive part of an affine
   function is convex (`convexOn_call_payoff_spot`, in `Probability/Analysis/CallPayoff.lean`).
2. **Continuous price level**, `S ↦ bsCallFormula K r σ S τ`: convex on `(0, ∞)` because the payoff
is,
   integrated over the terminal flow (`convexOn_bsCallFormula_S`, `PayoffFlow.lean`), and *strictly*
   convex by the second-derivative test — gamma is positive
   (`hasDerivAt_deriv_bsCallFormula_S` + `strictConvexOn_of_deriv2_pos'`).

Financially: pricing preserves the convexity of the payoff. Gamma-positivity
(`bsCallFormula_gamma_pos`) is the infinitesimal face of the same fact, and makes the
convexity strict. The supporting-tangent form below (`bsCallFormula_spot_tangent_le`,
slope = delta) is the workhorse for Jensen-type mixture bounds:
`MertonDominance.lean` and `JumpDiffusionMixing.lean` consume it to prove that a
jump-diffusion call dominates the Black–Scholes call, and `JumpImpliedVol.lean`
consumes the strict form (`bsCallFormula_spot_tangent_lt`) to make the domination strict.

## Main results

* `strictConvexOn_bsCallFormula_S`: `S ↦ bsCallFormula K r σ S τ` is strictly convex on `(0, ∞)`
(continuous price
  level); plain convexity, `convexOn_bsCallFormula_S`, is `PayoffFlow.lean`.
* `bsCallFormula_spot_tangent_lt`, `bsCallFormula_spot_tangent_le`: the price lies above its tangent
at any
  `S₀ > 0`, with slope delta, `bsCallFormula(S₀) + Φ(d₁(S₀))·(s − S₀) ≤ bsCallFormula(s)`, strictly
  away from the
  point of tangency.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], §4.5

## Tags

gamma positivity, price convexity in spot, convex payoff, tangent bound, Jensen mixture, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFinLib

open Set Real ProbabilityTheory

/-! ## The continuous-price face

The proof is the second-derivative test; the strike side instead integrates the payoff against
the standard normal law (`convexOn_bsCallFormula_K`):

* `hasDerivAt_bsCallFormula_S`: `∂_S bsCallFormula = Φ(d₁)` (delta) exists at every `S > 0`.
* `hasDerivAt_deriv_bsCallFormula_S`: `∂²_S bsCallFormula = ϕ(d₁)/(S σ √τ)` (gamma) exists at every
  `S > 0`, and it is positive (`bsCallFormula_gamma_pos`). -/

/-- **BS call price is strictly convex in the spot on `(0, ∞)`**: at every `S > 0` the gamma
`∂²_S bsCallFormula = ϕ(d₁)/(S σ √τ)` is positive (`bsCallFormula_gamma_pos`). -/
theorem strictConvexOn_bsCallFormula_S {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun s ↦ bsCallFormula K r σ s τ) :=
  strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
    (fun _ hS ↦ (hasDerivAt_bsCallFormula_S hK hσ hS hτ).continuousAt.continuousWithinAt)
    fun _ hS ↦ bsCallFormula_gamma_pos hK hσ hS hτ

/-- **The price lies strictly above its tangent away from `S₀`**: for `s ≠ S₀`,
`bsCallFormula(S₀) + Φ(d₁(S₀))·(s − S₀) < bsCallFormula(s)`. Strict convexity
(`strictConvexOn_bsCallFormula_S`) plus the
closed-form delta (`hasDerivAt_bsCallFormula_S`), through the slope comparison lemmas. -/
theorem bsCallFormula_spot_tangent_lt {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    (hτ : 0 < τ) {S₀ s : ℝ} (hS₀ : 0 < S₀) (hs : 0 < s) (hne : s ≠ S₀) :
    bsCallFormula K r σ S₀ τ + Phi (bsd1 S₀ K r σ τ) * (s - S₀) < bsCallFormula K r σ s τ := by
  have hconv := strictConvexOn_bsCallFormula_S (K := K) (r := r) (σ := σ) (τ := τ) hK hσ hτ
  have hder := hasDerivAt_bsCallFormula_S (K := K) (r := r) (σ := σ) hK hσ hS₀ hτ
  rcases hne.lt_or_gt with hlt | hgt
  · -- to the left of S₀: slope s S₀ < delta.
    have h := hconv.slope_lt_of_hasDerivAt (Set.mem_Ioi.mpr hs) (Set.mem_Ioi.mpr hS₀) hlt hder
    rw [slope_def_field] at h
    have h' := (div_lt_iff₀ (sub_pos.mpr hlt)).mp h
    linarith
  · -- to the right of S₀: delta < slope S₀ s.
    have h := hconv.lt_slope_of_hasDerivAt (Set.mem_Ioi.mpr hS₀) (Set.mem_Ioi.mpr hs) hgt hder
    rw [slope_def_field] at h
    have h' := (lt_div_iff₀ (sub_pos.mpr hgt)).mp h
    linarith

/-- **The price lies above its tangent at any `S₀ > 0`, with slope delta**:
`bsCallFormula(S₀) + Φ(d₁(S₀))·(s − S₀) ≤ bsCallFormula(s)`, the supporting-hyperplane form of
`convexOn_bsCallFormula_S`;
away from `S₀` it is `bsCallFormula_spot_tangent_lt`. -/
theorem bsCallFormula_spot_tangent_le {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    (hτ : 0 < τ) {S₀ s : ℝ} (hS₀ : 0 < S₀) (hs : 0 < s) :
    bsCallFormula K r σ S₀ τ + Phi (bsd1 S₀ K r σ τ) * (s - S₀) ≤ bsCallFormula K r σ s τ := by
  rcases eq_or_ne s S₀ with rfl | hne
  · simp
  · exact (bsCallFormula_spot_tangent_lt hK hσ hτ hS₀ hs hne).le

end MathFinLib
