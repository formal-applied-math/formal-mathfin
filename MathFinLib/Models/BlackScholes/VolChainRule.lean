/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.PDE
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The Black–Scholes price along a volatility curve

When the volatility used to price a call is itself a differentiable function `v` of the spot (or
forward), or of some other parameter, the derivative of the price is the Black–Scholes delta and
vega combined with the slope of `v`. This is the chain rule behind the SABR ATM-vol Greeks
(`MathFinLib/Models/ModelFree/SABRChainRuleGreeks.lean`); the Greeks it composes are `delta` and
`vega` of `PDE.lean`.

## Main results

All for `K, S, τ > 0`, a volatility curve `v` with `v x > 0` and `DifferentiableAt ℝ v x`.

* `hasDerivAt_bsCallFormula_S_chainRule`: for `s ↦ bsCallFormula K r (v s) s τ` (the curve
substituted for both
  arguments of `bsCallFormula`) the derivative is `Δ_BS + Λ_BS · v'`, with `v'` stated as `deriv v
  S`. It is
  proved from the joint Fréchet derivative of `bsCallFormula` in `(S, σ)`.
* `hasDerivAt_bsCallFormula_param_chainRule`: for `a ↦ bsCallFormula K r (v a) S τ` the derivative
is `Λ_BS · v'`.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 19.4
* [E. G. Haug, *The Complete Guide to Option Pricing Formulas*, 2nd ed.][Haug2007]

## Tags

volatility curve, chain rule, delta, vega, SABR, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real

/-- **The vol-curve Delta chain rule**: if the implied vol used to price a call is
itself a differentiable function `v` of the spot/forward — substituted for *both*
arguments of `bsCallFormula` simultaneously, `s ↦ bsCallFormula K r (v s) s τ` — the price's
derivative at
`S` is `Δ_BS + Λ_BS · v'`, the ordinary Black-Scholes delta and vega (both evaluated at
`σ = v S`) combined with the vol curve's own slope `v' = deriv v S`.

The proof is a total derivative: `bsCallFormula` is differentiable as a function of `(S, σ) ∈ ℝ × ℝ`
jointly (`fun_prop` over its elementary pieces, with `Phi`'s own `HasDerivAt` supplied for the
two composed `Phi ∘ bsd1`, `Phi ∘ bsd2` legs). Its Fréchet derivative `F` is identified on the
two coordinate directions with `hasDerivAt_bsCallFormula_S` and `hasDerivAt_bsCallFormula_sigma`,
and composing it
with the path `s ↦ (s, v s)` gives `F (1, v') = F (1, 0) + v' · F (0, 1)`. -/
theorem hasDerivAt_bsCallFormula_S_chainRule {K r : ℝ} (hK : 0 < K) {S τ : ℝ} (hS : 0 < S) {v : ℝ →
  ℝ}
    (hσ : 0 < v S) (hτ : 0 < τ) (hv : DifferentiableAt ℝ v S) :
    HasDerivAt (fun s ↦ bsCallFormula K r (v s) s τ)
      (Phi (bsd1 S K r (v S) τ)
        + S * gaussianPDFReal 0 1 (bsd1 S K r (v S) τ) * Real.sqrt τ * deriv v S) S := by
  have h1 : S / K ≠ 0 := div_ne_zero hS.ne' hK.ne'
  have h2 : v S * Real.sqrt τ ≠ 0 := mul_ne_zero hσ.ne' (Real.sqrt_pos.mpr hτ).ne'
  have hd1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ bsd1 p.1 K r p.2 τ) (S, v S) := by
    unfold bsd1; fun_prop (disch := assumption)
  have hd2 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ bsd2 p.1 K r p.2 τ) (S, v S) := by
    unfold bsd2 bsd1; fun_prop (disch := assumption)
  have hg : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ bsCallFormula K r p.2 p.1 τ) (S, v S) := by
    have hP1 := (hasDerivAt_Phi (bsd1 S K r (v S) τ)).differentiableAt.comp (S, v S) hd1
    have hP2 := (hasDerivAt_Phi (bsd2 S K r (v S) τ)).differentiableAt.comp (S, v S) hd2
    unfold bsCallFormula; fun_prop (disch := assumption)
  have hF := hg.hasFDerivAt
  have hS_eq : fderiv ℝ (fun p : ℝ × ℝ ↦ bsCallFormula K r p.2 p.1 τ) (S, v S) (1, 0) =
      Phi (bsd1 S K r (v S) τ) := by
    have h := hF.comp_hasDerivAt S ((hasDerivAt_id S).prodMk (hasDerivAt_const S (v S)))
    exact h.unique (hasDerivAt_bsCallFormula_S hK hσ hS hτ)
  have hσ_eq : fderiv ℝ (fun p : ℝ × ℝ ↦ bsCallFormula K r p.2 p.1 τ) (S, v S) (0, 1) =
      S * gaussianPDFReal 0 1 (bsd1 S K r (v S) τ) * Real.sqrt τ := by
    have h := hF.comp_hasDerivAt (v S) ((hasDerivAt_const (v S) S).prodMk (hasDerivAt_id (v S)))
    exact h.unique (hasDerivAt_bsCallFormula_sigma hK hS hσ hτ)
  have hlin : ((1 : ℝ), deriv v S) = (1, (0 : ℝ)) + deriv v S • ((0 : ℝ), (1 : ℝ)) := by simp
  have h := hF.comp_hasDerivAt S ((hasDerivAt_id S).prodMk hv.hasDerivAt)
  rw [hlin, map_add, map_smul, hS_eq, hσ_eq] at h
  exact h.congr_deriv (by simp; ring)

/-- **The vol-parameter Vega chain rule**: if the spot/forward is held FIXED and the vol
moves only through some other parameter `a` (e.g. `α`), the price's derivative in `a` is
just the ordinary Black-Scholes vega times the vol's own sensitivity, `Λ_BS · v'` — the
plain one-variable chain rule through `hasDerivAt_bsCallFormula_sigma` (no bivariate argument
needed, since only one argument of `bsCallFormula` moves). -/
theorem hasDerivAt_bsCallFormula_param_chainRule {K r S τ : ℝ} (hK : 0 < K) (hS : 0 < S) {v : ℝ → ℝ}
    {x : ℝ} (hσ : 0 < v x) (hτ : 0 < τ) (hv : DifferentiableAt ℝ v x) :
    HasDerivAt (fun a ↦ bsCallFormula K r (v a) S τ)
      (S * gaussianPDFReal 0 1 (bsd1 S K r (v x) τ) * Real.sqrt τ * deriv v x) x :=
  (hasDerivAt_bsCallFormula_sigma hK hS hσ hτ).comp x hv.hasDerivAt

end MathFinLib
