/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFin.Models.BlackScholes.PDE

/-!
# Higher-order Black–Scholes Greeks

For the European call price `V(S, σ, τ) = S Φ(d₁) − K e^{-rτ} Φ(d₂)`, the
second- and third-order Greeks, each stated for the price itself:

* **Vanna**: `∂/∂S (∂V/∂σ) = -ϕ(d₁) · d₂ / σ` (`hasDerivAt_S_deriv_bsCallFormula_sigma`).
* **Volga (aka vomma)**: `∂²V/∂σ² = vega · d₁ · d₂ / σ`, `bsVolga`
(`hasDerivAt_deriv_bsCallFormula_sigma`).
* **Charm**: `∂/∂τ (∂V/∂S) = ϕ(d₁) · ((r + σ²/2)τ − log(S/K)) / (2στ√τ)`
  (`hasDerivAt_tau_deriv_bsCallFormula_S`).
* **Speed**: `∂³V/∂S³ = -ϕ(d₁) (d₁ + σ√τ) / (S² σ² τ)` (`hasDerivAt_deriv_deriv_bsCallFormula_S`).
* **Color**: `∂/∂τ (∂²V/∂S²) = -ϕ(d₁) (1 + (2rτ − d₂σ√τ) d₁ / (σ√τ)) / (2Sτσ√τ)`
  (`hasDerivAt_tau_deriv_deriv_bsCallFormula_S`).
* **Zomma**: `∂/∂σ (∂²V/∂S²) = ϕ(d₁) (d₁ d₂ − 1) / (S σ² √τ)`
  (`hasDerivAt_sigma_deriv_deriv_bsCallFormula_S`).
* **Veta**: `∂/∂τ (∂V/∂σ) = -S ϕ(d₁) √τ (r d₁ / (σ√τ) − (1 + d₁ d₂) / (2τ))`
  (`hasDerivAt_tau_deriv_bsCallFormula_sigma`).
* **Ultima**: `∂/∂σ (∂²V/∂σ²) = -S ϕ(d₁) √τ (d₁ d₂ (1 − d₁ d₂) + d₁² + d₂²) / σ²`
  (`hasDerivAt_deriv_deriv_bsCallFormula_sigma`).

Color, zomma, veta and ultima are market-convention names, not carried by Hull's
Greek-letters chapter; each closed form is derived here from the lower-order Greek formulas
(gamma, vega, volga) and matches Haug's printed form as reproduced on Wikipedia's
"Greeks (finance)" page, which is the opened secondary source for the printed bracket.

Each comes in two steps. A formula lemma (`hasDerivAt_bsCallFormula_vanna`, …) differentiates
the closed form of the lower-order Greek. `hasDerivAt_deriv_of_eventually` (volga, speed,
ultima) or its mixed-partial form `hasDerivAt_deriv_param_of_eventually` (vanna, charm,
color, zomma, veta) then makes it a statement about the price, since that closed form is
the lower-order derivative near the point.

With `ϕ'(z) = -z · ϕ(z)`, each formula is one chain rule plus one product, quotient or
scalar rule. Volga's, zomma's and ultima's use the shortcut `∂_σ d₁ = -d₂/σ`
(`hasDerivAt_bsd1_sigma_clean` in `PDE.lean`), which compresses an otherwise messy quotient-rule
expression; vanna's uses `∂_S d₁` and collapses via `σ√τ − d₁ = -d₂`; color's and veta's
use the clean closed form of `∂_τ d₁` (`hasDerivAt_bsd1_tau`).

## Main definitions

* `bsVolga`: the Black–Scholes volga `bsVega · d₁ · d₂ / σ`, the closed form of `∂²V/∂σ²`.

## Main results

All for `K, σ, S, τ > 0`.

* `hasDerivAt_S_deriv_bsCallFormula_sigma`: vanna, `∂/∂S (∂V/∂σ) = −ϕ(d₁) d₂ / σ`.
* `hasDerivAt_deriv_bsCallFormula_sigma`: volga, `∂²V/∂σ² = bsVega · d₁ · d₂ / σ` (`bsVolga`), the
  derivative of `bsVega` (`PDE.lean`).
* `hasDerivAt_tau_deriv_bsCallFormula_S`: charm, `∂/∂τ (∂V/∂S) = ϕ(d₁) ((r + σ²/2)τ − log(S/K)) /
(2στ√τ)`.
* `hasDerivAt_deriv_deriv_bsCallFormula_S`: speed, `∂³V/∂S³ = −ϕ(d₁) (d₁ + σ√τ) / (S² σ² τ)`.
* `hasDerivAt_tau_deriv_deriv_bsCallFormula_S`: color, `∂/∂τ (∂²V/∂S²) =
  −ϕ(d₁) (1 + (2rτ − d₂σ√τ) d₁ / (σ√τ)) / (2Sτσ√τ)`.
* `hasDerivAt_sigma_deriv_deriv_bsCallFormula_S`: zomma, `∂/∂σ (∂²V/∂S²) = ϕ(d₁) (d₁ d₂ − 1) / (S σ²
√τ)`.
* `hasDerivAt_tau_deriv_bsCallFormula_sigma`: veta, `∂/∂τ (∂V/∂σ) =
  −S ϕ(d₁) √τ (r d₁ / (σ√τ) − (1 + d₁ d₂) / (2τ))`.
* `hasDerivAt_deriv_deriv_bsCallFormula_sigma`: ultima, `∂/∂σ (∂²V/∂σ²) =
  −S ϕ(d₁) √τ (d₁ d₂ (1 − d₁ d₂) + d₁² + d₂²) / σ²`.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 19.4
* [Wystup (2002)][Wystup2002]
* [E. G. Haug, *The Complete Guide to Option Pricing Formulas*, 2nd ed.][Haug2007]

## Tags

vanna, volga, vomma, speed, color, zomma, veta, ultima, third-order Greeks, higher-order
sensitivities, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Real

/-- **The vanna formula**: the S-derivative of the vega formula is `-ϕ(d₁) · d₂ / σ`. The
mixed partial of the price itself is `hasDerivAt_S_deriv_bsCallFormula_sigma`.

Strategy: vega-as-function-of-S is `S · ϕ(d₁(S)) · √τ`. Product rule:
`d/dS = ϕ(d₁) √τ + S · ϕ'(d₁) · ∂_S d₁ · √τ`. With `ϕ'(d₁) = -d₁ ϕ(d₁)` and
`∂_S d₁ = 1/(S σ √τ)`, the S's cancel:
`= ϕ(d₁) √τ - d₁ ϕ(d₁) / σ = ϕ(d₁) (σ√τ − d₁) / σ = -ϕ(d₁) d₂ / σ`. -/
private lemma hasDerivAt_bsCallFormula_vanna {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ s * gaussianPDFReal 0 1 (bsd1 s K r σ τ) * Real.sqrt τ)
      (-(gaussianPDFReal 0 1 (bsd1 S K r σ τ) * bsd2 S K r σ τ / σ)) S := by
  have h_sqrt_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have h_sqrt_ne : Real.sqrt τ ≠ 0 := h_sqrt_pos.ne'
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hS_ne : S ≠ 0 := hS.ne'
  have h_d1_S := hasDerivAt_bsd1_S (r := r) hK hσ hτ hS
  have h_pdf_d1 := (hasDerivAt_gaussianPDFReal_zero_one (bsd1 S K r σ τ)).comp S h_d1_S
  have h_id : HasDerivAt (fun s : ℝ ↦ s) 1 S := hasDerivAt_id S
  have h_prod := h_id.mul h_pdf_d1
  have h_full := h_prod.mul_const (Real.sqrt τ)
  convert h_full using 1 <;> try rfl
  simp only [Function.comp]
  rw [show bsd2 S K r σ τ = bsd1 S K r σ τ - σ * Real.sqrt τ from by rw [bsd2]]
  field_simp
  ring

/-- **Vanna**: `∂/∂S (∂V/∂σ) = -ϕ(d₁) · d₂ / σ`, for the call price itself: vega
`S · ϕ(d₁) · √τ` is `∂V/∂σ` at every spot `S > 0` (`hasDerivAt_bsCallFormula_sigma`), and its
S-derivative is the vanna formula (`hasDerivAt_bsCallFormula_vanna`). -/
theorem hasDerivAt_S_deriv_bsCallFormula_sigma {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ deriv (fun σ' ↦ bsCallFormula K r σ' s τ) σ)
      (-(gaussianPDFReal 0 1 (bsd1 S K r σ τ) * bsd2 S K r σ τ / σ)) S :=
  hasDerivAt_deriv_param_of_eventually
    ((eventually_gt_nhds hS).mono fun _ hs ↦ hasDerivAt_bsCallFormula_sigma hK hs hσ hτ)
    (hasDerivAt_bsCallFormula_vanna hK hσ hS hτ)

/-- **The volga (vomma) formula**: the σ-derivative of the vega formula is
`vega · d₁ · d₂ / σ`. The second σ-derivative of the price itself is
`hasDerivAt_deriv_bsCallFormula_sigma`.

Strategy: vega-as-function-of-σ is `S · ϕ(d₁(σ)) · √τ`. Chain rule via the
clean derivative `∂_σ d₁ = -d₂/σ` (above) and `ϕ'(d₁) = -d₁ ϕ(d₁)`:
`d/dσ[ϕ(d₁(σ))] = -d₁ ϕ(d₁) · (-d₂/σ) = d₁ d₂ ϕ(d₁) / σ`. Multiply by
constants S and √τ. -/
private lemma hasDerivAt_bsCallFormula_volga {K r S σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ)
  :
    HasDerivAt (fun s ↦ S * gaussianPDFReal 0 1 (bsd1 S K r s τ) * Real.sqrt τ)
      (S * gaussianPDFReal 0 1 (bsd1 S K r σ τ) * Real.sqrt τ
        * bsd1 S K r σ τ * bsd2 S K r σ τ / σ) σ := by
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have h_d1_σ := hasDerivAt_bsd1_sigma_clean S K r hσ hτ
  have h_pdf_d1 := (hasDerivAt_gaussianPDFReal_zero_one (bsd1 S K r σ τ)).comp σ h_d1_σ
  have h_S := h_pdf_d1.const_mul S
  have h_full := h_S.mul_const (Real.sqrt τ)
  convert h_full using 1 <;> try rfl
  field_simp

/-- The Black–Scholes **volga** (vomma) `vega · d₁ · d₂ / σ`: the closed form of the second
derivative of the call price in the volatility (`hasDerivAt_deriv_bsCallFormula_sigma`). -/
noncomputable def bsVolga (K r S T v : ℝ) : ℝ :=
  bsVega K r S T v * bsd1 S K r v T * bsd2 S K r v T / v

/-- **Volga (vomma)**: `∂²V/∂σ² = vega · d₁ · d₂ / σ`, for the call price itself: vega is
`∂V/∂σ` at every volatility `σ > 0` (`hasDerivAt_bsCallFormula_sigma`), and its σ-derivative is the
volga formula (`hasDerivAt_bsCallFormula_volga`). -/
theorem hasDerivAt_deriv_bsCallFormula_sigma {K r : ℝ} (hK : 0 < K) {S σ τ : ℝ} (hS : 0 < S)
    (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (deriv fun σ' ↦ bsCallFormula K r σ' S τ) (bsVolga K r S τ σ) σ :=
  hasDerivAt_deriv_of_eventually
    ((eventually_gt_nhds hσ).mono fun _ hσ' ↦ hasDerivAt_bsCallFormula_sigma hK hS hσ' hτ)
    (hasDerivAt_bsCallFormula_volga hS hσ hτ)

/-- **The charm formula**: the τ-derivative of the delta formula `Φ(d₁)` is
`ϕ(d₁) · ((r + σ²/2)τ − log(S/K)) / (2στ√τ)`, by the chain rule: `∂_τ d₁` already has a clean
closed form, so the magic identity is not needed. The mixed partial of the price itself is
`hasDerivAt_tau_deriv_bsCallFormula_S`. -/
private lemma hasDerivAt_bsCallFormula_charm {K r σ : ℝ} (hσ : 0 < σ)
    {S τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ Phi (bsd1 S K r σ t))
      (gaussianPDFReal 0 1 (bsd1 S K r σ τ)
        * (((r + σ ^ 2 / 2) * τ - Real.log (S / K)) / (2 * σ * τ * Real.sqrt τ))) τ :=
  (hasDerivAt_Phi (bsd1 S K r σ τ)).comp τ (hasDerivAt_bsd1_tau S K r σ hσ hτ)

/-- **Charm**: `∂/∂τ (∂V/∂S) = ϕ(d₁) · ((r + σ²/2)τ − log(S/K)) / (2στ√τ)`, for the call
price itself: the delta `Φ(d₁)` is `∂V/∂S` at every maturity `τ > 0` (`hasDerivAt_bsCallFormula_S`),
and its τ-derivative is the charm formula (`hasDerivAt_bsCallFormula_charm`). -/
theorem hasDerivAt_tau_deriv_bsCallFormula_S {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ deriv (fun s ↦ bsCallFormula K r σ s t) S)
      (gaussianPDFReal 0 1 (bsd1 S K r σ τ) *
        (((r + σ ^ 2 / 2) * τ - Real.log (S / K)) / (2 * σ * τ * Real.sqrt τ))) τ :=
  hasDerivAt_deriv_param_of_eventually
    ((eventually_gt_nhds hτ).mono fun _ ht ↦ hasDerivAt_bsCallFormula_S hK hσ hS ht)
    (hasDerivAt_bsCallFormula_charm hσ hτ)

/-- **The speed formula**: the S-derivative of the gamma formula is
`-ϕ(d₁) (d₁ + σ√τ) / (S² σ² τ)`. The third derivative of the price itself is
`hasDerivAt_deriv_deriv_bsCallFormula_S`.

Gamma is the quotient `ϕ(d₁(S)) / (S σ √τ)` (`hasDerivAt_deriv_bsCallFormula_S`), so speed is
one quotient rule away. Numerator derivative is `ϕ'(d₁) ∂_S d₁ = -d₁ ϕ(d₁)/(S σ √τ)`;
denominator derivative is the constant `σ √τ`. The two contributions carry `d₁`
and `σ√τ` respectively, which is where the `d₁ + σ√τ` numerator comes from —
and note the denominator is `S² σ² τ`, not `S² σ √τ`. -/
private lemma hasDerivAt_bsCallFormula_SSS {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ gaussianPDFReal 0 1 (bsd1 s K r σ τ) / (s * σ * Real.sqrt τ))
      (-(gaussianPDFReal 0 1 (bsd1 S K r σ τ) * (bsd1 S K r σ τ + σ * Real.sqrt τ)
        / (S ^ 2 * σ ^ 2 * τ))) S := by
  have h_sqrt_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have h_sqrt_ne : Real.sqrt τ ≠ 0 := h_sqrt_pos.ne'
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hS_ne : S ≠ 0 := hS.ne'
  have h_num := (hasDerivAt_gaussianPDFReal_zero_one (bsd1 S K r σ τ)).comp S
    (hasDerivAt_bsd1_S (r := r) hK hσ hτ hS)
  have h_den : HasDerivAt (fun s : ℝ ↦ s * σ * Real.sqrt τ) (σ * Real.sqrt τ) S := by
    simpa using ((hasDerivAt_id S).mul_const σ).mul_const (Real.sqrt τ)
  -- Pin the quotient's expected type so `.div` elaborates against the goal's
  -- instances rather than handing back a Pi-`/` of functions.
  have h : HasDerivAt (fun s ↦ gaussianPDFReal 0 1 (bsd1 s K r σ τ) / (s * σ * Real.sqrt τ))
      ((-(bsd1 S K r σ τ * gaussianPDFReal 0 1 (bsd1 S K r σ τ)) * (1 / (S * σ * Real.sqrt τ))
            * (S * σ * Real.sqrt τ)
          - gaussianPDFReal 0 1 (bsd1 S K r σ τ) * (σ * Real.sqrt τ))
        / (S * σ * Real.sqrt τ) ^ 2) S :=
    h_num.div h_den (by positivity)
  convert h using 1
  rw [show S ^ 2 * σ ^ 2 * τ = (S * σ * Real.sqrt τ) ^ 2 from by
    rw [mul_pow, mul_pow, Real.sq_sqrt hτ.le]]
  field_simp
  ring

/-- **Speed**: `∂³V/∂S³ = -ϕ(d₁) (d₁ + σ√τ) / (S² σ² τ)`, for the call price itself: the
genuine gamma `hasDerivAt_deriv_bsCallFormula_S` holds on all of `S > 0`, and the derivative of its
formula is `hasDerivAt_bsCallFormula_SSS`. -/
theorem hasDerivAt_deriv_deriv_bsCallFormula_S {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (deriv (deriv fun s ↦ bsCallFormula K r σ s τ))
      (-(gaussianPDFReal 0 1 (bsd1 S K r σ τ) * (bsd1 S K r σ τ + σ * Real.sqrt τ) /
        (S ^ 2 * σ ^ 2 * τ))) S :=
  hasDerivAt_deriv_of_eventually
    ((eventually_gt_nhds hS).mono fun _ hs ↦ hasDerivAt_deriv_bsCallFormula_S hK hσ hs hτ)
    (hasDerivAt_bsCallFormula_SSS hK hσ hS hτ)

/-- **The color formula**: the τ-derivative of the gamma formula `ϕ(d₁) / (S σ √τ)` is
`-ϕ(d₁) · (1 + (2 r τ - d₂ σ √τ) · d₁ / (σ √τ)) / (2 S τ σ √τ)`. The mixed partial of the
price itself is `hasDerivAt_tau_deriv_deriv_bsCallFormula_S`.

Strategy: one quotient rule on the gamma formula. The numerator derivative is
`ϕ'(d₁) ∂_τ d₁ = -d₁ ϕ(d₁) ∂_τ d₁` with the clean closed form of `∂_τ d₁`
(`hasDerivAt_bsd1_tau`); the denominator `S σ √τ` contributes `S σ / (2 √τ)`. -/
private lemma hasDerivAt_bsCallFormula_color {K r σ : ℝ} (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ gaussianPDFReal 0 1 (bsd1 S K r σ t) / (S * σ * Real.sqrt t))
      (-(gaussianPDFReal 0 1 (bsd1 S K r σ τ) *
        (1 + (2 * r * τ - bsd2 S K r σ τ * σ * Real.sqrt τ) *
          (bsd1 S K r σ τ / (σ * Real.sqrt τ))) / (2 * S * τ * σ * Real.sqrt τ))) τ := by
  have h_sqrt_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have h_sqrt_ne : Real.sqrt τ ≠ 0 := h_sqrt_pos.ne'
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hS_ne : S ≠ 0 := hS.ne'
  have h_d1 := hasDerivAt_bsd1_tau S K r σ hσ hτ
  have h_num := (hasDerivAt_gaussianPDFReal_zero_one (bsd1 S K r σ τ)).comp τ h_d1
  have h_sqrt_deriv : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt τ)) τ :=
    Real.hasDerivAt_sqrt hτ.ne'
  have h_den : HasDerivAt (fun t : ℝ ↦ S * σ * Real.sqrt t)
      (S * σ * (1 / (2 * Real.sqrt τ))) τ :=
    h_sqrt_deriv.const_mul (S * σ)
  have h : HasDerivAt (fun t ↦ gaussianPDFReal 0 1 (bsd1 S K r σ t) / (S * σ * Real.sqrt t))
      ((-(bsd1 S K r σ τ * gaussianPDFReal 0 1 (bsd1 S K r σ τ)) *
            (((r + σ ^ 2 / 2) * τ - Real.log (S / K)) / (2 * σ * τ * Real.sqrt τ)) *
          (S * σ * Real.sqrt τ)
        - gaussianPDFReal 0 1 (bsd1 S K r σ τ) * (S * σ * (1 / (2 * Real.sqrt τ))))
        / (S * σ * Real.sqrt τ) ^ 2) τ :=
    h_num.div h_den (by positivity)
  have hsplit : bsd1 S K r σ τ * (σ * Real.sqrt τ)
      = Real.log (S / K) + (r + σ ^ 2 / 2) * τ := by
    rw [bsd1]
    field_simp
  convert h using 1
  rw [show bsd2 S K r σ τ = bsd1 S K r σ τ - σ * Real.sqrt τ from by rw [bsd2]]
  field_simp
  have hpow : Real.sqrt τ ^ 3 = τ * Real.sqrt τ := by
    rw [pow_succ, Real.sq_sqrt hτ.le, mul_comm]
  linear_combination hsplit * (2 * gaussianPDFReal 0 1 (bsd1 S K r σ τ) * Real.sqrt τ *
      bsd1 S K r σ τ)
    + Real.sq_sqrt hτ.le * (-(2 * gaussianPDFReal 0 1 (bsd1 S K r σ τ) * σ))
    + hpow * (-(2 * gaussianPDFReal 0 1 (bsd1 S K r σ τ) * σ ^ 2 * bsd1 S K r σ τ))

/-- **Color**: `∂/∂τ (∂²V/∂S²) = -ϕ(d₁) · (1 + (2 r τ - d₂ σ √τ) · d₁ / (σ √τ)) / (2 S τ σ √τ)`,
the market-convention name for the τ-decay of gamma, for the call price itself: the gamma
formula `ϕ(d₁) / (S σ √τ)` is the second S-derivative of the price at every maturity `τ > 0`
(`hasDerivAt_deriv_bsCallFormula_S`), and its τ-derivative is the color formula
(`hasDerivAt_bsCallFormula_color`). -/
theorem hasDerivAt_tau_deriv_deriv_bsCallFormula_S {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ deriv (deriv fun s ↦ bsCallFormula K r σ s t) S)
      (-(gaussianPDFReal 0 1 (bsd1 S K r σ τ) *
        (1 + (2 * r * τ - bsd2 S K r σ τ * σ * Real.sqrt τ) *
          (bsd1 S K r σ τ / (σ * Real.sqrt τ))) / (2 * S * τ * σ * Real.sqrt τ))) τ :=
  hasDerivAt_deriv_param_of_eventually
    ((eventually_gt_nhds hτ).mono fun _ ht ↦ hasDerivAt_deriv_bsCallFormula_S hK hσ hS ht)
    (hasDerivAt_bsCallFormula_color hσ hS hτ)

/-- **The zomma formula**: the σ-derivative of the gamma formula `ϕ(d₁) / (S σ √τ)` is
`ϕ(d₁) (d₁ d₂ - 1) / (S σ² √τ)`. The mixed partial of the price itself is
`hasDerivAt_sigma_deriv_deriv_bsCallFormula_S`.

Strategy: one quotient rule with the clean shortcut `∂_σ d₁ = -d₂ / σ`
(`hasDerivAt_bsd1_sigma_clean`): the numerator derivative is `-d₁ ϕ(d₁) · (-d₂ / σ)`, the
denominator `S σ √τ` contributes `S √τ`. -/
private lemma hasDerivAt_bsCallFormula_zomma {K r : ℝ} {S σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ)
    (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ gaussianPDFReal 0 1 (bsd1 S K r s τ) / (S * s * Real.sqrt τ))
      (gaussianPDFReal 0 1 (bsd1 S K r σ τ) * (bsd1 S K r σ τ * bsd2 S K r σ τ - 1) /
        (S * σ ^ 2 * Real.sqrt τ)) σ := by
  have h_sqrt_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hS_ne : S ≠ 0 := hS.ne'
  have h_d1 := hasDerivAt_bsd1_sigma_clean S K r hσ hτ
  have h_num := (hasDerivAt_gaussianPDFReal_zero_one (bsd1 S K r σ τ)).comp σ h_d1
  have h_den : HasDerivAt (fun s : ℝ ↦ S * s * Real.sqrt τ) (S * Real.sqrt τ) σ := by
    simpa using ((hasDerivAt_id σ).const_mul S).mul_const (Real.sqrt τ)
  have h : HasDerivAt (fun s ↦ gaussianPDFReal 0 1 (bsd1 S K r s τ) / (S * s * Real.sqrt τ))
      ((-(bsd1 S K r σ τ * gaussianPDFReal 0 1 (bsd1 S K r σ τ)) * (-(bsd2 S K r σ τ) / σ) *
          (S * σ * Real.sqrt τ)
        - gaussianPDFReal 0 1 (bsd1 S K r σ τ) * (S * Real.sqrt τ)) /
        (S * σ * Real.sqrt τ) ^ 2) σ :=
    h_num.div h_den (by positivity)
  convert h using 1
  field_simp

/-- **Zomma**: `∂/∂σ (∂²V/∂S²) = ϕ(d₁) (d₁ d₂ - 1) / (S σ² √τ)`, the market-convention name
for the sensitivity of gamma to volatility, for the call price itself: the gamma formula
`ϕ(d₁) / (S σ √τ)` is the second S-derivative of the price at every volatility `σ > 0`
(`hasDerivAt_deriv_bsCallFormula_S`), and its σ-derivative is the zomma formula
(`hasDerivAt_bsCallFormula_zomma`). -/
theorem hasDerivAt_sigma_deriv_deriv_bsCallFormula_S {K r : ℝ} (hK : 0 < K)
    {S σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (fun v ↦ deriv (deriv fun s ↦ bsCallFormula K r v s τ) S)
      (gaussianPDFReal 0 1 (bsd1 S K r σ τ) * (bsd1 S K r σ τ * bsd2 S K r σ τ - 1) /
        (S * σ ^ 2 * Real.sqrt τ)) σ :=
  hasDerivAt_deriv_param_of_eventually
    ((eventually_gt_nhds hσ).mono fun _ hv ↦ hasDerivAt_deriv_bsCallFormula_S hK hv hS hτ)
    (hasDerivAt_bsCallFormula_zomma hS hσ hτ)

/-- **The veta formula**: the τ-derivative of the vega formula `S ϕ(d₁) √τ` is
`-S ϕ(d₁) √τ · (r d₁ / (σ √τ) - (1 + d₁ d₂) / (2 τ))`. The mixed partial of the price
itself is `hasDerivAt_tau_deriv_bsCallFormula_sigma`.

Strategy: one product rule on `S ϕ(d₁(τ)) √τ`: the pdf derivative is `-d₁ ϕ(d₁) ∂_τ d₁`
with the clean closed form of `∂_τ d₁` (`hasDerivAt_bsd1_tau`), and `√τ` contributes
`1 / (2 √τ)`. -/
private lemma hasDerivAt_bsCallFormula_veta {K r σ : ℝ} (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ S * gaussianPDFReal 0 1 (bsd1 S K r σ t) * Real.sqrt t)
      (-(S * gaussianPDFReal 0 1 (bsd1 S K r σ τ) * Real.sqrt τ *
        (r * bsd1 S K r σ τ / (σ * Real.sqrt τ)
          - (1 + bsd1 S K r σ τ * bsd2 S K r σ τ) / (2 * τ)))) τ := by
  have hτ_ne : τ ≠ 0 := hτ.ne'
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have h_sqrt_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have h_sqrt_ne : Real.sqrt τ ≠ 0 := h_sqrt_pos.ne'
  have hd1 : HasDerivAt (fun t ↦ bsd1 S K r σ t)
      ((r + σ ^ 2 / 2) / (σ * Real.sqrt τ) - bsd1 S K r σ τ / (2 * τ)) τ := by
    have h := hasDerivAt_bsd1_tau S K r σ hσ hτ
    convert h using 1
    rw [bsd1]
    field_simp
    ring
  have h_num := (hasDerivAt_gaussianPDFReal_zero_one (bsd1 S K r σ τ)).comp τ hd1
  have h_sqrt_deriv : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt τ)) τ :=
    Real.hasDerivAt_sqrt hτ.ne'
  have h_full := (h_num.const_mul S).mul h_sqrt_deriv
  simp only [Function.comp_apply] at h_full
  convert h_full using 1
  rw [show bsd2 S K r σ τ = bsd1 S K r σ τ - σ * Real.sqrt τ from by rw [bsd2]]
  field_simp
  have hpow : Real.sqrt τ ^ 3 = Real.sqrt τ * τ := by
    rw [pow_succ, Real.sq_sqrt hτ.le, mul_comm]
  linear_combination Real.sq_sqrt hτ.le *
      (gaussianPDFReal 0 1 (bsd1 S K r σ τ) * σ)
    + hpow * (-(gaussianPDFReal 0 1 (bsd1 S K r σ τ) * σ ^ 2 * bsd1 S K r σ τ))

/-- **Veta**: `∂/∂τ (∂V/∂σ) = -S ϕ(d₁) √τ · (r d₁ / (σ √τ) - (1 + d₁ d₂) / (2 τ))`, the
market-convention name for the time decay of vega, for the call price itself: the vega
formula `S ϕ(d₁) √τ` is `∂V/∂σ` at every maturity `τ > 0` (`hasDerivAt_bsCallFormula_sigma`), and
its
τ-derivative is the veta formula (`hasDerivAt_bsCallFormula_veta`). -/
theorem hasDerivAt_tau_deriv_bsCallFormula_sigma {K r : ℝ} (hK : 0 < K)
    {S σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ deriv (fun v ↦ bsCallFormula K r v S t) σ)
      (-(S * gaussianPDFReal 0 1 (bsd1 S K r σ τ) * Real.sqrt τ *
        (r * bsd1 S K r σ τ / (σ * Real.sqrt τ)
          - (1 + bsd1 S K r σ τ * bsd2 S K r σ τ) / (2 * τ)))) τ :=
  hasDerivAt_deriv_param_of_eventually
    ((eventually_gt_nhds hτ).mono fun _ ht ↦ hasDerivAt_bsCallFormula_sigma hK hS hσ ht)
    (hasDerivAt_bsCallFormula_veta hσ hS hτ)

/-- **The ultima formula**: the σ-derivative of the volga formula
`S ϕ(d₁) √τ d₁ d₂ / σ` is `-S ϕ(d₁) √τ (d₁ d₂ (1 - d₁ d₂) + d₁² + d₂²) / σ²`. The third
σ-derivative of the price itself is `hasDerivAt_deriv_deriv_bsCallFormula_sigma`.

Strategy: one product rule plus the quotient by σ on the volga formula, with the clean
shortcuts `∂_σ d₁ = -d₂ / σ` (`hasDerivAt_bsd1_sigma_clean`) and `∂_σ d₂ = -d₂ / σ - √τ`. -/
private lemma hasDerivAt_bsCallFormula_ultima {K r : ℝ} {S σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ)
    (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ S * gaussianPDFReal 0 1 (bsd1 S K r s τ) * Real.sqrt τ *
        bsd1 S K r s τ * bsd2 S K r s τ / s)
      (-(S * gaussianPDFReal 0 1 (bsd1 S K r σ τ) * Real.sqrt τ *
        (bsd1 S K r σ τ * bsd2 S K r σ τ * (1 - bsd1 S K r σ τ * bsd2 S K r σ τ) +
          bsd1 S K r σ τ ^ 2 + bsd2 S K r σ τ ^ 2) / σ ^ 2)) σ := by
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have h_d1 := hasDerivAt_bsd1_sigma_clean S K r hσ hτ
  have h_sqrt : HasDerivAt (fun s : ℝ ↦ s * Real.sqrt τ) (Real.sqrt τ) σ := by
    simpa using (hasDerivAt_id σ).mul_const (Real.sqrt τ)
  have hd2 : HasDerivAt (fun s : ℝ ↦ bsd1 S K r s τ - s * Real.sqrt τ)
      (-(bsd2 S K r σ τ) / σ - Real.sqrt τ) σ :=
    h_d1.sub h_sqrt
  have h_d2 : HasDerivAt (fun s ↦ bsd2 S K r s τ) (-(bsd2 S K r σ τ) / σ - Real.sqrt τ) σ := by
    rw [← show (fun s : ℝ ↦ bsd1 S K r s τ - s * Real.sqrt τ) = fun s ↦ bsd2 S K r s τ from by
      funext s; rw [bsd2]]
    exact hd2
  have h_pdf := (hasDerivAt_gaussianPDFReal_zero_one (bsd1 S K r σ τ)).comp σ h_d1
  have h_chain := (((h_pdf.mul h_d1).mul h_d2).div (hasDerivAt_id σ)
    (show σ ≠ 0 from hσ.ne')).const_mul (S * Real.sqrt τ)
  simp only [Function.comp_apply, Pi.mul_apply, Pi.div_apply] at h_chain
  convert h_chain using 1
  · funext s
    simp only [id_eq]
    ring
  · rw [show bsd2 S K r σ τ = bsd1 S K r σ τ - σ * Real.sqrt τ from by rw [bsd2]]
    simp only [id_eq]
    field_simp
    ring

/-- **Ultima**: `∂/∂σ (∂²V/∂σ²) = -S ϕ(d₁) √τ (d₁ d₂ (1 - d₁ d₂) + d₁² + d₂²) / σ²`, the
market-convention name for the sensitivity of volga to volatility, for the call price itself:
the volga formula is `∂²V/∂σ²` at every volatility `σ > 0` (`hasDerivAt_deriv_bsCallFormula_sigma`),
and its σ-derivative is the ultima formula (`hasDerivAt_bsCallFormula_ultima`). -/
theorem hasDerivAt_deriv_deriv_bsCallFormula_sigma {K r : ℝ} (hK : 0 < K)
    {S σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (deriv (deriv fun v ↦ bsCallFormula K r v S τ))
      (-(S * gaussianPDFReal 0 1 (bsd1 S K r σ τ) * Real.sqrt τ *
        (bsd1 S K r σ τ * bsd2 S K r σ τ * (1 - bsd1 S K r σ τ * bsd2 S K r σ τ) +
          bsd1 S K r σ τ ^ 2 + bsd2 S K r σ τ ^ 2) / σ ^ 2)) σ :=
  hasDerivAt_deriv_of_eventually
    ((eventually_gt_nhds hσ).mono fun _ hv ↦ hasDerivAt_deriv_bsCallFormula_sigma hK hS hv hτ)
    (hasDerivAt_bsCallFormula_ultima hS hσ hτ)

end MathFin
