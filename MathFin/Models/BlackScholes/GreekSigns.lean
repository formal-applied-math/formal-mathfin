/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFin.Models.BlackScholes.PDE
public import MathFin.Models.BlackScholes.StrikeGreeks

/-!
# Black-Scholes Greek sign constraints

The signs of the BS Greeks are determined by the structure of the call
price formula and the positivity of the standard-normal PDF/CDF. They are
collected here as named lemmas — the library has the individual derivatives
scattered across `PDE.lean`, `StrikeGreeks.lean`, and `HigherGreeks.lean`,
but the sign constraints are not explicitly stated. Rho, theta, the strike derivatives and gamma
are signed as derivatives of the price itself.

The sign constraints are the *qualitative* content of the BS Greeks: a
trader can read each sign off the formula and the table below.

| Greek | Sign for call | Reason |
|---|---|---|
| δ = ∂_S V    | ≥ 0    | `Φ(d_1) ∈ [0, 1]` |
| γ = ∂²_S V   | > 0    | `ϕ(d_1) > 0`, positive denominator |
| ν = ∂_σ V    | > 0    | `S · ϕ(d_1) · √τ > 0` (already in ImpliedVolatility.lean) |
| ρ = ∂_r V    | ≥ 0    | `K · τ · e^{−rτ} · Φ(d_2) ≥ 0` |
| ∂_K V        | ≤ 0    | `−e^{−rτ} · Φ(d_2) ≤ 0` (call decreases in strike) |
| ∂²_K V       | ≥ 0    | `e^{−rτ} · ϕ(d_2)/(K σ √τ) ≥ 0` (Breeden-Litzenberger) |

Read through the mean value theorem, these signs say that a call is increasing and convex in
spot, increasing in vol, decreasing and convex in strike, and increasing in rate, and a put
decreasing in spot and rate and increasing in strike. This file states the signs of the
derivatives `deriv V` and `deriv (deriv V)` of the price itself, for the call and the put,
each computed by the lemma cited below, and the monotonicity each sign gives; the one exception
is the call delta, stated on the formula `Φ(d₁)` it equals (`hasDerivAt_bsV_S`), and vega is
`bsV_vega_pos`. Stated as
properties of the price elsewhere: convexity in spot (`bsV_spot_convexOn`), strict monotonicity
in vol (`bsV_strictMonoOn_sigma`), convexity in strike (`bsV_strike_convexOn`), and a call
non-increasing in the dividend yield (`antitone_bsVDiv_q`, `DividendsGreeks.lean`).

## Main results

* `bsV_delta_nonneg`, `bsV_delta_le_one`: `Φ(d_1) ∈ [0, 1]` (`∂_S V` by `hasDerivAt_bsV_S`).
* `bsV_gamma_pos`: gamma, `deriv (deriv V) S` (`hasDerivAt_deriv_bsV_S`), is `> 0`.
* `bsV_rho_nonneg`: rho, `deriv (fun r ↦ V) r` (`hasDerivAt_bsV_r`), is `≥ 0`.
* `bsV_partial_K_nonpos`: the strike derivative `deriv (fun k ↦ V) K` (`hasDerivAt_bsV_K`)
  is `≤ 0`.
* `bsV_partial_KK_nonneg`: the second strike derivative `deriv (deriv V) K`
  (`hasDerivAt_deriv_bsV_K`) is `≥ 0`.
* `bsV_theta_tau_nonneg`: for `r ≥ 0` the derivative `deriv (fun t ↦ V) τ`
  (`hasDerivAt_bsV_tau`) is `≥ 0` (calendar theta `Θ = −∂_τ V ≤ 0`, Hull §19.5).
* `bsP_delta_nonpos`, `bsP_rho_nonpos`, `bsP_partial_K_nonneg`: the put column of Hull
  Table 19.6 as signs of `deriv bsP` (`hasDerivAt_bsP_S`, `hasDerivAt_bsP_r`,
  `hasDerivAt_bsP_K`, each the call derivative corrected by put–call parity `bsP_eq_bsV`):
  put delta `≤ 0`, put rho `≤ 0`, put strike derivative `≥ 0`. Put vega equals call vega
  (`hasDerivAt_bsP_sigma`), whose sign is `bsV_vega_pos`. Put theta has no unconditional sign:
  for `r > 0` a deep in-the-money put has positive calendar theta (`Θ_put → r K e^{−rτ}` as
  `S → 0`; not formalized here).
* `bsV_monotoneOn_S`, `bsV_monotone_r`, `bsV_antitoneOn_K`, `bsV_monotoneOn_tau` (for `r ≥ 0`),
  `bsP_antitoneOn_S`, `bsP_antitone_r`, `bsP_monotoneOn_K`: the price is monotone in spot,
  rate, strike and maturity as the signs above say, by `monotoneOn_of_deriv_nonneg` and
  `antitoneOn_of_deriv_nonpos` on `(0, ∞)` (all of `ℝ` for the rate).

## Tags

Greeks, delta gamma vega, sign of sensitivities, option sensitivities, monotonicity of price,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

/-! ## Delta sign constraints -/

/-- **Call delta is non-negative**: `0 ≤ Φ(d_1)`. -/
theorem bsV_delta_nonneg (S K r σ τ : ℝ) : 0 ≤ Phi (bsd1 S K r σ τ) :=
  Phi_nonneg _

/-- **Call delta is at most 1**: `Φ(d_1) ≤ 1`. -/
theorem bsV_delta_le_one (S K r σ τ : ℝ) : Phi (bsd1 S K r σ τ) ≤ 1 :=
  Phi_le_one _

/-! ## Gamma sign constraint -/

/-- **Call gamma is strictly positive**: `∂²V/∂S² > 0`, for the price itself. The second
derivative is the gamma formula `ϕ(d_1) / (S σ √τ)` (`hasDerivAt_deriv_bsV_S`), positive for
`S, σ, τ > 0`. Convexity in spot is `bsV_spot_convexOn`, strict convexity
`bsV_spot_strictConvexOn` (`SpotConvexity.lean`). -/
theorem bsV_gamma_pos {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    0 < deriv (deriv fun s ↦ bsV K r σ s τ) S := by
  rw [(hasDerivAt_deriv_bsV_S hK hσ hS hτ).deriv, bsGamma]
  exact div_pos (gaussianPDFReal_pos 0 1 _ (one_ne_zero : (1 : ℝ≥0) ≠ 0))
    (mul_pos (mul_pos hS hσ) (Real.sqrt_pos.mpr hτ))

/-! ## Rho sign constraint -/

/-- **Call rho is non-negative**: `∂V/∂r ≥ 0`, for the price itself. The derivative is
`K · τ · e^{−rτ} · Φ(d_2)` (`hasDerivAt_bsV_r`). The monotonicity it gives is `bsV_monotone_r`. -/
theorem bsV_rho_nonneg {K σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {S : ℝ} (hS : 0 < S) (r : ℝ) :
    0 ≤ deriv (fun r' ↦ bsV K r' σ S τ) r := by
  rw [(hasDerivAt_bsV_r hK hσ hτ hS r).deriv]
  have := Phi_nonneg (bsd2 S K r σ τ)
  positivity

/-! ## Strike-direction sign constraints -/

/-- **Partial in strike is non-positive**: `∂V/∂K ≤ 0`, for the price itself. The derivative is
`−e^{−rτ} · Φ(d_2)` (`hasDerivAt_bsV_K`). The monotonicity it gives is `bsV_antitoneOn_K`. -/
theorem bsV_partial_K_nonpos {S r σ : ℝ} (hS : 0 < S) (hσ : 0 < σ) {K τ : ℝ} (hK : 0 < K)
    (hτ : 0 < τ) :
    deriv (fun k ↦ bsV k r σ S τ) K ≤ 0 := by
  rw [(hasDerivAt_bsV_K hS hσ hK hτ).deriv]
  have := Phi_nonneg (bsd2 S K r σ τ)
  exact neg_nonpos.2 (by positivity)

/-- **Second partial in strike is non-negative**: `∂²V/∂K² ≥ 0` for `S, K, σ, τ > 0`, for the
price itself. The second derivative is `e^{−rτ} · ϕ(d_2) / (K · σ · √τ)`
(`hasDerivAt_deriv_bsV_K`). This is the *infinitesimal* face of butterfly non-negativity
(`butterfly_payoff_nonneg`); via Breeden-Litzenberger it equals `e^{−rτ}` times the implied PDF,
which must be non-negative because it *is* a probability density. -/
theorem bsV_partial_KK_nonneg {S r σ : ℝ} (hS : 0 < S) (hσ : 0 < σ) {K τ : ℝ} (hK : 0 < K)
    (hτ : 0 < τ) :
    0 ≤ deriv (deriv fun k ↦ bsV k r σ S τ) K := by
  rw [(hasDerivAt_deriv_bsV_K hS hσ hK hτ).deriv]
  have h_exp_nn : 0 ≤ Real.exp (-(r * τ)) := (Real.exp_pos _).le
  have h_pdf_nn : 0 ≤ gaussianPDFReal 0 1 (bsd2 S K r σ τ) :=
    gaussianPDFReal_nonneg _ _ _
  have h_den_pos : 0 < K * σ * Real.sqrt τ :=
    mul_pos (mul_pos hK hσ) (Real.sqrt_pos.mpr hτ)
  exact div_nonneg (mul_nonneg h_exp_nn h_pdf_nn) h_den_pos.le

/-! ## Theta and put-side sign constraints -/

/-- **Call theta sign**: for `r ≥ 0` the derivative `∂V/∂τ` of the price itself, namely
`σ S ϕ(d₁)/(2√τ) + r K e^{−rτ} Φ(d₂)` (`hasDerivAt_bsV_tau`), is `≥ 0`; i.e. the calendar theta
`Θ = −∂_τ V` of a call on a non-dividend-paying stock is `≤ 0`. -/
theorem bsV_theta_tau_nonneg {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hr : 0 ≤ r)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    0 ≤ deriv (fun t ↦ bsV K r σ S t) τ := by
  rw [(hasDerivAt_bsV_tau hK hσ hS hτ).deriv]
  have := gaussianPDFReal_nonneg 0 1 (bsd1 S K r σ τ)
  have := Phi_nonneg (bsd2 S K r σ τ)
  positivity

/-- **Put delta is non-positive**: `∂P/∂S ≤ 0`, for the price itself. The derivative is
`Φ(d₁) − 1` (`hasDerivAt_bsP_S`, the call delta less the `−S` of put–call parity `bsP_eq_bsV`). -/
theorem bsP_delta_nonpos {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    deriv (fun s ↦ bsP K r σ s τ) S ≤ 0 := by
  rw [(hasDerivAt_bsP_S hK hσ hS hτ).deriv]
  exact sub_nonpos.mpr (Phi_le_one _)

/-- **Put rho is non-positive**: `∂P/∂r ≤ 0`, for the price itself. The derivative is
`−K τ e^{−rτ} Φ(−d₂)` (`hasDerivAt_bsP_r`, the call rho less `K τ e^{−rτ}` from parity). -/
theorem bsP_rho_nonpos {K σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {S : ℝ} (hS : 0 < S) (r : ℝ) :
    deriv (fun r' ↦ bsP K r' σ S τ) r ≤ 0 := by
  rw [(hasDerivAt_bsP_r hK hσ hτ hS r).deriv]
  have := Phi_nonneg (-bsd2 S K r σ τ)
  exact neg_nonpos.mpr (by positivity)

/-- **Put partial in strike is non-negative**: `∂P/∂K ≥ 0`, for the price itself. The derivative
is `e^{−rτ} Φ(−d₂)` (`hasDerivAt_bsP_K`). -/
theorem bsP_partial_K_nonneg {S r σ : ℝ} (hS : 0 < S) (hσ : 0 < σ) {K τ : ℝ} (hK : 0 < K)
    (hτ : 0 < τ) :
    0 ≤ deriv (fun k ↦ bsP k r σ S τ) K := by
  rw [(hasDerivAt_bsP_K hS hσ hK hτ).deriv]
  have := Phi_nonneg (-bsd2 S K r σ τ)
  positivity

/-! ## Monotonicity of the price -/

/-- A function differentiable on a convex set with `deriv ≥ 0` there is monotone on it. -/
private lemma monotoneOn_of_deriv_nonneg_on {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → ℝ}
    (hf : ∀ x ∈ D, DifferentiableAt ℝ f x) (h : ∀ x ∈ D, 0 ≤ deriv f x) : MonotoneOn f D :=
  monotoneOn_of_deriv_nonneg hD (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).differentiableWithinAt)
    fun x hx ↦ h x (interior_subset hx)

/-- A function differentiable on a convex set with `deriv ≤ 0` there is antitone on it. -/
private lemma antitoneOn_of_deriv_nonpos_on {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → ℝ}
    (hf : ∀ x ∈ D, DifferentiableAt ℝ f x) (h : ∀ x ∈ D, deriv f x ≤ 0) : AntitoneOn f D :=
  antitoneOn_of_deriv_nonpos hD (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).differentiableWithinAt)
    fun x hx ↦ h x (interior_subset hx)

/-- **The call price is non-decreasing in the spot** on `(0, ∞)`: the delta `Φ(d₁)`
(`hasDerivAt_bsV_S`) is non-negative. -/
theorem bsV_monotoneOn_S {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    MonotoneOn (fun s ↦ bsV K r σ s τ) (Set.Ioi 0) :=
  monotoneOn_of_deriv_nonneg_on (convex_Ioi 0)
    (fun _ hS ↦ (hasDerivAt_bsV_S hK hσ hS hτ).differentiableAt) fun _ hS ↦ by
      rw [(hasDerivAt_bsV_S hK hσ hS hτ).deriv]
      exact Phi_nonneg _

/-- **The call price is non-decreasing in the rate**: rho (`bsV_rho_nonneg`) is non-negative. -/
theorem bsV_monotone_r {K σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {S : ℝ} (hS : 0 < S) :
    Monotone fun r ↦ bsV K r σ S τ :=
  monotone_of_deriv_nonneg (fun r ↦ (hasDerivAt_bsV_r hK hσ hτ hS r).differentiableAt)
    (bsV_rho_nonneg hK hσ hτ hS)

/-- **The call price is non-increasing in the strike** on `(0, ∞)`: `∂_K V ≤ 0`
(`bsV_partial_K_nonpos`). -/
theorem bsV_antitoneOn_K {S r σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    AntitoneOn (fun k ↦ bsV k r σ S τ) (Set.Ioi 0) :=
  antitoneOn_of_deriv_nonpos_on (convex_Ioi 0)
    (fun _ hK ↦ (hasDerivAt_bsV_K hS hσ hK hτ).differentiableAt)
    fun _ hK ↦ bsV_partial_K_nonpos hS hσ hK hτ

/-- **The call price is non-decreasing in the time to maturity** on `(0, ∞)` for `r ≥ 0`:
`∂_τ V ≥ 0` (`bsV_theta_tau_nonneg`). -/
theorem bsV_monotoneOn_tau {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hr : 0 ≤ r)
    {S : ℝ} (hS : 0 < S) :
    MonotoneOn (fun t ↦ bsV K r σ S t) (Set.Ioi 0) :=
  monotoneOn_of_deriv_nonneg_on (convex_Ioi 0)
    (fun _ hτ ↦ (hasDerivAt_bsV_tau hK hσ hS hτ).differentiableAt)
    fun _ hτ ↦ bsV_theta_tau_nonneg hK hσ hr hS hτ

/-- **The put price is non-increasing in the spot** on `(0, ∞)`: `∂_S P ≤ 0`
(`bsP_delta_nonpos`). -/
theorem bsP_antitoneOn_S {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    AntitoneOn (fun s ↦ bsP K r σ s τ) (Set.Ioi 0) :=
  antitoneOn_of_deriv_nonpos_on (convex_Ioi 0)
    (fun _ hS ↦ (hasDerivAt_bsP_S hK hσ hS hτ).differentiableAt)
    fun _ hS ↦ bsP_delta_nonpos hK hσ hS hτ

/-- **The put price is non-increasing in the rate**: `∂_r P ≤ 0` (`bsP_rho_nonpos`). -/
theorem bsP_antitone_r {K σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {S : ℝ} (hS : 0 < S) :
    Antitone fun r ↦ bsP K r σ S τ :=
  antitone_of_deriv_nonpos (fun r ↦ (hasDerivAt_bsP_r hK hσ hτ hS r).differentiableAt)
    (bsP_rho_nonpos hK hσ hτ hS)

/-- **The put price is non-decreasing in the strike** on `(0, ∞)`: `∂_K P ≥ 0`
(`bsP_partial_K_nonneg`). -/
theorem bsP_monotoneOn_K {S r σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    MonotoneOn (fun k ↦ bsP k r σ S τ) (Set.Ioi 0) :=
  monotoneOn_of_deriv_nonneg_on (convex_Ioi 0)
    (fun _ hK ↦ (hasDerivAt_bsP_K hS hσ hK hτ).differentiableAt)
    fun _ hK ↦ bsP_partial_K_nonneg hS hσ hK hτ

end MathFin
