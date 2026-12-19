/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.PDE
public import MathFinLib.Probability.Analysis.DerivOfDeriv
public import MathFinLib.Models.BlackScholes.StrikeGreeks
public import MathFinLib.Models.BlackScholes.PayoffFlow

/-!
# Black-Scholes Greek sign constraints

The signs of the Black–Scholes formula derivatives. The payoff proves several weak bounds,
and the closed form gives the remaining signs.

* **The payoff.** The price is the discounted expectation of the payoff over the terminal flow
  (`PayoffFlow.lean`), so a monotone or convex payoff gives a monotone or convex price in the
  spot and the strike, with no formula for the price. The sign of the derivative follows
  (`deriv_nonneg_of_monotoneOn`, `deriv_deriv_nonneg_of_convexOn`): call delta, put delta, the
  strike derivatives of call and put, and the second strike derivative (the infinitesimal face
  of butterfly non-negativity).
* **The formula.** Rho and theta are derivatives in the rate and the maturity, which move the
  flow and the discount together; their signs are read off the closed forms
  (`hasDerivAt_bsCallFormula_r`, `hasDerivAt_bsCallFormula_tau`), as is the *strict* positivity of
  gamma and the bound `δ ≤ 1`, which the payoff does not see.

| Greek | Sign for call | Source |
|---|---|---|
| δ = ∂_S V    | ∈ [0, 1] | payoff monotone in the spot (`bsCallFormula_delta_nonneg`); `Φ(d_1) ≤ 1`
|
| γ = ∂²_S V   | > 0    | `ϕ(d_1)/(Sσ√τ) > 0` (the convex payoff alone gives `≥ 0`) |
| ν = ∂_σ V    | > 0    | `S · ϕ(d_1) · √τ > 0` (`strictMonoOn_bsCallFormula_sigma`) |
| ρ = ∂_r V    | ≥ 0    | `K · τ · e^{−rτ} · Φ(d_2) ≥ 0` |
| ∂_K V        | ≤ 0    | payoff non-increasing in the strike (`bsCallFormula_partial_K_nonpos`) |
| ∂²_K V       | ≥ 0    | payoff convex in the strike (Breeden-Litzenberger) |

Read through the mean value theorem, these signs say that a call is increasing and convex in
spot, increasing in vol, decreasing and convex in strike, and increasing in rate, and a put
decreasing in spot and rate and increasing in strike. Convexity in the spot is
`convexOn_bsCallFormula_S` (`PayoffFlow.lean`), strict convexity `strictConvexOn_bsCallFormula_S`
(`SpotConvexity.lean`); in the strike `convexOn_bsCallFormula_K` (`StrikeConvexity.lean`); a call is
non-increasing in the dividend yield (`antitone_bsDivCallFormula_q`, `DividendsGreeks.lean`).
Put theta has no unconditional sign.

## Main results

* `bsCallFormula_delta_nonneg`, `bsCallFormula_delta_le_one`: call delta `deriv (fun s ↦ V) S` lies
in `[0, 1]`; the
  first from the monotone payoff (`monotoneOn_bsCallFormula_S`), the second from `Φ(d_1) ≤ 1`.
* `bsCallFormula_gamma_pos`: gamma, `deriv (deriv V) S` (`hasDerivAt_deriv_bsCallFormula_S`), is `>
0`.
* `bsCallFormula_rho_nonneg`: rho, `deriv (fun r ↦ V) r` (`hasDerivAt_bsCallFormula_r`), is `≥ 0`.
* `bsCallFormula_partial_K_nonpos`: the strike derivative `deriv (fun k ↦ V) K` is `≤ 0`
  (`antitoneOn_bsCallFormula_K`).
* `bsCallFormula_partial_KK_nonneg`: the second strike derivative `deriv (deriv V) K` is `≥ 0`
  (`convexOn_bsCallFormula_K`).
* `bsCallFormula_theta_tau_nonneg`: for `r ≥ 0` the derivative `deriv (fun t ↦ V) τ`
  (`hasDerivAt_bsCallFormula_tau`) is `≥ 0` (calendar theta `Θ = −∂_τ V ≤ 0`, Hull §19.5).
* `bsPutFormula_delta_nonpos`, `bsPutFormula_rho_nonpos`, `bsPutFormula_partial_K_nonneg`: the put
column of Hull
  Table 19.6 as signs of `deriv bsPutFormula`: put delta `≤ 0` (`antitoneOn_bsPutFormula_S`), put
  rho `≤ 0`
  (`hasDerivAt_bsPutFormula_r`, the call derivative corrected by put–call parity
  `bsPutFormula_eq_bsCallFormula`), put strike
  derivative `≥ 0` (`monotoneOn_bsPutFormula_K`). Put vega equals call vega
  (`hasDerivAt_bsPutFormula_sigma`),
  whose sign is `bsCallFormula_vega_pos`. Put theta has no unconditional sign: for `r > 0` a deep
  in-the-money put has positive calendar theta (`Θ_put → r K e^{−rτ}` as `S → 0`; not
  formalized here).
* `monotone_bsCallFormula_r`, `monotoneOn_bsCallFormula_tau` (for `r ≥ 0`),
`antitone_bsPutFormula_r`: the price is monotone
  in the rate and the maturity as the signs of rho and theta say, by `monotone_of_deriv_nonneg`
  and `antitone_of_deriv_nonpos` (on `(0, ∞)` for the maturity).

## Tags

Greeks, delta gamma vega, sign of sensitivities, option sensitivities, monotonicity of price,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

/-! ## Delta sign constraints -/

/-- **Call delta is non-negative**: `∂V/∂S ≥ 0`, for the price itself. The call price is
non-decreasing in the spot because its payoff is (`monotoneOn_bsCallFormula_S`), so its derivative
is
non-negative (`deriv_nonneg_of_monotoneOn`): the closed form `Φ(d_1)` is not used. -/
theorem bsCallFormula_delta_nonneg {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {S : ℝ} (hS : 0 < S) :
    0 ≤ deriv (fun s ↦ bsCallFormula K r σ s τ) S :=
  deriv_nonneg_of_monotoneOn (monotoneOn_bsCallFormula_S hK hσ hτ) isOpen_Ioi hS

/-- **Call delta is at most 1**: `∂V/∂S ≤ 1`, for the price itself. The derivative is
`Φ(d_1)` (`hasDerivAt_bsCallFormula_S`), a probability. -/
theorem bsCallFormula_delta_le_one {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {S : ℝ} (hS : 0 < S) :
    deriv (fun s ↦ bsCallFormula K r σ s τ) S ≤ 1 := by
  rw [(hasDerivAt_bsCallFormula_S hK hσ hS hτ).deriv]
  exact Phi_le_one _

/-! ## Gamma sign constraint -/

/-- **Call gamma is strictly positive**: `∂²V/∂S² > 0`, for the price itself. The second
derivative is the gamma formula `ϕ(d_1) / (S σ √τ)` (`hasDerivAt_deriv_bsCallFormula_S`), positive
for
`S, σ, τ > 0`. Convexity in spot, which gives only `≥ 0`, is `convexOn_bsCallFormula_S` from the
payoff;
the strict form `strictConvexOn_bsCallFormula_S` (`SpotConvexity.lean`) needs this positivity. -/
theorem bsCallFormula_gamma_pos {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    0 < deriv (deriv fun s ↦ bsCallFormula K r σ s τ) S := by
  rw [(hasDerivAt_deriv_bsCallFormula_S hK hσ hS hτ).deriv, bsGamma]
  exact div_pos (gaussianPDFReal_pos 0 1 _ (one_ne_zero : (1 : ℝ≥0) ≠ 0))
    (mul_pos (mul_pos hS hσ) (Real.sqrt_pos.mpr hτ))

/-! ## Rho sign constraint -/

/-- **Call rho is non-negative**: `∂V/∂r ≥ 0`, for the price itself. The derivative is
`K · τ · e^{−rτ} · Φ(d_2)` (`hasDerivAt_bsCallFormula_r`). The monotonicity it gives is
`monotone_bsCallFormula_r`. -/
theorem bsCallFormula_rho_nonneg {K σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {S : ℝ} (hS : 0 < S) (r : ℝ) :
    0 ≤ deriv (fun r' ↦ bsCallFormula K r' σ S τ) r := by
  rw [(hasDerivAt_bsCallFormula_r hK hσ hτ hS r).deriv]
  have := Phi_nonneg (bsd2 S K r σ τ)
  positivity

/-! ## Strike-direction sign constraints -/

/-- **Partial in strike is non-positive**: `∂V/∂K ≤ 0`, for the price itself. The call payoff is
non-increasing in the strike, so the price is (`antitoneOn_bsCallFormula_K`) and its derivative is
non-positive (`deriv_nonpos_of_antitoneOn`). -/
theorem bsCallFormula_partial_K_nonpos {S r σ : ℝ} (hS : 0 < S) (hσ : 0 < σ) {K τ : ℝ} (hK : 0 < K)
    (hτ : 0 < τ) :
    deriv (fun k ↦ bsCallFormula k r σ S τ) K ≤ 0 :=
  deriv_nonpos_of_antitoneOn (antitoneOn_bsCallFormula_K hS hσ hτ) isOpen_Ioi hK

/-- **Second partial in strike is non-negative**: `∂²V/∂K² ≥ 0` for `S, K, σ, τ > 0`, for the
price itself. The price is convex in the strike because the payoff is (`convexOn_bsCallFormula_K`),
so its
second derivative is non-negative (`deriv_deriv_nonneg_of_convexOn`). This is the
*infinitesimal* face of butterfly non-negativity (`butterfly_payoff_nonneg`); via
Breeden-Litzenberger the second derivative is `e^{−rτ}` times the implied density
(`hasDerivAt_deriv_bsCallFormula_K`: `e^{−rτ} · ϕ(d_2)/(K σ √τ)`), which must be non-negative
because it
*is* a probability density. -/
theorem bsCallFormula_partial_KK_nonneg {S r σ : ℝ} (hS : 0 < S) (hσ : 0 < σ) {K τ : ℝ} (hK : 0 < K)
    (hτ : 0 < τ) :
    0 ≤ deriv (deriv fun k ↦ bsCallFormula k r σ S τ) K :=
  deriv_deriv_nonneg_of_convexOn (convexOn_bsCallFormula_K hS hσ hτ) isOpen_Ioi
    (fun _ hk ↦ (hasDerivAt_bsCallFormula_K hS hσ hk hτ).differentiableAt) hK

/-! ## Theta and put-side sign constraints -/

/-- **Call theta sign**: for `r ≥ 0` the derivative `∂V/∂τ` of the price itself, namely
`σ S ϕ(d₁)/(2√τ) + r K e^{−rτ} Φ(d₂)` (`hasDerivAt_bsCallFormula_tau`), is `≥ 0`; i.e. the calendar
theta
`Θ = −∂_τ V` of a call on a non-dividend-paying stock is `≤ 0`. -/
theorem bsCallFormula_theta_tau_nonneg {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hr : 0 ≤ r)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    0 ≤ deriv (fun t ↦ bsCallFormula K r σ S t) τ := by
  rw [(hasDerivAt_bsCallFormula_tau hK hσ hS hτ).deriv]
  have := gaussianPDFReal_nonneg 0 1 (bsd1 S K r σ τ)
  have := Phi_nonneg (bsd2 S K r σ τ)
  positivity

/-- **Put delta is non-positive**: `∂P/∂S ≤ 0`, for the price itself. The put payoff is
non-increasing in the terminal price, so the price is non-increasing in the spot
(`antitoneOn_bsPutFormula_S`) and its derivative is non-positive. -/
theorem bsPutFormula_delta_nonpos {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    deriv (fun s ↦ bsPutFormula K r σ s τ) S ≤ 0 :=
  deriv_nonpos_of_antitoneOn (antitoneOn_bsPutFormula_S hK hσ hτ) isOpen_Ioi hS

/-- **Put rho is non-positive**: `∂P/∂r ≤ 0`, for the price itself. The derivative is
`−K τ e^{−rτ} Φ(−d₂)` (`hasDerivAt_bsPutFormula_r`, the call rho less `K τ e^{−rτ}` from parity). -/
theorem bsPutFormula_rho_nonpos {K σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {S : ℝ} (hS : 0 < S) (r : ℝ) :
    deriv (fun r' ↦ bsPutFormula K r' σ S τ) r ≤ 0 := by
  rw [(hasDerivAt_bsPutFormula_r hK hσ hτ hS r).deriv]
  have := Phi_nonneg (-bsd2 S K r σ τ)
  exact neg_nonpos.mpr (by positivity)

/-- **Put partial in strike is non-negative**: `∂P/∂K ≥ 0`, for the price itself. The put payoff
is non-decreasing in the strike, so the price is (`monotoneOn_bsPutFormula_K`) and its derivative is
non-negative. -/
theorem bsPutFormula_partial_K_nonneg {S r σ : ℝ} (hS : 0 < S) (hσ : 0 < σ) {K τ : ℝ} (hK : 0 < K)
    (hτ : 0 < τ) :
    0 ≤ deriv (fun k ↦ bsPutFormula k r σ S τ) K :=
  deriv_nonneg_of_monotoneOn (monotoneOn_bsPutFormula_K hS hσ hτ) isOpen_Ioi hK

/-! ## Monotonicity of the price in the rate and the maturity

In the spot and the strike the price is monotone because the payoff is (`PayoffFlow.lean`). The
rate and the maturity move the terminal flow and the discount together, so these two go through
the signs of rho and theta. -/

/-- **The call price is non-decreasing in the rate**: rho (`bsCallFormula_rho_nonneg`) is
non-negative. -/
theorem monotone_bsCallFormula_r {K σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {S : ℝ} (hS : 0 < S) :
    Monotone fun r ↦ bsCallFormula K r σ S τ :=
  monotone_of_deriv_nonneg (fun r ↦ (hasDerivAt_bsCallFormula_r hK hσ hτ hS r).differentiableAt)
    (bsCallFormula_rho_nonneg hK hσ hτ hS)

/-- **The call price is non-decreasing in the time to maturity** on `(0, ∞)` for `r ≥ 0`:
`∂_τ V ≥ 0` (`bsCallFormula_theta_tau_nonneg`). -/
theorem monotoneOn_bsCallFormula_tau {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hr : 0 ≤ r)
    {S : ℝ} (hS : 0 < S) :
    MonotoneOn (fun t ↦ bsCallFormula K r σ S t) (Set.Ioi 0) :=
  monotoneOn_of_deriv_nonneg_of_differentiableAt (convex_Ioi 0)
    (fun _ hτ ↦ (hasDerivAt_bsCallFormula_tau hK hσ hS hτ).differentiableAt)
    fun _ hτ ↦ bsCallFormula_theta_tau_nonneg hK hσ hr hS hτ

/-- **The put price is non-increasing in the rate**: `∂_r P ≤ 0` (`bsPutFormula_rho_nonpos`). -/
theorem antitone_bsPutFormula_r {K σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {S : ℝ} (hS : 0 < S) :
    Antitone fun r ↦ bsPutFormula K r σ S τ :=
  antitone_of_deriv_nonpos (fun r ↦ (hasDerivAt_bsPutFormula_r hK hσ hτ hS r).differentiableAt)
    (bsPutFormula_rho_nonpos hK hσ hτ hS)

end MathFinLib
