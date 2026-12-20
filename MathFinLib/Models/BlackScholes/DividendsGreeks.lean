/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.PDE
public import MathFinLib.Models.BlackScholes.Dividends
public import MathFinLib.Models.BlackScholes.PutGreeks

/-!
# Black-Scholes-Merton (continuous dividends) Greeks

For the dividends-adjusted call price `V_q(S, σ, T) = S e^{-qT} Φ(d₁') − K e^{-rT} Φ(d₂')`
with `d_i' = bsdi S K (r-q) σ T`, we identify `V_q = e^{-qT} · bsCallFormula(K, r-q, σ, S, T)`
and derive the Greeks via existing call Greeks at effective drift `r − q`.

## Main definitions

* `bsDivCallFormula`: the dividend-adjusted call closed form
  `e^{−qτ} · bsCallFormula K (r − q) σ S τ`.
* `bsDivPutFormula`: the dividend-adjusted put closed form
  `e^{−qτ} · bsPutFormula K (r − q) σ S τ`.

## Main results

* `hasDerivAt_bsDivCallFormula_S` — δ_q = e^{-qT} · Φ(d₁').
* `hasDerivAt_deriv_bsDivCallFormula_S` — γ_q = e^{-qT} · ϕ(d₁') / (S σ √τ), the discount
  carried through the Black–Scholes gamma at the effective drift `r − q`.
* `hasDerivAt_bsDivCallFormula_sigma` — vega_q = e^{-qT} · S · ϕ(d₁') · √τ.
* `bsDivCallFormula_pde` — Hull eq. (19.4) with dividend yield: `Θ + (r−q) S Δ + ½ σ² S² Γ = r V`,
  stated on the Greek formulas.
* `bsDivCallFormula_psi_nonpos` — the psi formula `−S τ e^{-qτ} Φ(d₁')` of
  `hasDerivAt_bsDivCallFormula_q` is `≤ 0` for `S, τ ≥ 0`; `antitone_bsDivCallFormula_q` — so,
  for `K, σ, τ, S > 0`, the call price is non-increasing in the dividend yield.
* `bsDivPutFormula`, `bsDivPutFormula_eq_bsDivCallFormula` — the dividend-adjusted put and
  put-call parity with yield `q` (Hull §17.3): `P_q = V_q − S e^{-qτ} + K e^{-rτ}`.
* `hasDerivAt_bsDivPutFormula_q`, `bsDivPutFormula_psi_nonneg` — put psi
  `∂_q P_q = S τ e^{-qτ} Φ(−d₁')`, and that formula is `≥ 0` for `S, τ ≥ 0`;
  `monotone_bsDivPutFormula_q` — so, for `K, σ, τ, S > 0`, the put price is non-decreasing
  in `q`.
* `hasDerivAt_bsDivPutFormula_S`, `hasDerivAt_deriv_bsDivPutFormula_S`,
  `hasDerivAt_bsDivPutFormula_sigma`, `hasDerivAt_bsDivPutFormula_r`,
  `hasDerivAt_bsDivPutFormula_tau` — the remaining dividend-put Greeks, each by
  differentiating parity: put delta `∂_S P_q = −e^{-qτ} Φ(−d₁')`, put gamma
  `∂²_S P_q = e^{-qτ} ϕ(d₁')/(S σ √τ)` (the call gamma — the parity correction is linear in
  `S`), put vega `∂_σ P_q = e^{-qτ} S ϕ(d₁') √τ`, put rho `∂_r P_q = −τ K e^{-rτ} Φ(−d₂')`, and
  put theta `∂_τ P_q = e^{-qτ} σ S ϕ(d₁')/(2√τ) + q S e^{-qτ} Φ(−d₁') − r K e^{-rτ} Φ(−d₂')`
  (`∂_τ` form; the calendar theta of the printed Greek table is its negative).
* `hasDerivAt_bsDivPutPrice_S`, `hasDerivAt_deriv_bsDivPutPrice_S`,
  `hasDerivAt_bsDivPutPrice_sigma`, `hasDerivAt_bsDivPutPrice_r`, and
  `hasDerivAt_bsDivPutPrice_tau` give these derivatives for the canonical contract value.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], §17.3, eqs. (17.4)–(17.5),
  ch. 19, Table 19.6 (the Greek letters of an asset providing a yield at rate `q`)

## Tags

dividend yield, Black–Scholes–Merton, option Greeks, effective drift, sensitivities, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real Filter Topology

/-- **BS-Merton delta**: `∂_S V_q = e^{-qT} · Φ(d₁')` where `d₁' = bsd1 S K (r-q) σ T`. -/
lemma hasDerivAt_bsDivCallFormula_S {K r q σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ bsDivCallFormula K r q σ s τ)
      (Real.exp (-(q * τ)) * Phi (bsd1 S K (r - q) σ τ)) S :=
  (hasDerivAt_bsCallFormula_S (r := r - q) hK hσ hS hτ).const_mul (Real.exp (-(q * τ)))

/-- The dividend-adjusted price is the discount `e^{-qτ}` times a Black–Scholes call at the
effective drift `r − q`, so its `S`-derivative is the discount times the call's
(`deriv_const_mul_field'`). -/
private lemma deriv_bsDivCallFormula_S (K r q σ τ : ℝ) :
    (deriv fun s ↦ bsDivCallFormula K r q σ s τ)
      = fun s ↦ Real.exp (-(q * τ)) * deriv (fun s ↦ bsCallFormula K (r - q) σ s τ) s :=
  deriv_const_mul_field' _

/-- **BS-Merton gamma**: `∂²V_q/∂S² = e^{-qτ} · ϕ(d₁') / (S σ √τ)`, for the price itself: the
discount `e^{-qτ}` rides through the derivative (`deriv_bsDivCallFormula_S`) on the genuine
gamma of the call at the effective drift `r − q` (`hasDerivAt_deriv_bsCallFormula_S`). -/
theorem hasDerivAt_deriv_bsDivCallFormula_S {K r q σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (deriv fun s ↦ bsDivCallFormula K r q σ s τ)
      (Real.exp (-(q * τ)) * gaussianPDFReal 0 1 (bsd1 S K (r - q) σ τ)
        / (S * σ * Real.sqrt τ)) S := by
  rw [deriv_bsDivCallFormula_S]
  exact ((hasDerivAt_deriv_bsCallFormula_S (r := r - q) hK hσ hS hτ).const_mul _).congr_deriv
    (by unfold bsGamma; ring)

/-- **BS-Merton vega**: `∂_σ V_q = e^{-qT} · S · ϕ(d₁') · √τ`. -/
lemma hasDerivAt_bsDivCallFormula_sigma {K r q : ℝ} (hK : 0 < K)
    {S σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ bsDivCallFormula K r q s S τ)
      (Real.exp (-(q * τ)) * S * gaussianPDFReal 0 1 (bsd1 S K (r - q) σ τ)
        * Real.sqrt τ) σ := by
  have h_bs := hasDerivAt_bsCallFormula_sigma (r := r - q) hK hS hσ hτ
  unfold bsVega at h_bs
  have h := h_bs.const_mul (Real.exp (-(q * τ)))
  convert h using 1 <;> try rfl
  ring

/-- **BS-Merton rho**: `∂_r V_q = K · τ · e^{-rτ} · Φ(d₂')`.

`V_q = e^{-qT} · bsCallFormula(K, r-q, σ, S, T)`. Chain rule on `r-q` gives
`∂_r V_q = e^{-qT} · bsCallFormula_rho(K, r-q, σ, S, T) = e^{-qT} · K·τ·e^{-(r-q)τ}·Φ(d₂')`,
and `e^{-qT} · e^{-(r-q)τ} = e^{-rτ}`. -/
lemma hasDerivAt_bsDivCallFormula_r {K q σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {S : ℝ} (hS : 0 < S) (r : ℝ) :
    HasDerivAt (fun r' ↦ bsDivCallFormula K r' q σ S τ)
      (K * τ * Real.exp (-(r * τ)) * Phi (bsd2 S K (r - q) σ τ)) r := by
  -- Chain rule on r' ↦ r' - q.
  have h_sub_q : HasDerivAt (fun r' : ℝ ↦ r' - q) 1 r := by
    simpa using (hasDerivAt_id r).sub_const q
  have h_bsCallFormula_rho := hasDerivAt_bsCallFormula_r (σ := σ) (τ := τ) hK hσ hτ hS (r - q)
  have h_comp := h_bsCallFormula_rho.comp r h_sub_q
  have h_full := h_comp.const_mul (Real.exp (-(q * τ)))
  unfold bsDivCallFormula
  convert h_full using 1
  all_goals try rfl
  -- Value: e^{-qτ} · (K·τ·e^{-(r-q)τ}·Φ(d_2) · 1) = K·τ·e^{-rτ}·Φ(d_2)
  have h_exp_combine :
      Real.exp (-(q * τ)) * Real.exp (-((r - q) * τ)) = Real.exp (-(r * τ)) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination
    -(K * τ * Phi (bsd2 S K (r - q) σ τ)) * h_exp_combine

/-- **BS-Merton psi** (dividend Greek): `∂_q V_q = -S · τ · e^{-qτ} · Φ(d₁')`.

`V_q = e^{-qτ} · bsCallFormula(K, r-q, σ, S, τ)`. Product rule:
* `∂_q [e^{-qτ}] = -τ · e^{-qτ}`
* `∂_q [bsCallFormula(K, r-q, σ, S, τ)] = -bsCallFormula_rho(K, r-q, σ, S, τ) =
-K·τ·e^{-(r-q)τ}·Φ(d₂')`

Combining and using `S · e^{-qτ} · Φ(d₁') − K · e^{-rτ} · Φ(d₂') = V_q`,
the result collapses to `-S · τ · e^{-qτ} · Φ(d₁')`. -/
lemma hasDerivAt_bsDivCallFormula_q {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {S : ℝ} (hS : 0 < S) (q : ℝ) :
    HasDerivAt (fun q' ↦ bsDivCallFormula K r q' σ S τ)
      (-(S * τ * Real.exp (-(q * τ)) * Phi (bsd1 S K (r - q) σ τ))) q := by
  -- Setup: f(q') = e^{-q'τ}, g(q') = bsCallFormula(K, r-q', σ, S, τ). V_q = f·g.
  -- ∂_q' f = -τ · e^{-q'τ}
  have h_f : HasDerivAt (fun q' : ℝ ↦ Real.exp (-(q' * τ)))
      (-τ * Real.exp (-(q * τ))) q := by
    have h_neg : HasDerivAt (fun q' : ℝ ↦ -(q' * τ)) (-τ) q := by
      have := (hasDerivAt_id q).mul_const τ
      convert this.neg using 1 <;> first | rfl | ring
    have h := h_neg.exp
    convert h using 1
    ring
  -- ∂_q' [bsCallFormula(K, r-q', σ, S, τ)] via chain rule on (r - q').
  have h_sub : HasDerivAt (fun q' : ℝ ↦ r - q') (-1) q := by
    have := (hasDerivAt_id q).const_sub r
    simpa using this
  have h_bsCallFormula_rho := hasDerivAt_bsCallFormula_r (σ := σ) (τ := τ) hK hσ hτ hS (r - q)
  have h_g := h_bsCallFormula_rho.comp q h_sub
  -- h_g : HasDerivAt (fun q' ↦ bsCallFormula K (r - q') σ S τ) (K·τ·e^{-(r-q)τ}·Φ(d_2) · -1) q
  -- Product: V_q' = f(q') · g(q'), derivative = f'(q)·g(q) + f(q)·g'(q).
  have h_full := h_f.mul h_g
  unfold bsDivCallFormula
  convert h_full using 1 <;> try rfl
  simp only [Function.comp_apply]
  unfold bsCallFormula
  ring

/-- **BS-Merton theta** (`∂_τ` form): `∂_τ V_q = -q · V_q + e^{-qτ} · (call_theta_at_drift_{r-q})`.

Product rule on `V_q = e^{-qτ} · bsCallFormula(K, r-q, σ, S, τ)`. -/
lemma hasDerivAt_bsDivCallFormula_tau {K r q σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ bsDivCallFormula K r q σ S t)
      (-(q * bsDivCallFormula K r q σ S τ) +
        Real.exp (-(q * τ)) *
          (σ * S * gaussianPDFReal 0 1 (bsd1 S K (r - q) σ τ) / (2 * Real.sqrt τ)
            + (r - q) * K * Real.exp (-((r - q) * τ)) * Phi (bsd2 S K (r - q) σ τ))) τ := by
  -- f(t) = e^{-qt}, derivative -q · e^{-qt}
  have h_f : HasDerivAt (fun t : ℝ ↦ Real.exp (-(q * t))) (-q * Real.exp (-(q * τ))) τ := by
    have h_neg : HasDerivAt (fun t : ℝ ↦ -(q * t)) (-q) τ := by
      have := (hasDerivAt_id τ).const_mul q
      convert this.neg using 1 <;> first | rfl | ring
    have h := h_neg.exp
    convert h using 1
    ring
  -- g(t) = bsCallFormula K (r-q) σ S t, derivative from hasDerivAt_bsCallFormula_tau
  have h_g := hasDerivAt_bsCallFormula_tau (r := r - q) hK hσ hS hτ
  -- Product
  have h_full := h_f.mul h_g
  unfold bsDivCallFormula
  convert h_full using 1
  ring

/-- **Black–Scholes–Merton PDE with dividend yield** (Hull eq. 19.4 with `q`): writing
`Θ = −∂_τ V_q` (calendar theta, `hasDerivAt_bsDivCallFormula_tau`), `Δ = e^{-qτ} Φ(d₁')`
(`hasDerivAt_bsDivCallFormula_S`) and `Γ = e^{-qτ} ϕ(d₁')/(S σ √τ)`
(`hasDerivAt_deriv_bsDivCallFormula_S`), the three formulas satisfy
`Θ + (r − q) S Δ + ½ σ² S² Γ = r V_q` for `σ, S, τ > 0`. Stated on the
formulas, as `bs_pde_holds` is. -/
theorem bsDivCallFormula_pde {K r q σ : ℝ} (hσ : 0 < σ) {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    -(-(q * bsDivCallFormula K r q σ S τ) +
        Real.exp (-(q * τ)) *
          (σ * S * gaussianPDFReal 0 1 (bsd1 S K (r - q) σ τ) / (2 * Real.sqrt τ)
            + (r - q) * K * Real.exp (-((r - q) * τ)) * Phi (bsd2 S K (r - q) σ τ))) +
      (r - q) * S * (Real.exp (-(q * τ)) * Phi (bsd1 S K (r - q) σ τ)) +
      (1 / 2 : ℝ) * σ ^ 2 * S ^ 2 *
        (Real.exp (-(q * τ)) * gaussianPDFReal 0 1 (bsd1 S K (r - q) σ τ)
          / (S * σ * Real.sqrt τ)) =
      r * bsDivCallFormula K r q σ S τ := by
  have h_sqrt_ne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  have hS_ne : S ≠ 0 := hS.ne'
  have hσ_ne : σ ≠ 0 := hσ.ne'
  rw [bsDivCallFormula, bsCallFormula]
  field_simp
  ring

/-- **BS-Merton psi sign**: the psi formula `∂_q V_q = −S τ e^{-qτ} Φ(d₁')` of
`hasDerivAt_bsDivCallFormula_q` is `≤ 0` for `S ≥ 0` and `τ ≥ 0`. -/
theorem bsDivCallFormula_psi_nonpos {S τ : ℝ} (hS : 0 ≤ S) (hτ : 0 ≤ τ) (K r q σ : ℝ) :
    -(S * τ * Real.exp (-(q * τ)) * Phi (bsd1 S K (r - q) σ τ)) ≤ 0 := by
  have := Phi_nonneg (bsd1 S K (r - q) σ τ)
  exact neg_nonpos.mpr (by positivity)

/-- **The call is worth no more under a higher dividend yield**: for `K, σ, τ, S > 0`,
`q ↦ V_q` is antitone (non-increasing; strictness is not stated), by the mean value theorem
from `hasDerivAt_bsDivCallFormula_q` and the sign `bsDivCallFormula_psi_nonpos`. -/
theorem antitone_bsDivCallFormula_q {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {S : ℝ} (hS : 0 < S) :
    Antitone fun q ↦ bsDivCallFormula K r q σ S τ :=
  antitone_of_hasDerivAt_nonpos (fun q ↦ hasDerivAt_bsDivCallFormula_q hK hσ hτ hS q)
    fun q ↦ bsDivCallFormula_psi_nonpos hS.le hτ.le K r q σ

/-- **Put-call parity with a continuous dividend yield**:
`P_q = V_q − S e^{-qτ} + K e^{-rτ}`. -/
theorem bsDivPutFormula_eq_bsDivCallFormula (K r q σ S τ : ℝ) :
    bsDivPutFormula K r q σ S τ = bsDivCallFormula K r q σ S τ - S * Real.exp (-(q * τ))
      + K * Real.exp (-(r * τ)) := by
  have h : Real.exp (-(q * τ)) * Real.exp (-((r - q) * τ)) = Real.exp (-(r * τ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [bsDivPutFormula, bsDivCallFormula, bsPutFormula_eq_bsCallFormula]
  linear_combination K * h

/-- **Put psi**: `∂_q P_q = S τ e^{-qτ} Φ(−d₁')`, via parity and `hasDerivAt_bsDivCallFormula_q`. -/
lemma hasDerivAt_bsDivPutFormula_q {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {S : ℝ} (hS : 0 < S) (q : ℝ) :
    HasDerivAt (fun q' ↦ bsDivPutFormula K r q' σ S τ)
      (S * τ * Real.exp (-(q * τ)) * Phi (-bsd1 S K (r - q) σ τ)) q := by
  have h_eq : (fun q' : ℝ ↦ bsDivPutFormula K r q' σ S τ) = fun q' ↦
      bsDivCallFormula K r q' σ S τ - S * Real.exp (-(q' * τ)) + K * Real.exp (-(r * τ)) :=
    funext fun q' ↦ bsDivPutFormula_eq_bsDivCallFormula K r q' σ S τ
  rw [h_eq]
  have h_neg : HasDerivAt (fun q' : ℝ ↦ -(q' * τ)) (-τ) q := (hasDerivAt_mul_const τ).neg
  have h := ((hasDerivAt_bsDivCallFormula_q (r := r) hK hσ hτ hS q).sub
      (h_neg.exp.const_mul S)).add_const
    (K * Real.exp (-(r * τ)))
  convert h using 1
  linear_combination S * τ * Real.exp (-(q * τ)) * Phi_add_Phi_neg (bsd1 S K (r - q) σ τ)

/-- **Put psi sign**: the put psi formula `∂_q P_q = S τ e^{-qτ} Φ(−d₁')` of
`hasDerivAt_bsDivPutFormula_q` is `≥ 0` for `S ≥ 0` and `τ ≥ 0`. -/
theorem bsDivPutFormula_psi_nonneg {S τ : ℝ} (hS : 0 ≤ S) (hτ : 0 ≤ τ) (K r q σ : ℝ) :
    0 ≤ S * τ * Real.exp (-(q * τ)) * Phi (-bsd1 S K (r - q) σ τ) := by
  have := Phi_nonneg (-bsd1 S K (r - q) σ τ)
  positivity

/-- **The put is worth no less under a higher dividend yield**: for `K, σ, τ, S > 0`,
`q ↦ P_q` is monotone (non-decreasing; strictness is not stated), by the mean value theorem
from `hasDerivAt_bsDivPutFormula_q` and the sign `bsDivPutFormula_psi_nonneg`. -/
theorem monotone_bsDivPutFormula_q {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {S : ℝ} (hS : 0 < S) :
    Monotone fun q ↦ bsDivPutFormula K r q σ S τ :=
  monotone_of_hasDerivAt_nonneg (fun q ↦ hasDerivAt_bsDivPutFormula_q hK hσ hτ hS q)
    fun q ↦ bsDivPutFormula_psi_nonneg hS.le hτ.le K r q σ

/-- The spot derivative of the dividend-adjusted call value. -/
theorem hasDerivAt_bsDivCallPrice_S {K r q σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ bsDivCallPrice K r q σ s τ)
      (Real.exp (-(q * τ)) * Phi (bsd1 S K (r - q) σ τ)) S :=
  (hasDerivAt_bsDivCallFormula_S hK hσ hS hτ).congr_of_eventuallyEq <|
    (eventually_gt_nhds hS).mono fun _ hp ↦ bsDivCallPrice_eq_formula hp hK hσ hτ

/-- The volatility derivative of the dividend-adjusted call value. -/
theorem hasDerivAt_bsDivCallPrice_sigma {K r q : ℝ} (hK : 0 < K)
    {S σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ bsDivCallPrice K r q s S τ)
      (Real.exp (-(q * τ)) * S * gaussianPDFReal 0 1 (bsd1 S K (r - q) σ τ)
        * Real.sqrt τ) σ :=
  (hasDerivAt_bsDivCallFormula_sigma hK hS hσ hτ).congr_of_eventuallyEq <|
    (eventually_gt_nhds hσ).mono fun _ hp ↦ bsDivCallPrice_eq_formula hS hK hp hτ

/-- The rate derivative of the dividend-adjusted call value. -/
theorem hasDerivAt_bsDivCallPrice_r {K q σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {S : ℝ} (hS : 0 < S) (r : ℝ) :
    HasDerivAt (fun r' ↦ bsDivCallPrice K r' q σ S τ)
      (K * τ * Real.exp (-(r * τ)) * Phi (bsd2 S K (r - q) σ τ)) r :=
  (hasDerivAt_bsDivCallFormula_r hK hσ hτ hS r).congr_of_eventuallyEq <|
    .of_forall fun _ ↦ bsDivCallPrice_eq_formula hS hK hσ hτ

/-- The dividend yield derivative of the dividend-adjusted call value. -/
theorem hasDerivAt_bsDivCallPrice_q {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {S : ℝ} (hS : 0 < S) (q : ℝ) :
    HasDerivAt (fun q' ↦ bsDivCallPrice K r q' σ S τ)
      (-(S * τ * Real.exp (-(q * τ)) * Phi (bsd1 S K (r - q) σ τ))) q :=
  (hasDerivAt_bsDivCallFormula_q hK hσ hτ hS q).congr_of_eventuallyEq <|
    .of_forall fun _ ↦ bsDivCallPrice_eq_formula hS hK hσ hτ

/-- The time to maturity derivative of the dividend-adjusted call value. -/
theorem hasDerivAt_bsDivCallPrice_tau {K r q σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ bsDivCallPrice K r q σ S t)
      (-(q * bsDivCallPrice K r q σ S τ) +
        Real.exp (-(q * τ)) *
          (σ * S * gaussianPDFReal 0 1 (bsd1 S K (r - q) σ τ) / (2 * Real.sqrt τ)
            + (r - q) * K * Real.exp (-((r - q) * τ)) * Phi (bsd2 S K (r - q) σ τ))) τ := by
  rw [bsDivCallPrice_eq_formula hS hK hσ hτ]
  exact (hasDerivAt_bsDivCallFormula_tau hK hσ hS hτ).congr_of_eventuallyEq <|
    (eventually_gt_nhds hτ).mono fun _ hp ↦ bsDivCallPrice_eq_formula hS hK hσ hp

/-- The second spot derivative of the dividend-adjusted call value. -/
theorem hasDerivAt_deriv_bsDivCallPrice_S {K r q σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (deriv fun s ↦ bsDivCallPrice K r q σ s τ)
      (Real.exp (-(q * τ)) * gaussianPDFReal 0 1 (bsd1 S K (r - q) σ τ)
        / (S * σ * Real.sqrt τ)) S := by
  refine (hasDerivAt_deriv_bsDivCallFormula_S hK hσ hS hτ).congr_of_eventuallyEq ?_
  have hEq : (fun s ↦ bsDivCallPrice K r q σ s τ) =ᶠ[𝓝 S]
      (fun s ↦ bsDivCallFormula K r q σ s τ) :=
    (eventually_gt_nhds hS).mono fun _ hs ↦ bsDivCallPrice_eq_formula hs hK hσ hτ
  exact hEq.deriv

/-- The dividend-yield derivative of the dividend-adjusted put value. -/
theorem hasDerivAt_bsDivPutPrice_q {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {S : ℝ} (hS : 0 < S) (q : ℝ) :
    HasDerivAt (fun q' ↦ bsDivPutPrice K r q' σ S τ)
      (S * τ * Real.exp (-(q * τ)) * Phi (-bsd1 S K (r - q) σ τ)) q :=
  (hasDerivAt_bsDivPutFormula_q hK hσ hτ hS q).congr_of_eventuallyEq <|
    .of_forall fun _ ↦ bsDivPutPrice_eq_formula hS hK hσ hτ

/-! ### The dividend-put Greeks

Each is `hasDerivAt_bsDivPutFormula_q`'s route again: parity
(`bsDivPutFormula_eq_bsDivCallFormula`) differentiates the put into the already-proved
dividend-call Greek plus the derivative of the parity correction `−S e^{−qτ} + K e^{−rτ}`;
value goals that still carry a `Φ(±d_i')` close by `Phi_neg` and `ring`. -/

/-- **Put delta**: `∂_S P_q = −e^{−qτ} Φ(−d₁')`, via parity and
`hasDerivAt_bsDivCallFormula_S`. -/
lemma hasDerivAt_bsDivPutFormula_S {K r q σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ bsDivPutFormula K r q σ s τ)
      (-(Real.exp (-(q * τ)) * Phi (-bsd1 S K (r - q) σ τ))) S := by
  have h_eq : (fun s : ℝ ↦ bsDivPutFormula K r q σ s τ) = fun s ↦
      bsDivCallFormula K r q σ s τ - s * Real.exp (-(q * τ)) + K * Real.exp (-(r * τ)) :=
    funext fun s ↦ bsDivPutFormula_eq_bsDivCallFormula K r q σ s τ
  rw [h_eq]
  have h_smul : HasDerivAt (fun s : ℝ ↦ s * Real.exp (-(q * τ)))
      (Real.exp (-(q * τ))) S := by
    simpa using (hasDerivAt_id S).mul_const (Real.exp (-(q * τ)))
  have h := ((hasDerivAt_bsDivCallFormula_S (r := r) (q := q) hK hσ hS hτ).sub
    h_smul).add_const (K * Real.exp (-(r * τ)))
  convert h using 1
  rw [Phi_neg]
  ring

/-- **Put gamma**: `∂²_S P_q = e^{−qτ} ϕ(d₁')/(S σ √τ)` — the dividend-call gamma
(`hasDerivAt_deriv_bsDivCallFormula_S`): near `S > 0` the put's `S`-derivative is the dividend
call's `S`-derivative minus the constant `e^{−qτ}`, the parity correction `−S e^{−qτ} + K e^{−rτ}`
being affine in `S` (`hasDerivAt_bsDivPutFormula_S`, `hasDerivAt_bsDivCallFormula_S`). -/
theorem hasDerivAt_deriv_bsDivPutFormula_S {K r q σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (deriv fun s ↦ bsDivPutFormula K r q σ s τ)
      (Real.exp (-(q * τ)) * gaussianPDFReal 0 1 (bsd1 S K (r - q) σ τ)
        / (S * σ * Real.sqrt τ)) S := by
  have hf : ∀ᶠ y in nhds S, HasDerivAt (fun s ↦ bsDivPutFormula K r q σ s τ)
      (deriv (fun s ↦ bsDivCallFormula K r q σ s τ) y - Real.exp (-(q * τ))) y :=
    (eventually_gt_nhds hS).mono fun y hy ↦
      (hasDerivAt_bsDivPutFormula_S hK hσ hy hτ).congr_deriv (by
        rw [(hasDerivAt_bsDivCallFormula_S (r := r) (q := q) hK hσ hy hτ).deriv, Phi_neg]
        ring)
  exact hasDerivAt_deriv_of_eventually hf
    ((hasDerivAt_deriv_bsDivCallFormula_S hK hσ hS hτ).sub_const (Real.exp (-(q * τ))))

/-- **Put vega**: `∂_σ P_q = e^{−qτ} S ϕ(d₁') √τ` — the call vega: neither parity correction
involves `σ`. -/
lemma hasDerivAt_bsDivPutFormula_sigma {K r q : ℝ} (hK : 0 < K)
    {S σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ bsDivPutFormula K r q s S τ)
      (Real.exp (-(q * τ)) * S * gaussianPDFReal 0 1 (bsd1 S K (r - q) σ τ) * Real.sqrt τ) σ := by
  have h_eq : (fun s : ℝ ↦ bsDivPutFormula K r q s S τ) = fun s ↦
      bsDivCallFormula K r q s S τ - S * Real.exp (-(q * τ)) + K * Real.exp (-(r * τ)) :=
    funext fun s ↦ bsDivPutFormula_eq_bsDivCallFormula K r q s S τ
  rw [h_eq]
  exact ((hasDerivAt_bsDivCallFormula_sigma (r := r) (q := q) hK hS hσ hτ).sub_const
    (S * Real.exp (-(q * τ)))).add_const (K * Real.exp (-(r * τ)))

/-- **Put rho**: `∂_r P_q = −τ K e^{−rτ} Φ(−d₂')`, via parity and
`hasDerivAt_bsDivCallFormula_r`. -/
lemma hasDerivAt_bsDivPutFormula_r {K q σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {S : ℝ} (hS : 0 < S) (r : ℝ) :
    HasDerivAt (fun r' ↦ bsDivPutFormula K r' q σ S τ)
      (-(τ * K * Real.exp (-(r * τ)) * Phi (-bsd2 S K (r - q) σ τ))) r := by
  have h_eq : (fun r' : ℝ ↦ bsDivPutFormula K r' q σ S τ) = fun r' ↦
      bsDivCallFormula K r' q σ S τ - S * Real.exp (-(q * τ)) + K * Real.exp (-(r' * τ)) :=
    funext fun r' ↦ bsDivPutFormula_eq_bsDivCallFormula K r' q σ S τ
  rw [h_eq]
  have h_neg : HasDerivAt (fun r' : ℝ ↦ -(r' * τ)) (-τ) r := (hasDerivAt_mul_const τ).neg
  have h_keq := h_neg.exp.const_mul K
  have h := ((hasDerivAt_bsDivCallFormula_r (q := q) hK hσ hτ hS r).sub_const
    (S * Real.exp (-(q * τ)))).add h_keq
  convert h using 1
  rw [Phi_neg]
  ring

/-- **Put theta** (`∂_τ` form; the calendar theta of the printed Greek table is its
negative, as `hasDerivAt_bsCallFormula_t` is for the call):
`∂_τ P_q = e^{−qτ} σ S ϕ(d₁')/(2√τ) + q S e^{−qτ} Φ(−d₁') − r K e^{−rτ} Φ(−d₂')`, via parity
and `hasDerivAt_bsDivCallFormula_tau`. -/
lemma hasDerivAt_bsDivPutFormula_tau {K r q σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ bsDivPutFormula K r q σ S t)
      (Real.exp (-(q * τ)) * (σ * S * gaussianPDFReal 0 1 (bsd1 S K (r - q) σ τ)
          / (2 * Real.sqrt τ))
        + q * S * Real.exp (-(q * τ)) * Phi (-bsd1 S K (r - q) σ τ)
        - r * K * Real.exp (-(r * τ)) * Phi (-bsd2 S K (r - q) σ τ)) τ := by
  have h_eq : (fun t : ℝ ↦ bsDivPutFormula K r q σ S t) = fun t ↦
      bsDivCallFormula K r q σ S t - S * Real.exp (-(q * t)) + K * Real.exp (-(r * t)) :=
    funext fun t ↦ bsDivPutFormula_eq_bsDivCallFormula K r q σ S t
  rw [h_eq]
  have h_negq : HasDerivAt (fun t : ℝ ↦ -(t * q)) (-q) τ := (hasDerivAt_mul_const q).neg
  have h_seq := h_negq.exp.const_mul S
  have h_negr : HasDerivAt (fun t : ℝ ↦ -(t * r)) (-r) τ := (hasDerivAt_mul_const r).neg
  have h_keq := h_negr.exp.const_mul K
  have h := ((hasDerivAt_bsDivCallFormula_tau (r := r) (q := q) hK hσ hS hτ).sub
    h_seq).add h_keq
  have hfun : (fun t : ℝ ↦ bsDivCallFormula K r q σ S t - S * Real.exp (-(t * q))
        + K * Real.exp (-(t * r)))
      = (fun t : ℝ ↦ bsDivCallFormula K r q σ S t - S * Real.exp (-(q * t))
        + K * Real.exp (-(r * t))) := by
    funext t
    simp only [mul_comm]
  have hexp : Real.exp (-(q * τ)) * Real.exp (q * τ - τ * r) = Real.exp (-(τ * r)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hv : (-(q * bsDivCallFormula K r q σ S τ) +
        Real.exp (-(q * τ)) *
          (σ * S * gaussianPDFReal 0 1 (bsd1 S K (r - q) σ τ) / (2 * Real.sqrt τ)
            + (r - q) * K * Real.exp (-((r - q) * τ)) * Phi (bsd2 S K (r - q) σ τ)) -
      S * (Real.exp (-(τ * q)) * -q) + K * (Real.exp (-(τ * r)) * -r))
      = (Real.exp (-(q * τ)) * (σ * S * gaussianPDFReal 0 1 (bsd1 S K (r - q) σ τ)
          / (2 * Real.sqrt τ))
        + q * S * Real.exp (-(q * τ)) * Phi (-bsd1 S K (r - q) σ τ)
        - r * K * Real.exp (-(r * τ)) * Phi (-bsd2 S K (r - q) σ τ)) := by
    simp only [bsDivCallFormula, bsCallFormula, Phi_neg]
    ring_nf
    rw [← hexp]
    ring
  exact hfun ▸ hv ▸ h

/-! ### Derivatives of the dividend-adjusted put value -/

/-- The spot derivative of the dividend-adjusted put value. -/
theorem hasDerivAt_bsDivPutPrice_S {K r q σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ bsDivPutPrice K r q σ s τ)
      (-(Real.exp (-(q * τ)) * Phi (-bsd1 S K (r - q) σ τ))) S :=
  (hasDerivAt_bsDivPutFormula_S hK hσ hS hτ).congr_of_eventuallyEq <|
    (eventually_gt_nhds hS).mono fun _ hs ↦ bsDivPutPrice_eq_formula hs hK hσ hτ

/-- The second spot derivative of the dividend-adjusted put value. -/
theorem hasDerivAt_deriv_bsDivPutPrice_S {K r q σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (deriv fun s ↦ bsDivPutPrice K r q σ s τ)
      (Real.exp (-(q * τ)) * gaussianPDFReal 0 1 (bsd1 S K (r - q) σ τ)
        / (S * σ * Real.sqrt τ)) S := by
  refine (hasDerivAt_deriv_bsDivPutFormula_S hK hσ hS hτ).congr_of_eventuallyEq ?_
  have hEq : (fun s ↦ bsDivPutPrice K r q σ s τ) =ᶠ[𝓝 S]
      (fun s ↦ bsDivPutFormula K r q σ s τ) :=
    (eventually_gt_nhds hS).mono fun _ hs ↦ bsDivPutPrice_eq_formula hs hK hσ hτ
  exact hEq.deriv

/-- The volatility derivative of the dividend-adjusted put value. -/
theorem hasDerivAt_bsDivPutPrice_sigma {K r q : ℝ} (hK : 0 < K)
    {S σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ bsDivPutPrice K r q s S τ)
      (Real.exp (-(q * τ)) * S * gaussianPDFReal 0 1 (bsd1 S K (r - q) σ τ) * Real.sqrt τ) σ :=
  (hasDerivAt_bsDivPutFormula_sigma hK hS hσ hτ).congr_of_eventuallyEq <|
    (eventually_gt_nhds hσ).mono fun _ hs ↦ bsDivPutPrice_eq_formula hS hK hs hτ

/-- The rate derivative of the dividend-adjusted put value. -/
theorem hasDerivAt_bsDivPutPrice_r {K q σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {S : ℝ} (hS : 0 < S) (r : ℝ) :
    HasDerivAt (fun r' ↦ bsDivPutPrice K r' q σ S τ)
      (-(τ * K * Real.exp (-(r * τ)) * Phi (-bsd2 S K (r - q) σ τ))) r :=
  (hasDerivAt_bsDivPutFormula_r hK hσ hτ hS r).congr_of_eventuallyEq <|
    .of_forall fun _ ↦ bsDivPutPrice_eq_formula hS hK hσ hτ

/-- The time to maturity derivative of the dividend-adjusted put value. -/
theorem hasDerivAt_bsDivPutPrice_tau {K r q σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ bsDivPutPrice K r q σ S t)
      (Real.exp (-(q * τ)) * (σ * S * gaussianPDFReal 0 1 (bsd1 S K (r - q) σ τ)
          / (2 * Real.sqrt τ))
        + q * S * Real.exp (-(q * τ)) * Phi (-bsd1 S K (r - q) σ τ)
        - r * K * Real.exp (-(r * τ)) * Phi (-bsd2 S K (r - q) σ τ)) τ :=
  (hasDerivAt_bsDivPutFormula_tau hK hσ hS hτ).congr_of_eventuallyEq <|
    (eventually_gt_nhds hτ).mono fun _ ht ↦ bsDivPutPrice_eq_formula hS hK hσ ht

end MathFinLib
