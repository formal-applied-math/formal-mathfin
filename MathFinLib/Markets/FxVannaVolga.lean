/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Markets.FxSmileQuotes
public import MathFinLib.Models.BlackScholes.ImpliedVolatility
public import MathFinLib.Models.BlackScholes.PriceGreeks
public import MathFinLib.Probability.Analysis.DerivOfDeriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The vanna-volga price and the broker strangle

The vanna-volga method corrects a Black–Scholes price for the smile. It hedges the vega, the vanna
and the volga of the instrument with three liquid FX strategies (half an at-the-money straddle, a
risk reversal and a butterfly) and adds what the smile makes that hedge cost on top of its
Black–Scholes value. This file follows Bossens, Rayée, Skantzos and Deelstra (BRSD), §3.3 and §4.1.

The three strategies have a `3 × 3` matrix of Greeks. At the strikes where the at-the-money `d₁`
is zero and the two wing `d₁` are opposite and nonzero, its determinant is
`−2 S² T φ(0) φ(d)² d³ / σ²`, with `d` the `d₁` of the call wing (`det_greekMatrix`). So exactly one
portfolio of the three has the Greeks of the instrument (`hasVolGreeks_portfolio_iff`), and the
method prices each of the three at its market price (`price_strategies`).

The one-volatility broker strangle is the single volatility that gives a call and a put, together,
their market value. It exists, is unique and lies between the two smile volatilities, for any
two strikes (`exists_brokerStrangleVol`).

## Main definitions

* `HasVolGreeks`: a value `X σ S`, as a function of volatility and spot, has the given vega, vanna
  and volga.
* `bsVolGreeks`: the Black–Scholes vega, vanna and volga of a call or a put.
* `VannaVolga.strategies`: the values of the three strategies, with one volatility for each strike.
* `VannaVolga.IsDeltaStrikes`: the conditions on the three strikes.
* `VannaVolga.greekMatrix`: the matrix `A` of the Greeks of the strategies.
* `VannaVolga.weights`: the hedge `w = A⁻¹ x` of an instrument with Greeks `x`.
* `VannaVolga.price`: the Black–Scholes price plus the smile cost of the hedge.
* `VannaVolga.vegaWeightedVol`: the vega-weighted strangle volatility.

## Main results

* `hasVolGreeks_bsCallPrice`, `hasVolGreeks_bsPutPrice`: the Greeks of the call and of the put.
* `VannaVolga.half_straddle_eq_value`, `VannaVolga.strangle_eq_value`: the at-the-money strategy
  and the wing pair as values of the contracts `straddle` and `strangle`.
* `VannaVolga.hasVolGreeks_strategies`: the columns of `greekMatrix` are the Greeks of the
  strategies.
* `VannaVolga.isDeltaStrikes_flat`: the strikes of delta `Δ ≠ 1/2` at a single volatility satisfy
  `IsDeltaStrikes`.
* `VannaVolga.det_greekMatrix`, `VannaVolga.hasVolGreeks_portfolio_iff`: the determinant, and the
  hedge exists and is unique.
* `VannaVolga.price_eq`, `VannaVolga.price_eq_marketPrices`: the two forms of BRSD eq. (19).
* `VannaVolga.price_strategies`, `VannaVolga.price_of_flat`: the method returns the market prices of
  the three strategies, and the Black–Scholes price on a flat smile.
* `VannaVolga.exists_brokerStrangleVol`: BRSD eq. (11) has one solution, between the smile
  volatilities.
* `VannaVolga.eq_vegaWeightedVol_iff`, `VannaVolga.vegaWeightedVol_eq_half_sum`: the vega-weighted
  volatility solves BRSD eq. (12) with equality, and is the mean of the wing volatilities at
  strikes with opposite `d₁`.

## Scope

The domestic rate `r` is constant and the foreign rate is zero: the prices are `bsCallPrice` and
`bsPutPrice`. The library's two-rate (Garman–Kohlhagen) price, `bsDivCallPrice` and `bsDivPutPrice`
with `r = r_d` and `q = r_f`, is not covered. The method is a rule for a price.
Nothing here says that the price is free of arbitrage or that the hedge replicates the instrument
along a path, and the attenuation factors of BRSD eq. (21) are not treated. In
`exists_brokerStrangleVol` the two strikes are given. The market takes them at the delta of the
broker volatility itself, a joint solution for strikes and volatility that is not treated here. That
eq. (12) is the first-order expansion of eq. (11) is not proved either.

## References

* [F. Bossens, G. Rayée, N. S. Skantzos and G. Deelstra, *Vanna-Volga methods applied to FX
  derivatives: from theory to market practice*][BossensRayeeSkantzosDeelstra2010], §3.3 and §4.1

## Tags

vanna, volga, vanna-volga, smile cost, overhedge, broker strangle, vega-weighted strangle, risk
reversal, butterfly, FX smile, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open Matrix ProbabilityTheory Real Set Topology

/-! ## Vega, vanna and volga of a value -/

/-- The value `X σ S`, a function of the volatility and the spot, has at `(σ, S)` the vega `x 0`,
the vanna `x 1` (the spot derivative of vega) and the volga `x 2` (the volatility derivative of
vega). Vega exists near `(σ, S)` along both axes, so no derivative is a default value. -/
structure HasVolGreeks (X : ℝ → ℝ → ℝ) (σ S : ℝ) (x : Fin 3 → ℝ) : Prop where
  /-- Vega. -/
  vega : HasDerivAt (fun u ↦ X u S) (x 0) σ
  /-- Vanna. -/
  vanna : HasDerivAt (fun s ↦ deriv (fun u ↦ X u s) σ) (x 1) S
  /-- Volga. -/
  volga : HasDerivAt (deriv fun u ↦ X u S) (x 2) σ
  /-- Vega exists at nearby spots. -/
  differentiableAt_spot : ∀ᶠ s in 𝓝 S, DifferentiableAt ℝ (fun u ↦ X u s) σ
  /-- Vega exists at nearby volatilities. -/
  differentiableAt_vol : ∀ᶠ u in 𝓝 σ, DifferentiableAt ℝ (fun u ↦ X u S) u

namespace HasVolGreeks

variable {X Y : ℝ → ℝ → ℝ} {σ S : ℝ} {x y : Fin 3 → ℝ}

/-- A value has at most one triple of Greeks. -/
theorem unique (h : HasVolGreeks X σ S x) (h' : HasVolGreeks X σ S y) : x = y := by
  ext i
  fin_cases i
  exacts [h.vega.unique h'.vega, h.vanna.unique h'.vanna, h.volga.unique h'.volga]

/-- The Greeks of a sum. -/
theorem add (h : HasVolGreeks X σ S x) (h' : HasVolGreeks Y σ S y) :
    HasVolGreeks (fun u s ↦ X u s + Y u s) σ S (x + y) where
  vega := h.vega.add h'.vega
  vanna := (h.vanna.add h'.vanna).congr_of_eventuallyEq <| by
    filter_upwards [h.differentiableAt_spot, h'.differentiableAt_spot] with s hs hs'
    exact deriv_add hs hs'
  volga := (h.volga.add h'.volga).congr_of_eventuallyEq <| by
    filter_upwards [h.differentiableAt_vol, h'.differentiableAt_vol] with u hu hu'
    exact deriv_add hu hu'
  differentiableAt_spot := h.differentiableAt_spot.mp <|
    h'.differentiableAt_spot.mono fun _ h' h ↦ h.add h'
  differentiableAt_vol := h.differentiableAt_vol.mp <|
    h'.differentiableAt_vol.mono fun _ h' h ↦ h.add h'

/-- The Greeks of a holding of `c` units. -/
theorem const_mul (c : ℝ) (h : HasVolGreeks X σ S x) :
    HasVolGreeks (fun u s ↦ c * X u s) σ S (c • x) where
  vega := h.vega.const_mul c
  vanna := (h.vanna.const_mul c).congr_of_eventuallyEq <|
    .of_forall fun _ ↦ deriv_const_mul_field c
  volga := (h.volga.const_mul c).congr_of_eventuallyEq <|
    .of_forall fun _ ↦ deriv_const_mul_field c
  differentiableAt_spot := h.differentiableAt_spot.mono fun _ h ↦ h.const_mul c
  differentiableAt_vol := h.differentiableAt_vol.mono fun _ h ↦ h.const_mul c

end HasVolGreeks

/-- Vega, vanna and volga of the Black–Scholes call. The put has the same three. -/
noncomputable def bsVolGreeks (K r S T σ : ℝ) : Fin 3 → ℝ :=
  ![bsVega K r S T σ, -(gaussianPDFReal 0 1 (bsd1 S K r σ T) * bsd2 S K r σ T / σ),
    bsVolga K r S T σ]

variable {K r S T σ : ℝ}

/-- The Greeks of the call. -/
theorem hasVolGreeks_bsCallPrice (hK : 0 < K) (hS : 0 < S) (hT : 0 < T) (hσ : 0 < σ) :
    HasVolGreeks (fun u s ↦ bsCallPrice K r u s T) σ S (bsVolGreeks K r S T σ) where
  vega := hasDerivAt_bsCallPrice_sigma hK hS hσ hT
  vanna := hasDerivAt_S_deriv_bsCallPrice_sigma hK hσ hS hT
  volga := hasDerivAt_deriv_bsCallPrice_sigma hK hS hσ hT
  differentiableAt_spot := (eventually_gt_nhds hS).mono fun _ hs ↦
    (hasDerivAt_bsCallPrice_sigma hK hs hσ hT).differentiableAt
  differentiableAt_vol := (eventually_gt_nhds hσ).mono fun _ hu ↦
    (hasDerivAt_bsCallPrice_sigma hK hS hu hT).differentiableAt

/-- The Greeks of the put are those of the call, by put-call parity. -/
theorem hasVolGreeks_bsPutPrice (hK : 0 < K) (hS : 0 < S) (hT : 0 < T) (hσ : 0 < σ) :
    HasVolGreeks (fun u s ↦ bsPutPrice K r u s T) σ S (bsVolGreeks K r S T σ) := by
  have h := hasVolGreeks_bsCallPrice (r := r) hK hS hT hσ
  obtain ⟨c, hput⟩ : ∃ c : ℝ → ℝ, ∀ u s, bsPutPrice K r u s T = bsCallPrice K r u s T + c s :=
    ⟨fun s ↦ K * exp (-r * T.toNNReal) - s, fun u s ↦ by
      dsimp only
      linarith [bsCallPrice_sub_bsPutPrice K r u s T]⟩
  have hd : ∀ s u, deriv (fun u ↦ bsPutPrice K r u s T) u =
      deriv (fun u ↦ bsCallPrice K r u s T) u := fun s u ↦ by
    simp_rw [hput _ s, deriv_add_const]
  constructor
  · simpa only [hput] using h.vega.add_const _
  · simpa only [hd] using h.vanna
  · simpa only [funext (hd S)] using h.volga
  · simpa only [hput] using h.differentiableAt_spot.mono fun _ h ↦ h.add_const _
  · simpa only [hput] using h.differentiableAt_vol.mono fun _ h ↦ h.add_const _

namespace VannaVolga

/-! ## The three strategies -/

/-- The values of the three hedging strategies (BRSD eq. (14)), with one volatility for each strike:
half a straddle at `Ka`, the risk reversal (long the call at `Kc`, short the put at `Kp`), and the
butterfly (half the strangle at `Kc` and `Kp` minus half the straddle at `Ka`). -/
noncomputable def strategies (r S T Ka Kc Kp σa σc σp : ℝ) : Fin 3 → ℝ :=
  ![(bsCallPrice Ka r σa S T + bsPutPrice Ka r σa S T) / 2,
    bsCallPrice Kc r σc S T - bsPutPrice Kp r σp S T,
    (bsCallPrice Kc r σc S T + bsPutPrice Kp r σp S T) / 2
      - (bsCallPrice Ka r σa S T + bsPutPrice Ka r σa S T) / 2]

/-- The at-the-money strategy is the value of half the contract `straddle`. -/
theorem half_straddle_eq_value (K r σ S T : ℝ) :
    (bsCallPrice K r σ S T + bsPutPrice K r σ S T) / 2 =
      (Contracts.Contract.scale (1 / 2) (Contracts.straddle K T.toNNReal)).value
        (gaussianReal 0 1) (fun _ _ ↦ exp (-r * T.toNNReal))
        (Contracts.BlackScholes.assets S r σ T.toNNReal id) := by
  rw [Contracts.Contract.value_scale, Contracts.straddle, Contracts.Contract.value_both _ _ _ _ _
    (integrable_bsCallPrice_pathPV K r σ S T) (integrable_bsPutPrice_pathPV K r σ S T),
    ← bsCallPrice, ← bsPutPrice]
  ring

/-- The call and put of the wings, at one volatility, are the value of the contract `strangle`. -/
theorem strangle_eq_value (Kc Kp r σ S T : ℝ) :
    bsCallPrice Kc r σ S T + bsPutPrice Kp r σ S T =
      (Contracts.strangle Kp Kc T.toNNReal).value
        (gaussianReal 0 1) (fun _ _ ↦ exp (-r * T.toNNReal))
        (Contracts.BlackScholes.assets S r σ T.toNNReal id) := by
  rw [Contracts.strangle, Contracts.Contract.value_both _ _ _ _ _
    (integrable_bsPutPrice_pathPV Kp r σ S T) (integrable_bsCallPrice_pathPV Kc r σ S T),
    ← bsCallPrice, ← bsPutPrice, add_comm]

/-- The conditions on the strikes at volatility `σ`: `d₁` is zero at `Ka`, and the values of `d₁` at
the wings are opposite and nonzero. A call and a put of the same absolute delta, other than `1/2`,
have such strikes (`isDeltaStrikes_flat`). -/
structure IsDeltaStrikes (r S T σ Ka Kc Kp : ℝ) : Prop where
  /-- The at-the-money strike is positive. -/
  atm_pos : 0 < Ka
  /-- The call strike is positive. -/
  call_pos : 0 < Kc
  /-- The put strike is positive. -/
  put_pos : 0 < Kp
  /-- The at-the-money straddle has delta zero. -/
  d1_atm : bsd1 S Ka r σ T = 0
  /-- The wings have opposite `d₁`. -/
  d1_put : bsd1 S Kp r σ T = -bsd1 S Kc r σ T
  /-- The wings are not at the money. -/
  d1_call_ne_zero : bsd1 S Kc r σ T ≠ 0

private lemma bsd1_deltaStrike (r : ℝ) (hS : 0 < S) (hT : 0 < T) (hσ : 0 < σ) (z : ℝ) :
    bsd1 S (S * exp (r * T) * exp (fxDeltaStrike (σ ^ 2 * T) z)) r σ T = z := by
  have h : bsd1 S (S * exp (r * T) * exp (fxDeltaStrike (σ ^ 2 * T) z)) r σ T =
      bsd1 S (S * exp (fxDeltaStrike (σ ^ 2 * T) z)) 0 σ T := by
    have h (a : ℝ) : log (S / (S * exp a)) = -a := by
      rw [div_mul_cancel_left₀ hS.ne', ← exp_neg, log_exp]
    rw [bsd1, bsd1, mul_assoc, ← exp_add, h, h]
    ring
  rw [h, ForwardSmile.bsd1_eq_dpl hS.ne' hσ hT, dpl_fxDeltaStrike (by positivity)]

/-- **The strikes of delta `Δ`** at the single volatility `σ`: the call of delta `Δ ≠ 1/2`, the put
of delta `−Δ` and the straddle of delta zero, all relative to the forward `S e^{rT}`, satisfy
`IsDeltaStrikes`. -/
theorem isDeltaStrikes_flat (r : ℝ) (hS : 0 < S) (hT : 0 < T) (hσ : 0 < σ) {Δ : ℝ}
    (hΔ : Δ ∈ Ioo 0 1) (hΔ' : Δ ≠ 1 / 2) :
    IsDeltaStrikes r S T σ (S * exp (r * T) * exp (fxDeltaStrike (σ ^ 2 * T) 0))
      (S * exp (r * T) * exp (fxDeltaStrike (σ ^ 2 * T) (PhiInv Δ)))
      (S * exp (r * T) * exp (fxDeltaStrike (σ ^ 2 * T) (PhiInv (1 - Δ)))) where
  atm_pos := by positivity
  call_pos := by positivity
  put_pos := by positivity
  d1_atm := bsd1_deltaStrike r hS hT hσ 0
  d1_put := by
    rw [bsd1_deltaStrike r hS hT hσ, bsd1_deltaStrike r hS hT hσ, PhiInv_one_sub hΔ]
  d1_call_ne_zero h := by
    rw [bsd1_deltaStrike r hS hT hσ] at h
    exact hΔ' (by rw [← Phi_PhiInv hΔ, h, Phi_zero])

/-! ## The hedge -/

/-- The matrix `A` of BRSD eq. (18): rows vega, vanna, volga; columns half straddle, risk reversal,
butterfly, all at the volatility `σ`. -/
noncomputable def greekMatrix (r S T σ Ka Kc Kp : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Matrix.of ![bsVolGreeks Ka r S T σ, bsVolGreeks Kc r S T σ - bsVolGreeks Kp r S T σ,
    (1 / 2 : ℝ) • (bsVolGreeks Kc r S T σ + bsVolGreeks Kp r S T σ) - bsVolGreeks Ka r S T σ])ᵀ

variable {Ka Kc Kp : ℝ}

/-- Column `j` of `greekMatrix` holds the Greeks of strategy `j`. -/
theorem hasVolGreeks_strategies (hS : 0 < S) (hT : 0 < T) (hσ : 0 < σ)
    (h : IsDeltaStrikes r S T σ Ka Kc Kp) (j : Fin 3) :
    HasVolGreeks (fun u s ↦ strategies r s T Ka Kc Kp u u u j) σ S
      ((greekMatrix r S T σ Ka Kc Kp).col j) := by
  have hca := hasVolGreeks_bsCallPrice (r := r) h.atm_pos hS hT hσ
  have hpa := hasVolGreeks_bsPutPrice (r := r) h.atm_pos hS hT hσ
  have hc := hasVolGreeks_bsCallPrice (r := r) h.call_pos hS hT hσ
  have hp := hasVolGreeks_bsPutPrice (r := r) h.put_pos hS hT hσ
  have ha := (hca.add hpa).const_mul (1 / 2)
  fin_cases j
  · convert ha using 1
    · ext u s; simp [strategies]; ring
    · ext i; simp [greekMatrix]; ring
  · convert hc.add (hp.const_mul (-1)) using 1
    · ext u s; simp [strategies]; ring
    · ext i; simp [greekMatrix]; ring
  · convert ((hc.add hp).const_mul (1 / 2)).add (ha.const_mul (-1)) using 1
    · ext u s; simp [strategies]; ring
    · ext i; simp [greekMatrix]; ring

/-- **The determinant of the Greek matrix** is `−2 S² T φ(0) φ(d)² d³ / σ²`, with `d` the `d₁` of
the call wing. -/
theorem det_greekMatrix (hT : 0 ≤ T) (h : IsDeltaStrikes r S T σ Ka Kc Kp) :
    (greekMatrix r S T σ Ka Kc Kp).det =
      -(2 * S ^ 2 * T * gaussianPDFReal 0 1 0 * gaussianPDFReal 0 1 (bsd1 S Kc r σ T) ^ 2 *
        bsd1 S Kc r σ T ^ 3 / σ ^ 2) := by
  rw [Matrix.det_fin_three]
  simp only [greekMatrix, bsVolGreeks, bsVolga, bsVega, bsd2, h.d1_atm, h.d1_put,
    gaussianPDFReal_zero_one_neg, transpose_apply, of_apply, cons_val, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have hs := Real.sq_sqrt hT
  generalize √T = q at *
  generalize bsd1 S Kc r σ T = d at *
  subst hs
  field_simp
  ring

private lemma isUnit_det_greekMatrix (hS : 0 < S) (hT : 0 < T) (hσ : 0 < σ)
    (h : IsDeltaStrikes r S T σ Ka Kc Kp) : IsUnit (greekMatrix r S T σ Ka Kc Kp).det := by
  have h0 := (gaussianPDFReal_pos 0 1 0 one_ne_zero).ne'
  have h1 := (gaussianPDFReal_pos 0 1 (bsd1 S Kc r σ T) one_ne_zero).ne'
  have h2 := h.d1_call_ne_zero
  rw [isUnit_iff_ne_zero, det_greekMatrix hT.le h, neg_ne_zero]
  positivity

/-- The hedge `w = A⁻¹ x` of an instrument with vega, vanna and volga `x` (BRSD eq. (17)). -/
noncomputable def weights (r S T σ Ka Kc Kp : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (greekMatrix r S T σ Ka Kc Kp)⁻¹ *ᵥ x

/-- The system `A w = x` of BRSD eq. (17) has the one solution `weights`. -/
theorem greekMatrix_mulVec_eq_iff (hS : 0 < S) (hT : 0 < T) (hσ : 0 < σ)
    (h : IsDeltaStrikes r S T σ Ka Kc Kp) (w x : Fin 3 → ℝ) :
    greekMatrix r S T σ Ka Kc Kp *ᵥ w = x ↔ w = weights r S T σ Ka Kc Kp x := by
  have hA := isUnit_det_greekMatrix hS hT hσ h
  constructor
  · rintro rfl
    rw [weights, mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec]
  · rintro rfl
    rw [weights, mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]

/-- **The hedge exists and is unique**: a portfolio of the three strategies has the vega, vanna and
volga `x` exactly when its holdings are `weights x`. -/
theorem hasVolGreeks_portfolio_iff (hS : 0 < S) (hT : 0 < T) (hσ : 0 < σ)
    (h : IsDeltaStrikes r S T σ Ka Kc Kp) (w x : Fin 3 → ℝ) :
    HasVolGreeks (fun u s ↦ w ⬝ᵥ strategies r s T Ka Kc Kp u u u) σ S x ↔
      w = weights r S T σ Ka Kc Kp x := by
  have hw : HasVolGreeks (fun u s ↦ w ⬝ᵥ strategies r s T Ka Kc Kp u u u) σ S
      (greekMatrix r S T σ Ka Kc Kp *ᵥ w) := by
    have hj := fun j ↦ (hasVolGreeks_strategies hS hT hσ h j).const_mul (w j)
    convert ((hj 0).add (hj 1)).add (hj 2) using 1
    · ext u s
      simp [dotProduct, Fin.sum_univ_three]
    · ext i
      simp [mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  rw [← greekMatrix_mulVec_eq_iff hS hT hσ h]
  exact ⟨hw.unique, fun he ↦ he ▸ hw⟩

/-! ## The price -/

/-- **The vanna-volga price** of an instrument with Black–Scholes price `bs` and Greeks `x`, both at
the at-the-money volatility `σ`: `bs` plus the holdings `weights x` times the smile costs of the
strategies. A smile cost is the value at the smile volatilities `σ`, `σc`, `σp` minus the value at
`σ`. It is a quoting rule, not a pricing functional, and it is meant for strikes with
`IsDeltaStrikes`: where `greekMatrix` is singular the weights are zero and the value is `bs`. -/
noncomputable def price (r S T σ Ka Kc Kp σc σp bs : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  bs + weights r S T σ Ka Kc Kp x ⬝ᵥ
    (strategies r S T Ka Kc Kp σ σc σp - strategies r S T Ka Kc Kp σ σ σ)

/-- **BRSD eq. (19), first form**: the at-the-money strategy has no smile cost, so
`X^VV = X^BS + w_RR (RR^mkt − RR^BS) + w_BF (BF^mkt − BF^BS)`. -/
theorem price_eq (r S T σ Ka Kc Kp σc σp bs : ℝ) (x : Fin 3 → ℝ) :
    price r S T σ Ka Kc Kp σc σp bs x = bs
      + weights r S T σ Ka Kc Kp x 1 *
        (strategies r S T Ka Kc Kp σ σc σp 1 - strategies r S T Ka Kc Kp σ σ σ 1)
      + weights r S T σ Ka Kc Kp x 2 *
        (strategies r S T Ka Kc Kp σ σc σp 2 - strategies r S T Ka Kc Kp σ σ σ 2) := by
  have h : strategies r S T Ka Kc Kp σ σc σp 0 = strategies r S T Ka Kc Kp σ σ σ 0 := by
    simp only [strategies, cons_val_zero]
  simp only [price, dotProduct, Fin.sum_univ_three, Pi.sub_apply, h, sub_self, mul_zero, zero_add,
    add_assoc]

/-- **BRSD eq. (19), second form**: `X^VV = X^BS + x · Ω`, where `Ω = (Aᵀ)⁻¹ I` (eq. (20)) are the
market prices of a unit of vega, vanna and volga, and `I` the smile costs. -/
theorem price_eq_marketPrices (r S T σ Ka Kc Kp σc σp bs : ℝ) (x : Fin 3 → ℝ) :
    price r S T σ Ka Kc Kp σc σp bs x = bs + x ⬝ᵥ ((greekMatrix r S T σ Ka Kc Kp)ᵀ⁻¹ *ᵥ
      (strategies r S T Ka Kc Kp σ σc σp - strategies r S T Ka Kc Kp σ σ σ)) := by
  rw [price, weights, ← transpose_nonsing_inv, mulVec_transpose, dotProduct_comm x,
    ← dotProduct_mulVec, dotProduct_comm]

/-- On a flat smile the vanna-volga price is the Black–Scholes price. -/
theorem price_of_flat (r S T σ Ka Kc Kp bs : ℝ) (x : Fin 3 → ℝ) :
    price r S T σ Ka Kc Kp σ σ bs x = bs := by
  rw [price, sub_self, dotProduct_zero, add_zero]

/-- **The method returns the market prices of its own hedge**: a portfolio `w` of the three
strategies, with its Black–Scholes price and Greeks, has the vanna-volga price that the smile gives
it. -/
theorem price_strategies (hS : 0 < S) (hT : 0 < T) (hσ : 0 < σ)
    (h : IsDeltaStrikes r S T σ Ka Kc Kp) (σc σp : ℝ) (w : Fin 3 → ℝ) :
    price r S T σ Ka Kc Kp σc σp (w ⬝ᵥ strategies r S T Ka Kc Kp σ σ σ)
      (greekMatrix r S T σ Ka Kc Kp *ᵥ w) = w ⬝ᵥ strategies r S T Ka Kc Kp σ σc σp := by
  rw [price, ← (greekMatrix_mulVec_eq_iff hS hT hσ h w _).1 rfl, dotProduct_sub, add_sub_cancel]

/-! ## The broker strangle -/

/-- **The one-volatility broker strangle** (BRSD eq. (11)) at given strikes: exactly one volatility
gives the call at `Kc` and the put at `Kp`, together, the value they have at their smile
volatilities `σc` and `σp`, and it lies between `σc` and `σp`. -/
theorem exists_brokerStrangleVol (r : ℝ) (hS : 0 < S) (hT : 0 < T) (hKc : 0 < Kc) (hKp : 0 < Kp)
    {σc σp : ℝ} (hσc : 0 < σc) (hσp : 0 < σp) :
    ∃ σ ∈ uIcc σc σp, ∀ u, 0 < u →
      (bsCallPrice Kc r u S T + bsPutPrice Kp r u S T =
        bsCallPrice Kc r σc S T + bsPutPrice Kp r σp S T ↔ u = σ) := by
  have hc : StrictMonoOn (fun u ↦ bsCallPrice Kc r u S T) (Ioi 0) :=
    (strictMonoOn_bsCallFormula_sigma hKc hT hS).congr fun u hu ↦
      (bsCallPrice_eq_formula hS hKc hu hT).symm
  have hp : StrictMonoOn (fun u ↦ bsPutPrice Kp r u S T) (Ioi 0) := fun u hu v hv huv ↦ by
    have := (strictMonoOn_bsCallFormula_sigma (r := r) hKp hT hS) hu hv huv
    dsimp only at this ⊢
    rw [← bsCallPrice_eq_formula hS hKp hu hT, ← bsCallPrice_eq_formula hS hKp hv hT] at this
    linarith [bsCallPrice_sub_bsPutPrice Kp r u S T, bsCallPrice_sub_bsPutPrice Kp r v S T]
  have hpos : uIcc σc σp ⊆ Ioi 0 := fun u hu ↦ (lt_min hσc hσp).trans_le hu.1
  have hcont : ContinuousOn (fun u ↦ bsCallPrice Kc r u S T + bsPutPrice Kp r u S T)
      (uIcc σc σp) := fun u hu ↦
    ((hasDerivAt_bsCallPrice_sigma hKc hS (hpos hu) hT).add
      (hasDerivAt_bsPutPrice_sigma hKp hS (hpos hu) hT)).continuousAt.continuousWithinAt
  have hmem : bsCallPrice Kc r σc S T + bsPutPrice Kp r σp S T ∈
      uIcc (bsCallPrice Kc r σc S T + bsPutPrice Kp r σc S T)
        (bsCallPrice Kc r σp S T + bsPutPrice Kp r σp S T) := by
    rcases le_total σc σp with h | h
    · exact mem_uIcc_of_le (by gcongr; exact hp.monotoneOn hσc hσp h)
        (by gcongr; exact hc.monotoneOn hσc hσp h)
    · exact mem_uIcc_of_ge (by gcongr; exact hc.monotoneOn hσp hσc h)
        (by gcongr; exact hp.monotoneOn hσp hσc h)
  obtain ⟨σ, hσ, he⟩ := intermediate_value_uIcc hcont hmem
  refine ⟨σ, hσ, fun u hu ↦ ⟨fun h ↦ (hc.add hp).injOn hu (hpos hσ) (h.trans he.symm), ?_⟩⟩
  rintro rfl
  exact he

/-- **The vega-weighted strangle volatility** (BRSD eq. (13)): the mean of the wing volatilities,
weighted by the vegas at the at-the-money volatility `σ`. -/
noncomputable def vegaWeightedVol (r S T σ Kc Kp σc σp : ℝ) : ℝ :=
  (σp * bsVega Kp r S T σ + σc * bsVega Kc r S T σ) / (bsVega Kp r S T σ + bsVega Kc r S T σ)

/-- `vegaWeightedVol` is the one solution of BRSD eq. (12) read as an equality: the strangle at one
volatility `u` and the strangle on the smile gain the same over the at-the-money volatility, to
first order. -/
theorem eq_vegaWeightedVol_iff (r σ Kc Kp σc σp : ℝ) (hS : 0 < S) (hT : 0 < T) (u : ℝ) :
    u = vegaWeightedVol r S T σ Kc Kp σc σp ↔
      (u - σ) * (bsVega Kp r S T σ + bsVega Kc r S T σ) =
        (σp - σ) * bsVega Kp r S T σ + (σc - σ) * bsVega Kc r S T σ := by
  have h : 0 < bsVega Kp r S T σ + bsVega Kc r S T σ :=
    add_pos (bsCallFormula_vega_pos hS hT) (bsCallFormula_vega_pos hS hT)
  rw [vegaWeightedVol, eq_div_iff h.ne']
  constructor <;> intro h <;> linarith

/-- At strikes with opposite `d₁` the two vegas are equal, and the vega-weighted volatility is the
mean of the wing volatilities. -/
theorem vegaWeightedVol_eq_half_sum (hS : 0 < S) (hT : 0 < T)
    (h : bsd1 S Kp r σ T = -bsd1 S Kc r σ T) (σc σp : ℝ) :
    vegaWeightedVol r S T σ Kc Kp σc σp = (σc + σp) / 2 := by
  have hv : bsVega Kp r S T σ = bsVega Kc r S T σ := by
    rw [bsVega, bsVega, h, gaussianPDFReal_zero_one_neg]
  refine ((eq_vegaWeightedVol_iff r σ Kc Kp σc σp hS hT _).2 ?_).symm
  rw [hv]
  ring

end VannaVolga

end MathFinLib
