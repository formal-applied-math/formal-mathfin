/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.HigherGreeks
public import MathFinLib.Models.BlackScholes.Price
public import MathFinLib.Models.BlackScholes.PutGreeks
public import MathFinLib.Models.BlackScholes.PutStrikeConvexity
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Sensitivities of the canonical Black–Scholes prices

On the positive-parameter domain the price and its closed form agree in a
neighbourhood. This equality transports the formula derivatives to the values
of the European call and put contracts, including repeated and mixed partials.

## Main results

* `hasDerivAt_bsCallPrice_S` and `hasDerivAt_bsPutPrice_S`: call and put delta.
* `hasDerivAt_deriv_bsCallPrice_S` and `hasDerivAt_deriv_bsPutPrice_S`: spot gamma.
* `hasDerivAt_bsCallPrice_K` and `hasDerivAt_bsPutPrice_K` and their second-derivative
  companions: strike sensitivities of the call and put.
* `hasDerivAt_tau_deriv_deriv_bsCallPrice_S`: the call's time-to-maturity sensitivity of gamma.

## References

* [F. Black and M. Scholes, *The Pricing of Options and Corporate Liabilities*][BlackScholes1973].
* [S. E. Shreve, *Stochastic Calculus for Finance II*][ShreveSCFII], §4.5.5.
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], Ch. 19.
* [E. G. Haug, *The Complete Guide to Option Pricing Formulas*][Haug2007].
* [U. Wystup, *Vanilla Options*][Wystup2002], pp. 3–14.

## Tags

Black–Scholes, canonical price, Greeks, mixed partial derivatives, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open Filter Topology ProbabilityTheory Real

/-- The spot derivative of the canonical call price is its delta. -/
theorem hasDerivAt_bsCallPrice_S {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ bsCallPrice K r σ s τ) (Phi (bsd1 S K r σ τ)) S :=
  (hasDerivAt_bsCallFormula_S hK hσ hS hτ).congr_of_eventuallyEq <|
    (eventually_gt_nhds hS).mono fun _ hPositive ↦ bsCallPrice_eq_formula hPositive hK hσ hτ

/-- All iterated spot derivatives of the canonical call price agree with the closed form
at a positive spot, strike, volatility and maturity. -/
theorem iteratedDeriv_bsCallPrice_S_eq_formula (n : ℕ) {K r σ S τ : ℝ}
    (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    iteratedDeriv n (fun s ↦ bsCallPrice K r σ s τ) S =
      iteratedDeriv n (fun s ↦ bsCallFormula K r σ s τ) S :=
  Filter.EventuallyEq.iteratedDeriv_eq n
    ((eventually_gt_nhds hS).mono fun _ hs ↦ bsCallPrice_eq_formula hs hK hσ hτ)

/-- The second spot derivative of the canonical call price is its gamma. -/
theorem hasDerivAt_deriv_bsCallPrice_S {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (deriv fun s ↦ bsCallPrice K r σ s τ) (bsGamma K r S τ σ) S := by
  refine (hasDerivAt_deriv_bsCallFormula_S hK hσ hS hτ).congr_of_eventuallyEq ?_
  have hEq : (fun y ↦ bsCallPrice K r σ y τ) =ᶠ[𝓝 S]
      (fun y ↦ bsCallFormula K r σ y τ) :=
    (eventually_gt_nhds hS).mono fun _ hPositive ↦ bsCallPrice_eq_formula hPositive hK hσ hτ
  exact hEq.deriv

/-- The time-to-maturity derivative of the canonical call price. -/
theorem hasDerivAt_bsCallPrice_tau {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ bsCallPrice K r σ S t)
      (σ * S * gaussianPDFReal 0 1 (bsd1 S K r σ τ) / (2 * Real.sqrt τ)
        + r * K * Real.exp (-(r * τ)) * Phi (bsd2 S K r σ τ)) τ :=
  (hasDerivAt_bsCallFormula_tau hK hσ hS hτ).congr_of_eventuallyEq <|
    (eventually_gt_nhds hτ).mono fun _ hPositive ↦ bsCallPrice_eq_formula hS hK hσ hPositive

/-- The calendar-time derivative of the canonical call price. -/
theorem hasDerivAt_bsCallPrice_t {K T r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S t : ℝ} (hS : 0 < S) (ht : t < T) :
    HasDerivAt (fun s ↦ bsCallPrice K r σ S (T - s))
      (-(σ * S * gaussianPDFReal 0 1 (bsd1 S K r σ (T - t)) / (2 * Real.sqrt (T - t))
        + r * K * Real.exp (-(r * (T - t))) * Phi (bsd2 S K r σ (T - t)))) t :=
  (hasDerivAt_bsCallFormula_t hK hσ hS ht).congr_of_eventuallyEq <|
    (eventually_lt_nhds ht).mono fun _ hs ↦ bsCallPrice_eq_formula hS hK hσ (sub_pos.mpr hs)

/-- The volatility derivative of the canonical call price is its vega. -/
theorem hasDerivAt_bsCallPrice_sigma {K r : ℝ} (hK : 0 < K)
    {S σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ bsCallPrice K r s S τ) (bsVega K r S τ σ) σ :=
  (hasDerivAt_bsCallFormula_sigma hK hS hσ hτ).congr_of_eventuallyEq <|
    (eventually_gt_nhds hσ).mono fun _ hPositive ↦ bsCallPrice_eq_formula hS hK hPositive hτ

/-- The rate derivative of the canonical call price is its rho. -/
theorem hasDerivAt_bsCallPrice_r {K σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {S : ℝ} (hS : 0 < S) (r : ℝ) :
    HasDerivAt (fun r' ↦ bsCallPrice K r' σ S τ)
      (K * τ * Real.exp (-(r * τ)) * Phi (bsd2 S K r σ τ)) r :=
  (hasDerivAt_bsCallFormula_r hK hσ hτ hS r).congr_of_eventuallyEq <|
    .of_forall fun _ ↦ bsCallPrice_eq_formula hS hK hσ hτ

/-- The spot derivative of the canonical put price is its delta. -/
theorem hasDerivAt_bsPutPrice_S {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ bsPutPrice K r σ s τ) (Phi (bsd1 S K r σ τ) - 1) S :=
  (hasDerivAt_bsPutFormula_S hK hσ hS hτ).congr_of_eventuallyEq <|
    (eventually_gt_nhds hS).mono fun _ hPositive ↦ bsPutPrice_eq_formula hPositive hK hσ hτ

/-- The second spot derivative of the canonical put price is its gamma. -/
theorem hasDerivAt_deriv_bsPutPrice_S {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (deriv fun s ↦ bsPutPrice K r σ s τ)
      (gaussianPDFReal 0 1 (bsd1 S K r σ τ) / (S * σ * Real.sqrt τ)) S := by
  refine (hasDerivAt_deriv_bsPutFormula_S hK hσ hS hτ).congr_of_eventuallyEq ?_
  have hEq : (fun y ↦ bsPutPrice K r σ y τ) =ᶠ[𝓝 S]
      (fun y ↦ bsPutFormula K r σ y τ) :=
    (eventually_gt_nhds hS).mono fun _ hPositive ↦ bsPutPrice_eq_formula hPositive hK hσ hτ
  exact hEq.deriv

/-- The time-to-maturity derivative of the canonical put price. -/
theorem hasDerivAt_bsPutPrice_tau {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ bsPutPrice K r σ S t)
      (σ * S * gaussianPDFReal 0 1 (bsd1 S K r σ τ) / (2 * Real.sqrt τ)
        - r * K * Real.exp (-(r * τ)) * Phi (-bsd2 S K r σ τ)) τ :=
  (hasDerivAt_bsPutFormula_tau hK hσ hS hτ).congr_of_eventuallyEq <|
    (eventually_gt_nhds hτ).mono fun _ hPositive ↦ bsPutPrice_eq_formula hS hK hσ hPositive

/-- The volatility derivative of the canonical put price is its vega. -/
theorem hasDerivAt_bsPutPrice_sigma {K r : ℝ} (hK : 0 < K)
    {S σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ bsPutPrice K r s S τ)
      (S * gaussianPDFReal 0 1 (bsd1 S K r σ τ) * Real.sqrt τ) σ :=
  (hasDerivAt_bsPutFormula_sigma hK hS hσ hτ).congr_of_eventuallyEq <|
    (eventually_gt_nhds hσ).mono fun _ hPositive ↦ bsPutPrice_eq_formula hS hK hPositive hτ

/-- The rate derivative of the canonical put price is its rho. -/
theorem hasDerivAt_bsPutPrice_r {K σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {S : ℝ} (hS : 0 < S) (r : ℝ) :
    HasDerivAt (fun r' ↦ bsPutPrice K r' σ S τ)
      (-(K * τ * Real.exp (-(r * τ)) * Phi (-bsd2 S K r σ τ))) r :=
  (hasDerivAt_bsPutFormula_r hK hσ hτ hS r).congr_of_eventuallyEq <|
    .of_forall fun _ ↦ bsPutPrice_eq_formula hS hK hσ hτ

/-- The strike derivative of the canonical call price. -/
theorem hasDerivAt_bsCallPrice_K {S r σ : ℝ} (hS : 0 < S) (hσ : 0 < σ)
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ) :
    HasDerivAt (fun k ↦ bsCallPrice k r σ S τ)
      (-(Real.exp (-(r * τ)) * Phi (bsd2 S K r σ τ))) K :=
  (hasDerivAt_bsCallFormula_K hS hσ hK hτ).congr_of_eventuallyEq <|
    (eventually_gt_nhds hK).mono fun _ hPositive ↦ bsCallPrice_eq_formula hS hPositive hσ hτ

/-- Increasing the call strike decreases its price at the rate of the cash digital value. -/
theorem hasDerivAt_bsCallPrice_K_eq_neg_cashDigitalPrice {S r σ : ℝ} (hS : 0 < S) (hσ : 0 < σ)
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ) :
    HasDerivAt (fun k ↦ bsCallPrice k r σ S τ) (-bsCashDigitalPrice K r σ S τ) K := by
  rw [bsCashDigitalPrice_eq_formula hS hK hσ hτ, bsCashDigitalFormula]
  exact hasDerivAt_bsCallPrice_K hS hσ hK hτ

/-- The strike derivative of the canonical put price. -/
theorem hasDerivAt_bsPutPrice_K {S r σ : ℝ} (hS : 0 < S) (hσ : 0 < σ)
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ) :
    HasDerivAt (fun k ↦ bsPutPrice k r σ S τ)
      (Real.exp (-(r * τ)) * Phi (-bsd2 S K r σ τ)) K :=
  (hasDerivAt_bsPutFormula_K hS hσ hK hτ).congr_of_eventuallyEq <|
    (eventually_gt_nhds hK).mono fun _ hPositive ↦ bsPutPrice_eq_formula hS hPositive hσ hτ

/-- The second strike derivative of the canonical call price. -/
theorem hasDerivAt_deriv_bsCallPrice_K {S r σ : ℝ} (hS : 0 < S) (hσ : 0 < σ)
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ) :
    HasDerivAt (deriv fun k ↦ bsCallPrice k r σ S τ)
      (Real.exp (-(r * τ)) * gaussianPDFReal 0 1 (bsd2 S K r σ τ) / (K * σ * Real.sqrt τ)) K := by
  refine (hasDerivAt_deriv_bsCallFormula_K hS hσ hK hτ).congr_of_eventuallyEq ?_
  have hEq : (fun y ↦ bsCallPrice y r σ S τ) =ᶠ[𝓝 K]
      (fun y ↦ bsCallFormula y r σ S τ) :=
    (eventually_gt_nhds hK).mono fun _ hPositive ↦ bsCallPrice_eq_formula hS hPositive hσ hτ
  exact hEq.deriv

/-- The second strike derivative of the canonical put price. -/
theorem hasDerivAt_deriv_bsPutPrice_K {S r σ : ℝ} (hS : 0 < S) (hσ : 0 < σ)
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ) :
    HasDerivAt (deriv fun k ↦ bsPutPrice k r σ S τ)
      (Real.exp (-(r * τ)) * gaussianPDFReal 0 1 (bsd2 S K r σ τ) / (K * σ * Real.sqrt τ)) K := by
  refine (hasDerivAt_deriv_bsPutFormula_K hS hσ hK hτ).congr_of_eventuallyEq ?_
  have hEq : (fun y ↦ bsPutPrice y r σ S τ) =ᶠ[𝓝 K]
      (fun y ↦ bsPutFormula y r σ S τ) :=
    (eventually_gt_nhds hK).mono fun _ hPositive ↦ bsPutPrice_eq_formula hS hPositive hσ hτ
  exact hEq.deriv

/-- The spot derivative of the canonical call’s vega. -/
theorem hasDerivAt_S_deriv_bsCallPrice_sigma {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ deriv (fun σ' ↦ bsCallPrice K r σ' s τ) σ)
      (-(gaussianPDFReal 0 1 (bsd1 S K r σ τ) * bsd2 S K r σ τ / σ)) S := by
  refine (hasDerivAt_S_deriv_bsCallFormula_sigma hK hσ hS hτ).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hS] with x hOuter
  have hEq : (fun y ↦ bsCallPrice K r y x τ) =ᶠ[𝓝 σ]
      (fun y ↦ bsCallFormula K r y x τ) :=
    (eventually_gt_nhds hσ).mono fun _ hInner ↦ bsCallPrice_eq_formula hOuter hK hInner hτ
  exact hEq.deriv_eq

/-- The second volatility derivative of the canonical call price. -/
theorem hasDerivAt_deriv_bsCallPrice_sigma {K r : ℝ} (hK : 0 < K) {S σ τ : ℝ} (hS : 0 < S)
    (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (deriv fun σ' ↦ bsCallPrice K r σ' S τ) (bsVolga K r S τ σ) σ := by
  refine (hasDerivAt_deriv_bsCallFormula_sigma hK hS hσ hτ).congr_of_eventuallyEq ?_
  have hEq : (fun y ↦ bsCallPrice K r y S τ) =ᶠ[𝓝 σ]
      (fun y ↦ bsCallFormula K r y S τ) :=
    (eventually_gt_nhds hσ).mono fun _ hPositive ↦ bsCallPrice_eq_formula hS hK hPositive hτ
  exact hEq.deriv

/-- The time-to-maturity derivative of the canonical call’s delta. -/
theorem hasDerivAt_tau_deriv_bsCallPrice_S {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ deriv (fun s ↦ bsCallPrice K r σ s t) S)
      (gaussianPDFReal 0 1 (bsd1 S K r σ τ) *
        (((r + σ ^ 2 / 2) * τ - Real.log (S / K)) / (2 * σ * τ * Real.sqrt τ))) τ := by
  refine (hasDerivAt_tau_deriv_bsCallFormula_S hK hσ hS hτ).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hτ] with x hOuter
  have hEq : (fun y ↦ bsCallPrice K r σ y x) =ᶠ[𝓝 S]
      (fun y ↦ bsCallFormula K r σ y x) :=
    (eventually_gt_nhds hS).mono fun _ hInner ↦ bsCallPrice_eq_formula hInner hK hσ hOuter
  exact hEq.deriv_eq

/-- The third spot derivative of the canonical call price. -/
theorem hasDerivAt_deriv_deriv_bsCallPrice_S {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (deriv (deriv fun s ↦ bsCallPrice K r σ s τ))
      (-(gaussianPDFReal 0 1 (bsd1 S K r σ τ) * (bsd1 S K r σ τ + σ * Real.sqrt τ) /
        (S ^ 2 * σ ^ 2 * τ))) S := by
  refine (hasDerivAt_deriv_deriv_bsCallFormula_S hK hσ hS hτ).congr_of_eventuallyEq ?_
  have hEq : (fun y ↦ bsCallPrice K r σ y τ) =ᶠ[𝓝 S]
      (fun y ↦ bsCallFormula K r σ y τ) :=
    (eventually_gt_nhds hS).mono fun _ hPositive ↦ bsCallPrice_eq_formula hPositive hK hσ hτ
  exact hEq.deriv.deriv

/-- The time-to-maturity derivative of the canonical call’s gamma. -/
theorem hasDerivAt_tau_deriv_deriv_bsCallPrice_S {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ deriv (deriv fun s ↦ bsCallPrice K r σ s t) S)
      (-(gaussianPDFReal 0 1 (bsd1 S K r σ τ) *
        (1 + (2 * r * τ - bsd2 S K r σ τ * σ * Real.sqrt τ) *
          (bsd1 S K r σ τ / (σ * Real.sqrt τ))) / (2 * S * τ * σ * Real.sqrt τ))) τ := by
  refine (hasDerivAt_tau_deriv_deriv_bsCallFormula_S hK hσ hS hτ).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hτ] with x hOuter
  have hEq : (fun y ↦ bsCallPrice K r σ y x) =ᶠ[𝓝 S]
      (fun y ↦ bsCallFormula K r σ y x) :=
    (eventually_gt_nhds hS).mono fun _ hInner ↦ bsCallPrice_eq_formula hInner hK hσ hOuter
  exact hEq.deriv.deriv_eq

/-- The volatility derivative of the canonical call’s gamma. -/
theorem hasDerivAt_sigma_deriv_deriv_bsCallPrice_S {K r : ℝ} (hK : 0 < K)
    {S σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (fun v ↦ deriv (deriv fun s ↦ bsCallPrice K r v s τ) S)
      (gaussianPDFReal 0 1 (bsd1 S K r σ τ) * (bsd1 S K r σ τ * bsd2 S K r σ τ - 1) /
        (S * σ ^ 2 * Real.sqrt τ)) σ := by
  refine (hasDerivAt_sigma_deriv_deriv_bsCallFormula_S hK hS hσ hτ).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hσ] with x hOuter
  have hEq : (fun y ↦ bsCallPrice K r x y τ) =ᶠ[𝓝 S]
      (fun y ↦ bsCallFormula K r x y τ) :=
    (eventually_gt_nhds hS).mono fun _ hInner ↦ bsCallPrice_eq_formula hInner hK hOuter hτ
  exact hEq.deriv.deriv_eq

/-- The time-to-maturity derivative of the canonical call’s vega. -/
theorem hasDerivAt_tau_deriv_bsCallPrice_sigma {K r : ℝ} (hK : 0 < K)
    {S σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ deriv (fun v ↦ bsCallPrice K r v S t) σ)
      (-(S * gaussianPDFReal 0 1 (bsd1 S K r σ τ) * Real.sqrt τ *
        (r * bsd1 S K r σ τ / (σ * Real.sqrt τ)
          - (1 + bsd1 S K r σ τ * bsd2 S K r σ τ) / (2 * τ)))) τ := by
  refine (hasDerivAt_tau_deriv_bsCallFormula_sigma hK hS hσ hτ).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hτ] with x hOuter
  have hEq : (fun y ↦ bsCallPrice K r y S x) =ᶠ[𝓝 σ]
      (fun y ↦ bsCallFormula K r y S x) :=
    (eventually_gt_nhds hσ).mono fun _ hInner ↦ bsCallPrice_eq_formula hS hK hInner hOuter
  exact hEq.deriv_eq

/-- The third volatility derivative of the canonical call price. -/
theorem hasDerivAt_deriv_deriv_bsCallPrice_sigma {K r : ℝ} (hK : 0 < K)
    {S σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (deriv (deriv fun v ↦ bsCallPrice K r v S τ))
      (-(S * gaussianPDFReal 0 1 (bsd1 S K r σ τ) * Real.sqrt τ *
        (bsd1 S K r σ τ * bsd2 S K r σ τ * (1 - bsd1 S K r σ τ * bsd2 S K r σ τ) +
          bsd1 S K r σ τ ^ 2 + bsd2 S K r σ τ ^ 2) / σ ^ 2)) σ := by
  refine (hasDerivAt_deriv_deriv_bsCallFormula_sigma hK hS hσ hτ).congr_of_eventuallyEq ?_
  have hEq : (fun y ↦ bsCallPrice K r y S τ) =ᶠ[𝓝 σ]
      (fun y ↦ bsCallFormula K r y S τ) :=
    (eventually_gt_nhds hσ).mono fun _ hPositive ↦ bsCallPrice_eq_formula hS hK hPositive hτ
  exact hEq.deriv.deriv

end MathFinLib
