/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.BlackScholes
public import MathFinLib.Models.BlackScholes.Formula
public import MathFinLib.Probability.Gaussian.NormalQuantile

/-!
# Canonical Black–Scholes prices

European vanilla and digital options are valued by `Contract.value` on the standard normal
sample space. The terminal asset is the spot multiplied by an exponential of
the Gaussian sample, discounted at the deterministic rate. Negative maturity is treated as zero.
For the call and put the zero-maturity and zero-volatility formulas follow directly from the payoff.

## Main definitions

* `bsCallPrice` and `bsPutPrice`: the canonical values of the European call and put.
* `bsCashDigitalPrice` and `bsAssetDigitalPrice`: European cash- and asset-or-nothing calls.

## Main results

* `bsCallPrice_eq_formula` and `bsPutPrice_eq_formula`: the closed forms at positive spot, strike,
  volatility and maturity.
* `bsCashDigitalPrice_eq_formula` and `bsAssetDigitalPrice_eq_formula`: the digital closed forms
  on the same positive-parameter domain.
* `bsCallPrice_zero_tau` and `bsPutPrice_zero_tau`: the immediate exercise payoffs.
* `bsCallPrice_zero_sigma` and `bsPutPrice_zero_sigma`: the discounted forward payoffs.
* `value_europeanCall_eq_bsCallPrice` and `value_europeanPut_eq_bsPutPrice`: law invariance.
* `bsCallPrice_sub_bsPutPrice`: canonical put–call parity.
* `bsPutPrice_le_discounted_strike`: upper bound on the canonical put.
* `bsCallPut_boxSpread`: the present value of the two-strike box spread.
* `bsCallPrice_discountedStrike`: the rate-zero value at the discounted strike.
* `bsCallPrice_scale`: common nonnegative scaling of the spot and strike scales the call value.

## References

* [F. Black and M. Scholes, *The Pricing of Options and Corporate Liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II*][ShreveSCFII], §4.5.
* [R. C. Merton, *Theory of Rational Option Pricing*][Merton1973]
  and [*Option Pricing When Underlying Stock Returns Are Discontinuous*][Merton1976].
* [R. S. Billingsley and D. M. Chance, *Options Market Efficiency and
  the Box Spread Strategy*][BillingsleyChance1985].
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull].
* [P. Glasserman, *Monte Carlo Methods in Financial Engineering*][Glasserman2003].
* [R. Cont and P. Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]
  and [H. U. Gerber and E. S. W. Shiu, *Option Pricing by Esscher Transforms*][GerberShiu1994].
* [M. B. Goldman, H. B. Sosin and M. A. Gatto, *Path Dependent Options*][GoldmanSosinGatto1979]
  and [E. Reiner and M. Rubinstein, *Breaking Down the Barriers*][ReinerRubinstein1991].
* [D. T. Breeden and R. H. Litzenberger, *Prices of State-Contingent Claims Implicit in Option
  Prices*][BreedenLitzenberger1978].
* [J. Gatheral, *The Volatility Surface*][Gatheral2006]
  and [M. Rubinstein, *Options for the Undecided*][Rubinstein1991].

## Tags

Black–Scholes price, canonical model, law invariance, European options, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Contracts Contracts.BlackScholes
open scoped NNReal

/-- The value of a European call in the canonical Black–Scholes model on `gaussianReal 0 1`.
The contract matures at `τ.toNNReal` and reads the asset at maturity. -/
noncomputable def bsCallPrice (K r σ S τ : ℝ) : ℝ :=
  (europeanCall K τ.toNNReal).value (gaussianReal 0 1) (fun _ _ ↦ Real.exp (-r * τ.toNNReal))
    (assets S r σ τ.toNNReal id)

/-- The value of a European put in the same canonical model as `bsCallPrice`. -/
noncomputable def bsPutPrice (K r σ S τ : ℝ) : ℝ :=
  (europeanPut K τ.toNNReal).value (gaussianReal 0 1) (fun _ _ ↦ Real.exp (-r * τ.toNNReal))
    (assets S r σ τ.toNNReal id)

/-- The value of a cash-or-nothing digital call in the canonical Black–Scholes model. -/
noncomputable def bsCashDigitalPrice (K r σ S τ : ℝ) : ℝ :=
  (digitalCall K τ.toNNReal).value (gaussianReal 0 1) (fun _ _ ↦ Real.exp (-r * τ.toNNReal))
    (assets S r σ τ.toNNReal id)

/-- The value of an asset-or-nothing digital call in the canonical Black–Scholes model. -/
noncomputable def bsAssetDigitalPrice (K r σ S τ : ℝ) : ℝ :=
  (assetOrNothingCall K τ.toNNReal).value (gaussianReal 0 1)
    (fun _ _ ↦ Real.exp (-r * τ.toNNReal)) (assets S r σ τ.toNNReal id)

/-- The discounted cash flow used to define `bsCallPrice` is integrable. -/
theorem integrable_bsCallPrice_pathPV (K r σ S τ : ℝ) :
    Integrable (fun z ↦ (europeanCall K τ.toNNReal).pathPV
      (fun _ ↦ Real.exp (-r * τ.toNNReal)) (scenarioAt (assets S r σ τ.toNNReal id) z))
      (gaussianReal 0 1) := by
  simpa [Contract.pathPV, Contract.cashflows, europeanCall, europeanCallPayoff,
    Payoff.eval, scenarioAt, assets] using
      integrable_bsCall_payoff HasLaw.id S K r σ τ.toNNReal

/-- The discounted cash flow used to define `bsPutPrice` is integrable. -/
theorem integrable_bsPutPrice_pathPV (K r σ S τ : ℝ) :
    Integrable (fun z ↦ (europeanPut K τ.toNNReal).pathPV
      (fun _ ↦ Real.exp (-r * τ.toNNReal)) (scenarioAt (assets S r σ τ.toNNReal id) z))
      (gaussianReal 0 1) := by
  simpa [Contract.pathPV, Contract.cashflows, europeanPut, europeanPutPayoff,
    Payoff.eval, scenarioAt, assets] using
      integrable_bsPut_payoff HasLaw.id S K r σ τ.toNNReal

/-- For positive spot, strike, volatility and maturity, the call's value is the closed form. -/
theorem bsCallPrice_eq_formula {K r σ S τ : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hτ : 0 < τ) : bsCallPrice K r σ S τ = bsCallFormula K r σ S τ := by
  have h : BSCallHyp (gaussianReal 0 1) S K r σ τ.toNNReal id :=
    ⟨⟨hS, hσ, by simpa using hτ, HasLaw.id⟩, hK⟩
  rw [bsCallPrice, value_europeanCall h]
  simp [bsCallFormula, hτ.le, neg_mul]

/-- For positive spot, strike, volatility and maturity, the put's value is the closed form. -/
theorem bsPutPrice_eq_formula {K r σ S τ : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hτ : 0 < τ) : bsPutPrice K r σ S τ = bsPutFormula K r σ S τ := by
  have h : BSCallHyp (gaussianReal 0 1) S K r σ τ.toNNReal id :=
    ⟨⟨hS, hσ, by simpa using hτ, HasLaw.id⟩, hK⟩
  rw [bsPutPrice, value_europeanPut h]
  simp [bsPutFormula, hτ.le, neg_mul]

/-- The cash digital value has its usual closed form at positive spot, strike, volatility
and maturity. -/
theorem bsCashDigitalPrice_eq_formula {K r σ S τ : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hτ : 0 < τ) : bsCashDigitalPrice K r σ S τ = bsCashDigitalFormula K r σ S τ := by
  have h : BSCallHyp (gaussianReal 0 1) S K r σ τ.toNNReal id :=
    ⟨⟨hS, hσ, by simpa using hτ, HasLaw.id⟩, hK⟩
  rw [bsCashDigitalPrice, value_digitalCall h]
  simp [bsCashDigitalFormula, hτ.le, neg_mul]

/-- The asset digital value has its usual closed form at positive spot, strike, volatility
and maturity. -/
theorem bsAssetDigitalPrice_eq_formula {K r σ S τ : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hτ : 0 < τ) : bsAssetDigitalPrice K r σ S τ = bsAssetDigitalFormula K r σ S τ := by
  have h : BSCallHyp (gaussianReal 0 1) S K r σ τ.toNNReal id :=
    ⟨⟨hS, hσ, by simpa using hτ, HasLaw.id⟩, hK⟩
  rw [bsAssetDigitalPrice, value_assetOrNothingCall h]
  simp [bsAssetDigitalFormula, hτ.le]

/-- A call with zero time remaining is worth its payoff. -/
theorem bsCallPrice_zero_tau (K r σ S : ℝ) : bsCallPrice K r σ S 0 = max (S - K) 0 := by
  simp [bsCallPrice, europeanCall, europeanCallPayoff, Contract.value_pay, Payoff.eval, scenarioAt,
    assets, bsTerminal]

/-- A put with zero time remaining is worth its payoff. -/
theorem bsPutPrice_zero_tau (K r σ S : ℝ) : bsPutPrice K r σ S 0 = max (K - S) 0 := by
  simp [bsPutPrice, europeanPut, europeanPutPayoff, Contract.value_pay, Payoff.eval, scenarioAt,
    assets, bsTerminal]

/-- Without volatility the call is worth the discounted payoff at the forward price. -/
theorem bsCallPrice_zero_sigma (K r S : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    bsCallPrice K r 0 S τ = Real.exp (-r * τ) * max (S * Real.exp (r * τ) - K) 0 := by
  simp [bsCallPrice, europeanCall, europeanCallPayoff, Contract.value_pay, Payoff.eval, scenarioAt,
    assets, bsTerminal, hτ]

/-- Without volatility the put is worth the discounted payoff at the forward price. -/
theorem bsPutPrice_zero_sigma (K r S : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    bsPutPrice K r 0 S τ = Real.exp (-r * τ) * max (K - S * Real.exp (r * τ)) 0 := by
  simp [bsPutPrice, europeanPut, europeanPutPayoff, Contract.value_pay, Payoff.eval, scenarioAt,
    assets, bsTerminal, hτ]

/-- The zero-rate, unit-maturity Black–Scholes call at strike `K` and spot (forward) `S`,
parametrised by total variance `w = σ²T`. -/
noncomputable def totalVarianceCall (K S w : ℝ) : ℝ := bsCallPrice K 0 (Real.sqrt w) S 1

/-- The closed form of the unit-maturity call at positive total variance. -/
theorem totalVarianceCall_eq_formula {K S w : ℝ} (hK : 0 < K) (hS : 0 < S) (hw : 0 < w) :
    totalVarianceCall K S w = bsCallFormula K 0 (Real.sqrt w) S 1 :=
  bsCallPrice_eq_formula hS hK (Real.sqrt_pos.2 hw) one_pos

/-- The value at zero total variance is the intrinsic call payoff. -/
theorem totalVarianceCall_zero (K S : ℝ) :
    totalVarianceCall K S 0 = max (S - K) 0 := by
  rw [totalVarianceCall, Real.sqrt_zero, bsCallPrice_zero_sigma _ _ _ zero_le_one]
  simp

/-- Discounting the terminal stock and strike gives the rate-zero call at the discounted strike. -/
theorem bsCallPrice_discountedStrike (K r σ S τ : ℝ) :
    bsCallPrice K r σ S τ = bsCallPrice (Real.exp (-r * τ.toNNReal) * K) 0 σ S τ := by
  simp only [bsCallPrice, europeanCall, europeanCallPayoff, Contract.value_pay, Payoff.eval,
    scenarioAt, assets, neg_zero, zero_mul, Real.exp_zero, one_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  have hAsset : Real.exp (-r * τ.toNNReal) * bsTerminal S r σ τ.toNNReal z =
      bsTerminal S 0 σ τ.toNNReal z := by
    unfold bsTerminal
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  simp only [id_eq]
  rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero, mul_sub, hAsset]

/-- A common nonnegative scale factor on stock and strike scales the entire call cashflow. -/
theorem bsCallPrice_scale (K r σ S τ a : ℝ) (ha : 0 ≤ a) :
    bsCallPrice (a * K) r σ (a * S) τ = a * bsCallPrice K r σ S τ := by
  simp only [bsCallPrice, europeanCall, europeanCallPayoff, Contract.value_pay, Payoff.eval,
    scenarioAt, assets, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  have hAsset : bsTerminal (a * S) r σ τ.toNNReal z = a * bsTerminal S r σ τ.toNNReal z := by
    simp only [bsTerminal, mul_assoc]
  simp only [id_eq]
  rw [hAsset, ← mul_sub, mul_left_comm a, mul_max_of_nonneg _ _ ha, mul_zero]

/-- In the canonical model the call minus the put is the spot minus the discounted strike. -/
theorem bsCallPrice_sub_bsPutPrice (K r σ S τ : ℝ) :
    bsCallPrice K r σ S τ - bsPutPrice K r σ S τ = S - K * Real.exp (-r * τ.toNNReal) := by
  exact value_europeanCall_sub_put_of_integral (K := K) (T := τ.toNNReal)
    (D := fun _ ↦ Real.exp (-r * τ.toNNReal)) (X := assets S r σ τ.toNNReal id)
    ((integrable_bsTerminal_gaussianReal S r σ τ.toNNReal).const_mul _)
    (integral_discounted_bsTerminal HasLaw.id S r σ (NNReal.coe_nonneg _))

/-- A European call at nonnegative spot and strike is worth at most the spot.
The discounted call payoff is bounded by the discounted underlying on each path. -/
theorem bsCallPrice_le_spot (K r σ S τ : ℝ) (hS : 0 ≤ S) (hK : 0 ≤ K) :
    bsCallPrice K r σ S τ ≤ S := by
  rw [bsCallPrice, europeanCall, Contract.value_pay]
  simp only [europeanCallPayoff, Payoff.eval, scenarioAt, assets]
  calc
    _ ≤ ∫ z, Real.exp (-r * τ.toNNReal) * bsTerminal S r σ τ.toNNReal z ∂(gaussianReal 0 1) := by
      refine integral_mono (integrable_bsCall_payoff HasLaw.id S K r σ τ.toNNReal)
        ((integrable_bsTerminal_gaussianReal S r σ τ.toNNReal).const_mul _) fun z ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (max_le (sub_le_self _ hK) (mul_nonneg hS (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = S := integral_discounted_bsTerminal HasLaw.id S r σ (NNReal.coe_nonneg _)

/-- A European put at nonnegative spot and strike is worth at most the discounted strike. -/
theorem bsPutPrice_le_discounted_strike (K r σ S τ : ℝ) (hS : 0 ≤ S) (hK : 0 ≤ K) :
    bsPutPrice K r σ S τ ≤ K * Real.exp (-r * τ.toNNReal) := by
  linarith [bsCallPrice_le_spot K r σ S τ hS hK, bsCallPrice_sub_bsPutPrice K r σ S τ]

/-- The two-strike box spread has the present value of its fixed strike difference. -/
theorem bsCallPut_boxSpread (K₁ K₂ r σ S τ : ℝ) :
    (bsCallPrice K₁ r σ S τ - bsPutPrice K₁ r σ S τ) -
      (bsCallPrice K₂ r σ S τ - bsPutPrice K₂ r σ S τ) =
        (K₂ - K₁) * Real.exp (-r * τ.toNNReal) := by
  rw [bsCallPrice_sub_bsPutPrice, bsCallPrice_sub_bsPutPrice]
  ring

/-- **The Black–Scholes call price is positive.** For a positive spot, a positive volatility
and a positive maturity, the price of the call is positive at every strike: the discounted payoff
is nonnegative, and it is strictly positive wherever the terminal price exceeds the strike — the
Gaussian draws above the forward-log-moneyness threshold, a set of measure `Φ` of a real, positive
by `Phi_pos`. -/
theorem bsCallPrice_pos {K r σ S τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    0 < bsCallPrice K r σ S τ := by
  have hTcoe : ((τ.toNNReal : ℝ≥0) : ℝ) = τ := Real.coe_toNNReal τ hτ.le
  have hg0 : ∀ z : ℝ, 0 ≤ Real.exp (-r * τ.toNNReal) *
      Payoff.eval (scenarioAt (assets S r σ τ.toNNReal id) z)
        (europeanCallPayoff K τ.toNNReal) := fun z ↦
    mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
  have hgi : Integrable (fun z : ℝ ↦ Real.exp (-r * τ.toNNReal) *
      Payoff.eval (scenarioAt (assets S r σ τ.toNNReal id) z)
        (europeanCallPayoff K τ.toNNReal)) (gaussianReal 0 1) := by
    simpa [Contract.pathPV, Contract.cashflows, europeanCall] using
      integrable_bsCallPrice_pathPV K r σ S τ
  rw [bsCallPrice, europeanCall, Contract.value_pay]
  by_contra hpos
  have hzero : ∫ z, Real.exp (-r * τ.toNNReal) *
      Payoff.eval (scenarioAt (assets S r σ τ.toNNReal id) z)
        (europeanCallPayoff K τ.toNNReal) ∂(gaussianReal 0 1) = 0 :=
    le_antisymm (le_of_not_gt hpos) (integral_nonneg hg0)
  have hae := (integral_eq_zero_iff_of_nonneg hg0 hgi).1 hzero
  have hnull : (gaussianReal 0 1) {z : ℝ |
      ¬(Real.exp (-r * τ.toNNReal) * Payoff.eval
        (scenarioAt (assets S r σ τ.toNNReal id) z)
        (europeanCallPayoff K τ.toNNReal) = 0)} = 0 := ae_iff.1 hae
  -- wherever the terminal price exceeds the strike, the payoff is positive
  set w : ℝ :=
    max ((Real.log (max K 0 / S) - (r - σ ^ 2 / 2) * τ) / (σ * Real.sqrt τ)) 0 with hw
  have hsub : Set.Ioi w ⊆ {z : ℝ |
      ¬(Real.exp (-r * τ.toNNReal) * Payoff.eval
        (scenarioAt (assets S r σ τ.toNNReal id) z)
        (europeanCallPayoff K τ.toNNReal) = 0)} := by
    intro z hz
    have hKlt : K < bsTerminal S r σ τ z := by
      by_cases hK : K ≤ 0
      · simp only [bsTerminal]
        exact lt_of_le_of_lt hK (mul_pos hS (Real.exp_pos _))
      · have hK0 : 0 < K := not_le.1 hK
        have h1 : w < z := Set.mem_Ioi.1 hz
        rw [hw, max_eq_left (le_of_lt hK0)] at h1
        have h2 : (Real.log (K / S) - (r - σ ^ 2 / 2) * τ) / (σ * Real.sqrt τ) < z :=
          lt_of_le_of_lt (le_max_left _ _) h1
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < σ * Real.sqrt τ)] at h2
        have hlog : Real.log (K / S) < (r - σ ^ 2 / 2) * τ + σ * Real.sqrt τ * z := by
          linarith [h2]
        have h2 : K / S < Real.exp ((r - σ ^ 2 / 2) * τ + σ * Real.sqrt τ * z) := by
          rw [← Real.exp_log (div_pos hK0 hS)]
          exact Real.exp_lt_exp.2 hlog
        simp only [bsTerminal]
        rw [← div_lt_iff₀' hS]
        exact h2
    have hpay : 0 < bsTerminal S r σ τ z - K := sub_pos.2 hKlt
    simp only [europeanCallPayoff, Payoff.call, Payoff.eval, scenarioAt, assets, id_eq, hTcoe]
    intro hcon
    rw [max_eq_left (le_of_lt hpay)] at hcon
    exact mul_ne_zero (Real.exp_ne_zero _) (ne_of_gt hpay) hcon
  have hIoi0 : (gaussianReal 0 1) (Set.Ioi w) = 0 :=
    le_antisymm (le_trans (measure_mono hsub) hnull.le) (by simp)
  have hPhi : Phi (-w) = 0 := by
    have h1 := congrArg ENNReal.toReal hIoi0
    rw [gaussianReal_Ioi_toReal, ENNReal.toReal_zero] at h1
    exact h1
  exact (Phi_pos (-w)).ne' hPhi

/-- The canonical call price is at least the spot minus the discounted strike. -/
theorem bsCallPrice_ge_forward_lower_bound (K r σ S τ : ℝ) :
    S - K * Real.exp (-r * τ.toNNReal) ≤ bsCallPrice K r σ S τ := by
  have hp : 0 ≤ bsPutPrice K r σ S τ := by
    rw [bsPutPrice, europeanPut, Contract.value_pay]
    exact integral_nonneg fun z ↦ mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
  linarith [bsCallPrice_sub_bsPutPrice K r σ S τ]

private theorem measurable_terminalAssets {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℝ}
    (hZ : Measurable Z) (r σ S : ℝ) (T : ℝ≥0) (i : Unit) (t : ℝ≥0) :
    Measurable (assets S r σ T Z i t) := by
  unfold assets bsTerminal
  fun_prop

private theorem value_assets_eq_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) Q)
    (c : Contract Unit) (hc : c.FixedDated) (r σ S : ℝ) (T : ℝ≥0) :
    c.value Q (fun _ _ ↦ Real.exp (-r * T)) (assets S r σ T Z)
      = c.value (gaussianReal 0 1) (fun _ _ ↦ Real.exp (-r * T)) (assets S r σ T id) := by
  let Y := hZ.aemeasurable.mk Z
  have hY : ∀ p ∈ c.obsList, assets S r σ T Z p.1 p.2 =ᵐ[Q] assets S r σ T Y p.1 p.2 := by
    intro p _
    filter_upwards [hZ.aemeasurable.ae_eq_mk] with ω hω
    exact congrArg (bsTerminal S r σ T) hω
  have hQ : Q.map Y = gaussianReal 0 1 :=
    (Measure.map_congr hZ.aemeasurable.ae_eq_mk).symm.trans hZ.map_eq
  rw [Contract.value_congr_ae c hc hY]
  refine c.value_eq_of_map_observation_eq hc (fun _ ↦ measurable_const)
    (measurable_terminalAssets hZ.aemeasurable.measurable_mk r σ S T)
    (fun _ ↦ measurable_const)
    (measurable_terminalAssets measurable_id r σ S T) ?_
  rw [← hQ, Measure.map_map (c.measurable_observation (fun _ ↦ measurable_const)
    (measurable_terminalAssets measurable_id r σ S T)) hZ.aemeasurable.measurable_mk]
  rfl

/-- Any sample with the standard normal law gives the canonical call price. -/
theorem value_europeanCall_eq_bsCallPrice {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) Q) (K r σ S : ℝ) (T : ℝ≥0) :
    (europeanCall K T).value Q (fun _ _ ↦ Real.exp (-r * T)) (assets S r σ T Z)
      = bsCallPrice K r σ S T := by
  rw [bsCallPrice, Real.toNNReal_coe]
  exact value_assets_eq_gaussianReal hZ _ (by simp [europeanCall, Contract.FixedDated]) r σ S T

/-- Any sample with the standard normal law gives the canonical put price. -/
theorem value_europeanPut_eq_bsPutPrice {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) Q) (K r σ S : ℝ) (T : ℝ≥0) :
    (europeanPut K T).value Q (fun _ _ ↦ Real.exp (-r * T)) (assets S r σ T Z)
      = bsPutPrice K r σ S T := by
  rw [bsPutPrice, Real.toNNReal_coe]
  exact value_assets_eq_gaussianReal hZ _ (by simp [europeanPut, Contract.FixedDated]) r σ S T

end MathFinLib
