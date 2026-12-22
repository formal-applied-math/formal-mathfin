/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Reconciling Black–Scholes spot and futures option quotes

For a stock paying a continuous dividend yield, a Black-76 call on the cost-of-carry forward
and a Merton spot call have the same implied volatility when their premiums agree. Their deltas
with respect to their respective quotes differ when carry is positive. A long futures call and
short spot put at the same strike and maturity have the spot delta and gamma of a synthetic forward.

The examples also compare put premiums under changes in volatility, rates and calendar time,
compute the low- and high-spot limits of the put, and compare long- and fixed-dated call premiums.
For the no-dividend forward, a separate example applies the PDE to `Contract.value` in the
standard Gaussian terminal model over the remaining tenor, including its zero-tenor payoff.

## Main results

* `matched_quotes_same_implied_volatility` and `futuresQuoteDelta_lt_spotDelta` compare the
  volatility and delta read from spot and futures quotes.
* `syntheticForward_spotGreeks` computes the spot effects of the call-minus-put position.
* `put_volatility_and_rate_comparisons` and `put_calendar_theta_neg_of_nonpos_rate` compare the
  put under parameter changes.
* `put_spot_limits` and `longDatedCall_eventually_gt_fixed` derive pricing limits and comparisons.
* `forward_contract_pde_and_terminal` verifies the PDE and the terminal value for a dated forward.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 15, §§17.3, 18.3, 18.8,
  19.12 and Table 19.6.
  The Black–Scholes calculus results used here were formalized by Yang Ye in PR #859.
  The examples take model parameters and prices as inputs.

## Tags

Black–Scholes–Merton, Black-76, cost of carry, option sensitivities, put–call parity, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.BlackScholesCalculus

open Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal

/-- If spot and futures quotes agree at the cost-of-carry forward, any positive implied
volatilities fitting the two quotes agree. -/
theorem matched_quotes_same_implied_volatility {K r q S T σF σS : ℝ}
    (hK : 0 < K) (hS : 0 < S) (hT : 0 < T) (hFVol : 0 < σF) (hSVol : 0 < σS)
    (hMatch : black76CallPrice K σF r (S * Real.exp ((r - q) * T)) T =
      bsDivCallPrice K r q σS S T) : σF = σS := by
  rw [black76CallPrice_eq_bsDivCallPrice hT.le, bsDivCallPrice_eq_formula hS hK hFVol hT,
    bsDivCallPrice_eq_formula hS hK hSVol hT, bsDivCallFormula, bsDivCallFormula] at hMatch
  exact (strictMonoOn_bsCallFormula_sigma (r := r - q) hK hT hS).injOn hFVol hSVol
    (mul_left_cancel₀ (Real.exp_ne_zero _) hMatch)

/-- With positive carry the call is more sensitive to the spot quote than to the futures quote
at the corresponding futures price, in units of the option premium per unit of the quote. -/
theorem futuresQuoteDelta_lt_spotDelta {K r q σ S T : ℝ}
    (hK : 0 < K) (hσ : 0 < σ) (hS : 0 < S) (hT : 0 < T) (hq : q < r) :
    deriv (fun f ↦ black76CallPrice K σ r f T) (S * Real.exp ((r - q) * T)) <
      deriv (fun s ↦ bsDivCallPrice K r q σ s T) S := by
  have hValue (s : ℝ) : bsDivCallPrice K r q σ s T =
      black76CallPrice K σ r (s * Real.exp ((r - q) * T)) T :=
    (black76CallPrice_eq_bsDivCallPrice hT.le).symm
  have hSpot := (hasDerivAt_black76CallPrice_spot hK hσ hS hT).congr_of_eventuallyEq
    (.of_forall hValue)
  have hFutures := hasDerivAt_black76CallPrice_F hK hσ r (F := S * Real.exp ((r - q) * T))
    (mul_pos hS (Real.exp_pos _)) hT
  rw [hSpot.deriv, hFutures.deriv]
  exact lt_mul_of_one_lt_left (mul_pos (Real.exp_pos _) (Phi_pos _))
    (Real.one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr hq) hT))

/-- A long futures call and short dividend-adjusted put at a common strike and maturity have
spot delta equal to the dividend discount factor and spot gamma zero. -/
theorem syntheticForward_spotGreeks {K r q σ S T : ℝ}
    (hK : 0 < K) (hσ : 0 < σ) (hS : 0 < S) (hT : 0 < T) :
    let C := fun s : ℝ ↦ black76CallPrice K σ r (s * Real.exp ((r - q) * T)) T
    let P := fun s : ℝ ↦ bsDivPutPrice K r q σ s T
    HasDerivAt (fun s ↦ C s - P s) (Real.exp (-(q * T))) S ∧
      HasDerivAt (deriv fun s ↦ C s - P s) 0 S := by
  intro C P
  have hCallEq : C = fun s ↦ bsDivCallPrice K r q σ s T :=
    funext fun _ ↦ black76CallPrice_eq_bsDivCallPrice hT.le
  rw [hCallEq]
  refine ⟨?_, ?_⟩
  · refine ((hasDerivAt_bsDivCallPrice_S hK hσ hS hT).sub
      (hasDerivAt_bsDivPutPrice_S hK hσ hS hT)).congr_deriv ?_
    rw [Phi_neg]
    ring
  · have hGamma := (hasDerivAt_deriv_bsDivCallPrice_S (r := r) (q := q) hK hσ hS hT).sub
      (hasDerivAt_deriv_bsDivPutPrice_S (r := r) (q := q) hK hσ hS hT)
    refine (hGamma.congr_deriv (sub_self _)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hS] with s hs
    have hCall := hasDerivAt_bsDivCallPrice_S (r := r) (q := q) hK hσ hs hT
    have hPut := hasDerivAt_bsDivPutPrice_S (r := r) (q := q) hK hσ hs hT
    exact deriv_sub hCall.differentiableAt hPut.differentiableAt

/-- At fixed spot, maturity and yield, a volatility stress raises the put premium and a rate
increase lowers it. -/
theorem put_volatility_and_rate_comparisons {K r q σ S T : ℝ}
    (hK : 0 < K) (hσ : 0 < σ) (hS : 0 < S) (hT : 0 < T) :
    StrictMonoOn (fun v ↦ bsDivPutPrice K r q v S T) (Set.Ioi 0) ∧
      StrictAnti (fun a ↦ bsDivPutPrice K a q σ S T) := by
  constructor
  · refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun _ hv ↦ (hasDerivAt_bsDivPutPrice_sigma hK hS hv hT).continuousAt.continuousWithinAt)
      fun v hv ↦ ?_
    rw [interior_Ioi] at hv
    rw [(hasDerivAt_bsDivPutPrice_sigma hK hS hv hT).deriv]
    exact mul_pos (mul_pos (mul_pos (Real.exp_pos _) hS)
      (gaussianPDFReal_pos 0 1 _ one_ne_zero)) (Real.sqrt_pos.mpr hT)
  · refine strictAnti_of_hasDerivAt_neg
      (fun a ↦ hasDerivAt_bsDivPutPrice_r hK hσ hT hS a) fun a ↦ ?_
    exact neg_neg_of_pos (mul_pos (mul_pos (mul_pos hT hK) (Real.exp_pos _)) (Phi_pos _))

/-- With nonpositive rates and nonnegative dividend yield, the put's calendar-time derivative
is negative at any valuation date strictly before expiry, with the other inputs held fixed. -/
theorem put_calendar_theta_neg_of_nonpos_rate {K r q σ S T t : ℝ}
    (hK : 0 < K) (hσ : 0 < σ) (hS : 0 < S) (ht : t < T) (hr : r ≤ 0) (hq : 0 ≤ q) :
    deriv (fun u ↦ bsDivPutPrice K r q σ S (T - u)) t < 0 := by
  have hτ := sub_pos.mpr ht
  have hToMaturity : HasDerivAt (fun u : ℝ ↦ T - u) (-1) t := (hasDerivAt_id t).const_sub T
  have hTheta :=
    ((hasDerivAt_bsDivPutPrice_tau (r := r) (q := q) hK hσ hS hτ).comp t hToMaturity).deriv
  change deriv (fun u ↦ bsDivPutPrice K r q σ S (T - u)) t = _ at hTheta
  rw [hTheta]
  have hDiffusion : 0 < Real.exp (-(q * (T - t))) *
      (σ * S * gaussianPDFReal 0 1 (bsd1 S K (r - q) σ (T - t)) / (2 * Real.sqrt (T - t))) :=
    mul_pos (Real.exp_pos _) (div_pos (mul_pos (mul_pos hσ hS)
      (gaussianPDFReal_pos 0 1 _ one_ne_zero)) (mul_pos two_pos (Real.sqrt_pos.mpr hτ)))
  have hYield : 0 ≤ q * S * Real.exp (-(q * (T - t))) * Phi (-bsd1 S K (r - q) σ (T - t)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hq hS.le) (Real.exp_pos _).le) (Phi_nonneg _)
  have hRate : r * K * Real.exp (-(r * (T - t))) * Phi (-bsd2 S K (r - q) σ (T - t)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hr hK.le) (Real.exp_pos _).le)
      (Phi_nonneg _)
  exact mul_neg_of_pos_of_neg
    (sub_pos.mpr (hRate.trans_lt (add_pos_of_pos_of_nonneg hDiffusion hYield))) (by norm_num)

/-- At fixed tenor, the dividend-adjusted put premium tends to zero for unbounded spot and
to the strike discounted at the cash rate as the spot tends to zero from above. -/
theorem put_spot_limits {K r q σ T : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T) :
    Tendsto (fun s ↦ bsDivPutPrice K r q σ s T) atTop (𝓝 0) ∧
      Tendsto (fun s ↦ bsDivPutPrice K r q σ s T) (𝓝[>] 0) (𝓝 (K * Real.exp (-(r * T)))) := by
  have hParity (s : ℝ) : bsCallPrice K (r - q) σ s T - (s - K * Real.exp (-((r - q) * T))) =
      bsPutPrice K (r - q) σ s T := by
    have h := bsCallPrice_sub_bsPutPrice K (r - q) σ s T
    rw [Real.coe_toNNReal _ hT.le, neg_mul] at h
    linarith only [h]
  constructor
  · have hLimit := (tendsto_bsCallPrice_S_atTop (r := r - q) hK hσ hT).congr'
      (.of_forall hParity)
    simpa only [bsDivPutPrice, Real.coe_toNNReal _ hT.le, mul_zero] using
      hLimit.const_mul (Real.exp (-(q * T)))
  · have hSpot : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hLimit := (tendsto_bsCallPrice_S_zero (r := r - q) hK hσ hT).sub
      (hSpot.sub (tendsto_const_nhds (x := K * Real.exp (-((r - q) * T)))))
    have hDiscount : Real.exp (-(q * T)) * (K * Real.exp (-((r - q) * T))) =
        K * Real.exp (-(r * T)) := by
      rw [mul_left_comm, ← Real.exp_add, show -(q * T) + -((r - q) * T) = -(r * T) by ring]
    simpa only [bsDivPutPrice, Real.coe_toNNReal _ hT.le, zero_sub, neg_neg, hDiscount] using
      (hLimit.congr' (.of_forall hParity)).const_mul (Real.exp (-(q * T)))

/-- At positive cash rates, a sufficiently long-dated no-dividend call costs more than the call
at any specified positive maturity, at fixed spot, strike and volatility. -/
theorem longDatedCall_eventually_gt_fixed {K r σ S T : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hσ : 0 < σ) (hS : 0 < S) (hT : 0 < T) :
    ∀ᶠ τ in atTop, bsCallPrice K r σ S T < bsCallPrice K r σ S τ := by
  have hBelow : bsCallPrice K r σ S T < S := by
    rw [bsCallPrice_eq_formula hS hK hσ hT, bsCallFormula]
    have hStrike := mul_nonneg (mul_nonneg hK.le (Real.exp_pos (-(r * T))).le)
      (Phi_nonneg (bsd2 S K r σ T))
    exact (sub_le_self _ hStrike).trans_lt
      (by simpa only [mul_one] using mul_lt_mul_of_pos_left (Phi_mem_Ioo _).2 hS)
  exact (tendsto_bsCallPrice_tau_atTop hK hr hσ hS).eventually (eventually_gt_nhds hBelow)

/-- Repricing the dated forward over the remaining tenor in the standard Gaussian model
gives a solution of the Black–Scholes PDE for `t < T` with terminal payoff `S - K`. -/
theorem forward_contract_pde_and_terminal {K r σ S T t : ℝ} (ht : t < T) :
    let V := fun (s u : ℝ) ↦
      let τ := (T - u).toNNReal
      (Contracts.forward K τ).value (gaussianReal 0 1) (fun _ _ ↦ Real.exp (-r * τ))
        (Contracts.BlackScholes.assets s r σ τ id)
    deriv (V S) t + (1 / 2 : ℝ) * σ ^ 2 * S ^ 2 * deriv (deriv fun s ↦ V s t) S +
        r * S * deriv (fun s ↦ V s t) S - r * V S t = 0 ∧ V S T = S - K := by
  intro V
  have hValue (s u : ℝ) (hu : u ≤ T) : V s u = s - K * Real.exp (-(r * (T - u))) := by
    have h := Contracts.value_forward_of_integral (K := K) (T := (T - u).toNNReal)
      (D := fun _ ↦ Real.exp (-r * (T - u).toNNReal))
      (X := Contracts.BlackScholes.assets s r σ (T - u).toNNReal id)
      ((integrable_bsTerminal_gaussianReal s r σ (T - u).toNNReal).const_mul _)
      (integral_discounted_bsTerminal HasLaw.id s r σ (NNReal.coe_nonneg _))
    simpa only [V, Real.coe_toNNReal _ (sub_nonneg.mpr hu), neg_mul] using h
  have hSpot : (fun s ↦ V s t) = fun s ↦ s - K * Real.exp (-(r * (T - t))) :=
    funext fun s ↦ hValue s t ht.le
  obtain ⟨hTime, hDelta, hGamma, hPDE⟩ :=
    forward_pde_holds (K := K) (r := r) (σ := σ) (S := S) (T := T) (t := t)
  have hTimeValue := hTime.congr_of_eventuallyEq <|
    (eventually_lt_nhds ht).mono fun u hu ↦ hValue S u hu.le
  refine ⟨?_, ?_⟩
  · rw [hTimeValue.deriv, hSpot, hDelta.deriv, hGamma.deriv, hValue S t ht.le]
    exact hPDE
  · simpa only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] using hValue S T le_rfl

end MathFinLib.Examples.BlackScholesCalculus
