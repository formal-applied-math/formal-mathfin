/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Pricing.Parity

/-!
# What put–call parity says about quotes: price bounds, the forward and the discount factor

Put–call parity `C(K) − P(K) = S₀ − K D(T)` holds in every model in which the discounted
underlying at `T` is integrable with mean `S₀` (`value_europeanCall_sub_put_of_integral`). This file
reads it in three ways, still without choosing a model. The discount curve `D` is deterministic.

* **Lower bounds.** A payoff that is never negative has a nonnegative value
  (`Contract.value_nonneg`). So the call is worth at least the forward, the put at least minus the
  forward, and both at least zero.
* **The forward from one strike.** The strike at which the forward is worth zero is
  `F = K + (C(K) − P(K)) / D(T)`, for `D(T) ≠ 0` and whatever the strike `K` of the pair.
* **The discount factor from two strikes.** `D(T)` is minus the slope of `K ↦ C(K) − P(K)`.

In the lower bounds `S₀` is the discounted mean of the underlying at `T`. It is the spot when
the underlying pays nothing before `T`. With a continuous dividend yield `q` it is `S₀ e^{−qT}`: the
martingale is then the discounted price with dividends reinvested, `e^{qt} D(t) X(t)`
(`integrable_integral_discounted_of_yield_martingale`). The bounds are stated in that form too, and
`q = 0` is the case without dividends.

## Main results

* `Contract.value_nonneg` — a contract whose deflated present value is almost surely nonnegative
  has a nonnegative value.
* `value_europeanCall_ge_of_integral`, `value_europeanPut_ge_of_integral` — with `D(T) ≥ 0`,
  `C ≥ max (S₀ − K D(T)) 0` and `P ≥ max (K D(T) − S₀) 0`.
* `value_forward_eq_zero_iff_of_integral` — the forward struck at `F` is worth zero iff
  `F = K + (C(K) − P(K)) / D(T)`, for `D(T) ≠ 0`.
* `discount_eq_of_two_strikes` — `D(T) = ((C(K₁) − P(K₁)) − (C(K₂) − P(K₂))) / (K₂ − K₁)`, for
  `K₁ ≠ K₂`.
* `integrable_integral_discounted_of_yield_martingale` — with a dividend yield `q`, the discounted
  underlying at `T` is integrable with mean `S₀ e^{−qT}`.
* `value_europeanCall_ge_of_yield_martingale`, `value_europeanPut_ge_of_yield_martingale` — the
  lower bounds with a dividend yield.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 11, eqs. (11.4) and (11.5)
  (the lower bounds without dividends)
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 17, eqs. (17.1) and (17.2)
  (the lower bounds with a dividend yield)
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 5 (put–call parity and
  the forward read out of option prices)

## Tags

put–call parity, option price lower bound, implied forward, implied discount factor, box spread,
dividend yield, model-free pricing, static no-arbitrage relations, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace MathFinLib.Contracts

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {D : ℝ≥0 → ℝ}
  {X : Unit → ℝ≥0 → Ω → ℝ} {S₀ K : ℝ} {T : ℝ≥0}

/-- **A contract whose deflated present value is almost surely nonnegative has a nonnegative
value**: the integral of an almost surely nonnegative function is nonnegative. No integrability is
assumed; the value of a non-integrable contract is the junk `0`, so the statement has pricing
content only in the integrable case. -/
theorem Contract.value_nonneg {ι : Type*} {D : ℝ≥0 → Ω → ℝ} {X : ι → ℝ≥0 → Ω → ℝ}
    {c : Contract ι} (h : ∀ᵐ ω ∂Q, 0 ≤ c.pathPV (fun t ↦ D t ω) (scenarioAt X ω)) :
    0 ≤ c.value Q D X :=
  integral_nonneg_of_ae h

/-- **The call's lower bound, in any model** in which the discounted underlying at `T` is
integrable with mean `S₀` and the discount factor is nonnegative: `C ≥ max (S₀ − K D(T)) 0`. By
parity `C − (S₀ − K D(T))` is the put. -/
theorem value_europeanCall_ge_of_integral [IsProbabilityMeasure Q] (hD : 0 ≤ D T)
    (hX : Integrable (fun ω ↦ D T * X () T ω) Q) (hS₀ : ∫ ω, D T * X () T ω ∂Q = S₀) :
    max (S₀ - K * D T) 0 ≤ (europeanCall K T).value Q (fun t _ ↦ D t) X := by
  have hC : 0 ≤ (europeanCall K T).value Q (fun t _ ↦ D t) X :=
    Contract.value_nonneg (ae_of_all _ fun ω ↦ by
      simpa [europeanCall, europeanCallPayoff, Contract.pathPV_pay, Payoff.eval] using
        mul_nonneg hD (le_max_right _ _))
  have hP : 0 ≤ (europeanPut K T).value Q (fun t _ ↦ D t) X :=
    Contract.value_nonneg (ae_of_all _ fun ω ↦ by
      simpa [europeanPut, europeanPutPayoff, Contract.pathPV_pay, Payoff.eval] using
        mul_nonneg hD (le_max_right _ _))
  exact max_le (by linarith [value_europeanCall_sub_put_of_integral (K := K) hX hS₀]) hC

/-- **The put's lower bound, in any model** in which the discounted underlying at `T` is
integrable with mean `S₀` and the discount factor is nonnegative: `P ≥ max (K D(T) − S₀) 0`. By
parity `P − (K D(T) − S₀)` is the call. -/
theorem value_europeanPut_ge_of_integral [IsProbabilityMeasure Q] (hD : 0 ≤ D T)
    (hX : Integrable (fun ω ↦ D T * X () T ω) Q) (hS₀ : ∫ ω, D T * X () T ω ∂Q = S₀) :
    max (K * D T - S₀) 0 ≤ (europeanPut K T).value Q (fun t _ ↦ D t) X := by
  have hpar := value_europeanCall_sub_put_of_integral (K := K) hX hS₀
  have hC := value_europeanCall_ge_of_integral (K := K) hD hX hS₀
  exact max_le (by linarith [(le_max_right _ _).trans hC])
    (by linarith [(le_max_left _ _).trans hC])

/-- **The forward read off one call–put pair.** Where the discounted underlying at `T` is integrable
and the discount factor is not zero, the forward struck at `F` is worth zero exactly at
`F = K + (C(K) − P(K)) / D(T)`, for every strike `K`. In a `Market`,
`Market.price_forward_eq_zero_iff` gives the same strike as a ratio of two prices. -/
theorem value_forward_eq_zero_iff_of_integral [IsProbabilityMeasure Q] (hD : D T ≠ 0)
    (hX : Integrable (fun ω ↦ D T * X () T ω) Q) (K F : ℝ) :
    (forward F T).value Q (fun t _ ↦ D t) X = 0 ↔
      F = K + ((europeanCall K T).value Q (fun t _ ↦ D t) X
        - (europeanPut K T).value Q (fun t _ ↦ D t) X) / D T := by
  rw [value_forward_of_integral hX rfl, value_europeanCall_sub_put_of_integral hX rfl, sub_div,
    mul_div_cancel_right₀ _ hD, add_sub_cancel, eq_div_iff hD, sub_eq_zero, eq_comm]

/-- **The discount factor read off two strikes.** Where the discounted underlying at `T` is
integrable, `K ↦ C(K) − P(K)` is affine with slope `−D(T)`, so two call–put pairs at different
strikes determine `D(T)`. This is the box spread (`value_boxSpread`) written through its two
call–put pairs. -/
theorem discount_eq_of_two_strikes [IsProbabilityMeasure Q]
    (hX : Integrable (fun ω ↦ D T * X () T ω) Q) {K₁ K₂ : ℝ} (hK : K₁ ≠ K₂) :
    D T = (((europeanCall K₁ T).value Q (fun t _ ↦ D t) X
        - (europeanPut K₁ T).value Q (fun t _ ↦ D t) X)
      - ((europeanCall K₂ T).value Q (fun t _ ↦ D t) X
        - (europeanPut K₂ T).value Q (fun t _ ↦ D t) X)) / (K₂ - K₁) := by
  rw [value_europeanCall_sub_put_of_integral hX rfl, value_europeanCall_sub_put_of_integral hX rfl,
    eq_div_iff (sub_ne_zero.2 hK.symm)]
  ring

variable {𝓕 : Filtration ℝ≥0 mΩ} {q : ℝ}

/-- **The discounted underlying with a dividend yield.** If the discounted price with dividends
reinvested at the yield `q`, `t ↦ e^{qt} D(t) X(t)`, is a `Q`-martingale starting from `S₀`, with
`D(0) = 1`, then the discounted price at `T` is integrable with mean `S₀ e^{−qT}`. -/
theorem integrable_integral_discounted_of_yield_martingale [IsProbabilityMeasure Q]
    (hM : Martingale (fun (t : ℝ≥0) ω ↦ Real.exp (q * t) * D t * X () t ω) 𝓕 Q) (hD₀ : D 0 = 1)
    (hX₀ : ∀ ω, X () 0 ω = S₀) :
    Integrable (fun ω ↦ D T * X () T ω) Q ∧
      ∫ ω, D T * X () T ω ∂Q = S₀ * Real.exp (-(q * T)) := by
  have h : (fun ω ↦ D T * X () T ω)
      = fun ω ↦ Real.exp (-(q * T)) * (Real.exp (q * T) * D T * X () T ω) := by
    funext ω
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [h]
  refine ⟨(hM.integrable T).const_mul _, ?_⟩
  rw [integral_const_mul, integral_discounted_of_martingale (D := fun t ↦ Real.exp (q * t) * D t)
    hM (by simp [hD₀]) hX₀, mul_comm]

/-- **The call's lower bound with a dividend yield** `q`: if `t ↦ e^{qt} D(t) X(t)` is a
`Q`-martingale starting from `S₀`, with `D(0) = 1` and `D(T) ≥ 0`, then
`C ≥ max (S₀ e^{−qT} − K D(T)) 0`. The case `q = 0` is the underlying without dividends. -/
theorem value_europeanCall_ge_of_yield_martingale [IsProbabilityMeasure Q] (hD : 0 ≤ D T)
    (hM : Martingale (fun (t : ℝ≥0) ω ↦ Real.exp (q * t) * D t * X () t ω) 𝓕 Q) (hD₀ : D 0 = 1)
    (hX₀ : ∀ ω, X () 0 ω = S₀) :
    max (S₀ * Real.exp (-(q * T)) - K * D T) 0
      ≤ (europeanCall K T).value Q (fun t _ ↦ D t) X :=
  have h := integrable_integral_discounted_of_yield_martingale hM hD₀ hX₀
  value_europeanCall_ge_of_integral hD h.1 h.2

/-- **The put's lower bound with a dividend yield** `q`: if `t ↦ e^{qt} D(t) X(t)` is a
`Q`-martingale starting from `S₀`, with `D(0) = 1` and `D(T) ≥ 0`, then
`P ≥ max (K D(T) − S₀ e^{−qT}) 0`. The case `q = 0` is the underlying without dividends. -/
theorem value_europeanPut_ge_of_yield_martingale [IsProbabilityMeasure Q] (hD : 0 ≤ D T)
    (hM : Martingale (fun (t : ℝ≥0) ω ↦ Real.exp (q * t) * D t * X () t ω) 𝓕 Q) (hD₀ : D 0 = 1)
    (hX₀ : ∀ ω, X () 0 ω = S₀) :
    max (K * D T - S₀ * Real.exp (-(q * T))) 0
      ≤ (europeanPut K T).value Q (fun t _ ↦ D t) X :=
  have h := integrable_integral_discounted_of_yield_martingale hM hD₀ hX₀
  value_europeanPut_ge_of_integral hD h.1 h.2

end MathFinLib.Contracts
