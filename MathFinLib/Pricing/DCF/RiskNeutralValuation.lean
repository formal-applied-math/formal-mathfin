/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.MarketValue
public import MathFinLib.Pricing.Value

/-!
# Risk-neutral origin of classical DCF valuation

The risk-neutral one-period pricing identity is imposed on the given ex-payment value process.
The subjective measure then determines its conditional expected return. No identification
of the subjective costs of capital with the risk-free rates is assumed.

## Main results

* `costOfCapital_eq_riskFreeRate`: the special case when the subjective law is the pricing law.
* `deterministicCostOfCapital_of_riskNeutral`: deterministic rates imply deterministic returns.
* `valuation_under_risk_neutral_measure`: the risk-neutral finite-horizon representation.
* `subjective_valuation_eq_risk_neutral_valuation`: both representations of the same value.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027],
  §§1.4.2–1.4.4

## Tags

risk-neutral valuation, subjective probability, cost of capital, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter

namespace MathFinLib.DCF

variable {Ω : Type*} [m : MeasurableSpace Ω]
  {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {F : Filtration ℕ m} {CF V : ℕ → Ω → ℝ} {r k : ℕ → ℝ} {T t : ℕ}

omit [IsProbabilityMeasure Q] in
/-- Under the pricing measure, the conditional expected return is the risk-free rate,
provided the current value is nonzero. -/
theorem costOfCapital_eq_riskFreeRate
    (hv : ∀ᵐ ω ∂Q, V t ω ≠ 0)
    (hstep : (1 + r t) • V t =ᵐ[Q] Q[CF (t + 1) + V (t + 1) | F t]) :
    costOfCapital Q F CF V t =ᵐ[Q] fun _ => r t :=
  (return_iff_grossValue hv).mpr hstep

omit [IsProbabilityMeasure Q] in
/-- Deterministic risk-free rates give deterministic costs of capital under the pricing law. -/
theorem deterministicCostOfCapital_of_riskNeutral
    (hv : ∀ i < T, ∀ᵐ ω ∂Q, V i ω ≠ 0)
    (hstep : ∀ i < T, (1 + r i) • V i =ᵐ[Q] Q[CF (i + 1) + V (i + 1) | F i]) :
    DeterministicCostOfCapital Q F CF V r T :=
  fun i hi => costOfCapital_eq_riskFreeRate (hv i hi) (hstep i hi)

/-- The risk-neutral representation follows from the one-period pricing identity and
zero terminal ex-payment value. No nonvanishing hypothesis on the firm value is needed. -/
theorem valuation_under_risk_neutral_measure
    (hCF : ∀ i < T, Integrable (CF (i + 1)) Q)
    (hV : ∀ i ≤ T, Integrable (V i) Q)
    (hknown : Measurable[F t] (V t))
    (hr : ∀ i < T, 1 + r i ≠ 0)
    (hstep : ∀ i < T, (1 + r i) • V i =ᵐ[Q] Q[CF (i + 1) + V (i + 1) | F i])
    (hterminal : V T =ᵐ[Q] 0) (ht : t ≤ T) :
    V t =ᵐ[Q] fun ω =>
      ∑ s ∈ Finset.Ioc t T, (Q[CF s | F t]) ω / discountDenom r t s := by
  have hval := valuationWithContinuation hCF hV hknown hr hstep ht le_rfl
  have hzero : Q[V T | F t] =ᵐ[Q] 0 := by
    simpa using condExp_congr_ae (m := F t) hterminal
  filter_upwards [hval, hzero] with ω hv hz
  simpa [hz] using hv

/-- The subjective and risk-neutral representations agree almost surely under the
subjective law when it is absolutely continuous with respect to the pricing law.
The risk-neutral pricing identity is an input, not a conclusion about no arbitrage. -/
theorem subjective_valuation_eq_risk_neutral_valuation
    (hPQ : P ≪ Q)
    (h : ValuationInputs P F CF V k T)
    (hCF : ∀ i < T, Integrable (CF (i + 1)) Q)
    (hV : ∀ i ≤ T, Integrable (V i) Q)
    (hr : ∀ i < T, 1 + r i ≠ 0)
    (hstep : ∀ i < T, (1 + r i) • V i =ᵐ[Q] Q[CF (i + 1) + V (i + 1) | F i])
    (hterminal : V T =ᵐ[Q] 0) (ht : t ≤ T) :
    (fun ω => ∑ s ∈ Finset.Ioc t T, (P[CF s | F t]) ω / discountDenom k t s) =ᵐ[P]
    fun ω => ∑ s ∈ Finset.Ioc t T, (Q[CF s | F t]) ω / discountDenom r t s := by
  have hp := valuation_under_subjective_measure h (hPQ.ae_le hterminal) ht
  have hq := valuation_under_risk_neutral_measure hCF hV
    (h.value_measurable t ht) hr hstep hterminal ht
  exact hp.symm.trans (hPQ.ae_le hq)

end MathFinLib.DCF
