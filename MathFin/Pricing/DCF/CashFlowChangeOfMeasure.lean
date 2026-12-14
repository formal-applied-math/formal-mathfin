/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFin.Pricing.DCF.RiskNeutralValuation
public import MathFin.Pricing.DCF.ProportionalValue
public import MathFin.Probability.Martingales.EquivMeasure
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Change of measure for martingale-type cash flows

If ex-payment firm value is proportional to current cash flow with a deterministic
date-dependent multiplier A, the next total payoff is (1 + A(t+1)) times the next
cash flow. Comparing subjective and risk-neutral one-period pricing equations
eliminates the value and this payoff multiplier.

The resulting conditional expectation identity does not divide by cash flow
or by its conditional expectation. Equivalence of the probability measures
allows both pricing identities to be used outside a common null set.

## Main results

* `condExp_cashFlow_riskNeutral_eq_subjective`
* `riskNeutral_deterministicCashFlowGrowth`

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027]
## Tags

discounted cash flow, conditional expectation, firm valuation, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter

namespace MathFin.DCF

variable {Ω : Type*} [m : MeasurableSpace Ω]
  {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {F : Filtration ℕ m} {CF V : Process Ω} {A r k g : ℕ → ℝ} {t : ℕ}

/-- The conditional expected total payoff equals the conditional expected cash
flow multiplied by one plus the deterministic next-date value multiplier. -/
private theorem condExp_payoff_of_proportional_value
    {M : Measure Ω} (hV : V (t+1) =ᵐ[M] A (t+1) • CF (t+1)) :
    M[CF (t+1) + V (t+1) | F t] =ᵐ[M]
      (1+A (t+1)) • M[CF (t+1) | F t] := by
  have he : CF (t+1) + V (t+1) =ᵐ[M] (1+A (t+1)) • CF (t+1) := by
    filter_upwards [hV] with ω hv
    change V (t+1) ω = A (t+1) * CF (t+1) ω at hv
    change CF (t+1) ω + V (t+1) ω = (1+A (t+1)) * CF (t+1) ω
    rw [hv]
    ring
  exact (condExp_congr_ae (m := F t) he).trans (condExp_smul _ _ _)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- Comparison of conditional cash-flow expectations under the two measures.
Only the next-date proportionality of firm value is needed. The pricing
equations concern the same current value; the next payoff multiplier and
subjective gross return must be nonzero. No division by a random cash flow
or by its conditional expectation is made. -/
theorem condExp_cashFlow_riskNeutral_eq_subjective
    (hequiv : IsEquivProbMeasure P Q)
    (hV : V (t+1) =ᵐ[P] A (t+1) • CF (t+1))
    (hA : 1+A (t+1) ≠ 0) (hk : 1+k t ≠ 0)
    (hp : (1+k t) • V t =ᵐ[P] P[CF (t+1) + V (t+1) | F t])
    (hq : (1+r t) • V t =ᵐ[Q] Q[CF (t+1) + V (t+1) | F t]) :
    Q[CF (t+1) | F t] =ᵐ[Q]
      ((1+r t)/(1+k t)) • P[CF (t+1) | F t] := by
  have hp' := hp.trans (condExp_payoff_of_proportional_value (F := F) hV)
  have hq' := hq.trans (condExp_payoff_of_proportional_value (F := F) (hequiv.ac.ae_le hV))
  filter_upwards [hequiv.ac.ae_le hp', hq'] with ω hp' hq'
  change (1+k t) * V t ω = (1+A (t+1)) * (P[CF (t+1) | F t]) ω at hp'
  change (1+r t) * V t ω = (1+A (t+1)) * (Q[CF (t+1) | F t]) ω at hq'
  change (Q[CF (t+1) | F t]) ω =
    ((1+r t)/(1+k t)) * (P[CF (t+1) | F t]) ω
  have hv : V t ω = (1+A (t+1)) * (P[CF (t+1) | F t]) ω / (1+k t) :=
    (eq_div_iff hk).2 (by rw [mul_comm]; exact hp')
  have hc : (Q[CF (t+1) | F t]) ω = (1+r t) * V t ω / (1+A (t+1)) :=
    (eq_div_iff hA).2 (by rw [mul_comm]; exact hq'.symm)
  rw [hc, hv]
  field_simp [hk, hA] <;> ring

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- Deterministic subjective growth implies deterministic risk-neutral growth,
provided next-date value is proportional to cash flow and both one-period
pricing identities hold. -/
theorem riskNeutral_deterministicCashFlowGrowth {T : ℕ}
    (hequiv : IsEquivProbMeasure P Q)
    (hg : DeterministicCashFlowGrowth P F CF g T)
    (hV : ∀ i < T, V (i+1) =ᵐ[P] A (i+1) • CF (i+1))
    (hA : ∀ i < T, 1+A (i+1) ≠ 0)
    (hk : ∀ i < T, 1+k i ≠ 0)
    (hp : ∀ i < T, (1+k i) • V i =ᵐ[P] P[CF (i+1) + V (i+1) | F i])
    (hq : ∀ i < T, (1+r i) • V i =ᵐ[Q] Q[CF (i+1) + V (i+1) | F i]) :
    DeterministicCashFlowGrowth Q F CF
      (fun i => (1+r i)*(1+g i)/(1+k i)-1) T := by
  intro i hi
  have hc := condExp_cashFlow_riskNeutral_eq_subjective hequiv
    (hV i hi) (hA i hi) (hk i hi) (hp i hi) (hq i hi)
  filter_upwards [hc, hequiv.ac.ae_le (hg i hi)] with ω hc hg'
  change (Q[CF (i+1) | F i]) ω =
    ((1+r i)/(1+k i)) * (P[CF (i+1) | F i]) ω at hc
  change (P[CF (i+1) | F i]) ω = (1+g i) * CF i ω at hg'
  change (Q[CF (i+1) | F i]) ω =
    (1+((1+r i)*(1+g i)/(1+k i)-1)) * CF i ω
  rw [hc, hg']
  ring

end MathFin.DCF
