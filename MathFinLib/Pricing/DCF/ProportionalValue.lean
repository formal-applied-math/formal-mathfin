/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.MartingaleCashFlows
public import MathFinLib.Pricing.DCF.MarketValue
public import Mathlib.Tactic.Ring

/-!
# Firm value proportional to current cash flow

With deterministic conditional cash-flow growth and deterministic costs of capital,
the finite-horizon DCF formula reduces to the current cash flow times a deterministic
multiplier. The terminal ex-payment firm value must vanish. No infinite-horizon
transversality or cash-flow positivity is required.

## Main definitions

* `cashFlowValueMultiplier`

## Main results

* `condExp_payoff_of_deterministic_ratio`: a deterministic next-date ratio factors out of the
  expected payoff.
* `valuation_proportional_to_cashFlow`

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027]
## Tags

discounted cash flow, conditional expectation, firm valuation, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter

namespace MathFinLib.DCF

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration ℕ m}
  {CF V : ℕ → Ω → ℝ} {g k : ℕ → ℝ} {T t : ℕ}

/-- The sum of cumulative growth factors divided by cumulative gross returns.
It depends on the date and horizon but not on the state of the world. -/
noncomputable def cashFlowValueMultiplier (g k : ℕ → ℝ) (t T : ℕ) : ℝ :=
  ∑ s ∈ Finset.Ioc t T, discountDenom g t s / discountDenom k t s

omit [IsProbabilityMeasure P] in
/-- A deterministic next-period price-dividend ratio factors out of the conditional expectation
of the combined payment and ex-dividend value. -/
theorem condExp_payoff_of_deterministic_ratio {M : Measure Ω} {B : ℝ}
    (h : V (t + 1) =ᵐ[M] B • CF (t + 1)) :
    M[CF (t + 1) + V (t + 1) | F t] =ᵐ[M] (1 + B) • M[CF (t + 1) | F t] := by
  have he : CF (t + 1) + V (t + 1) =ᵐ[M] (1 + B) • CF (t + 1) := by
    filter_upwards [h] with ω hω
    rw [Pi.add_apply, hω, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, add_mul,
      one_mul]
  exact (condExp_congr_ae (m := F t) he).trans (condExp_smul _ _ _)

/-- Finite-horizon value is the current cash flow times a deterministic multiplier.
The assumption on growth is required only before the terminal date. Integrability
of the date-zero cash flow is included separately since it is not a future payment
in the existing valuation inputs. -/
theorem valuation_proportional_to_cashFlow
    (h : ValuationInputs P F CF V k T)
    (hCF : ∀ i ≤ T, Integrable (CF i) P)
    (hknown : Measurable[F t] (CF t))
    (hg : DeterministicCashFlowGrowth P F CF g T)
    (hterminal : V T =ᵐ[P] 0) (ht : t ≤ T) :
    V t =ᵐ[P] cashFlowValueMultiplier g k t T • CF t := by
  have hcond : ∀ᵐ ω ∂P, ∀ s : ℕ, t ≤ s → s ≤ T →
      (P[CF s | F t]) ω = discountDenom g t s * CF t ω := by
    rw [ae_all_iff]
    intro s
    by_cases hts : t ≤ s
    · by_cases hsT : s ≤ T
      · filter_upwards [condExp_cashFlow_of_growth hCF hknown hg hts hsT] with ω hw _ _
        exact hw
      · exact ae_of_all _ fun _ _ hs => (hsT hs).elim
    · exact ae_of_all _ fun _ hs _ => (hts hs).elim
  filter_upwards [valuation_under_subjective_measure h hterminal ht, hcond] with ω hv hc
  change V t ω = cashFlowValueMultiplier g k t T * CF t ω
  rw [hv, cashFlowValueMultiplier, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [hc s (Finset.mem_Ioc.mp hs).1.le (Finset.mem_Ioc.mp hs).2]
  ring

end MathFinLib.DCF
