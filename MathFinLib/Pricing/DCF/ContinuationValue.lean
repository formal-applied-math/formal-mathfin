/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.CostOfCapital
public import MathFinLib.Pricing.DCF.DiscountFactors

/-!
# DCF valuation with continuation value

Iterating the one-period equation via conditional expectation yields the finite-horizon identity.

## Main definitions

* None.

## Main results

* `conditionedOnePeriod`, `valuationWithContinuation`

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027],
  §§1.4.2–1.4.3

## Tags

discounted cash flow, firm valuation, cost of capital, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter

namespace MathFinLib.DCF

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℕ m} {CF V : ℕ → Ω → ℝ} {k : ℕ → ℝ} {T t u : ℕ}

/-- Condition a one-period valuation at an earlier date, removing the intermediate
information and separating the next cash flow from the next firm value. -/
theorem conditionedOnePeriod (htu : t ≤ u)
    (hstep : (1 + k u) • V u =ᵐ[P] P[CF (u + 1) + V (u + 1) | F u])
    (hCF : Integrable (CF (u + 1)) P) (hV : Integrable (V (u + 1)) P)
    (hgross : 1 + k u ≠ 0) :
    P[V u | F t] =ᵐ[P] fun ω =>
       ((P[CF (u + 1) | F t]) ω + (P[V (u + 1) | F t]) ω) / (1 + k u) := by
  apply (grossValue_iff_discountedValue hgross).mp
  calc
    (1 + k u) • P[V u | F t] =ᵐ[P] P[(1 + k u) • V u | F t] :=
       (condExp_smul (1 + k u) (V u) (F t)).symm
    _ =ᵐ[P] P[P[CF (u + 1) + V (u + 1) | F u] | F t] := condExp_congr_ae hstep
    _ =ᵐ[P] P[CF (u + 1) + V (u + 1) | F t] := condExp_condExp_of_le (F.mono htu) (F.le u)
    _ =ᵐ[P] P[CF (u + 1) | F t] + P[V (u + 1) | F t] := condExp_add hCF hV (F t)

/-- Value through an arbitrary cutoff, including the discounted continuation.
The input recursion is the multiplicative form of the one-period valuation equation. -/
theorem valuationWithContinuation
    (hCF : ∀ i < T, Integrable (CF (i + 1)) P)
    (hV : ∀ i ≤ T, Integrable (V i) P) (hknown : Measurable[F t] (V t))
    (hgross : ∀ i < T, 1 + k i ≠ 0)
    (hstep : ∀ i < T, (1 + k i) • V i =ᵐ[P] P[CF (i + 1) + V (i + 1) | F i])
    (htu : t ≤ u) (huT : u ≤ T) :
    V t =ᵐ[P] fun ω =>
      (∑ s ∈ Finset.Ioc t u, (P[CF s | F t]) ω / discountDenom k t s) +
         (P[V u | F t]) ω / discountDenom k t u := by
  induction u, htu using Nat.le_induction with
  | base =>
    rw [condExp_of_stronglyMeasurable (F.le t) hknown.stronglyMeasurable (hV t huT)]
    simp
  | succ u htu ih =>
    have hu : u < T := huT
    have hnext := conditionedOnePeriod htu (hstep u hu) (hCF u hu) (hV (u + 1) huT) (hgross u hu)
    filter_upwards [ih hu.le, hnext] with ω hprev hpay
    rw [Finset.sum_Ioc_succ_top htu, hprev, hpay, discountDenom_succ k htu]
    rw [div_div, mul_comm (1 + k u), add_div, add_assoc]

end MathFinLib.DCF
