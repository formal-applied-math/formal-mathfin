/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.DiscountFactors
public import MathFinLib.Pricing.DCF.CostOfCapital
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Cash flows with deterministic conditional growth

The conditional expected next cash flow is the current cash flow multiplied by
a deterministic gross growth rate. Realized growth may be random; no positivity
or independence of cash flows is assumed.

The growth-adjusted cash flow is a martingale if the gross growth rates are nonzero.
The multi-date conditional expectation formula itself does not need nonzero growth.

## Main definitions

* `DeterministicCashFlowGrowth`, `growthAdjustedCashFlow`

## Main results

* `condExp_cashFlow_of_growth`: finite-date conditional expected cash flows.
* `growthAdjustedCashFlow_martingale`: the normalized process is a martingale.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027]
## Tags

discounted cash flow, conditional expectation, firm valuation, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter

namespace MathFinLib.DCF

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration ℕ m} {CF : ℕ → Ω → ℝ} {g : ℕ → ℝ}

/-- Deterministic conditional expected growth through date T. This multiplicative
definition is meaningful even when the current cash flow is zero. -/
def DeterministicCashFlowGrowth (P : Measure Ω) (F : Filtration ℕ m)
    (CF : ℕ → Ω → ℝ) (g : ℕ → ℝ) (T : ℕ) : Prop :=
  ∀ i < T, P[CF (i+1) | F i] =ᵐ[P] (1 + g i) • CF i

/-- Cash flow divided by the cumulative deterministic gross growth from date zero.
The denominator uses the same finite-product convention as discountDenom. -/
noncomputable def growthAdjustedCashFlow (CF : ℕ → Ω → ℝ) (g : ℕ → ℝ) : ℕ → Ω → ℝ :=
  fun i => (discountDenom g 0 i)⁻¹ • CF i

/-- Conditional expected cash flow at an arbitrary later date, derived by the
tower property. Gross growth factors need not be nonzero. -/
theorem condExp_cashFlow_of_growth {T t s : ℕ}
    (hCF : ∀ i ≤ T, Integrable (CF i) P)
    (hknown : Measurable[F t] (CF t))
    (hg : DeterministicCashFlowGrowth P F CF g T)
    (hts : t ≤ s) (hsT : s ≤ T) :
    P[CF s | F t] =ᵐ[P] discountDenom g t s • CF t := by
  induction s, hts using Nat.le_induction with
  | base =>
    rw [condExp_of_stronglyMeasurable (F.le t) hknown.stronglyMeasurable (hCF t hsT)]
    simp
  | succ s hts ih =>
    have hs : s < T := hsT
    have hnext : P[CF (s+1) | F t] =ᵐ[P] (1 + g s) • P[CF s | F t] := calc
      P[CF (s+1) | F t] =ᵐ[P] P[P[CF (s+1) | F s] | F t] :=
        (condExp_condExp_of_le (F.mono hts) (F.le s)).symm
      _ =ᵐ[P] P[(1 + g s) • CF s | F t] := condExp_congr_ae (hg s hs)
      _ =ᵐ[P] (1 + g s) • P[CF s | F t] := condExp_smul _ _ _
    filter_upwards [hnext, ih hs.le] with ω hn hi
    change (P[CF (s+1) | F t]) ω = discountDenom g t (s+1) * CF t ω
    change (P[CF (s+1) | F t]) ω = (1 + g s) * (P[CF s | F t]) ω at hn
    change (P[CF s | F t]) ω = discountDenom g t s * CF t ω at hi
    rw [hn, hi, discountDenom_succ g hts]
    ring

/-- With nonzero gross growth rates, deterministic conditional growth makes the
growth-adjusted cash-flow process a martingale on the natural-number time axis. -/
theorem growthAdjustedCashFlow_martingale
    (hCF : ∀ i, Integrable (CF i) P)
    (hknown : ∀ i, Measurable[F i] (CF i))
    (hg : ∀ i, P[CF (i+1) | F i] =ᵐ[P] (1 + g i) • CF i)
    (hgz : ∀ i, 1 + g i ≠ 0) :
    Martingale (growthAdjustedCashFlow CF g) F P := by
  apply martingale_nat
  · intro i
    exact (hknown i).stronglyMeasurable.const_smul _
  · intro i
    exact (hCF i).const_mul _
  · intro i
    have hD : discountDenom g 0 i ≠ 0 :=
      discountDenom_ne_zero (T := i) (fun j _ => hgz j) le_rfl
    have hsmul := condExp_smul (discountDenom g 0 (i+1))⁻¹ (CF (i+1)) (F i)
      (μ := P)
    filter_upwards [hsmul, hg i] with ω hsm hg'
    change (P[growthAdjustedCashFlow CF g (i+1) | F i]) ω =
      (discountDenom g 0 (i+1))⁻¹ * (P[CF (i+1) | F i]) ω at hsm
    change (P[CF (i+1) | F i]) ω = (1 + g i) * CF i ω at hg'
    change (discountDenom g 0 i)⁻¹ * CF i ω =
      (P[growthAdjustedCashFlow CF g (i+1) | F i]) ω
    rw [hsm, hg', discountDenom_succ g (Nat.zero_le i)]
    field_simp [hD, hgz i]

end MathFinLib.DCF
