/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A barrel of oil priced in reais

Oil costs 80 dollars a barrel and a dollar costs 5 reais, so a barrel costs 400 reais today.
Over one year both move as Bachelier prices: the oil price with a normal volatility of 16
dollars a barrel, the exchange rate with a normal volatility of half a real per dollar, and the
two with correlation `-1/2`, since the real tends to strengthen when oil rises.

What is a barrel expected to cost in reais in a year? Not 400. The covariation of the two prices
is `-1/2 × 16 × 1/2 = -4` reais per barrel per year, and the expected price is 396. The product
of the two prices plus `4 t` is a fair game. The product less today's 400 is not one.

The law is a model law under which the oil price and the exchange rate both have no drift. The
product is the price of a barrel in reais; no claim is made that it is a traded price or that
the law is a pricing law.

## Main definitions

* `oil`, `exchangeRate`

## Main results

* `expected_barrel_in_reais`
* `compensated_barrel_martingale`
* `barrel_not_localMartingale`

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

correlation, covariation, martingale, exchange rate, Bachelier model, MSC 60G44, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.Examples.CorrelatedProductGain

open MeasureTheory ProbabilityTheory MathFinLib.Bachelier MathFinLib.FilteredIto.CommonNoise
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B Z : ℝ≥0 → Ω → ℝ}

/-- The oil price in dollars a barrel, at time `t` in years. -/
def oil (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := 80 + 16 * B t ω

/-- The exchange rate in reais per dollar, correlated `-1/2` with the oil price. -/
noncomputable def exchangeRate (B Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  5 + 1 / 2 * correlatedNoise (-(1 / 2)) B Z t ω

private theorem correlation_bound : |(-(1 / 2) : ℝ)| ≤ 1 := by
  norm_num [abs_le]

/-- In a year a barrel is expected to cost 396 reais, four less than the product of today's
two prices. -/
theorem expected_barrel_in_reais (h : IsBrownianFamily ![B, Z] ℱ μ) :
    ∫ ω, oil B 1 ω * exchangeRate B Z 1 ω ∂μ = 396 := by
  have he := integral_correlatedProduct h 80 5 16 (1 / 2) correlation_bound 1
  norm_num at he
  exact he

/-- Adding the four reais a year that the covariation takes away makes the reais price of a
barrel a fair game. -/
theorem compensated_barrel_martingale (h : IsBrownianFamily ![B, Z] ℱ μ) :
    Martingale (fun t ω ↦ oil B t ω * exchangeRate B Z t ω + 4 * t) ℱ μ := by
  have hM := martingale_correlatedProduct h 80 5 16 (1 / 2) correlation_bound
  have he : (fun (t : ℝ≥0) ω ↦ oil B t ω * exchangeRate B Z t ω + 4 * t) = fun t ω ↦
      (80 + 16 * B t ω) * (5 + 1 / 2 * correlatedNoise (-(1 / 2)) B Z t ω)
        - -(1 / 2) * 16 * (1 / 2) * t := by
    funext t ω
    simp only [oil, exchangeRate]
    ring
  rw [he]
  exact hM

/-- **Ignoring the correlation is an error**: the reais price of a barrel less today's 400,
followed up to one year, has no local martingale version. -/
theorem barrel_not_localMartingale (h : IsBrownianFamily ![B, Z] ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hZc : ∀ ω, Continuous fun t ↦ Z t ω) :
    ¬ ∃ N : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ N ∧ IsLocalMartingale N ℱ μ ∧
      ∀ᵐ ω ∂μ, ∀ t, N t ω = oil B (min t 1) ω * exchangeRate B Z (min t 1) ω - 80 * 5 :=
  not_exists_isLocalMartingale_correlatedProduct h hBc hZc (U := fun _ ↦ 80) (V := fun _ ↦ 5)
    measurable_const measurable_const correlation_bound (by norm_num) zero_lt_one

end MathFinLib.Examples.CorrelatedProductGain
