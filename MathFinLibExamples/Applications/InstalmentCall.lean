/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# A call paid in two instalments

A client buys a European call struck at `K₂` and expiring at `T₂`, and pays for it in two
instalments. The first is due today. The second, `K₁`, is due at `T₁`, and the client may walk away
instead of paying it. What the client buys today is a call on the call, so the first instalment is
the price of a compound option.

The first instalment plus the discounted second is never less than the price of the call. The excess
of that sum over the price of the call is exactly the price of the
right to sell the call at `T₁` for `K₁` (`first_add_second`). That right is worth at least nothing,
so in discounted terms the client never pays less in instalments than at once
(`call_le_instalments`). The difference is
the price of walking away.

## What the library supplies

* `price_compoundOption_of_isPricingMeasure`, `existsUnique_criticalPrice`: the prices of the call
  and of the put on the call, at one critical price.
* `price_gapCall_of_isPricingMeasure`: the price of the call, which is the gap call with the
  trigger at the strike (`gapCall_self_equiv`).
* `bivariateNormalCDF_flip_snd`: the two bivariate probabilities add up to a univariate one.

## What it does not supply

There are two instalments, not a schedule of several. The client is assumed to pay the second
whenever the call is worth more than `K₁`, and the credit risk of the client is ignored. The strict
inequality is not proved.

## Source

J. C. Hull, *Options, Futures, and Other Derivatives*, 11th ed., §26.7, for the contract. The
instalment reading is illustrative.
-/

@[expose] public section

namespace MathFinLibExamples.InstalmentCall

open MathFinLib MathFinLib.Contracts MathFinLib.Contracts.BlackScholes
open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {μ R : Measure Ω}
  [IsProbabilityMeasure μ] {S K₁ K₂ m r σ : ℝ} {T₁ T₂ U : ℝ≥0}

/-- **The instalments against the price paid at once.** The first instalment plus the discounted
second is the price of the call plus the price of the right to sell it at `T₁` for `K₁`. -/
theorem first_add_second (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω)
    (hR : (market μ hW S m r σ).IsPricingMeasure U R) (q : ℝ) (hS : 0 < S) (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hσ : 0 < σ) (hT₁ : 0 < T₁) (hT : T₁ < T₂) (hU : T₂ ≤ U) :
    (market μ hW S m r σ).price R
          (ExDividendClaim.mk q (compoundOption true true K₁ K₂ r q σ T₁ T₂)) +
        Real.exp (-r * T₁) * K₁ =
      (market μ hW S m r σ).price R (ExDividendClaim.mk q (europeanCall K₂ T₂)) +
        (market μ hW S m r σ).price R
          (ExDividendClaim.mk q (compoundOption false true K₁ K₂ r q σ T₁ T₂)) := by
  obtain ⟨L, ⟨hL, hLK⟩, -⟩ := existsUnique_criticalPrice r q hK₁ hK₂ hσ
    (sub_pos.2 (NNReal.coe_lt_coe.2 hT))
  have hc : (market μ hW S m r σ).price R (ExDividendClaim.mk q (europeanCall K₂ T₂)) =
      (market μ hW S m r σ).price R (ExDividendClaim.mk q (gapCall K₂ K₂ T₂)) := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [ExDividendClaim.pathPV_eq, HasCashflows.pathPV_contract]
    exact (gapCall_self_equiv K₂ T₂ _ _).symm
  have hρ : √((T₁ : ℝ) / T₂) ^ 2 ≤ 1 := by
    rw [Real.sq_sqrt (by positivity)]
    exact div_le_one_of_le₀ (NNReal.coe_le_coe.2 hT.le) T₂.2
  have hN (a b : ℝ) : bivariateNormalCDF a b √((T₁ : ℝ) / T₂) +
      bivariateNormalCDF (-a) b (-√((T₁ : ℝ) / T₂)) = Phi b := by
    rw [bivariateNormalCDF_comm a b hρ, bivariateNormalCDF_comm (-a) b (by rwa [neg_sq]),
      bivariateNormalCDF_flip_snd b a hρ]
  rw [hc, price_gapCall_of_isPricingMeasure hB hW hWc hR K₂ q hS hK₂ hσ (hT₁.trans hT) hU,
    price_compoundOption_of_isPricingMeasure hB hW hWc hR true true hS hK₂ hσ hT₁ hT
      (hT.le.trans hU) hL hLK,
    price_compoundOption_of_isPricingMeasure hB hW hWc hR false true hS hK₂ hσ hT₁ hT
      (hT.le.trans hU) hL hLK]
  simp only [exerciseSide, Bool.cond_true, Bool.cond_false, BarrierDirection.eta_down,
    BarrierDirection.eta_up, one_mul, mul_one, neg_one_mul, Phi_neg]
  linear_combination
    S * Real.exp (-q * T₂) * hN (bsd1 S L (r - q) σ T₁) (bsd1 S K₂ (r - q) σ T₂) -
      K₂ * Real.exp (-r * T₂) * hN (bsd2 S L (r - q) σ T₁) (bsd2 S K₂ (r - q) σ T₂)

/-- **Paying in instalments never costs less**, with the second instalment discounted. -/
theorem call_le_instalments (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω)
    (hR : (market μ hW S m r σ).IsPricingMeasure U R) (q : ℝ) (hS : 0 < S) (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hσ : 0 < σ) (hT₁ : 0 < T₁) (hT : T₁ < T₂) (hU : T₂ ≤ U) :
    (market μ hW S m r σ).price R (ExDividendClaim.mk q (europeanCall K₂ T₂)) ≤
      (market μ hW S m r σ).price R
          (ExDividendClaim.mk q (compoundOption true true K₁ K₂ r q σ T₁ T₂)) +
        Real.exp (-r * T₁) * K₁ := by
  rw [first_add_second hB hW hWc hR q hS hK₁ hK₂ hσ hT₁ hT hU]
  refine le_add_of_nonneg_right (integral_nonneg fun ω ↦ ?_)
  simp only [ExDividendClaim.pathPV_eq, TerminalClaim.pathPV_eq, deflator_market]
  exact mul_nonneg (Real.exp_pos _).le (le_max_right _ _)

end MathFinLibExamples.InstalmentCall
