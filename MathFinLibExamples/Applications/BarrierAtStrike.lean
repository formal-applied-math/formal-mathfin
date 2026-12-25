/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# A knock-out call with the barrier at the strike

A call struck at `K` is knocked out if the price falls to `K` during the monitoring window. The
underlying has no carry: a stock whose dividend yield equals the interest rate, or a currency with
the same rate at home and abroad.

If the barrier is monitored until expiry, the call is worth `e^{-rT}(S - K)` at every volatility
(`price_wholeLife`). For a spot of 100, a strike and barrier of 90, a rate and yield of 4% and one
year, this is between 9.60 and 9.61 (`quote_wholeLife`). A desk hedges it with a forward struck at
`K`, which is worth nothing when the price is at the barrier.

If the monitoring stops at `t₁ < T`, the stock can end below the strike without a knock-out. The
call is then worth the same amount plus a put with the same strike, barrier and window
(`price_window`). It is worth at least as much as the call monitored until expiry
(`price_wholeLife_le_price_window`), and all of its dependence on the volatility is in that put.

## What the library supplies

* `ExDividendClaim`, `barrierOption`: the contracts on a stock with a dividend yield.
* `price_exDividend_barrierClaim_of_isPricingMeasure`: their price under every pricing measure.
* `value_barrierOption_knockOut_call_sub_put`: put–call parity with a barrier.

## What it does not supply

The monitoring is continuous, and the hedge is described, not proved. With a carry the parity still
holds, but its right side depends on the volatility. The size of the put is not bounded here:
`value_barrierOption_knockOut` gives it in closed form.

## Source

R. Heynen and H. Kat, *Partial barrier options* (1994), for the contract with a window. The numbers
are illustrative.
-/

@[expose] public section

namespace MathFinLib.Examples.BarrierAtStrike

open MathFinLib MathFinLib.Contracts MathFinLib.Contracts.BlackScholes
open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {μ R : Measure Ω}
  [IsProbabilityMeasure μ] {S K m r σ : ℝ} {t₁ T U : ℝ≥0}

/-- The price under `R` of a call or put struck at `K` that is knocked out if the price falls to `K`
during `[0, t₁]`. The stock pays dividends at the rate of interest `r`. -/
noncomputable def price (hW : ∀ t, Measurable (W t)) (R : Measure Ω) (S K m r σ : ℝ)
    (isCall : Bool) (h : t₁ ≤ T) : ℝ :=
  (market μ hW S m r σ).price R
    (ExDividendClaim.mk r (barrierOption .down .knockOut isCall K K h))

/-- **The call with a monitoring window**: the discounted difference of spot and strike, plus the
put with the same strike, barrier and window. -/
theorem price_window (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω)
    (hR : (market μ hW S m r σ).IsPricingMeasure U R) (hK : 0 < K) (hKS : K ≤ S) (hσ : 0 < σ)
    (ht : 0 < t₁) (htT : t₁ ≤ T) (hU : T ≤ U) :
    price (μ := μ) hW R S K m r σ true htT =
      Real.exp (-r * T) * (S - K) + price (μ := μ) hW R S K m r σ false htT := by
  have hS := hK.trans_le hKS
  have ht' : 0 < √(t₁ : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 ht)
  have hsq : √(t₁ : ℝ) ^ 2 = t₁ := Real.sq_sqrt t₁.coe_nonneg
  have := constGirsanovMeasure_isProbabilityMeasure hB hW ((m - r) / σ) U
  have hlog : Real.log (K ^ 2 / S / K) = -Real.log (S / K) := by
    rw [← Real.log_inv]
    congr 1
    field_simp
  have h₁ : bsd2 (K ^ 2 / S) K (0 + σ ^ 2) σ t₁ = -bsd2 S K 0 σ t₁ := by
    simp only [bsd2, bsd1, hlog]
    field_simp
    linear_combination -4 * σ ^ 2 * hsq
  have h₂ : bsd2 (K ^ 2 / S) K 0 σ t₁ = -bsd2 S K (0 + σ ^ 2) σ t₁ := by
    simp only [bsd2, bsd1, hlog]
    field_simp
    linear_combination -4 * σ ^ 2 * hsq
  have e₁ : barrierReflection S K ((0 + σ ^ 2 - σ ^ 2 / 2) / σ ^ 2) = K / S := by
    rw [barrierReflection_eq_rpow _ (div_pos hK hS),
      show 2 * ((0 + σ ^ 2 - σ ^ 2 / 2) / σ ^ 2) = 1 by field_simp; ring, Real.rpow_one]
  have e₂ : barrierReflection S K ((0 - σ ^ 2 / 2) / σ ^ 2) = S / K := by
    rw [barrierReflection_eq_rpow _ (div_pos hK hS),
      show 2 * ((0 - σ ^ 2 / 2) / σ ^ 2) = -1 by field_simp; ring, Real.rpow_neg_one, inv_div]
  rw [← sub_eq_iff_eq_add]
  simp only [price]
  rw [price_exDividend_barrierClaim_of_isPricingMeasure hB hW hWc hS hσ hR r
      (barrierOption .down .knockOut true K K htT) hU,
    price_exDividend_barrierClaim_of_isPricingMeasure hB hW hWc hS hσ hR r
      (barrierOption .down .knockOut false K K htT) hU, sub_self,
    value_barrierOption_knockOut_call_sub_put (isBrownianReal_girsanovDriver
    ⟨hB, .of_forall hWc⟩ hW _ U) (measurable_girsanovDriver hW _ U) .down r hS hK hK hσ
    (BarrierDirection.down_beyond.2 hKS) ht htT, h₁, h₂, e₁, e₂]
  simp only [BarrierDirection.eta_down, one_mul, Phi_neg, zero_sub]
  field_simp
  ring

omit [IsProbabilityMeasure μ] in
/-- The put with the same terms is worthless if the barrier is monitored until expiry: a price that
stays above the strike ends above it. -/
theorem price_put_wholeLife (hW : ∀ t, Measurable (W t)) :
    price (μ := μ) hW R S K m r σ false (le_refl T) = 0 := by
  refine integral_eq_zero_of_ae (.of_forall fun ω ↦ ?_)
  simp only [ExDividendClaim.pathPV_eq, BarrierClaim.pathPV_eq, Pi.zero_apply]
  refine mul_eq_zero_of_right _ (Set.indicator_apply_eq_zero.2 fun h ↦ max_eq_right ?_)
  have hT := not_le.1 fun h' ↦ h ⟨T, le_rfl, BarrierDirection.down_beyond.2 h'⟩
  simpa [exerciseSide, barrierOption, BarrierClaim.onAsset, TerminalClaim.onAsset] using hT.le

/-- **The call monitored until expiry** does not depend on the volatility. -/
theorem price_wholeLife (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω)
    (hR : (market μ hW S m r σ).IsPricingMeasure U R) (hK : 0 < K) (hKS : K ≤ S) (hσ : 0 < σ)
    (hT : 0 < T) (hU : T ≤ U) :
    price (μ := μ) hW R S K m r σ true (le_refl T) = Real.exp (-r * T) * (S - K) := by
  rw [price_window hB hW hWc hR hK hKS hσ hT le_rfl hU, price_put_wholeLife, add_zero]

/-- **A shorter window never makes the call cheaper.** -/
theorem price_wholeLife_le_price_window (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω)
    (hR : (market μ hW S m r σ).IsPricingMeasure U R) (hK : 0 < K) (hKS : K ≤ S) (hσ : 0 < σ)
    (ht : 0 < t₁) (htT : t₁ ≤ T) (hU : T ≤ U) :
    price (μ := μ) hW R S K m r σ true (le_refl T) ≤ price (μ := μ) hW R S K m r σ true htT := by
  rw [price_wholeLife hB hW hWc hR hK hKS hσ (ht.trans_le htT) hU,
    price_window hB hW hWc hR hK hKS hσ ht htT hU]
  refine le_add_of_nonneg_right (integral_nonneg fun ω ↦ ?_)
  simp only [ExDividendClaim.pathPV_eq, BarrierClaim.pathPV_eq, deflator_market]
  exact mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ ↦ le_max_right _ _) _)

/-- **Spot 100, strike and barrier 90, rate and dividend yield 4%, one year**: the call monitored
until expiry costs between 9.60 and 9.61, at every volatility. -/
theorem quote_wholeLife (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω)
    (hR : (market μ hW 100 m (4 / 100) σ).IsPricingMeasure U R) (hσ : 0 < σ) (hU : 1 ≤ U) :
    price (μ := μ) hW R 100 90 m (4 / 100) σ true (le_refl 1) ∈ Set.Ioo 9.60 9.61 := by
  rw [price_wholeLife hB hW hWc hR (by norm_num) (by norm_num) hσ one_pos hU]
  have h₁ := Real.add_one_lt_exp (x := -(4 / 100)) (by norm_num)
  have h₂ := Real.quadratic_le_exp_of_nonneg (x := 4 / 100) (by norm_num)
  have h₃ : Real.exp (-(4 / 100)) * Real.exp (4 / 100) = 1 := by
    rw [← Real.exp_add]
    simp
  simp only [NNReal.coe_one, mul_one]
  constructor <;> nlinarith [Real.exp_pos (-(4 / 100))]

end MathFinLib.Examples.BarrierAtStrike
