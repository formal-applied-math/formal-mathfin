/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Credit.MertonMarket
public import MathFinLib.Models.ModelFree.PriceBounds

/-!
# Merton's credit spread

In Merton's structural model (`MathFinLib.Models.Credit.MertonMarket`) the creditors of a firm of
assets `V₀`, volatility `σ`, with zero-coupon debt of face `F` due at `T`, hold
`min (V_T, F) = F − (F − V_T)⁺`: the face value less a put on the assets. Its price is the debt
value `D = F e^{−rT} Φ(d₂) + V₀ Φ(−d₁)`, and the continuously compounded yield of the debt in
excess of the rate `r` is the credit spread `s(T) = −(1/T) log (D / (F e^{−rT}))`: the log of the
ratio of the risk-free value to the risky one, per unit of time.

The debt value is the price of `defaultableZCB` under the pricing measure of the Black–Scholes
market of the firm (`price_defaultableZCB_eq_mertonDebtValue`), so the spread is read off the
market's price of the bond. It is `Φ(d₂) + (V₀ e^{rT} / F) Φ(−d₁)` inside the log
(`mertonCreditSpread_eq`), and nonnegative (`mertonCreditSpread_nonneg`): the risky debt yields at
least the risk-free rate, because it is the riskless value less the put `bsPutFormula`.

Default is the event at the maturity `T` only; first-passage (Black–Cox) default is not covered.

## Main definitions

* `MathFinLib.mertonDebtValue`: `F e^{−rT} Φ(d₂) + V₀ Φ(−d₁)`.
* `MathFinLib.mertonCreditSpread`: `−(1/T) log (D / (F e^{−rT}))`.

## Main results

* `MathFinLib.mertonDebtValue_eq_sub_bsPutFormula`: the debt is the riskless value less the
Black–Scholes put.
* `MathFinLib.Contracts.Merton.price_defaultableZCB_eq_mertonDebtValue`: the market price of
  `defaultableZCB` is `mertonDebtValue`.
* `MathFinLib.mertonCreditSpread_eq`: the closed form
  `−(1/T) log (Φ(d₂) + (V₀ e^{rT} / F) Φ(−d₁))`.
* `MathFinLib.mertonCreditSpread_nonneg`: `0 ≤ s(T)`.

## References

* [R. C. Merton, *On the pricing of corporate debt: the risk structure of interest
  rates*][Merton1974]
* [D. Lando, *Credit Risk Modeling*][Lando2004], Section 2.2

## Tags

Merton model, structural credit model, credit spread, defaultable bond, Black–Scholes put,
MSC 91G40, MSC 91G20, JEL G12, JEL G33
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
open MathFinLib.Contracts

namespace MathFinLib

/-- **The Merton debt value** `D = F e^{−rT} Φ(d₂) + V₀ Φ(−d₁)` of zero-coupon debt of face `F`
due at `T` on a firm of assets `V₀` and volatility `σ`, at the rate `r`, with the Black–Scholes
`d₁, d₂` of the assets against the face value. -/
noncomputable def mertonDebtValue (V₀ F r σ T : ℝ) : ℝ :=
  F * exp (-r * T) * Phi (bsd2 V₀ F r σ T) + V₀ * Phi (-bsd1 V₀ F r σ T)

/-- **The Merton credit spread** `s(T) = −(1/T) log (D / (F e^{−rT}))`: the continuously
compounded yield of the debt in excess of `r`, the log of the ratio of the riskless value
`F e^{−rT}` to the debt value, per unit of time. -/
noncomputable def mertonCreditSpread (V₀ F r σ T : ℝ) : ℝ :=
  -(1 / T) * log (mertonDebtValue V₀ F r σ T / (F * exp (-r * T)))

/-- **Debt is the riskless value less a put**: `D = F e^{−rT} − P`, with `P = bsPutFormula` the
Black–Scholes put on the firm's assets struck at the face value. -/
theorem mertonDebtValue_eq_sub_bsPutFormula (V₀ F r σ T : ℝ) :
    mertonDebtValue V₀ F r σ T = F * exp (-r * T) - bsPutFormula F r σ V₀ T := by
  simp only [mertonDebtValue, bsPutFormula, neg_mul]
  linear_combination (F * exp (-(r * T))) * Phi_add_Phi_neg (bsd2 V₀ F r σ T)

/-- **Debt is the firm less the equity**: `D = V₀ − C`, with `C = bsCallFormula` the Black–Scholes
call on
the firm's assets struck at the face value (the balance-sheet identity). -/
theorem mertonDebtValue_eq_sub_bsCallFormula (V₀ F r σ T : ℝ) :
    mertonDebtValue V₀ F r σ T = V₀ - bsCallFormula F r σ V₀ T := by
  simp only [mertonDebtValue, bsCallFormula, neg_mul, Phi_neg]
  ring

/-- The debt value is positive. -/
theorem mertonDebtValue_pos {V₀ F : ℝ} (hV₀ : 0 < V₀) (hF : 0 < F) (r σ T : ℝ) :
    0 < mertonDebtValue V₀ F r σ T := by
  unfold mertonDebtValue
  positivity

/-- The debt is worth at most the riskless value `F e^{−rT}`: the put is nonnegative. -/
theorem mertonDebtValue_le {V₀ F : ℝ} (hV₀ : 0 < V₀) (hF : 0 < F) {σ T : ℝ} (hσ : 0 < σ)
    (hT : 0 < T) (r : ℝ) : mertonDebtValue V₀ F r σ T ≤ F * exp (-r * T) := by
  rw [mertonDebtValue_eq_sub_bsPutFormula]
  linarith [bsPutFormula_nonneg_of_pos (r := r) hV₀ hF hσ hT]

/-- **The Merton credit spread, in closed form**:
`s(T) = −(1/T) log (Φ(d₂) + (V₀ e^{rT} / F) Φ(−d₁))`. -/
theorem mertonCreditSpread_eq {V₀ F : ℝ} (hF : 0 < F) (r σ T : ℝ) :
    mertonCreditSpread V₀ F r σ T
      = -(1 / T) * log (Phi (bsd2 V₀ F r σ T) + V₀ * exp (r * T) / F * Phi (-bsd1 V₀ F r σ T)) := by
  unfold mertonCreditSpread mertonDebtValue
  congr 2
  rw [neg_mul, exp_neg]
  have := exp_pos (r * T)
  field_simp

/-- **The risky debt yields at least the risk-free rate**: `0 ≤ s(T)`. -/
theorem mertonCreditSpread_nonneg {V₀ F : ℝ} (hV₀ : 0 < V₀) (hF : 0 < F) {σ T : ℝ} (hσ : 0 < σ)
    (hT : 0 < T) (r : ℝ) : 0 ≤ mertonCreditSpread V₀ F r σ T := by
  have hB : 0 < F * exp (-r * T) := by positivity
  refine mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (by positivity)) (log_nonpos ?_ ?_)
  · exact (div_pos (mertonDebtValue_pos hV₀ hF r σ T) hB).le
  · exact (div_le_one hB).2 (mertonDebtValue_le hV₀ hF hσ hT r)

namespace Contracts.Merton

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))

include hW in
/-- **The market price of the defaultable bond is the Merton debt value**: in the Black–Scholes
market of the firm, under the Girsanov pricing measure of the constant market price of risk, the
defaultable zero-coupon bond of face `F` due at `T` is worth `mertonDebtValue V₀ F r σ T`. -/
theorem price_defaultableZCB_eq_mertonDebtValue {V₀ F m r σ : ℝ} {T H : ℝ≥0} (hTH : T ≤ H)
    (hV₀ : 0 < V₀) (hF : 0 < F) (hσ : 0 < σ) (hT : 0 < (T : ℝ)) :
    (BlackScholes.market μ hWmeas V₀ m r σ).price
        (BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (defaultableZCB F T)
      = mertonDebtValue V₀ F r σ T := by
  rw [price_defaultableZCB_constGirsanovMeasure hW hWmeas hTH hV₀ hF hσ hT,
    mertonDebtValue_eq_sub_bsCallFormula]
  simp only [bsCallFormula, neg_mul]

include hW in
/-- **The credit spread of the market's defaultable bond**: with `D` the market price of
`defaultableZCB F T` and `F e^{−rT}` the riskless value, the spread of the bond,
`−(1/T) log (D / (F e^{−rT}))`, is the closed form `mertonCreditSpread`,
`−(1/T) log (Φ(d₂) + (V₀ e^{rT} / F) Φ(−d₁))`, and is nonnegative. -/
theorem creditSpread_defaultableZCB {V₀ F m r σ : ℝ} {T H : ℝ≥0} (hTH : T ≤ H)
    (hV₀ : 0 < V₀) (hF : 0 < F) (hσ : 0 < σ) (hT : 0 < (T : ℝ)) :
    -(1 / (T : ℝ)) * log ((BlackScholes.market μ hWmeas V₀ m r σ).price
        (BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (defaultableZCB F T)
          / (F * exp (-r * T)))
      = -(1 / (T : ℝ)) * log (Phi (bsd2 V₀ F r σ T)
          + V₀ * exp (r * T) / F * Phi (-bsd1 V₀ F r σ T)) ∧
    0 ≤ -(1 / (T : ℝ)) * log ((BlackScholes.market μ hWmeas V₀ m r σ).price
        (BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (defaultableZCB F T)
          / (F * exp (-r * T))) := by
  rw [price_defaultableZCB_eq_mertonDebtValue hW hWmeas hTH hV₀ hF hσ hT]
  exact ⟨mertonCreditSpread_eq hF r σ T, mertonCreditSpread_nonneg hV₀ hF hσ hT r⟩

end Contracts.Merton

end MathFinLib
