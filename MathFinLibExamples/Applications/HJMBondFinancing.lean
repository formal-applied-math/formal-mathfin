/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Financing a one-year HJM bond

The illustrative initial forward curve rises from 3% toward 4% over the first year. One bond
maturing in a year is bought with money borrowed from the bank account, in the Ho–Lee case of the
Heath–Jarrow–Morton model. The position needs no further capital: it is self-financing.

With zero volatility the bank account grows by `exp 0.035` over the year, the loan of
`exp (-0.035)` costs interest at the rate `exp 0.035 - 1` per unit borrowed, and the bond's
redemption repays it exactly. With volatility `0.01` the value of the position before maturity is
random: discounted, it has mean zero and standard deviation
`exp (-0.035) * sqrt (exp (0.01² / 3) - 1)` at the one-year date. The driver is the library's
canonical Brownian motion and expectations are under the model's measure.

## Main results

* `bankAccount_one_year`, `oneYearBondLoan_repaid`: zero volatility.
* `oneYearBondLoan_stochastic`: volatility `0.01`.

## References

* [Heath–Jarrow–Morton, *Bond pricing and the term structure*][HeathJarrowMorton1992]
* [T. Ho and S.-B. Lee, *Term structure movements and pricing interest rate contingent
  claims*][HoLee1986]

## Tags

HJM, Ho–Lee model, zero-coupon bond, self-financing strategy, MSC 91G30, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathFinLib MathFinLib.HJM MathFinLib.ContinuousMarket MathFinLib.ItoIntegralL2
open scoped NNReal

namespace MathFinLib.Examples.HJMBondFinancing

/-- The illustrative time-zero forward curve. -/
noncomputable def initialCurve (u : ℝ≥0) : ℝ := 0.03 + 0.01 * u

/-- The sample curve is continuous over all maturities. -/
theorem continuous_initialCurve : Continuous initialCurve := by
  unfold initialCurve
  fun_prop

/-- The forward rates of the first year add up to `0.035`. -/
theorem integral_initialCurve :
    ∫ u in Ioc (0 : ℝ≥0) 1, initialCurve u ∂timeMeasure = 0.035 := by
  have h := setIntegral_timeMeasure_Ioc_eq_intervalIntegral (zero_le (a := (1 : ℝ≥0)))
    fun x ↦ 0.03 + 0.01 * x
  rw [NNReal.coe_zero, NNReal.coe_one] at h
  refine h.trans ?_
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_id.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  norm_num

local notation "hBrownian" => isBrownianReal_brownian.toIsPreBrownianReal

/-- The Ho–Lee model on the sample curve, over one year, with volatility `σ`. -/
noncomputable abbrev model (σ : ℝ) :=
  hoLee hBrownian measurable_brownian continuous_brownian 1 σ initialCurve
    continuous_initialCurve

/-- **Without volatility the bank account grows by `exp 0.035` in a year**: the integral of the
model's short rate. -/
theorem bankAccount_one_year (ω : ℝ≥0 → ℝ) : (model 0).bankAccount 1 ω = Real.exp 0.035 := by
  have h (s : ℝ≥0) : (model 0).shortRate s ω = initialCurve s := by
    simp [HJMModel.shortRate, hoLee, hoLeeFwd]
  simp only [HJMModel.bankAccount, HJMModel.integratedRate, h, integral_initialCurve]

/-- **The zero-volatility loan is repaid by the bond.** Buying the one-year bond with
`exp (-0.035)` borrowed from the account is self-financing, its discounted value has no variance,
and at maturity the unit redemption equals the debt. -/
theorem oneYearBondLoan_repaid :
    let h := hoLee_isRegular hBrownian measurable_brownian continuous_brownian 1 0 initialCurve
      continuous_initialCurve
    let M := h.bondMarket 1
    let p := Real.exp (-0.035)
    letI : IsProbabilityMeasure M.P := inferInstanceAs (IsProbabilityMeasure gaussianLimit)
    IsSelfFinancing (h.bondItoMarket le_rfl (hoLee_memLp_bondVol hBrownian measurable_brownian
        continuous_brownian 1 0 initialCurve continuous_initialCurve le_rfl))
      (fun _ _ ↦ 1) (fun _ _ ↦ -p) ∧
    (∀ t ≤ 1, Var[fun ω ↦ portfolioValue M (fun _ _ ↦ 1) (fun _ _ ↦ -p) t ω
      / M.numeraire t ω; gaussianLimit] = 0) ∧
    ∀ ω, p * (model 0).bankAccount 1 ω = (model 0).bond 1 1 ω := by
  intro h M p
  obtain ⟨hF, hm⟩ := hoLee_bond_financed hBrownian measurable_brownian continuous_brownian 1 0
    initialCurve continuous_initialCurve le_rfl
  rw [integral_initialCurve] at hF hm
  refine ⟨hF, fun t ht ↦ (hm t ht).2.trans ?_, fun ω ↦ ?_⟩
  · simp
  · rw [bankAccount_one_year, HJMModel.bond_self, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- **With volatility `0.01` the financed bond is risky before maturity.** The position is
self-financing, and its discounted value at the one-year date has mean zero and standard deviation
`exp (-0.035) * sqrt (exp (0.01² / 3) - 1)`. The model's measure prices the bond market. -/
theorem oneYearBondLoan_stochastic :
    let h := hoLee_isRegular hBrownian measurable_brownian continuous_brownian 1 0.01
      initialCurve continuous_initialCurve
    let M := h.bondMarket 1
    let p := Real.exp (-0.035)
    let G := fun ω ↦ portfolioValue M (fun _ _ ↦ 1) (fun _ _ ↦ -p) 1 ω / M.numeraire 1 ω
    letI : IsProbabilityMeasure M.P := inferInstanceAs (IsProbabilityMeasure gaussianLimit)
    M.IsPricingMeasure 1 gaussianLimit ∧
    IsSelfFinancing (h.bondItoMarket le_rfl (hoLee_memLp_bondVol hBrownian measurable_brownian
        continuous_brownian 1 0.01 initialCurve continuous_initialCurve le_rfl))
      (fun _ _ ↦ 1) (fun _ _ ↦ -p) ∧
    ∫ ω, G ω ∂gaussianLimit = 0 ∧
    Real.sqrt Var[G; gaussianLimit] = p * Real.sqrt (Real.exp (0.01 ^ 2 / 3) - 1) := by
  intro h M p G
  obtain ⟨hF, hm⟩ := hoLee_bond_financed hBrownian measurable_brownian continuous_brownian 1 0.01
    initialCurve continuous_initialCurve le_rfl
  rw [integral_initialCurve] at hF hm
  obtain ⟨h0, hV⟩ := hm 1 le_rfl
  refine ⟨hoLee_isPricingMeasure hBrownian measurable_brownian continuous_brownian 1 0.01
    initialCurve continuous_initialCurve le_rfl, hF, h0, ?_⟩
  have hv : Var[G; gaussianLimit] = p ^ 2 * (Real.exp (0.01 ^ 2 / 3) - 1) := by
    refine hV.trans ?_
    rw [integral_sq_timeToMaturity]
    norm_num [p]
  rw [hv, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

end MathFinLib.Examples.HJMBondFinancing
