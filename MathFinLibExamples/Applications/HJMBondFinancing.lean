/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Financing a one-year HJM bond

The illustrative initial forward curve rises from 3% toward 4% over the first year.
The zero-volatility Ho–Lee model preserves this curve over time. Buying one bond
and borrowing its initial price from the money market produces a self-financing
portfolio. Its maturity payment pays off the borrowing. The Brownian driver is the
library's canonical path-space Brownian motion and the model sets its volatility to zero.

## Main results

* `oneYearBondLoan_repaid`

## References

* [D. Heath et al., *Bond pricing and the term structure of interest rates*][HeathJarrowMorton1992]

## Tags

HJM, Ho–Lee model, zero-coupon bond, self-financing strategy, MSC 91G30, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathFinLib MathFinLib.HJM MathFinLib.ContinuousMarket
open scoped NNReal

namespace MathFinLib.Examples.HJMBondFinancing

/-- The illustrative time-zero forward curve. -/
noncomputable def initialCurve (u : ℝ≥0) : ℝ := 0.03 + 0.01 * u

/-- The sample curve is continuous over all maturities. -/
theorem continuous_initialCurve : Continuous initialCurve := by
  unfold initialCurve
  fun_prop

local notation "hBrownian" => isBrownianReal_brownian.toIsPreBrownianReal

/-- At maturity the unit redemption of the bond pays off the loan in the same account.
The trade is self-financing with no extra capital across the year. -/
theorem oneYearBondLoan_repaid :
    let J := hoLee hBrownian measurable_brownian continuous_brownian 1 0
      initialCurve continuous_initialCurve
    let p := ∫ ω, J.discount 1 ω ∂gaussianLimit
    let M := hoLeeZeroVolMarket hBrownian measurable_brownian continuous_brownian 1
      initialCurve continuous_initialCurve
    letI : IsProbabilityMeasure M.P := inferInstanceAs (IsProbabilityMeasure gaussianLimit)
    IsSelfFinancing (hoLeeZeroVolItoMarket hBrownian measurable_brownian continuous_brownian 1
      initialCurve continuous_initialCurve) (fun _ _ ↦ 1) (fun _ _ ↦ -p) ∧
      ∀ ω, p * J.bankAccount 1 ω = 1 := by
  intro J p M
  obtain ⟨hF, hZ⟩ := hoLee_zeroVol_bond_financed hBrownian measurable_brownian continuous_brownian 1
    initialCurve continuous_initialCurve
  refine ⟨hF, fun ω ↦ ?_⟩
  have h := hZ ω 1 le_rfl
  change 1 * J.bond 1 1 ω + (-p) * J.bankAccount 1 ω = 0 at h
  rw [J.bond_self] at h
  linarith

end MathFinLib.Examples.HJMBondFinancing
