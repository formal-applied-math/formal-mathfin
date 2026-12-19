/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Markets.DeFi.LiquidationAsStructuralDefault
public import MathFinLib.Models.Credit.BlackCox

/-!
# Liquidation before maturity is Black–Cox first-passage default

`LiquidationAsStructuralDefault.lean` reads liquidation at the horizon `T` as Merton default. A
protocol liquidates at the *first* time the collateral value is below the threshold, not at `T`.
For lognormal collateral `C_s = C_0 exp((m − σ²/2)s + σ B_s)` (`pathAssets`) and a fixed debt, the
position is liquidated before `T` exactly when `C` goes below the constant barrier `K`
(`K = LR · D` for a Dai vault, `K = (B + F)/LT` for an Aave single-asset position), and the
probability of that event is the Black–Cox first-passage default probability
`blackCoxPD C_0 K m σ T = kmvPD C_0 K m σ T + barrierReflection C_0 K μ · Φ(d₂′)`
(`Models/Credit/BlackCox.lean`): the terminal Merton default probability of the previous file,
plus the reflection term.

## Main results

* `prob_exists_isLiquidatable_eq_blackCoxPD`: the probability that a Dai vault is liquidatable at
  some time before `T`.
* `prob_exists_healthFactorV1_lt_one_eq_blackCoxPD`: the probability that an Aave single-asset
  health factor falls below `1` at some time before `T`.

## Scope

One collateral asset, a fixed debt, and a position that starts solvent (`K < C₀`). A debt
accruing at a constant continuous rate `γ` is the exponential barrier `K e^{γ s}` of
`prob_exists_pathAssets_lt_eq_blackCoxPD`; the corollaries here take `γ = 0`. The multi-asset
health factor is not covered.

## References

* [Aave, *Aave Protocol V2 whitepaper*][Aave2020], §5
* [F. Black and J. C. Cox, *Valuing corporate securities: some effects of bond indenture
  provisions*][BlackCox1976]

## Tags

DeFi lending, liquidation, health factor, first-passage default, Black–Cox model, running minimum,
MSC 91G40, MSC 91G80, JEL G33
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open Contracts.BlackScholes

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- **Probability that a Dai vault is liquidatable before the horizon.** For collateral
`pathAssets C₀ m σ B` driven by a Brownian motion `B`, a fixed debt `D > 0`, a liquidation ratio
`LR > 0` and a vault that starts solvent (`LR · D < C₀`), the probability that `collateral / debt
< LR` at some time `s ≤ T` is the Black–Cox first-passage default probability with barrier
`LR · D`. -/
theorem prob_exists_isLiquidatable_eq_blackCoxPD (hB : IsBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) {C_0 D LR m σ : ℝ} {T : ℝ≥0} (hT : T ≠ 0) (hσ : 0 < σ)
    (hD : 0 < D) (hLR : 0 < LR) (hC : LR * D < C_0) :
    (μ {ω | ∃ s : ℝ≥0, s ≤ T ∧ DeFi.Dai.isLiquidatable (pathAssets C_0 m σ B () s ω) D LR}).toReal
      = blackCoxPD C_0 (LR * D) m σ T := by
  have h := prob_exists_pathAssets_lt_eq_blackCoxPD hB hBmeas (m := m) (γ := 0) hT hσ
    (mul_pos hLR hD) hC
  simp only [zero_mul, Real.exp_zero, mul_one, sub_zero] at h
  simp_rw [DeFi.Dai.isLiquidatable_iff_mul hD]
  exact h

/-- **Probability that an Aave health factor falls below `1` before the horizon.** For collateral
`pathAssets C₀ m σ B`, liquidation threshold `LT > 0`, total debt `B + F > 0` and a position that
starts healthy (`(B + F)/LT < C₀`), the probability that `healthFactorV1 < 1` at some time `s ≤ T`
is the Black–Cox first-passage default probability with barrier `(B + F)/LT`. -/
theorem prob_exists_healthFactorV1_lt_one_eq_blackCoxPD (hB : IsBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) {C_0 LT b F m σ : ℝ} {T : ℝ≥0} (hT : T ≠ 0) (hσ : 0 < σ)
    (hdebt : 0 < b + F) (hLT : 0 < LT) (hC : (b + F) / LT < C_0) :
    (μ {ω | ∃ s : ℝ≥0, s ≤ T ∧
        DeFi.Aave.healthFactorV1 (pathAssets C_0 m σ B () s ω) LT b F < 1}).toReal
      = blackCoxPD C_0 ((b + F) / LT) m σ T := by
  have h := prob_exists_pathAssets_lt_eq_blackCoxPD hB hBmeas (m := m) (γ := 0) hT hσ
    (div_pos hdebt hLT) hC
  simp only [zero_mul, Real.exp_zero, mul_one, sub_zero] at h
  simp_rw [DeFi.Aave.healthFactorV1_lt_one_iff hdebt, ← lt_div_iff₀ hLT]
  exact h

end MathFinLib
