/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Risk.Credit.VasicekIRB

/-!
# The market-value loss of rating migrations at the horizon

Vasicek's extension of the one-factor loss law from default to market-value losses: a
portfolio of loans with remaining life `T`, marked at a shorter horizon `H ≤ T`, loses
market value when a borrower's asset return falls below its migration trigger. The
systematic factor's value at the horizon explains a fraction `ρ·H/T` of the variance of the
asset return over the remaining life, so the borrower's conditional probability of having
migrated by `T`, given the horizon factor, is the one-factor profile with the correlation
scaled to `ρ·H/T`. The portfolio loss at the horizon therefore behaves like the default-loss
model at the shifted correlation, scaled by `a`, the market-value loss given migration
discounted to the horizon.

The horizon loss is stated here as the large-pool loss `a·p(F)` with `p` the conditional
profile `oneFactorPD π (ρ·H/T)` and `F` the standard normal horizon factor. Two results:

1. **The loss law** (`measureReal_migrationLoss_le`): for `ρ' = ρ·H/T ∈ (0, 1)` and
   `x ∈ (0, a)`,
   `P[a·p(F) ≤ x] = Φ((√(1−ρ')·Φ⁻¹(x/a) − Φ⁻¹(π))/√ρ')`,
   the Vasicek loss-distribution family evaluated at the scaled level `x/a`.
2. **The quantile** (`valueAtRisk_migrationLoss`): the `α`-quantile of the horizon
   migration loss is `a·asrfQuantile π ρ' α` — the IRB worst-case migration rate at the
   shifted correlation, scaled by the loss given migration. At `H = T` (with `a = 1`)
   this is the default-loss quantile of `Risk/Credit/VasicekIRB.lean`.

As in `VasicekIRB.lean`, the quantile holds for every `π` and every `ρ' < 1`, with
Lean's `√ρ' = 0` for `ρ' < 0`; the loss law needs `ρ' ∈ (0, 1)`. The credit reading
has `π ∈ (0, 1)`, `0 ≤ ρ ≤ 1` and `0 < H ≤ T`. The shifted probability `π` and the
scale `a` enter as parameters: the
risk-premium adjustment of the migration trigger and the discount factor of the source's
market-value section are not derived here. Every migrated borrower carries the same loss
`a`: a per-state value schedule over the credit states at `T` is not modelled — one
trigger, one severity. The loss is the large-pool one, deterministic given the factor;
the finite-pool Bernoulli mixture behind it is not modelled.

## Main definitions

* `horizonCorrelation ρ H T`: the asset correlation of the one-factor model read at a
  horizon `H` of loans with remaining life `T`, `ρ·H/T`.

## Main results

* `measureReal_migrationLoss_le`: the law of the horizon migration loss is the Vasicek
  family at the scaled level.
* `valueAtRisk_migrationLoss`: the quantile of the horizon migration loss is
  `a·asrfQuantile` at the horizon correlation.

## References

* [O. Vasicek, *Loan portfolio value*][Vasicek2002], the portfolio market value
  section. Consulted through a secondary source's transcription: the primary text was
  not opened and its printed risk-premium adjustment of the trigger is not transcribed;
  the horizon law is the library's Vasicek loss distribution `measureReal_oneFactorPD_le`
  of `Risk/Credit/VasicekIRB.lean` at the horizon correlation, not a transcription.
* [J.P. Morgan, *CreditMetrics Technical Document*][CreditMetrics1997], ch. 6 (the
  rating-bucket reading of the migration trigger)

## Tags

migration loss, market value loss, rating migration, horizon correlation, credit VaR,
asrf quantile, MSC 91G40, JEL G24, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Filter Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {π ρ H T : ℝ} {x a α : ℝ}

/-! ### The horizon correlation -/

/-- The **horizon correlation** of the one-factor asset-return model: the borrower's
asset return over the remaining life `T` shares a fraction `ρ` of its variance with the
systematic factor, and the factor's value at the horizon `H` explains the fraction `ρ·H/T`.
Junk at `T = 0` (Lean's division); the credit reading has `0 < H ≤ T`. -/
noncomputable def horizonCorrelation (ρ H T : ℝ) : ℝ :=
  ρ * H / T

lemma horizonCorrelation_lt_one (hρ1 : ρ < 1) (hH : 0 ≤ H) (hHT : H ≤ T) (hT : 0 < T) :
    horizonCorrelation ρ H T < 1 := by
  unfold horizonCorrelation
  by_cases hρ : 0 ≤ ρ
  · calc ρ * H / T ≤ ρ * T / T :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hHT hρ) hT.le
    _ = ρ := by field_simp
    _ < 1 := hρ1
  · have hρ' : ρ < 0 := not_le.1 hρ
    have h0 : ρ * H ≤ 0 := by nlinarith
    exact (div_lt_one hT).2 (lt_of_le_of_lt h0 hT)

/-! ### The law of the horizon migration loss -/

omit [IsProbabilityMeasure P] in
/-- **The law of the horizon migration loss**: with the horizon correlation
`ρ' = ρ·H/T ∈ (0, 1)` and level `x ∈ (0, a)`,
`P[a·p(F) ≤ x] = Φ((√(1−ρ')·Φ⁻¹(x/a) − Φ⁻¹(π))/√ρ')`: the library's Vasicek loss
distribution `measureReal_oneFactorPD_le` at the correlation `ρ'` and the scaled level
`x/a`. -/
theorem measureReal_migrationLoss_le {F : Ω → ℝ} (hF : HasLaw F (gaussianReal 0 1) P)
    (hρ' : horizonCorrelation ρ H T ∈ Ioo 0 1) (hx : x ∈ Ioo 0 a) :
    P.real {ω | a * oneFactorPD π (horizonCorrelation ρ H T) (F ω) ≤ x} =
      Phi ((√(1 - horizonCorrelation ρ H T) * PhiInv (x / a) - PhiInv π)
        / √(horizonCorrelation ρ H T)) := by
  have ha : 0 < a := hx.1.trans hx.2
  have hscaled : {ω | a * oneFactorPD π (horizonCorrelation ρ H T) (F ω) ≤ x} =
      {ω | oneFactorPD π (horizonCorrelation ρ H T) (F ω) ≤ x / a} := by
    ext ω
    simp only [mem_ofPred_eq]
    constructor
    · intro h
      exact (le_div_iff₀ ha).2 (by rw [mul_comm]; exact h)
    · intro h
      have h2 : oneFactorPD π (horizonCorrelation ρ H T) (F ω) * a ≤ x :=
        (le_div_iff₀ ha).1 h
      calc a * oneFactorPD π (horizonCorrelation ρ H T) (F ω)
          = oneFactorPD π (horizonCorrelation ρ H T) (F ω) * a := mul_comm _ _
        _ ≤ x := h2
  rw [hscaled,
    measureReal_oneFactorPD_le hF hρ'.1 hρ'.2 ⟨div_pos hx.1 ha, (div_lt_one ha).2 hx.2⟩]

/-! ### The quantile of the horizon migration loss -/

/-- **The quantile of the horizon migration loss**: the `α`-quantile of the large-pool
market-value loss of rating migrations marked at a horizon, `a·p(F)` with `p` the
one-factor profile at the horizon correlation `ρ′ = horizonCorrelation ρ H T`, is
`a·asrfQuantile π ρ′ α` — the IRB worst-case migration rate at the shifted correlation,
scaled by the loss given migration. For `ρ < 1`, `0 ≤ H ≤ T` and `T > 0` the hypothesis
`ρ′ < 1` holds by `horizonCorrelation_lt_one`; at `H = T` with `a = 1` the statement is
`valueAtRisk_oneFactorPD`, the default-loss quantile. -/
theorem valueAtRisk_migrationLoss {F : Ω → ℝ} (hF : HasLaw F (gaussianReal 0 1) P)
    (hρ'1 : horizonCorrelation ρ H T < 1) (ha : 0 ≤ a) (hα : α ∈ Ioo 0 1) :
    valueAtRisk (fun ω ↦ a * oneFactorPD π (horizonCorrelation ρ H T) (F ω)) P α =
      a * asrfQuantile π (horizonCorrelation ρ H T) α := by
  have hX : AEMeasurable (fun ω ↦ oneFactorPD π (horizonCorrelation ρ H T) (F ω)) P :=
    (measurable_oneFactorPD π (horizonCorrelation ρ H T)).comp_aemeasurable hF.aemeasurable
  refine Eq.trans (valueAtRisk_const_mul hX hα ha) ?_
  exact congrArg (fun v ↦ a * v) (valueAtRisk_oneFactorPD hF hρ'1 hα)

end MathFinLib
