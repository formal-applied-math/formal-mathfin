/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.DynamicValue
public import MathFinLib.Probability.Martingales.DensityConditionalExpectation

/-!
# Change of numéraire for a future payment schedule

Under a growing filtration and a positive numéraire change, the ex-dividend value of a
finite schedule is invariant. The density at the horizon is the library's
`numeraireMeasure`. At each payment date its conditional expectation is the density
process at that date, and the payment is known there. Each remaining payment therefore
transforms by Bayes' identity and the price change cancels when it is expressed at the
valuation date.

## Main results

* `Market.price_payFlows_withNumeraire`: numéraire invariance of the time-zero price of a
  schedule of payments dated at or before `T`, each known at its date.
* `Market.exDividendPriceAt_payFlows_withNumeraire`: numéraire invariance of the
  ex-dividend price of a schedule of adapted, integrable deflated payments.

## References

* [H. Geman, N. El Karoui and J.-C. Rochet, *Changes of numéraire, changes of probability measure
  and option pricing*][GemanElKarouiRochet1995], Theorem 1 and Corollary 2.

## Tags

change of numéraire, dividend stream, conditional valuation, Bayes rule, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators

namespace MathFinLib.Market

open Contracts

variable {ι Ω : Type*} {m : MeasurableSpace Ω} {M : Market ι Ω} {Q : Measure Ω}
  [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure Q] in
/-- **A schedule of payments has one price in the two numéraires.** Each payment is dated at or
before `T`, known at its date and has integrable deflated value in `M`. The payments of a
fixed-dated contract form such a schedule. -/
theorem price_payFlows_withNumeraire [IsFiniteMeasure Q] {N : ℝ≥0 → Ω → ℝ}
    (hN : ∀ t ω, 0 < N t ω) (hNa : StronglyAdapted M.𝓕 N) {b₀ n₀ : ℝ}
    (hB₀ : ∀ ω, M.numeraire 0 ω = b₀) (hN₀ : ∀ ω, N 0 ω = n₀) {T : ℝ≥0}
    (hmart : Martingale (fun t ω ↦ N (min t T) ω / M.numeraire (min t T) ω) M.𝓕 Q)
    (dates : ℕ → ℝ≥0) (a : ℕ → Payoff ι) (n : ℕ) (hdates : ∀ i < n, dates i ≤ T)
    (hobs : ∀ i < n, ∀ p ∈ (a i).obsList, p.2 ≤ dates i)
    (hint : ∀ i < n, Integrable
      (fun ω ↦ M.deflator (dates i) ω * (a i).eval (scenarioAt M.asset ω)) Q) :
    (M.withNumeraire N hN hNa).price (numeraireMeasure Q (M.numeraire T) (N T) b₀ n₀)
      (payFlows dates a n) = M.price Q (payFlows dates a n) := by
  have hint' (i : ℕ) (hi : i < n) : Integrable (fun ω ↦
      (M.withNumeraire N hN hNa).deflator (dates i) ω * (a i).eval (scenarioAt M.asset ω))
      (numeraireMeasure Q (M.numeraire T) (N T) b₀ n₀) :=
    (integrable_deflator_mul_withNumeraire_iff hN hNa hB₀ hN₀ hmart (hdates i hi)
      ((a i).measurable_eval_of_obsList_le M.asset (fun j u ↦ (M.asset_adapted j u).measurable)
        (hobs i hi)).stronglyMeasurable).2 (hint i hi)
  rw [price_contract, price_contract, Contract.value_payFlows _ _ _ _ _ _ hint]
  refine (Contract.value_payFlows _ _ _ _ _ _ hint').trans (Finset.sum_congr rfl fun i hi ↦ ?_)
  have hi := Finset.mem_range.1 hi
  exact price_pay_withNumeraire_of_le hN hNa hB₀ hN₀ hmart (hdates i hi) (a i) (hobs i hi)

/-- With deterministic initial numéraire values and `N / B` a martingale up to `T`, the same
adapted schedule has the same ex-dividend price in the two numéraires. Each deflated payment is
integrable in `M`, and the new market inherits it (`integrable_deflator_mul_withNumeraire_iff`).
Only the payments strictly after the valuation date enter the conditional price. -/
theorem exDividendPriceAt_payFlows_withNumeraire
    {N : ℝ≥0 → Ω → ℝ} (hN : ∀ t ω, 0 < N t ω) (hNa : StronglyAdapted M.𝓕 N)
    {b₀ n₀ : ℝ}
    (hB₀ : ∀ ω, M.numeraire 0 ω = b₀) (hN₀ : ∀ ω, N 0 ω = n₀)
    {T : ℝ≥0}
    (hmart : Martingale (fun t ω ↦ N (min t T) ω / M.numeraire (min t T) ω) M.𝓕 Q)
    (dates : ℕ → ℝ≥0) (a : ℕ → Payoff ι) (n : ℕ)
    (hdates : ∀ i < n, dates i ≤ T)
    (hobs : ∀ i < n, ∀ p ∈ (a i).obsList, p.2 ≤ dates i)
    (hBint : ∀ i < n, Integrable
      (fun ω ↦ M.deflator (dates i) ω * (a i).eval (scenarioAt M.asset ω)) Q)
    (s : ℝ≥0) :
    (M.withNumeraire N hN hNa).exDividendPriceAt
      (numeraireMeasure Q (M.numeraire T) (N T) b₀ n₀) s (payFlows dates a n)
      =ᵐ[Q] M.exDividendPriceAt Q s (payFlows dates a n) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure Q
  have hb₀ : 0 < b₀ := hB₀ ω₀ ▸ M.numeraire_pos 0 ω₀
  have hn₀ : 0 < n₀ := hN₀ ω₀ ▸ hN 0 ω₀
  have hZ := martingale_numeraireDensity hmart b₀ n₀
  have hNint (i : ℕ) (hi : i < n) : Integrable (fun ω ↦
      (M.withNumeraire N hN hNa).deflator (dates i) ω * (a i).eval (scenarioAt M.asset ω))
      (numeraireMeasure Q (M.numeraire T) (N T) b₀ n₀) :=
    (integrable_deflator_mul_withNumeraire_iff hN hNa hB₀ hN₀ hmart (hdates i hi)
      ((a i).measurable_eval_of_obsList_le M.asset (fun j u ↦ (M.asset_adapted j u).measurable)
        (hobs i hi)).stronglyMeasurable).2 (hBint i hi)
  let A := M.withNumeraire N hN hNa
  let Q' := numeraireMeasure Q (M.numeraire T) (N T) b₀ n₀
  let Z := fun t ω ↦ N t ω * b₀ / (n₀ * M.numeraire t ω)
  have hZpos (t : ℝ≥0) (ω : Ω) : 0 < Z t ω :=
    div_pos (mul_pos (hN t ω) hb₀) (mul_pos hn₀ (M.numeraire_pos t ω))
  have hZmeas : Measurable (Z T) :=
    ((((hNa T).mono (M.𝓕.le T)).measurable.mul measurable_const).div
      (measurable_const.mul (M.measurable_numeraire T)))
  have hZe (t : ℝ≥0) (ω : Ω) : Z t ω * A.deflator t ω = M.deflator t ω := by
    simp only [Z, A, deflator, withNumeraire, hN₀, hB₀]
    field_simp [(hN t ω).ne', hn₀.ne', (M.numeraire_pos t ω).ne']
  have hZce {t : ℝ≥0} (ht : t ≤ T) : Q[Z T | M.𝓕 t] =ᵐ[Q] Z t := by
    simpa only [min_self, min_eq_left ht, Z] using hZ.condExp_ae_eq ht
  have hZint : Integrable (Z T) Q := by simpa only [min_self, Z] using hZ.integrable T
  have hZzero : Z 0 = 1 := funext fun ω ↦ by
    change N 0 ω * b₀ / (n₀ * M.numeraire 0 ω) = 1
    rw [hN₀, hB₀, div_self (mul_ne_zero hn₀.ne' hb₀.ne')]
  have hnorm : ∫ ω, Z T ω ∂Q = 1 := calc
    _ = ∫ ω, Q[Z T | M.𝓕 0] ω ∂Q := (integral_condExp (M.𝓕.le 0)).symm
    _ = ∫ ω, Z 0 ω ∂Q := integral_congr_ae (hZce zero_le)
    _ = 1 := by simp [hZzero]
  have hQeq : Q' = Q.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω)) := rfl
  have hequiv : IsEquivProbMeasure Q Q' := by
    rw [hQeq]
    exact isEquivProbMeasure_withDensity Q (hZpos T) hZint hnorm
  have := hequiv.isProb
  let S := (Finset.range n).filter (fun i ↦ s < dates i)
  have hone (i : ℕ) (hi : i ∈ S) :
      (fun ω ↦ Q'[fun v ↦ A.deflator (dates i) v * (a i).eval (scenarioAt M.asset v) |
        M.𝓕 s] ω / A.deflator s ω) =ᵐ[Q]
      fun ω ↦ Q[fun v ↦ M.deflator (dates i) v * (a i).eval (scenarioAt M.asset v) |
        M.𝓕 s] ω / M.deflator s ω := by
    obtain ⟨hirange, hsi⟩ := Finset.mem_filter.mp hi
    have hin := Finset.mem_range.mp hirange
    have hiT := hdates i hin
    let Y := fun ω ↦ A.deflator (dates i) ω * (a i).eval (scenarioAt M.asset ω)
    let X := fun ω ↦ M.deflator (dates i) ω * (a i).eval (scenarioAt M.asset ω)
    have hYknown : StronglyMeasurable[M.𝓕 (dates i)] Y :=
      ((A.stronglyMeasurable_deflator (dates i)).measurable.mul
        ((a i).measurable_eval_of_obsList_le M.asset
          (fun j u ↦ (M.asset_adapted j u).measurable) (hobs i hin))).stronglyMeasurable
    have hYint : Integrable Y Q' := hNint i hin
    have hmix : Integrable (fun ω ↦ Y ω * Z T ω) Q := by
      rw [hQeq, integrable_withDensity_iff_integrable_smul' hZmeas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hYint
      refine hYint.congr (.of_forall fun ω ↦ ?_)
      change (ENNReal.ofReal (Z T ω)).toReal • Y ω = Y ω * Z T ω
      rw [ENNReal.toReal_ofReal (hZpos T ω).le, smul_eq_mul, mul_comm]
    have hPay : Q[fun ω ↦ Y ω * Z T ω | M.𝓕 (dates i)] =ᵐ[Q] X := by
      have hpull := condExp_mul_of_stronglyMeasurable_left hYknown hmix hZint
      filter_upwards [hpull, hZce hiT] with ω hω hz
      change Q[Y * Z T | M.𝓕 (dates i)] ω = X ω
      rw [hω, Pi.mul_apply, hz]
      change A.deflator (dates i) ω * (a i).eval (scenarioAt M.asset ω) * Z (dates i) ω =
        M.deflator (dates i) ω * (a i).eval (scenarioAt M.asset ω)
      rw [show A.deflator (dates i) ω * (a i).eval (scenarioAt M.asset ω) * Z (dates i) ω =
        (Z (dates i) ω * A.deflator (dates i) ω) * (a i).eval (scenarioAt M.asset ω) from
        (mul_rotate _ _ _).symm, hZe]
    have hBayes := condExp_mul_density_ae_eq (M.𝓕.le s) hZmeas (fun ω ↦ (hZpos T ω).le)
      hZint hQeq hYint
    have hPrice : Q[X | M.𝓕 s] =ᵐ[Q] fun ω ↦ (Q[Z T | M.𝓕 s]) ω * (Q'[Y | M.𝓕 s]) ω := by
      refine (condExp_congr_ae hPay.symm).trans
        ((condExp_condExp_of_le (M.𝓕.mono hsi.le) (M.𝓕.le (dates i))).trans ?_)
      rw [show (fun ω ↦ Y ω * Z T ω) = (fun ω ↦ Z T ω * Y ω) from funext fun _ ↦ mul_comm _ _]
      exact hBayes
    filter_upwards [hPrice, hZce (hsi.le.trans hiT)] with ω hp hz
    change Q'[Y | M.𝓕 s] ω / A.deflator s ω = Q[X | M.𝓕 s] ω / M.deflator s ω
    rw [hp, hz, ← hZe s ω, mul_div_mul_left _ _ (hZpos s ω).ne']
  have hAll : ∀ᵐ ω ∂Q, ∀ i ∈ (S : Set ℕ),
      Q'[fun v ↦ A.deflator (dates i) v * (a i).eval (scenarioAt M.asset v) | M.𝓕 s] ω /
        A.deflator s ω =
      Q[fun v ↦ M.deflator (dates i) v * (a i).eval (scenarioAt M.asset v) | M.𝓕 s] ω /
        M.deflator s ω :=
    (ae_ball_iff S.finite_toSet.countable).2 fun i hi ↦ hone i hi
  have hNprice := A.exDividendPriceAt_payFlows dates a n hNint s
  have hBprice := M.exDividendPriceAt_payFlows dates a n hBint s
  filter_upwards [hequiv.ac'.ae_le hNprice, hBprice, hAll] with ω hNω hBω hω
  change A.exDividendPriceAt Q' s (payFlows dates a n) ω =
    M.exDividendPriceAt Q s (payFlows dates a n) ω
  rw [hNω, hBω, Finset.sum_div, Finset.sum_div]
  exact Finset.sum_congr rfl hω

end MathFinLib.Market
