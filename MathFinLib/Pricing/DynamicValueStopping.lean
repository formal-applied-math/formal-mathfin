/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.DynamicValue
public import Mathlib.Probability.Martingale.OptionalSampling

/-!
# Ex-dividend valuation between stopping times

The deterministic-cutoff recursion becomes a conditional valuation at a stopping time.
The first stopping time takes values in a finite grid. The later stopping time is
bounded and countably valued. The payments over the random interval are counted
after the first stopping time and through the second.

## Main results

* `Market.exDividendPriceAt_stopping_recursion`: optional sampling of deflated gains
  gives the conditional valuation through the later stopping time, including the
  deflated continuation at that time.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance I*][ShreveSCFI], §4.3 for discrete sampling.
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 1.3.22 and Problem 1.3.23(i) for comparison with right-continuous optional sampling.
  Here a finite grid for the earlier date and a countable range for the later date suffice.

## Tags

optional sampling, stopping time, dynamic valuation, continuation, MSC 60G40, JEL G13
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace MathFinLib.Market

variable {ι Ω C : Type*} {m : MeasurableSpace Ω} [Contracts.HasCashflows ι C]
  {M : Market ι Ω} {Q : Measure Ω} [IsFiniteMeasure Q] {c : C}

private theorem measurable_stoppedValue_on_grid {F : Filtration ℝ≥0 m}
    {f : ℝ≥0 → Ω → ℝ} (hf : StronglyAdapted F f) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime F σ) {grid : Finset ℝ≥0}
    (hgrid : ∀ ω, σ ω ∈ WithTop.some '' (grid : Set ℝ≥0)) :
    Measurable[hσ.measurableSpace] (stoppedValue f σ) := by
  intro A hA
  have hpre : stoppedValue f σ ⁻¹' A =
      ⋃ i ∈ grid, f i ⁻¹' A ∩ {ω | σ ω = i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      exists_prop, stoppedValue]
    constructor
    · intro h
      obtain ⟨i, hi, hω⟩ := hgrid ω
      have hcoe : σ ω = (i : WithTop ℝ≥0) := hω.symm
      rw [hcoe, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] at h
      exact ⟨i, hi, h, hcoe⟩
    · rintro ⟨i, -, hi, hω⟩
      simpa only [hω, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using hi
  rw [hpre]
  exact grid.measurableSet_biUnion fun i _ ↦
    (hσ.measurableSet_inter_eq_iff (f i ⁻¹' A) i).2
      (((hf i).measurable hA).inter (hσ.measurableSet_eq i))

/-- At a finite-grid stopping time `σ`, the deflated ex-dividend value is the conditional
expectation of the deflated payments in `(σ, τ]` plus the deflated continuation at `τ`.
The later stopping time `τ` is countably valued and bounded. -/
theorem exDividendPriceAt_stopping_recursion (h : M.CashflowValueInputs Q c)
    {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime M.𝓕 σ) (hτ : IsStoppingTime M.𝓕 τ)
    (hστ : σ ≤ τ) {T : ℝ≥0} (hτT : ∀ ω, τ ω ≤ T)
    {grid : Finset ℝ≥0} (hgrid : ∀ ω, σ ω ∈ WithTop.some '' (grid : Set ℝ≥0))
    (hτ_countable : (Set.range τ).Countable) :
    stoppedValue (fun t ω ↦ M.deflator t ω * M.exDividendPriceAt Q t c ω) σ
      =ᵐ[Q] Q[fun ω ↦ M.intervalPV (σ ω).untopA (τ ω).untopA c ω +
        stoppedValue (fun t v ↦ M.deflator t v * M.exDividendPriceAt Q t c v) τ ω |
        hσ.measurableSpace] := by
  let A := fun t ↦ M.paidPV t c
  let X := fun t ω ↦ M.deflator t ω * M.exDividendPriceAt Q t c ω
  have hσ_countable : (Set.range σ).Countable :=
    (grid.finite_toSet.countable.image WithTop.some).mono (Set.range_subset_iff.mpr hgrid)
  have hG := deflatedGains_martingale h
  have hstop := hG.stoppedValue_ae_eq_condExp_of_le_of_countable_range hτ hσ hστ hτT
    hτ_countable hσ_countable
  have hGτ : Integrable (stoppedValue (M.deflatedGains Q c) τ) Q :=
    integrable_condExp.congr
      (hG.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range hτ hτT hτ_countable).symm
  have hAσ : Integrable (stoppedValue A σ) Q :=
    integrable_stoppedValue_of_mem_finset hσ h.paid_integrable hgrid
  have hAmeas : StronglyMeasurable[hσ.measurableSpace] (stoppedValue A σ) :=
    (measurable_stoppedValue_on_grid h.paid_adapted hσ hgrid).stronglyMeasurable
  have hpay :
      (fun ω ↦ M.intervalPV (σ ω).untopA (τ ω).untopA c ω + stoppedValue X τ ω) =
        stoppedValue (M.deflatedGains Q c) τ - stoppedValue A σ := by
    funext ω
    have hs := ne_top_of_le_ne_top WithTop.coe_ne_top ((hστ ω).trans (hτT ω))
    have ht := ne_top_of_le_ne_top WithTop.coe_ne_top (hτT ω)
    have hle : (σ ω).untopA ≤ (τ ω).untopA := by
      rw [WithTop.untopA_eq_untop hs, WithTop.untopA_eq_untop ht, ← WithTop.coe_le_coe,
        WithTop.coe_untop, WithTop.coe_untop]
      exact hστ ω
    have hadd := congrFun (Market.paidPV_add_intervalPV (M := M) (c := c) hle) ω
    change M.paidPV (σ ω).untopA c ω + M.intervalPV (σ ω).untopA (τ ω).untopA c ω =
      M.paidPV (τ ω).untopA c ω at hadd
    simp only [stoppedValue, deflatedGains, A, X, Pi.add_apply, Pi.sub_apply]
    linarith only [hadd]
  rw [hpay]
  refine ((condExp_sub hGτ hAσ hσ.measurableSpace).trans ?_).symm
  rw [condExp_of_stronglyMeasurable hσ.measurableSpace_le hAmeas hAσ]
  filter_upwards [hstop] with ω hω
  change Q[stoppedValue (M.deflatedGains Q c) τ | hσ.measurableSpace] ω -
    stoppedValue A σ ω = stoppedValue X σ ω
  rw [← hω]
  simp [stoppedValue, deflatedGains, A, X]

end MathFinLib.Market
