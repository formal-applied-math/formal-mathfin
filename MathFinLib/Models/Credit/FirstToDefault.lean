/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Laws.ExpMin
public import MathFinLib.Models.Credit.HazardCurve

/-!
# First-to-default: the hazard curves add

A first-to-default instrument references the first default time `min_i τ_i` of a basket. For
independent names whose survival probabilities are `exp(−∫₀ᵗ hᵢ)`, the first default survives `t`
with probability `exp(−∫₀ᵗ ∑ᵢ hᵢ)`: the basket has the sum of the hazard curves as its hazard curve.

With constant hazards the spread of the basket, `−log P(min_i τ_i > t) / t`, is the sum of the
hazards. A single-name spread at a constant hazard is that hazard (`creditSpread_eq_hazard`), so the
first-to-default spread is the sum of the single-name spreads. Dependent default times are in
`Probability/Dependence/MarshallOlkin.lean`.

## Main results

* `firstToDefault_survivalFromIntensity`: for independent names with hazard curves `hᵢ` integrable on
  `[0, t]`, `P(min_i τ_i > t)` is the survival probability of the hazard curve `∑ᵢ hᵢ`.
* `firstToDefault_survival`: for exponential default times `τ_i ∼ Exp(rates i)` with positive rates
  and `t ≥ 0`, it is the constant-hazard survival probability at the intensity `∑ i, rates i`.
* `firstToDefault_spread_eq_sum_hazards`: under the same hypotheses and `t > 0`, the spread
  `-log P(min_i τ_i > t) / t` equals `∑ i, rates i`.

## References

* [Duffie and Singleton (2003)][DuffieSingleton2003]
* [D. Lando, *Credit Risk Modeling*][Lando2004], Ch 5

## Tags

first-to-default, basket default swap, hazard curve, basket intensity, credit spread,
independent defaults, MSC 91G40, JEL G12
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  {n : ℕ} {rates : Fin n → ℝ} {τ : Fin n → Ω → ℝ}

/-- **The hazard curve of the first default is the sum of the hazard curves.** If the names default
independently and each survives `t` with probability `exp(−∫₀ᵗ hᵢ)`, for hazard curves integrable on
`[0, t]`, then no name has defaulted by `t` with probability `exp(−∫₀ᵗ ∑ᵢ hᵢ)`. -/
theorem firstToDefault_survivalFromIntensity {h : Fin n → ℝ → ℝ} {t : ℝ}
    (hh : ∀ i, IntervalIntegrable (h i) volume 0 t)
    (hsurv : ∀ i, μ {ω | t < τ i ω} = ENNReal.ofReal (survivalFromIntensity (h i) t))
    (hindep : iIndepFun τ μ) (hn : 0 < n) :
    μ {ω | t < Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ τ i ω)}
      = ENNReal.ofReal (survivalFromIntensity (fun s ↦ ∑ i, h i s) t) := by
  have hsurv' (i : Fin n) : μ (τ i ⁻¹' Set.Ioi t)
      = ENNReal.ofReal (survivalFromIntensity (h i) t) := hsurv i
  rw [setOf_lt_inf'_eq_iInter_preimage hn t,
    hindep.meas_iInter fun _ ↦ ⟨Set.Ioi t, measurableSet_Ioi, rfl⟩]
  simp_rw [hsurv']
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (survivalFromIntensity_pos (h i) t).le]
  simp only [survivalFromIntensity, cumulativeIntensity]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ hh i, ← Finset.sum_neg_distrib, Real.exp_sum]

/-- **First-to-default survival law.** For jointly independent exponential
default times `τ_i ∼ Exp(rates i)`, the probability that no name has
defaulted by `t` is the constant-hazard survival probability at the summed
intensity: `P(min_i τ_i > t) = survivalProbability (∑ i, rates i) 0 t`. -/
theorem firstToDefault_survival
    (hrates_pos : ∀ i, 0 < rates i)
    (hexp_law : ∀ i, Measure.map (τ i) μ = expMeasure (rates i))
    (hindep : iIndepFun τ μ)
    (hmeas : ∀ i, Measurable (τ i))
    (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | t < Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun i : Fin n ↦ τ i ω)} =
        ENNReal.ofReal (survivalProbability (∑ i, rates i) 0 t) := by
  have hsurv (i : Fin n) : μ (τ i ⁻¹' Set.Ioi t)
      = ENNReal.ofReal (survivalFromIntensity (fun _ ↦ rates i) t) := by
    rw [← Measure.map_apply (hmeas i) measurableSet_Ioi, hexp_law i,
      expMeasure_Ioi (rates i) (hrates_pos i) ht, survivalFromIntensity_const_exp]
  rw [firstToDefault_survivalFromIntensity (h := fun i _ ↦ rates i)
    (fun _ ↦ intervalIntegrable_const) hsurv hindep hn,
    survivalFromIntensity_const_eq_survivalProbability]

/-- **First-to-default spread additivity.** The FtD credit spread — read
directly off the measure of the basket survival event — equals the sum of
the single-name hazard rates. By `creditSpread_eq_hazard` each summand is
the corresponding single-name spread, so under independence the fair
first-to-default spread is the sum of the single-name spreads. -/
theorem firstToDefault_spread_eq_sum_hazards
    (hrates_pos : ∀ i, 0 < rates i)
    (hexp_law : ∀ i, Measure.map (τ i) μ = expMeasure (rates i))
    (hindep : iIndepFun τ μ)
    (hmeas : ∀ i, Measurable (τ i))
    (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    -Real.log ((μ {ω | t < Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i : Fin n ↦ τ i ω)}).toReal) / t
      = ∑ i, rates i := by
  rw [firstToDefault_survival hrates_pos hexp_law hindep hmeas hn ht.le,
    ENNReal.toReal_ofReal (survival_pos _ _ _).le]
  simpa [sub_zero] using
    creditSpread_eq_hazard (h := ∑ i, rates i) (t := 0) (T := t) ht

end MathFinLib
