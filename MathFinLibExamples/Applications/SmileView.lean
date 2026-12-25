/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Using the library: a view on the index and the VIX against three smiles

A desk quotes options on an index at two dates `τ` apart and options on the VIX at the first date.
The quotes fix the laws `μ`, `θ`, `ν` of the index `X`, the VIX `V` and the later index `Y`, not
their joint law. An investor has a view of the joint law, a probability measure `R`, and exponential
utility with risk aversion `γ`. The investor may buy or sell any options at the quotes, and at the
first date the index and the log contract that pays `-(2/τ) log (Y / X)`, at the prices `X` and
`V²`. Which portfolio is best, and what is it worth?

Let `Q` be the calibrated law that is closest to the view, the one of least entropy relative to `R`.

* The best portfolio is `-1/γ` times the Schrödinger potentials of `Q`. It has integrable option
  payoffs `f(X)`, `g(V)`, `h(Y)`. It is worth `H(Q | R) / γ`: this is its certainty equivalent, the
  cash that gives the same utility, and no other portfolio has a larger one (`best_portfolio`). An
  investor who is twice as risk averse holds half of every position.
* The view is worth something exactly if it is not calibrated (`value_pos_iff`). An investor who
  agrees with one of the joint laws that fit all three smiles does not trade.
* For every `τ > 0` and every law of `Y > 0` under which `Y` and `log Y` have means and that no two
  points carry, there are smiles of `X` and `V` for which all hypotheses hold and an investor who
  takes `X`, `V` and `Y` to be independent sees a positive value (`exists_smiles_independent_view`).

## What the library supplies

* `MathFinLib.SpxVix.IsCalibratingWeight.integrable_potentials`: if the smiles pass a test, the
  calibrated law of least entropy exists, and its potentials exist and are integrable.
* `MathFinLib.CalibrationProblem.IsPotential.isLeast_entropicRisk`: potentials are the optimal
  hedge.
* `MathFinLib.IsMinEntropy.klDiv_eq_zero_iff` and
  `MathFinLib.SpxVix.ae_eq_integral_of_prod_mem_calibratedLaws`: when the value is zero.
* `MathFinLib.SpxVix.exists_smiles_for_integrable_potentials`: smiles that pass the test.

## Limits

The smiles must pass the test `MathFinLib.SpxVix.IsCalibratingWeight`: the prices of the forward and
of the variance swap agree with the quotes, and two bounded functions of `Y` give a calibrated law
with a density that is at least a positive number. Such smiles have a bounded `X` and `V`. The test
is sufficient and not claimed to be necessary. Some smiles with calibrated laws have no potentials
(`MathFinLib.SpxVix.exists_isMinEntropy_without_potentials`). The view must have the null sets of
the product of the three laws, and the product must have finite entropy relative to it. The quotes
are given at all strikes, there are no costs and no margin, and rates are zero. The gains of the
index position and of the log contracts are integrable together. That each is integrable is not
proved here; Liu (2026, Theorems 3.1 and 6.1) has results on this. No number is computed.

## References

* [Z. Liu, *Integrable potentials for joint SPX and VIX calibration*][Liu2026SpxVix], Theorems
  3.1 and 6.1, preprint
-/

@[expose] public section

open MeasureTheory InformationTheory Set MathFinLib MathFinLib.SpxVix
open scoped ENNReal

namespace MathFinLib.Examples.SmileView

/-- What a gain `k` is worth to an investor with the view `R` and the risk aversion `γ`: the cash
with the same expected exponential utility. -/
noncomputable def certaintyEquivalent (R : Measure ((ℝ × ℝ) × ℝ)) (γ : ℝ)
    (k : (ℝ × ℝ) × ℝ → ℝ) : ℝ := -entropicRisk (0 - k) R γ

variable {τ : ℝ} {μ θ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure θ]
  [IsProbabilityMeasure ν] {R Q : Measure ((ℝ × ℝ) × ℝ)}

/-- The gains the investor can reach: portfolios of options, of the index and of log contracts,
bought at the quotes, whose expected utility is finite. The options have a finite price, and the
gain of the index and the log contracts is integrable under `Q`. -/
noncomputable def reachable (hm : IsSmile μ θ ν) (τ : ℝ) (R Q : Measure ((ℝ × ℝ) × ℝ)) (γ : ℝ) :
    Set ((ℝ × ℝ) × ℝ → ℝ) :=
  entropicHedgeDomain R ((problem τ hm).semistaticGains Q) 0 γ

/-- **The best portfolio and its value.** Let the smiles pass the test `IsCalibratingWeight`, let
the view `R` have the null sets of `μ ⊗ θ ⊗ ν`, and let this product have finite entropy relative to
`R`. Let `Q` be the calibrated law of least entropy relative to `R`. It has Schrödinger potentials
`(f, g, h, Δ, Γ)` with integrable `f`, `g`, `h`. For every risk aversion `γ > 0` the gain of `-1/γ`
times this portfolio is worth `H(Q | R) / γ`, and no reachable gain is worth more. -/
theorem best_portfolio (hm : IsSmile μ θ ν) {ψ₁ ψ₂ : ℝ → ℝ} {δ : ℝ}
    (hψ : IsCalibratingWeight τ μ θ ν ψ₁ ψ₂ δ) [IsProbabilityMeasure R]
    (hR : R ≪ (μ.prod θ).prod ν) (hR' : (μ.prod θ).prod ν ≪ R)
    (hPR : klDiv ((μ.prod θ).prod ν) R ≠ ∞) (hQ : IsMinEntropy (calibratedLaws τ μ θ ν) R Q) :
    ∃ (f g h : ℝ → ℝ) (Δ Γ : ℝ × ℝ → ℝ), IsPotential τ μ θ ν R Q f g h Δ Γ ∧
      Integrable f μ ∧ Integrable g θ ∧ Integrable h ν ∧
      ∀ γ > 0, certaintyEquivalent R γ (fun ω ↦
          -(payoff τ f g h Δ Γ ω - (∫ x, f x ∂μ + ∫ v, g v ∂θ + ∫ y, h y ∂ν)) / γ) =
            (klDiv Q R).toReal / γ ∧
        IsGreatest (certaintyEquivalent R γ '' reachable hm τ R Q γ) ((klDiv Q R).toReal / γ) := by
  obtain ⟨⟨f, g, h, Δ, Γ, H⟩, hall⟩ := (hψ.integrable_potentials hm
    ⟨μ, θ, ν, inferInstance, inferInstance, inferInstance, hR, hR'⟩ hPR).2 Q hQ
  obtain ⟨hf, hg, hh, -, hdyn, -⟩ := hall f g h Δ Γ H
  refine ⟨f, g, h, Δ, Γ, H, hf, hg, hh, fun γ hγ ↦ ?_⟩
  have hgain : Integrable ((problem τ hm).gain (holding Δ Γ)) Q :=
    (hdyn Q hQ.mem hQ.klDiv_ne_top).1.congr (dynamicGain_ae_eq hm hQ.mem.1 Δ Γ)
  obtain ⟨-, -, hval, hleast⟩ := ((isPotential_iff hm).1 H).isLeast_entropicRisk hR
    (calibratedLaws_eq hm ▸ hQ.mem) hQ.klDiv_ne_top hf hg hh hgain hγ
  have hneg : (klDiv Q R).toReal / γ = -(-(klDiv Q R).toReal / γ) := by ring
  rw [hneg]
  constructor
  · rw [← hval, certaintyEquivalent, entropicRisk, entropicRisk]
    congr 3
    refine integral_congr_ae ?_
    filter_upwards [hR.ae_le (payoff_ae_eq (τ := τ) hm (isCoupling_prod μ θ ν) f g h Δ Γ)] with
      ω hω
    simp only [Pi.sub_apply, hω, problem_μ, problem_θ, problem_ν]
  · obtain ⟨⟨k, hk, hkv⟩, hlow⟩ := hleast
    refine ⟨⟨k, hk, congrArg Neg.neg hkv⟩, ?_⟩
    rintro _ ⟨k', hk', rfl⟩
    exact neg_le_neg (hlow ⟨k', hk', rfl⟩)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure θ] in
/-- **When the view has a value.** The best portfolio is worth something exactly if the view is not
calibrated to the smiles. -/
theorem value_pos_iff [IsProbabilityMeasure R] (hQ : IsMinEntropy (calibratedLaws τ μ θ ν) R Q)
    {γ : ℝ} (hγ : 0 < γ) : 0 < (klDiv Q R).toReal / γ ↔ R ∉ calibratedLaws τ μ θ ν := by
  have := hQ.mem.1.isProbabilityMeasure
  rw [← hQ.klDiv_eq_zero_iff, div_pos_iff_of_pos_right hγ, ENNReal.toReal_pos_iff, pos_iff_ne_zero]
  exact and_iff_left hQ.klDiv_ne_top.lt_top

/-- **An investor who sees no dependence.** Let `Y > 0` have a law that no two points carry, with a
mean for `Y` and `log Y`. For every `τ > 0` there are laws of `X` and `V` such that the smiles
satisfy the hypotheses of `best_portfolio` for the view `R = μ ⊗ θ ⊗ ν`, under which the three
quantities are independent. There is a calibrated law of least entropy, and this view has a positive
value at every risk aversion. -/
theorem exists_smiles_independent_view (hτ : 0 < τ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hpos : ∀ᵐ y ∂ν, 0 < y) (h₁ : Integrable (fun y ↦ y) ν) (h₂ : Integrable Real.log ν)
    (h₃ : ∀ y₁ y₂ : ℝ, ν {y₁, y₂} < 1) :
    ∃ (μ θ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure θ)
      (hm : IsSmile μ θ ν) (ψ₁ ψ₂ : ℝ → ℝ) (Q : Measure ((ℝ × ℝ) × ℝ)),
      IsCalibratingWeight τ μ θ ν ψ₁ ψ₂ (1 / 2) ∧
      IsMinEntropy (calibratedLaws τ μ θ ν) ((μ.prod θ).prod ν) Q ∧ ∀ γ > 0, ∃ c > 0,
        IsGreatest (certaintyEquivalent ((μ.prod θ).prod ν) γ ''
          reachable hm τ ((μ.prod θ).prod ν) Q γ) c := by
  obtain ⟨μ, θ, _, _, ψ₁, ψ₂, ⟨hμ, -⟩, -, hm, hψ⟩ :=
    exists_smiles_for_integrable_potentials hτ hpos h₁ h₂ h₃
  have hPP : klDiv ((μ.prod θ).prod ν) ((μ.prod θ).prod ν) ≠ ∞ := by
    rw [klDiv_self]; exact ENNReal.zero_ne_top
  obtain ⟨Q, hQ, -⟩ := (hψ.integrable_potentials hm
    ⟨μ, θ, ν, inferInstance, inferInstance, inferInstance, .rfl, .rfl⟩ hPP).1
  refine ⟨μ, θ, ‹_›, ‹_›, hm, ψ₁, ψ₂, Q, hψ, hQ, fun γ hγ ↦
    ⟨(klDiv Q ((μ.prod θ).prod ν)).toReal / γ, ?_, ?_⟩⟩
  · refine (value_pos_iff hQ hγ).2 fun hcal ↦ ?_
    -- `X` would be constant, but its law has a density
    obtain ⟨x, h₁, h₂⟩ := ((ae_eq_integral_of_prod_mem_calibratedLaws hcal).and
      (measure_eq_zero_iff_ae_notMem.1 (hμ (measure_singleton (∫ y, y ∂ν))))).exists
    exact h₂ h₁
  · obtain ⟨f, g, h, Δ, Γ, -, -, -, -, hbest⟩ := best_portfolio hm hψ .rfl .rfl hPP hQ
    exact (hbest γ hγ).2

end MathFinLib.Examples.SmileView
