/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.QuotedGains
public import MathFinLib.Pricing.FTAP.Semistatic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Finite-state semistatic FTAP for a prescribed terminal law

A menu containing all Borel digitals fixes the law of the terminal stock. With finitely
many states, every admissible static payoff has the same gain as a finite portfolio of
these digitals. Singleton digitals reproduce the payoff on the terminal image. The
digital of its complement accounts for the part of the quote from outside the model's
terminal prices, so the gain identity holds even before there is a calibrated measure.

## Main definitions

* `terminalMarginalGains` is the gain submodule with prices from the quoted terminal law.

## Main results

* `mem_terminalMarginalGains_iff` identifies the submodule with the existing
  `SemistaticStrategy` gains.
* `quoteCalibratedMartingaleMeasures_terminalIndicator` identifies simultaneous digital
  calibration with the terminal marginal constraint.
* `noSemistaticArbitrage_iff_calibrated_of_finite` is the full-support finite-state FTAP
  for the prescribed terminal law.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §1.2 and §7.4.
* [M. Nutz, J. Wiesel and L. Zhao, *Martingale Schrödinger Bridges and Optimal
  Semistatic Portfolios*][NutzWieselZhao2023], equations (1.2) and (1.4)–(1.5).

## Tags

semistatic strategy, calibrated martingale measure, terminal marginal, finite-state FTAP,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℕ mΩ}
  {S : ℕ → Ω → ℝ} {P : Measure Ω} {ν : Measure ℝ}

/-- The one-step dynamic gains and finite positions in terminal stock digitals
quoted at the corresponding masses of `ν`. -/
noncomputable def terminalMarginalGains (𝓕 : Filtration ℕ mΩ) (S : ℕ → Ω → ℝ) (ν : Measure ℝ) :
    Submodule ℝ (Ω → ℝ) :=
  quotedGainsSubmodule 𝓕 S 1 (terminalIndicator (S 1)) (fun A ↦ ν.real A.1)

/-- Pricing the whole digital menu from the quoted law is equivalent to calibration
to that law. -/
theorem quoteCalibratedMartingaleMeasures_terminalIndicator [IsFiniteMeasure ν] :
    quoteCalibratedMartingaleMeasures 𝓕 P S 1 (terminalIndicator (S 1)) (fun A ↦ ν.real A.1) =
      calibratedMartingaleMeasures 𝓕 P S ν := by
  ext Q
  change (_ ∧ _) ↔ (_ ∧ _)
  refine and_congr_right fun hQ ↦ ?_
  have := hQ.isProb
  have hS : Measurable (S 1) := (hQ.adapted (t := 1) le_rfl).measurable.mono (𝓕.le 1) le_rfl
  rw [map_eq_iff_integral_terminalIndicator hS]
  exact ⟨fun h A ↦ (h A).2, fun h A ↦
    ⟨((integrable_const (1 : ℝ)).indicator (hS A.2)), h A⟩⟩

private theorem martingaleTransform_const_first_holding (φ : ℕ → Ω → ℝ) :
    martingaleTransform (fun _ ↦ φ 1) S 1 = martingaleTransform φ S 1 := by
  funext ω
  simp [martingaleTransform_real]

private theorem staticPayoff_mem_digitalSpan [Finite Ω] [IsFiniteMeasure ν]
    {X : Ω → ℝ} {f : ℝ → ℝ} (hf : Integrable f ν) :
    (fun ω ↦ f (X ω) - ∫ y, f y ∂ν) ∈
      Submodule.span ℝ (Set.range fun (A : {s : Set ℝ // MeasurableSet s}) ω ↦
        terminalIndicator X A ω - ν.real A.1) := by
  classical
  let s := (Set.finite_range X).toFinset
  have hs : (↑s : Set ℝ) = Set.range X := Set.Finite.coe_toFinset _
  have hX (ω : Ω) : X ω ∈ s := show X ω ∈ (s : Set ℝ) from hs.symm ▸ Set.mem_range_self ω
  let A (y : ℝ) : {s : Set ℝ // MeasurableSet s} := ⟨{y}, measurableSet_singleton y⟩
  let B : {s : Set ℝ // MeasurableSet s} := ⟨(↑s : Set ℝ)ᶜ, s.finite_toSet.measurableSet.compl⟩
  let c := (∫ y in B.1, f y ∂ν) / ν.real B.1
  have hcompl : c * ν.real B.1 = ∫ y in B.1, f y ∂ν := by
    by_cases h : ν.real B.1 = 0
    · have hnull := (measureReal_eq_zero_iff (measure_ne_top ν _)).mp h
      rw [h, mul_zero, Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
    · exact div_mul_cancel₀ _ h
  have hcost : (∫ y, f y ∂ν) = (∑ y ∈ s, f y * ν.real {y}) + c * ν.real B.1 := by
    rw [hcompl, ← integral_add_compl s.finite_toSet.measurableSet hf, setIntegral_finset s
      hf.integrableOn]
    simp only [smul_eq_mul, mul_comm (ν.real _) (f _), B]
  let net (K : {s : Set ℝ // MeasurableSet s}) : Ω → ℝ :=
    fun ω ↦ terminalIndicator X K ω - ν.real K.1
  have hm : (∑ y ∈ s, f y • net (A y)) + c • net B ∈ Submodule.span ℝ (Set.range net) :=
    Submodule.add_mem _
      (Submodule.sum_mem _ fun y _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_range_self (A y))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self B)))
  convert hm using 1
  funext ω
  have hd : ∑ y ∈ s, f y * terminalIndicator X (A y) ω = f (X ω) := by
    rw [Finset.sum_eq_single_of_mem (X ω) (hX ω)]
    · simp [terminalIndicator, A]
    · intro y _ hy
      simp [terminalIndicator, A, Ne.symm hy]
  have hz : terminalIndicator X B ω = 0 := by
    simp [terminalIndicator, B, hX ω]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, net]
  simp_rw [mul_sub, Finset.sum_sub_distrib, hd, hz, hcost]
  simp only [A]
  ring

/-- On a finite state space, the gain submodule of all quoted digitals is exactly the
gain set of admissible semistatic strategies. No calibration assumption is required. -/
theorem mem_terminalMarginalGains_iff [Finite Ω] [IsFiniteMeasure ν] {g : Ω → ℝ} :
    g ∈ terminalMarginalGains 𝓕 S ν ↔
      ∃ ψ : SemistaticStrategy Ω, ψ.Admissible 𝓕 ν ∧ g = ψ.gain S ν := by
  classical
  constructor
  · intro hg
    obtain ⟨φ, θ, hφ, ⟨K, hK⟩, rfl⟩ := mem_quotedGainsSubmodule_iff.mp hg
    let f (A : {s : Set ℝ // MeasurableSet s}) (y : ℝ) : ℝ := θ A * A.1.indicator 1 y
    let ψ : SemistaticStrategy Ω := ⟨φ 1, fun y ↦ ∑ A ∈ θ.support, f A y⟩
    have hi (A : {s : Set ℝ // MeasurableSet s}) : Integrable (f A) ν :=
      ((integrable_const (1 : ℝ)).indicator A.2).const_mul (θ A)
    have hcost : (∫ y, ψ.payoff y ∂ν) = ∑ A ∈ θ.support, θ A * ν.real A.1 := by
      change (∫ y, (∑ A ∈ θ.support, f A y) ∂ν) = _
      rw [integral_finsetSum _ (fun A _ ↦ hi A)]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      change (∫ y, θ A * A.1.indicator (1 : ℝ → ℝ) y ∂ν) = _
      rw [integral_const_mul, integral_indicator_one A.2]
    refine ⟨ψ, ⟨hφ 0 Nat.zero_lt_one, ⟨K, hK 1 le_rfl⟩,
      Finset.measurable_sum _ (fun A _ ↦ measurable_const.mul (measurable_one.indicator A.2)),
      integrable_finsetSum _ (fun A _ ↦ hi A)⟩, ?_⟩
    funext ω
    simp only [SemistaticStrategy.gain, hcost, mul_sub, Finset.sum_sub_distrib, terminalIndicator]
    rw [show (fun _ ↦ ψ.holding) = (fun _ ↦ φ 1) from rfl, martingaleTransform_const_first_holding]
  · rintro ⟨ψ, ⟨hpred, ⟨K, hK⟩, _, hi⟩, rfl⟩
    change (martingaleTransform (fun _ ↦ ψ.holding) S 1 +
      fun ω ↦ ψ.payoff (S 1 ω) - ∫ y, ψ.payoff y ∂ν) ∈ tradedGainsSubmodule 𝓕 S 1 ⊔ _
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · exact martingaleTransform_mem_tradedGains
        (fun n hn ↦ Nat.lt_one_iff.mp hn ▸ hpred) ⟨K, fun _ _ ↦ hK⟩
    · exact staticPayoff_mem_digitalSpan hi

/-- For full-support finite-state models, no arbitrage among the admissible semistatic
strategies is equivalent to the existence of an EMM with the quoted terminal marginal. -/
theorem noSemistaticArbitrage_iff_calibrated_of_finite [Finite Ω] [MeasurableSingletonClass Ω]
    [IsProbabilityMeasure P] [IsFiniteMeasure ν]
    (hS : ∀ n ≤ 1, StronglyMeasurable[𝓕 n] (S n)) (hP : ∀ ω, 0 < P {ω}) :
    NoSemistaticArbitrage 𝓕 P S ν ↔ (calibratedMartingaleMeasures 𝓕 P S ν).Nonempty := by
  refine ⟨fun hNA ↦ ?_, fun ⟨_, hQ⟩ ↦ noSemistaticArbitrage_of_calibrated hQ⟩
  rw [← quoteCalibratedMartingaleMeasures_terminalIndicator]
  refine (ftap_finite_quotedGains hS hP).mp ?_
  intro g hg
  obtain ⟨ψ, hψ, rfl⟩ := mem_terminalMarginalGains_iff.mp hg
  exact hNA ψ hψ

end MathFinLib
