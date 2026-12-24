/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.FTAP
public import MathFinLib.Probability.Laws.Entropy.Projection

/-!
# Semistatic trading and calibration on two dates

A predictable stock holding earns the existing martingale transform over one step.
A static terminal payoff is bought for its expectation under a prescribed terminal
law. A calibrated equivalent martingale measure prices both gains at zero.

## Main definitions

* `calibratedMartingaleMeasures`: equivalent martingale measures with the prescribed
  terminal marginal.
* `finiteEntropyCalibratedMartingaleMeasures`: the calibrated measures of finite
  relative entropy against the reference measure.
* `SemistaticStrategy`: a stock holding and a static payoff of the terminal stock.
* `NoSemistaticArbitrage`: absence of arbitrage for bounded predictable holdings and
  integrable static payoffs.
* `terminalIndicator`: the digital claim of a Borel event of the terminal price.

## Main results

* `isMinEntropy_calibratedMartingaleMeasures_iff`: the calibrated measure of least entropy as an
  entropy projection.
* `integrable_and_integral_semistaticGain`: a calibrated measure prices the gain of
  each admissible semistatic portfolio at zero.
* `noSemistaticArbitrage_of_calibrated`: an equivalent calibrated martingale measure
  rules out semistatic arbitrage.
* `map_eq_iff_integral_terminalIndicator`: matching every digital price fixes the terminal law.

## References

* [M. Nutz, J. Wiesel and L. Zhao, *Martingale Schrödinger Bridges and Optimal
  Semistatic Portfolios*][NutzWieselZhao2023], equations (1.2)–(1.5).

## Tags

semistatic trading, calibrated martingale measure, relative entropy, no arbitrage,
MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory InformationTheory

namespace MathFinLib

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The equivalent martingale measures under which the terminal price has law `ν`.
A prescribed initial marginal can be imposed by intersection with its map constraint. -/
def calibratedMartingaleMeasures (𝓕 : Filtration ℕ mΩ) (P : Measure Ω)
    (S : ℕ → Ω → ℝ) (ν : Measure ℝ) : Set (Measure Ω) :=
  {Q | IsEMM 𝓕 P S 1 Q ∧ Q.map (S 1) = ν}

/-- Calibrated equivalent martingale measures with finite relative entropy. -/
def finiteEntropyCalibratedMartingaleMeasures (𝓕 : Filtration ℕ mΩ) (P : Measure Ω)
    (S : ℕ → Ω → ℝ) (ν : Measure ℝ) : Set (Measure Ω) :=
  {Q ∈ calibratedMartingaleMeasures 𝓕 P S ν | klDiv Q P ≠ ⊤}

/-- A law of least entropy among the calibrated measures, in the sense of `IsMinEntropy`, is a
calibrated measure of finite entropy that minimises the real number `H(Q | P)` among those. The
measures in this set are equivalent to `P`, so a minimiser need not exist: the law of least entropy
among all calibrated martingale laws may charge less than `P`. -/
theorem isMinEntropy_calibratedMartingaleMeasures_iff {𝓕 : Filtration ℕ mΩ} {P Q : Measure Ω}
    {S : ℕ → Ω → ℝ} {ν : Measure ℝ} :
    IsMinEntropy (calibratedMartingaleMeasures 𝓕 P S ν) P Q ↔
      Q ∈ finiteEntropyCalibratedMartingaleMeasures 𝓕 P S ν ∧ IsMinOn (fun Q ↦ (klDiv Q P).toReal)
        (finiteEntropyCalibratedMartingaleMeasures 𝓕 P S ν) Q :=
  isMinEntropy_iff_isMinOn_toReal

/-- Holdings at the initial date and a static payoff of the terminal price. -/
structure SemistaticStrategy (Ω : Type*) where
  /-- Units of stock held from date zero to date one. -/
  holding : Ω → ℝ
  /-- The static position's terminal payoff as a function of the terminal price. -/
  payoff : ℝ → ℝ

/-- A predictable bounded holding and a measurable payoff integrable under the quoted law. -/
def SemistaticStrategy.Admissible (ψ : SemistaticStrategy Ω) (𝓕 : Filtration ℕ mΩ)
    (ν : Measure ℝ) : Prop :=
  StronglyMeasurable[𝓕 0] ψ.holding ∧ (∃ C, ∀ ω, ‖ψ.holding ω‖ ≤ C) ∧
    Measurable ψ.payoff ∧ Integrable ψ.payoff ν

/-- Trading gains plus the terminal static payoff less its initial purchase price,
all expressed in numéraire units. -/
noncomputable def SemistaticStrategy.gain (ψ : SemistaticStrategy Ω)
    (S : ℕ → Ω → ℝ) (ν : Measure ℝ) : Ω → ℝ :=
  fun ω ↦ martingaleTransform (fun _ ↦ ψ.holding) S 1 ω +
    (ψ.payoff (S 1 ω) - ∫ y, ψ.payoff y ∂ν)

/-- A nonnegative admissible semistatic gain is zero almost surely. -/
def NoSemistaticArbitrage (𝓕 : Filtration ℕ mΩ) (P : Measure Ω)
    (S : ℕ → Ω → ℝ) (ν : Measure ℝ) : Prop :=
  ∀ ψ : SemistaticStrategy Ω, ψ.Admissible 𝓕 ν →
    0 ≤ᵐ[P] ψ.gain S ν → ψ.gain S ν =ᵐ[P] 0

variable {𝓕 : Filtration ℕ mΩ} {P Q : Measure Ω} {S : ℕ → Ω → ℝ} {ν : Measure ℝ}

/-- Under a calibrated measure both the stock gain and the net static payoff are integrable
and have expectation zero. -/
theorem integrable_and_integral_semistaticGain
    (hQ : Q ∈ calibratedMartingaleMeasures 𝓕 P S ν)
    {ψ : SemistaticStrategy Ω} (hψ : ψ.Admissible 𝓕 ν) :
    Integrable (ψ.gain S ν) Q ∧ ∫ ω, ψ.gain S ν ω ∂Q = 0 := by
  obtain ⟨hQ, hmap⟩ := hQ
  have := hQ.isProb
  obtain ⟨hpred, ⟨C, hC⟩, hpay, hint⟩ := hψ
  have hd : martingaleTransform (fun _ ↦ ψ.holding) S 1 ∈ tradedGains 𝓕 S 1 :=
    martingaleTransform_mem_tradedGains
      (fun i hi ↦ Nat.lt_one_iff.mp hi ▸ hpred) ⟨C, fun _ _ ↦ hC⟩
  obtain ⟨hintD, hmeanD⟩ := hQ.integrable_and_integral_gains hd
  have hS : Measurable (S 1) := (hQ.adapted (t := 1) le_rfl).measurable.mono (𝓕.le 1) le_rfl
  have hintPay : Integrable (fun ω ↦ ψ.payoff (S 1 ω)) Q :=
    (integrable_map_measure hpay.aestronglyMeasurable hS.aemeasurable).mp (hmap ▸ hint)
  have hmeanPay : ∫ ω, ψ.payoff (S 1 ω) ∂Q = ∫ y, ψ.payoff y ∂ν :=
    (integral_map hS.aemeasurable hpay.aestronglyMeasurable).symm.trans
      (congrArg (integral · ψ.payoff) hmap)
  have hintStatic := hintPay.sub (integrable_const (∫ y, ψ.payoff y ∂ν))
  refine ⟨hintD.add hintStatic, ?_⟩
  have hsum := integral_add hintD hintStatic
  have hsub := integral_sub hintPay (integrable_const (∫ y, ψ.payoff y ∂ν))
  simp only [Pi.sub_apply] at hsum hsub
  unfold SemistaticStrategy.gain
  rw [hsum, hsub, hmeanD, hmeanPay, integral_const, probReal_univ, one_smul, sub_self, add_zero]

/-- A calibrated equivalent martingale measure rules out semistatic arbitrage.
A finite-entropy witness in particular belongs to the calibrated set. -/
theorem noSemistaticArbitrage_of_calibrated
    (hQ : Q ∈ calibratedMartingaleMeasures 𝓕 P S ν) :
    NoSemistaticArbitrage 𝓕 P S ν := by
  intro ψ hψ hnonneg
  obtain ⟨hint, hzero⟩ := integrable_and_integral_semistaticGain hQ hψ
  exact hQ.1.ac'.ae_le
    ((integral_eq_zero_iff_of_nonneg_ae (hQ.1.ac.ae_le hnonneg) hint).mp hzero)

/-- The digital paying one when the terminal value `X` lies in the Borel set `A`. -/
noncomputable def terminalIndicator (X : Ω → ℝ) (A : {s : Set ℝ // MeasurableSet s}) : Ω → ℝ :=
  fun ω ↦ A.1.indicator 1 (X ω)

/-- All Borel digital prices agree with the quoted masses exactly when the marginal agrees
with the quoted law. -/
theorem map_eq_iff_integral_terminalIndicator [IsFiniteMeasure Q] [IsFiniteMeasure ν]
    {X : Ω → ℝ} (hX : Measurable X) :
    Q.map X = ν ↔ ∀ A, (∫ ω, terminalIndicator X A ω ∂Q) = ν.real A.1 := by
  have hval (A : {s : Set ℝ // MeasurableSet s}) :
      (∫ ω, terminalIndicator X A ω ∂Q) = (Q.map X).real A.1 := by
    change (∫ ω, A.1.indicator (1 : ℝ → ℝ) (X ω) ∂Q) = _
    rw [← integral_map hX.aemeasurable
      (measurable_one.indicator A.2).aestronglyMeasurable, integral_indicator_one A.2]
  refine ⟨fun h A ↦ (hval A).trans (by rw [h]), fun h ↦ ?_⟩
  ext A hA
  have := Q.isFiniteMeasure_map X
  have hr : (Q.map X).real A = ν.real A := (hval ⟨A, hA⟩).symm.trans (h ⟨A, hA⟩)
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    congrArg ENNReal.ofReal hr

end MathFinLib
