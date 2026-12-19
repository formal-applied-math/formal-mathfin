/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.FTAP
public import Mathlib.InformationTheory.KullbackLeibler.Basic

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

## Main results

* `integrable_and_integral_semistaticGain`: a calibrated measure prices the gain of
  each admissible semistatic portfolio at zero.
* `noSemistaticArbitrage_of_calibrated`: an equivalent calibrated martingale measure
  rules out semistatic arbitrage.

## References

* [M. Nutz, J. Wiesel and L. Zhao, *Martingale Schrödinger Bridges and Optimal
  Semistatic Portfolios*][NutzWieselZhao2023], equations (1.2)–(1.3).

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

end MathFinLib
