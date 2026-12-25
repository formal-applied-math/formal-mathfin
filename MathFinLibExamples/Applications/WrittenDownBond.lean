/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# A bond that is written down at every credit event

A bond promises `1` at the date `T`. Credit events arrive as a Poisson random measure `N` with
intensity `dt ν(dx)`, and an event with the mark `x ≥ 0` multiplies the claim by `exp (-x)`: the
holder loses the fraction `1 - exp (-x)` and the bond goes on. So the payment is

`exp (-∑ x)`, the sum over the events up to `T`.

There may be infinitely many small losses in finite time (`ν` need not be finite). With interest at
zero and `P` the pricing law, what is the bond worth, and what is its credit spread?

The payment is the Laplace functional of `N` at a function of the mark, so the price is
`exp (-s T)` with

`s = ∫ (1 - exp (-x)) ν(dx)`,

the rate of the events weighted with the fraction lost. This is the rule "spread = hazard rate ×
loss" for a claim which keeps a fraction of its value at each event. If events come at the rate of
2% a year and each one halves the claim, the spread is 1%. The model is not empty: for every
`σ`-finite `ν` there is such an `N`.

**Limits.** The two numbers 2% and one half are chosen for illustration and come from no market.
Interest is zero, the rate of the events does not change with time, and that `P` is the pricing law
is assumed. No strategy which pays the claim is constructed.

## Main results

* `lintegral_payment`: the price `exp (-s T)`, for every σ-finite `ν`, also if `s` is infinite.
* `lintegral_payment_halving`: 2% a year, half is lost at each event, five years: `exp (-1/20)`.
* `exists_market`: there is a probability space with such events.

## References

* [G. Last and M. Penrose, *Lectures on the Poisson Process*][LastPenrose2017], Theorem 3.9

## Tags

credit spread, recovery, multiple defaults, Laplace functional, Poisson random measure,
JEL G12, MSC 60G55, MSC 91G40
-/

@[expose] public section

namespace MathFinLib.Examples.WrittenDownBond

open MeasureTheory ProbabilityTheory Set MathFinLib
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure ℝ≥0} [SigmaFinite ν]

/-- The payment at `T`: at each event with the mark `x` the claim is multiplied by `exp (-x)`. It is
`0` if the marks have an infinite sum. -/
noncomputable def payment (N : PoissonRandomMeasure P ν) (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  EReal.exp (-(∫⁻ z in Ioc (0 : ℝ) T ×ˢ univ, (z.2 : ℝ≥0∞) ∂N.N ω : ℝ≥0∞))

/-- The spread: the rate of the events, weighted with the fraction which is lost. -/
noncomputable def spread (ν : Measure ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ x, (1 - EReal.exp (-((x : ℝ≥0∞) : EReal))) ∂ν

/-- **The price is `exp (-s T)`** for the spread `s = ∫ (1 - exp (-x)) ν(dx)`. -/
theorem lintegral_payment (N : PoissonRandomMeasure P ν) (T : ℝ≥0) :
    ∫⁻ ω, payment N T ω ∂P = EReal.exp (-((T * spread ν : ℝ≥0∞) : EReal)) := by
  have h := (N.isPoissonRandomMeasure.restrict
    ((measurableSet_Ioc (a := (0 : ℝ)) (b := T)).prod .univ)).lintegral_exp_neg_lintegral
      (f := fun z ↦ (z.2 : ℝ≥0∞)) (by fun_prop)
  refine h.trans ?_
  have h1 : Ioc (0 : ℝ) T ⊆ Ici 0 := fun x hx ↦ hx.1.le
  rw [referenceIntensity, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_restrict_of_subset h1, lintegral_prod _ (by fun_prop)]
  simp [spread, mul_comm]

/-- Events at the rate of 2% a year, each one with the mark `log 2`: the claim is halved. -/
noncomputable def halving : Measure ℝ≥0 :=
  ENNReal.ofReal (1 / 50) • Measure.dirac (Real.log 2).toNNReal

instance : IsFiniteMeasure halving :=
  ⟨by simp [halving]⟩

lemma spread_halving : spread halving = ENNReal.ofReal (1 / 100) := by
  have h : EReal.exp (-(((Real.log 2).toNNReal : ℝ≥0∞) : EReal)) = ENNReal.ofReal (1 / 2) := by
    change EReal.exp (-((ENNReal.ofReal (Real.log 2) : ℝ≥0∞) : EReal)) = _
    rw [EReal.coe_ennreal_ofReal, max_eq_left (Real.log_nonneg one_le_two), ← EReal.coe_neg,
      EReal.exp_coe, Real.exp_neg, Real.exp_log two_pos, one_div]
  rw [spread, halving, lintegral_smul_measure, lintegral_dirac' _ (by fun_prop), h, smul_eq_mul,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- **A numerical case.** Events come at the rate of 2% a year, and each one halves the claim. The
price of the promise of `1` in five years is `exp (-1/20)`: the spread is 1% a year. -/
theorem lintegral_payment_halving (N : PoissonRandomMeasure P halving) :
    ∫⁻ ω, payment N 5 ω ∂P = ENNReal.ofReal (Real.exp (-(1 / 20))) := by
  have h : ((5 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (1 / 100) = ENNReal.ofReal (1 / 20) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [lintegral_payment, spread_halving, h, EReal.coe_ennreal_ofReal, max_eq_left (by norm_num),
    ← EReal.coe_neg, EReal.exp_coe]

/-- **The model is not empty**: for every `σ`-finite `ν` there is a probability space with such
credit events. -/
theorem exists_market (ν : Measure ℝ≥0) [SigmaFinite ν] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : PoissonRandomMeasure P ν), ∀ T : ℝ≥0,
        ∫⁻ ω, payment N T ω ∂P = EReal.exp (-((T * spread ν : ℝ≥0∞) : EReal)) := by
  obtain ⟨Ω, mΩ, P, hP, ⟨N⟩⟩ := exists_poissonRandomMeasure ν
  exact ⟨Ω, mΩ, P, hP, N, lintegral_payment N⟩

end MathFinLib.Examples.WrittenDownBond
