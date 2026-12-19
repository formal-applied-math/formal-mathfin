/-
Copyright (c) 2026 Pavel Gusev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pavel Gusev
-/
module

public import MathFinLib.Pricing.RevealedMarket
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# A revealed value that is not integrable

A measure can price the market of a value revealed at a random time (`Market.revealed`,
`Pricing/RevealedMarket.lean`) up to every horizon while the value is not integrable under it.

The example is on `ℝ × Bool`, under the product `P` of the uniform law on `(0, 1]` and a fair
coin. The time of revelation is `θ = 1 / |u|` for the first coordinate `u`, which has an infinite
mean, and the value is the quote plus or minus the time, by the coin: `D = s₀ ± θ`. On the event
`{θ ≤ T}` the value is within `T` of the quote, so it is integrable there. Over each event
`{t < θ ≤ T}`, an event of the first coordinate on which the time is bounded, it has the quoted
mean, because the coin is independent of the first coordinate and has mean zero. For the
reference measure itself these are the conditions of `Market.isPricingMeasure_revealed_iff`, so
`P` prices its own revealed market up to every horizon; and `|D − s₀| = θ` is not integrable.

So the integrability of the value in `Market.integral_eq_of_isPricingMeasure_revealed` and
`Market.forall_isPricingMeasure_revealed_iff` is a hypothesis, not a consequence of the
pricing-measure property. It is a consequence when the negative part of the value is integrable
(`Market.integrable_of_isPricingMeasure_revealed_of_negPart`).

## Main results

* `Market.exists_isPricingMeasure_revealed_not_integrable`: for every quote and every rate there
  are a probability measure on `ℝ × Bool`, a measurable value and a measurable time such that the
  measure prices its revealed market up to every horizon and the value is not integrable.

## References

* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [Gulisashvili, *Asymptotic equivalence in Lee's moment formulas for the implied volatility and
  Piterbarg's conjecture*][Gulisashvili2010], Section 1 (the class `PF_∞`, for which the revealed
  market was built; the example is not in the paper)

## Tags

revealed value, random time of revelation, pricing measure, integrability, counterexample,
fair coin, MSC 91G20, MSC 60G44, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathFinLib.Market

/-- **A pricing measure does not make the value integrable.** For every quote `s₀` and rate `r`
there are a probability measure `P` on `ℝ × Bool`, a measurable value `D` and a measurable time
`θ` such that `P` prices the revealed market up to every horizon and `D` is not `P`-integrable.
In the proof `P` is the product of the uniform law on `(0, 1]` and a fair coin, the time is
`θ = 1 / |u|`, which has an infinite mean, and the value is the quote plus or minus the time, by
the coin: `D = s₀ ± θ`. On `{θ ≤ T}` the value is within `T` of the quote, and over each event
`{t < θ ≤ T}`, on which the time is bounded, it has the quoted mean because the coin has mean
zero, so `P` is a pricing measure up to `T` (`isPricingMeasure_revealed_of_integrableOn`); and
`|D − s₀| = θ` is not integrable. So the integrability of `D` in
`integral_eq_of_isPricingMeasure_revealed` is a hypothesis and not a consequence, where for a
value with an integrable negative part it is a consequence
(`integrable_of_isPricingMeasure_revealed_of_negPart`). -/
theorem exists_isPricingMeasure_revealed_not_integrable (s₀ r : ℝ) :
    ∃ (P : Measure (ℝ × Bool)) (D θ : ℝ × Bool → ℝ) (hD : Measurable D) (hθ : Measurable θ),
      IsProbabilityMeasure P ∧ (∀ T, (revealed P hD hθ s₀ r).IsPricingMeasure T P) ∧
        ¬Integrable D P := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  set ν : Measure Bool := bernoulliMeasure true false ⟨2⁻¹, by norm_num, by norm_num⟩
  have hε : ∫ b, (if b then (1 : ℝ) else -1) ∂ν = 0 := by
    rw [integral_bernoulliMeasure]
    norm_num
  have hεm : Measurable fun b : Bool ↦ if b then (1 : ℝ) else -1 := .of_discrete
  have hinv : Measurable fun u : ℝ ↦ |u|⁻¹ := continuous_abs.measurable.inv
  have hθ : Measurable fun z : ℝ × Bool ↦ |z.1|⁻¹ := hinv.comp measurable_fst
  have hD : Measurable fun z : ℝ × Bool ↦ s₀ + |z.1|⁻¹ * (if z.2 then (1 : ℝ) else -1) :=
    (hθ.mul (hεm.comp measurable_snd)).const_add s₀
  have habs (z : ℝ × Bool) : |(|z.1|⁻¹ * (if z.2 then (1 : ℝ) else -1))| = |z.1|⁻¹ := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (abs_nonneg _))]
    split_ifs <;> simp
  refine ⟨(volume.restrict (Set.Ioc (0 : ℝ) 1)).prod ν, _, _, hD, hθ, inferInstance, fun T ↦
    isPricingMeasure_revealed_of_integrableOn .rfl .rfl ?_ fun t _ ↦ ?_, fun h ↦ ?_⟩
  · -- on `{θ ≤ T}` the value is within `T` of the quote
    refine Measure.integrableOn_of_bounded (measure_ne_top _ _) hD.aestronglyMeasurable
      (M := |s₀| + T) ((ae_restrict_iff' (measurableSet_le hθ measurable_const)).2
        (.of_forall fun z (hz : |z.1|⁻¹ ≤ T) ↦ ?_))
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ((habs z).le.trans hz))
  · -- the mean over `{t < θ ≤ T}`, where the time is bounded: the coin has mean zero
    have hA : {z : ℝ × Bool | (t : ℝ) < |z.1|⁻¹ ∧ |z.1|⁻¹ ≤ T}
        = {u : ℝ | (t : ℝ) < |u|⁻¹ ∧ |u|⁻¹ ≤ T} ×ˢ Set.univ := by
      ext z
      simp
    have hAm : MeasurableSet ({u : ℝ | (t : ℝ) < |u|⁻¹ ∧ |u|⁻¹ ≤ T} ×ˢ (Set.univ : Set Bool)) :=
      ((measurableSet_lt measurable_const hinv).inter
        (measurableSet_le hinv measurable_const)).prod .univ
    have hbdd : IntegrableOn (fun z : ℝ × Bool ↦ |z.1|⁻¹ * (if z.2 then (1 : ℝ) else -1))
        ({u : ℝ | (t : ℝ) < |u|⁻¹ ∧ |u|⁻¹ ≤ T} ×ˢ Set.univ)
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod ν) :=
      Measure.integrableOn_of_bounded (measure_ne_top _ _)
        (hθ.mul (hεm.comp measurable_snd)).aestronglyMeasurable (M := T)
        ((ae_restrict_iff' hAm).2 (.of_forall fun z hz ↦ by
          rw [Real.norm_eq_abs, habs]
          exact hz.1.2))
    rw [hA, integral_add (integrable_const s₀).integrableOn hbdd, setIntegral_const,
      setIntegral_prod_mul (fun u : ℝ ↦ |u|⁻¹) (fun b : Bool ↦ if b then (1 : ℝ) else -1),
      setIntegral_univ, hε, mul_zero, add_zero, smul_eq_mul, mul_comm]
  · -- `|D − s₀| = 1 / |u|` is not integrable on `(0, 1]`
    have h1 : Integrable (fun z : ℝ × Bool ↦ ‖z.1⁻¹‖)
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod ν) :=
      (h.sub (integrable_const s₀)).norm.congr (.of_forall fun z ↦ by
        simp only [Pi.sub_apply, add_sub_cancel_left, Real.norm_eq_abs, habs, abs_inv])
    have h2 : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Set.Ioc 0 1) :=
      (integrable_norm_iff measurable_inv.aestronglyMeasurable).1
        (h1.of_comp_fst (IsProbabilityMeasure.ne_zero ν))
    exact (intervalIntegrable_inv_iff.1
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 h2)).elim zero_ne_one
        (· Set.left_mem_uIcc)

end MathFinLib.Market
