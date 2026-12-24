/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Drift and noise of a price, for a trader who sees less

Under a pricing law the discounted value `S` of a position is a supermartingale for the information
of the whole market. A trader works under the real-world law and sees less than the market. Can the
trader still split `S` into a drift and a noise?

Yes (`exists_drift_and_noise`). A càdlàg supermartingale is a semimartingale, and by the theorem of
Bichteler and Dellacherie the semimartingales are the processes against which small positions have
gains bounded in probability. This property does not see a change to an absolutely continuous law,
nor a smaller filtration. So `S` is, for the trader, a local martingale plus a process of finite
variation.

The same theorem says what goes wrong otherwise. If a càdlàg price is not a semimartingale, finitely
many trades at fixed dates, with positions between `-1` and `1`, reach any given gain or loss with a
probability that stays away from `0` (`exists_position_of_not_isSemimartingale`).

The theorem says that drift and noise exist. It does not say how large they are, and the split is
not unique. The second statement speaks of a gain or a loss, so it is no arbitrage. The filtrations
satisfy the usual conditions, and trading is free.

## Main results

* `exists_drift_and_noise`: the decomposition for the trader's law and information.
* `exists_position_of_not_isSemimartingale`: trading in a price which is no semimartingale.

## References

* [M. Beiglböck, W. Schachermayer and B. Veliyev, *A direct proof of the Bichteler–Dellacherie
  theorem and connections to arbitrage*][BeiglbockSchachermayerVeliyev2011]

## Tags

drift, partial information, change of measure, semimartingale, Bichteler–Dellacherie theorem,
JEL G14, MSC 60G48
-/

@[expose] public section

namespace MathFinLib.Examples.DriftAndNoise

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- **Drift and noise under the real-world law, for a trader who sees less.** Let the discounted
value `S` of a self-financing position with càdlàg paths be a supermartingale under a pricing law
`Q`, for the information `𝓕` of the market. Let `P ≪ Q` be the real-world law. A trader observes
`S`, but only the information `𝓖 ≤ 𝓕`. Then `S` is, for this trader and under `P`, its start plus a
local martingale (the noise) plus a process with paths of locally bounded variation (the drift). -/
theorem exists_drift_and_noise {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {𝓕 𝓖 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete Q]
    [𝓕.IsRightContinuous] [𝓖.IsComplete P] [𝓖.IsRightContinuous] {S : ℝ≥0 → Ω → ℝ}
    (hS : Supermartingale S 𝓕 Q) (hc : ∀ ω, IsCadlag (S · ω)) (hPQ : P ≪ Q) (h𝓖 : 𝓖 ≤ 𝓕)
    (ha : StronglyAdapted 𝓖 S) :
    ∃ M A : ℝ≥0 → Ω → ℝ, IsLocalMartingale M 𝓖 P ∧ IsCadlagFiniteVariation 𝓖 A ∧
      ∀ t ω, S t ω = S 0 ω + M t ω + A t ω := by
  obtain ⟨-, M, A, hM, -, -, -, hA, h⟩ :=
    (((isSemimartingale_of_supermartingale hS hc).isIntegrator.of_absolutelyContinuous hPQ).of_le
      h𝓖 ha).isSemimartingale
  exact ⟨M, A, hM, hA, h⟩

/-- **A price which is no semimartingale lets small positions run up large gains.** If the adapted
càdlàg price `S` is not a semimartingale, then for some horizon `T` and some `ε > 0` there are, for
each target `R`, finitely many trades at fixed dates, with positions between `-1` and `1`, whose
gain or loss at `T` is at least `R` with a probability of more than `ε`. -/
theorem exists_position_of_not_isSemimartingale {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    {S : ℝ≥0 → Ω → ℝ} (ha : StronglyAdapted 𝓕 S) (hc : ∀ ω, IsCadlag (S · ω))
    (hS : ¬IsSemimartingale 𝓕 P S) : ∃ T : ℝ≥0, ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ R : ℝ≥0,
      ∃ V : SimpleProcess ℝ 𝓕, (∀ t ω, |V t ω| ≤ 1) ∧ ε < P {ω | R ≤ ‖simpleInt V S T ω‖ₑ} := by
  simpa only [isSemimartingale_iff_bounded_in_probability ha hc, IsBoundedInProbability, not_forall,
    not_exists, not_le, exists_prop] using hS

end MathFinLib.Examples.DriftAndNoise
