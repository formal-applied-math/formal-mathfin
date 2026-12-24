/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# How likely does a trader with a credit line reach a profit target?

A trader may lose at most `L` at any time up to `T` and wants to end with a gain of `G`. The prices
may jump, and the strategy may be any predictable one which is integrable against them. How likely
is success under the pricing law?

At most `L / (L + G)` (`measureReal_target_le`). With a credit line of 1 and a target of 99 this is
one percent. A strategy which reaches the target more often must risk more than `L`. The bound uses
the lemma of Ansel and Stricker: an admissible gain is a supermartingale, so its mean at `T` is at
most `0`.

The probability is that of the pricing law. The bound says nothing about the real-world law, and it
does not say that a strategy attains it. Trading is free.

## Main results

* `measureReal_target_le`: the bound on the probability of reaching the target.

## References

* [J.-P. Ansel and C. Stricker, *Couverture des actifs contingents et prix
  maximum*][AnselStricker1994]

## Tags

credit line, admissible strategy, profit target, σ-martingale, supermartingale, jump, JEL G11,
MSC 60G44
-/

@[expose] public section

namespace MathFinLib.Examples.CreditLineTarget

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **How likely a trader with a credit line reaches a profit target.** Let the prices `S i` be
σ-martingales under the pricing law `P`, for example local martingales with jumps, and let `Y` be
the gain of a strategy `H`, traded in continuous time. If the loss never exceeds the credit line `L`
up to the time `T`, then the gain at `T` is at least `G` with a probability of at most
`L / (L + G)`. -/
theorem measureReal_target_le {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] {S : ι → ℝ≥0 → Ω → ℝ}
    {H : ι → ℝ≥0 × Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ} (hS : ∀ i, IsSigmaMartingale 𝓕 P (S i))
    (hY : IsVectorIntegral 𝓕 P S H Y) {T : ℝ≥0} {L G : ℝ} (hG : 0 < G)
    (hb : ∀ᵐ ω ∂P, ∀ t ≤ T, -L ≤ Y t ω) : P.real {ω | G ≤ Y T ω} ≤ L / (L + G) := by
  have hL : 0 ≤ L := by
    obtain ⟨ω, h, h0⟩ := (hb.and hY.zero_ae_eq).exists
    linarith [h 0 zero_le]
  obtain ⟨hi, h0⟩ := hY.integrable_and_integral_nonpos hS (integrable_const (-L)) hb
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω ↦ Y T ω + L)
    (hb.mono fun ω h ↦ show 0 ≤ Y T ω + L by linarith [h T le_rfl]) (hi.add (integrable_const L))
    (L + G)
  rw [integral_add hi (integrable_const L), integral_const, probReal_univ, one_smul] at h1
  have e : {ω | L + G ≤ Y T ω + L} = {ω | G ≤ Y T ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [e] at h1
  rw [le_div_iff₀ (by linarith), mul_comm]
  linarith

end MathFinLib.Examples.CreditLineTarget
