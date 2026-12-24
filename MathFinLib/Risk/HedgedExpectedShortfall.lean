/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.ExpectedShortfall
public import MathFinLib.Risk.HedgedRisk

/-!
# Expected shortfall after hedging

The duality for coherent risk after hedging (`Risk/HedgedRisk.lean`) at expected shortfall: on a
finite probability space, the least `ES_α` left after trading the gains in `G` is the largest
expected loss over the pricing vectors `q` of `G` whose density against the physical law is at
most `(1 - α)⁻¹`, `q_ω ≤ (1 - α)⁻¹ P{ω}`. This is a good-deal upper price: the supremum runs over
only those pricing vectors that satisfy the cap.

When no pricing vector satisfies the cap, the capital is not bounded below
(`exists_gain_lt_of_not_nonempty`).

## Main results

* `MathFinLib.representingSet_expectedShortfall_inter`: the scenarios of `ES_α` that price the
  gains are the pricing vectors with density at most `(1 - α)⁻¹`.
* `MathFinLib.isGreatest_hedgedRisk_expectedShortfall`: the hedged expected shortfall is the
  largest expected loss over them.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §4.4 and §4.8

## Tags

expected shortfall, hedging, good-deal bound, pricing measure, density cap, MSC 91G70,
MSC 91G20, JEL G32, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Set

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] {α : ℝ}

/-- The scenarios of expected shortfall that price every gain at zero are the pricing vectors with
`q_ω ≤ (1 - α)⁻¹ P{ω}`. -/
theorem representingSet_expectedShortfall_inter (hα : α ∈ Ioo 0 1)
    (G : Submodule ℝ (Ω → ℝ)) :
    representingSet (fun L : Ω → ℝ ↦ expectedShortfall L P α) ∩ pricingProbVectorsForGains G =
      {q | q ∈ pricingProbVectorsForGains G ∧ ∀ ω, q ω ≤ (1 - α)⁻¹ * P.real {ω}} := by
  rw [representingSet_expectedShortfall P hα]
  ext q
  exact ⟨fun ⟨⟨_, _, hcap⟩, hq⟩ ↦ ⟨hq, hcap⟩, fun ⟨hq, hcap⟩ ↦ ⟨⟨hq.1, hq.2.1, hcap⟩, hq⟩⟩

/-- **Expected shortfall after hedging is a good-deal upper price.** If some pricing vector of the
gains has density at most `(1 - α)⁻¹` against `P`, the least `ES_α` of `H - g` over the gains
`g` is the largest expected loss `∑ q_ω H_ω` over those vectors. -/
theorem isGreatest_hedgedRisk_expectedShortfall (hα : α ∈ Ioo 0 1) {G : Submodule ℝ (Ω → ℝ)}
    (hN : ∃ q ∈ pricingProbVectorsForGains G, ∀ ω, q ω ≤ (1 - α)⁻¹ * P.real {ω}) (H : Ω → ℝ) :
    IsGreatest ((fun q ↦ ∑ ω, q ω * H ω) ''
        {q | q ∈ pricingProbVectorsForGains G ∧ ∀ ω, q ω ≤ (1 - α)⁻¹ * P.real {ω}})
      (hedgedRisk (fun L ↦ expectedShortfall L P α) G H) := by
  rw [← representingSet_expectedShortfall_inter P hα]
  refine isGreatest_hedgedRisk (expectedShortfall_isCoherentRiskMeasure hα) ?_ H
  rw [representingSet_expectedShortfall_inter P hα]
  exact hN

end MathFinLib
