/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# One book for two claims needs no more capital

A bank sells claims due at the time `T` and wants to be safe in every state. With the capital `x` it
is safe for the claim `f ≥ 0` if some admissible strategy has a final gain `g` with `f ≤ x + g`.
There is a least such capital, if there is one at all and no free lunch with vanishing risk
(`exists_isLeast_superhedge_admissibleGains`). Two desks sell the claims `f₁` and `f₂`, and each
holds the least capital for its own claim. Does the bank need more, or less, if it hedges both
claims in one book?

It never needs more: the least capital for `f₁ + f₂` exists and is at most the sum of the two
(`exists_isLeast_coveringCapitals_add`). The two strategies which belong to the least capitals can
be run together, and nothing has to be added for safety.

Prices may jump and need not be locally bounded. The theorem gives no formula for the capitals, and
it does not say when one book needs strictly less. Trading is free.

## Main results

* `exists_isLeast_coveringCapitals_add`: the least capital for two claims in one book.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]

## Tags

superhedging price, subadditivity, admissible strategy, Fatou closed, no free lunch with vanishing
risk, jump, JEL G13, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.Examples.CheapestSuperhedge

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m} {S : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {f h : Ω → ℝ}

/-- The initial capitals which cover the claim `f` at the time `T` with an admissible strategy. -/
def coveringCapitals (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (S : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (f : Ω → ℝ) : Set ℝ :=
  {x | ∃ g ∈ admissibleGains 𝓕 P S T, f ≤ᵐ[P] fun ω ↦ x + g ω}

/-- **One book for two claims needs no more capital.** Let the prices of finitely many assets have
no free lunch with vanishing risk, for a finite nonzero measure and a complete filtration. If some
capital covers the claim `f ≥ 0` and some capital covers `h ≥ 0`, then there are least capitals `x`
for `f`, `y` for `h` and `z` for `f + h`, and `0 ≤ z ≤ x + y`. -/
theorem exists_isLeast_coveringCapitals_add [IsFiniteMeasure P] [NeZero P] [𝓕.IsComplete P]
    (hn : Payoff.NoFreeLunchVanishingRisk P (admissibleGains 𝓕 P S T))
    (hfm : AEStronglyMeasurable f P) (hf : 0 ≤ᵐ[P] f) (hhm : AEStronglyMeasurable h P)
    (hh : 0 ≤ᵐ[P] h) (hfc : (coveringCapitals 𝓕 P S T f).Nonempty)
    (hhc : (coveringCapitals 𝓕 P S T h).Nonempty) :
    ∃ x y z, IsLeast (coveringCapitals 𝓕 P S T f) x ∧ IsLeast (coveringCapitals 𝓕 P S T h) y ∧
      IsLeast (coveringCapitals 𝓕 P S T (f + h)) z ∧ 0 ≤ z ∧ z ≤ x + y := by
  have hS := isIntegrator_of_mem_admissibleGains hfc.some_mem.choose_spec.1
  obtain ⟨x, -, hx⟩ := exists_isLeast_superhedge_admissibleGains hn hfm hf hfc
  obtain ⟨y, -, hy⟩ := exists_isLeast_superhedge_admissibleGains hn hhm hh hhc
  -- the two cheapest strategies together
  have hxy : x + y ∈ coveringCapitals 𝓕 P S T (f + h) := by
    obtain ⟨g₁, hg₁, h₁⟩ := hx.1
    obtain ⟨g₂, hg₂, h₂⟩ := hy.1
    refine ⟨g₁ + g₂, (admissibleGainsCone hS T).add_mem hg₁ hg₂, ?_⟩
    filter_upwards [h₁, h₂] with ω h₃ h₄
    exact (add_le_add h₃ h₄).trans_eq (add_add_add_comm x (g₁ ω) y (g₂ ω))
  obtain ⟨z, hz0, hz⟩ := exists_isLeast_superhedge_admissibleGains hn (hfm.add hhm)
    (by filter_upwards [hf, hh] with ω h₃ h₄ using add_nonneg h₃ h₄) ⟨_, hxy⟩
  exact ⟨x, y, z, hx, hy, hz, hz0, hz.2 hxy⟩

end MathFinLib.Examples.CheapestSuperhedge
