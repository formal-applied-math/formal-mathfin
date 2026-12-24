/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Which of two markets hedges more

Two desks trade in different markets on the same probability space: the assets, the dates and the
information may differ. When can the second desk superhedge, from the same capital, every
nonnegative claim that the first desk can superhedge?

The answer needs only the equivalent martingale measures. It is yes exactly when every equivalent
martingale measure of the second market is a limit in total variation of equivalent martingale
measures of the first. One direction is the superhedging duality. The other is the bipolar theorem:
the claims of the first market determine the closure of its martingale measures.

The markets are frictionless with finitely many assets and dates and have no arbitrage. The
criterion compares capital one, and by scaling every positive capital. It says nothing about claims
which are not bounded below.

## Main results

* `forall_superhedges_iff`: the comparison of two markets by their martingale measures.

## References

* [W. Brannath and W. Schachermayer, *A bipolar theorem for
  L⁰₊(Ω, F, P)*][BrannathSchachermayer1999]
* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete
  Time*][FollmerSchied], §7.3

## Tags

superhedging, equivalent martingale measure, bipolar theorem, incomplete market, total variation,
JEL G13, MSC 91G20, MSC 46A20
-/

@[expose] public section

namespace MathFinLib.Examples.MarketComparison

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {Ω F G : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G] {𝓕 𝓖 : Filtration ℕ mΩ} {S : ℕ → Ω → F} {U : ℕ → Ω → G}
  {T N : ℕ}

/-- Every nonnegative claim superhedged from capital one in the market `S` is superhedged from
capital one in the market `U` if and only if the density of each equivalent martingale measure of
`U` is a limit in `L¹` of densities of equivalent martingale measures of `S`. -/
theorem forall_superhedges_iff (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t))
    (hNS : NoArbitrage 𝓕 P S T) (hU : ∀ t ≤ N, StronglyMeasurable[𝓖 t] (U t))
    (hNU : NoArbitrage 𝓖 P U N) :
    (∀ X ∈ nonnegL0 P, PredictablySuperhedges 𝓕 P S T X (fun _ ↦ 1) →
      PredictablySuperhedges 𝓖 P U N X fun _ ↦ 1) ↔
      ∀ Y ∈ lawDensities P {R | IsEMM 𝓖 P U N R}, ∃ Z : ℕ → Ω → ℝ,
        (∀ n, Z n ∈ lawDensities P {Q | IsEMM 𝓕 P S T Q}) ∧
          Tendsto (fun n ↦ eLpNorm (Z n - Y) 1 P) atTop (𝓝 0) := by
  have h1 := isSuperhedgingPair_isEMM hS hNS
  have h2 := isSuperhedgingPair_isEMM hU hNU
  rw [← polarL0_lawDensities_subset_iff convex_setOf_isEMM (fun _ hQ ↦ hQ.isProb)
    fun _ (hR : IsEMM 𝓖 P U N _) ↦ hR.isProb, ← h1.setOf_eq_polarL0, ← h2.setOf_eq_polarL0]
  constructor
  · rintro h X ⟨hX, _, ⟨φ, hφ, rfl⟩, hle⟩
    obtain ⟨ψ, hψ, h3⟩ := h X hX ⟨φ, hφ, hle⟩
    exact ⟨hX, _, ⟨ψ, hψ, rfl⟩, h3⟩
  · rintro h X hX ⟨φ, hφ, hle⟩
    obtain ⟨-, _, ⟨ψ, hψ, rfl⟩, h3⟩ := h ⟨hX, _, ⟨φ, hφ, rfl⟩, hle⟩
    exact ⟨ψ, hψ, h3⟩

end MathFinLib.Examples.MarketComparison
