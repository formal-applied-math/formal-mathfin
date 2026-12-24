/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.StoppedMartingaleTests
public import MathFinLib.Probability.Martingales.MartingaleLawUniqueness

/-!
# Existence, uniqueness and the trading span

For a bounded family of martingale tests, absence of a positive element in the
weak-star closed cone gives existence. Density of the trading span in `L¹` of
every consistent law gives uniqueness. Both statements apply to the stopped
coordinates of a locally bounded process. For continuous paths the stopping times
are first exits from balls. A single claim can have an agreed value without market
completeness.

All the closures here use finite linear combinations of gains on past events. The
weak-star closure is taken after allowing disposal. The `L¹` closure includes cash
and excludes disposal.

## Main results

* `existsUnique_equivalent_martingale_iff_weakStarClosure_and_dense` combines separation
  and density for arbitrary trading dates.
* `existsUnique_equivalent_local_martingale_iff_continuous` applies this to continuous prices.
* `existsUnique_local_price_iff_mem_closure_tradingSpan` tests price agreement for one claim.

## References

* [D. M. Kreps, *Arbitrage and equilibrium in economies with infinitely many
  commodities*][Kreps1981]
* [J. Jacod and M. Yor, *Étude des solutions extrémales et représentation intégrale des
  solutions pour certains problèmes de martingales*][JacodYor1977]
* [R. G. Douglas, *On extremal measures and subspace density*][Douglas1964]

## Tags

asset pricing, martingale laws, completeness, trading span, JEL G13, MSC 60G44, MSC 46E30
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

variable {Ω J ι : Type*} {m : MeasurableSpace Ω} [Preorder ι]
    {𝓕 : Filtration ι m} {X : J → ι → Ω → ℝ} {P : Measure Ω}

/-- **Both fundamental theorems for bounded coordinates.** Existence and uniqueness
together amount to a condition on the weak-star closed cone under `P` and one on the
trading span under each equivalent martingale law. -/
theorem existsUnique_equivalent_martingale_iff_weakStarClosure_and_dense
    [IsProbabilityMeasure P] (ha : ∀ j, StronglyAdapted 𝓕 (X j))
    (hb : ∀ j t, ∃ C : ℝ, ∀ᵐ ω ∂P, ‖X j t ω‖ ≤ C) :
    (∃! Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧ ∀ j, Martingale (X j) 𝓕 Q) ↔
    (∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ Lp.weakStarClosure
      {x | ∃ g ∈ Submodule.span ℝ (𝓕.elementaryIncrements X P), x ≤ g} → f = 0) ∧
    ∀ (Q : Measure Ω) (_ : IsProbabilityMeasure Q), Q ≪ P → P ≪ Q →
      (∀ j, Martingale (X j) 𝓕 Q) → Dense (𝓕.tradingSpan X Q : Set (Lp ℝ 1 Q)) := by
  have h := exists_equivalent_martingale_iff_weakStarClosure ha hb
  exact ⟨fun hu ↦ ⟨h.mp hu.exists,
    (existsUnique_equivalent_martingale_iff_dense_tradingSpan hu.exists).mp hu⟩,
    fun hd ↦ (existsUnique_equivalent_martingale_iff_dense_tradingSpan (h.mpr hd.1)).mpr hd.2⟩

end MeasureTheory

namespace ProbabilityTheory

variable {Ω J ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι]
    {𝓕 : Filtration ι m} {τ : J → ℕ → Ω → WithTop ι} {S : J → ι → Ω → ℝ}

/-- **Both fundamental theorems with supplied localizers.** The local martingale
law may originally use different stopping times. Both tests on the right use the
same supplied coordinates. -/
theorem existsUnique_equivalent_local_martingale_iff_stopped
    (ha : ∀ j, StronglyAdapted 𝓕 (S j))
    (hc : ∀ j ω, IsRightContinuous (S j · ω))
    (hτ : ∀ j, IsLocalizingSequence 𝓕 (τ j) P)
    (hb : ∀ j n t, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ s ≤ t,
      ‖stoppedProcess (fun u ↦ {ω | ⊥ < τ j n ω}.indicator (S j u)) (τ j n) s ω‖ ≤ C) :
    (∃! Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ j, Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 (S j) Q) ↔
    (∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ Lp.weakStarClosure
      {x | ∃ g ∈ Submodule.span ℝ (𝓕.elementaryIncrements (stoppedFamily S τ) P), x ≤ g} → f = 0) ∧
    ∀ (Q : Measure Ω) (_ : IsProbabilityMeasure Q), Q ≪ P → P ≪ Q →
      (∀ j, Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 (S j) Q) →
        Dense (𝓕.tradingSpan (stoppedFamily S τ) Q : Set (Lp ℝ 1 Q)) := by
  have hz := stronglyAdapted_stoppedFamily ha hc hτ
  have hZ (k : J × ℕ) (t) : ∃ C : ℝ, ∀ᵐ ω ∂P, ‖stoppedFamily S τ k t ω‖ ≤ C := by
    obtain ⟨C, hC⟩ := hb k.1 k.2 t
    exact ⟨C, hC.mono fun _ hω ↦ hω t le_rfl⟩
  refine Iff.trans ?_ (Iff.trans
    (existsUnique_equivalent_martingale_iff_weakStarClosure_and_dense hz hZ) ?_)
  · refine existsUnique_congr fun Q ↦ and_congr_right fun hQ ↦ and_congr_right fun hQP ↦ ?_
    exact and_congr_right fun _ ↦ locally_martingale_iff_martingale_stoppedFamily hQP ha hc hτ hb
  · refine and_congr_right fun _ ↦ forall_congr' fun Q ↦ forall_congr' fun hQ ↦ ?_
    refine forall_congr' fun hQP ↦ forall_congr' fun _ ↦ ?_
    rw [locally_martingale_iff_martingale_stoppedFamily hQP ha hc hτ hb]

/-- **Both fundamental theorems for continuous paths.** Stop at the first time
an asset reaches each absolute level `n`. No integrability or uniform price bound
under the reference law is needed. -/
theorem existsUnique_equivalent_local_martingale_iff_continuous
    {I : Type*} [ConditionallyCompleteLinearOrderBot I] [TopologicalSpace I]
    [OrderTopology I] [SecondCountableTopology I] [DenselyOrdered I]
    {𝓖 : Filtration I m} {X : J → I → Ω → ℝ}
    (ha : ∀ j, StronglyAdapted 𝓖 (X j)) (hc : ∀ j ω, Continuous (fun t ↦ X j t ω)) :
    (∃! Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ j, IsLocalMartingale (X j) 𝓖 Q) ↔
    let Z := exitFamily X
    (∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ Lp.weakStarClosure
      {x | ∃ g ∈ Submodule.span ℝ (𝓖.elementaryIncrements Z P), x ≤ g} → f = 0) ∧
    ∀ (Q : Measure Ω) (_ : IsProbabilityMeasure Q), Q ≪ P → P ≪ Q →
      (∀ j, IsLocalMartingale (X j) 𝓖 Q) →
        Dense (𝓖.tradingSpan Z Q : Set (Lp ℝ 1 Q)) := by
  refine Iff.trans ?_ (Iff.trans
    (existsUnique_equivalent_martingale_iff_weakStarClosure_and_dense
      (exitFamily_properties ha hc).1 (exitFamily_ae_bounded P ha hc)) ?_)
  · exact existsUnique_congr fun Q ↦ and_congr_right fun hQ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ isLocalMartingale_iff_martingale_exitFamily ha hc
  · refine and_congr_right fun _ ↦ forall_congr' fun Q ↦ forall_congr' fun hQ ↦ ?_
    refine forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
    rw [isLocalMartingale_iff_martingale_exitFamily ha hc]

omit [IsProbabilityMeasure P] in
/-- **Price agreement for a single claim under local martingale laws.** The
criterion tests approximation of only the specified claim by cash and stopped
gains in each law's `L¹` norm. -/
theorem existsUnique_local_price_iff_mem_closure_tradingSpan
    (ha : ∀ j, StronglyAdapted 𝓕 (S j))
    (hc : ∀ j ω, IsRightContinuous (S j · ω))
    (hτ : ∀ j, IsLocalizingSequence 𝓕 (τ j) P)
    (hb : ∀ j n t, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ s ≤ t,
      ‖stoppedProcess (fun u ↦ {ω | ⊥ < τ j n ω}.indicator (S j u)) (τ j n) s ω‖ ≤ C)
    (hex : ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ j, Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 (S j) Q) (f : Ω → ℝ) :
    (∃! a : ℝ, ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P → P ≪ Q →
      (∀ j, Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 (S j) Q) →
        Integrable f Q ∧ (∫ ω, f ω ∂Q) = a) ↔
    ∀ (Q : Measure Ω) (_ : IsProbabilityMeasure Q), Q ≪ P → P ≪ Q →
      (∀ j, Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 (S j) Q) →
        ∃ g ∈ closure (𝓕.tradingSpan (stoppedFamily S τ) Q : Set (Lp ℝ 1 Q)), g =ᵐ[Q] f := by
  obtain ⟨R, hR, hr, hr', hm⟩ := hex
  have hM := (locally_martingale_iff_martingale_stoppedFamily hr ha hc hτ hb).mp hm
  refine Iff.trans ?_ (Iff.trans (existsUnique_price_iff_mem_closure_tradingSpan
    (P := P) ⟨R, hR, hr, hr', hM⟩ f) ?_)
  · refine existsUnique_congr fun a ↦ forall_congr' fun Q ↦ forall_congr' fun hQ ↦ ?_
    refine forall_congr' fun hQP ↦ forall_congr' fun _ ↦ ?_
    rw [locally_martingale_iff_martingale_stoppedFamily hQP ha hc hτ hb]
  · refine forall_congr' fun Q ↦ forall_congr' fun hQ ↦ forall_congr' fun hQP ↦ ?_
    refine forall_congr' fun _ ↦ ?_
    rw [locally_martingale_iff_martingale_stoppedFamily hQP ha hc hτ hb]

end ProbabilityTheory
