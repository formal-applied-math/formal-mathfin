/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.KrepsYan
public import MathFinLib.Probability.Martingales.TradingSpan
public import MathFinLib.Probability.Martingales.BoundedLocalMartingale
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LocalProperty

/-!
# Common martingale probabilities for arbitrary trading dates

Take any family of adapted real processes, each essentially bounded at each date. A
test is a single increment multiplied by the indicator of an event known at the earlier
date. Its linear span permits finitely many dates, coordinates, and observable events per
trade. No fixed grid, bound on the number of trades or finite index set is required.

There is an equivalent probability under which every process is a martingale if and
only if the weak-star closure of bounded payoffs dominated by sums of tests contains
no nonzero nonnegative payoff. This is the no-free-lunch condition, using the actual
`σ(L∞, L¹)` topology. A second application uses an increasing sequence of stopping
times and gives a common law for the stopped processes.

## Main definitions

* `Filtration.elementaryIncrements` takes the essentially bounded representatives of
  `Filtration.eventIncrements` under the reference measure.

## Main results

* `martingale_iff_integral_elementaryIncrements_eq_zero` tests the martingale property.
* `exists_equivalent_martingale_iff_weakStarClosure` characterises a common equivalent law
  by separation of the downward closed trading cone.

## References

* [D. M. Kreps, *Arbitrage and equilibrium in economies with infinitely many
  commodities*][Kreps1981]
* [W. Schachermayer, *Introduction to the Mathematics of Financial Markets*][Schachermayer2000],
  Section 4

## Tags

elementary trades, martingale measure, Kreps–Yan, MSC 46E30, MSC 60G44, JEL G13
-/

@[expose] public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

variable {Ω J ι : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [Preorder ι]
    {𝓕 : Filtration ι m} {X : J → ι → Ω → ℝ}

/-- Increments of individual coordinates restricted to events observed before the
increment. An element of `Lp` represents the payoff up to null sets of `P`. -/
def Filtration.elementaryIncrements (𝓕 : Filtration ι m)
    (X : J → ι → Ω → ℝ) (P : Measure Ω) : Set (Lp ℝ ∞ P) :=
  {g | ∃ f ∈ 𝓕.eventIncrements X, g =ᵐ[P] f}

/-- The indicator tests are exactly the set integral identities for martingales.
Essential bounds are required only date by date and coordinate by coordinate. -/
theorem martingale_iff_integral_elementaryIncrements_eq_zero [IsFiniteMeasure Q]
    (hQP : Q ≪ P) (hX : ∀ j, StronglyAdapted 𝓕 (X j))
    (hb : ∀ j t, ∃ C : ℝ, ∀ᵐ ω ∂P, ‖X j t ω‖ ≤ C) :
    (∀ j, Martingale (X j) 𝓕 Q) ↔
      ∀ g ∈ 𝓕.elementaryIncrements X P, ∫ ω, g ω ∂Q = 0 := by
  have hm (j t) : StronglyMeasurable (X j t) := (hX j t).mono (𝓕.le t)
  have hi (j t) : Integrable (X j t) Q := by
    obtain ⟨C, hC⟩ := hb j t
    exact Integrable.of_bound (hm j t).aestronglyMeasurable C (hQP.ae_le hC)
  have hmem (j t) : MemLp (X j t) ∞ P := by
    obtain ⟨C, hC⟩ := hb j t
    exact memLp_top_of_bound (hm j t).aestronglyMeasurable C hC
  constructor
  · rintro hM g ⟨f, hf, he⟩
    rw [integral_congr_ae (hQP.ae_eq he)]
    exact (integrable_integral_eq_zero_of_mem_eventIncrements hM hf).2
  · intro h
    refine martingale_of_integral_eventIncrements_eq_zero hX hi ?_
    rintro f ⟨j, s, t, hst, A, hA, rfl⟩
    let y := A.indicator (fun ω ↦ X j t ω - X j s ω)
    have hy : MemLp y ∞ P := ((hmem j t).sub (hmem j s)).indicator (𝓕.le s _ hA).nullMeasurableSet
    have he : hy.toLp y =ᵐ[P] y := hy.coeFn_toLp
    exact (integral_congr_ae (hQP.ae_eq he)).symm.trans
      (h _ ⟨y, ⟨j, s, t, hst, A, hA, rfl⟩, he⟩)

/-- **No free lunch at arbitrary dates.** An equivalent common martingale law exists
exactly when the weak-star closure of the downward closure of the increment span
contains no nonzero positive element. The set of coordinates can be infinite. -/
theorem exists_equivalent_martingale_iff_weakStarClosure [IsProbabilityMeasure P]
    (hX : ∀ j, StronglyAdapted 𝓕 (X j))
    (hb : ∀ j t, ∃ C : ℝ, ∀ᵐ ω ∂P, ‖X j t ω‖ ≤ C) :
    (∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧ ∀ j, Martingale (X j) 𝓕 Q) ↔
    ∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ Lp.weakStarClosure
      {x | ∃ g ∈ Submodule.span ℝ (𝓕.elementaryIncrements X P), x ≤ g} → f = 0 := by
  rw [← exists_equivalent_probability_iff_weakStarClosure_span]
  constructor
  · rintro ⟨Q, hQ, hQP, hPQ, hM⟩
    exact ⟨Q, hQ, hQP, hPQ, (martingale_iff_integral_elementaryIncrements_eq_zero hQP hX hb).mp hM⟩
  · rintro ⟨Q, hQ, hQP, hPQ, h⟩
    exact ⟨Q, hQ, hQP, hPQ, (martingale_iff_integral_elementaryIncrements_eq_zero hQP hX hb).mpr h⟩

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    {𝓕 : Filtration ι m} {τ : ℕ → Ω → WithTop ι} {X : ι → Ω → ℝ}

/-- **Localization by a fixed sequence.** Suppose a localizing sequence produces adapted
stopped processes, each bounded at each date. If the combined increment span of those
processes satisfies no free lunch, a single equivalent probability makes the original
process a local martingale. The stops are the same for both laws. -/
theorem exists_equivalent_local_martingale_of_weakStarClosure
    (hτ : IsLocalizingSequence 𝓕 τ P)
    (h : let Y := fun n : ℕ ↦
        stoppedProcess (fun t ↦ {ω | ⊥ < τ n ω}.indicator (X t)) (τ n)
      (∀ n, StronglyAdapted 𝓕 (Y n)) ∧
      (∀ n t, ∃ C : ℝ, ∀ᵐ ω ∂P, ‖Y n t ω‖ ≤ C) ∧
      ∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ Lp.weakStarClosure
        {x | ∃ g ∈ Submodule.span ℝ (𝓕.elementaryIncrements Y P), x ≤ g} → f = 0) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 X Q := by
  obtain ⟨hY, hb, hc⟩ := h
  obtain ⟨Q, hQ, hQP, hPQ, hm⟩ :=
    (exists_equivalent_martingale_iff_weakStarClosure hY hb).mpr hc
  have hτQ : IsLocalizingSequence 𝓕 τ Q :=
    { isStoppingTime := hτ.isStoppingTime
      tendsto_top := hQP.ae_le hτ.tendsto_top
      mono := hQP.ae_le hτ.mono }
  exact ⟨Q, hQ, hQP, hPQ, τ, hτQ, hm⟩

/-- On every compact time interval assume a deterministic almost sure bound on all
prices. The same no-free-lunch test then characterizes equivalent local martingale laws.
In particular this applies on a continuous time axis without path regularity. -/
theorem exists_equivalent_local_martingale_iff_weakStarClosure
    (ha : StronglyAdapted 𝓕 X)
    (hb : ∀ t, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ s ≤ t, ‖X s ω‖ ≤ C) :
    (∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 X Q) ↔
    ∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ Lp.weakStarClosure
      {x | ∃ g ∈ Submodule.span ℝ (𝓕.elementaryIncrements (fun _ : Unit ↦ X) P), x ≤ g} →
      f = 0 := by
  have hb' (t) : ∃ C : ℝ, ∀ᵐ ω ∂P, ‖X t ω‖ ≤ C := by
    obtain ⟨C, hC⟩ := hb t
    exact ⟨C, hC.mono fun _ hω ↦ hω t le_rfl⟩
  rw [← exists_equivalent_martingale_iff_weakStarClosure (fun _ ↦ ha) (fun _ ↦ hb')]
  constructor
  · rintro ⟨Q, hQ, hQP, hPQ, hl⟩
    refine ⟨Q, hQ, hQP, hPQ, fun _ ↦ hl.martingale_of_dominated ha (fun t ↦ ?_)⟩
    obtain ⟨C, hC⟩ := hb t
    exact ⟨fun _ ↦ C, integrable_const _, hQP.ae_le hC⟩
  · rintro ⟨Q, hQ, hQP, hPQ, hm⟩
    exact ⟨Q, hQ, hQP, hPQ, Locally.of_prop (hm ())⟩

end ProbabilityTheory
