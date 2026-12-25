/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Jumps.PoissonWaitingTimes

/-!
# Superposition of independent Poisson processes

The sum of two independent Poisson processes of rates `r₁` and `r₂` is a Poisson process of rate
`r₁ + r₂` (`IsPoissonProcess.add`), and so for finitely many (`IsPoissonProcess.sum`). Both are
adapted to the filtration which their paths generate together. Each has increments independent of
its own past, and the paths are independent, so the two increments together are independent of the
two pasts together (`indep_sup_sup_of_indep`). The law of an increment is Mathlib's
`IndepFun.hasLaw_add_poissonMeasure`: the sum of independent Poisson variables is Poisson.

For two counts built from independent families of independent `Exp(r₁)` and `Exp(r₂)` waiting times
(`IsArrivalCount`), the merged count is almost surely equal to a Poisson process of rate `r₁ + r₂`,
for all times at once (`PoissonSuperposition.exists_isPoissonProcess_add_count`), because each count
is one (`IsArrivalCount.exists_isPoissonProcess`). In particular it has the `Poisson((r₁ + r₂)·t)`
law at every time `t`.

## Main results

* `IsPoissonProcess.add`, `IsPoissonProcess.sum`: the sum of independent Poisson processes is a
  Poisson process, and the rates add up.
* `PoissonSuperposition.exists_isPoissonProcess_add_count`: the merged count of two arrival-time
  constructions is a Poisson process.
* `PoissonSuperposition.map_add_count_eq_poissonMeasure`: the merged count has
  `Poisson((r₁ + r₂)·t)` law at every time `t`.

## References

* [G. Last and M. Penrose, *Lectures on the Poisson Process*][LastPenrose2017], Theorem 3.3
* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem 3.3.9

## Tags

superposition of Poisson processes, merged arrival stream, sum of independent Poisson,
counting process, interarrival times, MSC 60G55, MSC 60E05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### The sum of independent Poisson processes -/

section Process

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **The sum of two independent Poisson processes is a Poisson process**, and the rates add up.
Independent means that the whole paths are independent. -/
theorem IsPoissonProcess.add {N₁ N₂ : ℝ≥0 → Ω → ℕ} {r₁ r₂ : ℝ≥0} (h₁ : IsPoissonProcess N₁ r₁ μ)
    (h₂ : IsPoissonProcess N₂ r₂ μ)
    (hind : IndepFun (fun ω t ↦ N₁ t ω) (fun ω t ↦ N₂ t ω) μ) :
    IsPoissonProcess (fun t ω ↦ N₁ t ω + N₂ t ω) (r₁ + r₂) μ := by
  have := h₁.isProbabilityMeasure
  have hp {N : ℝ≥0 → Ω → ℕ} (u : ℝ≥0) :
      Measurable[MeasurableSpace.comap (fun ω t ↦ N t ω) inferInstance] (N u) :=
    (measurable_pi_apply u).comp (comap_measurable fun ω t ↦ N t ω)
  have hF {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (h : IsPoissonProcess N r μ) (s : ℝ≥0) :
      h.filtration s ≤ MeasurableSpace.comap (fun ω t ↦ N t ω) inferInstance :=
    iSup₂_le fun u _ ↦ ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hp u)).comap_le
  -- the increment of the sum is the sum of the increments
  have hadd {s t : ℝ≥0} (hst : s ≤ t) : (fun ω ↦ N₁ t ω + N₂ t ω - (N₁ s ω + N₂ s ω))
      = (fun ω ↦ N₁ t ω - N₁ s ω) + fun ω ↦ N₂ t ω - N₂ s ω := by
    ext ω
    have h3 : N₁ s ω ≤ N₁ t ω := h₁.mono ω hst
    have h4 : N₂ s ω ≤ N₂ t ω := h₂.mono ω hst
    simp only [Pi.add_apply]
    lia
  refine ⟨fun t ↦ (h₁.measurable t).add (h₂.measurable t), fun ω ↦ ?_,
    fun ω ↦ (h₁.mono ω).add (h₂.mono ω), fun ω t ↦ (h₁.rightCont ω t).add (h₂.rightCont ω t), ?_,
    fun s t hst ↦ ?_⟩
  · rw [h₁.zero, h₂.zero]
  · refine hasIndepIncrements_of_indep_past (h₁.filtration ⊔ h₂.filtration) (fun t ↦ ?_)
      fun s t hst ↦ ?_
    · exact ((h₁.measurable_filtration le_rfl).mono le_sup_left le_rfl).add
        ((h₂.measurable_filtration le_rfl).mono le_sup_right le_rfl)
    · have h3 := indep_sup_sup_of_indep
        ((h₁.measurable t).sub (h₁.measurable s)).comap_le
        ((h₂.measurable t).sub (h₂.measurable s)).comap_le (h₁.filtration.le s)
        (h₂.filtration.le s) (h₁.indep_increment hst) (h₂.indep_increment hst)
        (indep_of_indep_of_le_left (indep_of_indep_of_le_right hind
          (sup_le ((hp t).sub (hp s)).comap_le (hF h₂ s)))
          (sup_le ((hp t).sub (hp s)).comap_le (hF h₁ s)))
      refine indep_of_indep_of_le_left h3 (Measurable.comap_le ?_)
      rw [hadd hst]
      exact ((comap_measurable _).mono le_sup_left le_rfl).add
        ((comap_measurable _).mono le_sup_right le_rfl)
  · have h3 : IndepFun (fun ω ↦ N₁ t ω - N₁ s ω) (fun ω ↦ N₂ t ω - N₂ s ω) μ :=
      hind.comp (φ := fun f : ℝ≥0 → ℕ ↦ f t - f s) (ψ := fun f : ℝ≥0 → ℕ ↦ f t - f s)
        (by fun_prop) (by fun_prop)
    have h4 := h3.hasLaw_add_poissonMeasure
      ⟨((h₁.measurable t).sub (h₁.measurable s)).aemeasurable, h₁.map_increment hst⟩
      ⟨((h₂.measurable t).sub (h₂.measurable s)).aemeasurable, h₂.map_increment hst⟩
    rw [hadd hst, h4.map_eq, add_mul]

/-- **Finitely many independent Poisson processes add up to a Poisson process**, and the rates add
up. Independent means that the whole paths are independent. -/
theorem IsPoissonProcess.sum {κ : Type*} {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (h : ∀ k, IsPoissonProcess (N k) (r k) μ) (hind : iIndepFun (fun k ω t ↦ N k t ω) μ)
    (S : Finset κ) : IsPoissonProcess (fun t ω ↦ ∑ k ∈ S, N k t ω) (∑ k ∈ S, r k) μ := by
  classical
  have := hind.isProbabilityMeasure
  induction S using Finset.induction_on with
  | empty => simpa using isPoissonProcess_zero
  | insert k S hk ih =>
    have h1 := hind.indepFun_finsetSum_of_notMem (fun k ↦ measurable_pi_iff.2 (h k).measurable) hk
    have h2 : (∑ j ∈ S, fun ω t ↦ N j t ω) = fun ω t ↦ ∑ j ∈ S, N j t ω := by
      ext ω t
      simp
    rw [h2] at h1
    simp only [Finset.sum_insert hk]
    exact (h k).add ih h1.symm

end Process

namespace PoissonSuperposition

/-! ### Merging two arrival-time constructions -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {r₁ r₂ : ℝ≥0} {ξ η : ℕ → Ω → ℝ}
  {N₁ N₂ : ℝ≥0 → Ω → ℕ}

/-- **Superposition of two arrival-time constructions.** Let `ξ` and `η` be families of independent
waiting times with the laws `Exp(r₁)` and `Exp(r₂)`, `r₁, r₂ > 0`, independent of each other, and
let `N₁`, `N₂` count their arrivals (`IsArrivalCount`). Then the merged count `N₁ + N₂` is almost
surely equal to a Poisson process of rate `r₁ + r₂`, for all times at once. -/
theorem exists_isPoissonProcess_add_count (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hξlaw : ∀ i, HasLaw (ξ i) (expMeasure r₁) μ) (hηlaw : ∀ i, HasLaw (η i) (expMeasure r₂) μ)
    (hξind : iIndepFun ξ μ) (hηind : iIndepFun η μ)
    (hξη : IndepFun (fun ω i ↦ ξ i ω) (fun ω i ↦ η i ω) μ)
    (hN₁ : IsArrivalCount ξ N₁ μ) (hN₂ : IsArrivalCount η N₂ μ) :
    ∃ K : ℝ≥0 → Ω → ℕ, IsPoissonProcess K (r₁ + r₂) μ ∧
      ∀ᵐ ω ∂μ, ∀ t, N₁ t ω + N₂ t ω = K t ω := by
  obtain ⟨K₁, hK₁, h1⟩ := hN₁.exists_isPoissonProcess hr₁ hξind hξlaw
  obtain ⟨K₂, hK₂, h2⟩ := hN₂.exists_isPoissonProcess hr₂ hηind hηlaw
  have hind : IndepFun (fun ω t ↦ N₁ t ω) (fun ω t ↦ N₂ t ω) μ :=
    (hN₂.indepFun_path (hN₁.indepFun_path hξη).symm).symm
  refine ⟨_, hK₁.add hK₂ (hind.congr (h1.mono fun ω h ↦ funext h) (h2.mono fun ω h ↦ funext h)), ?_⟩
  filter_upwards [h1, h2] with ω h3 h4 t
  rw [h3, h4]

/-- **The marginal law of the merged count.** Let `ξ` and `η` be families of independent waiting
times with the laws `Exp(r₁)` and `Exp(r₂)`, `r₁, r₂ > 0`, independent of each other, and let `N₁`,
`N₂` count their arrivals (`IsArrivalCount`). Then at every time `t` the merged count `N₁ t + N₂ t`
has the `Poisson((r₁ + r₂)·t)` law: it is the value of a Poisson process of rate `r₁ + r₂`
(`exists_isPoissonProcess_add_count`). -/
theorem map_add_count_eq_poissonMeasure (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hξlaw : ∀ i, HasLaw (ξ i) (expMeasure r₁) μ) (hηlaw : ∀ i, HasLaw (η i) (expMeasure r₂) μ)
    (hξind : iIndepFun ξ μ) (hηind : iIndepFun η μ)
    (hξη : IndepFun (fun ω i ↦ ξ i ω) (fun ω i ↦ η i ω) μ)
    (hN₁ : IsArrivalCount ξ N₁ μ) (hN₂ : IsArrivalCount η N₂ μ) (t : ℝ≥0) :
    μ.map (fun ω ↦ N₁ t ω + N₂ t ω) = poissonMeasure ((r₁ + r₂) * t) := by
  obtain ⟨K, hK, h⟩ :=
    exists_isPoissonProcess_add_count hr₁ hr₂ hξlaw hηlaw hξind hηind hξη hN₁ hN₂
  rw [Measure.map_congr (h.mono fun ω h ↦ h t)]
  simpa [hK.zero] using hK.map_increment (zero_le (a := t))

end PoissonSuperposition

end MathFinLib
