/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.LpMulIsometry
import MathFinLib.Probability.Analysis.LpIndicator
import MathFinLib.Probability.Analysis.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Countable spanning by multiplication operators

A family of measurable sets in an s-finite measure space has a countable
subfamily covering each member up to a null set. For a family of real
multipliers this identifies the precise condition for their supports to cover
almost everywhere. The only `L²` function annihilated by every multiplier
must be zero.

On a countable cover, assign each point to its first covering set in a well
ordering. Divide the target on each piece by the selected multiplier. The
resulting series converges in `L²` over the net of finite subsets, so the
order of summation does not matter.

## Main results

* `MeasureTheory.exists_countable_ae_cover` extracts a countable essential union.
* `MeasureTheory.Lp.hasSum_of_disjoint_cover` sums the pieces of an `Lᵖ` function.
* `MathFinLib.LpMulIsometry.exists_countable_projection` splits off the uncovered part.
* `MathFinLib.LpMulIsometry.countable_cover_iff` tests coverage by zero products.
* `MathFinLib.LpMulIsometry.exists_hasSum_mulLI` represents each target in `L²`.

## Tags

countable cover, essential union, multiplication operator, MSC 46E30
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

variable {α J : Type*} {m : MeasurableSpace α} {ν : Measure α}

/-- In an s-finite measure space a countable subfamily covers each member
almost everywhere. No measurability of the full union is required. -/
theorem exists_countable_ae_cover (ν : Measure α) [SFinite ν] (s : J → Set α)
    (hm : ∀ j, MeasurableSet (s j)) :
    ∃ C : Set J, C.Countable ∧ ∀ j, s j ≤ᵐ[ν] (⋃ i ∈ C, s i) := by
  obtain ⟨D, hd, hD, hu⟩ := ν.exists_ae_subset_biUnion_countable
    (C := range s) (by rintro _ ⟨i, rfl⟩; exact hm i)
  choose i hi using (fun A : D ↦ hd A.property)
  have : Countable D := hD.to_subtype
  refine ⟨range i, countable_range i, fun j ↦ ?_⟩
  filter_upwards [hu (s j) (mem_range_self j)] with x hx hs
  obtain ⟨A, hA, ha⟩ := mem_sUnion.mp (hx hs)
  exact mem_iUnion₂.mpr ⟨i ⟨A, hA⟩, mem_range_self _, (hi ⟨A, hA⟩).symm ▸ ha⟩

/-- Split a countable measurable cover into disjoint pieces using one
well ordering of the indices. Each point belongs to the first set that covers it. -/
theorem exists_measurable_partition_of_cover [Countable J] (s : J → Set α)
    (hm : ∀ j, MeasurableSet (s j)) :
    ∃ r : J → Set α, (∀ j, MeasurableSet (r j)) ∧ (∀ j, r j ⊆ s j) ∧
      ∀ x, (∃ j, x ∈ s j) → ∃! j, x ∈ r j := by
  let r (i : J) := s i \ ⋃ j, ⋃ _ : WellOrderingRel j i, s j
  refine ⟨r, fun i ↦ (hm i).diff
    (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hm j),
    fun _ ↦ sdiff_subset, ?_⟩
  intro x hx
  obtain ⟨i, hi, hmin⟩ := WellOrderingRel.isWellOrder.wf.has_min {j | x ∈ s j} hx
  refine ⟨i, ⟨hi, ?_⟩, fun j hj ↦ ?_⟩
  · intro h'
    obtain ⟨j, hj, hji⟩ := mem_iUnion₂.mp h'
    exact hmin j hji hj
  · rcases trichotomous_of WellOrderingRel j i with hji | e | hij
    · exact (hmin j hj.1 hji).elim
    · exact e
    · exact (hj.2 (mem_iUnion₂.mpr ⟨i, hij, hi⟩)).elim

/-- The restrictions of a function to a countable measurable partition of
its support sum to it unconditionally in `Lᵖ`, for `1 ≤ p < ∞`. -/
theorem Lp.hasSum_of_disjoint_cover [Countable J] {E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {g : J → Lp E p ν} {f : Lp E p ν}
    {s : J → Set α} (h : ∀ᵐ x ∂ν, f x ≠ 0 → ∃! j, x ∈ s j)
    (he : ∀ j, ⇑(g j) =ᵐ[ν] (s j).indicator ⇑f) :
    HasSum g f := by
  classical
  have ha : ∀ᵐ x ∂ν, ∃ t : Finset J, ∀ I : Finset J,
      (∑ i ∈ I, g i) x = if t ⊆ I then f x else 0 := by
    filter_upwards [h, ae_all_iff.2 he, ae_all_iff.2 (fun I ↦ Lp.coeFn_finsetSum I g)]
      with x hx heq hsum
    by_cases hz : f x = 0
    · refine ⟨∅, fun I ↦ ?_⟩
      rw [hsum, Finset.sum_apply]
      simp only [hz, ite_self]
      exact Finset.sum_eq_zero fun i _ ↦ (heq i).trans (by simp [indicator, hz])
    obtain ⟨j, hj, hu⟩ := hx hz
    refine ⟨{j}, fun I ↦ ?_⟩
    simp only [hsum, Finset.sum_apply, Finset.singleton_subset_iff]
    have hout (i) (hij : i ≠ j) : g i x = 0 :=
      (heq i).trans (indicator_of_notMem (fun hi ↦ hij (hu i hi)) _)
    split_ifs with hI
    · rw [Finset.sum_eq_single_of_mem j hI (fun i _ hin ↦ hout i hin), heq,
        indicator_of_mem hj]
    · exact Finset.sum_eq_zero fun i hi ↦ hout i (fun e ↦ hI (e ▸ hi))
  change Tendsto (fun I : Finset J ↦ ∑ i ∈ I, g i) atTop (𝓝 f)
  refine tendsto_iff_seq_tendsto.mpr fun u hu ↦ ?_
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  refine MathFinLib.tendsto_eLpNorm_sub_of_dominated_convergence hp _
    (fun _ ↦ Lp.aestronglyMeasurable _) (Lp.memLp f).norm (fun n ↦ ?_) ?_
  · filter_upwards [ha] with x hx
    obtain ⟨j, hj⟩ := hx
    simp only [Function.comp_apply, hj]
    split <;> simp
  · filter_upwards [ha] with x hx
    obtain ⟨j, hj⟩ := hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hu.eventually (eventually_ge_atTop j)] with n hn
    exact ((hj _).trans (ite_eq_left hn)).symm

end MeasureTheory

open MeasureTheory

namespace MathFinLib.LpMulIsometry

variable {α J : Type*} {m : MeasurableSpace α} {ν : Measure α}

/-- **Residual on the uncovered set.** One countable subfamily works for
all targets. The residual has zero product with each multiplier, while the
difference is supported where some selected multiplier is nonzero. -/
theorem exists_countable_projection [SFinite ν] (σ : J → Lp ℝ 2 ν) :
    ∃ C : Set J, C.Countable ∧ ∀ φ : Lp ℝ 2 ν, ∃ ρ : Lp ℝ 2 ν,
      (∀ j, (fun x ↦ ρ x * σ j x) =ᵐ[ν] 0) ∧
      (∀ᵐ x ∂ν, (φ - ρ) x ≠ 0 → ∃ j ∈ C, σ j x ≠ 0) ∧
      ‖ρ‖ ^ 2 = ∫ x in {x | ∀ j ∈ C, σ j x = 0}, (φ x) ^ 2 ∂ν := by
  let s (j) := {x | σ j x ≠ 0}
  have hm (j) : MeasurableSet (s j) :=
    ((Lp.stronglyMeasurable (σ j)).measurable (measurableSet_singleton 0)).compl
  obtain ⟨C, hC, hcov⟩ := exists_countable_ae_cover ν s hm
  let A := ⋃ i ∈ C, s i
  have hA : MeasurableSet A := MeasurableSet.biUnion hC fun i _ ↦ hm i
  refine ⟨C, hC, fun φ ↦ ⟨indicatorLpTwoCLM hA.compl φ, ?_, ?_, ?_⟩⟩
  · intro j
    filter_upwards [hcov j, coeFn_indicatorLpTwoCLM hA.compl φ] with x hx he
    rw [he]
    by_cases hj : σ j x = 0
    · simp [hj]
    · rw [indicator_of_notMem (notMem_compl_iff.mpr (hx hj)), zero_mul]
      rfl
  · filter_upwards [Lp.coeFn_sub φ (indicatorLpTwoCLM hA.compl φ),
      coeFn_indicatorLpTwoCLM hA.compl φ] with x he hi h
    have hx : x ∈ A := by
      by_contra hn
      exact h (by rw [he, Pi.sub_apply, hi, indicator_of_mem (show x ∈ Aᶜ from hn), sub_self])
    obtain ⟨j, hj, he⟩ := mem_iUnion₂.mp hx
    exact ⟨j, hj, he⟩
  · have he : Aᶜ = {x | ∀ j ∈ C, σ j x = 0} := by
      ext x
      simp [A, s]
    rw [indicatorLpTwoCLM_norm_sq, he]

/-- **Countable coverage test.** On a finite measure space, a countable
subfamily of multipliers covers the space up to a null set if and only
if no nonzero `L²` kernel has zero product with every member of the family.
This avoids taking an uncountable union of exceptional sets. -/
theorem countable_cover_iff [IsFiniteMeasure ν] (σ : J → Lp ℝ 2 ν) :
    (∃ C : Set J, C.Countable ∧ ∀ᵐ x ∂ν, ∃ j ∈ C, σ j x ≠ 0) ↔
    ∀ φ : Lp ℝ 2 ν, (∀ j, (fun x ↦ φ x * σ j x) =ᵐ[ν] 0) → φ = 0 := by
  constructor
  · rintro ⟨C, hC, hc⟩ φ hφ
    have : Countable C := hC.to_subtype
    refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
    filter_upwards [hc, ae_all_iff.mpr (fun j : C ↦ hφ j)] with x hx he
    obtain ⟨j, hj, hn⟩ := hx
    exact (mul_eq_zero.mp (he ⟨j, hj⟩)).resolve_right hn
  intro h
  obtain ⟨C, hC, hp⟩ := exists_countable_projection σ
  obtain ⟨ρ, ho, hc, -⟩ := hp (Lp.const 2 ν 1)
  rw [h ρ ho, sub_zero] at hc
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc, Lp.coeFn_const 2 ν (1 : ℝ)] with x hx he
  exact hx (by rw [he]; exact one_ne_zero)

/-- **Spanning by multiplication.** The multipliers may vanish on large
sets individually. Coverage of the target's support gives a representation of
the square-integrable target as an unconditionally convergent series. -/
theorem exists_hasSum_mulLI [Countable J] (σ : J → Lp ℝ 2 ν)
    (u : Lp ℝ 2 ν) (hσ : ∀ᵐ x ∂ν, u x ≠ 0 → ∃ j, σ j x ≠ 0) :
    ∃ θ : (j : J) → Lp ℝ 2 (sqWeight ν (σ j)),
      HasSum (fun j ↦ mulLI ν (Lp.stronglyMeasurable (σ j)).measurable (θ j)) u := by
  let s (j) := {x | σ j x ≠ 0}
  have hm (j) : MeasurableSet (s j) :=
    ((Lp.stronglyMeasurable (σ j)).measurable (measurableSet_singleton 0)).compl
  obtain ⟨r, hr, hs, hc⟩ := exists_measurable_partition_of_cover s hm
  have hp (j) := (Lp.memLp u).indicator (hr j).nullMeasurableSet
  have hex (j) : ∃ θ : Lp ℝ 2 (sqWeight ν (σ j)),
      mulLI ν (Lp.stronglyMeasurable (σ j)).measurable θ = (hp j).toLp _ := by
    refine (exists_mulLI_eq_iff _ _).mpr ?_
    filter_upwards [(hp j).coeFn_toLp] with x hx h
    exact hx.trans (indicator_of_notMem (fun h' ↦ hs j h' h) _)
  choose θ hθ using hex
  refine ⟨θ, Lp.hasSum_of_disjoint_cover (s := r) ENNReal.ofNat_ne_top ?_ fun j ↦ ?_⟩
  · exact hσ.mono fun x hx h ↦ hc x (hx h)
  rw [hθ]
  exact (hp j).coeFn_toLp

end MathFinLib.LpMulIsometry
