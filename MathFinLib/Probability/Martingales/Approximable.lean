/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import BrownianMotion.StochasticIntegral.ApproxSeq
import Mathlib.Topology.Order.Basic

/-!
# Finite approximations of stopping times

In a second-countable ordered time space choose a countable set meeting each nonempty
half-open interval in `WithTop ι`. A dense sequence alone can miss the left endpoint of
a jump. The set of such endpoints is countable and includes a last time before infinity
when the horizon is compact. Keep the least of the first finitely many times at or above
the stop, using infinity if none qualifies.

## Main definitions

* `StoppingGrid.roundUp` rounds a random time from above using a finite grid.
* `approximableOfSecondCountable` supplies the `Approximable` structure used by
  BrownianMotion's optional sampling theorems. It is chosen locally, so it leaves the
  existing approximation schemes for natural and nonnegative real time unchanged.

## Main results

* `StoppingGrid.exists_sequence` constructs one sequence for all stopping times.
* `StoppingGrid.isStoppingTime_roundUp` preserves the stopping property.
* `StoppingGrid.tendsto_roundUp` gives pointwise convergence, including at infinity.

## Tags

stopping time, discrete approximation, optional sampling, MSC 60G40, MSC 60G44
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Topology

namespace MeasureTheory

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [LinearOrder ι]

namespace StoppingGrid

/-- A countable grid meeting every nonempty right half-open interval. Include the lower
endpoints of all jumps to handle intervals with empty interior. -/
theorem exists_sequence (ι : Type*) [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] :
    ∃ d : ℕ → WithTop ι, ∀ x y : WithTop ι, x < y → ∃ k, x ≤ d k ∧ d k < y := by
  obtain ⟨s, hs, hd⟩ := exists_countable_dense (WithTop ι)
  have hj := countable_image_lt_image_Ioi (id : WithTop ι → WithTop ι)
  obtain ⟨d, hd'⟩ := countable_iff_exists_subset_range.mp (hs.union hj)
  refine ⟨d, fun x y hxy ↦ ?_⟩
  by_cases h : (Ioo x y).Nonempty
  · obtain ⟨z, hz, h₁, h₂⟩ := hd.exists_mem_open isOpen_Ioo h
    obtain ⟨k, rfl⟩ := hd' (Or.inl hz)
    exact ⟨k, h₁.le, h₂⟩
  · have hgap (z) (hz : x < z) : y ≤ z := le_of_not_gt fun hzy ↦ h ⟨z, hz, hzy⟩
    obtain ⟨k, rfl⟩ := hd' (Or.inr ⟨y, hxy, hgap⟩)
    exact ⟨k, le_rfl, hxy⟩

variable (d : ℕ → WithTop ι) (τ : Ω → WithTop ι)

/-- The earliest of the first `n` grid points at or above `τ`, or infinity. -/
noncomputable def roundUp : ℕ → Ω → WithTop ι
  | 0 => fun _ ↦ ⊤
  | n + 1 => fun ω ↦ if τ ω ≤ d n then min (d n) (roundUp n ω) else roundUp n ω

theorem finite_range_roundUp (n : ℕ) : (range (roundUp d τ n)).Finite := by
  induction n with
  | zero => exact finite_range_const
  | succ n ih =>
    refine (ih.insert (d n)).subset ?_
    rintro _ ⟨ω, rfl⟩
    simp only [roundUp]
    split
    · rcases min_choice (d n) (roundUp d τ n ω) with h | h <;> rw [h]
      · exact mem_insert ..
      · exact mem_insert_of_mem _ (mem_range_self ω)
    · exact mem_insert_of_mem _ (mem_range_self ω)

theorem antitone_roundUp : Antitone (roundUp d τ) := by
  refine antitone_nat_of_succ_le fun n ω ↦ ?_
  simp only [roundUp]
  split
  · exact min_le_right _ _
  · exact le_rfl

theorem le_roundUp (n : ℕ) : τ ≤ roundUp d τ n := by
  induction n with
  | zero => exact fun _ ↦ le_top
  | succ n ih =>
    intro ω
    simp only [roundUp]
    split
    · exact le_min (by assumption) (ih ω)
    · exact ih ω

theorem isStoppingTime_roundUp {𝓕 : Filtration ι m} {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime 𝓕 τ) (n : ℕ) : IsStoppingTime 𝓕 (roundUp d τ n) := by
  induction n with
  | zero => exact isStoppingTime_const' _ _
  | succ n ih =>
    intro u
    by_cases h : d n ≤ u
    · have he : {ω | roundUp d τ (n + 1) ω ≤ u} =
          {ω | τ ω ≤ d n} ∪ {ω | roundUp d τ n ω ≤ u} := by
        ext ω
        by_cases hw : τ ω ≤ d n <;> simp [roundUp, hw, min_le_iff, h]
      rw [he]
      refine MeasurableSet.union ?_ (ih u)
      cases e : d n using WithTop.recTopCoe with
      | top => exact (h.not_gt (e.symm ▸ WithTop.coe_lt_top u)).elim
      | coe v =>
        rw [e, WithTop.coe_le_coe] at h
        exact 𝓕.mono h _ (hτ _)
    · have he : {ω | roundUp d τ (n + 1) ω ≤ u} = {ω | roundUp d τ n ω ≤ u} := by
        ext ω
        by_cases hw : τ ω ≤ d n <;> simp [roundUp, hw, min_le_iff, h]
      rw [he]
      exact ih u

theorem tendsto_roundUp [TopologicalSpace ι] [OrderTopology ι]
    (hd : ∀ x y : WithTop ι, x < y → ∃ k, x ≤ d k ∧ d k < y) (ω : Ω) :
    Tendsto (fun n ↦ roundUp d τ n ω) atTop (𝓝 (τ ω)) := by
  refine tendsto_order.mpr ⟨fun x hx ↦ Eventually.of_forall fun n ↦
    hx.trans_le (le_roundUp d τ n ω), ?_⟩
  intro y hy
  obtain ⟨k, h₁, h₂⟩ := hd _ _ hy
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  refine (antitone_roundUp d τ hn ω).trans_lt ?_
  simp only [roundUp, h₁, ↓reduceIte]
  exact (min_le_left ..).trans_lt h₂

end StoppingGrid

open StoppingGrid

/-- Every filtration indexed by a second-countable linearly ordered space admits discrete
approximations. The same sequence works under every measure. -/
@[instance_reducible]
noncomputable def approximableOfSecondCountable [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] (𝓕 : Filtration ι m) (P : Measure Ω) : Approximable 𝓕 P where
  approxSeq τ hτ :=
    let d := (exists_sequence ι).choose
    { seq := roundUp d τ
      isStoppingTime := isStoppingTime_roundUp d hτ
      countable := fun n ↦ (finite_range_roundUp d τ n).countable
      antitone := antitone_roundUp d τ
      le := le_roundUp d τ
      tendsto := ae_of_all _ (tendsto_roundUp d τ (exists_sequence ι).choose_spec) }

end MeasureTheory
