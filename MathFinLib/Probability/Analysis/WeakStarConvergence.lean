/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.KrepsYan

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bounded convergence into the weak-star closure

If a uniformly bounded sequence of payoffs converges pointwise almost everywhere, its
limit is in the weak-star closure of the sequence. Test against each integrable weight
and apply dominated convergence.

## Main results

* `Lp.mem_weakStarClosure_of_bounded_convergence` places a uniformly bounded almost sure
  limit in the weak-star closure of the set containing the sequence.

## Tags

weak-star convergence, dominated convergence, MSC 46E30
-/

@[expose] public section

namespace MeasureTheory

open Filter
open scoped ENNReal Topology

/-- Bounded almost sure convergence implies weak-star closure membership. -/
theorem Lp.mem_weakStarClosure_of_bounded_convergence
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {C : Set (Lp ℝ ∞ P)}
    {f : Lp ℝ ∞ P} {u : ℕ → Lp ℝ ∞ P} (hu : ∀ n, u n ∈ C)
    {B : ℝ} (hb : ∀ n, ∀ᵐ ω ∂P, ‖u n ω‖ ≤ B)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n ↦ u n ω) atTop (𝓝 (f ω))) :
    f ∈ Lp.weakStarClosure C := by
  let v : ℕ → WeakBilin (Lp.integralPairing P) := u
  let y : WeakBilin (Lp.integralPairing P) := f
  have hlim : Tendsto v atTop (𝓝 y) := by
    have hi : Topology.IsInducing (fun x : WeakBilin (Lp.integralPairing P) ↦
        fun z : Lp ℝ 1 P ↦ Lp.integralPairing P x z) := ⟨rfl⟩
    apply hi.tendsto_nhds_iff.mpr
    refine tendsto_pi_nhds.mpr fun z ↦ ?_
    change Tendsto (fun n ↦ Lp.integralPairing P (u n) z) atTop
      (𝓝 (Lp.integralPairing P f z))
    simp_rw [Lp.integralPairing_apply]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ B * ‖z ω‖)
      (fun n ↦ ((Lp.stronglyMeasurable (u n)).mul (Lp.stronglyMeasurable z)).aestronglyMeasurable)
      ((L1.integrable_coeFn z).norm.const_mul B) ?_ ?_
    · intro n
      filter_upwards [hb n] with ω hω
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
    · filter_upwards [ht] with ω hω
      exact hω.mul tendsto_const_nhds
  let D : Set (WeakBilin (Lp.integralPairing P)) := C
  exact mem_closure_of_tendsto (s := D) hlim (Eventually.of_forall hu)

end MeasureTheory
