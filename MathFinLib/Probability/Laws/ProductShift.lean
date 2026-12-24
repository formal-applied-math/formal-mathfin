/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.Independence.InfinitePi

/-!
# The head and the tail of an i.i.d. sequence

Under the product law of countably many copies of `η`, the first coordinate and the shifted
sequence are independent, with laws `η` and the product law again. This is the first-step
decomposition of a random walk.

## Main results

* `MathFinLib.infinitePi_map_head_tail`: the law of the head and the tail.
* `MathFinLib.infinitePi_real_forall_nonneg_step`: the first-step equation for the probability that
  a random walk never goes below zero.

## Tags

product measure, i.i.d. sequence, first-step analysis, random walk, MSC 60G50
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set

/-- Under a product law the first coordinate and the shifted sequence are independent, with the
law of one coordinate and of the whole sequence. -/
lemma infinitePi_map_head_tail (η : Measure ℝ) [IsProbabilityMeasure η] :
    (Measure.infinitePi fun _ : ℕ ↦ η).map (fun y ↦ (y 0, fun n ↦ y (n + 1)))
      = η.prod (Measure.infinitePi fun _ : ℕ ↦ η) := by
  set Q := Measure.infinitePi fun _ : ℕ ↦ η
  have hi : iIndepFun (fun n (y : ℕ → ℝ) ↦ y n) Q :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hev (n : ℕ) : Q.map (fun y ↦ y n) = η := Measure.infinitePi_map_eval _ n
  have htail : Q.map (fun y n ↦ y (n + 1)) = Q := by
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map fun n ↦ measurable_pi_apply (n + 1)).1
      (hi.precomp Nat.succ_injective)]
    simp only [hev, Q]
  have hind : IndepFun (fun y : ℕ → ℝ ↦ y 0) (fun y n ↦ y (n + 1)) Q := by
    have h := indep_iSup_of_disjoint (μ := Q)
      (m := fun n : ℕ ↦ MeasurableSpace.comap (fun y : ℕ → ℝ ↦ y n) inferInstance)
      (fun n ↦ (measurable_pi_apply n).comap_le) hi (S := {0}) (T := range Nat.succ)
      (disjoint_singleton_left.2 fun ⟨n, hn⟩ ↦ n.succ_ne_zero hn)
    rw [iSup_singleton, iSup_range] at h
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right h ?_
    change MeasurableSpace.comap (fun (y : ℕ → ℝ) (n : ℕ) ↦ y (n + 1)) MeasurableSpace.pi ≤ _
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    exact le_rfl
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (measurable_pi_iff.2 fun n ↦ measurable_pi_apply (n + 1)).aemeasurable).1 hind, hev, htail]

/-- **The first step of a random walk.** With `φ u` the probability that the walk with i.i.d.
increments of law `η` started at `u` never goes below zero, `φ u = ∫ φ (u + y) η(dy)` for
`u ≥ 0`. -/
lemma infinitePi_real_forall_nonneg_step (η : Measure ℝ) [IsProbabilityMeasure η] {u : ℝ}
    (hu : 0 ≤ u) :
    (Measure.infinitePi fun _ : ℕ ↦ η).real {y | ∀ n, 0 ≤ u + ∑ k ∈ Finset.range n, y k}
      = ∫ a, (Measure.infinitePi fun _ : ℕ ↦ η).real
          {y | ∀ n, 0 ≤ u + a + ∑ k ∈ Finset.range n, y k} ∂η := by
  set Q := Measure.infinitePi fun _ : ℕ ↦ η with hQ
  set S : Set (ℝ × (ℕ → ℝ)) := {p | ∀ n, 0 ≤ u + p.1 + ∑ k ∈ Finset.range n, p.2 k} with hS
  have hSm : MeasurableSet S := by
    simp only [hS, ofPred_forall]
    exact MeasurableSet.iInter fun n ↦ measurableSet_le measurable_const (by fun_prop)
  have hpre : {y : ℕ → ℝ | ∀ n, 0 ≤ u + ∑ k ∈ Finset.range n, y k}
      = (fun y ↦ (y 0, fun n ↦ y (n + 1))) ⁻¹' S := by
    ext y
    have h (n : ℕ) : u + ∑ k ∈ Finset.range (n + 1), y k
        = u + y 0 + ∑ k ∈ Finset.range n, y (k + 1) := by
      rw [Finset.sum_range_succ']; ring
    refine ⟨fun hy n ↦ (h n) ▸ hy (n + 1), fun hy n ↦ ?_⟩
    cases n with
    | zero => simpa using hu
    | succ n => rw [h]; exact hy n
  have hmeas : Q {y | ∀ n, 0 ≤ u + ∑ k ∈ Finset.range n, y k}
      = ∫⁻ a, Q (Prod.mk a ⁻¹' S) ∂η := by
    rw [hpre, ← Measure.map_apply (by fun_prop) hSm, hQ, infinitePi_map_head_tail,
      Measure.prod_apply hSm]
  rw [measureReal_def, hmeas, ← integral_toReal (measurable_measure_prodMk_left hSm).aemeasurable
    (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  rfl

end MathFinLib
