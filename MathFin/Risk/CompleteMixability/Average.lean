/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Risk.CompleteMixability

/-!
# Symmetrising a coupling

A coupling of `N + 1` laws with a constant sum need not have equal laws in its first `N`
coordinates. Shifting those coordinates cyclically by a uniformly random amount keeps the sum and
replaces each of their laws by the average of all of them. So it is enough to build a coupling
whose first `N` coordinates have the right *average* law.

## Main results

* `MathFin.JointlyMixable.of_average_snoc`: an average law `G` in the first `N` coordinates and
  law `E` in the last give a joint mix of `N` copies of `G` and one of `E`.

## Tags

complete mixability, exchangeability, symmetrisation, MSC 60E05
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

private lemma finset_sum_apply {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (m : ι → Measure α) {B : Set α} (hB : MeasurableSet B) : (∑ i, m i) B = ∑ i, m i B := by
  rw [← Measure.sum_fintype, Measure.sum_apply _ hB, tsum_fintype]

/-- **Symmetrisation.** Random variables `X i`, `i` in a type with `N` elements, and `Y` on a
probability space, with an a.s. constant sum `∑ i, X i + Y`, law `E` for `Y` and average law `G`
for the `X i` (`∑ i, law (X i) = N • G`), give a joint mix of `N` copies of `G` and one of `E`:
shift the `X i` cyclically by a uniformly random amount. -/
theorem JointlyMixable.of_average_snoc {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {N : ℕ}
    (hN : Fintype.card ι = N) (hN0 : 0 < N) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} {Y : Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hY : Measurable Y) {s : ℝ}
    (hs : ∀ᵐ ω ∂P, ∑ i, X i ω + Y ω = s) {G E : Measure ℝ} (hE : P.map Y = E)
    (havg : ∑ i, P.map (X i) = (N : ℝ≥0∞) • G) :
    JointlyMixable (Fin.snoc (α := fun _ ↦ Measure ℝ) (fun _ : Fin N ↦ G) E) := by
  have : NeZero N := ⟨hN0.ne'⟩
  let e : ι ≃ Fin N := Fintype.equivFinOfCardEq hN
  let ν : Measure (Fin N) := (N : ℝ≥0∞)⁻¹ • Measure.count
  have hcount : (Measure.count : Measure (Fin N)) univ = N := by
    simpa using Measure.count_apply_finset (α := Fin N) Finset.univ
  have : IsProbabilityMeasure ν :=
    ⟨by
      simp only [ν, Measure.smul_apply, hcount, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (by simpa using hN0.ne') (ENNReal.natCast_ne_top N)⟩
  have hν (r : Fin N) : ν {r} = (N : ℝ≥0∞)⁻¹ := by
    simp [ν, Measure.count_singleton]
  let σ (j r : Fin N) : ι := e.symm (j + r)
  let X' : Fin (N + 1) → Ω × Fin N → ℝ := fun i ↦
    Fin.lastCases (fun p ↦ Y p.1) (fun j p ↦ X (σ j p.2) p.1) i
  have hm (j : Fin N) : Measurable fun p : Ω × Fin N ↦ X (σ j p.2) p.1 :=
    measurable_from_prod_countable_left fun r ↦ hX (σ j r)
  have hX' (i : Fin (N + 1)) : Measurable (X' i) := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [X', Fin.lastCases_last]
      exact hY.comp measurable_fst
    · simp only [X', Fin.lastCases_castSucc]
      exact hm j
  refine JointlyMixable.of_hasLaw (P := P.prod ν) hX' (fun i ↦ ?_) s ?_
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [X', Fin.lastCases_last, Fin.snoc_last]
      have : (P.prod ν).map (fun p : Ω × Fin N ↦ Y p.1) = ((P.prod ν).map Prod.fst).map Y :=
        (Measure.map_map hY measurable_fst).symm
      rw [this, Measure.map_fst_prod, ← hE]
      simp
    · simp only [X', Fin.lastCases_castSucc, Fin.snoc_castSucc]
      ext B hB
      have h1 (r : Fin N) :
          P ((fun x ↦ (x, r)) ⁻¹' ((fun p : Ω × Fin N ↦ X (σ j p.2) p.1) ⁻¹' B)) =
            (P.map (X (σ j r))) B := (Measure.map_apply (hX (σ j r)) hB).symm
      have hsum : ∑ i, (P.map (X i)) B = (N : ℝ≥0∞) * G B := by
        rw [← finset_sum_apply _ hB, havg, Measure.smul_apply, smul_eq_mul]
      have hperm : ∑ r, (P.map (X (σ j r))) B = ∑ i, (P.map (X i)) B :=
        Equiv.sum_comp ((Equiv.addLeft j).trans e.symm) fun i ↦ (P.map (X i)) B
      rw [Measure.map_apply (hm j) hB, Measure.prod_apply_symm (hm j hB), lintegral_fintype]
      simp only [h1, hν]
      rw [← Finset.sum_mul, hperm, hsum, mul_comm, ← mul_assoc,
        ENNReal.inv_mul_cancel (by simpa using hN0.ne') (ENNReal.natCast_ne_top N), one_mul]
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs] with p hp
    rw [Fin.sum_univ_castSucc]
    simp only [X', Fin.lastCases_castSucc, Fin.lastCases_last]
    have := Equiv.sum_comp ((Equiv.addRight p.2).trans e.symm) fun i ↦ X i p.1
    exact (congrArg (· + Y p.1) this).trans hp

end MathFin
