/-
Copyright (c) 2026 Pavel Gusev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pavel Gusev
-/
module

public import MathFin.Init
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Gluing continuous pieces on the unit cells of the half-line

A function on the reals that is given cell by cell, by one formula on each `[n, n + 1]`, is
continuous on `[0, ∞)` as soon as each formula is continuous on its cell and consecutive formulas
agree at the integer between them. The cells form a locally finite closed cover of the half-line,
so this is Mathlib's `LocallyFinite.continuousOn_iUnion`.

## Main results

* `locallyFinite_Icc_natCast`: the cells `[n, n + 1]`, `n : ℕ`, are locally finite.
* `iUnion_Icc_natCast`: they cover `[0, ∞)`.
* `continuousOn_Ici_of_eqOn_Icc_natCast`: a function that agrees on each cell with a function
  continuous there is continuous on `[0, ∞)`.

## Tags

piecewise continuous function, locally finite cover, gluing lemma, MSC 26A15
-/

@[expose] public section

namespace MathFin

open Filter Set

/-- The unit cells `[n, n + 1]`, `n : ℕ`, are a locally finite family of subsets of the line. -/
theorem locallyFinite_Icc_natCast : LocallyFinite fun n : ℕ ↦ Icc (n : ℝ) (n + 1) := by
  have hZ : LocallyFinite fun n : ℤ ↦ Icc (n : ℝ) (n + 1) :=
    locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
      (tendsto_atBot_add_const_right _ 1 (tendsto_intCast_atBot_iff.2 tendsto_id))
  simpa [Function.comp_def] using hZ.comp_injective Nat.cast_injective

/-- The unit cells `[n, n + 1]`, `n : ℕ`, cover the half-line `[0, ∞)`. -/
theorem iUnion_Icc_natCast : ⋃ n : ℕ, Icc (n : ℝ) (n + 1) = Ici 0 := by
  ext x
  simp only [mem_iUnion, mem_Icc, mem_Ici]
  exact ⟨fun ⟨n, hn, _⟩ ↦ (Nat.cast_nonneg n).trans hn,
    fun hx ↦ ⟨⌊x⌋₊, Nat.floor_le hx, (Nat.lt_floor_add_one x).le⟩⟩

/-- **Gluing on the unit cells.** A function that agrees on each cell `[n, n + 1]`, `n : ℕ`, with
a function continuous on that cell is continuous on `[0, ∞)`. The condition at the integers is in
the hypothesis: on `[n, n + 1]` and on `[n + 1, n + 2]` the function is given by two formulas,
which therefore agree at `n + 1`. -/
theorem continuousOn_Ici_of_eqOn_Icc_natCast {Y : Type*} [TopologicalSpace Y] {g : ℝ → Y}
    {F : ℕ → ℝ → Y} (hF : ∀ n : ℕ, ContinuousOn (F n) (Icc n (n + 1)))
    (hg : ∀ n : ℕ, EqOn g (F n) (Icc n (n + 1))) : ContinuousOn g (Ici 0) := by
  rw [← iUnion_Icc_natCast]
  exact locallyFinite_Icc_natCast.continuousOn_iUnion (fun _ ↦ isClosed_Icc)
    fun n ↦ (hF n).congr (hg n)

end MathFin
