/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Init
public import BrownianMotion.StochasticIntegral.Predictable

/-!
# Predictable modifications of adapted processes with continuous paths

An adapted process `Y` whose paths are almost surely continuous on `[0, T]` is indistinguishable,
on `[0, T]`, from a process that is predictable *everywhere*, with no completeness assumption on
the filtration. Predictability is a statement about every `ω`, so a modification on a null set
cannot be used when the filtration does not contain the null sets; the process built here is a
single formula in `Y`.

The construction reads `Y` on the left grid. For `n ∈ ℕ` let `s_n t` be the largest point of
`{k / (n + 1)}` strictly below `t` (and `0` at `t = 0`). The process `t ↦ Y (s_n t)` is adapted
because `s_n t ≤ t`, and left-continuous everywhere because `s_n` is constant on each
`(k / (n + 1), (k + 1) / (n + 1)]`, hence predictable by
`StronglyAdapted.isStronglyPredictable_of_leftContinuous`. For a path that is continuous on
`[0, T]` and `t ≤ T`, `s_n t → t`, so `Y (s_n t) → Y t`; the pointwise `limUnder` of the sequence is
predictable and equals `Y` on the good paths.

## Main definitions

* `MathFinLib.FilteredIto.gridPoint`: the largest grid point of mesh `1 / (n + 1)` strictly below
  `t`.

## Main results

* `MathFinLib.FilteredIto.exists_predictable_modification`: an adapted process with almost surely
  continuous paths on `[0, T]` has a predictable modification, indistinguishable on `[0, T]`.
* `MathFinLib.FilteredIto.IsStronglyPredictable.measurable_path`: its paths are measurable.
* `MathFinLib.FilteredIto.isStronglyPredictable_of_time`: a strongly measurable function of time
  is predictable.
* `MathFinLib.FilteredIto.isStronglyPredictable_comp`: a measurable function of time and of a
  continuous adapted process is predictable.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §1.1 and §3.2

## Tags

predictable process, modification, left-continuous process, adapted process, MSC 60G07
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open scoped NNReal

namespace MathFinLib.FilteredIto

/-- Each path of a predictable process is a measurable function of time. -/
theorem IsStronglyPredictable.measurable_path {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ} (h : IsStronglyPredictable ℱ u) (ω : Ω) :
    Measurable fun t ↦ u t ω :=
  ((h.mono ℱ.predictable_le_prod).comp_measurable measurable_prodMk_right).measurable

/-- **A function of time is predictable**, for every filtration. -/
theorem isStronglyPredictable_of_time {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {E : Type*} [TopologicalSpace E] {f : ℝ≥0 → E}
    (hf : StronglyMeasurable f) : IsStronglyPredictable ℱ fun t (_ : Ω) ↦ f t := by
  have ht : IsStronglyPredictable ℱ fun (t : ℝ≥0) (_ : Ω) ↦ t :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous (fun _ ↦ stronglyMeasurable_const)
      fun _ _ ↦ continuous_id.continuousWithinAt
  exact hf.comp_measurable ht.measurable

/-- A jointly measurable function of time and of a predictable process is predictable. -/
theorem IsStronglyPredictable.comp_time {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E] {E' : Type*}
    [TopologicalSpace E'] [TopologicalSpace.PseudoMetrizableSpace E'] [MeasurableSpace E']
    [OpensMeasurableSpace E'] [SecondCountableTopology E']
    {u : ℝ≥0 → Ω → E} (hu : IsStronglyPredictable ℱ u) {f : ℝ≥0 → E → E'}
    (hf : Measurable (Function.uncurry f)) : IsStronglyPredictable ℱ fun t ω ↦ f t (u t ω) := by
  have ht := isStronglyPredictable_of_time ℱ (stronglyMeasurable_id (α := ℝ≥0))
  exact (hf.comp (ht.measurable.prodMk hu.measurable)).stronglyMeasurable

/-- A jointly measurable function of time and of a continuous adapted process is predictable. -/
theorem isStronglyPredictable_comp {Ω E F : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} [TopologicalSpace E] [PseudoMetrizableSpace E] [MeasurableSpace E]
    [BorelSpace E] [TopologicalSpace F] [PseudoMetrizableSpace F] [SecondCountableTopology F]
    [MeasurableSpace F] [OpensMeasurableSpace F] {f : ℝ≥0 → E → F}
    (hf : Measurable (Function.uncurry f)) {X : ℝ≥0 → Ω → E} (hX : StronglyAdapted ℱ X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) : IsStronglyPredictable ℱ fun t ω ↦ f t (X t ω) :=
  IsStronglyPredictable.comp_time (StronglyAdapted.isStronglyPredictable_of_leftContinuous hX
    fun ω _ ↦ (hXc ω).continuousWithinAt) hf

/-- The largest point of the grid `{k / (n + 1)}` strictly below `t`, and `0` at `t = 0`. -/
noncomputable def gridPoint (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  ((⌈t * ((n : ℝ≥0) + 1)⌉₊ - 1 : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1)

section Grid

variable (n : ℕ) {t : ℝ≥0}

theorem gridPoint_lt (ht : 0 < t) : gridPoint n t < t := by
  have hk : 0 < ⌈t * ((n : ℝ≥0) + 1)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  rw [gridPoint, div_lt_iff₀ (by positivity)]
  exact Nat.lt_ceil.mp (Nat.sub_lt hk one_pos)

theorem gridPoint_le (t : ℝ≥0) : gridPoint n t ≤ t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [gridPoint]
  · exact (gridPoint_lt n (pos_iff_ne_zero.mpr ht)).le

theorem le_gridPoint_add (t : ℝ≥0) : t ≤ gridPoint n t + 1 / ((n : ℝ≥0) + 1) := by
  have h1 : t * ((n : ℝ≥0) + 1) ≤ ((⌈t * ((n : ℝ≥0) + 1)⌉₊ - 1 : ℕ) : ℝ≥0) + 1 :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈t * ((n : ℝ≥0) + 1)⌉₊ ≤
      ⌈t * ((n : ℝ≥0) + 1)⌉₊ - 1 + 1 by omega))
  rw [gridPoint, ← add_div, le_div_iff₀ (by positivity)]
  exact h1

theorem tendsto_gridPoint (t : ℝ≥0) : Tendsto (fun n : ℕ ↦ gridPoint n t) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  have hlow : Tendsto (fun n : ℕ ↦ (t : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := (t : ℝ)) (f := atTop (α := ℕ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n ↦ ?_)
    (fun n ↦ NNReal.coe_le_coe.mpr (gridPoint_le n t))
  have := NNReal.coe_le_coe.mpr (le_gridPoint_add n t)
  push_cast at this
  linarith

theorem gridPoint_eq_of_mem_Ioo {a s : ℝ≥0} (hs : s ∈ Ioo (gridPoint n a) a) :
    gridPoint n s = gridPoint n a := by
  have ha : 0 < a := (zero_le).trans_lt (hs.1.trans hs.2)
  have hk : 0 < ⌈a * ((n : ℝ≥0) + 1)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hceil : ⌈s * ((n : ℝ≥0) + 1)⌉₊ = ⌈a * ((n : ℝ≥0) + 1)⌉₊ := by
    refine (Nat.ceil_eq_iff hk.ne').mpr ⟨?_, ?_⟩
    · have := hs.1
      rw [gridPoint, div_lt_iff₀ (by positivity)] at this
      exact this
    · exact (mul_le_mul_of_nonneg_right hs.2.le (zero_le)).trans (Nat.le_ceil _)
  simp only [gridPoint, hceil]

end Grid

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- The process `Y` read on the left grid `gridPoint n`. -/
theorem isStronglyPredictable_gridPoint {Y : ℝ≥0 → Ω → ℝ} (hY : StronglyAdapted ℱ Y) (n : ℕ) :
    IsStronglyPredictable ℱ (fun t ω ↦ Y (gridPoint n t) ω) := by
  refine StronglyAdapted.isStronglyPredictable_of_leftContinuous (fun t ↦ ?_) (fun ω a ↦ ?_)
  · exact (hY (gridPoint n t)).mono (ℱ.mono (gridPoint_le n t))
  · rcases eq_or_ne a 0 with rfl | ha
    · have h0 : Iio (0 : ℝ≥0) = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ by simp at hx
      rw [h0]
      simp [ContinuousWithinAt]
    · have hp := gridPoint_lt n (pos_iff_ne_zero.mpr ha)
      refine (continuousWithinAt_const (b := Y (gridPoint n a) ω)).congr_of_eventuallyEq ?_ rfl
      filter_upwards [Ioo_mem_nhdsLT hp] with s hs
      rw [gridPoint_eq_of_mem_Ioo n hs]

/-- **An adapted process with almost surely continuous paths has a predictable modification.**
There is a predictable process `Ŷ`, defined by a single formula in `Y`, with `Ŷ t ω = Y t ω` for
all `t ≤ T` and almost every `ω`. -/
theorem exists_predictable_modification {Y : ℝ≥0 → Ω → ℝ} (hY : StronglyAdapted ℱ Y) (T : ℝ≥0)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ Y t ω) (Icc 0 T)) :
    ∃ Ŷ : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ Ŷ ∧ ∀ᵐ ω ∂μ, ∀ t ≤ T, Ŷ t ω = Y t ω := by
  refine ⟨fun t ω ↦ limUnder atTop (fun n ↦ Y (gridPoint n t) ω), ?_, ?_⟩
  · rw [IsStronglyPredictable]
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact StronglyMeasurable.limUnder fun n ↦ isStronglyPredictable_gridPoint hY n
  · filter_upwards [hc] with ω hω t ht
    refine Tendsto.limUnder_eq ?_
    have hmem : ∀ n, gridPoint n t ∈ Icc (0 : ℝ≥0) T := fun n ↦
      ⟨zero_le, (gridPoint_le n t).trans ht⟩
    exact (hω t ⟨zero_le, ht⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_gridPoint t, Eventually.of_forall hmem⟩)

end MathFinLib.FilteredIto
