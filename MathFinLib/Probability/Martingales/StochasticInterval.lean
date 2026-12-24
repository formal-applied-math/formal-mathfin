/-
Copyright (c) 2026 Granville Gu, axknxla, Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu, axknxla, Raphael Coelho
-/
module

public import MathFinLib.Init
public import BrownianMotion.StochasticIntegral.StochasticInterval
public import Mathlib.Probability.Process.Predictable

/-!
# The interval of a stopping time

For a stopping time `τ` the sets `⟦0, τ⟧ = {(t, ω) | t ≤ τ ω}` and `⟧0, τ⟧ = {(t, ω) | 0 < t ≤ τ ω}`
are predictable. They are BrownianMotion's stochastic intervals `stochIcc 0 τ` and `stochIoc 0 τ`,
for a time `τ` that may be infinite. A finite time `τ : Ω → ℝ≥0` is read as one of these.

The proof is one line of mathematics: `t > τ ω` exactly when `t > q ≥ τ ω` for some rational `q`, so
the times after `τ` are a countable union of the predictable rectangles `(q, ∞) × {τ ≤ q}`.

## Main definitions

* `cutIoc`: an integrand on `⟧0, τ⟧`, and `0` elsewhere.

## Main results

* `measurableSet_stochIcc_zero`, `measurableSet_stochIoc_zero`: the intervals are predictable.
* `stronglyMeasurable_cutIoc`: a predictable process cut at a stopping time is predictable.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter III

## Tags

stochastic interval, stopping time, predictable process, MSC 60G40, MSC 60G07
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

variable {Ω : Type*}

/-! ### Membership -/

section Membership

variable {τ : Ω → WithTop ℝ≥0} {υ : Ω → ℝ≥0} {p : ℝ≥0 × Ω}

theorem mem_stochIcc_zero : p ∈ stochIcc 0 τ ↔ (p.1 : WithTop ℝ≥0) ≤ τ p.2 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨(zero_le : (0 : WithTop ℝ≥0) ≤ p.1), h⟩⟩

theorem mem_stochIoc_zero : p ∈ stochIoc 0 τ ↔ 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ τ p.2 :=
  ⟨fun h ↦ ⟨WithTop.coe_pos.1 h.1, h.2⟩, fun h ↦ ⟨WithTop.coe_pos.2 h.1, h.2⟩⟩

theorem mem_stochIcc_zero_coe :
    p ∈ stochIcc 0 (fun ω ↦ (υ ω : WithTop ℝ≥0)) ↔ p.1 ≤ υ p.2 :=
  mem_stochIcc_zero.trans WithTop.coe_le_coe

theorem mem_stochIoc_zero_coe :
    p ∈ stochIoc 0 (fun ω ↦ (υ ω : WithTop ℝ≥0)) ↔ p.1 ∈ Ioc 0 (υ p.2) :=
  mem_stochIoc_zero.trans (and_congr_right fun _ ↦ WithTop.coe_le_coe)

/-- A process switched off after the finite time `υ`, pointwise. -/
theorem indicator_stochIcc_zero_coe {E : Type*} [Zero E] (υ : Ω → ℝ≥0) (H : ℝ≥0 × Ω → E)
    (p : ℝ≥0 × Ω) :
    (stochIcc 0 fun ω ↦ (υ ω : WithTop ℝ≥0)).indicator H p = if p.1 ≤ υ p.2 then H p else 0 := by
  by_cases hp : p.1 ≤ υ p.2
  · rw [indicator_of_mem (mem_stochIcc_zero_coe.2 hp), ite_eq_left hp]
  · rw [indicator_of_notMem (mt mem_stochIcc_zero_coe.1 hp), ite_eq_right hp]

end Membership

/-! ### Predictability -/

section Predictable

variable {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0}

/-- The times after a stopping time form a predictable set. -/
theorem measurableSet_predictable_lt (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | τ p.2 < p.1} := by
  have e : {p : ℝ≥0 × Ω | τ p.2 < p.1}
      = ⋃ q : ℚ, Ioi (q : ℝ).toNNReal ×ˢ {ω | τ ω ≤ (q : ℝ).toNNReal} := by
    ext p
    rw [mem_iUnion]
    refine ⟨fun h ↦ ?_, fun ⟨q, h1, h2⟩ ↦
      show τ p.2 < p.1 from lt_of_le_of_lt h2 (WithTop.coe_lt_coe.2 h1)⟩
    have h' : τ p.2 < p.1 := h
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 h'.ne_top
    rw [← ha, WithTop.coe_lt_coe] at h'
    obtain ⟨q, -, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn a p.1).1 h'
    exact ⟨q, h2, ha.symm.trans_le (WithTop.coe_le_coe.2 h1.le)⟩
  rw [e]
  exact .iUnion fun q ↦ measurableSet_predictable_Ioi_prod (hτ _)

/-- The interval `⟦0, τ⟧` of a stopping time is predictable. -/
theorem measurableSet_stochIcc_zero (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[𝓕.predictable] (stochIcc 0 τ) := by
  have e : stochIcc 0 τ = {p : ℝ≥0 × Ω | τ p.2 < p.1}ᶜ :=
    Set.ext fun _ ↦ mem_stochIcc_zero.trans not_lt.symm
  rw [e]
  exact (measurableSet_predictable_lt hτ).compl

/-- The interval `⟧0, τ⟧` of a stopping time is predictable. -/
theorem measurableSet_stochIoc_zero (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[𝓕.predictable] (stochIoc 0 τ) := by
  have e : stochIoc 0 τ = Ioi 0 ×ˢ univ ∩ stochIcc 0 τ := by
    ext p
    simp only [mem_stochIoc_zero, mem_inter_iff, mem_prod, mem_Ioi, mem_univ, and_true,
      mem_stochIcc_zero]
  rw [e]
  exact (measurableSet_predictable_Ioi_prod MeasurableSet.univ).inter
    (measurableSet_stochIcc_zero hτ)

end Predictable

/-! ### Integrands cut at a stopping time -/

section Cut

variable {E : Type*} {τ : Ω → WithTop ℝ≥0}

/-- `H` on the stochastic interval `⟧0, τ⟧`, and `0` elsewhere. -/
noncomputable def cutIoc [Zero E] (τ : Ω → WithTop ℝ≥0) (H : ℝ≥0 × Ω → E) : ℝ≥0 × Ω → E :=
  (stochIoc 0 τ).indicator H

theorem cutIoc_of_mem [Zero E] {z : ℝ≥0 × Ω} (hz : z ∈ stochIoc 0 τ) (H : ℝ≥0 × Ω → E) :
    cutIoc τ H z = H z :=
  indicator_of_mem hz H

theorem cutIoc_of_notMem [Zero E] {z : ℝ≥0 × Ω} (hz : z ∉ stochIoc 0 τ) (H : ℝ≥0 × Ω → E) :
    cutIoc τ H z = 0 :=
  indicator_of_notMem hz H

theorem cutIoc_of_le [Zero E] {H : ℝ≥0 × Ω → E} {t : ℝ≥0} {ω : Ω} (h0 : 0 < t)
    (h : (t : WithTop ℝ≥0) ≤ τ ω) : cutIoc τ H (t, ω) = H (t, ω) :=
  indicator_of_mem (mem_stochIoc_zero.2 ⟨h0, h⟩) H

/-- After `τ` the process cut at `τ` is `0`. -/
theorem cutIoc_of_lt [Zero E] {H : ℝ≥0 × Ω → E} {t : ℝ≥0} {ω : Ω} (h : τ ω < t) :
    cutIoc τ H (t, ω) = 0 :=
  cutIoc_of_notMem (fun hz ↦ h.not_ge (mem_stochIoc_zero.1 hz).2) H

theorem cutIoc_congr [Zero E] {H G : ℝ≥0 × Ω → E}
    (h : ∀ ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ τ ω → H (t, ω) = G (t, ω)) :
    cutIoc τ H = cutIoc τ G :=
  indicator_congr fun z hz ↦ have hz' := mem_stochIoc_zero.1 hz
    h z.2 z.1 hz'.1 hz'.2

/-- On each path, cutting at a finite time `υ` is the indicator of `(0, υ ω]`. -/
theorem cutIoc_coe_apply [Zero E] (υ : Ω → ℝ≥0) (H : ℝ≥0 × Ω → E) (s : ℝ≥0) (ω : Ω) :
    cutIoc (fun ω ↦ (υ ω : WithTop ℝ≥0)) H (s, ω)
      = (Ioc 0 (υ ω)).indicator (fun s ↦ H (s, ω)) s := by
  by_cases hs : s ∈ Ioc 0 (υ ω)
  · rw [indicator_of_mem hs]
    exact indicator_of_mem ((mem_stochIoc_zero_coe (υ := υ) (p := (s, ω))).2 hs) H
  · rw [indicator_of_notMem hs]
    exact indicator_of_notMem
      (fun h ↦ hs ((mem_stochIoc_zero_coe (υ := υ) (p := (s, ω))).1 h)) H

theorem cutIoc_mul (τ : Ω → WithTop ℝ≥0) (G H : ℝ≥0 × Ω → ℝ) :
    cutIoc τ (G * H) = G * cutIoc τ H :=
  funext fun _ ↦ indicator_mul_right _ G H

theorem abs_cutIoc_le (τ : Ω → WithTop ℝ≥0) (H : ℝ≥0 × Ω → ℝ) (z : ℝ≥0 × Ω) :
    |cutIoc τ H z| ≤ |H z| :=
  norm_indicator_le_norm_self H z

theorem cutIoc_add_smul (a : ℝ) (H G : ℝ≥0 × Ω → ℝ) :
    cutIoc τ (H + a • G) = cutIoc τ H + a • cutIoc τ G := by
  ext z
  by_cases hz : z ∈ stochIoc 0 τ
  · simp only [cutIoc, Pi.add_apply, Pi.smul_apply, indicator_of_mem hz]
  · simp only [cutIoc, Pi.add_apply, Pi.smul_apply, indicator_of_notMem hz, smul_zero, add_zero]

/-- A process which is at most `c` on `⟧0, τ⟧` is bounded once it is cut. -/
theorem abs_cutIoc_le_max {H : ℝ≥0 × Ω → ℝ} {c : ℝ}
    (h : ∀ ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ τ ω → |H (t, ω)| ≤ c) (z : ℝ≥0 × Ω) :
    |cutIoc τ H z| ≤ max c 0 := by
  by_cases hz : z ∈ stochIoc 0 τ
  · have hz' := mem_stochIoc_zero.1 hz
    rw [cutIoc, indicator_of_mem hz]
    exact (h z.2 z.1 hz'.1 hz'.2).trans (le_max_left _ _)
  · rw [cutIoc, indicator_of_notMem hz, abs_zero]
    exact le_max_right _ _

theorem tendsto_cutIoc {Hn : ℕ → ℝ≥0 × Ω → ℝ} {H : ℝ≥0 × Ω → ℝ} {z : ℝ≥0 × Ω}
    (h : Tendsto (fun n ↦ Hn n z) atTop (𝓝 (H z))) :
    Tendsto (fun n ↦ cutIoc τ (Hn n) z) atTop (𝓝 (cutIoc τ H z)) := by
  by_cases hz : z ∈ stochIoc 0 τ
  · simpa only [cutIoc, indicator_of_mem hz] using h
  · simpa only [cutIoc, indicator_of_notMem hz] using tendsto_const_nhds

/-- A predictable process cut at a stopping time is predictable. -/
theorem stronglyMeasurable_cutIoc [Zero E] [TopologicalSpace E] {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (hτ : IsStoppingTime 𝓕 τ) {H : ℝ≥0 × Ω → E}
    (hH : StronglyMeasurable[𝓕.predictable] H) :
    StronglyMeasurable[𝓕.predictable] (cutIoc τ H) :=
  hH.indicator (measurableSet_stochIoc_zero hτ)

end Cut

end MathFinLib
