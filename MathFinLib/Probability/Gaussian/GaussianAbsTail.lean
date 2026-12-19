/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon, Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The tail of the absolute value of a centred Gaussian

The law of `|N(0, v)|` is the half-normal law, `(gaussianReal 0 v).map abs`. Its upper tail at a
positive level is twice the Gaussian tail: `P(|Z| ≥ a) = 2 P(Z ≥ a)`, by the symmetry of `Z`.

## Main results

* `MathFinLib.gaussianReal_map_abs_real_Ici`: `((gaussianReal 0 v).map abs).real (Ici a) =
  2 * (gaussianReal 0 v).real (Ici a)` for `0 < a`.
* `MathFinLib.gaussianReal_map_abs_real_Ici_of_nonpos`: the tail is `1` at a level `a ≤ 0`.

## Source

The tail identity is Anoop R. Menon's `gaussian_abs_tail`, from MindFormal (commit `f21542b`,
`MindFormal/Tools/ReflectedOU/HalfNormal.lean`, Apache-2.0); the nonpositive level is new.

## References

* [A. R. Menon, *MindFormal*][MenonMindFormal], `MindFormal/Tools/ReflectedOU/HalfNormal.lean`

## Tags

half-normal law, Gaussian tail, absolute value, symmetric law, MSC 60E05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- **The half-normal tail.** For a positive level `a`, the upper tail of `|Z|` with `Z` centred
Gaussian is twice that of `Z`. -/
theorem gaussianReal_map_abs_real_Ici {v : ℝ≥0} {a : ℝ} (ha : 0 < a) :
    ((gaussianReal 0 v).map abs).real (Ici a) = 2 * (gaussianReal 0 v).real (Ici a) := by
  have hn : (gaussianReal 0 v).real (Iic (-a)) = (gaussianReal 0 v).real (Ici a) := by
    have hm := gaussianReal_map_neg (μ := (0 : ℝ)) (v := v)
    rw [neg_zero] at hm
    have h := congrArg (fun m : Measure ℝ ↦ m.real (Ici a)) hm
    rw [map_measureReal_apply measurable_neg measurableSet_Ici] at h
    have he : Neg.neg ⁻¹' Ici a = Iic (-a) := by
      ext x
      simp only [mem_preimage, mem_Ici, mem_Iic]
      constructor <;> intro h <;> linarith
    simpa only [he] using h
  rw [map_measureReal_apply continuous_abs.measurable measurableSet_Ici]
  have he : abs ⁻¹' Ici a = Ici a ∪ Iic (-a) := by
    ext x
    simp only [mem_preimage, mem_Ici, mem_union, mem_Iic, le_abs]
    constructor <;> intro h <;> rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rw [he, measureReal_union (by
    apply Set.disjoint_left.mpr
    intro x hx hy
    simp only [mem_Ici, mem_Iic] at hx hy
    linarith) measurableSet_Iic, hn]
  ring

/-- The half-normal law charges every ray `[a, ∞)` with `a ≤ 0` fully. -/
theorem gaussianReal_map_abs_real_Ici_of_nonpos (v : ℝ≥0) {a : ℝ} (ha : a ≤ 0) :
    ((gaussianReal 0 v).map abs).real (Ici a) = 1 := by
  rw [map_measureReal_apply continuous_abs.measurable measurableSet_Ici]
  have hp : abs ⁻¹' Ici a = univ := by
    ext x
    simp only [mem_preimage, mem_Ici, mem_univ, iff_true]
    exact ha.trans (abs_nonneg x)
  rw [hp, probReal_univ]

end MathFinLib
