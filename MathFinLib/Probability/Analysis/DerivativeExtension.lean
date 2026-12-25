/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.ProjIcc

/-!
# Extending a continuously differentiable function from an interval to the line

The coefficients of a pricing formula are often known only up to the maturity: they solve an
ordinary differential equation on `[0, T]`, with one-sided derivatives at the ends. Itô's formula
is stated for functions with a derivative at every time. The two meet because a function with a
continuous derivative on `[a, b]` is the restriction of one with a continuous derivative on the
whole line: freeze the derivative outside the interval, and integrate it.

## Main results

* `MathFinLib.exists_hasDerivAt_eqOn`

## Tags

continuously differentiable, extension, fundamental theorem of calculus, MSC 26A24
-/

@[expose] public section

open Set MeasureTheory

namespace MathFinLib

/-- A function with a continuous derivative on `[a, b]` agrees there with a function whose
derivative exists and is continuous on the whole line, and so do the derivatives. -/
theorem exists_hasDerivAt_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a ≤ b) {g g' : ℝ → E}
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t) (hg' : ContinuousOn g' (Icc a b)) :
    ∃ G G' : ℝ → E, (∀ t, HasDerivAt G (G' t) t) ∧ Continuous G' ∧ EqOn G g (Icc a b) ∧
      EqOn G' g' (Icc a b) := by
  let G' : ℝ → E := IccExtend hab ((Icc a b).domRestrict g')
  have hc : Continuous G' := (continuousOn_iff_continuous_domRestrict.1 hg').Icc_extend'
  have he : EqOn G' g' (Icc a b) := fun t ht ↦ IccExtend_of_mem hab _ ht
  refine ⟨fun t ↦ g a + ∫ s in a..t, G' s, G', fun t ↦
    (hc.integral_hasStrictDerivAt a t).hasDerivAt.const_add _, hc, fun t ht ↦ ?_, he⟩
  have h : ∫ s in a..t, G' s = g t - g a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (fun s hs ↦ (hg s ⟨hs.1, hs.2.trans ht.2⟩).continuousWithinAt.mono
        (Icc_subset_Icc_right ht.2)) (fun s hs ↦ ?_) (hc.intervalIntegrable _ _)
    rw [he ⟨hs.1.le, hs.2.le.trans ht.2⟩]
    exact (hg s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
  simp only [h, add_sub_cancel]

end MathFinLib
