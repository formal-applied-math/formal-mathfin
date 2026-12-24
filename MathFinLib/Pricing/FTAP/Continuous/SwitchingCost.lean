/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.StableGains
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A bounded strictly convex criterion for switching

For payoffs above `-a`, minimize the expected reciprocal of `1 + a` plus the
payoff. Strict convexity controls terminal discrepancies. Switching from one
process to another when the first exceeds the second exploits discrepancies
before the last date. A single inequality quantifies both effects.

## Main definitions

* `Switching.loss` is the pointwise loss and `Switching.cost` its expectation.
* `Switching.reduction` measures an improvement from averaging or switching.

## Main results

* `Switching.loss_comparison` quantifies the pointwise decrease.
* `Switching.cost_comparison` gives the integrated inequality.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]
* [C. Cuchiero and J. Teichmann, *A convergence result for the Emery topology and a variant of
  the proof of the fundamental theorem of asset pricing*][CuchieroTeichmann2015], Sections 2–3

## Tags

switching, strictly convex loss, admissible strategies, JEL G13, MSC 60G44
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory.Switching

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {a ε R η x y z : ℝ}

/-- A decreasing, strictly convex function on the half-line starting at `-a`. -/
noncomputable def loss (a x : ℝ) : ℝ := (1 + a + x)⁻¹

lemma loss_mem (hx : -a ≤ x) : loss a x ∈ Ioc 0 1 := by
  have hd : 1 ≤ 1 + a + x := by linarith
  exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ hd⟩

lemma gap (hx : -a ≤ x) (hy : -a ≤ y) :
    (loss a y - loss a x) ^ 2 ≤
      2 * (loss a x + loss a y - 2 * loss a ((x + y) / 2)) := by
  have hp : 0 < 1 + a + x := by linarith
  have hq : 0 < 1 + a + y := by linarith
  have hr : 0 < 1 + a + x + (1 + a + y) := add_pos hp hq
  have he : (loss a y - loss a x) ^ 2 = (loss a x + loss a y) *
      (loss a x + loss a y - 2 * loss a ((x + y) / 2)) := by
    unfold loss
    rw [show 1 + a + (x + y) / 2 = (1 + a + x + (1 + a + y)) / 2 by ring]
    field_simp
    ring
  have hu : loss a x + loss a y ≤ 2 := by linarith [(loss_mem hx).2, (loss_mem hy).2]
  have hl : 0 < loss a x + loss a y := add_pos (loss_mem hx).1 (loss_mem hy).1
  have ht : 0 ≤ loss a x + loss a y - 2 * loss a ((x + y) / 2) := by
    apply nonneg_of_mul_nonneg_right _ hl
    rw [← he]
    exact sq_nonneg _
  rw [he]
  exact mul_le_mul_of_nonneg_right hu ht

/-- Guaranteed reduction in loss from a fixed gain when the final value
of the second process is at most `R`. -/
noncomputable def reduction (a R ε : ℝ) : ℝ :=
  ε / ((1 + a + R) * (1 + a + R + ε))

lemma on_switch (hy : -a ≤ y) (hr : y ≤ R) (hs : y + ε ≤ z) (hε : 0 < ε) :
    loss a z + reduction a R ε ≤ loss a y := by
  have hp : 0 < 1 + a + y := by linarith
  have hq : 0 < 1 + a + y + ε := by linarith
  have hl : 0 < 1 + a + R := by linarith
  calc
    _ ≤ (1 + a + y + ε)⁻¹ + ε / ((1 + a + y) * (1 + a + y + ε)) := by
      unfold loss reduction
      refine add_le_add (inv_anti₀ hq ?_) ?_
      · linarith
      · exact div_le_div_of_nonneg_left hε.le (by positivity)
          (mul_le_mul (by linarith) (by linarith) hq.le hl.le)
    _ = _ := by unfold loss; field_simp

lemma loss_comparison (hx : -a ≤ x) (hy : -a ≤ y) (hη : 0 < η)
    (hs : z ≤ max (loss a x) (loss a y)) :
    η * z + loss a ((x + y) / 2) ≤
      η * loss a x + η ^ 2 + (loss a x + loss a y) / 2 := by
  rcases le_max_iff.mp hs with hs' | hs'
  · nlinarith only [gap hx hy, sq_nonneg (loss a y - loss a x),
      mul_le_mul_of_nonneg_left hs' hη.le, sq_nonneg η]
  · nlinarith only [gap hx hy, sq_nonneg (2 * η - (loss a y - loss a x)),
      mul_le_mul_of_nonneg_left hs' hη.le]

/-- The expectation to be minimized. -/
noncomputable def cost (P : Measure Ω) (a : ℝ) (F : Ω → ℝ) : ℝ :=
  ∫ ω, loss a (F ω) ∂P

variable {X Y Z : Ω → ℝ}

lemma integrable_loss (hm : Measurable X) (hx : ∀ᵐ ω ∂P, -a ≤ X ω) :
    Integrable (fun ω ↦ loss a (X ω)) P := by
  refine Integrable.of_bound (show Measurable (fun ω ↦ loss a (X ω)) by
    unfold loss; fun_prop).aestronglyMeasurable 1 ?_
  filter_upwards [hx] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (loss_mem hω).1]
  exact (loss_mem hω).2

lemma cost_mem (hm : Measurable X) (hx : ∀ᵐ ω ∂P, -a ≤ X ω) :
    cost P a X ∈ Icc 0 1 := by
  refine ⟨integral_nonneg_of_ae (hx.mono fun _ hω ↦ (loss_mem hω).1.le), ?_⟩
  have h := integral_mono_ae (integrable_loss hm hx) (integrable_const (1 : ℝ))
    (hx.mono fun _ hω ↦ (loss_mem hω).2)
  simpa only [cost, integral_const, probReal_univ, one_smul] using h

/-- Quantitative estimate on the event where switching gives a fixed
improvement and the comparison process ends below `R`. -/
lemma cost_comparison (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hx : ∀ᵐ ω ∂P, -a ≤ X ω) (hy : ∀ᵐ ω ∂P, -a ≤ Y ω) (hε : 0 < ε) (hη : 0 < η)
    (hs : ∀ ω, Z ω = X ω ∨ Y ω + ε ≤ Z ω) (R : ℝ) :
    η * (cost P a Z + P.real {ω | Y ω + ε ≤ Z ω ∧ Y ω ≤ R} * reduction a R ε) +
        cost P a (fun ω ↦ (X ω + Y ω) / 2) ≤
      η * cost P a X + η ^ 2 + (cost P a X + cost P a Y) / 2 := by
  let A := {ω | Y ω + ε ≤ Z ω ∧ Y ω ≤ R}
  have hA : MeasurableSet A :=
    (measurableSet_le (hY.add measurable_const) hZ).inter (measurableSet_le hY measurable_const)
  have hi := (integrable_const (reduction a R ε) (μ := P)).indicator hA
  have ix := integrable_loss hX hx
  have iy := integrable_loss hY hy
  have iz := integrable_loss (a := a) (P := P) hZ (by
    filter_upwards [hx, hy] with ω hx' hy'
    rcases hs ω with h | h <;> linarith)
  have im := integrable_loss (X := fun ω ↦ (X ω + Y ω) / 2) (P := P) (a := a) (by fun_prop)
    (by filter_upwards [hx, hy] with ω hx' hy'; linarith)
  have hc := integral_mono_ae (((iz.add hi).const_mul η).add im)
    (((ix.const_mul η).add (integrable_const (η ^ 2))).add ((ix.add iy).div_const 2)) (by
      filter_upwards [hx, hy] with ω h₁ h₂
      apply loss_comparison h₁ h₂ hη
      rw [Pi.add_apply]
      by_cases ha : ω ∈ A
      · rw [indicator_of_mem ha]
        exact (on_switch h₂ ha.2 ha.1 hε).trans (le_max_right _ _)
      · rw [indicator_of_notMem ha, add_zero]
        rcases hs ω with he | he
        · rw [he]
          exact le_max_left _ _
        · exact (inv_anti₀ (show 0 < 1 + a + Y ω by linarith) (show
            1 + a + Y ω ≤ 1 + a + Z ω by linarith)).trans (le_max_right _ _))
  rw [integral_add' ((iz.add hi).const_mul η) im, integral_const_mul, integral_add' iz hi,
    integral_add' ((ix.const_mul η).add (integrable_const _)) ((ix.add iy).div_const 2),
    integral_add' (ix.const_mul η) (integrable_const _), integral_const_mul,
    integral_div, integral_add' ix iy, integral_const, probReal_univ, one_smul,
    integral_indicator hA, setIntegral_const, smul_eq_mul] at hc
  exact hc

end ProbabilityTheory.Switching
