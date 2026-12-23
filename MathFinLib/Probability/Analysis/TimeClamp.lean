/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A continuously differentiable clamp of the time axis

For `S < τ` there is a continuously differentiable `φ : ℝ → ℝ` that is the identity up to `S` and
stays below `τ`.  Composing a function of time with `φ` turns a function that is smooth before `τ`
into one that is smooth at all times and unchanged up to `S`.

## Main results

* `MathFinLib.exists_hasDerivAt_time_clamp`

## Tags

smooth truncation, time change, cutoff, MSC 26A24
-/

@[expose] public section

namespace MathFinLib

open intervalIntegral

/-- For `S < τ` there is a continuously differentiable `φ` with `φ t = t` and `φ' t = 1` for
`t ≤ S`, and `φ t < τ` for every `t`: the primitive of `exp (-(t - S)⁺ / (τ - S))`. -/
theorem exists_hasDerivAt_time_clamp {S τ : ℝ} (h : S < τ) :
    ∃ φ φ' : ℝ → ℝ, (∀ t, HasDerivAt φ (φ' t) t) ∧ Continuous φ' ∧
      (∀ t ≤ S, φ t = t) ∧ (∀ t ≤ S, φ' t = 1) ∧ ∀ t, φ t < τ := by
  set d := τ - S with hd
  have hd0 : 0 < d := sub_pos.2 h
  set φ' : ℝ → ℝ := fun t ↦ Real.exp (-(max (t - S) 0) / d) with hφ'
  have hc : Continuous φ' := by fun_prop
  have h1 (t : ℝ) (ht : t ≤ S) : φ' t = 1 := by
    simp [hφ', max_eq_right (sub_nonpos.2 ht)]
  have hid (t : ℝ) (ht : t ≤ S) : S + ∫ s in S..t, φ' s = t := by
    rw [integral_congr (g := fun _ ↦ (1 : ℝ)) fun s hs ↦
      h1 s ((Set.uIcc_of_ge ht ▸ hs : s ∈ Set.Icc t S)).2]
    simp
  refine ⟨fun t ↦ S + ∫ s in S..t, φ' s, φ', fun t ↦ ?_, hc, hid, h1, fun t ↦ ?_⟩
  · exact (integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add S
  rcases le_or_gt t S with ht | ht
  · simp only [hid t ht]
    exact ht.trans_lt h
  have hF (s : ℝ) : HasDerivAt (fun s ↦ -d * Real.exp (-(s - S) / d))
      (Real.exp (-(s - S) / d)) s := by
    refine (((((hasDerivAt_id' s).sub_const S).neg.div_const d).exp).const_mul (-d)).congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp
  have hI : ∫ s in S..t, φ' s = -d * Real.exp (-(t - S) / d) - -d * Real.exp (-(S - S) / d) := by
    rw [integral_congr (g := fun s ↦ Real.exp (-(s - S) / d)) fun s hs ↦ by
      have hs' : S ≤ s := ((Set.uIcc_of_le ht.le ▸ hs : s ∈ Set.Icc S t)).1
      simp only [hφ', max_eq_left (sub_nonneg.2 hs')]]
    exact integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s)
      ((by fun_prop : Continuous fun s ↦ Real.exp (-(s - S) / d)).intervalIntegrable _ _)
  change S + ∫ s in S..t, φ' s < τ
  rw [hI, sub_self, neg_zero, zero_div, Real.exp_zero]
  nlinarith [mul_pos hd0 (Real.exp_pos (-(t - S) / d))]

end MathFinLib
