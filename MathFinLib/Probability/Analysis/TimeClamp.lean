/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Clamps of the real line

`clampM M` truncates a real number to `[-M, M]`. It is the usual way to pass from bounded to
unbounded integrands: the truncations of `x` are smaller than `x` in absolute value and equal to it
from some level on.

For `S < τ` there is a continuously differentiable `φ : ℝ → ℝ` that is the identity up to `S` and
stays below `τ`.  Composing a function of time with `φ` turns a function that is smooth before `τ`
into one that is smooth at all times and unchanged up to `S`.

## Main definitions

* `MathFinLib.clampM`: truncation to `[-M, M]`.

## Main results

* `MathFinLib.clampM_abs_le`, `MathFinLib.abs_clampM_le_abs`, `MathFinLib.clampM_eq_self`,
  `MathFinLib.tendsto_clampM`: the truncation is bounded by `M` and by `|x|`, is `x` for `|x| ≤ M`,
  and tends to `x`.
* `MathFinLib.exists_hasDerivAt_time_clamp`

## Tags

truncation, smooth truncation, time change, cutoff, MSC 26A24
-/

@[expose] public section

namespace MathFinLib

open Filter intervalIntegral
open scoped Topology

/-! ### Truncation to `[−M, M]` -/

/-- Truncation of a real to `[−M, M]`. -/
noncomputable def clampM (M x : ℝ) : ℝ := max (-M) (min M x)

@[simp] lemma clampM_abs_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clampM M x| ≤ M := by
  rw [clampM, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- The clamp map `clampM M` is continuous (a composition of continuous truncations). -/
lemma continuous_clampM (M : ℝ) : Continuous (clampM M) := by
  unfold clampM; fun_prop

/-- The clamp map `clampM M` is measurable. -/
lemma measurable_clampM (M : ℝ) : Measurable (clampM M) := (continuous_clampM M).measurable

/-- `clamp_M(x) = x` once `|x| ≤ M`. -/
lemma clampM_eq_self {M x : ℝ} (h : |x| ≤ M) : clampM M x = x := by
  rw [abs_le] at h
  rw [clampM, min_eq_right h.2, max_eq_right h.1]

/-- Truncation does not increase the absolute value. -/
lemma abs_clampM_le_abs {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clampM M x| ≤ |x| := by
  rcases le_total |x| M with h | h
  · rw [clampM_eq_self h]
  · exact (clampM_abs_le hM x).trans h

/-- Truncation is a contraction. -/
lemma abs_clampM_sub_le (M x y : ℝ) : |clampM M x - clampM M y| ≤ |x - y| := by
  refine (abs_max_sub_max_le_max (-M) (min M x) (-M) (min M y)).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max M x M y).trans (max_le (by simp) le_rfl)

/-- Truncation is a contraction toward any target in the range: for `|g| ≤ M`,
`|clampM M x − g| ≤ |x − g|`. -/
lemma clampM_dist_le {M g x : ℝ} (hg : |g| ≤ M) : |clampM M x - g| ≤ |x - g| := by
  simpa only [clampM_eq_self hg] using abs_clampM_sub_le M x g

/-- The truncation error is at most `|x|`. -/
lemma clampM_sub_self_abs_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clampM M x - x| ≤ |x| := by
  rw [clampM]
  rcases le_total x (-M) with h | h
  · rw [min_eq_right (by linarith), max_eq_left h,
        abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rcases le_total x M with h2 | h2
    · rw [min_eq_right h2, max_eq_right h, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left h2, max_eq_right (by linarith),
          abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- The truncations at the levels `n` tend to the number. -/
lemma tendsto_clampM (x : ℝ) : Tendsto (fun n : ℕ ↦ clampM n x) atTop (𝓝 x) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |x|] with n hn
  exact (clampM_eq_self hn).symm

/-! ### A smooth clamp -/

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
