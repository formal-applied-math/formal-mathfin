/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Truncation of real numbers

`clampM M` truncates a real number to `[-M, M]`. It is the usual way to pass from bounded to
unbounded integrands: the truncations of `x` are smaller than `x` in absolute value and equal to it
from some level on.

## Main definitions

* `MathFinLib.clampM`: truncation to `[-M, M]`.

## Main results

* `MathFinLib.clampM_abs_le`, `MathFinLib.abs_clampM_le_abs`, `MathFinLib.clampM_eq_self`,
  `MathFinLib.tendsto_clampM`: the truncation is bounded by `M` and by `|x|`, is `x` for `|x| ≤ M`,
  and tends to `x`.
* `MathFinLib.lipschitzWith_clampM`: the truncation is `1`-Lipschitz.
* `MathFinLib.tendsto_Lp_clampM`: the truncations of an `L²` function converge to it in `L²`.

## Tags

truncation, clamp, bounded approximation, MSC 26B05
-/

@[expose] public section

namespace MathFinLib

open Filter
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

/-- The clamp map `clampM M` is `1`-Lipschitz. -/
lemma lipschitzWith_clampM (M : ℝ) : LipschitzWith 1 (clampM M) :=
  (LipschitzWith.id.const_min M).const_max (-M)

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

/-- The truncations of an `L²` function at the levels `n` converge to it in `L²`. -/
theorem tendsto_Lp_clampM {α : Type*} {m : MeasurableSpace α} {ν : MeasureTheory.Measure α}
    (f : MeasureTheory.Lp ℝ 2 ν) {fn : ℕ → MeasureTheory.Lp ℝ 2 ν}
    (h : ∀ n, fn n =ᵐ[ν] fun z ↦ clampM n (f z)) : Tendsto fn atTop (𝓝 f) := by
  have key : Tendsto (fun n : ℕ ↦ ∫ z, (clampM n (f z) - f z) ^ 2 ∂ν) atTop (𝓝 0) := by
    have hD := MeasureTheory.tendsto_integral_of_dominated_convergence (μ := ν)
      (F := fun (n : ℕ) z ↦ (clampM n (f z) - f z) ^ 2) (f := fun _ ↦ (0 : ℝ))
      (fun z ↦ f z ^ 2)
      (fun n ↦ (((continuous_clampM n).comp_aestronglyMeasurable
        (MeasureTheory.Lp.aestronglyMeasurable f)).sub
          (MeasureTheory.Lp.aestronglyMeasurable f)).pow 2)
      (MeasureTheory.Lp.memLp f).integrable_sq
      (fun n ↦ MeasureTheory.ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.2 (clampM_sub_self_abs_le n.cast_nonneg _))
      (MeasureTheory.ae_of_all _ fun z ↦ by
        simpa using ((tendsto_clampM (f z)).sub_const (f z)).pow 2)
    simpa using hD
  have hn (n : ℕ) : ‖fn n - f‖ ^ 2 = ∫ z, (clampM n (f z) - f z) ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [MeasureTheory.Lp.coeFn_sub (fn n) f, h n] with z h1 h2
    rw [real_inner_self_eq_norm_sq, h1, Pi.sub_apply, h2, Real.norm_eq_abs, sq_abs]
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp (key.congr fun n ↦ (hn n).symm)
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt

end MathFinLib
