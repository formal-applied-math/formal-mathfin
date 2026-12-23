/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Mollification of a continuous function

Two facts about the convolution of a compactly supported continuous kernel with a continuous
function on a finite-dimensional real normed space.  The line derivative of the convolution is the
convolution of the line derivative, when the latter exists everywhere and is continuous; no other
regularity of the function is asked.  Mollifications by normalised bump functions of outer radius
at most one are bounded on each compact set uniformly in the bump.

## Main results

* `MathFinLib.hasLineDerivAt_convolution`
* `MathFinLib.exists_abs_normed_convolution_le`

## Tags

mollification, convolution, line derivative, bump function, MSC 26E10, MSC 44A35
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter Metric ContinuousLinearMap
open scoped Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E}

omit [FiniteDimensional ℝ E] in
/-- **Mollification commutes with a continuous line derivative.** For a continuous compactly
supported kernel `ρ`, a continuous `u` whose line derivative `u'` along `e` exists everywhere and
is continuous, the line derivative of `ρ ⋆ u` along `e` is `ρ ⋆ u'`. -/
theorem hasLineDerivAt_convolution [IsFiniteMeasureOnCompacts ν] {ρ u u' : E → ℝ}
    (hρ : Continuous ρ) (hρs : HasCompactSupport ρ) (hu : Continuous u) (hu' : Continuous u')
    {e : E} (hd : ∀ p, HasLineDerivAt ℝ u (u' p) p e) (p : E) :
    HasLineDerivAt ℝ (ρ ⋆[lsmul ℝ ℝ, ν] u) ((ρ ⋆[lsmul ℝ ℝ, ν] u') p) p e := by
  have hline (q : E) (h : ℝ) :
      HasDerivAt (fun r : ℝ ↦ u (q + r • e)) (u' (q + h • e)) h := by
    have h1 : HasDerivAt (fun r : ℝ ↦ u (q + h • e + r • e)) (u' (q + h • e)) (h - h) := by
      rw [sub_self]
      exact hd (q + h • e)
    convert h1.comp_sub_const h h using 2 with r
    rw [add_assoc, ← add_smul, add_sub_cancel]
  obtain ⟨M, hM⟩ := ((hρs.isCompact.prod (isCompact_closedBall (0 : ℝ) 1)).image
    (f := fun w : E × ℝ ↦ p - w.1 + w.2 • e) (by fun_prop)).exists_bound_of_continuousOn
    hu'.continuousOn
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := fun h w ↦ ρ w * u (p - w + h • e))
    (F' := fun h w ↦ ρ w * u' (p - w + h • e)) (x₀ := 0)
    (bound := fun w ↦ ‖ρ w‖ * M) (ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun h ↦ (hρ.mul (hu.comp (by fun_prop))).aestronglyMeasurable)
    ((hρ.mul (hu.comp (by fun_prop))).integrable_of_hasCompactSupport hρs.mul_right)
    (hρ.mul (hu'.comp (by fun_prop))).aestronglyMeasurable
    (ae_of_all _ fun w h hh ↦ by
      by_cases hw : w ∈ tsupport ρ
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hM _ ⟨(w, h), ⟨hw, ball_subset_closedBall hh⟩, rfl⟩)
          (norm_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport hw])
    ((hρ.norm.integrable_of_hasCompactSupport hρs.norm).mul_const M)
    (ae_of_all _ fun w h _ ↦ (hline (p - w) h).const_mul (ρ w))).2
  have hmol (h : ℝ) :
      (ρ ⋆[lsmul ℝ ℝ, ν] u) (p + h • e) = ∫ w, ρ w * u (p - w + h • e) ∂ν := by
    simp only [convolution_def, lsmul_apply, smul_eq_mul, sub_add_eq_add_sub]
  have h2 : (ρ ⋆[lsmul ℝ ℝ, ν] u') p = ∫ w, ρ w * u' (p - w + (0 : ℝ) • e) ∂ν := by
    simp only [convolution_def, lsmul_apply, smul_eq_mul, zero_smul, add_zero]
  rw [h2]
  exact key.congr_of_eventuallyEq (Eventually.of_forall fun h ↦ hmol h)

/-- Mollifications of a continuous function by normalised bumps of outer radius at most one are
bounded on a compact set, uniformly in the bump. -/
theorem exists_abs_normed_convolution_le [ν.IsAddHaarMeasure] {u : E → ℝ} (hu : Continuous u)
    {K : Set E} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ φ : ContDiffBump (0 : E), φ.rOut ≤ 1 → ∀ p ∈ K,
      |(φ.normed ν ⋆[lsmul ℝ ℝ, ν] u) p| ≤ C := by
  have := FiniteDimensional.proper ℝ E
  obtain ⟨C, hC⟩ := (hK.cthickening (r := 1)).exists_bound_of_continuousOn hu.continuousOn
  refine ⟨3 * |C|, by positivity, fun φ hφ p hp ↦ ?_⟩
  have hmem {q : E} (hq : dist q p ≤ 1) : |u q| ≤ |C| :=
    (hC q (mem_cthickening_of_dist_le q p 1 K hp hq)).trans (le_abs_self C)
  have h := φ.dist_normed_convolution_le (μ := ν) (g := u) (x₀ := p) (ε := 2 * |C|)
    hu.aestronglyMeasurable fun q hq ↦ by
      rw [Real.dist_eq, two_mul]
      exact (abs_sub _ _).trans (add_le_add (hmem ((mem_ball.mp hq).le.trans hφ))
        (hmem (by rw [dist_self]; exact zero_le_one)))
  rw [Real.dist_eq] at h
  have h' := hmem (q := p) (by rw [dist_self]; exact zero_le_one)
  have htri := abs_add_le ((φ.normed ν ⋆[lsmul ℝ ℝ, ν] u) p - u p) (u p)
  rw [sub_add_cancel] at htri
  exact htri.trans (by linarith)

end MathFinLib
