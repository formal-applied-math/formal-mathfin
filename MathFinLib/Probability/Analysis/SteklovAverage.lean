/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.FiniteMeasureCauchySchwarz
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The Steklov average of a function

The Steklov average of `f : ℝ → ℝ` with the step `h > 0` is the mean of `f` over `[x, x + h]`.
Let a finite family `f j` have the modulus of continuity
`∑ⱼ (f j x - f j y)² ≤ A (|x - y| + |x - y|²)`. Near each other its values differ as those of a
square root may, and far from each other as those of a Lipschitz function. The averages

* are close to the family, `∑ⱼ (S f j x - f j x)² ≤ A (h + h²)`, and
* are Lipschitz continuous with the constant `√(A (h + h²)) / h`.

So such a family is a uniform limit of Lipschitz functions. That is how an equation with these
coefficients is solved.

## Main definitions

* `steklovAverage h f`

## Main results

* `sum_sq_steklovAverage_sub_self_le`: the distance to the function.
* `lipschitzWith_steklovAverage`: the averages are Lipschitz.
* `measurable_steklovAverage`: joint measurability in a parameter.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Proposition 5.2.13, for the equations in which these coefficients appear

## Tags

Steklov average, smoothing, Hölder continuity, Lipschitz approximation, MSC 60H10
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace MathFinLib

/-- **The Steklov average**: the mean of `f` over `[x, x + h]`, written on the unit interval, so
that for `h = 0` it is `f` itself. -/
def steklovAverage (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, f (x + h * u)

/-- The average of a function that depends measurably on a parameter does so too. -/
theorem measurable_steklovAverage {α : Type*} [MeasurableSpace α] {f : α → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) (h : ℝ) :
    Measurable fun p : α × ℝ ↦ steklovAverage h (f p.1) p.2 := by
  have h1 : StronglyMeasurable fun q : (α × ℝ) × ℝ ↦ f q.1.1 (q.1.2 + h * q.2) :=
    (hf.comp (g := Function.uncurry f)
      (f := fun q : (α × ℝ) × ℝ ↦ (q.1.1, q.1.2 + h * q.2)) (by fun_prop)).stronglyMeasurable
  simp only [steklovAverage, intervalIntegral.integral_of_le (zero_le_one (α := ℝ))]
  exact h1.integral_prod_right'.measurable

variable {J : Type*} [Fintype J]

/-- The squared length of the mean over the unit interval is at most the largest squared length. -/
theorem sum_sq_intervalIntegral_le {g : J → ℝ → ℝ} (hg : ∀ j, Continuous (g j)) {C : ℝ}
    (h : ∀ u ∈ Ioc (0 : ℝ) 1, ∑ j, g j u ^ 2 ≤ C) :
    ∑ j, (∫ u in (0 : ℝ)..1, g j u) ^ 2 ≤ C := by
  have hi (j : J) : IntegrableOn (fun u ↦ g j u ^ 2) (Ioc 0 1) volume :=
    (((hg j).pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h1 (j : J) : (∫ u in (0 : ℝ)..1, g j u) ^ 2 ≤ ∫ u in Ioc (0 : ℝ) 1, g j u ^ 2 := by
    have h2 := sq_integral_le_measureReal_mul (ν := volume.restrict (Ioc (0 : ℝ) 1)) (f := g j)
      ((memLp_two_iff_integrable_sq (hg j).aestronglyMeasurable).2 (hi j))
    rw [intervalIntegral.integral_of_le zero_le_one]
    simpa using h2
  calc ∑ j, (∫ u in (0 : ℝ)..1, g j u) ^ 2
    _ ≤ ∑ j, ∫ u in Ioc (0 : ℝ) 1, g j u ^ 2 := Finset.sum_le_sum fun j _ ↦ h1 j
    _ = ∫ u in Ioc (0 : ℝ) 1, ∑ j, g j u ^ 2 := (integral_finsetSum _ fun j _ ↦ hi j).symm
    _ ≤ ∫ _ in Ioc (0 : ℝ) 1, C := setIntegral_mono_on (integrable_finsetSum _ fun j _ ↦ hi j)
        (integrableOn_const (by simp)) measurableSet_Ioc h
    _ = C := by simp

section Holder

variable {f : J → ℝ → ℝ} {A h : ℝ}

/-- The members of the family are continuous. -/
theorem continuous_of_sum_sq_sub_le
    (hf : ∀ x y, ∑ j, (f j x - f j y) ^ 2 ≤ A * (|x - y| + |x - y| ^ 2)) (j : J) :
    Continuous (f j) := by
  refine continuous_iff_continuousAt.2 fun y ↦ tendsto_iff_dist_tendsto_zero.2 ?_
  have h1 : Continuous fun x : ℝ ↦ √(A * (|x - y| + |x - y| ^ 2)) := by fun_prop
  have h2 : Tendsto (fun x : ℝ ↦ √(A * (|x - y| + |x - y| ^ 2))) (𝓝 y) (𝓝 0) := by
    have h3 := h1.tendsto y
    rwa [sub_self, abs_zero, zero_pow two_ne_zero, add_zero, mul_zero, Real.sqrt_zero] at h3
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun x ↦ ?_) h2
  rw [Real.dist_eq]
  exact Real.abs_le_sqrt ((Finset.single_le_sum (f := fun j ↦ (f j x - f j y) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans (hf x y))

/-- **The averages are close to the family**, uniformly. -/
theorem sum_sq_steklovAverage_sub_self_le
    (hf : ∀ x y, ∑ j, (f j x - f j y) ^ 2 ≤ A * (|x - y| + |x - y| ^ 2)) (hh : 0 ≤ h) (x : ℝ) :
    ∑ j, (steklovAverage h (f j) x - f j x) ^ 2 ≤ A * (h + h ^ 2) := by
  have hA : 0 ≤ A := by
    have h2 : 0 ≤ A * (|(0 : ℝ) - 1| + |(0 : ℝ) - 1| ^ 2) :=
      (Finset.sum_nonneg fun j _ ↦ sq_nonneg (f j 0 - f j 1)).trans (hf 0 1)
    exact nonneg_of_mul_nonneg_left h2 (by norm_num)
  have hs (j : J) : Continuous fun u ↦ f j (x + h * u) :=
    (continuous_of_sum_sq_sub_le hf j).comp (by fun_prop)
  have h1 (j : J) : steklovAverage h (f j) x - f j x
      = ∫ u in (0 : ℝ)..1, (f j (x + h * u) - f j x) := by
    rw [intervalIntegral.integral_sub ((hs j).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul, steklovAverage]
  simp only [h1]
  refine sum_sq_intervalIntegral_le (g := fun j u ↦ f j (x + h * u) - f j x)
    (fun j ↦ (hs j).sub continuous_const) fun u hu ↦ ?_
  refine (hf _ _).trans (mul_le_mul_of_nonneg_left ?_ hA)
  have h2 : h * u ≤ h := mul_le_of_le_one_right hh hu.2
  have h3 : 0 ≤ h * u := mul_nonneg hh hu.1.le
  rw [add_sub_cancel_left, abs_of_nonneg h3]
  exact add_le_add h2 (pow_le_pow_left₀ h3 h2 2)

/-- **The averages are Lipschitz.** -/
theorem lipschitzWith_steklovAverage
    (hf : ∀ x y, ∑ j, (f j x - f j y) ^ 2 ≤ A * (|x - y| + |x - y| ^ 2)) (hh : 0 < h) (j : J) :
    LipschitzWith (√(A * (h + h ^ 2)) / h).toNNReal (steklovAverage h (f j)) := by
  have hc := continuous_of_sum_sq_sub_le hf j
  have hc' : Continuous fun u ↦ f j (u + h) := hc.comp (by fun_prop)
  have hi (a b : ℝ) : IntervalIntegrable (f j) volume a b := hc.intervalIntegrable a b
  have h1 (x : ℝ) : steklovAverage h (f j) x = h⁻¹ * ∫ u in x..x + h, f j u := by
    rw [steklovAverage, intervalIntegral.integral_comp_add_mul (f j) hh.ne', mul_zero, add_zero,
      mul_one, smul_eq_mul]
  have h2 (u : ℝ) : |f j u - f j (u + h)| ≤ √(A * (h + h ^ 2)) := by
    refine Real.abs_le_sqrt ((Finset.single_le_sum (f := fun j ↦ (f j u - f j (u + h)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans ((hf u (u + h)).trans_eq ?_))
    rw [sub_add_cancel_left, abs_neg, abs_of_pos hh]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h3 : (∫ u in x..x + h, f j u) - ∫ u in y..y + h, f j u
      = ∫ u in x..y, (f j u - f j (u + h)) := by
    rw [intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _),
      intervalIntegral.integral_sub (hi _ _) (hc'.intervalIntegrable _ _),
      intervalIntegral.integral_comp_add_right]
  have h4 : ‖∫ u in x..y, (f j u - f j (u + h))‖ ≤ √(A * (h + h ^ 2)) * |y - x| :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      fun u _ ↦ (Real.norm_eq_abs _).trans_le (h2 u)
  rw [Real.norm_eq_abs] at h4
  rw [Real.dist_eq, Real.dist_eq, h1, h1, ← mul_sub, h3, abs_mul, abs_of_pos (inv_pos.2 hh),
    Real.coe_toNNReal (√(A * (h + h ^ 2)) / h) (by positivity), abs_sub_comm x y, div_eq_inv_mul,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hh.le)

end Holder

end MathFinLib
