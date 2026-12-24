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
Let a finite family `f j` be Hölder continuous with the exponent `1/2`, in the form
`∑ⱼ (f j x - f j y)² ≤ A |x - y|`. The averages

* satisfy the same inequality with the same `A`,
* are within `A h` of the family, `∑ⱼ (S f j x - f j x)² ≤ A h`, and
* are Lipschitz continuous with the constant `√(A h) / h`.

So a coefficient with the modulus of a square root is a uniform limit of Lipschitz coefficients that
all keep its modulus. That is how an equation with such a coefficient is solved.

## Main definitions

* `steklovAverage h f`

## Main results

* `sum_sq_steklovAverage_sub_le`: the modulus of continuity is kept.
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

/-- The members of a family with the modulus of a square root are continuous. -/
theorem continuous_of_sum_sq_sub_le (hf : ∀ x y, ∑ j, (f j x - f j y) ^ 2 ≤ A * |x - y|) (j : J) :
    Continuous (f j) := by
  refine continuous_iff_continuousAt.2 fun y ↦ tendsto_iff_dist_tendsto_zero.2 ?_
  have h1 : Continuous fun x : ℝ ↦ √(A * |x - y|) := by fun_prop
  have h2 : Tendsto (fun x : ℝ ↦ √(A * |x - y|)) (𝓝 y) (𝓝 0) := by
    simpa only [sub_self, abs_zero, mul_zero, Real.sqrt_zero] using h1.tendsto y
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun x ↦ ?_) h2
  rw [Real.dist_eq]
  exact Real.abs_le_sqrt ((Finset.single_le_sum (f := fun j ↦ (f j x - f j y) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans (hf x y))

/-- The difference of two averages is the average of the difference. -/
theorem steklovAverage_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h x y : ℝ) :
    steklovAverage h f x - steklovAverage h g y
      = ∫ u in (0 : ℝ)..1, (f (x + h * u) - g (y + h * u)) := by
  have hf' : Continuous fun u ↦ f (x + h * u) := hf.comp (by fun_prop)
  have hg' : Continuous fun u ↦ g (y + h * u) := hg.comp (by fun_prop)
  rw [intervalIntegral.integral_sub (hf'.intervalIntegrable _ _) (hg'.intervalIntegrable _ _),
    steklovAverage, steklovAverage]

/-- **The averages keep the modulus of continuity.** -/
theorem sum_sq_steklovAverage_sub_le (hf : ∀ x y, ∑ j, (f j x - f j y) ^ 2 ≤ A * |x - y|)
    (h x y : ℝ) :
    ∑ j, (steklovAverage h (f j) x - steklovAverage h (f j) y) ^ 2 ≤ A * |x - y| := by
  have hc := continuous_of_sum_sq_sub_le hf
  have hs (x : ℝ) (j : J) : Continuous fun u ↦ f j (x + h * u) := (hc j).comp (by fun_prop)
  simp only [steklovAverage_sub (hc _) (hc _)]
  refine sum_sq_intervalIntegral_le (g := fun j u ↦ f j (x + h * u) - f j (y + h * u))
    (fun j ↦ (hs x j).sub (hs y j)) fun u _ ↦ ?_
  simpa only [add_sub_add_right_eq_sub] using hf (x + h * u) (y + h * u)

/-- **The averages are close to the family**, uniformly. -/
theorem sum_sq_steklovAverage_sub_self_le (hf : ∀ x y, ∑ j, (f j x - f j y) ^ 2 ≤ A * |x - y|)
    (hA : 0 ≤ A) (hh : 0 ≤ h) (x : ℝ) :
    ∑ j, (steklovAverage h (f j) x - f j x) ^ 2 ≤ A * h := by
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
  rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg hh hu.1.le)]
  exact mul_le_of_le_one_right hh hu.2

/-- **The averages are Lipschitz.** -/
theorem lipschitzWith_steklovAverage (hf : ∀ x y, ∑ j, (f j x - f j y) ^ 2 ≤ A * |x - y|)
    (hh : 0 < h) (j : J) :
    LipschitzWith (√(A * h) / h).toNNReal (steklovAverage h (f j)) := by
  have hc := continuous_of_sum_sq_sub_le hf j
  have hc' : Continuous fun u ↦ f j (u + h) := hc.comp (by fun_prop)
  have hi (a b : ℝ) : IntervalIntegrable (f j) volume a b := hc.intervalIntegrable a b
  have h1 (x : ℝ) : steklovAverage h (f j) x = h⁻¹ * ∫ u in x..x + h, f j u := by
    rw [steklovAverage, intervalIntegral.integral_comp_add_mul (f j) hh.ne', mul_zero, add_zero,
      mul_one, smul_eq_mul]
  have h2 (u : ℝ) : |f j u - f j (u + h)| ≤ √(A * h) := by
    refine Real.abs_le_sqrt ((Finset.single_le_sum (f := fun j ↦ (f j u - f j (u + h)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans ((hf u (u + h)).trans_eq ?_))
    rw [sub_add_cancel_left, abs_neg, abs_of_pos hh]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h3 : (∫ u in x..x + h, f j u) - ∫ u in y..y + h, f j u
      = ∫ u in x..y, (f j u - f j (u + h)) := by
    rw [intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _),
      intervalIntegral.integral_sub (hi _ _) (hc'.intervalIntegrable _ _),
      intervalIntegral.integral_comp_add_right]
  have h4 : ‖∫ u in x..y, (f j u - f j (u + h))‖ ≤ √(A * h) * |y - x| :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      fun u _ ↦ (Real.norm_eq_abs _).trans_le (h2 u)
  rw [Real.norm_eq_abs] at h4
  rw [Real.dist_eq, Real.dist_eq, h1, h1, ← mul_sub, h3, abs_mul, abs_of_pos (inv_pos.2 hh),
    Real.coe_toNNReal (√(A * h) / h) (by positivity), abs_sub_comm x y, div_eq_inv_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hh.le)

end Holder

end MathFinLib
