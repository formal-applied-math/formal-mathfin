/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Elementary bounds for moments

Moment estimates of vector-valued processes are made in `ℝ≥0∞`, where nothing has to be integrable
in advance. They split a vector into its entries, a pair into its parts and a product into two
squares, and they pass from the integral of a real function to a lower integral. Mathlib bounds the
entries of a vector by its norm (`norm_le_pi_norm`); the bounds here go the other way.

## Main results

* `two_mul_mul_le_sq_add_sq`: `2 a b ≤ a² + b²` in `ℝ≥0∞`.
* `pi_enorm_pow_le_sum`, `pi_norm_sq_le_sum`: a power of the maximum norm is at most the sum of the
  powers of the entries.
* `prod_enorm_pow_le_add`: the same for a pair.
* `ofReal_integral_le_lintegral_ofReal`: `(∫ f)⁺ ≤ ∫⁻ f⁺`, for every real function `f`.

## Tags

maximum norm, moment estimate, lower integral, extended nonnegative reals, MSC 28A25, MSC 60E15
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MathFinLib

/-- `2 a b ≤ a² + b²` in `ℝ≥0∞`. -/
theorem two_mul_mul_le_sq_add_sq (a b : ℝ≥0∞) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  wlog h : a ≤ b generalizing a b
  · rw [mul_comm a, add_comm]
    exact this b a (le_of_not_ge h)
  obtain ⟨c, rfl⟩ := exists_add_of_le h
  calc 2 * (a * (a + c)) ≤ 2 * (a * (a + c)) + c ^ 2 := le_self_add
    _ = a ^ 2 + (a + c) ^ 2 := by ring

/-- A power of the maximum norm of a finite vector is at most the sum of the powers of the norms of
its entries. -/
theorem pi_enorm_pow_le_sum {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E] (x : ι → E)
    {k : ℕ} (hk : k ≠ 0) : ‖x‖ₑ ^ k ≤ ∑ i, ‖x i‖ₑ ^ k := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [Subsingleton.elim x 0, hk]
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ ‖x i‖
    have h1 : ‖x‖ₑ ≤ ‖x i‖ₑ :=
      eNorm_le_iff_norm_le.2 ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi)
    exact (pow_le_pow_left₀ zero_le h1 k).trans
      (Finset.single_le_sum (f := fun i ↦ ‖x i‖ₑ ^ k) (fun _ _ ↦ zero_le) (Finset.mem_univ i))

/-- The square of the maximum norm of a real vector is at most the sum of the squares of its
entries. -/
theorem pi_norm_sq_le_sum {ι : Type*} [Fintype ι] (x : ι → ℝ) : ‖x‖ ^ 2 ≤ ∑ i, x i ^ 2 := by
  have h : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  refine (Real.le_sqrt (norm_nonneg x) h).1 ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    fun i ↦ Real.abs_le_sqrt ?_)
  exact Finset.single_le_sum (f := fun i ↦ x i ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- A power of the maximum norm of a pair is at most the sum of the powers of the norms of its
parts. -/
theorem prod_enorm_pow_le_add {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (x : E × F) (k : ℕ) : ‖x‖ₑ ^ k ≤ ‖x.1‖ₑ ^ k + ‖x.2‖ₑ ^ k := by
  rcases max_choice ‖x.1‖ ‖x.2‖ with h | h
  · exact (pow_le_pow_left₀ zero_le (eNorm_le_iff_norm_le.2 ((Prod.norm_def x).trans h).le)
      k).trans le_self_add
  · exact (pow_le_pow_left₀ zero_le (eNorm_le_iff_norm_le.2 ((Prod.norm_def x).trans h).le)
      k).trans le_add_self

/-- The positive part of an integral is at most the lower integral of the positive part. If `f` is
not integrable, the left side is `0`. -/
theorem ofReal_integral_le_lintegral_ofReal {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    (f : α → ℝ) : ENNReal.ofReal (∫ a, f a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by
  by_cases hf : Integrable f μ
  · calc ENNReal.ofReal (∫ a, f a ∂μ)
      _ ≤ ENNReal.ofReal (∫ a, max (f a) 0 ∂μ) :=
        ENNReal.ofReal_le_ofReal (integral_mono hf hf.pos_part fun _ ↦ le_max_left _ _)
      _ = ∫⁻ a, ENNReal.ofReal (max (f a) 0) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hf.pos_part (ae_of_all _ fun _ ↦ le_max_right _ _)
      _ = ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by simp
  · simp [integral_undef hf]

end MathFinLib
