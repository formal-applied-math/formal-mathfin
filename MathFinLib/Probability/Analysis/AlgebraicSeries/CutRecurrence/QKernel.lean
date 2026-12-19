/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.AlgebraicSeries.CutRecurrence.Definitions
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

/-!
# Entire kernel and uniform Taylor remainder

The kernel `qKernel γ r f = ∑_{m ≥ 1} recurrenceCoeff γ r m * f ^ m` converges for all complex
  `r` and `f`.
Its remainder `qRem γ r f n` after truncation at degree `n` in `f` is bounded by
`C ‖f‖ ^ (n + 1)` uniformly for `r` and `f` in bounded discs, and is holomorphic along any
entire choice of its arguments. A single factorial majorant works on each product of bounded discs;
for terms above order `n` it still bounds the coefficients after removing the factor `f ^ (n + 1)`,
even when `f = 0`.

## Main definitions

* `qKernel`: the series `∑_{m ≥ 1} recurrenceCoeff γ r m * f ^ m`.
* `qRem`: the remainder after truncating the kernel at degree `n` in `f`.

## Main results

* `qKernel_summable`: the series converges for all arguments.
* `qRem_eq_tsum`: the remainder as the tail of the series.
* `qRem_bound`: the uniform Taylor bound `‖qRem γ r f n‖ ≤ C ‖f‖ ^ (n + 1)` on bounded
  discs.
* `qRem_differentiable`, `qRem_analytic`, `qRem_continuous`, `qRem_measurable`: regularity of the
  remainder in its arguments.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

power series, entire function, Taylor remainder, majorant, MSC 12H05
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper

/-- The exponential kernel `∑_{m ≥ 0} recurrenceCoeff γ r (m + 1) * f ^ (m + 1)`, indexed from
  its linear
term. -/
noncomputable def qKernel (γ r f : ℂ) : ℂ :=
  ∑' m : ℕ, recurrenceCoeff γ r (m + 1) * f ^ (m + 1)

/-- The remainder after truncating the kernel at degree `n` in `f`. -/
noncomputable def qRem (γ r f : ℂ) (n : ℕ) : ℂ :=
  qKernel γ r f - ∑ m ∈ Finset.Icc 1 n, recurrenceCoeff γ r m * f ^ m

private noncomputable def radius (γ : ℂ) (A : ℝ) : ℝ :=
  1 + |A| + ‖γ‖ + ‖γ - 1‖

private noncomputable def majorant (γ : ℂ) (A B : ℝ) (m : ℕ) : ℝ :=
  (‖γ‖ + ‖γ - 1‖) * ((radius γ A * (1 + |B|)) ^ (m + 1) / (m + 1).factorial)

private theorem majorant_summable (γ : ℂ) (A B : ℝ) : Summable (majorant γ A B) :=
  ((summable_nat_add_iff 1).mpr
    (Real.summable_pow_div_factorial (radius γ A * (1 + |B|)))).mul_left _

private theorem weight_bound (γ r : ℂ) {A : ℝ} (hr : ‖r‖ ≤ A) (m : ℕ) :
    ‖weight γ r (m + 1)‖ ≤ (‖γ‖ + ‖γ - 1‖) * radius γ A ^ (m + 1) := by
  have h₁ : ‖r + γ‖ ≤ radius γ A := by
    unfold radius
    linarith [norm_add_le r γ, le_abs_self A, norm_nonneg (γ - 1)]
  have h₂ : ‖r + γ - 1‖ ≤ radius γ A := by
    rw [add_sub_assoc]
    unfold radius
    linarith [norm_add_le r (γ - 1), le_abs_self A, norm_nonneg γ]
  have h₃ : 1 ≤ radius γ A := by
    unfold radius
    linarith [abs_nonneg A, norm_nonneg γ, norm_nonneg (γ - 1)]
  simp only [weight, Nat.add_sub_cancel, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, add_mul]
  have hp := pow_le_pow_right₀ h₃ (Nat.le_succ m)
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h₁ m).trans hp)
      (norm_nonneg _))
    (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h₂ m).trans hp)
      (norm_nonneg _))

private theorem term_bound (γ r f : ℂ) {A B : ℝ} (hr : ‖r‖ ≤ A) (hf : ‖f‖ ≤ B)
    (m k : ℕ) (hk : k ≤ m + 1) :
    ‖recurrenceCoeff γ r (m + 1) * f ^ k‖ ≤ majorant γ A B m := by
  have hpow : ‖f‖ ^ k ≤ (1 + |B|) ^ (m + 1) := by
    have hf' : ‖f‖ ≤ 1 + |B| := by linarith [le_abs_self B]
    exact (pow_le_pow_left₀ (norm_nonneg _) hf' k).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg B]) hk)
  rw [recurrenceCoeff, norm_mul, norm_div, Complex.norm_natCast, norm_pow, div_mul_eq_mul_div,
    majorant, mul_pow, ← mul_div_assoc, ← mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (weight_bound γ r hr m) hpow (by positivity)
      ((norm_nonneg _).trans (weight_bound γ r hr m))) (by positivity)

/-- The series defining `qKernel γ r f` converges for all `γ`, `r` and `f`. -/
theorem qKernel_summable (γ r f : ℂ) :
    Summable (fun m : ℕ => recurrenceCoeff γ r (m + 1) * f ^ (m + 1)) :=
  .of_norm_bounded (majorant_summable γ ‖r‖ ‖f‖)
    (fun m => term_bound γ r f le_rfl le_rfl m (m + 1) le_rfl)

/-- The remainder is the tail `∑_{k ≥ 0} recurrenceCoeff γ r (k + n + 1) * f ^ (k + n + 1)`. -/
theorem qRem_eq_tsum (γ r f : ℂ) (n : ℕ) :
    qRem γ r f n = ∑' k : ℕ, recurrenceCoeff γ r (k + n + 1) * f ^ (k + n + 1) := by
  rw [qRem, qKernel, ← (qKernel_summable γ r f).sum_add_tsum_nat_add n,
    ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Order.succ_eq_add_one, Nat.add_sub_cancel, Nat.add_comm 1, add_sub_cancel_left]

/-- Uniform Taylor bound on any pair of bounded discs: some `C ≥ 0` gives
`‖qRem γ r f n‖ ≤ C ‖f‖ ^ (n + 1)` whenever `‖r‖ ≤ A` and `‖f‖ ≤ B`. -/
theorem qRem_bound (γ : ℂ) (n : ℕ) (A B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r f : ℂ, ‖r‖ ≤ A → ‖f‖ ≤ B →
      ‖qRem γ r f n‖ ≤ C * ‖f‖ ^ (n + 1) := by
  refine ⟨∑' k : ℕ, majorant γ A B (k + n), ?_, ?_⟩
  · apply tsum_nonneg
    intro k
    unfold majorant radius
    positivity
  intro r f hr hf
  have hu := (summable_nat_add_iff n).mpr (majorant_summable γ A B)
  have hs := ((summable_nat_add_iff n).mpr (qKernel_summable γ r f)).norm
  rw [qRem_eq_tsum, ← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum ?_ (hu.mul_right _))
  intro k
  change ‖recurrenceCoeff γ r (k + n + 1) * f ^ (k + n + 1)‖ ≤ _
  rw [show k + n + 1 = k + (n + 1) from Nat.add_assoc _ _ _, pow_add, ← mul_assoc,
    norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (term_bound γ r f hr hf (k + n) k (by omega))
    (by positivity)

/-- If `r` and `f` are entire, so is `z ↦ qRem γ (r z) (f z) n`. -/
theorem qRem_differentiable (γ : ℂ) (n : ℕ) {r f : ℂ → ℂ}
    (hr : Differentiable ℂ r) (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun z => qRem γ (r z) (f z) n) := by
  intro z
  let A := ‖r z‖ + 1
  let B := ‖f z‖ + 1
  let U := {w | ‖r w‖ < A} ∩ {w | ‖f w‖ < B}
  have hU : IsOpen U :=
    (isOpen_lt hr.continuous.norm continuous_const).inter
      (isOpen_lt hf.continuous.norm continuous_const)
  have hz : z ∈ U := by simp [U, A, B]
  simp_rw [qRem_eq_tsum]
  refine DifferentiableOn.differentiableAt ?_ (hU.mem_nhds hz)
  refine Complex.differentiableOn_tsum_of_summable_norm
    (F := fun k w => recurrenceCoeff γ (r w) (k + n + 1) * f w ^ (k + n + 1))
    ((summable_nat_add_iff n).mpr (majorant_summable γ A B)) ?_ hU ?_
  · intro k
    unfold recurrenceCoeff weight
    fun_prop
  · intro k w hw
    exact term_bound γ (r w) (f w) (le_of_lt hw.1) (le_of_lt hw.2)
      (k + n) (k + n + 1) le_rfl

/-- The remainder is entire in `r`. -/
theorem qRem_analytic (γ f : ℂ) (n : ℕ) :
    AnalyticOnNhd ℂ (fun r => qRem γ r f n) Set.univ :=
  (qRem_differentiable γ n differentiable_id (differentiable_const f)).differentiableOn
    |>.analyticOnNhd isOpen_univ

/-- The remainder is continuous in `f`. -/
theorem qRem_continuous (γ r : ℂ) (n : ℕ) :
    Continuous (fun f => qRem γ r f n) :=
  (qRem_differentiable γ n (differentiable_const r) differentiable_id).continuous

/-- The remainder is measurable in `f`. -/
theorem qRem_measurable (γ r : ℂ) (n : ℕ) :
    Measurable (fun f => qRem γ r f n) :=
  (qRem_continuous γ r n).measurable

end MathFinLib.BlackScholes.AmericanPut.Hyper
