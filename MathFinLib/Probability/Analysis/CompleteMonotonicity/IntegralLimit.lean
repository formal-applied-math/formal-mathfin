/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.CompleteMonotonicity.Mixtures

/-!
# Convergence of positive mixture transforms

On the left half-plane, integration of finite exponentials identifies their rational
transforms, and bounded convergence identifies the pointwise limit.

## Main results

* `mix_converges`

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups], `Hyper/PickIntegrals.lean`.

## Tags

American put, complete monotonicity, Pick function, Laplace transform, MSC 44A10, JEL G13
-/

@[expose] public section

namespace MathFinLib.CompleteMonotonicity

open MathFinLib.BlackScholes.AmericanPut.Hyper
open Filter Set MeasureTheory
open scoped Topology

variable {A : ℕ → ℕ → ℝ} {C : ℝ} {g : ℝ → ℝ}

private theorem mix_integral (A : ℕ → ℕ → ℝ) (n : ℕ) {z : ℂ} (hz : z.re < 0) :
    mixTransform A n z = rateTransform 0 (fun t ↦ (mixSum A n t : ℂ)) z := by
  let r := fun j : ℕ ↦ (j:ℝ) / n
  let F := fun (j : ℕ) (t : ℝ) ↦ (A n j : ℂ) * Complex.exp ((z - r j) * t)
  have hneg (j : ℕ) : (z - r j).re < 0 := by
    rw [Complex.sub_re, Complex.ofReal_re]
    exact sub_neg.mpr (hz.trans_le (by unfold r; positivity))
  have he : rateKernel (fun t ↦ (mixSum A n t : ℂ)) z =
      fun t ↦ ∑ j ∈ Finset.range (n^2+1), F j t := by
    funext t
    rw [rateKernel, mixSum, Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold F r
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
      mul_left_comm, ← Complex.exp_add, sub_mul, neg_mul, sub_eq_add_neg]
  have hi (j : ℕ) : IntegrableOn (F j) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (hneg j) 0).const_mul _
  rw [rateTransform, he, integral_finsetSum _ (fun j _ ↦ hi j), mixTransform]
  apply Finset.sum_congr rfl
  intro j _
  unfold F
  rw [integral_const_mul, integral_exp_mul_complex_Ioi (hneg j), Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, ← mul_div_assoc, mul_neg, mul_one, ← neg_div_neg_eq]
  simp only [neg_sub, r]

private theorem mix_norm_bound (hb : MixtureBound A C) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖(mixSum A n t : ℂ)‖ ≤ C := by
  have hn : 0 ≤ mixSum A n t :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hb.nonneg n j) (Real.exp_pos _).le
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
  apply le_trans _ (hb.bound n)
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_of_le_one_right (hb.nonneg n j)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) ht.le)

theorem mix_converges_with (hb : MixtureBound A C) (F : Filter ℕ) [F.IsCountablyGenerated]
    (hf : ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ mixSum A n t) F (𝓝 (g t)))
    {z : ℂ} (hz : z.re < 0) :
    Tendsto (fun n ↦ mixTransform A n z) F
      (𝓝 (rateTransform 0 (fun t ↦ (g t : ℂ)) z)) := by
  simp_rw [fun n ↦ mix_integral A n hz, rateTransform]
  apply tendsto_integral_filter_of_dominated_convergence (fun t ↦ C * Real.exp (z.re*t))
  · filter_upwards with n
    apply Continuous.aestronglyMeasurable
    unfold rateKernel mixSum
    fun_prop
  · filter_upwards with n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [rateKernel, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
    exact mul_le_mul_of_nonneg_right (mix_norm_bound hb n ht) (Real.exp_pos _).le
  · exact (integrableOn_exp_mul_Ioi hz 0).const_mul C
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact ((Complex.continuous_ofReal.tendsto _).comp (hf t ht)).const_mul (Complex.exp (z*t))

theorem mix_converges (hb : MixtureBound A C)
    (hf : ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ mixSum A n t) atTop (𝓝 (g t)))
    {z : ℂ} (hz : z.re < 0) :
    Tendsto (fun n ↦ mixTransform A n z) atTop
      (𝓝 (rateTransform 0 (fun t ↦ (g t : ℂ)) z)) :=
  mix_converges_with hb atTop hf hz

end MathFinLib.CompleteMonotonicity
