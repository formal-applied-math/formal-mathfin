/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.Linarith

/-!
# The remainder of the exponential, and infinite products

The tangent inequality for the exponential gives a remainder bound on the entire
nonnegative half-line. Both the boundary gap and its stock transform use this bound.

At `0` the remainder is `O(x²)`, and so is `(1 + x) e^{-x} - 1`. So the product of the factors
`(1 + x_i) e^{-x_i}` converges when `∑ x_i²` does, though `∑ |x_i|` may be infinite. The stochastic
exponential (`Probability/Martingales/Semimartingale/StochasticExponential.lean`) has such a factor
for each jump. Where `∑ |f i| < ∞` over a linear order, the product `∏ (1 + f i)` solves a linear
equation.

## Main results

* `Real.exp_sub_one_sub_le_sq_mul_exp`: the quadratic bound with exponential weight.
* `MathFinLib.tprod_one_add_mul_exp_neg`: the product of the factors `(1 + x_i) e^{-x_i}` in terms
  of sums.
* `MathFinLib.tprod_one_add_mul_exp_neg_ne_zero_iff`, `MathFinLib.tprod_one_add_mul_exp_neg_pos`:
  when it is not `0`, and when it is positive.
* `MathFinLib.tprod_one_add_eq_one_add_tsum`: `∏ (1 + f i) = 1 + ∑ i, f i ∏_{j < i} (1 + f j)`.

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups], `Hyper/PickStock.lean`.

## Tags

exponential, Taylor remainder, inequality, infinite product, MSC 26D07, MSC 60H05
-/

@[expose] public section

/-- For nonnegative `x`, the exponential's remainder after its linear term
is bounded by `x² exp x`. -/
theorem Real.exp_sub_one_sub_le_sq_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - 1 - x ≤ x ^ 2 * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  nlinarith only [h, mul_le_mul_of_nonneg_left h hx]

namespace MathFinLib

open Filter Set
open scoped Topology

/-! ### Remainders which are `O(x²)` at `0` -/

/-- `e^{c x} - 1 - c x = O(x²)` at `0`. -/
theorem isBigO_exp_mul_sub (c : ℝ) :
    (fun x ↦ Real.exp (c * x) - 1 - c * x) =O[𝓝 0] fun x : ℝ ↦ x ^ 2 := by
  have h1 : Tendsto (fun x : ℝ ↦ c * x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul c).tendsto 0
  refine .of_bound (c ^ 2) ?_
  filter_upwards [h1.norm.eventually_le_const (by simp : ‖(0 : ℝ)‖ < 1)] with x hx
  refine (Real.norm_exp_sub_one_sub_id_le hx).trans_eq ?_
  rw [norm_mul, mul_pow, norm_pow, Real.norm_eq_abs c, sq_abs]

/-- `(1 + x) e^{-x} - 1 = O(x²)` at `0`. -/
theorem isBigO_one_add_mul_exp_neg_sub_one :
    (fun x ↦ (1 + x) * Real.exp (-x) - 1) =O[𝓝 0] fun x : ℝ ↦ x ^ 2 := by
  have h1 : (fun x : ℝ ↦ 1 + x) =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
    ((continuous_const.add continuous_id).tendsto (0 : ℝ)).isBigO_one ℝ
  have h2 := (h1.mul (isBigO_exp_mul_sub (-1))).congr_right (g₂ := fun x ↦ x ^ 2)
    fun x ↦ one_mul _
  refine (h2.sub (Asymptotics.isBigO_refl _ _)).congr_left fun x ↦ ?_
  rw [neg_one_mul]
  ring

/-- `log |1 + x| - x = O(x²)` at `0`. -/
theorem isBigO_log_one_add_sub :
    (fun x ↦ Real.log (1 + x) - x) =O[𝓝 0] fun x : ℝ ↦ x ^ 2 := by
  refine .of_bound 2 ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_half_pos] with x hx
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hx
  have h1 := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, sub_neg_eq_add,
    abs_neg, one_add_one_eq_two] at h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sub_eq_neg_add]
  refine h1.trans ((div_le_iff₀ (by linarith)).2 ?_)
  nlinarith [sq_nonneg |x|]

/-- `x² / (1 + x) = O(x²)` at `0`. -/
theorem isBigO_sq_div_one_add : (fun x ↦ x ^ 2 / (1 + x)) =O[𝓝 0] fun x : ℝ ↦ x ^ 2 := by
  have h1 : (fun x : ℝ ↦ (1 + x)⁻¹) =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
    (((continuous_const.add continuous_id).tendsto (0 : ℝ)).inv₀ (by simp)).isBigO_one ℝ
  exact ((Asymptotics.isBigO_refl _ _).mul h1).congr_right fun x ↦ mul_one _

/-- If `∑ x_i²` converges and `g x = O(x²)` at `0`, then `∑ g (x_i)` converges absolutely. -/
theorem summable_comp_of_summable_sq {ι : Type*} {x : ι → ℝ} (hx : Summable fun i ↦ x i ^ 2)
    {g : ℝ → ℝ} (hg : g =O[𝓝 0] fun y ↦ y ^ 2) : Summable fun i ↦ g (x i) := by
  refine summable_of_isBigO hx (hg.comp_tendsto ?_)
  refine (tendsto_zero_iff_abs_tendsto_zero x).2 ?_
  have h := (Real.continuous_sqrt.tendsto 0).comp hx.tendsto_cofinite_zero
  rw [Real.sqrt_zero] at h
  exact h.congr fun i ↦ Real.sqrt_sq_eq_abs _

/-! ### Infinite products -/

/-- The product of the factors `(1 + x_i) e^{-x_i}` in terms of sums: it is `0` if some `x_i = -1`,
and it changes its sign with each `x_i < -1`. -/
theorem tprod_one_add_mul_exp_neg {ι : Type*} {x : ι → ℝ} (hx : Summable fun i ↦ x i ^ 2) :
    ∏' i, (1 + x i) * Real.exp (-x i)
      = (if (∑' i, ({-1} : Set ℝ).indicator 1 (x i) : ℝ) = 0 then 1 else 0)
        * Real.cos ((∑' i, (Iio (-1 : ℝ)).indicator 1 (x i)) * Real.pi)
        * Real.exp (∑' i, (Real.log (1 + x i) - x i)) := by
  classical
  have hfin : {i | x i ≤ -1}.Finite :=
    (hx.tendsto_cofinite_zero.eventually_lt_const one_pos).subset fun i (hi : x i ≤ -1) ↦ by
      simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
      nlinarith
  set T := hfin.toFinset
  have hT {i : ι} (hi : i ∉ T) : -1 < x i := by simpa [T] using hi
  have hsum (S : Set ℝ) (hS : ∀ y ∈ S, y ≤ -1) :
      ∑' i, S.indicator (1 : ℝ → ℝ) (x i) = ((T.filter fun i ↦ x i ∈ S).card : ℝ) := by
    rw [tsum_eq_sum (s := T) fun i hi ↦ indicator_of_notMem (fun h ↦ (hS _ h).not_gt (hT hi)) _]
    simp [indicator_apply, Finset.sum_boole]
  have h1 : HasProd (fun i ↦ (if x i ∈ ({-1} : Set ℝ) then (0 : ℝ) else 1)
        * if x i ∈ Iio (-1 : ℝ) then -1 else 1)
      (∏ i ∈ T, (if x i ∈ ({-1} : Set ℝ) then (0 : ℝ) else 1)
        * if x i ∈ Iio (-1 : ℝ) then -1 else 1) :=
    hasProd_prod_of_ne_finset_one fun i hi ↦ by
      rw [ite_eq_right (show x i ∉ ({-1} : Set ℝ) from (hT hi).ne'),
        ite_eq_right (show x i ∉ Iio (-1 : ℝ) from (hT hi).not_gt), one_mul]
  have h2 := h1.mul (summable_comp_of_summable_sq hx isBigO_log_one_add_sub).hasSum.rexp
  rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_ite] at h2
  simp only [Finset.prod_const_one, mul_one, Finset.prod_const] at h2
  rw [hsum {-1} (by simp), hsum (Iio (-1)) fun y hy ↦ (mem_Iio.1 hy).le, Real.cos_nat_mul_pi]
  simp only [Nat.cast_eq_zero]
  rw [← zero_pow_eq]
  refine (tprod_congr fun i ↦ ?_).trans (h2.tprod_eq.trans (by congr!))
  simp only [mem_singleton_iff, mem_Iio, Function.comp_apply, Real.exp_sub, Real.exp_neg]
  rcases lt_trichotomy (x i) (-1) with h | h | h
  · rw [ite_eq_right h.ne, ite_eq_left h, ← Real.log_neg_eq_log, Real.exp_log (by linarith)]
    ring
  · simp [h]
  · rw [ite_eq_right h.ne', ite_eq_right h.not_gt, Real.exp_log (by linarith)]
    ring

/-- The product of the factors `(1 + x_i) e^{-x_i}` vanishes only if a factor does. -/
theorem tprod_one_add_mul_exp_neg_ne_zero_iff {ι : Type*} {x : ι → ℝ}
    (hx : Summable fun i ↦ x i ^ 2) :
    ∏' i, (1 + x i) * Real.exp (-x i) ≠ 0 ↔ ∀ i, x i ≠ -1 := by
  refine ⟨fun h i hi ↦ h (tprod_of_exists_eq_zero ⟨i, by simp [hi]⟩), fun h ↦ ?_⟩
  have h1 := Real.multipliable_one_add_of_summable
    (summable_comp_of_summable_sq hx isBigO_one_add_mul_exp_neg_sub_one)
  simp only [add_sub_cancel] at h1
  have h2 := (summable_comp_of_summable_sq hx isBigO_log_one_add_sub).hasSum.rexp
  have h3 : |∏' i, (1 + x i) * Real.exp (-x i)| = Real.exp (∑' i, (Real.log (1 + x i) - x i)) := by
    rw [h1.abs_tprod, ← h2.tprod_eq]
    refine tprod_congr fun i ↦ ?_
    rw [Function.comp_apply, abs_mul, Real.abs_exp, sub_eq_add_neg, Real.exp_add, ← Real.log_abs,
      Real.exp_log (abs_pos.2 fun h4 ↦ h i (by linarith))]
  exact abs_ne_zero.1 (h3 ▸ (Real.exp_pos _).ne')

/-- The product of the factors `(1 + x_i) e^{-x_i}` is positive if all `x_i > -1`. -/
theorem tprod_one_add_mul_exp_neg_pos {ι : Type*} {x : ι → ℝ} (hx : Summable fun i ↦ x i ^ 2)
    (h : ∀ i, -1 < x i) : 0 < ∏' i, (1 + x i) * Real.exp (-x i) := by
  have h2 := (summable_comp_of_summable_sq hx isBigO_log_one_add_sub).hasSum.rexp
  have h3 (i : ι) : (1 + x i) * Real.exp (-x i) = Real.exp (Real.log (1 + x i) - x i) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by linarith [h i])]
  rw [tprod_congr h3]
  exact (Real.exp_pos _).trans_eq h2.tprod_eq.symm

variable {ι : Type*} [LinearOrder ι] {f : ι → ℝ}

omit [LinearOrder ι] in
/-- The finite products of the factors `1 + f i` are bounded by `exp (∑ |f i|)`. -/
theorem abs_prod_one_add_le_exp_tsum (hf : Summable f) (F : Finset ι) :
    |∏ i ∈ F, (1 + f i)| ≤ Real.exp (∑' i, |f i|) := by
  rw [Finset.abs_prod]
  calc ∏ i ∈ F, |1 + f i| ≤ ∏ i ∈ F, (1 + |f i|) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
          (abs_add_le _ _).trans (by rw [abs_one])
    _ ≤ Real.exp (∑ i ∈ F, |f i|) := Real.prod_one_add_le_exp_sum _ fun _ ↦ abs_nonneg _
    _ ≤ Real.exp (∑' i, |f i|) :=
        Real.exp_le_exp.2 (hf.abs.sum_le_tsum _ fun _ _ ↦ abs_nonneg _)

/-- **A product as the solution of a linear equation**: if `∑ |f i| < ∞` over a linear order, then
`∏ (1 + f i) = 1 + ∑ i, f i ∏_{j < i} (1 + f j)`, and the sum converges absolutely. -/
theorem tprod_one_add_eq_one_add_tsum (hf : Summable f) :
    Summable (fun i ↦ f i * ∏' j, (1 + (Iio i).indicator f j)) ∧
      ∏' i, (1 + f i) = 1 + ∑' i, f i * ∏' j, (1 + (Iio i).indicator f j) := by
  classical
  have hm i : Multipliable fun j ↦ 1 + (Iio i).indicator f j :=
    Real.multipliable_one_add_of_summable (hf.indicator _)
  have hle (F : Finset ι) i : |∏ j ∈ F with j < i, (1 + f j)| ≤ Real.exp (∑' i, |f i|) :=
    abs_prod_one_add_le_exp_tsum hf _
  have hlim i : Tendsto (fun F : Finset ι ↦ ∏ j ∈ F with j < i, (1 + f j)) atTop
      (𝓝 (∏' j, (1 + (Iio i).indicator f j))) := by
    refine (hm i).hasProd.congr fun F ↦ ?_
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    beta_reduce
    by_cases h : j < i
    · rw [indicator_of_mem (mem_Iio.2 h), ite_eq_left h]
    · rw [indicator_of_notMem (notMem_Iio.2 (not_lt.1 h)), ite_eq_right h, add_zero]
  have hle' i : |∏' j, (1 + (Iio i).indicator f j)| ≤ Real.exp (∑' i, |f i|) :=
    le_of_tendsto' (hlim i).abs fun F ↦ hle F i
  have hs : Summable fun i ↦ |f i| * Real.exp (∑' i, |f i|) := hf.abs.mul_right _
  refine ⟨hs.of_norm_bounded fun i ↦ ?_, ?_⟩
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hle' i) (abs_nonneg _)
  refine tendsto_nhds_unique (Real.multipliable_one_add_of_summable hf).hasProd ?_
  refine Tendsto.congr (fun F ↦ (Finset.prod_one_add_ordered F f).symm) (Tendsto.const_add 1 ?_)
  have h1 : Tendsto (fun F : Finset ι ↦ ∑' i, (F : Set ι).indicator
      (fun i ↦ f i * ∏ j ∈ F with j < i, (1 + f j)) i) atTop
      (𝓝 (∑' i, f i * ∏' j, (1 + (Iio i).indicator f j))) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun i ↦ ?_) (.of_forall fun F i ↦ ?_)
    · refine ((hlim i).const_mul (f i)).congr' ?_
      filter_upwards [eventually_ge_atTop {i}] with F hF
      rw [indicator_of_mem (Finset.singleton_subset_iff.1 hF)]
    · refine (norm_indicator_le_norm_self _ i).trans ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hle F i) (abs_nonneg _)
  refine h1.congr fun F ↦ ?_
  rw [tsum_eq_sum (s := F) fun i hi ↦ indicator_of_notMem (by simpa using hi) _]
  exact Finset.sum_congr rfl fun i hi ↦ indicator_of_mem (by simpa using hi) _

end MathFinLib
