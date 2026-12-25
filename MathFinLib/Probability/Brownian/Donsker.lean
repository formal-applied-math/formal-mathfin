/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Laws.PathSpaceConvergence
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Topology.UnitInterval
import MathFinLib.Probability.Brownian.PathFiltration
import MathFinLib.Probability.Analysis.IdentDistribSum
import MathFinLib.Probability.Brownian.ReflectionPrinciple
import MathFinLib.Probability.Dependence.IndependentPairs
import MathFinLib.Probability.Discrete.OttavianiInequality
import MathFinLib.Probability.Gaussian.GaussianProcess
import MathFinLib.Probability.Laws.LindebergCLT
import MathFinLib.Probability.Martingales.UnifIntegrableL2

/-!
# Donsker's invariance principle

For each `n` let `ξ n 0, ξ n 1, …` be independent square-integrable real steps, on a probability
space which may change with `n`. The walk with these steps, at `r n` steps per unit of time and
linearly interpolated, is a random variable in `C(ℝ≥0, ℝ)`, the space of continuous paths with
uniform convergence on compact time intervals (`interpolatedWalk`). This file proves that the walks
converge in distribution in that space to a continuous Gaussian process with independent increments
if `r n → ∞`, the walks of the means converge, the sums of the variances up to each time converge,
and the steps satisfy the condition of Lindeberg. The limit is given as a random path with the
right mean and covariance; it may live on any probability space. The same is proved for steps which
are random vectors with finitely many components, where the covariance matrices of the steps enter.

The rows make the theorem applicable to numerical schemes, where the law of a step changes with the
number of steps. For the binomial tree the steps have a small mean, which gives the drift of the
limit (`tendstoInDistribution_interpolatedWalk_of_identDistrib`). The tree of one asset and that of
two correlated assets are treated in `Models/Binomial/CRRInvariance.lean`.

The law of a continuous functional of the walk converges to the law of the functional of the limit
by Mathlib's `TendstoInDistribution.continuous_comp`. The maximum of the walk is treated in
`Probability/Brownian/DonskerMaximum.lean`.

The proof uses the criterion `tendstoInDistribution_continuousMap_of_blocks`. A linear combination
of the values at finitely many times is a sum of independent variables, and Lindeberg's central
limit theorem gives its limit law; this step is done for several walks at once, which covers
vectors. The oscillation of the walk on a block of time is bounded by its increment over the block
with Ottaviani's inequality, and the probability of a large increment is in the limit at most a
constant times the square of the variance of the limit over the block, by the fourth moment of the
normal law. The sum of these squares over the blocks of `[0, T]` is small when the blocks are short,
since the variance of the limit is a continuous function of time. A path of vectors oscillates only
if one of its components does.

## Main results

* `tendstoInDistribution_interpolatedWalk_of_lindeberg`: the invariance principle for rows of
  independent steps under the Lindeberg condition.
* `tendstoInDistribution_interpolatedWalk_of_identDistrib`: for rows of identically distributed
  steps the limit is a Brownian motion with drift.
* `tendstoInDistribution_interpolatedWalk_inv_sqrt_mul`: Donsker's theorem for one sequence.
* `tendstoInDistribution_interpolatedWalk_unitInterval`: the walk of `n` steps divided by `√n`
  converges in distribution in `C([0, 1])`, for rows of independent steps with mean `0`, variance
  `1` and uniformly integrable squares.
* `tendstoInDistribution_interpolatedWalk_unitInterval_of_uniformIntegrable`: the same with
  Mathlib's `UniformIntegrable`, for rows on one probability space.
* `tendstoInDistribution_interpolatedWalk_pi_of_lindeberg`: the invariance principle for rows of
  independent random vectors, with the Lindeberg condition in each component.
* `tendstoInDistribution_interpolatedWalk_pi_of_identDistrib`: for rows of identically distributed
  vectors the limit is `A W t + t b`, with independent Brownian motions `W` and `A * Aᵀ` the
  covariance matrix per unit of time.

## References

* [M. D. Donsker, *An invariance principle for certain probability limit theorems*][Donsker1951]
* [P. Billingsley, *Convergence of Probability Measures*][Billingsley1999]
* [R. Durrett, *Probability: Theory and Examples*][Durrett2019], Theorems 8.1.4 and 8.1.11, for one
  sequence of independent steps with the same law

## Tags

Donsker's theorem, invariance principle, functional central limit theorem, random walk, Brownian
motion, Lindeberg condition, triangular array, MSC 60F05, MSC 60F17, MSC 60G50, MSC 60J65
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Uniformity

namespace MathFinLib

/-! ### Rows of equal steps -/

/-- For `r n → ∞`, the sum of `⌊r n * t⌋` equal terms `u n` with `r n * u n → c` converges to
`t * c`. -/
theorem tendsto_sum_range_floor_mul {r : ℕ → ℝ≥0} (hr : Tendsto r atTop atTop) (t : ℝ≥0)
    {u : ℕ → ℝ} {c : ℝ} (hu : Tendsto (fun n ↦ (r n : ℝ) * u n) atTop (𝓝 c)) :
    Tendsto (fun n ↦ ∑ _k ∈ Finset.range ⌊r n * t⌋₊, u n) atTop (𝓝 (t * c)) := by
  have h1 : Tendsto (fun n ↦ (⌊(t : ℝ) * r n⌋₊ : ℝ) / r n) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop t.2).comp (NNReal.tendsto_coe_atTop.2 hr)
  refine (h1.mul hu).congr' ?_
  filter_upwards [hr.eventually_gt_atTop 0] with n hn
  have h3 : (r n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h4 : ⌊(t : ℝ) * r n⌋₊ = ⌊r n * t⌋₊ := by
    rw [mul_comm, ← NNReal.coe_mul]
    rfl
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h4]
  field_simp

/-! ### Sums of variances with the weights of the walk -/

/-- For `s ≤ t`, the sum of the variances weighted by the parts of the steps done at the times `s`
and `t` has the same limit as the sum of the variances of the steps up to time `s`. -/
private theorem tendsto_sum_stepWeight_mul {u : ℕ → ℕ → ℝ} (hu0 : ∀ n j, 0 ≤ u n j) {r : ℕ → ℝ≥0}
    (hr : Tendsto r atTop atTop) {v : ℝ≥0 → ℝ} (hv : Continuous v)
    (hu : ∀ t, Tendsto (fun n ↦ ∑ j ∈ Finset.range ⌊r n * t⌋₊, u n j) atTop (𝓝 (v t)))
    {s t : ℝ≥0} (hst : s ≤ t) {N : ℕ → ℕ} (hN : ∀ n, r n * s ≤ N n) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range (N n),
      stepWeight (r n * s) j * stepWeight (r n * t) j * u n j) atTop (𝓝 (v s)) := by
  have hf0 n j : 0 ≤ stepWeight (r n * s) j * stepWeight (r n * t) j * u n j :=
    mul_nonneg (mul_nonneg (stepWeight_nonneg _ _) (stepWeight_nonneg _ _)) (hu0 n j)
  have hf1 n j : stepWeight (r n * s) j * stepWeight (r n * t) j * u n j ≤ u n j :=
    mul_le_of_le_one_left (hu0 n j)
      ((mul_le_of_le_one_left (stepWeight_nonneg _ _) (stepWeight_le_one _ _)).trans
        (stepWeight_le_one _ _))
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [(hu s).eventually_const_lt ha] with n hn
    refine hn.trans_le ?_
    calc ∑ j ∈ Finset.range ⌊r n * s⌋₊, u n j
        = ∑ j ∈ Finset.range ⌊r n * s⌋₊,
          stepWeight (r n * s) j * stepWeight (r n * t) j * u n j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have h1 : (j : ℝ≥0) + 1 ≤ r n * s := by
            exact_mod_cast (Nat.le_floor_iff zero_le).1 (Finset.mem_range.1 hj)
          rw [stepWeight_eq_one h1, stepWeight_eq_one (h1.trans (mul_le_mul_right hst _)),
            one_mul, one_mul]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (Nat.floor_le_of_le (hN n))) fun j _ _ ↦ hf0 n j
  · obtain ⟨s', h1, h2⟩ := (((hv.tendsto s).eventually_lt_const hb).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi s)) |>.and self_mem_nhdsWithin).exists
    have h2 : s < s' := h2
    filter_upwards [(hu s').eventually_lt_const h1,
      hr.eventually_ge_atTop (1 / (s' - s))] with n hn hrn
    refine lt_of_le_of_lt ?_ hn
    have h3 : r n * s + 1 ≤ r n * s' := by
      have := (div_le_iff₀ (tsub_pos_of_lt h2)).1 hrn
      calc r n * s + 1 ≤ r n * s + r n * (s' - s) := by gcongr
        _ = r n * s' := by rw [← mul_add, add_tsub_cancel_of_le h2.le]
    calc ∑ j ∈ Finset.range (N n), stepWeight (r n * s) j * stepWeight (r n * t) j * u n j
        = ∑ j ∈ Finset.range (N n) with j < ⌊r n * s'⌋₊,
          stepWeight (r n * s) j * stepWeight (r n * t) j * u n j := by
          refine (Finset.sum_filter_of_ne fun j _ hj ↦ ?_).symm
          by_contra h4
          refine hj ?_
          rw [stepWeight_eq_zero, zero_mul, zero_mul]
          have h5 : r n * s' < j + 1 := (Nat.lt_floor_add_one _).trans_le (by
            exact_mod_cast Nat.succ_le_succ (not_lt.1 h4))
          exact (lt_of_add_lt_add_right (h3.trans_lt h5)).le
      _ ≤ ∑ j ∈ Finset.range (N n) with j < ⌊r n * s'⌋₊, u n j :=
          Finset.sum_le_sum fun j _ ↦ hf1 n j
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj ↦ Finset.mem_range.2 (Finset.mem_filter.1 hj).2) fun j _ _ ↦ hu0 n j

/-- A linear combination of values of walks is a linear combination of their steps. -/
private theorem sum_mul_interpolatedWalk {ι : Type*} [Fintype ι] (a : ι → ℝ) (τ : ι → ℝ≥0)
    {r : ℝ≥0} {N : ℕ} (hN : ∀ i, r * τ i ≤ N) (x : ι → ℕ → ℝ) :
    ∑ i, a i * interpolatedWalk r (x i) (τ i)
      = ∑ k : Fin N, ∑ i, a i * stepWeight (r * τ i) k * x i k := by
  rw [← Finset.sum_range fun k ↦ ∑ i, a i * stepWeight (r * τ i) k * x i k]
  simp_rw [interpolatedWalk_apply_eq_sum _ (hN _), Finset.mul_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc]

/-! ### The values of several walks at finitely many times -/

section Values

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {r : ℕ → ℝ≥0} {J : Type*} {x : J → ∀ n, ℕ → Ω n → ℝ}
  {G : J → ℝ≥0 → Ω' → ℝ} {v : J → J → ℝ≥0 → ℝ}

/-- For `s ≤ t`, the sum of the covariances of the steps of two walks, weighted by the parts of the
steps done at the times `s` and `t`. -/
private theorem tendsto_sum_stepWeight_mul_covariance (hr : Tendsto r atTop atTop)
    (h2 : ∀ j n k, MemLp (x j n k) 2 (P n)) (hv : ∀ i j, Continuous (v i j))
    (hcov : ∀ i j t, Tendsto (fun n ↦ ∑ k ∈ Finset.range ⌊r n * t⌋₊, cov[x i n k, x j n k; P n])
      atTop (𝓝 (v i j t))) (i j : J) {s t : ℝ≥0} (hst : s ≤ t) {N : ℕ → ℕ}
    (hN : ∀ n, r n * s ≤ N n) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range (N n),
      stepWeight (r n * s) k * stepWeight (r n * t) k * cov[x i n k, x j n k; P n]) atTop
      (𝓝 (v i j s)) := by
  -- a covariance is a difference of variances
  have h1 n k : Var[fun ω ↦ x i n k ω + x j n k ω; P n] = cov[x i n k, x i n k; P n]
      + 2 * cov[x i n k, x j n k; P n] + cov[x j n k, x j n k; P n] := by
    rw [variance_fun_add (h2 i n k) (h2 j n k), covariance_self (h2 i n k).aemeasurable,
      covariance_self (h2 j n k).aemeasurable]
  have h3 n k : Var[fun ω ↦ x i n k ω - x j n k ω; P n] = cov[x i n k, x i n k; P n]
      - 2 * cov[x i n k, x j n k; P n] + cov[x j n k, x j n k; P n] := by
    rw [variance_fun_sub (h2 i n k) (h2 j n k), covariance_self (h2 i n k).aemeasurable,
      covariance_self (h2 j n k).aemeasurable]
  have h4 := tendsto_sum_stepWeight_mul (fun _ _ ↦ variance_nonneg _ _) hr
    (v := fun t ↦ v i i t + 2 * v i j t + v j j t)
    (((hv i i).add ((hv i j).const_mul 2)).add (hv j j))
    (u := fun n k ↦ Var[fun ω ↦ x i n k ω + x j n k ω; P n]) (fun t ↦ by
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact ((hcov i i t).add ((hcov i j t).const_mul 2)).add (hcov j j t)) hst hN
  have h5 := tendsto_sum_stepWeight_mul (fun _ _ ↦ variance_nonneg _ _) hr
    (v := fun t ↦ v i i t - 2 * v i j t + v j j t)
    (((hv i i).sub ((hv i j).const_mul 2)).add (hv j j))
    (u := fun n k ↦ Var[fun ω ↦ x i n k ω - x j n k ω; P n]) (fun t ↦ by
      simp_rw [h3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      exact ((hcov i i t).sub ((hcov i j t).const_mul 2)).add (hcov j j t)) hst hN
  convert (h4.sub h5).div_const 4 using 2
  · rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h1, h3]
    ring
  · ring

variable {ι : Type*} [Fintype ι]

/-- The variances of linear combinations of finitely many values of the walks. -/
private theorem tendsto_variance_sum_mul_interpolatedWalk (hr : Tendsto r atTop atTop)
    (hindep : ∀ n, iIndepFun (fun k ω j ↦ x j n k ω) (P n))
    (h2 : ∀ j n k, MemLp (x j n k) 2 (P n)) (hG2 : ∀ j t, MemLp (G j t) 2 P')
    (hv : ∀ i j, Continuous (v i j))
    (hG : ∀ i j s t, s ≤ t → cov[G i s, G j t; P'] = v i j s)
    (hcov : ∀ i j t, Tendsto (fun n ↦ ∑ k ∈ Finset.range ⌊r n * t⌋₊, cov[x i n k, x j n k; P n])
      atTop (𝓝 (v i j t))) (a : ι → ℝ) (c : ι → J) (τ : ι → ℝ≥0) :
    Tendsto (fun n ↦ Var[fun ω ↦ ∑ i, a i * interpolatedWalk (r n) (x (c i) n · ω) (τ i); P n])
      atTop (𝓝 Var[fun ω ↦ ∑ i, a i * G (c i) (τ i) ω; P']) := by
  let N n := ⌈r n * ∑ i, τ i⌉₊
  have hN n i : r n * τ i ≤ N n := (mul_le_mul_right (Finset.single_le_sum
    (fun _ _ ↦ zero_le) (Finset.mem_univ i)) _).trans (Nat.le_ceil _)
  have h3 n : Var[fun ω ↦ ∑ i, a i * interpolatedWalk (r n) (x (c i) n · ω) (τ i); P n]
      = ∑ i, ∑ j, a i * (a j * ∑ k ∈ Finset.range (N n),
        stepWeight (r n * τ i) k * stepWeight (r n * τ j) k
          * cov[x (c i) n k, x (c j) n k; P n]) := by
    let X (k : ℕ) (ω : Ω n) := ∑ i, a i * stepWeight (r n * τ i) k * x (c i) n k ω
    have hX k : MemLp (X k) 2 (P n) := memLp_finsetSum _ fun i _ ↦ (h2 (c i) n k).const_mul _
    have hXi : iIndepFun X (P n) := (hindep n).comp
      (fun k y ↦ ∑ i, a i * stepWeight (r n * τ i) k * y (c i)) fun k ↦ by fun_prop
    have hXv k : Var[X k; P n] = ∑ i, ∑ j, a i * (a j * (stepWeight (r n * τ i) k
        * stepWeight (r n * τ j) k * cov[x (c i) n k, x (c j) n k; P n])) := by
      rw [← covariance_self (hX k).aemeasurable, covariance_fun_sum_fun_sum
        (fun i ↦ (h2 (c i) n k).const_mul _) fun i ↦ (h2 (c i) n k).const_mul _]
      simp_rw [covariance_const_mul_left, covariance_const_mul_right]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h4 : (fun ω ↦ ∑ i, a i * interpolatedWalk (r n) (x (c i) n · ω) (τ i))
        = ∑ k ∈ Finset.range (N n), X k := by
      ext ω
      rw [sum_mul_interpolatedWalk a τ (hN n) fun i k ↦ x (c i) n k ω, Finset.sum_apply,
        Finset.sum_range]
    rw [h4, IndepFun.variance_sum (fun k _ ↦ hX k) fun k _ l _ hkl ↦ hXi.indepFun hkl]
    simp_rw [hXv, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  have h4 : Var[fun ω ↦ ∑ i, a i * G (c i) (τ i) ω; P']
      = ∑ i, ∑ j, a i * (a j * cov[G (c i) (τ i), G (c j) (τ j); P']) := by
    rw [← covariance_self (memLp_finsetSum _ fun i _ ↦ (hG2 (c i) (τ i)).const_mul _).aemeasurable,
      covariance_fun_sum_fun_sum (fun i ↦ (hG2 _ _).const_mul _) fun i ↦ (hG2 _ _).const_mul _]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right]
  have h5 i j : Tendsto (fun n ↦ ∑ k ∈ Finset.range (N n),
      stepWeight (r n * τ i) k * stepWeight (r n * τ j) k * cov[x (c i) n k, x (c j) n k; P n])
      atTop (𝓝 cov[G (c i) (τ i), G (c j) (τ j); P']) := by
    rcases le_total (τ i) (τ j) with h | h
    · rw [hG _ _ _ _ h]
      exact tendsto_sum_stepWeight_mul_covariance hr h2 hv hcov _ _ h fun n ↦ hN n i
    · rw [covariance_comm, hG _ _ _ _ h]
      simp_rw [mul_comm (stepWeight (_ * τ i) _), covariance_comm (x (c i) _ _)]
      exact tendsto_sum_stepWeight_mul_covariance hr h2 hv hcov _ _ h fun n ↦ hN n j
  simp_rw [h3, h4]
  exact tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
    ((h5 i j).const_mul _).const_mul _

/-- The laws of linear combinations of finitely many values of the walks. -/
private theorem tendstoInDistribution_sum_mul_interpolatedWalk (hr : Tendsto r atTop atTop)
    (hindep : ∀ n, iIndepFun (fun k ω j ↦ x j n k ω) (P n))
    (h2 : ∀ j n k, MemLp (x j n k) 2 (P n)) (h0 : ∀ j n k, (P n)[x j n k] = 0)
    (hZ : IsGaussianProcess (fun p : J × ℝ≥0 ↦ G p.1 p.2) P') (hG0 : ∀ j t, P'[G j t] = 0)
    (hv : ∀ i j, Continuous (v i j))
    (hG : ∀ i j s t, s ≤ t → cov[G i s, G j t; P'] = v i j s)
    (hcov : ∀ i j t, Tendsto (fun n ↦ ∑ k ∈ Finset.range ⌊r n * t⌋₊, cov[x i n k, x j n k; P n])
      atTop (𝓝 (v i j t)))
    (hlind : ∀ j t, ∀ ε > 0, Tendsto (fun n ↦ ∑ k ∈ Finset.range ⌊r n * t⌋₊,
      ∫ ω in {ω | ε < |x j n k ω|}, x j n k ω ^ 2 ∂P n) atTop (𝓝 0))
    (a : ι → ℝ) (c : ι → J) (τ : ι → ℝ≥0) :
    TendstoInDistribution (fun n ω ↦ ∑ i, a i * interpolatedWalk (r n) (x (c i) n · ω) (τ i)) atTop
      (fun ω ↦ ∑ i, a i * G (c i) (τ i) ω) P P' := by
  have hG2 j t : MemLp (G j t) 2 P' := (hZ.hasGaussianLaw_eval (j, t)).memLp_two
  let N n := ⌈r n * ∑ i, τ i⌉₊
  have hN n i : r n * τ i ≤ N n := (mul_le_mul_right (Finset.single_le_sum
    (fun _ _ ↦ zero_le) (Finset.mem_univ i)) _).trans (Nat.le_ceil _)
  let X n (k : ℕ) (ω : Ω n) := ∑ i, a i * stepWeight (r n * τ i) k * x (c i) n k ω
  have hX n k : MemLp (X n k) 2 (P n) := memLp_finsetSum _ fun i _ ↦ (h2 (c i) n k).const_mul _
  have hXi n : iIndepFun (X n) (P n) := (hindep n).comp
    (fun k y ↦ ∑ i, a i * stepWeight (r n * τ i) k * y (c i)) fun k ↦ by fun_prop
  have hX0 n k : (P n)[X n k] = 0 := by
    simp only [X]
    rw [integral_finsetSum _ fun i _ ↦ ((h2 (c i) n k).integrable one_le_two).const_mul _]
    simp_rw [integral_const_mul, h0, mul_zero, Finset.sum_const_zero]
  have hlaw : HasLaw (fun ω ↦ ∑ i, a i * G (c i) (τ i) ω)
      (gaussianReal 0 Var[fun ω ↦ ∑ i, a i * G (c i) (τ i) ω; P'].toNNReal) P' := by
    have h3 : HasGaussianLaw (fun ω ↦ ∑ i, a i * G (c i) (τ i) ω) P' := by
      classical
      have h4 := (hZ.hasGaussianLaw (Finset.univ.image fun i ↦ (c i, τ i))).map_fun
        (∑ i, a i • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Finset.univ.image fun i ↦ (c i, τ i) ↦ ℝ)
          ⟨(c i, τ i), Finset.mem_image_of_mem (fun i ↦ (c i, τ i)) (Finset.mem_univ i)⟩)
      simpa using h4
    refine ⟨h3.aemeasurable, ?_⟩
    rw [h3.map_eq_gaussianReal, integral_finsetSum _ fun i _ ↦
      ((hG2 (c i) (τ i)).integrable one_le_two).const_mul _]
    simp_rw [integral_const_mul, hG0, mul_zero, Finset.sum_const_zero]
  have h3 := tendsto_variance_sum_mul_interpolatedWalk hr hindep h2 hG2 hv hG hcov a c τ
  have h4 n : (fun ω ↦ ∑ i, a i * interpolatedWalk (r n) (x (c i) n · ω) (τ i))
      = fun ω ↦ ∑ k : Fin (N n), X n k ω :=
    funext fun ω ↦ sum_mul_interpolatedWalk a τ (hN n) fun i k ↦ x (c i) n k ω
  simp_rw [h4] at h3
  refine (tendstoInDistribution_sum_of_lindeberg (ι := fun n ↦ Fin (N n)) (X := fun n k ↦ X n k)
    hlaw (fun n ↦ (hXi n).precomp Fin.val_injective) (fun n k ↦ hX n k) ?_ ?_ fun ε hε ↦ ?_).congr
      (fun n ↦ .of_forall fun ω ↦ (congrFun (h4 n) ω).symm) .rfl
  · simp_rw [hX0]
    simp
  · rw [Real.coe_toNNReal _ (variance_nonneg _ _)]
    refine h3.congr fun n ↦ ?_
    rw [← Finset.sum_fn Finset.univ fun (k : Fin (N n)) ω ↦ X n k ω]
    exact IndepFun.variance_sum (fun k _ ↦ hX n k) fun k _ l _ hkl ↦
      (hXi n).indepFun (Fin.val_injective.ne hkl)
  · simp_rw [hX0, sub_zero]
    set C := ∑ i, |a i| + 1 with hCdef
    have hC : 0 < C := by positivity
    -- a large value of the combination comes from a large value of one of the steps
    have h5 n (k : ℕ) (ω : Ω n) : {ω | ε < |X n k ω|}.indicator (fun ω ↦ X n k ω ^ 2) ω
        ≤ C ^ 2 * ∑ i, {ω | ε / C < |x (c i) n k ω|}.indicator (fun ω ↦ x (c i) n k ω ^ 2) ω := by
      have h6 i : 0 ≤ {ω | ε / C < |x (c i) n k ω|}.indicator (fun ω ↦ x (c i) n k ω ^ 2) ω :=
        Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω
      by_cases hω : ε < |X n k ω|
      · obtain ⟨i, hi⟩ : ∃ i, |X n k ω| ≤ C * |x (c i) n k ω| := by
          by_contra! h7
          have h8 : |X n k ω| ≤ ∑ i, |a i| * |x (c i) n k ω| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            rw [abs_mul, abs_mul, abs_of_nonneg (stepWeight_nonneg _ _)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_right (abs_nonneg _) (stepWeight_le_one _ _)) (abs_nonneg _)
          have h9 : C * |X n k ω| ≤ (∑ i, |a i|) * |X n k ω| := by
            refine (mul_le_mul_of_nonneg_left h8 hC.le).trans ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left (h7 i).le (abs_nonneg _)
          rw [hCdef, add_mul, one_mul] at h9
          linarith
        have h7 : ε / C < |x (c i) n k ω| := (div_lt_iff₀' hC).2 (hω.trans_le hi)
        rw [Set.indicator_of_mem (show ω ∈ {ω | ε < |X n k ω|} from hω)]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun i _ ↦ h6 i) (Finset.mem_univ i)) (sq_nonneg C))
        rw [Set.indicator_of_mem (show ω ∈ {ω | ε / C < |x (c i) n k ω|} from h7), ← mul_pow,
          ← sq_abs (X n k ω), ← sq_abs (C * _), abs_mul, abs_of_pos hC]
        gcongr
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | ε < |X n k ω|} from hω)]
        exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦ h6 i)
    have h6 n (k : ℕ) : ∫ ω in {ω | ε < |X n k ω|}, X n k ω ^ 2 ∂P n
        ≤ C ^ 2 * ∑ i, ∫ ω in {ω | ε / C < |x (c i) n k ω|}, x (c i) n k ω ^ 2 ∂P n := by
      have h7 {ε : ℝ} {f : Ω n → ℝ} (hf : MemLp f 2 (P n)) :
          NullMeasurableSet {ω | ε < |f ω|} (P n) :=
        nullMeasurableSet_lt aemeasurable_const (continuous_abs.measurable.comp_aemeasurable
          hf.aemeasurable)
      rw [← integral_indicator₀ (h7 (hX n k))]
      simp_rw [← integral_indicator₀ (h7 (h2 (c _) n k))]
      have h8 i := (h2 (c i) n k).integrable_sq.indicator₀ (h7 (ε := ε / C) (h2 (c i) n k))
      rw [← integral_finsetSum _ fun i _ ↦ h8 i, ← integral_const_mul]
      exact integral_mono ((hX n k).integrable_sq.indicator₀ (h7 (hX n k)))
        ((integrable_finsetSum _ fun i _ ↦ h8 i).const_mul _) (h5 n k)
    have h7 := (tendsto_finsetSum Finset.univ fun i _ ↦
      hlind (c i) (∑ i, τ i + 1) (ε / C) (by positivity)).const_mul (C ^ 2)
    rw [Finset.sum_const_zero, mul_zero] at h7
    refine squeeze_zero' (.of_forall fun n ↦ Finset.sum_nonneg fun k _ ↦
      integral_nonneg fun ω ↦ sq_nonneg _) ?_ h7
    filter_upwards [hr.eventually_ge_atTop 1] with n hn
    have hN : N n ≤ ⌊r n * (∑ i, τ i + 1)⌋₊ := by
      refine Nat.le_floor ?_
      calc (N n : ℝ≥0) ≤ r n * ∑ i, τ i + 1 := (Nat.ceil_lt_add_one zero_le).le
        _ ≤ r n * (∑ i, τ i + 1) := by rw [mul_add, mul_one]; gcongr
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_range fun k ↦
      ∫ ω in {ω | ε < |X n k ω|}, X n k ω ^ 2 ∂P n]
    refine (Finset.sum_le_sum fun k _ ↦ h6 n k).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 hN) fun k _ _ ↦ ?_)
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦
      integral_nonneg fun ω ↦ sq_nonneg _)

end Values

/-! ### Centred steps -/

section Centred

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {ξ : ∀ n, ℕ → Ω n → ℝ} {r : ℕ → ℝ≥0} {Z : Ω' → C(ℝ≥0, ℝ)}
  {v : ℝ≥0 → ℝ}

/-- On `[a, b]` the walk deviates from its value at `a` by at most the largest of the partial sums
of the increment over `[a, b]`. -/
private theorem exists_abs_sub_le_abs_sum (x : ℕ → ℝ) (r : ℝ≥0) {a t b : ℝ≥0} (hat : a ≤ t)
    (htb : t ≤ b) : ∃ k ≤ ⌊r * b⌋₊ + 1, |interpolatedWalk r x t - interpolatedWalk r x a|
      ≤ |∑ j ∈ Finset.range k, (stepWeight (r * b) j - stepWeight (r * a) j) * x j| := by
  set i := ⌊r * t⌋₊ with hi
  have hrt : r * t ≤ (i + 1 : ℕ) := by exact_mod_cast (Nat.lt_floor_add_one (r * t)).le
  have hra : r * a ≤ r * t := mul_le_mul_right hat r
  have hrb : r * t ≤ r * b := mul_le_mul_right htb r
  have hib : i ≤ ⌊r * b⌋₊ := Nat.floor_le_floor hrb
  set S := ∑ j ∈ Finset.range i, (stepWeight (r * b) j - stepWeight (r * a) j) * x j with hS
  set y := (stepWeight (r * b) i - stepWeight (r * a) i) * x i with hy
  -- the increment is a convex combination of two successive partial sums
  obtain ⟨c, hc0, hc1, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ stepWeight (r * t) i - stepWeight (r * a) i
      = c * (stepWeight (r * b) i - stepWeight (r * a) i) := by
    have h1 := stepWeight_mono i hra
    have h2 := stepWeight_mono i hrb
    simp only at h1 h2
    rcases (h1.trans h2).eq_or_lt with h3 | h3
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · have h4 := sub_pos.2 h3
      exact ⟨_, div_nonneg (sub_nonneg.2 h1) h4.le, (div_le_one h4).2 (by linarith),
        (div_mul_cancel₀ _ h4.ne').symm⟩
  have h1 : interpolatedWalk r x t - interpolatedWalk r x a = S + c * y := by
    rw [interpolatedWalk_apply_eq_sum x hrt, interpolatedWalk_apply_eq_sum x (hra.trans hrt),
      ← Finset.sum_sub_distrib, Finset.sum_range_succ, hy, ← mul_assoc, ← hc, hS]
    simp only [smul_eq_mul, sub_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h2 : (j : ℝ≥0) + 1 ≤ r * t := by
      exact_mod_cast (Nat.le_floor_iff zero_le).1 (Finset.mem_range.1 hj)
    rw [stepWeight_eq_one h2, stepWeight_eq_one (h2.trans hrb)]
  have h2 : |S + c * y| ≤ max |S| |S + y| := by
    have h3 : S + c * y = (1 - c) * S + c * (S + y) := by ring
    rw [h3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg (sub_nonneg.2 hc1)]
    calc (1 - c) * |S| + c * |S + y| ≤ (1 - c) * max |S| |S + y| + c * max |S| |S + y| :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.2 hc1))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hc0)
      _ = _ := by ring
  rw [h1]
  rcases le_total |S| |S + y| with h3 | h3
  · exact ⟨i + 1, Nat.succ_le_succ hib, by
      rw [Finset.sum_range_succ]; exact h2.trans (max_eq_right h3).le⟩
  · exact ⟨i, hib.trans (Nat.le_succ _), h2.trans (max_eq_left h3).le⟩

/-- The oscillation of the walk on a block, by the inequality of Ottaviani. -/
private theorem measure_exists_mem_Icc_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {x : ℕ → Ω → ℝ} (hindep : iIndepFun x P) (h2 : ∀ k, MemLp (x k) 2 P)
    (h0 : ∀ k, P[x k] = 0) (r : ℝ≥0) {a b : ℝ≥0} (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε)
    (hvar : Var[fun ω ↦ interpolatedWalk r (x · ω) b - interpolatedWalk r (x · ω) a; P]
      ≤ ε ^ 2 / 8) :
    P {ω | ∃ t ∈ Set.Icc a b,
        ε ≤ dist (interpolatedWalk r (x · ω) t) (interpolatedWalk r (x · ω) a)}
      ≤ 2 * P {ω | ε / 2 ≤ |interpolatedWalk r (x · ω) b - interpolatedWalk r (x · ω) a|} := by
  set N := ⌊r * b⌋₊ + 1 with hN
  let w j := stepWeight (r * b) j - stepWeight (r * a) j
  let y : ℕ → Ω → ℝ := fun j ω ↦ w j * x j ω
  have hy2 j : MemLp (y j) 2 P := (h2 j).const_mul _
  have hy0 j : P[y j] = 0 := by simp only [y]; rw [integral_const_mul, h0, mul_zero]
  have hyi : iIndepFun y P := hindep.comp (fun j x ↦ w j * x) fun j ↦ by fun_prop
  have hrb : r * b ≤ N := by exact_mod_cast (Nat.lt_floor_add_one (r * b)).le
  have h1 ω : interpolatedWalk r (x · ω) b - interpolatedWalk r (x · ω) a
      = ∑ j ∈ Finset.range N, y j ω := by
    rw [interpolatedWalk_apply_eq_sum _ hrb,
      interpolatedWalk_apply_eq_sum _ ((mul_le_mul_right hab r).trans hrb),
      ← Finset.sum_sub_distrib]
    simp only [y, w, smul_eq_mul, sub_mul]
  have hvs (s : Finset ℕ) : Var[fun ω ↦ ∑ j ∈ s, y j ω; P] = ∑ j ∈ s, Var[y j; P] := by
    rw [← Finset.sum_fn]
    exact IndepFun.variance_sum (fun j _ ↦ hy2 j) fun j _ k _ hjk ↦ hyi.indepFun hjk
  simp_rw [h1] at hvar ⊢
  rw [hvs] at hvar
  have h3 k (_ : k ≤ N) : P {ω | ε / 2 ≤ ‖∑ j ∈ Finset.Ico k N, y j ω‖} ≤ 2⁻¹ := by
    have h4 := meas_ge_le_variance_div_sq (memLp_finsetSum (Finset.Ico k N) fun j _ ↦ hy2 j)
      (half_pos hε)
    rw [integral_finsetSum _ fun j _ ↦ (hy2 j).integrable one_le_two] at h4
    simp only [hy0, Finset.sum_const_zero, sub_zero] at h4
    refine h4.trans ?_
    rw [hvs, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos two_pos]
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).2 ?_)
    calc ∑ j ∈ Finset.Ico k N, Var[y j; P] ≤ ∑ j ∈ Finset.range N, Var[y j; P] :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hj).2) fun _ _ _ ↦ variance_nonneg _ _
      _ ≤ _ := hvar.trans (by linarith)
  have h4 := one_sub_mul_measure_exists_le_norm_sum_le (b := ε / 2)
    (fun j ↦ (hy2 j).aemeasurable) hyi h3
  rw [ENNReal.one_sub_inv_two, add_halves] at h4
  calc P {ω | ∃ t ∈ Set.Icc a b,
        ε ≤ dist (interpolatedWalk r (x · ω) t) (interpolatedWalk r (x · ω) a)}
      ≤ P {ω | ∃ k ≤ N, ε ≤ ‖∑ j ∈ Finset.range k, y j ω‖} := by
        refine measure_mono fun ω hω ↦ ?_
        obtain ⟨t, ht, h5⟩ := hω
        obtain ⟨k, hk, h6⟩ := exists_abs_sub_le_abs_sum (x · ω) r ht.1 ht.2
        exact ⟨k, hk, h5.trans h6⟩
    _ = 2 * (2⁻¹ * P {ω | ∃ k ≤ N, ε ≤ ‖∑ j ∈ Finset.range k, y j ω‖}) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * P {ω | ε / 2 < ‖∑ j ∈ Finset.range N, y j ω‖} := by gcongr
    _ ≤ _ := by
        gcongr 2 * ?_
        refine measure_mono fun ω hω ↦ ?_
        rw [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω
        exact hω.le

/-- The invariance principle for centred steps. -/
private theorem tendstoInDistribution_interpolatedWalk_of_centred (hr : Tendsto r atTop atTop)
    (hindep : ∀ n, iIndepFun (ξ n) (P n)) (h2 : ∀ n k, MemLp (ξ n k) 2 (P n))
    (h0 : ∀ n k, (P n)[ξ n k] = 0) (hZ : IsGaussianProcess (fun t ω ↦ Z ω t) P')
    (hZ0 : ∀ t, P'[fun ω ↦ Z ω t] = 0)
    (hcov : ∀ s t, s ≤ t → cov[fun ω ↦ Z ω s, fun ω ↦ Z ω t; P'] = v s)
    (hvar : ∀ t, Tendsto (fun n ↦ ∑ k ∈ Finset.range ⌊r n * t⌋₊, Var[ξ n k; P n]) atTop
      (𝓝 (v t)))
    (hlind : ∀ t, ∀ ε > 0, Tendsto (fun n ↦ ∑ k ∈ Finset.range ⌊r n * t⌋₊,
      ∫ ω in {ω | ε < |ξ n k ω|}, ξ n k ω ^ 2 ∂P n) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ interpolatedWalk (r n) (ξ n · ω)) atTop Z P P' := by
  have hZ2 t : MemLp (fun ω ↦ Z ω t) 2 P' := (hZ.hasGaussianLaw_eval t).memLp_two
  have hvZ t : Var[fun ω ↦ Z ω t; P'] = v t := by
    rw [← covariance_self (hZ2 t).aemeasurable, hcov t t le_rfl]
  have hv0 t : 0 ≤ v t := hvZ t ▸ variance_nonneg _ _
  have hincr {a b : ℝ≥0} (hab : a ≤ b) : Var[fun ω ↦ Z ω b - Z ω a; P'] = v b - v a := by
    rw [variance_fun_sub (hZ2 b) (hZ2 a), covariance_comm, hcov a b hab, hvZ, hvZ]
    ring
  have hv : Continuous v := (continuous_variance_of_isGaussianProcess hZ
    (.of_forall fun ω ↦ (Z ω).continuous)).congr hvZ
  -- the values at finitely many times, as for a family of walks with one member
  have hvar' (_ _ : Unit) t : Tendsto (fun n ↦ ∑ k ∈ Finset.range ⌊r n * t⌋₊,
      cov[ξ n k, ξ n k; P n]) atTop (𝓝 (v t)) := by
    simp_rw [covariance_self (h2 _ _).aemeasurable]
    exact hvar t
  have hindep' n : iIndepFun (fun k ω (_ : Unit) ↦ ξ n k ω) (P n) :=
    (hindep n).comp (fun _ y _ ↦ y) fun _ ↦ by fun_prop
  have hfdd {ι : Type} [Fintype ι] (a : ι → ℝ) (τ : ι → ℝ≥0) :=
    tendstoInDistribution_sum_mul_interpolatedWalk (x := fun _ ↦ ξ) (G := fun _ t ω ↦ Z ω t)
      (v := fun _ _ ↦ v) hr hindep' (fun _ ↦ h2) (fun _ ↦ h0) (hZ.comp_right Prod.snd)
      (fun _ ↦ hZ0) (fun _ _ ↦ hv) (fun _ _ ↦ hcov) hvar' (fun _ ↦ hlind) a (fun _ ↦ ()) τ
  have hW n : AEMeasurable (fun ω ↦ interpolatedWalk (r n) (ξ n · ω)) (P n) :=
    aemeasurable_interpolatedWalk _ fun k ↦ (h2 n k).aemeasurable
  refine tendstoInDistribution_continuousMap_of_blocks hW
    (aemeasurable_continuousMap_iff.2 fun t ↦ (hZ2 t).aemeasurable)
    (fun I ↦ (tendstoInDistribution_pi_iff_forall_sum
      (X := fun n ω (i : I) ↦ interpolatedWalk (r n) (ξ n · ω) i) (Z := fun ω (i : I) ↦ Z ω i)
      (fun n ↦ aemeasurable_pi_iff.2 fun i ↦ aemeasurable_continuousMap_iff.1 (hW n) i)
      (aemeasurable_pi_iff.2 fun i ↦ (hZ2 i).aemeasurable)).2
        fun a ↦ hfdd a fun i : I ↦ (i : ℝ≥0)) fun T ε hε η hη ↦ ?_
  obtain ⟨η₀, hη₀, hη₁⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hη
  have hη₀ : (0 : ℝ) < η₀ := by exact_mod_cast hη₀
  -- the variance function on a fine grid
  set K : ℝ := 12 / (ε / 3) ^ 4 with hK
  have hK0 : 0 < K := by positivity
  set ρ := min (ε ^ 2 / 16) (η₀ / (2 * (K * v T + 1))) with hρ
  have hKv : 0 < K * v T + 1 := by have := mul_nonneg hK0.le (hv0 T); positivity
  have hρ0 : 0 < ρ := lt_min (by positivity) (by positivity)
  obtain ⟨δ, hδ, h3⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc 0 (T : ℝ≥0)) hv.continuousOn)
    ρ hρ0
  obtain ⟨m', hm'⟩ := exists_nat_one_div_lt hδ
  set m := m' + 1 with hm
  have hm0 : (0 : ℝ≥0) < m := by exact_mod_cast m'.succ_pos
  refine ⟨m, m'.succ_pos, ?_⟩
  let Δ (k : ℕ) := v ((k + 1) / m) - v (k / m)
  have hkk (k : ℕ) : (k : ℝ≥0) / m ≤ (k + 1) / m := by gcongr; exact le_self_add
  have hΔ0 k : 0 ≤ Δ k :=
    (variance_nonneg _ _).trans_eq (hincr (hkk k))
  have hΔ1 k (hk : k < m * T) : Δ k ≤ ρ := by
    have h4 : ((k : ℝ≥0) + 1) / m ≤ T := (div_le_iff₀' hm0).2 (by exact_mod_cast hk)
    refine (le_abs_self _).trans (h3 _ ⟨zero_le, h4⟩ _ ⟨zero_le, (hkk k).trans h4⟩ ?_).le
    rw [NNReal.dist_eq]
    push_cast
    rw [← sub_div, add_sub_cancel_left, abs_of_nonneg (by positivity), hm]
    exact_mod_cast hm'
  have hsum : ∑ k ∈ Finset.range (m * T), Δ k ≤ v T := by
    have h4 := Finset.sum_range_sub (fun k : ℕ ↦ v (k / m)) (m * T)
    push_cast at h4
    rw [h4, mul_div_cancel_left₀ _ hm0.ne']
    exact sub_le_self _ (hv0 _)
  set ζ := η₀ / (4 * (m * T + 1) : ℝ) with hζ
  have hζ0 : 0 < ζ := by positivity
  have h4 : ∀ k ∈ Finset.range (m * T), ∀ᶠ n in atTop,
      P n {ω | ∃ t ∈ Set.Icc (k / m : ℝ≥0) ((k + 1) / m),
        ε ≤ dist (interpolatedWalk (r n) (ξ n · ω) t) (interpolatedWalk (r n) (ξ n · ω) (k / m))}
        ≤ ENNReal.ofReal (K * Δ k ^ 2 + 2 * ζ) := by
    intro k hk
    have h5 := hincr (hkk k)
    have h6 := measure_lt_abs_le_of_hasGaussianLaw (ε := ε / 3)
      (hZ.hasGaussianLaw_fun_sub (s := ((k : ℝ≥0) + 1) / m) (t := k / m)) (by
        rw [integral_sub ((hZ2 _).integrable one_le_two) ((hZ2 _).integrable one_le_two), hZ0, hZ0,
          sub_zero]) (by positivity)
    rw [h5] at h6
    have h7 (w : C(ℝ≥0, ℝ)) : ∑ i : Fin 2, (![1, -1] i : ℝ) * w (![((k : ℝ≥0) + 1) / m, k / m] i)
        = w ((k + 1) / m) - w (k / m) := by
      simp [Fin.sum_univ_two, sub_eq_add_neg]
    have h8 := tendsto_variance_sum_mul_interpolatedWalk (x := fun _ ↦ ξ) (G := fun _ t ω ↦ Z ω t)
      (v := fun _ _ ↦ v) hr hindep' (fun _ ↦ h2) (fun _ ↦ hZ2) (fun _ _ ↦ hv) (fun _ _ ↦ hcov)
      hvar' ![1, -1] (fun _ ↦ ()) ![((k : ℝ≥0) + 1) / m, k / m]
    have h9 := hfdd ![1, -1] ![((k : ℝ≥0) + 1) / m, k / m]
    simp_rw [h7] at h8 h9
    rw [h5] at h8
    have h10 : P' {ω | Z ω ((k + 1) / m) - Z ω (k / m) ∈ {x : ℝ | ε / 2 ≤ |x|}}
        < ENNReal.ofReal (6 * Δ k ^ 2 / (ε / 3) ^ 4 + ζ) := by
      refine lt_of_le_of_lt ((measure_mono fun ω hω ↦ ?_).trans h6)
        ((ENNReal.ofReal_lt_ofReal_iff (by have := hΔ0 k; positivity)).2
          (lt_add_of_pos_right _ hζ0))
      have hω : ε / 2 ≤ |Z ω ((k + 1) / m) - Z ω (k / m)| := hω
      exact lt_of_lt_of_le (by linarith) hω
    have h11 : Δ k < ε ^ 2 / 8 := ((hΔ1 k (Finset.mem_range.1 hk)).trans (min_le_left _ _)).trans_lt
      (by have := sq_pos_of_pos hε; linarith)
    filter_upwards [h8.eventually_lt_const h11, eventually_measure_lt_of_isClosed h9
      (isClosed_le continuous_const continuous_abs) h10] with n hn1 hn2
    refine (measure_exists_mem_Icc_le (hindep n) (h2 n) (h0 n) (r n) (hkk k) hε hn1.le).trans ?_
    refine (mul_le_mul_right hn2.le 2).trans ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hK]
    ring
  filter_upwards [(Finset.eventually_all _).2 h4] with n hn
  refine (Finset.sum_le_sum hn).trans (le_trans ?_ hη₁.le)
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : ∑ k ∈ Finset.range (m * T), Δ k ^ 2 ≤ ρ * v T :=
    calc ∑ k ∈ Finset.range (m * T), Δ k ^ 2 ≤ ∑ k ∈ Finset.range (m * T), ρ * Δ k :=
          Finset.sum_le_sum fun k hk ↦ by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (hΔ1 k (Finset.mem_range.1 hk)) (hΔ0 k)
      _ ≤ ρ * v T := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hsum hρ0.le
  have h6 : K * (ρ * v T) ≤ η₀ / 2 := by
    calc K * (ρ * v T) = ρ * (K * v T) := by ring
      _ ≤ η₀ / (2 * (K * v T + 1)) * (K * v T + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) (mul_nonneg hK0.le (hv0 T)) (by positivity)
      _ = η₀ / 2 := by field_simp
  have h7 : (m * T : ℝ) * (2 * ζ) ≤ η₀ / 2 := by
    calc (m * T : ℝ) * (2 * ζ) ≤ (m * T + 1 : ℝ) * (2 * ζ) := by gcongr; linarith
      _ = η₀ / 2 := by rw [hζ]; field_simp; norm_num
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  linarith [mul_le_mul_of_nonneg_left h5 hK0.le]

end Centred

/-! ### Donsker's invariance principle -/

section Main

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {ξ : ∀ n, ℕ → Ω n → ℝ} {r : ℕ → ℝ≥0}

/-- **Donsker's invariance principle under the Lindeberg condition.** For each `n` let
`ξ n 0, ξ n 1, …` be independent square-integrable real steps, on a probability space which may
change with `n`. Let the walk with the steps `ξ n` make `r n` steps per unit of time, with
`r n → ∞`, and interpolate it linearly. Suppose that

* the walks of the means converge to a continuous path `m`, uniformly on compact time intervals;
* the sum of the variances of the steps up to each time `t` converges to `v t`;
* for each `t` and each `ε > 0` the sum over the steps up to time `t` of
  `E[(ξ - E ξ)²; |ξ - E ξ| > ε]` converges to zero.

Then the walks converge in distribution, in the space of continuous paths with uniform convergence
on compact time intervals, to each continuous Gaussian process `Z` with mean `m` and covariance
`v (min s t)`.

The theorem does not construct `Z`. If there is such a process, then `v` is continuous. -/
theorem tendstoInDistribution_interpolatedWalk_of_lindeberg {Z : Ω' → C(ℝ≥0, ℝ)} {m : C(ℝ≥0, ℝ)}
    {v : ℝ≥0 → ℝ} (hZ : IsGaussianProcess (fun t ω ↦ Z ω t) P')
    (hm : ∀ t, P'[fun ω ↦ Z ω t] = m t)
    (hcov : ∀ s t, s ≤ t → cov[fun ω ↦ Z ω s, fun ω ↦ Z ω t; P'] = v s)
    (hr : Tendsto r atTop atTop) (hindep : ∀ n, iIndepFun (ξ n) (P n))
    (h2 : ∀ n k, MemLp (ξ n k) 2 (P n))
    (hmean : Tendsto (fun n ↦ interpolatedWalk (r n) fun k ↦ (P n)[ξ n k]) atTop (𝓝 m))
    (hvar : ∀ t, Tendsto (fun n ↦ ∑ k ∈ Finset.range ⌊r n * t⌋₊, Var[ξ n k; P n]) atTop
      (𝓝 (v t)))
    (hlind : ∀ t, ∀ ε > 0, Tendsto (fun n ↦ ∑ k ∈ Finset.range ⌊r n * t⌋₊,
      ∫ ω in {ω | ε < |ξ n k ω - (P n)[ξ n k]|}, (ξ n k ω - (P n)[ξ n k]) ^ 2 ∂P n)
        atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ interpolatedWalk (r n) (ξ n · ω)) atTop Z P P' := by
  have hZi t : Integrable (fun ω ↦ Z ω t) P' := (hZ.hasGaussianLaw_eval t).integrable
  have h1 n k : Integrable (ξ n k) (P n) := (h2 n k).integrable one_le_two
  have hindep' n : iIndepFun (fun k ω ↦ ξ n k ω - (P n)[ξ n k]) (P n) :=
    (hindep n).comp (fun (k : ℕ) (x : ℝ) ↦ x - ∫ ω, ξ n k ω ∂P n) fun k ↦ by fun_prop
  have h3 := tendstoInDistribution_interpolatedWalk_of_centred (Z := fun ω ↦ Z ω - m) (P' := P')
    (v := v) hr hindep' (fun n k ↦ (h2 n k).sub (memLp_const _))
    (fun n k ↦ by rw [integral_sub (h1 n k) (integrable_const _)]; simp) ?_
    (fun t ↦ ?_) (fun s t hst ↦ ?_) (fun t ↦ ?_) hlind
  · refine (tendstoInDistribution_add_const_of_tendsto h3 hmean).congr (fun n ↦ ?_) ?_
    · refine .of_forall fun ω ↦ ?_
      simp only [← interpolatedWalk_add, sub_add_cancel]
    · exact .of_forall fun ω ↦ sub_add_cancel _ _
  · have h4 := isGaussianProcess_add_const hZ fun t ↦ -m t
    simp only [← sub_eq_add_neg] at h4
    exact h4
  · simp only [ContinuousMap.sub_apply]
    rw [integral_sub (hZi t) (integrable_const _), hm]
    simp
  · simp only [ContinuousMap.sub_apply]
    rw [covariance_sub_const_left (hZi s), covariance_sub_const_right (hZi t), hcov s t hst]
  · simp_rw [variance_sub_const (h2 _ _).aestronglyMeasurable]
    exact hvar t

/-- **Donsker's invariance principle for rows of identically distributed steps.** For each `n` let
the steps `ξ n 0, ξ n 1, …` be independent and identically distributed and square integrable, on a
probability space which may change with `n`. Let the walk with these steps make `r n` steps per unit
of time, with `r n → ∞`, and interpolate it linearly. Suppose that, per unit of time, the mean
`r n * E ξ` converges to `b`, the variance `r n * Var ξ` converges to `σ ^ 2`, and for each `ε > 0`
the contribution `r n * E[(ξ - E ξ)²; |ξ - E ξ| > ε]` of the steps larger than `ε` converges to
zero. Then the walks converge in distribution, in the space of continuous paths with uniform
convergence on compact time intervals, to the Brownian motion with drift `σ W t + b t`. -/
theorem tendstoInDistribution_interpolatedWalk_of_identDistrib {W : Ω' → C(ℝ≥0, ℝ)}
    (hW : IsPreBrownianReal (fun t ω ↦ W ω t) P') {σ b : ℝ} (hr : Tendsto r atTop atTop)
    (hindep : ∀ n, iIndepFun (ξ n) (P n))
    (hident : ∀ n k, IdentDistrib (ξ n k) (ξ n 0) (P n) (P n)) (h2 : ∀ n, MemLp (ξ n 0) 2 (P n))
    (hmean : Tendsto (fun n ↦ (r n : ℝ) * (P n)[ξ n 0]) atTop (𝓝 b))
    (hvar : Tendsto (fun n ↦ (r n : ℝ) * Var[ξ n 0; P n]) atTop (𝓝 (σ ^ 2)))
    (hlind : ∀ ε > 0, Tendsto (fun n ↦ (r n : ℝ) * ∫ ω in {ω | ε < |ξ n 0 ω - (P n)[ξ n 0]|},
      (ξ n 0 ω - (P n)[ξ n 0]) ^ 2 ∂P n) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ interpolatedWalk (r n) (ξ n · ω)) atTop
      (fun ω ↦ σ • W ω + b • ContinuousMap.coeNNRealReal) P P' := by
  have hWi t : Integrable (fun ω ↦ σ * W ω t) P' := (hW.integrable_eval t).const_mul σ
  refine tendstoInDistribution_interpolatedWalk_of_lindeberg (m := b • ContinuousMap.coeNNRealReal)
    (v := fun t ↦ t * σ ^ 2) ?_ (fun t ↦ ?_) (fun s t hst ↦ ?_) hr hindep
    (fun n k ↦ (hident n k).memLp_iff.2 (h2 n)) ?_ (fun t ↦ ?_) fun t ε hε ↦ ?_
  · exact isGaussianProcess_add_const (hW.isGaussianProcess.smul fun _ ↦ σ) fun t ↦ b * t
  · have h1 : P'[fun ω ↦ W ω t] = 0 := hW.integral_eval t
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [integral_add (hWi t) (integrable_const _), integral_const_mul, h1]
    simp
  · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [covariance_add_const_left (hWi s), covariance_add_const_right (hWi t),
      covariance_const_mul_left, covariance_const_mul_right, hW.covariance_fun_eval,
      min_eq_left hst]
    ring
  · simp_rw [(hident _ _).integral_eq]
    refine (hmean.smul_const ContinuousMap.coeNNRealReal).congr fun n ↦ ?_
    ext t
    rw [interpolatedWalk_const]
    simp only [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.coeNNRealReal_apply]
    ring
  · simp_rw [(hident _ _).variance_eq]
    exact tendsto_sum_range_floor_mul hr t hvar
  · simp_rw [fun n k ↦ (hident n k).setIntegral_sq_sub_integral_eq ε]
    simpa using tendsto_sum_range_floor_mul hr t (hlind ε hε)

/-- **Donsker's theorem** (Donsker 1951). Let `X 0, X 1, …` be independent and identically
distributed, square integrable, with mean `μ` and standard deviation `σ`. Then the walks with the
steps `(X k - μ) / √n` and `n` steps per unit of time, linearly interpolated, converge in
distribution to `σ` times a Brownian motion, in the space of continuous paths with uniform
convergence on compact time intervals. Donsker's paper is about paths on `[0, 1]`; here time runs
through `[0, ∞)`. -/
theorem tendstoInDistribution_interpolatedWalk_inv_sqrt_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {W : Ω' → C(ℝ≥0, ℝ)}
    (hW : IsPreBrownianReal (fun t ω ↦ W ω t) P') (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ interpolatedWalk n fun k ↦ (√n)⁻¹ * (X k ω - P[X 0])) atTop
      (fun ω ↦ √Var[X 0; P] • W ω) (fun _ ↦ P) P' := by
  have h0 (n : ℕ) : P[fun ω ↦ (√n)⁻¹ * (X 0 ω - P[X 0])] = 0 := by
    rw [integral_const_mul, integral_sub (hX.integrable one_le_two) (integrable_const _)]
    simp
  have h1 (n : ℕ) (hn : 0 < n) : (n : ℝ) * ((√n)⁻¹) ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt n.cast_nonneg, mul_inv_cancel₀ (by exact_mod_cast hn.ne')]
  have h3 := tendstoInDistribution_interpolatedWalk_of_identDistrib (Ω := fun _ ↦ Ω)
    (P := fun _ ↦ P) (ξ := fun n k ω ↦ (√n)⁻¹ * (X k ω - P[X 0])) (r := fun n ↦ n) (b := 0)
    (σ := √Var[X 0; P]) hW tendsto_natCast_atTop_atTop
    (fun n ↦ hindep.comp (fun _ x ↦ (√n)⁻¹ * (x - ∫ ω, X 0 ω ∂P)) fun _ ↦ by fun_prop)
    (fun n k ↦ (hident k).comp (u := fun x ↦ (√n)⁻¹ * (x - ∫ ω, X 0 ω ∂P)) (by fun_prop))
    (fun n ↦ (hX.sub (memLp_const _)).const_mul _) ?_ ?_ fun ε hε ↦ ?_
  · simpa using h3
  · simp_rw [h0]
    simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [variance_const_mul, variance_sub_const hX.aestronglyMeasurable, ← mul_assoc,
      NNReal.coe_natCast, h1 n hn, one_mul, Real.sq_sqrt (variance_nonneg _ _)]
  · simp_rw [h0, sub_zero]
    let S (n : ℕ) : Set ℝ := {x | ε * √n < |x - P[X 0]|}
    have hS n : MeasurableSet (S n) := measurableSet_lt measurable_const (by fun_prop)
    have h4 : Tendsto (fun n ↦ ∫ x in S n, (x - P[X 0]) ^ 2 ∂P.map (X 0)) atTop (𝓝 0) := by
      have h5 : ⋂ n, S n = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
        obtain ⟨n, hn⟩ := (((Real.tendsto_sqrt_atTop.comp
          tendsto_natCast_atTop_atTop).const_mul_atTop hε).eventually_ge_atTop |x - P[X 0]|).exists
        exact hn.not_gt (Set.mem_iInter.1 hx n)
      have h6 := tendsto_setIntegral_of_antitone (μ := P.map (X 0))
        (f := fun x ↦ (x - P[X 0]) ^ 2) hS (fun i j hij x hx ↦ ?_) ⟨0, ?_⟩
      · rwa [h5, setIntegral_empty] at h6
      · refine lt_of_le_of_lt ?_ (show ε * √j < |x - P[X 0]| from hx)
        gcongr
      · refine Integrable.integrableOn ?_
        rw [integrable_map_measure (by fun_prop) hX.aestronglyMeasurable.aemeasurable]
        exact (hX.sub (memLp_const _)).integrable_sq
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h7 : 0 < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have h8 : {ω | ε < |(√n)⁻¹ * (X 0 ω - P[X 0])|} = X 0 ⁻¹' S n := by
      ext ω
      simp only [S, Set.mem_ofPred_eq, Set.mem_preimage]
      rw [abs_mul, abs_of_pos (inv_pos.2 h7), lt_inv_mul_iff₀ h7, mul_comm]
    rw [h8, setIntegral_map (hS n) (by fun_prop) hX.aestronglyMeasurable.aemeasurable]
    simp_rw [mul_pow]
    rw [integral_const_mul, ← mul_assoc, NNReal.coe_natCast, h1 n hn, one_mul]

/-- **Donsker's invariance principle on `[0, 1]`.** For each `n` let `ξ n 0, …, ξ n (n - 1)` be
independent steps, measurable up to null sets, with mean `0` and variance `1`, on a probability
space which may change with `n`, and let their squares be uniformly integrable: for each `ε > 0`
there is one level `C` with `E[ξ²; |ξ| > C] ≤ ε` for all these steps. Then the walks of `n` steps,
divided by `√n` and linearly interpolated, converge in distribution in the space of continuous
functions on `[0, 1]` to a Brownian motion.

The steps in a row need not have the same law. If they do, uniform integrability is a condition on
the first step of each row only. -/
theorem tendstoInDistribution_interpolatedWalk_unitInterval {W : Ω' → C(ℝ≥0, ℝ)}
    (hW : IsPreBrownianReal (fun t ω ↦ W ω t) P')
    (hindep : ∀ n, iIndepFun (fun k : Fin n ↦ ξ n k) (P n))
    (hX : ∀ n, ∀ k < n, AEMeasurable (ξ n k) (P n)) (h0 : ∀ n, ∀ k < n, (P n)[ξ n k] = 0)
    (h1 : ∀ n, ∀ k < n, Var[ξ n k; P n] = 1)
    (hui : ∀ ε > 0, ∃ C : ℝ, ∀ n, ∀ k < n, ∫ ω in {ω | C < |ξ n k ω|}, ξ n k ω ^ 2 ∂P n ≤ ε) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (interpolatedWalk n fun k ↦ (√n)⁻¹ * ξ n k ω).comp
        ⟨unitInterval.toNNReal, unitInterval.toNNReal_continuous⟩) atTop
      (fun ω ↦ (W ω).comp ⟨unitInterval.toNNReal, unitInterval.toNNReal_continuous⟩) P P' := by
  -- a variable with infinite second moment has variance zero by convention
  have h2 n k (hk : k < n) : MemLp (ξ n k) 2 (P n) := by
    rw [← evariance_lt_top_iff_memLp (hX n k hk).aestronglyMeasurable, lt_top_iff_ne_top]
    intro h
    have h3 := h1 n k hk
    rw [variance, h, ENNReal.toReal_top] at h3
    exact zero_ne_one h3
  -- continue each row by steps equal to zero; the limit is the Brownian motion stopped at time one
  let ζ : ∀ n, ℕ → Ω n → ℝ := fun n k ω ↦ if k < n then (√n)⁻¹ * ξ n k ω else 0
  let Z : Ω' → C(ℝ≥0, ℝ) := fun ω ↦ (W ω).comp ⟨fun t ↦ min t 1, by fun_prop⟩
  have hζ1 {n k : ℕ} (hk : k < n) : ζ n k = fun ω ↦ (√n)⁻¹ * ξ n k ω := by simp [ζ, hk]
  have hζ0 {n k : ℕ} (hk : ¬ k < n) : ζ n k = fun _ ↦ 0 := by simp [ζ, hk]
  have hn2 {n : ℕ} (hn : 0 < n) : ((√n)⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt n.cast_nonneg]
  have hmean n k : (P n)[ζ n k] = 0 := by
    by_cases hk : k < n
    · rw [hζ1 hk, integral_const_mul, h0 n k hk, mul_zero]
    · rw [hζ0 hk, integral_zero]
  have hvar n k : Var[ζ n k; P n] = if k < n then (n : ℝ)⁻¹ else 0 := by
    split_ifs with hk
    · rw [hζ1 hk, variance_const_mul, h1 n k hk, hn2 (by lia), mul_one]
    · rw [hζ0 hk]
      exact variance_zero _
  have hindep' n : iIndepFun (ζ n) (P n) := by
    refine iIndepFun_ite_const (f := fun k ω ↦ (√n)⁻¹ * ξ n k ω) (· < n) (fun _ ↦ 0) ?_
    exact ((hindep n).precomp (g := fun k : {k // k < n} ↦ ⟨k.1, k.2⟩)
      fun i j hij ↦ Subtype.ext (Fin.mk.inj hij)).comp (fun _ x ↦ (√n)⁻¹ * x) fun _ ↦ by fun_prop
  have h3 : TendstoInDistribution (fun (n : ℕ) ω ↦ interpolatedWalk n (ζ n · ω)) atTop Z P P' := by
    refine tendstoInDistribution_interpolatedWalk_of_lindeberg (r := fun n ↦ n) (m := 0)
      (v := fun t ↦ min t 1) (hW.isGaussianProcess.comp_right fun t ↦ min t 1)
      (fun t ↦ hW.integral_eval _) (fun s t hst ↦ ?_) tendsto_natCast_atTop_atTop hindep'
      (fun n k ↦ ?_) ?_ (fun t ↦ ?_) fun t ε hε ↦ ?_
    · refine (hW.covariance_fun_eval _ _).trans ?_
      change ((min (min s 1) (min t 1) : ℝ≥0) : ℝ) = min (s : ℝ) 1
      rw [min_eq_left (min_le_min_right 1 hst), NNReal.coe_min, NNReal.coe_one]
    · by_cases hk : k < n
      · rw [hζ1 hk]
        exact (h2 n k hk).const_mul _
      · rw [hζ0 hk]
        exact memLp_const 0
    · simp_rw [hmean]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      ext t
      simp [interpolatedWalk_const]
    · have h4 : Tendsto (fun n : ℕ ↦ min ((⌊(t : ℝ) * n⌋₊ : ℝ) / n) 1) atTop
          (𝓝 (min t 1 : ℝ≥0)) := by
        rw [NNReal.coe_min, NNReal.coe_one]
        exact ((tendsto_nat_floor_mul_div_atTop t.2).comp tendsto_natCast_atTop_atTop).min
          tendsto_const_nhds
      refine h4.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have h5 : ⌊(t : ℝ) * n⌋₊ = ⌊(n : ℝ≥0) * t⌋₊ := by
        rw [mul_comm, ← NNReal.coe_natCast, ← NNReal.coe_mul]
        rfl
      have h6 : (Finset.range ⌊(n : ℝ≥0) * t⌋₊).filter (· < n)
          = Finset.range (min ⌊(n : ℝ≥0) * t⌋₊ n) := by
        ext k
        simp
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      simp_rw [hvar]
      rw [← Finset.sum_filter, h6, Finset.sum_const, Finset.card_range, nsmul_eq_mul, h5,
        Nat.cast_min, ← div_eq_mul_inv, ← min_div_div_right hn'.le, div_self hn'.ne']
    · simp_rw [hmean, sub_zero]
      have h4 n k : 0 ≤ ∫ ω in {ω | ε < |ζ n k ω|}, ζ n k ω ^ 2 ∂P n :=
        integral_nonneg fun ω ↦ sq_nonneg _
      refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun n ↦
        ha.trans_le (Finset.sum_nonneg fun k _ ↦ h4 n k), fun a ha ↦ ?_⟩
      obtain ⟨C, hC⟩ := hui (a / 2) (half_pos ha)
      filter_upwards [((Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop).const_mul_atTop hε).eventually_ge_atTop C,
        eventually_gt_atTop 0] with n hn hn0
      have hs : 0 < √n := Real.sqrt_pos.2 (by exact_mod_cast hn0)
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      have h5 k (hk : k < n) : ∫ ω in {ω | ε < |ζ n k ω|}, ζ n k ω ^ 2 ∂P n
          ≤ (n : ℝ)⁻¹ * (a / 2) := by
        have h6 : {ω | ε < |ζ n k ω|} ⊆ {ω | C < |ξ n k ω|} := fun ω hω ↦ by
          rw [Set.mem_ofPred_eq, hζ1 hk, abs_mul, abs_of_pos (inv_pos.2 hs),
            lt_inv_mul_iff₀ hs, mul_comm] at hω
          exact lt_of_le_of_lt hn hω
        have h7 : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ξ n k ω ^ 2) (P n) :=
          (h2 n k hk).integrable_sq.const_mul _
        have h8 ω : ζ n k ω ^ 2 = (n : ℝ)⁻¹ * ξ n k ω ^ 2 := by
          rw [hζ1 hk, mul_pow, hn2 hn0]
        simp_rw [h8]
        refine (setIntegral_mono_set h7.integrableOn
          (.of_forall fun ω ↦ mul_nonneg (inv_nonneg.2 hn'.le) (sq_nonneg _))
          h6.eventuallySubset).trans ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hC n k hk) (inv_nonneg.2 hn'.le)
      calc ∑ k ∈ Finset.range ⌊(n : ℝ≥0) * t⌋₊, ∫ ω in {ω | ε < |ζ n k ω|}, ζ n k ω ^ 2 ∂P n
          = ∑ k ∈ Finset.range ⌊(n : ℝ≥0) * t⌋₊ with k < n,
            ∫ ω in {ω | ε < |ζ n k ω|}, ζ n k ω ^ 2 ∂P n := by
            refine (Finset.sum_filter_of_ne fun k _ hk ↦ ?_).symm
            by_contra hkn
            exact hk (by simp [hζ0 hkn])
        _ ≤ ∑ k ∈ Finset.range n, ∫ ω in {ω | ε < |ζ n k ω|}, ζ n k ω ^ 2 ∂P n :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ Finset.mem_range.2 (Finset.mem_filter.1 hk).2) fun k _ _ ↦ h4 n k
        _ ≤ ∑ _k ∈ Finset.range n, (n : ℝ)⁻¹ * (a / 2) :=
            Finset.sum_le_sum fun k hk ↦ h5 k (Finset.mem_range.1 hk)
        _ = a / 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel_left₀ hn'.ne']
        _ < a := half_lt_self ha
  have h4 := h3.continuous_comp
    (ContinuousMap.continuous_precomp ⟨unitInterval.toNNReal, unitInterval.toNNReal_continuous⟩)
  have hI (t : unitInterval) : unitInterval.toNNReal t ≤ 1 := t.2.2
  refine h4.congr (fun n ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ ?_)
  · ext t
    have h5 : (n : ℝ≥0) * unitInterval.toNNReal t ≤ n := mul_le_of_le_one_right' (hI t)
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Function.comp_apply]
    rw [interpolatedWalk_apply_eq_sum _ h5, interpolatedWalk_apply_eq_sum _ h5]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hζ1 (Finset.mem_range.1 hk)]
  · ext t
    simp [Z, hI t]

/-- **Donsker's invariance principle on `[0, 1]`, on one probability space.** The rows
`ξ n 0, …, ξ n (n - 1)` of independent steps with mean `0` and variance `1` live on one space, and
the family of all their squares is uniformly integrable in Mathlib's sense. The conclusion is that
of `tendstoInDistribution_interpolatedWalk_unitInterval`. -/
theorem tendstoInDistribution_interpolatedWalk_unitInterval_of_uniformIntegrable {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → ℕ → Ω → ℝ}
    {W : Ω' → C(ℝ≥0, ℝ)} (hW : IsPreBrownianReal (fun t ω ↦ W ω t) P')
    (hindep : ∀ n, iIndepFun (fun k : Fin n ↦ ξ n k) P)
    (hX : ∀ n, ∀ k < n, AEMeasurable (ξ n k) P) (h0 : ∀ n, ∀ k < n, P[ξ n k] = 0)
    (h1 : ∀ n, ∀ k < n, Var[ξ n k; P] = 1)
    (hui : UniformIntegrable (fun (p : {p : ℕ × ℕ // p.2 < p.1}) ω ↦ ξ p.1.1 p.1.2 ω ^ 2) 1 P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (interpolatedWalk n fun k ↦ (√n)⁻¹ * ξ n k ω).comp
        ⟨unitInterval.toNNReal, unitInterval.toNNReal_continuous⟩) atTop
      (fun ω ↦ (W ω).comp ⟨unitInterval.toNNReal, unitInterval.toNNReal_continuous⟩)
      (fun _ ↦ P) P' :=
  tendstoInDistribution_interpolatedWalk_unitInterval hW hindep hX h0 h1 fun _ hε ↦
    (exists_setIntegral_sq_le_of_uniformIntegrable hui hε).imp fun _ hC n k hk ↦ hC ⟨(n, k), hk⟩

end Main

/-! ### Steps with values in a space of vectors -/

section Vector

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {J : Type*} [Fintype J] {ξ : ∀ n, ℕ → Ω n → J → ℝ} {r : ℕ → ℝ≥0}

/-- **Donsker's invariance principle for vectors, under the Lindeberg condition.** For each `n` let
`ξ n 0, ξ n 1, …` be independent random vectors with finitely many square-integrable components. The
components of one step may depend on each other. Let the walk with these steps make `r n` steps per
unit of time, with `r n → ∞`, and interpolate it linearly. Suppose that the walks of the means
converge to a continuous path `m`, uniformly on compact time intervals; that for each pair `i, j` of
components the sum of the covariances of the steps up to each time `t` converges to `v i j t`; and
that each component satisfies the condition of Lindeberg. Then the walks converge in distribution,
in the space of continuous paths, to each continuous Gaussian process `Z` with mean `m` and
covariances `v i j (min s t)`. As for real steps, the theorem does not construct `Z`. -/
theorem tendstoInDistribution_interpolatedWalk_pi_of_lindeberg {Z : Ω' → C(ℝ≥0, J → ℝ)}
    {m : C(ℝ≥0, J → ℝ)} {v : J → J → ℝ≥0 → ℝ} (hZ : IsGaussianProcess (fun t ω ↦ Z ω t) P')
    (hm : ∀ j t, P'[fun ω ↦ Z ω t j] = m t j)
    (hcov : ∀ i j s t, s ≤ t → cov[fun ω ↦ Z ω s i, fun ω ↦ Z ω t j; P'] = v i j s)
    (hr : Tendsto r atTop atTop) (hindep : ∀ n, iIndepFun (ξ n) (P n))
    (h2 : ∀ n k j, MemLp (fun ω ↦ ξ n k ω j) 2 (P n))
    (hmean : Tendsto (fun n ↦ interpolatedWalk (r n) fun k j ↦ (P n)[fun ω ↦ ξ n k ω j]) atTop
      (𝓝 m))
    (hvar : ∀ i j t, Tendsto (fun n ↦ ∑ k ∈ Finset.range ⌊r n * t⌋₊,
      cov[fun ω ↦ ξ n k ω i, fun ω ↦ ξ n k ω j; P n]) atTop (𝓝 (v i j t)))
    (hlind : ∀ j t, ∀ ε > 0, Tendsto (fun n ↦ ∑ k ∈ Finset.range ⌊r n * t⌋₊,
      ∫ ω in {ω | ε < |ξ n k ω j - (P n)[fun ω ↦ ξ n k ω j]|},
        (ξ n k ω j - (P n)[fun ω ↦ ξ n k ω j]) ^ 2 ∂P n) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ interpolatedWalk (r n) (ξ n · ω)) atTop Z P P' := by
  let π (j : J) : (J → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hπ (x : ℕ → J → ℝ) (n : ℕ) (t : ℝ≥0) (j : J) :
      interpolatedWalk (r n) x t j = interpolatedWalk (r n) (fun k ↦ x k j) t :=
    (π j).map_interpolatedWalk (r n) x t
  have hlin (L : (J → ℝ) →L[ℝ] ℝ) : IsGaussianProcess (fun t ω ↦ L (Z ω t)) P' :=
    hZ.comp_left fun _ ↦ L
  have hZ' : IsGaussianProcess (fun (p : J × ℝ≥0) ω ↦ Z ω p.2 p.1) P' :=
    hZ.of_isGaussianProcess fun p ↦ ⟨{p.2}, (π p.1).comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ({p.2} : Finset ℝ≥0) ↦ J → ℝ) ⟨p.2, by simp⟩), fun ω ↦ rfl⟩
  have hZ2 j t : MemLp (fun ω ↦ Z ω t j) 2 P' := (hZ'.hasGaussianLaw_eval (j, t)).memLp_two
  have hZi j t : Integrable (fun ω ↦ Z ω t j) P' := (hZ2 j t).integrable one_le_two
  have h1 n k j : Integrable (fun ω ↦ ξ n k ω j) (P n) := (h2 n k j).integrable one_le_two
  have hW n : AEMeasurable (fun ω ↦ interpolatedWalk (r n) (ξ n · ω)) (P n) :=
    aemeasurable_interpolatedWalk _ fun k ↦ aemeasurable_pi_iff.2 fun j ↦ (h2 n k j).aemeasurable
  have hZm : AEMeasurable Z P' := aemeasurable_continuousMap_iff.2 fun t ↦
    aemeasurable_pi_iff.2 fun j ↦ (hZ2 j t).aemeasurable
  -- the covariances of the limit are continuous in time, as differences of variances
  have hv i j : Continuous (v i j) := by
    have h3 : Continuous fun t ↦ Var[fun ω ↦ Z ω t i + Z ω t j; P'] :=
      continuous_variance_of_isGaussianProcess (hlin (π i + π j)) (.of_forall fun ω ↦ by fun_prop)
    have h4 : Continuous fun t ↦ Var[fun ω ↦ Z ω t i - Z ω t j; P'] :=
      continuous_variance_of_isGaussianProcess (hlin (π i - π j)) (.of_forall fun ω ↦ by fun_prop)
    refine ((h3.sub h4).div_const 4).congr fun t ↦ ?_
    rw [Pi.sub_apply, variance_fun_add (hZ2 i t) (hZ2 j t), variance_fun_sub (hZ2 i t) (hZ2 j t),
      hcov i j t t le_rfl]
    ring
  refine (tendstoInDistribution_continuousMap_iff hW hZm).2 ⟨fun I ↦ ?_, fun T ε hε η hη ↦ ?_⟩
  · -- the values at finitely many times: subtract the means and use the Cramér–Wold device
    refine ((tendstoInDistribution_pi_iff_forall_sum
      (X := fun n ω (p : I × J) ↦ interpolatedWalk (r n) (ξ n · ω) p.1 p.2)
      (Z := fun ω (p : I × J) ↦ Z ω p.1 p.2) (fun n ↦ aemeasurable_pi_iff.2 fun p ↦
        aemeasurable_pi_iff.1 (aemeasurable_continuousMap_iff.1 (hW n) p.1) p.2)
      (aemeasurable_pi_iff.2 fun p ↦ (hZ2 p.2 p.1).aemeasurable)).2 fun a ↦ ?_).continuous_comp
        (g := fun z (t : I) j ↦ z (t, j)) (by fun_prop)
    have hindep' n : iIndepFun (fun k ω j ↦ ξ n k ω j - (P n)[fun ω ↦ ξ n k ω j]) (P n) :=
      (hindep n).comp (fun (k : ℕ) (y : J → ℝ) j ↦ y j - ∫ ω, ξ n k ω j ∂P n) fun k ↦ by fun_prop
    have h3 := tendstoInDistribution_sum_mul_interpolatedWalk
      (x := fun j n k ω ↦ ξ n k ω j - (P n)[fun ω ↦ ξ n k ω j])
      (G := fun j t ω ↦ Z ω t j - m t j) (v := v) (P' := P') hr hindep'
      (fun j n k ↦ (h2 n k j).sub (memLp_const _))
      (fun j n k ↦ by rw [integral_sub (h1 n k j) (integrable_const _)]; simp) ?_
      (fun j t ↦ by rw [integral_sub (hZi j t) (integrable_const _), hm]; simp) hv
      (fun i j s t hst ↦ by rw [covariance_sub_const_left (hZi i s),
        covariance_sub_const_right (hZi j t), hcov i j s t hst])
      (fun i j t ↦ ?_) hlind a (fun p : I × J ↦ p.2) fun p ↦ p.1
    · have h4 : Tendsto (fun n ↦ ∑ p : I × J, a p *
          (interpolatedWalk (r n) fun k j ↦ (P n)[fun ω ↦ ξ n k ω j] : C(ℝ≥0, J → ℝ)) p.1 p.2) atTop
          (𝓝 (∑ p : I × J, a p * m p.1 p.2)) :=
        tendsto_finsetSum _ fun p _ ↦ ((((continuous_apply p.2).comp
          (continuous_eval_const (p.1 : ℝ≥0))).tendsto m).comp hmean).const_mul _
      refine (tendstoInDistribution_add_const_of_tendsto h3 h4).congr
        (fun n ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ ?_)
      · simp only [hπ]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← mul_add, ← ContinuousMap.add_apply, ← interpolatedWalk_add]
        simp only [sub_add_cancel]
      · simp only
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
    · have h4 := isGaussianProcess_add_const hZ' fun p ↦ -m p.2 p.1
      simp only [← sub_eq_add_neg] at h4
      exact h4
    · simp_rw [covariance_sub_const_left (h1 _ _ _), covariance_sub_const_right (h1 _ _ _)]
      exact hvar i j t
  · -- a path oscillates only if one of its components does
    let c (j : J) : C(J → ℝ, ℝ) := ⟨fun z ↦ z j, continuous_apply j⟩
    have h3 (j : J) : TendstoInDistribution
        (fun n ω ↦ interpolatedWalk (r n) fun k ↦ ξ n k ω j) atTop (fun ω ↦ (c j).comp (Z ω))
        P P' := by
      refine tendstoInDistribution_interpolatedWalk_of_lindeberg (m := (c j).comp m) (v := v j j)
        (hlin (π j)) (hm j) (hcov j j) hr
        (fun n ↦ (hindep n).comp (fun _ y ↦ y j) fun _ ↦ by fun_prop) (fun n k ↦ h2 n k j) ?_
        (fun t ↦ ?_) (hlind j)
      · refine (((c j).continuous_postcomp.tendsto m).comp hmean).congr fun n ↦ ?_
        ext t
        exact hπ _ n t j
      · simp_rw [← covariance_self (h2 _ _ j).aemeasurable]
        exact hvar j j t
    obtain ⟨η', hη', hsum⟩ := ENNReal.exists_pos_sum_of_countable' hη.ne' J
    have h4 (j : J) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
        P n {ω | (interpolatedWalk (r n) fun k ↦ ξ n k ω j) ∈ oscillationSet ℝ T δ ε} ≤ η' j := by
      obtain ⟨δ, hδ, h5⟩ := ((tendstoInDistribution_continuousMap_iff (h3 j).forall_aemeasurable
        (h3 j).aemeasurable_limit).1 (h3 j)).2 T ε hε (η' j) (hη' j)
      filter_upwards [Ioc_mem_nhdsGT hδ] with δ' hδ'
      filter_upwards [h5] with n hn
      refine (measure_mono fun ω hω ↦ ?_).trans hn
      obtain ⟨s, hs, t, ht, h6, h7⟩ := hω
      exact ⟨s, hs, t, ht, h6.trans hδ'.2, h7⟩
    obtain ⟨δ, h5, hδ⟩ := ((eventually_all.2 h4).and self_mem_nhdsWithin).exists
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [eventually_all.2 h5] with n hn
    calc P n {ω | interpolatedWalk (r n) (ξ n · ω) ∈ oscillationSet (J → ℝ) T δ ε}
        ≤ P n (⋃ j, {ω | (interpolatedWalk (r n) fun k ↦ ξ n k ω j) ∈ oscillationSet ℝ T δ ε}) := by
          refine measure_mono fun ω hω ↦ ?_
          obtain ⟨s, hs, t, ht, h6, h7⟩ := hω
          by_contra h8
          simp only [Set.mem_iUnion, not_exists] at h8
          refine h7.not_gt ((dist_pi_lt_iff hε).2 fun j ↦ lt_of_not_ge fun h9 ↦
            h8 j ⟨s, hs, t, ht, h6, ?_⟩)
          rwa [← hπ _ n s j, ← hπ _ n t j]
      _ ≤ ∑ j, P n {ω | (interpolatedWalk (r n) fun k ↦ ξ n k ω j) ∈ oscillationSet ℝ T δ ε} :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ j, η' j := Finset.sum_le_sum fun j _ ↦ hn j
      _ ≤ η := by
          rw [← tsum_fintype (L := .unconditional J)]
          exact hsum.le

/-- **Donsker's invariance principle for rows of identically distributed vectors.** For each `n` let
the steps `ξ n 0, ξ n 1, …` be independent and identically distributed random vectors with finitely
many square-integrable components. Let the walk with these steps make `r n` steps per unit of time,
with `r n → ∞`, and interpolate it linearly. Suppose that, per unit of time, the means of the
components converge to `b`, the covariance matrix converges to `A * Aᵀ`, and in each component the
contribution of the steps larger than `ε` to the variance converges to zero, for each `ε > 0`. Then
the walks converge in distribution, in the space of continuous paths, to `A W t + t b` with a vector
`W` of independent Brownian motions. -/
theorem tendstoInDistribution_interpolatedWalk_pi_of_identDistrib {K : Type*} [Fintype K]
    {W : Ω' → C(ℝ≥0, K → ℝ)} (hW : ∀ k, IsPreBrownianReal (fun t ω ↦ W ω t k) P')
    (hWi : iIndepFun (fun k ω t ↦ W ω t k) P') {A : Matrix J K ℝ} {b : J → ℝ}
    (hr : Tendsto r atTop atTop) (hindep : ∀ n, iIndepFun (ξ n) (P n))
    (hident : ∀ n k, IdentDistrib (ξ n k) (ξ n 0) (P n) (P n))
    (h2 : ∀ n j, MemLp (fun ω ↦ ξ n 0 ω j) 2 (P n))
    (hmean : ∀ j, Tendsto (fun n ↦ (r n : ℝ) * (P n)[fun ω ↦ ξ n 0 ω j]) atTop (𝓝 (b j)))
    (hvar : ∀ i j, Tendsto (fun n ↦ (r n : ℝ) * cov[fun ω ↦ ξ n 0 ω i, fun ω ↦ ξ n 0 ω j; P n])
      atTop (𝓝 ((A * A.transpose) i j)))
    (hlind : ∀ j, ∀ ε > 0, Tendsto (fun n ↦ (r n : ℝ) *
      ∫ ω in {ω | ε < |ξ n 0 ω j - (P n)[fun ω ↦ ξ n 0 ω j]|},
        (ξ n 0 ω j - (P n)[fun ω ↦ ξ n 0 ω j]) ^ 2 ∂P n) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ interpolatedWalk (r n) (ξ n · ω)) atTop
      (fun ω ↦ ⟨fun t ↦ A.mulVec (W ω t) + (t : ℝ) • b,
        (continuous_const.matrix_mulVec (W ω).continuous).add (by fun_prop)⟩) P P' := by
  have hcomp n k j : IdentDistrib (fun ω ↦ ξ n k ω j) (fun ω ↦ ξ n 0 ω j) (P n) (P n) :=
    (hident n k).comp (measurable_pi_apply j)
  have h2' n k j : MemLp (fun ω ↦ ξ n k ω j) 2 (P n) := (hcomp n k j).memLp_iff.2 (h2 n j)
  have hcov n k i j : cov[fun ω ↦ ξ n k ω i, fun ω ↦ ξ n k ω j; P n]
      = cov[fun ω ↦ ξ n 0 ω i, fun ω ↦ ξ n 0 ω j; P n] := by
    have h3 l := covariance_map_fun (μ := P n) (Z := ξ n l) (X := fun y : J → ℝ ↦ y i)
      (Y := fun y ↦ y j) (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable (hident n l).aemeasurable_fst
    rw [← h3 k, (hident n k).map_eq, h3 0]
  have hW2 k t : MemLp (fun ω ↦ W ω t k) 2 P' :=
    ((hW k).isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hWt k t : Integrable (fun ω ↦ W ω t k) P' := (hW2 k t).integrable one_le_two
  have hAW j t : MemLp (fun ω ↦ ∑ k, A j k * W ω t k) 2 P' :=
    memLp_finsetSum _ fun k _ ↦ (hW2 k t).const_mul _
  refine tendstoInDistribution_interpolatedWalk_pi_of_lindeberg
    (m := ⟨fun t ↦ (t : ℝ) • b, by fun_prop⟩) (v := fun i j t ↦ t * (A * A.transpose) i j)
    ?_ (fun j t ↦ ?_) (fun i j s t hst ↦ ?_) hr hindep h2' ?_ (fun i j t ↦ ?_) fun j t ε hε ↦ ?_
  · exact isGaussianProcess_add_const ((isGaussianProcess_pi_of_iIndepFun
      (fun k ↦ (hW k).isGaussianProcess) hWi).comp_left
        fun _ ↦ LinearMap.toContinuousLinearMap A.mulVecLin) fun t ↦ (t : ℝ) • b
  · simp only [ContinuousMap.coe_mk, Pi.add_apply, Matrix.mulVec, dotProduct]
    rw [integral_add ((hAW j t).integrable one_le_two) (integrable_const _),
      integral_finsetSum _ fun k _ ↦ (hWt k t).const_mul _]
    simp_rw [integral_const_mul, (hW _).integral_eval t]
    simp
  · simp only [ContinuousMap.coe_mk, Pi.add_apply, Matrix.mulVec, dotProduct]
    rw [covariance_add_const_left ((hAW i s).integrable one_le_two),
      covariance_add_const_right ((hAW j t).integrable one_le_two),
      covariance_fun_sum_fun_sum (fun k ↦ (hW2 k s).const_mul _) fun k ↦ (hW2 k t).const_mul _,
      Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun l _ hl ↦ ?_]
    · rw [covariance_const_mul_left, covariance_const_mul_right, (hW k).covariance_fun_eval,
        min_eq_left hst, Matrix.transpose_apply]
      ring
    · have h3 : IndepFun (fun ω ↦ W ω s k) (fun ω ↦ W ω t l) P' :=
        (hWi.indepFun hl.symm).comp (measurable_pi_apply s) (measurable_pi_apply t)
      rw [covariance_const_mul_left, covariance_const_mul_right,
        h3.covariance_eq_zero (hW2 k s) (hW2 l t), mul_zero, mul_zero]
  · simp_rw [(hcomp _ _ _).integral_eq]
    have h3 : Continuous fun y : J → ℝ ↦ (⟨fun t ↦ (t : ℝ) • y, by fun_prop⟩ : C(ℝ≥0, J → ℝ)) :=
      ContinuousMap.continuous_of_continuous_uncurry _
        (by fun_prop : Continuous fun p : (J → ℝ) × ℝ≥0 ↦ (p.2 : ℝ) • p.1)
    refine ((h3.tendsto b).comp (tendsto_pi_nhds.2 hmean)).congr fun n ↦ ?_
    ext t j
    rw [interpolatedWalk_const]
    simp only [Function.comp_apply, ContinuousMap.coe_mk, Pi.smul_apply, smul_eq_mul]
    ring
  · simp_rw [hcov]
    exact tendsto_sum_range_floor_mul hr t (hvar i j)
  · simp_rw [fun n k ↦ (hcomp n k j).setIntegral_sq_sub_integral_eq ε]
    simpa using tendsto_sum_range_floor_mul hr t (hlind j ε hε)

end Vector

end MathFinLib
