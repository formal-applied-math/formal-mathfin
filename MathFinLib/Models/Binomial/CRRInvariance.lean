/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.Binomial.BarrierMarket
public import MathFinLib.Models.Binomial.BinomialLimit
public import MathFinLib.Models.Binomial.CorrelatedTree
public import MathFinLib.Models.BlackScholes.BarrierClaimPrice
public import MathFinLib.Probability.Brownian.Donsker
import MathFinLib.Models.Binomial.DriftLimit
import MathFinLib.Probability.Analysis.IdentDistribSum
import MathFinLib.Probability.Laws.LindebergCLT
import BrownianMotion.Gaussian.BrownianMotion

/-!
# The path of the binomial tree converges to geometric Brownian motion

The Cox–Ross–Rubinstein tree with `n` steps over `[0, T]` multiplies the spot at each step by
`exp(± σ √(T / n))`. Under the risk-neutral probabilities the path of the log-spot, linearly
interpolated between the steps, converges in distribution to `σ W t + (r - σ² / 2) t` with a
Brownian motion `W`. This is Donsker's invariance principle for rows of steps: the law of a step
changes with `n`, and its mean is of the order `1 / n`. The law of the path at the single time `T`
is the subject of `crr_tendsto_gaussian_inDistribution` in `Models/Binomial/CRRCharFun.lean`, which
is proved by characteristic functions.

So the law of a continuous functional of the path converges (`TendstoInDistribution.continuous_comp`).
The touch of a barrier is not continuous in the path and needs an argument of its own. It is given
here for the price of one claim, the one-touch, which pays one unit at `T` if the spot has reached
the barrier `H`. In the tree the barrier is watched at the
dates of the tree, by the contract `upAndIn`; in the Black–Scholes market it is watched at all
times, by a `BarrierClaim`. The market prices of the first converge to the market price of the
second. The interest rate can be any real number: the trees need a pricing measure only for large
`n`.

The tree of two assets with correlated moves (`Models/Binomial/CorrelatedTree.lean`) is covered by
the invariance principle for steps which are vectors. The limit is a pair of geometric Brownian
motions whose Brownian motions have the correlation `ρ` of the moves in one step.

No rate of convergence is proved.

## Main definitions

* `crrLogStep σ T n k`: the log-return of the tree with `n` steps over `[0, T]` in step `k`.

## Main results

* `spotPath_crr`: the spot of the tree is the exponential of the walk of the log-returns.
* `tendstoInDistribution_crr_logSpot`: the invariance principle for the tree.
* `tendstoInDistribution_twoAsset_logSpot`: the invariance principle for the tree of two assets.
* `Contracts.Binomial.tendsto_crr_price_oneTouch`: the limit of the market prices of the one-touch
  in the trees, in closed form.
* `Contracts.Binomial.tendsto_crr_price_oneTouch_blackScholes`: this limit is the market price of
  the one-touch in the Black–Scholes market, under each of its pricing measures.

## References

* [J. C. Cox, S. A. Ross and M. Rubinstein, *Option pricing: a simplified
  approach*][CoxRossRubinstein1979]
* [M. D. Donsker, *An invariance principle for certain probability limit theorems*][Donsker1951]
* [R. Durrett, *Probability: Theory and Examples*][Durrett2019], §8.1

## Tags

Cox–Ross–Rubinstein tree, invariance principle, Black–Scholes limit, one-touch, barrier, two-asset
tree, correlated Brownian motions, MSC 60F05, MSC 60F17, MSC 91G20, MSC 91G60, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace MathFinLib

/-! ### The log-spot of the tree -/

/-- The steps of the log-spot in the tree with `n` steps over `[0, T]`: `σ √(T / n)` after the flip
`true` and `-σ √(T / n)` after the flip `false`. -/
noncomputable def crrLogStep (σ T : ℝ) (n k : ℕ) (ω : ℕ → Bool) : ℝ :=
  if ω k then σ * √(T / n) else -(σ * √(T / n))

/-- The spot of the tree is the exponential of the walk of the log-steps. -/
theorem spotPath_crr (S₀ σ T : ℝ) (n k : ℕ) (ω : ℕ → Bool) :
    spotPath S₀ (crrUp σ T n) (crrDown σ T n) k ω
      = S₀ * Real.exp (∑ j ∈ Finset.range k, crrLogStep σ T n j ω) := by
  rw [spotPath, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  cases h : ω j <;> simp [crrLogStep, crrUp, crrDown, crrStep, h]

private theorem crrLogStep_eq (σ T : ℝ) (n k : ℕ) (ω : ℕ → Bool) :
    crrLogStep σ T n k ω = σ * √(T / n) * (2 * (if ω k then (1 : ℝ) else 0) - 1) := by
  cases h : ω k <;> simp [crrLogStep, h]
  ring

private theorem integral_crrLogStep {q : ℝ≥0} (hq : q ≤ 1) (σ T : ℝ) (n k : ℕ) :
    ∫ ω, crrLogStep σ T n k ω ∂coinFlipMeasure q hq = σ * √(T / n) * (2 * q - 1) := by
  have h1 : Integrable (fun ω : ℕ → Bool ↦ if ω k then (1 : ℝ) else 0) (coinFlipMeasure q hq) := by
    refine .of_bound (C := 1) (Measurable.aestronglyMeasurable
      ((measurable_of_countable fun b : Bool ↦ if b then (1 : ℝ) else 0).comp
        (measurable_pi_apply k))) (.of_forall fun ω ↦ ?_)
    split_ifs <;> simp
  simp_rw [crrLogStep_eq]
  rw [integral_const_mul, integral_sub (h1.const_mul 2) (integrable_const _), integral_const_mul,
    integral_flip_indicator]
  simp

/-- **The log-spot of the Cox–Ross–Rubinstein tree converges in distribution as a path.** Let
`σ, T > 0` and let the interest rate `r` be any real number. In the tree with `n` steps over
`[0, T]` let the flips be independent and go up with probability `q n`, which for all large `n` is
the risk-neutral probability `crrProb r σ T n`. Then the walks of the log-returns, linearly
interpolated, converge to `σ W t + (r - σ² / 2) t` in the space of continuous paths with uniform
convergence on compact time intervals. At the single time `T` this is the convergence of laws in
`crr_tendsto_gaussian_inDistribution`. -/
theorem tendstoInDistribution_crr_logSpot {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {W : Ω' → C(ℝ≥0, ℝ)}
    (hW : IsPreBrownianReal (fun t ω ↦ W ω t) P') {r σ : ℝ} {T : ℝ≥0} (hσ : 0 < σ) (hT : 0 < T)
    {q : ℕ → ℝ≥0} (hq : ∀ n, q n ≤ 1) (hqr : ∀ᶠ n in atTop, crrProb r σ T n = q n) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ interpolatedWalk (n / T) (crrLogStep σ T n · ω)) atTop
      (fun ω ↦ σ • W ω + (r - σ ^ 2 / 2) • ContinuousMap.coeNNRealReal)
      (fun n ↦ coinFlipMeasure (q n) (hq n)) P' := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hm n k : Measurable (crrLogStep σ T n k) :=
    (measurable_of_countable fun b : Bool ↦ if b then σ * √(T / n) else -(σ * √(T / n))).comp
      (measurable_pi_apply k)
  have habs n k ω : |crrLogStep σ T n k ω| = σ * √(T / n) := by
    have := mul_nonneg hσ.le (Real.sqrt_nonneg (T / n))
    unfold crrLogStep
    split_ifs
    · exact abs_of_nonneg this
    · rw [abs_neg, abs_of_nonneg this]
  have hL2 n k : MemLp (crrLogStep σ T n k) 2 (coinFlipMeasure (q n) (hq n)) :=
    .of_bound (hm n k).aestronglyMeasurable (σ * √(T / n)) (.of_forall fun ω ↦ (habs n k ω).le)
  refine tendstoInDistribution_interpolatedWalk_of_identDistrib hW ?_ (fun n ↦ ?_) (fun n k ↦ ?_)
    (fun n ↦ hL2 n 0) ?_ ?_ fun ε hε ↦ tendsto_mul_setIntegral_sq_of_abs_le
      (fun n ω ↦ (habs n 0 ω).le)
      (by simpa [crrStep] using (tendsto_sqrt_crrStep_zero T).const_mul σ) _ hε
  · exact tendsto_natCast_atTop_atTop.atTop_div_const hT
  · exact iIndepFun_infinitePi (P := fun _ ↦ coinMeasure _ _)
      (X := fun _ (b : Bool) ↦ if b then σ * √(T / n) else -(σ * √(T / n)))
      fun _ ↦ measurable_of_countable _
  · exact (identDistrib_eval_infinitePi (coinMeasure (q n) (hq n)) k 0).comp
      (u := fun b : Bool ↦ if b then σ * √(T / n) else -(σ * √(T / n))) (measurable_of_countable _)
  · refine (((crr_drift_limit_n (r := r) hσ hT').div_const (T : ℝ)).congr' ?_).trans_eq ?_
    · filter_upwards [hqr] with n hn
      rw [integral_crrLogStep, ← hn]
      push_cast
      ring
    · rw [mul_div_cancel_right₀ _ hT'.ne']
  · refine (((crr_variance_limit (r := r) hσ hT').div_const (T : ℝ)).congr' ?_).trans_eq ?_
    · filter_upwards [hqr, eventually_gt_atTop 0] with n hqn hn
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have h1 (ω : ℕ → Bool) : (crrLogStep σ T n 0 ^ 2) ω = σ ^ 2 * (T / n) := by
        rw [Pi.pow_apply, ← sq_abs, habs, mul_pow, Real.sq_sqrt (by positivity)]
      rw [variance_eq_sub (hL2 n 0), integral_crrLogStep, ← hqn]
      simp_rw [h1]
      rw [integral_const, probReal_univ, one_smul, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      push_cast
      field_simp
      ring
    · rw [mul_div_cancel_right₀ _ hT'.ne']

/-! ### Two assets with correlated moves -/

/-- The integral of a function of the first step-pair is the sum over the four cells of the
table. -/
private theorem integral_pairFlip_zero {q₁ q₂ ρ : ℝ} (h : ∀ b, 0 ≤ pairMass q₁ q₂ ρ b)
    (f : Bool × Bool → ℝ) :
    ∫ ω, f (ω 0) ∂pairFlipMeasure q₁ q₂ ρ h = ∑ b, pairMass q₁ q₂ ρ b * f b := by
  have h1 : (pairFlipMeasure q₁ q₂ ρ h).map (fun ω ↦ ω 0) = (pairPMF q₁ q₂ ρ h).toMeasure :=
    Measure.infinitePi_map_eval _ 0
  have h2 := integral_map (μ := pairFlipMeasure q₁ q₂ ρ h) (φ := fun ω : ℕ → Bool × Bool ↦ ω 0)
    (f := f) (measurable_pi_apply 0).aemeasurable (measurable_of_countable _).aestronglyMeasurable
  rw [h1] at h2
  rw [← h2, integral_fintype .of_finite]
  simp [measureReal_def, pairPMF_apply, ENNReal.toReal_ofReal (h _)]

/-- The steps of the two log-spots, of the sizes `c 0` and `c 1`, as a function of the pair of
moves. -/
private noncomputable def pairStep (c : Fin 2 → ℝ) (b : Bool × Bool) : Fin 2 → ℝ :=
  ![if b.1 then c 0 else -c 0, if b.2 then c 1 else -c 1]

private theorem abs_pairStep {c : Fin 2 → ℝ} (hc : ∀ i, 0 ≤ c i) (b : Bool × Bool) (i : Fin 2) :
    |pairStep c b i| = c i := by
  have h j (x : Bool) : |if x then c j else -c j| = c j := by
    cases x <;> simp [abs_of_nonneg (hc j)]
  fin_cases i
  exacts [h 0 b.1, h 1 b.2]

private theorem integral_pairStep {q : Fin 2 → ℝ} {ρ : ℝ} (h : ∀ b, 0 ≤ pairMass (q 0) (q 1) ρ b)
    (c : Fin 2 → ℝ) (i : Fin 2) :
    ∫ ω, pairStep c (ω 0) i ∂pairFlipMeasure (q 0) (q 1) ρ h = c i * (2 * q i - 1) := by
  rw [integral_pairFlip_zero h fun b ↦ pairStep c b i]
  fin_cases i <;> simp [pairStep, Fintype.sum_prod_type] <;> ring

/-- The covariances of the two steps: the correlation term of the table is multiplied by `4`, since
the moves are `±1` and not `0` or `1`. -/
private theorem covariance_pairStep {q : Fin 2 → ℝ} {ρ : ℝ}
    (h : ∀ b, 0 ≤ pairMass (q 0) (q 1) ρ b) (c : Fin 2 → ℝ)
    (h2 : ∀ i, MemLp (fun ω ↦ pairStep c (ω 0) i) 2 (pairFlipMeasure (q 0) (q 1) ρ h))
    (i j : Fin 2) :
    cov[fun ω ↦ pairStep c (ω 0) i, fun ω ↦ pairStep c (ω 0) j; pairFlipMeasure (q 0) (q 1) ρ h]
      = c i * c j * !![4 * (q 0 * (1 - q 0)), 4 * pairCov (q 0) (q 1) ρ;
          4 * pairCov (q 0) (q 1) ρ, 4 * (q 1 * (1 - q 1))] i j := by
  rw [covariance_eq_sub (h2 i) (h2 j), integral_pairStep, integral_pairStep]
  simp only [Pi.mul_apply]
  rw [integral_pairFlip_zero h fun b ↦ pairStep c b i * pairStep c b j]
  fin_cases i <;> fin_cases j <;> simp [pairStep, Fintype.sum_prod_type] <;> ring

/-- If both probabilities tend to one half, the covariances of the moves tend to the correlation
matrix, and `ρ` is in `[-1, 1]`. -/
private theorem tendsto_pairStep_matrix {q : ℕ → Fin 2 → ℝ} {ρ : ℝ}
    (hq : ∀ n b, 0 ≤ pairMass (q n 0) (q n 1) ρ b)
    (hhalf : ∀ i, Tendsto (fun n ↦ q n i) atTop (𝓝 (1 / 2))) :
    ρ ^ 2 ≤ 1 ∧ ∀ i j, Tendsto (fun n ↦ !![4 * (q n 0 * (1 - q n 0)), 4 * pairCov (q n 0) (q n 1) ρ;
      4 * pairCov (q n 0) (q n 1) ρ, 4 * (q n 1 * (1 - q n 1))] i j) atTop
      (𝓝 (!![1, ρ; ρ, 1] i j)) := by
  have hdiag i : Tendsto (fun n ↦ 4 * (q n i * (1 - q n i))) atTop (𝓝 1) :=
    (((hhalf i).mul ((hhalf i).const_sub 1)).const_mul 4).trans_eq (congrArg 𝓝 (by norm_num))
  have hoff : Tendsto (fun n ↦ 4 * pairCov (q n 0) (q n 1) ρ) atTop (𝓝 ρ) := by
    refine ((((((hhalf 0).mul ((hhalf 0).const_sub 1)).mul (hhalf 1)).mul
      ((hhalf 1).const_sub 1)).sqrt.const_mul ρ).const_mul 4).trans_eq (congrArg 𝓝 ?_)
    rw [show (1 / 2 * (1 - 1 / 2) * (1 / 2) * (1 - 1 / 2) : ℝ) = (1 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ring
  refine ⟨?_, fun i j ↦ ?_⟩
  · have h1 := ge_of_tendsto' (((hhalf 0).mul (hhalf 1)).add (hoff.div_const 4)) (b := 0) fun n ↦ by
      have := hq n (true, true)
      rw [pairMass_tt] at this
      linarith
    have h2 := ge_of_tendsto' (((hhalf 0).mul ((hhalf 1).const_sub 1)).sub (hoff.div_const 4))
      (b := 0) fun n ↦ by
        have := hq n (true, false)
        rw [pairMass_tf] at this
        linarith
    nlinarith
  · fin_cases i <;> fin_cases j
    exacts [hdiag 0, hoff, hoff, hdiag 1]

/-- The covariance of the log-returns in one step, times the number `n / T` of steps per unit of
time, converges to the covariance matrix of two Brownian motions with the volatilities `σ 0` and
`σ 1` and the correlation `ρ`. -/
private theorem tendsto_mul_covariance_pairStep {q : ℕ → Fin 2 → ℝ} {ρ : ℝ} {σ : Fin 2 → ℝ}
    {T : ℝ≥0} (hT : (0 : ℝ) < T) (hq : ∀ n b, 0 ≤ pairMass (q n 0) (q n 1) ρ b)
    (hhalf : ∀ i, Tendsto (fun n ↦ q n i) atTop (𝓝 (1 / 2)))
    (h2 : ∀ (n : ℕ) i, MemLp (fun ω ↦ pairStep (fun i ↦ σ i * √(T / n)) (ω 0) i) 2
      (pairFlipMeasure (q n 0) (q n 1) ρ (hq n))) (i j : Fin 2) :
    Tendsto (fun n : ℕ ↦ ((n / T : ℝ≥0) : ℝ) *
        cov[fun ω ↦ pairStep (fun i ↦ σ i * √(T / n)) (ω 0) i,
          fun ω ↦ pairStep (fun i ↦ σ i * √(T / n)) (ω 0) j;
          pairFlipMeasure (q n 0) (q n 1) ρ (hq n)]) atTop
      (𝓝 ((!![σ 0, 0; ρ * σ 1, √(1 - ρ ^ 2) * σ 1]
        * !![σ 0, 0; ρ * σ 1, √(1 - ρ ^ 2) * σ 1].transpose) i j)) := by
  obtain ⟨hρ, hV⟩ := tendsto_pairStep_matrix hq hhalf
  have hA : σ i * σ j * !![1, ρ; ρ, 1] i j = (!![σ 0, 0; ρ * σ 1, √(1 - ρ ^ 2) * σ 1]
      * !![σ 0, 0; ρ * σ 1, √(1 - ρ ^ 2) * σ 1].transpose) i j := by
    have h1 : √(1 - ρ ^ 2) * √(1 - ρ ^ 2) = 1 - ρ ^ 2 := Real.mul_self_sqrt (by linarith)
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · ring
    · linear_combination (-(σ 1) ^ 2) * h1
  rw [← hA]
  refine ((hV i j).const_mul (σ i * σ j)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [covariance_pairStep (hq n) _ (h2 n)]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : √(T / n) * √(T / n) = T / n := Real.mul_self_sqrt (by positivity)
  have h2 : (n : ℝ) / T * (T / n) = 1 := by field_simp
  push_cast
  generalize !![4 * (q n 0 * (1 - q n 0)), 4 * pairCov (q n 0) (q n 1) ρ;
    4 * pairCov (q n 0) (q n 1) ρ, 4 * (q n 1 * (1 - q n 1))] i j = v
  linear_combination (-(σ i * σ j * v)) * h2 - (n : ℝ) / T * (σ i * σ j * v) * h1

/-- **The log-spots of the tree of two correlated assets converge in distribution as a pair of
paths.** Let `T > 0`, let the volatilities `σ 0` and `σ 1` be positive and the interest rate `r` any
real number. In the tree with `n` steps over `[0, T]` let the pairs of moves be independent from
step to step, with the table `pairMass (q n 0) (q n 1) ρ` in each step, where `q n i` is for all
large `n` the risk-neutral probability `crrProb r (σ i) T n` of asset `i`. Then the pairs of the
walks of the log-returns, linearly interpolated, converge to
`(σ₀ W₀ t + (r - σ₀² / 2) t, σ₁ (ρ W₀ t + √(1 - ρ²) W₁ t) + (r - σ₁² / 2) t)` with independent
Brownian motions `W₀` and `W₁`, in the space of continuous paths. So the correlation `ρ` of the
moves in one step is the correlation of the two Brownian motions in the limit. That `ρ` is in
`[-1, 1]` follows from the assumption that the tables are nonnegative. -/
theorem tendstoInDistribution_twoAsset_logSpot {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : Ω' → C(ℝ≥0, Fin 2 → ℝ)}
    (hW : ∀ i, IsPreBrownianReal (fun t ω ↦ W ω t i) P') (hWi : iIndepFun (fun i ω t ↦ W ω t i) P')
    {r ρ : ℝ} {σ : Fin 2 → ℝ} {T : ℝ≥0} (hσ : ∀ i, 0 < σ i) (hT : 0 < T) {q : ℕ → Fin 2 → ℝ}
    (hq : ∀ n b, 0 ≤ pairMass (q n 0) (q n 1) ρ b)
    (hqr : ∀ i, ∀ᶠ n in atTop, crrProb r (σ i) T n = q n i) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → Bool × Bool) ↦ interpolatedWalk (n / T) fun k ↦
        ![crrLogStep (σ 0) T n k fun j ↦ (ω j).1, crrLogStep (σ 1) T n k fun j ↦ (ω j).2]) atTop
      (fun ω ↦ ⟨fun t ↦ !![σ 0, 0; ρ * σ 1, √(1 - ρ ^ 2) * σ 1].mulVec (W ω t)
          + (t : ℝ) • fun i ↦ r - σ i ^ 2 / 2,
        (continuous_const.matrix_mulVec (W ω).continuous).add (by fun_prop)⟩)
      (fun n ↦ pairFlipMeasure (q n 0) (q n 1) ρ (hq n)) P' := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hhalf i : Tendsto (fun n ↦ q n i) atTop (𝓝 (1 / 2)) :=
    (crrProb_tendsto_half (hσ i) hT').congr' (hqr i)
  let c (n : ℕ) (i : Fin 2) : ℝ := σ i * √(T / n)
  have hc n i : 0 ≤ c n i := mul_nonneg (hσ i).le (Real.sqrt_nonneg _)
  have hL2 n i : MemLp (fun ω : ℕ → Bool × Bool ↦ pairStep (c n) (ω 0) i) 2
      (pairFlipMeasure (q n 0) (q n 1) ρ (hq n)) :=
    .of_bound ((measurable_of_countable fun b ↦ pairStep (c n) b i).comp
      (measurable_pi_apply 0)).aestronglyMeasurable (c n i)
      (.of_forall fun ω ↦ (abs_pairStep (hc n) (ω 0) i).le)
  refine tendstoInDistribution_interpolatedWalk_pi_of_identDistrib (r := fun n : ℕ ↦ (n / T : ℝ≥0))
    (P := fun n ↦ pairFlipMeasure (q n 0) (q n 1) ρ (hq n)) (ξ := fun n k ω ↦ pairStep (c n) (ω k))
    (A := !![σ 0, 0; ρ * σ 1, √(1 - ρ ^ 2) * σ 1]) (b := fun i ↦ r - σ i ^ 2 / 2) hW hWi
    (tendsto_natCast_atTop_atTop.atTop_div_const hT) (fun n ↦ ?_) (fun n k ↦ ?_) hL2
    (fun i ↦ ?_) (fun i j ↦ ?_) fun i ε hε ↦ ?_
  · exact iIndepFun_infinitePi (P := fun _ ↦ (pairPMF (q n 0) (q n 1) ρ (hq n)).toMeasure)
      (X := fun _ ↦ pairStep (c n)) fun _ ↦ measurable_of_countable _
  · exact (identDistrib_eval_infinitePi (pairPMF (q n 0) (q n 1) ρ (hq n)).toMeasure k 0).comp
      (u := pairStep (c n)) (measurable_of_countable _)
  · refine (((crr_drift_limit_n (r := r) (hσ i) hT').div_const (T : ℝ)).congr' ?_).trans_eq ?_
    · filter_upwards [hqr i] with n hn
      rw [integral_pairStep, ← hn]
      push_cast
      ring
    · rw [mul_div_cancel_right₀ _ hT'.ne']
  · exact tendsto_mul_covariance_pairStep hT' hq hhalf hL2 i j
  · exact tendsto_mul_setIntegral_sq_of_abs_le
      (P := fun n ↦ pairFlipMeasure (q n 0) (q n 1) ρ (hq n))
      (X := fun n ω ↦ pairStep (c n) (ω 0) i) (c := fun n ↦ c n i)
      (fun n ω ↦ (abs_pairStep (hc n) (ω 0) i).le)
      (by simpa [c, crrStep] using (tendsto_sqrt_crrStep_zero T).const_mul (σ i))
      (fun n : ℕ ↦ ((n / T : ℝ≥0) : ℝ)) hε

end MathFinLib

/-! ### The one-touch -/

namespace MathFinLib.Contracts.Binomial

/-- The probability that the spot of the tree reaches the barrier converges to the probability that
the geometric Brownian motion does. -/
private theorem tendsto_crr_measureReal_exists_ge {S₀ H r σ : ℝ} {T : ℝ≥0} (hS : 0 < S₀)
    (hH : S₀ < H) (hσ : 0 < σ) (hT : 0 < T) {q : ℕ → ℝ≥0} (hq : ∀ n, q n ≤ 1)
    (hqr : ∀ᶠ n in atTop, crrProb r σ T n = q n) :
    Tendsto (fun n : ℕ ↦ (coinFlipMeasure (q n) (hq n)).real
        {ω | ∃ k ≤ n, H ≤ spotPath S₀ (crrUp σ T n) (crrDown σ T n) k ω}) atTop
      (𝓝 (Phi (bsd2 S₀ H r σ T) + barrierReflection S₀ H ((r - σ ^ 2 / 2) / σ ^ 2)
        * Phi (-bsd2 (H ^ 2 / S₀) H r σ T))) := by
  have hH0 : 0 < H := hS.trans hH
  have hβ : 0 < Real.log (H / S₀) / σ := div_pos (Real.log_pos ((one_lt_div hS).2 hH)) hσ
  have hB := isBrownianReal_brownian
  let W : (ℝ≥0 → ℝ) → C(ℝ≥0, ℝ) := fun ω ↦ ⟨(brownian · ω), continuous_brownian ω⟩
  let Z ω := σ • W ω + (r - σ ^ 2 / 2) • ContinuousMap.coeNNRealReal
  have h1 : TendstoInDistribution _ atTop Z _ gaussianLimit := tendstoInDistribution_crr_logSpot
    (W := W) hB.toIsPreBrownianReal hσ hT hq hqr
  -- the limit does not charge the paths which touch the barrier and do not cross it
  have h2 (s : ℝ≥0) (ω : ℝ≥0 → ℝ) :
      Z ω s = σ * (brownian s ω + (r - σ ^ 2 / 2) / σ * s) := by
    simp only [Z, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
      ContinuousMap.coeNNRealReal_apply, W, ContinuousMap.coe_mk]
    field_simp
  have h3 (x : ℝ) : Real.log (H / S₀) ≤ σ * x ↔ Real.log (H / S₀) / σ ≤ x := (div_le_iff₀' hσ).symm
  have h3' (x : ℝ) : Real.log (H / S₀) < σ * x ↔ Real.log (H / S₀) / σ < x :=
    (div_lt_iff₀' hσ).symm
  have h4 := tendsto_measure_exists_ge h1 (K := Set.Icc 0 T) isCompact_Icc
    (a := Real.log (H / S₀)) (by
      simp only [h2, h3, h3', Set.mem_Icc, zero_le, true_and]
      exact ((BlackScholes.measure_exists_ge_add_drift hB measurable_brownian hT.ne' _ hβ).trans
        (BlackScholes.measure_exists_gt_add_drift hB measurable_brownian hT.ne' _ hβ).symm).le)
  -- the probability in the limit is the undiscounted value of the one-touch
  have h5 : (gaussianLimit {ω | ∃ t ∈ Set.Icc 0 T, Real.log (H / S₀) ≤ Z ω t}).toReal
      = Phi (bsd2 S₀ H r σ T) + barrierReflection S₀ H ((r - σ ^ 2 / 2) / σ ^ 2)
        * Phi (-bsd2 (H ^ 2 / S₀) H r σ T) := by
    have h6 := mul_left_cancel₀ (Real.exp_pos _).ne' ((BlackScholes.value_barrierClaim hB
      measurable_brownian S₀ r r σ
      (.onAsset .up .knockIn H (fun _ ↦ 1) measurable_const (le_refl T))).symm.trans
      (BlackScholes.value_oneTouch hB measurable_brownian .up r hS hH0 hσ
        (BarrierDirection.up_beyond.2 hH.le) hT le_rfl))
    simp only [BarrierDirection.eta_up, neg_one_mul, neg_neg] at h6
    have h7 : {ω | ∃ t ∈ Set.Icc 0 T, Real.log (H / S₀) ≤ Z ω t}
        = {ω | ∃ t ≤ T, BarrierDirection.up.Beyond H (gbmValue S₀ r σ t (brownian t ω))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, zero_le, true_and]
      refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
      rw [gbmValue, BlackScholes.beyond_mul_exp_iff .up hS hH0]
      simp only [BarrierDirection.eta_up, neg_one_mul, neg_le_neg_iff, Z, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.coeNNRealReal_apply, W,
        ContinuousMap.coe_mk]
      rw [add_comm]
    have h8 : ∫ _ω in {ω | ∃ t ≤ T, BarrierDirection.up.Beyond H
        (gbmValue S₀ r σ t (brownian t ω))}, (1 : ℝ) ∂gaussianLimit = _ := h6
    rwa [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, ← h7] at h8
  rw [← h5]
  refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h4).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ≥0) / T ≠ 0 := div_ne_zero (by exact_mod_cast hn.ne') hT.ne'
  rw [Function.comp_apply, measureReal_def]
  congr 2
  ext ω
  have h9 := exists_le_interpolatedWalk_iff hn' (crrLogStep σ T n · ω) n (Real.log (H / S₀))
  rw [div_div_cancel₀ (by exact_mod_cast hn.ne' : (n : ℝ≥0) ≠ 0)] at h9
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, zero_le, true_and, spotPath_crr]
  refine h9.trans (exists_congr fun k ↦ and_congr_right fun _ ↦ ?_)
  rw [Real.log_le_iff_le_exp (div_pos hH0 hS), div_le_iff₀' hS]

/-- **The market prices of the one-touch in the Cox–Ross–Rubinstein trees converge.** Let
`0 < S₀ < H` and `σ, T > 0`, and let the interest rate `r` be any real number. The one-touch pays
one unit at `T` if the spot has been at or above the barrier `H` at one of the `n + 1` dates
`0, T / n, …, T` of the tree with `n` steps: it is `upAndIn` on the payoff `1`. Let `Q n` be a
pricing measure of the tree for all large `n`. Then the prices converge to
`e^{-rT} (Φ(d₂(S₀, H)) + (H / S₀)^{2μ} Φ(-d₂(H² / S₀, H)))` with `μ = (r - σ² / 2) / σ²`. -/
theorem tendsto_crr_price_oneTouch {P Q : ℕ → Measure (ℕ → Bool)} {S₀ H r σ : ℝ} {T : ℝ≥0}
    (hS : 0 < S₀) (hH : S₀ < H) (hσ : 0 < σ) (hT : 0 < T)
    (hQ : ∀ᶠ n in atTop, (crrMarket (P n) S₀ r σ T n).IsPricingMeasure T (Q n)) :
    Tendsto (fun n : ℕ ↦ (crrMarket (P n) S₀ r σ T n).price (Q n)
        (upAndIn H (.const 1) () T ((List.range n).map fun k : ℕ ↦ (k * T / n : ℝ≥0)))) atTop
      (𝓝 (Real.exp (-r * T) * (Phi (bsd2 S₀ H r σ T) +
        barrierReflection S₀ H ((r - σ ^ 2 / 2) / σ ^ 2) * Phi (-bsd2 (H ^ 2 / S₀) H r σ T)))) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  let q (n : ℕ) : ℝ≥0 := min 1 (crrProb r σ T n).toNNReal
  have hq n : q n ≤ 1 := min_le_left _ _
  have hna : ∀ᶠ n in atTop,
      BinomialNoArb (crrUp σ T n) (crrDown σ T n) (crrPerStepRate r T n) := by
    filter_upwards [eventually_ge_atTop (crrCalibrationCutoff r σ T)] with n hn
    exact (crr_calibration hσ hT' hn).noArb
  have hqr : ∀ᶠ n in atTop, crrProb r σ T n = q n := by
    filter_upwards [hna] with n hn
    have h := crrUpProb_mem_Ioo hn
    rw [show q n = (crrProb r σ T n).toNNReal from min_eq_right (Real.toNNReal_le_one.2 h.2.le),
      Real.coe_toNNReal _ h.1.le]
  refine ((tendsto_crr_measureReal_exists_ge hS hH hσ hT hq hqr).const_mul _).congr' ?_
  filter_upwards [hQ, hna, hqr, eventually_gt_atTop 0] with n hQn hnan hqn hn
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  have hh : 0 < crrStep T n := div_pos hT' (by exact_mod_cast hn)
  have hstep : (crrStep T n).toNNReal = T / n :=
    NNReal.eq (by rw [Real.coe_toNNReal _ hh.le, crrStep]; push_cast; rfl)
  have hTn : (n : ℝ≥0) * (crrStep T n).toNNReal = T := by
    rw [hstep]
    field_simp
  have h := price_oneTouch_of_isPricingMeasure (n := n) (P := P n) (Q := Q n) (hq n) hS hnan hqn
    hh H (by rw [hTn]; exact hQn)
  rw [hTn, hstep] at h
  simp only [← mul_div_assoc] at h
  refine Eq.trans ?_ h.symm
  rw [crrPerStepRate, crrStep, show -(r * (T / n : ℝ) * n) = -r * T by field_simp]

/-- **One contract in two markets.** Under the hypotheses of `tendsto_crr_price_oneTouch` the prices
of the one-touch in the trees, which watch the barrier at the dates of the tree, converge to the
price of the one-touch in the Black–Scholes market with the volatility `σ` and the interest rate
`r`, which watches it at all times of `[0, T]`. The drift `m` of the asset is any real number, all
paths of the driving Brownian motion are continuous, and `R` is any pricing measure of this market
up to a horizon `U ≥ T`. -/
theorem tendsto_crr_price_oneTouch_blackScholes {P Q : ℕ → Measure (ℕ → Bool)} {S₀ H r σ m : ℝ}
    {T U : ℝ≥0} (hS : 0 < S₀) (hH : S₀ < H) (hσ : 0 < σ) (hT : 0 < T) (hU : T ≤ U)
    (hQ : ∀ᶠ n in atTop, (crrMarket (P n) S₀ r σ T n).IsPricingMeasure T (Q n)) {Ω : Type*}
    [MeasurableSpace Ω] {μ R : Measure Ω} [IsProbabilityMeasure μ] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t)) (hWcont : ∀ ω, Continuous (W · ω))
    (hR : (BlackScholes.market μ hWmeas S₀ m r σ).IsPricingMeasure U R) :
    Tendsto (fun n : ℕ ↦ (crrMarket (P n) S₀ r σ T n).price (Q n)
        (upAndIn H (.const 1) () T ((List.range n).map fun k : ℕ ↦ (k * T / n : ℝ≥0)))) atTop
      (𝓝 ((BlackScholes.market μ hWmeas S₀ m r σ).price R
        (.onAsset .up .knockIn H (fun _ ↦ 1) measurable_const (le_refl T) : BarrierClaim))) := by
  rw [← BlackScholes.price_exDividendClaim_zero,
    BlackScholes.price_exDividend_oneTouch_of_isPricingMeasure hW hWmeas hWcont hR .up 0 hS
      (hS.trans hH) hσ (BarrierDirection.up_beyond.2 hH.le) hT le_rfl hU]
  simp only [sub_zero, BarrierDirection.eta_up, neg_one_mul, neg_neg]
  exact tendsto_crr_price_oneTouch hS hH hσ hT hQ

end MathFinLib.Contracts.Binomial
