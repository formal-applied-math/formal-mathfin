/-
Copyright (c) 2026 Granville Gu, Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu, Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.SteklovAverage
public import MathFinLib.Probability.Brownian.SDE.ScalarComparison
public import MathFinLib.Probability.Brownian.SDE.ScalarSolution
public import MathFinLib.Probability.Brownian.SDE.YamadaWatanabe

/-!
# One-dimensional equations with a Hölder diffusion coefficient

`dX = b(t, X) dt + ∑ⱼ σⱼ(t, X) dBʲ` for a real `X`, with a Lipschitz drift and a diffusion
coefficient with `∑ⱼ (σⱼ(t, x) - σⱼ(t, y))² ≤ A (|x - y| + |x - y|²)`. Two values at nearby states
may differ as those of a square root do, and at distant states as those of a Lipschitz function. So
this contains the Lipschitz equations with one state, and also the Cox–Ingersoll–Ross equation,
whose square root is not Lipschitz at zero and is out of reach of `LipschitzSolution.lean`. The
conclusions are the same: from every start that is known at time zero there is a solution on
`[0, ∞)`, it is unique, and the law of the start determines its law. In dimension one there is also
a comparison theorem.

**Uniqueness** is Yamada's: it is the comparison theorem of `ScalarComparison.lean`.

**Existence.** The averages of `σ` over `[x, x + h]` are Lipschitz (`SteklovAverage.lean`), so the
averaged equations have solutions. They form a Cauchy sequence as `h → 0`: Yamada's estimate with a
small error in the noise makes `E|X - X'|` small at each time, and Doob's inequality and Gronwall's
lemma then make the second moment of the maximum of `|X - X'|` small. The limit is a fixed point of
the Picard step. No weak solution is needed, and nothing is assumed of the start. For the
Cox–Ingersoll–Ross equation this is the argument by which Granville Gu proved existence in this
library, with `√(x⁺ + ε) - √ε` in the place of the average.

A one-dimensional equation is here the equation of `WeakSolution.lean` with the state space
`Unit → ℝ`.

## Main definitions

* `HolderCoeff b σ T K A`, `IsHolderCoeff b σ`: the assumptions, on `[0, T]` and on every horizon.

## Main results

* `HolderCoeff.of_lipschitzWith`: Lipschitz coefficients are a case.
* `HolderCoeff.ae_forall_eq`: two solutions from one start agree.
* `HolderCoeff.ae_forall_le`: the solution is monotone in the start and in the drift.
* `HolderCoeff.ae_forall_nonneg`: a solution that starts at or above zero stays there if the
  diffusion coefficient vanishes at zero and the drift is nonnegative there.
* `HolderCoeff.lintegral_runningSup_sq_ne_top`: the maximum of the solution has a finite second
  moment if the start has one.
* `IsHolderCoeff.exists_unique_solvesSDE`: existence and uniqueness on `[0, ∞)`.
* `IsHolderCoeff.exists_isScalarSDESolution`: the solution as a real process.
* `IsHolderCoeff.existsUnique_isWeakSolutionLaw`: each law of the start gives one law of the
  solution.

## References

* [T. Yamada and S. Watanabe, *On the uniqueness of solutions of stochastic differential
  equations*][YamadaWatanabe1971]
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Propositions 5.2.13 and 5.2.18

## Tags

stochastic differential equation, Hölder coefficient, Yamada–Watanabe, square-root diffusion,
strong solution, pathwise uniqueness, comparison, MSC 60H10
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
  MathFinLib.FilteredIto.CommonStopping
open MathFinLib.FilteredIto.CommonPredictable (timeMeasureT)
open scoped NNReal ENNReal

universe v

/-! ### The coefficients -/

section Coefficients

variable {J : Type*} [Fintype J] {b : ℝ≥0 → ℝ → ℝ} {σ : ℝ≥0 → ℝ → J → ℝ} {T K A : ℝ≥0}

/-- **A Lipschitz drift and a Hölder diffusion coefficient on `[0, T]`**, for a real state: jointly
measurable, the drift `K`-Lipschitz in the state, the diffusion coefficient with
`∑ⱼ (σⱼ(t, x) - σⱼ(t, y))² ≤ A (|x - y| + |x - y|²)`, and both bounded at the origin. The modulus
is that of a square root for near states and that of a Lipschitz function for distant ones. -/
structure HolderCoeff (b : ℝ≥0 → ℝ → ℝ) (σ : ℝ≥0 → ℝ → J → ℝ) (T K A : ℝ≥0) : Prop where
  measurable_drift : Measurable (Function.uncurry b)
  measurable_diffusion : Measurable (Function.uncurry σ)
  lipschitz_drift : ∀ t ≤ T, LipschitzWith K (b t)
  sum_sq_sub_le : ∀ t ≤ T, ∀ x y, ∑ j, (σ t x j - σ t y j) ^ 2 ≤ A * (|x - y| + |x - y| ^ 2)
  abs_drift_zero_le : ∀ t ≤ T, |b t 0| ≤ K
  sum_sq_zero_le : ∀ t ≤ T, ∑ j, σ t 0 j ^ 2 ≤ A

/-- **A Lipschitz drift and a Hölder diffusion coefficient**: on each `[0, T]`, with constants that
may depend on `T`. -/
def IsHolderCoeff (b : ℝ≥0 → ℝ → ℝ) (σ : ℝ≥0 → ℝ → J → ℝ) : Prop :=
  ∀ T, ∃ K A, HolderCoeff b σ T K A

/-- **Lipschitz coefficients are a case.** -/
theorem HolderCoeff.of_lipschitzWith (hb : Measurable (Function.uncurry b))
    (hσ : Measurable (Function.uncurry σ)) (hbL : ∀ t ≤ T, LipschitzWith K (b t))
    (hσL : ∀ t ≤ T, LipschitzWith K (σ t)) (hb0 : ∀ t ≤ T, |b t 0| ≤ K)
    (hσ0 : ∀ t ≤ T, ‖σ t 0‖ ≤ K) : HolderCoeff b σ T K (Fintype.card J * K ^ 2) where
  measurable_drift := hb
  measurable_diffusion := hσ
  lipschitz_drift := hbL
  sum_sq_sub_le t ht x y := by
    have h (j : J) : (σ t x j - σ t y j) ^ 2 ≤ (K : ℝ) ^ 2 * |x - y| ^ 2 := by
      rw [← mul_pow, ← sq_abs (σ t x j - σ t y j)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((dist_le_pi_dist (σ t x) (σ t y) j).trans ((hσL t ht).dist_le_mul x y)) 2
    calc ∑ j, (σ t x j - σ t y j) ^ 2
      _ ≤ ∑ _ : J, (K : ℝ) ^ 2 * |x - y| ^ 2 := Finset.sum_le_sum fun j _ ↦ h j
      _ = (Fintype.card J * K ^ 2 : ℝ≥0) * |x - y| ^ 2 := by simp [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _))
          (NNReal.coe_nonneg _)
  abs_drift_zero_le := hb0
  sum_sq_zero_le t ht := by
    calc ∑ j, σ t 0 j ^ 2
      _ ≤ ∑ _ : J, (K : ℝ) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs (σ t 0 j)]
          exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm (σ t 0) j).trans (hσ0 t ht)) 2
      _ = _ := by simp

/-- The entries of the diffusion coefficient grow at most linearly. -/
theorem HolderCoeff.sq_diffusion_le (hc : HolderCoeff b σ T K A) {t : ℝ≥0} (ht : t ≤ T) (x : ℝ)
    (j : J) : σ t x j ^ 2 ≤ 2 * (A * (|x| + |x| ^ 2)) + 2 * A := by
  have h1 := (Finset.single_le_sum (f := fun j ↦ (σ t x j - σ t 0 j) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans (hc.sum_sq_sub_le t ht x 0)
  have h2 := (Finset.single_le_sum (f := fun j ↦ σ t 0 j ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans (hc.sum_sq_zero_le t ht)
  rw [sub_zero] at h1
  nlinarith [sq_nonneg (σ t x j - 2 * σ t 0 j)]

/-- Hölder coefficients are path-integrable on `[0, T]`. -/
theorem HolderCoeff.pathIntegrableCoeff (hc : HolderCoeff b σ T K A) :
    PathIntegrableCoeff (fun t (x : Unit → ℝ) _ ↦ b t (x ())) (fun t x _ ↦ σ t (x ())) T := by
  refine .of_locallyBounded (measurable_uncurry_unit hc.measurable_drift)
    (measurable_uncurry_unit hc.measurable_diffusion) fun R ↦ ?_
  refine ⟨max (K * R + K) √(2 * (A * (R + R ^ 2)) + 2 * A), fun t ht x hx ↦ ⟨?_, ?_⟩⟩
  · have hx' : |x ()| ≤ R := (norm_le_pi_norm x ()).trans hx
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ ↦ le_max_of_le_left ?_
    have h1 := (hc.lipschitz_drift t ht).dist_le_mul (x ()) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at h1
    calc |b t (x ())| ≤ |b t (x ()) - b t 0| + |b t 0| := by
          simpa using abs_add_le (b t (x ()) - b t 0) (b t 0)
      _ ≤ K * R + K := add_le_add (h1.trans (mul_le_mul_of_nonneg_left hx' K.coe_nonneg))
          (hc.abs_drift_zero_le t ht)
  · have hx' : |x ()| ≤ R := (norm_le_pi_norm x ()).trans hx
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ le_max_of_le_right ?_
    refine Real.abs_le_sqrt ((hc.sq_diffusion_le ht (x ()) j).trans ?_)
    gcongr

/-- Hölder coefficients are path-integrable. -/
theorem IsHolderCoeff.isPathIntegrableCoeff (hc : IsHolderCoeff b σ) :
    IsPathIntegrableCoeff (fun t (x : Unit → ℝ) _ ↦ b t (x ())) (fun t x _ ↦ σ t (x ())) :=
  fun T ↦ by
    obtain ⟨K, A, h⟩ := hc T
    exact h.pathIntegrableCoeff

/-- **The averaged equation has Lipschitz coefficients.** -/
theorem HolderCoeff.exists_lipschitzCoeff (hc : HolderCoeff b σ T K A) {h : ℝ} (hh : 0 < h) :
    ∃ L, LipschitzCoeff (fun t (x : Unit → ℝ) _ ↦ b t (x ()))
      (fun t x _ j ↦ steklovAverage h (fun u ↦ σ t u j) (x ())) T L := by
  refine ⟨K + (√(A * (h + h ^ 2)) / h).toNNReal + (√(2 * (A * (h + h ^ 2)) + 2 * A)).toNNReal,
    measurable_uncurry_unit hc.measurable_drift, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩
  · refine measurable_pi_iff.2 fun _ ↦ measurable_pi_iff.2 fun j ↦ ?_
    exact (measurable_steklovAverage (f := fun (t : ℝ≥0) u ↦ σ t u j)
      ((measurable_pi_apply j).comp hc.measurable_diffusion) h).comp
        (measurable_fst.prodMk ((measurable_pi_apply ()).comp measurable_snd))
  · refine LipschitzWith.of_dist_le_mul fun x z ↦ (dist_pi_le_iff (by positivity)).2 fun _ ↦ ?_
    refine ((hc.lipschitz_drift t ht).dist_le_mul (x ()) (z ())).trans ?_
    refine mul_le_mul (NNReal.coe_le_coe.2 ?_) (dist_le_pi_dist x z ()) dist_nonneg
      (NNReal.coe_nonneg _)
    rw [add_assoc]
    exact le_self_add
  · refine LipschitzWith.of_dist_le_mul fun x z ↦ (dist_pi_le_iff (by positivity)).2 fun _ ↦
      (dist_pi_le_iff (by positivity)).2 fun j ↦ ?_
    refine ((lipschitzWith_steklovAverage (f := fun j u ↦ σ t u j) (hc.sum_sq_sub_le t ht) hh
      j).dist_le_mul (x ()) (z ())).trans ?_
    refine mul_le_mul (NNReal.coe_le_coe.2 ?_) (dist_le_pi_dist x z ()) dist_nonneg
      (NNReal.coe_nonneg _)
    rw [add_right_comm]
    exact le_add_self
  · refine (pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg _)).2 fun _ ↦
      (hc.abs_drift_zero_le t ht).trans (NNReal.coe_le_coe.2 ?_)
    rw [add_assoc]
    exact le_self_add
  · refine (pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg _)).2 fun _ ↦
      (pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg _)).2 fun j ↦ ?_
    have h1 := (Finset.single_le_sum
      (f := fun j ↦ (steklovAverage h (fun u ↦ σ t u j) 0 - σ t 0 j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans (sum_sq_steklovAverage_sub_self_le
        (f := fun j u ↦ σ t u j) (hc.sum_sq_sub_le t ht) hh.le 0)
    have h2 := (Finset.single_le_sum (f := fun j ↦ σ t 0 j ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans (hc.sum_sq_zero_le t ht)
    have h3 : steklovAverage h (fun u ↦ σ t u j) 0 ^ 2 ≤ 2 * (A * (h + h ^ 2)) + 2 * A := by
      nlinarith [sq_nonneg (steklovAverage h (fun u ↦ σ t u j) 0 - 2 * σ t 0 j)]
    refine (Real.abs_le_sqrt h3).trans ((Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 ?_))
    exact le_add_self

/-- Two averages of the diffusion coefficient, at two states. The error of the averages is a
constant beside the modulus of continuity. -/
theorem HolderCoeff.sum_sq_average_sub_average_le (hc : HolderCoeff b σ T K A) {h h' : ℝ}
    (hh : 0 ≤ h) (hh' : 0 ≤ h') {t : ℝ≥0} (ht : t ≤ T) (x y : ℝ) :
    ∑ j, (steklovAverage h (fun u ↦ σ t u j) x - steklovAverage h' (fun u ↦ σ t u j) y) ^ 2
      ≤ 2 * A * (|x - y| + |x - y| ^ 2) + 4 * A * ((h + h ^ 2) + (h' + h' ^ 2)) := by
  have h1 := sum_sq_steklovAverage_sub_self_le (f := fun j u ↦ σ t u j) (hc.sum_sq_sub_le t ht)
    hh x
  have h2 := sum_sq_steklovAverage_sub_self_le (f := fun j u ↦ σ t u j) (hc.sum_sq_sub_le t ht)
    hh' y
  have h3 := hc.sum_sq_sub_le t ht x y
  have h4 (j : J) :
      (steklovAverage h (fun u ↦ σ t u j) x - steklovAverage h' (fun u ↦ σ t u j) y) ^ 2
        ≤ 2 * (σ t x j - σ t y j) ^ 2 + 4 * (steklovAverage h (fun u ↦ σ t u j) x - σ t x j) ^ 2
          + 4 * (steklovAverage h' (fun u ↦ σ t u j) y - σ t y j) ^ 2 := by
    set p := steklovAverage h (fun u ↦ σ t u j) x - σ t x j
    set q := steklovAverage h' (fun u ↦ σ t u j) y - σ t y j
    have h5 : steklovAverage h (fun u ↦ σ t u j) x - steklovAverage h' (fun u ↦ σ t u j) y
        = (σ t x j - σ t y j) + (p - q) := by
      simp only [p, q]
      ring
    rw [h5]
    nlinarith [sq_nonneg ((σ t x j - σ t y j) - (p - q)), sq_nonneg (p + q)]
  refine (Finset.sum_le_sum fun j _ ↦ h4 j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  linarith

/-- The diffusion coefficient and one of its averages, at two states. -/
theorem HolderCoeff.sum_sq_sub_average_le (hc : HolderCoeff b σ T K A) {h : ℝ} (hh : 0 ≤ h)
    {t : ℝ≥0} (ht : t ≤ T) (x y : ℝ) :
    ∑ j, (σ t x j - steklovAverage h (fun u ↦ σ t u j) y) ^ 2
      ≤ 2 * A * (|x - y| + |x - y| ^ 2) + 4 * A * (h + h ^ 2) := by
  simpa [steklovAverage] using hc.sum_sq_average_sub_average_le le_rfl hh ht x y

end Coefficients

/-! ### Comparison and uniqueness -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}

section Comparison

variable {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ}
  {b b' : ℝ≥0 → ℝ → ℝ} {σ : ℝ≥0 → ℝ → J → ℝ} {T K A : ℝ≥0} {x y : Ω → ℝ} {X Y : ℝ≥0 → Ω → ℝ}

/-- **Comparison of solutions**, of two equations with one diffusion coefficient. If the start and
the drift of the second are at least those of the first, then so is its solution, at all times,
almost surely. Only the first drift has to be Lipschitz. -/
theorem HolderCoeff.ae_forall_le (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hc : HolderCoeff b σ T K A) (hb' : Measurable (Function.uncurry b'))
    (hbb' : ∀ t ≤ T, ∀ u, b t u ≤ b' t u) (hX : IsScalarSDESolution hB b σ T x X)
    (hY : IsScalarSDESolution hB b' σ T y Y) (hxy : ∀ᵐ ω ∂μ, x ω ≤ y ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω ≤ Y t ω := by
  refine (hX.hasItoDifferential hBc hc.measurable_drift).ae_forall_le (K := K) (A := A)
    hBc (hY.hasItoDifferential hBc hb') ?_ (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
  · filter_upwards [hX.zero_ae hBc, hY.zero_ae hBc, hxy] with ω h1 h2 h3
    rwa [h1, h2]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs h1
    have h2 := (hc.lipschitz_drift s hs.2).dist_le_mul (X s ω) (Y s ω)
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.2 h1)] at h2
    linarith [le_abs_self (b s (X s ω) - b s (Y s ω)), hbb' s hs.2 (Y s ω)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs h1
    have h2 := hc.sum_sq_sub_le s hs.2 (X s ω) (Y s ω)
    rwa [abs_of_pos (sub_pos.2 h1)] at h2

/-- **Uniqueness**: two solutions from one start agree on `[0, T]`, almost surely. The filtration is
any, and nothing is assumed of the start. -/
theorem HolderCoeff.ae_forall_eq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hc : HolderCoeff b σ T K A) (hX : IsScalarSDESolution hB b σ T x X)
    (hY : IsScalarSDESolution hB b σ T y Y) (hxy : x =ᵐ[μ] y) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Y t ω := by
  filter_upwards [hc.ae_forall_le hBc hc.measurable_drift (fun _ _ _ ↦ le_rfl) hX hY hxy.le,
    hc.ae_forall_le hBc hc.measurable_drift (fun _ _ _ ↦ le_rfl) hY hX hxy.symm.le]
    with ω h1 h2 t ht using (h1 t ht).antisymm (h2 t ht)

/-- `HolderCoeff.ae_forall_eq` for the solutions as processes in `Unit → ℝ`. -/
private lemma HolderCoeff.ae_forall_eq_unit (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hc : HolderCoeff b σ T K A) {x y : Ω → Unit → ℝ} {X Y : ℝ≥0 → Ω → Unit → ℝ}
    (hX : IsSDESolution hB (fun t x _ ↦ b t (x ())) (fun t x _ ↦ σ t (x ())) T x X)
    (hY : IsSDESolution hB (fun t x _ ↦ b t (x ())) (fun t x _ ↦ σ t (x ())) T y Y)
    (hxy : x =ᵐ[μ] y) : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Y t ω :=
  (hc.ae_forall_eq (x := fun ω ↦ x ω ()) (y := fun ω ↦ y ω ()) (X := fun t ω ↦ X t ω ())
    (Y := fun t ω ↦ Y t ω ()) hBc hX hY (hxy.mono fun _ h ↦ congrFun h ())).mono
      fun _ h t ht ↦ funext fun _ ↦ h t ht

/-- **The solution stays at or above zero** if it starts there, the diffusion coefficient vanishes
at zero and the drift is nonnegative at zero. -/
theorem HolderCoeff.ae_forall_nonneg (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hc : HolderCoeff b σ T K A) (hb0 : ∀ t ≤ T, 0 ≤ b t 0) (hσ0 : ∀ t ≤ T, ∀ j, σ t 0 j = 0)
    (hX : IsScalarSDESolution hB b σ T x X) (hx : ∀ᵐ ω ∂μ, 0 ≤ x ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ X t ω := by
  refine (HasItoDifferential.const hB hBc T 0).ae_forall_le (K := K) (A := A) hBc
    (hX.hasItoDifferential hBc hc.measurable_drift) ?_ (ae_of_all _ fun ω ↦ ?_)
    (ae_of_all _ fun ω ↦ ?_)
  · filter_upwards [hX.zero_ae hBc, hx] with ω h1 h2
    rwa [h1]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs h1
    have h2 := (hc.lipschitz_drift s hs.2).dist_le_mul 0 (X s ω)
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.2 h1)] at h2
    linarith [le_abs_self (b s 0 - b s (X s ω)), hb0 s hs.2]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs h1
    have h2 := hc.sum_sq_sub_le s hs.2 0 (X s ω)
    rw [abs_of_pos (sub_pos.2 h1)] at h2
    simpa only [hσ0 s hs.2] using h2

omit [IsProbabilityMeasure μ] mΩ in
private lemma enorm_le_of_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {x : E} {z : F} {C : ℝ≥0} (h : ‖z‖ ≤ C * (‖x‖ + 1)) : ‖z‖ₑ ≤ C * (‖x‖ₑ + (1 : ℝ≥0)) := by
  have h1 := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_add (norm_nonneg x) zero_le_one,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_one, ofReal_norm, ofReal_norm, ← ENNReal.coe_one]
    at h1

/-- **The maximum of a solution has a finite second moment** if the start has one. -/
theorem HolderCoeff.lintegral_runningSup_sq_ne_top (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hc : HolderCoeff b σ T K A) (hX : IsScalarSDESolution hB b σ T x X) (hx : MemLp x 2 μ) :
    ∫⁻ ω, runningSup (fun t ↦ X t ω) T ^ 2 ∂μ ≠ ∞ := by
  have hx2 : ∫⁻ ω, ‖fun _ : Unit ↦ x ω‖ₑ ^ 2 ∂μ ≠ ∞ := by
    simpa only [enorm_unit] using (memLp_two_iff_lintegral hx.aestronglyMeasurable).1 hx
  suffices h : ∫⁻ ω, runningSup (fun t (_ : Unit) ↦ X t ω) T ^ 2 ∂μ ≠ ∞ by
    simpa only [runningSup, enorm_unit] using h
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hx2, by finiteness⟩) ENNReal.ofReal_ne_top)
    (lintegral_runningSup_sq_le_of_affine (T := T) (K := K + 2 * A + 1) (g := 1) hB hBc
      (IsSDESolution.adapted hX) (IsSDESolution.continuous hX) (IsSDESolution.diffusion hX)
      (IsSDESolution.equation hX)
      (ae_of_all _ fun ω s hs ↦ (enorm_le_of_norm_le ?_).trans
        (mul_enorm_add_le_mul_runningSup_add _ (fun r (_ : Unit) ↦ X r ω) s _))
      (ae_of_all _ fun ω s hs ↦ (enorm_le_of_norm_le ?_).trans
        (mul_enorm_add_le_mul_runningSup_add _ (fun r (_ : Unit) ↦ X r ω) s _)))
  · rw [pi_norm_const (X s ω), Real.norm_eq_abs]
    have h2 := (hc.lipschitz_drift s hs).dist_le_mul (X s ω) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at h2
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ ↦ ?_
    calc |b s (X s ω)| ≤ |b s (X s ω) - b s 0| + |b s 0| := by
          simpa using abs_add_le (b s (X s ω) - b s 0) (b s 0)
      _ ≤ K * |X s ω| + K := add_le_add h2 (hc.abs_drift_zero_le s hs)
      _ = K * (|X s ω| + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by push_cast; linarith [A.coe_nonneg]) (by positivity)
  · rw [pi_norm_const (X s ω), Real.norm_eq_abs]
    have h2 : (1 : ℝ) ≤ ((K + 2 * A + 1 : ℝ≥0) : ℝ) := by
      push_cast
      linarith [K.coe_nonneg, A.coe_nonneg]
    have h3 : 2 * (A : ℝ) ≤ ((K + 2 * A + 1 : ℝ≥0) : ℝ) ^ 2 := by
      refine le_trans ?_ (le_self_pow₀ h2 two_ne_zero)
      push_cast
      linarith [K.coe_nonneg]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦
        abs_le_of_sq_le_sq ?_ (by positivity)
    calc σ s (X s ω) j ^ 2 ≤ 2 * (A * (|X s ω| + |X s ω| ^ 2)) + 2 * A := hc.sq_diffusion_le hs _ j
      _ ≤ 2 * A * (|X s ω| + 1) ^ 2 := by
          linarith [mul_nonneg A.coe_nonneg (abs_nonneg (X s ω)),
            (by ring : 2 * (A : ℝ) * (|X s ω| + 1) ^ 2 = 2 * (A * (|X s ω| + |X s ω| ^ 2)) + 2 * A
              + 2 * (A * |X s ω|))]
      _ ≤ ((K + 2 * A + 1 : ℝ≥0) : ℝ) ^ 2 * (|X s ω| + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm

end Comparison

/-! ### The distance of two solutions -/

section Stability

variable {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ}
  {b : ℝ≥0 → ℝ → ℝ} {σ σ' : ℝ≥0 → ℝ → J → ℝ} {T K A c : ℝ≥0} {y : Ω → Unit → ℝ}
  {X Y X' Y' : ℝ≥0 → Ω → Unit → ℝ}

private lemma ofReal_sqrt_sq (L A c : ℝ≥0) (x : Unit → ℝ) :
    ENNReal.ofReal √((L : ℝ) * |x ()| ^ 2 + A * |x ()| + c) ^ 2
      = (L : ℝ≥0∞) * ‖x‖ₑ ^ 2 + A * ‖x‖ₑ + c := by
  have h1 := abs_nonneg (x ())
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity), enorm_unit,
    Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow h1, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- The energy of the bound in the next theorem, with the two integrals exchanged. -/
private lemma lintegral_lintegral_affine {D : ℝ≥0 → Ω → Unit → ℝ}
    (hD : ∀ s, StronglyMeasurable (D s)) (hDc : ∀ ω, Continuous fun s ↦ D s ω) (K A c : ℝ≥0∞)
    (t : ℝ≥0) :
    ∫⁻ ω, ∫⁻ s in Ioc 0 t, (K * ‖D s ω‖ₑ ^ 2 + A * ‖D s ω‖ₑ + c) ∂timeMeasure ∂μ
      = ∫⁻ s in Ioc 0 t, (K * ∫⁻ ω, ‖D s ω‖ₑ ^ 2 ∂μ + A * ∫⁻ ω, ‖D s ω‖ₑ ∂μ + c)
          ∂timeMeasure := by
  have hm : Measurable fun p : Ω × ℝ≥0 ↦ ‖D p.2 p.1‖ₑ :=
    ((stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hDc hD).comp_measurable
      measurable_swap).eNorm
  have hm2 : Measurable fun p : Ω × ℝ≥0 ↦ K * ‖D p.2 p.1‖ₑ ^ 2 + A * ‖D p.2 p.1‖ₑ + c :=
    (((hm.pow_const 2).const_mul K).add (hm.const_mul A)).add measurable_const
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  refine lintegral_congr fun s ↦ ?_
  have h1 : Measurable fun ω ↦ ‖D s ω‖ₑ := (hD s).eNorm
  rw [lintegral_add_right _ measurable_const, lintegral_add_right _ (h1.const_mul A),
    lintegral_const_mul K (h1.pow_const 2), lintegral_const_mul A h1, lintegral_const,
    measure_univ, mul_one]

/-- **One Picard step for two diffusion coefficients.** If
`∑ⱼ (σⱼ(t, u) - σ'ⱼ(t, v))² ≤ A (|u - v| + |u - v|²) + c`, the second moment of the maximum of the
distance of the results is bounded by the first two moments of the distance of the arguments, and by
`c`. -/
theorem IsPicardStep.lintegral_runningSup_sub_sq_le_of_holder
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hb : ∀ t ≤ T, LipschitzWith K (b t))
    (hσ : ∀ t ≤ T, ∀ u v, ∑ j, (σ t u j - σ' t v j) ^ 2 ≤ A * (|u - v| + |u - v| ^ 2) + c)
    (hc : PathIntegrableCoeff (fun t (x : Unit → ℝ) _ ↦ b t (x ())) (fun t x _ ↦ σ t (x ())) T)
    (hc' : PathIntegrableCoeff (fun t (x : Unit → ℝ) _ ↦ b t (x ())) (fun t x _ ↦ σ' t (x ())) T)
    (hX : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hY : StronglyAdapted ℱ Y) (hYc : ∀ ω, Continuous fun t ↦ Y t ω)
    (hX' : IsPicardStep hB (fun t x _ ↦ b t (x ())) (fun t x _ ↦ σ t (x ())) T y X X')
    (hY' : IsPicardStep hB (fun t x _ ↦ b t (x ())) (fun t x _ ↦ σ' t (x ())) T y Y Y')
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, runningSup (fun s ↦ X' s ω - Y' s ω) t ^ 2 ∂μ
      ≤ stepConst Unit J T 1 * ∫⁻ s in Ioc 0 t,
        ((K ^ 2 + A : ℝ≥0) * ∫⁻ ω, ‖X s ω - Y s ω‖ₑ ^ 2 ∂μ + A * ∫⁻ ω, ‖X s ω - Y s ω‖ₑ ∂μ + c)
          ∂timeMeasure := by
  obtain ⟨hγ, heq⟩ := hX'.exists_sub_eq hBc hc hc' hXc hYc hY'
  let e (s : ℝ≥0) (ω : Ω) : ℝ := |X s ω () - Y s ω ()|
  let g (s : ℝ≥0) (ω : Ω) : ℝ := ((K ^ 2 + A : ℝ≥0) : ℝ) * e s ω ^ 2 + A * e s ω + c
  have he (s : ℝ≥0) (ω : Ω) : 0 ≤ e s ω := abs_nonneg _
  have hgc (ω : Ω) : Continuous fun s ↦ g s ω := by
    have h1 : Continuous fun s ↦ X s ω () := (continuous_apply ()).comp (hXc ω)
    have h2 : Continuous fun s ↦ Y s ω () := (continuous_apply ()).comp (hYc ω)
    exact ((continuous_const.mul ((h1.sub h2).abs.pow 2)).add
      (continuous_const.mul (h1.sub h2).abs)).add continuous_const
  have hstop : IsStop ℱ fun _ : Ω ↦ T := fun r ↦ MeasurableSet.const _
  have h := lintegral_runningSup_sq_le (T := T) (K := 1) hB hBc (d := 0)
    (D := fun s ω ↦ X' s ω - Y' s ω)
    (β := fun s ω _ ↦ b s (X s ω ()) - b s (Y s ω ()))
    (γ := fun s ω _ j ↦ σ s (X s ω ()) j - σ' s (Y s ω ()) j)
    (G := fun s ω ↦ ENNReal.ofReal √(g s ω)) (aemeasurable_const (b := ‖(0 : Unit → ℝ)‖ₑ)) hγ heq
    (fun ω ↦ ((hgc ω).sqrt.measurable).ennreal_ofReal) (ae_of_all _ fun ω s hs ↦ ?_)
    (ae_of_all _ fun ω s hs ↦ ?_) hstop ht
  · have hg2 (s : ℝ≥0) (ω : Ω) : ENNReal.ofReal √(g s ω) ^ 2
        = (K ^ 2 + A : ℝ≥0) * ‖X s ω - Y s ω‖ₑ ^ 2 + A * ‖X s ω - Y s ω‖ₑ + c :=
      ofReal_sqrt_sq (K ^ 2 + A) A c (X s ω - Y s ω)
    simp only [hg2, min_eq_left ht] at h
    rw [lintegral_lintegral_affine (D := fun s ω ↦ X s ω - Y s ω)
      (fun s ↦ ((hX s).sub (hY s)).mono (ℱ.le s)) fun ω ↦ (hXc ω).sub (hYc ω)] at h
    refine h.trans_eq ?_
    simp only [Pi.zero_apply, eNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      lintegral_zero, mul_zero, zero_add]
  · rw [ENNReal.coe_one, one_mul, enorm_unit, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal (Real.abs_le_sqrt ?_)
    have h1 := (hb s hs).dist_le_mul (X s ω ()) (Y s ω ())
    rw [Real.dist_eq, Real.dist_eq] at h1
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow] at h2
    have h3 : 0 ≤ (A : ℝ) * e s ω := mul_nonneg A.coe_nonneg (he s ω)
    have h4 : 0 ≤ (A : ℝ) * e s ω ^ 2 := mul_nonneg A.coe_nonneg (sq_nonneg _)
    refine h2.trans ?_
    change (K : ℝ) ^ 2 * e s ω ^ 2 ≤ ((K ^ 2 + A : ℝ≥0) : ℝ) * e s ω ^ 2 + A * e s ω + c
    push_cast
    linarith [c.coe_nonneg]
  · rw [ENNReal.coe_one, one_mul, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun _ ↦
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j ↦ Real.abs_le_sqrt ?_)
    refine ((Finset.single_le_sum (f := fun j ↦ (σ s (X s ω ()) j - σ' s (Y s ω ()) j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans (hσ s hs _ _)).trans ?_
    change (A : ℝ) * (e s ω + e s ω ^ 2) + c
      ≤ ((K ^ 2 + A : ℝ≥0) : ℝ) * e s ω ^ 2 + A * e s ω + c
    have h3 : 0 ≤ (K : ℝ) ^ 2 * e s ω ^ 2 := by positivity
    push_cast
    linarith

/-- **Solutions of nearby equations are close.** On a fixed horizon and for fixed constants there
is, for each `ε > 0`, a `c > 0` with this property. If two solutions from one start have one drift
and the diffusion coefficients `σ` and `σ'` with
`∑ⱼ (σⱼ(t, u) - σ'ⱼ(t, v))² ≤ A (|u - v| + |u - v|²) + c`, and the maximum of their distance has a
finite second moment, then that moment is at most `ε`. -/
theorem exists_forall_lintegral_runningSup_sub_sq_le (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (T K A : ℝ≥0)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ {b : ℝ≥0 → ℝ → ℝ} {σ σ' : ℝ≥0 → ℝ → J → ℝ} {y : Ω → Unit → ℝ}
      {X Y : ℝ≥0 → Ω → Unit → ℝ}, (∀ t ≤ T, LipschitzWith K (b t)) →
      (∀ t ≤ T, ∀ u v, ∑ j, (σ t u j - σ' t v j) ^ 2 ≤ A * (|u - v| + |u - v| ^ 2) + c) →
      PathIntegrableCoeff (fun t (x : Unit → ℝ) _ ↦ b t (x ())) (fun t x _ ↦ σ t (x ())) T →
      PathIntegrableCoeff (fun t (x : Unit → ℝ) _ ↦ b t (x ())) (fun t x _ ↦ σ' t (x ())) T →
      IsSDESolution hB (fun t x _ ↦ b t (x ())) (fun t x _ ↦ σ t (x ())) T y X →
      IsSDESolution hB (fun t x _ ↦ b t (x ())) (fun t x _ ↦ σ' t (x ())) T y Y →
      ∫⁻ ω, runningSup (fun s ↦ X s ω - Y s ω) T ^ 2 ∂μ ≠ ∞ →
      ∫⁻ ω, runningSup (fun s ↦ X s ω - Y s ω) T ^ 2 ∂μ ≤ ε := by
  let S : ℝ≥0 := stepConst Unit J T 1
  let R : ℝ≥0∞ :=
    (S * (2 * A + 1) * T : ℝ≥0) * ENNReal.ofReal (Real.exp ((S * (K ^ 2 + A) : ℝ≥0) * T))
  have hR : R ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  obtain ⟨η, hη, hlt⟩ := ENNReal.exists_nnreal_pos_mul_lt hR hε
  obtain ⟨c₀, hc₀, hest⟩ := HasItoDifferential.exists_forall_lintegral_ofReal_le h0 hB hBc T K A
    (ENNReal.coe_ne_zero.2 hη.ne')
  refine ⟨min c₀ η, lt_min hc₀ hη, fun {b σ σ' y X Y} hb hσ hc hc' hX hY hfin ↦ ?_⟩
  have hXi := hX.hasItoDifferential hBc hc.measurable_drift ()
  have hYi := hY.hasItoDifferential hBc hc'.measurable_drift ()
  have hstart : ∀ᵐ ω ∂μ, X 0 ω () = Y 0 ω () := by
    filter_upwards [hX.zero_ae hBc, hY.zero_ae hBc] with ω h1 h2
    rw [h1, h2]
  have hcle : ((min c₀ η : ℝ≥0) : ℝ) ≤ c₀ := NNReal.coe_le_coe.2 (min_le_left _ _)
  -- the mean of the distance at one time
  have hmean (s : ℝ≥0) (hs : s ≤ T) : ∫⁻ ω, ‖X s ω - Y s ω‖ₑ ∂μ ≤ 2 * η := by
    have h1 := hest (hXi.sub hYi hBc) (hstart.mono fun ω h ↦ (sub_eq_zero.2 h).le)
      (ae_of_all _ fun ω ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr h2
        have h3 := (hb r hr.2).dist_le_mul (X r ω ()) (Y r ω ())
        rw [Real.dist_eq, Real.dist_eq, abs_of_pos h2] at h3
        exact (le_abs_self _).trans h3)
      (ae_of_all _ fun ω ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr h2
        have h3 := hσ r hr.2 (X r ω ()) (Y r ω ())
        rw [abs_of_pos h2] at h3
        exact h3.trans (add_le_add le_rfl hcle)) s hs
    have h1' := hest (hYi.sub hXi hBc) (hstart.mono fun ω h ↦ (sub_eq_zero.2 h.symm).le)
      (ae_of_all _ fun ω ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr h2
        have h3 := (hb r hr.2).dist_le_mul (Y r ω ()) (X r ω ())
        rw [Real.dist_eq, Real.dist_eq, abs_of_pos h2] at h3
        exact (le_abs_self _).trans h3)
      (ae_of_all _ fun ω ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr h2
        have h3 := hσ r hr.2 (X r ω ()) (Y r ω ())
        rw [abs_sub_comm, abs_of_pos h2] at h3
        refine (Finset.sum_congr rfl fun j _ ↦ sub_sq_comm _ _).trans_le ?_
        exact h3.trans (add_le_add le_rfl hcle)) s hs
    have hm : Measurable fun ω ↦ ENNReal.ofReal (X s ω () - Y s ω ()) :=
      (((measurable_pi_apply ()).comp ((hX.adapted s).mono (ℱ.le s)).measurable).sub
        ((measurable_pi_apply ()).comp ((hY.adapted s).mono (ℱ.le s)).measurable)).ennreal_ofReal
    calc ∫⁻ ω, ‖X s ω - Y s ω‖ₑ ∂μ
      _ ≤ ∫⁻ ω, (ENNReal.ofReal (X s ω () - Y s ω ())
          + ENNReal.ofReal (Y s ω () - X s ω ())) ∂μ := lintegral_mono fun ω ↦ by
          rw [enorm_unit, Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
          rcases le_total 0 (X s ω () - Y s ω ()) with h | h
          · rw [abs_of_nonneg h]
            exact le_self_add
          · rw [abs_of_nonpos h, neg_sub]
            exact le_add_self
      _ ≤ η + η := (lintegral_add_left hm _).trans_le (add_le_add h1 h1')
      _ = 2 * η := (two_mul _).symm
  -- the maximum
  let u (t : ℝ≥0) : ℝ≥0∞ := ∫⁻ ω, runningSup (fun s ↦ X s ω - Y s ω) t ^ 2 ∂μ
  have hu : Monotone u := fun _ _ h ↦
    lintegral_mono fun ω ↦ pow_le_pow_left₀ zero_le (runningSup_mono _ h) 2
  have hstep (t : ℝ≥0) (ht : t ≤ T) :
      u t ≤ (S * (2 * A + 1) * T : ℝ≥0) * η
        + (S * (K ^ 2 + A) : ℝ≥0) * ∫⁻ s in Ioc 0 t, u s ∂timeMeasure := by
    refine (hX.isPicardStep.lintegral_runningSup_sub_sq_le_of_holder hBc hb hσ hc hc' hX.adapted
      hX.continuous hY.adapted hY.continuous hY.isPicardStep ht).trans ?_
    calc (S : ℝ≥0∞) * ∫⁻ s in Ioc 0 t, ((K ^ 2 + A : ℝ≥0) * ∫⁻ ω, ‖X s ω - Y s ω‖ₑ ^ 2 ∂μ
          + A * ∫⁻ ω, ‖X s ω - Y s ω‖ₑ ∂μ + (min c₀ η : ℝ≥0)) ∂timeMeasure
      _ ≤ S * ∫⁻ s in Ioc 0 t, ((K ^ 2 + A : ℝ≥0) * u s + (2 * A + 1) * η) ∂timeMeasure := by
        refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_) _
        have h1 : ∫⁻ ω, ‖X s ω - Y s ω‖ₑ ^ 2 ∂μ ≤ u s := lintegral_mono fun ω ↦
          pow_le_pow_left₀ zero_le (enorm_le_runningSup (fun s ↦ X s ω - Y s ω) le_rfl) 2
        have h2 : ((min c₀ η : ℝ≥0) : ℝ≥0∞) ≤ η := ENNReal.coe_le_coe.2 (min_le_right _ _)
        calc (K ^ 2 + A : ℝ≥0) * ∫⁻ ω, ‖X s ω - Y s ω‖ₑ ^ 2 ∂μ
              + A * ∫⁻ ω, ‖X s ω - Y s ω‖ₑ ∂μ + (min c₀ η : ℝ≥0)
          _ ≤ (K ^ 2 + A : ℝ≥0) * u s + A * (2 * η) + η := add_le_add (add_le_add
              (mul_le_mul_right h1 _) (mul_le_mul_right (hmean s (hs.2.trans ht)) _)) h2
          _ = _ := by ring
      _ = S * ((K ^ 2 + A : ℝ≥0) * ∫⁻ s in Ioc 0 t, u s ∂timeMeasure + (2 * A + 1) * η * t) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hu.measurable,
          setLIntegral_const, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
          ENNReal.ofReal_coe_nnreal]
      _ ≤ S * ((K ^ 2 + A : ℝ≥0) * ∫⁻ s in Ioc 0 t, u s ∂timeMeasure + (2 * A + 1) * η * T) :=
        mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right (ENNReal.coe_le_coe.2 ht) _)) _
      _ = _ := by
        push_cast
        ring
  refine (Volterra.le_mul_exp_of_le_add_lintegral hu.measurable hfin (fun t ht ↦ hu ht) hstep
    le_rfl).trans (le_trans (le_of_eq ?_) hlt.le)
  simp only [R]
  ring

end Stability

/-! ### Existence -/

section Existence

variable {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {b : ℝ≥0 → ℝ → ℝ} {σ : ℝ≥0 → ℝ → J → ℝ}
  {T K A : ℝ≥0} {y : Ω → Unit → ℝ}

/-- **Existence on `[0, T]` for a square-integrable start**: the solutions of the averaged equations
converge, and the limit solves the equation. -/
theorem HolderCoeff.exists_isSDESolution_of_lintegral_sq_ne_top (hc : HolderCoeff b σ T K A)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : Measurable[ℱ 0] y)
    (hy2 : ∫⁻ ω, ‖y ω‖ₑ ^ 2 ∂μ ≠ ∞) :
    ∃ X, IsSDESolution hB (fun t x _ ↦ b t (x ())) (fun t x _ ↦ σ t (x ())) T y X := by
  -- the averaged equations
  let h (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hh (n : ℕ) : 0 < h n := Nat.one_div_pos_of_nat
  have hhlim : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let e (n : ℕ) : ℝ := h n + h n ^ 2
  have he (n : ℕ) : 0 ≤ e n := add_nonneg (hh n).le (sq_nonneg _)
  have helim : Tendsto e atTop (𝓝 0) := by
    have h1 := hhlim.add (hhlim.pow 2)
    rw [zero_pow two_ne_zero, add_zero] at h1
    exact h1
  choose L hL using fun n ↦ hc.exists_lipschitzCoeff (hh n)
  choose Z hZ using fun n ↦ (hL n).exists_isSDESolution_of_lintegral_sq_ne_top h0 hB hBc hy hy2
  have hZ2 (n : ℕ) : ∫⁻ ω, runningSup (fun s ↦ Z n s ω) T ^ 2 ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.2 ⟨hy2, ENNReal.one_ne_top⟩)) ((hZ n).lintegral_iSup_sq_le hBc (hL n))
  have hZZ (n m : ℕ) : ∫⁻ ω, runningSup (fun s ↦ Z n s ω - Z m s ω) T ^ 2 ∂μ ≠ ∞ := by
    have hm : Measurable fun ω ↦ runningSup (fun s ↦ Z n s ω) T := measurable_runningSup
      (fun s ↦ ((hZ n).adapted s).mono (ℱ.le s)) (hZ n).continuous measurable_const measurable_id
    have hfin : 2 * ∫⁻ ω, runningSup (fun s ↦ Z n s ω) T ^ 2 ∂μ
        + 2 * ∫⁻ ω, runningSup (fun s ↦ Z m s ω) T ^ 2 ∂μ ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hZ2 n),
        ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hZ2 m)⟩
    refine ne_top_of_le_ne_top hfin ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      ← lintegral_add_left ((hm.pow_const 2).const_mul _)]
    refine lintegral_mono fun ω ↦ le_trans (pow_le_pow_left₀ zero_le ?_ 2) (sq_add_two_le _ _)
    exact runningSup_le fun s hs ↦ eNorm_sub_le.trans (add_le_add
      (enorm_le_runningSup (fun s ↦ Z n s ω) hs) (enorm_le_runningSup (fun s ↦ Z m s ω) hs))
  -- a fast subsequence
  have hcauchy (m : ℕ) : ∃ N, ∀ k ≥ N, ∀ l ≥ k,
      ∫⁻ ω, runningSup (fun s ↦ Z l s ω - Z k s ω) T ^ 2 ∂μ ≤ 1 * (8⁻¹) ^ m := by
    obtain ⟨c, hc0, hest⟩ := exists_forall_lintegral_runningSup_sub_sq_le (J := J) h0 hB hBc T K
      (2 * A) (ε := (1 * 8⁻¹ ^ m : ℝ≥0∞)) (by simp)
    have h1 : Tendsto (fun n ↦ 4 * (A : ℝ) * (e n + e n)) atTop (𝓝 0) := by
      simpa using (helim.add helim).const_mul (4 * (A : ℝ))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually_le_const (NNReal.coe_pos.2 hc0))
    refine ⟨N, fun k hk l hl ↦ hest (σ := fun t x j ↦ steklovAverage (h l) (fun u ↦ σ t u j) x)
      (σ' := fun t x j ↦ steklovAverage (h k) (fun u ↦ σ t u j) x) hc.lipschitz_drift
      (fun t ht u v ↦ ?_)
      (hL l).pathIntegrableCoeff (hL k).pathIntegrableCoeff (hZ l) (hZ k) (hZZ l k)⟩
    refine (hc.sum_sq_average_sub_average_le (hh l).le (hh k).le ht u v).trans ?_
    push_cast
    have h2 : h l ≤ h k := Nat.one_div_le_one_div hl
    have h3 : 4 * (A : ℝ) * (e l + e k) ≤ 4 * A * (e k + e k) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add h2 (pow_le_pow_left₀ (hh l).le h2 2)) le_rfl) (by positivity)
    exact add_le_add le_rfl (h3.trans (hN k hk))
  obtain ⟨φ, hφ, hφZ⟩ := extraction_forall_of_eventually' hcauchy
  -- the limit
  obtain ⟨X, hX, hXc, hXZ⟩ := exists_limit_of_lintegral_sub_sq_le (T := T) (μ := μ) h0
    (Z := fun n ↦ Z (φ n)) (fun n ↦ (hZ (φ n)).adapted) (fun n ↦ (hZ (φ n)).continuous)
    ENNReal.one_ne_top fun n ↦ hφZ n _ (hφ n.lt_succ_self).le
  -- the limit is a fixed point
  obtain ⟨X', hX', hX'c, hstep⟩ := exists_isPicardStep h0 hB hBc hc.pathIntegrableCoeff hy hX hXc
  have hpow {r : ℝ≥0∞} (hr : r < 1) (C : ℝ≥0∞) (hC : C ≠ ∞) :
      Tendsto (fun n : ℕ ↦ C * r ^ n) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := C)
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr) (Or.inr hC)
    rwa [mul_zero] at h1
  have h4 : (4⁻¹ : ℝ≥0∞) < 1 := ENNReal.inv_lt_one.2 (by norm_num)
  have h2 : (2⁻¹ : ℝ≥0∞) < 1 := ENNReal.inv_lt_one.2 (by norm_num)
  -- the moments of the distance of the limit from the sequence, at one time
  have hsq (n : ℕ) (s : ℝ≥0) (hs : s ≤ T) :
      ∫⁻ ω, ‖X s ω - Z (φ n) s ω‖ₑ ^ 2 ∂μ ≤ 8 * (4⁻¹) ^ n := by
    refine (lintegral_mono fun ω ↦ ?_).trans ((hXZ n).trans_eq (by rw [mul_one]))
    exact pow_le_pow_left₀ zero_le (enorm_le_runningSup (fun s ↦ X s ω - Z (φ n) s ω) hs) 2
  have hone (n : ℕ) (s : ℝ≥0) (hs : s ≤ T) :
      ∫⁻ ω, ‖X s ω - Z (φ n) s ω‖ₑ ∂μ ≤ 3 * (2⁻¹) ^ n := by
    have hm : Measurable fun ω ↦ ‖X s ω - Z (φ n) s ω‖ₑ :=
      (((hX s).sub ((hZ (φ n)).adapted s)).mono (ℱ.le s)).eNorm
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    refine (sq_lintegral_le_measure_univ_mul hm.aemeasurable).trans ?_
    rw [measure_univ, one_mul]
    refine (hsq n s hs).trans ?_
    have h22 : (2 ^ 2 : ℝ≥0∞) = 4 := by norm_num
    rw [mul_pow, ← pow_mul, mul_comm n, pow_mul, ← ENNReal.inv_pow (a := 2) (n := 2), h22]
    exact mul_le_mul_left (show (8 : ℝ≥0∞) ≤ 3 ^ 2 by norm_num) _
  let S : ℝ≥0 := stepConst Unit J T 1
  have hX'Z (n : ℕ) : ∫⁻ ω, runningSup (fun s ↦ X' s ω - Z (φ n) s ω) T ^ 2 ∂μ
      ≤ S * T * ((K ^ 2 + 2 * A : ℝ≥0) * 8 * (4⁻¹) ^ n + (2 * A) * 3 * (2⁻¹) ^ n
        + ENNReal.ofReal (4 * A * e (φ n))) := by
    have hh' : 0 ≤ 4 * (A : ℝ) * e (φ n) := mul_nonneg (by positivity) (he _)
    refine (hstep.lintegral_runningSup_sub_sq_le_of_holder hBc hc.lipschitz_drift (A := 2 * A)
      (σ' := fun t x j ↦ steklovAverage (h (φ n)) (fun u ↦ σ t u j) x)
      (c := (4 * A * e (φ n)).toNNReal) (fun t ht u v ↦ ?_) hc.pathIntegrableCoeff
      (hL (φ n)).pathIntegrableCoeff hX hXc (hZ (φ n)).adapted (hZ (φ n)).continuous
      (hZ (φ n)).isPicardStep le_rfl).trans ?_
    · rw [Real.coe_toNNReal _ hh']
      push_cast
      exact hc.sum_sq_sub_average_le (hh (φ n)).le ht u v
    calc (S : ℝ≥0∞) * ∫⁻ s in Ioc 0 T,
          ((K ^ 2 + 2 * A : ℝ≥0) * ∫⁻ ω, ‖X s ω - Z (φ n) s ω‖ₑ ^ 2 ∂μ
            + (2 * A : ℝ≥0) * ∫⁻ ω, ‖X s ω - Z (φ n) s ω‖ₑ ∂μ
            + (4 * A * e (φ n)).toNNReal) ∂timeMeasure
      _ ≤ S * ∫⁻ _ in Ioc 0 T, ((K ^ 2 + 2 * A : ℝ≥0) * (8 * (4⁻¹) ^ n)
          + (2 * A : ℝ≥0) * (3 * (2⁻¹) ^ n) + (4 * A * e (φ n)).toNNReal) ∂timeMeasure := by
        refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_) _
        exact add_le_add (add_le_add (mul_le_mul_right (hsq n s hs.2) _)
          (mul_le_mul_right (hone n s hs.2) _)) le_rfl
      _ = _ := by
        rw [setLIntegral_const, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal]
        push_cast
        ring
  have hlim : Tendsto (fun n ↦ (S : ℝ≥0∞) * T * ((K ^ 2 + 2 * A : ℝ≥0) * 8 * (4⁻¹) ^ n
      + (2 * A) * 3 * (2⁻¹) ^ n + ENNReal.ofReal (4 * A * e (φ n)))) atTop (𝓝 0) := by
    have h5 : Tendsto (fun n ↦ ENNReal.ofReal (4 * A * e (φ n))) atTop (𝓝 0) := by
      have h6 := (helim.comp hφ.tendsto_atTop).const_mul (4 * (A : ℝ))
      rw [mul_zero] at h6
      simpa using ENNReal.tendsto_ofReal h6
    have h7 := ((hpow h4 ((K ^ 2 + 2 * A : ℝ≥0) * 8 : ℝ≥0∞) (by finiteness)).add
      (hpow h2 ((2 * A : ℝ≥0∞) * 3) (by finiteness))).add h5
    have h8 := ENNReal.Tendsto.const_mul (a := (S : ℝ≥0∞) * T) h7 (Or.inr (by finiteness))
    simpa using h8
  refine ⟨X, hstep.isSDESolution hc.pathIntegrableCoeff hX hXc ?_⟩
  exact ae_forall_eq_of_tendsto_lintegral_runningSup hX hXc hX' hX'c
    (fun n ↦ (hZ (φ n)).adapted) (fun n ↦ (hZ (φ n)).continuous)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hpow h4 (8 * 1) (by finiteness)) (fun _ ↦ zero_le) hXZ)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) hX'Z)

/-- **Existence on `[0, T]`**, for every start that is measurable at time zero. -/
theorem HolderCoeff.exists_isSDESolution (hc : HolderCoeff b σ T K A) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hy : Measurable[ℱ 0] y) :
    ∃ X, IsSDESolution hB (fun t x _ ↦ b t (x ())) (fun t x _ ↦ σ t (x ())) T y X :=
  exists_isSDESolution_of_forall_lintegral_sq_ne_top hBc
    (fun _ ↦ hc.exists_isSDESolution_of_lintegral_sq_ne_top h0 hB hBc) hy

/-- **Existence and uniqueness for a Lipschitz drift and a Hölder diffusion coefficient.** On a
filtration that contains the null sets at time zero there is a solution on `[0, ∞)` from every start
`y` that is known at time zero, and every other solution from `y` agrees with it almost surely, at
all times. The start needs no moment. -/
theorem IsHolderCoeff.exists_unique_solvesSDE (hc : IsHolderCoeff b σ) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hy : Measurable[ℱ 0] y) :
    ∃ X, SolvesSDE hB (fun t x _ ↦ b t (x ())) (fun t x _ ↦ σ t (x ())) X ∧
      (∀ᵐ ω ∂μ, X ω 0 = y ω) ∧
      ∀ X', SolvesSDE hB (fun t x _ ↦ b t (x ())) (fun t x _ ↦ σ t (x ())) X' →
        (∀ᵐ ω ∂μ, X' ω 0 = y ω) → ∀ᵐ ω ∂μ, X' ω = X ω := by
  choose K A hKA using hc
  obtain ⟨X, hX, hXy⟩ := exists_solvesSDE_of_forall_nat h0 hBc
    (fun T ↦ (hKA T).pathIntegrableCoeff) (fun n ↦ (hKA n).exists_isSDESolution h0 hB hBc hy)
    fun n _ _ h h' ↦ (hKA n).ae_forall_eq_unit hBc h h' .rfl
  refine ⟨X, hX, hXy, fun X' hX' hX'y ↦ ?_⟩
  have h1 : ∀ᵐ ω ∂μ, ∀ n : ℕ, ∀ t ≤ (n : ℝ≥0), X' ω t = X ω t := ae_all_iff.2 fun n ↦
    (hKA n).ae_forall_eq_unit hBc (hX' n) (hX n)
      (hXy.mp (hX'y.mono fun _ h' h ↦ h'.trans h.symm))
  filter_upwards [h1] with ω h2
  ext1 t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact h2 n t hn

/-- **Existence, for a real process.** On a filtration that contains the null sets at time zero,
from every start that is known at time zero, there is one process that solves the equation on every
`[0, T]`. The start needs no moment. -/
theorem IsHolderCoeff.exists_isScalarSDESolution (hc : IsHolderCoeff b σ)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {y : Ω → ℝ} (hy : Measurable[ℱ 0] y) :
    ∃ X, ∀ T, IsScalarSDESolution hB b σ T y X := by
  obtain ⟨X, hX, hXy, -⟩ := hc.exists_unique_solvesSDE h0 hB hBc (measurable_fun_unit hy)
  exact ⟨_, hX.isScalarSDESolution hBc hXy⟩

end Existence

/-! ### The law of the solution -/

section Law

variable {J : Type v} [Fintype J] {b : ℝ≥0 → ℝ → ℝ} {σ : ℝ≥0 → ℝ → J → ℝ}

/-- **Pathwise uniqueness** for a Lipschitz drift and a Hölder diffusion coefficient. -/
theorem IsHolderCoeff.sdePathwiseUnique (hc : IsHolderCoeff b σ) :
    SDEPathwiseUnique (fun t (x : Unit → ℝ) _ ↦ b t (x ())) (fun t x _ ↦ σ t (x ())) := by
  intro Ω _ P _ ℱ B hB hBc X X' hX hX' _ _ h0
  have h1 : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ t ≤ (n : ℝ≥0), X ω t = X' ω t := ae_all_iff.2 fun n ↦ by
    obtain ⟨K, A, h⟩ := hc n
    exact h.ae_forall_eq_unit hBc (hX n) (hX' n) h0
  filter_upwards [h1] with ω h2
  ext1 t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact h2 n t hn

/-- **Uniqueness in law** for a Lipschitz drift and a Hölder diffusion coefficient. -/
theorem IsHolderCoeff.sdeUniqueInLaw (hc : IsHolderCoeff b σ) :
    SDEUniqueInLaw (fun t (x : Unit → ℝ) _ ↦ b t (x ())) (fun t x _ ↦ σ t (x ())) :=
  hc.sdePathwiseUnique.sdeUniqueInLawOn hc.isPathIntegrableCoeff .univ

/-- **Each law of the start gives exactly one law of the solution.** The start needs no moment. -/
theorem IsHolderCoeff.existsUnique_isWeakSolutionLaw (hc : IsHolderCoeff b σ)
    (μ₀ : Measure (Unit → ℝ)) [IsProbabilityMeasure μ₀] :
    ∃! Q, IsWeakSolutionLaw (fun t (x : Unit → ℝ) _ ↦ b t (x ())) (fun t x _ ↦ σ t (x ())) Q ∧
      Q.map (fun x ↦ x 0) = μ₀ := by
  obtain ⟨Ω, _, P, _, ℱ, B, ξ, hB, hBc, hξ, hξμ⟩ := exists_isBrownianFamily_start J μ₀
  obtain ⟨X, hX, hX0, -⟩ := hc.exists_unique_solvesSDE le_sup_right hB.nullAugmentation hBc
    (hξ.mono le_sup_left le_rfl)
  have hQ : IsWeakSolutionLaw (fun t (x : Unit → ℝ) _ ↦ b t (x ())) (fun t x _ ↦ σ t (x ()))
      (P.map X) := ⟨Ω, _, P, _, _, B, _, X, hBc, hX, rfl⟩
  have h0 : (P.map X).map (fun x ↦ x 0) = μ₀ := by
    rw [Measure.map_map (ContinuousMap.measurable_eval 0) hX.measurable, ← hξμ]
    exact Measure.map_congr hX0
  exact ⟨P.map X, ⟨hQ, h0⟩, fun Q' ⟨hQ', h0'⟩ ↦ hc.sdeUniqueInLaw Q' _ hQ' hQ
    (ae_of_all _ fun _ ↦ mem_univ _) (ae_of_all _ fun _ ↦ mem_univ _) (h0'.trans h0.symm)⟩

end Law

end MathFinLib.FilteredIto
