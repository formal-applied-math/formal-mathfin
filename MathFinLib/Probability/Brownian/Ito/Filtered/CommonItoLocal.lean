/-
Copyright (c) 2026 Anoop R. Menon, Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon, Granville Gu, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonOptional
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Itô's formula for a finite-dimensional state, without a bound on the test function

`ito_formula_from` holds for a test function with bounded first and second derivatives.  A general
`C²` function `f` is brought into that class by localisation: a bump function `χ` equal to `1`
on a ball makes `χ f` compactly supported, hence a test function (`itoTest_of_hasCompactSupport`).
Take `τₙ` to be the infimum of rational dates in `[0,T]` at which the state's `ℓ¹` norm is
at least `n`, with default `T`. An isolated touch at an irrational date may be missed. On
continuous paths starting inside the ball the derivatives agree up to `τₙ`. On paths
starting at or outside the boundary, `τₙ = 0`. The stochastic term is integrable with mean zero
(`itoContinuousMod_optional`).

## Main definitions

* `itoCutoff`

## Main results

* `itoTest_of_hasCompactSupport`, `itoTest_itoCutoff`
* `ito_formula_localised_from`
* `ito_formula_localised`

## Source

The argument, a cutoff of the test function stopped where the state leaves the ball, is
that of `localizedRowIto` in Anoop R. Menon's MindFormal (commit f21542b); here it is carried out
for the Brownian family on one filtration, with the exit time and the stochastic integrals of
`CommonOptional` in place of MindFormal's row structures.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

Brownian motion, stochastic integration, localisation, MSC 60H05
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto
namespace CommonIto

open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable
      MathFinLib.FilteredIto.CommonIntegral MathFinLib.FilteredIto.CommonContinuous
      MathFinLib.FilteredIto.CommonCovariation MathFinLib.FilteredIto.CommonOptional
      MathFinLib.FilteredIto.CommonRiemann
open scoped NNReal ENNReal

local notation "leb" => MathFinLib.ItoIntegralL2.timeMeasure

section Generic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Operator norm of a bilinear form on `ι → ℝ` (sup norm) is at most the sum of the absolute
values of its entries. -/
lemma opNorm_bilinear_le_sum (A : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ) :
    ‖A‖ ≤ ∑ i, ∑ k, |A (Pi.single i 1) (Pi.single k 1)| := by
  have hM : 0 ≤ ∑ i, ∑ k, |A (Pi.single i 1) (Pi.single k 1)| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg v)) fun w => ?_
  have hexp : A v w = ∑ i, ∑ k, v i * w k * A (Pi.single i 1) (Pi.single k 1) := by
    rw [clm_apply_eq_sum A v, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.smul_apply, clm_apply_eq_sum (A (Pi.single i 1)) w, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_eq_mul]
    ring
  rw [hexp, Real.norm_eq_abs]
  calc |∑ i, ∑ k, v i * w k * A (Pi.single i 1) (Pi.single k 1)|
      ≤ ∑ i, ∑ k, |v i * w k * A (Pi.single i 1) (Pi.single k 1)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ k, ‖v‖ * ‖w‖ * |A (Pi.single i 1) (Pi.single k 1)| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_mul]
        have hv : |v i| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v i
        have hw : |w k| ≤ ‖w‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w k
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hv hw (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
    _ = (∑ i, ∑ k, |A (Pi.single i 1) (Pi.single k 1)|) * ‖v‖ * ‖w‖ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

omit [DecidableEq ι] in
/-- A compactly supported `C²` function is an Itô test function. -/
theorem itoTest_of_hasCompactSupport {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) : ∃ C₁ C₂, ItoTest f C₁ C₂ := by
  classical
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right one_add_one_eq_two.le
  have hc1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ f)) := h1.continuous_fderiv one_ne_zero
  have hs1 : HasCompactSupport (fderiv ℝ f) := hc.fderiv (𝕜 := ℝ)
  have hs2 : HasCompactSupport (fderiv ℝ (fderiv ℝ f)) := hs1.fderiv (𝕜 := ℝ)
  obtain ⟨C₁, hC₁⟩ := hs1.exists_bound_of_continuous hc1
  -- the matrix of second partial derivatives
  set Hm : (ι → ℝ) → (ι × ι → ℝ) := fun y ik ↦ pd2 f ik.1 ik.2 y with hHm
  have hHc : Continuous Hm := continuous_pi fun ik =>
    (hc2.clm_apply continuous_const).clm_apply continuous_const
  have hHs : HasCompactSupport Hm := by
    refine hs2.mono fun y hy => ?_
    intro h0
    apply hy
    funext ik
    simp only [hHm, pd2, h0, _root_.zero_apply, Pi.zero_apply]
  obtain ⟨K, hK⟩ := hHs.exists_bound_of_continuous hHc
  have hentry : ∀ y i k, |pd2 f i k y| ≤ K := fun y i k => by
    have := norm_le_pi_norm (Hm y) (i, k)
    rw [Real.norm_eq_abs] at this
    exact this.trans (hK y)
  set N : ℝ := (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) with hN
  have hsum_const : ∀ c : ℝ, ∑ _i : ι, ∑ _k : ι, c = N * c := fun c => by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]; ring
  refine ⟨C₁, N * K, hf, hC₁, fun y => ?_, fun ε hε => ?_⟩
  · refine (opNorm_bilinear_le_sum _).trans ?_
    calc ∑ i, ∑ k, |fderiv ℝ (fderiv ℝ f) y (Pi.single i 1) (Pi.single k 1)|
        ≤ ∑ _i : ι, ∑ _k : ι, K :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hentry y i k
      _ = N * K := hsum_const K
  · have hu := hHs.uniformContinuous_of_continuous hHc
    have hN0 : 0 ≤ N := by positivity
    set ε' := ε / (N + 1) with hε'
    have hε'pos : 0 < ε' := div_pos hε (by linarith)
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hu ε' hε'pos
    refine ⟨δ, hδ, fun y z hyz => ?_⟩
    have hd := h (show dist y z < δ by rwa [dist_eq_norm])
    have hcomp : ∀ i k, |pd2 f i k y - pd2 f i k z| < ε' := fun i k => by
      have := dist_le_pi_dist (Hm y) (Hm z) (i, k)
      rw [Real.dist_eq] at this
      exact lt_of_le_of_lt this hd
    refine (opNorm_bilinear_le_sum _).trans_lt ?_
    calc ∑ i, ∑ k, |(fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) z)
          (Pi.single i 1) (Pi.single k 1)|
        = ∑ i, ∑ k, |pd2 f i k y - pd2 f i k z| := by
          simp only [_root_.sub_apply, pd2]
      _ ≤ ∑ _i : ι, ∑ _k : ι, ε' :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => (hcomp i k).le
      _ = N * ε' := hsum_const ε'
      _ < ε := by
          rw [hε', mul_div_assoc']
          rw [div_lt_iff₀ (by linarith)]
          nlinarith

omit [DecidableEq ι] in
/-- A smooth cutoff that equals the test function in a neighborhood of the closed ball
of radius `n` for the sup norm. -/
def itoCutoff (f : (ι → ℝ) → ℝ) (n : ℕ) (x : ι → ℝ) : ℝ :=
  let bump : ContDiffBump (0 : ι → ℝ) := ⟨n + 1, n + 2, by positivity, by linarith⟩
  bump x * f x

omit [DecidableEq ι] in
theorem itoCutoff_eventuallyEq (f : (ι → ℝ) → ℝ) (n : ℕ) {x : ι → ℝ} (hx : ‖x‖ ≤ n) :
    itoCutoff f n =ᶠ[𝓝 x] f := by
  have hball : x ∈ Metric.ball (0 : ι → ℝ) ((n : ℝ) + 1) := by
    rw [mem_ball_zero_iff]
    exact hx.trans_lt (lt_add_one _)
  refine Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hball) fun z hz ↦ ?_
  let bump : ContDiffBump (0 : ι → ℝ) := ⟨n + 1, n + 2, by positivity, by linarith⟩
  change bump z * f z = f z
  rw [bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), one_mul]

omit [DecidableEq ι] in
/-- Smooth cutoffs of a `C²` function satisfy the bounds in `ItoTest`. -/
theorem itoTest_itoCutoff {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (n : ℕ) :
    ∃ C₁ C₂, ItoTest (itoCutoff f n) C₁ C₂ := by
  let bump : ContDiffBump (0 : ι → ℝ) := ⟨n + 1, n + 2, by positivity, by linarith⟩
  change ∃ C₁ C₂, ItoTest (fun z ↦ bump z * f z) C₁ C₂
  exact itoTest_of_hasCompactSupport (bump.contDiff.mul hf) bump.hasCompactSupport.mul_right

omit [DecidableEq ι] in
private theorem norm_le_sum_abs (x : ι → ℝ) : ‖x‖ ≤ ∑ i, |x i| :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i))).mpr fun i ↦ by
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)

end Generic

section Localised
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] [DecidableEq J] {B : J → ℝ≥0 → Ω → ℝ}

omit [DecidableEq J] in
/-- Localised Itô formula for a `C²` function of a finite-dimensional state driven by a
Brownian family. Let `τ` be the rational-grid exit time for the `ℓ¹`-ball of radius `n`.
It is zero on paths that start at or outside the boundary. Almost surely
`f(Y_τ)` is `f(y(ω))` plus the time integral of the Itô drift (with the `½ ∑ ∂ᵢₖf ∑ⱼ bⁱʲ bᵏʲ`
correction) over `(0, τ]`, plus a random variable that is integrable with mean zero. -/
theorem ito_formula_localised_from {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω)
    {T : ℝ≥0} {Y : ι → ℝ≥0 → Ω → ℝ} {y : ι → Ω → ℝ} {a : ι → ℝ≥0 → Ω → ℝ}
    {b : ι → J → ℝ≥0 → Ω → ℝ} {φ : ι → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hY : ItoProcFrom hB T Y y a b φ) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (n : ℕ) :
    ∃ M : Ω → ℝ, Integrable M μ ∧ ∫ ω, M ω ∂μ = 0 ∧
      ∀ᵐ ω ∂μ, f (fun i ↦ Y i (exitTime T (fun t ω ↦ ∑ i, |Y i t ω|) n ω) ω) = f (fun i ↦ y i ω)
        + ∫ s in Set.Ioc 0 (exitTime T (fun t ω ↦ ∑ i, |Y i t ω|) n ω),
            (∑ i, pd f i (fun l ↦ Y l s ω) * a i s ω
              + (1 / 2) * ∑ i, ∑ k, pd2 f i k (fun l ↦ Y l s ω)
                * ∑ m, b i m s ω * b k m s ω) ∂leb + M ω := by
  classical
  set g : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ i, |Y i t ω| with hg
  set σ : Ω → ℝ≥0 := exitTime T g n
  have hσT : ∀ ω, σ ω ≤ T := exitTime_le T g n
  have hgad : ∀ t, Measurable[ℱ t] (g t) := fun t ↦
    Finset.measurable_sum _ fun i _ ↦ continuous_abs.measurable.comp ((hY.proc i).adapted t)
  have hσopt : IsOptional ℱ σ := isOptional_exitTime hgad T n
  obtain ⟨C₁, C₂, hT⟩ := itoTest_itoCutoff hf n
  have hIto := ito_formula_random_time_from hB hBc hY hT hσT
  have hY0 := ae_all_iff.mpr (hY.initial_ae hBc)
  have hM0 := ae_all_iff.mpr fun i : ι ↦ ae_all_iff.mpr fun m : J ↦
    itoContinuousMod_zero_ae (hB.filtered m) T (hBc m)
      (mulKernel T (goodProcess_pd hY.proc hT i).pred (goodProcess_pd hY.proc hT i).bdd (φ i m))
  have hbd : ∀ᵐ ω ∂μ, (∑ i, |y i ω|) < n →
      ∀ s : ℝ≥0, s ≤ σ ω → ∑ i, |Y i s ω| ≤ n := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hY.proc i).cont, hY0] with ω hc h0 hn s hs
    refine le_of_le_exitTime (g := g) (ω := ω) ?_ ?_ hs
    · exact continuousOn_finsetSum _ fun i _ ↦ continuous_abs.comp_continuousOn (hc i)
    · simpa only [hg, h0] using hn
  have hopt (i : ι) (m : J) := itoContinuousMod_optional (hB.filtered m) (hBc m)
    (mulKernel T (goodProcess_pd hY.proc hT i).pred (goodProcess_pd hY.proc hT i).bdd (φ i m))
    hσopt hσT
  refine ⟨fun ω ↦ ∑ i, ∑ m, itoContinuousMod T (hB.filtered m).measurable_eval
      (mulKernel T (goodProcess_pd hY.proc hT i).pred (goodProcess_pd hY.proc hT i).bdd (φ i m))
      (σ ω) ω, ?_, ?_, ?_⟩
  · exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun m _ ↦ (hopt i m).1
  · rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun m _ ↦ (hopt i m).1]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ fun m _ ↦ (hopt i m).1]
    exact Finset.sum_eq_zero fun m _ ↦ (hopt i m).2
  · filter_upwards [hIto, hbd, hY0, hM0] with ω h1 hBounds h0 hm0
    by_cases hn : (∑ i, |y i ω|) < n
    · have hbω := hBounds hn
      have hNear {x : ι → ℝ} (hx : (∑ i, |x i|) ≤ n) : itoCutoff f n =ᶠ[𝓝 x] f :=
        itoCutoff_eventuallyEq f n ((norm_le_sum_abs x).trans hx)
      have hfy := (hNear hn.le).eq_of_nhds
      have hfY := (hNear (hbω (σ ω) le_rfl)).eq_of_nhds
      rw [← hfY, h1, hfy]
      refine congrArg₂ (· + ·) (congrArg (f (fun i ↦ y i ω) + ·) ?_) rfl
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hev := hNear (hbω s hs.2)
      simp only [pd, pd2, hev.fderiv.fderiv_eq (𝕜 := ℝ), hev.fderiv_eq]
    · have hrat : (0 : ℝ≥0) ∈ ratTimes := ⟨0, by simp⟩
      have hs0 : σ ω = 0 := le_antisymm
        (exitTime_le_of_mem (g := g) (ω := ω) hrat zero_le
          (by simpa only [hg, h0] using le_of_not_gt hn)) zero_le
      rw [hs0, Set.Ioc_self, Measure.restrict_empty, integral_zero_measure]
      simp only [h0, hm0, Finset.sum_const_zero, add_zero]

omit [DecidableEq J] in
/-- Localised Itô formula for a `C²` function of a finite-dimensional state driven by a
Brownian family. Let `τ` be the rational-grid exit time for the `ℓ¹`-ball of radius `n`.
The initial point is arbitrary and the derivatives of `f` may be unbounded. Almost surely
`f(Y_τ)` is `f(y)` plus the time integral of the Itô drift (with the `½ ∑ ∂ᵢₖf ∑ⱼ bⁱʲ bᵏʲ`
correction) over `(0, τ]`, plus a random variable that is integrable with mean zero. -/
theorem ito_formula_localised {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω)
    {T : ℝ≥0} {Y : ι → ℝ≥0 → Ω → ℝ} {y : ι → ℝ} {a : ι → ℝ≥0 → Ω → ℝ}
    {b : ι → J → ℝ≥0 → Ω → ℝ} {φ : ι → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hY : ItoProc hB T Y y a b φ) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (n : ℕ) :
    ∃ M : Ω → ℝ, Integrable M μ ∧ ∫ ω, M ω ∂μ = 0 ∧
      ∀ᵐ ω ∂μ, f (fun i ↦ Y i (exitTime T (fun t ω ↦ ∑ i, |Y i t ω|) n ω) ω) = f y
        + ∫ s in Set.Ioc 0 (exitTime T (fun t ω ↦ ∑ i, |Y i t ω|) n ω),
            (∑ i, pd f i (fun l ↦ Y l s ω) * a i s ω
              + (1 / 2) * ∑ i, ∑ k, pd2 f i k (fun l ↦ Y l s ω)
                * ∑ m, b i m s ω * b k m s ω) ∂leb + M ω :=
  ito_formula_localised_from hB hBc hY.toFrom hf n

end Localised

end CommonIto
end MathFinLib.FilteredIto
