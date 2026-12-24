/-
Copyright (c) 2026 Granville Gu, Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.BrownianFamily
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Correlated Noise

Independent Brownian drivers on a common filtration, their unit linear combinations and the
correlated rotation of two of them. All hypotheses describe the noise and filtration, not stochastic
integrals, Heston solutions, local martingales or transform identities.

## Main definitions

* `linearNoise`
* `orthogonalWeight`
* `correlatedNoise`

## Main results

* `sq_add_orthogonalWeight_sq`
* `IsBrownianFamily.linearCombination`: a unit linear combination of the drivers of a family
  is a Brownian motion of the filtration.
* `IsBrownianFamily.correlated_brownian`: the case of two drivers with correlation `ρ`.
* `IsBrownianFamily.covariance_correlated`

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

Brownian motion, stochastic integration, MSC 60H05
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto
namespace CommonNoise
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B Z : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}

section Family

variable {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}

/-- Every linear combination `∑ⱼ cⱼ Bʲ` of a Brownian family is a Gaussian process. -/
theorem IsBrownianFamily.isGaussianProcess_linearCombination (h : IsBrownianFamily B ℱ μ)
    (c : J → ℝ) : IsGaussianProcess (fun t ω ↦ ∑ j, c j * B j t ω) μ := by
  constructor
  intro I
  have hsum := iIndepFun.hasGaussianLaw_fun_sum
    (X := fun j ω (t : I) ↦ c j * B j t ω) (P := μ)
    (fun j ↦ ((h.law j).isGaussianProcess.smul fun _ ↦ c j).hasGaussianLaw I)
    (h.paths_independent.comp (fun j (p : ℝ≥0 → ℝ) (t : I) ↦ c j * p t)
      fun j ↦ by fun_prop)
  convert hsum using 1
  funext ω t
  simp [Finset.sum_apply, Finset.restrict]

/-- A linear combination `∑ⱼ cⱼ Bʲ` with `∑ⱼ cⱼ² = 1` of a Brownian family on `ℱ` is a
Brownian motion of `ℱ`. -/
theorem IsBrownianFamily.linearCombination (h : IsBrownianFamily B ℱ μ) (c : J → ℝ)
    (hc : ∑ j, c j ^ 2 = 1) :
    IsFilteredPreBrownian (fun t ω ↦ ∑ j, c j * B j t ω) ℱ μ := by
  classical
  have : IsProbabilityMeasure μ := h.paths_independent.isProbabilityMeasure
  have hmem (j : J) (t : ℝ≥0) : MemLp (fun ω ↦ c j * B j t ω) 2 μ :=
    (((h.law j).isGaussianProcess.hasGaussianLaw_eval t).memLp_two).const_mul (c j)
  have hlaw : IsPreBrownianReal (fun t ω ↦ ∑ j, c j * B j t ω) μ := by
    refine (h.isGaussianProcess_linearCombination c).isPreBrownianReal_of_covariance
      (fun t ↦ ?_) fun s t hst ↦ ?_
    · rw [integral_finsetSum _ fun j _ ↦ (hmem j t).integrable one_le_two]
      simp [integral_const_mul, (h.law _).integral_eval]
    · rw [covariance_fun_sum_fun_sum (fun j ↦ hmem j s) (fun j ↦ hmem j t)]
      have hcov (j k : J) : cov[fun ω ↦ c j * B j s ω, fun ω ↦ c k * B k t ω; μ]
          = if j = k then c j ^ 2 * (s : ℝ) else 0 := by
        rw [covariance_const_mul_left, covariance_const_mul_right]
        split_ifs with hjk
        · subst hjk
          rw [(h.law j).covariance_eval s t, min_eq_left hst]
          ring
        · have h0 : cov[B j s, B k t; μ] = 0 :=
            ((h.indepFun_paths hjk).comp (measurable_pi_apply s)
              (measurable_pi_apply t)).covariance_eq_zero
                ((h.law j).isGaussianProcess.hasGaussianLaw_eval s).memLp_two
                ((h.law k).isGaussianProcess.hasGaussianLaw_eval t).memLp_two
          rw [h0, mul_zero, mul_zero]
      simp only [hcov, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_mul, hc,
        one_mul]
  refine isFilteredPreBrownian_of_indep_shift hlaw
    (fun t ↦ Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (h.adapted j t).const_mul (c j))
    fun s f hf ↦ ?_
  have hi := (h.indepFun_future hf).comp measurable_id
    (show Measurable (fun x : J → ℝ≥0 → ℝ ↦ fun u ↦ ∑ j, c j * x j u) by fun_prop)
  have he : (fun ω u ↦ (∑ j, c j * B j (s + u) ω) - ∑ j, c j * B j s ω)
      = fun ω u ↦ ∑ j, c j * (B j (s + u) ω - B j s ω) := by
    funext ω u
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [he]
  exact hi

end Family

theorem IsBrownianFamily.joint_independent (h : IsBrownianFamily ![B, Z] ℱ μ)
    {s t : ℝ≥0} (hst : s ≤ t) {f : Ω → ℝ} (hf : Measurable[ℱ s] f) :
    IndepFun f (fun ω => (B t ω - B s ω, Z t ω - Z s ω)) μ := by
  have hi := (h.joint_future_independent hf).comp measurable_id
    (show Measurable (fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) => (p.1 (t-s), p.2 (t-s))) by fun_prop)
  simpa only [Function.comp_def, id_eq, add_tsub_cancel_of_le hst] using hi

theorem IsBrownianFamily.independent_eval (h : IsBrownianFamily ![B, Z] ℱ μ) (s t : ℝ≥0) :
    IndepFun (B s) (Z t) μ :=
  h.paths_independent_pair.comp (measurable_pi_apply s) (measurable_pi_apply t)

theorem IsBrownianFamily.independent_increment (h : IsBrownianFamily ![B, Z] ℱ μ)
    (s t u v : ℝ≥0) :
    IndepFun (fun ω => B t ω - B s ω) (fun ω => Z v ω - Z u ω) μ :=
  h.paths_independent_pair.comp ((measurable_pi_apply t).sub (measurable_pi_apply s))
    ((measurable_pi_apply v).sub (measurable_pi_apply u))

/-- Independent noise components have zero mixed increment moment. -/
theorem IsBrownianFamily.integral_increment_mul (h : IsBrownianFamily ![B, Z] ℱ μ)
    (s t u v : ℝ≥0) :
    (∫ ω, (B t ω - B s ω) * (Z v ω - Z u ω) ∂μ) = 0 := by
  rw [(h.independent_increment s t u v).integral_fun_mul_eq_mul_integral
    ((h.left.measurable_eval t).sub (h.left.measurable_eval s)).aestronglyMeasurable
    ((h.right.measurable_eval v).sub (h.right.measurable_eval u)).aestronglyMeasurable]
  have hz : (∫ ω, B t ω - B s ω ∂μ) = 0 := by
    have hh := (h.left_law.hasLaw_sub t s).integral_eq
    rwa [integral_id_gaussianReal] at hh
  rw [hz, zero_mul]

/-- The genuinely adapted mixed kernel: coefficients may depend on the past
of BOTH drivers.  This is the diagonal input to the mixed integral isometry. -/
theorem IsBrownianFamily.integral_adapted_cross (h : IsBrownianFamily ![B, Z] ℱ μ)
    {s t : ℝ≥0} (hst : s ≤ t) {f : Ω → ℝ} (hf : Measurable[ℱ s] f) :
    (∫ ω, f ω * ((B t ω - B s ω) * (Z t ω - Z s ω)) ∂μ) = 0 := by
  have hi := (h.joint_independent hst hf).comp measurable_id
    (show Measurable (fun z : ℝ × ℝ => z.1 * z.2) by fun_prop)
  have hm : Measurable (fun ω => (B t ω - B s ω) * (Z t ω - Z s ω)) :=
    ((h.left.measurable_eval t).sub (h.left.measurable_eval s)).mul
      ((h.right.measurable_eval t).sub (h.right.measurable_eval s))
  have he := hi.integral_fun_mul_eq_mul_integral
    (hf.mono (ℱ.le s) le_rfl).aestronglyMeasurable hm.aestronglyMeasurable
  simpa only [Function.comp_def, id_eq, h.integral_increment_mul s t s t, mul_zero]
    using he

/-- Linear combination of the two Brownian drivers. -/
def linearNoise (a b : ℝ) (B Z : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => a * B t ω + b * Z t ω

theorem IsBrownianFamily.linear_gaussian (h : IsBrownianFamily ![B, Z] ℱ μ) (a b : ℝ) :
    IsGaussianProcess (linearNoise a b B Z) μ := by
  have he : linearNoise a b B Z = fun t ω ↦ ∑ j, ![a, b] j * ![B, Z] j t ω := by
    funext t ω
    simp [linearNoise, Fin.sum_univ_two]
  exact he ▸ h.isGaussianProcess_linearCombination ![a, b]

theorem IsBrownianFamily.covariance_linear (h : IsBrownianFamily ![B, Z] ℱ μ)
    (a b c d : ℝ) (s t : ℝ≥0) :
    cov[linearNoise a b B Z s, linearNoise c d B Z t; μ] =
      (a * c + b * d) * (min s t : ℝ≥0) := by
  have : IsProbabilityMeasure μ := h.left_law.isGaussianProcess.isProbabilityMeasure
  have hBs := (h.left_law.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have hBt := (h.left_law.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hZs := (h.right_law.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have hZt := (h.right_law.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  change cov[(fun ω => a * B s ω) + (fun ω => b * Z s ω),
    (fun ω => c * B t ω) + (fun ω => d * Z t ω); μ] = _
  rw [covariance_add_left (hBs.const_mul a) (hZs.const_mul b)
      ((hBt.const_mul c).add (hZt.const_mul d)),
    covariance_add_right (hBs.const_mul a) (hBt.const_mul c) (hZt.const_mul d),
    covariance_add_right (hZs.const_mul b) (hBt.const_mul c) (hZt.const_mul d)]
  simp only [covariance_const_mul_left, covariance_const_mul_right,
    h.left_law.covariance_eval s t, h.right_law.covariance_eval s t,
    (h.independent_eval s t).covariance_eq_zero hBs hZt,
    (h.independent_eval t s).symm.covariance_eq_zero hZs hBt]
  ring

/-- A unit rotation is Brownian relative to the SAME filtration. -/
theorem IsBrownianFamily.linear_brownian (h : IsBrownianFamily ![B, Z] ℱ μ)
    (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    IsFilteredPreBrownian (linearNoise a b B Z) ℱ μ := by
  have he : linearNoise a b B Z = fun t ω ↦ ∑ j, ![a, b] j * ![B, Z] j t ω := by
    funext t ω
    simp [linearNoise, Fin.sum_univ_two]
  exact he ▸ h.linearCombination ![a, b] (by simpa [Fin.sum_univ_two] using hab)

/-- Weight of the independent driver in the correlated rotation. -/
def orthogonalWeight (ρ : ℝ) : ℝ := Real.sqrt (1 - ρ ^ 2)

theorem sq_add_orthogonalWeight_sq {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    ρ ^ 2 + orthogonalWeight ρ ^ 2 = 1 := by
  have hh : 0 ≤ 1 - ρ ^ 2 := by
    rcases abs_le.mp hρ with ⟨hl, hu⟩
    nlinarith [mul_nonneg (show 0 ≤ 1 - ρ by linarith) (show 0 ≤ 1 + ρ by linarith)]
  rw [orthogonalWeight, Real.sq_sqrt hh]
  ring

/-- Brownian driver constructed by rotating an independent pair to correlation ρ. -/
def correlatedNoise (ρ : ℝ) (B Z : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  linearNoise ρ (orthogonalWeight ρ) B Z

theorem IsBrownianFamily.correlated_brownian (h : IsBrownianFamily ![B, Z] ℱ μ)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) : IsFilteredPreBrownian (correlatedNoise ρ B Z) ℱ μ :=
  h.linear_brownian ρ (orthogonalWeight ρ) (sq_add_orthogonalWeight_sq hρ)

theorem IsBrownianFamily.covariance_correlated (h : IsBrownianFamily ![B, Z] ℱ μ)
    (ρ : ℝ) (s t : ℝ≥0) :
    cov[correlatedNoise ρ B Z s, B t; μ] = ρ * (min s t : ℝ≥0) := by
  have he := h.covariance_linear ρ (orthogonalWeight ρ) 1 0 s t
  have hid : linearNoise 1 0 B Z t = B t := by
    funext ω
    simp [linearNoise]
  rw [hid] at he
  simpa only [correlatedNoise, one_mul, zero_mul, mul_zero, add_zero, mul_one] using he

end CommonNoise
end MathFinLib.FilteredIto
