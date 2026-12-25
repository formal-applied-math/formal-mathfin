/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Gaussian processes

Three facts about processes whose values at finitely many times are jointly Gaussian
(`ProbabilityTheory.IsGaussianProcess`). The first needs continuous paths: the variance is then a
continuous function of time. It can be read off from the characteristic function of the value at a
time, `|E[exp (i X t)]| = exp (-Var[X t] / 2)`, and dominated convergence applies to the left side.
No bound on the moments is needed.

## Main results

* `continuous_variance_of_isGaussianProcess`: the variance of a Gaussian process with continuous
  paths is continuous in time.
* `isGaussianProcess_add_const`: a Gaussian process plus a deterministic function is Gaussian.
* `isGaussianProcess_pi_of_iIndepFun`: finitely many independent Gaussian processes are jointly
  Gaussian.

## Tags

Gaussian process, variance function, characteristic function, independence, MSC 60G15
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathFinLib

/-- The variance of a Gaussian process with continuous paths is a continuous function of time. -/
theorem continuous_variance_of_isGaussianProcess {T Ω : Type*} [TopologicalSpace T]
    [FirstCountableTopology T] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) :
    Continuous fun t ↦ Var[X t; P] := by
  have := hX.isProbabilityMeasure
  -- the variance can be read off from the characteristic function, which is continuous in time
  have h1 (t : T) : ‖∫ ω, Complex.exp (X t ω * Complex.I) ∂P‖ = Real.exp (-Var[X t; P] / 2) := by
    have h2 := congrArg (fun ν ↦ ‖charFun ν 1‖) (hX.hasGaussianLaw_eval t).map_eq_gaussianReal
    simp only [charFun_gaussianReal, Complex.norm_exp] at h2
    rw [charFun_apply_real,
      integral_map (hX.hasGaussianLaw_eval t).aemeasurable (by fun_prop)] at h2
    simpa [Real.coe_toNNReal _ (variance_nonneg _ _), neg_div] using h2
  have h2 (t : T) : Var[X t; P]
      = -2 * Real.log ‖∫ ω, Complex.exp (X t ω * Complex.I) ∂P‖ := by
    rw [h1, Real.log_exp]
    ring
  simp_rw [h2]
  refine continuous_const.mul (Continuous.log (continuous_norm.comp ?_) fun t h ↦
    (Real.exp_pos _).ne' ((h1 t).symm.trans h))
  refine continuous_of_dominated (bound := fun _ ↦ 1) (fun t ↦ ?_) (fun t ↦ ?_)
    (integrable_const _) ?_
  · have := (hX.hasGaussianLaw_eval t).aemeasurable.aestronglyMeasurable
    fun_prop
  · exact .of_forall fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le
  · filter_upwards [hc] with ω hω
    fun_prop

/-- A Gaussian process plus a deterministic function is a Gaussian process. -/
theorem isGaussianProcess_add_const {T E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : T → Ω → E} (hX : IsGaussianProcess X P) (c : T → E) :
    IsGaussianProcess (fun t ω ↦ X t ω + c t) P := by
  refine ⟨fun I ↦ ?_⟩
  have h1 := hX.hasGaussianLaw I
  have := h1.isGaussian_map
  refine ⟨h1.aemeasurable.add_const (I.restrict c), ?_⟩
  have h2 := AEMeasurable.map_map_of_aemeasurable (g := fun x ↦ x + I.restrict c)
    (by fun_prop) h1.aemeasurable
  exact h2 ▸ inferInstance

/-- Independent Gaussian processes, finitely many, are jointly Gaussian: the vector of them is a
Gaussian process. -/
theorem isGaussianProcess_pi_of_iIndepFun {K T Ω : Type*} [Finite K] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : K → T → Ω → ℝ} (hX : ∀ k, IsGaussianProcess (X k) P)
    (h : iIndepFun (fun k ω t ↦ X k t ω) P) : IsGaussianProcess (fun t ω k ↦ X k t ω) P := by
  have := Fintype.ofFinite K
  refine ⟨fun I ↦ ?_⟩
  have h1 : HasGaussianLaw (fun ω (k : K) (t : I) ↦ X k t ω) P :=
    iIndepFun.hasGaussianLaw (X := fun k ω (t : I) ↦ X k t ω) (fun k ↦ (hX k).hasGaussianLaw I)
      (h.comp (fun _ w (t : I) ↦ w t) fun _ ↦ by fun_prop)
  exact h1.map_fun (ContinuousLinearMap.pi fun t : I ↦ ContinuousLinearMap.pi fun k : K ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) t).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K ↦ I → ℝ) k))

end MathFinLib
