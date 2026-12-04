/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Probability.Brownian.BrownianMartingale

/-! # Gaussian linear functionals of Brownian coordinates

A pre-Brownian motion is a Gaussian process, so a finite linear combination `∑ⱼ uⱼ W_{tⱼ}` of
its coordinates is Gaussian, jointly with any single coordinate, and its covariances come from
`cov[W_s, W_t] = min(s, t)`. A Gaussian variable also has an integrable exponential.

## Main results

* `integrable_exp_of_hasGaussianLaw`: a Gaussian variable has an integrable exponential.
* `brownian_pair_gaussian`: `(α W_{tₖ}, β ∑ⱼ uⱼ W_{tⱼ})` is jointly Gaussian.
* `brownian_cov_sum`: `cov[W_{tₖ}, ∑ⱼ uⱼ W_{tⱼ}] = ∑ⱼ uⱼ min(tₖ, tⱼ)`.
* `brownian_var_sum`: `Var[∑ⱼ uⱼ W_{tⱼ}] = ∑ᵢ ∑ⱼ uᵢ uⱼ min(tᵢ, tⱼ)`.

## Tags

Gaussian process, Brownian motion, covariance, linear functional, MSC 60G15, MSC 60J65
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

section LinearFunctionals

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

/-- A Gaussian variable has an integrable exponential: the pushforward form of
`integrable_exp_mul_gaussianReal`, read along `HasGaussianLaw.map_eq_gaussianReal`. -/
lemma integrable_exp_of_hasGaussianLaw {X : Ω → ℝ} (hX : HasGaussianLaw X P) :
    Integrable (fun ω ↦ Real.exp (X ω)) P := by
  have := hX.isProbabilityMeasure
  have h : Integrable (fun x : ℝ ↦ Real.exp x) (gaussianReal P[X] Var[X; P].toNNReal) := by
    simpa using integrable_exp_mul_gaussianReal (μ := P[X]) (v := Var[X; P].toNNReal) 1
  rw [← hX.map_eq_gaussianReal] at h
  exact h.comp_aemeasurable hX.aemeasurable

/-- **A pair of Brownian linear functionals is jointly Gaussian.** For a pre-Brownian `W`,
`(α W_{tₖ}, β ∑ⱼ uⱼ W_{tⱼ})` is jointly Gaussian, being a linear image of finitely many
coordinates of a Gaussian process. -/
lemma brownian_pair_gaussian {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {m : ℕ}
    (ts : Fin m → ℝ≥0) (u : Fin m → ℝ) (α β : ℝ) (k : Fin m) :
    HasGaussianLaw (fun ω ↦ (α * W (ts k) ω, β * ∑ j, u j * W (ts j) ω)) P := by
  classical
  let I : Finset ℝ≥0 := Finset.univ.image ts
  have hmem : ∀ j, ts j ∈ I := fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  let L : (I → ℝ) →L[ℝ] ℝ × ℝ :=
    (α • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) ⟨ts k, hmem k⟩).prod
      (β • ∑ j, u j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) ⟨ts j, hmem j⟩)
  have := (hW.isGaussianProcess.hasGaussianLaw I).map_fun L
  convert this using 2 with ω
  simp [L, I]

/-- `cov[W_{tₖ}, ∑ⱼ uⱼ W_{tⱼ}] = ∑ⱼ uⱼ min(tₖ, tⱼ)`, from `cov[W_s, W_t] = min(s, t)`. -/
lemma brownian_cov_sum {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) [IsProbabilityMeasure P]
    {m : ℕ} (ts : Fin m → ℝ≥0) (u : Fin m → ℝ) (k : Fin m) :
    cov[W (ts k), fun ω ↦ ∑ j, u j * W (ts j) ω; P] = ∑ j, u j * min (ts k : ℝ) (ts j) := by
  have hm : ∀ t, MemLp (W t) 2 P := fun t ↦ (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  rw [covariance_fun_sum_right (fun j ↦ (hm (ts j)).const_mul (u j)) (hm (ts k))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_right]
  have := hW.covariance_eval (ts k) (ts j)
  simp only [NNReal.coe_min] at this ⊢
  rw [this]

/-- `Var[∑ⱼ uⱼ W_{tⱼ}] = ∑ᵢ ∑ⱼ uᵢ uⱼ min(tᵢ, tⱼ)`. -/
lemma brownian_var_sum {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) [IsProbabilityMeasure P]
    {m : ℕ} (ts : Fin m → ℝ≥0) (u : Fin m → ℝ) :
    Var[fun ω ↦ ∑ j, u j * W (ts j) ω; P] = ∑ i, ∑ j, u i * u j * min (ts i : ℝ) (ts j) := by
  have hm : ∀ t, MemLp (W t) 2 P := fun t ↦ (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hS : MemLp (fun ω ↦ ∑ j, u j * W (ts j) ω) 2 P :=
    memLp_finsetSum (Finset.univ : Finset (Fin m)) fun j _ ↦ (hm (ts j)).const_mul (u j)
  rw [← covariance_self hS.aemeasurable,
    covariance_fun_sum_fun_sum (fun i ↦ (hm (ts i)).const_mul (u i))
      (fun j ↦ (hm (ts j)).const_mul (u j))]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  have := hW.covariance_eval (ts i) (ts j)
  simp only [NNReal.coe_min] at this
  rw [this]
  ring

end LinearFunctionals

end MathFin
