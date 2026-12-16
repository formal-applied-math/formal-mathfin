/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Probability.Discrete.LongstaffSchwartz.Population
public import MathFin.Probability.Laws.MonteCarlo
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Instances.Matrix

/-!
# Empirical Longstaff-Schwartz regression at one decision date

The population regression of `MathFin/Probability/Discrete/LongstaffSchwartz/Population.lean`
projects onto the regression space with exact expectations. The algorithm as run replaces those
expectations with sample means over simulated paths. This module takes that step: for a finite
basis of square-integrable basis functions and an i.i.d. ensemble of paths drawn from the
population measure, the empirical least-squares coefficients (the solution of the sample normal
equations) converge almost surely to the population coefficients when the population Gram
matrix is invertible, and the fitted continuation value converges in `L2`, off a null event
of the ensemble, to the population regression object the policy machinery consumes, the
latter at a decision date whose filtration measures the basis functions, on a finite measure
space.

The statement is one decision date. Nothing couples the dates: the backward recursion's sample
error propagation, regression on in-the-money paths only, and the joint limit in the basis size
remain open under the frontier node `thm:longstaff-schwartz`.

## Main definitions

* `LongstaffSchwartz.gramP`, `LongstaffSchwartz.crossP`: the population normal-equation data.
* `LongstaffSchwartz.coefficientsP`: the population least-squares coefficients.
* `LongstaffSchwartz.gramEmp`, `LongstaffSchwartz.crossEmp`: their sample-mean estimators.
* `LongstaffSchwartz.coefficientsEmp`: the empirical least-squares coefficients.
* `LongstaffSchwartz.fitted`: the linear combination of the basis with given coefficients.
* `LongstaffSchwartz.basisSubmodule`: the span of the basis functions in `Lp ℝ 2 P`, with the
  lemma `basisSubmodule_hasOrthogonalProjection` discharging its projection-instance binder.

## Main results

* `LongstaffSchwartz.gramEmp_crossEmp_tendsto_ae`: the empirical Gram matrix and cross vector
  converge entrywise almost surely to their population counterparts.
* `LongstaffSchwartz.coefficientsEmp_tendsto_ae`: under a full-rank population Gram matrix,
  the empirical coefficients converge almost surely to the population coefficients.
* `LongstaffSchwartz.fitted_coefficientsP_eq_starProjection`: the population fit is the `L2`
  projection of the target onto the span of the basis.
* `LongstaffSchwartz.fittedEmp_eLpNorm_tendsto_ae`: the empirical fit converges to the
  population fit in `L2` almost surely.
* `LongstaffSchwartz.regressionEmp_eLpNorm_tendsto_ae`: the empirical fit converges in `L2`
  almost surely to `LongstaffSchwartz.regression`, the object the policy recursion consumes.

## References

* [Clement, Lamberton and Protter, *An analysis of a least squares regression method for
  American option pricing*][ClementLambertonProtter2002], §2.
* [Longstaff and Schwartz, *Valuing American Options by Simulation: A Simple Least-Squares
  Approach*][LongstaffSchwartz2001], §2.

## Tags

Longstaff-Schwartz, empirical regression, least squares, Monte Carlo, Bermudan option, optimal
stopping, MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.LongstaffSchwartz

open MeasureTheory ProbabilityTheory Filter Function
open scoped Topology Matrix NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ} (φ : Fin d → Ω → ℝ)
  (u : Ω → ℝ) {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} (Z : ℕ → Ω' → Ω)

/-- The population least-squares cross vector: the inner product of each basis function with
the regression target. For basis functions or target outside `L2` the integral is junk: Lean
totals it to `0`, which solves no normal equation. The consuming theorems carry `MemLp 2`. -/
noncomputable def crossP : Fin d → ℝ := fun i ↦ ∫ ω, φ i ω * u ω ∂P

/-- The population least-squares Gram matrix of the basis functions. Entries are junk where a
product of basis functions is not integrable: Lean totals the integral to `0`. The consuming
theorems carry `MemLp 2` for every basis function. -/
noncomputable def gramP : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, φ i ω * φ j ω ∂P

/-- The population least-squares coefficients, solving the normal equations
`gramP *ᵥ β = crossP`. When the Gram matrix is singular the value is junk: `(gramP)⁻¹`
is then `0`, which solves nothing. The theorems carry `IsUnit` of the determinant. -/
noncomputable def coefficientsP : Fin d → ℝ := (gramP P φ)⁻¹ *ᵥ crossP P φ u

/-- The empirical Gram matrix of the first `n` sampled paths. -/
noncomputable def gramEmp (n : ℕ) (ω' : Ω') : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ MonteCarlo.sampleMean (fun x ↦ φ i x * φ j x) Z n ω'

/-- The empirical cross vector of the first `n` sampled paths. -/
noncomputable def crossEmp (n : ℕ) (ω' : Ω') : Fin d → ℝ :=
  fun i ↦ MonteCarlo.sampleMean (fun x ↦ φ i x * u x) Z n ω'

/-- The empirical least-squares coefficients of the first `n` sampled paths, solving the
sample normal equations. When the empirical Gram matrix is singular the value is junk; the
proof of `coefficientsEmp_tendsto_ae` establishes that under the population full-rank
hypothesis this happens only finitely often, off a null event. -/
noncomputable def coefficientsEmp (n : ℕ) (ω' : Ω') : Fin d → ℝ :=
  (gramEmp φ Z n ω')⁻¹ *ᵥ crossEmp φ u Z n ω'

/-- The fitted continuation value: the linear combination of the basis functions with
coefficients `b`. -/
noncomputable def fitted (b : Fin d → ℝ) (ω : Ω) : ℝ := ∑ j, b j * φ j ω

variable {P φ u Z}

/-- One entry of the strong law: the sample mean of a measurable integrable function of the
drawn paths converges off a null event to its population integral. -/
private theorem sampleMean_tendsto_of_identDistrib {H : Ω → ℝ} (hH : Measurable H)
    (hint : Integrable H P) (hZlaw : IdentDistrib (Z 0) id μ P)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hindep : _root_.Pairwise ((· ⟂ᵢ[μ] ·) on Z)) :
    ∀ᵐ ω' ∂μ, Tendsto (fun n ↦ MonteCarlo.sampleMean H Z n ω') atTop (𝓝 (∫ ω, H ω ∂P)) := by
  have hidcomp : IdentDistrib (H ∘ Z 0) H μ P := by
    have h := hZlaw.comp hH
    refine ⟨h.aemeasurable_fst, ?_, h.map_eq⟩
    simpa only [Function.comp_id] using h.aemeasurable_snd
  have hintμ : Integrable (H ∘ Z 0) μ := hidcomp.integrable_iff.2 hint
  rw [← hidcomp.integral_eq]
  exact MonteCarlo.sampleMean_tendsto_ae hH hintμ hid hindep

/-- **Empirical Gram and cross convergence.** For pairwise-independent, identically
distributed draws of paths from the population measure, every entry of the empirical Gram
matrix and cross vector converges almost surely to its population counterpart. -/
theorem gramEmp_crossEmp_tendsto_ae
    (hφ : ∀ i, Measurable (φ i) ∧ MemLp (φ i) 2 P)
    (hu : Measurable u ∧ MemLp u 2 P)
    (hZlaw : IdentDistrib (Z 0) id μ P) (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hindep : _root_.Pairwise ((· ⟂ᵢ[μ] ·) on Z)) :
    ∀ᵐ ω' ∂μ, (∀ i j : Fin d,
        Tendsto (fun n ↦ gramEmp φ Z n ω' i j) atTop (𝓝 (gramP P φ i j))) ∧
      (∀ i : Fin d, Tendsto (fun n ↦ crossEmp φ u Z n ω' i) atTop (𝓝 (crossP P φ u i))) := by
  have hprod : ∀ f g : Ω → ℝ, MemLp f 2 P → MemLp g 2 P →
      Integrable (fun ω ↦ f ω * g ω) P := by
    intro f g hf hg
    refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
    simp only [h1, h2, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    exact mul_comm (g ω) (f ω)
  simp only [gramP, crossP, Matrix.of_apply]
  have hg : ∀ᵐ ω' ∂μ, ∀ p : Fin d × Fin d,
      Tendsto (fun n ↦ gramEmp φ Z n ω' p.1 p.2)
        atTop (𝓝 (∫ ω, φ p.1 ω * φ p.2 ω ∂P)) :=
    ae_all_iff.2 fun p : Fin d × Fin d ↦
      sampleMean_tendsto_of_identDistrib ((hφ p.1).1.mul (hφ p.2).1)
        (hprod _ _ (hφ p.1).2 (hφ p.2).2) hZlaw hid hindep
  have hc : ∀ᵐ ω' ∂μ, ∀ i : Fin d,
      Tendsto (fun n ↦ crossEmp φ u Z n ω' i)
        atTop (𝓝 (∫ ω, φ i ω * u ω ∂P)) :=
    ae_all_iff.2 fun i : Fin d ↦
      sampleMean_tendsto_of_identDistrib ((hφ i).1.mul hu.1)
        (hprod _ _ (hφ i).2 hu.2) hZlaw hid hindep
  filter_upwards [hg, hc] with ω' hg' hc'
  exact ⟨fun i j ↦ hg' (i, j), hc'⟩

/-- The population coefficients are the population Cramer solution: the scaled inverse-times-
cross product, one factor at a time. -/
private theorem coefficientsP_eq_inv_smul_cramer (hunit : IsUnit ((gramP P φ).det)) :
    coefficientsP P φ u = ((gramP P φ).det)⁻¹ •
      Matrix.cramer (gramP P φ) (crossP P φ u) := by
  simp only [coefficientsP, ← Matrix.det_smul_inv_mulVec_eq_cramer (gramP P φ)
    (crossP P φ u) hunit, smul_smul, inv_mul_cancel₀ (isUnit_iff_ne_zero.mp hunit), one_smul]

/-- Under a full-rank population Gram matrix, the empirical coefficients converge almost
surely, entrywise, to the population coefficients. When the empirical Gram matrix is
singular the empirical coefficients are junk, but under the same hypothesis this happens
only finitely often, off a null event. -/
theorem coefficientsEmp_tendsto_ae
    (hφ : ∀ i, Measurable (φ i) ∧ MemLp (φ i) 2 P)
    (hu : Measurable u ∧ MemLp u 2 P)
    (hZlaw : IdentDistrib (Z 0) id μ P) (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hindep : _root_.Pairwise ((· ⟂ᵢ[μ] ·) on Z))
    (hunit : IsUnit ((gramP P φ).det)) :
    ∀ᵐ ω' ∂μ, ∀ i : Fin d,
      Tendsto (fun n ↦ coefficientsEmp φ u Z n ω' i) atTop (𝓝 (coefficientsP P φ u i)) := by
  have hne : ((gramP P φ).det) ≠ 0 := isUnit_iff_ne_zero.mp hunit
  filter_upwards [gramEmp_crossEmp_tendsto_ae hφ hu hZlaw hid hindep] with ω' hgc
  intro i
  have hGm : Tendsto (fun n ↦ gramEmp φ Z n ω') atTop (𝓝 (gramP P φ)) :=
    tendsto_pi_nhds.2 fun (i' : Fin d) ↦ tendsto_pi_nhds.2 (hgc.1 i')
  have hCm : Tendsto (fun n ↦ crossEmp φ u Z n ω') atTop (𝓝 (crossP P φ u)) :=
    tendsto_pi_nhds.2 hgc.2
  have hdet : Tendsto (fun n ↦ (gramEmp φ Z n ω').det) atTop (𝓝 ((gramP P φ).det)) :=
    continuous_id.matrix_det.continuousAt.tendsto.comp hGm
  have hUpd : Tendsto (fun n ↦ (gramEmp φ Z n ω').updateCol i (crossEmp φ u Z n ω'))
      atTop (𝓝 ((gramP P φ).updateCol i (crossP P φ u))) := by
    refine tendsto_pi_nhds.2 fun (j : Fin d) ↦ tendsto_pi_nhds.2 fun (k : Fin d) ↦ ?_
    simp only [Matrix.updateCol_apply]
    by_cases h : k = i
    · simp only [h]; exact hgc.2 j
    · simp only [h]; exact hgc.1 j k
  have hcramer : Tendsto (fun n ↦ Matrix.cramer (gramEmp φ Z n ω') (crossEmp φ u Z n ω') i)
      atTop (𝓝 (Matrix.cramer (gramP P φ) (crossP P φ u) i)) := by
    simp only [Matrix.cramer_apply]
    exact continuous_id.matrix_det.continuousAt.tendsto.comp hUpd
  have hcoeff : ∀ n : ℕ, IsUnit ((gramEmp φ Z n ω').det) →
      coefficientsEmp φ u Z n ω' i =
        ((gramEmp φ Z n ω').det)⁻¹ *
          Matrix.cramer (gramEmp φ Z n ω') (crossEmp φ u Z n ω') i := by
    intro n hn
    have hne' : (gramEmp φ Z n ω').det ≠ 0 := isUnit_iff_ne_zero.mp hn
    simp only [coefficientsEmp, ← Matrix.det_smul_inv_mulVec_eq_cramer (gramEmp φ Z n ω')
      (crossEmp φ u Z n ω') hn, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hne', one_mul]
  rw [coefficientsP_eq_inv_smul_cramer hunit, Pi.smul_apply, smul_eq_mul]
  have hdiv : Tendsto (fun n ↦ (1:ℝ) / (gramEmp φ Z n ω').det)
      atTop (𝓝 ((1:ℝ) / (gramP P φ).det)) :=
    (tendsto_const_nhds (x := (1:ℝ))).div hdet hne
  have hinv : Tendsto (fun n ↦ ((gramEmp φ Z n ω').det)⁻¹)
      atTop (𝓝 (((gramP P φ).det)⁻¹)) := by
    simpa only [inv_eq_one_div] using hdiv
  refine Filter.Tendsto.congr' ?_ (hinv.mul hcramer)
  have h0 := hdet.eventually_mem ((isOpen_ne (x := (0:ℝ))).mem_nhds hne)
  have hev : Filter.Eventually (fun n : ℕ ↦ IsUnit ((gramEmp φ Z n ω').det)) atTop :=
    Filter.Eventually.mono h0 fun n hnz ↦ isUnit_iff_ne_zero.2 hnz
  exact Filter.Eventually.mono hev fun n hn ↦ (hcoeff n hn).symm

section Bridge

variable (P φ)

/-- The regression space spanned by the basis functions in `Lp ℝ 2 P`. -/
noncomputable def basisSubmodule (hφ : ∀ i, MemLp (φ i) 2 P) : Submodule ℝ (Lp ℝ 2 P) :=
  Submodule.span ℝ (Set.range fun i : Fin d ↦ (hφ i).toLp (φ i))

/-- The span of a finite basis admits the orthogonal projection, so the
`HasOrthogonalProjection` binder of the bridge theorems is discharged from `hφ` alone:
the span is finite dimensional (`span_of_finite`), hence complete. -/
theorem basisSubmodule_hasOrthogonalProjection (hφ : ∀ i, MemLp (φ i) 2 P) :
    (basisSubmodule P φ hφ).HasOrthogonalProjection := by
  have hfin : FiniteDimensional ℝ (basisSubmodule P φ hφ) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range fun i : Fin d ↦ (hφ i).toLp (φ i))
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

variable {P φ}

/-- The normal equations: the population Gram matrix applied to the population
coefficients recovers the cross vector. -/
private theorem mulVec_coefficientsP (hunit : IsUnit ((gramP P φ).det)) :
    (gramP P φ) *ᵥ coefficientsP P φ u = crossP P φ u := by
  have hinvertible : Invertible (gramP P φ) := Matrix.invertibleOfIsUnitDet _ hunit
  rw [coefficientsP, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]

/-- **The population fit is the `L2` projection.** The linear combination of the basis
functions with the population least-squares coefficients is an orthogonal-projection
representative of the target onto the span of the basis. -/
theorem fitted_coefficientsP_eq_starProjection (hφ : ∀ i, MemLp (φ i) 2 P)
    (hu : MemLp u 2 P) (hunit : IsUnit ((gramP P φ).det))
    [(basisSubmodule P φ hφ).HasOrthogonalProjection] :
    fitted φ (coefficientsP P φ u) =ᵐ[P]
      ((basisSubmodule P φ hφ).starProjection (hu.toLp u) : Ω → ℝ) := by
  classical
  have hinnerL2 : ∀ (f g : Ω → ℝ) (hf : MemLp f 2 P) (hg : MemLp g 2 P),
      inner ℝ (hf.toLp f) (hg.toLp g) = ∫ ω, f ω * g ω ∂P := by
    intro f g hf hg
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
    simp only [h1, h2, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    exact mul_comm (g ω) (f ω)
  have hmem : ∀ j : Fin d, ((hφ j).toLp (φ j)) ∈ basisSubmodule P φ hφ :=
    fun j ↦ Submodule.subset_span (Set.mem_range_self j)
  set W : Lp ℝ 2 P := ∑ j, (coefficientsP P φ u) j • ((hφ j).toLp (φ j)) with hW
  have hinnerW : ∀ j : Fin d,
      inner ℝ ((hφ j).toLp (φ j)) W = (gramP P φ *ᵥ coefficientsP P φ u) j := by
    intro j
    rw [hW, inner_sum Finset.univ, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right_eq_smul, smul_eq_mul, mul_comm,
      hinnerL2 _ _ (hφ j) (hφ k), gramP, Matrix.of_apply]
  have hnormal := mulVec_coefficientsP (u := u) hunit
  have horth : ∀ j : Fin d, inner ℝ ((hu.toLp u) - W) ((hφ j).toLp (φ j)) = 0 := by
    intro j
    rw [inner_sub_left, hinnerL2 _ _ hu (hφ j), real_inner_comm (y := W), hinnerW j,
      hnormal, crossP, sub_eq_zero]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ mul_comm (u ω) (φ j ω))
  have hinnerV : ∀ v ∈ basisSubmodule P φ hφ, inner ℝ (hu.toLp u - W) v = 0 := by
    intro v hv
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℝ) (α := Fin d)).mp hv
    rw [← hc, inner_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_smul_right_eq_smul, smul_eq_mul, horth j, mul_zero]
  have hinnerSP : ∀ v ∈ basisSubmodule P φ hφ,
      inner ℝ ((basisSubmodule P φ hφ).starProjection (hu.toLp u) - W) v = 0 := by
    intro v hv
    have h1 : inner ℝ (hu.toLp u - (basisSubmodule P φ hφ).starProjection (hu.toLp u)) v = 0 :=
      Submodule.starProjection_inner_eq_zero (hu.toLp u) v hv
    have key : (hu.toLp u - W) - (hu.toLp u -
        (basisSubmodule P φ hφ).starProjection (hu.toLp u)) =
        (basisSubmodule P φ hφ).starProjection (hu.toLp u) - W := by abel
    rw [← key, inner_sub_left, hinnerV v hv, h1, sub_zero]
  have hzero : (basisSubmodule P φ hφ).starProjection (hu.toLp u) = W := by
    have hsp : (basisSubmodule P φ hφ).starProjection (hu.toLp u) ∈
        basisSubmodule P φ hφ := (basisSubmodule P φ hφ).starProjection_apply_mem _
    have hysub : (basisSubmodule P φ hφ).starProjection (hu.toLp u) - W ∈
        basisSubmodule P φ hφ :=
      Submodule.sub_mem _ hsp
        (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hmem j))
    have hself := hinnerSP _ hysub
    rw [inner_self_eq_zero, sub_eq_zero] at hself
    exact hself
  have hpts2 : ∀ᵐ ω ∂P, ∀ j : Fin d,
      ⇑((coefficientsP P φ u) j • ((hφ j).toLp (φ j))) ω =
        (coefficientsP P φ u) j * φ j ω := by
    refine ae_all_iff.2 fun j ↦ ((Lp.coeFn_smul _ _).trans ?_)
    filter_upwards [(hφ j).coeFn_toLp] with ω hp
    rw [Pi.smul_apply, hp, smul_eq_mul]
  rw [hzero]
  have hcoe : ⇑W =ᵐ[P] fitted φ (coefficientsP P φ u) := by
    rw [hW]
    refine (Lp.coeFn_finsetSum Finset.univ
      (fun j : Fin d ↦ (coefficientsP P φ u) j • ((hφ j).toLp (φ j)))).trans ?_
    filter_upwards [hpts2] with ω hp
    simp only [fitted]
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ hp j
  exact hcoe.symm

end Bridge

/-- **Empirical fit converges to the population fit.** Off a null event in the ensemble,
the empirical least-squares fit converges to the population fit in `L2`. -/
theorem fittedEmp_eLpNorm_tendsto_ae
    (hφ : ∀ i, Measurable (φ i) ∧ MemLp (φ i) 2 P)
    (hu : Measurable u ∧ MemLp u 2 P)
    (hZlaw : IdentDistrib (Z 0) id μ P) (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hindep : _root_.Pairwise ((· ⟂ᵢ[μ] ·) on Z))
    (hunit : IsUnit ((gramP P φ).det)) :
    ∀ᵐ ω' ∂μ, Tendsto (fun n ↦ eLpNorm
      (fitted φ (coefficientsEmp φ u Z n ω') - fitted φ (coefficientsP P φ u)) 2 P)
      atTop (𝓝 0) := by
  filter_upwards [coefficientsEmp_tendsto_ae hφ hu hZlaw hid hindep hunit] with ω' hcoef
  have hbdd : ∀ n : ℕ, eLpNorm
      (fitted φ (coefficientsEmp φ u Z n ω') - fitted φ (coefficientsP P φ u)) 2 P ≤
      ∑ j : Fin d,
        ENNReal.ofReal (|(coefficientsEmp φ u Z n ω') j - coefficientsP P φ u j|) *
          eLpNorm (φ j) 2 P := by
    intro n
    have hfun : fitted φ (coefficientsEmp φ u Z n ω') - fitted φ (coefficientsP P φ u) =
        fun ω ↦ ∑ j, ((coefficientsEmp φ u Z n ω') j - coefficientsP P φ u j) * φ j ω := by
      funext ω
      simp only [fitted, Pi.sub_apply, sub_mul, ← Finset.sum_sub_distrib]
    have hperj : ∀ j : Fin d,
        eLpNorm (fun ω ↦ ((coefficientsEmp φ u Z n ω') j - coefficientsP P φ u j) * φ j ω) 2 P ≤
          ENNReal.ofReal (|(coefficientsEmp φ u Z n ω') j - coefficientsP P φ u j|) *
            eLpNorm (φ j) 2 P := by
      intro j
      have hsmul : (fun ω ↦ ((coefficientsEmp φ u Z n ω') j - coefficientsP P φ u j) * φ j ω) =
          ((coefficientsEmp φ u Z n ω') j - coefficientsP P φ u j) • φ j := rfl
      rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
    have hsumfn : (∑ j : Fin d,
        fun ω ↦ ((coefficientsEmp φ u Z n ω') j - coefficientsP P φ u j) * φ j ω) =
        fun ω ↦ ∑ j : Fin d,
          ((coefficientsEmp φ u Z n ω') j - coefficientsP P φ u j) * φ j ω := by
      funext ω
      simp
    rw [eLpNorm_congr_ae (Filter.Eventually.of_forall fun ω ↦ by rw [hfun]),
      ← eLpNorm_congr_ae (Filter.Eventually.of_forall fun ω ↦ congrFun hsumfn ω)]
    exact le_trans (eLpNorm_sum_le (p := (2:ℝ≥0∞)) (by norm_num))
      (Finset.sum_le_sum fun j _ ↦ hperj j)
  have hsumreal : Tendsto (fun n ↦ ∑ j : Fin d,
      |(coefficientsEmp φ u Z n ω') j - coefficientsP P φ u j| *
        (eLpNorm (φ j) 2 P).toReal) atTop (𝓝 0) :=
    (tendsto_finsetSum (s := Finset.univ) (a := fun _ ↦ (0:ℝ)) fun j _ ↦
      ((Filter.Tendsto.mul_const ((eLpNorm (φ j) 2 P).toReal)
        (Filter.Tendsto.abs ((hcoef j).sub
          (tendsto_const_nhds (x := coefficientsP P φ u j))))).trans_eq (by simp))).trans_eq
      (by simp)
  have hle2 : ∀ n : ℕ, (∑ j : Fin d,
      ENNReal.ofReal (|(coefficientsEmp φ u Z n ω') j - coefficientsP P φ u j|) *
        eLpNorm (φ j) 2 P) ≤
      ENNReal.ofReal (∑ j : Fin d,
        |(coefficientsEmp φ u Z n ω') j - coefficientsP P φ u j| *
          (eLpNorm (φ j) 2 P).toReal) := by
    intro n
    have hterm : ∀ j : Fin d,
        ENNReal.ofReal (|(coefficientsEmp φ u Z n ω') j - coefficientsP P φ u j|) *
          eLpNorm (φ j) 2 P =
        ENNReal.ofReal (|(coefficientsEmp φ u Z n ω') j - coefficientsP P φ u j| *
          (eLpNorm (φ j) 2 P).toReal) := by
      intro j
      nth_rewrite 1 [show eLpNorm (φ j) 2 P =
          ENNReal.ofReal (eLpNorm (φ j) 2 P).toReal from
          (ENNReal.ofReal_toReal_eq_iff.mpr (hφ j).2.eLpNorm_lt_top.ne).symm]
      rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j,
      ENNReal.ofReal_sum_of_nonneg
        (fun j _ ↦ mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((ENNReal.tendsto_ofReal hsumreal).trans_eq (by simp))
    (Filter.Eventually.of_forall fun n ↦ zero_le)
    (Filter.Eventually.of_forall fun n ↦ le_trans (hbdd n) (hle2 n))

/-- **Empirical regression convergence.** Off a null event in the ensemble, the empirical
least-squares continuation value converges in `L2` to `regression`, the population
regression the Longstaff-Schwartz policy recursion consumes. -/
theorem regressionEmp_eLpNorm_tendsto_ae (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (i : ℕ)
    [IsFiniteMeasure P]
    (hφ : ∀ j, Measurable[𝓕 i] (φ j) ∧ MemLp (φ j) 2 P)
    (hu : Measurable u ∧ MemLp u 2 P)
    [(basisSubmodule P φ (fun j ↦ (hφ j).2)).HasOrthogonalProjection]
    (hZlaw : IdentDistrib (Z 0) id μ P) (hid : ∀ k, IdentDistrib (Z k) (Z 0) μ μ)
    (hindep : _root_.Pairwise ((· ⟂ᵢ[μ] ·) on Z))
    (hunit : IsUnit ((gramP P φ).det)) :
    ∀ᵐ ω' ∂μ, Tendsto (fun n ↦ eLpNorm
      (fitted φ (coefficientsEmp φ u Z n ω') -
        regression P 𝓕 i (basisSubmodule P φ (fun j ↦ (hφ j).2))
          (hu.2.toLp u)) 2 P)
      atTop (𝓝 0) := by
  have hKle : basisSubmodule P φ (fun j ↦ (hφ j).2) ≤ lpMeas ℝ ℝ (𝓕 i) 2 P := by
    let : Fact (𝓕 i ≤ ‹MeasurableSpace Ω›) := ⟨𝓕.le i⟩
    refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ ?_)
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((hφ j).1.aestronglyMeasurable.congr (hφ j).2.coeFn_toLp.symm)
  have hbridge := fitted_coefficientsP_eq_starProjection (fun j ↦ (hφ j).2) hu.2 hunit
  have hreg := regression_ae_eq_projection P 𝓕 i (basisSubmodule P φ (fun j ↦ (hφ j).2))
    hKle (hu.2.toLp u)
  have hsame : fitted φ (coefficientsP P φ u)
      =ᵐ[P] regression P 𝓕 i (basisSubmodule P φ (fun j ↦ (hφ j).2)) (hu.2.toLp u) :=
    hbridge.trans hreg.symm
  have hconv := fittedEmp_eLpNorm_tendsto_ae
    (fun j ↦ ⟨(hφ j).1.mono (𝓕.le i) le_rfl, (hφ j).2⟩) hu hZlaw hid hindep hunit
  filter_upwards [hconv] with ω' hc
  refine hc.congr' (Filter.Eventually.of_forall fun n ↦ eLpNorm_congr_ae ?_)
  filter_upwards [hsame] with ω h1
  change fitted φ (coefficientsEmp φ u Z n ω') ω -
    fitted φ (coefficientsP P φ u) ω =
    fitted φ (coefficientsEmp φ u Z n ω') ω -
      regression P 𝓕 i (basisSubmodule P φ (fun j ↦ (hφ j).2)) (hu.2.toLp u) ω
  rw [h1]

end MathFin.LongstaffSchwartz
