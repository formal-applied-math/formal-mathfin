/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.ItoFormulaComplete

/-!
# Itô's formula for continuous semimartingales with the stochastic integral

Let `P` be a finite measure, `𝓕` a filtration complete for `P`, and `X₁, …, X_d` continuous
semimartingales. The stochastic integral `∫ H dX` is `stochInt 𝓕 P X H`, one operator for each
semimartingale, defined for the locally bounded predictable `H`. The covariation is
`[X, Y] = X Y - X₀ Y₀ - ∫ Y dX - ∫ X dY`, and it is a semimartingale too. Itô's formula is an
equation between these integrals:

`f (t, X_t) = f (0, X_0) + ∫₀ᵗ f_t ds + ∑ᵢ ∫ fᵢ dXᵢ + ½ ∑ᵢⱼ ∫ fᵢⱼ d[Xᵢ, Xⱼ]`.

Nothing has to be said about the driving noise: a decomposition into a local martingale and a
process of finite variation does not occur in the statement. The formula is the one for processes
with jumps (`ito_formula_cadlag_continuousPart`). A continuous path is its own path of left limits,
so the sum over the jumps is `0`, and the continuous part of the covariation is all of it.

The covariation is the limit of the sums `∑ₖ (X_{t_{k+1}} - X_{t_k}) (Y_{t_{k+1}} - Y_{t_k})`,
uniformly on bounded intervals in probability, for every sequence of deterministic grids whose steps
tend to `0` and whose last dates tend to infinity (`tendstoUcp_productSum`).

If the bracket of the local martingale parts is known, `ito_formula_isSemimartingaleDecomposition`
writes the last term as an integral against it.

## Main results

* `ito_formula_continuous`: the formula in time and space on an open set, up to a time `T`.
* `ito_formula_continuous_of_ae_mem`: without the time, if almost all paths stay in the open set.
* `ito_formula_continuous_real`: the formula for one real process.

## References

* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], IV.3
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter II,
  section 7

## Tags

Itô formula, continuous semimartingale, stochastic integral, quadratic covariation,
MSC 60H05, MSC 60G48
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open MathFinLib.FilteredIto.CommonIto MathFinLib.ItoIntegralL2
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- A continuous process is its own process of left limits. -/
theorem leftProcess_of_continuous {X : ℝ≥0 → Ω → ℝ} (hX : ∀ ω, Continuous (X · ω)) :
    leftProcess X = fun z ↦ X z.1 z.2 :=
  funext fun z ↦ (hX z.2).continuousAt.continuousWithinAt.leftLim_eq

/-- The covariation of two continuous processes is equal to its continuous part. -/
theorem covariationContinuousPart_of_continuous {I J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    {X Y : ℝ≥0 → Ω → ℝ} (hX : ∀ ω, Continuous (X · ω)) :
    covariationContinuousPart I J X Y = covariation I J X Y := by
  ext t ω
  simp [covariationContinuousPart, leftProcess_of_continuous hX]

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

section Vector

variable {ι : Type*} {X : ι → ℝ≥0 → Ω → ℝ} {D : Set (ι → ℝ)}

/-- The covariation of two continuous semimartingales has the integral `stochInt`. -/
private lemma isIntegralOperator_covariation (hX : ∀ i, IsSemimartingale 𝓕 P (X i))
    (hXc : ∀ i ω, Continuous (X i · ω)) (i j : ι) :
    IsIntegralOperator 𝓕 P
      (covariationContinuousPart (stochInt 𝓕 P (X i)) (stochInt 𝓕 P (X j)) (X i) (X j))
      (stochInt 𝓕 P (covariation (stochInt 𝓕 P (X i)) (stochInt 𝓕 P (X j)) (X i) (X j))) := by
  rw [covariationContinuousPart_of_continuous (hXc i)]
  exact isIntegralOperator_stochInt (exists_isIntegralOperator_covariation
    (hX i).isIntegralOperator_stochInt (hX j).isIntegralOperator_stochInt
    (hX i).isIntegrator.adapted (hX i).isIntegrator.cadlag (hX j).isIntegrator.adapted
    (hX j).isIntegrator.cadlag)

/-- The vector of continuous processes is its own vector of left limits. -/
private lemma leftVector_of_continuous (hXc : ∀ i ω, Continuous (X i · ω)) :
    leftVector X = fun z ↦ (X · z.1 z.2) :=
  funext fun z ↦ funext fun i ↦ congrFun (leftProcess_of_continuous (hXc i)) z

variable [Fintype ι] [DecidableEq ι]

/-- **Itô's formula for continuous semimartingales, in time and space.** Let `P` be a finite measure
and `𝓕` complete. Let the paths of the continuous semimartingales `X₁, …, X_d` stay in the open set
`D`, and let `f` be of class `C^{1,2}` on `[0, T] × D` with the derivatives `f_t`, `f_x`, `f_xx`.
Then almost surely, for all `t ≤ T` at once,
`f (t, X_t) = f (0, X_0) + ∫₀ᵗ f_t (s, X_s) ds + ∑ᵢ ∫ f_x i (s, X_s) dXᵢ`
`+ ½ ∑ᵢⱼ ∫ f_xx i j (s, X_s) d[Xᵢ, Xⱼ]`.
The integrands are written with the time `min s T`, because nothing is known about `f` after `T`. -/
theorem ito_formula_continuous {T : ℝ≥0} {f f_t : ℝ × (ι → ℝ) → ℝ} {f_x : ι → ℝ × (ι → ℝ) → ℝ}
    {f_xx : ι → ι → ℝ × (ι → ℝ) → ℝ} (hX : ∀ i, IsSemimartingale 𝓕 P (X i))
    (hXc : ∀ i ω, Continuous (X i · ω)) (hD : IsOpen D)
    (hf : HasC12On f f_t f_x f_xx (Icc 0 (T : ℝ) ×ˢ D)) (hXD : ∀ t ω, (X · t ω) ∈ D) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, f (t, (X · t ω)) = f (0, (X · 0 ω))
      + ∫ s in Ioc 0 t, f_t (s, (X · s ω)) ∂timeMeasure
      + ∑ i, stochInt 𝓕 P (X i) (fun z ↦ f_x i ((min z.1 T : ℝ≥0), (X · z.1 z.2))) t ω
      + (1 / 2) * ∑ i, ∑ j,
        stochInt 𝓕 P (covariation (stochInt 𝓕 P (X i)) (stochInt 𝓕 P (X j)) (X i) (X j))
          (fun z ↦ f_xx i j ((min z.1 T : ℝ≥0), (X · z.1 z.2))) t ω := by
  obtain ⟨hf', hd⟩ := hf.isC12On hD
  have hl := leftVector_of_continuous hXc
  have hl' (i : ι) (s : ℝ≥0) (ω : Ω) : leftProcess (X i) (s, ω) = X i s ω :=
    congrFun (leftProcess_of_continuous (hXc i)) (s, ω)
  have hT (z : ℝ≥0 × Ω) : ((min z.1 T : ℝ≥0) : ℝ) ∈ Icc 0 (T : ℝ) :=
    ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (min_le_right _ _)⟩
  have h1 (i : ι) : (fun z : ℝ≥0 × Ω ↦
      pd (fun y ↦ f ((min z.1 T : ℝ≥0), y)) i (X · z.1 z.2))
        = fun z ↦ f_x i ((min z.1 T : ℝ≥0), (X · z.1 z.2)) :=
    funext fun z ↦ (hd _ (hT z) _ (hXD z.1 z.2)).1 i
  have h2 (i j : ι) : (fun z : ℝ≥0 × Ω ↦
      pd2 (fun y ↦ f ((min z.1 T : ℝ≥0), y)) i j (X · z.1 z.2))
        = fun z ↦ f_xx j i ((min z.1 T : ℝ≥0), (X · z.1 z.2)) :=
    funext fun z ↦ (hd _ (hT z) _ (hXD z.1 z.2)).2 i j
  filter_upwards [ito_formula_cadlag_continuousPart (fun i ↦ (hX i).isIntegralOperator_stochInt)
    (fun i ↦ (hX i).isIntegrator.adapted) (fun i ω ↦ (hXc i ω).isCadlag)
    (isIntegralOperator_covariation hX hXc) hD hf'
    fun t ω ↦ ⟨hXD t ω, by simpa only [hl] using hXD t ω⟩] with ω h t ht
  have h3 := (h t ht).2
  simp only [hl, hl', h1, h2, sub_self, mul_zero, Finset.sum_const_zero, tsum_zero, add_zero] at h3
  rw [h3, Finset.sum_comm]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [covariation_comm]

/-- **Itô's formula for continuous semimartingales, on an open set.** Let `P` be a finite measure
and `𝓕` complete, let almost all paths of the continuous semimartingales `X₁, …, X_d` stay in the
open set `D`, and let `f` be twice continuously differentiable on `D`. Then almost surely, for all
`t` at once,
`f (X_t) = f (X_0) + ∑ᵢ ∫ ∂ᵢf (X) dXᵢ + ½ ∑ᵢⱼ ∫ ∂ᵢⱼf (X) d[Xᵢ, Xⱼ]`. -/
theorem ito_formula_continuous_of_ae_mem {f : (ι → ℝ) → ℝ}
    (hX : ∀ i, IsSemimartingale 𝓕 P (X i)) (hXc : ∀ i ω, Continuous (X i · ω)) (hD : IsOpen D)
    (hf : ContDiffOn ℝ 2 f D) (hXD : ∀ᵐ ω ∂P, ∀ t, (X · t ω) ∈ D) :
    ∀ᵐ ω ∂P, ∀ t, f (X · t ω) = f (X · 0 ω)
      + ∑ i, stochInt 𝓕 P (X i) (fun z ↦ pd f i (X · z.1 z.2)) t ω
      + (1 / 2) * ∑ i, ∑ j,
        stochInt 𝓕 P (covariation (stochInt 𝓕 P (X i)) (stochInt 𝓕 P (X j)) (X i) (X j))
          (fun z ↦ pd2 f i j (X · z.1 z.2)) t ω := by
  have hl := leftVector_of_continuous hXc
  have hl' (i : ι) (s : ℝ≥0) (ω : Ω) : leftProcess (X i) (s, ω) = X i s ω :=
    congrFun (leftProcess_of_continuous (hXc i)) (s, ω)
  filter_upwards [ito_formula_cadlag_continuousPart_of_ae_mem
    (fun i ↦ (hX i).isIntegralOperator_stochInt) (fun i ↦ (hX i).isIntegrator.adapted)
    (fun i ω ↦ (hXc i ω).isCadlag) (isIntegralOperator_covariation hX hXc) hD hf
    (hXD.mono fun ω h t ↦ ⟨h t, by simpa only [hl] using h t⟩)] with ω h t
  simpa only [hl, hl', sub_self, mul_zero, Finset.sum_const_zero, tsum_zero, add_zero] using (h t).2

end Vector

/-- **Itô's formula for one continuous semimartingale.** Let `P` be a finite measure and `𝓕`
complete, let almost all paths of the continuous semimartingale `X` stay in the open set `D`, and
let `f` be twice continuously differentiable on `D`. Then almost surely, for all `t` at once,
`f (X_t) = f (X_0) + ∫ f' (X) dX + ½ ∫ f'' (X) d[X, X]`. -/
theorem ito_formula_continuous_real {X : ℝ≥0 → Ω → ℝ} {D : Set ℝ} {f : ℝ → ℝ}
    (hX : IsSemimartingale 𝓕 P X) (hXc : ∀ ω, Continuous (X · ω)) (hD : IsOpen D)
    (hf : ContDiffOn ℝ 2 f D) (hXD : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ D) :
    ∀ᵐ ω ∂P, ∀ t, f (X t ω) = f (X 0 ω) + stochInt 𝓕 P X (fun z ↦ deriv f (X z.1 z.2)) t ω
      + (1 / 2) * stochInt 𝓕 P (covariation (stochInt 𝓕 P X) (stochInt 𝓕 P X) X X)
        (fun z ↦ deriv (deriv f) (X z.1 z.2)) t ω := by
  have h := ito_formula_continuous_of_ae_mem (X := fun _ : Unit ↦ X) (D := (fun y ↦ y ()) ⁻¹' D)
    (f := fun y ↦ f (y ())) (fun _ ↦ hX) (fun _ ↦ hXc) (hD.preimage (continuous_apply ()))
    (hf.comp (by fun_prop) fun _ hy ↦ hy) hXD
  simpa only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, pd_unit,
    pd2_unit] using h

end MathFinLib
