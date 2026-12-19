/-
Copyright (c) 2026 Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonItoLocal
public import MathFinLib.Models.StochVol.Heston.LaplaceGenerator

/-!
# Calculus for affine Itô test functions

Generic facts: partial derivatives can be read off from derivatives along coordinate lines.
Riccati facts: the
global Laplace coefficients `C, D` are `C²` on a neighbourhood `(-δ, ∞)` of `[0, ∞)`.

## Main results

* `exists_riccatiDenominator_ne_zero`
* `contDiffAt_globalLaplaceD`
* `contDiffOn_globalLaplace`

## References

* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]

## Tags

Heston model, stochastic volatility, MSC 91G20, JEL G13
-/

@[expose] public section

noncomputable section
namespace MathFinLib.Heston
open MathFinLib.FilteredIto
namespace CommonAffine

open MeasureTheory Filter Topology Set
open MathFinLib.FilteredIto.CommonIto
open scoped NNReal ENNReal

/-! ### Generic facts -/

section Generic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma hasDerivAt_line (y : ι → ℝ) (i : ι) :
    HasDerivAt (fun s : ℝ ↦ y + s • (Pi.single i 1 : ι → ℝ)) (Pi.single i 1) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ) : ι → ℝ)).const_add y

/-- A first partial derivative is the derivative along the coordinate line. -/
lemma pd_eq_of_hasDerivAt {f : (ι → ℝ) → ℝ} {y : ι → ℝ} (hf : DifferentiableAt ℝ f y) {i : ι}
    {d : ℝ} (h : HasDerivAt (fun s : ℝ ↦ f (y + s • (Pi.single i 1 : ι → ℝ))) d 0) :
    pd f i y = d := by
  have h2 := hf.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) (hasDerivAt_line y i)
    (by simp)
  exact h2.unique h

/-- A second partial derivative `∂ᵢ∂ₖ f` is the derivative of `∂ₖ f` along the `i`-th line. -/
lemma pd2_eq_of_hasDerivAt {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) {y : ι → ℝ} {i k : ι}
    {d : ℝ} (h : HasDerivAt (fun s : ℝ ↦ pd f k (y + s • (Pi.single i 1 : ι → ℝ))) d 0) :
    pd2 f i k y = d := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right one_add_one_eq_two.le
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y := (h1.differentiable one_ne_zero) y
  have hg : HasFDerivAt (fun y' ↦ fderiv ℝ f y' (Pi.single k 1))
      ((fderiv ℝ (fderiv ℝ f) y).flip (Pi.single k 1)) y := by
    have := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single k (1 : ℝ) : ι → ℝ) y)
    simpa using this
  have h2 := hg.comp_hasDerivAt_of_eq (x := (0 : ℝ)) (hasDerivAt_line y i) (by simp)
  have h3 := h2.unique h
  simpa [pd2, ContinuousLinearMap.flip_apply] using h3

end Generic

/-! ### Smoothness of the global Riccati coefficients -/

section Riccati
variable (p : Parameters) (u w : ℂ)

theorem contDiff_riccati_pair :
    ContDiff ℝ 2 (riccatiNumerator p u w) ∧ ContDiff ℝ 2 (riccatiDenominator p u w) := by
  set N := riccatiNumerator p u w with hNdef
  set Q := riccatiDenominator p u w with hQdef
  have hN : ∀ t, HasDerivAt N (laplaceB p u * N t + laplaceConstant u * Q t) t :=
    hasDerivAt_riccatiNumerator p u w
  have hQ : ∀ t, HasDerivAt Q (-(laplaceA p : ℂ) * N t) t := hasDerivAt_riccatiDenominator p u w
  have dN : deriv N = fun t ↦ laplaceB p u * N t + laplaceConstant u * Q t :=
    funext fun t => (hN t).deriv
  have dQ : deriv Q = fun t ↦ -(laplaceA p : ℂ) * N t := funext fun t => (hQ t).deriv
  have diffN : Differentiable ℝ N := fun t => (hN t).differentiableAt
  have diffQ : Differentiable ℝ Q := fun t => (hQ t).differentiableAt
  have c1N : ContDiff ℝ 1 N := contDiff_one_iff_deriv.2 ⟨diffN, by
    rw [dN]; exact (continuous_const.mul diffN.continuous).add (continuous_const.mul
          diffQ.continuous)⟩
  have c1Q : ContDiff ℝ 1 Q := contDiff_one_iff_deriv.2 ⟨diffQ, by
    rw [dQ]; exact continuous_const.mul diffN.continuous⟩
  refine ⟨?_, ?_⟩
  · have : ContDiff ℝ (1 + 1) N := contDiff_succ_iff_deriv.2 ⟨diffN, fun h => by simp at h, by
      rw [dN]; exact (contDiff_const.mul c1N).add (contDiff_const.mul c1Q)⟩
    rwa [one_add_one_eq_two] at this
  · have : ContDiff ℝ (1 + 1) Q := contDiff_succ_iff_deriv.2 ⟨diffQ, fun h => by simp at h, by
      rw [dQ]; exact contDiff_const.mul c1N⟩
    rwa [one_add_one_eq_two] at this

/-- The Riccati denominator does not vanish on a neighbourhood `(-δ, ∞)` of `[0, ∞)`. -/
theorem exists_riccatiDenominator_ne_zero (hξ : 0 < p.xi) (hρ : |p.rho| ≤ 1)
    (hu : inClosedLaplaceStrip u) (hw : w.re ≤ 0) :
    ∃ δ > 0, ∀ t : ℝ, -δ < t → riccatiDenominator p u w t ≠ 0 := by
  have hcont : Continuous (riccatiDenominator p u w) := (contDiff_riccati_pair p u w).2.continuous
  have h0 : riccatiDenominator p u w 0 ≠ 0 := by
    rw [riccatiDenominator_zero]; exact one_ne_zero
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.continuousAt.eventually_ne h0)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  rcases lt_or_ge t 0 with htn | htp
  · exact hball (by rw [Real.dist_eq, sub_zero, abs_of_neg htn]; linarith)
  · exact riccatiDenominator_ne_zero p u w hξ hρ hu hw t htp

theorem contDiffAt_globalLaplaceD {t : ℝ} (ht : riccatiDenominator p u w t ≠ 0) :
    ContDiffAt ℝ 2 (globalLaplaceD p u w) t := by
  have h := contDiff_riccati_pair p u w
  have hD : globalLaplaceD p u w =
      fun s ↦ riccatiNumerator p u w s * (riccatiDenominator p u w s)⁻¹ := by
    funext s; rw [globalLaplaceD, div_eq_mul_inv]
  rw [hD]
  exact h.1.contDiffAt.mul (h.2.contDiffAt.inv ht)

/-- On `(-δ, ∞)` both global Laplace coefficients are `C²`, and `C' = (r - q) u + κθ D`. -/
theorem contDiffOn_globalLaplace (hξ : 0 < p.xi) (hρ : |p.rho| ≤ 1)
    (hu : inClosedLaplaceStrip u) (hw : w.re ≤ 0) :
    ∃ δ > 0, ContDiffOn ℝ 2 (globalLaplaceD p u w) (Ioi (-δ)) ∧
      ContDiffOn ℝ 2 (globalLaplaceC p u w) (Ioi (-δ)) ∧
      ∀ t ∈ Ioi (-δ), HasDerivAt (globalLaplaceC p u w)
        (laplaceCarry p u + modelA p * globalLaplaceD p u w t) t := by
  obtain ⟨δ, hδ, hQ⟩ := exists_riccatiDenominator_ne_zero p u w hξ hρ hu hw
  have hDon : ContDiffOn ℝ 2 (globalLaplaceD p u w) (Ioi (-δ)) := fun t ht =>
    (contDiffAt_globalLaplaceD p u w (hQ t ht)).contDiffWithinAt
  have hDcont : ContinuousOn (globalLaplaceD p u w) (Ioi (-δ)) := hDon.continuousOn
  have hderiv : ∀ t ∈ Ioi (-δ), HasDerivAt (globalLaplaceC p u w)
      (laplaceCarry p u + modelA p * globalLaplaceD p u w t) t := by
    intro t ht
    have hsub : uIcc 0 t ⊆ Ioi (-δ) := by
      intro x hx
      have := hx.1
      simp only [mem_Ioi] at ht ⊢
      rcases le_total 0 t with h | h
      · rw [min_eq_left h] at this; linarith
      · rw [min_eq_right h] at this; linarith
    have hint : IntervalIntegrable (globalLaplaceD p u w) volume 0 t :=
      (hDcont.mono hsub).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter (globalLaplaceD p u w) (𝓝 t) :=
      hDcont.stronglyMeasurableAtFilter isOpen_Ioi t ht
    have hca : ContinuousAt (globalLaplaceD p u w) t := hDcont.continuousAt (isOpen_Ioi.mem_nhds ht)
    have hI := intervalIntegral.integral_hasDerivAt_right hint hmeas hca
    have hlin : HasDerivAt (fun s : ℝ ↦ laplaceCarry p u * (s : ℂ)) (laplaceCarry p u) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (laplaceCarry p u)
    have := hlin.add (hI.const_mul (modelA p))
    exact this
  refine ⟨δ, hδ, hDon, ?_, hderiv⟩
  have hdiff : DifferentiableOn ℝ (globalLaplaceC p u w) (Ioi (-δ)) := fun t ht =>
    (hderiv t ht).differentiableAt.differentiableWithinAt
  have hdC : ContDiffOn ℝ 1 (deriv (globalLaplaceC p u w)) (Ioi (-δ)) := by
    have h1 : ContDiffOn ℝ 1 (fun t ↦ laplaceCarry p u + modelA p * globalLaplaceD p u w t)
        (Ioi (-δ)) := contDiffOn_const.add (contDiffOn_const.mul (hDon.of_le (by norm_num)))
    exact h1.congr fun t ht => (hderiv t ht).deriv
  have : ContDiffOn ℝ (1 + 1) (globalLaplaceC p u w) (Ioi (-δ)) :=
    (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).2 ⟨hdiff, fun h => by simp at h, hdC⟩
  rwa [one_add_one_eq_two] at this

end Riccati

end CommonAffine
end MathFinLib.Heston
