/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.MovingFrame
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoProcess
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaTime
public import MathFinLib.Probability.Filtering.ZakaiEquation
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Uniqueness for the Zakai equation with a singular control

Let `ν` be an adapted right-continuous control with paths of finite variation. Its jump times are
not restricted and may accumulate. If the initial law has a square integrable density, then the
Zakai equation has at most one solution with values in the finite measures, and at each time the
solution has almost surely a square integrable density.

The method is that of Calvia and Ferrari, who follow Kurtz and Xiong: smooth the solution with a
Gaussian kernel and bound the `L²` norm uniformly in the smoothing. Their Theorem 4.7 assumes that
the jump times of the control do not accumulate. That condition is not needed, for a short reason. A
jump of the control translates the solution, and a translation does not change the `L²` norm, so the
control drops out of the energy identity. The jump times are never listed in order.

The first public written account of this remark, with a proof, is Zhouding Liu's (preprint dated 19
December 2026, on GitHub since 18 December UTC). The Lean proof is by axknxla, later and
independent. Theorem 1.1 there also states that the filter is a solution, quoted from Calvia and
Ferrari, and that its density has càdlàg paths in `L²`. This file has uniqueness, the density at
each fixed time and a bound on its second moment. Liu's uniqueness is among solutions adapted to the
observation; here the solutions may be adapted to any filtration that carries the Brownian family.

## The argument

* Fix a frequency `l`, and let `û_t = ζ_t(exp (i ⟪l, ·⟫))` and `v_t = exp (-i ⟪l, ν_t⟫)`. A jump of
  the control multiplies `û` by a number of modulus one, and the product `v û` does not contain the
  control. This is `movingFrame` for the component `⟪l, ν⟫`.
* By integration by parts the real and the imaginary part of `v û` are Itô processes with
  deterministic initial values. Their second moments give the energy identity at `l`, because
  `|v| = 1` and because `v` cancels in the drift and in the integrands.
* `EnergyIdentity` passes to the smoothed energies and closes the argument with the kernel estimate
  and Gronwall's inequality.

The identity is proved once, for the difference of two solutions with initial laws `ξ₁` and `ξ₂`.
The family of zero measures solves the equation with initial law zero. So `ξ₂ = 0` is the identity
for one solution, and `ξ₁ = ξ₂` is the one for the difference of two solutions.

## Comparison

Liu's first preprint keeps the control in the energy identity of the smoothed solution. The second
(22 December 2026) removes its jumps by a random translation. Here the whole control is removed at
each frequency.

Xiong, Xu and Yang prove uniqueness for the Zakai equation when the coefficients may depend on the
whole path of the observation (Theorem 3.6 of their paper). Moving a solution back by the control
gives an equation of that kind. Their theorem asks for bounded derivatives in space of `b`, `σ` and
`g` up to order `⌊d/2⌋ + 4`, and it holds among solutions with a locally bounded moment of order
`d + 4`. So it does not cover Lipschitz `b` and `σ`, a merely measurable `g`, or an initial law
without moments. They do not mention singular controls.

## What is not proved

* That the unnormalised filter solves the equation, and so that a solution exists. This is
  Theorem 3.4 of Calvia and Ferrari.
* That the densities form a right-continuous process with left limits in `L²`. Their Theorem 4.7
  states it.
* Uniqueness without a square integrable initial density.

## Main results

* `zakaiControl_cos_sin`: the control terms for `cos ⟪l, ·⟫` and `sin ⟪l, ·⟫`.
* `IsZakaiSolution.movingFrame`: the moving frame for a solution, for all times at once.
* `IsZakaiSolution.isItoProcess_frame`: the real and imaginary parts of `v û` are Itô processes.
* `IsZakaiSolution.integral_fourierEnergy_sub`, `IsZakaiSolution.integral_smoothEnergy_sub`: the
  energy identity for the difference of two solutions, at one frequency and for the smoothed norm.
* `isZakaiSolution_zero`: the zero family is a solution with initial law zero.
* `ae_forall_eq_of_isZakaiSolution`: uniqueness, outside one null set for all times.
* `density_of_isZakaiSolution`: the density, with a bound for its second moment.

## References

* [A. Calvia and G. Ferrari, *Nonlinear Filtering of Partially Observed Systems Arising in Singular
  Stochastic Optimal Control*][CalviaFerrari2022], equation (3.8) and Theorem 4.7
* [T. G. Kurtz and J. Xiong, *Particle Representations for a Class of Nonlinear
  SPDEs*][KurtzXiong1999]
* [Z. Liu, *Uniqueness for the Zakai Equation with Accumulating Control Jumps*][Liu2026Zakai],
  Theorem 1.1
* [J. Xiong, W. Xu and Y. Yang, *Uniqueness and Stability of Nonlinear Filtering Equations with
  Unbounded Random Coefficients*][XiongXuYang2026], Theorem 3.6

## Tags

Zakai equation, singular control, nonlinear filtering, uniqueness, energy identity, moving frame,
MSC 60G35, MSC 60H15, MSC 93E11
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology ProbabilityTheory
open Function (leftLim)
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
open MathFinLib.FilteredIto.CommonIto (localItoMod_eq_zero)
open scoped RealInnerProductSpace ENNReal NNReal BoundedContinuousFunction

namespace MathFinLib

/-! ### The control terms along one path -/

section Path

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ν : ℝ≥0 → E}

/-- The integral of the form `g ⟪l, ·⟫` against `dν` is the integral of `g` against the measure of
the component `⟪l, ν⟫`. -/
lemma setIntegral_smul_innerSL (hν : BoundedVariationOn ν univ)
    (hr : ∀ t, ContinuousWithinAt ν (Ici t) t) (l : E)
    (ha : BoundedVariationOn (fun s ↦ ⟪l, ν s⟫) univ) {g : ℝ≥0 → ℝ} {S : Set ℝ≥0}
    (hg : hν.vectorMeasure.IntegrableOn g S) :
    ∫ᵛ s in S, g s • innerSL ℝ l ∂[ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ); hν.vectorMeasure]
      = ∫ᵛ s in S, g s ∂•ha.vectorMeasure := by
  have := FiniteDimensional.completeSpace ℝ E
  have h1 := VectorMeasure.integral_continuousLinearMap_comp
    (B := ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ))
    (C := (ContinuousLinearMap.id ℝ ℝ).smulRight (innerSL ℝ l)) hg
  have h2 := setIntegral_clm_comp hν hr (innerSL ℝ l) ha (ContinuousLinearMap.lsmul ℝ ℝ) hg
  refine (Eq.trans ?_ h1).trans (Eq.trans ?_ h2.symm)
  · rfl
  · congr 1

variable [MeasurableSpace E] [BorelSpace E]

/-- The control terms of the Zakai equation for `cos ⟪l, ·⟫` and `sin ⟪l, ·⟫` are the real and the
imaginary part of the control terms of the moving frame for the component `⟪l, ν⟫`. -/
lemma zakaiControl_cos_sin (hν : BoundedVariationOn ν univ)
    (hr : ∀ t, ContinuousWithinAt ν (Ici t) t) (l : E)
    (ha : BoundedVariationOn (fun s ↦ ⟪l, ν s⟫) univ) {κ : ℝ≥0 → Measure E}
    [∀ s, IsFiniteMeasure (κ s)] {t : ℝ≥0} {w : ℝ≥0 → ℂ} {M : ℝ} (hw : StronglyMeasurable w)
    (hM : ∀ s, ‖w s‖ ≤ M) {um : ℝ≥0 → ℂ}
    (hum : ∀ s, um s = ⟨∫ x, cos ⟪l, x⟫ ∂κ s, ∫ x, sin ⟪l, x⟫ ∂κ s⟩)
    (h : EqOn um w (Ioc 0 t)) :
    (⟨zakaiControl hν κ (fun x ↦ cos ⟪l, x⟫) t,
        zakaiControl hν κ (fun x ↦ sin ⟪l, x⟫) t⟩ : ℂ)
      = Complex.I * (∫ᵛ s in Ioc 0 t \ leftJumpSet fun s ↦ ⟪l, ν s⟫, um s ∂<•ha.vectorMeasure)
        + ∑' s : ↥(Ioc 0 t ∩ leftJumpSet fun s ↦ ⟪l, ν s⟫),
            um s * (Complex.exp (Complex.I * Function.jump (fun s ↦ ⟪l, ν s⟫) s) - 1) := by
  have := FiniteDimensional.completeSpace ℝ E
  have har := continuousWithinAt_inner hr l
  set a : ℝ≥0 → ℝ := fun s ↦ ⟪l, ν s⟫ with ha_def
  have hJ : leftJumpSet a ⊆ leftJumpSet ν := leftJumpSet_inner_subset hν l
  have hcν := countable_leftJumpSet hν
  have hca := countable_leftJumpSet ha
  have hmS : MeasurableSet (Ioc 0 t \ leftJumpSet ν) := measurableSet_Ioc.diff hcν.measurableSet
  have hmS' : MeasurableSet (Ioc 0 t \ leftJumpSet a) := measurableSet_Ioc.diff hca.measurableSet
  -- the jump times of `ν` that are not jump times of `a` do not count
  have hset : ∫ᵛ s in Ioc 0 t \ leftJumpSet a, um s ∂<•ha.vectorMeasure
      = ∫ᵛ s in Ioc 0 t \ leftJumpSet ν, w s ∂<•ha.vectorMeasure := by
    have h0 : ha.vectorMeasure.variation
        ((Ioc 0 t \ leftJumpSet a) \ (Ioc 0 t \ leftJumpSet ν)) = 0 := by
      have hsub : (Ioc 0 t \ leftJumpSet a) \ (Ioc 0 t \ leftJumpSet ν)
          ⊆ ⋃ s ∈ leftJumpSet ν \ leftJumpSet a, {s} := fun s hs ↦ by
        rw [biUnion_of_singleton]
        exact ⟨by_contra fun h ↦ hs.2 ⟨hs.1.1, h⟩, hs.1.2⟩
      refine measure_mono_null hsub ((measure_biUnion_null_iff (hcν.mono sdiff_subset)).2 ?_)
      intro s hs
      have h1 : a.jump s = 0 := by_contra fun h ↦ hs.2 (mem_leftJumpSet_iff.2 h)
      rw [VectorMeasure.variation_apply_singleton, vectorMeasure_singleton_eq_jump ha har, h1]
      simp
    rw [VectorMeasure.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hmS hmS'
      (sdiff_subset_sdiff_right hJ) (by rw [Measure.restrict_eq_zero.2 h0]; simp)]
    exact VectorMeasure.setIntegral_congr_fun fun s hs ↦ h hs.1
  -- the part of the integral
  have hwi : ha.vectorMeasure.IntegrableOn w (Ioc 0 t \ leftJumpSet ν) :=
    (vectorMeasure_integrable_of_bound hw hM).integrableOn
  have hcomp (A : ℂ →L[ℝ] ℝ) :
      A (∫ᵛ s in Ioc 0 t \ leftJumpSet ν, w s ∂<•ha.vectorMeasure)
        = ∫ᵛ s in Ioc 0 t \ leftJumpSet ν, A (w s) ∂•ha.vectorMeasure := by
    rw [VectorMeasure.continuousLinearMap_apply_integral hwi,
      VectorMeasure.integral_continuousLinearMap_comp hwi]
    congr 1
    ext x; simp [mul_comm]
  have hint (A : ℂ →L[ℝ] ℝ) :
      hν.vectorMeasure.IntegrableOn (fun s ↦ A (w s)) (Ioc 0 t \ leftJumpSet ν) :=
    VectorMeasure.Integrable.integrableOn
      (A.integrable_comp (vectorMeasure_integrable_of_bound (μ := hν.vectorMeasure) hw hM))
  have hIc : ∫ᵛ s in Ioc 0 t \ leftJumpSet ν, (∫ x, fderiv ℝ (fun x ↦ cos ⟪l, x⟫) x ∂κ s)
      ∂[ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ); hν.vectorMeasure]
        = -∫ᵛ s in Ioc 0 t \ leftJumpSet ν, (w s).im ∂•ha.vectorMeasure := by
    rw [← VectorMeasure.integral_fun_neg, ← setIntegral_smul_innerSL hν hr l ha
      (g := fun s ↦ -(w s).im) (hint (-Complex.imCLM))]
    refine VectorMeasure.setIntegral_congr_fun fun s hs ↦ ?_
    simp only [fderiv_cos_inner, integral_smul_const, integral_neg, ← h hs.1, hum]
  have hIs : ∫ᵛ s in Ioc 0 t \ leftJumpSet ν, (∫ x, fderiv ℝ (fun x ↦ sin ⟪l, x⟫) x ∂κ s)
      ∂[ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ); hν.vectorMeasure]
        = ∫ᵛ s in Ioc 0 t \ leftJumpSet ν, (w s).re ∂•ha.vectorMeasure := by
    rw [← setIntegral_smul_innerSL hν hr l ha (g := fun s ↦ (w s).re) (hint Complex.reCLM)]
    refine VectorMeasure.setIntegral_congr_fun fun s hs ↦ ?_
    simp only [fderiv_sin_inner, integral_smul_const, ← h hs.1, hum]
  -- the jumps
  let f (s : ℝ≥0) : ℂ := um s * (Complex.exp (Complex.I * a.jump s) - 1)
  have hf (s : ℝ≥0) : (⟨∫ x, (cos ⟪l, x + ν.jump s⟫ - cos ⟪l, x⟫) ∂κ s,
      ∫ x, (sin ⟪l, x + ν.jump s⟫ - sin ⟪l, x⟫) ∂κ s⟩ : ℂ) = f s := by
    have hc : Integrable (fun x ↦ cos ⟪l, x⟫) (κ s) :=
      .of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ abs_cos_le_one _)
    have hs : Integrable (fun x ↦ sin ⟪l, x⟫) (κ s) :=
      .of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ abs_sin_le_one _)
    have he : Complex.exp (Complex.I * a.jump s)
        = ⟨cos ⟪l, ν.jump s⟫, sin ⟪l, ν.jump s⟫⟩ := by
      rw [ha_def, jump_inner hν]
      apply Complex.ext
      · simp [Complex.exp_re]
      · simp [Complex.exp_im]
    have h1 (p q : ℝ) : Integrable (fun x ↦ cos ⟪l, x⟫ * p - sin ⟪l, x⟫ * q) (κ s) :=
      (hc.mul_const p).sub (hs.mul_const q)
    have h2 (p q : ℝ) : Integrable (fun x ↦ sin ⟪l, x⟫ * p + cos ⟪l, x⟫ * q) (κ s) :=
      (hs.mul_const p).add (hc.mul_const q)
    simp only [f, he, hum, inner_add_right, cos_add, sin_add]
    rw [integral_sub (h1 _ _) hc, integral_sub (hc.mul_const _) (hs.mul_const _),
      integral_sub (h2 _ _) hs, integral_add (hs.mul_const _) (hc.mul_const _)]
    simp only [integral_mul_const]
    apply Complex.ext
    · simp; ring
    · simp; ring
  have hsum : HasSum (fun s : ↥(Ioc 0 t ∩ leftJumpSet ν) ↦ f s)
      (∑' s : ↥(Ioc 0 t ∩ leftJumpSet a), f s) := by
    have h1 : Summable fun s : ↥(Ioc 0 t ∩ leftJumpSet a) ↦ f s := by
      refine .of_norm_bounded (((summable_norm_jump ha har).subtype _).mul_left M) fun s ↦ ?_
      simp only [f, h s.2.1, norm_mul]
      exact mul_le_mul (hM s) Real.norm_exp_I_mul_ofReal_sub_one_le (norm_nonneg _)
        ((norm_nonneg _).trans (hM 0))
    have h2 : (Ioc 0 t ∩ leftJumpSet ν).indicator f = (Ioc 0 t ∩ leftJumpSet a).indicator f := by
      ext s
      by_cases hs : s ∈ leftJumpSet a
      · simp [indicator, hs, hJ hs]
      · have h3 : a.jump s = 0 := by_contra fun h ↦ hs (mem_leftJumpSet_iff.2 h)
        simp [hs, f, h3]
    have h3 : HasSum ((Ioc 0 t ∩ leftJumpSet a).indicator f)
        (∑' s : ↥(Ioc 0 t ∩ leftJumpSet a), f s) := hasSum_subtype_iff_indicator.1 h1.hasSum
    rw [← h2] at h3
    exact hasSum_subtype_iff_indicator.2 h3
  have hsum' : HasSum (fun s : ↥(Ioc 0 t ∩ leftJumpSet ν) ↦
      (⟨∫ x, (cos ⟪l, x + ν.jump s⟫ - cos ⟪l, x⟫) ∂κ s,
        ∫ x, (sin ⟪l, x + ν.jump s⟫ - sin ⟪l, x⟫) ∂κ s⟩ : ℂ))
      (∑' s : ↥(Ioc 0 t ∩ leftJumpSet a), f s) := by simpa only [hf] using hsum
  have hre := (Complex.reCLM.hasSum hsum').tsum_eq
  have him := (Complex.imCLM.hasSum hsum').tsum_eq
  have hcr := hcomp Complex.reCLM
  have hci := hcomp Complex.imCLM
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him hcr hci
  rw [hset]
  apply Complex.ext
  · simp only [zakaiControl, hIc, hre, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      hci, zero_mul, one_mul, zero_sub]
    rfl
  · simp only [zakaiControl, hIs, him, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      hcr, zero_mul, one_mul, zero_add]
    rfl

/-- The moving frame for a family `ζ` of measures with left limits `ζm`, along one path of
the control. Suppose that `ζ_t(cos ⟪l, ·⟫)` and `ζ_t(sin ⟪l, ·⟫)` are continuous paths `Xc` and `Xs`
plus the control terms of the Zakai equation. Then the real and the imaginary part of
`exp (-i ⟪l, ν_t⟫) ζ_t(exp (i ⟪l, ·⟫))` contain the control only through `v = cos ⟪l, ν⟫` and
`v = sin ⟪l, ν⟫` in terms `v_t X_t - ∫ X dv`. -/
theorem movingFrame_zakaiControl (hν : BoundedVariationOn ν univ)
    (hr : ∀ t, ContinuousWithinAt ν (Ici t) t) (l : E)
    (hc : BoundedVariationOn (fun s ↦ cos ⟪l, ν s⟫) univ)
    (hs : BoundedVariationOn (fun s ↦ sin ⟪l, ν s⟫) univ) {T : ℝ≥0} {ζ ζm : ℝ≥0 → Measure E}
    [∀ s, IsFiniteMeasure (ζm s)] {Xc Xs : ℝ≥0 → ℝ}
    (hXc : ContinuousOn Xc (Icc 0 T)) (hXs : ContinuousOn Xs (Icc 0 T))
    (hζr : ∀ f : E →ᵇ ℝ, ∀ t, ContinuousWithinAt (fun s ↦ ∫ x, f x ∂ζ s) (Ici t) t)
    (hζl : ∀ f : E →ᵇ ℝ, ∀ t, 0 < t →
      Tendsto (fun s ↦ ∫ x, f x ∂ζ s) (𝓝[<] t) (𝓝 (∫ x, f x ∂ζm t)))
    (hζc : ∀ t ≤ T, ∫ x, cos ⟪l, x⟫ ∂ζ t
      = Xc t + zakaiControl hν ζm (fun x ↦ cos ⟪l, x⟫) t)
    (hζs : ∀ t ≤ T, ∫ x, sin ⟪l, x⟫ ∂ζ t
      = Xs t + zakaiControl hν ζm (fun x ↦ sin ⟪l, x⟫) t) {t : ℝ≥0} (ht : t ≤ T) :
    cos ⟪l, ν t⟫ * ∫ x, cos ⟪l, x⟫ ∂ζ t + sin ⟪l, ν t⟫ * ∫ x, sin ⟪l, x⟫ ∂ζ t
        = (cos ⟪l, ν t⟫ * Xc t - ∫ᵛ s in Ioc 0 t, Xc s ∂•hc.vectorMeasure)
          + (sin ⟪l, ν t⟫ * Xs t - ∫ᵛ s in Ioc 0 t, Xs s ∂•hs.vectorMeasure) ∧
      cos ⟪l, ν t⟫ * ∫ x, sin ⟪l, x⟫ ∂ζ t - sin ⟪l, ν t⟫ * ∫ x, cos ⟪l, x⟫ ∂ζ t
        = (cos ⟪l, ν t⟫ * Xs t - ∫ᵛ s in Ioc 0 t, Xs s ∂•hc.vectorMeasure)
          - (sin ⟪l, ν t⟫ * Xc t - ∫ᵛ s in Ioc 0 t, Xc s ∂•hs.vectorMeasure) := by
  have ha := boundedVariationOn_inner hν l
  let fc : E →ᵇ ℝ := .ofNormedAddCommGroup (fun x ↦ cos ⟪l, x⟫) (by fun_prop) 1
    fun x ↦ abs_cos_le_one _
  let fs : E →ᵇ ℝ := .ofNormedAddCommGroup (fun x ↦ sin ⟪l, x⟫) (by fun_prop) 1
    fun x ↦ abs_sin_le_one _
  have hmk (F : Filter ℝ≥0) {p q : ℝ≥0 → ℝ} {x y : ℝ} (hp : Tendsto p F (𝓝 x))
      (hq : Tendsto q F (𝓝 y)) : Tendsto (fun s ↦ (⟨p s, q s⟩ : ℂ)) F (𝓝 ⟨x, y⟩) := by
    simp only [Complex.mk_eq_add_mul_I]
    exact ((Complex.continuous_ofReal.tendsto x).comp hp).add
      (((Complex.continuous_ofReal.tendsto y).comp hq).mul_const _)
  let u (s : ℝ≥0) : ℂ := ⟨∫ x, cos ⟪l, x⟫ ∂ζ s, ∫ x, sin ⟪l, x⟫ ∂ζ s⟩
  let um (s : ℝ≥0) : ℂ := ⟨∫ x, cos ⟪l, x⟫ ∂ζm s, ∫ x, sin ⟪l, x⟫ ∂ζm s⟩
  have hur (t : ℝ≥0) : ContinuousWithinAt u (Ici t) t := hmk _ (hζr fc t) (hζr fs t)
  have hul (t : ℝ≥0) (h : 0 < t) : Tendsto u (𝓝[<] t) (𝓝 (um t)) :=
    hmk _ (hζl fc t h) (hζl fs t h)
  obtain ⟨w, M, hw, hwM, -, hwum⟩ := exists_bounded_leftLimit hur hul T
  exact movingFrame_re_im ha (continuousWithinAt_inner hr l) hc hs hXc hXs hur hul (fun t ht ↦ by
    rw [add_assoc, ← zakaiControl_cos_sin hν hr l ha hw hwM (fun _ ↦ rfl)
      (hwum.mono (Ioc_subset_Ioc_right ht))]
    apply Complex.ext
    · exact hζc t ht
    · exact hζs t ht) ht

end Path

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι] {J : Type*} [Fintype J] {Lb Lσ : ℝ≥0} {Kb Kσ Cg : ℝ}

/-! ### Fourier coefficients of a difference of measures -/

omit [FiniteDimensional ℝ E] in
/-- The energy at one frequency of a difference of finite measures. -/
private lemma fourierEnergy_sub (ζ η : Measure E) [IsFiniteMeasure ζ] [IsFiniteMeasure η] (l : E) :
    fourierEnergy l (ζ.toSignedMeasure - η.toSignedMeasure)
      = (∫ x, cos ⟪l, x⟫ ∂ζ - ∫ x, cos ⟪l, x⟫ ∂η) ^ 2
        + (∫ x, sin ⟪l, x⟫ ∂ζ - ∫ x, sin ⟪l, x⟫ ∂η) ^ 2 := by
  rw [fourierEnergy, integral_sub_toSignedMeasure ζ η (f := fun x ↦ cos ⟪l, x⟫)
      (Continuous.stronglyMeasurable (by fun_prop)) (C := 1) fun _ ↦ abs_cos_le_one _,
    integral_sub_toSignedMeasure ζ η (f := fun x ↦ sin ⟪l, x⟫)
      (Continuous.stronglyMeasurable (by fun_prop)) (C := 1) fun _ ↦ abs_sin_le_one _]

/-- The drift of the energy at one frequency for a difference of finite measures, in coordinates. -/
private lemma fourierForm_sub {b : E → E} {σ : E → PiLp 2 fun _ : ι ↦ E}
    {g : E → EuclideanSpace ℝ J} (h : ZakaiCoeffBounds b σ g Lb Lσ Kb Kσ Cg) (ζ η : Measure E)
    [IsFiniteMeasure ζ] [IsFiniteMeasure η] (l : E) :
    fourierForm l b σ g (ζ.toSignedMeasure - η.toSignedMeasure)
      = 2 * ((∫ x, cos ⟪l, x⟫ ∂ζ - ∫ x, cos ⟪l, x⟫ ∂η)
            * (∫ x, generatorCos l b σ x ∂ζ - ∫ x, generatorCos l b σ x ∂η)
          + (∫ x, sin ⟪l, x⟫ ∂ζ - ∫ x, sin ⟪l, x⟫ ∂η)
            * (∫ x, generatorSin l b σ x ∂ζ - ∫ x, generatorSin l b σ x ∂η))
        + ∑ j, (∫ x, cos ⟪l, x⟫ * g x j ∂ζ - ∫ x, cos ⟪l, x⟫ * g x j ∂η) ^ 2
        + ∑ j, (∫ x, sin ⟪l, x⟫ * g x j ∂ζ - ∫ x, sin ⟪l, x⟫ * g x j ∂η) ^ 2 := by
  have hb := h.lipschitz_b.continuous.measurable
  have hσ := h.lipschitz_σ.continuous.measurable
  have hσk (k : ι) : Measurable fun y ↦ σ y k := by fun_prop
  have hg := h.measurable_g
  have hgc : StronglyMeasurable (generatorCos l b σ) := by
    unfold generatorCos
    exact Measurable.stronglyMeasurable (by fun_prop)
  have hgs : StronglyMeasurable (generatorSin l b σ) := by
    unfold generatorSin
    exact Measurable.stronglyMeasurable (by fun_prop)
  -- the vector-valued integrals, in coordinates
  have hvec {φ : E → ℝ} (hφ : Continuous φ) (h1 : ∀ x, |φ x| ≤ 1) :
      ‖∫ᵛ y, φ y • g y ∂<•(ζ.toSignedMeasure - η.toSignedMeasure)‖ ^ 2
        = ∑ j, (∫ x, φ x * g x j ∂ζ - ∫ x, φ x * g x j ∂η) ^ 2 := by
    have hm : Measurable fun y ↦ φ y • g y := hφ.measurable.smul hg
    have hC (y : E) : ‖φ y • g y‖ ≤ Cg := by
      rw [norm_smul, norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (h1 y)).trans (h.norm_g_le y)
    have hcomp (κ : Measure E) [IsFiniteMeasure κ] (j : J) :
        (∫ y, φ y • g y ∂κ) j = ∫ x, φ x * g x j ∂κ := by
      have hi : Integrable (fun y ↦ φ y • g y) κ :=
        .of_bound hm.aestronglyMeasurable Cg (ae_of_all _ hC)
      simpa using ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hi).symm
    rw [integral_sub_toSignedMeasure ζ η hm.stronglyMeasurable hC, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.sub_apply, hcomp, hcomp, norm_eq_abs, sq_abs]
  rw [fourierForm, integral_sub_toSignedMeasure ζ η (f := fun x ↦ cos ⟪l, x⟫)
      (Continuous.stronglyMeasurable (by fun_prop)) (C := 1) fun _ ↦ abs_cos_le_one _,
    integral_sub_toSignedMeasure ζ η (f := fun x ↦ sin ⟪l, x⟫)
      (Continuous.stronglyMeasurable (by fun_prop)) (C := 1) fun _ ↦ abs_sin_le_one _,
    integral_sub_toSignedMeasure ζ η hgc fun y ↦ (h.abs_generatorCos_le l y).1,
    integral_sub_toSignedMeasure ζ η hgs fun y ↦ (h.abs_generatorCos_le l y).2,
    hvec (by fun_prop) fun _ ↦ abs_cos_le_one _, hvec (by fun_prop) fun _ ↦ abs_sin_le_one _]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ P} {T : ℝ≥0}
  {b : ℝ≥0 → Ω → E → E} {σ : ℝ≥0 → Ω → E → PiLp 2 fun _ : ι ↦ E}
  {g : ℝ≥0 → Ω → E → EuclideanSpace ℝ J} {ν : ℝ≥0 → Ω → E}
  {hν : ∀ ω, BoundedVariationOn (fun s ↦ ν s ω) univ}

/-! ### The drift terms of a solution -/

section Solution
variable {ξ : Measure E} {ζ ζm : ℝ≥0 → Ω → Measure E}

omit [FiniteDimensional ℝ E] in
private lemma measurable_generatorCos {X : Type*} [mX : MeasurableSpace X] {b : X → E → E}
    {σ : X → E → PiLp 2 fun _ : ι ↦ E} (hb : Measurable fun p : X × E ↦ b p.1 p.2)
    (hσ : Measurable fun p : X × E ↦ σ p.1 p.2) (l : E) :
    Measurable fun p : X × E ↦ generatorCos l (b p.1) (σ p.1) p.2 := by
  unfold generatorCos
  fun_prop

omit [FiniteDimensional ℝ E] in
private lemma measurable_generatorSin {X : Type*} [mX : MeasurableSpace X] {b : X → E → E}
    {σ : X → E → PiLp 2 fun _ : ι ↦ E} (hb : Measurable fun p : X × E ↦ b p.1 p.2)
    (hσ : Measurable fun p : X × E ↦ σ p.1 p.2) (l : E) :
    Measurable fun p : X × E ↦ generatorSin l (b p.1) (σ p.1) p.2 := by
  unfold generatorSin
  fun_prop

variable [∀ t ω, IsFiniteMeasure (ζ t ω)] [∀ t ω, IsFiniteMeasure (ζm t ω)]

/-- The integrals of a bounded, jointly measurable, adapted family of functions against a solution
form a drift. -/
theorem IsZakaiSolution.isSquareIntegrableDrift (h : IsZakaiSolution hB T b σ g hν ξ ζ ζm)
    (hS : ZakaiSetting B ℱ b σ g ν Lb Lσ Kb Kσ Cg) {F : ℝ≥0 → Ω → E → ℝ}
    (hF : Measurable fun p : (ℝ≥0 × Ω) × E ↦ F p.1.1 p.1.2 p.2)
    (hFa : ∀ t, Measurable[(ℱ t).prod inferInstance] fun p : Ω × E ↦ F t p.1 p.2) {C : ℝ}
    (hC : ∀ s ω x, |F s ω x| ≤ C) :
    IsSquareIntegrableDrift ℱ P T fun s ω ↦ ∫ x, F s ω x ∂ζ s ω := by
  have hm : Measurable fun p : ℝ≥0 × Ω ↦ ∫ x, F p.1 p.2 x ∂ζ p.1 p.2 :=
    (stronglyMeasurable_integral_measure h.measurable_uncurry
      (f := fun p : ℝ≥0 × Ω ↦ F p.1 p.2) hF.stronglyMeasurable).measurable
  have hb (s : ℝ≥0) (ω : Ω) : |∫ x, F s ω x ∂ζ s ω| ≤ C * (ζ s ω).real univ := by
    simpa only [norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := ζ s ω)
      (f := F s ω) (C := C) (ae_of_all _ (hC s ω))
  refine ⟨hm, fun s ↦ (@stronglyMeasurable_integral_measure _ _ (ℱ s) _ _ _ _ _ (h.adapted s) _
    (F s) (hFa s).stronglyMeasurable).measurable,
    fun ω t ↦ ?_, ?_⟩
  · obtain ⟨K, hK⟩ := h.exists_mass_le ω t
    refine Measure.integrableOn_of_bounded (M := |C| * K) ?_
      (hm.comp measurable_prodMk_right).aestronglyMeasurable ?_
    · rw [timeMeasure_Ioc]
      exact ENNReal.ofReal_ne_top
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_)
      exact (hb s ω).trans (mul_le_mul (le_abs_self C) (hK s (Ioc_subset_Icc_self hs))
        measureReal_nonneg (abs_nonneg C))
  · refine lt_of_le_of_lt (lintegral_mono fun ω ↦ lintegral_mono
      (g := fun s ↦ ENNReal.ofReal (C ^ 2) * ζ s ω univ ^ 2) fun s ↦ ?_) ?_
    · simp only
      rw [← ofReal_measureReal (μ := ζ s ω) (s := univ), ← ENNReal.ofReal_pow
        measureReal_nonneg, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, ← sq_abs]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hb s ω) 2)
    · simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h.lintegral_lintegral_mass_sq_lt_top hS)

section drifts
variable (h : IsZakaiSolution hB T b σ g hν ξ ζ ζm)
  (hS : ZakaiSetting B ℱ b σ g ν Lb Lσ Kb Kσ Cg) (l : E)
include h hS

/-- The drift `ζ_s(A_s cos ⟪l, ·⟫)`. -/
theorem IsZakaiSolution.isSquareIntegrableDrift_generatorCos :
    IsSquareIntegrableDrift ℱ P T fun s ω ↦ ∫ x, generatorCos l (b s ω) (σ s ω) x ∂ζ s ω :=
  h.isSquareIntegrableDrift hS
    (measurable_generatorCos (b := fun p : ℝ≥0 × Ω ↦ b p.1 p.2) (σ := fun p ↦ σ p.1 p.2)
      hS.measurable_drift hS.measurable_diffusion l)
    (fun t ↦ measurable_generatorCos (mX := ℱ t) (hS.adapted_drift t) (hS.adapted_diffusion t) l)
    fun s ω x ↦ ((hS.bounds s ω).abs_generatorCos_le l x).1

/-- The drift `ζ_s(A_s sin ⟪l, ·⟫)`. -/
theorem IsZakaiSolution.isSquareIntegrableDrift_generatorSin :
    IsSquareIntegrableDrift ℱ P T fun s ω ↦ ∫ x, generatorSin l (b s ω) (σ s ω) x ∂ζ s ω :=
  h.isSquareIntegrableDrift hS
    (measurable_generatorSin (b := fun p : ℝ≥0 × Ω ↦ b p.1 p.2) (σ := fun p ↦ σ p.1 p.2)
      hS.measurable_drift hS.measurable_diffusion l)
    (fun t ↦ measurable_generatorSin (mX := ℱ t) (hS.adapted_drift t) (hS.adapted_diffusion t) l)
    fun s ω x ↦ ((hS.bounds s ω).abs_generatorCos_le l x).2

/-- The drift `ζ_s(A_s cos ⟪l, ·⟫)`, written as in the field `equation` of `IsZakaiSolution`. -/
theorem IsZakaiSolution.isSquareIntegrableDrift_zakaiGenerator_cos :
    IsSquareIntegrableDrift ℱ P T fun s ω ↦
      ∫ x, zakaiGenerator (b s ω) (σ s ω) (fun x ↦ cos ⟪l, x⟫) x ∂ζ s ω := by
  simpa only [zakaiGenerator_cos] using h.isSquareIntegrableDrift_generatorCos hS l

/-- The drift `ζ_s(A_s sin ⟪l, ·⟫)`, written as in the field `equation` of `IsZakaiSolution`. -/
theorem IsZakaiSolution.isSquareIntegrableDrift_zakaiGenerator_sin :
    IsSquareIntegrableDrift ℱ P T fun s ω ↦
      ∫ x, zakaiGenerator (b s ω) (σ s ω) (fun x ↦ sin ⟪l, x⟫) x ∂ζ s ω := by
  simpa only [zakaiGenerator_sin] using h.isSquareIntegrableDrift_generatorSin hS l

/-- The process `ζ_s(cos ⟪l, ·⟫)` has the same four properties. -/
theorem IsZakaiSolution.isSquareIntegrableDrift_cos :
    IsSquareIntegrableDrift ℱ P T fun s ω ↦ ∫ x, cos ⟪l, x⟫ ∂ζ s ω := by
  have hc : Measurable fun x : E ↦ cos ⟪l, x⟫ := by fun_prop
  exact h.isSquareIntegrableDrift hS (F := fun _ _ x ↦ cos ⟪l, x⟫) (hc.comp measurable_snd)
    (fun t ↦ hc.comp (@measurable_snd Ω E (ℱ t) _)) fun _ _ x ↦ abs_cos_le_one _

/-- The process `ζ_s(sin ⟪l, ·⟫)` has the same four properties. -/
theorem IsZakaiSolution.isSquareIntegrableDrift_sin :
    IsSquareIntegrableDrift ℱ P T fun s ω ↦ ∫ x, sin ⟪l, x⟫ ∂ζ s ω := by
  have hc : Measurable fun x : E ↦ sin ⟪l, x⟫ := by fun_prop
  exact h.isSquareIntegrableDrift hS (F := fun _ _ x ↦ sin ⟪l, x⟫) (hc.comp measurable_snd)
    (fun t ↦ hc.comp (@measurable_snd Ω E (ℱ t) _)) fun _ _ x ↦ abs_sin_le_one _

end drifts

/-! ### The moving frame as an Itô process -/

omit [∀ t ω, IsFiniteMeasure (ζ t ω)] in
/-- **The moving frame for a solution.** Let `Xc` and `Xs` be the initial value, the drift and the
stochastic integrals in the Zakai equation for `cos ⟪l, ·⟫` and for `sin ⟪l, ·⟫`, without the
control terms. For almost every outcome and all `t ≤ T`, the real and the imaginary part of
`exp (-i ⟪l, ν_t⟫) ζ_t(exp (i ⟪l, ·⟫))` are a sum and a difference of terms `v_t X_t - ∫ X dv`, with
`v` one of `cos ⟪l, ν⟫`, `sin ⟪l, ν⟫` and `X` one of `Xc`, `Xs`. The drift is assumed to be
integrable in time. -/
theorem IsZakaiSolution.movingFrame (h : IsZakaiSolution hB T b σ g hν ξ ζ ζm)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hr : ∀ ω t, ContinuousWithinAt (fun s ↦ ν s ω) (Ici t) t) (l : E)
    (hc : ∀ ω, BoundedVariationOn (fun s ↦ cos ⟪l, ν s ω⟫) univ)
    (hs : ∀ ω, BoundedVariationOn (fun s ↦ sin ⟪l, ν s ω⟫) univ)
    (hαc : ∀ ω, IntegrableOn (fun s ↦ ∫ x, zakaiGenerator (b s ω) (σ s ω)
      (fun x ↦ cos ⟪l, x⟫) x ∂ζ s ω) (Ioc 0 T) timeMeasure)
    (hαs : ∀ ω, IntegrableOn (fun s ↦ ∫ x, zakaiGenerator (b s ω) (σ s ω)
      (fun x ↦ sin ⟪l, x⟫) x ∂ζ s ω) (Ioc 0 T) timeMeasure) :
    let Xc := fun s ω ↦ ∫ x, cos ⟪l, x⟫ ∂ζ 0 ω
      + ∫ r in Ioc 0 s, ∫ x, zakaiGenerator (b r ω) (σ r ω) (fun x ↦ cos ⟪l, x⟫) x
          ∂ζ r ω ∂timeMeasure
      + ∑ j, localItoMod (hB.filtered j) (h.square_integrable _ (isZakaiTest_cos l) j) s ω
    let Xs := fun s ω ↦ ∫ x, sin ⟪l, x⟫ ∂ζ 0 ω
      + ∫ r in Ioc 0 s, ∫ x, zakaiGenerator (b r ω) (σ r ω) (fun x ↦ sin ⟪l, x⟫) x
          ∂ζ r ω ∂timeMeasure
      + ∑ j, localItoMod (hB.filtered j) (h.square_integrable _ (isZakaiTest_sin l) j) s ω
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      cos ⟪l, ν t ω⟫ * ∫ x, cos ⟪l, x⟫ ∂ζ t ω
          + sin ⟪l, ν t ω⟫ * ∫ x, sin ⟪l, x⟫ ∂ζ t ω
        = (cos ⟪l, ν t ω⟫ * Xc t ω - ∫ᵛ s in Ioc 0 t, Xc s ω ∂•(hc ω).vectorMeasure)
          + (sin ⟪l, ν t ω⟫ * Xs t ω - ∫ᵛ s in Ioc 0 t, Xs s ω ∂•(hs ω).vectorMeasure) ∧
      cos ⟪l, ν t ω⟫ * ∫ x, sin ⟪l, x⟫ ∂ζ t ω
          - sin ⟪l, ν t ω⟫ * ∫ x, cos ⟪l, x⟫ ∂ζ t ω
        = (cos ⟪l, ν t ω⟫ * Xs t ω - ∫ᵛ s in Ioc 0 t, Xs s ω ∂•(hc ω).vectorMeasure)
          - (sin ⟪l, ν t ω⟫ * Xc t ω - ∫ᵛ s in Ioc 0 t, Xc s ω ∂•(hs ω).vectorMeasure) := by
  intro Xc Xs
  filter_upwards [h.equation _ (isZakaiTest_cos l), h.equation _ (isZakaiTest_sin l),
    ae_all_iff.2 fun j ↦ localItoMod_continuousOn (hB.filtered j) (hBc j)
      (h.square_integrable _ (isZakaiTest_cos l) j),
    ae_all_iff.2 fun j ↦ localItoMod_continuousOn (hB.filtered j) (hBc j)
      (h.square_integrable _ (isZakaiTest_sin l) j)] with ω h1 h2 h3 h4 t ht
  have hXc : ContinuousOn (fun s ↦ Xc s ω) (Icc 0 T) :=
    (continuousOn_const.add (AdaptedDrift.continuousOn_setIntegral_Ioc (hαc ω))).add
      (continuousOn_finsetSum _ fun j _ ↦ h3 j)
  have hXs : ContinuousOn (fun s ↦ Xs s ω) (Icc 0 T) :=
    (continuousOn_const.add (AdaptedDrift.continuousOn_setIntegral_Ioc (hαs ω))).add
      (continuousOn_finsetSum _ fun j _ ↦ h4 j)
  exact movingFrame_zakaiControl (hν ω) (hr ω) l (hc ω) (hs ω) (ζ := (ζ · ω)) (ζm := (ζm · ω))
    hXc hXs (h.right_continuous ω) (h.left_limit ω) h1 h2 ht

end Solution

/-- **The moving frame is an Itô process with deterministic initial value.** For a solution `ζ` with
initial law `ξ`, the real and the imaginary part of `exp (-i ⟪l, ν_t⟫) ζ_t(exp (i ⟪l, ·⟫))` are Itô
processes that start from the real and the imaginary part of `ξ(exp (i ⟪l, ·⟫))`. -/
theorem IsZakaiSolution.isItoProcess_frame {ξ : Measure E} [IsFiniteMeasure ξ]
    {ζ ζm : ℝ≥0 → Ω → Measure E} [∀ t ω, IsFiniteMeasure (ζ t ω)]
    [∀ t ω, IsFiniteMeasure (ζm t ω)] (h : IsZakaiSolution hB T b σ g hν ξ ζ ζm)
    (hS : ZakaiSetting B ℱ b σ g ν Lb Lσ Kb Kσ Cg) (l : E) :
    IsItoProcess hB T (fun _ ↦ ∫ x, cos ⟪l, x⟫ ∂ξ)
        (fun s ω ↦ cos ⟪l, ν s ω⟫ * ∫ x, generatorCos l (b s ω) (σ s ω) x ∂ζ s ω
          + sin ⟪l, ν s ω⟫ * ∫ x, generatorSin l (b s ω) (σ s ω) x ∂ζ s ω)
        (fun j s ω ↦ cos ⟪l, (ν · ω).leftLim s⟫ * ∫ x, cos ⟪l, x⟫ * g s ω x j ∂ζm s ω
          + sin ⟪l, (ν · ω).leftLim s⟫ * ∫ x, sin ⟪l, x⟫ * g s ω x j ∂ζm s ω)
        (fun t ω ↦ cos ⟪l, ν t ω⟫ * ∫ x, cos ⟪l, x⟫ ∂ζ t ω
          + sin ⟪l, ν t ω⟫ * ∫ x, sin ⟪l, x⟫ ∂ζ t ω) ∧
      IsItoProcess hB T (fun _ ↦ ∫ x, sin ⟪l, x⟫ ∂ξ)
        (fun s ω ↦ cos ⟪l, ν s ω⟫ * ∫ x, generatorSin l (b s ω) (σ s ω) x ∂ζ s ω
          - sin ⟪l, ν s ω⟫ * ∫ x, generatorCos l (b s ω) (σ s ω) x ∂ζ s ω)
        (fun j s ω ↦ cos ⟪l, (ν · ω).leftLim s⟫ * ∫ x, sin ⟪l, x⟫ * g s ω x j ∂ζm s ω
          - sin ⟪l, (ν · ω).leftLim s⟫ * ∫ x, cos ⟪l, x⟫ * g s ω x j ∂ζm s ω)
        (fun t ω ↦ cos ⟪l, ν t ω⟫ * ∫ x, sin ⟪l, x⟫ ∂ζ t ω
          - sin ⟪l, ν t ω⟫ * ∫ x, cos ⟪l, x⟫ ∂ζ t ω) := by
  have hBc := hS.brownian_continuous
  have hr := hS.right_continuous_control
  have hbv ω := boundedVariationOn_inner (hν ω) l
  have ha (s : ℝ≥0) : Measurable[ℱ s] fun ω ↦ ⟪l, ν s ω⟫ :=
    (by fun_prop : Measurable fun x : E ↦ ⟪l, x⟫).comp (hS.adapted_control s)
  -- integration by parts for one function of the control and one test function
  have key {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ1 : ∀ x, |φ x| ≤ 1)
      (hφv : ∀ ω, BoundedVariationOn (fun s ↦ φ ⟪l, ν s ω⟫) univ) {ψ : E → ℝ} (hψ : IsZakaiTest ψ)
      (hψ1 : ∀ x, |ψ x| ≤ 1) (hd : IsSquareIntegrableDrift ℱ P T fun s ω ↦
        ∫ x, zakaiGenerator (b s ω) (σ s ω) ψ x ∂ζ s ω) := by
    have := FiniteDimensional.completeSpace ℝ E
    have hl (ω : Ω) (s : ℝ≥0) := leftLim_comp_of_continuous (φ := fun x ↦ φ ⟪l, x⟫)
      (hφ.comp (innerSL ℝ l).continuous) ((hν ω).tendsto_leftLim s)
    simpa only [hl] using
      isItoProcess_mul_sub_integral (hB := hB) (c := fun ω ↦ ∫ x, ψ x ∂ζ 0 ω)
        (v := fun s ω ↦ φ ⟪l, ν s ω⟫) hBc hd (h.square_integrable ψ hψ)
        (h.lintegral_energy_lt_top hS hψ.contDiff.continuous.measurable hψ1) hφv
        (fun s ↦ hφ.measurable.comp (ha s)) (fun s ω ↦ hφ1 _)
        (fun ω s ↦ hφ.continuousAt.comp_continuousWithinAt (continuousWithinAt_inner (hr ω) l s))
  have hcos ω := boundedVariationOn_cos (hbv ω)
  have hsin ω := boundedVariationOn_sin (hbv ω)
  have hdc := h.isSquareIntegrableDrift_zakaiGenerator_cos hS l
  have hds := h.isSquareIntegrableDrift_zakaiGenerator_sin hS l
  have hcc := key continuous_cos abs_cos_le_one hcos (isZakaiTest_cos l)
    (fun _ ↦ abs_cos_le_one _) hdc
  have hcs := key continuous_cos abs_cos_le_one hcos (isZakaiTest_sin l)
    (fun _ ↦ abs_sin_le_one _) hds
  have hsc := key continuous_sin abs_sin_le_one hsin (isZakaiTest_cos l)
    (fun _ ↦ abs_cos_le_one _) hdc
  have hss := key continuous_sin abs_sin_le_one hsin (isZakaiTest_sin l)
    (fun _ ↦ abs_sin_le_one _) hds
  have hF := h.movingFrame hBc hr l hcos hsin (fun ω ↦ hdc.integrableOn ω T)
    fun ω ↦ hds.integrableOn ω T
  have hP := (hcc.add hBc hss).congr (c₂ := fun _ ↦ ∫ x, cos ⟪l, x⟫ ∂ξ)
    (w₂ := fun t ω ↦ cos ⟪l, ν t ω⟫ * ∫ x, cos ⟪l, x⟫ ∂ζ t ω
      + sin ⟪l, ν t ω⟫ * ∫ x, sin ⟪l, x⟫ ∂ζ t ω) ?_
    fun t ht ↦ hF.mono fun ω hω ↦ (hω t ht).1
  · have hQ := (hcs.sub hBc hsc).congr (c₂ := fun _ ↦ ∫ x, sin ⟪l, x⟫ ∂ξ)
      (w₂ := fun t ω ↦ cos ⟪l, ν t ω⟫ * ∫ x, sin ⟪l, x⟫ ∂ζ t ω
        - sin ⟪l, ν t ω⟫ * ∫ x, cos ⟪l, x⟫ ∂ζ t ω) ?_
      fun t ht ↦ hF.mono fun ω hω ↦ (hω t ht).2
    · simp only [zakaiGenerator_cos, zakaiGenerator_sin] at hP hQ
      exact ⟨hP, hQ⟩
    · filter_upwards [h.initial] with ω hω
      rw [hω, (integral_cos_sin_map_add ξ l (ν 0 ω)).1, (integral_cos_sin_map_add ξ l (ν 0 ω)).2]
      linear_combination (∫ x, sin ⟪l, x⟫ ∂ξ) * sin_sq_add_cos_sq ⟪l, ν 0 ω⟫
  · filter_upwards [h.initial] with ω hω
    rw [hω, (integral_cos_sin_map_add ξ l (ν 0 ω)).1, (integral_cos_sin_map_add ξ l (ν 0 ω)).2]
    linear_combination (∫ x, cos ⟪l, x⟫ ∂ξ) * sin_sq_add_cos_sq ⟪l, ν 0 ω⟫

/-- The real and the imaginary part of the moving frame are jointly measurable, adapted and square
integrable in time and probability. -/
private lemma IsZakaiSolution.isSquareIntegrableDrift_frame {ξ : Measure E}
    {ζ ζm : ℝ≥0 → Ω → Measure E} [∀ t ω, IsFiniteMeasure (ζ t ω)]
    [∀ t ω, IsFiniteMeasure (ζm t ω)] (h : IsZakaiSolution hB T b σ g hν ξ ζ ζm)
    (hS : ZakaiSetting B ℱ b σ g ν Lb Lσ Kb Kσ Cg) (l : E) :
    IsSquareIntegrableDrift ℱ P T (fun t ω ↦ cos ⟪l, ν t ω⟫ * ∫ x, cos ⟪l, x⟫ ∂ζ t ω
        + sin ⟪l, ν t ω⟫ * ∫ x, sin ⟪l, x⟫ ∂ζ t ω) ∧
      IsSquareIntegrableDrift ℱ P T (fun t ω ↦ cos ⟪l, ν t ω⟫ * ∫ x, sin ⟪l, x⟫ ∂ζ t ω
        - sin ⟪l, ν t ω⟫ * ∫ x, cos ⟪l, x⟫ ∂ζ t ω) := by
  have hm : Measurable fun p : ℝ≥0 × Ω ↦ ⟪l, ν p.1 p.2⟫ :=
    measurable_const.inner hS.measurable_control
  have ha (s : ℝ≥0) : Measurable[ℱ s] fun ω ↦ ⟪l, ν s ω⟫ :=
    (by fun_prop : Measurable fun x : E ↦ ⟪l, x⟫).comp (hS.adapted_control s)
  have key {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ1 : ∀ x, |φ x| ≤ 1) {α : ℝ≥0 → Ω → ℝ}
      (hα : IsSquareIntegrableDrift ℱ P T α) :
      IsSquareIntegrableDrift ℱ P T fun s ω ↦ φ ⟪l, ν s ω⟫ * α s ω :=
    hα.bdd_mul (v := fun s ω ↦ φ ⟪l, ν s ω⟫) (hφ.measurable.comp hm)
      (fun s ↦ hφ.measurable.comp (ha s)) (fun s ω ↦ hφ1 _)
  have hc := h.isSquareIntegrableDrift_cos hS l
  have hs := h.isSquareIntegrableDrift_sin hS l
  refine ⟨(key continuous_cos abs_cos_le_one hc).add (key continuous_sin abs_sin_le_one hs), ?_⟩
  exact (key continuous_cos abs_cos_le_one hs).sub (key continuous_sin abs_sin_le_one hc)

/-! ### The energy identity -/

/-- **The energy identity at one frequency for the difference of two solutions**, with initial laws
`ξ₁` and `ξ₂` that may be different. -/
theorem IsZakaiSolution.integral_fourierEnergy_sub {ξ₁ ξ₂ : Measure E} [IsFiniteMeasure ξ₁]
    [IsFiniteMeasure ξ₂] {ζ₁ ζm₁ ζ₂ ζm₂ : ℝ≥0 → Ω → Measure E} [∀ t ω, IsFiniteMeasure (ζ₁ t ω)]
    [∀ t ω, IsFiniteMeasure (ζm₁ t ω)] [∀ t ω, IsFiniteMeasure (ζ₂ t ω)]
    [∀ t ω, IsFiniteMeasure (ζm₂ t ω)] (h₁ : IsZakaiSolution hB T b σ g hν ξ₁ ζ₁ ζm₁)
    (h₂ : IsZakaiSolution hB T b σ g hν ξ₂ ζ₂ ζm₂)
    (hS : ZakaiSetting B ℱ b σ g ν Lb Lσ Kb Kσ Cg) (l : E) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, fourierEnergy l ((ζ₁ t ω).toSignedMeasure - (ζ₂ t ω).toSignedMeasure) ∂P
      = fourierEnergy l (ξ₁.toSignedMeasure - ξ₂.toSignedMeasure)
        + ∫ s in Ioc 0 t, ∫ ω, fourierForm l (b s ω) (σ s ω) (g s ω)
          ((ζ₁ s ω).toSignedMeasure - (ζ₂ s ω).toSignedMeasure) ∂P ∂timeMeasure := by
  have hBc := hS.brownian_continuous
  obtain ⟨hP₁, hQ₁⟩ := h₁.isItoProcess_frame hS l
  obtain ⟨hP₂, hQ₂⟩ := h₂.isItoProcess_frame hS l
  obtain ⟨dP₁, dQ₁⟩ := h₁.isSquareIntegrableDrift_frame hS l
  obtain ⟨dP₂, dQ₂⟩ := h₂.isSquareIntegrableDrift_frame hS l
  have hmain := (hP₁.sub hBc hP₂).integral_sq_add_sq hBc (hQ₁.sub hBc hQ₂) (dP₁.sub dP₂)
    (dQ₁.sub dQ₂) ht
  rw [fourierEnergy_sub]
  convert hmain using 1
  · refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [fourierEnergy_sub]
    linear_combination -((∫ x, cos ⟪l, x⟫ ∂ζ₁ t ω - ∫ x, cos ⟪l, x⟫ ∂ζ₂ t ω) ^ 2
      + (∫ x, sin ⟪l, x⟫ ∂ζ₁ t ω - ∫ x, sin ⟪l, x⟫ ∂ζ₂ t ω) ^ 2) * sin_sq_add_cos_sq ⟪l, ν t ω⟫
  · congr 1
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [h₁.ae_ae_leftLimit_eq, h₂.ae_ae_leftLimit_eq] with s hs₁ hs₂
    refine integral_congr_ae ?_
    filter_upwards [hs₁, hs₂] with ω e₁ e₂
    simp only [fourierForm_sub (hS.bounds s ω), e₁, e₂]
    have hsum (γ₁ γ₂ δ₁ δ₂ : J → ℝ) (x : ℝ) :
        ∑ j, (cos x * γ₁ j + sin x * δ₁ j - (cos x * γ₂ j + sin x * δ₂ j)) ^ 2
          + ∑ j, (cos x * δ₁ j - sin x * γ₁ j - (cos x * δ₂ j - sin x * γ₂ j)) ^ 2
        = ∑ j, (γ₁ j - γ₂ j) ^ 2 + ∑ j, (δ₁ j - δ₂ j) ^ 2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      linear_combination ((γ₁ j - γ₂ j) ^ 2 + (δ₁ j - δ₂ j) ^ 2) * sin_sq_add_cos_sq x
    have hj := hsum (fun j ↦ ∫ x, cos ⟪l, x⟫ * g s ω x j ∂ζ₁ s ω)
      (fun j ↦ ∫ x, cos ⟪l, x⟫ * g s ω x j ∂ζ₂ s ω) (fun j ↦ ∫ x, sin ⟪l, x⟫ * g s ω x j ∂ζ₁ s ω)
      (fun j ↦ ∫ x, sin ⟪l, x⟫ * g s ω x j ∂ζ₂ s ω) ⟪l, (ν · ω).leftLim s⟫
    linear_combination -hj - 2 * ((∫ x, cos ⟪l, x⟫ ∂ζ₁ s ω - ∫ x, cos ⟪l, x⟫ ∂ζ₂ s ω)
        * (∫ x, generatorCos l (b s ω) (σ s ω) x ∂ζ₁ s ω
          - ∫ x, generatorCos l (b s ω) (σ s ω) x ∂ζ₂ s ω)
      + (∫ x, sin ⟪l, x⟫ ∂ζ₁ s ω - ∫ x, sin ⟪l, x⟫ ∂ζ₂ s ω)
        * (∫ x, generatorSin l (b s ω) (σ s ω) x ∂ζ₁ s ω
          - ∫ x, generatorSin l (b s ω) (σ s ω) x ∂ζ₂ s ω)) * sin_sq_add_cos_sq ⟪l, ν s ω⟫

omit [BorelSpace E] in
/-- The family of zero measures solves the Zakai equation with initial law zero. -/
theorem isZakaiSolution_zero (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) :
    IsZakaiSolution hB T b σ g hν 0 (fun _ _ ↦ 0) fun _ _ ↦ 0 where
  adapted _ := measurable_const
  right_continuous ω f t := by simpa using continuousWithinAt_const
  left_limit ω f t _ := by simpa using tendsto_const_nhds
  initial := by simp
  square_integrable φ _ j := by
    simp only [integral_zero_measure]
    exact ⟨stronglyMeasurable_const, fun ω ↦ by simp⟩
  equation φ _ := by
    have hz : PathwiseSquareIntegrable ℱ T fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) :=
      ⟨stronglyMeasurable_const, fun ω ↦ by simp⟩
    filter_upwards [ae_all_iff.2 fun j ↦ localItoMod_eq_zero (hB.filtered j) (hBc j) hz]
      with ω hω t ht
    have h0 (j : J) : localItoMod (hB.filtered j) hz t ω = 0 := hω j t ht
    simp only [integral_zero_measure, zakaiControl]
    simp [h0]

/-- **The energy identity for the difference of two solutions**: with the form `J^ε` of
`zakaiForm`, `E ‖T_ε (ζ₁_t - ζ₂_t)‖² = ‖T_ε (ξ₁ - ξ₂)‖² + ∫₀ᵗ E J^ε (ζ₁_s - ζ₂_s) ds`. The control
does not occur in it. -/
theorem IsZakaiSolution.integral_smoothEnergy_sub {ξ₁ ξ₂ : Measure E} [IsFiniteMeasure ξ₁]
    [IsFiniteMeasure ξ₂] {ζ₁ ζm₁ ζ₂ ζm₂ : ℝ≥0 → Ω → Measure E} [∀ t ω, IsFiniteMeasure (ζ₁ t ω)]
    [∀ t ω, IsFiniteMeasure (ζm₁ t ω)] [∀ t ω, IsFiniteMeasure (ζ₂ t ω)]
    [∀ t ω, IsFiniteMeasure (ζm₂ t ω)] (h₁ : IsZakaiSolution hB T b σ g hν ξ₁ ζ₁ ζm₁)
    (h₂ : IsZakaiSolution hB T b σ g hν ξ₂ ζ₂ ζm₂)
    (hS : ZakaiSetting B ℱ b σ g ν Lb Lσ Kb Kσ Cg) {ε : ℝ} (hε : 0 < ε) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, smoothEnergy ε ((ζ₁ t ω).toSignedMeasure - (ζ₂ t ω).toSignedMeasure) ∂P
      = smoothEnergy ε (ξ₁.toSignedMeasure - ξ₂.toSignedMeasure)
        + ∫ s in Ioc 0 t, ∫ ω, zakaiForm ε (b s ω) (σ s ω) (g s ω)
          ((ζ₁ s ω).toSignedMeasure - (ζ₂ s ω).toSignedMeasure) ∂P ∂timeMeasure :=
  integral_smoothEnergy_sub_eq hS.measurable_drift hS.measurable_diffusion
    hS.measurable_observation hS.bounds h₁.measurable_uncurry h₂.measurable_uncurry
    (K := max ((ξ₁ univ).toNNReal ^ 2 * (exp (Cg ^ 2 * T)).toNNReal)
      ((ξ₂ univ).toNNReal ^ 2 * (exp (Cg ^ 2 * T)).toNNReal))
    (fun _ hs ↦ (h₁.lintegral_mass_sq_le_horizon hS (hs.trans ht)).trans
      (ENNReal.coe_le_coe.2 (le_max_left _ _)))
    (fun _ hs ↦ (h₂.lintegral_mass_sq_le_horizon hS (hs.trans ht)).trans
      (ENNReal.coe_le_coe.2 (le_max_right _ _)))
    (fun l ↦ h₁.integral_fourierEnergy_sub h₂ hS l ht) hε

/-- **The energy identity for one solution.** -/
theorem IsZakaiSolution.integral_smoothEnergy {ξ : Measure E} [IsFiniteMeasure ξ]
    {ζ ζm : ℝ≥0 → Ω → Measure E} [∀ t ω, IsFiniteMeasure (ζ t ω)]
    [∀ t ω, IsFiniteMeasure (ζm t ω)] (h : IsZakaiSolution hB T b σ g hν ξ ζ ζm)
    (hS : ZakaiSetting B ℱ b σ g ν Lb Lσ Kb Kσ Cg) {ε : ℝ} (hε : 0 < ε) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, smoothEnergy ε (ζ t ω).toSignedMeasure ∂P = smoothEnergy ε ξ.toSignedMeasure
      + ∫ s in Ioc 0 t, ∫ ω, zakaiForm ε (b s ω) (σ s ω) (g s ω) (ζ s ω).toSignedMeasure ∂P
        ∂timeMeasure := by
  simpa only [Measure.toSignedMeasure_zero, sub_zero] using
    h.integral_smoothEnergy_sub (isZakaiSolution_zero hS.brownian_continuous) hS hε ht

/-! ### Uniqueness and the density -/

variable {ξ : Measure E}

/-- **Uniqueness for the Zakai equation with a singular control.** The control `ν` is any adapted
right-continuous process with paths of finite variation, and nothing is assumed about its jump
times. If the initial law `ξ` has a density in `L²`, then two solutions with values in the finite
measures agree almost surely at all times of `[0, T]`. -/
theorem ae_forall_eq_of_isZakaiSolution
    (hS : ZakaiSetting B ℱ b σ g ν Lb Lσ Kb Kσ Cg)
    {p₀ : E → ℝ} (hp : Measurable p₀) (hp0 : ∀ x, 0 ≤ p₀ x) (hp2 : MemLp p₀ 2)
    (hξ : ξ = volume.withDensity fun x ↦ ENNReal.ofReal (p₀ x))
    {ζ₁ ζm₁ ζ₂ ζm₂ : ℝ≥0 → Ω → Measure E} [∀ t ω, IsFiniteMeasure (ζ₁ t ω)]
    [∀ t ω, IsFiniteMeasure (ζm₁ t ω)] [∀ t ω, IsFiniteMeasure (ζ₂ t ω)]
    [∀ t ω, IsFiniteMeasure (ζm₂ t ω)] (h₁ : IsZakaiSolution hB T b σ g hν ξ ζ₁ ζm₁)
    (h₂ : IsZakaiSolution hB T b σ g hν ξ ζ₂ ζm₂) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, ζ₁ t ω = ζ₂ t ω := by
  have : IsFiniteMeasure ξ := ⟨lt_top_iff_ne_top.2 h₁.initial_mass_ne_top⟩
  have hC (ε : ℝ) (hε : ε > 0) : smoothEnergy ε ξ.toSignedMeasure ≤ ∫ x, p₀ x ^ 2 := by
    subst hξ
    exact smoothEnergy_withDensity_le hp hp0 hp2 hε
  -- the energies of each solution, and so of the difference, are bounded in expectation
  have hbd {ζ ζm : ℝ≥0 → Ω → Measure E} [∀ t ω, IsFiniteMeasure (ζ t ω)]
      [∀ t ω, IsFiniteMeasure (ζm t ω)] (h : IsZakaiSolution hB T b σ g hν ξ ζ ζm) (t : ℝ≥0)
      (ht : t ≤ T) : ∫⁻ ω, energySup (ζ t ω).toSignedMeasure ∂P
        ≤ ENNReal.ofReal ((∫ x, p₀ x ^ 2)
          * exp (zakaiConst (Module.finrank ℝ E) Lb Lσ Cg * T)) := by
    refine (lintegral_energySup_le hS.bounds h.measurable_uncurry
      (fun _ ↦ h.lintegral_mass_sq_le_horizon hS) hC
      (fun ε hε _ ↦ h.integral_smoothEnergy hS hε) t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have := zakaiConst_nonneg (Module.finrank ℝ E) Lb Lσ Cg
    have : 0 ≤ ∫ x, p₀ x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    gcongr
  refine ae_forall_measure_eq (fun ω ↦ h₁.right_continuous ω) (fun ω ↦ h₂.right_continuous ω)
    fun t ht ↦ ?_
  have h0 := ae_eq_zero_of_integral_smoothEnergy_eq
    (D := fun t ω ↦ (ζ₁ t ω).toSignedMeasure - (ζ₂ t ω).toSignedMeasure) hS.bounds
    (fun ε hε ↦ measurable_smoothEnergy_sub h₁.measurable_uncurry h₂.measurable_uncurry hε)
    (fun t ht ↦ lintegral_energySup_sub_le (h₁.measurable_uncurry.comp measurable_prodMk_left)
      (h₂.measurable_uncurry.comp measurable_prodMk_left) (hbd h₁ t ht) (hbd h₂ t ht))
    (fun ε hε t ht ↦ by
      have h := h₁.integral_smoothEnergy_sub h₂ hS hε ht
      rwa [sub_self, show smoothEnergy ε (0 : SignedMeasure E) = 0 by
        simp [smoothEnergy, gaussSmooth], zero_add] at h) t ht
  filter_upwards [h0] with ω hω
  exact Measure.toSignedMeasure_eq_toSignedMeasure_iff.1 (sub_eq_zero.1 hω)

/-- **The density.** If the initial law has a density `p₀` in `L²`, then at each time a solution has
almost surely a square integrable density, with an explicit bound for its second moment. -/
theorem density_of_isZakaiSolution
    (hS : ZakaiSetting B ℱ b σ g ν Lb Lσ Kb Kσ Cg)
    {p₀ : E → ℝ} (hp : Measurable p₀) (hp0 : ∀ x, 0 ≤ p₀ x) (hp2 : MemLp p₀ 2)
    (hξ : ξ = volume.withDensity fun x ↦ ENNReal.ofReal (p₀ x))
    {ζ ζm : ℝ≥0 → Ω → Measure E} [∀ t ω, IsFiniteMeasure (ζ t ω)]
    [∀ t ω, IsFiniteMeasure (ζm t ω)] (h : IsZakaiSolution hB T b σ g hν ξ ζ ζm) :
    ∀ t ≤ T, (∀ᵐ ω ∂P, ζ t ω ≪ volume) ∧
      ∫⁻ ω, (∫⁻ x, (ζ t ω).rnDeriv volume x ^ 2) ∂P
        ≤ ENNReal.ofReal ((∫ x, p₀ x ^ 2)
          * exp (zakaiConst (Module.finrank ℝ E) Lb Lσ Cg * t)) := by
  intro t ht
  have : IsFiniteMeasure ξ := ⟨lt_top_iff_ne_top.2 h.initial_mass_ne_top⟩
  subst hξ
  have h1 := lintegral_energySup_le hS.bounds h.measurable_uncurry
    (fun _ ↦ h.lintegral_mass_sq_le_horizon hS)
    (fun ε hε ↦ smoothEnergy_withDensity_le hp hp0 hp2 hε)
    (fun ε hε _ ↦ h.integral_smoothEnergy hS hε) t ht
  have hm : Measurable fun ω ↦ energySup (ζ t ω).toSignedMeasure := .iSup fun n ↦
    (measurable_smoothEnergy (ζ := ζ t)
      (h.measurable_uncurry.comp measurable_prodMk_left) _).ennreal_ofReal
  have h2 : ∀ᵐ ω ∂P, energySup (ζ t ω).toSignedMeasure ≠ ∞ :=
    (ae_lt_top hm (h1.trans_lt ENNReal.ofReal_lt_top).ne).mono fun _ h ↦ h.ne
  refine ⟨h2.mono fun ω h ↦ (absolutelyContinuous_of_energySup h).1, ?_⟩
  rwa [lintegral_congr_ae (h2.mono fun ω h ↦ (absolutelyContinuous_of_energySup h).2)]

end MathFinLib
