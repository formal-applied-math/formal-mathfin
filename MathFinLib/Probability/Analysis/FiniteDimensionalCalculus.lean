/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import BrownianMotion.Continuity.KolmogorovChentsov
public import MathFinLib.Init
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Calculus on finite-dimensional spaces, for functions with a parameter

General facts for functions `f a x` that are measurable in a parameter `a`, such as the time or the
outcome, and differentiable in a point `x` of a finite-dimensional space.

* **The derivative**: it is jointly measurable, and it is bounded if the functions are Lipschitz.
* **The remainder of the first order**, divided by the increment: it is bounded for a Lipschitz
  function, and it tends to zero.
* **From the integral to the derivative**: a function that is the integral of a continuous field of
  linear maps along segments is differentiable; and random variables that are differentiable in `L¹`
  along a line are almost surely the integral of their derivative.
* **Paths of linear maps**, given by their columns.
* **Covering numbers** of balls, in the form in which Kolmogorov's criterion uses them.

## Main definitions

* `remainderRatio`: the remainder of the first order, divided by the increment.
* `columnPath`, `sumPath`: the path of linear maps with given columns, and the pair of two paths.

## Main results

* `measurable_fderiv_uncurry`: the derivative in the point is jointly measurable.
* `hasFDerivAt_of_forall_sub_eq_integral`: a function given by the integral of a continuous
  derivative is differentiable.
* `ae_sub_eq_intervalIntegral_of_lintegral_le`: the fundamental theorem of calculus for a derivative
  in `L¹`.
* `exists_isCoverWithBoundedCoveringNumber_ball`: the covering numbers of balls.

## Tags

Fréchet derivative, measurability with a parameter, Taylor's formula, fundamental theorem of
calculus, covering number, MSC 28A20, MSC 60G17
-/

@[expose] public section

noncomputable section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-! ### The derivative of a function that depends on a parameter -/

/-- A linear map on a finite-dimensional space as a sum of fixed continuous linear functions of its
values at the vectors of a basis. What holds for the values, such as measurability or integrability,
then holds for a function with values in the linear maps. -/
theorem clm_eq_sum_smulRightL {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (A : V →L[ℝ] W) :
    A = ∑ i, ContinuousLinearMap.smulRightL ℝ V W
      (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ V).coord i))
        (A (Module.finBasis ℝ V i)) := by
  ext v
  conv_lhs => rw [← (Module.finBasis ℝ V).sum_repr v, map_sum]
  simp

/-- A function with values in the linear maps on a finite-dimensional space is integrable if all its
values at vectors are. -/
theorem integrable_clm_of_forall_apply {α V W : Type*} {mα : MeasurableSpace α} {ν : Measure α}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {D : α → V →L[ℝ] W} (h : ∀ v, Integrable (fun z ↦ D z v) ν) :
    Integrable D ν := by
  rw [funext fun z ↦ clm_eq_sum_smulRightL (D z)]
  exact integrable_finsetSum _ fun i _ ↦ ContinuousLinearMap.integrable_comp _ (h _)

/-- **The derivative is jointly measurable** in the parameter and in the point, for a jointly
measurable function on a finite-dimensional space that is differentiable for each value of the
parameter. Mathlib's `measurable_fderiv_with_param` asks for a function that is continuous in the
parameter and the point together; here it need not be continuous in the parameter, but the space has
finite dimension and the function is differentiable everywhere. -/
theorem measurable_fderiv_uncurry {α V W : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    [SecondCountableTopology W] {f : α → V → W} (hf : Measurable (Function.uncurry f))
    (hd : ∀ a, Differentiable ℝ (f a)) :
    Measurable (Function.uncurry fun a x ↦ fderiv ℝ (f a) x) := by
  have := FiniteDimensional.proper_real V
  have h1 (v : V) : Measurable fun p : α × V ↦ fderiv ℝ (f p.1) p.2 v := by
    refine measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) p ↦ (n : ℝ) • (f p.1 (p.2 + (n : ℝ)⁻¹ • v) - f p.1 p.2)) (fun n ↦ ?_)
      (tendsto_pi_nhds.2 fun p ↦ ?_)
    · exact ((hf.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub hf).const_smul _
    · exact ((hd p.1 p.2).hasFDerivAt.lim_real v).comp tendsto_natCast_atTop_atTop
  change Measurable fun p : α × V ↦ fderiv ℝ (f p.1) p.2
  rw [funext fun p : α × V ↦ clm_eq_sum_smulRightL (fderiv ℝ (f p.1) p.2)]
  exact Finset.measurable_fun_sum _ fun i _ ↦
    (ContinuousLinearMap.continuous _).measurable.comp (h1 (Module.finBasis ℝ V i))

/-- The derivative of a `K`-Lipschitz function, in one direction. -/
theorem norm_fderiv_apply_le_of_lipschitzWith {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x v : V) : ‖fderiv ℝ f x v‖ ≤ K * ‖v‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))

/-- The derivative of a `K`-Lipschitz function, in one direction, in `ℝ≥0∞`. -/
theorem enorm_fderiv_apply_le_of_lipschitzWith {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {K : ℝ≥0}
    (hf : LipschitzWith K f) (x v : V) : ‖fderiv ℝ f x v‖ₑ ≤ K * ‖v‖ₑ := by
  have h := ENNReal.ofReal_le_ofReal (norm_fderiv_apply_le_of_lipschitzWith hf x v)
  rwa [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm, ofReal_norm] at h

/-- The derivative of an `L`-Lipschitz field of linear maps, in one direction and at one vector. -/
theorem enorm_fderiv_apply_apply_le_of_lipschitzWith {V E F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : V → E →L[ℝ] F} {L : ℝ≥0} (hf : LipschitzWith L f) (x v : V) (w : E) :
    ‖fderiv ℝ f x v w‖ₑ ≤ L * (‖v‖ₑ * ‖w‖ₑ) := by
  rw [← mul_assoc]
  exact (ContinuousLinearMap.le_opENorm _ _).trans
    (mul_le_mul_left (enorm_fderiv_apply_le_of_lipschitzWith hf x v) _)

/-- **The first-order remainder in relation to the increment**, in `ℝ≥0∞`:
`‖f (x + δ) - f x - f' x δ‖ / ‖δ‖`, and `0` for `δ = 0`. -/
def remainderRatio {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V → W) (x δ : V) : ℝ≥0∞ :=
  ‖f (x + δ) - f x - fderiv ℝ f x δ‖ₑ / ‖δ‖ₑ

section Remainder

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {f : V → W}

theorem remainderRatio_mul_enorm (f : V → W) (x δ : V) :
    remainderRatio f x δ * ‖δ‖ₑ = ‖f (x + δ) - f x - fderiv ℝ f x δ‖ₑ := by
  rcases eq_or_ne δ 0 with rfl | h
  · simp
  · exact ENNReal.div_mul_cancel (by simpa using h) (by simp)

theorem remainderRatio_le {K : ℝ≥0} (hf : LipschitzWith K f) (x δ : V) :
    remainderRatio f x δ ≤ (2 * K : ℝ≥0) := by
  refine ENNReal.div_le_of_le_mul ((eNorm_sub_le).trans ?_)
  have h1 : ‖f (x + δ) - f x‖ₑ ≤ K * ‖δ‖ₑ := by
    simpa [eDist_eq_eNorm_sub] using hf (x + δ) x
  refine (add_le_add h1 (enorm_fderiv_apply_le_of_lipschitzWith hf x δ)).trans_eq ?_
  push_cast
  ring

theorem tendsto_remainderRatio {x : V} (hf : DifferentiableAt ℝ f x) :
    Tendsto (remainderRatio f x) (𝓝 0) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  rcases eq_or_ne ε ∞ with rfl | hε'
  · exact .of_forall fun _ ↦ le_top
  lift ε to ℝ≥0 using hε'
  have h1 := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hf.hasFDerivAt).def
    (show (0 : ℝ) < ε by simpa using hε)
  filter_upwards [h1] with δ h
  refine ENNReal.div_le_of_le_mul ?_
  have h2 := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_mul ε.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm, ofReal_norm] at h2

theorem measurable_remainderRatio {α : Type*} [MeasurableSpace α] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
    [SecondCountableTopology W] {f : α → V → W} (hf : Measurable (Function.uncurry f))
    (hd : ∀ a, Differentiable ℝ (f a)) :
    Measurable fun p : α × V × V ↦ remainderRatio (f p.1) p.2.1 p.2.2 := by
  have := FiniteDimensional.proper_real V
  have h1 : Measurable fun p : α × V × V ↦ f p.1 (p.2.1 + p.2.2) :=
    hf.comp (measurable_fst.prodMk (measurable_snd.fst.add measurable_snd.snd))
  have h2 : Measurable fun p : α × V × V ↦ f p.1 p.2.1 :=
    hf.comp (measurable_fst.prodMk measurable_snd.fst)
  have h3 : Measurable fun p : α × V × V ↦ fderiv ℝ (f p.1) p.2.1 p.2.2 :=
    isBoundedBilinearMap_apply.continuous.measurable.comp (((measurable_fderiv_uncurry hf hd).comp
      (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
  exact ((h1.sub h2).sub h3).eNorm.div measurable_snd.snd.eNorm

end Remainder

/-! ### From the integral to the derivative -/

/-- **A function with values given by the integral of a continuous derivative along segments** is
differentiable. -/
theorem hasFDerivAt_of_forall_sub_eq_integral {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : V → F} {f' : V → V →L[ℝ] F}
    (hf' : Continuous f') {x : V} (h : ∀ v, f (x + v) - f x = ∫ r in (0 : ℝ)..1, f' (x + r • v) v) :
    HasFDerivAt f (f' x) x := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.2 (Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_)
  obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousAt_iff.1 hf'.continuousAt ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : V) hδ] with v hv
  have h1 : IntervalIntegrable (fun r : ℝ ↦ f' (x + r • v) v) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h2 : f (x + v) - f x - f' x v = ∫ r in (0 : ℝ)..1, (f' (x + r • v) - f' x) v := by
    simp only [sub_apply]
    rw [intervalIntegral.integral_sub h1 (by simp), h v, intervalIntegral.integral_const]
    simp
  rw [h2]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε * ‖v‖) fun r hr ↦ ?_).trans
    (by simp)
  rw [uIoc_of_le zero_le_one] at hr
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [← dist_eq_norm]
  refine (hfδ ?_).le
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans_lt (by simpa using hv)

/-- **The fundamental theorem of calculus for a derivative in `L¹`**, on a finite measure space and
with values in a Banach space. Let `ξ r` be integrable and let `η` be jointly strongly measurable
with `E ‖η r‖` bounded in `r`. If at each `r` the error `E ‖ξ (r + δ) - ξ r - δ η r‖` is `o(δ)`,
then `ξ c - ξ a = ∫ₐᶜ η r dr` almost surely. -/
theorem ae_sub_eq_intervalIntegral_of_lintegral_le {F Ω : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ξ η : ℝ → Ω → F} (hξ : ∀ r, Integrable (ξ r) μ)
    (hη : StronglyMeasurable (Function.uncurry η)) {C : ℝ≥0} (hηC : ∀ r, ∫⁻ ω, ‖η r ω‖ₑ ∂μ ≤ C)
    (h : ∀ r, ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ δ in 𝓝 0,
      ∫⁻ ω, ‖ξ (r + δ) ω - ξ r ω - δ • η r ω‖ₑ ∂μ ≤ ε * ‖δ‖ₑ) (a c : ℝ) :
    ∀ᵐ ω ∂μ, ξ c ω - ξ a ω = ∫ r in a..c, η r ω := by
  wlog hac : a ≤ c generalizing a c
  · filter_upwards [this c a (le_of_not_ge hac)] with ω h1
    rw [intervalIntegral.integral_symm, ← h1, neg_sub]
  have hηi (r : ℝ) : Integrable (η r) μ :=
    ⟨(hη.comp_measurable measurable_prodMk_left).aestronglyMeasurable,
      (hηC r).trans_lt ENNReal.coe_lt_top⟩
  have hprod : Integrable (Function.uncurry η) ((volume.restrict (Ioc a c)).prod μ) := by
    refine ⟨hη.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hη.eNorm.aemeasurable]
    refine (lintegral_mono fun r ↦ hηC r).trans_lt ?_
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
    finiteness
  have hi : Integrable (fun ω ↦ ∫ r in a..c, η r ω) μ := by
    simp_rw [intervalIntegral.integral_of_le hac]
    exact hprod.integral_prod_right
  refine ((hξ c).sub (hξ a)).ae_eq_of_forall_setIntegral_eq _ _ hi fun A hA _ ↦ ?_
  have hd (r : ℝ) : HasDerivAt (fun r ↦ ∫ ω in A, ξ r ω ∂μ) (∫ ω in A, η r ω ∂μ) r := by
    refine hasDerivAt_iff_isLittleO_nhds_zero.2 (Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_)
    lift ε to ℝ≥0 using hε.le
    filter_upwards [h r ε (by exact_mod_cast hε)] with δ hδ
    have h1 : ∫ ω in A, ξ (r + δ) ω ∂μ - ∫ ω in A, ξ r ω ∂μ - δ • ∫ ω in A, η r ω ∂μ
        = ∫ ω in A, (ξ (r + δ) ω - ξ r ω - δ • η r ω) ∂μ := by
      have h2 : Integrable (fun ω ↦ ξ (r + δ) ω - ξ r ω) (μ.restrict A) :=
        ((hξ _).sub (hξ r)).restrict
      have h3 : Integrable (fun ω ↦ δ • η r ω) (μ.restrict A) := (hηi r).restrict.smul δ
      rw [integral_sub h2 h3, integral_sub (hξ _).restrict (hξ r).restrict,
        integral_smul]
    rw [h1]
    have h3 := (eNorm_integral_le_lintegral_eNorm _).trans
      ((setLIntegral_le_lintegral A _).trans hδ)
    have h4 := ENNReal.toReal_mono (by finiteness) h3
    simpa using h4
  have hint : IntervalIntegrable (fun r ↦ ∫ ω in A, η r ω ∂μ) volume a c := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hac]
    exact (hprod.mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_left
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r) hint
  simp only [Pi.sub_apply]
  rw [integral_sub (hξ c).restrict (hξ a).restrict, ← h1]
  simp_rw [intervalIntegral.integral_of_le hac]
  exact integral_integral_swap (hprod.mono_measure
    (Measure.prod_mono le_rfl Measure.restrict_le_self))

/-! ### Paths of linear maps -/

/-- The path of linear maps with given columns: `v ↦ ∑ᵢ vᵢ Yᵢ t`. -/
def columnPath {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Y : ι → C(ℝ≥0, F)) : C(ℝ≥0, (ι → ℝ) →L[ℝ] F) :=
  ⟨fun t ↦ ∑ i, ContinuousLinearMap.smulRightL ℝ (ι → ℝ) F (.proj i) (Y i t),
    continuous_finsetSum _ fun i _ ↦ (ContinuousLinearMap.continuous _).comp (Y i).continuous⟩

section Columns

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem columnPath_apply (Y : ι → C(ℝ≥0, F)) (t : ℝ≥0) (v : ι → ℝ) :
    columnPath Y t v = ∑ i, v i • Y i t := by
  simp [columnPath]

theorem continuous_columnPath : Continuous (columnPath : (ι → C(ℝ≥0, F)) → _) := by
  have h (i : ι) : Continuous fun Y : ι → C(ℝ≥0, F) ↦
      (⟨ContinuousLinearMap.smulRightL ℝ (ι → ℝ) F (.proj i),
        ContinuousLinearMap.continuous _⟩ : C(F, (ι → ℝ) →L[ℝ] F)).comp (Y i) :=
    (ContinuousMap.continuous_postcomp _).comp (continuous_apply i)
  convert continuous_finsetSum Finset.univ fun i _ ↦ h i using 2 with Y
  ext t v
  simp [columnPath, ContinuousMap.sum_apply]

end Columns

/-- A path of linear maps is determined by its columns. -/
theorem columnPath_apply_single {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Y : C(ℝ≥0, (ι → ℝ) →L[ℝ] F)) :
    columnPath (fun i ↦ ⟨fun t ↦ Y t (Pi.single i 1), Y.continuous.clm_apply continuous_const⟩)
      = Y := by
  ext1 t
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [columnPath_apply]
  conv_rhs => rw [pi_eq_sum_univ' v, map_sum]
  simp only [ContinuousMap.coe_mk, map_smul]

/-- The increment of a Hölder continuous field of linear maps, applied to a vector. -/
theorem enorm_sub_apply_le_of_holderWith {V E F : Type*} [NormedAddCommGroup V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → E →L[ℝ] F} {L α : ℝ≥0} (hf : HolderWith L α f) {x y : V} {v : E} {S R : ℝ≥0∞}
    (hS : ‖x - y‖ₑ ≤ S) (hR : ‖v‖ₑ ≤ R) : ‖(f x - f y) v‖ₑ ≤ L * (S ^ (α : ℝ) * R) := by
  have h1 := hf.edist_le x y
  rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub] at h1
  refine (ContinuousLinearMap.le_opENorm _ _).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul' (h1.trans (by gcongr)) hR

/-- The operator norm of a linear map on `ι → ℝ` is at most the sum of the norms of its columns. -/
theorem enorm_le_sum_enorm_apply_single {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (ι → ℝ) →L[ℝ] F) :
    ‖A‖ₑ ≤ ∑ i, ‖A (Pi.single i 1)‖ₑ := by
  have h1 : ‖A‖ ≤ ∑ i, ‖A (Pi.single i 1)‖ := by
    refine A.opNorm_le_bound (by positivity) fun v ↦ ?_
    conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ ↦ ?_
    rw [map_smul, norm_smul, mul_comm]
    gcongr
    exact norm_le_pi_norm v i
  have h2 := ENNReal.ofReal_le_ofReal h1
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _] at h2
  simpa only [ofReal_norm] using h2

/-- The pair of two paths, as a path with values in the functions on the disjoint union of the two
index sets. -/
def sumPath {κ κ' : Type*} (X : C(ℝ≥0, κ → ℝ)) (Y : C(ℝ≥0, κ' → ℝ)) : C(ℝ≥0, κ ⊕ κ' → ℝ) :=
  ⟨fun t ↦ Sum.elim (X t) (Y t),
    continuous_pi (Sum.forall.2 ⟨fun i ↦ (continuous_apply i).comp X.continuous,
      fun i ↦ (continuous_apply i).comp Y.continuous⟩)⟩

/-! ### Covering numbers -/

/-- **Balls in a finite-dimensional space** have covering numbers of order `ε⁻ᵈ` for every `d` above
the dimension, and those with the radii `1, 2, …` cover the space. -/
theorem exists_isCoverWithBoundedCoveringNumber_ball {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {d : ℝ} (hd : (Module.finrank ℝ V : ℝ) < d) :
    ∃ c : ℕ → ℝ≥0∞, IsCoverWithBoundedCoveringNumber
      (fun n ↦ Metric.eball (0 : V) ((n + 1 : ℕ) : ℝ≥0)) univ c fun _ ↦ d := by
  have hd0 : 0 < d := (Nat.cast_nonneg _).trans_lt hd
  refine ⟨fun n ↦ (6 * ((n + 1 : ℕ) : ℝ≥0)) ^ d, fun n ↦ by finiteness, fun _ ↦ hd0,
    fun n ↦ Metric.isOpen_eball, fun n ↦ ?_, fun n ↦ ⟨?_, fun ε hε ↦ ?_⟩, fun m n hmn ↦ ?_,
    fun x _ ↦ ?_⟩
  · rw [Metric.eball_coe]
    exact (isCompact_closedBall (0 : V) _).totallyBounded.subset Metric.ball_subset_closedBall
  · exact Metric.ediam_eball_le.trans_lt (by finiteness)
  · set r : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)
    have h1 : (ε : ℝ≥0∞) ≤ 2 * r := hε.trans Metric.ediam_eball_le
    have h2 : (1 : ℝ≥0∞) ≤ 2 * r / ε := by
      rcases eq_or_ne ε 0 with rfl | h0
      · rw [ENNReal.coe_zero, ENNReal.div_zero (by positivity)]
        exact le_top
      · rwa [ENNReal.le_div_iff_mul_le (.inl (by simpa using h0)) (.inl (by simp)), one_mul]
    have h3 : 2 * (r : ℝ≥0∞) / (ε / 2 : ℝ≥0) + 1 ≤ 6 * r / ε := by
      have h4 : 2 * (r : ℝ≥0∞) / (ε / 2 : ℝ≥0) = 2 * (2 * r / ε) := by
        rw [ENNReal.coe_div two_ne_zero, ENNReal.coe_ofNat, div_eq_mul_inv, div_eq_mul_inv,
          div_eq_mul_inv, ENNReal.mul_inv (by simp) (by simp), inv_inv]
        ring
      calc 2 * (r : ℝ≥0∞) / (ε / 2 : ℝ≥0) + 1 ≤ 2 * (2 * r / ε) + 2 * r / ε := by
            rw [h4]; gcongr
        _ = 6 * r / ε := by simp only [div_eq_mul_inv]; ring
    calc (Metric.coveringNumber ε (Metric.eball (0 : V) r) : ℝ≥0∞)
        ≤ Metric.coveringNumber (ε / 2) (Metric.closedEBall (0 : V) r) := by
          gcongr
          exact Metric.coveringNumber_subset_le Metric.eball_subset_closedEBall
      _ ≤ (2 * r / (ε / 2 : ℝ≥0) + 1) ^ Module.finrank ℝ V :=
          Metric.coveringNumber_closedEBall_le _ _ _
      _ ≤ (6 * r / ε) ^ Module.finrank ℝ V := pow_le_pow_left₀ zero_le h3 _
      _ ≤ (6 * r / ε) ^ d := by
          rw [← ENNReal.rpow_natCast]
          exact ENNReal.rpow_le_rpow_of_exponent_le (le_add_self.trans h3) hd.le
      _ = (6 * r) ^ d * (ε : ℝ≥0∞)⁻¹ ^ d := by
          rw [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hd0.le]
  · exact Metric.eball_subset_eball (by exact_mod_cast Nat.succ_le_succ hmn)
  · obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖₊
    refine mem_iUnion.2 ⟨n, ?_⟩
    rw [Metric.mem_eball, edist_zero_right]
    exact ENNReal.coe_lt_coe.2 (hn.trans (by exact_mod_cast n.lt_succ_self))

end MathFinLib
