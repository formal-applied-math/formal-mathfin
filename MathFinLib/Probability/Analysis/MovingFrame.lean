/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.BoundedVariationPath
public import MathFinLib.Probability.Analysis.FiniteMeasureFamily

/-!
# The moving frame along a path of finite variation

Let `a` be a right-continuous real path of finite variation and `v = exp (-i a)`. Let `u` be a
continuous path `X` plus the control terms, which are the integral of `i u_{s-} da` off the jump
times and the sum of `u_{s-} (exp (i Δa_s) - 1)` over the jump times. Then `v u` is `v X` minus the
integral of `X` against `dv`, and the control terms are gone. The jump times may accumulate.

The proof has three steps. The control terms are the primitive of a measure `K da` with a bounded
density `K`, so they have finite variation. The product rule for `v` and this primitive `C` gives
`v_t C_t = ∫ v⁻ K da + ∫ C dv`. The chain rule gives `dv = v⁻ expSlope(Δa) da`, and
`u_s = u_{s-} exp (i Δa_s)` turns the first integral into `-∫ u dv`.

The measures of `cos a` and `-sin a` are the real and the imaginary part of the measure of
`exp (-i a)`, so the complex identity splits into two real ones.

## Main definitions

* `expSlope`: the difference quotient of `exp (-i ·)` at zero.

## Main results

* `vectorMeasure_exp_eq_withDensity`: the measure of `exp (-i a)`, jumps included.
* `movingFrame`: the identity for complex paths.
* `movingFrame_re_im`: the identity in real and imaginary parts.
* `boundedVariationOn_cos`, `boundedVariationOn_sin`, `boundedVariationOn_exp`: finite variation of
  the frame.

## Tags

bounded variation, integration by parts, moving frame, jumps, MSC 26A45, MSC 26A42
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MathFinLib

section Exponential

/-- The difference quotient of `x ↦ exp (-i x)` at zero, with the derivative `-i` at zero. -/
noncomputable def expSlope (x : ℝ) : ℂ :=
  dslope (fun x : ℝ ↦ Complex.exp (-(Complex.I * x))) 0 x

/-- The derivative of `x ↦ exp (-i x)`. -/
lemma hasDerivAt_exp_neg_I_mul (x : ℝ) : HasDerivAt (fun x : ℝ ↦ Complex.exp (-(Complex.I * x)))
    (-(Complex.I * Complex.exp (-(Complex.I * x)))) x := by
  have h : HasDerivAt (fun x : ℝ ↦ -(Complex.I * x)) (-(Complex.I * 1)) x :=
    ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul Complex.I).neg
  convert h.cexp using 1
  ring

/-- The derivative of `x ↦ exp (-i x)` at zero is `-i`. -/
lemma expSlope_zero : expSlope 0 = -Complex.I := by
  rw [expSlope, dslope_same, (hasDerivAt_exp_neg_I_mul 0).deriv]
  simp

/-- The difference quotient of `x ↦ exp (-i x)` at zero is continuous. -/
lemma continuous_expSlope : Continuous expSlope := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · exact continuousAt_dslope_same.2 (hasDerivAt_exp_neg_I_mul 0).differentiableAt
  · exact (continuousAt_dslope_of_ne hx).2 (by fun_prop)

/-- The defining property of the difference quotient. -/
lemma smul_expSlope (x : ℝ) : x • expSlope x = Complex.exp (-(Complex.I * x)) - 1 := by
  have h := sub_smul_dslope (fun x : ℝ ↦ Complex.exp (-(Complex.I * x))) 0 x
  simpa [expSlope] using h

private lemma exp_sub_exp (y x : ℝ) :
    Complex.exp (-(Complex.I * x)) - Complex.exp (-(Complex.I * y))
      = (x - y) • (Complex.exp (-(Complex.I * y)) * expSlope (x - y)) := by
  rw [← mul_smul_comm, smul_expSlope, mul_sub, mul_one, ← Complex.exp_add]
  congr 2
  push_cast; ring

private lemma smul_neg_exp_mul_expSlope (x : ℝ) :
    x • -(Complex.exp (Complex.I * x) * expSlope x) = Complex.exp (Complex.I * x) - 1 := by
  rw [smul_neg, ← mul_smul_comm, smul_expSlope, mul_sub, ← Complex.exp_add]
  simp

end Exponential

section Frame

variable {a : ℝ≥0 → ℝ}

/-- **The measure of `exp (-i a)`.** It has the density `exp (-i a_{s-}) expSlope (Δa_s)` with
respect to `da`, at the jump times and off them. -/
theorem vectorMeasure_exp_eq_withDensity (ha : BoundedVariationOn a univ)
    (hr : ∀ t, ContinuousWithinAt a (Ici t) t)
    (hv : BoundedVariationOn (fun s ↦ Complex.exp (-(Complex.I * a s))) univ) :
    hv.vectorMeasure = ha.vectorMeasure.withDensity
      (fun s ↦ Complex.exp (-(Complex.I * a.leftLim s)) * expSlope (a.jump s))
      (ContinuousLinearMap.lsmul ℝ ℝ).flip := by
  simp only [jump_eq_sub_leftLim]
  exact vectorMeasure_comp_eq_withDensity ha hr (f := fun x ↦ Complex.exp (-(Complex.I * x)))
    (D := fun y x ↦ Complex.exp (-(Complex.I * y)) * expSlope (x - y))
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ Complex.exp (-(Complex.I * p.1))).mul
      (continuous_expSlope.comp (by fun_prop))) exp_sub_exp hv

private lemma exists_norm_expSlope_le (ha : BoundedVariationOn a univ) :
    ∃ C, ∀ s, ‖expSlope (a.jump s)‖ ≤ C := by
  obtain ⟨M, hM⟩ := exists_abs_leftLim_le ha
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(M + M)) (b := M + M)).exists_bound_of_continuousOn
    continuous_expSlope.continuousOn
  refine ⟨C, fun s ↦ hC _ (abs_le.1 ?_)⟩
  rw [jump_eq_sub_leftLim]
  exact (abs_sub _ _).trans (add_le_add (hM s).1 (hM s).2)

/-- The number `exp (-i x)` has modulus one. -/
lemma norm_exp_neg_I_mul_ofReal (x : ℝ) : ‖Complex.exp (-(Complex.I * x))‖ = 1 := by
  rw [← mul_neg, ← Complex.ofReal_neg, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

/-- The integral against `d exp (-i a)` as an integral against `da`, over any measurable set. -/
private lemma setIntegral_exp (ha : BoundedVariationOn a univ)
    (hr : ∀ t, ContinuousWithinAt a (Ici t) t)
    (hv : BoundedVariationOn (fun s ↦ Complex.exp (-(Complex.I * a s))) univ) {φ : ℝ≥0 → ℂ}
    {C : ℝ} (hφ : StronglyMeasurable φ) (hC : ∀ s, ‖φ s‖ ≤ C) (S : Set ℝ≥0) :
    ∫ᵛ s in S, φ s ∂[ContinuousLinearMap.mul ℝ ℂ; hv.vectorMeasure]
      = ∫ᵛ s in S, φ s * (Complex.exp (-(Complex.I * a.leftLim s)) * expSlope (a.jump s))
          ∂<•ha.vectorMeasure := by
  obtain ⟨K, hK⟩ := exists_norm_expSlope_le ha
  have hm : Measurable fun s ↦
      Complex.exp (-(Complex.I * a.leftLim s)) * expSlope (a.jump s) := by
    have h1 := ha.leftLim.stronglyMeasurable.measurable
    have h2 := continuous_expSlope.measurable.comp (stronglyMeasurable_jump ha).measurable
    exact (by fun_prop : Measurable fun s ↦ Complex.exp (-(Complex.I * a.leftLim s))).mul h2
  have hi : ha.vectorMeasure.Integrable fun s ↦
      Complex.exp (-(Complex.I * a.leftLim s)) * expSlope (a.jump s) :=
    vectorMeasure_integrable_of_bound hm.stronglyMeasurable (K := K) fun s ↦ by
      rw [norm_mul, norm_exp_neg_I_mul_ofReal, one_mul]; exact hK s
  rw [vectorMeasure_exp_eq_withDensity ha hr hv, VectorMeasure.restrict_withDensity hi]
  exact integral_withDensity_vectorMeasure _ hi.restrict (ψ := ContinuousLinearMap.mul ℝ ℂ)
    (fun e x f ↦ by simp [mul_left_comm]) hφ hC

/-- A complex constant moves into an integral against a signed measure. -/
lemma mul_setIntegral_signedMeasure (μ : SignedMeasure ℝ≥0) (c : ℂ) {φ : ℝ≥0 → ℂ}
    {S : Set ℝ≥0} (hφ : μ.IntegrableOn φ S) :
    c * ∫ᵛ s in S, φ s ∂<•μ = ∫ᵛ s in S, c * φ s ∂<•μ := by
  have h1 := VectorMeasure.continuousLinearMap_apply_integral
    (B := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip) (C := ContinuousLinearMap.mul ℝ ℂ c) hφ
  have h2 := VectorMeasure.integral_continuousLinearMap_comp
    (B := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip) (C := ContinuousLinearMap.mul ℝ ℂ c) hφ
  simp only [ContinuousLinearMap.mul_apply'] at h1 h2
  rw [h1, h2]
  congr 1
  ext x
  simp

/-- **The moving frame removes the control terms.** If `u` is a continuous path `X` plus the control
terms of the path `a`, then `v u = v X - ∫ X dv` for `v = exp (-i a)`. Nothing is assumed about the
jump times. -/
theorem movingFrame (ha : BoundedVariationOn a univ) (hr : ∀ t, ContinuousWithinAt a (Ici t) t)
    (hv : BoundedVariationOn (fun s ↦ Complex.exp (-(Complex.I * a s))) univ) {T : ℝ≥0}
    {u um X : ℝ≥0 → ℂ} (hX : ContinuousOn X (Icc 0 T)) (hur : ∀ t, ContinuousWithinAt u (Ici t) t)
    (hul : ∀ t, 0 < t → Tendsto u (𝓝[<] t) (𝓝 (um t)))
    (hu : ∀ t ≤ T, u t = X t
      + Complex.I * (∫ᵛ s in Ioc 0 t \ leftJumpSet a, um s ∂<•ha.vectorMeasure)
      + ∑' s : ↥(Ioc 0 t ∩ leftJumpSet a), um s * (Complex.exp (Complex.I * a.jump s) - 1))
    {t : ℝ≥0} (ht : t ≤ T) :
    Complex.exp (-(Complex.I * a t)) * u t = Complex.exp (-(Complex.I * a t)) * X t
      - ∫ᵛ s in Ioc 0 t, X s ∂[ContinuousLinearMap.mul ℝ ℂ; hv.vectorMeasure] := by
  -- the path `u` is bounded on `[0, T]`, and so are its left limits
  obtain ⟨w, M, hw, hwM, hM, hwum⟩ := exists_bounded_leftLimit hur hul T
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 zero_le)
  have hum' : StronglyMeasurable u :=
    IsRightContinuous.stronglyMeasurable fun s ↦ (hur s).mono Ioi_subset_Ici_self
  -- the density `K` of the control terms with respect to `da`
  obtain ⟨C, hC⟩ := exists_norm_expSlope_le ha
  let k (s : ℝ≥0) : ℂ := -(Complex.exp (Complex.I * a.jump s) * expSlope (a.jump s))
  have hkm : StronglyMeasurable k := by
    have h1 := (stronglyMeasurable_jump ha).measurable
    have h2 := continuous_expSlope.measurable.comp h1
    exact ((by fun_prop : Measurable fun s ↦ Complex.exp (Complex.I * a.jump s)).mul
      h2).neg.stronglyMeasurable
  have hkC (s : ℝ≥0) : ‖k s‖ ≤ C := by
    simp only [k]
    rw [norm_neg, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    exact hC s
  let K : ℝ≥0 → ℂ := (Ioc 0 T).indicator fun s ↦ w s * k s
  have hKm : StronglyMeasurable K := (hw.mul hkm).indicator measurableSet_Ioc
  have hKb (s : ℝ≥0) : ‖K s‖ ≤ M * C := by
    by_cases hs : s ∈ Ioc 0 T
    · simp only [K, indicator_of_mem hs, norm_mul]
      exact mul_le_mul (hwM s) (hkC s) (norm_nonneg _) hM0
    · simp only [K, indicator_of_notMem hs, norm_zero]
      exact mul_nonneg hM0 ((norm_nonneg _).trans (hkC s))
  have hKi : ha.vectorMeasure.Integrable K := vectorMeasure_integrable_of_bound hKm hKb
  let κ : VectorMeasure ℝ≥0 ℂ :=
    ha.vectorMeasure.withDensity K (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hκf : IsFiniteMeasure κ.variation :=
    isFiniteMeasure_variation_withDensity ha.vectorMeasure hKi _
  have hκs (s : ℝ≥0) : κ {s} = a.jump s • K s := by
    simp only [κ]
    rw [VectorMeasure.withDensity_apply hKi, VectorMeasure.integral_singleton,
      vectorMeasure_singleton_eq_jump ha hr]
    rfl
  have hκ0 : κ {0} = 0 := by rw [hκs]; simp [K]
  have hjump {s : ℝ≥0} (hs : s ∈ Ioc 0 T) :
      κ {s} = um s * (Complex.exp (Complex.I * a.jump s) - 1) := by
    rw [hκs]
    simp only [K, indicator_of_mem hs, k]
    rw [← mul_smul_comm, smul_neg_exp_mul_expSlope, hwum hs]
  -- the control terms are the primitive of `κ`
  have hcontrol {t : ℝ≥0} (ht : t ≤ T) : u t = X t + κ (Ioc 0 t) := by
    have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht
    have h1 := (hasSum_leftJumpSet ha hr (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip
      (hKi.integrableOn (s := Ioc 0 t))).tsum_eq
    have h2 (s : ↥(Ioc 0 t ∩ leftJumpSet a)) : (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip (K s)
        (a.jump s) = um s * (Complex.exp (Complex.I * a.jump s) - 1) := by
      rw [← hjump (hsub s.2.1), hκs]; rfl
    have h3 : ∫ᵛ s in Ioc 0 t \ leftJumpSet a, K s ∂<•ha.vectorMeasure
        = Complex.I * ∫ᵛ s in Ioc 0 t \ leftJumpSet a, um s ∂<•ha.vectorMeasure := by
      have hE : EqOn um w (Ioc 0 t \ leftJumpSet a) := fun s hs ↦ hwum (hsub hs.1)
      have hi : ha.vectorMeasure.Integrable w := vectorMeasure_integrable_of_bound hw hwM
      rw [VectorMeasure.setIntegral_congr_fun hE, mul_setIntegral_signedMeasure _ _ hi.integrableOn]
      refine VectorMeasure.setIntegral_congr_fun fun s hs ↦ ?_
      have h : a.jump s = 0 := by_contra fun h ↦ hs.2 (mem_leftJumpSet_iff.2 h)
      simp only [K, indicator_of_mem (hsub hs.1), k, h, expSlope_zero]
      simp [mul_comm]
    simp only [h2] at h1
    rw [hu t ht, h1, h3]
    simp only [κ]
    rw [VectorMeasure.withDensity_apply hKi]
    ring
  -- the jump of `u`
  have hu_jump {s : ℝ≥0} (hs : s ∈ Ioc 0 T) :
      u s = um s * Complex.exp (Complex.I * a.jump s) := by
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs.1⟩
    have h1 : Tendsto X (𝓝[<] s) (𝓝 (X s)) :=
      (hX s ⟨zero_le, hs.2⟩).mono_left (nhdsWithin_le_iff.2 (by
        filter_upwards [self_mem_nhdsWithin] with r hr using ⟨zero_le, (le_of_lt hr).trans hs.2⟩))
    have h2 := h1.add (tendsto_primitive_left κ s)
    have h3 : κ (Ioo 0 s) = κ (Ioc 0 s) - κ {s} := by
      rw [← leftLim_primitive κ hs.1, leftLim_eq_of_tendsto (tendsto_primitive_left κ s)]
    have h4 : um s = X s + κ (Ioo 0 s) := by
      refine tendsto_nhds_unique (hul s hs.1) (h2.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hcontrol ((le_of_lt hr).trans hs.2)).symm
    rw [h3, hjump hs, ← add_sub_assoc, ← hcontrol hs.2] at h4
    linear_combination -h4
  -- the product rule
  have hBV := boundedVariationOn_primitive κ
  have hexp : Continuous fun x : ℝ ↦ Complex.exp (-(Complex.I * x)) := by fun_prop
  have hvr (s : ℝ≥0) : ContinuousWithinAt (fun s ↦ Complex.exp (-(Complex.I * a s))) (Ici s) s :=
    hexp.continuousAt.comp_continuousWithinAt (hr s)
  have hvl (s : ℝ≥0) : (fun s ↦ Complex.exp (-(Complex.I * a s))).leftLim s
      = Complex.exp (-(Complex.I * a.leftLim s)) :=
    leftLim_comp_of_continuous hexp (ha.tendsto_leftLim s)
  have hflip : (ContinuousLinearMap.mul ℝ ℂ).flip = ContinuousLinearMap.mul ℝ ℂ := by
    ext x y; simp
  have hprod := hv.setIntegral_Ioc_leftLim_vectorMeasure_eq_sub hBV
    (B := ContinuousLinearMap.mul ℝ ℂ) (zero_le (a := t))
  rw [vectorMeasure_primitive κ hκ0, rightLim_eq_self hvr,
    rightLim_eq_self (continuousWithinAt_primitive κ), hflip] at hprod
  simp only [hvl, ContinuousLinearMap.mul_apply', Ioc_self, VectorMeasure.empty, mul_zero,
    sub_zero] at hprod
  let U : ℝ≥0 → ℂ := (Ioc 0 T).indicator u
  have hUm : StronglyMeasurable U :=
    hum'.indicator measurableSet_Ioc
  have hUb (s : ℝ≥0) : ‖U s‖ ≤ M := by
    by_cases hs : s ∈ Ioc 0 T
    · simp only [U, indicator_of_mem hs]; exact hM s hs.2
    · simp only [U, indicator_of_notMem hs, norm_zero]; exact hM0
  have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht
  have hleft : ∫ᵛ s in Ioc 0 t, Complex.exp (-(Complex.I * a.leftLim s))
      ∂[ContinuousLinearMap.mul ℝ ℂ; κ]
        = -∫ᵛ s in Ioc 0 t, U s ∂[ContinuousLinearMap.mul ℝ ℂ; hv.vectorMeasure] := by
    have hm : StronglyMeasurable fun s ↦ Complex.exp (-(Complex.I * a.leftLim s)) :=
      hexp.comp_stronglyMeasurable ha.leftLim.stronglyMeasurable
    rw [setIntegral_exp ha hr hv hUm hUb, ← VectorMeasure.integral_fun_neg]
    simp only [κ]
    rw [VectorMeasure.restrict_withDensity hKi, integral_withDensity_vectorMeasure _ hKi.restrict
      (ψ := ContinuousLinearMap.mul ℝ ℂ) (B' := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
      (fun e x f ↦ by simp [mul_left_comm]) hm fun s ↦ (norm_exp_neg_I_mul_ofReal _).le]
    refine VectorMeasure.setIntegral_congr_fun fun s hs ↦ ?_
    simp only [ContinuousLinearMap.mul_apply', K, U, indicator_of_mem (hsub hs), k,
      hu_jump (hsub hs), hwum (hsub hs)]
    ring
  have hright : ∫ᵛ s in Ioc 0 t, X s ∂[ContinuousLinearMap.mul ℝ ℂ; hv.vectorMeasure]
      = ∫ᵛ s in Ioc 0 t, U s ∂[ContinuousLinearMap.mul ℝ ℂ; hv.vectorMeasure]
        - ∫ᵛ s in Ioc 0 t, κ (Ioc 0 s) ∂[ContinuousLinearMap.mul ℝ ℂ; hv.vectorMeasure] := by
    have h1 : hv.vectorMeasure.Integrable U := vectorMeasure_integrable_of_bound hUm hUb
    have h2 : hv.vectorMeasure.Integrable fun s ↦ κ (Ioc 0 s) := hBV.integrable
    rw [← VectorMeasure.integral_fun_sub h1.restrict h2.restrict]
    refine VectorMeasure.setIntegral_congr_fun fun s hs ↦ ?_
    simp only [U, indicator_of_mem (hsub hs), hcontrol (hs.2.trans ht), add_sub_cancel_right]
  rw [hright, hcontrol ht]
  linear_combination -hprod + hleft

end Frame

section RealParts

variable {a : ℝ≥0 → ℝ}

/-- The path `cos a` has finite variation. -/
lemma boundedVariationOn_cos (ha : BoundedVariationOn a univ) :
    BoundedVariationOn (fun s ↦ Real.cos (a s)) univ :=
  Real.lipschitzWith_cos.comp_boundedVariationOn ha

/-- The path `sin a` has finite variation. -/
lemma boundedVariationOn_sin (ha : BoundedVariationOn a univ) :
    BoundedVariationOn (fun s ↦ Real.sin (a s)) univ :=
  Real.lipschitzWith_sin.comp_boundedVariationOn ha

/-- The path `exp (-i a)` has finite variation. -/
lemma boundedVariationOn_exp (ha : BoundedVariationOn a univ) :
    BoundedVariationOn (fun s ↦ Complex.exp (-(Complex.I * a s))) univ :=
  (LipschitzWith.of_dist_le_mul (K := 1) (f := fun x : ℝ ↦ Complex.exp (-(Complex.I * x)))
    fun x y ↦ by
      have h : Complex.exp (-(Complex.I * x)) - Complex.exp (-(Complex.I * y))
          = Complex.exp (Complex.I * ((-y : ℝ) : ℂ))
            * (Complex.exp (Complex.I * ((y - x : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2 <;> push_cast <;> ring
      rw [dist_eq_norm, NNReal.coe_one, one_mul, dist_comm, Real.dist_eq, h, norm_mul,
        Complex.norm_exp_I_mul_ofReal, one_mul]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le).comp_boundedVariationOn ha

/-- The number `exp (-i x)` in real and imaginary parts. -/
lemma exp_neg_I_mul_ofReal (x : ℝ) :
    Complex.exp (-(Complex.I * x)) = ⟨Real.cos x, -Real.sin x⟩ := by
  apply Complex.ext
  · simp [Complex.exp_re]
  · simp [Complex.exp_im]

/-- The integral of a complex path `Xc + i Xs` against `d exp (-i a)` in real and imaginary parts:
`∫ Xc d(cos a) + ∫ Xs d(sin a)` and `∫ Xs d(cos a) - ∫ Xc d(sin a)`. -/
lemma setIntegral_exp_eq
    (hr : ∀ t, ContinuousWithinAt a (Ici t) t)
    (hv : BoundedVariationOn (fun s ↦ Complex.exp (-(Complex.I * a s))) univ)
    (hc : BoundedVariationOn (fun s ↦ Real.cos (a s)) univ)
    (hs : BoundedVariationOn (fun s ↦ Real.sin (a s)) univ) {T t : ℝ≥0} (ht : t ≤ T)
    {Xc Xs : ℝ≥0 → ℝ} (hXc : ContinuousOn Xc (Icc 0 T)) (hXs : ContinuousOn Xs (Icc 0 T)) :
    ∫ᵛ s in Ioc 0 t, (⟨Xc s, Xs s⟩ : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; hv.vectorMeasure]
      = ⟨(∫ᵛ s in Ioc 0 t, Xc s ∂•hc.vectorMeasure) + ∫ᵛ s in Ioc 0 t, Xs s ∂•hs.vectorMeasure,
          (∫ᵛ s in Ioc 0 t, Xs s ∂•hc.vectorMeasure)
            - ∫ᵛ s in Ioc 0 t, Xc s ∂•hs.vectorMeasure⟩ := by
  have hvr (s : ℝ≥0) : ContinuousWithinAt (fun s ↦ Complex.exp (-(Complex.I * a s))) (Ici s) s :=
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-(Complex.I * x))).continuousAt
      |>.comp_continuousWithinAt (hr s)
  have hX : ContinuousOn (fun s ↦ (⟨Xc s, Xs s⟩ : ℂ)) (Icc 0 T) := by
    have h : (fun s ↦ (⟨Xc s, Xs s⟩ : ℂ)) = fun s ↦ (Xc s : ℂ) + Xs s * Complex.I :=
      funext fun s ↦ Complex.mk_eq_add_mul_I _ _
    rw [h]
    exact (Complex.continuous_ofReal.comp_continuousOn hXc).add
      ((Complex.continuous_ofReal.comp_continuousOn hXs).mul continuousOn_const)
  have hi := vectorMeasure_integrableOn_of_continuousOn hv ht hX
  -- the integral of a real part `A X` against the real measure `d (L v)`
  have key (A L : ℂ →L[ℝ] ℝ) {φ w : ℝ≥0 → ℝ} (hφ : ∀ s, A ⟨Xc s, Xs s⟩ = φ s)
      (hw : BoundedVariationOn w univ) (hwL : ∀ s, L (Complex.exp (-(Complex.I * a s))) = w s) :
      ∫ᵛ s in Ioc 0 t, φ s ∂•hw.vectorMeasure
        = ∫ᵛ s in Ioc 0 t, (⟨Xc s, Xs s⟩ : ℂ)
          ∂[((ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip ∘L L).flip ∘L A; hv.vectorMeasure] := by
    obtain rfl : (fun s ↦ L (Complex.exp (-(Complex.I * a s)))) = w := funext hwL
    have hφ' : hv.vectorMeasure.IntegrableOn φ (Ioc 0 t) := by
      have h := A.integrable_comp hi
      simpa only [hφ] using h
    rw [setIntegral_clm_comp hv hvr L hw _ hφ',
      ← VectorMeasure.integral_continuousLinearMap_comp hi]
    simp only [hφ]
  have h1 := key Complex.reCLM Complex.reCLM (φ := Xc) (fun _ ↦ rfl)
    hc fun s ↦ by simp [exp_neg_I_mul_ofReal]
  have h2 := key Complex.imCLM (-Complex.imCLM) (φ := Xs) (fun _ ↦ rfl)
    hs fun s ↦ by simp [exp_neg_I_mul_ofReal]
  have h3 := key Complex.imCLM Complex.reCLM (φ := Xs) (fun _ ↦ rfl)
    hc fun s ↦ by simp [exp_neg_I_mul_ofReal]
  have h4 := key Complex.reCLM (-Complex.imCLM) (φ := Xc) (fun _ ↦ rfl)
    hs fun s ↦ by simp [exp_neg_I_mul_ofReal]
  apply Complex.ext
  · change Complex.reCLM _ = _
    rw [VectorMeasure.continuousLinearMap_apply_integral hi, h1, h2,
      ← VectorMeasure.integral_add_cbm hi]
    congr 1
    ext x y
    simp; ring
  · change Complex.imCLM _ = _
    rw [VectorMeasure.continuousLinearMap_apply_integral hi, h3, h4,
      ← VectorMeasure.integral_sub_cbm hi]
    congr 1
    ext x y
    simp; ring

/-- **The moving frame in real and imaginary parts.** The left sides are the real and the imaginary
part of `exp (-i a_t) u_t`. The right sides are made of terms `v_t X_t - ∫ X dv`, with `v` one of
`cos a`, `sin a` and `X` one of `Xc`, `Xs`. -/
theorem movingFrame_re_im (ha : BoundedVariationOn a univ)
    (hr : ∀ t, ContinuousWithinAt a (Ici t) t)
    (hc : BoundedVariationOn (fun s ↦ Real.cos (a s)) univ)
    (hs : BoundedVariationOn (fun s ↦ Real.sin (a s)) univ) {T : ℝ≥0} {u um : ℝ≥0 → ℂ}
    {Xc Xs : ℝ≥0 → ℝ} (hXc : ContinuousOn Xc (Icc 0 T)) (hXs : ContinuousOn Xs (Icc 0 T))
    (hur : ∀ t, ContinuousWithinAt u (Ici t) t)
    (hul : ∀ t, 0 < t → Tendsto u (𝓝[<] t) (𝓝 (um t)))
    (hu : ∀ t ≤ T, u t = ⟨Xc t, Xs t⟩
      + Complex.I * (∫ᵛ s in Ioc 0 t \ leftJumpSet a, um s ∂<•ha.vectorMeasure)
      + ∑' s : ↥(Ioc 0 t ∩ leftJumpSet a), um s * (Complex.exp (Complex.I * a.jump s) - 1))
    {t : ℝ≥0} (ht : t ≤ T) :
    Real.cos (a t) * (u t).re + Real.sin (a t) * (u t).im
        = (Real.cos (a t) * Xc t - ∫ᵛ s in Ioc 0 t, Xc s ∂•hc.vectorMeasure)
          + (Real.sin (a t) * Xs t - ∫ᵛ s in Ioc 0 t, Xs s ∂•hs.vectorMeasure) ∧
      Real.cos (a t) * (u t).im - Real.sin (a t) * (u t).re
        = (Real.cos (a t) * Xs t - ∫ᵛ s in Ioc 0 t, Xs s ∂•hc.vectorMeasure)
          - (Real.sin (a t) * Xc t - ∫ᵛ s in Ioc 0 t, Xc s ∂•hs.vectorMeasure) := by
  have hX : ContinuousOn (fun s ↦ (⟨Xc s, Xs s⟩ : ℂ)) (Icc 0 T) := by
    have h : (fun s ↦ (⟨Xc s, Xs s⟩ : ℂ)) = fun s ↦ (Xc s : ℂ) + Xs s * Complex.I :=
      funext fun s ↦ Complex.mk_eq_add_mul_I _ _
    rw [h]
    exact (Complex.continuous_ofReal.comp_continuousOn hXc).add
      ((Complex.continuous_ofReal.comp_continuousOn hXs).mul continuousOn_const)
  have h := movingFrame ha hr (boundedVariationOn_exp ha) hX hur hul hu ht
  rw [setIntegral_exp_eq hr _ hc hs ht hXc hXs, exp_neg_I_mul_ofReal] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h1 h2
  constructor
  · linear_combination h1
  · linear_combination h2

end RealParts

end MathFinLib
