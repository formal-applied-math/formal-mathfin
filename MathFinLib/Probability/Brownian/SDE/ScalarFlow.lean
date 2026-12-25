/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.SDE.FlowSecondDerivative
public import MathFinLib.Probability.Brownian.SDE.ScalarSolution
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The derivative of a scalar diffusion in its start

`dX = b(t, X) dt + ∑ⱼ σⱼ(t, X) dBʲ` for one real process `X` is the equation for a state with one
coordinate (`MathFinLib.Probability.Brownian.SDE.ScalarSolution`). This file gives the theorems on
the derivative in the start (`MathFinLib.Probability.Brownian.SDE.FlowDerivative` and
`MathFinLib.Probability.Brownian.SDE.FlowSecondDerivative`) in terms of ordinary derivatives of
functions of a real variable.

## Main results

* `isDifferentiableCoeff_scalar`: the theorems on the first derivative in the start apply to
  coefficients with a bounded derivative in the real state.
* `isTwiceDifferentiableCoeff_scalar`: the theorems on the derivatives in the start apply to
  coefficients with bounded continuous derivatives of the orders one and two in the real state.
* `IsTangentFlow.hasDerivAt_integral_comp`: the derivative of `x ↦ E g(X x T)` is
  `E (g'(X x T) Y x T)`, the pathwise delta of one asset.
* `exists_isScalarSDESolution_hasDerivAt_integral_comp`: the same with solutions, linearised
  equation and derivative all written for real processes.
* `fderiv_comp_unit`, `hasLineDerivAt_unit_iff`: the derivative of a function of the one coordinate,
  and the derivative along it.

## References

* [P. E. Protter, *Stochastic Integration and Differential Equations*][Protter2005], §V.7
* [P. Glasserman, *Monte Carlo Methods in Financial Engineering*][Glasserman2003], chapter 7, for
  the derivative of a simulated mean along the paths

## Tags

stochastic differential equation, one-dimensional diffusion, derivative with respect to the initial
condition, pathwise derivative, delta, MSC 60H10, MSC 91G20
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory ProbabilityTheory
open MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal

/-! ### Derivatives of functions of the one coordinate -/

section Unit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}

/-- The derivative of a function of a real variable, read on `Unit → ℝ`. -/
theorem fderiv_comp_unit (hf : Differentiable ℝ f) :
    fderiv ℝ (fun x : Unit → ℝ ↦ f (x ())) = fun x ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) ()).smulRight (deriv f (x ())) :=
  funext fun x ↦ ((hf (x ())).hasDerivAt.hasFDerivAt.comp x (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Unit ↦ ℝ) ()).hasFDerivAt).fderiv.trans (by ext v; simp)

/-- The norm of a derivative on `Unit → ℝ` that is given by a vector. -/
theorem norm_smulRight_proj_unit_le (w : E) :
    ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) ()).smulRight w‖ ≤ ‖w‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v ()) (norm_nonneg _)

/-- The first derivative on `Unit → ℝ` is at most the one on the line. -/
theorem norm_fderiv_comp_unit_le (hf : Differentiable ℝ f) (x : Unit → ℝ) :
    ‖fderiv ℝ (fun x : Unit → ℝ ↦ f (x ())) x‖ ≤ ‖deriv f (x ())‖ := by
  rw [fderiv_comp_unit hf]
  exact norm_smulRight_proj_unit_le _

/-- The second derivative on `Unit → ℝ` is at most the one on the line. -/
theorem norm_fderiv_fderiv_comp_unit_le (hf : ContDiff ℝ 2 f) (x : Unit → ℝ) :
    ‖fderiv ℝ (fderiv ℝ fun x : Unit → ℝ ↦ f (x ())) x‖ ≤ ‖deriv (deriv f) (x ())‖ := by
  have h1 : Differentiable ℝ (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 hf).2.2.differentiable one_ne_zero
  let L := ContinuousLinearMap.smulRightL ℝ (Unit → ℝ) E
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) ())
  have h2 (s : ℝ) : HasDerivAt (fun s ↦ L (deriv f s)) (L (deriv (deriv f) s)) s :=
    L.hasFDerivAt.comp_hasDerivAt s (h1 s).hasDerivAt
  rw [fderiv_comp_unit (hf.differentiable two_ne_zero)]
  refine (norm_fderiv_comp_unit_le (f := fun s ↦ L (deriv f s))
    (fun s ↦ (h2 s).differentiableAt) x).trans ?_
  rw [(h2 _).deriv]
  exact norm_smulRight_proj_unit_le _

/-- The derivative of a function with values in `Unit → E`. -/
theorem deriv_const_unit (hf : Differentiable ℝ f) :
    (deriv fun s (_ : Unit) ↦ f s) = fun s _ ↦ deriv f s :=
  funext fun s ↦ deriv_pi fun _ ↦ hf s

/-- A coefficient with one coordinate: its derivatives of the orders one and two are at most those
of the function of the real state. -/
theorem norm_fderiv_coeff_unit_le (hf : ContDiff ℝ 2 f) (x : Unit → ℝ) :
    ‖fderiv ℝ (fun (x : Unit → ℝ) (_ : Unit) ↦ f (x ())) x‖ ≤ ‖deriv f (x ())‖ ∧
      ‖fderiv ℝ (fderiv ℝ fun (x : Unit → ℝ) (_ : Unit) ↦ f (x ())) x‖
        ≤ ‖deriv (deriv f) (x ())‖ := by
  have h1 : ContDiff ℝ 2 fun s (_ : Unit) ↦ f s := contDiff_pi.2 fun _ ↦ hf
  have h2 := hf.differentiable two_ne_zero
  refine ⟨(norm_fderiv_comp_unit_le (h1.differentiable two_ne_zero) x).trans ?_,
    (norm_fderiv_fderiv_comp_unit_le h1 x).trans ?_⟩
  · rw [deriv_const_unit h2, pi_norm_const]
  · rw [deriv_const_unit h2, deriv_const_unit (((contDiff_succ_iff_deriv (n := 1)).1
      hf).2.2.differentiable one_ne_zero), pi_norm_const]

/-- The derivative along the one coordinate of the state is an ordinary derivative. -/
theorem hasLineDerivAt_unit_iff {f : (Unit → ℝ) → E} {d : E} {x : ℝ} :
    HasLineDerivAt ℝ f d (fun _ ↦ x) (Pi.single () 1) ↔ HasDerivAt (fun s ↦ f fun _ ↦ s) d x := by
  have h1 (t : ℝ) : (fun _ : Unit ↦ x) + t • (Pi.single () 1 : Unit → ℝ) = fun _ ↦ x + t := by
    ext; simp
  simp only [HasLineDerivAt, h1]
  refine ⟨fun h ↦ ?_, fun h ↦ HasDerivAt.comp_const_add x 0 (by rwa [add_zero])⟩
  simpa using HasDerivAt.comp_sub_const (f := fun t ↦ f fun _ ↦ x + t) x x (by rwa [sub_self])

end Unit

/-! ### The equation -/

variable {J Ω : Type*} [Fintype J] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ}

/-- **Coefficients with a bounded derivative in the real state**, uniformly on each `[0, T]`,
jointly measurable and bounded at the origin there, are of the kind `IsDifferentiableCoeff`. The
derivative need not be continuous. -/
theorem isDifferentiableCoeff_scalar {b : ℝ≥0 → ℝ → ℝ} {σ : ℝ≥0 → ℝ → J → ℝ}
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ))
    (hb1 : ∀ t, Differentiable ℝ (b t)) (hσ1 : ∀ t, Differentiable ℝ (σ t))
    (h0 : ∀ T, ∃ K : ℝ, ∀ t ≤ T, ‖b t 0‖ ≤ K ∧ ‖σ t 0‖ ≤ K)
    (h1 : ∀ T, ∃ K : ℝ, ∀ t ≤ T, ∀ x, ‖deriv (b t) x‖ ≤ K ∧ ‖deriv (σ t) x‖ ≤ K) :
    IsDifferentiableCoeff (fun t (x : Unit → ℝ) (_ : Unit) ↦ b t (x ()))
      fun t x _ ↦ σ t (x ()) := by
  refine ⟨fun T ↦ ?_, fun t ↦ differentiable_pi.2 fun _ ↦ (hb1 t).comp (differentiable_apply ()),
    fun t ↦ differentiable_pi.2 fun _ ↦ (hσ1 t).comp (differentiable_apply ())⟩
  obtain ⟨K₀, hK₀⟩ := h0 T
  obtain ⟨K₁, hK₁⟩ := h1 T
  have h2 : K₀ ≤ (max K₀.toNNReal K₁.toNNReal : ℝ≥0) :=
    (Real.le_coe_toNNReal K₀).trans (NNReal.coe_le_coe.2 (le_max_left _ _))
  refine ⟨max K₀.toNNReal K₁.toNNReal, .of_scalar hb hσ (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    (fun t ht ↦ (hK₀ t ht).1.trans h2) fun t ht ↦ (hK₀ t ht).2.trans h2⟩
  · exact (lipschitzWith_of_nnNorm_deriv_le (hb1 t) fun x ↦
      NNReal.le_toNNReal_of_coe_le (hK₁ t ht x).1).weaken (le_max_right _ _)
  · exact (lipschitzWith_of_nnNorm_deriv_le (hσ1 t) fun x ↦
      NNReal.le_toNNReal_of_coe_le (hK₁ t ht x).2).weaken (le_max_right _ _)

/-- **Coefficients with bounded continuous derivatives of the orders one and two in the real
state**, uniformly on each `[0, T]`, jointly measurable and bounded at the origin there, are of the
kind `IsTwiceDifferentiableCoeff`. -/
theorem isTwiceDifferentiableCoeff_scalar {b : ℝ≥0 → ℝ → ℝ} {σ : ℝ≥0 → ℝ → J → ℝ}
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ))
    (hb2 : ∀ t, ContDiff ℝ 2 (b t)) (hσ2 : ∀ t, ContDiff ℝ 2 (σ t))
    (h0 : ∀ T, ∃ K : ℝ, ∀ t ≤ T, ‖b t 0‖ ≤ K ∧ ‖σ t 0‖ ≤ K)
    (h1 : ∀ T, ∃ K : ℝ, ∀ t ≤ T, ∀ x, ‖deriv (b t) x‖ ≤ K ∧ ‖deriv (σ t) x‖ ≤ K)
    (h2 : ∀ T, ∃ K : ℝ, ∀ t ≤ T, ∀ x, ‖deriv (deriv (b t)) x‖ ≤ K ∧ ‖deriv (deriv (σ t)) x‖ ≤ K) :
    IsTwiceDifferentiableCoeff (fun t (x : Unit → ℝ) (_ : Unit) ↦ b t (x ()))
      fun t x _ ↦ σ t (x ()) := by
  have hcoord : ContDiff ℝ 2 fun x : Unit → ℝ ↦ x () := by fun_prop
  refine isTwiceDifferentiableCoeff_of_contDiff (measurable_uncurry_unit hb)
    (measurable_uncurry_unit hσ) (fun t ↦ contDiff_pi.2 fun _ ↦ (hb2 t).comp hcoord)
    (fun t ↦ contDiff_pi.2 fun _ ↦ (hσ2 t).comp hcoord) (fun T ↦ (h0 T).imp fun K hK t ht ↦ ?_)
    (fun T ↦ (h1 T).imp fun K hK t ht x ↦ ?_) fun T ↦ (h2 T).imp fun K hK t ht x ↦ ?_
  · simpa only [pi_norm_const, Pi.zero_apply] using hK t ht
  · exact ⟨(norm_fderiv_coeff_unit_le (hb2 t) x).1.trans (hK t ht _).1,
      (norm_fderiv_coeff_unit_le (hσ2 t) x).1.trans (hK t ht _).2⟩
  · exact ⟨(norm_fderiv_coeff_unit_le (hb2 t) x).2.trans (hK t ht _).1,
      (norm_fderiv_coeff_unit_le (hσ2 t) x).2.trans (hK t ht _).2⟩

/-- **The mean of a function of a scalar diffusion is differentiable in the start**, and the
derivative can be taken path by path: the derivative of `x ↦ E g(X x T)` is `E (g'(X x T) Y x T)`,
where `Y x` solves the linearised equation from `1`. The coefficients are Lipschitz and
differentiable in the state. The function `g` is Lipschitz, and differentiable at `X x T` almost
surely: it may fail to be differentiable on a set that `X x T` does not charge. For the price of a
payoff of one asset this is the pathwise delta, and a call, with its kink at the strike, is covered
when `X x T` has no atom there. -/
theorem IsTangentFlow.hasDerivAt_integral_comp {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σ : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ} {X : (Unit → ℝ) → Ω → C(ℝ≥0, Unit → ℝ)}
    {Y : (Unit → ℝ) → Ω → C(ℝ≥0, (Unit → ℝ) →L[ℝ] (Unit → ℝ))} (hY : IsTangentFlow hB b σ X Y)
    (hX : ∀ x, SolvesSDE hB b σ (X x)) (hX0 : ∀ x, ∀ᵐ ω ∂μ, X x ω 0 = x)
    (hc : IsDifferentiableCoeff b σ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {g : ℝ → ℝ}
    {L : ℝ≥0} (hgL : LipschitzWith L g) (T : ℝ≥0) (x : ℝ)
    (hg : ∀ᵐ ω ∂μ, DifferentiableAt ℝ g (X (fun _ ↦ x) ω T ())) :
    HasDerivAt (fun x ↦ ∫ ω, g (X (fun _ ↦ x) ω T ()) ∂μ)
      (∫ ω, deriv g (X (fun _ ↦ x) ω T ()) * Y (fun _ ↦ x) ω T 1 () ∂μ) x := by
  have hd : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (fun y : Unit → ℝ ↦ g (y ())) (X (fun _ ↦ x) ω T) :=
    hg.mono fun ω h ↦ h.comp (X (fun _ ↦ x) ω T) (differentiable_apply () _)
  have h1 := hasLineDerivAt_unit_iff.1 (hY.hasLineDerivAt_integral_comp hX hX0 hc hBc
    (hgL.comp (LipschitzWith.eval (α := fun _ : Unit ↦ ℝ) ())) T (fun _ ↦ x) (Pi.single () 1) hd)
  have h2 : (Pi.single () 1 : Unit → ℝ) = 1 := by ext; simp
  refine h1.congr_deriv (integral_congr_ae (hg.mono fun ω h ↦ ?_))
  have h3 : HasFDerivAt (fun y : Unit → ℝ ↦ g (y ()))
      ((fderiv ℝ g (X (fun _ ↦ x) ω T ())).comp (ContinuousLinearMap.proj ()))
      (X (fun _ ↦ x) ω T) :=
    h.hasFDerivAt.comp (X (fun _ ↦ x) ω T) (hasFDerivAt_apply () _)
  change fderiv ℝ (fun y : Unit → ℝ ↦ g (y ())) (X (fun _ ↦ x) ω T)
    (Y (fun _ ↦ x) ω T (Pi.single () 1)) = _
  rw [h3.fderiv, h2]
  change fderiv ℝ g (X (fun _ ↦ x) ω T ()) (Y (fun _ ↦ x) ω T 1 ()) = _
  rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

/-- **The pathwise derivative in real variables.** On a filtration that contains the null sets at
time zero there are solutions `X x` of `dX = b(t, X) dt + ∑ⱼ σⱼ(t, X) dBʲ` from all starts `x`,
continuous in `x`, and processes `Y x` from `1` that solve the linearised equation
`dY = b'(t, X x) Y dt + ∑ⱼ σⱼ'(t, X x) Y dBʲ`, such that the derivative of `x ↦ E g(X x T)` is
`E (g'(X x T) Y x T)` for every Lipschitz `g` that is differentiable at `X x T` almost surely. -/
theorem exists_isScalarSDESolution_hasDerivAt_integral_comp {b : ℝ≥0 → ℝ → ℝ}
    {σ : ℝ≥0 → ℝ → J → ℝ} (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ))
    (hb1 : ∀ t, Differentiable ℝ (b t)) (hσ1 : ∀ t, Differentiable ℝ (σ t))
    (hz : ∀ T, ∃ K : ℝ, ∀ t ≤ T, ‖b t 0‖ ≤ K ∧ ‖σ t 0‖ ≤ K)
    (h1 : ∀ T, ∃ K : ℝ, ∀ t ≤ T, ∀ x, ‖deriv (b t) x‖ ≤ K ∧ ‖deriv (σ t) x‖ ≤ K) :
    ∃ X Y : ℝ → Ω → C(ℝ≥0, ℝ),
      (∀ x T, IsScalarSDESolution hB b σ T (fun _ ↦ x) fun t ω ↦ X x ω t) ∧
      (∀ x ω, X x ω 0 = x) ∧ (∀ ω, Continuous fun x ↦ X x ω) ∧
      (∀ x, StronglyAdapted ℱ fun t ω ↦ Y x ω t) ∧ (∀ x ω, Y x ω 0 = 1) ∧
      (∀ x T, HasItoDifferential hB T (fun t ω ↦ Y x ω t)
        (fun s ω ↦ deriv (b s) (X x ω s) * Y x ω s)
        fun j s ω ↦ deriv (fun z ↦ σ s z j) (X x ω s) * Y x ω s) ∧
      ∀ (g : ℝ → ℝ) (L : ℝ≥0), LipschitzWith L g → ∀ T x,
        (∀ᵐ ω ∂μ, DifferentiableAt ℝ g (X x ω T)) →
        HasDerivAt (fun x ↦ ∫ ω, g (X x ω T) ∂μ) (∫ ω, deriv g (X x ω T) * Y x ω T ∂μ) x := by
  have hc := isDifferentiableCoeff_scalar hb hσ hb1 hσ1 hz h1
  obtain ⟨X, hXs, hX0, hXc⟩ := hc.isLipschitzCoeff.exists_continuous_solutions h0 hB hBc
  obtain ⟨Y, hY⟩ := hc.exists_isTangentFlow h0 hBc hXs
  let p : C(Unit → ℝ, ℝ) := ⟨fun z ↦ z (), continuous_apply ()⟩
  let V (x : ℝ) (ω : Ω) : C(ℝ≥0, Unit → ℝ) :=
    ⟨fun t ↦ Y (fun _ ↦ x) ω t 1, (Y (fun _ ↦ x) ω).continuous.clm_apply continuous_const⟩
  have ht (x : ℝ) (T : ℝ≥0) := hY.isTangentProcess (fun _ ↦ x) 1 T
  refine ⟨fun x ω ↦ p.comp (X (fun _ ↦ x) ω), fun x ω ↦ p.comp (V x ω),
    fun x T ↦ SolvesSDE.isScalarSDESolution hBc (y := fun _ ↦ x) (hXs fun _ ↦ x)
      (ae_of_all _ fun ω ↦ hX0 (fun _ ↦ x) ω) T,
    fun x ω ↦ congrFun (hX0 (fun _ ↦ x) ω) (),
    fun ω ↦ p.continuous_postcomp.comp ((hXc ω).comp (continuous_pi fun _ ↦ continuous_id)),
    fun x t ↦ ((measurable_pi_apply ()).comp ((ht x t).adapted t).measurable).stronglyMeasurable,
    fun x ω ↦ ?_, fun x T ↦ ?_, fun g L hg T x hd ↦
      hY.hasDerivAt_integral_comp hXs (fun x ↦ ae_of_all _ (hX0 x)) hc hBc hg T x hd⟩
  · change Y (fun _ ↦ x) ω 0 1 () = 1
    rw [hY.start]
    rfl
  · have hbd (s : ℝ≥0) (z v : Unit → ℝ) :
        fderiv ℝ (fun (x : Unit → ℝ) (_ : Unit) ↦ b s (x ())) z v ()
          = deriv (b s) (z ()) * v () := by
      rw [fderiv_comp_unit (f := fun u (_ : Unit) ↦ b s u) (differentiable_pi.2 fun _ ↦ hb1 s),
        deriv_const_unit (hb1 s)]
      simp [mul_comm]
    have hσd (s : ℝ≥0) (z v : Unit → ℝ) (j : J) :
        fderiv ℝ (fun (x : Unit → ℝ) (_ : Unit) ↦ σ s (x ())) z v () j
          = deriv (fun u ↦ σ s u j) (z ()) * v () := by
      rw [fderiv_comp_unit (f := fun u (_ : Unit) ↦ σ s u) (differentiable_pi.2 fun _ ↦ hσ1 s),
        deriv_const_unit (hσ1 s),
        show deriv (σ s) = fun u j ↦ deriv (fun u ↦ σ s u j) u from
          funext fun u ↦ deriv_pi fun j ↦ differentiableAt_pi.1 (hσ1 s u) j]
      simp [mul_comm]
    exact ((ht x T).differential ()).congr (ae_of_all _ fun _ _ _ ↦ rfl)
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ hbd _ _ _)
      fun j ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ hσd _ _ _ j

end MathFinLib.FilteredIto
