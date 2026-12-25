/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.Viscosity.ViscosityComparison
public import MathFinLib.Probability.Brownian.SDE.HJBVerificationDiscounted

/-!
# Classical and viscosity solutions of the stationary Hamilton–Jacobi–Bellman equation

The verification theorems are about a `ControlProblem`, whose state is a vector `x : ι → ℝ` and
whose equation is written with `ControlProblem.hamiltonian`. The comparison theorem for viscosity
solutions is about `hjbOperator` on an inner product space. The coefficients of a control problem,
read on `EuclideanSpace`, are `driftField`, `noiseField` and `rewardField`, and then

`hjbOperator b σ δ f (x, r, p, X) = δ r - sup_a hamiltonian p X x a`.

So a `C²` supersolution, subsolution or solution of the stationary equation `δ v = sup_a (L^a v + f)`
is a viscosity one. Under the hypotheses of the comparison theorem, a bounded `C²` solution on the
whole space is the only bounded viscosity solution, and if a control attains the maximum, every
bounded viscosity solution is the value of the problem. That the value function of a control problem
is a viscosity solution when there is no `C²` solution is not proved here.

The operator takes the coefficients at one time. The statements take them at the time `0`; the
stationary equation is the equation of a problem whose coefficients do not depend on time.

## Main definitions

* `ControlProblem.driftField`, `ControlProblem.noiseField`, `ControlProblem.rewardField`: the
  coefficients on `EuclideanSpace`.

## Main results

* `ControlProblem.hamiltonian_eq_diffusionOperator`,
  `ControlProblem.hjbOperator_eq_sub_iSup_hamiltonian`: the two forms of the equation.
* `ControlProblem.isViscositySupersolution_hjbOperator_iff`,
  `ControlProblem.isViscositySubsolution_hjbOperator_iff`: for a `C²` function, a viscosity
  inequality is the classical one.
* `ControlProblem.IsStationarySupersolution.eq_of_isViscositySolution`: uniqueness.
* `ControlProblem.IsStationarySupersolution.isGreatest_of_isViscositySolution`: a bounded viscosity
  solution is the value of the problem.

## References

* [M. G. Crandall, H. Ishii and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*][CrandallIshiiLions1992], sections 2 and 5
* [H. Pham, *Continuous-time Stochastic Control and Optimization with Financial
  Applications*][Pham2009], Chapters 3 and 4

## Tags

stochastic control, Hamilton–Jacobi–Bellman equation, viscosity solution, verification theorem,
uniqueness, MSC 49L25, MSC 35D40, MSC 49L20, JEL C61
-/

@[expose] public section

noncomputable section
namespace MathFinLib.StochasticControl

open MeasureTheory ProbabilityTheory Filter Topology Set Bornology
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal RealInnerProductSpace Gradient InnerProduct

namespace ControlProblem

variable {ι J A : Type*} [MeasurableSpace A] (P : ControlProblem ι J A) [Fintype ι] [Fintype J]

/-- The drift of a control problem as a vector field on `EuclideanSpace`. -/
def driftField (t : ℝ≥0) (a : A) (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ P.drift i t y.ofLp a

/-- The noise coefficients of a control problem as a linear map from the space of the noise: the
`j`-th unit vector goes to the column of the `j`-th Brownian motion. -/
def noiseField (t : ℝ≥0) (a : A) (y : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ ι :=
  ∑ j, (EuclideanSpace.proj j).smulRight (WithLp.toLp 2 fun i ↦ P.noise i j t y.ofLp a)

/-- The running reward of a control problem as a function on `EuclideanSpace`. -/
def rewardField (t : ℝ≥0) (a : A) (y : EuclideanSpace ℝ ι) : ℝ := P.running t y.ofLp a

/-- **The Hamiltonian is the operator of a diffusion.** At a vector `p` with the coordinates of the
first derivatives and an operator `X` with the form of the second derivatives, the Hamiltonian of a
control is `diffusionOperator` for the coefficients of this control, without discount. -/
theorem hamiltonian_eq_diffusionOperator {V_x : ι → ℝ × (ι → ℝ) → ℝ}
    {V_xx : ι → ι → ℝ × (ι → ℝ) → ℝ} {t : ℝ≥0} {x : ι → ℝ} {p : EuclideanSpace ℝ ι}
    {X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hp : ∀ i, p i = V_x i (t, x))
    (hX : ∀ h k : EuclideanSpace ℝ ι, ⟪X h, k⟫ = ∑ i, ∑ m, V_xx i m (t, x) * h m * k i)
    (a : A) (r : ℝ) :
    P.hamiltonian V_x V_xx t x a = diffusionOperator (P.driftField t a) (P.noiseField t a)
      (fun _ ↦ 0) (P.rewardField t a) (WithLp.toLp 2 x) r p X := by
  classical
  have hS (j : J) : P.noiseField t a (WithLp.toLp 2 x) (EuclideanSpace.basisFun J ℝ j)
      = WithLp.toLp 2 fun i ↦ P.noise i j t x a := by
    rw [noiseField, sum_apply, Finset.sum_eq_single j]
    · simp [EuclideanSpace.basisFun_apply]
    · intro k _ hk
      simp [EuclideanSpace.basisFun_apply, hk]
    · simp
  have hd : ⟪P.driftField t a (WithLp.toLp 2 x), p⟫ = ∑ i, V_x i (t, x) * P.drift i t x a := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [driftField, RCLike.inner_apply, conj_trivial, hp]
  have h2 : ∑ j, ∑ i, ∑ k, V_xx i k (t, x) * P.noise k j t x a * P.noise i j t x a
      = ∑ i, ∑ k, V_xx i k (t, x) * ∑ m, P.noise i m t x a * P.noise k m t x a := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [diffusionOperator, hd,
    ContinuousLinearMap.trace_comp_adjoint_comp (EuclideanSpace.basisFun J ℝ)]
  simp only [hS, hX]
  rw [h2, hamiltonian, rewardField]
  ring

/-- **The two forms of the Hamilton–Jacobi–Bellman equation.** At the discount rate `δ` the operator
`hjbOperator` of the coefficients is `δ r` minus the supremum of the Hamiltonians, if the
coefficients are bounded in the control at the point. -/
theorem hjbOperator_eq_sub_iSup_hamiltonian [Nonempty A] {V_x : ι → ℝ × (ι → ℝ) → ℝ}
    {V_xx : ι → ι → ℝ × (ι → ℝ) → ℝ} {t : ℝ≥0} {x : ι → ℝ} {p : EuclideanSpace ℝ ι}
    {X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hp : ∀ i, p i = V_x i (t, x))
    (hX : ∀ h k : EuclideanSpace ℝ ι, ⟪X h, k⟫ = ∑ i, ∑ m, V_xx i m (t, x) * h m * k i)
    (hb : BddAbove (range fun a ↦ ‖P.driftField t a (WithLp.toLp 2 x)‖))
    (hσ : BddAbove (range fun a ↦ ‖P.noiseField t a (WithLp.toLp 2 x)‖))
    (hf : BddAbove (range fun a ↦ P.rewardField t a (WithLp.toLp 2 x))) (δ r : ℝ) :
    hjbOperator (P.driftField t) (P.noiseField t) (fun _ _ ↦ δ) (P.rewardField t)
      (WithLp.toLp 2 x) r p X = δ * r - ⨆ a, P.hamiltonian V_x V_xx t x a := by
  rw [hjbOperator_const hb hσ hf]
  congr 1
  refine iSup_congr fun a ↦ ?_
  rw [P.hamiltonian_eq_diffusionOperator hp hX a 0]
  simp [diffusionOperator]

variable [DecidableEq ι]

/-- The gradient of a function of the coordinates, read on `EuclideanSpace`. -/
private theorem gradient_comp_ofLp (v : (ι → ℝ) → ℝ) (y : EuclideanSpace ℝ ι) (i : ι) :
    (∇ (fun z : EuclideanSpace ℝ ι ↦ v z.ofLp) y) i = pd v i y.ofLp := by
  have h1 : fderiv ℝ (fun z : EuclideanSpace ℝ ι ↦ v z.ofLp) y
      = (fderiv ℝ v y.ofLp).comp
        (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).toContinuousLinearMap :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).comp_right_fderiv (f := v) (x := y)
  have h2 : ⟪∇ (fun z : EuclideanSpace ℝ ι ↦ v z.ofLp) y, EuclideanSpace.single i 1⟫
      = fderiv ℝ (fun z : EuclideanSpace ℝ ι ↦ v z.ofLp) y (EuclideanSpace.single i 1) :=
    InnerProductSpace.toDual_symm_apply
  have h3 : (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).toContinuousLinearMap
      (EuclideanSpace.single i 1) = Pi.single i 1 := rfl
  rw [EuclideanSpace.inner_single_right, h1, ContinuousLinearMap.comp_apply, h3] at h2
  simpa [pd] using h2

/-- The second derivative of a `C²` function of the coordinates, read on `EuclideanSpace`. -/
private theorem inner_fderiv_gradient_comp_ofLp {v : (ι → ℝ) → ℝ} {y : EuclideanSpace ℝ ι}
    (hv : ContDiffAt ℝ 2 v y.ofLp) (h k : EuclideanSpace ℝ ι) :
    ⟪fderiv ℝ (∇ fun z : EuclideanSpace ℝ ι ↦ v z.ofLp) y h, k⟫
      = ∑ i, ∑ m, pd2 v m i y.ofLp * h m * k i := by
  set e := PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ with he
  set w : EuclideanSpace ℝ ι → ℝ := fun z ↦ v z.ofLp with hw
  have hw2 : ContDiffAt ℝ 2 w y := hv.comp y e.contDiff.contDiffAt
  have h2 : HasFDerivAt (∇ w) (fderiv ℝ (∇ w) y) y :=
    hw2.eventually_hasGradientAt_and_hasFDerivAt.2
  have h3 : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) y) y :=
    ((hw2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h4 := h2.inner ℝ (hasFDerivAt_const k y)
  have h5 := h3.clm_apply (hasFDerivAt_const k y)
  have heq : (fun z ↦ ⟪∇ w z, k⟫) = fun z ↦ fderiv ℝ w z k :=
    funext fun z ↦ InnerProductSpace.toDual_symm_apply
  rw [heq] at h4
  have h6 : ⟪fderiv ℝ (∇ w) y h, k⟫ = fderiv ℝ (fderiv ℝ w) y h k := by
    have := congrArg (fun L : EuclideanSpace ℝ ι →L[ℝ] ℝ ↦ L h) (h4.unique h5)
    simpa using this
  have hfw : fderiv ℝ w = fun z ↦ (fderiv ℝ v (e z)).comp e.toContinuousLinearMap :=
    funext fun z ↦ e.comp_right_fderiv (f := v) (x := z)
  have h7 : HasFDerivAt (fun z ↦ fderiv ℝ v (e z))
      ((fderiv ℝ (fderiv ℝ v) y.ofLp).comp e.toContinuousLinearMap) y :=
    (((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).comp y
      e.hasFDerivAt
  have h8 := h7.clm_comp (hasFDerivAt_const e.toContinuousLinearMap y)
  rw [← hfw] at h8
  have h9 : fderiv ℝ (fderiv ℝ w) y h k = fderiv ℝ (fderiv ℝ v) y.ofLp h.ofLp k.ofLp := by
    rw [h3.unique h8]
    simp [he]
    rfl
  have hs (g : ι → ℝ) : ∑ i, g i • (Pi.single i 1 : ι → ℝ) = g := by
    conv_rhs => rw [← Finset.univ_sum_single g]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Pi.single_smul', smul_eq_mul, mul_one]
  have h10 : fderiv ℝ (fderiv ℝ v) y.ofLp h.ofLp k.ofLp
      = fderiv ℝ (fderiv ℝ v) y.ofLp (∑ m, h m • Pi.single m 1) (∑ i, k i • Pi.single i 1) := by
    rw [hs, hs]
  rw [h6, h9, h10]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, pd2, Finset.mul_sum]
  first
    | exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    | (rw [Finset.sum_comm]
       exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring)

/-! ### `C²` functions -/

variable {P} {δ : ℝ} {v : (ι → ℝ) → ℝ}

/-- The operator at the derivatives of a `C²` function. -/
private theorem hjbOperator_comp_ofLp [Nonempty A] (hv : ContDiffOn ℝ 2 v P.domain)
    (hb : ∀ y, BddAbove (range fun a ↦ ‖P.driftField 0 a y‖))
    (hσ : ∀ y, BddAbove (range fun a ↦ ‖P.noiseField 0 a y‖))
    (hf : ∀ y, BddAbove (range fun a ↦ P.rewardField 0 a y)) {y : EuclideanSpace ℝ ι}
    (hy : y.ofLp ∈ P.domain) :
    hjbOperator (P.driftField 0) (P.noiseField 0) (fun _ _ ↦ δ) (P.rewardField 0) y (v y.ofLp)
        (∇ (fun z : EuclideanSpace ℝ ι ↦ v z.ofLp) y)
        (fderiv ℝ (∇ fun z : EuclideanSpace ℝ ι ↦ v z.ofLp) y)
      = δ * v y.ofLp - ⨆ a, P.hamiltonian (fun i p ↦ pd v i p.2) (fun i k p ↦ pd2 v k i p.2) 0
          y.ofLp a :=
  P.hjbOperator_eq_sub_iSup_hamiltonian (t := 0) (x := y.ofLp)
    (V_x := fun i p ↦ pd v i p.2) (V_xx := fun i k p ↦ pd2 v k i p.2)
    (gradient_comp_ofLp v y)
    (inner_fderiv_gradient_comp_ofLp (hv.contDiffAt (P.isOpen_domain.mem_nhds hy)))
    (hb y) (hσ y) (hf y) δ (v y.ofLp)

/-- A `C²` function of the coordinates is `C²` on `EuclideanSpace`. -/
private theorem contDiffOn_comp_ofLp {v : (ι → ℝ) → ℝ} {D : Set (ι → ℝ)} (hv : ContDiffOn ℝ 2 v D) :
    ContDiffOn ℝ 2 (fun y : EuclideanSpace ℝ ι ↦ v y.ofLp) (WithLp.ofLp ⁻¹' D) :=
  hv.comp_continuousLinearMap (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).toContinuousLinearMap

private theorem antitone_hjbOperator_fields
    (hb : ∀ y, BddAbove (range fun a ↦ ‖P.driftField 0 a y‖))
    (hσ : ∀ y, BddAbove (range fun a ↦ ‖P.noiseField 0 a y‖))
    (hf : ∀ y, BddAbove (range fun a ↦ P.rewardField 0 a y)) (y : EuclideanSpace ℝ ι) (r : ℝ)
    (p : EuclideanSpace ℝ ι) :
    Antitone
      (hjbOperator (P.driftField 0) (P.noiseField 0) (fun _ _ ↦ δ) (P.rewardField 0) y r p) :=
  antitone_hjbOperator (hb y) (hσ y) ⟨|δ|, forall_mem_range.2 fun _ ↦ le_rfl⟩ (hf y) r p

/-- **A `C²` function is a viscosity supersolution exactly when it is a classical one.** The
coefficients, at the time `0`, are bounded in the control at every point. -/
theorem isViscositySupersolution_hjbOperator_iff [Nonempty A] (hv : ContDiffOn ℝ 2 v P.domain)
    (hb : ∀ y, BddAbove (range fun a ↦ ‖P.driftField 0 a y‖))
    (hσ : ∀ y, BddAbove (range fun a ↦ ‖P.noiseField 0 a y‖))
    (hf : ∀ y, BddAbove (range fun a ↦ P.rewardField 0 a y)) :
    IsViscositySupersolution
        (hjbOperator (P.driftField 0) (P.noiseField 0) (fun _ _ ↦ δ) (P.rewardField 0))
        (WithLp.ofLp ⁻¹' P.domain) (fun y : EuclideanSpace ℝ ι ↦ v y.ofLp) ↔
      ∀ x ∈ P.domain, ⨆ a, P.hamiltonian (fun i p ↦ pd v i p.2) (fun i k p ↦ pd2 v k i p.2) 0 x a
        ≤ δ * v x := by
  rw [isViscositySupersolution_iff_of_contDiffOn
    (P.isOpen_domain.preimage (PiLp.continuous_ofLp 2 _)) (contDiffOn_comp_ofLp hv)
    (antitone_hjbOperator_fields hb hσ hf)]
  refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · have h1 := h (WithLp.toLp 2 x) hx
    rw [hjbOperator_comp_ofLp hv hb hσ hf (y := WithLp.toLp 2 x) hx] at h1
    exact sub_nonneg.1 h1
  · rw [hjbOperator_comp_ofLp hv hb hσ hf hy]
    exact sub_nonneg.2 (h _ hy)

/-- **A `C²` function is a viscosity subsolution exactly when it is a classical one.** The
coefficients, at the time `0`, are bounded in the control at every point. -/
theorem isViscositySubsolution_hjbOperator_iff [Nonempty A] (hv : ContDiffOn ℝ 2 v P.domain)
    (hb : ∀ y, BddAbove (range fun a ↦ ‖P.driftField 0 a y‖))
    (hσ : ∀ y, BddAbove (range fun a ↦ ‖P.noiseField 0 a y‖))
    (hf : ∀ y, BddAbove (range fun a ↦ P.rewardField 0 a y)) :
    IsViscositySubsolution
        (hjbOperator (P.driftField 0) (P.noiseField 0) (fun _ _ ↦ δ) (P.rewardField 0))
        (WithLp.ofLp ⁻¹' P.domain) (fun y : EuclideanSpace ℝ ι ↦ v y.ofLp) ↔
      ∀ x ∈ P.domain, δ * v x ≤
        ⨆ a, P.hamiltonian (fun i p ↦ pd v i p.2) (fun i k p ↦ pd2 v k i p.2) 0 x a := by
  rw [isViscositySubsolution_iff_of_contDiffOn
    (P.isOpen_domain.preimage (PiLp.continuous_ofLp 2 _)) (contDiffOn_comp_ofLp hv)
    (antitone_hjbOperator_fields hb hσ hf)]
  refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · have h1 := h (WithLp.toLp 2 x) hx
    rw [hjbOperator_comp_ofLp hv hb hσ hf (y := WithLp.toLp 2 x) hx] at h1
    exact sub_nonpos.1 h1
  · rw [hjbOperator_comp_ofLp hv hb hσ hf hy]
    exact sub_nonpos.2 (h _ hy)

/-! ### The comparison theorem and the value of the problem -/

/-- **A bounded `C²` solution is the only bounded viscosity solution.** Let the state live on the
whole space and `δ > 0`, let the drift and the noise at the time `0` be `K`-Lipschitz in the state,
uniformly in the control, and bounded in the control at `0`, and the running rewards uniformly
equicontinuous and bounded above in the control. If `v` is a bounded `C²` solution of the
stationary equation, then every bounded viscosity solution of the equation is `v`. -/
theorem IsStationarySupersolution.eq_of_isViscositySolution [Nonempty A] {K : ℝ≥0}
    (hv : P.IsStationarySupersolution δ v)
    (hsol : ∀ x, δ * v x ≤
      ⨆ a, P.hamiltonian (fun i p ↦ pd v i p.2) (fun i k p ↦ pd2 v k i p.2) 0 x a)
    (hdom : P.domain = univ) {C : ℝ} (hC : ∀ x, |v x| ≤ C) (hδ : 0 < δ)
    (hb : ∀ a, LipschitzWith K (P.driftField 0 a))
    (hb₀ : BddAbove (range fun a ↦ ‖P.driftField 0 a 0‖))
    (hσ : ∀ a, LipschitzWith K (P.noiseField 0 a))
    (hσ₀ : BddAbove (range fun a ↦ ‖P.noiseField 0 a 0‖))
    (hf : UniformEquicontinuous (P.rewardField 0))
    (hf' : ∀ y, BddAbove (range fun a ↦ P.rewardField 0 a y)) {w : EuclideanSpace ℝ ι → ℝ}
    (hw : IsViscositySolution
      (hjbOperator (P.driftField 0) (P.noiseField 0) (fun _ _ ↦ δ) (P.rewardField 0)) univ w)
    (hwb : IsBounded (range w)) : w = fun y ↦ v y.ofLp := by
  obtain ⟨B, -, hB⟩ := LipschitzWith.exists_norm_le_mul_one_add_norm hb hb₀
  obtain ⟨S, -, hS⟩ := LipschitzWith.exists_norm_le_mul_one_add_norm hσ hσ₀
  have hbx (y : EuclideanSpace ℝ ι) : BddAbove (range fun a ↦ ‖P.driftField 0 a y‖) :=
    ⟨B * (1 + ‖y‖), forall_mem_range.2 fun a ↦ hB a y⟩
  have hσx (y : EuclideanSpace ℝ ι) : BddAbove (range fun a ↦ ‖P.noiseField 0 a y‖) :=
    ⟨S * (1 + ‖y‖), forall_mem_range.2 fun a ↦ hS a y⟩
  have hO : (WithLp.ofLp ⁻¹' P.domain : Set (EuclideanSpace ℝ ι)) = univ := by
    rw [hdom, preimage_univ]
  have h1 := (isViscositySubsolution_hjbOperator_iff (δ := δ) hv.contDiffOn hbx hσx hf').2
    fun x _ ↦ hsol x
  have h2 := (isViscositySupersolution_hjbOperator_iff (δ := δ) hv.contDiffOn hbx hσx hf').2
    fun x hx ↦ ciSup_le (hv.hamiltonian_le 0 x hx)
  rw [hO] at h1 h2
  refine hw.eq_of_hjbOperator hδ hb hb₀ hσ hσ₀ (fun _ _ ↦ le_rfl)
    (UniformEquicontinuous.comp (F := fun (_ : Unit) (_ : EuclideanSpace ℝ ι) ↦ δ)
      (uniformEquicontinuous_unique.2 uniformContinuous_const) fun _ : A ↦ ())
    (fun _ ↦ ⟨δ, forall_mem_range.2 fun _ ↦ le_rfl⟩) hf hf' ⟨h1, h2⟩ hwb ?_
  exact (isBounded_iff_forall_norm_le).2 ⟨C, forall_mem_range.2 fun y ↦ hC _⟩

/-- **A bounded viscosity solution is the value of the problem.** Under the hypotheses of
`eq_of_isViscositySolution`, let an admissible control attain the maximum in the stationary equation
for `v` along its path and have an expected discounted reward other than `-∞`. Then every bounded
viscosity solution of the equation, at the start, is the greatest expected discounted reward over
all admissible controls. -/
theorem IsStationarySupersolution.isGreatest_of_isViscositySolution [Nonempty A] {K : ℝ≥0}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {x : ι → ℝ} {u : ℝ≥0 → Ω → A} {X : ι → ℝ≥0 → Ω → ℝ}
    (hv : P.IsStationarySupersolution δ v)
    (hsol : ∀ x, δ * v x ≤
      ⨆ a, P.hamiltonian (fun i p ↦ pd v i p.2) (fun i k p ↦ pd2 v k i p.2) 0 x a)
    (hdom : P.domain = univ) {C : ℝ} (hC : ∀ x, |v x| ≤ C) (hδ : 0 < δ)
    (hb : ∀ a, LipschitzWith K (P.driftField 0 a))
    (hb₀ : BddAbove (range fun a ↦ ‖P.driftField 0 a 0‖))
    (hσ : ∀ a, LipschitzWith K (P.noiseField 0 a))
    (hσ₀ : BddAbove (range fun a ↦ ‖P.noiseField 0 a 0‖))
    (hf : UniformEquicontinuous (P.rewardField 0))
    (hf' : ∀ y, BddAbove (range fun a ↦ P.rewardField 0 a y))
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h : P.IsPerpetualControl hB 0 x u X)
    (hu : ∀ᵐ p ∂(timeMeasure.prod μ).restrict (P.activeSet 0 X),
      P.hamiltonian (fun i p ↦ pd v i p.2) (fun i k p ↦ pd2 v k i p.2) p.1 (fun k ↦ X k p.1 p.2)
        (u p.1 p.2) = δ * v fun k ↦ X k p.1 p.2)
    (hJ : (P.discount δ).expectedReward μ 0 u X ≠ ⊥) {w : EuclideanSpace ℝ ι → ℝ}
    (hw : IsViscositySolution
      (hjbOperator (P.driftField 0) (P.noiseField 0) (fun _ _ ↦ δ) (P.rewardField 0)) univ w)
    (hwb : IsBounded (range w)) :
    IsGreatest {r | ∃ a Y, P.IsPerpetualControl hB 0 x a Y ∧
      r = (P.discount δ).expectedReward μ 0 a Y} (w (WithLp.toLp 2 x) : EReal) := by
  rw [hv.eq_of_isViscositySolution hsol hdom hC hδ hb hb₀ hσ hσ₀ hf hf' hw hwb]
  refine hv.isGreatest_of_bounded hδ hBc (hdom ▸ mem_univ x) (fun y _ ↦ hC y) h hu ?_ hJ
  filter_upwards [exit_mem_states h] with ω hω τ hτ
  exact absurd (hdom ▸ mem_univ _) (hω τ hτ).2

end ControlProblem

end MathFinLib.StochasticControl
