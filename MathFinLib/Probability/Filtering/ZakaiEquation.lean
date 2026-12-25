/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.BoundedVariationPath
public import MathFinLib.Probability.Analysis.Viscosity.ViscosityComparison
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonClock
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonItoFormula
public import MathFinLib.Probability.Brownian.Ito.Filtered.FiniteMeanEnergy
public import MathFinLib.Probability.Brownian.Ito.Filtered.IntegrationByParts
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoSecondMoment
public import MathFinLib.Probability.Filtering.EnergyIdentity

/-!
# The Zakai equation of a singularly controlled system

A signal `X` in `ℝ^d` with drift `b` and volatility `σ` is moved by a control `ν`, an adapted
right-continuous process with paths of finite variation, and is seen only through an observation
with drift `g(X)`. Under a reference measure `P` the observation is a Brownian family `B`. The
unnormalised conditional law `ζ_t` of the signal solves the Zakai equation

`ζ_t(φ) = ζ_0(φ) + ∫₀ᵗ ζ_s(A_s φ) ds + Σ_j ∫₀ᵗ ζ_{s-}(φ g_j) dB^j`
`  + ∫₀ᵗ ζ_{s-}(Dφ) dν_s + Σ_{s ≤ t} ζ_{s-}(φ(· + Δν_s) - φ - Dφ · Δν_s)`.

This file defines the equation and its solutions with values in the finite measures. It does not
define the filter and does not show that the filter solves the equation; that is Theorem 3.4 of the
source. The jump times of `ν` are not restricted and may accumulate.

The file also proves what the uniqueness theorem needs about one solution. It is jointly measurable
and agrees with its left limits at almost every time. The second moment of its mass `m_t = ζ_t(E)`
is at most `ξ(E)² exp (Cg² t)`. No moment is assumed for this. The generator and the control terms
vanish on constants, so `m` is `ξ(E)` plus a stochastic integral. The equation is stopped at a
common energy level, where the isometry applies, Gronwall's inequality gives a bound that does not
depend on the level, and Fatou's lemma removes the stop. Lemma 4.3 of the source is a moment bound
for the smoothed solution, under continuity of the control.

## How the definition reads

* Time is `ℝ≥0` and the horizon is `T`. The paths of `ν` have bounded variation on all of `ℝ≥0`; a
  control on `[0, T]` is extended by its value at `T`.
* `ζ` is the solution and `ζm` is its family of left limits. Càdlàg paths (`IsCadlag`) in Mathlib's
  `FiniteMeasure E`, with `Function.leftLim`, would describe the same paths. They are not used,
  because the integrals, the adaptedness and the densities are stated for `Measure E`; so the left
  limits are a second family. The value `ζm 0` does not enter the equation, which starts after time
  zero. It has to be a finite measure, and `ζ 0` is a possible choice.
* The integrands `ζ_{s-}(φ g_j)` are assumed predictable with square integrable paths, in the field
  `square_integrable`. For a `g` that does not depend on the outcome this holds with `ζm 0 = ζ 0`
  (`pathwiseSquareIntegrable_integral_leftLimit`). Otherwise it is a condition on `ζ` and `g`.
* The jump of the control at time zero is the field `initial`: `ζ 0` is the initial law `ξ` moved by
  `ν 0`. The equation is then required over `(0, t]`.
* The two control terms are written together, as `zakaiControl`: the integral of `ζ_{s-}(Dφ)` over
  the complement of the jump times, and the sum of `ζ_{s-}(φ(· + Δν_s) - φ)` over the jump times.
* Test functions do not depend on time. The equation in the source has test functions of class
  `C^{1,2}`, so its solutions satisfy the equation here, and uniqueness here is the stronger
  statement.
* The coefficients `b`, `σ` and `g` may depend on the outcome.
* The source has an observation noise with a matrix `γ(t)`. It is absorbed here: `g` stands for
  `γ⁻¹ h`, with `h` the drift of the observation, and `B` is the normalised observation.
* The filtration `ℱ` is any filtration for which `B` is a Brownian family.
* The source bounds the total variation of the control by a constant and asks for a third moment of
  the initial law, which is a probability measure. Here the variation is finite on each path, and
  the initial law is any measure for which the solution has finite values. The bounds on `b`, `σ`
  and `g` are Assumption 4.1 of the source.
* The paths are right-continuous with left limits for every outcome. The filtration of the source is
  complete, so there a null set of paths can be changed.
* The source states its equation (3.8) "P-a.s., t ∈ [0, T]". Here one null set serves all times, for
  each test function in the equation and for the whole path in the uniqueness theorem. The two
  readings agree, because both sides of the equation are right-continuous in `t`.
* The source writes `ζ_s(φ g_j)` in the stochastic integral. It agrees with `ζ_{s-}(φ g_j)` for
  almost every `s`.

## Main definitions

* `IsZakaiTest`, `zakaiGenerator`, `zakaiControl`: test functions, generator and control terms.
* `ZakaiSetting`: the standing assumptions on coefficients, Brownian family and control.
* `IsZakaiSolution`: solutions with values in the finite measures.

## Main results

* `pathwiseSquareIntegrable_integral_leftLimit`: the integrands of the stochastic integrals are
  predictable with square integrable paths when `g` does not depend on the outcome.
* `zakaiGenerator_eq_generator`: in coordinates the generator is the one of Itô's formula.
* `diffusionOperator_eq_zakaiGenerator`: it is the operator of the Hamilton–Jacobi–Bellman equation
  without discount and reward, at the derivatives of the function.
* `zakaiGenerator_cos`, `zakaiGenerator_sin`, `isZakaiTest_cos`, `isZakaiTest_sin`: the functions
  `cos ⟪l, ·⟫` and `sin ⟪l, ·⟫` are test functions, and the generator acts on them as in
  `KernelEstimate`.
* `integral_shift_eq_add_zakaiControl`: a law on the line moved by a path of finite variation solves
  the equation without drift, volatility and observation.
* `ZakaiSetting.measurable_control`, `IsZakaiSolution.measurable_uncurry`,
  `IsZakaiSolution.measurable_leftLimit`: joint measurability.
* `IsZakaiSolution.ae_leftLimit_eq`, `IsZakaiSolution.ae_ae_leftLimit_eq`: a solution agrees with
  its left limits at almost every time.
* `IsZakaiSolution.mass_eq`: the equation of the mass.
* `IsZakaiSolution.lintegral_mass_sq_le`: the second moment of the mass.
* `IsZakaiSolution.lintegral_energy_lt_top`: the integrands `ζ_{s-}(φ g_j)` of the stochastic
  integrals have finite mean energy, for each bounded measurable `φ`.

## References

* [A. Calvia and G. Ferrari, *Nonlinear Filtering of Partially Observed Systems Arising in Singular
  Stochastic Optimal Control*][CalviaFerrari2022], equation (3.8)
  and §4

## Tags

Zakai equation, singular control, nonlinear filtering, random measure, total mass, Itô isometry,
localisation, MSC 60G35, MSC 60H15, MSC 60G57, MSC 93E11
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology ProbabilityTheory
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_singleton timeMeasure_Ioc)
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
open MathFinLib.FilteredIto.CommonStopping
open MathFinLib.FilteredIto.CommonIto (generator pd pd2)
open scoped RealInnerProductSpace ENNReal NNReal BoundedContinuousFunction

namespace MathFinLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Trigonometric functions of a linear form -/

/-- The derivative of `cos ⟪l, ·⟫`. -/
lemma fderiv_cos_inner (l : E) :
    fderiv ℝ (fun x ↦ cos ⟪l, x⟫) = fun x ↦ -sin ⟪l, x⟫ • innerSL ℝ l :=
  funext fun x ↦ ((innerSL ℝ l).hasFDerivAt (x := x)).cos.fderiv

/-- The derivative of `sin ⟪l, ·⟫`. -/
lemma fderiv_sin_inner (l : E) :
    fderiv ℝ (fun x ↦ sin ⟪l, x⟫) = fun x ↦ cos ⟪l, x⟫ • innerSL ℝ l :=
  funext fun x ↦ ((innerSL ℝ l).hasFDerivAt (x := x)).sin.fderiv

/-- The second derivative of `cos ⟪l, ·⟫`. -/
lemma fderiv_fderiv_cos_inner (l x : E) :
    fderiv ℝ (fderiv ℝ fun x ↦ cos ⟪l, x⟫) x
      = (-(cos ⟪l, x⟫ • innerSL ℝ l)).smulRight (innerSL ℝ l) := by
  rw [fderiv_cos_inner]
  exact ((innerSL ℝ l).hasFDerivAt (x := x)).sin.neg.smul_const (innerSL ℝ l) |>.fderiv

/-- The second derivative of `sin ⟪l, ·⟫`. -/
lemma fderiv_fderiv_sin_inner (l x : E) :
    fderiv ℝ (fderiv ℝ fun x ↦ sin ⟪l, x⟫) x
      = (-sin ⟪l, x⟫ • innerSL ℝ l).smulRight (innerSL ℝ l) := by
  rw [fderiv_sin_inner]
  exact ((innerSL ℝ l).hasFDerivAt (x := x)).cos.smul_const (innerSL ℝ l) |>.fderiv

/-! ### Test functions and the generator -/

/-- A test function of the Zakai equation: twice continuously differentiable, and bounded together
with its first two derivatives. -/
structure IsZakaiTest (φ : E → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 φ
  bounded : ∃ C, ∀ x, |φ x| ≤ C ∧ ‖fderiv ℝ φ x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ C

variable {ι : Type*} [Fintype ι]

/-- The generator `A φ = ⟪b, ∇φ⟫ + (Σ_k D²φ(σ_k, σ_k)) / 2`, with `σ` given by its columns. -/
noncomputable def zakaiGenerator (b : E → E) (σ : E → PiLp 2 fun _ : ι ↦ E) (φ : E → ℝ)
    (x : E) : ℝ :=
  fderiv ℝ φ x (b x) + (∑ k, fderiv ℝ (fderiv ℝ φ) x (σ x k) (σ x k)) / 2

/-- In the coordinates of `EuclideanSpace` the generator of the Zakai equation is the `generator` of
Itô's formula, with the diffusion matrix `A i k = Σ_j σ_j i * σ_j k`. -/
lemma zakaiGenerator_eq_generator {d : Type*} [Fintype d] [DecidableEq d]
    {φ : EuclideanSpace ℝ d → ℝ} (hφ : ContDiff ℝ 2 φ)
    (b : EuclideanSpace ℝ d → EuclideanSpace ℝ d)
    (σ : EuclideanSpace ℝ d → PiLp 2 fun _ : ι ↦ EuclideanSpace ℝ d) (x : EuclideanSpace ℝ d) :
    zakaiGenerator b σ φ x
      = generator (b x) (fun i k ↦ ∑ j, σ x j i * σ x j k) (fun z ↦ φ (WithLp.toLp 2 z)) x := by
  let L : (d → ℝ) ≃L[ℝ] EuclideanSpace ℝ d := (EuclideanSpace.equiv d ℝ).symm
  have h1 (z v : d → ℝ) : fderiv ℝ (fun z ↦ φ (WithLp.toLp 2 z)) z v = fderiv ℝ φ (L z) (L v) := by
    change fderiv ℝ (φ ∘ L) z v = _
    rw [L.comp_right_fderiv]; rfl
  have hd : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have h2 (z v w : d → ℝ) : fderiv ℝ (fderiv ℝ fun z ↦ φ (WithLp.toLp 2 z)) z v w
      = fderiv ℝ (fderiv ℝ φ) (L z) (L v) (L w) := by
    have he : (fderiv ℝ fun z ↦ φ (WithLp.toLp 2 z))
        = fun z ↦ (fderiv ℝ φ (L z)).comp (L : (d → ℝ) →L[ℝ] EuclideanSpace ℝ d) :=
      funext fun z ↦ ContinuousLinearMap.ext fun v ↦ h1 z v
    have hc : HasFDerivAt (fun z ↦ fderiv ℝ φ (L z)) _ z :=
      (hd (L z)).hasFDerivAt.comp z L.hasFDerivAt
    rw [he, (hc.clm_comp (hasFDerivAt_const (L : (d → ℝ) →L[ℝ] EuclideanSpace ℝ d) z)).fderiv]
    simp
  have hs (v : EuclideanSpace ℝ d) : v = ∑ i, v i • L (Pi.single i 1) := by
    ext k
    simp [L, Finset.sum_apply, Pi.single_apply]
  have hb : fderiv ℝ φ x (b x) = ∑ i, b x i * fderiv ℝ φ x (L (Pi.single i 1)) := by
    conv_lhs => rw [hs (b x)]
    simp [map_sum]
  have hσ (j : ι) : fderiv ℝ (fderiv ℝ φ) x (σ x j) (σ x j) = ∑ i, ∑ k,
      σ x j i * σ x j k * fderiv ℝ (fderiv ℝ φ) x (L (Pi.single i 1)) (L (Pi.single k 1)) := by
    conv_lhs => rw [hs (σ x j)]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hx : L x = x := rfl
  simp only [zakaiGenerator, generator, pd, pd2, h1, h2, hx, hb, hσ, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

open scoped Gradient in
/-- The generator of the Zakai equation is the operator `diffusionOperator` of the
Hamilton–Jacobi–Bellman equation without discount and reward, at the derivatives of `φ`. There the
volatility is an operator on the space `G` of the noise, here it is given by its columns for an
orthonormal basis `e` of `G`. -/
lemma diffusionOperator_eq_zakaiGenerator [FiniteDimensional ℝ E] {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (e : OrthonormalBasis ι ℝ G) (b : E → E) (σ : E → G →L[ℝ] E) {φ : E → ℝ} {x : E}
    (hφ : ContDiffAt ℝ 2 φ x) (r : ℝ) :
    diffusionOperator b σ 0 0 x r (∇ φ x) (fderiv ℝ (∇ φ) x) =
      zakaiGenerator b (fun y ↦ WithLp.toLp 2 fun k ↦ σ y (e k)) φ x := by
  simp [diffusionOperator_gradient e hφ, zakaiGenerator]

/-- The generator at `cos ⟪l, ·⟫` is `generatorCos`. -/
lemma zakaiGenerator_cos (l : E) (b : E → E) (σ : E → PiLp 2 fun _ : ι ↦ E) (x : E) :
    zakaiGenerator b σ (fun x ↦ cos ⟪l, x⟫) x = generatorCos l b σ x := by
  rw [zakaiGenerator, fderiv_fderiv_cos_inner, fderiv_cos_inner, generatorCos]
  simp only [neg_smul, neg_apply, smul_apply, innerSL_apply_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm (sin _),
    Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum, ← sq]
  ring

/-- The generator at `sin ⟪l, ·⟫` is `generatorSin`. -/
lemma zakaiGenerator_sin (l : E) (b : E → E) (σ : E → PiLp 2 fun _ : ι ↦ E) (x : E) :
    zakaiGenerator b σ (fun x ↦ sin ⟪l, x⟫) x = generatorSin l b σ x := by
  rw [zakaiGenerator, fderiv_fderiv_sin_inner, fderiv_sin_inner, generatorSin]
  simp only [neg_smul, neg_apply, smul_apply, innerSL_apply_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm (cos _),
    Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum, ← sq]
  ring

/-- The norm of a multiple of `x ↦ ⟪l, x⟫ ⟪l, ·⟫` with a factor of modulus at most one. -/
lemma norm_smulRight_innerSL_le (l : E) {c : ℝ} (hc : |c| ≤ 1) :
    ‖(c • innerSL ℝ l).smulRight (innerSL ℝ l)‖ ≤ ‖l‖ * ‖l‖ := by
  rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, innerSL_apply_norm, norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hc) (norm_nonneg _)

/-- The function `cos ⟪l, ·⟫` is a test function. -/
lemma isZakaiTest_cos (l : E) : IsZakaiTest fun x ↦ cos ⟪l, x⟫ where
  contDiff := (innerSL ℝ l).contDiff.cos
  bounded := by
    refine ⟨1 + ‖l‖ + ‖l‖ * ‖l‖, fun x ↦ ⟨?_, ?_, ?_⟩⟩
    · linarith [abs_cos_le_one ⟪l, x⟫, norm_nonneg l, mul_self_nonneg ‖l‖]
    · rw [fderiv_cos_inner, norm_smul, innerSL_apply_norm, norm_neg, norm_eq_abs]
      nlinarith [abs_sin_le_one ⟪l, x⟫, norm_nonneg l, mul_self_nonneg ‖l‖]
    · rw [fderiv_fderiv_cos_inner, ← neg_smul]
      linarith [norm_smulRight_innerSL_le l (c := -cos ⟪l, x⟫)
        (by rw [abs_neg]; exact abs_cos_le_one _), norm_nonneg l]

/-- The function `sin ⟪l, ·⟫` is a test function. -/
lemma isZakaiTest_sin (l : E) : IsZakaiTest fun x ↦ sin ⟪l, x⟫ where
  contDiff := (innerSL ℝ l).contDiff.sin
  bounded := by
    refine ⟨1 + ‖l‖ + ‖l‖ * ‖l‖, fun x ↦ ⟨?_, ?_, ?_⟩⟩
    · linarith [abs_sin_le_one ⟪l, x⟫, norm_nonneg l, mul_self_nonneg ‖l‖]
    · rw [fderiv_sin_inner, norm_smul, innerSL_apply_norm, norm_eq_abs]
      nlinarith [abs_cos_le_one ⟪l, x⟫, norm_nonneg l, mul_self_nonneg ‖l‖]
    · rw [fderiv_fderiv_sin_inner]
      linarith [norm_smulRight_innerSL_le l (c := -sin ⟪l, x⟫)
        (by rw [abs_neg]; exact abs_sin_le_one _), norm_nonneg l]

/-- Constants are test functions. -/
lemma isZakaiTest_const (c : ℝ) : IsZakaiTest fun _ : E ↦ c where
  contDiff := contDiff_const
  bounded := ⟨|c|, fun x ↦ by
    have h1 : fderiv ℝ (fun _ : E ↦ c) = fun _ ↦ 0 := funext fun x ↦ fderiv_const_apply c
    rw [h1, fderiv_const_apply]
    exact ⟨le_rfl, ContinuousLinearMap.opNorm_zero.trans_le (abs_nonneg c),
      ContinuousLinearMap.opNorm_zero.trans_le (abs_nonneg c)⟩⟩

/-- The generator vanishes on constants. -/
lemma zakaiGenerator_const {ι : Type*} [Fintype ι] (b : E → E) (σ : E → PiLp 2 fun _ : ι ↦ E)
    (c : ℝ) (x : E) : zakaiGenerator b σ (fun _ ↦ c) x = 0 := by
  have h1 : fderiv ℝ (fun _ : E ↦ c) = fun _ ↦ 0 := funext fun x ↦ fderiv_const_apply c
  simp [zakaiGenerator, h1]

/-! ### The equation -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]
  {J : Type*} [Fintype J] {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- The control terms of the Zakai equation for one path `ν` of finite variation and a family `κ` of
measures, over `(0, t]`: the integral of `κ_s(Dφ)` against the continuous part of `dν`, and the sum
over the jump times of `κ_s(φ(· + Δν_s) - φ)`. -/
noncomputable def zakaiControl {ν : ℝ≥0 → E} (hν : BoundedVariationOn ν univ)
    (κ : ℝ≥0 → Measure E) (φ : E → ℝ) (t : ℝ≥0) : ℝ :=
  (∫ᵛ s in Ioc 0 t \ leftJumpSet ν, (∫ x, fderiv ℝ φ x ∂κ s)
      ∂[ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ); hν.vectorMeasure])
    + ∑' s : ↥(Ioc 0 t ∩ leftJumpSet ν), ∫ x, (φ (x + ν.jump s) - φ x) ∂κ s

omit [BorelSpace E] in
/-- The control terms vanish on constants. -/
lemma zakaiControl_const {ν : ℝ≥0 → E} (hν : BoundedVariationOn ν univ) (κ : ℝ≥0 → Measure E)
    (c : ℝ) (t : ℝ≥0) : zakaiControl hν κ (fun _ ↦ c) t = 0 := by
  have h1 : fderiv ℝ (fun _ : E ↦ c) = fun _ ↦ 0 := funext fun x ↦ fderiv_const_apply c
  simp [zakaiControl, h1]

/-- The standing assumptions: continuous Brownian paths, coefficients that are jointly measurable,
adapted, bounded and (for `b` and `σ`) Lipschitz in space, and an adapted right-continuous control.
That the control has finite variation is the separate argument `hν` of `IsZakaiSolution`. The
coefficients may depend on the outcome. -/
structure ZakaiSetting (B : J → ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (b : ℝ≥0 → Ω → E → E)
    (σ : ℝ≥0 → Ω → E → PiLp 2 fun _ : ι ↦ E) (g : ℝ≥0 → Ω → E → EuclideanSpace ℝ J)
    (ν : ℝ≥0 → Ω → E) (Lb Lσ : ℝ≥0) (Kb Kσ Cg : ℝ) : Prop where
  brownian_continuous : ∀ j ω, Continuous fun t ↦ B j t ω
  measurable_drift : Measurable fun p : (ℝ≥0 × Ω) × E ↦ b p.1.1 p.1.2 p.2
  measurable_diffusion : Measurable fun p : (ℝ≥0 × Ω) × E ↦ σ p.1.1 p.1.2 p.2
  measurable_observation : Measurable fun p : (ℝ≥0 × Ω) × E ↦ g p.1.1 p.1.2 p.2
  adapted_drift : ∀ t, Measurable[(ℱ t).prod inferInstance] fun p : Ω × E ↦ b t p.1 p.2
  adapted_diffusion : ∀ t, Measurable[(ℱ t).prod inferInstance] fun p : Ω × E ↦ σ t p.1 p.2
  adapted_observation : ∀ t, Measurable[(ℱ t).prod inferInstance] fun p : Ω × E ↦ g t p.1 p.2
  bounds : ∀ s ω, ZakaiCoeffBounds (b s ω) (σ s ω) (g s ω) Lb Lσ Kb Kσ Cg
  adapted_control : ∀ t, Measurable[ℱ t] (ν t)
  right_continuous_control : ∀ ω t, ContinuousWithinAt (fun s ↦ ν s ω) (Ici t) t

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **The integrands of the stochastic integrals when `g` does not depend on the outcome.** For an
adapted right-continuous family `ζ` with left limits `ζm`, and with `ζ 0` for the value at time zero
of `ζm`, the integrands `ζ_{s-}(φ g_j)` are predictable with square integrable paths. So
`square_integrable` in `IsZakaiSolution` is no condition in this case. -/
lemma pathwiseSquareIntegrable_integral_leftLimit {T : ℝ≥0} {ζ ζm : ℝ≥0 → Ω → Measure E}
    [∀ t ω, IsFiniteMeasure (ζ t ω)] [∀ t ω, IsFiniteMeasure (ζm t ω)]
    (hζ : ∀ t, Measurable[ℱ t] (ζ t))
    (hr : ∀ ω, ∀ f : E →ᵇ ℝ, ∀ t, ContinuousWithinAt (fun s ↦ ∫ x, f x ∂ζ s ω) (Ici t) t)
    (hl : ∀ ω, ∀ f : E →ᵇ ℝ, ∀ t, 0 < t →
      Tendsto (fun s ↦ ∫ x, f x ∂ζ s ω) (𝓝[<] t) (𝓝 (∫ x, f x ∂ζm t ω)))
    (h0 : ζm 0 = ζ 0) {g : ℝ≥0 → E → EuclideanSpace ℝ J}
    (hg : Measurable fun p : ℝ≥0 × E ↦ g p.1 p.2) {Cg : ℝ} (hgC : ∀ s x, ‖g s x‖ ≤ Cg)
    {φ : E → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C) (j : J) :
    PathwiseSquareIntegrable ℱ T fun s ω ↦ ∫ x, φ x * g s x j ∂ζm s ω := by
  -- the integrals against bounded continuous functions are left limits of adapted processes
  have hlim (f : E →ᵇ ℝ) (ω : Ω) (s : ℝ≥0) :
      (fun r ↦ ∫ x, f x ∂ζ r ω).leftLim s = ∫ x, f x ∂ζm s ω := by
    rcases eq_or_ne s 0 with rfl | hs
    · rw [leftLim_eq_of_isBot fun _ ↦ zero_le, h0]
    · have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hs⟩
      exact leftLim_eq_of_tendsto (hl ω f s (pos_iff_ne_zero.2 hs))
  have hm : Measurable[ℱ.predictable] fun p : ℝ≥0 × Ω ↦ ζm p.1 p.2 := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    refine measurable_measure_of_forall_integral fun f ↦ ?_
    have h := FilteredIto.CommonRiemann.isStronglyPredictable_leftLim (ℱ := ℱ)
      (v := fun s ω ↦ ∫ x, f x ∂ζ s ω)
      (fun s ↦ by
        let : MeasurableSpace Ω := ℱ s
        exact (measurable_integral_boundedContinuous (hζ s) f).stronglyMeasurable)
      fun ω s ↦ by
        rcases eq_or_ne s 0 with rfl | hs
        · simp
        · rw [hlim]; exact hl ω f s (pos_iff_ne_zero.2 hs)
    simp only [hlim] at h
    exact h.measurable
  have ht : Measurable[ℱ.predictable] fun p : ℝ≥0 × Ω ↦ p.1 := by
    simpa only [Real.toNNReal_coe] using
      (FilteredIto.CommonClock.measurable_time_predictable (ℱ := ℱ)).real_toNNReal
  have hP : IsStronglyPredictable ℱ fun s ω ↦ ∫ x, φ x * g s x j ∂ζm s ω := by
    rw [IsStronglyPredictable]
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact stronglyMeasurable_integral_measure (f := fun (p : ℝ≥0 × Ω) x ↦ φ x * g p.1 x j) hm
      (((hφ.comp measurable_snd).mul ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
        (hg.comp ((ht.comp measurable_fst).prodMk measurable_snd)))).stronglyMeasurable)
  refine ⟨hP, fun ω ↦ ?_⟩
  -- the mass is bounded on `[0, T]`, and so are its left limits
  obtain ⟨w, M, -, hw, -, hwm⟩ := exists_bounded_leftLimit (hr ω (.const E (1 : ℝ)))
    (hl ω (.const E (1 : ℝ))) T
  have hmeas := ((hP.mono ℱ.predictable_le_prod).comp_measurable
    (measurable_prodMk_right (y := ω))).pow 2
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((C * Cg * M) ^ 2)
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_))
  have h1 (x : E) : ‖φ x * g s x j‖ ≤ C * Cg := by
    rw [norm_mul]
    exact mul_le_mul (hC x) ((PiLp.norm_apply_le _ j).trans (hgC s x)) (norm_nonneg _)
      ((abs_nonneg _).trans (hC x))
  have h2 := norm_integral_le_of_norm_le_const (μ := ζm s ω) (ae_of_all _ h1)
  have h3 : ∫ x, BoundedContinuousFunction.const E (1 : ℝ) x ∂ζm s ω ≤ M :=
    (le_abs_self _).trans ((congrArg norm (hwm hs)).trans_le (hw s))
  simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one] at h3
  rw [norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) (h2.trans (mul_le_mul_of_nonneg_left h3 ?_)) 2
  exact (norm_nonneg _).trans (h1 0)

/-- **Solutions of the Zakai equation.** An adapted family `ζ` of measures that is right-continuous
with left limits `ζm` against bounded continuous functions, that starts from `ξ` moved by the jump
`ν 0` of the control at time zero, and that satisfies the equation against each test function. For
each test function the exceptional set does not depend on the time. The integrands `ζ_{s-}(φ g_j)`
of the stochastic integrals are assumed predictable with square integrable paths
(`square_integrable`). When `g` does not depend on the outcome and `ζm 0 = ζ 0`, this follows from
the other conditions (`pathwiseSquareIntegrable_integral_leftLimit`). -/
structure IsZakaiSolution (hB : IsBrownianFamily B ℱ P) (T : ℝ≥0) (b : ℝ≥0 → Ω → E → E)
    (σ : ℝ≥0 → Ω → E → PiLp 2 fun _ : ι ↦ E) (g : ℝ≥0 → Ω → E → EuclideanSpace ℝ J)
    {ν : ℝ≥0 → Ω → E} (hν : ∀ ω, BoundedVariationOn (fun s ↦ ν s ω) univ) (ξ : Measure E)
    (ζ ζm : ℝ≥0 → Ω → Measure E) : Prop where
  adapted : ∀ t, Measurable[ℱ t] (ζ t)
  right_continuous : ∀ ω, ∀ f : E →ᵇ ℝ, ∀ t,
    ContinuousWithinAt (fun s ↦ ∫ x, f x ∂ζ s ω) (Ici t) t
  left_limit : ∀ ω, ∀ f : E →ᵇ ℝ, ∀ t, 0 < t →
    Tendsto (fun s ↦ ∫ x, f x ∂ζ s ω) (𝓝[<] t) (𝓝 (∫ x, f x ∂ζm t ω))
  initial : ∀ᵐ ω ∂P, ζ 0 ω = ξ.map (· + ν 0 ω)
  square_integrable : ∀ φ : E → ℝ, IsZakaiTest φ → ∀ j,
    PathwiseSquareIntegrable ℱ T fun s ω ↦ ∫ x, φ x * g s ω x j ∂ζm s ω
  equation : ∀ (φ : E → ℝ) (hφ : IsZakaiTest φ), ∀ᵐ ω ∂P, ∀ t ≤ T,
    ∫ x, φ x ∂ζ t ω = ∫ x, φ x ∂ζ 0 ω
      + ∫ s in Ioc 0 t, ∫ x, zakaiGenerator (b s ω) (σ s ω) φ x ∂ζ s ω ∂timeMeasure
      + ∑ j, localItoMod (hB.filtered j) (square_integrable φ hφ j) t ω
      + zakaiControl (hν ω) (ζm · ω) φ t

/-! ### A law on the line moved by a path of finite variation -/

/-- The integral `v ↦ ∫ φ (x + v) dξ` of a moved test function has a continuous difference quotient,
which on the diagonal is the integral of the derivative. -/
private lemma exists_quotient_integral_shift (ξ : Measure ℝ) [IsFiniteMeasure ξ] {φ : ℝ → ℝ}
    (hφ : IsZakaiTest φ) :
    ∃ D : ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ ↦ D p.1 p.2) ∧
      (∀ y x, ∫ z, φ (z + x) ∂ξ - ∫ z, φ (z + y) ∂ξ = (x - y) • D y x) ∧
      ∀ y, D y y = ∫ z, deriv φ (z + y) ∂ξ := by
  obtain ⟨C, hC⟩ := hφ.bounded
  have hφc : Continuous φ := hφ.contDiff.continuous
  have hφd : Differentiable ℝ φ := hφ.contDiff.differentiable two_ne_zero
  have hd : Continuous (deriv φ) := hφ.contDiff.continuous_deriv one_le_two
  have hdC (x : ℝ) : ‖deriv φ x‖ ≤ C := by rw [norm_deriv_eq_norm_fderiv]; exact (hC x).2.1
  let F (v : ℝ) : ℝ := ∫ x, φ (x + v) ∂ξ
  let F' (v : ℝ) : ℝ := ∫ x, deriv φ (x + v) ∂ξ
  have hF (v : ℝ) : HasDerivAt F (F' v) v :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun v x ↦ φ (x + v))
      (F' := fun v x ↦ deriv φ (x + v)) (bound := fun _ ↦ C) univ_mem
      (.of_forall fun v ↦ by fun_prop) (.of_bound (by fun_prop) C (ae_of_all _ fun x ↦ (hC _).1))
      (by fun_prop) (ae_of_all _ fun x v _ ↦ hdC _) (integrable_const C)
      (ae_of_all _ fun x v _ ↦ (hφd _).hasDerivAt.comp_const_add x v)).2
  have hF' : Continuous F' := continuous_of_dominated (bound := fun _ ↦ C)
    (fun v ↦ by fun_prop) (fun v ↦ ae_of_all _ fun x ↦ hdC _) (integrable_const C)
    (ae_of_all _ fun x ↦ by fun_prop)
  -- the quotient is the mean of `F'` between the two points
  refine ⟨fun y x ↦ ∫ θ in (0 : ℝ)..1, F' (y + θ * (x - y)),
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1,
    fun y x ↦ ?_, fun y ↦ by simp [F']⟩
  have h (θ : ℝ) : HasDerivAt (fun θ ↦ F (y + θ * (x - y))) ((x - y) * F' (y + θ * (x - y))) θ := by
    have h1 : HasDerivAt (fun θ ↦ y + θ * (x - y)) (x - y) θ := by
      simpa using ((hasDerivAt_id θ).mul_const (x - y)).const_add y
    rw [mul_comm]; exact (hF _).comp θ h1
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun θ _ ↦ h θ) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul] at h2
  simpa [F] using h2.symm

/-- **A law moved by a path.** Let `ξ` be a finite measure on the line and `a` a right-continuous
path of finite variation. The measures `ξ` moved by `a t` satisfy the equation in which only the
control terms are left. The jump times of `a` are not restricted. So the equation without drift,
volatility and observation has a solution. -/
theorem integral_shift_eq_add_zakaiControl (ξ : Measure ℝ) [IsFiniteMeasure ξ] {a : ℝ≥0 → ℝ}
    (ha : BoundedVariationOn a univ) (hr : ∀ t, ContinuousWithinAt a (Ici t) t) {φ : ℝ → ℝ}
    (hφ : IsZakaiTest φ) (t : ℝ≥0) :
    ∫ x, φ (x + a t) ∂ξ
      = ∫ x, φ (x + a 0) ∂ξ + zakaiControl ha (fun s ↦ ξ.map (· + a.leftLim s)) φ t := by
  obtain ⟨D, hD, hDF, hDd⟩ := exists_quotient_integral_shift ξ hφ
  have hDi := integrable_leftLim_prodMk ha hD
  -- the chain rule gives the whole increment
  have htot := setIntegral_differenceQuotient ha hr hD hDF t
  have hmap (s : ℝ≥0) {f : ℝ → ℝ} (hf : Continuous f) :
      ∫ x, f x ∂ξ.map (· + a.leftLim s) = ∫ x, f (x + a.leftLim s) ∂ξ :=
    integral_map (by fun_prop) hf.aestronglyMeasurable
  -- at a jump time the quotient gives the jump of the integral
  have h1 (s : ℝ≥0) : (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip (D (a.leftLim s) (a s))
      (a.jump s) = ∫ x, (φ (x + a.jump s) - φ x) ∂ξ.map (· + a.leftLim s) := by
    obtain ⟨C, hC⟩ := hφ.bounded
    have hφc : Continuous φ := hφ.contDiff.continuous
    have hint (v : ℝ) : Integrable (fun x ↦ φ (x + v)) ξ :=
      .of_bound (by fun_prop) C (ae_of_all _ fun x ↦ (hC _).1)
    rw [hmap s (by fun_prop)]
    simp only [add_assoc, jump_eq_sub_leftLim, add_sub_cancel]
    rw [integral_sub (hint _) (hint _)]
    exact (hDF _ _).symm
  -- off the jump times it is the integral of the derivative
  have h2 : ∫ᵛ s in Ioc 0 t \ leftJumpSet a, D (a.leftLim s) (a s) ∂<•ha.vectorMeasure
      = ∫ᵛ s in Ioc 0 t \ leftJumpSet a, (∫ x, fderiv ℝ φ x ∂ξ.map (· + a.leftLim s))
        ∂[ContinuousLinearMap.id ℝ (ℝ →L[ℝ] ℝ); ha.vectorMeasure] := by
    have h0 : (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip
        = ContinuousLinearMap.id ℝ (ℝ →L[ℝ] ℝ) ∘L ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ) := by
      ext; simp
    rw [h0, ← VectorMeasure.integral_continuousLinearMap_comp hDi.integrableOn]
    refine VectorMeasure.setIntegral_congr_fun fun s hs ↦ ?_
    have h3 : a s = a.leftLim s := by
      rw [← sub_eq_zero, ← jump_eq_sub_leftLim]
      exact by_contra fun h ↦ hs.2 (mem_leftJumpSet_iff.2 h)
    have h4 (x : ℝ) : fderiv ℝ φ x = deriv φ x • ContinuousLinearMap.id ℝ ℝ := by ext; simp
    simp only [h3, hDd, h4]
    rw [integral_smul_const, hmap s (hφ.contDiff.continuous_deriv one_le_two)]
    ext; simp
  have h5 := (hasSum_leftJumpSet ha hr (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip
    (hDi.integrableOn (s := Ioc 0 t))).tsum_eq
  simp only [h1] at h5
  rw [zakaiControl, h5, ← h2, htot]
  ring

/-! ### Paths of a solution -/

section Solution
variable {hB : IsBrownianFamily B ℱ P} {T : ℝ≥0} {b : ℝ≥0 → Ω → E → E}
  {σ : ℝ≥0 → Ω → E → PiLp 2 fun _ : ι ↦ E} {g : ℝ≥0 → Ω → E → EuclideanSpace ℝ J}
  {ν : ℝ≥0 → Ω → E}
  {hν : ∀ ω, BoundedVariationOn (fun s ↦ ν s ω) univ} {ξ : Measure E} {Lb Lσ : ℝ≥0}
  {Kb Kσ Cg : ℝ} {ζ ζm : ℝ≥0 → Ω → Measure E}

/-- The control is jointly measurable. It is adapted and right-continuous, and a point is
determined by its Dirac measure, so this is the lemma for measure-valued paths. -/
lemma ZakaiSetting.measurable_control (hS : ZakaiSetting B ℱ b σ g ν Lb Lσ Kb Kσ Cg) :
    Measurable fun p : ℝ≥0 × Ω ↦ ν p.1 p.2 := by
  have h := measurable_uncurry_measure_of_rightContinuous (ζ := fun t ω ↦ Measure.dirac (ν t ω))
    (fun t ↦ Measure.measurable_dirac.comp ((hS.adapted_control t).mono (ℱ.le t) le_rfl))
    fun ω f t ↦ by
      simp only [integral_dirac]
      exact f.continuous.continuousAt.comp_continuousWithinAt (hS.right_continuous_control ω t)
  intro A hA
  have h1 : (fun p : ℝ≥0 × Ω ↦ ν p.1 p.2) ⁻¹' A
      = {p | Measure.dirac (ν p.1 p.2) A = 1} := by
    ext p
    by_cases hp : ν p.1 p.2 ∈ A <;> simp [Measure.dirac_apply' _ hA, hp]
  rw [h1]
  exact ((Measure.measurable_coe hA).comp h) (measurableSet_singleton 1)

/-! ### Joint measurability -/

section
variable [∀ t ω, IsFiniteMeasure (ζ t ω)]

/-- A solution is a jointly measurable family of measures. -/
lemma IsZakaiSolution.measurable_uncurry (h : IsZakaiSolution hB T b σ g hν ξ ζ ζm) :
    Measurable fun p : ℝ≥0 × Ω ↦ ζ p.1 p.2 :=
  measurable_uncurry_measure_of_rightContinuous (fun t ↦ (h.adapted t).mono (ℱ.le t) le_rfl)
    h.right_continuous

variable [∀ t ω, IsFiniteMeasure (ζm t ω)]

open scoped Classical in
/-- The left limits are jointly measurable, once the arbitrary value at time zero is removed. -/
lemma IsZakaiSolution.measurable_leftLimit (h : IsZakaiSolution hB T b σ g hν ξ ζ ζm) :
    Measurable fun p : ℝ≥0 × Ω ↦ if p.1 = 0 then 0 else ζm p.1 p.2 :=
  measurable_uncurry_measure_of_leftLimit h.measurable_uncurry h.left_limit

/-! ### Left limits -/

/-- For each outcome a solution agrees with its left limits at all but countably many times. -/
lemma IsZakaiSolution.countable_leftLimit_ne (h : IsZakaiSolution hB T b σ g hν ξ ζ ζm) (ω : Ω) :
    {s | 0 < s ∧ ζm s ω ≠ ζ s ω}.Countable :=
  countable_setOf_leftLimit_measure_ne (h.left_limit ω)

/-- For each outcome a solution agrees with its left limits at almost every time. -/
theorem IsZakaiSolution.ae_leftLimit_eq (h : IsZakaiSolution hB T b σ g hν ξ ζ ζm) (ω : Ω) :
    ∀ᵐ s ∂timeMeasure, ζm s ω = ζ s ω := by
  have h0 (S : Set ℝ≥0) (hS : S.Countable) : timeMeasure S = 0 := by
    rw [← biUnion_of_singleton S]
    exact (measure_biUnion_null_iff hS).2 fun s _ ↦ timeMeasure_singleton s
  refine measure_mono_null (fun s hs ↦ ?_)
    (h0 ({0} ∪ {s | 0 < s ∧ ζm s ω ≠ ζ s ω}) ((countable_singleton 0).union
      (h.countable_leftLimit_ne ω)))
  rcases eq_or_ne s 0 with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨pos_iff_ne_zero.2 h1, hs⟩

/-- At almost every time a solution agrees with its left limit for almost every outcome.
This is the form needed under `∫ s, ∫ ω`. -/
theorem IsZakaiSolution.ae_ae_leftLimit_eq (h : IsZakaiSolution hB T b σ g hν ξ ζ ζm) :
    ∀ᵐ s ∂timeMeasure, ∀ᵐ ω ∂P, ζm s ω = ζ s ω := by
  classical
  obtain ⟨F, hF⟩ := exists_countable_determining E
  have hfin (p : ℝ≥0 × Ω) : IsFiniteMeasure (if p.1 = 0 then 0 else ζm p.1 p.2) := by
    split_ifs <;> infer_instance
  have hS : MeasurableSet {p : ℝ≥0 × Ω | (if p.1 = 0 then 0 else ζm p.1 p.2) = ζ p.1 p.2} := by
    have h1 : {p : ℝ≥0 × Ω | (if p.1 = 0 then 0 else ζm p.1 p.2) = ζ p.1 p.2}
        = ⋂ i, {p : ℝ≥0 × Ω | ∫ x, F i x ∂(if p.1 = 0 then 0 else ζm p.1 p.2)
          = ∫ x, F i x ∂ζ p.1 p.2} := by
      ext p
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun hp i ↦ by rw [hp], fun hp ↦ hF _ _ hp⟩
    rw [h1]
    exact MeasurableSet.iInter fun i ↦ measurableSet_eq_fun
      (measurable_integral_boundedContinuous h.measurable_leftLimit (F i))
      (measurable_integral_boundedContinuous h.measurable_uncurry (F i))
  have h0 : ∀ᵐ s ∂timeMeasure, s ≠ 0 := by
    rw [ae_iff]
    simpa using timeMeasure_singleton 0
  have h2 : ∀ᵐ s ∂timeMeasure, ∀ᵐ ω ∂P, (if s = 0 then 0 else ζm s ω) = ζ s ω := by
    refine (Measure.ae_ae_comm hS).2 (ae_of_all _ fun ω ↦ ?_)
    filter_upwards [h.ae_leftLimit_eq ω, h0] with s hs hs0
    rw [ite_eq_right hs0, hs]
  filter_upwards [h2, h0] with s hs hs0
  simpa [hs0] using hs

end

/-! ### One outcome -/

omit [BorelSpace E] in
/-- For each outcome the mass of a solution is bounded on bounded time intervals. -/
lemma IsZakaiSolution.exists_mass_le (h : IsZakaiSolution hB T b σ g hν ξ ζ ζm) (ω : Ω)
    (t : ℝ≥0) : ∃ K, ∀ s ∈ Icc 0 t, (ζ s ω).real univ ≤ K := by
  have h1 := h.right_continuous ω (.const E (1 : ℝ))
  have h2 := h.left_limit ω (.const E (1 : ℝ))
  simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one] at h1 h2
  exact exists_forall_le_of_leftLimit h1 h2 t

/-! ### The second moment of the mass -/

/-- The total mass at time zero is the mass of the initial law. -/
lemma IsZakaiSolution.ae_mass_zero (h : IsZakaiSolution hB T b σ g hν ξ ζ ζm) :
    ∀ᵐ ω ∂P, ζ 0 ω univ = ξ univ := by
  filter_upwards [h.initial] with ω hω
  rw [hω, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]

/-- **The equation of the mass.** The mass is its initial value plus a stochastic integral. -/
lemma IsZakaiSolution.mass_eq (h : IsZakaiSolution hB T b σ g hν ξ ζ ζm) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, (ζ t ω).real univ = ξ.real univ
      + ∑ j, localItoMod (hB.filtered j) (h.square_integrable _ (isZakaiTest_const 1) j) t ω := by
  filter_upwards [h.equation _ (isZakaiTest_const 1), h.ae_mass_zero] with ω h1 h2 t ht
  have h3 := h1 t ht
  simp only [zakaiGenerator_const, zakaiControl_const, integral_zero, add_zero, integral_const,
    smul_eq_mul, mul_one] at h3
  rw [h3, measureReal_def, h2, measureReal_def]

/-- The initial law of a solution with finite values is finite. -/
lemma IsZakaiSolution.initial_mass_ne_top [∀ t ω, IsFiniteMeasure (ζ t ω)]
    (h : IsZakaiSolution hB T b σ g hν ξ ζ ζm) : ξ univ ≠ ∞ := by
  obtain ⟨ω, hω⟩ := h.ae_mass_zero.exists
  rw [← hω]
  exact measure_ne_top _ _

variable [∀ t ω, IsFiniteMeasure (ζ t ω)] [∀ t ω, IsFiniteMeasure (ζm t ω)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The energy of the integrands `κ_s(φ g_j)`, summed over `j`, against the squared mass. -/
private lemma sum_ofReal_sq_le (hS : ZakaiSetting B ℱ b σ g ν Lb Lσ Kb Kσ Cg) {φ : E → ℝ}
    (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C) (s : ℝ≥0) (ω : Ω) (κ : Measure E)
    [IsFiniteMeasure κ] : ∑ j, ENNReal.ofReal ((∫ x, φ x * g s ω x j ∂κ) ^ 2)
      ≤ ENNReal.ofReal ((C * Cg) ^ 2) * κ univ ^ 2 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine (ENNReal.ofReal_le_ofReal (sum_sq_integral_mul_le κ hφ.aestronglyMeasurable hC
    (hS.bounds s ω).measurable_g.aestronglyMeasurable (hS.bounds s ω).norm_g_le)).trans_eq ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow measureReal_nonneg, ofReal_measureReal]

/-- One step of the Gronwall argument: at a stopping time `min t τ` below the energy stops, the
second moment of the mass is bounded by the time integral of the stopped second moments. -/
private lemma stopped_mass_le (h : IsZakaiSolution hB T b σ g hν ξ ζ ζm)
    (hS : ZakaiSetting B ℱ b σ g ν Lb Lσ Kb Kσ Cg) (n : ℕ) {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ)
    (hτn : ∀ j ω, τ ω ≤ energyStop T
      (fun s ω ↦ ∫ x, (1 : ℝ) * g s ω x j ∂ζm s ω) n ω) {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, ζ (min t (τ ω)) ω univ ^ 2 ∂P = ENNReal.ofReal (ξ.real univ ^ 2)
        + ∑ j, ∫⁻ ω, ∫⁻ s in Ioc 0 (min t (τ ω)),
          ENNReal.ofReal ((∫ x, (1 : ℝ) * g s ω x j ∂ζm s ω) ^ 2) ∂timeMeasure ∂P ∧
      ∫⁻ ω, ζ (min t (τ ω)) ω univ ^ 2 ∂P ≤ ENNReal.ofReal (ξ.real univ ^ 2)
        + ENNReal.ofReal (Cg ^ 2) * ∫⁻ s in Ioc 0 t, ∫⁻ ω, ζ (min s (τ ω)) ω univ ^ 2 ∂P
          ∂timeMeasure := by
  have hγ (j : J) := h.square_integrable _ (isZakaiTest_const 1) j
  have hρ : IsStop ℱ fun ω ↦ min t (τ ω) :=
    IsStop.min_of_isStop (τ := fun _ ↦ t) (fun _ ↦ MeasurableSet.const _) hτ
  have hρT (ω : Ω) : min t (τ ω) ≤ T := (min_le_left _ _).trans ht
  have heq : ∫⁻ ω, ζ (min t (τ ω)) ω univ ^ 2 ∂P = ENNReal.ofReal (ξ.real univ ^ 2)
        + ∑ j, ∫⁻ ω, ∫⁻ s in Ioc 0 (min t (τ ω)),
          ENNReal.ofReal ((∫ x, (1 : ℝ) * g s ω x j ∂ζm s ω) ^ 2) ∂timeMeasure ∂P := by
    rw [← lintegral_sq_add_sum_localItoMod hB hS.brownian_continuous hγ n hρ hρT
      (fun j ω ↦ (min_le_right _ _).trans (hτn j ω)) (ξ.real univ)]
    refine lintegral_congr_ae ?_
    filter_upwards [h.mass_eq] with ω hω
    rw [← hω _ (hρT ω), ENNReal.ofReal_pow measureReal_nonneg, ofReal_measureReal]
  refine ⟨heq, heq.le.trans (add_le_add le_rfl ?_)⟩
  have hτm : Measurable τ := measurable_of_Iic fun r ↦ ℱ.le r _ (hτ r)
  have hmass : Measurable fun p : ℝ≥0 × Ω ↦ ζ p.1 p.2 univ :=
    (Measure.measurable_coe MeasurableSet.univ).comp h.measurable_uncurry
  have hstop : Measurable fun p : ℝ≥0 × Ω ↦ ζ (min p.1 (τ p.2)) p.2 univ ^ 2 :=
    (hmass.comp ((measurable_fst.min (hτm.comp measurable_snd)).prodMk measurable_snd)).pow_const 2
  have hγm (j : J) : Measurable fun p : ℝ≥0 × Ω ↦
      ENNReal.ofReal ((∫ x, (1 : ℝ) * g p.1 p.2 x j ∂ζm p.1 p.2) ^ 2) :=
    ((((hγ j).predictable.mono ℱ.predictable_le_prod).pow 2).measurable).ennreal_ofReal
  have hind (j : J) : Measurable fun ω ↦ ∫⁻ s in Ioc 0 (min t (τ ω)),
      ENNReal.ofReal ((∫ x, (1 : ℝ) * g s ω x j ∂ζm s ω) ^ 2) ∂timeMeasure := by
    have hset : MeasurableSet {p : ℝ≥0 × Ω | p.1 ∈ Ioc 0 (min t (τ p.2))} :=
      (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_le measurable_fst
        (measurable_const.min (hτm.comp measurable_snd)))
    have h1 := ((hγm j).indicator hset).lintegral_prod_left' (μ := timeMeasure)
    refine (congrArg Measurable (funext fun ω ↦ ?_)).mp h1
    rw [← lintegral_indicator measurableSet_Ioc]
    rfl
  calc ∑ j, ∫⁻ ω, ∫⁻ s in Ioc 0 (min t (τ ω)),
          ENNReal.ofReal ((∫ x, (1 : ℝ) * g s ω x j ∂ζm s ω) ^ 2) ∂timeMeasure ∂P
      = ∫⁻ ω, ∫⁻ s in Ioc 0 (min t (τ ω)),
          ∑ j, ENNReal.ofReal ((∫ x, (1 : ℝ) * g s ω x j ∂ζm s ω) ^ 2) ∂timeMeasure ∂P := by
        rw [← lintegral_finsetSum _ fun j _ ↦ hind j]
        refine lintegral_congr fun ω ↦ ?_
        have h1 (j : J) : Measurable fun s : ℝ≥0 ↦
            ENNReal.ofReal ((∫ x, (1 : ℝ) * g s ω x j ∂ζm s ω) ^ 2) :=
          (hγm j).comp measurable_prodMk_right
        rw [lintegral_finsetSum _ fun j _ ↦ h1 j]
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Cg ^ 2)
          * ∫⁻ s in Ioc 0 t, ζ (min s (τ ω)) ω univ ^ 2 ∂timeMeasure ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        have h1 : Measurable fun s : ℝ≥0 ↦ ζ (min s (τ ω)) ω univ ^ 2 :=
          hstop.comp measurable_prodMk_right
        rw [← lintegral_const_mul _ h1]
        refine (lintegral_mono_ae (g := fun s ↦
          ENNReal.ofReal (Cg ^ 2) * ζ (min s (τ ω)) ω univ ^ 2) ?_).trans
            (lintegral_mono_set (Ioc_subset_Ioc_right (min_le_left _ _)))
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (h.ae_leftLimit_eq ω)] with s hs hms
        rw [min_eq_left (hs.2.trans (min_le_right _ _)), ← hms]
        simpa using sum_ofReal_sq_le hS (φ := fun _ ↦ (1 : ℝ)) measurable_const (C := 1)
          (by simp) s ω (ζm s ω)
    _ = ENNReal.ofReal (Cg ^ 2)
          * ∫⁻ s in Ioc 0 t, ∫⁻ ω, ζ (min s (τ ω)) ω univ ^ 2 ∂P ∂timeMeasure := by
        rw [lintegral_const_mul _ hstop.lintegral_prod_left']
        congr 1
        exact (lintegral_lintegral_swap hstop.aemeasurable).symm

/-- The bound at a common stop, by Gronwall's inequality. It does not depend on the level `n`. -/
private lemma stopped_mass_le_exp (h : IsZakaiSolution hB T b σ g hν ξ ζ ζm)
    (hS : ZakaiSetting B ℱ b σ g ν Lb Lσ Kb Kσ Cg) (n : ℕ) {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ)
    (hτT : ∀ ω, τ ω ≤ T) (hτn : ∀ j ω, τ ω ≤ energyStop T
      (fun s ω ↦ ∫ x, (1 : ℝ) * g s ω x j ∂ζm s ω) n ω) {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, ζ (min t (τ ω)) ω univ ^ 2 ∂P
      ≤ ENNReal.ofReal (ξ.real univ ^ 2 * exp (Cg ^ 2 * t)) := by
  set A : ℝ≥0 → ℝ≥0∞ := fun s ↦ ∫⁻ ω, ζ (min s (τ ω)) ω univ ^ 2 ∂P with hA
  have hγ (j : J) := h.square_integrable _ (isZakaiTest_const 1) j
  -- the stopped second moments are bounded by the energies at the stop
  set K : ℝ≥0∞ := ENNReal.ofReal (ξ.real univ ^ 2) + ∑ j, ∫⁻ ω, ∫⁻ s in Ioc 0 (τ ω),
    ENNReal.ofReal ((∫ x, (1 : ℝ) * g s ω x j ∂ζm s ω) ^ 2) ∂timeMeasure ∂P with hK
  have hKtop : K < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.sum_lt_top.2
    fun j _ ↦ lintegral_energy_stop_lt_top (hγ j) n hτ hτT (hτn j)⟩
  have hAK (s : ℝ≥0) (hs : s ≤ T) : A s ≤ K := by
    rw [hA]
    simp only
    rw [(stopped_mass_le h hS n hτ hτn hs).1]
    exact add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ lintegral_mono fun ω ↦
      lintegral_mono_set (Ioc_subset_Ioc_right (min_le_right _ _)))
  have hAm : Measurable A := by
    have hτm : Measurable τ := measurable_of_Iic fun r ↦ ℱ.le r _ (hτ r)
    have h1 : Measurable fun p : ℝ≥0 × Ω ↦ ζ p.1 p.2 univ :=
      (Measure.measurable_coe MeasurableSet.univ).comp h.measurable_uncurry
    exact ((h1.comp ((measurable_fst.min (hτm.comp measurable_snd)).prodMk
      measurable_snd)).pow_const 2).lintegral_prod_right'
  have hfin (r : ℝ≥0) (hr : r ≤ T) : ∫⁻ s in Ioc 0 r, A s ∂timeMeasure < ∞ := by
    refine (setLIntegral_mono' (g := fun _ ↦ K) measurableSet_Ioc
      fun s hs ↦ hAK s (hs.2.trans hr)).trans_lt ?_
    rw [setLIntegral_const, timeMeasure_Ioc]
    exact ENNReal.mul_lt_top hKtop ENNReal.ofReal_lt_top
  have hgron := Volterra.gronwall_timeMeasure (u := fun s ↦ (A s).toReal) (sq_nonneg (ξ.real univ))
    (sq_nonneg Cg) (integrable_toReal_of_lintegral_ne_top hAm.aemeasurable (hfin T le_rfl).ne)
    (fun s hs ↦ ENNReal.toReal_mono hKtop.ne (hAK s hs))
    (fun r hr ↦ by
      rw [integral_toReal hAm.aemeasurable ((ae_restrict_iff' measurableSet_Ioc).2
          (ae_of_all _ fun s hs ↦ (hAK s (hs.2.trans hr)).trans_lt hKtop)),
        ← ENNReal.toReal_ofReal (sq_nonneg (ξ.real univ)),
        ← ENNReal.toReal_ofReal (sq_nonneg Cg), ← ENNReal.toReal_mul,
        ← ENNReal.toReal_add ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin r hr).ne)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin r hr).ne⟩)
        (stopped_mass_le h hS n hτ hτn hr).2) t ht
  exact (ENNReal.le_ofReal_iff_toReal_le ((hAK t ht).trans_lt hKtop).ne (by positivity)).2 hgron

/-- **The second moment of the mass** of a solution is at most `ξ(E)² exp (Cg² t)`. -/
theorem IsZakaiSolution.lintegral_mass_sq_le (h : IsZakaiSolution hB T b σ g hν ξ ζ ζm)
    (hS : ZakaiSetting B ℱ b σ g ν Lb Lσ Kb Kσ Cg) {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, ζ t ω univ ^ 2 ∂P ≤ ξ univ ^ 2 * ENNReal.ofReal (exp (Cg ^ 2 * t)) := by
  have hγ (j : J) := h.square_integrable _ (isZakaiTest_const 1) j
  choose τ hτ hτT hτn hτmax using fun n ↦ exists_common_energyStop hγ n Finset.univ
  have hξ := h.initial_mass_ne_top
  have hev (ω : Ω) : ∀ᶠ n in atTop, ζ t ω univ ^ 2 = ζ (min t (τ n ω)) ω univ ^ 2 := by
    have h1 (j : J) : ∀ᶠ n : ℕ in atTop, t ≤ energyStop T
        (fun s ω ↦ ∫ x, (1 : ℝ) * g s ω x j ∂ζm s ω) n ω := by
      obtain ⟨k, hk⟩ := exists_nat_ge (energy T (fun s ω ↦ ∫ x, (1 : ℝ) * g s ω x j ∂ζm s ω) t ω)
      filter_upwards [eventually_ge_atTop k] with n hn
      refine le_energyStop_of_lt (hγ j) n ht (hk.trans_lt ?_)
      exact_mod_cast Nat.lt_succ_of_le hn
    filter_upwards [eventually_all.2 h1] with n hn
    rw [min_eq_left (hτmax n ω t ht fun j _ ↦ hn j)]
  have hmeas (n : ℕ) : Measurable fun ω ↦ ζ (min t (τ n ω)) ω univ ^ 2 := by
    have hτm : Measurable (τ n) := measurable_of_Iic fun r ↦ ℱ.le r _ (hτ n r)
    have h1 : Measurable fun p : ℝ≥0 × Ω ↦ ζ p.1 p.2 univ :=
      (Measure.measurable_coe MeasurableSet.univ).comp h.measurable_uncurry
    exact (h1.comp ((measurable_const.min hτm).prodMk measurable_id)).pow_const 2
  calc ∫⁻ ω, ζ t ω univ ^ 2 ∂P
      = ∫⁻ ω, liminf (fun n ↦ ζ (min t (τ n ω)) ω univ ^ 2) atTop ∂P :=
        lintegral_congr fun ω ↦
          ((tendsto_const_nhds.congr' (hev ω)).liminf_eq).symm
    _ ≤ liminf (fun n ↦ ∫⁻ ω, ζ (min t (τ n ω)) ω univ ^ 2 ∂P) atTop := lintegral_liminf_le hmeas
    _ ≤ liminf (fun _ : ℕ ↦ ENNReal.ofReal (ξ.real univ ^ 2 * exp (Cg ^ 2 * t))) atTop :=
        liminf_le_liminf (Eventually.of_forall fun n ↦ stopped_mass_le_exp h hS n (hτ n) (hτT n)
          (fun j ω ↦ hτn n j (Finset.mem_univ j) ω) ht)
    _ = ξ univ ^ 2 * ENNReal.ofReal (exp (Cg ^ 2 * t)) := by
        rw [liminf_const, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow measureReal_nonneg,
          measureReal_def, ENNReal.ofReal_toReal hξ]

/-- The second moment of the mass, with one constant for all times of `[0, T]`. -/
theorem IsZakaiSolution.lintegral_mass_sq_le_horizon [IsFiniteMeasure ξ]
    (h : IsZakaiSolution hB T b σ g hν ξ ζ ζm) (hS : ZakaiSetting B ℱ b σ g ν Lb Lσ Kb Kσ Cg)
    {t : ℝ≥0} (ht : t ≤ T) : ∫⁻ ω, ζ t ω univ ^ 2 ∂P
      ≤ ((ξ univ).toNNReal ^ 2 * (exp (Cg ^ 2 * T)).toNNReal : ℝ≥0) := by
  refine (h.lintegral_mass_sq_le hS ht).trans ?_
  rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_toNNReal (measure_ne_top ξ univ)]
  have h1 : (t : ℝ) ≤ T := by exact_mod_cast ht
  change _ ≤ ξ univ ^ 2 * ENNReal.ofReal (exp (Cg ^ 2 * T))
  gcongr

/-- The squared mass of a solution is integrable in time and probability. -/
lemma IsZakaiSolution.lintegral_lintegral_mass_sq_lt_top
    (h : IsZakaiSolution hB T b σ g hν ξ ζ ζm) (hS : ZakaiSetting B ℱ b σ g ν Lb Lσ Kb Kσ Cg) :
    ∫⁻ ω, ∫⁻ s in Ioc 0 T, ζ s ω univ ^ 2 ∂timeMeasure ∂P < ∞ := by
  have hm : Measurable fun p : ℝ≥0 × Ω ↦ ζ p.1 p.2 univ ^ 2 :=
    ((Measure.measurable_coe MeasurableSet.univ).comp h.measurable_uncurry).pow_const 2
  calc ∫⁻ ω, ∫⁻ s in Ioc 0 T, ζ s ω univ ^ 2 ∂timeMeasure ∂P
      = ∫⁻ s in Ioc 0 T, ∫⁻ ω, ζ s ω univ ^ 2 ∂P ∂timeMeasure :=
        (lintegral_lintegral_swap hm.aemeasurable).symm
    _ ≤ ∫⁻ _ in Ioc 0 T, ξ univ ^ 2 * ENNReal.ofReal (exp (Cg ^ 2 * T)) ∂timeMeasure := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦
          (h.lintegral_mass_sq_le hS hs.2).trans ?_
        have := hs.2
        gcongr
    _ < ∞ := by
        rw [setLIntegral_const, timeMeasure_Ioc]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
          (ENNReal.pow_lt_top h.initial_mass_ne_top.lt_top) ENNReal.ofReal_lt_top)
          ENNReal.ofReal_lt_top

/-- The integrands of the stochastic integrals have finite mean energy:
`E ∫₀ᵀ ζ_{s-}(φ g_j)² ds < ∞` for each `j` and each bounded measurable `φ`. -/
theorem IsZakaiSolution.lintegral_energy_lt_top (h : IsZakaiSolution hB T b σ g hν ξ ζ ζm)
    (hS : ZakaiSetting B ℱ b σ g ν Lb Lσ Kb Kσ Cg) {φ : E → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ x, |φ x| ≤ C) (j : J) :
    ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal ((∫ x, φ x * g s ω x j ∂ζm s ω) ^ 2) ∂timeMeasure ∂P
      < ∞ := by
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ lintegral_mono_ae
    (g := fun s ↦ ENNReal.ofReal ((C * Cg) ^ 2) * ζ s ω univ ^ 2) ?_) ?_
  · filter_upwards [ae_restrict_of_ae (h.ae_leftLimit_eq ω)] with s hs
    rw [← hs]
    exact (Finset.single_le_sum (f := fun j ↦
      ENNReal.ofReal ((∫ x, φ x * g s ω x j ∂ζm s ω) ^ 2)) (fun _ _ ↦ zero_le)
      (Finset.mem_univ j)).trans (sum_ofReal_sq_le hS hφ hC s ω (ζm s ω))
  · simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h.lintegral_lintegral_mass_sq_lt_top hS)

end Solution

end MathFinLib
