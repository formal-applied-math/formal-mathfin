/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.ClosedOperatorLimits
public import MathFinLib.Probability.Analysis.DominatedConvergence
public import MathFinLib.Probability.Gaussian.IsonormalProcess
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.Algebra.Module.LinearPMap

/-!
# The Malliavin derivative

Let `W : 𝓗 → L²(P)` be an isonormal Gaussian process. A smooth cylindrical functional is
`F = f(W h₁, …, W hₙ)` with `f` of class `C¹` such that `f` and its derivative are bounded by
`C exp(c‖x‖)`. Its derivative is the `𝓗`-valued variable `DF = ∑ᵢ ∂ᵢf(W h₁, …, W hₙ) hᵢ`.

This file proves that `D` is closable in `L²(P)`, defines the Malliavin derivative as its closure,
with the domain `𝔻^{1,2}`, and proves the chain rule for Lipschitz functions of one variable, with
an explicit derivative, and of several variables, with random coefficients.

* **Closability.** Integration by parts for a product of two functionals gives
  `E⟪DF, exp(W h) g⟫ = E[F exp(W h) (W g - ⟪h, g⟫)]`. If `Fₙ → 0` and `DFₙ → η` in `L²`, then `η` is
  orthogonal to all `exp(W h) g`. These are total, so `η = 0`.
* **Lipschitz functions.** For a bounded Borel function `ψ`, `∫₀^F ψ(x) dx` has the derivative
  `ψ(F) DF`: this is the ordinary chain rule for continuous `ψ`, and a bounded Borel function is a
  limit of continuous ones, almost everywhere for Lebesgue measure and for the law of `F`. A
  Lipschitz function is the integral of its derivative. With the indicator of a Lebesgue null set
  for `ψ` one obtains `DF = 0` where `F` lies in that set, so it does not matter that the derivative
  of a Lipschitz function exists only almost everywhere. No density of `F` is assumed.
* **Several variables.** A Lipschitz function `φ` on `ℝᵐ` is a uniform limit of smooth functions
  with the same Lipschitz constant. The derivatives of the approximations are bounded in `L²`, and
  a bounded sequence in the graph of a closed operator has a weak limit in the graph.

The derivative is stated as a relation `HasMalliavinDeriv W F G` between functions, in the manner of
`HasDerivAt`; the operator `malliavinDeriv W` is a closed `LinearPMap`.

**Differences from the textbooks.** The functions `f` are of class `C¹` with exponential growth.
This class contains the class `C_p^∞` of the textbooks, which contains the smooth functions with
compact support. The smooth functions with compact support already give the same closure, by
truncation and mollification (`graph_malliavinDeriv_eq_closure_hasCompactSupport`), so `D` is the
operator of the textbooks. The space `𝓗` need not be separable, and the σ-algebra of `Ω` may be
larger than the one of `W`, so `𝔻^{1,2}` is dense only in the variables measurable for the
σ-algebra of `W`.

**Not contained**: a product rule on `𝔻^{1,2}`, the spaces `𝔻^{k,p}`, and the adjoint of `D` (the
Skorokhod integral). `LinearPMap.adjoint` is not the right definition of the adjoint if the domain
is not dense in `L²(P)`.

## Main definitions

* `cylinderDeriv`, `IsSmoothFunctional`: the smooth cylindrical functionals and their derivatives.
* `malliavinDeriv`: the Malliavin derivative, a closed operator from `L²(P)` to `L²(P; 𝓗)`.
* `HasMalliavinDeriv`: `F` lies in `𝔻^{1,2}` and has the derivative `G`.

## Main results

* `isClosable_smoothMalliavinGraph`, `isClosed_malliavinDeriv`: closability, closedness.
* `IsSmoothFunctional.unique`: the derivative does not depend on the representation `f(W h₁, …)`.
* `completeSpace_graph_malliavinDeriv`: `𝔻^{1,2}` is complete for the graph norm.
* `graph_malliavinDeriv_eq_closure_hasCompactSupport`: the smooth compactly supported functions
  give the same closure.
* `topologicalClosure_domain_malliavinDeriv`: the closure of `𝔻^{1,2}` in `L²(P)` is the space of
  variables that are measurable for the σ-algebra of `W`.
* `HasMalliavinDeriv.integral_inner_eq`: integration by parts, `E⟪DF, g⟫ = E[F W g]`.
* `HasMalliavinDeriv.setIntegral_inner_eq`: the same on an event that depends on the values of `W`
  at vectors orthogonal to `g`.
* `HasMalliavinDeriv.exists_of_eLpNorm_le`: a limit in `L²` of functionals with derivatives bounded
  in `L²` lies in `𝔻^{1,2}`, and the derivatives converge weakly.
* `HasMalliavinDeriv.comp_pi`: the chain rule for `C¹` functions of several variables.
* `HasMalliavinDeriv.comp_lipschitz`: the chain rule for Lipschitz functions of one variable.
* `HasMalliavinDeriv.exists_comp_pi_lipschitz`: Lipschitz functions of several variables.
* `HasMalliavinDeriv.ae_eq_zero_of_mem_null`: `DF = 0` where `F` lies in a Lebesgue null set.
* `HasMalliavinDeriv.map_absolutelyContinuous`: if `DF ≠ 0` almost surely, the law of `F` has a
  density.
* `HasMalliavinDeriv.posPart_sub`: `D (F - a)⁺ = 1_{F > a} DF`.
* `HasMalliavinDeriv.setIntegral_inner_eq_integral_posPart_mul`: `E[1_{F > a} ⟪DF, g⟫] =
  E[(F - a)⁺ W g]`, the weight of a call.

## References

* [D. Nualart, *The Malliavin Calculus and Related Topics*][Nualart2006], ch. 1 and 2

## Tags

Malliavin derivative, Malliavin calculus, Sobolev space, closable operator, chain rule, Gaussian
integration by parts, absolute continuity, call option, MSC 60H07
-/

@[expose] public section
noncomputable section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology InnerProductSpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓗 : Type*} [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℝ 𝓗] {W : 𝓗 →ₗᵢ[ℝ] Lp ℝ 2 P} {ι κ : Type*} {F F' : Ω → ℝ} {G G' : Ω → 𝓗}

/-! ### Cylindrical functionals -/

/-- The derivative `∑ᵢ ∂ᵢf(W h₁, …, W hₙ) hᵢ` of the cylindrical functional `f(W h₁, …, W hₙ)`. -/
def cylinderDeriv (W : 𝓗 →ₗᵢ[ℝ] Lp ℝ 2 P) [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (h : ι → 𝓗) (ω : Ω) : 𝓗 :=
  ∑ i, fderiv ℝ f (fun i ↦ W (h i) ω) (Pi.single i 1) • h i

theorem inner_cylinderDeriv [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ) (h : ι → 𝓗) (ω : Ω)
    (g : 𝓗) : ⟪cylinderDeriv W f h ω, g⟫_ℝ
      = fderiv ℝ f (fun i ↦ W (h i) ω) fun i ↦ ⟪h i, g⟫_ℝ := by
  rw [cylinderDeriv, sum_inner]
  conv_rhs => rw [← Finset.univ_sum_single fun i ↦ ⟪h i, g⟫_ℝ, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul,
    mul_one]

/-- The derivative depends on the functional through the coordinates that it uses. -/
theorem cylinderDeriv_reindex [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {f : (ι → ℝ) → ℝ} (hf : Differentiable ℝ f) (ρ : ι → κ) (h : κ → 𝓗) :
    cylinderDeriv W (fun x : κ → ℝ ↦ f fun i ↦ x (ρ i)) h = cylinderDeriv W f fun i ↦ h (ρ i) := by
  funext ω
  refine ext_inner_right ℝ fun g ↦ ?_
  let L : (κ → ℝ) →L[ℝ] (ι → ℝ) := .pi fun i ↦ .proj (ρ i)
  have h1 (x : κ → ℝ) : HasFDerivAt (fun x : κ → ℝ ↦ f fun i ↦ x (ρ i)) ((fderiv ℝ f (L x)).comp L)
      x := (hf (L x)).hasFDerivAt.comp x L.hasFDerivAt
  rw [inner_cylinderDeriv, inner_cylinderDeriv, (h1 _).fderiv]
  rfl

/-- The chain rule for cylindrical functionals. -/
theorem cylinderDeriv_comp_pi [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {φ : (κ → ℝ) → ℝ} (hφ : Differentiable ℝ φ) {u : κ → (ι → ℝ) → ℝ}
    (hu : ∀ k, Differentiable ℝ (u k)) (h : ι → 𝓗) (ω : Ω) :
    cylinderDeriv W (fun x ↦ φ fun k ↦ u k x) h ω
      = ∑ k, fderiv ℝ φ (fun k ↦ u k fun i ↦ W (h i) ω) (Pi.single k 1) •
        cylinderDeriv W (u k) h ω := by
  refine ext_inner_right ℝ fun g ↦ ?_
  have h1 (x : ι → ℝ) : HasFDerivAt (fun x ↦ φ fun k ↦ u k x)
      ((fderiv ℝ φ fun k ↦ u k x).comp (.pi fun k ↦ fderiv ℝ (u k) x)) x :=
    (hφ _).hasFDerivAt.comp x (hasFDerivAt_pi.2 fun k ↦ (hu k x).hasFDerivAt)
  rw [inner_cylinderDeriv, (h1 _).fderiv, sum_inner, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← Finset.univ_sum_single (ContinuousLinearMap.pi _ _), map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_smul_left, inner_cylinderDeriv, mul_comm, ← smul_eq_mul, ← map_smul,
    ← Pi.single_smul, smul_eq_mul, mul_one]
  rfl

/-- `F` is almost surely a **smooth cylindrical functional** `f(W h₁, …, W hₙ)`, with `f` of class
`C¹` and of exponential growth, and `G` is almost surely its derivative `∑ᵢ ∂ᵢf(W h₁, …, W hₙ) hᵢ`.
-/
def IsSmoothFunctional (W : 𝓗 →ₗᵢ[ℝ] Lp ℝ 2 P) (F : Ω → ℝ) (G : Ω → 𝓗) : Prop :=
  ∃ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (h : Fin n → 𝓗), IsC1ExpGrowth f ∧
    F =ᵐ[P] (fun ω ↦ f fun i ↦ W (h i) ω) ∧ G =ᵐ[P] cylinderDeriv W f h

namespace IsSmoothFunctional

/-- Any finite index set will do. -/
theorem of_fintype [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ} (hf : IsC1ExpGrowth f)
    (h : ι → 𝓗) : IsSmoothFunctional W (fun ω ↦ f fun i ↦ W (h i) ω) (cylinderDeriv W f h) := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun x ↦ f fun i ↦ x (e i), fun k ↦ h (e.symm k),
    hf.comp_continuousLinearMap (ContinuousLinearMap.pi fun i ↦ .proj (R := ℝ) (φ := fun _ ↦ ℝ)
      (e i)), .of_eq ?_, .of_eq ?_⟩
  · simp
  · rw [cylinderDeriv_reindex hf.differentiable e fun k ↦ h (e.symm k)]
    simp

theorem congr (h : IsSmoothFunctional W F G) (hF : F =ᵐ[P] F') (hG : G =ᵐ[P] G') :
    IsSmoothFunctional W F' G' :=
  let ⟨n, f, k, hf, h1, h2⟩ := h
  ⟨n, f, k, hf, hF.symm.trans h1, hG.symm.trans h2⟩

/-- Finitely many smooth cylindrical functionals are functions of one vector `(W hᵢ)ᵢ`. -/
theorem exists_common [Finite κ] {F : κ → Ω → ℝ} {G : κ → Ω → 𝓗}
    (hF : ∀ k, IsSmoothFunctional W (F k) (G k)) :
    ∃ (n : ℕ) (u : κ → (Fin n → ℝ) → ℝ) (h : Fin n → 𝓗), (∀ k, IsC1ExpGrowth (u k)) ∧
      (∀ k, F k =ᵐ[P] fun ω ↦ u k fun i ↦ W (h i) ω) ∧ ∀ k, G k =ᵐ[P] cylinderDeriv W (u k) h := by
  classical
  let := Fintype.ofFinite κ
  choose n f h hf h1 h2 using hF
  let e := Fintype.equivFin (Σ k, Fin (n k))
  let h' (j) := (fun p : Σ k, Fin (n k) ↦ h p.1 p.2) (e.symm j)
  have hh (k : κ) (i : Fin (n k)) : h' (e ⟨k, i⟩) = h k i :=
    congr_arg (fun p : Σ k, Fin (n k) ↦ h p.1 p.2) (e.symm_apply_apply _)
  have hd (k : κ) := cylinderDeriv_reindex (W := W) (hf k).differentiable (fun i ↦ e ⟨k, i⟩) h'
  refine ⟨_, fun k x ↦ f k fun i ↦ x (e ⟨k, i⟩), h',
    fun k ↦ (hf k).comp_continuousLinearMap (ContinuousLinearMap.pi fun i ↦
      .proj (R := ℝ) (φ := fun _ ↦ ℝ) (e ⟨k, i⟩)), fun k ↦ ?_, fun k ↦ ?_⟩
  · simpa only [hh] using h1 k
  · simpa only [hd k, hh] using h2 k

/-- **Chain rule** for smooth cylindrical functionals. -/
theorem comp_pi [Fintype κ] [DecidableEq κ] {φ : (κ → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) {K : ℝ}
    (hK : ∀ y, ‖fderiv ℝ φ y‖ ≤ K) {F : κ → Ω → ℝ} {G : κ → Ω → 𝓗}
    (hF : ∀ k, IsSmoothFunctional W (F k) (G k)) :
    IsSmoothFunctional W (fun ω ↦ φ fun k ↦ F k ω)
      fun ω ↦ ∑ k, fderiv ℝ φ (fun k ↦ F k ω) (Pi.single k 1) • G k ω := by
  obtain ⟨n, u, h, hu, h1, h2⟩ := exists_common hF
  refine ⟨n, fun x ↦ φ fun k ↦ u k x, h, .comp_pi hφ hK hu, ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 h1] with ω hω
    simp only [hω]
  · filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2] with ω hω hω'
    rw [cylinderDeriv_comp_pi (hφ.differentiable one_ne_zero) fun k ↦ (hu k).differentiable]
    simp only [hω, hω']

/-- **Product rule** for smooth cylindrical functionals. -/
theorem mul (h : IsSmoothFunctional W F G) (h' : IsSmoothFunctional W F' G') :
    IsSmoothFunctional W (fun ω ↦ F ω * F' ω) fun ω ↦ F ω • G' ω + F' ω • G ω := by
  obtain ⟨n, u, k, hu, h1, h2⟩ := exists_common (κ := Bool) (F := fun t ↦ cond t F F')
    (G := fun t ↦ cond t G G') (by rintro (_ | _) <;> assumption)
  refine ⟨n, fun x ↦ u true x * u false x, k, (hu true).mul (hu false), ?_, ?_⟩
  · filter_upwards [h1 true, h1 false] with ω a b
    exact congr_arg₂ _ a b
  · filter_upwards [h1 true, h1 false, h2 true, h2 false] with ω a b c d
    refine ext_inner_right ℝ fun g ↦ ?_
    rw [inner_cylinderDeriv, fderiv_fun_mul ((hu true).differentiable _)
      ((hu false).differentiable _), inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simp only [Bool.cond_true, Bool.cond_false] at a b c d
    rw [a, b, c, d, inner_cylinderDeriv, inner_cylinderDeriv]
    rfl

/-- The value `W g`, with derivative `g`. -/
theorem _root_.MathFinLib.isSmoothFunctional_apply (W : 𝓗 →ₗᵢ[ℝ] Lp ℝ 2 P) (g : 𝓗) :
    IsSmoothFunctional W (W g) fun _ ↦ g := by
  refine (of_fintype (ι := Unit) (.of_continuousLinearMap
    (.proj (R := ℝ) (φ := fun _ ↦ ℝ) ())) fun _ ↦ g).congr .rfl (.of_eq (funext fun ω ↦ ?_))
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_cylinderDeriv, ContinuousLinearMap.fderiv]
  rfl

/-- The exponential `exp (W g)`, with derivative `exp (W g) g`. -/
theorem _root_.MathFinLib.isSmoothFunctional_exp (W : 𝓗 →ₗᵢ[ℝ] Lp ℝ 2 P) (g : 𝓗) :
    IsSmoothFunctional W (fun ω ↦ Real.exp (W g ω)) fun ω ↦ Real.exp (W g ω) • g := by
  let L : (Unit → ℝ) →L[ℝ] ℝ := .proj (R := ℝ) (φ := fun _ ↦ ℝ) ()
  refine (of_fintype (.exp_continuousLinearMap L) fun _ ↦ g).congr .rfl
    (.of_eq (funext fun ω ↦ ?_))
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_cylinderDeriv, L.hasFDerivAt.exp.fderiv, real_inner_smul_left]
  rfl

/-- A constant, with derivative `0`. -/
theorem const (W : 𝓗 →ₗᵢ[ℝ] Lp ℝ 2 P) (a : ℝ) : IsSmoothFunctional W (fun _ ↦ a) fun _ ↦ 0 := by
  refine (of_fintype (ι := Empty) (.const a) fun _ ↦ 0).congr .rfl (.of_eq (funext fun ω ↦ ?_))
  simp [cylinderDeriv]

/-- A linear combination. -/
theorem add_const_mul (h : IsSmoothFunctional W F G) (h' : IsSmoothFunctional W F' G') (a : ℝ) :
    IsSmoothFunctional W (fun ω ↦ F ω + a * F' ω) fun ω ↦ G ω + a • G' ω := by
  let L : (Bool → ℝ) →L[ℝ] ℝ := .proj true + a • .proj false
  have hL (y : Bool → ℝ) : L y = y true + a * y false := rfl
  refine (comp_pi (φ := L) L.contDiff (K := ‖L‖) (fun y ↦ by rw [L.fderiv])
    (F := fun t ↦ cond t F F') (G := fun t ↦ cond t G G')
    (by rintro (_ | _) <;> assumption)).congr (.of_eq (funext fun ω ↦ ?_))
      (.of_eq (funext fun ω ↦ ?_))
  · rw [hL]; rfl
  · simp [L.fderiv, hL]

/-- A smooth cylindrical functional and its derivative are measurable for every σ-algebra for which
the values of `W` are measurable, up to null sets. -/
theorem aestronglyMeasurable_of_forall {m : MeasurableSpace Ω}
    (hm : ∀ h, AEStronglyMeasurable[m] (W h) P) (h : IsSmoothFunctional W F G) :
    AEStronglyMeasurable[m] F P ∧ AEStronglyMeasurable[m] G P := by
  obtain ⟨n, f, k, hf, h1, h2⟩ := h
  choose X hX hXk using fun i ↦ hm (k i)
  have hXp : Measurable[m] fun ω i ↦ X i ω :=
    @Measurable.of_eval _ _ _ m _ _ fun i ↦ (hX i).measurable
  have hXa : ∀ᵐ ω ∂P, (fun i ↦ W (k i) ω) = fun i ↦ X i ω := by
    filter_upwards [ae_all_iff.2 hXk] with ω hω
    exact funext hω
  refine ⟨⟨fun ω ↦ f fun i ↦ X i ω, (hf.contDiff.continuous.measurable.comp
    hXp).stronglyMeasurable, ?_⟩, ⟨fun ω ↦ ∑ i, fderiv ℝ f (fun i ↦ X i ω) (Pi.single i 1) • k i,
      Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ StronglyMeasurable.smul_const
        (((hf.continuous_fderiv.clm_apply continuous_const).measurable.comp
          hXp).stronglyMeasurable) _, ?_⟩⟩
  · filter_upwards [h1, hXa] with ω e1 e2
    rw [e1, e2]
  · filter_upwards [h2, hXa] with ω e1 e2
    rw [e1, cylinderDeriv, e2]

variable (hW : IsIsonormal W)
include hW

theorem memLp (h : IsSmoothFunctional W F G) {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp F p P := by
  obtain ⟨n, f, k, hf, h1, -⟩ := h
  exact (hW.memLp_comp hf k hp).ae_eq h1.symm

theorem memLp_deriv (h : IsSmoothFunctional W F G) {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp G p P := by
  obtain ⟨n, f, k, hf, -, h2⟩ := h
  refine MemLp.ae_eq h2.symm (memLp_finsetSum _ fun i _ ↦ ?_)
  exact (ContinuousLinearMap.toSpanSingleton ℝ (k i)).comp_memLp'
    (hW.memLp_fderiv_comp hf k (Pi.single i 1) hp)

/-- **Integration by parts**: `E⟪DF, g⟫ = E[F W g]`. -/
theorem integral_inner_eq (h : IsSmoothFunctional W F G) (g : 𝓗) :
    ∫ ω, ⟪G ω, g⟫_ℝ ∂P = ∫ ω, F ω * W g ω ∂P := by
  obtain ⟨n, f, k, hf, h1, h2⟩ := h
  refine ((integral_congr_ae ?_).trans (hW.integral_fderiv_apply_inner hf k g)).trans
    (integral_congr_ae ?_)
  · filter_upwards [h2] with ω hω
    rw [hω, inner_cylinderDeriv]
  · filter_upwards [h1] with ω hω
    rw [hω]

/-- Integration by parts for a product: `E⟪DF, F' g⟫ = E[F (F' W g - ⟪DF', g⟫)]`. -/
theorem integral_inner_smul_eq (h : IsSmoothFunctional W F G) (h' : IsSmoothFunctional W F' G')
    (g : 𝓗) : ∫ ω, ⟪G ω, F' ω • g⟫_ℝ ∂P = ∫ ω, F ω * (F' ω * W g ω - ⟪G' ω, g⟫_ℝ) ∂P := by
  have h1 := (h.mul h').integral_inner_eq hW g
  have hF := h.memLp hW (p := 2) ENNReal.ofNat_ne_top
  have hF' := h'.memLp hW (p := 2) ENNReal.ofNat_ne_top
  have hG := (h.memLp_deriv hW (p := 2) ENNReal.ofNat_ne_top).inner_const (𝕜 := ℝ) g
  have hG' := (h'.memLp_deriv hW (p := 2) ENNReal.ofNat_ne_top).inner_const (𝕜 := ℝ) g
  have hFW := (h'.mul (isSmoothFunctional_apply W g)).memLp hW (p := 2) ENNReal.ofNat_ne_top
  have i1 : Integrable (fun ω ↦ F ω * ⟪G' ω, g⟫_ℝ) P := hF.integrable_mul hG'
  have i2 : Integrable (fun ω ↦ F' ω * ⟪G ω, g⟫_ℝ) P := hF'.integrable_mul hG
  have i3 : Integrable (fun ω ↦ F ω * (F' ω * W g ω)) P := hF.integrable_mul hFW
  simp only [inner_add_left, real_inner_smul_left] at h1
  rw [integral_add i1 i2] at h1
  simp only [real_inner_smul_right, mul_sub]
  rw [integral_sub i3 i1, eq_sub_iff_add_eq', h1]
  simp only [mul_assoc]

end IsSmoothFunctional

/-! ### Approximation by smooth functions of compact support -/

/-- A `C¹` function of compact support is of exponential growth. -/
theorem IsC1ExpGrowth.of_hasCompactSupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) : IsC1ExpGrowth f := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hf.continuous
  obtain ⟨C', hC'⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  refine ⟨hf, max C C', 0, fun x ↦ ?_⟩
  rw [zero_mul, Real.exp_zero, mul_one]
  exact ⟨(hC x).trans (le_max_left _ _), (hC' x).trans (le_max_right _ _)⟩

/-- A `C¹` function of exponential growth and its derivative are pointwise limits of smooth
compactly supported functions and their derivatives, under one exponential bound. -/
theorem IsC1ExpGrowth.exists_seq_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} (hf : IsC1ExpGrowth f) :
    ∃ (g : ℕ → E → ℝ) (C c : ℝ), (∀ n, ContDiff ℝ (⊤ : ℕ∞) (g n) ∧ HasCompactSupport (g n)) ∧
      (∀ n x, |g n x| ≤ C * Real.exp (c * ‖x‖) ∧ ‖fderiv ℝ (g n) x‖ ≤ C * Real.exp (c * ‖x‖)) ∧
      ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) ∧
        Tendsto (fun n ↦ fderiv ℝ (g n) x) atTop (𝓝 (fderiv ℝ f x)) := by
  obtain ⟨C, c, hC, hc, hb⟩ := hf.exists_nonneg_bound
  -- cut off at radius `n + 1`, then mollify
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨M, hM⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((χ.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let a (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have ha0 (n : ℕ) : 0 < a n := inv_pos.2 (by positivity)
  have ha1 (n : ℕ) : a n ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have ha : Tendsto a atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop
      (𝓝 0)).congr fun n ↦ one_div _
  let h (n : ℕ) (x : E) : ℝ := χ (a n • x) * f x
  have hh (n : ℕ) : ContDiff ℝ 1 (h n) :=
    ((χ.contDiff (n := 1)).comp (contDiff_id.const_smul (a n))).mul hf.contDiff
  have hs (n : ℕ) : HasCompactSupport (h n) :=
    (χ.hasCompactSupport.comp_smul (ha0 n).ne').mul_right (f' := f)
  choose g hg hgs hg0 hg1 using fun n ↦ (hs n).exists_contDiff_dist_le (hh n) (ha0 n)
  have hχ (n : ℕ) (x : E) : HasFDerivAt (fun x ↦ χ (a n • x))
      ((fderiv ℝ χ (a n • x)).comp (a n • ContinuousLinearMap.id ℝ E)) x :=
    ((χ.contDiff (n := 1)).differentiable one_ne_zero (a n • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul (a n))
  have hb0 (n : ℕ) (x : E) : |h n x| ≤ C * Real.exp (c * ‖x‖) := by
    change |χ (a n • x) * f x| ≤ _
    rw [abs_mul, abs_of_nonneg χ.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans (hb x).1
  have hb1 (n : ℕ) (x : E) : ‖fderiv ℝ (h n) x‖ ≤ C * Real.exp (c * ‖x‖) * (1 + M) := by
    have hCe : 0 ≤ C * Real.exp (c * ‖x‖) := mul_nonneg hC (Real.exp_pos _).le
    have hd : fderiv ℝ (h n) x = χ (a n • x) • fderiv ℝ f x
        + f x • (fderiv ℝ χ (a n • x)).comp (a n • ContinuousLinearMap.id ℝ E) :=
      ((hχ n x).mul (hf.differentiable x).hasFDerivAt).fderiv
    have h1 : ‖χ (a n • x) • fderiv ℝ f x‖ ≤ C * Real.exp (c * ‖x‖) := by
      rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (hb x).2
    have h2 : ‖(fderiv ℝ χ (a n • x)).comp (a n • ContinuousLinearMap.id ℝ E)‖ ≤ M := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul (hM _) ?_ (norm_nonneg _) hM0).trans_eq (mul_one M)
      rw [norm_smul, Real.norm_of_nonneg (ha0 n).le]
      exact mul_le_one₀ (ha1 n) (norm_nonneg _) ContinuousLinearMap.norm_id_le
    have h3 : ‖f x • (fderiv ℝ χ (a n • x)).comp (a n • ContinuousLinearMap.id ℝ E)‖
        ≤ C * Real.exp (c * ‖x‖) * M := by
      rw [norm_smul]
      exact mul_le_mul (hb x).1 h2 (norm_nonneg _) hCe
    rw [hd]
    refine (norm_add_le _ _).trans ?_
    linarith
  -- near a given point the cut-off does nothing
  have hev (x : E) : ∀ᶠ n in atTop, h n =ᶠ[𝓝 x] f := by
    refine (tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖x‖).mono fun n hn ↦ ?_
    have h1 : ∀ᶠ y in 𝓝 x, ‖y‖ < (n : ℝ) + 1 :=
      (continuous_norm.tendsto x).eventually_lt_const (by linarith)
    filter_upwards [h1] with y hy
    have h2 : a n • y ∈ Metric.closedBall (0 : E) χ.rIn := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (ha0 n).le]
      change ((n : ℝ) + 1)⁻¹ * ‖y‖ ≤ 1
      rw [inv_mul_le_one₀ (by positivity)]
      exact hy.le
    change χ (a n • y) * f y = f y
    rw [χ.one_of_mem_closedBall h2, one_mul]
  refine ⟨g, C * (1 + M) + 1, c, fun n ↦ ⟨hg n, hgs n⟩, fun n x ↦ ?_, fun x ↦ ⟨?_, ?_⟩⟩
  · have hCe : 0 ≤ C * Real.exp (c * ‖x‖) := mul_nonneg hC (Real.exp_pos _).le
    have h0 : 0 ≤ C * Real.exp (c * ‖x‖) * M := mul_nonneg hCe hM0
    have h1 : 1 ≤ Real.exp (c * ‖x‖) := Real.one_le_exp (mul_nonneg hc (norm_nonneg x))
    have e : (C * (1 + M) + 1) * Real.exp (c * ‖x‖) = C * Real.exp (c * ‖x‖)
        + C * Real.exp (c * ‖x‖) * M + Real.exp (c * ‖x‖) := by ring
    rw [e]
    constructor
    · have h2 := hg0 n x
      rw [Real.dist_eq] at h2
      linarith [abs_sub_abs_le_abs_sub (g n x) (h n x), hb0 n x, ha1 n]
    · have h2 := hg1 n x
      rw [dist_eq_norm] at h2
      linarith [norm_le_norm_sub_add (fderiv ℝ (g n) x) (fderiv ℝ (h n) x), hb1 n x, ha1 n]
  · refine tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ((hev x).mono fun n hn ↦ ?_) ha)
    rw [← hn.eq_of_nhds]
    exact hg0 n x
  · refine tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ((hev x).mono fun n hn ↦ ?_) ha)
    rw [← hn.fderiv_eq]
    exact hg1 n x

/-! ### The operator -/

/-- The graph of the derivative on smooth cylindrical functionals. -/
def smoothMalliavinGraph (W : 𝓗 →ₗᵢ[ℝ] Lp ℝ 2 P) : Submodule ℝ (Lp ℝ 2 P × Lp 𝓗 2 P) where
  carrier := {p | IsSmoothFunctional W p.1 p.2}
  zero_mem' := (IsSmoothFunctional.const W 0).congr (Lp.coeFn_zero ℝ 2 P).symm
    (Lp.coeFn_zero 𝓗 2 P).symm
  add_mem' {p q} hp hq := by
    refine (hp.add_const_mul hq 1).congr ?_ ?_
    · filter_upwards [Lp.coeFn_add p.1 q.1] with ω h
      rw [Prod.fst_add, h, one_mul, Pi.add_apply]
    · filter_upwards [Lp.coeFn_add p.2 q.2] with ω h
      rw [Prod.snd_add, h, one_smul, Pi.add_apply]
  smul_mem' a p hp := by
    refine ((IsSmoothFunctional.const W 0).add_const_mul hp a).congr ?_ ?_
    · filter_upwards [Lp.coeFn_smul a p.1] with ω h
      rw [Prod.smul_fst, h, zero_add, Pi.smul_apply, smul_eq_mul]
    · filter_upwards [Lp.coeFn_smul a p.2] with ω h
      rw [Prod.smul_snd, h, zero_add, Pi.smul_apply]

/-- The **Malliavin derivative** `D : L²(P) → L²(P; 𝓗)`: Mathlib's closure of the operator
`f(W h₁, …, W hₙ) ↦ ∑ᵢ ∂ᵢf(W h₁, …, W hₙ) hᵢ` on smooth cylindrical functionals. For an isonormal
process on a complete `𝓗` this operator is closable (`isClosable_smoothMalliavinGraph`), so `D` is
closed (`isClosed_malliavinDeriv`) and its domain is the space `𝔻^{1,2}`
(`graph_malliavinDeriv_eq_closure_hasCompactSupport`). The domain is dense in
the variables measurable for the σ-algebra of `W` (`topologicalClosure_domain_malliavinDeriv`), not
in `L²(P)` unless that σ-algebra is all of `mΩ` up to null sets. -/
def malliavinDeriv (W : 𝓗 →ₗᵢ[ℝ] Lp ℝ 2 P) : Lp ℝ 2 P →ₗ.[ℝ] Lp 𝓗 2 P :=
  (smoothMalliavinGraph W).toLinearPMap.closure

section Closable

variable (hW : IsIsonormal W)
include hW

omit hW in
/-- A duality formula passes from the smooth functionals to the closure. -/
theorem integral_inner_eq_of_mem_closure {η : Ω → 𝓗} {ξ : Ω → ℝ} (hη : MemLp η 2 P)
    (hξ : MemLp ξ 2 P)
    (h : ∀ F G, IsSmoothFunctional W F G → ∫ ω, ⟪G ω, η ω⟫_ℝ ∂P = ∫ ω, F ω * ξ ω ∂P)
    {p : Lp ℝ 2 P × Lp 𝓗 2 P} (hp : p ∈ (smoothMalliavinGraph W).topologicalClosure) :
    ∫ ω, ⟪p.2 ω, η ω⟫_ℝ ∂P = ∫ ω, p.1 ω * ξ ω ∂P := by
  have e1 (p : Lp ℝ 2 P × Lp 𝓗 2 P) : ∫ ω, ⟪p.2 ω, η ω⟫_ℝ ∂P = ⟪p.2, hη.toLp η⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae (hη.coeFn_toLp.mono fun ω hω ↦ by simp only [hω])
  have e2 (p : Lp ℝ 2 P × Lp 𝓗 2 P) : ∫ ω, p.1 ω * ξ ω ∂P = ⟪p.1, hξ.toLp ξ⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae (hξ.coeFn_toLp.mono fun ω hω ↦ by
      simp only [hω, RCLike.inner_apply, conj_trivial, mul_comm])
  rw [e1, e2]
  refine closure_minimal (t := {p | ⟪p.2, hη.toLp η⟫_ℝ = ⟪p.1, hξ.toLp ξ⟫_ℝ}) (fun q hq ↦ ?_)
    (isClosed_eq (by fun_prop) (by fun_prop)) hp
  rw [Set.mem_ofPred_eq, ← e1, ← e2]
  exact h _ _ hq

theorem integral_inner_smul_eq_of_mem_closure {p : Lp ℝ 2 P × Lp 𝓗 2 P}
    (hp : p ∈ (smoothMalliavinGraph W).topologicalClosure) (h' : IsSmoothFunctional W F' G')
    (g : 𝓗) :
    ∫ ω, ⟪p.2 ω, F' ω • g⟫_ℝ ∂P = ∫ ω, p.1 ω * (F' ω * W g ω - ⟪G' ω, g⟫_ℝ) ∂P :=
  integral_inner_eq_of_mem_closure
    ((ContinuousLinearMap.toSpanSingleton ℝ g).comp_memLp' (h'.memLp hW ENNReal.ofNat_ne_top))
    (((h'.mul (isSmoothFunctional_apply W g)).memLp hW ENNReal.ofNat_ne_top).sub
      ((h'.memLp_deriv hW ENNReal.ofNat_ne_top).inner_const (𝕜 := ℝ) g))
    (fun _ _ h ↦ h.integral_inner_smul_eq hW h' g) hp

variable [CompleteSpace 𝓗]

omit hW in
theorem aestronglyMeasurable_of_mem_closure {m : MeasurableSpace Ω} (hmΩ : m ≤ mΩ)
    (hm : ∀ h, AEStronglyMeasurable[m] (W h) P) {p : Lp ℝ 2 P × Lp 𝓗 2 P}
    (hp : p ∈ (smoothMalliavinGraph W).topologicalClosure) :
    AEStronglyMeasurable[m] p.1 P ∧ AEStronglyMeasurable[m] p.2 P :=
  closure_minimal (t := {p : Lp ℝ 2 P × Lp 𝓗 2 P | AEStronglyMeasurable[m] p.1 P ∧
      AEStronglyMeasurable[m] p.2 P})
    (fun _ hq ↦ IsSmoothFunctional.aestronglyMeasurable_of_forall hm hq)
    (((isClosed_aestronglyMeasurable hmΩ).preimage continuous_fst).inter
      ((isClosed_aestronglyMeasurable hmΩ).preimage continuous_snd)) hp

/-- A limit of derivatives of smooth functionals that tend to zero is zero. -/
theorem snd_eq_zero_of_mem_closure {p : Lp ℝ 2 P × Lp 𝓗 2 P}
    (hp : p ∈ (smoothMalliavinGraph W).topologicalClosure) (h0 : p.1 = 0) : p.2 = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine hW.ae_eq_zero_of_integral_exp_smul (Lp.memLp p.2)
    (aestronglyMeasurable_of_mem_closure (isonormalSigma_le W) (fun h ↦
      (measurable_isonormalSigma W h).stronglyMeasurable.aestronglyMeasurable) hp).2 fun g ↦
      ext_inner_right ℝ fun v ↦ ?_
  have hint : Integrable (fun ω ↦ Real.exp (W g ω) • p.2 ω) P := memLp_one_iff_integrable.1
    (((isSmoothFunctional_exp W g).memLp hW (p := 2) ENNReal.ofNat_ne_top).smul (Lp.memLp p.2))
  rw [inner_zero_left, real_inner_comm, ← integral_inner hint]
  have h1 := integral_inner_smul_eq_of_mem_closure hW hp (isSmoothFunctional_exp W g) v
  have h2 : ∫ ω, p.1 ω * (Real.exp (W g ω) * W v ω - ⟪Real.exp (W g ω) • g, v⟫_ℝ) ∂P = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(Lp.eq_zero_iff_ae_eq_zero).1 h0] with ω hω
    simp only [hω, Pi.zero_apply, zero_mul]
  rw [h2] at h1
  rw [← h1]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by
    simp only [real_inner_smul_right, real_inner_comm])

/-- **The derivative on smooth cylindrical functionals is closable in `L²`.** -/
theorem isClosable_smoothMalliavinGraph : (smoothMalliavinGraph W).toLinearPMap.IsClosable := by
  have h0 (p) (hp : p ∈ smoothMalliavinGraph W) : p.1 = 0 → p.2 = 0 :=
    snd_eq_zero_of_mem_closure hW (subset_closure hp)
  refine ⟨(smoothMalliavinGraph W).topologicalClosure.toLinearPMap, ?_⟩
  rw [Submodule.toLinearPMap_graph_eq _ h0,
    Submodule.toLinearPMap_graph_eq _ fun p ↦ snd_eq_zero_of_mem_closure hW]

/-- The graph of the Malliavin derivative is the closure of its graph on smooth functionals. -/
theorem graph_malliavinDeriv :
    (malliavinDeriv W).graph = (smoothMalliavinGraph W).topologicalClosure := by
  rw [malliavinDeriv, ← (isClosable_smoothMalliavinGraph hW).graph_closure_eq_closure_graph,
    Submodule.toLinearPMap_graph_eq _ fun p hp ↦ snd_eq_zero_of_mem_closure hW (subset_closure hp)]

/-- The Malliavin derivative is a closed operator. -/
theorem isClosed_malliavinDeriv : (malliavinDeriv W).IsClosed :=
  (isClosable_smoothMalliavinGraph hW).closure_isClosed

/-- **`𝔻^{1,2}` is complete**: the graph of the Malliavin derivative is a complete subspace of
`L²(P) × L²(P; 𝓗)`. Its norm, the maximum of the norms of `F` and `DF`, is equivalent to the Hilbert
space norm `(E F² + E‖DF‖²)^{1/2}` of `𝔻^{1,2}`. -/
theorem completeSpace_graph_malliavinDeriv : CompleteSpace (malliavinDeriv W).graph :=
  (isClosed_malliavinDeriv hW).completeSpace_coe

/-- **The textbook class gives the same operator**: the graph of the Malliavin derivative is already
the closure of the graph over the functionals `f(W h₁, …, W hₙ)` with `f` smooth and of compact
support. -/
theorem graph_malliavinDeriv_eq_closure_hasCompactSupport :
    ((malliavinDeriv W).graph : Set (Lp ℝ 2 P × Lp 𝓗 2 P)) = closure
      {p | ∃ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (h : Fin n → 𝓗), ContDiff ℝ (⊤ : ℕ∞) f ∧
        HasCompactSupport f ∧ p.1 =ᵐ[P] (fun ω ↦ f fun i ↦ W (h i) ω) ∧
        p.2 =ᵐ[P] cylinderDeriv W f h} := by
  rw [graph_malliavinDeriv hW, Submodule.topologicalClosure_coe]
  refine subset_antisymm (closure_minimal (fun p hp ↦ ?_) isClosed_closure) (closure_mono ?_)
  · have hp' : IsSmoothFunctional W p.1 p.2 := hp
    obtain ⟨n, f, h, hf, h1, h2⟩ := hp'
    obtain ⟨g, C, c, hg, hgb, hlim⟩ := hf.exists_seq_hasCompactSupport
    have hsm (k : ℕ) : IsSmoothFunctional W (fun ω ↦ g k fun i ↦ W (h i) ω)
        (cylinderDeriv W (g k) h) :=
      .of_fintype (.of_hasCompactSupport ((hg k).1.of_le (mod_cast le_top)) (hg k).2) h
    have hF (k : ℕ) := (hsm k).memLp hW (p := 2) ENNReal.ofNat_ne_top
    have hG (k : ℕ) := (hsm k).memLp_deriv hW (p := 2) ENNReal.ofNat_ne_top
    have hX := hW.hasGaussianLaw_pi h
    have := hX.isGaussian_map
    have hB : MemLp (fun ω ↦ Real.exp (c * ‖fun i ↦ W (h i) ω‖)) 2 P :=
      (memLp_exp_mul_norm_of_isGaussian (P.map fun ω i ↦ W (h i) ω) c
        ENNReal.ofNat_ne_top).comp_of_map hX.aemeasurable
    have l1 : Tendsto (fun k ↦ eLpNorm ((fun ω ↦ g k fun i ↦ W (h i) ω)
        - fun ω ↦ f fun i ↦ W (h i) ω) 2 P) atTop (𝓝 0) :=
      tendsto_eLpNorm_sub_of_dominated_convergence ENNReal.ofNat_ne_top
        (fun ω ↦ C * Real.exp (c * ‖fun i ↦ W (h i) ω‖))
        (fun k ↦ (hF k).aestronglyMeasurable) (hB.const_mul C)
        (fun k ↦ ae_of_all _ fun ω ↦ (hgb k _).1) (ae_of_all _ fun ω ↦ (hlim _).1)
    have l2 : Tendsto (fun k ↦ eLpNorm (cylinderDeriv W (g k) h - cylinderDeriv W f h) 2 P)
        atTop (𝓝 0) := by
      refine tendsto_eLpNorm_sub_of_dominated_convergence ENNReal.ofNat_ne_top
        (fun ω ↦ C * Real.exp (c * ‖fun i ↦ W (h i) ω‖) * ∑ i, ‖h i‖)
        (fun k ↦ (hG k).aestronglyMeasurable) ((hB.const_mul C).mul_const _)
        (fun k ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
      · rw [cylinderDeriv, Finset.mul_sum]
        refine norm_sum_le_of_le _ fun i _ ↦ ?_
        rw [norm_smul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine ((fderiv ℝ (g k) _).le_opNorm _).trans ?_
        rw [Pi.norm_single, norm_one, mul_one]
        exact (hgb k _).2
      · simp only [cylinderDeriv]
        exact tendsto_finsetSum _ fun i _ ↦
          (((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).continuous.tendsto _).comp
            (hlim _).2).smul_const (h i)
    have t1 : Tendsto (fun k ↦ (hF k).toLp _) atTop (𝓝 p.1) := by
      refine tendsto_iff_edist_tendsto_0.2 (l1.congr fun k ↦ ?_)
      rw [Lp.edist_def]
      exact (eLpNorm_congr_ae ((hF k).coeFn_toLp.sub h1)).symm
    have t2 : Tendsto (fun k ↦ (hG k).toLp _) atTop (𝓝 p.2) := by
      refine tendsto_iff_edist_tendsto_0.2 (l2.congr fun k ↦ ?_)
      rw [Lp.edist_def]
      exact (eLpNorm_congr_ae ((hG k).coeFn_toLp.sub h2)).symm
    exact mem_closure_of_tendsto (t1.prodMk_nhds t2) (.of_forall fun k ↦
      ⟨n, g k, h, (hg k).1, (hg k).2, (hF k).coeFn_toLp, (hG k).coeFn_toLp⟩)
  · rintro p ⟨n, f, h, hf, hs, h1, h2⟩
    change IsSmoothFunctional W p.1 p.2
    exact ⟨n, f, h, .of_hasCompactSupport (hf.of_le (mod_cast le_top)) hs, h1, h2⟩

end Closable

/-! ### The derivative as a relation between functions -/

/-- `HasMalliavinDeriv W F G`: the square-integrable variable `F` lies in the domain `𝔻^{1,2}` of
the Malliavin derivative, and its derivative is `G`. -/
def HasMalliavinDeriv (W : 𝓗 →ₗᵢ[ℝ] Lp ℝ 2 P) (F : Ω → ℝ) (G : Ω → 𝓗) : Prop :=
  ∃ (hF : MemLp F 2 P) (hG : MemLp G 2 P), (hF.toLp F, hG.toLp G) ∈ (malliavinDeriv W).graph

theorem hasMalliavinDeriv_coeFn_iff {F : Lp ℝ 2 P} {G : Lp 𝓗 2 P} :
    HasMalliavinDeriv W F G ↔ (F, G) ∈ (malliavinDeriv W).graph := by
  simp [HasMalliavinDeriv, Lp.memLp]

/-- The domain of the Malliavin derivative is the set of variables that have a derivative. -/
theorem mem_domain_malliavinDeriv_iff {F : Lp ℝ 2 P} :
    F ∈ (malliavinDeriv W).domain ↔ ∃ G, HasMalliavinDeriv W F G := by
  rw [LinearPMap.mem_domain_iff]
  refine ⟨fun ⟨G, hG⟩ ↦ ⟨G, hasMalliavinDeriv_coeFn_iff.2 hG⟩, fun ⟨G, hF, hG, h⟩ ↦ ⟨hG.toLp G, ?_⟩⟩
  rwa [Lp.toLp_coeFn] at h

namespace HasMalliavinDeriv

theorem memLp (h : HasMalliavinDeriv W F G) : MemLp F 2 P := h.1

theorem memLp_deriv (h : HasMalliavinDeriv W F G) : MemLp G 2 P := h.2.1

theorem congr (h : HasMalliavinDeriv W F G) (hF : F =ᵐ[P] F') (hG : G =ᵐ[P] G') :
    HasMalliavinDeriv W F' G' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.ae_eq hF, h2.ae_eq hG, ?_⟩
  rwa [← MemLp.toLp_congr h1 _ hF, ← MemLp.toLp_congr h2 _ hG]

/-- The derivative is almost surely unique. -/
theorem unique (h : HasMalliavinDeriv W F G) (h' : HasMalliavinDeriv W F G') : G =ᵐ[P] G' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨_, h2', h3'⟩ := h'
  exact (MemLp.toLp_eq_toLp_iff h2 h2').1 (LinearPMap.mem_graph_snd_inj _ h3 h3' rfl)

theorem add (h : HasMalliavinDeriv W F G) (h' : HasMalliavinDeriv W F' G') :
    HasMalliavinDeriv W (F + F') (G + G') := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  exact ⟨h1.add h1', h2.add h2', add_mem h3 h3'⟩

theorem const_smul (h : HasMalliavinDeriv W F G) (a : ℝ) :
    HasMalliavinDeriv W (a • F) (a • G) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1.const_smul a, h2.const_smul a, Submodule.smul_mem _ a h3⟩

theorem neg (h : HasMalliavinDeriv W F G) : HasMalliavinDeriv W (-F) (-G) := by
  simpa only [neg_one_smul] using h.const_smul (-1)

theorem sub (h : HasMalliavinDeriv W F G) (h' : HasMalliavinDeriv W F' G') :
    HasMalliavinDeriv W (F - F') (G - G') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

variable [CompleteSpace 𝓗] (hW : IsIsonormal W)
include hW

/-- A smooth cylindrical functional has the derivative `∑ᵢ ∂ᵢf(W h₁, …, W hₙ) hᵢ`. -/
theorem of_smooth (h : IsSmoothFunctional W F G) : HasMalliavinDeriv W F G := by
  have h1 := h.memLp hW (p := 2) ENNReal.ofNat_ne_top
  have h2 := h.memLp_deriv hW (p := 2) ENNReal.ofNat_ne_top
  refine ⟨h1, h2, ?_⟩
  rw [graph_malliavinDeriv hW]
  exact subset_closure (h.congr h1.coeFn_toLp.symm h2.coeFn_toLp.symm)

/-- **The derivative of a smooth cylindrical functional is well defined**: two representations
`f(W h₁, …, W hₙ)` and `f'(W h'₁, …, W h'ₘ)` of one functional give almost surely the same
derivative. -/
theorem _root_.MathFinLib.IsSmoothFunctional.unique (h : IsSmoothFunctional W F G)
    (h' : IsSmoothFunctional W F G') : G =ᵐ[P] G' :=
  (of_smooth hW h).unique (of_smooth hW h')

theorem const (a : ℝ) : HasMalliavinDeriv W (fun _ ↦ a) fun _ ↦ 0 := of_smooth hW (.const W a)

theorem sum {F : κ → Ω → ℝ} {G : κ → Ω → 𝓗} (s : Finset κ)
    (h : ∀ k ∈ s, HasMalliavinDeriv W (F k) (G k)) :
    HasMalliavinDeriv W (∑ k ∈ s, F k) (∑ k ∈ s, G k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact const hW 0
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- `D(W g) = g`. -/
theorem _root_.MathFinLib.hasMalliavinDeriv_apply (g : 𝓗) :
    HasMalliavinDeriv W (W g) fun _ ↦ g :=
  of_smooth hW (isSmoothFunctional_apply W g)

/-- `D exp(W g) = exp(W g) g`. -/
theorem _root_.MathFinLib.hasMalliavinDeriv_exp (g : 𝓗) :
    HasMalliavinDeriv W (fun ω ↦ Real.exp (W g ω)) fun ω ↦ Real.exp (W g ω) • g :=
  of_smooth hW (isSmoothFunctional_exp W g)

theorem mem_closure (h : HasMalliavinDeriv W F G) :
    (h.memLp.toLp F, h.memLp_deriv.toLp G) ∈ (smoothMalliavinGraph W).topologicalClosure := by
  rw [← graph_malliavinDeriv hW]
  exact h.2.2

/-- **The Malliavin derivative is closed**: if `Fₙ → F` and `DFₙ → G` in `L²`, then `DF = G`. -/
theorem of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {Fs : α → Ω → ℝ} {Gs : α → Ω → 𝓗}
    (h : ∀ n, HasMalliavinDeriv W (Fs n) (Gs n))
    (h1 : Tendsto (fun n ↦ eLpNorm (Fs n - F) 2 P) l (𝓝 0))
    (h2 : Tendsto (fun n ↦ eLpNorm (Gs n - G) 2 P) l (𝓝 0)) : HasMalliavinDeriv W F G := by
  have hF : MemLp F 2 P := memLp_of_tendsto_eLpNorm (fun n ↦ (h n).memLp) h1
  have hG : MemLp G 2 P := memLp_of_tendsto_eLpNorm (fun n ↦ (h n).memLp_deriv) h2
  refine ⟨hF, hG, (isClosed_malliavinDeriv hW).mem_of_tendsto (b := l)
    (Tendsto.prodMk_nhds (tendsto_iff_edist_tendsto_0.2 (h1.congr fun n ↦ ?_))
      (tendsto_iff_edist_tendsto_0.2 (h2.congr fun n ↦ ?_))) (.of_forall fun n ↦ (h n).2.2)⟩
  · exact (Lp.edist_toLp_toLp _ _ (h n).memLp hF).symm
  · exact (Lp.edist_toLp_toLp _ _ (h n).memLp_deriv hG).symm

/-- **A criterion for `𝔻^{1,2}`.** If `Fₙ → F` in `L²` and the derivatives of the `Fₙ` are bounded
in `L²` by `C`, then `F` lies in `𝔻^{1,2}`, its derivative is bounded by `C`, and the derivatives of
the `Fₙ` converge to it weakly in `L²`. -/
theorem exists_of_eLpNorm_le {α : Type*} {l : Filter α} [l.NeBot]
    {Fs : α → Ω → ℝ} {Gs : α → Ω → 𝓗} {C : ℝ≥0} (h : ∀ n, HasMalliavinDeriv W (Fs n) (Gs n))
    (hF : Tendsto (fun n ↦ eLpNorm (Fs n - F) 2 P) l (𝓝 0)) (hG : ∀ n, eLpNorm (Gs n) 2 P ≤ C) :
    ∃ G, HasMalliavinDeriv W F G ∧ eLpNorm G 2 P ≤ C ∧ ∀ Z : Ω → 𝓗, MemLp Z 2 P →
      Tendsto (fun n ↦ ∫ ω, ⟪Gs n ω, Z ω⟫_ℝ ∂P) l (𝓝 (∫ ω, ⟪G ω, Z ω⟫_ℝ ∂P)) := by
  have hF' : MemLp F 2 P := memLp_of_tendsto_eLpNorm (fun n ↦ (h n).memLp) hF
  obtain ⟨G, h1, h2, h3⟩ := (isClosed_malliavinDeriv hW).exists_mem_graph_of_norm_le
    (x := fun n ↦ (h n).memLp.toLp (Fs n)) (y := fun n ↦ (h n).memLp_deriv.toLp (Gs n))
    (x₀ := hF'.toLp F) (C := C) (l := l) (fun n ↦ (h n).2.2)
    (tendsto_iff_edist_tendsto_0.2 (hF.congr fun n ↦ (Lp.edist_toLp_toLp _ _ _ _).symm))
    (fun n ↦ by
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_le_coe_of_le_coe (hG n))
  refine ⟨G, (hasMalliavinDeriv_coeFn_iff.2 h1).congr hF'.coeFn_toLp .rfl, ?_, fun Z hZ ↦ ?_⟩
  · rw [Lp.norm_def] at h2
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top G), ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal h2
  · have h4 {G' : Ω → 𝓗} (hG' : MemLp G' 2 P) :
        ⟪hG'.toLp G', hZ.toLp Z⟫_ℝ = ∫ ω, ⟪G' ω, Z ω⟫_ℝ ∂P := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hG'.coeFn_toLp, hZ.coeFn_toLp] with ω e1 e2
      rw [e1, e2]
    have h5 := h3 (hZ.toLp Z)
    simp only [h4] at h5
    rwa [← h4 (Lp.memLp G), Lp.toLp_coeFn]

/-- Every element of `𝔻^{1,2}` is the `L²` limit of smooth cylindrical functionals whose
derivatives converge in `L²`. -/
theorem exists_seq (h : HasMalliavinDeriv W F G) :
    ∃ (Fs : ℕ → Ω → ℝ) (Gs : ℕ → Ω → 𝓗), (∀ n, IsSmoothFunctional W (Fs n) (Gs n)) ∧
      Tendsto (fun n ↦ eLpNorm (Fs n - F) 2 P) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (Gs n - G) 2 P) atTop (𝓝 0) := by
  obtain ⟨p, hp, hlim⟩ := mem_closure_iff_seq_limit.1 (h.mem_closure hW)
  refine ⟨fun n ↦ (p n).1, fun n ↦ (p n).2, hp, ?_, ?_⟩
  · refine (tendsto_iff_edist_tendsto_0.1 (continuous_fst.tendsto _ |>.comp hlim)).congr fun n ↦ ?_
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae ((EventuallyEq.refl _ _).sub h.memLp.coeFn_toLp)
  · refine (tendsto_iff_edist_tendsto_0.1 (continuous_snd.tendsto _ |>.comp hlim)).congr fun n ↦ ?_
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae ((EventuallyEq.refl _ _).sub h.memLp_deriv.coeFn_toLp)

/-- An element of `𝔻^{1,2}` and its derivative are measurable for every σ-algebra for which the
values of `W` are measurable, up to null sets. -/
theorem aestronglyMeasurable_of_forall {m : MeasurableSpace Ω} (hmΩ : m ≤ mΩ)
    (hm : ∀ h, AEStronglyMeasurable[m] (W h) P) (h : HasMalliavinDeriv W F G) :
    AEStronglyMeasurable[m] F P ∧ AEStronglyMeasurable[m] G P :=
  have h1 := aestronglyMeasurable_of_mem_closure hmΩ hm (h.mem_closure hW)
  ⟨h1.1.congr h.memLp.coeFn_toLp, h1.2.congr h.memLp_deriv.coeFn_toLp⟩

/-- To prove a duality formula `E⟪DF, η⟫ = E[F ξ]` for `F` in `𝔻^{1,2}`, it is enough to prove it
for the smooth cylindrical functionals. -/
theorem integral_inner_eq_of_smooth (h : HasMalliavinDeriv W F G) {η : Ω → 𝓗} {ξ : Ω → ℝ}
    (hη : MemLp η 2 P) (hξ : MemLp ξ 2 P)
    (hs : ∀ F G, IsSmoothFunctional W F G → ∫ ω, ⟪G ω, η ω⟫_ℝ ∂P = ∫ ω, F ω * ξ ω ∂P) :
    ∫ ω, ⟪G ω, η ω⟫_ℝ ∂P = ∫ ω, F ω * ξ ω ∂P := by
  refine ((integral_congr_ae ?_).trans
    (integral_inner_eq_of_mem_closure hη hξ hs (h.mem_closure hW))).trans (integral_congr_ae ?_)
  · filter_upwards [h.memLp_deriv.coeFn_toLp] with ω hω
    rw [hω]
  · filter_upwards [h.memLp.coeFn_toLp] with ω hω
    rw [hω]

/-- **Integration by parts** against a smooth cylindrical functional `F'` and a vector `g`:
`E⟪DF, F' g⟫ = E[F (F' W g - ⟪DF', g⟫)]`. -/
theorem integral_inner_smul_eq (h : HasMalliavinDeriv W F G) (h' : IsSmoothFunctional W F' G')
    (g : 𝓗) : ∫ ω, ⟪G ω, F' ω • g⟫_ℝ ∂P = ∫ ω, F ω * (F' ω * W g ω - ⟪G' ω, g⟫_ℝ) ∂P :=
  h.integral_inner_eq_of_smooth hW
    ((ContinuousLinearMap.toSpanSingleton ℝ g).comp_memLp' (h'.memLp hW ENNReal.ofNat_ne_top))
    (((h'.mul (isSmoothFunctional_apply W g)).memLp hW ENNReal.ofNat_ne_top).sub
      ((h'.memLp_deriv hW ENNReal.ofNat_ne_top).inner_const (𝕜 := ℝ) g))
    fun _ _ h ↦ h.integral_inner_smul_eq hW h' g

/-- **Integration by parts**: `E⟪DF, g⟫ = E[F W g]`. -/
theorem integral_inner_eq (h : HasMalliavinDeriv W F G) (g : 𝓗) :
    ∫ ω, ⟪G ω, g⟫_ℝ ∂P = ∫ ω, F ω * W g ω ∂P := by
  simpa using h.integral_inner_smul_eq hW (.const W 1) g

/-- **Integration by parts on an event of the past.** Let the event `A` depend on values `W kᵢ`
with `kᵢ` orthogonal to `g`. Then `E[⟪DF, g⟫; A] = E[F W g; A]`. For a Brownian motion, `g` the
indicator of `(a, b]` and `A` an event up to time `a`, this is the duality of the derivative with
the Itô integral of the elementary integrand `1_A 1_{(a, b]}`. -/
theorem setIntegral_inner_eq (h : HasMalliavinDeriv W F G) {X : ι → Ω → ℝ} {k : ι → 𝓗}
    (hXm : ∀ i, Measurable (X i)) (hXk : ∀ i, X i =ᵐ[P] W (k i)) {g : 𝓗}
    (hg : ∀ i, ⟪k i, g⟫_ℝ = 0) {A : Set Ω}
    (hA : MeasurableSet[⨆ i, MeasurableSpace.comap (X i) inferInstance] A) :
    ∫ ω in A, ⟪G ω, g⟫_ℝ ∂P = ∫ ω in A, F ω * W g ω ∂P := by
  have := hW.isProbabilityMeasure
  have hA' : MeasurableSet A := iSup_le (fun i ↦ (hXm i).comap_le) _ hA
  have hs (F : Ω → ℝ) (G : Ω → 𝓗) (h : IsSmoothFunctional W F G) :
      ∫ ω in A, ⟪G ω, g⟫_ℝ ∂P = ∫ ω in A, F ω * W g ω ∂P := by
    have h1 := (h.memLp_deriv hW (p := 2) ENNReal.ofNat_ne_top).inner_const (𝕜 := ℝ) g
    have h2 := (h.mul (isSmoothFunctional_apply W g)).memLp hW (p := 2) ENNReal.ofNat_ne_top
    rw [← sub_eq_zero, ← integral_sub (h1.integrable one_le_two).integrableOn
      (h2.integrable one_le_two).integrableOn]
    refine hW.setIntegral_eq_zero_of_orthogonal_exp hXm hXk (h1.sub h2) (fun v hv ↦ ?_) hA
    have hvg : ⟪v, g⟫_ℝ = 0 := by
      induction hv using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hg i
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul a x _ hx => rw [real_inner_smul_left, hx, mul_zero]
    have h3 := h.integral_inner_smul_eq hW (isSmoothFunctional_exp W v) g
    have hexp := (isSmoothFunctional_exp W v).memLp hW (p := 2) ENNReal.ofNat_ne_top
    have i1 : Integrable (fun ω ↦ ⟪G ω, g⟫_ℝ * Real.exp (W v ω)) P := h1.integrable_mul hexp
    have i2 : Integrable (fun ω ↦ F ω * W g ω * Real.exp (W v ω)) P := h2.integrable_mul hexp
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub i1 i2, sub_eq_zero]
    simp only [real_inner_smul_right, real_inner_smul_left, hvg, mul_zero, sub_zero] at h3
    simpa only [mul_comm, mul_assoc, mul_left_comm] using h3
  have h1 := h.integral_inner_eq_of_smooth hW (η := A.indicator fun _ ↦ g) (ξ := A.indicator (W g))
    ((memLp_const g).indicator hA'.nullMeasurableSet)
    ((Lp.memLp (W g)).indicator hA'.nullMeasurableSet) fun F G h ↦ ?_
  all_goals
    have e1 (G : Ω → 𝓗) : (fun ω ↦ ⟪G ω, A.indicator (fun _ ↦ g) ω⟫_ℝ)
        = A.indicator fun ω ↦ ⟪G ω, g⟫_ℝ := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [hω]
    have e2 (F : Ω → ℝ) : (fun ω ↦ F ω * A.indicator (W g) ω)
        = A.indicator fun ω ↦ F ω * W g ω := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [hω]
  · simpa only [e1, e2, integral_indicator hA'] using h1
  · simpa only [e1, e2, integral_indicator hA'] using hs F G h

/-! ### Chain rules -/

/-- **Chain rule** for a `C¹` function of several variables with a bounded derivative:
`D φ(F₁, …, Fₘ) = ∑ₖ ∂ₖφ(F₁, …, Fₘ) DFₖ`. -/
theorem comp_pi [Fintype κ] [DecidableEq κ] {φ : (κ → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) {K : ℝ}
    (hK : ∀ y, ‖fderiv ℝ φ y‖ ≤ K) {F : κ → Ω → ℝ} {G : κ → Ω → 𝓗}
    (h : ∀ k, HasMalliavinDeriv W (F k) (G k)) :
    HasMalliavinDeriv W (fun ω ↦ φ fun k ↦ F k ω)
      fun ω ↦ ∑ k, fderiv ℝ φ (fun k ↦ F k ω) (Pi.single k 1) • G k ω := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  choose Fs Gs hs h1 h2 using fun k ↦ (h k).exists_seq hW
  have hFs (k : κ) (n : ℕ) : MemLp (Fs k n) 2 P := (hs k n).memLp hW ENNReal.ofNat_ne_top
  have hmeas {f : κ → Ω → ℝ} (hf : ∀ k, MemLp (f k) 2 P) :
      AEStronglyMeasurable (fun ω k ↦ f k ω) P :=
    (AEMeasurable.of_eval fun k ↦ (hf k).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  -- along a subsequence all coordinates converge almost surely
  let S (n : ℕ) (ω : Ω) : ℝ := ∑ k, ‖(Fs k n - F k) ω‖
  have hS (k : κ) (n : ℕ) (ω : Ω) : ‖(Fs k n - F k) ω‖ ≤ S n ω :=
    Finset.single_le_sum (f := fun k ↦ ‖(Fs k n - F k) ω‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ k)
  have h3 : Tendsto (fun n ↦ eLpNorm (S n) 2 P) atTop (𝓝 0) := by
    have h4 := tendsto_finsetSum Finset.univ fun k _ ↦ h1 k
    rw [Finset.sum_const_zero] at h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ ↦ bot_le)
      fun n ↦ ?_
    have h5 : S n = ∑ k, fun ω ↦ ‖(Fs k n - F k) ω‖ := by
      ext ω
      simp [S]
    rw [h5]
    exact (eLpNorm_sum_le one_le_two).trans_eq (Finset.sum_congr rfl fun k _ ↦
      eLpNorm_norm _ ((hFs k n).sub (h k).memLp).aestronglyMeasurable)
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (f := S) (g := 0) two_ne_zero
    (by simpa only [sub_zero] using h3)).exists_seq_tendsto_ae
  have hae' : ∀ᵐ ω ∂P, Tendsto (fun n k ↦ Fs k (ns n) ω) atTop (𝓝 fun k ↦ F k ω) := by
    filter_upwards [hae] with ω hω
    exact tendsto_pi_nhds.2 fun k ↦ tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hS k (ns n) ω) hω)
  refine of_tendsto hW (l := atTop) (fun n ↦ of_smooth hW (.comp_pi hφ hK fun k ↦ hs k (ns n)))
    ?_ ?_
  · have h4 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K) (h3.comp hns.tendsto_atTop)
      (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ ↦ bot_le)
      fun n ↦ ?_
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (ae_of_all _ fun ω ↦ ?_) 2
    · exact (hφ.continuous.comp_aestronglyMeasurable (hmeas fun k ↦ hFs k (ns n))).sub
        (hφ.continuous.comp_aestronglyMeasurable (hmeas fun k ↦ (h k).memLp))
    · have h4 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ) (C := K)
        (fun x _ ↦ hφ.differentiable one_ne_zero x) (fun x _ ↦ hK x) convex_univ
        (Set.mem_univ fun k ↦ F k ω) (Set.mem_univ fun k ↦ Fs k (ns n) ω)
      refine h4.trans (mul_le_mul_of_nonneg_left ?_ hK0)
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k ↦
        (hS k (ns n) ω).trans (Real.le_norm_self _)
  · have h4 (k : κ) := tendsto_eLpNorm_smul_sub (ν := P) (p := 2) (K := K)
      (c := fun n ω ↦ fderiv ℝ φ (fun k ↦ Fs k (ns n) ω) (Pi.single k 1))
      (c' := fun ω ↦ fderiv ℝ φ (fun k ↦ F k ω) (Pi.single k 1)) ENNReal.ofNat_ne_top one_le_two
      (fun n ↦ ((hφ.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).comp_aestronglyMeasurable (hmeas fun k ↦ hFs k (ns n)))
      (fun n ↦ ae_of_all _ fun ω ↦ (ContinuousLinearMap.le_of_opNorm_le _ (hK _) _).trans_eq
        (by rw [Pi.norm_single, norm_one, mul_one]))
      (hae'.mono fun ω hω ↦ (((hφ.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).tendsto _).comp hω)
      (fun n ↦ (hs k (ns n)).memLp_deriv hW ENNReal.ofNat_ne_top)
      ((h2 k).comp hns.tendsto_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_finsetSum Finset.univ fun k _ ↦ h4 k) (fun _ ↦ bot_le) fun n ↦ ?_
    refine (eLpNorm_congr_ae (.of_eq ?_)).trans_le (eLpNorm_sum_le one_le_two)
    ext ω
    simp [Finset.sum_apply]

/-- **Chain rule** for a `C¹` function with a bounded derivative: `D φ(F) = φ'(F) DF`. This is a
step towards `HasMalliavinDeriv.comp_lipschitz`, which contains it. -/
private theorem comp {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {K : ℝ} (hK : ∀ x, |deriv φ x| ≤ K)
    (h : HasMalliavinDeriv W F G) :
    HasMalliavinDeriv W (fun ω ↦ φ (F ω)) fun ω ↦ deriv φ (F ω) • G ω := by
  let L : (Unit → ℝ) →L[ℝ] ℝ := .proj (R := ℝ) (φ := fun _ ↦ ℝ) ()
  have h1 (y : Unit → ℝ) : HasFDerivAt (fun y ↦ φ (y ())) (deriv φ (y ()) • L) y :=
    (hφ.differentiable one_ne_zero (y ())).hasDerivAt.comp_hasFDerivAt y L.hasFDerivAt
  have h2 := comp_pi hW (κ := Unit) (φ := fun y ↦ φ (y ())) (hφ.comp L.contDiff) (K := K)
    (fun y ↦ ?_) (F := fun _ ↦ F) (G := fun _ ↦ G) fun _ ↦ h
  · refine h2.congr .rfl (.of_eq (funext fun ω ↦ ?_))
    simp [(h1 _).fderiv, L]
  · rw [(h1 y).fderiv, norm_smul]
    have h3 : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
      rw [one_mul]
      exact norm_le_pi_norm y ()
    have h4 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
    calc _ ≤ K * 1 := mul_le_mul (hK _) h3 (norm_nonneg _) h4
      _ = K := mul_one K

/-- **Chain rule for Lipschitz functions of several variables.** Let `φ` be Lipschitz with constant
`K` for the maximum norm and let `F₁, …, Fₘ` lie in `𝔻^{1,2}`. Then `φ(F₁, …, Fₘ)` lies in
`𝔻^{1,2}`, and its derivative is `∑ₖ cₖ DFₖ` with random coefficients that satisfy `∑ₖ |cₖ| ≤ K`.
The theorem does not identify the `cₖ` with partial derivatives of `φ`. For `m = 1` the derivative
is explicit, see `HasMalliavinDeriv.comp_lipschitz`. -/
theorem exists_comp_pi_lipschitz [Fintype κ] {φ : (κ → ℝ) → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) {F : κ → Ω → ℝ} {G : κ → Ω → 𝓗}
    (h : ∀ k, HasMalliavinDeriv W (F k) (G k)) :
    ∃ c : κ → Ω → ℝ, (∀ k, AEStronglyMeasurable (c k) P) ∧ (∀ᵐ ω ∂P, ∑ k, |c k ω| ≤ K) ∧
      HasMalliavinDeriv W (fun ω ↦ φ fun k ↦ F k ω) fun ω ↦ ∑ k, c k ω • G k ω := by
  classical
  have := hW.isProbabilityMeasure
  choose ψ hψ1 hψL hψ using fun n : ℕ ↦ hφ.exists_contDiff_dist_le (ε := 1 / ((n : ℝ) + 1))
    (by positivity)
  have hK (n : ℕ) (y : κ → ℝ) : ‖fderiv ℝ (ψ n) y‖ ≤ K := norm_fderiv_le_of_lipschitz ℝ (hψL n)
  have hD (n : ℕ) := HasMalliavinDeriv.comp_pi hW (hψ1 n) (hK n) h
  have hFm : AEStronglyMeasurable (fun ω k ↦ F k ω) P :=
    (AEMeasurable.of_eval fun k ↦
      (h k).memLp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  let c (n : ℕ) (k : κ) (ω : Ω) : ℝ := fderiv ℝ (ψ n) (fun k ↦ F k ω) (Pi.single k 1)
  have hcm (n : ℕ) (k : κ) : AEStronglyMeasurable (c n k) P :=
    (((hψ1 n).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).comp_aestronglyMeasurable hFm
  -- a signed sum of the coefficients is a value of the derivative
  have hsign (n : ℕ) (ω : Ω) (e : κ → ℝ) (he : ∀ k, |e k| ≤ 1) : ∑ k, e k * c n k ω ≤ K := by
    have h1 : ∑ k, e k * c n k ω = fderiv ℝ (ψ n) (fun k ↦ F k ω) e := by
      conv_rhs => rw [← Finset.univ_sum_single e, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h2 : (Pi.single k (e k) : κ → ℝ) = e k • Pi.single k 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [h2, map_smul, smul_eq_mul]
    rw [h1]
    refine (Real.le_norm_self _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    refine (mul_le_mul (hK n _) ((pi_norm_le_iff_of_nonneg zero_le_one).2 he) (norm_nonneg _)
      K.2).trans_eq (mul_one _)
  have hcK (n : ℕ) (k : κ) (ω : Ω) : ‖c n k ω‖ ≤ K := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine (mul_le_mul (hK n _) (by simp [Pi.norm_single]) (norm_nonneg _) K.2).trans_eq (mul_one _)
  have hcL (n : ℕ) (k : κ) : MemLp (c n k) 2 P := .of_bound (hcm n k) K (ae_of_all _ (hcK n k))
  -- weak limits of the coefficients
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : ↑U ≤ (atTop : Filter ℕ) := Ultrafilter.of_le _
  have hcN (k : κ) (n : ℕ) : ‖(hcL n k).toLp (c n k)‖ ≤ K := by
    refine (Lp.norm_le_of_ae_bound K.2
      ((hcL n k).coeFn_toLp.mono fun ω hω ↦ hω ▸ hcK n k ω)).trans_eq ?_
    simp [measureUnivNNReal]
  choose c₀ hc₀ using fun k ↦ exists_tendsto_inner_of_norm_le U (hcN k)
  have hlim (k : κ) {g : Ω → ℝ} (hg : MemLp g 2 P) :
      Tendsto (fun n ↦ ∫ ω, c n k ω * g ω ∂P) U (𝓝 (∫ ω, c₀ k ω * g ω ∂P)) := by
    have h1 := (hc₀ k).2 (hg.toLp g)
    have h2 {f : Lp ℝ 2 P} {f' : Ω → ℝ} (hf : f =ᵐ[P] f') :
        ⟪f, hg.toLp g⟫_ℝ = ∫ ω, f' ω * g ω ∂P := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf, hg.coeFn_toLp] with ω e1 e2
      simp only [e1, e2, RCLike.inner_apply, conj_trivial, mul_comm]
    simpa only [h2 (hcL _ k).coeFn_toLp, h2 (EventuallyEq.refl _ (c₀ k))] using h1
  have hprod {a : κ → Ω → ℝ} (ha : ∀ k, MemLp (a k) 2 P) (k : κ) {g : Ω → ℝ} (hg : MemLp g 2 P) :
      Integrable (fun ω ↦ a k ω * g ω) P := (ha k).integrable_mul hg
  -- the bound
  have hbound (e : κ → ℝ) (he : ∀ k, |e k| ≤ 1) : ∀ᵐ ω ∂P, ∑ k, e k * c₀ k ω ≤ K := by
    have hi {a : κ → Ω → ℝ} (ha : ∀ k, MemLp (a k) 2 P) :
        Integrable (fun ω ↦ ∑ k, e k * a k ω) P :=
      integrable_finsetSum _ fun k _ ↦ ((ha k).integrable one_le_two).const_mul _
    have hA {a : κ → Ω → ℝ} (ha : ∀ k, MemLp (a k) 2 P) {A : Set Ω} (hA : MeasurableSet A) :
        ∫ ω in A, ∑ k, e k * a k ω ∂P = ∑ k, e k * ∫ ω, a k ω * A.indicator 1 ω ∂P := by
      rw [integral_finsetSum _ fun k _ ↦
        (((ha k).integrable one_le_two).const_mul (e k)).integrableOn]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, ← integral_indicator hA]
      congr 2 with ω
      by_cases hω : ω ∈ A <;> simp [hω]
    refine ae_le_of_forall_setIntegral_le (hi fun k ↦ Lp.memLp (c₀ k)) (integrable_const _)
      fun A hA' _ ↦ ?_
    rw [hA (fun k ↦ Lp.memLp (c₀ k)) hA']
    have h1 : Tendsto (fun n ↦ ∑ k, e k * ∫ ω, c n k ω * A.indicator 1 ω ∂P) U
        (𝓝 (∑ k, e k * ∫ ω, c₀ k ω * A.indicator 1 ω ∂P)) :=
      tendsto_finsetSum _ fun k _ ↦ (hlim k (g := A.indicator 1)
        ((memLp_const (1 : ℝ)).indicator hA'.nullMeasurableSet)).const_mul (e k)
    refine le_of_tendsto' h1 fun n ↦ ?_
    rw [← hA (hcL n) hA']
    exact setIntegral_mono (hi (hcL n)).integrableOn (integrable_const _).integrableOn
      fun ω ↦ hsign n ω e he
  refine ⟨fun k ↦ c₀ k, fun k ↦ Lp.aestronglyMeasurable (c₀ k), ?_, ?_⟩
  · have h1 : ∀ᵐ ω ∂P, ∀ b : κ → Bool, ∑ k, (if b k then 1 else -1) * c₀ k ω ≤ K :=
      ae_all_iff.2 fun b ↦ hbound _ fun k ↦ by split_ifs <;> simp
    filter_upwards [h1] with ω hω
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (hω fun k ↦ decide (0 ≤ c₀ k ω))
    rcases le_or_gt 0 (c₀ k ω) with h0 | h0
    · simp [h0, abs_of_nonneg h0]
    · simp [h0.not_ge, abs_of_neg h0]
  -- the derivative
  let C : ℝ≥0 := ∑ k, K * (eLpNorm (G k) 2 P).toNNReal
  have hφF : Tendsto (fun n ↦ eLpNorm ((fun ω ↦ ψ n fun k ↦ F k ω) - fun ω ↦ φ fun k ↦ F k ω) 2 P)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) by
        simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun _ ↦ bot_le) fun n ↦ ?_
    refine (eLpNorm_le_of_ae_bound (C := 1 / ((n : ℝ) + 1))
      ((hD n).memLp.aestronglyMeasurable.sub (hφ.continuous.comp_aestronglyMeasurable hFm))
      (ae_of_all _ fun ω ↦ ?_)).trans
      (by simp)
    exact (Real.dist_eq _ _).ge.trans (hψ n _)
  have hbdd (n : ℕ) : eLpNorm (fun ω ↦ ∑ k, c n k ω • G k ω) 2 P ≤ C := by
    have h1 (k : κ) : eLpNorm (fun ω ↦ c n k ω • G k ω) 2 P
        ≤ (K * (eLpNorm (G k) 2 P).toNNReal : ℝ≥0) := by
      rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (h k).memLp_deriv.eLpNorm_ne_top]
      exact eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
        ((hcm n k).smul (h k).memLp_deriv.aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
          rw [Pi.smul_apply', nnNorm_smul]
          exact mul_le_mul_of_nonneg_right (hcK n k ω) (zero_le)) 2
    have h2 : (fun ω ↦ ∑ k, c n k ω • G k ω) = ∑ k, fun ω ↦ c n k ω • G k ω := by
      ext ω
      rw [Finset.sum_apply]
    rw [h2]
    refine (eLpNorm_sum_le one_le_two).trans ?_
    rw [ENNReal.ofNNReal_finsetSum]
    exact Finset.sum_le_sum fun k _ ↦ h1 k
  obtain ⟨G', hG', -, hG'w⟩ := HasMalliavinDeriv.exists_of_eLpNorm_le hW hD hφF hbdd
  refine hG'.congr .rfl ?_
  have hZ {A : Set Ω} (hA : MeasurableSet A) (v : 𝓗) : MemLp (A.indicator fun _ ↦ v) 2 P :=
    (memLp_const v).indicator hA.nullMeasurableSet
  have hin {a : κ → Ω → ℝ} (ha : ∀ k, MemLp (a k) 2 P) {A : Set Ω} (hA : MeasurableSet A)
      (v : 𝓗) : ∫ ω, ⟪∑ k, a k ω • G k ω, A.indicator (fun _ ↦ v) ω⟫_ℝ ∂P
        = ∑ k, ∫ ω, a k ω * A.indicator (fun ω ↦ ⟪G k ω, v⟫_ℝ) ω ∂P := by
    rw [← integral_finsetSum _ fun k _ ↦ hprod ha k
      (((h k).memLp_deriv.inner_const v).indicator hA.nullMeasurableSet)]
    congr 1 with ω
    by_cases hω : ω ∈ A <;> simp [hω, sum_inner, real_inner_smul_left]
  have hset {f : Ω → 𝓗} (hf : Integrable f P) {A : Set Ω} (hA : MeasurableSet A) (v : 𝓗) :
      ⟪∫ ω in A, f ω ∂P, v⟫_ℝ = ∫ ω, ⟪f ω, A.indicator (fun _ ↦ v) ω⟫_ℝ ∂P := by
    rw [real_inner_comm, ← integral_inner (𝕜 := ℝ) hf.integrableOn, ← integral_indicator hA]
    congr 1 with ω
    by_cases hω : ω ∈ A <;> simp [hω, real_inner_comm]
  have hi : Integrable (fun ω ↦ ∑ k, c₀ k ω • G k ω) P :=
    integrable_finsetSum _ fun k _ ↦
      memLp_one_iff_integrable.1 ((Lp.memLp (c₀ k)).smul (h k).memLp_deriv)
  refine (hG'.memLp_deriv.integrable one_le_two).ae_eq_of_forall_setIntegral_eq _ _ hi
    fun A hA _ ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [hset (hG'.memLp_deriv.integrable one_le_two) hA, hset hi hA,
    hin (fun k ↦ Lp.memLp (c₀ k)) hA]
  refine tendsto_nhds_unique ((hG'w _ (hZ hA v)).mono_left hU) ?_
  simp only [c] at hin hlim hcL ⊢
  simp only [hin (hcL _) hA v]
  exact tendsto_finsetSum _ fun k _ ↦
    hlim k (((h k).memLp_deriv.inner_const v).indicator hA.nullMeasurableSet)

/-- The derivative of `∫₀^F ψ(x) dx` is `ψ(F) DF`, for every bounded Borel function `ψ`. -/
theorem intervalIntegral_comp {ψ : ℝ → ℝ} (hψ : Measurable ψ) {K : ℝ} (hK : ∀ x, |ψ x| ≤ K)
    (h : HasMalliavinDeriv W F G) :
    HasMalliavinDeriv W (fun ω ↦ ∫ x in (0 : ℝ)..F ω, ψ x) fun ω ↦ ψ (F ω) • G ω := by
  have := hW.isProbabilityMeasure
  have hFm := h.memLp.aestronglyMeasurable
  obtain ⟨g, hg, hgK, h1, h2⟩ := exists_seq_continuous_tendsto_ae hψ hK (P.map F)
  replace h2 := ae_of_ae_map hFm.aemeasurable h2
  have h3 (n : ℕ) : HasMalliavinDeriv W (fun ω ↦ ∫ x in (0 : ℝ)..F ω, g n x)
      fun ω ↦ g n (F ω) • G ω := by
    have hd : deriv (fun y ↦ ∫ x in (0 : ℝ)..y, g n x) = g n :=
      funext fun y ↦ (hg n).deriv_integral _ 0 y
    have h4 := h.comp hW (φ := fun y ↦ ∫ x in (0 : ℝ)..y, g n x) (K := K)
      (contDiff_one_iff_deriv.2 ⟨fun y ↦ ((hg n).integral_hasStrictDerivAt 0
        y).hasDerivAt.differentiableAt, by rw [hd]; exact hg n⟩) (by rw [hd]; exact hgK n)
    rwa [hd] at h4
  refine of_tendsto hW (l := atTop) h3 ?_ ?_
  · refine tendsto_eLpNorm_sub_of_dominated_convergence ENNReal.ofNat_ne_top
      (fun ω ↦ K * ‖F ω‖) (fun n ↦ (h3 n).memLp.aestronglyMeasurable) (h.memLp.norm.const_mul K)
      (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := F ω)
        (f := g n) (C := K) fun x _ ↦ hgK n x
    · exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K)
        (.of_forall fun n ↦ (hg n).aestronglyMeasurable)
        (.of_forall fun n ↦ ae_of_all _ fun x _ ↦ hgK n x) intervalIntegrable_const
        (h1.mono fun x hx _ ↦ hx)
  · exact tendsto_eLpNorm_smul_sub ENNReal.ofNat_ne_top one_le_two
      (fun n ↦ (hg n).comp_aestronglyMeasurable hFm) (fun n ↦ ae_of_all _ fun ω ↦ hgK n (F ω)) h2
      (fun _ ↦ h.memLp_deriv) (by simp)

/-- **Chain rule for Lipschitz functions**: if `φ` is Lipschitz, then `φ(F)` lies in `𝔻^{1,2}` with
`F`, and `D φ(F) = φ'(F) DF`. The derivative `φ'` exists off a Lebesgue null set `N`, and `DF`
vanishes almost surely where `F ∈ N` (`HasMalliavinDeriv.ae_eq_zero_of_mem_null`), so the values of
`φ'` on `N` do not matter. -/
theorem comp_lipschitz {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (h : HasMalliavinDeriv W F G) :
    HasMalliavinDeriv W (fun ω ↦ φ (F ω)) fun ω ↦ deriv φ (F ω) • G ω := by
  refine ((const hW (φ 0)).add (h.intervalIntegral_comp hW (measurable_deriv φ) (K := K)
    fun _ ↦ norm_deriv_le_of_lipschitz hφ)).congr (.of_eq ?_) (.of_eq ?_)
  · ext ω
    rw [Pi.add_apply, (hφ.lipschitzOnWith (s := Set.uIcc 0
      (F ω))).absolutelyContinuousOnInterval.integral_deriv_eq_sub]
    ring
  · ext ω
    simp

/-- **Locality**: `DF = 0` almost surely on the event that `F` lies in a given Lebesgue null set. -/
theorem ae_eq_zero_of_mem_null (h : HasMalliavinDeriv W F G) {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ ω ∂P, F ω ∈ N → G ω = 0 := by
  let N' := toMeasurable volume N
  have hN' : volume N' = 0 := (measure_toMeasurable N).trans hN
  have h1 := h.intervalIntegral_comp hW (ψ := N'.indicator fun _ ↦ 1) (K := 1)
    (measurable_const.indicator (measurableSet_toMeasurable _ _)) fun x ↦ by
      by_cases hx : x ∈ N' <;> simp [hx]
  have h2 (y : ℝ) : ∫ x in (0 : ℝ)..y, N'.indicator (fun _ ↦ (1 : ℝ)) x = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)), intervalIntegral.integral_zero]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN'] with x hx _
    exact Set.indicator_of_notMem hx _
  simp only [h2] at h1
  filter_upwards [h1.unique (const hW 0)] with ω hω hF
  have h3 : N'.indicator (fun _ ↦ (1 : ℝ)) (F ω) = 1 :=
    Set.indicator_of_mem (subset_toMeasurable volume N hF) _
  rwa [h3, one_smul] at hω

/-- **Absolute continuity of the law**: if `F` lies in `𝔻^{1,2}` and `DF ≠ 0` almost surely, then
the law of `F` has a density with respect to Lebesgue measure. -/
theorem map_absolutelyContinuous (h : HasMalliavinDeriv W F G) (hG : ∀ᵐ ω ∂P, G ω ≠ 0) :
    P.map F ≪ volume := by
  refine .mk fun N hNm hN ↦ ?_
  rw [Measure.map_apply_of_aemeasurable h.memLp.aestronglyMeasurable.aemeasurable hNm]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h.ae_eq_zero_of_mem_null hW hN, hG] with ω h1 h2 h3
  exact h2 (h1 h3)

/-- The derivative of the payoff of a call: `D (F - a)⁺ = 1_{F > a} DF`. -/
theorem posPart_sub (h : HasMalliavinDeriv W F G) (a : ℝ) :
    HasMalliavinDeriv W (fun ω ↦ max (F ω - a) 0) ({ω | a < F ω}.indicator G) := by
  have hφ : LipschitzWith 1 fun x : ℝ ↦ max (x - a) 0 :=
    (LipschitzWith.of_le_add fun x y ↦ by
      rw [← sub_le_iff_le_add']; linarith [Real.dist_eq x y, le_abs_self (x - y)]).max_const 0
  refine (h.comp_lipschitz hW hφ).congr .rfl ?_
  filter_upwards [h.ae_eq_zero_of_mem_null hW (N := {a}) Real.volume_singleton]
    with ω hω
  rcases lt_trichotomy (F ω) a with h1 | h1 | h1
  · have h2 : deriv (fun x : ℝ ↦ max (x - a) 0) (F ω) = 0 := by
      have : (fun x : ℝ ↦ max (x - a) 0) =ᶠ[𝓝 (F ω)] fun _ ↦ 0 := by
        filter_upwards [gt_mem_nhds h1] with x hx
        exact max_eq_right (by linarith)
      rw [this.deriv_eq, deriv_const]
    rw [h2, zero_smul, Set.indicator_of_notMem (by simpa using h1.le)]
  · rw [hω h1, smul_zero, Set.indicator_of_notMem (by simp [h1])]
  · have h2 : deriv (fun x : ℝ ↦ max (x - a) 0) (F ω) = 1 := by
      have : (fun x : ℝ ↦ max (x - a) 0) =ᶠ[𝓝 (F ω)] fun x ↦ x - a := by
        filter_upwards [lt_mem_nhds h1] with x hx
        exact max_eq_left (by linarith)
      rw [this.deriv_eq, deriv_sub_const, deriv_id'']
    rw [h2, one_smul, Set.indicator_of_mem h1]

/-- **The weight of a call**: `E[1_{F > a} ⟪DF, g⟫] = E[(F - a)⁺ W g]`. The left side contains the
derivative of the payoff `(F - a)⁺`, the right side only the payoff and the weight `W g`. -/
theorem setIntegral_inner_eq_integral_posPart_mul (h : HasMalliavinDeriv W F G) (a : ℝ)
    (g : 𝓗) :
    ∫ ω in {ω | a < F ω}, ⟪G ω, g⟫_ℝ ∂P = ∫ ω, max (F ω - a) 0 * W g ω ∂P := by
  rw [← (h.posPart_sub hW a).integral_inner_eq hW g,
    ← integral_indicator₀ (nullMeasurableSet_lt aemeasurable_const
      h.memLp.aestronglyMeasurable.aemeasurable)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : a < F ω <;> simp [hω]

end HasMalliavinDeriv

/-- **`𝔻^{1,2}` is dense** in the square-integrable variables that are measurable for the σ-algebra
of `W`, and it contains only such variables. -/
theorem topologicalClosure_domain_malliavinDeriv [CompleteSpace 𝓗] (hW : IsIsonormal W) :
    (malliavinDeriv W).domain.topologicalClosure = lpMeas ℝ ℝ (isonormalSigma W) 2 P := by
  have : Fact (isonormalSigma W ≤ mΩ) := ⟨isonormalSigma_le W⟩
  have hle : (malliavinDeriv W).domain.topologicalClosure ≤ lpMeas ℝ ℝ (isonormalSigma W) 2 P := by
    refine Submodule.topologicalClosure_minimal _ (fun F hF ↦ ?_)
      (isClosed_aestronglyMeasurable (isonormalSigma_le W))
    obtain ⟨G, hG⟩ := mem_domain_malliavinDeriv_iff.1 hF
    exact mem_lpMeas_iff_aestronglyMeasurable.2 (hG.aestronglyMeasurable_of_forall hW
      (isonormalSigma_le W) fun h ↦
        (measurable_isonormalSigma W h).stronglyMeasurable.aestronglyMeasurable).1
  have : (malliavinDeriv W).domain.topologicalClosure.HasOrthogonalProjection :=
    have := (Submodule.isClosed_topologicalClosure
      (malliavinDeriv W).domain).completeSpace_coe
    inferInstance
  refine Eq.trans ?_ (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle)
  refine (sup_eq_left.2 fun f hf ↦ ?_).symm
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hf
  suffices f = 0 by rw [this]; exact Submodule.zero_mem _
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine hW.ae_eq_zero_of_integral_exp_smul (Lp.memLp f)
    (mem_lpMeas_iff_aestronglyMeasurable.1 h2) fun g ↦ ?_
  have h3 := hasMalliavinDeriv_exp hW g
  have h4 : ⟪h3.memLp.toLp _, f⟫_ℝ = 0 := h1 _ (subset_closure
    (LinearPMap.mem_domain_iff.2 ⟨_, h3.2.2⟩))
  rw [L2.inner_def] at h4
  rw [← h4]
  refine integral_congr_ae (h3.memLp.coeFn_toLp.mono fun ω hω ↦ ?_)
  simp only [hω, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]

end MathFinLib
