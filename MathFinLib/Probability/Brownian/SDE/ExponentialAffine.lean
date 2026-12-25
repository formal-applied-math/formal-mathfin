/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Granville Gu
-/
module

public import MathFinLib.Probability.Brownian.SDE.FeynmanKac
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Exponential-affine transforms

A state `X` is an affine process when its drift and its covariance are affine functions of the
state. For such a process the discounted transforms are exponentials of affine functions,

`E[e^{-∫₀ᵀ ρ ds} e^{φ(T) + ∑ᵢ ψᵢ(T) Xⁱ_T} | ℱ_t] = e^{-∫₀ᵗ ρ ds} e^{φ(t) + ∑ᵢ ψᵢ(t) Xⁱ_t}`,

where `φ` and `ψ` solve a system of ordinary differential equations, the Riccati equations of the
model. This file proves the step that is the same for all of them: if

`φ' + ∑ᵢ ψᵢ' Xⁱ + ∑ᵢ ψᵢ aⁱ + ½ ∑ᵢₖ ψᵢ ψₖ ∑ⱼ σⁱʲ σᵏʲ = ρ`

along the path of `dXⁱ = aⁱ dt + ∑ⱼ σⁱʲ dBʲ`, then the formula holds, as soon as the discounted
transform is dominated by an integrable variable. It is the Feynman–Kac formula for the function
`e^{φ(t) + ∑ᵢ ψᵢ(t) xᵢ}`. When the drift, the covariance and the rate are affine in `X`, the
equation is an identity between affine functions of the state, and its coefficients are the Riccati
equations.

The functions `φ` and `ψ` may be complex, which gives characteristic functions, and they are
functions of calendar time, so the coefficients of the model may depend on time.

## Main definitions

* `affineExp φ ψ`: the function `(t, x) ↦ e^{φ(t) + ∑ᵢ ψᵢ(t) xᵢ}`.

## Main results

* `hasC12On_affineExp`: its real and imaginary parts are of class `C^{1,2}`.
* `HasItoDifferential.exp_affine`: the differential of `e^{φ(t) + ∑ᵢ ψᵢ(t) Xⁱ_t}`, for real `φ` and
  `ψ`.
* `HasItoDifferential.exists_isLocalMartingale_affineExp`: with the Riccati equations the discounted
  exponential is a local martingale, whatever its size.
* `HasItoDifferential.condExp_affineExp`: the conditional transform, for complex `φ` and `ψ`.
* `HasItoDifferential.condExp_exp_affine`: the same for real `φ` and `ψ`.

## References

* [D. Duffie and R. Kan, *A yield-factor model of interest rates*][DuffieKan1996]
* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]

## Tags

affine process, exponential-affine transform, Riccati equation, characteristic function, bond price,
affine term structure, MSC 60J60, MSC 91G20, MSC 91G30
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.CommonIto (itoDriftND)
open MathFinLib.FilteredIto.CommonPredictable (timeMeasureT)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal

namespace MathFinLib

variable {ι J : Type*} [Fintype ι] {φ φ' : ℝ → ℂ} {ψ ψ' : ι → ℝ → ℂ} {I : Set ℝ}

/-- The exponential of an affine function of the state, with coefficients that depend on time:
`(t, x) ↦ e^{φ(t) + ∑ᵢ ψᵢ(t) xᵢ}`. -/
def affineExp (φ : ℝ → ℂ) (ψ : ι → ℝ → ℂ) (p : ℝ × (ι → ℝ)) : ℂ :=
  Complex.exp (φ p.1 + ∑ i, ψ i p.1 * p.2 i)

/-- At a fixed time the exponential is a continuous function of the state. -/
theorem continuous_affineExp (t : ℝ) : Continuous fun x : ι → ℝ ↦ affineExp φ ψ (t, x) := by
  simp only [affineExp]
  fun_prop

/-! ### The derivatives -/

private lemma affineExp_add_single [DecidableEq ι] (p : ℝ × (ι → ℝ)) (k : ι) (s : ℝ) :
    affineExp φ ψ (p + s • (0, Pi.single k 1))
      = Complex.exp (φ p.1 + ∑ i, ψ i p.1 * p.2 i + s * ψ k p.1) := by
  have h : ∑ i, ψ i p.1 * ((s * (Pi.single k 1 : ι → ℝ) i : ℝ) : ℂ) = s * ψ k p.1 := by
    rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi])
      fun h ↦ (h (Finset.mem_univ k)).elim, Pi.single_eq_same, mul_one, mul_comm]
  simp only [affineExp, Prod.fst_add, Prod.smul_fst, add_zero, Prod.snd_add, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, Complex.ofReal_add, mul_add,
    Finset.sum_add_distrib, h, add_assoc]

/-- **The exponential of an affine function is of class `C^{1,2}`** on the times where its
coefficients are continuously differentiable. The statement is for a real linear functional of it,
such as the real or the imaginary part. -/
theorem hasC12On_affineExp [DecidableEq ι] (ℓ : ℂ →L[ℝ] ℝ)
    (hφ : ∀ t ∈ I, HasDerivAt φ (φ' t) t) (hψ : ∀ i, ∀ t ∈ I, HasDerivAt (ψ i) (ψ' i t) t)
    (hφ' : ContinuousOn φ' I) (hψ' : ∀ i, ContinuousOn (ψ' i) I) :
    HasC12On (fun p ↦ ℓ (affineExp φ ψ p))
      (fun p ↦ ℓ (affineExp φ ψ p * (φ' p.1 + ∑ i, ψ' i p.1 * p.2 i)))
      (fun i p ↦ ℓ (affineExp φ ψ p * ψ i p.1))
      (fun i k p ↦ ℓ (affineExp φ ψ p * ψ k p.1 * ψ i p.1)) (Prod.fst ⁻¹' I) := by
  have hc {g : ℝ → ℂ} (hg : ContinuousOn g I) :
      ContinuousOn (fun p : ℝ × (ι → ℝ) ↦ g p.1) (Prod.fst ⁻¹' I) :=
    hg.comp continuous_fst.continuousOn fun _ h ↦ h
  have hsum {g : ι → ℝ → ℂ} (hg : ∀ i, ContinuousOn (g i) I) :
      ContinuousOn (fun p : ℝ × (ι → ℝ) ↦ ∑ i, g i p.1 * p.2 i) (Prod.fst ⁻¹' I) :=
    continuousOn_finsetSum _ fun i _ ↦ (hc (hg i)).mul
      (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd)).continuousOn
  have hψc (i : ι) : ContinuousOn (fun p : ℝ × (ι → ℝ) ↦ ψ i p.1) (Prod.fst ⁻¹' I) :=
    hc fun t ht ↦ (hψ i t ht).continuousAt.continuousWithinAt
  have hE : ContinuousOn (affineExp φ ψ) (Prod.fst ⁻¹' I) :=
    Complex.continuous_exp.comp_continuousOn
      ((hc fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt).add
        (hsum fun i t ht ↦ (hψ i t ht).continuousAt.continuousWithinAt))
  have hexp (z w c : ℂ) :
      HasDerivAt (fun s : ℝ ↦ Complex.exp (z + s * w) * c) (Complex.exp z * w * c) 0 := by
    simpa using
      ((((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const w).const_add z).cexp.mul_const c).comp_ofReal
  refine ⟨fun p hp ↦ ?_, fun i p _ ↦ ?_, fun i k p _ ↦ ?_, ℓ.continuous.comp_continuousOn hE,
    ℓ.continuous.comp_continuousOn (hE.mul ((hc hφ').add (hsum hψ'))),
    fun i ↦ ℓ.continuous.comp_continuousOn (hE.mul (hψc i)),
    fun i k ↦ ℓ.continuous.comp_continuousOn ((hE.mul (hψc k)).mul (hψc i))⟩
  · have hpI : p.1 ∈ I := mem_preimage.1 (interior_subset hp)
    have h1 : HasDerivAt (fun s : ℝ ↦ φ (p.1 + s) + ∑ i, ψ i (p.1 + s) * p.2 i)
        (φ' p.1 + ∑ i, ψ' i p.1 * p.2 i) 0 :=
      (HasDerivAt.comp_const_add p.1 0 (by rw [add_zero]; exact hφ _ hpI)).add
        (HasDerivAt.fun_sum fun i _ ↦ (HasDerivAt.comp_const_add p.1 0
          (by rw [add_zero]; exact hψ i _ hpI)).mul_const _)
    have h2 := ℓ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1.cexp
    rw [add_zero] at h2
    refine h2.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
    simp [affineExp]
  · refine (ℓ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hexp _ _ 1)).congr_deriv
      (by rw [mul_one]; rfl) |>.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
    simp only [affineExp_add_single, Function.comp, mul_one]
  · refine (ℓ.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hexp _ _ (ψ i p.1))).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
    simp only [affineExp_add_single, Function.comp, Prod.fst_add, Prod.smul_fst, smul_zero,
      add_zero]

/-- The drift that Itô's formula gives to the exponential of an affine function. -/
private lemma itoDriftND_affineExp [Fintype J] (ℓ : ℂ →L[ℝ] ℝ) (p : ℝ × (ι → ℝ)) (a : ι → ℝ)
    (b : ι → J → ℝ) :
    itoDriftND (fun p ↦ ℓ (affineExp φ ψ p * (φ' p.1 + ∑ i, ψ' i p.1 * p.2 i)))
      (fun i p ↦ ℓ (affineExp φ ψ p * ψ i p.1))
      (fun i k p ↦ ℓ (affineExp φ ψ p * ψ k p.1 * ψ i p.1)) p a b
    = ℓ (affineExp φ ψ p * (φ' p.1 + ∑ i, ψ' i p.1 * p.2 i + ∑ i, ψ i p.1 * a i
        + 1 / 2 * ∑ i, ∑ k, ψ i p.1 * ψ k p.1 * ((∑ j, b i j * b k j : ℝ) : ℂ))) := by
  have hr (z : ℂ) (r : ℝ) : ℓ z * r = ℓ (z * r) := by
    rw [mul_comm z, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
  rw [itoDriftND, mul_comm (1 / 2 : ℝ)]
  simp only [hr, ← map_sum, ← map_add]
  congr 1
  have h1 : ∑ i, affineExp φ ψ p * ψ i p.1 * a i = affineExp φ ψ p * ∑ i, ψ i p.1 * a i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
  have h2 : ∑ i, ∑ k, affineExp φ ψ p * ψ k p.1 * ψ i p.1 * ((∑ j, b i j * b k j : ℝ) : ℂ)
      = affineExp φ ψ p
        * ∑ i, ∑ k, ψ i p.1 * ψ k p.1 * ((∑ j, b i j * b k j : ℝ) : ℂ) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- A function with a continuous derivative on `[0, T]` agrees there with a function whose
derivative exists and is continuous on the whole line. -/
private lemma exists_hasDerivAt_eqOn {T : ℝ} (hT : 0 ≤ T) {g g' : ℝ → ℂ}
    (hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (g' t) (Icc 0 T) t) (hg' : ContinuousOn g' (Icc 0 T)) :
    ∃ G G' : ℝ → ℂ, (∀ t, HasDerivAt G (G' t) t) ∧ Continuous G' ∧ EqOn G g (Icc 0 T) ∧
      EqOn G' g' (Icc 0 T) := by
  let G' : ℝ → ℂ := IccExtend hT ((Icc 0 T).restrict g')
  have hc : Continuous G' := (continuousOn_iff_continuous_restrict.1 hg').Icc_extend'
  have he : EqOn G' g' (Icc 0 T) := fun t ht ↦ IccExtend_of_mem hT _ ht
  refine ⟨fun t ↦ g 0 + ∫ s in (0 : ℝ)..t, G' s, G', fun t ↦
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _, hc, fun t ht ↦ ?_, he⟩
  have h : ∫ s in (0 : ℝ)..t, G' s = g t - g 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (fun s hs ↦ (hg s ⟨hs.1, hs.2.trans ht.2⟩).continuousWithinAt.mono
        (Icc_subset_Icc_right ht.2)) (fun s hs ↦ ?_) (hc.intervalIntegrable _ _)
    rw [he ⟨hs.1.le, hs.2.le.trans ht.2⟩]
    exact (hg s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
  simp only [h, add_sub_cancel]

/-! ### The differential and the conditional transform -/

namespace HasItoDifferential

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {X a : ι → ℝ≥0 → Ω → ℝ} {σ : ι → J → ℝ≥0 → Ω → ℝ} {ρ : ℝ≥0 → Ω → ℝ}

/-- **The differential of the exponential of an affine function of the state.** Let
`dXⁱ = aⁱ dt + ∑ⱼ σⁱʲ dBʲ` on `[0, T]`, and let `φ` and `ψ` be continuously differentiable on an
open set that contains `[0, T]`. Then `E = e^{φ(t) + ∑ᵢ ψᵢ(t) Xⁱ_t}` has the differential
`dE = E (φ' + ∑ᵢ ψᵢ' Xⁱ + ∑ᵢ ψᵢ aⁱ + ½ ∑ᵢₖ ψᵢ ψₖ ∑ⱼ σⁱʲ σᵏʲ) dt + ∑ⱼ E ∑ᵢ ψᵢ σⁱʲ dBʲ`. -/
theorem exp_affine {φ φ' : ℝ → ℝ} {ψ ψ' : ι → ℝ → ℝ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hX : ∀ i, HasItoDifferential hB T (X i) (a i) (σ i))
    (hI : IsOpen I) (hTI : Icc 0 (T : ℝ) ⊆ I)
    (hφ : ∀ t ∈ I, HasDerivAt φ (φ' t) t) (hψ : ∀ i, ∀ t ∈ I, HasDerivAt (ψ i) (ψ' i t) t)
    (hφ' : ContinuousOn φ' I) (hψ' : ∀ i, ContinuousOn (ψ' i) I) :
    HasItoDifferential hB T (fun t ω ↦ Real.exp (φ t + ∑ i, ψ i t * X i t ω))
      (fun s ω ↦ Real.exp (φ s + ∑ i, ψ i s * X i s ω)
        * (φ' s + ∑ i, ψ' i s * X i s ω + ∑ i, ψ i s * a i s ω
          + 1 / 2 * ∑ i, ∑ k, ψ i s * ψ k s * ∑ j, σ i j s ω * σ k j s ω))
      fun j s ω ↦ Real.exp (φ s + ∑ i, ψ i s * X i s ω) * ∑ i, ψ i s * σ i j s ω := by
  classical
  have hE (s : ℝ) (x : ι → ℝ) : affineExp (fun t ↦ (φ t : ℂ)) (fun i t ↦ (ψ i t : ℂ)) (s, x)
      = ((Real.exp (φ s + ∑ i, ψ i s * x i) : ℝ) : ℂ) := by
    simp only [affineExp, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_add,
      Complex.ofReal_sum]
  have h := comp_time_of_isOpen hBc h0 hX (hI.preimage continuous_fst)
    (hasC12On_affineExp Complex.reCLM (φ := fun t ↦ (φ t : ℂ)) (φ' := fun t ↦ (φ' t : ℂ))
      (ψ := fun i t ↦ (ψ i t : ℂ)) (ψ' := fun i t ↦ (ψ' i t : ℂ))
      (fun t ht ↦ (hφ t ht).ofReal_comp) (fun i t ht ↦ (hψ i t ht).ofReal_comp)
      (Complex.continuous_ofReal.comp_continuousOn hφ')
      fun i ↦ Complex.continuous_ofReal.comp_continuousOn (hψ' i))
    (ae_of_all _ fun _ t ht ↦ hTI ⟨t.2, NNReal.coe_le_coe.2 ht⟩)
  refine h.congr (ae_of_all _ fun ω t _ ↦ ?_) (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
    fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_
  · simp only [hE, Complex.reCLM_apply, Complex.ofReal_re]
  · refine (itoDriftND_affineExp (φ := fun t ↦ (φ t : ℂ)) (φ' := fun t ↦ (φ' t : ℂ))
      (ψ := fun i t ↦ (ψ i t : ℂ)) (ψ' := fun i t ↦ (ψ' i t : ℂ)) Complex.reCLM _ _ _).trans ?_
    simp only [hE, Complex.reCLM_apply]
    refine (congrArg Complex.re ?_).trans (Complex.ofReal_re _)
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hE, Complex.reCLM_apply, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring

/-- **The discounted exponential of an affine function is a local martingale.** Let
`dXⁱ = aⁱ dt + ∑ⱼ σⁱʲ dBʲ` on `[0, T]`, let `ρ` be predictable and integrable in time, and let `φ`
and `ψ` be continuously differentiable on `[0, T]`, with
`φ' + ∑ᵢ ψᵢ' Xⁱ + ∑ᵢ ψᵢ aⁱ + ½ ∑ᵢₖ ψᵢ ψₖ ∑ⱼ σⁱʲ σᵏʲ = ρ` along the path. On a filtration that
contains the null sets at time zero, a real linear functional `ℓ` of
`e^{-∫₀ᵗ ρ ds} e^{φ(t) + ∑ᵢ ψᵢ(t) Xⁱ_t}`, such as its real or its imaginary part, moves on `[0, T]`
by a continuous local martingale that starts at zero. Nothing is asked of the size of the
exponential. -/
theorem exists_isLocalMartingale_affineExp (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hX : ∀ i, HasItoDifferential hB T (X i) (a i) (σ i))
    (hρ : PredictableMemLp ℱ μ T 1 ρ)
    (hφ : ∀ t ∈ Icc 0 (T : ℝ), HasDerivWithinAt φ (φ' t) (Icc 0 T) t)
    (hψ : ∀ i, ∀ t ∈ Icc 0 (T : ℝ), HasDerivWithinAt (ψ i) (ψ' i t) (Icc 0 T) t)
    (hφ' : ContinuousOn φ' (Icc 0 T)) (hψ' : ∀ i, ContinuousOn (ψ' i) (Icc 0 T))
    (heq : ∀ᵐ ω ∂μ, ∀ᵐ (s : ℝ≥0) ∂timeMeasureT T,
      φ' s + ∑ i, ψ' i s * X i s ω + ∑ i, ψ i s * a i s ω
        + 1 / 2 * ∑ i, ∑ k, ψ i s * ψ k s * ((∑ j, σ i j s ω * σ k j s ω : ℝ) : ℂ) = ρ s ω)
    (ℓ : ℂ →L[ℝ] ℝ) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M ℱ μ ∧ StronglyAdapted ℱ M ∧
      (∀ ω, Continuous fun t ↦ M t ω) ∧ (∀ ω, M 0 ω = 0) ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ T,
        Real.exp (-driftPath ρ t ω) * ℓ (affineExp φ ψ (t, fun i ↦ X i t ω))
          = ℓ (affineExp φ ψ (0, fun i ↦ X i 0 ω)) + M t ω := by
  classical
  obtain ⟨Φ, Φ', hΦ, hΦ', eΦ, eΦ'⟩ := exists_hasDerivAt_eqOn T.coe_nonneg hφ hφ'
  choose Ψ Ψ' hΨ hΨ' eΨ eΨ' using fun i ↦ exists_hasDerivAt_eqOn T.coe_nonneg (hψ i) (hψ' i)
  have hE {t : ℝ} (ht : t ∈ Icc 0 (T : ℝ)) (x : ι → ℝ) :
      affineExp Φ Ψ (t, x) = affineExp φ ψ (t, x) := by
    simp only [affineExp, eΦ ht, fun i ↦ eΨ i ht]
  have hU : HasC12On (fun p ↦ ℓ (affineExp Φ Ψ p))
      (fun p ↦ ℓ (affineExp Φ Ψ p * (Φ' p.1 + ∑ i, Ψ' i p.1 * p.2 i)))
      (fun i p ↦ ℓ (affineExp Φ Ψ p * Ψ i p.1))
      (fun i k p ↦ ℓ (affineExp Φ Ψ p * Ψ k p.1 * Ψ i p.1)) (Prod.fst ⁻¹' univ) :=
    hasC12On_affineExp ℓ (fun t _ ↦ hΦ t) (fun i t _ ↦ hΨ i t) hΦ'.continuousOn
      fun i ↦ (hΨ' i).continuousOn
  obtain ⟨M, hM, hMa, hMc, hM0, h⟩ := exists_isLocalMartingale_discounted hBc h0 hX hρ
    (isOpen_univ.preimage continuous_fst) hU (ae_of_all _ fun _ _ _ ↦ mem_univ _) (by
      filter_upwards [heq] with ω h1
      filter_upwards [h1, ae_restrict_mem measurableSet_Ioc] with s h2 hs
      have hsT : (s : ℝ) ∈ Icc 0 (T : ℝ) := ⟨s.2, NNReal.coe_le_coe.2 hs.2⟩
      rw [itoDriftND_affineExp]
      simp only [eΦ' hsT, fun i ↦ eΨ' i hsT, fun i ↦ eΨ i hsT, h2]
      rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul])
  refine ⟨M, hM, hMa, hMc, hM0, h.mono fun ω h1 t ht ↦ ?_⟩
  rw [← hE ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩, ← hE ⟨le_rfl, T.coe_nonneg⟩]
  exact h1 t ht

/-- **The exponential-affine transform.** Let `dXⁱ = aⁱ dt + ∑ⱼ σⁱʲ dBʲ` on `[0, T]`, let `Xⁱ_t` be
known at time `t`, let the rate
`ρ` be predictable and almost surely integrable in time, and let `φ` and `ψ` be continuously
differentiable at the times before `T` and continuous at `T`, with
`φ' + ∑ᵢ ψᵢ' Xⁱ + ∑ᵢ ψᵢ aⁱ + ½ ∑ᵢₖ ψᵢ ψₖ ∑ⱼ σⁱʲ σᵏʲ = ρ` along the path. If the discounted
exponential `e^{-∫₀ᵗ ρ ds} e^{φ(t) + ∑ᵢ ψᵢ(t) Xⁱ_t}` is dominated by an integrable variable, its
conditional expectation given `ℱ_t` of the value at `T` is the value at `t`. -/
theorem condExp_affineExp (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hX : ∀ i, HasItoDifferential hB T (X i) (a i) (σ i))
    (hXm : ∀ i, ∀ t ≤ T, StronglyMeasurable[ℱ t] (X i t)) (hρ : IsStronglyPredictable ℱ ρ)
    (hρi : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ ρ s ω) (Ioc 0 T) timeMeasure)
    (hI : IsOpen I) (hTI : Ico 0 (T : ℝ) ⊆ I)
    (hφ : ∀ t ∈ I, HasDerivAt φ (φ' t) t) (hψ : ∀ i, ∀ t ∈ I, HasDerivAt (ψ i) (ψ' i t) t)
    (hφ' : ContinuousOn φ' I) (hψ' : ∀ i, ContinuousOn (ψ' i) I)
    (hφT : ContinuousWithinAt φ (Iio T) T) (hψT : ∀ i, ContinuousWithinAt (ψ i) (Iio T) T)
    (heq : ∀ᵐ ω ∂μ, ∀ᵐ (s : ℝ≥0) ∂timeMeasureT T, s < T →
      φ' s + ∑ i, ψ' i s * X i s ω + ∑ i, ψ i s * a i s ω
        + 1 / 2 * ∑ i, ∑ k, ψ i s * ψ k s * ((∑ j, σ i j s ω * σ k j s ω : ℝ) : ℂ) = ρ s ω)
    {G : Ω → ℝ} (hG : Integrable G μ)
    (hVG : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      ‖(Real.exp (-driftPath ρ t ω) : ℂ) * affineExp φ ψ (t, fun i ↦ X i t ω)‖ ≤ G ω)
    {t : ℝ≥0} (ht : t ≤ T) :
    μ[fun ω ↦ (Real.exp (-driftPath ρ T ω) : ℂ) * affineExp φ ψ (T, fun i ↦ X i T ω) | ℱ t]
      =ᵐ[μ] fun ω ↦ (Real.exp (-driftPath ρ t ω) : ℂ) * affineExp φ ψ (t, fun i ↦ X i t ω) := by
  classical
  let F (s : ℝ≥0) (ω : Ω) : ℂ :=
    (Real.exp (-driftPath ρ s ω) : ℂ) * affineExp φ ψ (s, fun i ↦ X i s ω)
  have hℓ (ℓ : ℂ →L[ℝ] ℝ) (r : ℝ) (z : ℂ) : ℓ (r * z) = r * ℓ z := by
    rw [← Complex.real_smul, map_smul, smul_eq_mul]
  have hXv (s : ℝ≥0) (hs : s ≤ T) : Measurable[ℱ s] fun ω i ↦ X i s ω := by
    let : MeasurableSpace Ω := ℱ s
    exact Measurable.of_eval fun i ↦ (hXm i s hs).measurable
  have hEm (s : ℝ≥0) (hs : s ≤ T) :
      StronglyMeasurable[ℱ s] fun ω ↦ affineExp φ ψ (s, fun i ↦ X i s ω) :=
    (continuous_affineExp (s : ℝ)).comp_stronglyMeasurable (hXv s hs).stronglyMeasurable
  have hRa : StronglyAdapted ℱ (driftPath ρ) :=
    AdaptedDrift.stronglyAdapted_driftPath_of_isStronglyProgressive hρ.isStronglyProgressive
  have hFi : Integrable (F T) μ :=
    hG.mono' (((Complex.continuous_ofReal.comp Real.continuous_exp).comp_stronglyMeasurable
      (hRa T).neg).mul (hEm T le_rfl) |>.mono (ℱ.le T)).aestronglyMeasurable
        (hVG.mono fun ω h ↦ h T le_rfl)
  -- the paths of the state are continuous on `[0, T]`, almost surely
  have hXT : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun s ↦ X i s ω) (𝓝[<] T) (𝓝 (X i T ω)) := by
    refine ae_all_iff.2 fun i ↦ ?_
    obtain ⟨Z, -, hZc, hZ⟩ := ((hX i).nullAugmentation hBc).exists_version hBc le_sup_right
    filter_upwards [hZ] with ω h
    rw [← h T le_rfl]
    exact (((hZc ω).tendsto T).mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun s (hs : s < T) ↦ h s hs.le)
  have hcoe : Tendsto (fun s : ℝ≥0 ↦ (s : ℝ)) (𝓝[<] T) (𝓝[<] (T : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(NNReal.continuous_coe.tendsto T).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hs ↦ NNReal.coe_lt_coe.2 hs⟩
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun s : ℝ≥0 ↦ affineExp φ ψ (s, fun i ↦ X i s ω)) (𝓝[<] T)
      (𝓝 (affineExp φ ψ (T, fun i ↦ X i T ω))) := by
    filter_upwards [hXT] with ω h
    exact (Complex.continuous_exp.tendsto _).comp ((hφT.tendsto.comp hcoe).add
      (tendsto_finsetSum _ fun i _ ↦ ((hψT i).tendsto.comp hcoe).mul
        ((Complex.continuous_ofReal.tendsto _).comp (h i))))
  -- the real and the imaginary part solve the pricing equation
  have key (ℓ : ℂ →L[ℝ] ℝ) : μ[ℓ ∘ F T | ℱ t] =ᵐ[μ] ℓ ∘ F t := by
    have h := condExp_discounted_eq hBc hX hρ hρi (hI.preimage continuous_fst)
      (hasC12On_affineExp ℓ hφ hψ hφ' hψ')
      (ae_of_all _ fun _ s hs ↦ hTI ⟨s.2, NNReal.coe_lt_coe.2 hs⟩) (by
        filter_upwards [heq] with ω h1
        filter_upwards [h1] with s h2 hs
        rw [itoDriftND_affineExp]
        simp only [h2 hs]
        rw [mul_comm, hℓ])
      (hlim.mono fun ω h ↦ (ℓ.continuous.tendsto _).comp h)
      (fun s hs ↦ ℓ.continuous.comp_stronglyMeasurable (hEm s hs)) (hG.const_mul ‖ℓ‖)
      (hVG.mono fun ω h s hs ↦ by
        rw [← hℓ, ← Real.norm_eq_abs]
        exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h s hs) (norm_nonneg ℓ))) ht
    simp only [← hℓ] at h
    exact h
  filter_upwards [Complex.reCLM.comp_condExp_comm hFi (m := ℱ t),
    Complex.imCLM.comp_condExp_comm hFi (m := ℱ t), key Complex.reCLM, key Complex.imCLM]
    with ω h1 h2 h3 h4
  exact Complex.ext (h1.trans h3) (h2.trans h4)

/-- **The exponential-affine transform with real coefficients**: the case of `condExp_affineExp` for
bond prices and survival probabilities. -/
theorem condExp_exp_affine {φ φ' : ℝ → ℝ} {ψ ψ' : ι → ℝ → ℝ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hX : ∀ i, HasItoDifferential hB T (X i) (a i) (σ i))
    (hXm : ∀ i, ∀ t ≤ T, StronglyMeasurable[ℱ t] (X i t)) (hρ : IsStronglyPredictable ℱ ρ)
    (hρi : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ ρ s ω) (Ioc 0 T) timeMeasure)
    (hI : IsOpen I) (hTI : Ico 0 (T : ℝ) ⊆ I)
    (hφ : ∀ t ∈ I, HasDerivAt φ (φ' t) t) (hψ : ∀ i, ∀ t ∈ I, HasDerivAt (ψ i) (ψ' i t) t)
    (hφ' : ContinuousOn φ' I) (hψ' : ∀ i, ContinuousOn (ψ' i) I)
    (hφT : ContinuousWithinAt φ (Iio T) T) (hψT : ∀ i, ContinuousWithinAt (ψ i) (Iio T) T)
    (heq : ∀ᵐ ω ∂μ, ∀ᵐ (s : ℝ≥0) ∂timeMeasureT T, s < T →
      φ' s + ∑ i, ψ' i s * X i s ω + ∑ i, ψ i s * a i s ω
        + 1 / 2 * ∑ i, ∑ k, ψ i s * ψ k s * ∑ j, σ i j s ω * σ k j s ω = ρ s ω)
    {G : Ω → ℝ} (hG : Integrable G μ)
    (hVG : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      Real.exp (-driftPath ρ t ω) * Real.exp (φ t + ∑ i, ψ i t * X i t ω) ≤ G ω)
    {t : ℝ≥0} (ht : t ≤ T) :
    μ[fun ω ↦ Real.exp (-driftPath ρ T ω) * Real.exp (φ T + ∑ i, ψ i T * X i T ω) | ℱ t]
      =ᵐ[μ] fun ω ↦ Real.exp (-driftPath ρ t ω) * Real.exp (φ t + ∑ i, ψ i t * X i t ω) := by
  have hE (s : ℝ≥0) (ω : Ω) : (Real.exp (-driftPath ρ s ω) : ℂ)
      * affineExp (fun t ↦ (φ t : ℂ)) (fun i t ↦ (ψ i t : ℂ)) (s, fun i ↦ X i s ω)
      = ((Real.exp (-driftPath ρ s ω) * Real.exp (φ s + ∑ i, ψ i s * X i s ω) : ℝ) : ℂ) := by
    simp only [affineExp, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_add,
      Complex.ofReal_sum]
  have h := condExp_affineExp (φ := fun t ↦ (φ t : ℂ)) (φ' := fun t ↦ (φ' t : ℂ))
    (ψ := fun i t ↦ (ψ i t : ℂ)) (ψ' := fun i t ↦ (ψ' i t : ℂ)) hBc hX hXm hρ hρi hI hTI
    (fun t ht ↦ (hφ t ht).ofReal_comp) (fun i t ht ↦ (hψ i t ht).ofReal_comp)
    (Complex.continuous_ofReal.comp_continuousOn hφ')
    (fun i ↦ Complex.continuous_ofReal.comp_continuousOn (hψ' i))
    (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hφT)
    (fun i ↦ Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hψT i)) (by
      filter_upwards [heq] with ω h1
      filter_upwards [h1] with s h2 hs
      rw [← h2 hs]
      push_cast
      rfl) hG (by
      filter_upwards [hVG] with ω h1 s hs
      rw [hE, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact h1 s hs) ht
  simp only [hE] at h
  have hFm : StronglyMeasurable[ℱ T]
      fun ω ↦ Real.exp (-driftPath ρ T ω) * Real.exp (φ T + ∑ i, ψ i T * X i T ω) :=
    (Real.continuous_exp.comp_stronglyMeasurable
      (AdaptedDrift.stronglyAdapted_driftPath_of_isStronglyProgressive hρ.isStronglyProgressive
        T).neg).mul (Real.continuous_exp.comp_stronglyMeasurable
          (stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
            (hXm i T le_rfl).const_mul (ψ i T))))
  have hFi : Integrable
      (fun ω ↦ Real.exp (-driftPath ρ T ω) * Real.exp (φ T + ∑ i, ψ i T * X i T ω)) μ :=
    hG.mono' (hFm.mono (ℱ.le T)).aestronglyMeasurable (hVG.mono fun ω h1 ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact h1 T le_rfl)
  filter_upwards [h, Complex.ofRealCLM.comp_condExp_comm hFi (m := ℱ t)] with ω h1 h2
  exact Complex.ofReal_injective (h2.trans h1)

end HasItoDifferential

end MathFinLib
