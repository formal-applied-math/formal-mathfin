/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Models.StochVol.SABR.FibreRate
public import MathFinLib.Models.StochVol.SABR.Model
public import MathFinLib.Probability.Brownian.Ito.Filtered.ExitDynkin
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaScalar
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoLinear

/-!
# The generator of the SABR model on the ratio and on powers of the radius

Let `X = F ^ (1 - β) / (1 - β)` be the Lamperti coordinate of the forward and `σ` its volatility.
Two functions of the state carry both tail bounds:

* the ratio `s = ν X / σ`, with drift `ν² (s - ρ - b / s)` and bracket `ν² (1 - 2 ρ s + s²)`,
* the squared radius `N = X² - 2 ρ X σ / ν + (σ / ν)²`. The drift of `N ^ (l / 2)` is
  `ν² fibreRate (-ρ) b l s · N ^ (l / 2)`, so its rate depends on the ratio alone.

Here `b = β / (2 (1 - β))`. The noises of `s` and of `N ^ (l / 2)` are orthogonal, so in the product
of a function of `(t, s)` and a power of the radius no mixed term appears.

The ratio with its autonomous equation and the Gaussian radius are used by Cao and Huang, Section
8.1. In their coordinates `(R, q)`, `sinh R = (s - ρ) / √(1 - ρ²)` and `N = (1 - ρ²) e ^ (2 q)`, and
the order `l` is their `λ`.

## Main definitions

* `volOf`, `sabrDrift`, `sabrNoise`, `sabrState`: the equation of the state `(F, Z, t)`.
* `lamperti`, `ratio`, `radiusSq`: `X`, `s` and `N`.
* `timeMoment`: a power of the radius with a factor in time.

## Main results

* `IsAbsorbedSABR.isSolutionIn`: the state solves its equation while the forward is positive.
* `hasIto_time`, `hasIto_lamperti`, `hasIto_ratio`, `hasIto_radius`: drift and noise of a
  function of time, of `X`, of the ratio and of a power of the radius.
* `hasIto_timeMoment`: drift and noise of `e ^ A(t) N ^ (l / 2)`.
* `noise_orthogonal`: the noises of the ratio and of the radius are orthogonal.

## References

* [Z. Cao and S. Huang, *The Right Wing of the SABR Smile with an Absorbing
  Boundary*][CaoHuang2026], Section 8.1

## Tags

SABR model, Lamperti transform, infinitesimal generator, hyperbolic plane, MSC 60J60
-/

@[expose] public section

noncomputable section
namespace MathFinLib.SABR

open MathFinLib.PowerDiffusion

open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
  MathFinLib.FilteredIto.CommonIto MathFinLib.FilteredIto.CommonStopping
  MathFinLib.FilteredIto.CommonPredictable MathFinLib.FilteredIto.CommonCovariation
  MathFinLib.FilteredIto.CommonContinuous MathFinLib.FilteredIto.CommonProcessGeneral
  MathFinLib.FilteredIto.CommonIntegral
open MathFinLib.AdaptedDrift (driftPath driftPath_one)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {Z Z' F W σ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {β ν ρ α f₀ : ℝ}

/-! ### The equation for the triple -/

/-- The volatility as a function of the state `(F, Z, t)`. -/
def volOf (α ν : ℝ) (x : Fin 3 → ℝ) : ℝ := gbmValue α 0 ν (x 2) (x 1)

theorem volOf_eq (α ν : ℝ) (x : Fin 3 → ℝ) :
    volOf α ν x = α * Real.exp (ν * x 1 - ν ^ 2 * x 2 / 2) := by
  rw [volOf, gbmValue]
  congr 2
  ring

/-- The drift vector of the state `(F, Z, t)`. -/
def sabrDrift (_ : Fin 3 → ℝ) : Fin 3 → ℝ := ![0, 0, 1]

/-- The noise matrix of the state `(F, Z, t)`, for the Brownian motions `Z` and `Z'`. -/
def sabrNoise (β ρ ν α : ℝ) (x : Fin 3 → ℝ) : Fin 3 → Fin 2 → ℝ :=
  ![![ρ * (volOf α ν x * x 0 ^ β), orthogonalWeight ρ * (volOf α ν x * x 0 ^ β)], ![1, 0], ![0, 0]]

/-- The state `(F_t, Z_t - Z_0, t)`. -/
def sabrState (F Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : Fin 3 → ℝ :=
  ![F t ω, Z t ω - Z 0 ω, t]

theorem continuous_volOf (α ν : ℝ) : Continuous (volOf α ν) := by
  unfold volOf gbmValue
  fun_prop

theorem continuous_sabrDrift (i : Fin 3) : Continuous fun x ↦ sabrDrift x i := continuous_const

theorem continuous_sabrNoise (hβ : 0 ≤ β) (i : Fin 3) (j : Fin 2) :
    Continuous fun x ↦ sabrNoise β ρ ν α x i j := by
  have h1 : Continuous fun x : Fin 3 → ℝ ↦ volOf α ν x * x 0 ^ β :=
    (continuous_volOf α ν).mul ((continuous_apply 0).rpow_const fun _ ↦ Or.inr hβ)
  fin_cases i <;> fin_cases j <;> simp only [sabrNoise, Fin.zero_eta, Fin.mk_one, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val]
  · exact h1.const_mul ρ
  · exact h1.const_mul _
  all_goals exact continuous_const

variable {h : IsBrownianFamily ![Z, Z'] ℱ μ} {hZc : ∀ ω, Continuous fun t ↦ Z t ω}
  {hβ : 0 ≤ β} {hρ : |ρ| ≤ 1}

/-- The absorbed SABR forward, with its driver and the time, solves an autonomous equation as long
as the forward is positive. -/
theorem IsAbsorbedSABR.isSolutionIn (hF : IsAbsorbedSABR h hZc hβ hρ ν α f₀ T F)
    (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω) :
    IsSolutionIn h continuous_sabrDrift (continuous_sabrNoise (ρ := ρ) (ν := ν) (α := α) hβ)
      {x | 0 < x 0} T ![f₀, 0, 0] (sabrState F Z) := by
  have hBc := IsBrownianFamily.continuous_pair hZc hZc'
  have ad : ∀ t, StronglyMeasurable[ℱ t] (sabrState F Z t) := fun t ↦ by
    have h0 : StronglyMeasurable[ℱ t] (Z 0) := (h.left_adapted 0).mono (ℱ.mono zero_le)
    have h1 := hF.adapted t
    have h2 := h.left_adapted t
    let : MeasurableSpace Ω := ℱ t
    refine (measurable_pi_iff.2 fun i ↦ ?_).stronglyMeasurable
    fin_cases i
    · exact h1.measurable
    · exact (h2.sub h0).measurable
    · exact measurable_const
  have co : ∀ ω, Continuous fun t ↦ sabrState F Z t ω := fun ω ↦ by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact hF.continuous ω
    · exact (hZc ω).sub continuous_const
    · exact NNReal.continuous_coe
  refine ⟨ad, co, fun ω ↦ ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [sabrState, hF.initial ω]
  have hI (i : Fin 3) (j : Fin 2) : PathwiseSquareIntegrable ℱ T
      (fun t ω ↦ sabrNoise β ρ ν α (sabrState F Z t ω) i j) := .ofContinuous
    (fun t ↦ (continuous_sabrNoise hβ i j).comp_stronglyMeasurable (ad t))
    (fun ω ↦ (continuous_sabrNoise hβ i j).comp (co ω))
  have hσ := pathwiseSquareIntegrable_sabr (T := T) (α := α) (ν := ν) hβ h.left_adapted hZc
    hF.adapted hF.continuous
  have hZ0 : ∀ᵐ ω ∂μ, Z 0 ω = 0 := h.left_law.eval_zero_ae_eq_zero
  have hvol : ∀ᵐ ω ∂μ, ∀ t, volOf α ν (sabrState F Z t ω) = sabrVol α ν Z t ω := by
    filter_upwards [hZ0] with ω h0 t
    simp [volOf, sabrVol, sabrState, h0]
  -- the integral of a multiple of the integrand of the forward
  have hmul {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownian W ℱ μ)
      (hWc : ∀ ω, Continuous fun t ↦ W t ω) (c : ℝ) (j : Fin 2)
      (hc : ∀ x : Fin 3 → ℝ, sabrNoise β ρ ν α x 0 j = c * (volOf α ν x * x 0 ^ β)) :
      ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod hW (hI 0 j) t ω = c * localItoMod hW hσ t ω := by
    have hcσ : PathwiseSquareIntegrable ℱ T
        (fun t ω ↦ c * (sabrVol α ν Z t ω * F t ω ^ β)) := hσ.const_mul c
    have h1 := localItoMod_congr hW hWc hcσ (hI 0 j) <| hvol.mono fun ω hω ↦
      ae_of_all _ fun t ↦ by rw [hc, hω t]; rfl
    filter_upwards [h1, localItoMod_const_mul hW hWc c hσ hcσ] with ω a b t ht
    exact (a t ht).trans (b t ht)
  have e00 := hmul (h.filtered 0) (hBc 0) ρ 0 fun x ↦ rfl
  have e01 := hmul (h.filtered 1) (hBc 1) (orthogonalWeight ρ) 1 fun x ↦ rfl
  have e10 : ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod (h.filtered 0) (hI 1 0) t ω = Z t ω - Z 0 ω :=
    localItoMod_one (h.filtered 0) (hBc 0) (hI 1 0)
  have e11 : ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod (h.filtered 1) (hI 1 1) t ω = 0 :=
    localItoMod_eq_zero (h.filtered 1) (hBc 1) (hI 1 1)
  have e20 : ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod (h.filtered 0) (hI 2 0) t ω = 0 :=
    localItoMod_eq_zero (h.filtered 0) (hBc 0) (hI 2 0)
  have e21 : ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod (h.filtered 1) (hI 2 1) t ω = 0 :=
    localItoMod_eq_zero (h.filtered 1) (hBc 1) (hI 2 1)
  filter_upwards [hF.equation, localItoMod_correlated h hZc hZc' hρ hσ, e00, e01, e10, e11, e20,
    e21] with ω heq hrot a00 a01 a10 a11 a20 a21 t ht hpos i
  have d0 (i : Fin 3) (hi : ∀ x, sabrDrift x i = 0) :
      driftPath (fun t ω ↦ sabrDrift (sabrState F Z t ω) i) t ω = 0 := by
    simp [driftPath, hi]
  have d1 : driftPath (fun t ω ↦ sabrDrift (sabrState F Z t ω) 2) t ω = t := driftPath_one t ω
  rw [localState, Fin.sum_univ_two]
  have k0 : F t ω = f₀ + driftPath (fun t ω ↦ sabrDrift (sabrState F Z t ω) 0) t ω
      + (localItoMod (h.filtered 0) (hI 0 0) t ω + localItoMod (h.filtered 1) (hI 0 1) t ω) := by
    rw [heq t ht hpos, hrot t ht, d0 0 fun _ ↦ rfl, a00 t ht, a01 t ht, add_zero]
    rfl
  have k1 : Z t ω - Z 0 ω = 0 + driftPath (fun t ω ↦ sabrDrift (sabrState F Z t ω) 1) t ω
      + (localItoMod (h.filtered 0) (hI 1 0) t ω + localItoMod (h.filtered 1) (hI 1 1) t ω) := by
    rw [d0 1 fun _ ↦ rfl, a10 t ht, a11 t ht, add_zero, add_zero, zero_add]
  have k2 : (t : ℝ) = 0 + driftPath (fun t ω ↦ sabrDrift (sabrState F Z t ω) 2) t ω
      + (localItoMod (h.filtered 0) (hI 2 0) t ω + localItoMod (h.filtered 1) (hI 2 1) t ω) := by
    rw [d1, a20 t ht, a21 t ht, add_zero, add_zero, zero_add]
  fin_cases i
  exacts [k0, k1, k2]

/-! ### The ratio and the radius -/

section Generator

variable {l : ℝ} {x : Fin 3 → ℝ}

/-- The Lamperti coordinate `X = F ^ (1 - β) / (1 - β)`. -/
def lamperti (β : ℝ) (x : Fin 3 → ℝ) : ℝ := stateOfFwd β (x 0)

/-- The ratio `s = ν X / σ`. -/
def ratio (β ν α : ℝ) (x : Fin 3 → ℝ) : ℝ := ν * lamperti β x * (volOf α ν x)⁻¹

/-- The squared radius `N = X² - 2 ρ X σ / ν + (σ / ν)²`. -/
def radiusSq (β ρ ν α : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  lamperti β x ^ 2 - 2 * ρ / ν * (lamperti β x * volOf α ν x) + (volOf α ν x / ν) ^ 2

theorem volOf_pos (hα : 0 < α) (ν : ℝ) (x : Fin 3 → ℝ) : 0 < volOf α ν x :=
  mul_pos hα (Real.exp_pos _)

theorem lamperti_pos (hβ1 : β < 1) (hx : 0 < x 0) : 0 < lamperti β x := stateOfFwd_pos hβ1 hx

theorem ratio_pos (hβ1 : β < 1) (hν : 0 < ν) (hα : 0 < α) (hx : 0 < x 0) :
    0 < ratio β ν α x :=
  mul_pos (mul_pos hν (lamperti_pos hβ1 hx)) (inv_pos.2 (volOf_pos hα ν x))

theorem ratio_mul_volOf_div (hν : ν ≠ 0) (hα : 0 < α) (x : Fin 3 → ℝ) :
    ratio β ν α x * (volOf α ν x / ν) = lamperti β x := by
  have := (volOf_pos hα ν x).ne'
  rw [ratio]
  field_simp

/-- For `ρ ≤ 0` the radius is at least the Lamperti coordinate. -/
theorem lamperti_sq_le_radiusSq (hρ0 : ρ ≤ 0) (hν : 0 < ν) (hα : 0 < α) (hβ1 : β < 1)
    (hx : 0 ≤ x 0) : lamperti β x ^ 2 ≤ radiusSq β ρ ν α x := by
  have h1 : 0 ≤ lamperti β x := div_nonneg (Real.rpow_nonneg hx _) (sub_pos.2 hβ1).le
  have h2 := volOf_pos hα ν x
  have h3 : 0 ≤ -(2 * ρ / ν) * (lamperti β x * volOf α ν x) :=
    mul_nonneg (neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hν.le)) (by positivity)
  rw [radiusSq]
  nlinarith [sq_nonneg (volOf α ν x / ν)]

/-- The squared radius in terms of the volatility and the ratio. -/
theorem radiusSq_eq (hν : 0 < ν) (hα : 0 < α) (x : Fin 3 → ℝ) :
    radiusSq β ρ ν α x
      = (volOf α ν x / ν) ^ 2 * (1 - 2 * ρ * ratio β ν α x + ratio β ν α x ^ 2) := by
  have ha := (volOf_pos hα ν x).ne'
  rw [radiusSq, ratio]
  field_simp
  ring

theorem quadratic_pos (hρ : ρ ^ 2 < 1) (s : ℝ) : 0 < 1 - 2 * ρ * s + s ^ 2 := by
  nlinarith [sq_nonneg (s - ρ)]

theorem radiusSq_pos (hρ : ρ ^ 2 < 1) (hν : 0 < ν) (hα : 0 < α) (x : Fin 3 → ℝ) :
    0 < radiusSq β ρ ν α x := by
  rw [radiusSq_eq hν hα]
  have := volOf_pos hα ν x
  exact mul_pos (by positivity) (quadratic_pos hρ _)

theorem continuous_lamperti (hβ1 : β < 1) : Continuous (lamperti β) := by
  unfold lamperti stateOfFwd
  exact ((continuous_apply 0).rpow_const fun _ ↦ Or.inr (by linarith)).div_const _

theorem continuous_ratio (hβ1 : β < 1) (hα : 0 < α) : Continuous (ratio β ν α) := by
  unfold ratio
  exact (continuous_const.mul (continuous_lamperti hβ1)).mul
    ((continuous_volOf _ _).inv₀ fun y ↦ (volOf_pos hα _ y).ne')

theorem continuous_radiusSq (hβ1 : β < 1) : Continuous (radiusSq β ρ ν α) := by
  have h1 := continuous_lamperti hβ1
  have h2 := continuous_volOf α ν
  unfold radiusSq
  fun_prop

/-- A smooth function of time has no noise. -/
theorem hasIto_time {x : Fin 3 → ℝ} {ψ ψ' : ℝ → ℝ} {ψ'' : ℝ} (hψ : ContDiffAt ℝ 2 ψ (x 2))
    (h1 : ∀ᶠ y in 𝓝 (x 2), HasDerivAt ψ (ψ' y) y) (h2 : HasDerivAt ψ' ψ'' (x 2)) :
    HasIto (sabrDrift x) (sabrNoise β ρ ν α x) (fun y ↦ ψ (y 2)) x (ψ' (x 2)) (fun _ ↦ 0) := by
  refine ((HasIto.coord (A := sabrDrift x) (S := sabrNoise β ρ ν α x) (x := x) 2).comp hψ h1
    h2).congr ?_ fun m ↦ ?_
  · simp [sabrDrift, sabrNoise]
  · fin_cases m <;> simp [sabrNoise]

/-- Drift and noise of the exponential of a multiple of `ν Z - ν² t / 2`. -/
theorem hasIto_volPow (hα : 0 < α) (c : ℝ) :
    HasIto (sabrDrift x) (sabrNoise β ρ ν α x)
      (fun y ↦ α ^ c * Real.exp (c * (ν * y 1 - ν ^ 2 * y 2 / 2)))
      x (c * (c - 1) / 2 * ν ^ 2 * volOf α ν x ^ c) ![c * ν * volOf α ν x ^ c, 0] := by
  have hpow : volOf α ν x ^ c = α ^ c * Real.exp (c * (ν * x 1 - ν ^ 2 * x 2 / 2)) := by
    rw [volOf_eq, Real.mul_rpow hα.le (Real.exp_pos _).le, ← Real.exp_mul, mul_comm c]
  have h1 := ((HasIto.coord (A := sabrDrift x) (S := sabrNoise β ρ ν α x) (x := x) 1).const_mul
    (c * ν)).add ((HasIto.coord (A := sabrDrift x) (S := sabrNoise β ρ ν α x) (x := x) 2).const_mul
    (-(c * ν ^ 2 / 2)))
  have h2 := (h1.comp (ψ := Real.exp) (ψ' := Real.exp) Real.contDiff_exp.contDiffAt
    (Eventually.of_forall Real.hasDerivAt_exp) (Real.hasDerivAt_exp _)).const_mul (α ^ c)
  have e (y : Fin 3 → ℝ) : c * ν * y 1 + -(c * ν ^ 2 / 2) * y 2
      = c * (ν * y 1 - ν ^ 2 * y 2 / 2) := by ring
  simp only [e] at h2
  refine h2.congr ?_ fun m ↦ ?_
  · rw [hpow, Fin.sum_univ_two]
    simp only [sabrDrift, sabrNoise, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
    ring
  · fin_cases m
    · simp only [sabrNoise, hpow, Fin.zero_eta, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.cons_val]
      ring
    · simp [sabrNoise]

/-- The volatility has drift zero and noise `(ν σ, 0)`. -/
theorem hasIto_vol (hα : 0 < α) :
    HasIto (sabrDrift x) (sabrNoise β ρ ν α x) (volOf α ν) x 0 ![ν * volOf α ν x, 0] := by
  have h := hasIto_volPow (β := β) (ρ := ρ) (ν := ν) (x := x) hα 1
  have e : volOf α ν = fun y ↦ α * Real.exp (ν * y 1 - ν ^ 2 * y 2 / 2) := funext (volOf_eq α ν)
  simp only [Real.rpow_one, one_mul, ← e] at h
  exact h.congr (by ring) fun m ↦ rfl

theorem hasIto_volInv (hα : 0 < α) :
    HasIto (sabrDrift x) (sabrNoise β ρ ν α x) (fun y ↦ (volOf α ν y)⁻¹) x
      (ν ^ 2 * (volOf α ν x)⁻¹) ![-(ν * (volOf α ν x)⁻¹), 0] := by
  have h := hasIto_volPow (β := β) (ρ := ρ) (ν := ν) (x := x) hα (-1)
  have e : (fun y : Fin 3 → ℝ ↦ (volOf α ν y)⁻¹)
      = fun y ↦ α ^ (-1 : ℝ) * Real.exp (-1 * (ν * y 1 - ν ^ 2 * y 2 / 2)) := by
    funext y
    rw [volOf_eq, mul_inv, Real.rpow_neg_one, ← Real.exp_neg, neg_one_mul]
  rw [e]
  refine h.congr (by rw [Real.rpow_neg_one]; ring) fun m ↦ ?_
  fin_cases m
  · simp only [Real.rpow_neg_one, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    ring
  · rfl

/-- The Lamperti coordinate has noise of length `σ` and the singular drift `-b σ² / X`. -/
theorem hasIto_lamperti (hβ1 : β < 1) (hρ : ρ ^ 2 ≤ 1) (hx : 0 < x 0) :
    HasIto (sabrDrift x) (sabrNoise β ρ ν α x) (lamperti β) x
      (-(singularDrift β * volOf α ν x ^ 2 / lamperti β x))
      ![ρ * volOf α ν x, orthogonalWeight ρ * volOf α ν x] := by
  have hr : orthogonalWeight ρ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
  have h1 : x 0 ^ (-β) * x 0 ^ β = 1 := by rw [← Real.rpow_add hx]; simp
  refine ((HasIto.coord (A := sabrDrift x) (S := sabrNoise β ρ ν α x) (x := x) 0).comp
    (ψ := stateOfFwd β) (ψ' := fun z ↦ z ^ (-β)) (contDiffAt_stateOfFwd hx)
    ((eventually_gt_nhds hx).mono fun z hz ↦ hasDerivAt_stateOfFwd hβ1 hz)
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne'))).congr ?_ fun m ↦ ?_
  · refine Eq.trans ?_ (stateOfFwd_drift hβ1 hx (volOf α ν x))
    rw [Fin.sum_univ_two]
    simp only [sabrDrift, sabrNoise, Matrix.cons_val_one, Matrix.cons_val_zero, mul_pow, hr]
    ring
  · fin_cases m
    · simp only [sabrNoise, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      linear_combination ρ * volOf α ν x * h1
    · simp only [sabrNoise, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination orthogonalWeight ρ * volOf α ν x * h1

/-- **The ratio is an autonomous diffusion.** -/
theorem hasIto_ratio (hβ1 : β < 1) (hρ : ρ ^ 2 ≤ 1) (hν : 0 < ν) (hα : 0 < α) (hx : 0 < x 0) :
    HasIto (sabrDrift x) (sabrNoise β ρ ν α x) (ratio β ν α) x
      (ν ^ 2 * (ratio β ν α x - ρ - singularDrift β / ratio β ν α x))
      ![ν * (ρ - ratio β ν α x), ν * orthogonalWeight ρ] := by
  have ha := (volOf_pos hα ν x).ne'
  have hX := (lamperti_pos hβ1 hx).ne'
  refine (((hasIto_lamperti hβ1 hρ hx).const_mul ν).mul (hasIto_volInv hα)).congr ?_ fun m ↦ ?_
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ratio]
    field_simp
    ring
  · fin_cases m
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, ratio]
      field_simp
      ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
      ring

/-- Drift and noise of the squared radius. -/
theorem hasIto_radiusSq (hβ1 : β < 1) (hρ : ρ ^ 2 ≤ 1) (hν : 0 < ν) (hα : 0 < α) (hx : 0 < x 0) :
    HasIto (sabrDrift x) (sabrNoise β ρ ν α x) (radiusSq β ρ ν α) x
      (volOf α ν x ^ 2 * (2 * (1 - ρ ^ 2) - 2 * singularDrift β
        + 2 * ρ * singularDrift β / ratio β ν α x))
      ![2 * (1 - ρ ^ 2) * volOf α ν x ^ 2 / ν,
        2 * orthogonalWeight ρ * volOf α ν x * (lamperti β x - ρ * volOf α ν x / ν)] := by
  have ha := (volOf_pos hα ν x).ne'
  have hX := (lamperti_pos hβ1 hx).ne'
  have hr : orthogonalWeight ρ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
  have h1 := hasIto_lamperti (ν := ν) (α := α) hβ1 hρ hx
  have h2 := hasIto_vol (β := β) (ρ := ρ) (ν := ν) (x := x) hα
  have h := ((h1.mul h1).add ((h1.mul h2).const_mul (-(2 * ρ / ν)))).add
    ((h2.mul h2).const_mul (1 / ν ^ 2))
  have e : radiusSq β ρ ν α = fun y ↦ lamperti β y * lamperti β y
      + -(2 * ρ / ν) * (lamperti β y * volOf α ν y) + 1 / ν ^ 2 * (volOf α ν y * volOf α ν y) := by
    funext y
    rw [radiusSq]
    field_simp
    ring
  rw [e]
  refine h.congr ?_ fun m ↦ ?_
  · simp only [Fin.sum_univ_two, Matrix.cons_val_one, Matrix.cons_val_zero, ratio]
    field_simp
    linear_combination (ν ^ 2 * lamperti β x * volOf α ν x ^ 2) * hr
  · fin_cases m
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
      ring

/-- **The drift rate of a power of the radius depends on the ratio alone.** -/
theorem hasIto_radius (hβ1 : β < 1) (hρ : ρ ^ 2 < 1) (hν : 0 < ν) (hα : 0 < α) (hx : 0 < x 0)
    (l : ℝ) :
    HasIto (sabrDrift x) (sabrNoise β ρ ν α x) (fun y ↦ radiusSq β ρ ν α y ^ (l / 2)) x
      (ν ^ 2 * fibreRate (-ρ) (singularDrift β) l (ratio β ν α x) * radiusSq β ρ ν α x ^ (l / 2))
      (fun m ↦ l / 2 * (radiusSq β ρ ν α x ^ (l / 2) / radiusSq β ρ ν α x)
        * ![2 * (1 - ρ ^ 2) * volOf α ν x ^ 2 / ν,
          2 * orthogonalWeight ρ * volOf α ν x * (lamperti β x - ρ * volOf α ν x / ν)] m) := by
  have hN := radiusSq_pos (β := β) hρ hν hα x
  have ha := (volOf_pos hα ν x).ne'
  have hs := (ratio_pos hβ1 hν hα hx).ne'
  have hX := (lamperti_pos hβ1 hx).ne'
  have hr : orthogonalWeight ρ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
  have h := (hasIto_radiusSq hβ1 hρ.le hν hα hx).comp
    (ψ := fun z ↦ z ^ (l / 2)) (ψ' := fun z ↦ l / 2 * z ^ (l / 2 - 1))
    (ψ'' := l / 2 * ((l / 2 - 1) * radiusSq β ρ ν α x ^ (l / 2 - 1 - 1)))
    (Real.contDiffAt_rpow_const_of_ne hN.ne')
    ((eventually_ne_nhds hN.ne').mono fun z hz ↦ Real.hasDerivAt_rpow_const (Or.inl hz))
    ((Real.hasDerivAt_rpow_const (Or.inl hN.ne')).const_mul _)
  have hsum : ∑ m, (![2 * (1 - ρ ^ 2) * volOf α ν x ^ 2 / ν, 2 * orthogonalWeight ρ * volOf α ν x
      * (lamperti β x - ρ * volOf α ν x / ν)] : Fin 2 → ℝ) m ^ 2
      = 4 * (1 - ρ ^ 2) * volOf α ν x ^ 2 * radiusSq β ρ ν α x := by
    rw [Fin.sum_univ_two, radiusSq]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_pow, hr]
    field_simp
    ring
  refine h.congr ?_ fun m ↦ ?_
  · have h5 := Real.rpow_sub_one hN.ne' (l / 2)
    have h6 : radiusSq β ρ ν α x ^ (l / 2 - 1 - 1)
        = radiusSq β ρ ν α x ^ (l / 2) / radiusSq β ρ ν α x / radiusSq β ρ ν α x := by
      rw [Real.rpow_sub_one hN.ne', h5]
    rw [hsum, h6, h5, fibreRate, neg_sq,
      show 1 + 2 * -ρ * ratio β ν α x + ratio β ν α x ^ 2
        = radiusSq β ρ ν α x * (ν / volOf α ν x) ^ 2 by
        rw [radiusSq_eq hν hα]; field_simp; ring]
    generalize radiusSq β ρ ν α x ^ (l / 2) = P
    field_simp
    ring
  · rw [Real.rpow_sub_one hN.ne']

/-! ### Powers of the radius with a factor in time -/

/-- The function `e ^ A(t) N ^ (l / 2)`. The supersolution of the upper bound and the terms of the
subsolution of the lower bound have this form. -/
def timeMoment (β ρ ν α : ℝ) (A : ℝ → ℝ) (l : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  Real.exp (A (x 2)) * radiusSq β ρ ν α x ^ (l / 2)

theorem timeMoment_pos (hρ : ρ ^ 2 < 1) (hν : 0 < ν) (hα : 0 < α) (A : ℝ → ℝ) (l : ℝ)
    (x : Fin 3 → ℝ) : 0 < timeMoment β ρ ν α A l x :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (radiusSq_pos hρ hν hα x) _)

/-- In terms of the logarithm of the radius, which is `log N / 2`. -/
theorem timeMoment_eq (hρ : ρ ^ 2 < 1) (hν : 0 < ν) (hα : 0 < α) (A : ℝ → ℝ) (l : ℝ)
    (x : Fin 3 → ℝ) : timeMoment β ρ ν α A l x
      = Real.exp (A (x 2) + l * (Real.log (radiusSq β ρ ν α x) / 2)) := by
  rw [timeMoment, Real.rpow_def_of_pos (radiusSq_pos hρ hν hα x), ← Real.exp_add]
  congr 1
  ring

theorem continuous_timeMoment (hβ1 : β < 1) (hρ : ρ ^ 2 < 1) (hν : 0 < ν) (hα : 0 < α)
    {A : ℝ → ℝ} (hA : Continuous A) (l : ℝ) : Continuous (timeMoment β ρ ν α A l) :=
  ((hA.comp (continuous_apply 2)).rexp).mul
    ((continuous_radiusSq hβ1).rpow_const fun y ↦ Or.inl (radiusSq_pos hρ hν hα y).ne')

/-- The rate of `e ^ A(t) N ^ (l / 2)` is `A' + ν² fibreRate`, and its noise is a multiple of the
noise of the radius. -/
theorem hasIto_timeMoment (hβ1 : β < 1) (hρ : ρ ^ 2 < 1) (hν : 0 < ν) (hα : 0 < α)
    (hx : 0 < x 0) {A A' : ℝ → ℝ} {A'' : ℝ} (hA : ContDiffAt ℝ 2 A (x 2))
    (h1 : ∀ t, HasDerivAt A (A' t) t) (h2 : HasDerivAt A' A'' (x 2)) (l : ℝ) :
    HasIto (sabrDrift x) (sabrNoise β ρ ν α x) (timeMoment β ρ ν α A l) x
      ((A' (x 2) + ν ^ 2 * fibreRate (-ρ) (singularDrift β) l (ratio β ν α x))
        * timeMoment β ρ ν α A l x)
      (fun m ↦ Real.exp (A (x 2)) * (l / 2 * (radiusSq β ρ ν α x ^ (l / 2) / radiusSq β ρ ν α x))
        * ![2 * (1 - ρ ^ 2) * volOf α ν x ^ 2 / ν,
          2 * orthogonalWeight ρ * volOf α ν x * (lamperti β x - ρ * volOf α ν x / ν)] m) := by
  refine ((hasIto_time (β := β) (ρ := ρ) (ν := ν) (α := α) (x := x)
    (ψ := fun t ↦ Real.exp (A t)) (ψ' := fun t ↦ Real.exp (A t) * A' t) hA.exp
    (Eventually.of_forall fun t ↦ (h1 t).exp) ((h1 _).exp.mul h2)).mul
    (hasIto_radius hβ1 hρ hν hα hx l)).congr ?_ fun m ↦ ?_
  · simp only [timeMoment, zero_mul, Finset.sum_const_zero, add_zero]
    ring
  · simp only [mul_zero, add_zero]
    ring

/-- The noises of the ratio and of the radius are orthogonal. -/
theorem noise_orthogonal (hρ : ρ ^ 2 ≤ 1) (hν : 0 < ν) (hα : 0 < α) (c : ℝ) :
    ∑ m, (![ν * (ρ - ratio β ν α x), ν * orthogonalWeight ρ] : Fin 2 → ℝ) m
      * (c * ![2 * (1 - ρ ^ 2) * volOf α ν x ^ 2 / ν,
          2 * orthogonalWeight ρ * volOf α ν x * (lamperti β x - ρ * volOf α ν x / ν)] m) = 0 := by
  have ha := (volOf_pos hα ν x).ne'
  have hr : orthogonalWeight ρ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
  simp only [Fin.sum_univ_two, Matrix.cons_val_one, Matrix.cons_val_zero, ratio]
  field_simp
  linear_combination (2 * c * volOf α ν x * (lamperti β x * ν - ρ * volOf α ν x)) * hr

end Generator

end MathFinLib.SABR
