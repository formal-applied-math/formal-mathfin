/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.Market
public import MathFinLib.Probability.Brownian.Ito.Filtered.CorrelatedNoise
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoIntegral
public import MathFinLib.Probability.Brownian.Ito.ItoLemma2D
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The SABR model absorbed at zero

On a filtered probability space with two independent Brownian motions `Z`, `Z'` of the filtration,
let `W = ρ Z + √(1 - ρ²) Z'`, a Brownian motion with `d⟨W, Z⟩ = ρ dt`. The SABR forward with
exponent `β`, volatility of volatility `ν` and initial values `f₀`, `α` solves

`dF = σ F ^ β dW`, `dσ = ν σ dZ`, `F₀ = f₀`, `σ₀ = α`,

until it first hits zero, and stays at zero afterwards. The volatility is the geometric Brownian
motion `σ_t = α exp (ν Z_t - ν² t / 2)`. The initial value `f₀` is taken on every path, the initial
value `α` almost surely, because `Z₀ = 0` holds almost surely. The stochastic integral is the
localised Itô integral of the library, whose integrand needs only a finite integral of its square on
each path.

`IsAbsorbedSABR` is a property of a given process on a given filtered space. No integrability,
martingale property or bound on the law is part of it.

## Main definitions

* `sabrVol`: the volatility, a geometric Brownian motion (`gbmValue`).
* `IsAbsorbedSABR`: `F` is the SABR forward absorbed at zero, on `[0, T]`.
* `stateOfFwd`, `fwdOfState`: the Lamperti coordinate `X = F ^ (1 - β) / (1 - β)` and its inverse.
* `singularDrift`: the constant `b = β / (2 (1 - β))` in the drift `-b σ² / X` of the coordinate.

## Main results

* `pathwiseSquareIntegrable_sabr`: the integrand `σ F ^ β` has finite energy on each path.
* `price_digitalCall_eq`: the price of a digital call on the forward is `P(F_T > K)`.
* `stateOfFwd_drift`: the drift of the coordinate.
* `fwdOfState_stateOfFwd`: the two coordinates are inverse to each other.

## References

* [Hagan et al., *Managing smile risk*][HaganKumarLesniewskiWoodward2002]
* [Z. Cao and S. Huang, *The Right Wing of the SABR Smile with an Absorbing
  Boundary*][CaoHuang2026], Section 2

## Tags

SABR model, absorption, stochastic volatility, MSC 60H10, MSC 91G20
-/

@[expose] public section

noncomputable section
namespace MathFinLib.SABR

open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.Contracts MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {Z Z' F : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {β ν ρ α f₀ : ℝ}

/-- The SABR volatility: the geometric Brownian motion without drift that solves `dσ = ν σ dZ` with
`σ₀ = α` where `Z₀ = 0`. -/
def sabrVol (α ν : ℝ) (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := gbmValue α 0 ν t (Z t ω)

omit mΩ in
theorem sabrVol_eq (α ν : ℝ) (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    sabrVol α ν Z t ω = α * Real.exp (ν * Z t ω - ν ^ 2 * t / 2) := by
  rw [sabrVol, gbmValue]
  congr 2
  ring

omit mΩ in
theorem continuous_sabrVol (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (ω : Ω) :
    Continuous fun t ↦ sabrVol α ν Z t ω := by
  have := hZc ω
  simp only [sabrVol_eq]
  fun_prop

theorem stronglyAdapted_sabrVol (hZ : StronglyAdapted ℱ Z) :
    StronglyAdapted ℱ (sabrVol α ν Z) := fun t ↦
  (show Continuous (gbmValue α 0 ν t) by
    unfold gbmValue; fun_prop).comp_stronglyMeasurable (hZ t)

omit [IsProbabilityMeasure μ] in
/-- The volatility has a finite integral of its square on each path. -/
theorem pathwiseSquareIntegrable_sabrVol (hZ : StronglyAdapted ℱ Z)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) : PathwiseSquareIntegrable ℱ T (sabrVol α ν Z) :=
  .ofContinuous (stronglyAdapted_sabrVol hZ) (continuous_sabrVol hZc)

/-- The integrand `σ F ^ β` of the SABR forward has a finite integral of its square on each path,
because it is adapted and continuous. -/
theorem pathwiseSquareIntegrable_sabr (hβ : 0 ≤ β) (hZ : StronglyAdapted ℱ Z)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hF : StronglyAdapted ℱ F)
    (hFc : ∀ ω, Continuous fun t ↦ F t ω) :
    PathwiseSquareIntegrable ℱ T (fun t ω ↦ sabrVol α ν Z t ω * F t ω ^ β) :=
  .ofContinuous
    (fun t ↦ (stronglyAdapted_sabrVol hZ t).mul
      ((Real.continuous_rpow_const hβ).comp_stronglyMeasurable (hF t)))
    (fun ω ↦ (continuous_sabrVol hZc ω).mul ((hFc ω).rpow_const fun _ ↦ Or.inr hβ))

/-- `F` is the SABR forward absorbed at zero, on the time interval `[0, T]`: a continuous adapted
nonnegative process that starts at `f₀`, stays at zero once it is there, and before that solves
`F_t = f₀ + ∫₀ᵗ σ_s F_s ^ β dW_s` with `W = ρ Z + √(1 - ρ²) Z'`. The equation holds almost surely,
at all times `t ≤ T` up to and including the first zero. The other conditions hold for every `ω`
and at all times. Of the paths of `Z'` nothing is asked. -/
structure IsAbsorbedSABR (h : IsBrownianFamily ![Z, Z'] ℱ μ) (hZc : ∀ ω, Continuous fun t ↦ Z t ω)
    (hβ : 0 ≤ β) (hρ : |ρ| ≤ 1) (ν α f₀ : ℝ) (T : ℝ≥0) (F : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : StronglyAdapted ℱ F
  continuous : ∀ ω, Continuous fun t ↦ F t ω
  nonneg : ∀ t ω, 0 ≤ F t ω
  initial : ∀ ω, F 0 ω = f₀
  absorbed : ∀ ω s t, s ≤ t → F s ω = 0 → F t ω = 0
  equation : ∀ᵐ ω ∂μ, ∀ t ≤ T, (∀ s < t, 0 < F s ω) →
    F t ω = f₀ + localItoMod (h.correlated_brownian hρ)
      (pathwiseSquareIntegrable_sabr (T := T) (α := α) (ν := ν) hβ h.left_adapted hZc
        adapted continuous) t ω

/-- In a market with numéraire `1` whose asset at `T` is the absorbed SABR forward, the digital call
with strike `K` has the price `P(F_T > K)`. The theorem does not say that `μ` is a pricing measure
of the market; that needs the forward to be a martingale. -/
theorem price_digitalCall_eq {h : IsBrownianFamily ![Z, Z'] ℱ μ}
    {hZc : ∀ ω, Continuous fun t ↦ Z t ω} {hβ : 0 ≤ β} {hρ : |ρ| ≤ 1}
    (hF : IsAbsorbedSABR h hZc hβ hρ ν α f₀ T F) {M : Market Unit Ω}
    (hN : ∀ t ω, M.numeraire t ω = 1) (hM : M.asset () T = F T) (K : ℝ) :
    M.price μ (digitalCall K T) = μ.real {ω | K < F T ω} := by
  have hm : MeasurableSet {ω | K < F T ω} :=
    measurableSet_lt measurable_const ((hF.adapted T).mono (ℱ.le T)).measurable
  rw [digitalCall, Market.price_pay_of_numeraire_exp (r := 0) (.of_numeraire_eq_one hN),
    ← integral_indicator_one hm]
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp [Payoff.eval, scenarioAt, Set.indicator_apply, hM]

/-! ### The Lamperti coordinate -/

/-- The constant `b = β / (2 (1 - β))` of the singular drift of the Lamperti coordinate. -/
def singularDrift (β : ℝ) : ℝ := β / (2 * (1 - β))

theorem singularDrift_nonneg (hβ : 0 ≤ β) (hβ1 : β < 1) : 0 ≤ singularDrift β :=
  div_nonneg hβ (by linarith)

theorem singularDrift_pos (hβ : 0 < β) (hβ1 : β < 1) : 0 < singularDrift β :=
  div_pos hβ (by linarith)

/-- The state `F ^ (1 - β) / (1 - β)` as a function of the forward. -/
def stateOfFwd (β f : ℝ) : ℝ := f ^ (1 - β) / (1 - β)

theorem continuous_stateOfFwd (hβ1 : β < 1) : Continuous (stateOfFwd β) :=
  (Real.continuous_rpow_const (sub_nonneg.2 hβ1.le)).div_const _

theorem stateOfFwd_pos (hβ1 : β < 1) {f : ℝ} (hf : 0 < f) : 0 < stateOfFwd β f :=
  div_pos (Real.rpow_pos_of_pos hf _) (sub_pos.2 hβ1)

theorem stateOfFwd_le (hβ1 : β < 1) {f g : ℝ} (hf : 0 ≤ f) (h : f ≤ g) :
    stateOfFwd β f ≤ stateOfFwd β g :=
  div_le_div_of_nonneg_right (Real.rpow_le_rpow hf h (sub_nonneg.2 hβ1.le)) (sub_nonneg.2 hβ1.le)

theorem stateOfFwd_lt_iff (hβ1 : β < 1) {f g : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    stateOfFwd β f < stateOfFwd β g ↔ f < g := by
  rw [stateOfFwd, stateOfFwd, div_lt_div_iff_of_pos_right (sub_pos.2 hβ1),
    Real.rpow_lt_rpow_iff hf hg (sub_pos.2 hβ1)]

/-- Multiplying the forward by `eᵏ` multiplies its coordinate by `e ^ ((1 - β) k)`. -/
theorem stateOfFwd_mul_exp {f : ℝ} (hf : 0 ≤ f) (k : ℝ) :
    stateOfFwd β (f * Real.exp k) = stateOfFwd β f * Real.exp ((1 - β) * k) := by
  rw [stateOfFwd, stateOfFwd, Real.mul_rpow hf (Real.exp_pos k).le, ← Real.exp_mul, mul_comm k]
  ring

theorem hasDerivAt_stateOfFwd (hβ1 : β < 1) {f : ℝ} (hf : 0 < f) :
    HasDerivAt (stateOfFwd β) (f ^ (-β)) f := by
  have h : 1 - β ≠ 0 := (sub_pos.2 hβ1).ne'
  refine ((Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl hf.ne')).div_const _).congr_deriv ?_
  rw [show 1 - β - 1 = -β by ring]
  field_simp

theorem contDiffAt_stateOfFwd {f : ℝ} (hf : 0 < f) : ContDiffAt ℝ 2 (stateOfFwd β) f :=
  (contDiffAt_id.rpow_const_of_ne hf.ne').div_const _

/-- **The drift of the state** is `-b v² / X` when the forward has no drift and noise `v F ^ β`. -/
theorem stateOfFwd_drift (hβ1 : β < 1) {f : ℝ} (hf : 0 < f) (v : ℝ) :
    f ^ (-β) * 0 + 1 / 2 * (-β * f ^ (-β - 1)) * (v * f ^ β) ^ 2
      = -(singularDrift β * v ^ 2 / stateOfFwd β f) := by
  have h : 1 - β ≠ 0 := (sub_pos.2 hβ1).ne'
  have h1 : f ^ (-β - 1) * (f ^ β * f ^ β) * f ^ (1 - β) = 1 := by
    rw [← Real.rpow_add hf, ← Real.rpow_add hf, ← Real.rpow_add hf]
    ring_nf
    exact Real.rpow_zero f
  have h2 : f ^ (1 - β) ≠ 0 := (Real.rpow_pos_of_pos hf _).ne'
  rw [stateOfFwd, singularDrift]
  field_simp
  linear_combination (-β * v ^ 2) * h1

/-- The forward as a function of `X = F ^ (1 - β) / (1 - β)`. -/
def fwdOfState (β x : ℝ) : ℝ := ((1 - β) * x) ^ (1 / (1 - β))

/-- The two coordinates are inverse to each other on the nonnegative forwards. -/
theorem fwdOfState_stateOfFwd (hβ1 : β < 1) {f : ℝ} (hf : 0 ≤ f) :
    fwdOfState β (stateOfFwd β f) = f := by
  have h : 1 - β ≠ 0 := (sub_pos.2 hβ1).ne'
  rw [fwdOfState, stateOfFwd, mul_div_cancel₀ _ h, ← Real.rpow_mul hf, mul_one_div_cancel h,
    Real.rpow_one]

end MathFinLib.SABR
