/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue
-/
module

public import MathFinLib.Models.StochVol.Heston.LogSpotCharacteristic
public import MathFinLib.Probability.Jumps.CompoundPoissonLaw
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The Bates terminal log-price characteristic function

An actual Heston terminal log-price plus an independent, exponentially compensated
compound-Poisson sum of Gaussian log-jumps has the Heston characteristic function times the
compensated jump factor. For expected jump count `Λ` and log-jump law `N(m, v)`, compensation
subtracts `Λ (exp(m + v / 2) - 1)` from the log-price. Here `v` is the jump variance.

The result is at a fixed deterministic maturity. Independence of the Heston terminal state
and the jump sum is an explicit hypothesis. It does not assert a joint process construction,
discounted-price martingality, or a Fourier-inversion option-pricing theorem.

## Main definitions

* `Bates.jumpFactor`: the compensated Gaussian compound-Poisson characteristic factor.

## Main results

* `Bates.charFun_compensatedJumpLaw`: the factor is the characteristic function of an actual law.
* `Bates.exp_compensatedJumpLaw`: the compensated price multiplier is integrable with mean one.
* `Bates.charFun_add_compensatedJumps`: independence gives the product with any terminal state.
* `Heston.CommonAffineTransform.IsHestonState.charFun_bates`: the explicit Bates formula for a
  Heston state and a compound-Poisson random sum.

## References

* [Bates, *Jumps and Stochastic Volatility: Exchange Rate Processes Implicit in Deutsche Mark
  Options*][Bates1996]
* [Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]
* [Cont and Tankov, *Financial Modelling with Jump Processes*][ContTankov2004], Ch. 3

## Tags

Bates model, stochastic volatility, compound Poisson, characteristic function, jump compensation,
MSC 91G20, MSC 60G51, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathFinLib

namespace Bates

/-- The characteristic factor for a compensated Poisson sum of `N(m, v)` log-jumps,
where `Λ` is the expected jump count and `v` is the log-jump variance. -/
noncomputable def jumpFactor (Λ : ℝ≥0) (m : ℝ) (v : ℝ≥0) (u : ℝ) : ℂ :=
  Complex.exp (Λ * (Complex.exp (u * m * Complex.I - v * u ^ 2 / 2) - 1
    - u * (Real.exp (m + v / 2) - 1) * Complex.I))

/-- The compensated compound-Poisson law has the Bates jump factor. -/
theorem charFun_compensatedJumpLaw (Λ : ℝ≥0) (m : ℝ) (v : ℝ≥0) (u : ℝ) :
    charFun ((compoundPoissonMeasure Λ (gaussianReal m v)).map
      (fun x ↦ x - Λ * (Real.exp (m + v / 2) - 1))) u = jumpFactor Λ m v u := by
  simp_rw [sub_eq_add_neg]
  rw [charFun_map_add_const, charFun_compoundPoissonMeasure, charFun_gaussianReal,
    ← Complex.exp_add]
  unfold jumpFactor
  congr 1
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

/-- Exponentiating the compensated Gaussian compound-Poisson law gives an integrable
price multiplier with mean one. This is a fixed-time normalization. -/
theorem exp_compensatedJumpLaw (Λ : ℝ≥0) (m : ℝ) (v : ℝ≥0) :
    let ν := (compoundPoissonMeasure Λ (gaussianReal m v)).map
      (fun x ↦ x - Λ * (Real.exp (m + v / 2) - 1))
    Integrable Real.exp ν ∧ ∫ x, Real.exp x ∂ν = 1 := by
  have hG : ∫ x, Real.exp x ∂gaussianReal m v = Real.exp (m + v / 2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := m) (v := v)) 1
  have hP := integral_exp_mul_compoundPoissonMeasure Λ (gaussianReal m v)
    (integrable_exp_mul_gaussianReal (μ := m) (v := v) 1)
  simp only [one_mul] at hP
  have he : ∫ x, Real.exp x ∂((compoundPoissonMeasure Λ (gaussianReal m v)).map
      (fun x ↦ x - Λ * (Real.exp (m + v / 2) - 1))) = 1 := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp_rw [Real.exp_sub]
    rw [integral_div, hP, hG, div_self (Real.exp_ne_zero _)]
  exact ⟨integrable_of_integral_eq_one he, he⟩

/-- Adding an independent, exponentially compensated Gaussian compound-Poisson sum multiplies
the terminal characteristic function by the Bates jump factor. -/
theorem charFun_add_compensatedJumps
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {H Y : Ω → ℝ} (hH : AEMeasurable H Q) {Λ : ℝ≥0} {m : ℝ} {v : ℝ≥0}
    (hY : HasLaw Y (compoundPoissonMeasure Λ (gaussianReal m v)) Q)
    (hind : IndepFun H Y Q) (u : ℝ) :
    charFun (Q.map (fun ω ↦ H ω + Y ω - Λ * (Real.exp (m + v / 2) - 1))) u
      = charFun (Q.map H) u * jumpFactor Λ m v u := by
  let c : ℝ := Λ * (Real.exp (m + v / 2) - 1)
  have hYc : HasLaw (fun ω ↦ Y ω - c)
      ((compoundPoissonMeasure Λ (gaussianReal m v)).map (fun y ↦ y - c)) Q :=
    HasLaw.fun_comp (Y := fun y : ℝ ↦ y - c) ⟨by fun_prop, rfl⟩ hY
  have hi : IndepFun H (fun ω ↦ Y ω - c) Q :=
    hind.comp (φ := id) (ψ := fun y : ℝ ↦ y - c) measurable_id (by fun_prop)
  have hf := congrFun (hi.charFun_map_fun_add_eq_mul hH hYc.aemeasurable) u
  simp only [Pi.mul_apply] at hf
  rw [hYc.map_eq, charFun_compensatedJumpLaw] at hf
  simpa only [c, add_sub_assoc] using hf

/-- At zero expected jump count the Bates factor is one. -/
@[simp] theorem jumpFactor_zero (m : ℝ) (v : ℝ≥0) (u : ℝ) : jumpFactor 0 m v u = 1 := by
  simp [jumpFactor]

/-- At zero frequency the Bates factor is normalized to one. -/
@[simp] theorem jumpFactor_zero_frequency (Λ : ℝ≥0) (m : ℝ) (v : ℝ≥0) :
    jumpFactor Λ m v 0 = 1 := by
  simp [jumpFactor]

end Bates

namespace Heston.CommonAffineTransform

open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise

/-- The Bates characteristic function at a fixed maturity, derived from an actual Heston
state and an independent Poisson sum of Gaussian log-jumps, with the exponential compensator.
The Heston factor uses its principal-square-root, principal-logarithm trap formula. -/
theorem IsHestonState.charFun_bates
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 mΩ} {B Z : ℝ≥0 → Ω → ℝ} {hP : IsBrownianFamily ![B, Z] ℱ Q}
    {T : ℝ≥0} {p : Parameters} {hρ : |p.rho| ≤ 1} {x₀ v₀ : ℝ} {X V : ℝ≥0 → Ω → ℝ}
    (hS : IsHestonState hP T p hρ x₀ v₀ X V)
    (hBc : ∀ ω, Continuous (fun s ↦ B s ω)) (hZc : ∀ ω, Continuous (fun s ↦ Z s ω))
    (hξ : 0 < p.xi) (hκ : 0 ≤ p.kappa) (hθ : 0 ≤ p.theta) (hv : 0 ≤ v₀)
    {intensity : ℝ≥0} {m : ℝ} {v : ℝ≥0} {N : Ω → ℕ} {J : ℕ → Ω → ℝ}
    (hJ : IsCompoundPoisson Q (intensity * T) N J)
    (hJlaw : HasLaw (J 0) (gaussianReal m v) Q)
    (hind : IndepFun (X T) (compoundSum N J) Q) (u : ℝ) :
    charFun (Q.map (fun ω ↦ X T ω + compoundSum N J ω
      - (intensity * T : ℝ≥0) * (Real.exp (m + v / 2) - 1))) u
      = hestonTrapTransform (p.r - p.q) p.kappa p.theta p.xi p.rho (Complex.I * u)
          (hestonDisc p.kappa p.xi p.rho (Complex.I * u)).sqrt T 0 x₀ v₀
        * Bates.jumpFactor (intensity * T) m v u := by
  have hX : Measurable (X T) :=
    ((CommonClock.contProcess_of_predictable hS.predX hS.contX).adapted T).mono
      (ℱ.le T) le_rfl
  have hsum : HasLaw (compoundSum N J)
      (compoundPoissonMeasure (intensity * T) (gaussianReal m v)) Q := by
    simpa only [hJlaw.map_eq] using hJ.hasLaw_compoundSum
  rw [Bates.charFun_add_compensatedJumps hX.aemeasurable hsum hind,
    hS.charFun_logSpot_trap hBc hZc hξ hκ hθ hv]

end Heston.CommonAffineTransform

end MathFinLib
