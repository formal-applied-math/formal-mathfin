/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Jumps.JumpDiffusionLevy
public import MathFinLib.Probability.Laws.ExponentialMGF

/-!
# Kou's double-exponential jump-diffusion

Kou's jump-diffusion keeps Merton's structure, a Brownian part and Poisson jump times, and
replaces the Gaussian log-jump by an asymmetric double-exponential one: with probability `p` the
jump is `Exp(η₁)` (up), with probability `1 − p` it is `−Exp(η₂)` (down)
(`kouJumpLaw p η₁ η₂`). Its moment-generating function is explicit and finite on the strip
`−η₂ < u < η₁` (`integral_exp_mul_kouJumpLaw`):

  `𝔼[e^{uJ}] = p η₁/(η₁ − u) + (1 − p) η₂/(η₂ + u)`.

The upward rate must satisfy `η₁ > 1`, so that the price multiplier `e^J` is integrable. The
discounted price of the jump-diffusion with these jumps is a martingale exactly at the compensated
drift `b = r − σ²/2 − Λζ`, with the Kou compensator
`ζ = 𝔼[e^J] − 1 = p η₁/(η₁ − 1) + (1 − p) η₂/(η₂ + 1) − 1` (`kouCompensator`,
`JumpDiffusionProcess.martingale_iff_kou`), and the log-return over a period `τ` has the
exponential moment `e^{κ(u)τ}` with the closed-form Laplace exponent
`κ(u) = bu + σ²u²/2 + Λ(p η₁/(η₁ − u) + (1 − p) η₂/(η₂ + u) − 1)`
(`jumpDiffusionExponent_kou`, `integral_exp_mul_jumpDiffusionIncrementLaw_kou`).

The jump-diffusion with these jumps exists for every rate `Λ`
(`exists_jumpDiffusionProcess`). Kou's closed form for the option price, a series over the
number of jumps whose terms involve the Hh function, is not proved: only the jump law, its moment
generating function, the risk-neutral drift and the Laplace exponent are.

## Main definitions

* `kouJumpLaw p η₁ η₂`: Kou's double-exponential jump law.
* `kouCompensator p η₁ η₂`: `𝔼[e^J] − 1` for it.

## Main results

* `integral_exp_mul_kouJumpLaw`: the moment-generating function on the strip `−η₂ < u < η₁`.
* `integral_exp_kouJumpLaw`: `𝔼[e^J] = 1 + ζ`.
* `JumpDiffusionProcess.martingale_iff_kou`: the discounted price is a martingale exactly at the
  compensated drift `r − σ²/2 − Λζ`.
* `jumpDiffusionExponent_kou`: the Laplace exponent of the Kou jump-diffusion.

## References

* [Cont and Tankov, *Financial Modelling with Jump Processes*][ContTankov2004], Ch. 4
* [S. G. Kou, *A jump-diffusion model for option pricing*][Kou2002]

## Tags

Kou jump-diffusion, double-exponential jumps, moment generating function, risk-neutral
compensator, option pricing with jumps, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- **Kou's double-exponential jump law**: with probability `p` the jump is `Exp(η₁)`, with
probability `1 − p` it is `−Exp(η₂)`. -/
noncomputable def kouJumpLaw (p η₁ η₂ : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • expMeasure η₁ + ENNReal.ofReal (1 - p) • (expMeasure η₂).map Neg.neg

/-- The Kou compensator `𝔼[e^J] − 1 = p η₁/(η₁ − 1) + (1 − p) η₂/(η₂ + 1) − 1` of the
double-exponential jump law. -/
noncomputable def kouCompensator (p η₁ η₂ : ℝ) : ℝ :=
  p * (η₁ / (η₁ - 1)) + (1 - p) * (η₂ / (η₂ + 1)) - 1

variable {p η₁ η₂ : ℝ}

/-- Kou's jump law is a probability measure for `0 ≤ p ≤ 1` and positive rates. -/
lemma isProbabilityMeasure_kouJumpLaw (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (h₁ : 0 < η₁) (h₂ : 0 < η₂) :
    IsProbabilityMeasure (kouJumpLaw p η₁ η₂) := by
  haveI := isProbabilityMeasure_expMeasure h₁
  haveI := isProbabilityMeasure_expMeasure h₂
  refine ⟨?_⟩
  rw [kouJumpLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ, measure_univ,
    measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add hp₀ (sub_nonneg.2 hp₁)]
  simp

/-- **The moment-generating function of Kou's jump law**: for `−η₂ < u < η₁`, `e^{uJ}` is
integrable and `𝔼[e^{uJ}] = p η₁/(η₁ − u) + (1 − p) η₂/(η₂ + u)`: the up-jump has the exponential
moment `η₁/(η₁ − u)` and the down-jump, a negated exponential, `η₂/(η₂ + u)`. -/
theorem integral_exp_mul_kouJumpLaw (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (h₁ : 0 < η₁) (h₂ : 0 < η₂)
    {u : ℝ} (hu₁ : u < η₁) (hu₂ : -η₂ < u) :
    Integrable (fun x ↦ rexp (u * x)) (kouJumpLaw p η₁ η₂) ∧
      ∫ x, rexp (u * x) ∂(kouJumpLaw p η₁ η₂)
        = p * (η₁ / (η₁ - u)) + (1 - p) * (η₂ / (η₂ + u)) := by
  have hA : Integrable (fun x ↦ rexp (u * x)) (expMeasure η₁) :=
    integrable_exp_mul_expMeasure h₁ hu₁
  have hneg : (fun x : ℝ ↦ rexp (u * -x)) = fun x ↦ rexp (-u * x) := by
    funext x
    ring_nf
  have hB' : Integrable (fun x ↦ rexp (u * -x)) (expMeasure η₂) := by
    rw [hneg]
    exact integrable_exp_mul_expMeasure h₂ (by linarith)
  have hB : Integrable (fun x ↦ rexp (u * x)) ((expMeasure η₂).map Neg.neg) :=
    (integrable_map_measure (by fun_prop) measurable_neg.aemeasurable).2 hB'
  have hA' := hA.smul_measure (c := ENNReal.ofReal p) ENNReal.ofReal_ne_top
  have hB'' := hB.smul_measure (c := ENNReal.ofReal (1 - p)) ENNReal.ofReal_ne_top
  refine ⟨hA'.add_measure hB'', ?_⟩
  have e1 : ∫ x, rexp (u * x) ∂(expMeasure η₁) = η₁ / (η₁ - u) := mgf_id_expMeasure h₁ hu₁
  have e2 : ∫ x, rexp (u * x) ∂((expMeasure η₂).map Neg.neg) = η₂ / (η₂ + u) := by
    rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
    show ∫ x, rexp (u * -x) ∂(expMeasure η₂) = _
    rw [hneg]
    exact (mgf_id_expMeasure h₂ (t := -u) (by linarith)).trans (by rw [sub_neg_eq_add])
  rw [kouJumpLaw, integral_add_measure hA' hB'', integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal (sub_nonneg.2 hp₁), e1, e2, smul_eq_mul,
    smul_eq_mul]

/-- **The compensator of Kou's jump law**: for `η₁ > 1`, `𝔼[e^J] = 1 + ζ`, with `ζ` the Kou
compensator `p η₁/(η₁ − 1) + (1 − p) η₂/(η₂ + 1) − 1`. -/
theorem integral_exp_kouJumpLaw (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (h₁ : 1 < η₁) (h₂ : 0 < η₂) :
    Integrable rexp (kouJumpLaw p η₁ η₂) ∧
      ∫ x, rexp x ∂(kouJumpLaw p η₁ η₂) = 1 + kouCompensator p η₁ η₂ := by
  obtain ⟨hint, hval⟩ := integral_exp_mul_kouJumpLaw hp₀ hp₁ (zero_lt_one.trans h₁) h₂ h₁
    (by linarith : -η₂ < 1)
  simp only [one_mul] at hint hval
  exact ⟨hint, by rw [hval, kouCompensator]; ring⟩

/-- **The Laplace exponent of the Kou jump-diffusion** on the strip `−η₂ < u < η₁`:
`κ(u) = bu + σ²u²/2 + Λ(p η₁/(η₁ − u) + (1 − p) η₂/(η₂ + u) − 1)`. -/
theorem jumpDiffusionExponent_kou (b σ : ℝ) (Λ : ℝ≥0) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (h₁ : 0 < η₁) (h₂ : 0 < η₂) {u : ℝ} (hu₁ : u < η₁) (hu₂ : -η₂ < u) :
    jumpDiffusionExponent b σ Λ (kouJumpLaw p η₁ η₂) u
      = b * u + σ ^ 2 * u ^ 2 / 2
        + Λ * (p * (η₁ / (η₁ - u)) + (1 - p) * (η₂ / (η₂ + u)) - 1) := by
  rw [jumpDiffusionExponent, (integral_exp_mul_kouJumpLaw hp₀ hp₁ h₁ h₂ hu₁ hu₂).2]

/-- **The exponential moment of the Kou jump-diffusion log-return**: for `−η₂ < u < η₁`,
`∫ e^{uy} d(law over τ) = e^{κ(u)τ}` with the closed-form Laplace exponent
(`jumpDiffusionExponent_kou`). -/
theorem integral_exp_mul_jumpDiffusionIncrementLaw_kou (b σ : ℝ) (Λ : ℝ≥0) (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) (h₁ : 0 < η₁) (h₂ : 0 < η₂) {u : ℝ} (hu₁ : u < η₁) (hu₂ : -η₂ < u)
    (τ : ℝ≥0) :
    ∫ y, rexp (u * y) ∂(jumpDiffusionIncrementLaw b σ Λ (kouJumpLaw p η₁ η₂) τ)
      = rexp ((b * u + σ ^ 2 * u ^ 2 / 2
        + Λ * (p * (η₁ / (η₁ - u)) + (1 - p) * (η₂ / (η₂ + u)) - 1)) * τ) := by
  haveI := isProbabilityMeasure_kouJumpLaw hp₀ hp₁ h₁ h₂
  rw [integral_exp_const_mul_jumpDiffusionIncrementLaw b σ Λ
    (integral_exp_mul_kouJumpLaw hp₀ hp₁ h₁ h₂ hu₁ hu₂).1 τ,
    jumpDiffusionExponent_kou b σ Λ hp₀ hp₁ h₁ h₂ hu₁ hu₂]

/-- **The risk-neutral drift of the Kou jump-diffusion.** For a jump-diffusion with Kou's
double-exponential jumps (`η₁ > 1`) and `S₀ ≠ 0`, the discounted price `e^{−rt}S₀e^{X_t}` is a
martingale if and only if the drift is `b = r − σ²/2 − Λζ`, with `ζ` the Kou compensator
(`kouCompensator`): the case of `JumpDiffusionProcess.martingale_iff` for this jump law. -/
theorem JumpDiffusionProcess.martingale_iff_kou {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {b σ : ℝ} {Λ : ℝ≥0}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (h₁ : 1 < η₁) (h₂ : 0 < η₂)
    (h : JumpDiffusionProcess P 𝓕 X b σ Λ (kouJumpLaw p η₁ η₂)) {S_0 : ℝ} (hS_0 : S_0 ≠ 0)
    (r : ℝ) :
    Martingale (fun (t : ℝ≥0) ω ↦ rexp (-r * t) * (S_0 * rexp (X t ω))) 𝓕 P ↔
      b = r - σ ^ 2 / 2 - Λ * kouCompensator p η₁ η₂ := by
  haveI := isProbabilityMeasure_kouJumpLaw hp₀ hp₁ (zero_lt_one.trans h₁) h₂
  obtain ⟨hint, hval⟩ := integral_exp_kouJumpLaw hp₀ hp₁ h₁ h₂
  rw [h.martingale_iff hint hS_0 r, hval, add_sub_cancel_left]

end MathFinLib
