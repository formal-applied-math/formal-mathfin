/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Models.Jumps.JumpDiffusionMoments
public import MathFin.Models.Jumps.Market
public import MathFin.Models.ModelFree.CarrMadanLaw

/-!
# Carr–Madan replication of the log contract under the jump-diffusion law

The log contract `log S_τ` of a jump-diffusion price `S_τ = Se^Y`, with `Y` of the log-return law
over `τ` (`jumpDiffusionIncrementLaw`), is replicated by cash, a forward and a strip of options over
all strikes: `integral_log_eq_strip` applied to the law of the price. The options' prices are those
of the jump-diffusion market (`JumpDiffusion.market`) under the reference law, the jump-diffusion
put and call price functions (`jumpDiffusionPutPrice_eq_price_market`,
`jumpDiffusionCallPrice_eq_price_market`), whose expected payoffs are `e^{rτ}` times the prices, and
the left side is the mean log-return `(b + Λ𝔼[J])τ` of `JumpDiffusionMoments.lean`. With jumps the
strip does not reproduce the variance `σ²τ`: the variance swap's jump bias of
`JumpDiffusionVarianceSwap.lean` is the difference.

## Main results

* `integral_log_eq_strip_jumpDiffusion`: for `S, κ > 0`, a jump law with exponential moments near
  `0` and `𝔼[e^J] < ∞`,
  `log S + (b + Λ𝔼[J])τ = log κ + κ⁻¹ (S·e^{(b + σ²/2 + Λ(𝔼[e^J] − 1))τ} − κ)
    − e^{rτ} ∫_{(0, κ]} K⁻² P(S, K) dK − e^{rτ} ∫_{(κ, ∞)} K⁻² C(S, K) dK`,
  with `P` and `C` the prices of the European put and call in the jump-diffusion market at the
  rate `r` under the reference law (the jump-diffusion price functions).

## References

* [Carr and Madan (2001)][CarrMadan2001]
* [Demeterfi, Derman, Kamal and Zou, *More than you ever wanted to know about volatility
  swaps*][DemeterfiDermanKamalZou1999]
* [Cont and Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]

## Tags

jump-diffusion, log contract, static replication, Carr–Madan formula, variance swap, strip of
options, JEL G13, MSC 91G20
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Set Real MathFin.Contracts
open scoped NNReal

/-- **The log contract of a jump-diffusion price as a strip of options.** For `S > 0`, `κ > 0`, a
jump law with exponential moments near `0` and `𝔼[e^J] < ∞`, and any rate `r`, the price law
`Se^Y` (`Y` of the log-return law over `τ`) is carried by `(0, ∞)` with `id` and `log` integrable,
so `integral_log_eq_strip` applies, its strips being integrable because the log contract is
(`integrable_log_iff_integrableOn_strip`):

`log S + (b + Λ𝔼[J])τ = log κ + κ⁻¹ (S·e^{(b + σ²/2 + Λ(𝔼[e^J] − 1))τ} − κ)
  − e^{rτ} ∫_{(0, κ]} K⁻² P(S, K) dK − e^{rτ} ∫_{(κ, ∞)} K⁻² C(S, K) dK`,

with `P(S, K)` and `C(S, K)` the market's prices of the put and the call under the reference law
(`jumpDiffusionPutPrice_eq_price_market`, `jumpDiffusionCallPrice_eq_price_market`). The mean
log-return is `(b + Λ𝔼[J])τ` (`integral_id_jumpDiffusionIncrementLaw`), the mean price
`S·e^{(b + σ²/2 + Λ(𝔼[e^J] − 1))τ}` (`integral_exp_jumpDiffusionIncrementLaw`), and the expected
payoffs of the puts and calls are the prices times `e^{rτ}`. -/
theorem integral_log_eq_strip_jumpDiffusion (b σ : ℝ) (Λ : ℝ≥0) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : 0 ∈ interior (integrableExpSet id ν))
    (hE : Integrable rexp ν) {S κ : ℝ} (hS : 0 < S) (hκ : 0 < κ) (r : ℝ) (τ : ℝ≥0) :
    Real.log S + (b + Λ * ∫ x, x ∂ν) * τ
      = Real.log κ + κ⁻¹ * (S * rexp ((b + σ ^ 2 / 2 + Λ * (∫ x, rexp x ∂ν - 1)) * τ) - κ)
        - rexp (r * τ) * (∫ K in Ioc 0 κ, (K ^ 2)⁻¹ *
            (JumpDiffusion.market b σ Λ ν S r τ).price (jumpDiffusionIncrementLaw b σ Λ ν τ)
              (europeanPut K τ))
        - rexp (r * τ) * ∫ K in Ioi κ, (K ^ 2)⁻¹ *
            (JumpDiffusion.market b σ Λ ν S r τ).price (jumpDiffusionIncrementLaw b σ Λ ν τ)
              (europeanCall K τ) := by
  have hf : Measurable fun y : ℝ ↦ S * rexp y := by fun_prop
  haveI : IsProbabilityMeasure ((jumpDiffusionIncrementLaw b σ Λ ν τ).map fun y ↦ S * rexp y) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hY : Integrable (fun y : ℝ ↦ y) (jumpDiffusionIncrementLaw b σ Λ ν τ) :=
    integrable_of_mem_interior_integrableExpSet
      (zero_mem_interior_integrableExpSet_jumpDiffusionIncrementLaw b σ Λ hν τ)
  have hexp := integrable_exp_jumpDiffusionIncrementLaw b σ Λ hE τ
  have hpos : ∀ᵐ y ∂((jumpDiffusionIncrementLaw b σ Λ ν τ).map fun y ↦ S * rexp y), 0 < y :=
    (ae_map_iff hf.aemeasurable (measurableSet_lt measurable_const measurable_id)).2
      (Filter.Eventually.of_forall fun y ↦ mul_pos hS (exp_pos y))
  have hlogeq (y : ℝ) : Real.log (S * rexp y) = Real.log S + y := by
    rw [Real.log_mul hS.ne' (exp_pos y).ne', Real.log_exp]
  have hid : Integrable (fun y : ℝ ↦ y)
      ((jumpDiffusionIncrementLaw b σ Λ ν τ).map fun y ↦ S * rexp y) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hf.aemeasurable).2
      (hexp.const_mul S)
  have hlog : Integrable Real.log
      ((jumpDiffusionIncrementLaw b σ Λ ν τ).map fun y ↦ S * rexp y) :=
    (integrable_map_measure Real.measurable_log.aestronglyMeasurable hf.aemeasurable).2
      (((integrable_const (Real.log S)).add hY).congr
        (Filter.Eventually.of_forall fun y ↦ (hlogeq y).symm))
  obtain ⟨hP, hC⟩ := (integrable_log_iff_integrableOn_strip hκ hpos hid).1 hlog
  have h := (integral_log_eq_strip hκ hpos hid hP hC).2
  have e0 : ∫ y, Real.log y ∂((jumpDiffusionIncrementLaw b σ Λ ν τ).map fun y ↦ S * rexp y)
      = Real.log S + (b + Λ * ∫ x, x ∂ν) * τ := by
    rw [integral_map hf.aemeasurable Real.measurable_log.aestronglyMeasurable]
    simp_rw [hlogeq]
    rw [integral_add (integrable_const _) hY, integral_const,
      integral_id_jumpDiffusionIncrementLaw b σ Λ hν τ]
    simp
  have e1 : ∫ y, y ∂((jumpDiffusionIncrementLaw b σ Λ ν τ).map fun y ↦ S * rexp y)
      = S * rexp ((b + σ ^ 2 / 2 + Λ * (∫ x, rexp x ∂ν - 1)) * τ) := by
    rw [integral_map hf.aemeasurable measurable_id'.aestronglyMeasurable, integral_const_mul,
      integral_exp_jumpDiffusionIncrementLaw b σ Λ hE τ]
  have e2 (K : ℝ) : ∫ y, max (K - y) 0 ∂((jumpDiffusionIncrementLaw b σ Λ ν τ).map
      fun y ↦ S * rexp y) = rexp (r * τ) * (JumpDiffusion.market b σ Λ ν S r τ).price
        (jumpDiffusionIncrementLaw b σ Λ ν τ) (europeanPut K τ) := by
    rw [integral_map hf.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop)), JumpDiffusion.price_europeanPut_market,
      integral_const_mul, ← mul_assoc, ← Real.exp_add]
    simp [neg_mul]
  have e3 (K : ℝ) : ∫ y, max (y - K) 0 ∂((jumpDiffusionIncrementLaw b σ Λ ν τ).map
      fun y ↦ S * rexp y) = rexp (r * τ) * (JumpDiffusion.market b σ Λ ν S r τ).price
        (jumpDiffusionIncrementLaw b σ Λ ν τ) (europeanCall K τ) := by
    rw [integral_map hf.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop)), JumpDiffusion.price_europeanCall_market,
      integral_const_mul, ← mul_assoc, ← Real.exp_add]
    simp [neg_mul]
  have c2 : ∫ K in Ioc 0 κ, (K ^ 2)⁻¹ * (rexp (r * τ) * (JumpDiffusion.market b σ Λ ν S r τ).price
        (jumpDiffusionIncrementLaw b σ Λ ν τ) (europeanPut K τ))
      = rexp (r * τ) * ∫ K in Ioc 0 κ, (K ^ 2)⁻¹ * (JumpDiffusion.market b σ Λ ν S r τ).price
        (jumpDiffusionIncrementLaw b σ Λ ν τ) (europeanPut K τ) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun K ↦ by ring)
  have c3 : ∫ K in Ioi κ, (K ^ 2)⁻¹ * (rexp (r * τ) * (JumpDiffusion.market b σ Λ ν S r τ).price
        (jumpDiffusionIncrementLaw b σ Λ ν τ) (europeanCall K τ))
      = rexp (r * τ) * ∫ K in Ioi κ, (K ^ 2)⁻¹ * (JumpDiffusion.market b σ Λ ν S r τ).price
        (jumpDiffusionIncrementLaw b σ Λ ν τ) (europeanCall K τ) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun K ↦ by ring)
  simp_rw [e2, e3] at h
  rw [e0, e1, c2, c3] at h
  linarith

end MathFin
