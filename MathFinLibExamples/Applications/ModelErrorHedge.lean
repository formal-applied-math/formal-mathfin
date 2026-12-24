/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# A small error in the price model makes a small error in the gain

A desk hedges with a model. The true price of the asset is `S`, the model says `Sₙ`. Both may jump.
The desk computes the gain of a predictable holding with the model price. How far is it from the
gain on the true price?

If the model prices tend to `S` in the semimartingale topology, then the largest difference of the
gains up to `T` tends to `0` in probability, because in this topology the stochastic integral is
continuous in the integrator (`gain_error_of_tendstoEmery`). It would not be enough that the largest
distance between the prices tends to `0`: the error of the price can be small and still move up and
down so often that the gain on it is large.

An instance is a model with one mispriced factor: `Sₙ = S + aₙ F`, where `aₙ` measures how much
the factor `F` is mispriced, and `aₙ → 0` (`gain_error_of_small_model_error`).

The holding is locally bounded and the same in both models. If the desk also computes the holding
with the model, the error of the holding comes in addition. There is no rate of convergence.

## Main results

* `gain_error_of_tendstoEmery`: the error of the gain tends to `0`, uniformly up to `T`.
* `gain_error_of_small_model_error`: the case of one mispriced factor.

## References

* [M. Émery, *Une topologie sur l'espace des semimartingales*][Emery1979]

## Tags

model risk, hedging, semimartingale topology, stochastic integral, jump, JEL G13, MSC 60H05
-/

@[expose] public section

namespace MathFinLib.Examples.ModelErrorHedge

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] {S F : ℝ≥0 → Ω → ℝ} {H : ℝ≥0 × Ω → ℝ}

/-- **Small model errors make small errors of the gain.** Let the model prices `Sₙ` tend to the true
price `S` in the semimartingale topology, all of them integrators. For one predictable locally
bounded holding `H`, the largest difference up to `T` between the gain in the model and the true
gain tends to `0` in probability. -/
theorem gain_error_of_tendstoEmery {Sn : ℕ → ℝ≥0 → Ω → ℝ} (hSn : ∀ n, IsIntegrator 𝓕 P (Sn n))
    (hS : IsIntegrator 𝓕 P S) (h : TendstoEmery 𝓕 P Sn atTop S)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : IsLocallyBounded 𝓕 P H) (T : ℝ≥0) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ε ≤ supUpTo T (stochInt 𝓕 P (Sn n) H - stochInt 𝓕 P S H) ω})
      atTop (𝓝 0) :=
  (h.stochInt_integrator hSn hS hH hb).tendstoUcp T ε hε

/-- **One mispriced factor.** The true price is `S` and the model price is `S + aₙ F`, where `F` is
a mispriced factor (jumps allowed) and `aₙ → 0`. For one predictable locally bounded holding, the
largest difference up to `T` between the gain in the model and the true gain tends to `0` in
probability. -/
theorem gain_error_of_small_model_error (hS : IsIntegrator 𝓕 P S) (hF : IsIntegrator 𝓕 P F)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : IsLocallyBounded 𝓕 P H) (T : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ε ≤ supUpTo T
      (stochInt 𝓕 P (S + a n • F) H - stochInt 𝓕 P S H) ω}) atTop (𝓝 0) :=
  gain_error_of_tendstoEmery (fun n ↦ hS.add (hF.const_smul (a n))) hS
    (by simpa using (tendstoEmery_const S).add (hF.tendstoEmery_smul ha)) hH hb T hε

end MathFinLib.Examples.ModelErrorHedge
