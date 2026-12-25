/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoDifferential
public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableItoFormula

/-!
# The product rule for an exponential and an Itô process

For an Itô process `Y = y + ∫ a dt + ∫ H dW` and a real number `c`, the process `e^{ct} Y_t` has the
drift `c e^{ct} Y_t + e^{ct} a_t` and the noise coefficient `e^{ct} H_t`. With `c = −r` this is the
equation of a price discounted at the rate `r`.

`HasItoDifferential.mul` gives the rule for a filtration that contains the null sets. Here the
filtration need not contain them, `a` is continuous, and the equation is stated with the time
integral `driftPath` and the local integral `localItoMod`.

## Main results

* `ae_exp_mul_eq`: the product rule, almost surely at all times up to the horizon.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII],
  §4.6 (the product rule)

## Tags

Itô process, product rule, discounting, stochastic integral, MSC 60H05
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open MathFinLib.AdaptedDrift (driftPath)
open scoped NNReal

namespace MathFinLib.FilteredIto

open CommonIto CommonNoise LocalIto

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- **The product rule for `e^{ct}` and an Itô process** `Y = y + ∫ a dt + ∫ H dW`:
`e^{ct} Y_t = y + ∫₀ᵗ (c e^{cs} Y_s + e^{cs} a_s) ds + ∫₀ᵗ e^{cs} H_s dW_s`, almost surely at all
times `t ≤ T`. The filtration need not contain the null sets. -/
theorem ae_exp_mul_eq (hW : IsFilteredPreBrownian W ℱ μ) (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    {a H : ℝ≥0 → Ω → ℝ} (ha : StronglyAdapted ℱ a) (hac : ∀ ω, Continuous fun t ↦ a t ω)
    (hH : PathwiseSquareIntegrable ℱ T H) (c y : ℝ)
    (hG : PathwiseSquareIntegrable ℱ T fun s ω ↦ Real.exp (c * s) * H s ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, Real.exp (c * t) * (y + driftPath a t ω + localItoMod hW hH t ω)
      = y + driftPath (fun s ω ↦ Real.exp (c * s) * a s ω
          + (y + driftPath a s ω + localItoMod hW hH s ω) * (c * Real.exp (c * s))) t ω
        + localItoMod hW hG t ω := by
  have hB := IsBrownianFamily.singleton hW
  have hBc : ∀ (_ : Unit) ω, Continuous fun t ↦ W t ω := fun _ ↦ hWc
  have hY : HasItoDifferential hB T (fun t ω ↦ y + driftPath a t ω + localItoMod hW hH t ω) a
      fun _ ↦ H := .of_eq (x := fun _ ↦ y) measurable_const
    (.of_continuousOn (StronglyAdapted.isStronglyPredictable_of_leftContinuous ha
      fun ω _ ↦ (hac ω).continuousWithinAt) fun ω ↦ (hac ω).continuousOn)
    (fun _ ↦ hH) (fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
    (ae_of_all _ fun ω t _ ↦ by rw [Fintype.sum_unique])
  have hle (t : ℝ≥0) : ℱ t ≤ ItoLocalMartingale.nullAugmentation ℱ μ t := le_sup_left
  have hG' := hG.mono_filtration hle
  obtain ⟨x, a', σ', hσ', -, -, -, hae, hσe, he⟩ := HasItoDifferential.mul hBc le_sup_right
    ((HasItoDifferential.exp_mul hB hBc T c).nullAugmentation hBc) (hY.nullAugmentation hBc)
  have hW' := hB.nullAugmentation.filtered ()
  filter_upwards [he, hae, localItoMod_congr hW' hWc hG' (hσ' ()) ((hσe ()).mono fun ω h ↦
      h.mono fun s hs ↦ by rw [hs]; ring),
    localItoMod_eq_of_le_filtration hle hW hW' hWc hG hG', localItoMod_zero_ae hW hWc hH,
    localItoMod_zero_ae hW hWc hG] with ω h1 h2 h3 h4 h5 h6 t ht
  have e (t : ℝ≥0) (ht : t ≤ T) := h1 t ht
  simp only [Fintype.sum_unique] at e
  have hx : y = x ω := by
    have := e 0 zero_le
    rw [show (default : Unit) = () from rfl, h3 0 zero_le, h4 0 zero_le, h5, h6] at this
    simpa [driftPath] using this
  simp only [zero_mul, Finset.sum_const_zero, add_zero] at h2
  rw [e t ht, show (default : Unit) = () from rfl, h3 t ht, h4 t ht, ← hx]
  congr 2
  exact driftPath_congr_ae h2 ht

end MathFinLib.FilteredIto
