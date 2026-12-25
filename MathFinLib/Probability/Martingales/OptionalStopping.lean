/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Init
public import BrownianMotion.StochasticIntegral.OptionalSampling

/-!
# Optional stopping at an unbounded stopping time

Let `X` be a martingale with right-continuous paths and `τ` a stopping time that is finite almost
surely. The mean of `X` at the time `t ∧ τ` is the mean of `X_0` for every `t`. It passes to the
limit `t → ∞` when the stopped process `(X_{t ∧ τ})_t` is uniformly integrable, and then
`E[X_τ] = E[X_0]`. A stopped process that is bounded by a constant is the case used most: the
stopping time itself may be unbounded.

Without uniform integrability the conclusion fails. A Brownian motion stopped when it first
reaches `1` starts at `0` and has the value `1` at that time, which is finite almost surely.

## Main results

* `Martingale.integral_stoppedProcess`: `E[X_{t ∧ τ}] = E[X_0]` for every stopping time `τ`.
* `Martingale.integral_stoppedValue_of_uniformIntegrable`: `X_τ` is integrable and
  `E[X_τ] = E[X_0]` when `τ` is finite almost surely and the stopped process is uniformly
  integrable.
* `Martingale.integral_stoppedValue_of_bounded`: the case of a bounded stopped process.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], Theorem 1.12

## Tags

optional stopping, optional sampling, stopping time, uniform integrability, martingale, MSC 60G40,
MSC 60G44
-/

@[expose] public section

namespace MeasureTheory

open Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {𝓕 : Filtration ℝ≥0 mΩ}
  {X : ℝ≥0 → Ω → E} {τ : Ω → WithTop ℝ≥0}

/-- **A stopped martingale keeps its mean**: `E[X_{t ∧ τ}] = E[X_0]` at every time `t`, for every
stopping time `τ`. -/
theorem Martingale.integral_stoppedProcess (hX : Martingale X 𝓕 P)
    (hc : ∀ ω, IsRightContinuous (X · ω)) (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) :
    ∫ ω, MeasureTheory.stoppedProcess X τ t ω ∂P = ∫ ω, X 0 ω ∂P := by
  have h := (hX.stoppedProcess hc hτ).setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
  have h0 : MeasureTheory.stoppedProcess X τ 0 = X 0 :=
    funext fun ω ↦ stoppedProcess_eq_of_le bot_le
  rw [setIntegral_univ, setIntegral_univ, h0] at h
  exact h.symm

/-- **Optional stopping for a uniformly integrable stopped process.** If `τ` is finite almost
surely and `(X_{t ∧ τ})_t` is uniformly integrable, then `X_τ` is integrable and
`E[X_τ] = E[X_0]`. The stopping time need not be bounded. -/
theorem Martingale.integral_stoppedValue_of_uniformIntegrable (hX : Martingale X 𝓕 P)
    (hc : ∀ ω, IsRightContinuous (X · ω)) (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hui : UniformIntegrable (MeasureTheory.stoppedProcess X τ) 1 P) :
    Integrable (stoppedValue X τ) P ∧ ∫ ω, stoppedValue X τ ω ∂P = ∫ ω, X 0 ω ∂P := by
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ MeasureTheory.stoppedProcess X τ n ω) atTop
      (𝓝 (stoppedValue X τ ω)) := by
    filter_upwards [hfin] with ω hω
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈s⌉₊] with n hn
    refine (stoppedProcess_eq_of_ge ?_).symm
    rw [← hs]
    exact WithTop.coe_le_coe.2 (Nat.ceil_le.1 hn)
  have hui' : UniformIntegrable (fun n : ℕ ↦ MeasureTheory.stoppedProcess X τ n) 1 P := hui.comp _
  have hint : Integrable (stoppedValue X τ) P := hui'.integrable_of_ae_tendsto hlim
  refine ⟨hint, tendsto_nhds_unique (tendsto_integral_of_L1' _
    (.of_forall fun n : ℕ ↦ (hX.stoppedProcess hc hτ).integrable (n : ℝ≥0))
    (tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hui'.aestronglyMeasurable
      (memLp_one_iff_integrable.2 hint) hui'.unifIntegrable hlim)) ?_⟩
  simp only [hX.integral_stoppedProcess hc hτ]
  exact tendsto_const_nhds

/-- **Optional stopping for a bounded stopped process.** If `τ` is finite almost surely and
`‖X_{t ∧ τ}‖ ≤ C` almost surely at each time `t`, then `E[X_τ] = E[X_0]`. -/
theorem Martingale.integral_stoppedValue_of_bounded (hX : Martingale X 𝓕 P)
    (hc : ∀ ω, IsRightContinuous (X · ω)) (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {C : ℝ} (hC : ∀ t, ∀ᵐ ω ∂P, ‖MeasureTheory.stoppedProcess X τ t ω‖ ≤ C) :
    Integrable (stoppedValue X τ) P ∧ ∫ ω, stoppedValue X τ ω ∂P = ∫ ω, X 0 ω ∂P :=
  hX.integral_stoppedValue_of_uniformIntegrable hc hτ hfin <|
    uniformIntegrable_of_dominated_singleton le_rfl ENNReal.one_ne_top (memLp_const C)
      (fun t ↦ ((hX.stoppedProcess hc hτ).integrable t).aestronglyMeasurable) hC

end MeasureTheory
