/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Optimality.ContactRuleOptimality
public import MathFinLib.Models.BlackScholes.American.Stopping.Verification.OptimalStoppedMartingale

/-! # Martingale and stopped mean-value property at canonical first contact

These are properties of the constructed stopping value. Classical regularity,
smooth fit and the PDE are not assumptions.

## Main results

* `brownianUsualCanonicalContactRule_value_preserving`: for `0 ≤ k`, the expected discounted
  canonical price at the first-contact time equals its expected initial value.
* `brownianUsualCanonicalContactRule_martingale`: for `0 ≤ k`, the discounted canonical price
  stopped at the first-contact time is a martingale for the usual Brownian filtration.
* `canonicalPrice_contact_meanValue`: for `0 ≤ k` and any stopping rule `η` on the usual
  Brownian space, the expected discounted canonical price at `η` capped at first contact equals
  `canonicalPrice k h x T`.

## Tags

first contact, stopped martingale, mean-value property, optimal stopping, American put, MSC 60G40,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

theorem brownianUsualCanonicalContactRule_value_preserving {k h : ℝ} (hk : 0 ≤ k)
    (x : ℝ) (T : ℝ≥0) :
    (∫ ω, canonicalDiscountedPrice k h x T (brownianUsualCanonicalContactTime (h := h) hk x T ω) ω
      ∂completedMeasure gaussianLimit) =
      ∫ ω, canonicalDiscountedPrice k h x T 0 ω ∂completedMeasure gaussianLimit := by
  let μ := completedMeasure gaussianLimit
  have hinit : canonicalDiscountedPrice k h x T 0 =ᵐ[μ] fun _ => canonicalPrice k h x (T : ℝ) :=
    canonicalDiscountedPrice_initial k h x T
  have hopt := brownianUsualCanonicalContactRule_optimal (h := h) hk x T
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  let τ := brownianUsualCanonicalContactRule (h := h) hk x T
  have hc (ω : ℝ≥0 → ℝ) : canonicalDiscountedPrice k h x T (τ.time ω) ω =
      putReward brownian 1 k h (Real.sqrt 2) (Real.exp x) τ.time ω := by
    exact canonicalContactRule_contact hk brownianUsual_adapted continuous_brownian x T ω
  change (∫ ω, canonicalDiscountedPrice k h x T (τ.time ω) ω ∂μ) = _
  rw [integral_congr_ae (Eventually.of_forall hc),integral_congr_ae hinit]
  simp only [integral_const,probReal_univ,one_smul]
  convert! hopt using 1

theorem brownianUsualCanonicalContactRule_martingale {k h : ℝ} (hk : 0 ≤ k) (x : ℝ) (T : ℝ≥0) :
    Martingale (fun t ω => canonicalDiscountedPrice k h x T
      (min t (brownianUsualCanonicalContactTime (h := h) hk x T ω)) ω)
      brownianUsualFiltration (completedMeasure gaussianLimit) := by
  let μ := completedMeasure gaussianLimit
  have hopt := brownianUsualCanonicalContactRule_value_preserving (h := h) hk x T
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  have hh := stopped_martingale_of_expected_value_eq (P := μ)
    (canonicalDiscountedPrice_usual_supermartingale hk x T)
    (canonicalDiscountedPrice_continuous hk x T) (canonicalDiscountedPrice_bound hk x T)
    (brownianUsualCanonicalContactRule (h := h) hk x T) hopt
  convert! hh using 1

/-- Mean-value identity at any bounded observation rule, capped at first contact. -/
theorem canonicalPrice_contact_meanValue {k h : ℝ} (hk : 0 ≤ k) (x : ℝ) (T : ℝ≥0)
    (η : @StoppingRule (ℝ≥0 → ℝ) (completedMeasurableSpace gaussianLimit) ℝ≥0 _
        brownianUsualFiltration T) :
    (∫ ω, canonicalDiscountedPrice k h x T
      (min (@StoppingRule.time _ (completedMeasurableSpace gaussianLimit) ℝ≥0 _
          brownianUsualFiltration T η ω)
        (brownianUsualCanonicalContactTime (h := h) hk x T ω)) ω ∂completedMeasure gaussianLimit) =
      canonicalPrice k h x (T : ℝ) := by
  let μ := completedMeasure gaussianLimit
  have hinit : canonicalDiscountedPrice k h x T 0 =ᵐ[μ] fun _ => canonicalPrice k h x (T : ℝ) :=
    canonicalDiscountedPrice_initial k h x T
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  have hh := expected_stoppedValue_eq_initial (P := μ)
    (brownianUsualCanonicalContactRule_martingale (h := h) hk x T)
    (fun ω =>
        (canonicalDiscountedPrice_continuous hk x T ω).comp (continuous_id.min continuous_const))
    (fun t ω => canonicalDiscountedPrice_bound hk x T _ ω) η
  simp only [zero_min] at hh
  rw [integral_congr_ae hinit] at hh
  simpa only [integral_const,probReal_univ,one_smul] using hh

end MathFinLib.BlackScholes.AmericanPut.Stopping
