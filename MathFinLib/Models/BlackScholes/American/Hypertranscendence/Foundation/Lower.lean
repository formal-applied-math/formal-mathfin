/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.SmoothComparison
public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.StationaryPutCap

/-!
# A comparison principle on cylinders

In the canonical normalization (strike `1`, `σ = √2`, log-spot `x`, time to expiry `t`), this
file proves a comparison principle on cylinders for subsolutions below the American put price.
The private lemmas use optional sampling to get the lower test inequality at every positive
time, without first locating the continuation region.

## Main results

* `smooth_lower_on_cylinder`: for `0 ≤ k` and `0 ≤ a < T`, a function continuous on
  `[L, R] × [a, T]`, `C³` inside, with `pricingOperator k h F ≤ 0` inside and `F` below the price
  on the bottom and lateral sides, lies below the price on the whole cylinder.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, comparison principle, perpetual put, lower bound, optional sampling,
MSC 35R35, MSC 35K10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper

open Stopping Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

private theorem lower_generator {k h x : ℝ} (hk : 0 ≤ k) {T : ℝ≥0}
    (hp : 0 < T)
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (h0 : F (0, 0) = canonicalPrice k h x T)
    (htouch : ∀ᶠ z in 𝓝 (0,0), F z ≤ canonicalDiscountedPlane k h x T z) :
    planeGenerator F (0,0) ≤ 0 := by
  obtain ⟨G,hG,hc,he⟩ := exists_compact_test hF (0,0)
  rw [← planeGenerator_congr he]
  have hinit := he.self_of_nhds.trans h0
  by_contra! hpos
  have hn : ∀ᶠ z in 𝓝 (0,0), 0 < planeGenerator G z :=
    (planeGenerator_continuous hG).continuousAt.eventually_const_lt hpos
  have hg : ∀ᶠ z in 𝓝 (0,0), G z ≤ canonicalDiscountedPlane k h x T z := by
    filter_upwards [htouch,he] with z hz hez
    rwa [hez]
  obtain ⟨R,hR,_,δ,hδ,hδT,hsub⟩ := exists_driverRectangle_subset k h (hg.and hn)
    (R₀ := 1) zero_lt_one hp
  let θ := rawRectangleExitRule k h x R δ
  have hlower : ∀ᵐ ω ∂gaussianLimit,
      G (θ.time ω,brownian (θ.time ω) ω) ≤ canonicalDiscountedPrice k h x T (θ.time ω) ω := by
    filter_upwards [rawRectangleExit_path_mem_ae k h x hR hδ] with ω hω
    have hh := (hsub (hω.2 (θ.time ω) le_rfl)).1
    rw [canonicalDiscountedPlane_path k h x ((θ.le_horizon ω).trans hδT) ω] at hh
    exact hh
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuous hG.continuous
  have hU := canonicalDiscountedPrice_supermartingale (h := h) hk x T
  have hi := candidate_stopped_integrable hU
    (canonicalDiscountedPrice_continuous hk x T) (canonicalDiscountedPrice_bound hk x T) θ
  have ht := (integral_mono_ae
    (planeValue_stopped_integrable hG.continuous θ (fun s _ w => hA (s,w))) hi hlower).trans
      (expected_stoppedValue_le_initial hU
        (canonicalDiscountedPrice_continuous hk x T) (canonicalDiscountedPrice_bound hk x T) θ)
  rw [plane_dynkin_compact hG hc θ, hinit,
    integral_congr_ae (canonicalDiscountedPrice_initial k h x T)] at ht
  simp only [integral_const, probReal_univ, one_smul] at ht
  have hpositive := expected_rectangle_drift_pos k h x hR hδ hG hc (fun z hz => (hsub hz).2)
  linarith

private theorem lower_pricing {k h x : ℝ} (hk : 0 ≤ k) {T : ℝ≥0}
    (hp : 0 < T)
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (h0 : F (x, (T : ℝ)) = canonicalPrice k h x T)
    (htouch : ∀ᶠ z in 𝓝 (x, (T : ℝ)), F z ≤ canonicalPrice k h z.1 z.2.toNNReal) :
    deriv (deriv (fun y => F (y,(T : ℝ)))) x +
      (k-h-1)*deriv (fun y => F (y,(T : ℝ))) x - k*F (x,(T : ℝ)) ≤
      deriv (fun t => F (x,t)) (T : ℝ) := by
  have hkernel := pricingTestKernel_contDiff hF k h x T
  have hinit : pricingTestKernel F k h x T (0,0) = canonicalPrice k h x T := by
    simpa [pricingTestKernel] using h0
  have hmap : Tendsto (fun z : ℝ × ℝ =>
      (x+(k-h-1)*z.1+Real.sqrt 2*z.2,(T : ℝ)-z.1)) (𝓝 (0,0)) (𝓝 (x,(T : ℝ))) := by
    convert! (show Continuous (fun z : ℝ × ℝ =>
      (x+(k-h-1)*z.1+Real.sqrt 2*z.2,(T : ℝ)-z.1)) by fun_prop).tendsto (0,0) using 1
    simp
  have hbound : ∀ᶠ z in 𝓝 (0,0),
      pricingTestKernel F k h x T z ≤ canonicalDiscountedPlane k h x T z := by
    filter_upwards [hmap.eventually htouch] with z hz
    exact mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le
  have hh := lower_generator hk hp hkernel hinit hbound
  rw [pricingTestKernel_generator hF] at hh
  linarith

private theorem neg_price_subsolution {k h : ℝ} (hk : 0 ≤ k) :
    SmoothPricingSubsolutionOn k h (fun z => -canonicalPrice k h z.1 z.2.toNNReal)
      {z | 0 < z.2} := by
  intro z hz F hF h0 htouch
  have ht : 0 ≤ z.2 := le_of_lt hz
  have h0' : -F z = canonicalPrice k h z.1 z.2.toNNReal := by linarith
  have htouch' : ∀ᶠ y in 𝓝 z, -F y ≤ canonicalPrice k h y.1 y.2.toNNReal := by
    filter_upwards [htouch] with y hy
    linarith
  have hh := lower_pricing (T := z.2.toNNReal) hk
    (Real.toNNReal_pos.mpr hz) hF.neg
    (by simpa only [Real.coe_toNNReal _ ht] using h0')
    (by simpa only [Real.coe_toNNReal _ ht] using htouch')
  have ho : 0 ≤ pricingOperator k h (fun y => -F y) z := by
    simp only [Real.coe_toNNReal _ ht] at hh
    unfold pricingOperator
    linarith
  rw [pricingOperator_neg] at ho
  linarith

theorem smooth_lower_on_cylinder {k h : ℝ} (hk : 0 ≤ k)
    {F : ℝ × ℝ → ℝ} {L R a T : ℝ} (haT : a < T)
    (ha : 0 ≤ a)
    (hF : ContinuousOn F (Icc L R ×ˢ Icc a T))
    (hFs : ContDiffOn ℝ 3 F (Ioo L R ×ˢ Ioo a T))
    (hpde : ∀ z ∈ Ioo L R ×ˢ Ioo a T, pricingOperator k h F z ≤ 0)
    (hbottom : ∀ x ∈ Icc L R, F (x, a) ≤ canonicalPrice k h x a.toNNReal)
    (hleft : ∀ t ∈ Icc a T, F (L, t) ≤ canonicalPrice k h L t.toNNReal)
    (hright : ∀ t ∈ Icc a T, F (R, t) ≤ canonicalPrice k h R t.toNNReal) :
    ∀ z ∈ Icc L R ×ˢ Icc a T, F z ≤ canonicalPrice k h z.1 z.2.toNNReal := by
  have hh := smoothPricingSubsolution_le hk haT
    (canonicalPrice_clamped_continuous hk).neg.continuousOn
    hF.neg (hFs.of_le (by norm_num)).neg
    (fun z hz => neg_price_subsolution hk z (ha.trans_lt hz.2.1))
    (fun z hz => by
      change 0 ≤ pricingOperator k h (fun y => -F y) z
      rw [pricingOperator_neg]
      exact neg_nonneg.mpr (hpde z hz))
    (fun x hx => neg_le_neg (hbottom x hx)) (fun t ht => neg_le_neg (hleft t ht))
    (fun t ht => neg_le_neg (hright t ht))
  intro z hz
  exact neg_le_neg_iff.mp (hh z hz)

end MathFinLib.BlackScholes.AmericanPut.Hyper
