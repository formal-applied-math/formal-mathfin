/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Classical.SmoothPricingComparison
public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.PricingTests

/-! # Local smooth comparison and identification for the canonical stopping price

Existence of a smooth Dirichlet solution is not assumed silently: the final
identification theorem takes that comparator and its PDE/boundary data explicitly.

## Main results

* `pricingOperator_neg`: the pricing operator is odd:
  `pricingOperator k h (-F) = -pricingOperator k h F`.
* `canonicalPrice_smooth_subsolution`, `neg_canonicalPrice_smooth_subsolution`: for `0 ≤ k`, the
  canonical price and its negative are `SmoothPricingSubsolutionOn` the continuation region.
* `canonicalPrice_le_smooth_on_cylinder`, `smooth_le_canonicalPrice_on_cylinder`: for `0 ≤ k` and
  a cylinder `(L, R) × (a, T)` inside the continuation region, an `F` continuous on the closed
  cylinder and `C²` inside it with `pricingOperator k h F ≥ 0` (resp. `≤ 0`) lies above (resp.
  below) the canonical price on the closed cylinder if it does on the bottom and sides.
* `canonicalPrice_eq_smooth_on_cylinder`: such an `F` with `pricingOperator k h F = 0` and
  the canonical price's data on the bottom and sides equals the canonical price on the closed
  cylinder.

## Tags

smooth comparison, Dirichlet solution, identification, local comparison, American price, MSC 35R35,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter MeasureTheory
open scoped Topology NNReal

theorem pricingOperator_neg (k h : ℝ) (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    pricingOperator k h (fun y => -F y) z = -pricingOperator k h F z := by
  simp only [pricingOperator,deriv.fun_neg']
  ring

theorem canonicalPrice_smooth_subsolution {k h : ℝ} (hk : 0 ≤ k) :
    SmoothPricingSubsolutionOn k h (fun z => canonicalPrice k h z.1 z.2.toNNReal)
      (canonicalContinuationRegion k h) := by
  intro z hz F hF h0 htouch
  have ht : 0 ≤ z.2 := hz.1.le
  have hh := canonicalPrice_upper_pricing_test (T := z.2.toNNReal) hk
    (by simpa only [Real.coe_toNNReal _ ht] using hz) hF
    (by simpa only [Real.coe_toNNReal _ ht] using h0)
    (by simpa only [Real.coe_toNNReal _ ht] using htouch)
  simp only [Real.coe_toNNReal _ ht] at hh
  unfold pricingOperator
  linarith

theorem neg_canonicalPrice_smooth_subsolution {k h : ℝ} (hk : 0 ≤ k) :
    SmoothPricingSubsolutionOn k h (fun z => -canonicalPrice k h z.1 z.2.toNNReal)
      (canonicalContinuationRegion k h) := by
  intro z hz F hF h0 htouch
  have ht : 0 ≤ z.2 := hz.1.le
  have h0' : -F z = canonicalPrice k h z.1 z.2.toNNReal := by linarith
  have htouch' : ∀ᶠ y in 𝓝 z, -F y ≤ canonicalPrice k h y.1 y.2.toNNReal := by
    filter_upwards [htouch] with y hy
    linarith
  have hh := canonicalPrice_lower_pricing_test (T := z.2.toNNReal) hk
    (by simpa only [Real.coe_toNNReal _ ht] using hz) hF.neg
    (by simpa only [Real.coe_toNNReal _ ht] using h0')
    (by simpa only [Real.coe_toNNReal _ ht] using htouch')
  have ho : 0 ≤ pricingOperator k h (fun y => -F y) z := by
    simp only [Real.coe_toNNReal _ ht] at hh
    unfold pricingOperator
    linarith
  rw [pricingOperator_neg] at ho
  linarith

theorem canonicalPrice_le_smooth_on_cylinder {k h : ℝ} (hk : 0 ≤ k)
    {F : ℝ × ℝ → ℝ} {L R a T : ℝ} (haT : a < T)
    (hcont : Ioo L R ×ˢ Ioo a T ⊆ canonicalContinuationRegion k h)
    (hF : ContinuousOn F (Icc L R ×ˢ Icc a T))
    (hFs : ContDiffOn ℝ 2 F (Ioo L R ×ˢ Ioo a T))
    (hpde : ∀ z ∈ Ioo L R ×ˢ Ioo a T, 0 ≤ pricingOperator k h F z)
    (hbottom : ∀ x ∈ Icc L R, canonicalPrice k h x a.toNNReal ≤ F (x, a))
    (hleft : ∀ t ∈ Icc a T, canonicalPrice k h L t.toNNReal ≤ F (L, t))
    (hright : ∀ t ∈ Icc a T, canonicalPrice k h R t.toNNReal ≤ F (R, t)) :
    ∀ z ∈ Icc L R ×ˢ Icc a T, canonicalPrice k h z.1 z.2.toNNReal ≤ F z :=
  smoothPricingSubsolution_le hk haT (canonicalPrice_clamped_continuous hk).continuousOn hF hFs
    (fun z hz => canonicalPrice_smooth_subsolution hk z (hcont hz)) hpde hbottom hleft hright

theorem smooth_le_canonicalPrice_on_cylinder {k h : ℝ} (hk : 0 ≤ k)
    {F : ℝ × ℝ → ℝ} {L R a T : ℝ} (haT : a < T)
    (hcont : Ioo L R ×ˢ Ioo a T ⊆ canonicalContinuationRegion k h)
    (hF : ContinuousOn F (Icc L R ×ˢ Icc a T))
    (hFs : ContDiffOn ℝ 2 F (Ioo L R ×ˢ Ioo a T))
    (hpde : ∀ z ∈ Ioo L R ×ˢ Ioo a T, pricingOperator k h F z ≤ 0)
    (hbottom : ∀ x ∈ Icc L R, F (x, a) ≤ canonicalPrice k h x a.toNNReal)
    (hleft : ∀ t ∈ Icc a T, F (L, t) ≤ canonicalPrice k h L t.toNNReal)
    (hright : ∀ t ∈ Icc a T, F (R, t) ≤ canonicalPrice k h R t.toNNReal) :
    ∀ z ∈ Icc L R ×ˢ Icc a T, F z ≤ canonicalPrice k h z.1 z.2.toNNReal := by
  have hh := smoothPricingSubsolution_le hk haT
    (canonicalPrice_clamped_continuous hk).neg.continuousOn
    hF.neg hFs.neg (fun z hz => neg_canonicalPrice_smooth_subsolution hk z (hcont hz))
    (fun z hz => by
      change 0 ≤ pricingOperator k h (fun y => -F y) z
      rw [pricingOperator_neg]
      exact neg_nonneg.mpr (hpde z hz))
    (fun x hx => neg_le_neg (hbottom x hx)) (fun t ht => neg_le_neg (hleft t ht))
    (fun t ht => neg_le_neg (hright t ht))
  intro z hz
  exact neg_le_neg_iff.mp (hh z hz)

/-- A continuous, interior-C2 solution with the canonical price's initial/lateral
data equals that price throughout the closed cylinder. Existence is separate. -/
theorem canonicalPrice_eq_smooth_on_cylinder {k h : ℝ} (hk : 0 ≤ k)
    {F : ℝ × ℝ → ℝ} {L R a T : ℝ} (haT : a < T)
    (hcont : Ioo L R ×ˢ Ioo a T ⊆ canonicalContinuationRegion k h)
    (hF : ContinuousOn F (Icc L R ×ˢ Icc a T))
    (hFs : ContDiffOn ℝ 2 F (Ioo L R ×ˢ Ioo a T))
    (hpde : ∀ z ∈ Ioo L R ×ˢ Ioo a T, pricingOperator k h F z = 0)
    (hbottom : ∀ x ∈ Icc L R, F (x, a) = canonicalPrice k h x a.toNNReal)
    (hleft : ∀ t ∈ Icc a T, F (L, t) = canonicalPrice k h L t.toNNReal)
    (hright : ∀ t ∈ Icc a T, F (R, t) = canonicalPrice k h R t.toNNReal) :
    ∀ z ∈ Icc L R ×ˢ Icc a T, canonicalPrice k h z.1 z.2.toNNReal = F z := by
  have hu := canonicalPrice_le_smooth_on_cylinder hk haT hcont hF hFs
    (fun z hz => (hpde z hz).ge) (fun x hx => (hbottom x hx).ge)
    (fun t ht => (hleft t ht).ge) (fun t ht => (hright t ht).ge)
  have hl := smooth_le_canonicalPrice_on_cylinder hk haT hcont hF hFs
    (fun z hz => (hpde z hz).le) (fun x hx => (hbottom x hx).le)
    (fun t ht => (hleft t ht).le) (fun t ht => (hright t ht).le)
  exact fun z hz => le_antisymm (hu z hz) (hl z hz)

end MathFinLib.BlackScholes.AmericanPut.Stopping
