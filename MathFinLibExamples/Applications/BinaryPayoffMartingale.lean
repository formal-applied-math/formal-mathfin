/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# The largest mean exposure of a binary claim

A claim pays `+1` or `-1` with probability one half each. Its price is a martingale that starts at
`0`, with exposure `σ` to the driving Brownian motion on `[0, 1]`. How large can the mean exposure
`E ∫₀¹ σ dt` be?

It is at most `√(2/π)`, and the bound is attained by the price `E[sign W₁ | 𝓕ₜ]`. A martingale
attains it exactly when its terminal value is `sign W₁`. The library supplies the Bass martingale
between the laws `δ₀` and the fair sign (`bass_martingale`): existence, optimality and uniqueness.
The work here is to identify its monotone function as the sign.

The bound is for this pair of marginal laws and for martingales driven by one Brownian motion. It
says nothing about the claim's price under other models of the exposure, such as prices with jumps.

## Main results

* `isIrreduciblePair_and_convexOrder`: the pair of laws satisfies the hypotheses.
* `maximal_mean_exposure`: the bound, its attainment and the equality case.

## References

* [J. Backhoff-Veraguas, M. Beiglböck, M. Huesmann and S. Källblad, *Martingale Benamou–Brenier:
  a probabilistic perspective*][BackhoffBeiglbockHuesmannKallblad2020]

## Tags

Bass martingale, binary claim, martingale optimal transport, MSC 60G44, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.Examples.BinaryPayoffMartingale

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto
open scoped NNReal ENNReal Real

/-- The start at `0` and the fair sign form an irreducible pair of laws in convex order. -/
theorem isIrreduciblePair_and_convexOrder :
    IsIrreduciblePair (Measure.dirac 0) rademacher ∧
      ConvexOrder (Measure.dirac (0 : ℝ)) rademacher := by
  refine ⟨⟨{0}, ordConnected_singleton, by simp, ?_⟩, fun φ hφ _ _ ↦ ?_⟩
  · rintro _ rfl
    rw [integral_dirac, rademacher, integral_bernoulliMeasure]
    norm_num
  · rw [integral_dirac, rademacher, integral_bernoulliMeasure]
    have h2 : (0 : ℝ) ≤ 2⁻¹ := by norm_num
    have h := hφ.2 (mem_univ 1) (mem_univ (-1)) h2 h2 (by norm_num)
    norm_num at h ⊢
    linarith

/-- A nondecreasing function that turns a standard normal into a fair sign is the sign. -/
private lemma ae_eq_sign {g : ℝ → ℝ} (hg : Monotone g)
    (h : (gaussianReal 0 1).map g = rademacher) : g =ᵐ[gaussianReal 0 1] Real.sign := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hm : Measurable g := hg.measurable
  have hval : ∀ᵐ x ∂gaussianReal 0 1, g x = 1 ∨ g x = -1 :=
    ae_of_ae_map hm.aemeasurable (h ▸ ae_rademacher)
  have hneg : (gaussianReal 0 1).real (g ⁻¹' {-1}) = 2⁻¹ := by
    rw [← map_measureReal_apply hm (measurableSet_singleton _), h, measureReal_def,
      rademacher_singleton_neg_one]
    simp
  have hpos : (gaussianReal 0 1).real (g ⁻¹' {1}) = 2⁻¹ := by
    have he : g ⁻¹' {1} =ᵐ[gaussianReal 0 1] ((g ⁻¹' {-1})ᶜ : Set ℝ) := by
      refine eventuallyEqSet_iff.2 (hval.mono fun x hx ↦ ?_)
      rcases hx with hx | hx <;> norm_num [hx]
    rw [measureReal_congr he, probReal_compl_eq_one_sub (hm (measurableSet_singleton _)), hneg]
    norm_num
  have hIic (z : ℝ) : (gaussianReal 0 1).real (Iic z) = Phi z := (Phi_def z).symm
  have h1 (z : ℝ) (hz : 0 < z) : 1 ≤ g z := by
    by_contra hc
    have hsub : g ⁻¹' {1} ⊆ (Iic z)ᶜ := fun x (hx : g x = 1) (hxz : x ≤ z) ↦
      hc (hx ▸ hg hxz)
    have := measureReal_mono (μ := gaussianReal 0 1) hsub
    rw [hpos, probReal_compl_eq_one_sub measurableSet_Iic, hIic] at this
    linarith [strictMono_Phi hz, Phi_zero]
  have h2 (z : ℝ) (hz : z < 0) : g z ≤ -1 := by
    by_contra hc
    have hsub : g ⁻¹' {-1} ⊆ Iic z := fun x (hx : g x = -1) ↦
      le_of_not_ge fun hzx ↦ hc (hx ▸ hg hzx)
    have := measureReal_mono (μ := gaussianReal 0 1) hsub
    rw [hneg, hIic] at this
    linarith [strictMono_Phi hz, Phi_zero]
  filter_upwards [hval, Measure.ae_ne (gaussianReal 0 1) 0] with x hx hx0
  rcases hx0.lt_or_gt with hlt | hgt
  · rw [Real.sign_of_neg hlt]
    exact hx.resolve_left fun h ↦ by linarith [h2 x hlt]
  · rw [Real.sign_of_pos hgt]
    exact hx.resolve_right fun h ↦ by linarith [h1 x hgt]

/-- **The largest mean exposure of a binary claim is `√(2/π)`.** On every space with a Brownian
motion, the price `E[sign W₁ | 𝓕ₜ]` attains it, no martingale from `0` to the fair sign has a
larger mean exposure, and only those that end at `sign W₁` have the same. -/
theorem maximal_mean_exposure {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (hW : IsFilteredPreBrownian W ℱ P) :
    (∃ φ, IsItoMartingaleBetween hW (Measure.dirac 0) rademacher (fun _ ↦ 0) φ ∧
      (∀ t ≤ 1, itoProcessCLM hW 1 t φ =ᵐ[P] P[fun ω ↦ Real.sign (W 1 ω) | ℱ t]) ∧
      ∫ p, φ p ∂trimMeasureT (μ := P) 1 ℱ = √(2 / π)) ∧
    ∀ M₀ φ, IsItoMartingaleBetween hW (Measure.dirac 0) rademacher M₀ φ →
      ∫ p, φ p ∂trimMeasureT (μ := P) 1 ℱ ≤ √(2 / π) ∧
      (∫ p, φ p ∂trimMeasureT (μ := P) 1 ℱ = √(2 / π) ↔
        (fun ω ↦ M₀ ω + itoIntegralCLM hW 1 φ ω) =ᵐ[P] fun ω ↦ Real.sign (W 1 ω)) := by
  have hμ : MemLp id 2 (Measure.dirac (0 : ℝ)) := memLp_dirac (by simp)
  obtain ⟨f, a, hf, -, -, h⟩ := bass_martingale hμ (memLp_id_rademacher 2)
    isIrreduciblePair_and_convexOrder.2 isIrreduciblePair_and_convexOrder.1
  obtain ⟨φ, hφ, hM, hproc, -, hopt⟩ := h Ω P W ℱ hW (fun _ ↦ 0) measurable_const (by simp)
  have hlaw := hW.toIsPreBrownianReal.hasLaw_eval 1
  set g : ℝ → ℝ := fun z ↦ f (a 0 + z)
  have hg : Monotone g := fun _ _ hxy ↦ hf (by gcongr)
  have hsign : g =ᵐ[gaussianReal 0 1] Real.sign := by
    refine ae_eq_sign hg ?_
    rw [← hlaw.map_eq, AEMeasurable.map_map_of_aemeasurable hg.measurable.aemeasurable
      hlaw.aemeasurable, ← hφ.map_one]
    exact Measure.map_congr hM.symm
  have hgW : (fun ω ↦ g (W 1 ω)) =ᵐ[P] fun ω ↦ Real.sign (W 1 ω) := by
    rw [← hlaw.map_eq] at hsign
    exact ae_eq_comp hlaw.aemeasurable hsign
  have hval : ∫ p, φ p ∂trimMeasureT (μ := P) 1 ℱ = √(2 / π) := by
    rw [hφ.integral_eq hμ]
    have habs : (fun ω ↦ (0 + itoIntegralCLM hW 1 φ ω) * W 1 ω) =ᵐ[P] fun ω ↦ |W 1 ω| := by
      filter_upwards [hM, hgW] with ω h1 h2
      rw [h1.trans h2]
      rcases lt_trichotomy (W 1 ω) 0 with h | h | h
      · rw [Real.sign_of_neg h, abs_of_neg h, neg_one_mul]
      · simp [h]
      · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]
    rw [integral_congr_ae habs, ← mul_one (2 : ℝ), ← NNReal.coe_one, ← integral_abs_gaussianReal,
      ← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop)]
  refine ⟨⟨φ, hφ, fun t ht ↦ ?_, hval⟩, fun M₀ φ' hφ' ↦ ?_⟩
  · have h0 : (fun ω ↦ (0 : ℝ) + itoIntegralCLM hW 1 φ ω) =ᵐ[P] fun ω ↦ Real.sign (W 1 ω) :=
      hM.trans hgW
    filter_upwards [hproc t ht, condExp_congr_ae (m := ℱ t) h0] with ω h1 h2
    rwa [zero_add, h2, eq_comm] at h1
  have h0 : M₀ =ᵐ[P] fun _ ↦ 0 := by
    have : ∀ᵐ x ∂P.map M₀, x = 0 := by
      rw [hφ'.map_zero, ae_dirac_eq]
      exact rfl
    exact ae_of_ae_map (hφ'.measurable_zero.mono (ℱ.le 0) le_rfl).aemeasurable this
  have hend : (fun ω ↦ f (a (M₀ ω) + W 1 ω)) =ᵐ[P] fun ω ↦ Real.sign (W 1 ω) := by
    filter_upwards [h0, hgW] with ω h1 h2
    rw [h1]
    exact h2
  obtain ⟨hle, hiff, -⟩ := hopt Ω P W ℱ hW M₀ φ' hφ'
  rw [hval] at hle hiff
  exact ⟨hle, hiff.trans ⟨fun h ↦ h.trans hend, fun h ↦ h.trans hend.symm⟩⟩

end MathFinLib.Examples.BinaryPayoffMartingale
