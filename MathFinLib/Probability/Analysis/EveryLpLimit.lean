/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.EveryLp

/-!
# Sums, products and compositions of families that converge in every `Lᵖ`

Convergence in every `Lᵖ` (`TendstoInEveryLp`) is kept by sums, by products with a random linear map
and by continuous functions of polynomial growth. A bounded function may depend on the parameter of
the family and on the outcome; it is enough that its values converge along the points where the
family itself converges.

## Main results

* `TendstoInEveryLp.clm_apply`: random linear maps applied to random vectors.
* `TendstoInEveryLp.comp`: bounded functions of a convergent family that depend on the parameter.
* `TendstoInEveryLp.comp_of_growth`, `TendstoInEveryLp.comp_of_bounded`: a continuous function of
  polynomial growth, and a bounded one, of a convergent family.
* `TendstoInEveryLp.tendsto_integral`: the integrals converge.

## Tags

convergence in the mean, moments of every order, dominated convergence, composition, polynomial
growth, MSC 28A20
-/

@[expose] public section

namespace MathFinLib.TendstoInEveryLp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

variable {α 𝒜 E F : Type*} {mα : MeasurableSpace α} {ν : Measure α} {l : Filter 𝒜}
  [NormedAddCommGroup E] [NormedAddCommGroup F] {f : 𝒜 → α → E} {f₀ : α → E}

theorem add {g : 𝒜 → α → E} {g₀ : α → E} (hf : TendstoInEveryLp ν f l f₀)
    (hg : TendstoInEveryLp ν g l g₀) :
    TendstoInEveryLp ν (fun a z ↦ f a z + g a z) l fun z ↦ f₀ z + g₀ z := by
  refine of_isLpNull (hf.isLpNull.add hg.isLpNull)
    (fun a ↦ (hf.aestronglyMeasurable a).add (hg.aestronglyMeasurable a))
    (hf.aestronglyMeasurable_limit.add hg.aestronglyMeasurable_limit) (fun p hp ↦ ?_)
    (Eventually.of_forall fun a ↦ ae_of_all _ fun z ↦ ?_)
  · refine ne_top_of_le_ne_top ?_ ((lintegral_mono fun z ↦ ENNReal.rpow_le_rpow
      (eNorm_add_le (f₀ z) (g₀ z)) hp.le).trans
        (lintegral_add_rpow_le hf.aestronglyMeasurable_limit.eNorm hp.le))
    exact ENNReal.mul_ne_top (ENNReal.LpAddConst_lt_top _).ne
      (ENNReal.add_ne_top.2 ⟨hf.lintegral_ne_top p hp, hg.lintegral_ne_top p hp⟩)
  · rw [add_sub_add_comm]
    exact eNorm_add_le _ _

/-- One function with moments of every order, as a family. -/
theorem const (hf : AEStronglyMeasurable f₀ ν) (h : ∀ p : ℝ, 0 < p → ∫⁻ z, ‖f₀ z‖ₑ ^ p ∂ν ≠ ∞) :
    TendstoInEveryLp ν (fun _ : 𝒜 ↦ f₀) l f₀ :=
  of_isLpNull isLpNull_zero (fun _ ↦ hf) hf h (Eventually.of_forall fun _ ↦ ae_of_all _ (by simp))

/-- Random linear maps applied to random vectors. -/
theorem clm_apply [NormedSpace ℝ E] [NormedSpace ℝ F] {A : 𝒜 → α → E →L[ℝ] F} {A₀ : α → E →L[ℝ] F}
    (hA : TendstoInEveryLp ν A l A₀) (hf : TendstoInEveryLp ν f l f₀) :
    TendstoInEveryLp ν (fun a z ↦ A a z (f a z)) l fun z ↦ A₀ z (f₀ z) := by
  refine of_isLpNull ((hA.isLpNull.mul hf.isLpBounded).add (hf.isLpNull.mul hA.isLpBounded_limit))
    (fun a ↦ (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).aestronglyMeasurable_comp₂
      (hA.aestronglyMeasurable a) (hf.aestronglyMeasurable a))
    ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).aestronglyMeasurable_comp₂
      hA.aestronglyMeasurable_limit hf.aestronglyMeasurable_limit) (fun p hp ↦ ?_)
    (Eventually.of_forall fun a ↦ ae_of_all _ fun z ↦ ?_)
  · refine ne_top_of_le_ne_top ?_ ((lintegral_mono fun z ↦ ENNReal.rpow_le_rpow
      ((A₀ z).le_opENorm (f₀ z)) hp.le).trans (lintegral_mul_rpow_le
        hA.aestronglyMeasurable_limit.eNorm hf.aestronglyMeasurable_limit.eNorm hp.le))
    have h1 := hA.lintegral_ne_top (2 * p) (by positivity)
    have h2 := hf.lintegral_ne_top (2 * p) (by positivity)
    finiteness
  · have h1 : A a z (f a z) - A₀ z (f₀ z) = (A a z - A₀ z) (f a z) + A₀ z (f a z - f₀ z) := by
      rw [sub_apply, map_sub]
      abel
    rw [h1, mul_comm ‖f a z - f₀ z‖ₑ]
    exact (eNorm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opENorm _ _)
      (ContinuousLinearMap.le_opENorm _ _))

/-- **Bounded functions that depend on the parameter.** Let `f a` converge to `f₀` in every `Lᵖ`,
for a finite measure and along a countably generated filter, and let the values `φ a z (f a z)` and
`φ₀ z (f₀ z)` be bounded by one constant. If at almost every point `z` the values
`φ a z (x a)` tend to `φ₀ z (f₀ z)` for each choice of vectors `x a` that tend to `f₀ z`, then
`φ a z (f a z)` converges in every `Lᵖ` to `φ₀ z (f₀ z)`. -/
theorem comp [IsFiniteMeasure ν] [l.IsCountablyGenerated] (hf : TendstoInEveryLp ν f l f₀)
    {φ : 𝒜 → α → E → F} {φ₀ : α → E → F} (hφ : ∀ a, AEStronglyMeasurable (fun z ↦ φ a z (f a z)) ν)
    (hφ₀ : AEStronglyMeasurable (fun z ↦ φ₀ z (f₀ z)) ν) {C : ℝ≥0}
    (hC : ∀ a, ∀ᵐ z ∂ν, ‖φ a z (f a z)‖ₑ ≤ C) (hC₀ : ∀ᵐ z ∂ν, ‖φ₀ z (f₀ z)‖ₑ ≤ C)
    (h : ∀ᵐ z ∂ν, Tendsto (fun p : 𝒜 × E ↦ φ p.1 z p.2) (l ×ˢ 𝓝 (f₀ z)) (𝓝 (φ₀ z (f₀ z)))) :
    TendstoInEveryLp ν (fun a z ↦ φ a z (f a z)) l fun z ↦ φ₀ z (f₀ z) := by
  have hfin (C : ℝ≥0) (p : ℝ) (hp : 0 < p) : ∫⁻ _, (C : ℝ≥0∞) ^ p ∂ν ≠ ∞ := by
    rw [lintegral_const]; finiteness
  refine ⟨hφ, hφ₀, fun p hp ↦ ne_top_of_le_ne_top (hfin C p hp)
    (lintegral_mono_ae (hC₀.mono fun z hz ↦ ENNReal.rpow_le_rpow hz hp.le)),
    (IsLpNull.of_tendsto hf.isLpNull (D := fun _ ↦ ((C + C : ℝ≥0) : ℝ≥0∞)) (hfin _)
      (fun a ↦ ((hφ a).sub hφ₀).eNorm) (Eventually.of_forall fun a ↦ ?_) ?_).tendsto⟩
  · filter_upwards [hC a, hC₀] with z h1 h2
    exact eNorm_sub_le.trans ((add_le_add h1 h2).trans_eq (ENNReal.coe_add _ _).symm)
  · filter_upwards [h] with z hz
    have h1 : Tendsto (fun a ↦ f a z) (l ⊓ comap (fun a ↦ ‖f a z - f₀ z‖ₑ) (𝓝 0)) (𝓝 (f₀ z)) := by
      rw [tendsto_iff_edist_tendsto_0]
      simp only [eDist_eq_eNorm_sub]
      exact tendsto_comap.mono_left inf_le_right
    have h2 := (hz.comp ((tendsto_id.mono_left inf_le_left).prodMk h1))
    rw [tendsto_iff_edist_tendsto_0] at h2
    simp only [eDist_eq_eNorm_sub] at h2
    exact h2

/-- **Continuous functions of polynomial growth**: if `f a` converges to `f₀` in every `Lᵖ`, for a
finite measure and along a countably generated filter, then so does `φ (f a)` to `φ (f₀)`. -/
theorem comp_of_growth [IsFiniteMeasure ν] [l.IsCountablyGenerated]
    (hf : TendstoInEveryLp ν f l f₀) {φ : E → F} (hφ : Continuous φ) {A : ℝ} {m : ℕ}
    (hA : ∀ x, ‖φ x‖ ≤ A * (‖x‖ + 1) ^ m) :
    TendstoInEveryLp ν (fun a z ↦ φ (f a z)) l fun z ↦ φ (f₀ z) := by
  have hA' (x : E) : ‖φ x‖ₑ ≤ A.toNNReal * (‖x‖ₑ + (1 : ℝ≥0)) ^ m := by
    have h : ‖φ x‖₊ ≤ A.toNNReal * (‖x‖₊ + 1) ^ m := by
      rw [← NNReal.coe_le_coe]
      push_cast
      exact (hA x).trans (by gcongr; exact Real.le_coe_toNNReal A)
    simpa [eNorm_eq_nnNorm] using ENNReal.coe_le_coe.2 h
  have hpow {β : Type _} {k : Filter β} {g : β → α → ℝ≥0∞} (hg : IsLpBounded ν k g)
      (n : ℕ) : IsLpBounded ν k fun a z ↦ (g a z + (1 : ℝ≥0)) ^ n := by
    have h1 : IsLpBounded ν k fun _ _ ↦ ((1 : ℝ≥0) : ℝ≥0∞) :=
      isLpBounded_of_le (fun _ ↦ aemeasurable_const) (.of_forall fun _ ↦ ae_of_all _ fun _ ↦ le_rfl)
    induction n with
    | zero => simpa using h1
    | succ n ih => simpa only [pow_succ] using ih.mul (hg.add h1)
  have hφm (a : 𝒜) := hφ.comp_aestronglyMeasurable (hf.aestronglyMeasurable a)
  have hφ₀m := hφ.comp_aestronglyMeasurable hf.aestronglyMeasurable_limit
  -- the difference, divided by a bound of its size, is bounded and tends to zero
  let W (a : 𝒜) (z : α) : ℝ≥0∞ := (‖f a z‖ₑ + (1 : ℝ≥0)) ^ m + (‖f₀ z‖ₑ + (1 : ℝ≥0)) ^ m
  have hW : IsLpBounded ν l W := (hpow hf.isLpBounded m).add (hpow hf.isLpBounded_limit m)
  have hW1 (a : 𝒜) (z : α) : 1 ≤ W a z :=
    (one_le_pow₀ (by simp)).trans (le_self_add (a := (‖f a z‖ₑ + (1 : ℝ≥0)) ^ m))
  have hWt (a : 𝒜) (z : α) : W a z ≠ ∞ := by finiteness
  have h1 : IsLpNull ν l fun a z ↦ ‖φ (f a z) - φ (f₀ z)‖ₑ / W a z := by
    refine .of_tendsto hf.isLpNull (D := fun _ ↦ (A.toNNReal : ℝ≥0∞)) (fun p hp ↦ by
      rw [lintegral_const]; finiteness) (fun a ↦ ((hφm a).sub hφ₀m).eNorm.div (hW.aemeasurable a))
      (.of_forall fun a ↦ ae_of_all _ fun z ↦ ENNReal.div_le_of_le_mul ?_) (ae_of_all _ fun z ↦ ?_)
    · rw [mul_add]
      exact eNorm_sub_le.trans (add_le_add (hA' _) (hA' _))
    · have h2 : Tendsto (fun a ↦ f a z) (l ⊓ comap (fun a ↦ ‖f a z - f₀ z‖ₑ) (𝓝 0)) (𝓝 (f₀ z)) := by
        rw [tendsto_iff_edist_tendsto_0]
        simp only [eDist_eq_eNorm_sub]
        exact tendsto_comap.mono_left inf_le_right
      have h3 := tendsto_iff_edist_tendsto_0.1 ((hφ.tendsto (f₀ z)).comp h2)
      simp only [eDist_eq_eNorm_sub, Function.comp_apply] at h3
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ ↦ zero_le)
        fun a ↦ ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' (hW1 a z))
  refine of_isLpNull (h1.mul hW) hφm hφ₀m (fun p hp ↦ ?_) (.of_forall fun a ↦ ae_of_all _ fun z ↦
    (ENNReal.div_mul_cancel (one_pos.trans_le (hW1 a z)).ne' (hWt a z)).ge)
  have h2 : ∫⁻ z, ((‖f₀ z‖ₑ + (1 : ℝ≥0)) ^ m) ^ p ∂ν ≠ ∞ :=
    (hpow (k := (⊤ : Filter PUnit)) (g := fun _ z ↦ ‖f₀ z‖ₑ) (isLpBounded_const
      hf.aestronglyMeasurable_limit.eNorm hf.lintegral_ne_top) m).lintegral_ne_top hp
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (a := (A.toNNReal : ℝ≥0∞) ^ p) (by finiteness) h2)
    ((lintegral_mono fun z ↦
      ENNReal.rpow_le_rpow (hA' (f₀ z)) hp.le).trans_eq ?_)
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  exact lintegral_const_mul' _ _ (by finiteness)

/-- A bounded continuous function of a convergent family, for a finite measure and along a countably
generated filter. -/
theorem comp_of_bounded [IsFiniteMeasure ν] [l.IsCountablyGenerated]
    (hf : TendstoInEveryLp ν f l f₀) {φ : E → F} (hφ : Continuous φ) {C : ℝ}
    (hC : ∀ x, ‖φ x‖ ≤ C) : TendstoInEveryLp ν (fun a z ↦ φ (f a z)) l fun z ↦ φ (f₀ z) :=
  hf.comp_of_growth hφ (m := 0) (by simpa using hC)

/-- The integrals converge. -/
theorem tendsto_integral [NormedSpace ℝ E] (h : TendstoInEveryLp ν f l f₀) :
    Tendsto (fun a ↦ ∫ z, f a z ∂ν) l (𝓝 (∫ z, f₀ z ∂ν)) := by
  have h0 : Integrable f₀ ν := ⟨h.aestronglyMeasurable_limit, by
    simpa [HasFiniteIntegral, lt_top_iff_ne_top] using h.lintegral_ne_top 1 one_pos⟩
  have h1 := h.tendsto 1 one_pos
  simp only [ENNReal.rpow_one] at h1
  refine tendsto_integral_of_L1 f₀ h.aestronglyMeasurable_limit ?_ h1
  filter_upwards [h1.eventually_lt_const ENNReal.zero_lt_top] with a ha
  have h2 : Integrable (fun z ↦ f a z - f₀ z) ν :=
    ⟨(h.aestronglyMeasurable a).sub h.aestronglyMeasurable_limit, ha⟩
  exact (h2.add h0).congr (ae_of_all _ fun z ↦ sub_add_cancel _ _)

end MathFinLib.TendstoInEveryLp
