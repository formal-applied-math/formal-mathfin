/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.CorrelatedMartingale
public import MathFinLib.Probability.Martingales.BoundedLocalMartingale
public import MathFinLib.Probability.Martingales.FiniteVariationLocalMartingale

import MathFinLib.Probability.Brownian.Ito.ItoIntegralBrownian

/-!
# The product of two correlated Bachelier prices

Two prices follow driftless Bachelier dynamics on one filtration: `X = U + σ B` and
`Y = V + τ W`, where `W = ρ B + √(1 - ρ²) Z` for independent Brownian motions `B`, `Z`. The
covariation of the two prices is `ρ σ τ` per unit of time, and `X_t Y_t - ρ σ τ t` is what
remains of the product once it is taken out.

With constant starting prices it is a martingale, so `E[X_T Y_T] = U V + ρ σ τ T`. With
starting prices that are only known at time zero, with no integrability assumed, it is a local
martingale. Without the term `ρ σ τ t` the product has no local martingale version when
`ρ σ τ ≠ 0`.

The law is the one under which `B` and `Z` are Brownian motions, so both prices are driftless
under it. Nothing is said about whether the product is the price of a traded asset.

## Main results

* `martingale_correlatedProduct`, `integral_correlatedProduct`
* `isLocalMartingale_correlatedProduct`
* `not_exists_isLocalMartingale_correlatedProduct`

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

Bachelier model, correlation, covariation, local martingale, MSC 60G44, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Bachelier

open MeasureTheory ProbabilityTheory Filter MathFinLib.FilteredIto.CommonNoise
open scoped NNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B Z : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}

/-- **The compensated product of two correlated prices** with constant starting prices is a
martingale. -/
theorem martingale_correlatedProduct (h : IsBrownianFamily ![B, Z] ℱ μ)
    (x y σ τ : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    Martingale (fun t ω ↦ (x + σ * B t ω) * (y + τ * correlatedNoise ρ B Z t ω) - ρ * σ * τ * t)
      ℱ μ := by
  have := h.left
  have := h.correlated_brownian hρ
  have hB := IsPreBrownianReal.isMartingale B ℱ μ
  have hW := IsPreBrownianReal.isMartingale (correlatedNoise ρ B Z) ℱ μ
  have heq : (fun (t : ℝ≥0) ω ↦
        (x + σ * B t ω) * (y + τ * correlatedNoise ρ B Z t ω) - ρ * σ * τ * t) =
      (fun _ _ ↦ x * y) + (σ * τ) • (fun (t : ℝ≥0) ω ↦
          B t ω * correlatedNoise ρ B Z t ω - ρ * t)
        + (x * τ) • correlatedNoise ρ B Z + (y * σ) • B := by
    funext t ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  exact (((martingale_const ℱ μ (x * y)).add
    ((h.martingale_mul_correlatedNoise ρ).smul (σ * τ))).add (hW.smul (x * τ))).add
      (hB.smul (y * σ))

/-- **The expected product** of two correlated prices exceeds the product of the starting prices
by the covariation `ρ σ τ T`. -/
theorem integral_correlatedProduct (h : IsBrownianFamily ![B, Z] ℱ μ)
    (x y σ τ : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) (T : ℝ≥0) :
    ∫ ω, (x + σ * B T ω) * (y + τ * correlatedNoise ρ B Z T ω) ∂μ = x * y + ρ * σ * τ * T := by
  have hM := martingale_correlatedProduct h x y σ τ hρ
  have hmean := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hmean
  have h0 : (fun ω ↦ (x + σ * B 0 ω) * (y + τ * correlatedNoise ρ B Z 0 ω) - ρ * σ * τ * (0 : ℝ≥0))
      =ᵐ[μ] fun _ ↦ x * y := by
    filter_upwards [MathFinLib.ItoIntegralBrownian.eval_zero_ae h.left_law h.left.measurable_eval,
      MathFinLib.ItoIntegralBrownian.eval_zero_ae h.right_law h.right.measurable_eval]
      with ω hb hz
    simp [correlatedNoise, linearNoise, hb, hz]
  have hT : Integrable (fun ω ↦ (x + σ * B T ω) * (y + τ * correlatedNoise ρ B Z T ω)) μ :=
    ((hM.integrable T).add (integrable_const (ρ * σ * τ * (T : ℝ)))).congr
      (.of_forall fun ω ↦ sub_add_cancel _ _)
  rw [integral_congr_ae h0, integral_sub hT (integrable_const _)] at hmean
  simp only [integral_const, probReal_univ, one_smul] at hmean
  linarith

/-- **Starting prices known only at time zero.** With no integrability of the starting prices,
the compensated product less the product at issue is a local martingale. -/
theorem isLocalMartingale_correlatedProduct (h : IsBrownianFamily ![B, Z] ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hZc : ∀ ω, Continuous fun t ↦ Z t ω)
    {U V : Ω → ℝ} (hU : Measurable[ℱ 0] U) (hV : Measurable[ℱ 0] V)
    (σ τ : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    IsLocalMartingale (fun t ω ↦ (U ω + σ * B t ω) * (V ω + τ * correlatedNoise ρ B Z t ω)
      - ρ * σ * τ * t - U ω * V ω) ℱ μ := by
  have hWc (ω : Ω) : Continuous fun t ↦ correlatedNoise ρ B Z t ω :=
    ((hBc ω).const_mul ρ).add ((hZc ω).const_mul (orthogonalWeight ρ))
  have := h.left
  have := h.correlated_brownian hρ
  have hB := IsPreBrownianReal.isMartingale B ℱ μ
  have hW := IsPreBrownianReal.isMartingale (correlatedNoise ρ B Z) ℱ μ
  have hN := h.martingale_mul_correlatedNoise ρ
  have hmul {g : Ω → ℝ} (hg : Measurable[ℱ 0] g) {C : ℝ} (hC : ∀ ω, ‖g ω‖ ≤ C)
      {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ μ) : Martingale (fun t ω ↦ g ω * M t ω) ℱ μ := by
    have hgm (s : ℝ≥0) : StronglyMeasurable[ℱ s] g :=
      (hg.mono (ℱ.mono zero_le) le_rfl).stronglyMeasurable
    refine ⟨fun t ↦ (hgm t).mul (hM.stronglyAdapted t), fun s t hst ↦ ?_⟩
    filter_upwards [condExp_stronglyMeasurable_mul_of_bound (ℱ.le s) (hgm s) (hM.integrable t) C
      (ae_of_all _ hC), hM.condExp_ae_eq hst] with ω h1 h2
    exact h1.trans (congrArg (g ω * ·) h2)
  let G (n : ℕ) : Set Ω := {ω | |U ω| ≤ n ∧ |V ω| ≤ n}
  have hG (n : ℕ) : MeasurableSet[ℱ 0] (G n) :=
    (measurableSet_le (continuous_abs.measurable.comp hU) measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp hV) measurable_const)
  classical
  let θ (n : ℕ) (ω : Ω) : WithTop ℝ≥0 := if ω ∈ G n then ⊤ else 0
  have hθ (n : ℕ) : IsStoppingTime ℱ (θ n) := fun t ↦ by
    have he : {ω | θ n ω ≤ (t : WithTop ℝ≥0)} = (G n)ᶜ := by
      ext ω
      by_cases hω : ω ∈ G n
      · simpa [θ, hω] using (WithTop.coe_lt_top t).not_ge
      · simpa [θ, hω] using (zero_le : (0 : WithTop ℝ≥0) ≤ t)
    exact he ▸ ℱ.mono zero_le _ (hG n).compl
  refine ⟨θ, ⟨⟨hθ, ae_of_all _ fun ω ↦ ?_⟩, ae_of_all _ fun ω m n hmn ↦ ?_⟩, fun n ↦ ?_⟩
  · obtain ⟨N, hN'⟩ := exists_nat_ge (max |U ω| |V ω|)
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    have hn' : max |U ω| |V ω| ≤ n := hN'.trans (Nat.cast_le.mpr hn)
    exact (ite_eq_left (show ω ∈ G n from max_le_iff.mp hn')).symm
  · by_cases hω : ω ∈ G m
    · have hω' : ω ∈ G n :=
        ⟨hω.1.trans (Nat.cast_le.mpr hmn), hω.2.trans (Nat.cast_le.mpr hmn)⟩
      simp [θ, hω, hω']
    · simp [θ, hω]
  have he : stoppedProcess (fun t ↦ {ω | ⊥ < θ n ω}.indicator fun ω ↦
        (U ω + σ * B t ω) * (V ω + τ * correlatedNoise ρ B Z t ω) - ρ * σ * τ * t - U ω * V ω)
        (θ n) = fun t ω ↦ (G n).indicator (fun _ ↦ σ * τ) ω *
            (B t ω * correlatedNoise ρ B Z t ω - ρ * t)
          + (G n).indicator (fun ω ↦ U ω * τ) ω * correlatedNoise ρ B Z t ω
          + (G n).indicator (fun ω ↦ V ω * σ) ω * B t ω := by
    funext t ω
    have hs : {ω | (⊥ : WithTop ℝ≥0) < θ n ω} = G n := by
      ext ω
      by_cases hω : ω ∈ G n <;> simp [θ, hω]
    by_cases hω : ω ∈ G n
    · simp only [stoppedProcess, hs, θ, ite_eq_left hω, min_top_right,
        show (t : WithTop ℝ≥0).untopA = t from rfl, Set.indicator_of_mem hω]
      ring
    · simp [stoppedProcess, θ, hω]
  have hbound {g : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ ω ∈ G n, ‖g ω‖ ≤ C) (ω : Ω) :
      ‖(G n).indicator g ω‖ ≤ C := by
    by_cases hω : ω ∈ G n
    · rw [Set.indicator_of_mem hω]
      exact hg ω hω
    · rw [Set.indicator_of_notMem hω, norm_zero]
      exact hC
  refine ⟨?_, fun ω ↦ ?_⟩
  · rw [he]
    refine ((hmul (measurable_const.indicator (hG n))
      (hbound (norm_nonneg (σ * τ)) fun _ _ ↦ le_rfl) hN).add
      (hmul ((hU.mul_const τ).indicator (hG n)) (C := n * ‖τ‖)
        (hbound (by positivity) fun ω hω ↦ ?_) hW)).add
      (hmul ((hV.mul_const σ).indicator (hG n)) (C := n * ‖σ‖)
        (hbound (by positivity) fun ω hω ↦ ?_) hB)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hω.1 (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hω.2 (norm_nonneg _)
  · rw [he]
    exact ((((hBc ω).mul (hWc ω)).sub (continuous_const.mul NNReal.continuous_coe)).const_mul _
      |>.add ((hWc ω).const_mul _) |>.add ((hBc ω).const_mul _)).isCadlag

/-- **Ignoring the correlation is an error**: when `ρ σ τ ≠ 0` and the horizon is positive, the
product less its initial value, stopped at the horizon, has no local martingale version. -/
theorem not_exists_isLocalMartingale_correlatedProduct (h : IsBrownianFamily ![B, Z] ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hZc : ∀ ω, Continuous fun t ↦ Z t ω)
    {U V : Ω → ℝ} (hU : Measurable[ℱ 0] U) (hV : Measurable[ℱ 0] V)
    {σ τ ρ : ℝ} (hρ : |ρ| ≤ 1) (hc : ρ * σ * τ ≠ 0) {T : ℝ≥0} (hT : 0 < T) :
    ¬ ∃ N : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ N ∧ IsLocalMartingale N ℱ μ ∧
      ∀ᵐ ω ∂μ, ∀ t, N t ω = (U ω + σ * B (min t T) ω)
        * (V ω + τ * correlatedNoise ρ B Z (min t T) ω) - U ω * V ω := by
  rintro ⟨N, hNa, hN, hNeq⟩
  set M : ℝ≥0 → Ω → ℝ := fun t ω ↦
    (U ω + σ * B t ω) * (V ω + τ * correlatedNoise ρ B Z t ω) - ρ * σ * τ * t - U ω * V ω with hMdef
  have hM : IsLocalMartingale M ℱ μ :=
    isLocalMartingale_correlatedProduct h hBc hZc hU hV σ τ hρ
  have hMa : StronglyAdapted ℱ M := fun t ↦ by
    have hu : StronglyMeasurable[ℱ t] U := (hU.mono (ℱ.mono zero_le) le_rfl).stronglyMeasurable
    have hv : StronglyMeasurable[ℱ t] V := (hV.mono (ℱ.mono zero_le) le_rfl).stronglyMeasurable
    have hb := h.left_adapted t
    have hw := (h.correlated_brownian hρ).stronglyAdapted t
    exact (((hu.add (hb.const_mul σ)).mul (hv.add (hw.const_mul τ))).sub
      stronglyMeasurable_const).sub (hu.mul hv)
  have hstop : IsLocalMartingale (fun t ω ↦ M (min t T) ω) ℱ μ := by
    have hh := isStable_martingale.locally M hM (fun _ ↦ (T : WithTop ℝ≥0))
      (isStoppingTime_const ℱ T)
    have he : stoppedProcess (fun i ↦ {_ω : Ω | (⊥ : WithTop ℝ≥0) < T}.indicator (M i))
        (fun _ ↦ (T : WithTop ℝ≥0)) = fun t ω ↦ M (min t T) ω := by
      have hs : {_ω : Ω | (⊥ : WithTop ℝ≥0) < T} = Set.univ :=
        Set.eq_univ_of_forall fun _ ↦ WithTop.coe_lt_coe.mpr hT
      funext t ω
      simp only [stoppedProcess, hs, Set.indicator_univ, ← WithTop.coe_min]
      rfl
    rwa [he] at hh
  have hD : ∀ᵐ ω ∂μ, ∀ t, N t ω - M (min t T) ω = ρ * σ * τ * (min t T : ℝ≥0) := by
    filter_upwards [hNeq] with ω h1 t
    rw [h1 t, hMdef]
    ring
  have hDa : StronglyAdapted ℱ fun t ω ↦ N t ω - M (min t T) ω :=
    fun t ↦ (hNa t).sub ((hMa (min t T)).mono (ℱ.mono (min_le_left t T)))
  have hmart : Martingale (fun t ω ↦ N t ω - M (min t T) ω) ℱ μ := by
    refine Locally.martingale_of_dominated (Locally.mono (fun _ h ↦ h.1)
      (isLocalMartingale_sub hN hstop)) hDa fun t ↦
        ⟨fun _ ↦ |ρ * σ * τ| * T, integrable_const _, hD.mono fun ω h s _ ↦ ?_⟩
    rw [h s, Real.norm_eq_abs, abs_mul, NNReal.abs_eq]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (min_le_right s T)) (abs_nonneg _)
  have hmean := hmart.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hmean
  rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (hD.mono fun ω h ↦
      show N 0 ω - M (min 0 T) ω = 0 by
        rw [h 0, min_eq_left zero_le, NNReal.coe_zero, mul_zero]),
    integral_congr_ae (g := fun _ ↦ ρ * σ * τ * (T : ℝ)) (hD.mono fun ω h ↦
      show N T ω - M (min T T) ω = ρ * σ * τ * (T : ℝ) by rw [h T, min_self])]
    at hmean
  simp only [integral_zero, integral_const, probReal_univ, one_smul] at hmean
  exact hc ((mul_eq_zero.mp hmean.symm).resolve_right (by exact_mod_cast hT.ne'))

end MathFinLib.Bachelier
