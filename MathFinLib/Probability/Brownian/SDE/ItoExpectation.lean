/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.MomentBounds
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoDifferential
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoProcess
public import MathFinLib.Probability.Brownian.SDE.LipschitzEstimate
public import MathFinLib.Probability.Martingales.BoundedLocalMartingale

/-!
# Itô's formula in the mean

For a process with the differential `dX = a dt + ∑ⱼ σⱼ dBʲ` on `[0, T]`, the integrals against the
Brownian motions have the mean zero as soon as they are martingales. This module takes the mean in
Itô's formula, under moment conditions on `X`, `a` and `σ`, and draws the consequences that backward
equations need.

* **Functions of `X`.** For a nonnegative `ψ` of class `C²` with quadratic growth, a first
  derivative of linear growth and a bounded second derivative, `E ψ(X_t)` is `E ψ(X_T)` less the
  mean of the drift of `ψ(X)` on `(t, T]`. The identity is in `ℝ≥0∞`, with the positive and the
  negative part of the drift on different sides. For `ψ(x) = x²` it is the energy estimate backwards
  in time.
* **The maximum.** `E sup_t X_t²` is bounded through the value at the horizon, the drift and the
  noise, by Doob's inequality. No moment is assumed: the bound may be infinite.
* **Conditional means.** If the maximum of `|X|` and the integral of `|a|` are integrable, the noise
  is a martingale, and `X_t = E[X_T - ∫_t^T a ds | ℱ_t]`.

The martingales live on the filtration with the null sets added. The conditional expectations do not
change when the null sets are left out, so `ae_eq_condExp` holds for the filtration itself.

## Main results

* `HasItoDifferential.lintegral_comp_add_eq`, `HasItoDifferential.lintegral_comp_add_le`: Itô's
  formula in the mean, and the inequality for a drift that is bounded on one side.
* `HasItoDifferential.lintegral_sq_add_le`: the case of the square.
* `HasItoDifferential.lintegral_runningSup_sq_le`: the second moment of the maximum.
* `HasItoDifferential.lintegral_runningSup_sub_ne_top`,
  `HasItoDifferential.lintegral_runningSup_ne_top`: the maximum of the increments, and that of the
  process from an integrable start, are integrable when `a` is in `L¹(dt ⊗ P)` and the `σⱼ` are
  in `L²(dt ⊗ P)`.
* `lintegral_sq_add_le_of_components`, `lintegral_runningSup_sq_le_of_components`: both estimates
  for a system, in the maximum norms.
* `exists_martingale_sum_localItoMod`: integrals of integrands that are square integrable in time
  and outcome are martingales.
* `exists_localItoMod_eq_itoIntegralCLM`: an `L²` Itô integral is the local integral of a process
  with square-integrable paths.
* `HasItoDifferential.exists_martingale`, `HasItoDifferential.ae_eq_condExp`,
  `HasItoDifferential.setIntegral_eq`: the noise as a martingale, the conditional mean, and the mean
  of an increment on an event known at its start.
* `HasItoDifferential.integral_comp_eq`: the mean of `f(X_τ)` for `a` in `L¹(dt ⊗ P)`, `σⱼ` in
  `L²(dt ⊗ P)` and `f` of class `C²` with bounded derivatives.
* `HasItoDifferential.lintegral_drift_ne_top_of_nonneg`: a nonnegative drift has a finite mean when
  the maximum of the process has.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.3
* [B. Øksendal, *Stochastic Differential Equations*][Oksendal2003], §7.4
* [Y. F. Saporito, *Stochastic Processes*][Saporito], Ch 7

## Tags

Itô's formula, energy estimate, maximal inequality, martingale, conditional expectation, MSC 60H05,
MSC 60H10
-/

@[expose] public section

noncomputable section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation condExp_sup_nulls)
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
open MathFinLib.FilteredIto.CommonPredictable (timeMeasureT trimMeasureT)
open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLM)
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-! ### Measurability and size of the coefficients -/

/-- The Cauchy–Schwarz inequality for an integral over `[0, T]`. -/
theorem sq_setLIntegral_timeMeasure_le {f : ℝ≥0 → ℝ≥0∞} :
    (∫⁻ s in Ioc 0 T, f s ∂timeMeasure) ^ 2 ≤ T * ∫⁻ s in Ioc 0 T, f s ^ 2 ∂timeMeasure := by
  refine (sq_lintegral_le_measure_univ_mul _ _).trans_eq ?_
  rw [Measure.restrict_apply_univ, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
    ENNReal.ofReal_coe_nnreal]

/-- The difference of two processes that are square integrable in time and outcome is square
integrable. -/
theorem lintegral_setLIntegral_sub_sq_ne_top {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {X Y : ℝ≥0 → Ω → E}
    (hY : Measurable (Function.uncurry Y))
    (hX2 : ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖X t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞)
    (hY2 : ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖Y t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞) :
    ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖X t ω - Y t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞ := by
  have hm : Measurable fun p : ℝ≥0 × Ω ↦ ‖Y p.1 p.2‖ₑ ^ 2 := hY.eNorm.pow_const 2
  have hin : Measurable fun ω ↦ ∫⁻ t in Ioc 0 T, ‖Y t ω‖ₑ ^ 2 ∂timeMeasure :=
    Measurable.lintegral_prod_left' hm
  refine ne_top_of_le_ne_top (b := 2 * ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖X t ω‖ₑ ^ 2 ∂timeMeasure ∂μ
    + 2 * ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖Y t ω‖ₑ ^ 2 ∂timeMeasure ∂μ) (by finiteness) ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← lintegral_add_right _ (hin.const_mul _)]
  refine lintegral_mono fun ω ↦ ?_
  have hs : Measurable fun t ↦ 2 * ‖Y t ω‖ₑ ^ 2 :=
    (hm.comp measurable_prodMk_right).const_mul 2
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← lintegral_add_right _ hs]
  exact lintegral_mono fun t ↦ (pow_le_pow_left₀ zero_le eNorm_sub_le 2).trans (sq_add_two_le _ _)

/-- A linear combination of two processes that are square integrable in time and outcome is square
integrable. -/
theorem lintegral_setLIntegral_add_sq_ne_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {X Y : ℝ≥0 → Ω → E} (a b : ℝ)
    (hY : Measurable (Function.uncurry Y))
    (hX2 : ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖X t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞)
    (hY2 : ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖Y t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞) :
    ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖a • X t ω + b • Y t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞ := by
  have hm : Measurable fun p : ℝ≥0 × Ω ↦ ‖Y p.1 p.2‖ₑ ^ 2 := hY.eNorm.pow_const 2
  have hin : Measurable fun ω ↦ ∫⁻ t in Ioc 0 T, ‖Y t ω‖ₑ ^ 2 ∂timeMeasure :=
    Measurable.lintegral_prod_left' hm
  have ha : 2 * ‖a‖ₑ ^ 2 ≠ ∞ := by finiteness
  have hb : 2 * ‖b‖ₑ ^ 2 ≠ ∞ := by finiteness
  refine ne_top_of_le_ne_top (b := 2 * ‖a‖ₑ ^ 2 * ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖X t ω‖ₑ ^ 2
    ∂timeMeasure ∂μ + 2 * ‖b‖ₑ ^ 2 * ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖Y t ω‖ₑ ^ 2 ∂timeMeasure ∂μ)
    (by finiteness) ?_
  rw [← lintegral_const_mul' _ _ ha, ← lintegral_const_mul' _ _ hb,
    ← lintegral_add_right _ (hin.const_mul _)]
  refine lintegral_mono fun ω ↦ ?_
  have hs : Measurable fun t ↦ 2 * ‖b‖ₑ ^ 2 * ‖Y t ω‖ₑ ^ 2 :=
    (hm.comp measurable_prodMk_right).const_mul _
  rw [← lintegral_const_mul' _ _ ha, ← lintegral_const_mul' _ _ hb, ← lintegral_add_right _ hs]
  refine lintegral_mono fun t ↦ (pow_le_pow_left₀ zero_le (eNorm_add_le _ _) 2).trans
    ((sq_add_two_le _ _).trans_eq ?_)
  rw [eNorm_smul, eNorm_smul, mul_pow, mul_pow, mul_assoc, mul_assoc]

/-- The integral over a part of the horizon of a function of a coefficient is measurable in the
outcome, up to a null set. -/
theorem PredictableMemLp.aemeasurable_setLIntegral {p : ℝ≥0∞} {u : ℝ≥0 → Ω → ℝ}
    (hu : PredictableMemLp ℱ μ T p u) {F : ℝ → ℝ≥0∞} (hF : Measurable F) (t : ℝ≥0) :
    AEMeasurable (fun ω ↦ ∫⁻ s in Ioc t T, F (u s ω) ∂timeMeasure) μ := by
  obtain ⟨v, hv, -, he⟩ := hu
  have hm : Measurable (Function.uncurry v) :=
    (hv.mono ℱ.predictable_le_prod).measurable
  refine ⟨fun ω ↦ ∫⁻ s in Ioc t T, F (v s ω) ∂timeMeasure,
    Measurable.lintegral_prod_left' (hF.comp hm), ?_⟩
  filter_upwards [he] with ω hω
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left zero_le) hω]
    with s hs
  rw [hs]

variable [IsProbabilityMeasure μ] {hB : IsBrownianFamily B ℱ μ}

/-- The drift of a function of an Itô process, with the two derivatives replaced by functions of
linear growth and bounded, has a finite first moment. -/
theorem lintegral_chain_drift_ne_top {X a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (ham : PredictableMemLp ℱ μ T 1 a)
    (hσm : ∀ j, PredictableMemLp ℱ μ T 2 (σ j)) {ψ₁ ψ₂ : ℝ → ℝ} {C : ℝ≥0}
    (h1 : ∀ x, |ψ₁ x| ≤ C * (1 + |x|)) (h2 : ∀ x, |ψ₂ x| ≤ C)
    (hXs : ∫⁻ ω, runningSup (fun s ↦ X s ω) T ^ 2 ∂μ ≠ ∞)
    (ha : ∫⁻ ω, (∫⁻ s in Ioc 0 T, ‖a s ω‖ₑ ∂timeMeasure) ^ 2 ∂μ ≠ ∞)
    (hσ : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ j s ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞) :
    ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖ψ₁ (X s ω) * a s ω
      + (1 / 2) * (ψ₂ (X s ω) * ∑ j, σ j s ω * σ j s ω)‖ₑ ∂timeMeasure ∂μ ≠ ∞ := by
  let S (ω : Ω) : ℝ≥0∞ := runningSup (fun s ↦ X s ω) T
  let G (ω : Ω) : ℝ≥0∞ := ∫⁻ s in Ioc 0 T, ‖a s ω‖ₑ ∂timeMeasure
  let V (j : J) (ω : Ω) : ℝ≥0∞ := ∫⁻ s in Ioc 0 T, ‖σ j s ω‖ₑ ^ 2 ∂timeMeasure
  have hS : AEMeasurable S μ := aemeasurable_runningSup
    (fun s ↦ ((hXa s).mono (ℱ.le s)).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ (hXc ω).continuousOn)
  have hG : AEMeasurable G μ := ham.aemeasurable_setLIntegral measurable_eNorm 0
  have hV (j : J) : AEMeasurable (V j) μ :=
    (hσm j).aemeasurable_setLIntegral (F := fun x ↦ ‖x‖ₑ ^ 2) (by fun_prop) 0
  have hpath {p : ℝ≥0∞} {u : ℝ≥0 → Ω → ℝ} (hu : PredictableMemLp ℱ μ T p u) : ∀ᵐ ω ∂μ,
      AEMeasurable (fun s ↦ ‖u s ω‖ₑ) (timeMeasure.restrict (Ioc 0 T)) := by
    obtain ⟨v, -, hv, he⟩ := hu
    filter_upwards [he] with ω hω
    exact ((hv ω).aestronglyMeasurable.aemeasurable.congr hω).eNorm
  -- the bound of the drift at one time
  have hdr {p a q x : ℝ} {σ : J → ℝ} {S : ℝ≥0∞} (hp : |p| ≤ C * (1 + |x|)) (hq : |q| ≤ C)
      (hx : ‖x‖ₑ ≤ S) : ‖p * a + (1 / 2) * (q * ∑ j, σ j * σ j)‖ₑ
        ≤ C * (1 + S) * ‖a‖ₑ + C * ∑ j, ‖σ j‖ₑ ^ 2 := by
    have h3 : ‖(1 / 2 : ℝ)‖ₑ ≤ 1 := by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    have h4 : ‖q‖ₑ ≤ C := by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hq
    have h5 : ‖∑ j, σ j * σ j‖ₑ ≤ ∑ j, ‖σ j‖ₑ ^ 2 :=
      (eNorm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by rw [eNorm_mul, sq])
    have h6 : ‖p‖ₑ ≤ C * (1 + ‖x‖ₑ) := by
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
      refine (ENNReal.ofReal_le_ofReal hp).trans_eq ?_
      rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_add zero_le_one (abs_nonneg _),
        ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
    refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [eNorm_mul]
      gcongr
      exact h6.trans (by gcongr)
    · rw [eNorm_mul, eNorm_mul]
      exact (mul_le_mul' h3 (mul_le_mul' h4 h5)).trans_eq (one_mul _)
  have hle : ∀ᵐ ω ∂μ, ∫⁻ s in Ioc 0 T, ‖ψ₁ (X s ω) * a s ω
      + (1 / 2) * (ψ₂ (X s ω) * ∑ j, σ j s ω * σ j s ω)‖ₑ ∂timeMeasure
      ≤ C * (2 * 1 ^ 2 + 2 * S ω ^ 2 + G ω ^ 2) + C * ∑ j, V j ω := by
    filter_upwards [ae_all_iff.2 fun j ↦ hpath (hσm j), hpath ham] with ω hω hω'
    calc ∫⁻ s in Ioc 0 T, ‖ψ₁ (X s ω) * a s ω
          + (1 / 2) * (ψ₂ (X s ω) * ∑ j, σ j s ω * σ j s ω)‖ₑ ∂timeMeasure
      _ ≤ ∫⁻ s in Ioc 0 T, (C * (1 + S ω) * ‖a s ω‖ₑ
          + C * ∑ j, ‖σ j s ω‖ₑ ^ 2) ∂timeMeasure :=
        setLIntegral_mono' measurableSet_Ioc fun s hs ↦ hdr (h1 _) (h2 _)
          (enorm_le_runningSup (fun s ↦ X s ω) hs.2)
      _ = C * ((1 + S ω) * G ω) + C * ∑ j, V j ω := by
        have hm := Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ (hω j).pow_const 2
        rw [lintegral_add_right' _ (hm.const_mul _), lintegral_const_mul'' _ hm,
          lintegral_const_mul'' _ hω', lintegral_finsetSum' _ fun j _ ↦ (hω j).pow_const 2,
          mul_assoc]
      _ ≤ _ := by
        gcongr
        refine (le_mul_of_one_le_left zero_le one_le_two).trans
          ((two_mul_mul_le_sq_add_sq _ _).trans ?_)
        exact add_le_add_left (sq_add_two_le _ _) _
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hle)
  rw [lintegral_add_right' _ ((Finset.aemeasurable_fun_sum _ fun j _ ↦ hV j).const_mul _),
    lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    lintegral_finsetSum' _ fun j _ ↦ hV j, lintegral_add_right' _ (hG.pow_const 2),
    lintegral_add_right' _ ((hS.pow_const 2).const_mul 2),
    lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  have hone : ∫⁻ _ : Ω, 1 ^ 2 ∂μ ≠ ∞ := by simp
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hone,
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top hXs⟩, ha⟩),
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.sum_ne_top.2 fun j _ ↦ hσ j)⟩

/-- **Itô's formula in the mean.** Let `dX = a dt + ∑ⱼ σⱼ dBʲ` on `[0, T]` for a continuous adapted
`X` whose maximum on `[0, T]` has a second moment, let `∫₀ᵀ |a| dt` have a second moment and let the
`σⱼ` be square integrable in time and outcome. Let `ψ` be nonnegative and of class `C²`, with `ψ` of
at most quadratic growth, `ψ'` of at most linear growth and `ψ''` bounded. Write
`w = ψ'(X) a + ½ ψ''(X) ∑ⱼ σⱼ²`. Then `E ψ(X_T) - E ψ(X_t) = E ∫_t^T w ds`; here with the positive
and the negative part of `w` on the two sides, as an identity in `ℝ≥0∞`. All terms are finite. -/
theorem HasItoDifferential.lintegral_comp_add_eq (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {X a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}
    (hX : HasItoDifferential hB T X a σ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hXs : ∫⁻ ω, runningSup (fun s ↦ X s ω) T ^ 2 ∂μ ≠ ∞)
    (ha : ∫⁻ ω, (∫⁻ s in Ioc 0 T, ‖a s ω‖ₑ ∂timeMeasure) ^ 2 ∂μ ≠ ∞)
    (hσ : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ j s ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψ0 : ∀ x, 0 ≤ ψ x) {C : ℝ≥0}
    (hψC : ∀ x, ψ x ≤ C * (1 + x ^ 2)) (h1 : ∀ x, |deriv ψ x| ≤ C * (1 + |x|))
    (h2 : ∀ x, |deriv (deriv ψ) x| ≤ C) {t : ℝ≥0} (ht : t ≤ T) :
    let w (s : ℝ≥0) (ω : Ω) : ℝ := deriv ψ (X s ω) * a s ω
      + (1 / 2) * (deriv (deriv ψ) (X s ω) * ∑ j, σ j s ω * σ j s ω)
    ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖w s ω‖ₑ ∂timeMeasure ∂μ ≠ ∞ ∧
    ∫⁻ ω, ENNReal.ofReal (ψ (X T ω)) ∂μ ≠ ∞ ∧ PredictableMemLp ℱ μ T 1 w ∧
    ∫⁻ ω, ENNReal.ofReal (ψ (X t ω)) ∂μ
        + ∫⁻ ω, ∫⁻ s in Ioc t T, ENNReal.ofReal (w s ω) ∂timeMeasure ∂μ
      = ∫⁻ ω, ENNReal.ofReal (ψ (X T ω)) ∂μ
        + ∫⁻ ω, ∫⁻ s in Ioc t T, ENNReal.ofReal (-w s ω) ∂timeMeasure ∂μ := by
  intro w
  have hw : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖w s ω‖ₑ ∂timeMeasure ∂μ ≠ ∞ :=
    lintegral_chain_drift_ne_top hXa hXc hX.drift hX.noise h1 h2 hXs ha hσ
  have hY := hX.comp_scalar hBc h0 isOpen_univ hψ.contDiffOn (ae_of_all _ fun _ _ _ ↦ mem_univ _)
  have hwp : PredictableMemLp ℱ μ T 1 w := hY.drift
  let S (ω : Ω) : ℝ≥0∞ := runningSup (fun s ↦ X s ω) T
  have hS : AEMeasurable S μ := aemeasurable_runningSup
    (fun s ↦ ((hXa s).mono (ℱ.le s)).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ (hXc ω).continuousOn)
  -- the size of `ψ(X)`
  have hψS (s : ℝ≥0) (hs : s ≤ T) (ω : Ω) : ENNReal.ofReal (ψ (X s ω)) ≤ C * (1 + S ω ^ 2) := by
    refine (ENNReal.ofReal_le_ofReal (hψC _)).trans ?_
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_add zero_le_one (sq_nonneg _),
      ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal, ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _),
      ← Real.eNorm_eq_ofReal_abs]
    gcongr
    exact enorm_le_runningSup (fun s ↦ X s ω) hs
  have hSfin : ∫⁻ ω, C * (1 + S ω ^ 2) ∂μ ≠ ∞ := by
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_right' _ (hS.pow_const 2)]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨by simp, hXs⟩)
  have hψfin (s : ℝ≥0) (hs : s ≤ T) : ∫⁻ ω, ENNReal.ofReal (ψ (X s ω)) ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top hSfin (lintegral_mono (hψS s hs))
  have hψm (s : ℝ≥0) : Measurable fun ω ↦ ψ (X s ω) :=
    hψ.continuous.measurable.comp ((hXa s).measurable.mono (ℱ.le s) le_rfl)
  refine ⟨hw, hψfin T le_rfl, hwp, ?_⟩
  obtain ⟨x, w', σ', hσ', hx, hw', hwi, hwe, -, he⟩ := hY
  obtain ⟨M, hMc, hMa, hMl, hMe⟩ := CommonIto.exists_isLocalMartingale_sum_localItoMod h0
    (fun j ↦ hB.filtered j) hBc hσ'
  let W (ω : Ω) : ℝ≥0∞ := ∫⁻ s in Ioc 0 T, ‖w s ω‖ₑ ∂timeMeasure
  have hWm : AEMeasurable W μ := hwp.aemeasurable_setLIntegral measurable_eNorm 0
  have hWe : ∀ᵐ ω ∂μ, ∫⁻ s in Ioc 0 T, ‖w' s ω‖ₑ ∂timeMeasure = W ω := by
    filter_upwards [hwe] with ω hω
    exact lintegral_congr_ae (hω.mono fun s hs ↦ by simp only [hs]; rfl)
  -- the noise in terms of the process and the drift
  have hM : ∀ᵐ ω ∂μ, ∀ s, M s ω
      = ψ (X (min s T) ω) - ψ (X 0 ω) - driftPath w' (min s T) ω := by
    filter_upwards [hMe, he, ae_all_iff.2 fun j ↦
      localItoMod_zero_ae (hB.filtered j) (hBc j) (hσ' j)] with ω h3 h4 h5 s
    have h6 := h4 0 zero_le
    simp only [h5, Pi.zero_apply, Finset.sum_const_zero, driftPath, Ioc_self, setIntegral_empty,
      add_zero] at h6
    rw [h3 s, h4 _ (min_le_right s T), h6]
    ring
  let b (ω : Ω) : ℝ≥0∞ := C * (1 + S ω ^ 2) + C * (1 + S ω ^ 2) + W ω
  have hbfin : ∫⁻ ω, b ω ∂μ ≠ ∞ := by
    have h3 : AEMeasurable (fun ω ↦ C * (1 + S ω ^ 2)) μ :=
      ((hS.pow_const 2).const_add 1).const_mul _
    rw [lintegral_add_right' _ hWm, lintegral_add_right' _ h3]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hSfin, hSfin⟩, hw⟩
  have hbm : AEMeasurable b μ :=
    ((((hS.pow_const 2).const_add 1).const_mul _).add
      (((hS.pow_const 2).const_add 1).const_mul _)).add hWm
  have hMb : ∀ᵐ ω ∂μ, ∀ s, ‖M s ω‖ ≤ (b ω).toReal := by
    filter_upwards [hM, hWe, ae_lt_top' hbm hbfin] with ω h3 h4 h5 s
    rw [← toReal_eNorm]
    refine ENNReal.toReal_mono h5.ne ?_
    rw [h3 s]
    refine eNorm_sub_le.trans (add_le_add (eNorm_sub_le.trans (add_le_add ?_ ?_)) ?_)
    · rw [Real.eNorm_of_nonneg (hψ0 _)]
      exact hψS _ (min_le_right _ _) ω
    · rw [Real.eNorm_of_nonneg (hψ0 _)]
      exact hψS _ zero_le ω
    · refine (eNorm_integral_le_lintegral_eNorm _).trans (le_trans ?_ h4.le)
      exact lintegral_mono_set (Ioc_subset_Ioc_right (min_le_right _ _))
  have hMart : Martingale M ℱ μ := (hMl.mono fun _ h ↦ h.1).martingale_of_dominated hMa fun _ ↦
    ⟨fun ω ↦ (b ω).toReal, integrable_toReal_of_lintegral_ne_top hbm hbfin,
      hMb.mono fun ω h i _ ↦ h i⟩
  have hMint : ∫ ω, M t ω ∂μ = ∫ ω, M T ω ∂μ := by
    simpa using hMart.setIntegral_eq ht (MeasurableSet.univ (α := Ω))
  -- the positive and the negative part of the drift between `t` and `T`
  let P (ω : Ω) : ℝ≥0∞ := ∫⁻ s in Ioc t T, ENNReal.ofReal (w s ω) ∂timeMeasure
  let N (ω : Ω) : ℝ≥0∞ := ∫⁻ s in Ioc t T, ENNReal.ofReal (-w s ω) ∂timeMeasure
  have hPm : AEMeasurable P μ := hwp.aemeasurable_setLIntegral ENNReal.measurable_ofReal t
  have hNm : AEMeasurable N μ :=
    hwp.aemeasurable_setLIntegral (F := fun x ↦ ENNReal.ofReal (-x)) (by fun_prop) t
  have hsub : Ioc t T ⊆ Ioc 0 T := Ioc_subset_Ioc_left zero_le
  have hPW (ω : Ω) : P ω ≤ W ω := (lintegral_mono fun s ↦ Real.ofReal_le_eNorm _).trans
    (lintegral_mono_set hsub)
  have hNW (ω : Ω) : N ω ≤ W ω := (lintegral_mono fun s ↦ (Real.ofReal_le_eNorm _).trans_eq
    (eNorm_neg _)).trans (lintegral_mono_set hsub)
  have hPfin : ∫⁻ ω, P ω ∂μ ≠ ∞ := ne_top_of_le_ne_top hw (lintegral_mono hPW)
  have hNfin : ∫⁻ ω, N ω ∂μ ≠ ∞ := ne_top_of_le_ne_top hw (lintegral_mono hNW)
  have hψi (s : ℝ≥0) (hs : s ≤ T) : Integrable (fun ω ↦ ψ (X s ω)) μ :=
    ⟨(hψm s).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ hψ0 _)]
      exact (hψfin s hs).lt_top⟩
  have hpath : ∀ᵐ ω ∂μ, M T ω - M t ω = ψ (X T ω) - ψ (X t ω) - ((P ω).toReal - (N ω).toReal) := by
    filter_upwards [hM, hwe] with ω h3 h4
    have h5 : ∫ s in Ioc t T, w' s ω ∂timeMeasure = (P ω).toReal - (N ω).toReal := by
      have h6 : IntegrableOn (fun s ↦ w' s ω) (Ioc t T) timeMeasure :=
        IntegrableOn.mono_set (hwi ω) hsub
      have h7 : ∀ᵐ s ∂timeMeasure.restrict (Ioc t T), w' s ω = w s ω :=
        ae_restrict_of_ae_restrict_of_subset hsub h4
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part h6]
      congr 2
      · exact lintegral_congr_ae (h7.mono fun s hs ↦ by simp only [hs])
      · exact lintegral_congr_ae (h7.mono fun s hs ↦ by simp only [hs])
    have h8 : driftPath w' T ω = driftPath w' t ω + ∫ s in Ioc t T, w' s ω ∂timeMeasure := by
      rw [driftPath, driftPath, ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc (IntegrableOn.mono_set (hwi ω) (Ioc_subset_Ioc_right ht))
        (IntegrableOn.mono_set (hwi ω) hsub), Ioc_union_Ioc_eq_Ioc zero_le ht]
    rw [h3 T, h3 t, min_self, min_eq_left ht, h8, h5]
    ring
  have hreal : ∫ ω, ψ (X T ω) ∂μ - ∫ ω, ψ (X t ω) ∂μ
      = (∫⁻ ω, P ω ∂μ).toReal - (∫⁻ ω, N ω ∂μ).toReal := by
    have hPi := integrable_toReal_of_lintegral_ne_top hPm hPfin
    have hNi := integrable_toReal_of_lintegral_ne_top hNm hNfin
    have h3 : ∫ ω, (M T ω - M t ω) ∂μ = 0 := by
      rw [integral_sub (hMart.integrable T) (hMart.integrable t), hMint, sub_self]
    have h4 : ∫ ω, (ψ (X T ω) - ψ (X t ω) - ((P ω).toReal - (N ω).toReal)) ∂μ
        = ∫ ω, (ψ (X T ω) - ψ (X t ω)) ∂μ - ∫ ω, ((P ω).toReal - (N ω).toReal) ∂μ :=
      integral_sub ((hψi T le_rfl).sub (hψi t ht)) (hPi.sub hNi)
    rw [integral_congr_ae hpath, h4, integral_sub (hψi T le_rfl) (hψi t ht), integral_sub hPi hNi,
      integral_toReal hPm (ae_lt_top' hPm hPfin), integral_toReal hNm (ae_lt_top' hNm hNfin)] at h3
    linarith
  have ht1 (s : ℝ≥0) (hs : s ≤ T) :
      ∫ ω, ψ (X s ω) ∂μ = (∫⁻ ω, ENNReal.ofReal (ψ (X s ω)) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ hψ0 _) (hψi s hs).aestronglyMeasurable
  rw [ht1 T le_rfl, ht1 t ht] at hreal
  refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨hψfin t ht, hPfin⟩)
    (ENNReal.add_ne_top.2 ⟨hψfin T le_rfl, hNfin⟩)).1 ?_
  rw [ENNReal.toReal_add (hψfin t ht) hPfin, ENNReal.toReal_add (hψfin T le_rfl) hNfin]
  linarith

/-- **Itô's formula in the mean as an inequality.** In the setting of
`HasItoDifferential.lintegral_comp_add_eq`, let `p` and `q` be real functions of time and outcome
with `0 ≤ p ≤ q + w`. Then `E ψ(X_t) + E ∫_t^T p ds ≤ E ψ(X_T) + E ∫_t^T q⁺ ds`. Nothing is asked of
`p` and `q` as to measurability. -/
theorem HasItoDifferential.lintegral_comp_add_le (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {X a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}
    (hX : HasItoDifferential hB T X a σ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hXs : ∫⁻ ω, runningSup (fun s ↦ X s ω) T ^ 2 ∂μ ≠ ∞)
    (ha : ∫⁻ ω, (∫⁻ s in Ioc 0 T, ‖a s ω‖ₑ ∂timeMeasure) ^ 2 ∂μ ≠ ∞)
    (hσ : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ j s ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψ0 : ∀ x, 0 ≤ ψ x) {C : ℝ≥0}
    (hψC : ∀ x, ψ x ≤ C * (1 + x ^ 2)) (h1 : ∀ x, |deriv ψ x| ≤ C * (1 + |x|))
    (h2 : ∀ x, |deriv (deriv ψ) x| ≤ C) {p q : ℝ≥0 → Ω → ℝ}
    (hpq : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, 0 ≤ p s ω ∧ p s ω ≤ q s ω + (deriv ψ (X s ω) * a s ω
      + (1 / 2) * (deriv (deriv ψ) (X s ω) * ∑ j, σ j s ω * σ j s ω)))
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, ENNReal.ofReal (ψ (X t ω)) ∂μ
        + ∫⁻ ω, ∫⁻ s in Ioc t T, ENNReal.ofReal (p s ω) ∂timeMeasure ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (ψ (X T ω)) ∂μ
        + ∫⁻ ω, ∫⁻ s in Ioc t T, ENNReal.ofReal (q s ω) ∂timeMeasure ∂μ := by
  obtain ⟨hw, -, hwp, h⟩ := hX.lintegral_comp_add_eq h0 hBc hXa hXc hXs ha hσ hψ hψ0 hψC h1 h2 ht
  set w : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv ψ (X s ω) * a s ω
    + (1 / 2) * (deriv (deriv ψ) (X s ω) * ∑ j, σ j s ω * σ j s ω)
  have hsub : Ioc t T ⊆ Ioc 0 T := Ioc_subset_Ioc_left zero_le
  have hPm : AEMeasurable (fun ω ↦ ∫⁻ s in Ioc t T, ENNReal.ofReal (w s ω) ∂timeMeasure) μ :=
    hwp.aemeasurable_setLIntegral ENNReal.measurable_ofReal t
  have hNm : AEMeasurable (fun ω ↦ ∫⁻ s in Ioc t T, ENNReal.ofReal (-w s ω) ∂timeMeasure) μ :=
    hwp.aemeasurable_setLIntegral (F := fun x ↦ ENNReal.ofReal (-x)) (by fun_prop) t
  have hPfin : ∫⁻ ω, ∫⁻ s in Ioc t T, ENNReal.ofReal (w s ω) ∂timeMeasure ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top hw (lintegral_mono fun ω ↦ (lintegral_mono fun s ↦
      Real.ofReal_le_eNorm _).trans (lintegral_mono_set hsub))
  have hpath : ∀ᵐ ω ∂μ, AEMeasurable (fun s ↦ w s ω) (timeMeasure.restrict (Ioc t T)) := by
    obtain ⟨v, -, hv, he⟩ := hwp
    filter_upwards [he] with ω hω
    exact ((hv ω).aestronglyMeasurable.aemeasurable.congr hω).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  have hle : ∫⁻ ω, ∫⁻ s in Ioc t T, ENNReal.ofReal (p s ω) ∂timeMeasure ∂μ
        + ∫⁻ ω, ∫⁻ s in Ioc t T, ENNReal.ofReal (-w s ω) ∂timeMeasure ∂μ
      ≤ ∫⁻ ω, ∫⁻ s in Ioc t T, ENNReal.ofReal (q s ω) ∂timeMeasure ∂μ
        + ∫⁻ ω, ∫⁻ s in Ioc t T, ENNReal.ofReal (w s ω) ∂timeMeasure ∂μ := by
    rw [← lintegral_add_right' _ hNm, ← lintegral_add_right' _ hPm]
    refine lintegral_mono_ae ?_
    filter_upwards [hpath, hpq] with ω hω hω'
    have hωn : AEMeasurable (fun s ↦ ENNReal.ofReal (-w s ω)) (timeMeasure.restrict (Ioc t T)) :=
      hω.neg.ennreal_ofReal
    rw [← lintegral_add_right' _ hωn, ← lintegral_add_right' _ hω.ennreal_ofReal]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hω'] with s hs
    obtain ⟨h3, h4⟩ := hs
    change p s ω ≤ q s ω + w s ω at h4
    rcases le_total 0 (w s ω) with h5 | h5
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 h5), add_zero]
      exact (ENNReal.ofReal_le_ofReal h4).trans ENNReal.ofReal_add_le
    · rw [ENNReal.ofReal_of_nonpos h5, add_zero, ← ENNReal.ofReal_add h3 (neg_nonneg.2 h5)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (ENNReal.add_le_add_iff_right hPfin).1 ?_
  calc _ = (∫⁻ ω, ENNReal.ofReal (ψ (X T ω)) ∂μ
          + ∫⁻ ω, ∫⁻ s in Ioc t T, ENNReal.ofReal (-w s ω) ∂timeMeasure ∂μ)
        + ∫⁻ ω, ∫⁻ s in Ioc t T, ENNReal.ofReal (p s ω) ∂timeMeasure ∂μ := by
        rw [← h]
        ring
    _ ≤ _ := by
        rw [add_assoc, add_assoc]
        gcongr _ + ?_
        rw [add_comm]
        exact hle

/-- **The square of an Itô process in the mean**: if `dX = a dt + ∑ⱼ σⱼ dBʲ` on `[0, T]`, then
`E X_t² + E ∫_t^T ∑ⱼ σⱼ² ds ≤ E X_T² + 2 E ∫_t^T |X| |a| ds`, under the moment conditions of
`HasItoDifferential.lintegral_comp_add_eq`. -/
theorem HasItoDifferential.lintegral_sq_add_le (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {X a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}
    (hX : HasItoDifferential hB T X a σ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hXs : ∫⁻ ω, runningSup (fun s ↦ X s ω) T ^ 2 ∂μ ≠ ∞)
    (ha : ∫⁻ ω, (∫⁻ s in Ioc 0 T, ‖a s ω‖ₑ ∂timeMeasure) ^ 2 ∂μ ≠ ∞)
    (hσ : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ j s ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂μ + ∫⁻ ω, ∫⁻ s in Ioc t T, ∑ j, ‖σ j s ω‖ₑ ^ 2 ∂timeMeasure ∂μ
      ≤ ∫⁻ ω, ‖X T ω‖ₑ ^ 2 ∂μ
        + ∫⁻ ω, ∫⁻ s in Ioc t T, 2 * (‖X s ω‖ₑ * ‖a s ω‖ₑ) ∂timeMeasure ∂μ := by
  have hd : deriv (fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x := by
    ext x
    simp
  have hd2 : deriv (fun x : ℝ ↦ 2 * x) = fun _ ↦ 2 := by
    ext x
    simp
  have h := hX.lintegral_comp_add_le h0 hBc hXa hXc hXs ha hσ (ψ := fun x ↦ x ^ 2) (C := 2)
    (by fun_prop) (fun x ↦ sq_nonneg x)
    (fun x ↦ by push_cast; nlinarith [sq_nonneg x]) (fun x ↦ by
      rw [hd, abs_mul, abs_two]
      push_cast
      linarith [abs_nonneg x]) (fun x ↦ by
      rw [hd, hd2]
      simp)
    (p := fun s ω ↦ ∑ j, σ j s ω ^ 2) (q := fun s ω ↦ 2 * (|X s ω| * |a s ω|))
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ⟨by positivity, by
      rw [hd, hd2]
      have h1 : -(X s ω * a s ω) ≤ |X s ω| * |a s ω| := (neg_le_abs _).trans_eq (abs_mul _ _)
      simp only [sq]
      linarith⟩) ht
  have hsq (x : ℝ) : ENNReal.ofReal (x ^ 2) = ‖x‖ₑ ^ 2 := by
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), Real.eNorm_eq_ofReal_abs]
  simpa only [hsq, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sq_nonneg _,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_ofNat,
    ← Real.eNorm_eq_ofReal_abs] using h

/-- **The maximum of an Itô process in the mean square, from its value at the horizon.** If
`dX = a dt + ∑ⱼ σⱼ dBʲ` on `[0, T]` for a family of `m` Brownian motions, then
`E sup_{t ≤ T} |X_t|² ≤ (3 + 48 m) (E X_T² + E (∫₀ᵀ |a| dt)² + E ∫₀ᵀ ∑ⱼ σⱼ² dt)`. The right side may
be infinite. -/
theorem HasItoDifferential.lintegral_runningSup_sq_le (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {X a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ} (hX : HasItoDifferential hB T X a σ) :
    ∫⁻ ω, runningSup (fun s ↦ X s ω) T ^ 2 ∂μ
      ≤ (3 + 48 * Fintype.card J : ℝ≥0) * (∫⁻ ω, ‖X T ω‖ₑ ^ 2 ∂μ
        + ∫⁻ ω, (∫⁻ s in Ioc 0 T, ‖a s ω‖ₑ ∂timeMeasure) ^ 2 ∂μ
        + ∑ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ j s ω‖ₑ ^ 2 ∂timeMeasure ∂μ) := by
  have ham := hX.drift
  obtain ⟨x, a', σ', hσ', hx, ha', hai, hae, hσe, he⟩ := hX
  let N (j : J) (ω : Ω) : ℝ≥0∞ :=
    runningSup (fun s ↦ localItoMod (hB.filtered j) (hσ' j) s ω) T
  let G (ω : Ω) : ℝ≥0∞ := ∫⁻ s in Ioc 0 T, ‖a s ω‖ₑ ∂timeMeasure
  have hG : AEMeasurable G μ := ham.aemeasurable_setLIntegral measurable_eNorm 0
  have hNm (j : J) : AEMeasurable (N j) μ := aemeasurable_runningSup
    (fun s ↦ ((localItoMod_isStronglyPredictable (hB.filtered j) (hBc j) (hσ' j)).stronglyAdapted s
      |>.mono (ℱ.le s)).aestronglyMeasurable)
    (localItoMod_continuousOn (hB.filtered j) (hBc j) (hσ' j))
  have hGe : ∀ᵐ ω ∂μ, ∫⁻ s in Ioc 0 T, ‖a' s ω‖ₑ ∂timeMeasure = G ω := by
    filter_upwards [hae] with ω hω
    exact lintegral_congr_ae (hω.mono fun s hs ↦ by simp only [hs])
  -- the pathwise bound, from the horizon
  have hpath : ∀ᵐ ω ∂μ, runningSup (fun s ↦ X s ω) T
      ≤ ‖X T ω‖ₑ + G ω + 2 * ∑ j, N j ω := by
    filter_upwards [he, hGe] with ω h1 h2
    refine runningSup_le fun t ht ↦ ?_
    have h3 : driftPath a' T ω = driftPath a' t ω + ∫ s in Ioc t T, a' s ω ∂timeMeasure := by
      rw [driftPath, driftPath, ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc (IntegrableOn.mono_set (hai ω) (Ioc_subset_Ioc_right ht))
        (IntegrableOn.mono_set (hai ω) (Ioc_subset_Ioc_left zero_le)),
        Ioc_union_Ioc_eq_Ioc zero_le ht]
    have h4 : X t ω = X T ω - ∫ s in Ioc t T, a' s ω ∂timeMeasure
        - (∑ j, localItoMod (hB.filtered j) (hσ' j) T ω
          - ∑ j, localItoMod (hB.filtered j) (hσ' j) t ω) := by
      rw [h1 T le_rfl, h1 t ht, h3]
      ring
    have h5 (s : ℝ≥0) (hs : s ≤ T) :
        ‖∑ j, localItoMod (hB.filtered j) (hσ' j) s ω‖ₑ ≤ ∑ j, N j ω :=
      (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
        enorm_le_runningSup (fun s ↦ localItoMod (hB.filtered j) (hσ' j) s ω) hs)
    rw [h4, two_mul]
    refine eNorm_sub_le.trans (add_le_add (eNorm_sub_le.trans (add_le_add le_rfl ?_))
      (eNorm_sub_le.trans (add_le_add (h5 T le_rfl) (h5 t ht))))
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_trans ?_ h2.le)
    exact lintegral_mono_set (Ioc_subset_Ioc_left zero_le)
  have hdoob (j : J) : ∫⁻ ω, N j ω ^ 2 ∂μ
      ≤ 4 * ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ j s ω‖ₑ ^ 2 ∂timeMeasure ∂μ := by
    refine (lintegral_iSup_localItoMod_sq_le (hB.filtered j) (hBc j) (hσ' j) le_rfl).trans_eq ?_
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hσe j] with ω hω
    exact lintegral_congr_ae (hω.mono fun s hs ↦ by simp only [hs])
  let m : ℝ≥0∞ := Fintype.card J
  calc ∫⁻ ω, runningSup (fun s ↦ X s ω) T ^ 2 ∂μ
    _ ≤ ∫⁻ ω, (3 * ‖X T ω‖ₑ ^ 2 + 3 * G ω ^ 2 + 12 * m * ∑ j, N j ω ^ 2) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hpath] with ω hω
      refine (pow_le_pow_left₀ zero_le hω 2).trans ((sq_add_three_le _ _ _).trans ?_)
      gcongr _ + ?_
      rw [mul_pow, ← mul_assoc]
      calc 3 * 2 ^ 2 * (∑ j, N j ω) ^ 2
        _ ≤ 3 * 2 ^ 2 * (m * ∑ j, N j ω ^ 2) := by
          gcongr
          exact sq_sum_le_card_mul _ _
        _ = 12 * m * ∑ j, N j ω ^ 2 := by ring
    _ ≤ 3 * ∫⁻ ω, ‖X T ω‖ₑ ^ 2 ∂μ + 3 * ∫⁻ ω, G ω ^ 2 ∂μ
        + 12 * m * ∑ j, ∫⁻ ω, N j ω ^ 2 ∂μ := by
      rw [lintegral_add_right' _ ((Finset.aemeasurable_fun_sum _ fun j _ ↦
          (hNm j).pow_const 2).const_mul _),
        lintegral_add_right' _ ((hG.pow_const 2).const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul' _ _ (by finiteness),
        lintegral_finsetSum' _ fun j _ ↦ (hNm j).pow_const 2]
    _ ≤ 3 * ∫⁻ ω, ‖X T ω‖ₑ ^ 2 ∂μ + 3 * ∫⁻ ω, G ω ^ 2 ∂μ
        + 12 * m * ∑ j, 4 * ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ j s ω‖ₑ ^ 2 ∂timeMeasure ∂μ := by
      gcongr with j
      exact hdoob j
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_add, mul_add]
      push_cast
      refine add_le_add (add_le_add ?_ ?_) ?_
      · gcongr
        exact le_self_add
      · gcongr
        exact le_self_add
      · rw [← mul_assoc]
        gcongr
        refine le_add_left (le_of_eq ?_)
        ring

/-- A bounded process has a finite moment of every order in time and outcome. -/
theorem lintegral_setLIntegral_eNorm_pow_ne_top_of_bound {u : ℝ≥0 → Ω → ℝ} {C : ℝ}
    (h : ∀ s ω, |u s ω| ≤ C) (T : ℝ≥0) (n : ℕ) :
    ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖u s ω‖ₑ ^ n ∂timeMeasure ∂μ ≠ ∞ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ _ : Ω, ∫⁻ _ in Ioc 0 T, ‖C‖ₑ ^ n ∂timeMeasure ∂μ) ?_
    (lintegral_mono fun ω ↦ lintegral_mono fun s ↦ pow_le_pow_left₀ zero_le ?_ n)
  · simp only [lintegral_const, measure_univ, mul_one, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) measure_Ioc_lt_top.ne
  · rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((h s ω).trans (le_abs_self _))

/-- The maximum of an integral with a square-integrable integrand is integrable, by Doob. -/
private theorem lintegral_runningSup_localItoMod_ne_top {W v : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownian W ℱ μ) (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    (hv : PathwiseSquareIntegrable ℱ T v)
    (hv2 : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖v s ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞) :
    ∫⁻ ω, runningSup (fun s ↦ localItoMod hW hv s ω) T ∂μ ≠ ∞ := by
  let N (ω : Ω) : ℝ≥0∞ := runningSup (fun s ↦ localItoMod hW hv s ω) T
  have h2 : ∫⁻ ω, N ω ^ 2 ∂μ ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (a := 4) ENNReal.ofNat_ne_top hv2)
    (lintegral_iSup_localItoMod_sq_le hW hWc hv le_rfl)
  have h1 : AEMeasurable (fun _ : Ω ↦ (1 : ℝ≥0∞)) μ := aemeasurable_const
  refine ne_top_of_le_ne_top (b := ∫⁻ ω, (1 + N ω ^ 2) ∂μ) ?_ (lintegral_mono fun ω ↦ ?_)
  · rw [lintegral_add_left' h1]
    simpa using h2
  · change N ω ≤ 1 + N ω ^ 2
    rcases le_total (N ω) 1 with h | h
    · exact h.trans le_self_add
    · exact (le_self_pow₀ h two_ne_zero).trans le_add_self

/-- **The increments of an Itô process have an integrable maximum** when the drift is integrable
in time and outcome and the noise coefficients are square integrable in time and outcome. Each noise
integral has a maximum in `L²`, by Doob's inequality. Nothing is asked of the start. -/
theorem HasItoDifferential.lintegral_runningSup_sub_ne_top
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {X a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}
    (hX : HasItoDifferential hB T X a σ)
    (ha : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖a s ω‖ₑ ∂timeMeasure ∂μ ≠ ∞)
    (hσ : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ j s ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞) :
    ∫⁻ ω, runningSup (fun s ↦ X s ω - X 0 ω) T ∂μ ≠ ∞ := by
  obtain ⟨x, a', σ', hσ', -, -, -, hae, hσe, he⟩ := hX
  let N (j : J) (ω : Ω) : ℝ≥0∞ :=
    runningSup (fun s ↦ localItoMod (hB.filtered j) (hσ' j) s ω) T
  let G (ω : Ω) : ℝ≥0∞ := ∫⁻ s in Ioc 0 T, ‖a s ω‖ₑ ∂timeMeasure
  have hNm (j : J) : AEMeasurable (N j) μ := aemeasurable_runningSup
    (fun s ↦ ((localItoMod_isStronglyPredictable (hB.filtered j) (hBc j) (hσ' j)).stronglyAdapted
      s |>.mono (ℱ.le s)).aestronglyMeasurable)
    (localItoMod_continuousOn (hB.filtered j) (hBc j) (hσ' j))
  have hN (j : J) : ∫⁻ ω, N j ω ∂μ ≠ ∞ := by
    refine lintegral_runningSup_localItoMod_ne_top (hB.filtered j) (hBc j) (hσ' j) ?_
    refine ne_of_eq_of_ne (lintegral_congr_ae ?_) (hσ j)
    filter_upwards [hσe j] with ω hω
    exact lintegral_congr_ae (hω.mono fun s hs ↦ by simp only [hs])
  have hpath : ∀ᵐ ω ∂μ, runningSup (fun s ↦ X s ω - X 0 ω) T ≤ G ω + ∑ j, N j ω := by
    filter_upwards [he, hae, ae_all_iff.2 fun j ↦
      localItoMod_zero_ae (hB.filtered j) (hBc j) (hσ' j)] with ω h1 h2 h3
    have h0 : X 0 ω = x ω := by
      rw [h1 0 zero_le]
      simp only [h3, Pi.zero_apply, Finset.sum_const_zero, driftPath, Ioc_self,
        setIntegral_empty, add_zero]
    refine runningSup_le fun t ht ↦ ?_
    change ‖X t ω - X 0 ω‖ₑ ≤ _
    rw [h1 t ht, ← h0, add_assoc, add_sub_cancel_left]
    refine (eNorm_add_le _ _).trans (add_le_add ?_
      ((eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
        enorm_le_runningSup (fun s ↦ localItoMod (hB.filtered j) (hσ' j) s ω) ht)))
    refine (eNorm_integral_le_lintegral_eNorm _).trans
      ((lintegral_mono_set (Ioc_subset_Ioc_right ht)).trans_eq ?_)
    exact lintegral_congr_ae (h2.mono fun s hs ↦ by simp only [hs])
  have hs : AEMeasurable (fun ω ↦ ∑ j, N j ω) μ :=
    Finset.aemeasurable_fun_sum _ fun j _ ↦ hNm j
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hpath)
  rw [lintegral_add_right' _ hs, lintegral_finsetSum' _ fun j _ ↦ hNm j]
  exact ENNReal.add_ne_top.2 ⟨ha, ENNReal.sum_ne_top.2 fun j _ ↦ hN j⟩

/-- **The maximum of an Itô process is integrable** when the start is, the drift is integrable in
time and outcome and the noise coefficients are square integrable in time and outcome. -/
theorem HasItoDifferential.lintegral_runningSup_ne_top (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {X a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ} (hX : HasItoDifferential hB T X a σ)
    (hX0 : Integrable (X 0) μ)
    (ha : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖a s ω‖ₑ ∂timeMeasure ∂μ ≠ ∞)
    (hσ : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ j s ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞) :
    ∫⁻ ω, runningSup (fun s ↦ X s ω) T ∂μ ≠ ∞ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ ω, (‖X 0 ω‖ₑ + runningSup (fun s ↦ X s ω - X 0 ω) T) ∂μ) ?_
    (lintegral_mono fun ω ↦ runningSup_le fun t ht ↦ ?_)
  · rw [lintegral_add_left' hX0.1.aemeasurable.eNorm]
    exact ENNReal.add_ne_top.2 ⟨(hasFiniteIntegral_iff_eNorm.1 hX0.2).ne,
      hX.lintegral_runningSup_sub_ne_top hBc ha hσ⟩
  · change ‖X t ω‖ₑ ≤ _
    refine le_trans ?_ (add_le_add le_rfl (enorm_le_runningSup (fun s ↦ X s ω - X 0 ω) ht))
    refine le_trans (le_of_eq ?_) (eNorm_add_le (X 0 ω) (X t ω - X 0 ω))
    rw [add_sub_cancel]

/-- **The maximum of a system of Itô processes in the mean square, from its value at the horizon.**
If `dXⁱ = aⁱ dt + ∑ⱼ σⁱʲ dBʲ` on `[0, T]` for `n` processes and `m` Brownian motions, then
`E sup_{t ≤ T} |X_t|² ≤ n² (3 + 48 m) (E |X_T|² + E (∫₀ᵀ |a| dt)² + m E ∫₀ᵀ |σ|² dt)`, in the
maximum norms. The Brownian motions and `X` have continuous paths, and the right side may be
infinite. -/
theorem lintegral_runningSup_sq_le_of_components {ι : Type*} [Fintype ι]
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {X a : ℝ≥0 → Ω → ι → ℝ} {σ : ℝ≥0 → Ω → ι → J → ℝ}
    (hX : ∀ i, HasItoDifferential hB T (fun t ω ↦ X t ω i) (fun t ω ↦ a t ω i)
      fun j t ω ↦ σ t ω i j)
    (hXm : ∀ t, Measurable (X t)) (hXc : ∀ ω, Continuous fun t ↦ X t ω) :
    ∫⁻ ω, runningSup (fun s ↦ X s ω) T ^ 2 ∂μ
      ≤ (Fintype.card ι ^ 2 * (3 + 48 * Fintype.card J) : ℝ≥0) * (∫⁻ ω, ‖X T ω‖ₑ ^ 2 ∂μ
        + ∫⁻ ω, (∫⁻ s in Ioc 0 T, ‖a s ω‖ₑ ∂timeMeasure) ^ 2 ∂μ
        + Fintype.card J * ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ s ω‖ₑ ^ 2 ∂timeMeasure ∂μ) := by
  have hn (x : ι → ℝ) (i : ι) : ‖x i‖ₑ ≤ ‖x‖ₑ := eNorm_le_iff_norm_le.2 (norm_le_pi_norm x i)
  have hn' (x : ι → J → ℝ) (i : ι) (j : J) : ‖x i j‖ₑ ≤ ‖x‖ₑ :=
    eNorm_le_iff_norm_le.2 ((norm_le_pi_norm _ j).trans (norm_le_pi_norm x i))
  let S (i : ι) (ω : Ω) : ℝ≥0∞ := runningSup (fun s ↦ X s ω i) T
  have hS (i : ι) : AEMeasurable (S i) μ := aemeasurable_runningSup
    (fun s ↦ ((measurable_pi_apply i).comp (hXm s)).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ((continuous_apply i).comp (hXc ω)).continuousOn)
  let R : ℝ≥0∞ := ∫⁻ ω, ‖X T ω‖ₑ ^ 2 ∂μ
    + ∫⁻ ω, (∫⁻ s in Ioc 0 T, ‖a s ω‖ₑ ∂timeMeasure) ^ 2 ∂μ
    + Fintype.card J * ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ s ω‖ₑ ^ 2 ∂timeMeasure ∂μ
  have hle (i : ι) : ∫⁻ ω, S i ω ^ 2 ∂μ ≤ (3 + 48 * Fintype.card J : ℝ≥0) * R := by
    refine ((hX i).lintegral_runningSup_sq_le hBc).trans ?_
    dsimp only [R]
    gcongr with ω ω s
    · exact hn _ i
    · exact hn _ i
    · refine (Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ ?_).trans_eq
        (by rw [nsmul_eq_mul, Finset.card_univ])
      gcongr with ω s
      exact hn' _ i j
  calc ∫⁻ ω, runningSup (fun s ↦ X s ω) T ^ 2 ∂μ
    _ ≤ ∫⁻ ω, Fintype.card ι * ∑ i, S i ω ^ 2 ∂μ := by
      refine lintegral_mono fun ω ↦ ?_
      refine (pow_le_pow_left₀ zero_le (runningSup_le fun s hs ↦ ?_) 2).trans
        (sq_sum_le_card_mul Finset.univ fun i ↦ S i ω)
      have h1 := pi_enorm_pow_le_sum (X s ω) one_ne_zero
      simp only [pow_one] at h1
      exact h1.trans (Finset.sum_le_sum fun i _ ↦ enorm_le_runningSup (fun s ↦ X s ω i) hs)
    _ = Fintype.card ι * ∑ i, ∫⁻ ω, S i ω ^ 2 ∂μ := by
      rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
        lintegral_finsetSum' _ fun i _ ↦ (hS i).pow_const 2]
    _ ≤ Fintype.card ι * (Fintype.card ι * ((3 + 48 * Fintype.card J : ℝ≥0) * R)) := by
      gcongr
      exact (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ hle i).trans_eq
        (by rw [nsmul_eq_mul, Finset.card_univ])
    _ = _ := by
      push_cast
      ring

/-- **The square of a system of Itô processes in the mean**: if `dXⁱ = aⁱ dt + ∑ⱼ σⁱʲ dBʲ` on
`[0, T]` for `n` processes, then
`E |X_t|² + E ∫_t^T |σ|² ds ≤ n (E |X_T|² + 2 E ∫_t^T |X| |a| ds)`, in the maximum norms. The
filtration contains the null sets, `X` is adapted, the Brownian motions and `X` have continuous
paths, `σ` is jointly measurable, and the maximum of `|X|`, the integral of `|a|` and `|σ|` have
finite second moments, as in `HasItoDifferential.lintegral_sq_add_le`. -/
theorem lintegral_sq_add_le_of_components {ι : Type*} [Fintype ι] (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {X a : ℝ≥0 → Ω → ι → ℝ} {σ : ℝ≥0 → Ω → ι → J → ℝ}
    (hX : ∀ i, HasItoDifferential hB T (fun t ω ↦ X t ω i) (fun t ω ↦ a t ω i)
      fun j t ω ↦ σ t ω i j)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hσm : Measurable (Function.uncurry σ))
    (hXs : ∫⁻ ω, runningSup (fun s ↦ X s ω) T ^ 2 ∂μ ≠ ∞)
    (ha : ∫⁻ ω, (∫⁻ s in Ioc 0 T, ‖a s ω‖ₑ ∂timeMeasure) ^ 2 ∂μ ≠ ∞)
    (hσ : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ s ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞) {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂μ + ∫⁻ ω, ∫⁻ s in Ioc t T, ‖σ s ω‖ₑ ^ 2 ∂timeMeasure ∂μ
      ≤ Fintype.card ι * (∫⁻ ω, ‖X T ω‖ₑ ^ 2 ∂μ
        + ∫⁻ ω, ∫⁻ s in Ioc t T, 2 * (‖X s ω‖ₑ * ‖a s ω‖ₑ) ∂timeMeasure ∂μ) := by
  have hn (x : ι → ℝ) (i : ι) : ‖x i‖ₑ ≤ ‖x‖ₑ := eNorm_le_iff_norm_le.2 (norm_le_pi_norm x i)
  have hn' (x : ι → J → ℝ) (i : ι) (j : J) : ‖x i j‖ₑ ≤ ‖x‖ₑ :=
    eNorm_le_iff_norm_le.2 ((norm_le_pi_norm _ j).trans (norm_le_pi_norm x i))
  have hle (i : ι) : ∫⁻ ω, ‖X t ω i‖ₑ ^ 2 ∂μ
      + ∫⁻ ω, ∫⁻ s in Ioc t T, ∑ j, ‖σ s ω i j‖ₑ ^ 2 ∂timeMeasure ∂μ
      ≤ ∫⁻ ω, ‖X T ω‖ₑ ^ 2 ∂μ
        + ∫⁻ ω, ∫⁻ s in Ioc t T, 2 * (‖X s ω‖ₑ * ‖a s ω‖ₑ) ∂timeMeasure ∂μ := by
    have h1 : ∫⁻ ω, runningSup (fun s ↦ X s ω i) T ^ 2 ∂μ ≠ ∞ := by
      refine ne_top_of_le_ne_top hXs ?_
      gcongr with ω
      exact runningSup_le fun s hs ↦ (hn _ i).trans (enorm_le_runningSup (fun s ↦ X s ω) hs)
    have h2 : ∫⁻ ω, (∫⁻ s in Ioc 0 T, ‖a s ω i‖ₑ ∂timeMeasure) ^ 2 ∂μ ≠ ∞ := by
      refine ne_top_of_le_ne_top ha ?_
      gcongr with ω s
      exact hn _ i
    have h3 (j : J) : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ s ω i j‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞ := by
      refine ne_top_of_le_ne_top hσ ?_
      gcongr with ω s
      exact hn' _ i j
    refine ((hX i).lintegral_sq_add_le h0 hBc
      (fun s ↦ (measurable_pi_apply i).stronglyMeasurable.comp_measurable (hXa s).measurable)
      (fun ω ↦ (continuous_apply i).comp (hXc ω)) h1 h2 h3 ht).trans ?_
    gcongr with ω ω s
    · exact hn _ i
    · exact hn _ i
    · exact hn _ i
  have hm (i : ι) : Measurable fun ω ↦ ‖X t ω i‖ₑ ^ 2 :=
    ((measurable_pi_apply i).comp ((hXa t).mono (ℱ.le t)).measurable).eNorm.pow_const 2
  have hσi (i : ι) (j : J) : Measurable fun p : ℝ≥0 × Ω ↦ σ p.1 p.2 i j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hσm)
  have hσs (i : ι) (ω : Ω) : Measurable fun s ↦ ∑ j, ‖σ s ω i j‖ₑ ^ 2 :=
    Finset.measurable_fun_sum _ fun j _ ↦
      ((hσi i j).comp (measurable_prodMk_right (y := ω))).eNorm.pow_const 2
  have hσt (i : ι) : Measurable fun ω ↦ ∫⁻ s in Ioc t T, ∑ j, ‖σ s ω i j‖ₑ ^ 2 ∂timeMeasure :=
    Measurable.lintegral_prod_left' (f := fun p : ℝ≥0 × Ω ↦ ∑ j, ‖σ p.1 p.2 i j‖ₑ ^ 2)
      (Finset.measurable_fun_sum _ fun j _ ↦ (hσi i j).eNorm.pow_const 2)
  calc ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂μ + ∫⁻ ω, ∫⁻ s in Ioc t T, ‖σ s ω‖ₑ ^ 2 ∂timeMeasure ∂μ
    _ ≤ ∫⁻ ω, ∑ i, ‖X t ω i‖ₑ ^ 2 ∂μ
        + ∫⁻ ω, ∑ i, ∫⁻ s in Ioc t T, ∑ j, ‖σ s ω i j‖ₑ ^ 2 ∂timeMeasure ∂μ := by
      refine add_le_add (lintegral_mono fun ω ↦ pi_enorm_pow_le_sum _ two_ne_zero)
        (lintegral_mono fun ω ↦ ?_)
      rw [← lintegral_finsetSum _ fun i _ ↦ hσs i ω]
      exact lintegral_mono fun s ↦ (pi_enorm_pow_le_sum _ two_ne_zero).trans
        (Finset.sum_le_sum fun i _ ↦ pi_enorm_pow_le_sum _ two_ne_zero)
    _ = ∑ i, (∫⁻ ω, ‖X t ω i‖ₑ ^ 2 ∂μ
        + ∫⁻ ω, ∫⁻ s in Ioc t T, ∑ j, ‖σ s ω i j‖ₑ ^ 2 ∂timeMeasure ∂μ) := by
      rw [lintegral_finsetSum _ fun i _ ↦ hm i,
        lintegral_finsetSum _ fun i _ ↦ hσt i,
        Finset.sum_add_distrib]
    _ ≤ _ := (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ hle i).trans_eq
      (by rw [nsmul_eq_mul, Finset.card_univ])

/-- **A sum of Itô integrals of square-integrable integrands is a martingale.** For integrands that
are square integrable in time and outcome, the sum of the integrals against the members of a
Brownian family has a continuous version that is a martingale. The filtration contains the null
sets. The process is constant after `T`. -/
theorem exists_martingale_sum_localItoMod (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {σ : J → ℝ≥0 → Ω → ℝ} (hσ : ∀ j, PathwiseSquareIntegrable ℱ T (σ j))
    (hσ2 : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ j s ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞) :
    ∃ M : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun t ↦ M t ω) ∧ Martingale M ℱ μ ∧
      ∀ᵐ ω ∂μ, ∀ t, M t ω = ∑ j, localItoMod (hB.filtered j) (hσ j) (min t T) ω := by
  obtain ⟨M, hMc, hMa, hMl, hMe⟩ := CommonIto.exists_isLocalMartingale_sum_localItoMod h0
    (fun j ↦ hB.filtered j) hBc hσ
  refine ⟨M, hMc, ?_, hMe⟩
  let N (j : J) (ω : Ω) : ℝ≥0∞ :=
    runningSup (fun s ↦ localItoMod (hB.filtered j) (hσ j) s ω) T
  have hNm (j : J) : AEMeasurable (N j) μ := aemeasurable_runningSup
    (fun s ↦ ((localItoMod_isStronglyPredictable (hB.filtered j) (hBc j) (hσ j)).stronglyAdapted s
      |>.mono (ℱ.le s)).aestronglyMeasurable)
    (localItoMod_continuousOn (hB.filtered j) (hBc j) (hσ j))
  have hN2 (j : J) : ∫⁻ ω, N j ω ^ 2 ∂μ ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (a := 4) ENNReal.ofNat_ne_top (hσ2 j))
    (lintegral_iSup_localItoMod_sq_le (hB.filtered j) (hBc j) (hσ j) le_rfl)
  have hN (j : J) : ∫⁻ ω, N j ω ∂μ ≠ ∞ := by
    have h1 : AEMeasurable (fun _ : Ω ↦ (1 : ℝ≥0∞)) μ := aemeasurable_const
    refine ne_top_of_le_ne_top (b := ∫⁻ ω, (1 + N j ω ^ 2) ∂μ) ?_ (lintegral_mono fun ω ↦ ?_)
    · rw [lintegral_add_left' h1]
      simpa using hN2 j
    · rcases le_total (N j ω) 1 with h | h
      · exact h.trans le_self_add
      · exact (le_self_pow₀ h two_ne_zero).trans le_add_self
  have hsm : AEMeasurable (fun ω ↦ ∑ j, N j ω) μ := Finset.aemeasurable_fun_sum _ fun j _ ↦ hNm j
  have hsfin : ∫⁻ ω, ∑ j, N j ω ∂μ ≠ ∞ := by
    rw [lintegral_finsetSum' _ fun j _ ↦ hNm j]
    exact ENNReal.sum_ne_top.2 fun j _ ↦ hN j
  refine (hMl.mono fun _ h ↦ h.1).martingale_of_dominated hMa fun _ ↦
    ⟨fun ω ↦ (∑ j, N j ω).toReal, integrable_toReal_of_lintegral_ne_top hsm hsfin, ?_⟩
  filter_upwards [hMe, ae_lt_top' hsm hsfin] with ω h1 h2 t _
  rw [← toReal_eNorm, h1 t]
  refine ENNReal.toReal_mono h2.ne ((eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  exact enorm_le_runningSup (fun s ↦ localItoMod (hB.filtered j) (hσ j) s ω) (min_le_right t T)

/-- **Every `L²` Itô integral is a local one.** The integral over `[0, T]` of an element of the
predictable `L²` space is the local integral of a predictable process with square-integrable paths,
which is square integrable in time and outcome. The filtration contains the null sets. -/
theorem exists_localItoMod_eq_itoIntegralCLM (h0 : nullsAlg mΩ μ ≤ ℱ 0) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownian W ℱ μ) (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ∃ (w : ℝ≥0 → Ω → ℝ) (hw : PathwiseSquareIntegrable ℱ T w),
      localItoMod hW hw T =ᵐ[μ] itoIntegralCLM hW T φ ∧
        ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖w s ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞ := by
  have hv : IsStronglyPredictable ℱ fun s ω ↦ φ (s, ω) := Lp.stronglyMeasurable φ
  have hvL : ∀ᵐ ω ∂μ, MemLp (fun s ↦ φ (s, ω)) 2 (timeMeasureT T) := by
    have h1 : Integrable (fun z ↦ φ z ^ 2) ((timeMeasureT T).prod μ) :=
      (memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp φ)).integrable_sq
    filter_upwards [h1.prod_left_ae] with ω h2
    exact (memLp_two_iff_integrable_sq ((hv.mono ℱ.predictable_le_prod).comp_measurable
      measurable_prodMk_right).aestronglyMeasurable).mpr h2
  obtain ⟨w, hw, hwe⟩ := (PredictableMemLp.of_ae h0 hv hvL).exists_pathwiseSquareIntegrable
  have hφ : ⇑φ =ᵐ[trimMeasureT (μ := μ) T ℱ] Function.uncurry w := by
    have hm : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | w z.1 z.2 = φ z} := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact measurableSet_eq_fun hw.predictable.measurable hv.measurable
    filter_upwards [ae_trimMeasureT_of_ae_ae hm hwe] with z h1 using h1.symm
  refine ⟨w, hw, ?_, ?_⟩
  · filter_upwards [localItoMod_eq_continuousMod hW hWc hw φ hφ,
      CommonContinuous.itoContinuousMod_modification hW T hWc φ le_rfl]
      with ω h1 h2
    rw [h1 T le_rfl, h2, CommonProcessGeneral.itoProcessCLM_terminal_eq hW T φ]
  · have hL : MemLp (Function.uncurry w) 2 (trimMeasureT (μ := μ) T ℱ) :=
      (memLp_congr_ae hφ).1 (Lp.memLp φ)
    have h1 := enorm_toLp_sq (f := Function.uncurry w) hw.predictable hL
    simp only [Function.uncurry_apply_pair] at h1
    rw [← h1]
    finiteness

omit [Fintype J] in
/-- If `G = F + (M_T - M_t)` with `F` known at `t` and a martingale `M` on the filtration with the
null sets added, then `F` is the conditional expectation of `G` on the filtration itself. -/
theorem ae_eq_condExp_of_martingale_sub {M : ℝ≥0 → Ω → ℝ} {F G : Ω → ℝ}
    (hM : Martingale M (nullAugmentation ℱ μ) μ) {t : ℝ≥0} (ht : t ≤ T)
    (hF : StronglyMeasurable[ℱ t] F) (hFi : Integrable F μ)
    (hG : G =ᵐ[μ] fun ω ↦ F ω + (M T ω - M t ω)) : F =ᵐ[μ] μ[G | ℱ t] := by
  have hMi : Integrable (fun ω ↦ M T ω - M t ω) μ := (hM.integrable T).sub (hM.integrable t)
  refine Filter.EventuallyEq.trans ?_ (condExp_sup_nulls (ℱ.le t) ((hFi.add hMi).congr hG.symm))
  refine Filter.EventuallyEq.trans ?_ (condExp_congr_ae (m := nullAugmentation ℱ μ t) hG).symm
  have hle := (nullAugmentation ℱ μ).le t
  filter_upwards [condExp_add hFi hMi (nullAugmentation ℱ μ t),
    condExp_sub (hM.integrable T) (hM.integrable t) (nullAugmentation ℱ μ t),
    hM.condExp_ae_eq ht] with ω h1 h2 h3
  have h4 : μ[M t | nullAugmentation ℱ μ t] ω = M t ω := by
    rw [condExp_of_stronglyMeasurable hle (hM.stronglyAdapted t) (hM.integrable t)]
  have h5 : μ[F | nullAugmentation ℱ μ t] ω = F ω := by
    rw [condExp_of_stronglyMeasurable hle (hF.mono le_sup_left) hFi]
  have h6 : μ[fun ω ↦ M T ω - M t ω | nullAugmentation ℱ μ t] ω = 0 := by
    refine h2.trans ?_
    rw [Pi.sub_apply, h3, h4, sub_self]
  refine (h1.trans ?_).symm
  rw [Pi.add_apply, h5, h6, add_zero]

/-- **The noise of an Itô process is a martingale** when the maximum of the process and the integral
of its drift are integrable: with `dX = a dt + ∑ⱼ σⱼ dBʲ` on `[0, T]`, the increments of `X` are
those of the integral of `a` and of a martingale. The differential and the martingale are on the
filtration with the null sets added. -/
theorem HasItoDifferential.exists_martingale (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {X a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}
    (hX : HasItoDifferential hB.nullAugmentation T X a σ)
    (hXm : ∀ s, AEStronglyMeasurable (X s) μ)
    (hXs : ∫⁻ ω, runningSup (fun s ↦ X s ω) T ∂μ ≠ ∞)
    (ha : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖a s ω‖ₑ ∂timeMeasure ∂μ ≠ ∞) :
    ∃ M : ℝ≥0 → Ω → ℝ, Martingale M (ItoLocalMartingale.nullAugmentation ℱ μ) μ ∧
      ∀ᵐ ω ∂μ, ∀ s ≤ T, ∀ r ≤ s,
        X s ω = X r ω + ∫ u in Ioc r s, a u ω ∂timeMeasure + (M s ω - M r ω) := by
  let S (ω : Ω) : ℝ≥0∞ := runningSup (fun s ↦ X s ω) T
  have hS : AEMeasurable S μ := aemeasurable_runningSup hXm (hX.ae_continuousOn hBc)
  let W (ω : Ω) : ℝ≥0∞ := ∫⁻ s in Ioc 0 T, ‖a s ω‖ₑ ∂timeMeasure
  have hWm : AEMeasurable W μ := hX.drift.aemeasurable_setLIntegral measurable_eNorm 0
  obtain ⟨x, a', σ', hσ', -, -, hai, hae, -, he⟩ := hX
  obtain ⟨M, -, hMa, hMl, hMe⟩ := CommonIto.exists_isLocalMartingale_sum_localItoMod le_sup_right
    (fun j ↦ hB.nullAugmentation.filtered j) hBc hσ'
  have hM : ∀ᵐ ω ∂μ, ∀ s, M s ω = X (min s T) ω - X 0 ω - driftPath a' (min s T) ω := by
    filter_upwards [hMe, he, ae_all_iff.2 fun j ↦ localItoMod_zero_ae
      (hB.nullAugmentation.filtered j) (hBc j) (hσ' j)] with ω h3 h4 h5 s
    have h6 := h4 0 zero_le
    simp only [h5, Pi.zero_apply, Finset.sum_const_zero, driftPath, Ioc_self, setIntegral_empty,
      add_zero] at h6
    rw [h3 s, h4 _ (min_le_right s T), h6]
    ring
  let b (ω : Ω) : ℝ≥0∞ := S ω + S ω + W ω
  have hbm : AEMeasurable b μ := (hS.add hS).add hWm
  have hbfin : ∫⁻ ω, b ω ∂μ ≠ ∞ := by
    rw [lintegral_add_right' _ hWm, lintegral_add_right' _ hS]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hXs, hXs⟩, ha⟩
  refine ⟨M, (hMl.mono fun _ h ↦ h.1).martingale_of_dominated hMa fun _ ↦
    ⟨fun ω ↦ (b ω).toReal, integrable_toReal_of_lintegral_ne_top hbm hbfin, ?_⟩, ?_⟩
  · filter_upwards [hM, hae, ae_lt_top' hbm hbfin] with ω h3 h4 h5 s _
    rw [← toReal_eNorm]
    refine ENNReal.toReal_mono h5.ne ?_
    rw [h3 s]
    refine eNorm_sub_le.trans (add_le_add (eNorm_sub_le.trans (add_le_add ?_ ?_)) ?_)
    · exact enorm_le_runningSup (fun s ↦ X s ω) (min_le_right _ _)
    · exact enorm_le_runningSup (fun s ↦ X s ω) zero_le
    · refine (eNorm_integral_le_lintegral_eNorm _).trans
        ((lintegral_mono_set (Ioc_subset_Ioc_right (min_le_right _ _))).trans_eq ?_)
      exact lintegral_congr_ae (h4.mono fun s hs ↦ by simp only [hs])
  · filter_upwards [hM, hae] with ω h3 h4 s hs r hr
    have hsub : Ioc r s ⊆ Ioc 0 T := Ioc_subset_Ioc zero_le hs
    have h6 : ∫ u in Ioc r s, a u ω ∂timeMeasure = ∫ u in Ioc r s, a' u ω ∂timeMeasure :=
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub
        (h4.mono fun s hs ↦ hs.symm))
    have h5 : driftPath a' s ω = driftPath a' r ω + ∫ u in Ioc r s, a u ω ∂timeMeasure := by
      rw [h6, driftPath, driftPath, ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc (IntegrableOn.mono_set (hai ω) (Ioc_subset_Ioc_right (hr.trans hs)))
        (IntegrableOn.mono_set (hai ω) hsub), Ioc_union_Ioc_eq_Ioc zero_le hr]
    rw [h3 s, h3 r, min_eq_left hs, min_eq_left (hr.trans hs), h5]
    ring

omit [IsProbabilityMeasure μ] in
private lemma integrable_of_runningSup {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ s, AEStronglyMeasurable (X s) μ)
    (hXs : ∫⁻ ω, runningSup (fun s ↦ X s ω) T ∂μ ≠ ∞) {t : ℝ≥0} (ht : t ≤ T) :
    Integrable (X t) μ := ⟨hXm t, by
  rw [hasFiniteIntegral_iff_eNorm]
  exact (lintegral_mono fun ω ↦ enorm_le_runningSup (fun s ↦ X s ω) ht).trans_lt hXs.lt_top⟩

/-- **A nonnegative drift has a finite mean** when the maximum of the process is integrable: if
`dX = a dt + ∑ⱼ σⱼ dBʲ` on `[0, T]` with `0 ≤ a`, and `sup_{t ≤ T} |X_t|` is integrable, then so is
`∫₀ᵀ a dt`. The negative of the noise is bounded below by `-2 sup |X|`, so it is a supermartingale.
The differential is on the filtration with the null sets added. -/
theorem HasItoDifferential.lintegral_drift_ne_top_of_nonneg
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {X a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}
    (hX : HasItoDifferential hB.nullAugmentation T X a σ)
    (hXm : ∀ s, AEStronglyMeasurable (X s) μ)
    (hXs : ∫⁻ ω, runningSup (fun s ↦ X s ω) T ∂μ ≠ ∞)
    (ha : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, 0 ≤ a s ω) :
    ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖a s ω‖ₑ ∂timeMeasure ∂μ ≠ ∞ := by
  have hS : AEMeasurable (fun ω ↦ runningSup (fun s ↦ X s ω) T) μ :=
    aemeasurable_runningSup hXm (hX.ae_continuousOn hBc)
  obtain ⟨a', -, hai, hae⟩ := hX.drift
  have hai' : ∀ᵐ ω ∂μ, Integrable (fun s ↦ a s ω) (timeMeasureT T) := hae.mono fun ω h ↦
    (memLp_one_iff_integrable.1 (hai ω)).congr h
  obtain ⟨M, hM, hMa, -, hM0, -, hMe⟩ := (hX.const_mul hBc (-1)).exists_isLocalMartingale
    le_sup_right hBc
  have hN : ∀ᵐ ω ∂μ, ∀ s, M s ω = X 0 ω - X (min s T) ω + driftPath a (min s T) ω := by
    filter_upwards [hMe] with ω h s
    have h1 : driftPath (fun s ω ↦ -1 * a s ω) (min s T) ω = -1 * driftPath a (min s T) ω :=
      integral_const_mul _ _
    linear_combination -(h s) - h1
  have hsup : Supermartingale M (ItoLocalMartingale.nullAugmentation ℱ μ) μ := by
    refine supermartingale_of_isLocalMartingale_of_integrable_le hM hMa
      ((integrable_const (0 : ℝ)).congr (ae_of_all _ fun ω ↦ (hM0 ω).symm)) fun _ ↦
        ⟨fun ω ↦ -(2 * (runningSup (fun s ↦ X s ω) T).toReal),
          ((integrable_toReal_of_lintegral_ne_top hS hXs).const_mul 2).neg, ?_⟩
    filter_upwards [hN, ha, ae_lt_top' hS hXs] with ω h1 h2 h3 s _
    have hb {t : ℝ≥0} (ht : t ≤ T) : |X t ω| ≤ (runningSup (fun s ↦ X s ω) T).toReal := by
      rw [← Real.norm_eq_abs, ← toReal_eNorm]
      exact ENNReal.toReal_mono h3.ne (enorm_le_runningSup (fun s ↦ X s ω) ht)
    have h4 : 0 ≤ driftPath a (min s T) ω := setIntegral_nonneg_of_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right (min_le_right s T)) h2)
    rw [h1 s]
    linarith [neg_le_of_abs_le (hb zero_le), le_of_abs_le (hb (min_le_right s T))]
  have hi : Integrable (fun ω ↦ driftPath a T ω) μ := by
    refine ((hsup.integrable T).add ((integrable_of_runningSup hXm hXs le_rfl).sub
      (integrable_of_runningSup hXm hXs zero_le))).congr ?_
    filter_upwards [hN] with ω h1
    have h2 := h1 T
    rw [min_self] at h2
    change M T ω + (X T ω - X 0 ω) = driftPath a T ω
    linear_combination h2
  refine ne_of_eq_of_ne (lintegral_congr_ae ?_) (hasFiniteIntegral_iff_eNorm.1 hi.2).ne
  filter_upwards [hai', ha] with ω h1 h2
  exact (lintegral_congr_ae (h2.mono fun s hs ↦ Real.eNorm_of_nonneg hs)).trans
    ((ofReal_integral_eq_lintegral_ofReal h1 h2).symm.trans
      (Real.eNorm_of_nonneg (setIntegral_nonneg_of_ae_restrict h2)).symm)

/-- The conditional mean of an adapted process whose Itô differential is taken on the filtration
with the null sets added; see `HasItoDifferential.ae_eq_condExp`. -/
theorem HasItoDifferential.ae_eq_condExp_of_nullAugmentation
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {X a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}
    (hX : HasItoDifferential hB.nullAugmentation T X a σ)
    (hXa : StronglyAdapted ℱ X) (hXs : ∫⁻ ω, runningSup (fun s ↦ X s ω) T ∂μ ≠ ∞)
    (ha : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖a s ω‖ₑ ∂timeMeasure ∂μ ≠ ∞) {t : ℝ≥0} (ht : t ≤ T) :
    X t =ᵐ[μ] μ[fun ω ↦ X T ω - ∫ s in Ioc t T, a s ω ∂timeMeasure | ℱ t] := by
  have hXm (s : ℝ≥0) : AEStronglyMeasurable (X s) μ := ((hXa s).mono (ℱ.le s)).aestronglyMeasurable
  obtain ⟨M, hM, hMe⟩ := HasItoDifferential.exists_martingale (hB := hB) hBc hX hXm hXs ha
  refine ae_eq_condExp_of_martingale_sub hM ht (hXa t) (integrable_of_runningSup hXm hXs ht) ?_
  filter_upwards [hMe] with ω h1
  rw [h1 T le_rfl t ht]
  ring

/-- **The increments of an Itô process in the mean, on an event known at the start.** Under the
conditions of `HasItoDifferential.ae_eq_condExp`, for `t ≤ s ≤ T` the variable `∫_t^s a du` is
integrable, and `E[X_s; A] = E[X_t; A] + E[∫_t^s a du; A]` for an event `A` known at `t`. -/
theorem HasItoDifferential.setIntegral_eq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {X a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}
    (hX : HasItoDifferential hB.nullAugmentation T X a σ)
    (hXm : ∀ s, AEStronglyMeasurable (X s) μ)
    (hXs : ∫⁻ ω, runningSup (fun s ↦ X s ω) T ∂μ ≠ ∞)
    (ha : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖a s ω‖ₑ ∂timeMeasure ∂μ ≠ ∞) {t s : ℝ≥0} (hts : t ≤ s)
    (hs : s ≤ T) {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :
    Integrable (fun ω ↦ ∫ u in Ioc t s, a u ω ∂timeMeasure) μ ∧ ∫ ω in A, X s ω ∂μ
      = ∫ ω in A, X t ω ∂μ + ∫ ω in A, ∫ u in Ioc t s, a u ω ∂timeMeasure ∂μ := by
  obtain ⟨M, hM, hMe⟩ := HasItoDifferential.exists_martingale (hB := hB) hBc hX hXm hXs ha
  have h1 := integrable_of_runningSup hXm hXs hs
  have h2 := integrable_of_runningSup hXm hXs (hts.trans hs)
  have h3 : (fun ω ↦ ∫ u in Ioc t s, a u ω ∂timeMeasure)
      =ᵐ[μ] fun ω ↦ X s ω - X t ω - (M s ω - M t ω) := by
    filter_upwards [hMe] with ω h4
    rw [h4 s hs t hts]
    ring
  have h5 := hM.setIntegral_eq hts ((le_sup_left : ℱ t ≤ ItoLocalMartingale.nullAugmentation ℱ μ t)
    A hA)
  have h6 : Integrable (fun ω ↦ X s ω - X t ω) μ := h1.sub h2
  have h7 : Integrable (fun ω ↦ M s ω - M t ω) μ := (hM.integrable s).sub (hM.integrable t)
  refine ⟨(h6.sub h7).congr h3.symm, ?_⟩
  rw [setIntegral_congr_ae ((ℱ.le t) A hA) (h3.mono fun ω h _ ↦ h),
    integral_sub h6.integrableOn h7.integrableOn, integral_sub h1.integrableOn h2.integrableOn,
    integral_sub (hM.integrable s).integrableOn (hM.integrable t).integrableOn, h5]
  ring

/-- **Itô's formula in the mean.** Let `dX = a dt + ∑ⱼ σⱼ dBʲ` on `[0, T]`, with `X`, `a` and the
`σⱼ` jointly measurable, `a` integrable in time and outcome and the `σⱼ` square integrable in time
and outcome. Let `f` be of class `C²` with `f'` and `f''` bounded and `f(X_0)` integrable. Then for
`τ ≤ T` the variable `f(X_τ)` is integrable, and
`E f(X_τ) = E f(X_0) + ∫₀^τ E[f'(X_s) a_s + ½ f''(X_s) ∑ⱼ σⱼ(s)²] ds`. Bounded `a` and `σⱼ` are
a case, by `lintegral_setLIntegral_eNorm_pow_ne_top_of_bound`. -/
theorem HasItoDifferential.integral_comp_eq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {X a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ} (hX : HasItoDifferential hB T X a σ)
    (hXm : Measurable (Function.uncurry X)) (ham : Measurable (Function.uncurry a))
    (hσm : ∀ j, Measurable (Function.uncurry (σ j)))
    (ha : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖a s ω‖ₑ ∂timeMeasure ∂μ ≠ ∞)
    (hσ : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ j s ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {C₁ C₂ : ℝ}
    (h1 : ∀ x, |deriv f x| ≤ C₁) (h2 : ∀ x, |deriv (deriv f) x| ≤ C₂)
    (hX0 : Integrable (fun ω ↦ f (X 0 ω)) μ) {τ : ℝ≥0} (hτ : τ ≤ T) :
    Integrable (fun ω ↦ f (X τ ω)) μ ∧ ∫ ω, f (X τ ω) ∂μ = ∫ ω, f (X 0 ω) ∂μ
      + ∫ s in Ioc 0 τ, ∫ ω, (deriv f (X s ω) * a s ω
          + 1 / 2 * (deriv (deriv f) (X s ω) * ∑ j, σ j s ω * σ j s ω)) ∂μ ∂timeMeasure := by
  have hf' : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' (n := 1) (by rwa [one_add_one_eq_two])
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (h1 0)
  have hC₂ : 0 ≤ C₂ := (abs_nonneg _).trans (h2 0)
  let D : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv f (X s ω) * a s ω
    + 1 / 2 * (deriv (deriv f) (X s ω) * ∑ j, σ j s ω * σ j s ω)
  have hDm : Measurable (Function.uncurry D) :=
    ((hf'.continuous.measurable.comp hXm).mul ham).add
      ((((hf'.continuous_deriv le_rfl).measurable.comp hXm).mul
        (Finset.measurable_fun_sum _ fun j _ ↦ (hσm j).mul (hσm j))).const_mul _)
  have hDC (s : ℝ≥0) (ω : Ω) :
      |D s ω| ≤ C₁ * |a s ω| + 1 / 2 * (C₂ * ∑ j, σ j s ω * σ j s ω) := by
    have hsum : 0 ≤ ∑ j, σ j s ω * σ j s ω := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (h1 _) (abs_nonneg _)
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hsum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h2 _) hsum) (by norm_num)
  have hY : HasItoDifferential hB.nullAugmentation T (fun t ω ↦ f (X t ω)) D
      fun j s ω ↦ deriv f (X s ω) * σ j s ω :=
    (hX.nullAugmentation hBc).comp_scalar hBc le_sup_right isOpen_univ hf.contDiffOn
      (ae_of_all _ fun _ _ _ ↦ mem_univ _)
  have hfm (s : ℝ≥0) : AEStronglyMeasurable (fun ω ↦ f (X s ω)) μ :=
    (hf.continuous.measurable.comp (hXm.comp measurable_prodMk_left)).aestronglyMeasurable
  have hsup : ∫⁻ ω, runningSup (fun s ↦ f (X s ω)) T ∂μ ≠ ∞ := by
    have hlip (x y : ℝ) : ‖f x - f y‖ₑ ≤ ‖C₁‖ₑ * ‖x - y‖ₑ := by
      have h3 := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := f) (C := C₁)
        (fun z _ ↦ hf.differentiable two_ne_zero z)
        (fun z _ ↦ (Real.norm_eq_abs _).trans_le (h1 z)) (mem_univ y) (mem_univ x)
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg hC₁,
        ← ENNReal.ofReal_mul hC₁]
      exact ENNReal.ofReal_le_ofReal h3
    refine ne_top_of_le_ne_top (b := ∫⁻ ω, (‖f (X 0 ω)‖ₑ
        + ‖C₁‖ₑ * runningSup (fun s ↦ X s ω - X 0 ω) T) ∂μ) ?_
      (lintegral_mono fun ω ↦ runningSup_le fun s hs ↦ ?_)
    · rw [lintegral_add_left' hX0.1.aemeasurable.eNorm,
        lintegral_const_mul' _ _ eNorm_ne_top]
      exact ENNReal.add_ne_top.2 ⟨(hasFiniteIntegral_iff_eNorm.1 hX0.2).ne,
        ENNReal.mul_ne_top eNorm_ne_top (hX.lintegral_runningSup_sub_ne_top hBc ha hσ)⟩
    · change ‖f (X s ω)‖ₑ ≤ _
      calc ‖f (X s ω)‖ₑ = ‖f (X 0 ω) + (f (X s ω) - f (X 0 ω))‖ₑ := by rw [add_sub_cancel]
        _ ≤ ‖f (X 0 ω)‖ₑ + ‖f (X s ω) - f (X 0 ω)‖ₑ := eNorm_add_le _ _
        _ ≤ _ := add_le_add le_rfl ((hlip _ _).trans
          (mul_le_mul_right (enorm_le_runningSup (fun s ↦ X s ω - X 0 ω) hs) _))
  have hi (S : ℝ≥0) (hS : S ≤ T) :
      Integrable (fun p : Ω × ℝ≥0 ↦ D p.2 p.1) (μ.prod (timeMeasure.restrict (Ioc 0 S))) := by
    have : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 S)) :=
      isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    have hint {F : ℝ≥0 → Ω → ℝ} (hF : Measurable (Function.uncurry F))
        (hFT : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖F s ω‖ₑ ∂timeMeasure ∂μ ≠ ∞) :
        Integrable (fun p : Ω × ℝ≥0 ↦ F p.2 p.1) (μ.prod (timeMeasure.restrict (Ioc 0 S))) := by
      refine ⟨(hF.comp measurable_swap).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod (fun p : Ω × ℝ≥0 ↦ ‖F p.2 p.1‖ₑ)
        (hF.comp measurable_swap).eNorm.aemeasurable]
      exact (lintegral_mono fun ω ↦ lintegral_mono_set (Ioc_subset_Ioc_right hS)).trans_lt
        hFT.lt_top
    have hia := (hint ham ha).norm
    have his (j : J) : Integrable (fun p : Ω × ℝ≥0 ↦ σ j p.2 p.1 * σ j p.2 p.1)
        (μ.prod (timeMeasure.restrict (Ioc 0 S))) :=
      hint (F := fun s ω ↦ σ j s ω * σ j s ω) ((hσm j).mul (hσm j))
        (by simpa only [eNorm_mul, ← sq] using hσ j)
    refine ((hia.const_mul C₁).add (((integrable_finsetSum Finset.univ fun j _ ↦
      his j).const_mul C₂).const_mul (1 / 2))).mono'
      (hDm.comp measurable_swap).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    exact (Real.norm_eq_abs _).trans_le (hDC p.2 p.1)
  have hL : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖D s ω‖ₑ ∂timeMeasure ∂μ ≠ ∞ := by
    rw [← lintegral_prod (fun p : Ω × ℝ≥0 ↦ ‖D p.2 p.1‖ₑ)
      (hDm.comp measurable_swap).eNorm.aemeasurable]
    exact (hasFiniteIntegral_iff_eNorm.1 (hi T le_rfl).2).ne
  have h := (HasItoDifferential.setIntegral_eq (hB := hB) hBc hY hfm hsup hL zero_le hτ
    MeasurableSet.univ).2
  simp only [setIntegral_univ] at h
  exact ⟨integrable_of_runningSup hfm hsup hτ, h.trans (congrArg (∫ ω, f (X 0 ω) ∂μ + ·)
    (integral_integral_swap (f := fun ω s ↦ D s ω) (hi τ hτ)))⟩

/-- **An Itô process is its terminal value less the coming drift, in conditional mean.** If
`dX = a dt + ∑ⱼ σⱼ dBʲ` on `[0, T]`, and `sup_{t ≤ T} |X_t|` and `∫₀ᵀ |a| dt` are integrable, then
`X_t = E[X_T - ∫_t^T a ds | ℱ_t]` for `t ≤ T`. Nothing is asked of the `σⱼ` beyond the
differential. -/
theorem HasItoDifferential.ae_eq_condExp (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {X a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ} (hX : HasItoDifferential hB T X a σ)
    (hXa : StronglyAdapted ℱ X) (hXs : ∫⁻ ω, runningSup (fun s ↦ X s ω) T ∂μ ≠ ∞)
    (ha : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖a s ω‖ₑ ∂timeMeasure ∂μ ≠ ∞) {t : ℝ≥0} (ht : t ≤ T) :
    X t =ᵐ[μ] μ[fun ω ↦ X T ω - ∫ s in Ioc t T, a s ω ∂timeMeasure | ℱ t] :=
  ae_eq_condExp_of_nullAugmentation (hB := hB) hBc (hX.nullAugmentation hBc) hXa hXs ha ht

end MathFinLib
