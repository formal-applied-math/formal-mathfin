/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoDifferential
public import MathFinLib.Probability.Jumps.ItoLevyFormula
public import MathFinLib.Probability.Jumps.JumpMeasure
public import MathFinLib.Probability.Martingales.Semimartingale.BrownianIntegral

/-!
# Itô–Lévy processes: the compensated Itô formula, the generator and its martingales

An Itô–Lévy process is `X_t = X_0 + ∫₀ᵗ b ds + ∫₀ᵗ σ dW + ∫_{(0, t]} ∫ γ (s, x) m(ds, dx)` with a
random measure `m` of intensity `dt ⊗ ν` which is almost surely a measure of jumps
(`IsItoLevyProcess`). In Itô's formula the sum over the jumps is the integral of the field
`f (X_{s-} + γ (s, x)) - f (X_{s-})` against `m`. The compensation formula of
`Probability/Jumps/JumpIntensity.lean` splits it into a local martingale and the integral against
`dt ⊗ ν`, and the latter joins the drift of the continuous part in the generator
`A f (x) = b f' (x) + ½ σ² f'' (x) + ∫ [f (x + γ) - f (x)] dν`.

The coefficients `b`, `σ` and `γ` may depend on the time and the scenario. The intensity `ν` is
σ-finite and may be infinite, so infinitely many jumps in finite time are allowed as long as `γ` is
integrable against `m`: the jumps have finite variation. Examples with `ν` of any size are in
`Probability/Jumps/PoissonItoLevy.lean`. A term with compensated small jumps,
`∫ ∫ γ (dm - dν ds)` with `∫ γ² dν` finite only, is not treated.

For the martingale property a bound for `f'` is not enough: if `f` is not bounded and the jumps have
no first moment, `f (X_t)` need not be integrable. The theorems ask for a finite mean of
`∫₀ᵗ ∫ |f (X_s + γ) - f (X_s)| dν ds`.

## Main definitions

* `IsItoLevyProcess`: Itô–Lévy processes with uncompensated jumps.
* `itoLevyGenerator`: the generator.

## Main results

* `exists_isItoLevyProcess`: existence, for given drivers and coefficients.
* `itoLevyGenerator_eq_generator`: the generator and the `generator` of Itô's formula.
* `exists_lintegral_enorm_sub_le`, `exists_lintegral_enorm_sub_le_of_min`: when
  `∫ |f (x + g) - f x| dν` has a bound which does not depend on `x`, for a finite and for an
  infinite `ν`.
* `HasJumpIntensity.hasSum_jump_ae_eq`: compensation of the sum over the jumps.
* `IsItoLevyProcess.exists_hasItoDifferential`: the continuous part has an Itô differential.
* `IsItoLevyProcess.ito_levy_formula_jumps`: the Itô–Lévy formula with the sum over the jumps.
* `IsItoLevyProcess.ito_levy_formula`, `IsItoLevyProcess.ito_levy_formula_time`: the Itô–Lévy
  formula with its compensator, for `f` of class `C²` on an open set and for `f (t, x)` of class
  `C^{1,2}`.
* `IsItoLevyProcess.exists_isLocalMartingale`: `f (X_t) - f (X_0) - ∫₀ᵗ A f (X_s) ds` is a local
  martingale.
* `IsItoLevyProcess.martingale`, `IsItoLevyProcess.martingale_of_bounded`,
  `IsItoLevyProcess.martingale_of_integrable_min`, `IsItoLevyProcess.exists_martingale_time`: it is
  a martingale if the integrands have finite means, for bounded coefficients, for bounded `f` and an
  infinite intensity, and in time and space.
* `IsItoLevyProcess.dynkin_formula`: Dynkin's formula.

## References

* [D. Applebaum, *Lévy Processes and Stochastic Calculus*][Applebaum2009]
* [R. Cont and P. Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]
* [N. Ikeda and S. Watanabe, *Stochastic Differential Equations and Diffusion
  Processes*][IkedaWatanabe1989]
* [J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003]

## Tags

Itô–Lévy formula, generator, martingale problem, Dynkin formula, compensator, jump-diffusion,
MSC 60H05, MSC 60G51, MSC 60G57
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open MathFinLib.FilteredIto.CommonIto MathFinLib.ItoIntegralL2
open scoped NNReal ENNReal Topology

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E}
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {m : Ω → Measure (ℝ × E)} {ν : Measure E}

/-! ### The compensator as an integral over the time and the marks -/

section Compensator

variable {G : (ℝ≥0 × Ω) × E → ℝ} {ω : Ω}

/-- The integral of a field of marks against `dt ⊗ ν` is the integral of its `ν`-means over the
time, and these means are integrable over bounded times. -/
theorem IsMarkIntegrable.integrableOn_and_markIntegral_eq [SigmaFinite ν]
    (h : IsMarkIntegrable (fun _ ↦ referenceIntensity ν) G ω) (t : ℝ≥0) :
    IntegrableOn (fun s ↦ ∫ x, G ((s, ω), x) ∂ν) (Ioc 0 t) timeMeasure ∧
      markIntegral (fun _ ↦ referenceIntensity ν) G t ω
        = ∫ s in Ioc 0 t, ∫ x, G ((s, ω), x) ∂ν ∂timeMeasure := by
  have h1 : (referenceIntensity ν).restrict (Ioc (0 : ℝ) t ×ˢ univ)
      = (volume.restrict (Ioc (0 : ℝ) t)).prod ν := by
    rw [referenceIntensity_restrict_Ioc_prod, Measure.restrict_univ]
  have h2 : Integrable (fun z ↦ G (markPoint ω z)) ((volume.restrict (Ioc (0 : ℝ) t)).prod ν) := by
    rw [← h1]
    exact h t
  have h3 := h2.integral_prod_left
  refine ⟨?_, ?_⟩
  · have hs : Ioc (0 : ℝ) t ⊆ range ((↑) : ℝ≥0 → ℝ) := fun r hr ↦ ⟨⟨r, hr.1.le⟩, rfl⟩
    have h4 := (measurableEmbedding_nnrealCoe.integrableOn_iff_comap hs).1 h3
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) t = Ioc 0 t := by
      ext s
      simp
    rw [hpre] at h4
    simpa only [timeMeasure, comp_def, markPoint, Real.toNNReal_coe] using h4
  · rw [ItoIntegralL2.timeMeasure_Ioc_eq_interval,
      intervalIntegral.integral_of_le t.coe_nonneg, markIntegral, h1, integral_prod _ h2]
    rfl

/-- The integral of a nonnegative field of marks against `dt ⊗ ν`, over the time and the marks. -/
theorem setLIntegral_referenceIntensity [SigmaFinite ν] {g : (ℝ≥0 × Ω) × E → ℝ≥0∞}
    (hg : Measurable fun z ↦ g (markPoint ω z)) (t : ℝ≥0) :
    ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ, g (markPoint ω z) ∂referenceIntensity ν
      = ∫⁻ s in Ioc 0 t, ∫⁻ x, g ((s, ω), x) ∂ν ∂timeMeasure := by
  have he := measurableEmbedding_nnrealCoe
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) t = Ioc 0 t := by
    ext s
    simp
  have hs : Ioc (0 : ℝ) t ⊆ range ((↑) : ℝ≥0 → ℝ) := fun r hr ↦ ⟨⟨r, hr.1.le⟩, rfl⟩
  have h1 := setLIntegral_map (μ := timeMeasure) (measurableSet_Ioc (a := (0 : ℝ)) (b := t))
    (hg.lintegral_prod_right' (ν := ν)) he.measurable
  rw [hpre, timeMeasure, he.map_comap, Measure.restrict_restrict_of_subset hs] at h1
  rw [referenceIntensity_restrict_Ioc_prod, Measure.restrict_univ,
    lintegral_prod _ hg.aemeasurable, h1]
  simp only [timeMeasure, markPoint, Real.toNNReal_coe]

end Compensator

/-! ### Compensation of the sum over the jumps -/

section Compensation

variable {X Y : ℝ≥0 → Ω → ℝ} {γ : (ℝ≥0 × Ω) × E → ℝ}

/-- A process which is almost surely a continuous process plus `∫ ∫ γ dm` jumps like `∫ ∫ γ dm`. -/
theorem ae_jump_eq_setIntegral (hγi : ∀ᵐ ω ∂P, IsMarkIntegrable m γ ω)
    (hX : ∀ᵐ ω ∂P, ∃ y : ℝ≥0 → ℝ, Continuous y ∧ ∀ t, X t ω = y t + markIntegral m γ t ω) :
    ∀ᵐ ω ∂P, ∀ s, 0 < s → X s ω - leftProcess X (s, ω)
      = ∫ z in {(s : ℝ)} ×ˢ univ, γ (markPoint ω z) ∂m ω := by
  filter_upwards [hγi, hX] with ω h1 ⟨y, hy, h2⟩ s hs
  have h3 : leftProcess X (s, ω) = y s + leftProcess (markIntegral m γ) (s, ω) := by
    rw [← leftProcess_add_of_continuous (Y := fun t _ ↦ y t) hy h1.isCadlag, leftProcess,
      leftProcess]
    exact congrArg (leftLim · s) (funext h2)
  rw [h3, h2, add_sub_add_left_eq_sub, leftProcess, h1.sub_leftLim hs]

/-- **Compensation of the sum over the jumps.** Let `P` be a finite measure and `𝓕` complete, let
the random measure `m` have the intensity `dt ⊗ ν` and be almost surely a measure of jumps, and let
the adapted càdlàg process `X` jump by the predictable field `γ` at the points of `m`. Let `φ` be
measurable, and let the field `φ (s, X_{s-} + γ (s, x)) - φ (s, X_{s-})` be almost surely integrable
against `dt ⊗ ν` over bounded times. Then almost surely, for all `t` at once, the sum over the jumps
`∑_{0 < s ≤ t} [φ (s, X_s) - φ (s, X_{s-})]` converges absolutely, and it is the compensated
integral of this field plus `∫₀ᵗ ∫ [φ (s, X_s + γ (s, x)) - φ (s, X_s)] ν(dx) ds`. -/
theorem HasJumpIntensity.hasSum_jump_ae_eq [IsFiniteMeasure P] [SigmaFinite ν] [𝓕.IsComplete P]
    (h : HasJumpIntensity 𝓕 P m ν) (hm : ∀ᵐ ω ∂P, IsJumpMeasure (m ω))
    (hγ : Measurable[𝓕.predictable.prod mE] γ) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) (hXj : ∀ᵐ ω ∂P, ∀ s, 0 < s → X s ω - leftProcess X (s, ω)
      = ∫ z in {(s : ℝ)} ×ˢ univ, γ (markPoint ω z) ∂m ω)
    {φ : ℝ≥0 → ℝ → ℝ} (hφ : Measurable (uncurry φ))
    (hi : ∀ᵐ ω ∂P, IsMarkIntegrable (fun _ ↦ referenceIntensity ν) (jumpField φ X γ) ω) :
    ∀ᵐ ω ∂P, ∀ t,
      IntegrableOn (fun s ↦ ∫ x, (φ s (X s ω + γ ((s, ω), x)) - φ s (X s ω)) ∂ν) (Ioc 0 t)
        timeMeasure ∧
      HasSum (fun s : Ioc 0 t ↦ φ s (X s ω) - φ s (leftProcess X (s, ω)))
        (compensatedMarkIntegral m ν (jumpField φ X γ) t ω
          + ∫ s in Ioc 0 t, ∫ x, (φ s (X s ω + γ ((s, ω), x)) - φ s (X s ω)) ∂ν ∂timeMeasure) := by
  have h1 := measurable_jumpField hφ hX hXc hγ
  filter_upwards [hm, hXj, hi, (h.exists_isLocalMartingale_compensatedMarkIntegral h1 hi).1]
    with ω h2 h3 h4 h5 t
  obtain ⟨h6, h7⟩ := h4.integrableOn_and_markIntegral_eq t
  have h8 : ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 t), ∫ x, jumpField φ X γ ((s, ω), x) ∂ν
      = ∫ x, (φ s (X s ω + γ ((s, ω), x)) - φ s (X s ω)) ∂ν :=
    (ae_restrict_of_ae (ae_leftProcess_eq (hXc ω))).mono fun s hs ↦ by simp only [jumpField, hs]
  refine ⟨h6.congr h8, ?_⟩
  rw [← integral_congr_ae h8, ← h7, compensatedMarkIntegral, sub_add_cancel]
  exact (h2.integrableOn_jumpField_iff_and_hasSum
    (fun s ↦ hφ.comp measurable_prodMk_left) (measurable_comp_markPoint h1 ω)
    (measurable_comp_markPoint hγ ω) h3 t).2 (h5 t)

/-- The integral of `|φ (s, X_{s-} + γ (s, x)) - φ (s, X_{s-})|` against `dt ⊗ ν` over `(0, t]` is
`∫₀ᵗ ∫ |φ (s, X_s + γ (s, x)) - φ (s, X_s)| ν(dx) ds`, with the process in place of its left
limits. -/
theorem setLIntegral_jumpField_eq [SigmaFinite ν] {ω : Ω} (hX : IsCadlag (X · ω))
    {φ : ℝ≥0 → ℝ → ℝ} (hφ : Measurable fun z ↦ jumpField φ X γ (markPoint ω z)) (t : ℝ≥0) :
    ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ, ‖jumpField φ X γ (markPoint ω z)‖ₑ ∂referenceIntensity ν
      = ∫⁻ s in Ioc 0 t, ∫⁻ x, ‖φ s (X s ω + γ ((s, ω), x)) - φ s (X s ω)‖ₑ ∂ν ∂timeMeasure := by
  rw [setLIntegral_referenceIntensity (g := fun p ↦ ‖jumpField φ X γ p‖ₑ)
    (continuous_eNorm.measurable.comp hφ)]
  exact lintegral_congr_ae ((ae_restrict_of_ae (ae_leftProcess_eq hX)).mono fun s hs ↦ by
    simp only [jumpField, hs])

end Compensation

/-! ### Itô processes with jumps -/

/-- `X` is an **Itô–Lévy process** with the drift `b`, the volatility `σ` and the jumps `γ`:
almost surely `X_t = X_0 + ∫₀ᵗ b ds + ∫₀ᵗ σ dW + ∫_{(0, t]} ∫ γ (s, x) m(ds, dx)` for all `t`. Here
`W` is a Brownian motion of the filtration `𝓕` with continuous paths, and the random measure `m`
has the intensity `dt ⊗ ν` for `𝓕` and is almost surely a measure of jumps. The coefficients `b` and
`σ` are predictable and locally bounded, and the field `γ` is predictable and almost surely
integrable against `m` over bounded times. The jumps are not compensated. -/
structure IsItoLevyProcess (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (m : Ω → Measure (ℝ × E)) (ν : Measure E) (b σ : ℝ≥0 × Ω → ℝ) (γ : (ℝ≥0 × Ω) × E → ℝ)
    (X : ℝ≥0 → Ω → ℝ) : Prop where
  brownian : IsFilteredPreBrownian W 𝓕 P
  continuous : ∀ ω, Continuous (W · ω)
  predictable_drift : StronglyMeasurable[𝓕.predictable] b
  isLocallyBounded_drift : IsLocallyBounded 𝓕 P b
  predictable_volatility : StronglyMeasurable[𝓕.predictable] σ
  isLocallyBounded_volatility : IsLocallyBounded 𝓕 P σ
  hasJumpIntensity : HasJumpIntensity 𝓕 P m ν
  isJumpMeasure : ∀ᵐ ω ∂P, IsJumpMeasure (m ω)
  measurable_jump : Measurable[𝓕.predictable.prod mE] γ
  isMarkIntegrable_jump : ∀ᵐ ω ∂P, IsMarkIntegrable m γ ω
  adapted : StronglyAdapted 𝓕 X
  cadlag : ∀ ω, IsCadlag (X · ω)
  eq_add : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + ∫ s in Ioc 0 t, b (s, ω) ∂timeMeasure
    + stochInt 𝓕 P W σ t ω + markIntegral m γ t ω

/-- The **generator of an Itô–Lévy process** with drift `b`, volatility `σ` and jumps `g y`, where
the marks `y` arrive with the intensity `ν`:
`A f (x) = b f' (x) + ½ σ² f'' (x) + ∫ [f (x + g y) - f x] ν(dy)`. It has this meaning if `f` is
twice differentiable at `x` and `y ↦ f (x + g y) - f x` is `ν`-integrable. Otherwise the terms which
do not exist are `0`. -/
noncomputable def itoLevyGenerator (ν : Measure E) (b σ : ℝ) (g : E → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  b * deriv f x + 1 / 2 * σ ^ 2 * deriv (deriv f) x + ∫ y, (f (x + g y) - f x) ∂ν

/-- The generator is the `generator` of Itô's formula for the continuous part and the integral over
the marks. -/
theorem itoLevyGenerator_eq_generator (b σ : ℝ) (g : E → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    itoLevyGenerator ν b σ g f x
      = generator (fun _ : Unit ↦ b) (fun _ _ ↦ σ ^ 2) (fun y ↦ f (y ())) (fun _ ↦ x)
        + ∫ y, (f (x + g y) - f x) ∂ν := by
  simp only [itoLevyGenerator, generator, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, pd_unit, pd2_unit]
  ring

/-- **When the jump term is bounded.** The integral `∫ |f (x + y) - f x| ν(dy)` has a bound which
does not depend on `x` if `f` is bounded, or if `f` is differentiable with a bounded derivative and
the jump sizes have a first moment. -/
theorem exists_lintegral_enorm_sub_le {ν : Measure ℝ} [IsFiniteMeasure ν] {f : ℝ → ℝ}
    (h : (∃ c, ∀ x, |f x| ≤ c) ∨
      Differentiable ℝ f ∧ (∃ c, ∀ x, |deriv f x| ≤ c) ∧ Integrable (fun y ↦ y) ν) :
    ∃ c : ℝ≥0, ∀ x, ∫⁻ y, ‖f (x + y) - f x‖ₑ ∂ν ≤ c := by
  obtain ⟨c, hc⟩ | ⟨hf, ⟨c, hc⟩, hν⟩ := h
  · refine ⟨(ENNReal.ofReal (c + c) * ν univ).toNNReal, fun x ↦ ?_⟩
    rw [ENNReal.coe_toNNReal (by finiteness), ← lintegral_const]
    refine lintegral_mono fun y ↦ ?_
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add (hc _) (hc _)))
  · have h1 : ∫⁻ y, ‖c * y‖ₑ ∂ν ≠ ∞ := (hν.const_mul c).2.ne
    refine ⟨(∫⁻ y, ‖c * y‖ₑ ∂ν).toNNReal, fun x ↦ ?_⟩
    rw [ENNReal.coe_toNNReal h1]
    refine lintegral_mono fun y ↦ ?_
    have h2 := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (x := x) (y := x + y)
      (fun x _ ↦ hf x) (fun x _ ↦ hc x) convex_univ trivial trivial
    rw [add_sub_cancel_left] at h2
    rw [← ofReal_norm, ← ofReal_norm, norm_mul]
    exact ENNReal.ofReal_le_ofReal (h2.trans (by gcongr; exact le_abs_self c))

/-- **When the jump term is bounded, for an infinite intensity.** Let `∫ min(|g|, 1) dν` be finite
for the size `g` of the jumps, and let `f` be differentiable. If `f` and `f'` are bounded, then the
integral `∫ |f (x + g y) - f x| ν(dy)` has a bound which does not depend on `x`. -/
theorem exists_lintegral_enorm_sub_le_of_min {g : E → ℝ} (hg : Integrable (fun y ↦ min |g y| 1) ν)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hb : ∃ c, ∀ x, |f x| ≤ c)
    (hb' : ∃ c, ∀ x, |deriv f x| ≤ c) :
    ∃ c : ℝ≥0, ∀ x, ∫⁻ y, ‖f (x + g y) - f x‖ₑ ∂ν ≤ c := by
  obtain ⟨c, hc⟩ := hb
  obtain ⟨c', hc'⟩ := hb'
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hc0' : 0 ≤ c' := (abs_nonneg _).trans (hc' 0)
  have h1 : ∫⁻ y, ‖(c' + 2 * c) * min |g y| 1‖ₑ ∂ν ≠ ∞ := (hg.const_mul _).2.ne
  refine ⟨(∫⁻ y, ‖(c' + 2 * c) * min |g y| 1‖ₑ ∂ν).toNNReal, fun x ↦ ?_⟩
  rw [ENNReal.coe_toNNReal h1]
  refine lintegral_mono fun y ↦ ?_
  have h2 : ‖f (x + g y) - f x‖ ≤ c' * |g y| := by
    simpa using Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (x := x) (y := x + g y)
      (fun x _ ↦ hf x) (fun x _ ↦ hc' x) convex_univ trivial trivial
  have h3 : ‖f (x + g y) - f x‖ ≤ 2 * c :=
    (abs_sub _ _).trans ((add_le_add (hc _) (hc _)).trans_eq (two_mul c).symm)
  have h0 : 0 ≤ min |g y| 1 := le_min (abs_nonneg _) zero_le_one
  rw [← ofReal_norm, ← ofReal_norm (_ * _), Real.norm_of_nonneg (mul_nonneg (by positivity) h0)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total |g y| 1 with h | h
  · rw [min_eq_left h]
    linarith [mul_nonneg hc0 (abs_nonneg (g y))]
  · rw [min_eq_right h]
    linarith

/-- **Itô–Lévy processes exist** for given drivers and coefficients. Let `P` be a probability
measure and `𝓕` complete, let `W` be a Brownian motion of `𝓕` with continuous paths, and let `m`
have the σ-finite intensity `dt ⊗ ν` for `𝓕` and be almost surely a measure of jumps. For
predictable locally bounded `b` and `σ`, a predictable field `γ` which is almost surely integrable
against `m` over bounded times, and an initial value `X₀` known at time `0` there is an Itô–Lévy
process with these coefficients. -/
theorem exists_isItoLevyProcess [IsProbabilityMeasure P] [SigmaFinite ν] [𝓕.IsComplete P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownian W 𝓕 P) (hWc : ∀ ω, Continuous (W · ω))
    (hm : HasJumpIntensity 𝓕 P m ν) (hj : ∀ᵐ ω ∂P, IsJumpMeasure (m ω)) {b σ : ℝ≥0 × Ω → ℝ}
    (hb : StronglyMeasurable[𝓕.predictable] b) (hbb : IsLocallyBounded 𝓕 P b)
    (hσ : StronglyMeasurable[𝓕.predictable] σ) (hσb : IsLocallyBounded 𝓕 P σ)
    {γ : (ℝ≥0 × Ω) × E → ℝ} (hγ : Measurable[𝓕.predictable.prod mE] γ)
    (hγi : ∀ᵐ ω ∂P, IsMarkIntegrable m γ ω) {X₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[𝓕 0] X₀) :
    ∃ X, IsItoLevyProcess 𝓕 P W m ν b σ γ X ∧ X 0 =ᵐ[P] X₀ := by
  have hI : IsIntegralOperator 𝓕 P W (stochInt 𝓕 P W) :=
    isIntegralOperator_stochInt (isIntegrator_brownian hW hWc).exists_isIntegralOperator
  obtain ⟨Y, -, -, hY, hYc, hYe, -⟩ :=
    exists_isIntegralOperator_itoProcess hW hWc hI hb hbb hσ hσb hX₀
  obtain ⟨V, hV, hV0, hVe⟩ := hm.exists_isPureJumpProcess hj hγ hγi
  have h0 : Y 0 =ᵐ[P] X₀ := by
    filter_upwards [hYe, hI.zero_ae_eq hσ hσb] with ω h1 h2
    simp [h1 0, h2]
  refine ⟨Y + V, ⟨hW, hWc, hb, hbb, hσ, hσb, hm, hj, hγ, hγi, hY.add hV.adapted,
    fun ω ↦ (hYc ω).isCadlag.add (hV.cadlag ω), ?_⟩, ?_⟩
  · filter_upwards [hYe, h0, hVe] with ω h1 h2 h3 t
    simp only [Pi.add_apply]
    rw [h3 t, h1 t, hV0 ω, h2, add_zero]
  · filter_upwards [h0] with ω h
    rw [Pi.add_apply, Pi.add_apply, hV0 ω, add_zero, h]

namespace IsItoLevyProcess

variable {W X : ℝ≥0 → Ω → ℝ} {b σ : ℝ≥0 × Ω → ℝ} {γ : (ℝ≥0 × Ω) × E → ℝ}

/-- The stochastic integral against the Brownian motion is an integral operator. -/
theorem isIntegralOperator [IsProbabilityMeasure P] [𝓕.IsComplete P]
    (h : IsItoLevyProcess 𝓕 P W m ν b σ γ X) :
    IsIntegralOperator 𝓕 P W (stochInt 𝓕 P W) :=
  isIntegralOperator_stochInt
    (isIntegrator_brownian h.brownian h.continuous).exists_isIntegralOperator

/-- **The jumps of an Itô–Lévy process** are those of `∫ ∫ γ dm`: the jump at `s` is the integral of
`γ` over this instant. -/
theorem jump_ae_eq [IsProbabilityMeasure P] [𝓕.IsComplete P]
    (h : IsItoLevyProcess 𝓕 P W m ν b σ γ X) :
    ∀ᵐ ω ∂P, ∀ s, 0 < s → X s ω - leftProcess X (s, ω)
      = ∫ z in {(s : ℝ)} ×ˢ univ, γ (markPoint ω z) ∂m ω := by
  refine ae_jump_eq_setIntegral h.isMarkIntegrable_jump ?_
  have hT := isFiniteVariationProcess_const_mul_time (𝓕 := 𝓕) 1
  have hR : IsIntegralOperator 𝓕 P (fun (t : ℝ≥0) (_ : Ω) ↦ 1 * (t : ℝ)) _ :=
    hT.toIsCadlagFiniteVariation.isIntegralOperator
  have hRb := hT.isFiniteVariationProcess_stieltjesOperator h.predictable_drift
    h.isLocallyBounded_drift
  filter_upwards [h.eq_add, hR.time_ae_eq (.of_forall fun _ _ ↦ one_mul _) h.predictable_drift
    h.isLocallyBounded_drift, h.isIntegralOperator.ae_continuous (.of_forall h.continuous)
      h.predictable_volatility h.isLocallyBounded_volatility] with ω h1 h2 h3
  refine ⟨fun t ↦ X 0 ω + ∫ s in Ioc 0 t, b (s, ω) ∂timeMeasure + stochInt 𝓕 P W σ t ω, ?_, h1⟩
  simp only [← h2]
  exact (continuous_const.add (hRb.continuous ω)).add h3

/-- **The continuous part of an Itô–Lévy process has an Itô differential.** There is an adapted
process `Y` with continuous paths such that almost surely `X_t = Y_t + ∫_{(0, t]} ∫ γ dm` for all
`t`, and `dY = b dt + σ dW` on every horizon. So the rules of `HasItoDifferential` apply to `Y`. -/
theorem exists_hasItoDifferential [IsProbabilityMeasure P] [𝓕.IsComplete P]
    (h : IsItoLevyProcess 𝓕 P W m ν b σ γ X) :
    ∃ Y : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 Y ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω + markIntegral m γ t ω) ∧
      ∀ T, HasItoDifferential (.singleton h.brownian) T Y (fun s ω ↦ b (s, ω))
        fun _ s ω ↦ σ (s, ω) := by
  obtain ⟨Y, -, -, hY, hYc, hYe, -⟩ := exists_isIntegralOperator_itoProcess h.brownian
    h.continuous h.isIntegralOperator h.predictable_drift h.isLocallyBounded_drift
    h.predictable_volatility h.isLocallyBounded_volatility (h.adapted 0)
  obtain ⟨β, hβ, -, hβe⟩ := IsLocallyBounded.exists_pathwiseSquareIntegrable
    (σ := fun s ω ↦ b (s, ω)) h.isLocallyBounded_drift h.predictable_drift
  obtain ⟨s, hs, hsb, hse⟩ := IsLocallyBounded.exists_pathwiseSquareIntegrable
    (σ := fun s ω ↦ σ (s, ω)) h.isLocallyBounded_volatility h.predictable_volatility
  have hsσ : ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P W (Function.uncurry s) t ω = stochInt 𝓕 P W σ t ω :=
    h.isIntegralOperator.ae_eq_of_indistinguishable (hs 0).predictable hsb
      h.predictable_volatility h.isLocallyBounded_volatility (hse.mono fun ω h t _ ↦ h t)
  refine ⟨Y, hY, hYc, ?_, fun T ↦ ?_⟩
  · filter_upwards [h.eq_add, hYe] with ω h1 h2 t
    rw [h1 t, h2 t]
  · refine HasItoDifferential.of_eq (x := X 0) (h.adapted 0).measurable
      ⟨β, (hβ T).predictable, fun ω ↦ ?_, hβe.mono fun ω h ↦ ae_of_all _ h⟩
      (σ' := fun _ ↦ s) (fun _ ↦ hs T) (fun _ ↦ hse.mono fun ω h ↦ ae_of_all _ h) ?_
    · have hm : Measurable fun t ↦ β t ω :=
        ((hβ T).predictable.mono 𝓕.predictable_le_prod).measurable.comp measurable_prodMk_right
      exact ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
        ((hβ T).integrable_sq ω)).mono_exponent one_le_two
    · filter_upwards [hYe, hsσ, h.isIntegralOperator.localItoMod_ae_eq h.brownian h.continuous
        hsb (hs T)] with ω h1 h2 h3 t ht
      rw [h1 t, Fintype.sum_unique, h3 t ht, h2 t]
      rfl

variable [IsProbabilityMeasure P] [SigmaFinite ν] [𝓕.IsComplete P]

/-- The part of an Itô–Lévy process which moves only by jumps, up to a null event. -/
private theorem exists_isPureJumpProcess (h : IsItoLevyProcess 𝓕 P W m ν b σ γ X) :
    ∃ V, IsPureJumpProcess 𝓕 P V ∧ ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω
      + ∫ s in Ioc 0 t, b (s, ω) ∂timeMeasure + stochInt 𝓕 P W σ t ω + V t ω := by
  obtain ⟨V, hV, -, he⟩ := h.hasJumpIntensity.exists_isPureJumpProcess h.isJumpMeasure
    h.measurable_jump h.isMarkIntegrable_jump
  refine ⟨V, hV, ?_⟩
  filter_upwards [h.eq_add, he] with ω h1 h2 t
  rw [h1 t, h2 t]

variable {D : Set ℝ} {f : ℝ → ℝ}

omit [IsProbabilityMeasure P] [𝓕.IsComplete P] in
/-- The change of `φ (s, X_s)` by the marks as an integrable field. -/
private theorem isMarkIntegrable_jumpField (h : IsItoLevyProcess 𝓕 P W m ν b σ γ X)
    {φ : ℝ≥0 → ℝ → ℝ} (hφ : Measurable (uncurry φ)) (hi : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc 0 t,
      ∫⁻ x, ‖φ s (X s ω + γ ((s, ω), x)) - φ s (X s ω)‖ₑ ∂ν ∂timeMeasure ≠ ∞) :
    ∀ᵐ ω ∂P, IsMarkIntegrable (fun _ ↦ referenceIntensity ν) (jumpField φ X γ) ω := by
  filter_upwards [hi] with ω hω t
  have h1 := measurable_comp_markPoint
    (measurable_jumpField hφ h.adapted h.cadlag h.measurable_jump) ω
  exact ⟨h1.aestronglyMeasurable, ((setLIntegral_jumpField_eq (h.cadlag ω) h1 t).trans_ne
    (hω t)).lt_top⟩

/-- **The Itô–Lévy formula with the sum over the jumps.** Let `P` be a probability measure and `𝓕`
complete. Let `X` be an Itô–Lévy process with drift `b`, volatility `σ` and jumps `γ`, whose marks
have a σ-finite intensity. Let `f` be twice continuously differentiable on an open set `D` in which
almost all paths of `X` stay with their left limits. Then almost surely, for all `t` at once,
`f (X_t) = f (X_0) + ∫₀ᵗ (b f' (X_s) + ½ σ² f'' (X_s)) ds + ∫₀ᵗ f' (X_{s-}) σ dW`
`+ ∑_{0 < s ≤ t} [f (X_s) - f (X_{s-})]`,
where the time integral exists and the sum converges absolutely. -/
theorem ito_levy_formula_jumps (h : IsItoLevyProcess 𝓕 P W m ν b σ γ X) (hD : IsOpen D)
    (hf : ContDiffOn ℝ 2 f D) (hXD : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ D ∧ leftProcess X (t, ω) ∈ D) :
    ∀ᵐ ω ∂P, ∀ t,
      IntegrableOn (fun s ↦ b (s, ω) * deriv f (X s ω)
        + 1 / 2 * σ (s, ω) ^ 2 * deriv (deriv f) (X s ω)) (Ioc 0 t) timeMeasure ∧
      Summable (fun s : Ioc 0 t ↦ f (X s ω) - f (leftProcess X (s, ω))) ∧
      f (X t ω) = f (X 0 ω)
        + ∫ s in Ioc 0 t, (b (s, ω) * deriv f (X s ω)
          + 1 / 2 * σ (s, ω) ^ 2 * deriv (deriv f) (X s ω)) ∂timeMeasure
        + stochInt 𝓕 P W (fun z ↦ deriv f (leftProcess X z) * σ z) t ω
        + ∑' s : Ioc 0 t, (f (X s ω) - f (leftProcess X (s, ω))) := by
  obtain ⟨V, hV, hXe⟩ := h.exists_isPureJumpProcess
  exact ito_levy_formula_real h.brownian h.continuous h.isIntegralOperator h.predictable_drift
    h.isLocallyBounded_drift h.predictable_volatility h.isLocallyBounded_volatility hV h.adapted
    h.cadlag hXe hD hf hXD

/-- **The Itô–Lévy formula with its compensator.** Let `P` be a probability measure and `𝓕`
complete. Let `X` be an Itô–Lévy process with drift `b`, volatility `σ` and jumps `γ`, whose marks
have the σ-finite intensity `ν`. Let `f` be measurable, and twice continuously differentiable on an
open set `D` in which almost all paths of `X` stay with their left limits. Let
`∫₀ᵗ ∫ |f (X_s + γ (s, x)) - f (X_s)| ν(dx) ds < ∞` for all `t`, almost surely. Then almost surely,
for all `t` at once, `f (X_t) = f (X_0) + ∫₀ᵗ A f (X_s) ds + ∫₀ᵗ f' (X_{s-}) σ dW`
`+ ∫_{(0, t]} ∫ [f (X_{s-} + γ (s, x)) - f (X_{s-})] (m(ds, dx) - ds ν(dx))`
with the generator `A f (x) = b f' (x) + ½ σ² f'' (x) + ∫ [f (x + γ) - f (x)] dν`. The time integral
exists. -/
theorem ito_levy_formula (h : IsItoLevyProcess 𝓕 P W m ν b σ γ X) (hD : IsOpen D)
    (hfm : Measurable f) (hf : ContDiffOn ℝ 2 f D)
    (hXD : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ D ∧ leftProcess X (t, ω) ∈ D)
    (hi : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc 0 t, ∫⁻ x, ‖f (X s ω + γ ((s, ω), x)) - f (X s ω)‖ₑ ∂ν
      ∂timeMeasure ≠ ∞) : ∀ᵐ ω ∂P, ∀ t,
      IntegrableOn (fun s ↦ itoLevyGenerator ν (b (s, ω)) (σ (s, ω)) (fun x ↦ γ ((s, ω), x)) f
        (X s ω)) (Ioc 0 t) timeMeasure ∧
      f (X t ω) = f (X 0 ω)
        + ∫ s in Ioc 0 t, itoLevyGenerator ν (b (s, ω)) (σ (s, ω)) (fun x ↦ γ ((s, ω), x)) f
          (X s ω) ∂timeMeasure
        + stochInt 𝓕 P W (fun z ↦ deriv f (leftProcess X z) * σ z) t ω
        + compensatedMarkIntegral m ν (jumpField (fun _ ↦ f) X γ) t ω := by
  have hφ : Measurable (uncurry fun _ : ℝ≥0 ↦ f) := hfm.comp measurable_snd
  filter_upwards [h.ito_levy_formula_jumps hD hf hXD,
    h.hasJumpIntensity.hasSum_jump_ae_eq h.isJumpMeasure h.measurable_jump h.adapted h.cadlag
      h.jump_ae_eq hφ (h.isMarkIntegrable_jumpField hφ hi)] with ω h1 h2 t
  obtain ⟨h3, h4⟩ := h2 t
  refine ⟨(h1 t).1.add h3, ?_⟩
  simp only [itoLevyGenerator]
  rw [(h1 t).2.2, h4.tsum_eq, integral_add (h1 t).1 h3]
  ring

omit [IsProbabilityMeasure P] [SigmaFinite ν] [𝓕.IsComplete P] in
/-- A function of the time and the space, cut at the time `T`, and its change by the marks. -/
private theorem exists_cut_jumpField (T : ℝ≥0) {f : ℝ → ℝ → ℝ} (hfm : Measurable (uncurry f)) :
    ∃ φ : ℝ≥0 → ℝ → ℝ, Measurable (uncurry φ) ∧ (∀ s ≤ T, φ s = f s) ∧
      ((Iic T ×ˢ univ) ×ˢ univ).indicator (jumpField (fun s : ℝ≥0 ↦ f s) X γ) = jumpField φ X γ ∧
      ∀ ω t, ∫⁻ s in Ioc 0 t, ∫⁻ x, ‖φ s (X s ω + γ ((s, ω), x)) - φ s (X s ω)‖ₑ ∂ν ∂timeMeasure
        ≤ ∫⁻ s in Ioc 0 T, ∫⁻ x, ‖f s (X s ω + γ ((s, ω), x)) - f s (X s ω)‖ₑ ∂ν ∂timeMeasure := by
  let φ (s : ℝ≥0) (x : ℝ) : ℝ := (Iic T).indicator (fun r : ℝ≥0 ↦ f r x) s
  refine ⟨φ, ?_, fun s hs ↦ funext fun x ↦ indicator_of_mem (s := Iic T) hs _, ?_, fun ω t ↦ ?_⟩
  · have h1 : uncurry φ = (Iic T ×ˢ univ).indicator fun z : ℝ≥0 × ℝ ↦ f z.1 z.2 := by
      ext ⟨s, x⟩
      by_cases hs : s ≤ T <;> simp [φ, hs]
    rw [h1]
    exact (hfm.comp (by fun_prop : Measurable fun z : ℝ≥0 × ℝ ↦ ((z.1 : ℝ), z.2))).indicator
      (measurableSet_Iic.prod .univ)
  · ext ⟨⟨s, ω⟩, x⟩
    by_cases hs : s ≤ T <;> simp [jumpField, φ, hs]
  · have h1 : (fun s ↦ ∫⁻ x, ‖φ s (X s ω + γ ((s, ω), x)) - φ s (X s ω)‖ₑ ∂ν) = (Iic T).indicator
        fun s ↦ ∫⁻ x, ‖f s (X s ω + γ ((s, ω), x)) - f s (X s ω)‖ₑ ∂ν := by
      ext s
      by_cases hs : s ≤ T <;> simp [φ, hs]
    rw [h1, setLIntegral_indicator measurableSet_Iic]
    exact lintegral_mono_set fun s hs ↦ ⟨hs.2.1, hs.1⟩

omit [SigmaFinite ν] in
/-- The integrand of the Brownian part in the formula in time and space, cut at the time `T`. -/
private theorem cut_integrand (h : IsItoLevyProcess 𝓕 P W m ν b σ γ X) {T : ℝ≥0}
    {f_x : ℝ → ℝ → ℝ} (hf_xc : ContinuousOn (uncurry f_x) (Icc 0 (T : ℝ) ×ˢ D))
    (hXD : ∀ t ω, X t ω ∈ D ∧ leftProcess X (t, ω) ∈ D) :
    StronglyMeasurable[𝓕.predictable]
        ((Iic T ×ˢ univ).indicator fun z : ℝ≥0 × Ω ↦ f_x z.1 (leftProcess X z) * σ z) ∧
      IsLocallyBounded 𝓕 P
        ((Iic T ×ˢ univ).indicator fun z : ℝ≥0 × Ω ↦ f_x z.1 (leftProcess X z) * σ z) ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T,
        stochInt 𝓕 P W (fun z ↦ f_x (min z.1 T : ℝ≥0) (leftProcess X z) * σ z) t ω = stochInt 𝓕 P W
          ((Iic T ×ˢ univ).indicator fun z ↦ f_x z.1 (leftProcess X z) * σ z) t ω := by
  have hT (s : ℝ≥0) : ((min s T : ℝ≥0) : ℝ) ∈ Icc 0 (T : ℝ) :=
    ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (min_le_right s T)⟩
  obtain ⟨hu, hub⟩ := isPredictable_isLocallyBounded_comp_leftVector (P := P)
    (D := (fun y : Unit → ℝ ↦ y ()) ⁻¹' D) (fun _ ↦ h.adapted) (fun _ ↦ h.cadlag) hXD
    (φ := fun p ↦ f_x (min p.1 T : ℝ≥0) (p.2 ()))
    (hf_xc.comp (f := fun p : ℝ≥0 × (Unit → ℝ) ↦ (((min p.1 T : ℝ≥0) : ℝ), p.2 ()))
      (by fun_prop) fun p hp ↦ ⟨hT p.1, hp.2⟩)
  have hH1 : StronglyMeasurable[𝓕.predictable]
      fun z ↦ f_x (min z.1 T : ℝ≥0) (leftProcess X z) * σ z := hu.mul h.predictable_volatility
  have hH2 : IsLocallyBounded 𝓕 P fun z ↦ f_x (min z.1 T : ℝ≥0) (leftProcess X z) * σ z :=
    hub.mul h.isLocallyBounded_volatility
  have hTm : MeasurableSet[𝓕.predictable] (Iic T ×ˢ (univ : Set Ω)) := by
    rw [prod_univ]
    exact WienerIntegralIto.measurable_fst_predictable 𝓕 measurableSet_Iic
  have hH : (Iic T ×ˢ univ).indicator (fun z : ℝ≥0 × Ω ↦ f_x z.1 (leftProcess X z) * σ z)
      = (Iic T ×ˢ univ).indicator
        fun z : ℝ≥0 × Ω ↦ f_x (min z.1 T : ℝ≥0) (leftProcess X z) * σ z := by
    ext ⟨s, ω⟩
    by_cases hs : s ≤ T <;> simp [hs]
  rw [hH]
  have hH3 := hH2.of_abs_le (H := (Iic T ×ˢ univ).indicator
      fun z : ℝ≥0 × Ω ↦ f_x (min z.1 T : ℝ≥0) (leftProcess X z) * σ z) fun z ↦ by
    rw [indicator_apply]
    split_ifs
    · rfl
    · rw [abs_zero]
      exact abs_nonneg _
  refine ⟨hH1.indicator hTm, hH3, ?_⟩
  filter_upwards [h.isIntegralOperator.ae_eq_of_eqOn (isStoppingTime_const 𝓕 T) hH1 hH2
    (hH1.indicator hTm) hH3 fun ω t _ ht ↦ by
      have ht' : t ≤ T := WithTop.coe_le_coe.1 ht
      simp [ht']] with ω hω t ht
  exact hω t (WithTop.coe_le_coe.2 ht)

/-- **The Itô–Lévy formula in time and space with its compensator.** The hypotheses are those of
`IsItoLevyProcess.ito_levy_formula`, except that all paths of `X` stay in the open set `D` with
their left limits, and that for `s` in `[0, T]` and `x` in `D` the measurable function `f (s, x)`
has the derivatives `f_t` in time, `f_x` in space and `f_xx` twice in space, all continuous in both
variables. The integral `∫₀ᵀ ∫ |f (s, X_s + γ (s, x)) - f (s, X_s)| ν(dx) ds` has to be finite
almost surely. Then almost surely, for all `t ≤ T` at once,
`f (t, X_t) = f (0, X_0) + ∫₀ᵗ (f_t + A f) (s, X_s) ds + ∫₀ᵗ f_x (s, X_{s-}) σ dW`
`+ ∫_{(0, t]} ∫ [f (s, X_{s-} + γ (s, x)) - f (s, X_{s-})] (m(ds, dx) - ds ν(dx))`,
where the time integral exists. The two stochastic integrands are cut at the time `T`, because
nothing is known about `f` afterwards. -/
theorem ito_levy_formula_time (h : IsItoLevyProcess 𝓕 P W m ν b σ γ X) (hD : IsOpen D) {T : ℝ≥0}
    {f f_t f_x f_xx : ℝ → ℝ → ℝ} (hfm : Measurable (uncurry f))
    (hf_t : ∀ s ∈ Ioo 0 (T : ℝ), ∀ x ∈ D, HasDerivAt (f · x) (f_t s x) s)
    (hf_x : ∀ s ∈ Icc 0 (T : ℝ), ∀ x ∈ D, HasDerivAt (f s) (f_x s x) x)
    (hf_xx : ∀ s ∈ Icc 0 (T : ℝ), ∀ x ∈ D, HasDerivAt (f_x s) (f_xx s x) x)
    (hfc : ContinuousOn (uncurry f) (Icc 0 (T : ℝ) ×ˢ D))
    (hf_tc : ContinuousOn (uncurry f_t) (Icc 0 (T : ℝ) ×ˢ D))
    (hf_xc : ContinuousOn (uncurry f_x) (Icc 0 (T : ℝ) ×ˢ D))
    (hf_xxc : ContinuousOn (uncurry f_xx) (Icc 0 (T : ℝ) ×ˢ D))
    (hXD : ∀ t ω, X t ω ∈ D ∧ leftProcess X (t, ω) ∈ D)
    (hi : ∀ᵐ ω ∂P, ∫⁻ s in Ioc 0 T, ∫⁻ x, ‖f s (X s ω + γ ((s, ω), x)) - f s (X s ω)‖ₑ ∂ν
      ∂timeMeasure ≠ ∞) : ∀ᵐ ω ∂P, ∀ t ≤ T,
      IntegrableOn (fun s : ℝ≥0 ↦ f_t s (X s ω) + itoLevyGenerator ν (b (s, ω)) (σ (s, ω))
        (fun x ↦ γ ((s, ω), x)) (f s) (X s ω)) (Ioc 0 t) timeMeasure ∧
      f t (X t ω) = f 0 (X 0 ω)
        + ∫ s in Ioc 0 t, (f_t s (X s ω) + itoLevyGenerator ν (b (s, ω)) (σ (s, ω))
          (fun x ↦ γ ((s, ω), x)) (f s) (X s ω)) ∂timeMeasure
        + stochInt 𝓕 P W ((Iic T ×ˢ univ).indicator fun z ↦ f_x z.1 (leftProcess X z) * σ z) t ω
        + compensatedMarkIntegral m ν (((Iic T ×ˢ univ) ×ˢ univ).indicator
          (jumpField (fun s : ℝ≥0 ↦ f s) X γ)) t ω := by
  obtain ⟨φ, hφ, hφT, hφJ, hφi⟩ := exists_cut_jumpField (ν := ν) (X := X) (γ := γ) T hfm
  obtain ⟨-, -, hJ⟩ := h.cut_integrand hf_xc hXD
  obtain ⟨V, hV, hXV⟩ := h.exists_isPureJumpProcess
  filter_upwards [ito_levy_formula_time_real h.brownian h.continuous h.isIntegralOperator
      h.predictable_drift h.isLocallyBounded_drift h.predictable_volatility
      h.isLocallyBounded_volatility hV h.adapted h.cadlag hXV hD hf_t hf_x hf_xx hfc hf_tc hf_xc
      hf_xxc hXD, hJ,
    h.hasJumpIntensity.hasSum_jump_ae_eq h.isJumpMeasure h.measurable_jump h.adapted h.cadlag
      h.jump_ae_eq hφ (h.isMarkIntegrable_jumpField hφ
        (hi.mono fun ω hω t ↦ ne_top_of_le_ne_top hω (hφi ω t)))] with ω h1 h2 h3 t ht
  obtain ⟨h4, h5⟩ := h3 t
  obtain ⟨h6, h7, h8⟩ := h1 t ht
  have h9 (s : Ioc 0 t) : φ s = f (s : ℝ≥0) := hφT s (s.2.2.trans ht)
  have h10 : EqOn (fun s ↦ ∫ x, (φ s (X s ω + γ ((s, ω), x)) - φ s (X s ω)) ∂ν)
      (fun s : ℝ≥0 ↦ ∫ x, (f s (X s ω + γ ((s, ω), x)) - f s (X s ω)) ∂ν) (Ioc 0 t) := fun s hs ↦ by
    simp only [hφT s (hs.2.trans ht)]
  have h11 : EqOn (fun s : ℝ≥0 ↦ f_t s (X s ω) + itoLevyGenerator ν (b (s, ω)) (σ (s, ω))
      (fun x ↦ γ ((s, ω), x)) (f s) (X s ω)) (fun s : ℝ≥0 ↦ f_t s (X s ω) + b (s, ω) * f_x s (X s ω)
        + 1 / 2 * σ (s, ω) ^ 2 * f_xx s (X s ω)
        + ∫ x, (f s (X s ω + γ ((s, ω), x)) - f s (X s ω)) ∂ν) (Ioc 0 t) := fun s hs ↦ by
    have hs' : (s : ℝ) ∈ Icc 0 (T : ℝ) := ⟨s.coe_nonneg, NNReal.coe_le_coe.2 (hs.2.trans ht)⟩
    have e1 : deriv (f s) =ᶠ[𝓝 (X s ω)] f_x s := by
      filter_upwards [hD.mem_nhds (hXD s ω).1] with x hx using (hf_x s hs' x hx).deriv
    simp only [itoLevyGenerator, e1.eq_of_nhds, e1.deriv_eq, (hf_xx s hs' _ (hXD s ω).1).deriv]
    ring
  rw [integrableOn_congr_fun h10 measurableSet_Ioc] at h4
  refine ⟨(h6.add h4).congr_fun h11.symm measurableSet_Ioc, ?_⟩
  simp only [h9] at h5
  rw [h8, h5.tsum_eq, setIntegral_congr_fun measurableSet_Ioc h10,
    setIntegral_congr_fun measurableSet_Ioc h11, integral_add h6 h4, hφJ, ← h2 t ht]
  ring!

/-! ### Local martingales, martingales, and Dynkin's formula -/

omit [IsProbabilityMeasure P] [SigmaFinite ν] in
/-- The integrand of the Brownian part in the formula for `f` on an open set. -/
private theorem isPredictable_isLocallyBounded_deriv_mul (h : IsItoLevyProcess 𝓕 P W m ν b σ γ X)
    (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D)
    (hXD : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ D ∧ leftProcess X (t, ω) ∈ D) :
    StronglyMeasurable[𝓕.predictable] (fun z ↦ deriv f (leftProcess X z) * σ z) ∧
      IsLocallyBounded 𝓕 P fun z ↦ deriv f (leftProcess X z) * σ z := by
  have h1 : StronglyMeasurable[𝓕.predictable] fun z ↦ deriv f (leftProcess X z) :=
    stronglyMeasurable_comp_leftVector (fun _ : Unit ↦ h.adapted) (fun _ ↦ h.cadlag)
      (u := fun y ↦ deriv f (y ())) ((measurable_deriv f).comp (measurable_pi_apply ()))
  have h2 : IsLocallyBounded 𝓕 P fun z ↦ deriv f (leftProcess X z) :=
    isLocallyBounded_comp_leftVector (D := (fun y : Unit → ℝ ↦ y ()) ⁻¹' D) (fun _ ↦ h.adapted)
      (fun _ ↦ h.cadlag) hXD (u := fun y ↦ deriv f (y ()))
      ((hf.continuousOn_deriv_of_isOpen hD (by norm_num)).comp
        (continuous_apply ()).continuousOn fun _ hy ↦ hy)
  exact ⟨h1.mul h.predictable_volatility, h2.mul h.isLocallyBounded_volatility⟩

/-- **The martingale problem of an Itô–Lévy process, general form.** Under the hypotheses of
`IsItoLevyProcess.ito_levy_formula` the process `f (X_t) - f (X_0) - ∫₀ᵗ A f (X_s) ds` agrees, for
all `t` almost surely, with a local martingale which is adapted and has càdlàg paths in every
scenario. -/
theorem exists_isLocalMartingale (h : IsItoLevyProcess 𝓕 P W m ν b σ γ X) (hD : IsOpen D)
    (hfm : Measurable f) (hf : ContDiffOn ℝ 2 f D)
    (hXD : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ D ∧ leftProcess X (t, ω) ∈ D)
    (hi : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc 0 t, ∫⁻ x, ‖f (X s ω + γ ((s, ω), x)) - f (X s ω)‖ₑ ∂ν
      ∂timeMeasure ≠ ∞) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M 𝓕 P ∧ StronglyAdapted 𝓕 M ∧ (∀ ω, IsCadlag (M · ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, f (X t ω) - f (X 0 ω) - ∫ s in Ioc 0 t, itoLevyGenerator ν (b (s, ω)) (σ (s, ω))
        (fun x ↦ γ ((s, ω), x)) f (X s ω) ∂timeMeasure = M t ω := by
  have hφ : Measurable (uncurry fun _ : ℝ≥0 ↦ f) := hfm.comp measurable_snd
  obtain ⟨hH, hHb⟩ := h.isPredictable_isLocallyBounded_deriv_mul hD hf hXD
  obtain ⟨-, N, hN, hNa, hNc, hNe⟩ :=
    h.hasJumpIntensity.exists_isLocalMartingale_compensatedMarkIntegral
      (measurable_jumpField hφ h.adapted h.cadlag h.measurable_jump)
      (h.isMarkIntegrable_jumpField hφ hi)
  have hJ := h.isIntegralOperator
  have hWm := isLocalMartingale_brownian h.brownian h.continuous
  refine ⟨_, isLocalMartingale_add (hJ.isLocalMartingale hWm hH hHb) hN,
    fun t ↦ (hJ.adapted _ hH hHb t).add (hNa t), fun ω ↦ (hJ.cadlag _ hH hHb ω).add (hNc ω), ?_⟩
  filter_upwards [h.ito_levy_formula hD hfm hf hXD hi, hNe] with ω h1 h2 t
  rw [(h1 t).2, h2]
  ring

omit [𝓕.IsComplete P] in
/-- The integrability of the jump terms from the finite mean. -/
private theorem ae_lintegral_ne_top (h : IsItoLevyProcess 𝓕 P W m ν b σ γ X)
    {φ : ℝ≥0 → ℝ → ℝ} (hφ : Measurable (uncurry φ)) (hi : ∀ t, ∫⁻ ω, ∫⁻ s in Ioc 0 t,
      ∫⁻ x, ‖φ s (X s ω + γ ((s, ω), x)) - φ s (X s ω)‖ₑ ∂ν ∂timeMeasure ∂P ≠ ∞) :
    (∀ t : ℝ≥0, ∫⁻ ω, ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ, ‖jumpField φ X γ (markPoint ω z)‖ₑ
      ∂referenceIntensity ν ∂P ≠ ∞) ∧
      ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc 0 t,
        ∫⁻ x, ‖φ s (X s ω + γ ((s, ω), x)) - φ s (X s ω)‖ₑ ∂ν ∂timeMeasure ≠ ∞ := by
  have hG := measurable_jumpField hφ h.adapted h.cadlag h.measurable_jump
  have h1 (ω : Ω) (t : ℝ≥0) := setLIntegral_jumpField_eq (ν := ν) (h.cadlag ω)
    (measurable_comp_markPoint hG ω) t
  have h2 (t : ℝ≥0) : ∫⁻ ω, ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ, ‖jumpField φ X γ (markPoint ω z)‖ₑ
      ∂referenceIntensity ν ∂P ≠ ∞ := by
    simpa only [h1] using hi t
  refine ⟨h2, ?_⟩
  have href := hasJumpIntensity_referenceIntensity (ν := ν) 𝓕 P
  filter_upwards [ae_all_iff.2 fun n : ℕ ↦
    (href.integrable_and_integral_eq hG (h2 n)).1] with ω hω t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  refine ne_top_of_le_ne_top (hω n).2.ne (((h1 ω n).ge).trans' ?_)
  exact lintegral_mono_set (Ioc_subset_Ioc_right hn)

/-- **The martingale problem of an Itô–Lévy process.** Let `P` be a probability measure and `𝓕`
complete. Let `X` be an Itô–Lévy process with drift `b`, volatility `σ` and jumps `γ`, whose marks
have the σ-finite intensity `ν`. Let `f` be measurable, and twice continuously differentiable on an
open set `D` in which almost all paths of `X` stay with their left limits. If
`E ∫₀ᵗ (f' (X_s) σ_s)² ds` and `E ∫₀ᵗ ∫ |f (X_s + γ (s, x)) - f (X_s)| ν(dx) ds` are finite for all
`t`, then `f (X_t) - f (X_0) - ∫₀ᵗ A f (X_s) ds` is a martingale. -/
theorem martingale (h : IsItoLevyProcess 𝓕 P W m ν b σ γ X) (hD : IsOpen D)
    (hfm : Measurable f) (hf : ContDiffOn ℝ 2 f D)
    (hXD : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ D ∧ leftProcess X (t, ω) ∈ D)
    (hσi : ∀ t, ∫⁻ ω, ∫⁻ s in Ioc 0 t, ‖deriv f (X s ω) * σ (s, ω)‖ₑ ^ 2 ∂timeMeasure ∂P ≠ ∞)
    (hi : ∀ t, ∫⁻ ω, ∫⁻ s in Ioc 0 t, ∫⁻ x, ‖f (X s ω + γ ((s, ω), x)) - f (X s ω)‖ₑ ∂ν
      ∂timeMeasure ∂P ≠ ∞) :
    Martingale (fun t ω ↦ f (X t ω) - f (X 0 ω) - ∫ s in Ioc 0 t, itoLevyGenerator ν (b (s, ω))
      (σ (s, ω)) (fun x ↦ γ ((s, ω), x)) f (X s ω) ∂timeMeasure) 𝓕 P := by
  have hφ : Measurable (uncurry fun _ : ℝ≥0 ↦ f) := hfm.comp measurable_snd
  obtain ⟨hH, hHb⟩ := h.isPredictable_isLocallyBounded_deriv_mul hD hf hXD
  obtain ⟨h1, h2⟩ := h.ae_lintegral_ne_top hφ hi
  have h3 := (h.isIntegralOperator.martingale_of_lintegral_sq_ne_top h.brownian h.continuous hH hHb
    fun t ↦ (lintegral_congr fun ω ↦ lintegral_congr_ae ((ae_restrict_of_ae
      (ae_leftProcess_eq (h.cadlag ω))).mono fun s hs ↦ by simp only [hs])).trans_ne (hσi t)).add
    (h.hasJumpIntensity.martingale_compensatedMarkIntegral
      (measurable_jumpField hφ h.adapted h.cadlag h.measurable_jump) h1)
  have h4 := h.ito_levy_formula hD hfm hf hXD h2
  have h5 (t : ℝ≥0) : (fun ω ↦ f (X t ω) - f (X 0 ω) - ∫ s in Ioc 0 t, itoLevyGenerator ν (b (s, ω))
      (σ (s, ω)) (fun x ↦ γ ((s, ω), x)) f (X s ω) ∂timeMeasure) =ᵐ[P]
      (stochInt 𝓕 P W (fun z ↦ deriv f (leftProcess X z) * σ z)
        + compensatedMarkIntegral m ν (jumpField (fun _ ↦ f) X γ)) t := by
    filter_upwards [h4] with ω h5
    rw [(h5 t).2, Pi.add_apply, Pi.add_apply]
    ring
  refine ⟨fun t ↦ Measurable.stronglyMeasurable fun S hS ↦
    Filtration.IsComplete.measurableSet_of_ae_eq ((h3.1 t).measurable hS)
      ((h5 t).mono fun ω hω ↦ by simp only [Set.preimage, mem_ofPred_eq, hω]), fun s t hst ↦ ?_⟩
  exact (condExp_congr_ae (h5 t)).trans ((h3.2 s t hst).trans (h5 s).symm)

/-- **The martingale problem for bounded coefficients.** The hypotheses are those of
`IsItoLevyProcess.martingale`, but in place of the finite means `σ` is bounded, `f'` is bounded on
`D`, and `∫ |f (X_s + γ (s, x)) - f (X_s)| ν(dx)` has a bound which depends neither on the time nor
on the scenario. The drift need not be bounded. -/
theorem martingale_of_bounded (h : IsItoLevyProcess 𝓕 P W m ν b σ γ X) (hD : IsOpen D)
    (hfm : Measurable f) (hf : ContDiffOn ℝ 2 f D)
    (hXD : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ D ∧ leftProcess X (t, ω) ∈ D) (hσ : ∃ c, ∀ z, |σ z| ≤ c)
    (hf' : ∃ c, ∀ x ∈ D, |deriv f x| ≤ c)
    (hi : ∃ c : ℝ≥0, ∀ᵐ ω ∂P, ∀ s, ∫⁻ x, ‖f (X s ω + γ ((s, ω), x)) - f (X s ω)‖ₑ ∂ν ≤ c) :
    Martingale (fun t ω ↦ f (X t ω) - f (X 0 ω) - ∫ s in Ioc 0 t, itoLevyGenerator ν (b (s, ω))
      (σ (s, ω)) (fun x ↦ γ ((s, ω), x)) f (X s ω) ∂timeMeasure) 𝓕 P := by
  obtain ⟨c, hc⟩ := hσ
  obtain ⟨c', hc'⟩ := hf'
  obtain ⟨K, hK⟩ := hi
  have hle {F : Ω → ℝ≥0 → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ∞) (hF : ∀ᵐ ω ∂P, ∀ s, F ω s ≤ C) (t : ℝ≥0) :
      ∫⁻ ω, ∫⁻ s in Ioc 0 t, F ω s ∂timeMeasure ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := C * ENNReal.ofReal t) (by finiteness) ?_
    calc _ ≤ ∫⁻ _, C * ENNReal.ofReal t ∂P := by
          refine lintegral_mono_ae (hF.mono fun ω h ↦ (lintegral_mono fun s ↦ h s).trans_eq ?_)
          rw [setLIntegral_const, timeMeasure_Ioc, NNReal.coe_zero, sub_zero]
      _ = _ := by simp
  refine h.martingale hD hfm hf hXD (hle (C := ENNReal.ofReal (c' * c) ^ 2) (by finiteness) ?_)
    (hle ENNReal.coe_ne_top hK)
  filter_upwards [hXD] with ω hω s
  gcongr
  rw [← ofReal_norm, Real.norm_eq_abs, abs_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (hc' _ (hω s).1) (hc _) (abs_nonneg _)
    ((abs_nonneg _).trans (hc' _ (hω s).1)))

/-- **The martingale problem for an infinite intensity.** Let the size `g y` of the jumps depend on
the mark alone, with `∫ min(|g|, 1) dν < ∞`, and let `σ` be bounded. Then
`f (X_t) - f (X_0) - ∫₀ᵗ A f (X_s) ds` is a martingale for every `f` of class `C²` such that `f` and
`f'` are bounded. -/
theorem martingale_of_integrable_min {g : E → ℝ}
    (h : IsItoLevyProcess 𝓕 P W m ν b σ (fun p ↦ g p.2) X)
    (hg : Integrable (fun y ↦ min |g y| 1) ν) (hσ : ∃ c, ∀ z, |σ z| ≤ c) (hf : ContDiff ℝ 2 f)
    (hb : ∃ c, ∀ x, |f x| ≤ c) (hb' : ∃ c, ∀ x, |deriv f x| ≤ c) :
    Martingale (fun t ω ↦ f (X t ω) - f (X 0 ω) - ∫ s in Ioc 0 t, itoLevyGenerator ν (b (s, ω))
      (σ (s, ω)) g f (X s ω) ∂timeMeasure) 𝓕 P :=
  have ⟨c, hc⟩ := exists_lintegral_enorm_sub_le_of_min hg (hf.differentiable (by norm_num)) hb hb'
  h.martingale_of_bounded isOpen_univ hf.continuous.measurable hf.contDiffOn
    (ae_of_all _ fun _ _ ↦ ⟨trivial, trivial⟩) hσ (hb'.imp fun _ h x _ ↦ h x)
    ⟨c, ae_of_all _ fun _ _ ↦ hc _⟩

/-- **Dynkin's formula for an Itô–Lévy process**: `E f (X_t) = E f (X_0) + E ∫₀ᵗ A f (X_s) ds`,
under the hypotheses of `IsItoLevyProcess.martingale`, if `f (X_0)` and `∫₀ᵗ A f (X_s) ds` are
integrable. Then `f (X_t)` is integrable. -/
theorem dynkin_formula (h : IsItoLevyProcess 𝓕 P W m ν b σ γ X) (hD : IsOpen D)
    (hfm : Measurable f) (hf : ContDiffOn ℝ 2 f D)
    (hXD : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ D ∧ leftProcess X (t, ω) ∈ D)
    (hσi : ∀ t, ∫⁻ ω, ∫⁻ s in Ioc 0 t, ‖deriv f (X s ω) * σ (s, ω)‖ₑ ^ 2 ∂timeMeasure ∂P ≠ ∞)
    (hi : ∀ t, ∫⁻ ω, ∫⁻ s in Ioc 0 t, ∫⁻ x, ‖f (X s ω + γ ((s, ω), x)) - f (X s ω)‖ₑ ∂ν
      ∂timeMeasure ∂P ≠ ∞) (h0 : Integrable (fun ω ↦ f (X 0 ω)) P) {t : ℝ≥0}
    (hA : Integrable (fun ω ↦ ∫ s in Ioc 0 t, itoLevyGenerator ν (b (s, ω)) (σ (s, ω))
      (fun x ↦ γ ((s, ω), x)) f (X s ω) ∂timeMeasure) P) :
    Integrable (fun ω ↦ f (X t ω)) P ∧ ∫ ω, f (X t ω) ∂P = ∫ ω, f (X 0 ω) ∂P
      + ∫ ω, ∫ s in Ioc 0 t, itoLevyGenerator ν (b (s, ω)) (σ (s, ω)) (fun x ↦ γ ((s, ω), x)) f
        (X s ω) ∂timeMeasure ∂P := by
  have hM := h.martingale hD hfm hf hXD hσi hi
  have h1 := hM.integrable t
  have h2 : Integrable (fun ω ↦ f (X t ω)) P :=
    ((h1.add hA).add h0).congr (.of_forall fun ω ↦ by simp)
  refine ⟨h2, ?_⟩
  have h3 : ∫ ω, (f (X t ω) - f (X 0 ω) - ∫ s in Ioc 0 t, itoLevyGenerator ν (b (s, ω)) (σ (s, ω))
      (fun x ↦ γ ((s, ω), x)) f (X s ω) ∂timeMeasure) ∂P = 0 := by
    have h4 := hM.setIntegral_eq (zero_le (a := t)) (MeasurableSet.univ (α := Ω))
    simpa using h4.symm
  rw [integral_sub (f := fun ω ↦ f (X t ω) - f (X 0 ω)) (h2.sub h0) hA, integral_sub h2 h0] at h3
  linarith

/-- **The martingale problem in time and space.** The hypotheses are those of
`IsItoLevyProcess.ito_levy_formula_time`, with a finite mean `E ∫₀ᵀ (f_x (s, X_s) σ_s)² ds` and a
finite mean `E ∫₀ᵀ ∫ |f (s, X_s + γ (s, x)) - f (s, X_s)| ν(dx) ds`. Then there is a martingale
which is almost surely `f (t, X_t) - f (0, X_0) - ∫₀ᵗ (f_t + A f) (s, X_s) ds` for all `t ≤ T`. If
`f` solves the equation `f_t + A f = 0` along the paths, then `f (t, X_t) - f (0, X_0)` is this
martingale. -/
theorem exists_martingale_time (h : IsItoLevyProcess 𝓕 P W m ν b σ γ X) (hD : IsOpen D) {T : ℝ≥0}
    {f f_t f_x f_xx : ℝ → ℝ → ℝ} (hfm : Measurable (uncurry f))
    (hf_t : ∀ s ∈ Ioo 0 (T : ℝ), ∀ x ∈ D, HasDerivAt (f · x) (f_t s x) s)
    (hf_x : ∀ s ∈ Icc 0 (T : ℝ), ∀ x ∈ D, HasDerivAt (f s) (f_x s x) x)
    (hf_xx : ∀ s ∈ Icc 0 (T : ℝ), ∀ x ∈ D, HasDerivAt (f_x s) (f_xx s x) x)
    (hfc : ContinuousOn (uncurry f) (Icc 0 (T : ℝ) ×ˢ D))
    (hf_tc : ContinuousOn (uncurry f_t) (Icc 0 (T : ℝ) ×ˢ D))
    (hf_xc : ContinuousOn (uncurry f_x) (Icc 0 (T : ℝ) ×ˢ D))
    (hf_xxc : ContinuousOn (uncurry f_xx) (Icc 0 (T : ℝ) ×ˢ D))
    (hXD : ∀ t ω, X t ω ∈ D ∧ leftProcess X (t, ω) ∈ D)
    (hσi : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖f_x s (X s ω) * σ (s, ω)‖ₑ ^ 2 ∂timeMeasure ∂P ≠ ∞)
    (hi : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ∫⁻ x, ‖f s (X s ω + γ ((s, ω), x)) - f s (X s ω)‖ₑ ∂ν
      ∂timeMeasure ∂P ≠ ∞) :
    ∃ N : ℝ≥0 → Ω → ℝ, Martingale N 𝓕 P ∧ ∀ᵐ ω ∂P, ∀ t ≤ T,
      f t (X t ω) - f 0 (X 0 ω) - ∫ s in Ioc 0 t, (f_t s (X s ω) + itoLevyGenerator ν (b (s, ω))
        (σ (s, ω)) (fun x ↦ γ ((s, ω), x)) (f s) (X s ω)) ∂timeMeasure = N t ω := by
  obtain ⟨φ, hφ, hφT, hφJ, hφi⟩ := exists_cut_jumpField (ν := ν) (X := X) (γ := γ) T hfm
  obtain ⟨hH, hHb, -⟩ := h.cut_integrand hf_xc hXD
  obtain ⟨h1, h1'⟩ := h.ae_lintegral_ne_top hφ fun t ↦
    ne_top_of_le_ne_top hi (lintegral_mono fun ω ↦ hφi ω t)
  have h2 : ∀ᵐ ω ∂P, ∫⁻ s in Ioc 0 T, ∫⁻ x, ‖f s (X s ω + γ ((s, ω), x)) - f s (X s ω)‖ₑ ∂ν
      ∂timeMeasure ≠ ∞ := by
    filter_upwards [h1'] with ω hω
    refine (setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_).trans_ne (hω T)
    simp only [hφT s hs.2]
  refine ⟨_, (h.isIntegralOperator.martingale_of_lintegral_sq_ne_top h.brownian h.continuous hH hHb
    fun t ↦ ne_top_of_le_ne_top hσi (lintegral_mono fun ω ↦ ?_)).add
      (h.hasJumpIntensity.martingale_compensatedMarkIntegral
        (measurable_jumpField hφ h.adapted h.cadlag h.measurable_jump) h1), ?_⟩
  · calc _ ≤ ∫⁻ s in Ioc 0 t, (Iic T).indicator (fun s : ℝ≥0 ↦ ‖f_x s (X s ω) * σ (s, ω)‖ₑ ^ 2) s
          ∂timeMeasure := lintegral_mono_ae ((ae_restrict_of_ae
            (ae_leftProcess_eq (h.cadlag ω))).mono fun s hs ↦ by
              by_cases hsT : s ≤ T <;> simp [hsT, hs])
      _ ≤ _ := by
        rw [setLIntegral_indicator measurableSet_Iic]
        exact lintegral_mono_set fun s hs ↦ ⟨hs.2.1, hs.1⟩
  · filter_upwards [h.ito_levy_formula_time hD hfm hf_t hf_x hf_xx hfc hf_tc hf_xc hf_xxc hXD h2]
      with ω h3 t ht
    rw [(h3 t ht).2, Pi.add_apply, Pi.add_apply, hφJ]
    ring

end IsItoLevyProcess

end MathFinLib
