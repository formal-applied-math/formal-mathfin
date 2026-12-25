/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.BrownianFamily
public import MathFinLib.Probability.Jumps.ItoLevyGenerator
public import MathFinLib.Probability.Jumps.PoissonRandomMeasureAtoms
public import MathFinLib.Probability.Jumps.PoissonRandomMeasureExistence
public import MathFinLib.Probability.Jumps.PoissonStochasticIntegral

/-!
# Itô–Lévy processes driven by a Poisson random measure

The Itô–Lévy formula of `Probability/Jumps/ItoLevyGenerator.lean` asks for a random measure which
has the intensity `dt ⊗ ν` for the filtration and is almost surely a measure of jumps. A Poisson
random measure `N` has both properties. For its history the first is
`PoissonRandomMeasure.hasJumpIntensity`, and the second is
`IsPoissonRandomMeasure.ae_isJumpMeasure`. Here `N` is put on one probability space with an
independent Brownian motion `W`, for one complete filtration to which `W` and the counts of `N` are
adapted.

The intensity `ν` of the marks is any σ-finite measure on a nonempty standard Borel space. If `ν` is
infinite, there are infinitely many jumps in every period, and the formula covers them as long as
`∫ min(|g|, 1) dν < ∞` for the size `g` of the jumps. This is the case of jumps of finite
variation.

## Main results

* `exists_brownian_poissonRandomMeasure`: a Brownian motion and an independent Poisson random
  measure for one complete filtration.
* `exists_isItoLevyProcess_poissonRandomMeasure`: Itô–Lévy processes with constant coefficients and
  any intensity of the jumps exist.

## References

* [D. Applebaum, *Lévy Processes and Stochastic Calculus*][Applebaum2009]
* [R. Cont and P. Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]
* [N. Ikeda and S. Watanabe, *Stochastic Differential Equations and Diffusion
  Processes*][IkedaWatanabe1989]

## Tags

Poisson random measure, Itô–Lévy process, Lévy process, infinite activity, finite variation,
MSC 60G51, MSC 60G57, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.ItoIntegralL2 (timeMeasure_Ioc)
open scoped NNReal ENNReal

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]

/-- **A Brownian motion and an independent Poisson random measure for one complete filtration.** For
every σ-finite measure `ν` on a nonempty standard Borel space of marks, also an infinite one, there
are a complete filtration on a probability space, a Brownian motion `W` of this filtration with
continuous paths and a Poisson random measure `N` of intensity `dt ⊗ ν` which is independent of `W`,
has the intensity `dt ⊗ ν` for the filtration and is almost surely a measure of jumps. -/
theorem exists_brownian_poissonRandomMeasure (ν : Measure E) [SigmaFinite ν] :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (N : PoissonRandomMeasure P ν),
      𝓕.IsComplete P ∧ IsFilteredPreBrownian W 𝓕 P ∧ (∀ ω, Continuous (W · ω)) ∧
        IndepFun (fun ω t ↦ W t ω) N.N P ∧ HasJumpIntensity 𝓕 P N.N ν ∧
        ∀ᵐ ω ∂P, IsJumpMeasure (N.N ω) := by
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, ⟨N₀⟩⟩ := exists_poissonRandomMeasure ν
  -- the completion of the product space
  set Q : Measure ((ℝ≥0 → ℝ) × Ω₂) := gaussianLimit.prod P₂
  set P := Q.completion
  have hP : IsProbabilityMeasure P := ⟨measure_univ (μ := Q)⟩
  set φ : NullMeasurableSpace ((ℝ≥0 → ℝ) × Ω₂) Q → (ℝ≥0 → ℝ) × Ω₂ := id
  have hφ : MeasurePreserving φ P Q := by
    have hm : Measurable φ := fun s hs ↦ hs.nullMeasurableSet
    exact ⟨hm, Measure.ext fun s hs ↦ Measure.map_apply hm hs⟩
  have hφ1 : MeasurePreserving (fun ω ↦ (φ ω).1) P gaussianLimit := measurePreserving_fst.comp hφ
  have hφ2 : MeasurePreserving (fun ω ↦ (φ ω).2) P P₂ := measurePreserving_snd.comp hφ
  have hφi : IndepFun (fun ω ↦ (φ ω).1) (fun ω ↦ (φ ω).2) P :=
    (indepFun_iff_hasLaw_prodMk_prod hφ1.hasLaw hφ2.hasLaw).2 hφ.hasLaw
  let W (t : ℝ≥0) (ω : NullMeasurableSpace ((ℝ≥0 → ℝ) × Ω₂) Q) : ℝ := brownian t (φ ω).1
  have hWm (t : ℝ≥0) : Measurable (W t) := (measurable_brownian t).comp hφ1.measurable
  have hW : IsPreBrownianReal W P := ⟨fun I ↦ (isBrownianReal_brownian.hasLaw I).comp hφ1.hasLaw⟩
  let N : PoissonRandomMeasure P ν :=
    ⟨fun ω ↦ N₀.N (φ ω).2, N₀.isPoissonRandomMeasure.comp_measurePreserving hφ2⟩
  -- the filtrations of `W` and of `N` are independent
  set 𝓖 := Filtration.natural W fun t ↦ (hWm t).stronglyMeasurable
  have hB : IsFilteredPreBrownian W 𝓖 P := hW.isFilteredPreBrownian hWm
  have h𝓖 : ⨆ t, 𝓖 t ≤ MeasurableSpace.comap (fun ω ↦ (φ ω).1) inferInstance :=
    iSup_le fun t ↦ iSup₂_le fun s _ ↦
      ((measurable_brownian s).comp (comap_measurable _)).comap_le
  have hN : ⨆ t, N.history t ≤ MeasurableSpace.comap (fun ω ↦ (φ ω).2) inferInstance :=
    iSup_le fun t ↦ iSup₂_le fun C hC ↦
      ((N₀.measurable_eval hC.2).comp (comap_measurable _)).comap_le
  have hind : Indep (⨆ t, 𝓖 t) (⨆ t, N.history t) P :=
    indep_of_indep_of_le_left (indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).1 hφi) hN) h𝓖
  have hB' : IsFilteredPreBrownian W (𝓖 ⊔ N.history) P := by
    have h := ((FilteredIto.CommonNoise.IsBrownianFamily.singleton hB).sup_const
      (iSup_le N.history.le) hind.symm).filtered ()
    exact ⟨hW, fun t ↦ (hB.stronglyAdapted t).mono (le_sup_left (b := N.history t)),
      fun s t hst ↦ indep_of_indep_of_le_right (h.indep s t hst)
        (sup_le_sup le_rfl (le_iSup (fun t ↦ N.history t) s))⟩
  have hNi : HasJumpIntensity (𝓖 ⊔ N.history) P N.N ν :=
    sup_comm 𝓖 N.history ▸ N.hasJumpIntensity.sup hind.symm
  exact ⟨_, _, P, hP, ItoLocalMartingale.nullAugmentation (𝓖 ⊔ N.history) P, W, N,
    ItoLocalMartingale.isComplete_nullAugmentation _,
    (FilteredIto.CommonNoise.IsBrownianFamily.singleton hB').nullAugmentation.filtered (),
    fun ω ↦ continuous_brownian _,
    hφi.comp (φ := fun f t ↦ brownian t f) (ψ := N₀.N) (Measurable.of_eval measurable_brownian)
      N₀.isPoissonRandomMeasure.measurable,
    hNi.nullAugmentation, N.isPoissonRandomMeasure.ae_isJumpMeasure⟩

/-- **Itô–Lévy processes with infinitely many jumps exist.** Let `ν` be a σ-finite measure on a
nonempty standard Borel space of marks, finite or infinite, and let the jump size `g` satisfy
`∫ min(|g|, 1) dν < ∞`. For all numbers `b`, `σ` and `x₀` there is, on a probability space with a
complete filtration, an Itô–Lévy process with
`X_t = x₀ + b t + σ W_t + ∫_{(0, t]} ∫ g(y) N(ds, dy)` for all `t`, almost surely, with a Brownian
motion `W` and an independent Poisson random measure `N` of intensity `dt ⊗ ν`. Processes with
random coefficients for the same drivers exist by `exists_isItoLevyProcess`. -/
theorem exists_isItoLevyProcess_poissonRandomMeasure (ν : Measure E) [SigmaFinite ν] {g : E → ℝ}
    (hg : Measurable g) (hgi : Integrable (fun y ↦ min |g y| 1) ν) (b σ x₀ : ℝ) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (N : PoissonRandomMeasure P ν)
      (X : ℝ≥0 → Ω → ℝ), 𝓕.IsComplete P ∧ IndepFun (fun ω t ↦ W t ω) N.N P ∧
        IsItoLevyProcess 𝓕 P W N.N ν (fun _ ↦ b) (fun _ ↦ σ) (fun p ↦ g p.2) X ∧
        ∀ᵐ ω ∂P, ∀ t, X t ω
          = x₀ + b * t + σ * W t ω + ∫ z in Ioc (0 : ℝ) t ×ˢ univ, g z.2 ∂N.N ω := by
  obtain ⟨Ω, mΩ, P, hP, 𝓕, W, N, h𝓕, hW, hWc, hWN, hN, hNj⟩ :=
    exists_brownian_poissonRandomMeasure ν
  have hγ : Measurable[𝓕.predictable.prod inferInstance] fun p : (ℝ≥0 × Ω) × E ↦ g p.2 :=
    hg.comp measurable_snd
  have h1 (ω : Ω) : IsMarkIntegrable (fun _ ↦ referenceIntensity ν)
      (fun p : (ℝ≥0 × Ω) × E ↦ min |g p.2| 1) ω := fun t ↦ by
    rw [IntegrableOn, referenceIntensity_restrict_Ioc_prod, Measure.restrict_univ]
    exact hgi.comp_snd _
  obtain ⟨X, hX, h0⟩ := exists_isItoLevyProcess hW hWc hN hNj (b := fun _ ↦ b) (σ := fun _ ↦ σ)
    stronglyMeasurable_const (isLocallyBounded_of_bounded (c := |b|) fun _ ↦ le_rfl)
    stronglyMeasurable_const (isLocallyBounded_of_bounded (c := |σ|) fun _ ↦ le_rfl) hγ
    (hN.ae_isMarkIntegrable_of_min hNj hγ (ae_of_all _ h1)) (X₀ := fun _ ↦ x₀)
    stronglyMeasurable_const
  refine ⟨Ω, mΩ, P, hP, 𝓕, W, N, X, h𝓕, hWN, hX, ?_⟩
  have hσ : (fun _ ↦ σ : ℝ≥0 × Ω → ℝ) = 1 + (σ - 1) • 1 := by
    ext
    simp
  have h1b : IsLocallyBounded 𝓕 P 1 := isLocallyBounded_of_bounded (c := 1) fun _ ↦ by simp
  filter_upwards [hX.eq_add, h0, hX.isIntegralOperator.one_ae_eq,
    hX.isIntegralOperator.add_smul (σ - 1) 1 1 stronglyMeasurable_const h1b stronglyMeasurable_const
      h1b, hW.eval_zero_ae_eq_zero] with ω h2 h3 h4 h5 h6 t
  rw [h2 t, h3, hσ, h5 t, h4 t, h6, setIntegral_const, measureReal_def, timeMeasure_Ioc]
  simp [markIntegral, markPoint, mul_comm b]
  ring

end MathFinLib
