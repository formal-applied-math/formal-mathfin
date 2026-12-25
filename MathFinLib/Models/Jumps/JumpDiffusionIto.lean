/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.Jumps.JumpDiffusionPrice
public import MathFinLib.Probability.Jumps.ItoLevyGenerator
public import MathFinLib.Probability.Jumps.MarkedPointMeasure

/-!
# The Itô–Lévy formula for jump-diffusions with random coefficients

Let a Brownian motion `W`, a Poisson process `N` of rate `Λ` and jump sizes `J_0, J_1, …` of law `ν`
be the drivers of a jump-diffusion for a filtration (`JumpDiffusionDrivers`), and let
`X_t = X_0 + ∫₀ᵗ b ds + ∫₀ᵗ σ dW + ∑_{i < N_t} J_i`
with predictable locally bounded `b` and `σ`, for example adapted continuous ones. For `f` of class
`C²`, almost surely for all `t`,
`f (X_t) = f (X_0) + ∫₀ᵗ (b f' (X_s) + ½ σ² f'' (X_s)) ds + ∫₀ᵗ f' (X_{s-}) σ dW`
`+ ∑_{0 < s ≤ t} [f (X_s) - f (X_{s-})]`.
The sum has one term for each event of `N`. The process
`f (X_t) - f (X_0) - ∫₀ᵗ (b f' + ½ σ² f'' + Λ ∫ [f (X_s + y) - f (X_s)] ν(dy)) ds`
agrees, for all `t` almost surely, with a local martingale if `∫ |f (x + y) - f x| ν(dy)` is
locally bounded in `x`, and is a martingale if `σ`, `f'` and this integral are bounded. The
integral is bounded if `f` is bounded, or if `f'` is bounded and the jump sizes have a first moment
(`exists_lintegral_enorm_sub_le`).

The proof puts the jumps in the general form of `IsItoLevyProcess`: the random measure with the
points `(S_{i+1}, J_i)`, where `S_{i+1}` is the time of the event number `i + 1`, is a measure of
jumps with the intensity `Λ dt ⊗ ν`. The size of the jump may then be any predictable function
`γ (S_{i+1}, J_i)` of the time, the scenario and the mark.

## Main results

* `JumpDiffusionDrivers.hasJumpIntensity`, `JumpDiffusionDrivers.ae_isJumpMeasure`: the jumps of the
  drivers as a random measure with the intensity `Λ dt ⊗ ν`.
* `JumpDiffusionDrivers.isItoLevyProcess`, `JumpDiffusionDrivers.exists_isItoLevyProcess`:
  jump-diffusions with random coefficients are Itô–Lévy processes, and exist.
* `JumpDiffusionDrivers.ito_levy_formula_jumps`: the Itô–Lévy formula.
* `JumpDiffusionDrivers.exists_isLocalMartingale_generator`,
  `JumpDiffusionDrivers.martingale_generator`: the compensated form.

## References

* [D. Applebaum, *Lévy Processes and Stochastic Calculus*][Applebaum2009]
* [R. Cont and P. Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]
* [R. C. Merton, *Option pricing when underlying stock returns are discontinuous*][Merton1976]

## Tags

Itô–Lévy formula, jump-diffusion, compound Poisson process, generator, martingale problem,
MSC 60H05, MSC 60G51, MSC 91G20
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open MathFinLib.FilteredIto.CommonIto MathFinLib.ItoIntegralL2
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {Λ : ℝ≥0} {ν : Measure ℝ}
  {f : ℝ → ℝ}

/-- The generator with the intensity `Λ ν`, where `ν` is the law of the jump sizes. -/
theorem itoLevyGenerator_smul (b σ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    itoLevyGenerator (Λ • ν) b σ (fun y ↦ y) f x =
      b * deriv f x + 1 / 2 * σ ^ 2 * deriv (deriv f) x + Λ * ∫ y, (f (x + y) - f x) ∂ν := by
  rw [itoLevyGenerator, integral_smul_nnreal_measure]
  rfl

namespace JumpDiffusionDrivers

variable [IsProbabilityMeasure ν] {X : ℝ≥0 → Ω → ℝ} {b σ : ℝ≥0 × Ω → ℝ}

/-- **The jumps of the drivers have the intensity `Λ dt ⊗ ν`** for their filtration. -/
theorem hasJumpIntensity (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν) :
    HasJumpIntensity 𝓕 P (markedPointMeasure N J) (Λ • ν) := by
  refine hasJumpIntensity_markedPointMeasure h.poisson.mono h.poisson.rightCont
    (fun t ↦ (measurable_fst.comp measurable_snd).comp (h.adapted t)) (fun t i B hB ↦ ?_)
    (fun s t hst ↦ ?_) fun s t hst ↦ ?_
  · have h1 : {ω | i < N t ω} ∩ J i ⁻¹' B
        = jumpDiffusionPast W N J t ⁻¹' {p | i < p.2.1 ∧ p.2.2 i ∈ B} := by
      ext ω
      simp only [jumpDiffusionPast, mem_inter_iff, mem_ofPred_eq, mem_preimage]
      refine and_congr_right fun hi ↦ ?_
      rw [ite_eq_left hi]
    rw [h1]
    refine h.adapted t (MeasurableSet.inter (s₁ := {p : ℝ × ℕ × (ℕ → ℝ) | i < p.2.1})
      (s₂ := {p | p.2.2 i ∈ B}) ?_ ?_)
    · exact (measurable_fst.comp measurable_snd) (measurableSet_Ioi (a := i))
    · exact ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)) hB
  · refine indep_of_indep_of_le_left (h.indep s t hst) ?_
    exact (measurable_snd.comp (comap_measurable (jumpDiffusionPeriod W N J s t))).comap_le
  · exact HasLaw.comp ⟨measurable_snd.aemeasurable, by
      rw [jumpDiffusionMeasure, Measure.map_snd_prod]; simp⟩ (h.law s t hst)

omit [IsProbabilityMeasure ν] in
/-- The points of the drivers are almost surely a measure of jumps. -/
theorem ae_isJumpMeasure (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν) :
    ∀ᵐ ω ∂P, IsJumpMeasure (markedPointMeasure N J ω) :=
  have := h.isProbabilityMeasure
  h.poisson.ae_isJumpMeasure_markedPointMeasure J

omit [IsProbabilityMeasure ν] in
/-- Every predictable field is integrable against the jumps, because there are finitely many in
finite time. -/
theorem isMarkIntegrable (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν) {γ : (ℝ≥0 × Ω) × ℝ → ℝ}
    (hγ : Measurable[𝓕.predictable.prod inferInstance] γ) (ω : Ω) :
    IsMarkIntegrable (markedPointMeasure N J) γ ω := fun t ↦ by
  have h1 := integrableOn_markedPointMeasure (U := J) (h.poisson.mono ω) (h.poisson.rightCont ω)
    0 t (hγ.comp (measurable_markPoint 𝓕 ω))
  rwa [NNReal.coe_zero] at h1

/-- **Jump-diffusions with random coefficients are Itô–Lévy processes.** Let the drift `b` and the
volatility `σ` be predictable and locally bounded, and let the jump `γ ((s, ω), y)` be predictable
in `(s, ω)` and measurable in the mark `y`. Let `X` be adapted with càdlàg paths, and almost surely
`X_t = X_0 + ∫₀ᵗ b ds + ∫₀ᵗ σ dW + ∑_{i < N_t} γ (S_{i+1}, J_i)` for all `t`, where `S_{i+1}` is the
time of the event number `i + 1`. Then `X` is an Itô–Lévy process with the jumps `γ`, whose marks
have the intensity `Λ ν`. -/
theorem isItoLevyProcess_of_field (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν)
    (hb : StronglyMeasurable[𝓕.predictable] b) (hbb : IsLocallyBounded 𝓕 P b)
    (hσ : StronglyMeasurable[𝓕.predictable] σ) (hσb : IsLocallyBounded 𝓕 P σ)
    {γ : (ℝ≥0 × Ω) × ℝ → ℝ} (hγ : Measurable[𝓕.predictable.prod inferInstance] γ)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hXe : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + ∫ s in Ioc 0 t, b (s, ω) ∂timeMeasure
      + stochInt 𝓕 P W σ t ω
      + ∑ i ∈ Finset.range (N t ω), γ (((countArrivalTime N (i + 1) ω).toNNReal, ω), J i ω)) :
    IsItoLevyProcess 𝓕 P W (markedPointMeasure N J) (Λ • ν) b σ γ X where
  brownian := h.brownian
  continuous := h.continuous
  predictable_drift := hb
  isLocallyBounded_drift := hbb
  predictable_volatility := hσ
  isLocallyBounded_volatility := hσb
  hasJumpIntensity := h.hasJumpIntensity
  isJumpMeasure := h.ae_isJumpMeasure
  measurable_jump := hγ
  isMarkIntegrable_jump := ae_of_all _ (h.isMarkIntegrable hγ)
  adapted := hX
  cadlag := hXc
  eq_add := hXe.mono fun ω h1 t ↦ by
    rw [h1 t, markIntegral_markedPointMeasure (h.poisson.mono ω) (h.poisson.rightCont ω)
      (h.poisson.zero ω) (hγ.comp (measurable_markPoint 𝓕 ω))]

/-- **Jump-diffusions with random coefficients**, the case in which the jumps are the marks: an
adapted càdlàg process with `X_t = X_0 + ∫₀ᵗ b ds + ∫₀ᵗ σ dW + ∑_{i < N_t} J_i` for all `t` almost
surely, for predictable locally bounded `b` and `σ`, is an Itô–Lévy process. -/
theorem isItoLevyProcess (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν)
    (hb : StronglyMeasurable[𝓕.predictable] b) (hbb : IsLocallyBounded 𝓕 P b)
    (hσ : StronglyMeasurable[𝓕.predictable] σ) (hσb : IsLocallyBounded 𝓕 P σ)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hXe : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + ∫ s in Ioc 0 t, b (s, ω) ∂timeMeasure
      + stochInt 𝓕 P W σ t ω + compoundSum (N t) J ω) :
    IsItoLevyProcess 𝓕 P W (markedPointMeasure N J) (Λ • ν) b σ (fun p ↦ p.2) X :=
  h.isItoLevyProcess_of_field hb hbb hσ hσb measurable_snd hX hXc hXe

/-- **Existence.** For predictable locally bounded `b` and `σ` and an initial value which is known
at time `0` there is a jump-diffusion with these coefficients: an adapted process with càdlàg paths
and `X_t = X₀ + ∫₀ᵗ b ds + ∫₀ᵗ σ dW + ∑_{i < N_t} J_i` for all `t`, almost surely. -/
theorem exists_isItoLevyProcess [𝓕.IsComplete P] (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν)
    (hb : StronglyMeasurable[𝓕.predictable] b) (hbb : IsLocallyBounded 𝓕 P b)
    (hσ : StronglyMeasurable[𝓕.predictable] σ) (hσb : IsLocallyBounded 𝓕 P σ) {X₀ : Ω → ℝ}
    (hX₀ : StronglyMeasurable[𝓕 0] X₀) :
    ∃ X, IsItoLevyProcess 𝓕 P W (markedPointMeasure N J) (Λ • ν) b σ (fun p ↦ p.2) X ∧
      X 0 =ᵐ[P] X₀ ∧ ∀ᵐ ω ∂P, ∀ t, X t ω = X₀ ω + ∫ s in Ioc 0 t, b (s, ω) ∂timeMeasure
        + stochInt 𝓕 P W σ t ω + compoundSum (N t) J ω := by
  have := h.isProbabilityMeasure
  obtain ⟨X, hX, h0⟩ := MathFinLib.exists_isItoLevyProcess h.brownian h.continuous
    h.hasJumpIntensity h.ae_isJumpMeasure hb hbb hσ hσb (γ := fun p ↦ p.2) measurable_snd
    (ae_of_all _ fun ω ↦ h.isMarkIntegrable measurable_snd ω) hX₀
  refine ⟨X, hX, h0, ?_⟩
  filter_upwards [hX.eq_add, h0] with ω h1 h2 t
  rw [h1 t, h2, markIntegral_markedPointMeasure (h.poisson.mono ω) (h.poisson.rightCont ω)
    (h.poisson.zero ω) (measurable_snd.comp (measurable_markPoint 𝓕 ω))]
  rfl

section Formula

variable [𝓕.IsComplete P]

/-- **The Itô–Lévy formula for a jump-diffusion.** Let the filtration of the drivers be complete.
Let `b` and `σ` be predictable and locally bounded, for example adapted with continuous paths
(`StronglyAdapted.isStronglyPredictable_of_leftContinuous`, `isLocallyBounded_of_continuous`), and
let the adapted càdlàg process `X` satisfy
`X_t = X_0 + ∫₀ᵗ b ds + ∫₀ᵗ σ dW + ∑_{i < N_t} J_i` for all `t`, almost surely. Let `f` be twice
continuously differentiable. Then almost surely, for all `t` at once,
`f (X_t) = f (X_0) + ∫₀ᵗ (b f' (X_s) + ½ σ² f'' (X_s)) ds + ∫₀ᵗ f' (X_{s-}) σ dW`
`+ ∑_{0 < s ≤ t} [f (X_s) - f (X_{s-})]`.
The time integral exists, and the sum over the jumps is the finite sum over the events `i < N_t` of
`f (X_{S-} + J_i) - f (X_{S-})` at the time `S = S_{i+1}` of the event. -/
theorem ito_levy_formula_jumps (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν)
    (hb : StronglyMeasurable[𝓕.predictable] b) (hbb : IsLocallyBounded 𝓕 P b)
    (hσ : StronglyMeasurable[𝓕.predictable] σ) (hσb : IsLocallyBounded 𝓕 P σ)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hXe : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + ∫ s in Ioc 0 t, b (s, ω) ∂timeMeasure
      + stochInt 𝓕 P W σ t ω + compoundSum (N t) J ω)
    (hf : ContDiff ℝ 2 f) : ∀ᵐ ω ∂P, ∀ t,
      IntegrableOn (fun s ↦ b (s, ω) * deriv f (X s ω)
        + 1 / 2 * σ (s, ω) ^ 2 * deriv (deriv f) (X s ω)) (Ioc 0 t) timeMeasure ∧
      HasSum (fun s : Ioc 0 t ↦ f (X s ω) - f (leftProcess X (s, ω)))
        (∑ i ∈ Finset.range (N t ω),
          (f (leftProcess X ((countArrivalTime N (i + 1) ω).toNNReal, ω) + J i ω)
            - f (leftProcess X ((countArrivalTime N (i + 1) ω).toNNReal, ω)))) ∧
      f (X t ω) = f (X 0 ω)
        + ∫ s in Ioc 0 t, (b (s, ω) * deriv f (X s ω)
          + 1 / 2 * σ (s, ω) ^ 2 * deriv (deriv f) (X s ω)) ∂timeMeasure
        + stochInt 𝓕 P W (fun z ↦ deriv f (leftProcess X z) * σ z) t ω
        + ∑' s : Ioc 0 t, (f (X s ω) - f (leftProcess X (s, ω))) := by
  have := h.isProbabilityMeasure
  have hX' := h.isItoLevyProcess hb hbb hσ hσb hX hXc hXe
  have hφ : Measurable (uncurry fun _ : ℝ≥0 ↦ f) := hf.continuous.measurable.comp measurable_snd
  filter_upwards [hX'.ito_levy_formula_jumps isOpen_univ hf.contDiffOn
    (ae_of_all _ fun _ _ ↦ ⟨trivial, trivial⟩), hX'.jump_ae_eq, h.ae_isJumpMeasure]
    with ω h1 h2 h3 t
  refine ⟨(h1 t).1, ?_, (h1 t).2.2⟩
  have hm := (measurable_jumpField hφ hX hXc hX'.measurable_jump).comp (measurable_markPoint 𝓕 ω)
  have h4 := h3.integrableOn_jumpField_iff_and_hasSum (φ := fun _ ↦ f)
    (fun _ ↦ hf.continuous.measurable) hm (hX'.measurable_jump.comp (measurable_markPoint 𝓕 ω)) h2 t
  have h5 := h4.2 (h4.1.2 (h1 t).2.1)
  rwa [markIntegral_markedPointMeasure (h.poisson.mono ω) (h.poisson.rightCont ω)
    (h.poisson.zero ω) hm] at h5

/-- **The compensated form, local martingale.** Under the hypotheses of
`JumpDiffusionDrivers.ito_levy_formula_jumps` let `∫ |f (x + y) - f x| ν(dy)` be bounded for `x`
in each bounded interval. Then
`f (X_t) - f (X_0) - ∫₀ᵗ (b f' (X_s) + ½ σ² f'' (X_s) + Λ ∫ [f (X_s + y) - f (X_s)] ν(dy)) ds`
agrees, for all `t` almost surely, with a local martingale which is adapted and has càdlàg paths in
every scenario. -/
theorem exists_isLocalMartingale_generator (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν)
    (hb : StronglyMeasurable[𝓕.predictable] b) (hbb : IsLocallyBounded 𝓕 P b)
    (hσ : StronglyMeasurable[𝓕.predictable] σ) (hσb : IsLocallyBounded 𝓕 P σ)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hXe : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + ∫ s in Ioc 0 t, b (s, ω) ∂timeMeasure
      + stochInt 𝓕 P W σ t ω + compoundSum (N t) J ω)
    (hf : ContDiff ℝ 2 f)
    (hfν : ∀ K : ℝ, ∃ c : ℝ≥0, ∀ x, |x| ≤ K → ∫⁻ y, ‖f (x + y) - f x‖ₑ ∂ν ≤ c) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M 𝓕 P ∧ StronglyAdapted 𝓕 M ∧ (∀ ω, IsCadlag (M · ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, f (X t ω) - f (X 0 ω) - ∫ s in Ioc 0 t, (b (s, ω) * deriv f (X s ω)
        + 1 / 2 * σ (s, ω) ^ 2 * deriv (deriv f) (X s ω)
        + Λ * ∫ y, (f (X s ω + y) - f (X s ω)) ∂ν) ∂timeMeasure = M t ω := by
  have := h.isProbabilityMeasure
  have hX' := h.isItoLevyProcess hb hbb hσ hσb hX hXc hXe
  have h1 := hX'.exists_isLocalMartingale isOpen_univ hf.continuous.measurable hf.contDiffOn
    (ae_of_all _ fun _ _ ↦ ⟨trivial, trivial⟩) ?_
  · simpa only [itoLevyGenerator_smul] using h1
  filter_upwards [(isLocallyBounded_leftProcess (P := P) hX hXc).ae_isPathBounded] with ω hω t
  obtain ⟨K, hK⟩ := hω t
  obtain ⟨c, hc⟩ := hfν K
  refine ne_top_of_le_ne_top (b := ∫⁻ _ in Ioc 0 t, (Λ * c : ℝ≥0) ∂timeMeasure) ?_
    (lintegral_mono_ae ?_)
  · rw [setLIntegral_const, timeMeasure_Ioc]
    finiteness
  · filter_upwards [ae_restrict_of_ae (ae_leftProcess_eq (hXc ω)),
      ae_restrict_mem measurableSet_Ioc] with s hs hst
    rw [lintegral_smul_measure, ENNReal.coe_mul]
    exact mul_le_mul_right (hc _ (hs ▸ hK s hst)) _

/-- **The compensated form, martingale.** Under the hypotheses of
`JumpDiffusionDrivers.ito_levy_formula_jumps` let `σ` and `f'` be bounded, and let
`∫ |f (x + y) - f x| ν(dy)` be bounded in `x`, for example because `f` is bounded, or because the
jump sizes have a first moment (`exists_lintegral_enorm_sub_le`). Then
`f (X_t) - f (X_0) - ∫₀ᵗ (b f' (X_s) + ½ σ² f'' (X_s) + Λ ∫ [f (X_s + y) - f (X_s)] ν(dy)) ds`
is a martingale. The drift need not be bounded. -/
theorem martingale_generator (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν)
    (hb : StronglyMeasurable[𝓕.predictable] b) (hbb : IsLocallyBounded 𝓕 P b)
    (hσ : StronglyMeasurable[𝓕.predictable] σ) (hσb : ∃ c, ∀ z, |σ z| ≤ c)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hXe : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + ∫ s in Ioc 0 t, b (s, ω) ∂timeMeasure
      + stochInt 𝓕 P W σ t ω + compoundSum (N t) J ω)
    (hf : ContDiff ℝ 2 f) (hf' : ∃ c, ∀ x, |deriv f x| ≤ c)
    (hfν : ∃ c : ℝ≥0, ∀ x, ∫⁻ y, ‖f (x + y) - f x‖ₑ ∂ν ≤ c) :
    Martingale (fun t ω ↦ f (X t ω) - f (X 0 ω) - ∫ s in Ioc 0 t, (b (s, ω) * deriv f (X s ω)
      + 1 / 2 * σ (s, ω) ^ 2 * deriv (deriv f) (X s ω)
      + Λ * ∫ y, (f (X s ω + y) - f (X s ω)) ∂ν) ∂timeMeasure) 𝓕 P := by
  have := h.isProbabilityMeasure
  obtain ⟨cσ, hcσ⟩ := hσb
  obtain ⟨c, hc⟩ := hfν
  have hX' := h.isItoLevyProcess hb hbb hσ (isLocallyBounded_of_bounded hcσ) hX hXc hXe
  have h1 := hX'.martingale_of_bounded isOpen_univ hf.continuous.measurable hf.contDiffOn
    (ae_of_all _ fun _ _ ↦ ⟨trivial, trivial⟩) ⟨cσ, hcσ⟩ (hf'.imp fun c h x _ ↦ h x)
    ⟨Λ * c, ae_of_all _ fun ω s ↦ ?_⟩
  · simpa only [itoLevyGenerator_smul] using h1
  · rw [lintegral_smul_measure, ENNReal.coe_mul]
    exact mul_le_mul_right (hc _) _

end Formula

end JumpDiffusionDrivers

end MathFinLib
