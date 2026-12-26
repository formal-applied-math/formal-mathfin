/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# A hedge built with the wrong volatility

The price is `σ₁ W` and the trader hedges with the model `σ₂ W`, where `W` is a Brownian motion.
How far off is the hedging error of a claim on the path up to `T`?

The library supplies the adapted Wasserstein distance of two continuous semimartingale laws and the
bound `16 (L + k) d(P, Q)` for the difference of the hedging errors of an `L`-Lipschitz claim with
holdings bounded by `k`. Here the law `P_σ` of `t ↦ σ W_t` is a semimartingale law
(`isSemimartingaleLaw_volLaw`), the coupling of `σ₁ W` and `σ₂ W` through the same `W` is
bicausal, and so `d(P_σ₁, P_σ₂) ≤ |σ₁ - σ₂| √T` (`semimartingaleDist_volLaw_le`). Hence the
hedging errors differ by at most `16 (L + k) |σ₁ - σ₂| √T`.

Only the upper bound of the distance is proved; the source also shows that it is attained. The
bound is for volatilities which are not zero.

## Main results

* `isSemimartingaleLaw_volLaw`: `P_σ` is a semimartingale law.
* `semimartingaleDist_volLaw_le`: the distance is at most `|σ₁ - σ₂| √T`.
* `abs_hedgingError_volLaw_sub_le`: the bound for the hedging errors.

## References

* [J. Backhoff-Veraguas, D. Bartl, M. Beiglböck and M. Eder, *Adapted Wasserstein distances and
  stability in mathematical finance*][BackhoffBartlBeiglbockEder2020], Proposition 3.3.

## Tags

model risk, volatility, hedging, adapted Wasserstein distance, JEL G13, MSC 91G20, MSC 49Q22
-/

@[expose] public section

namespace MathFinLib.Examples.VolatilityMisspecification

open MeasureTheory ProbabilityTheory MathFinLib.BlackScholes.AmericanPut.Stopping
open scoped NNReal ENNReal

variable {T : ℝ≥0}

/-- The path `t ↦ σ W_t` up to the horizon. -/
noncomputable def volPath (σ : ℝ) (T : ℝ≥0) (ω : ℝ≥0 → ℝ) : HorizonPath T :=
  ⟨fun s ↦ σ * brownian s.1 ω,
    continuous_const.mul ((continuous_brownian ω).comp continuous_subtype_val)⟩

/-- The path map is measurable. -/
theorem measurable_volPath (σ : ℝ) : Measurable (volPath σ T) :=
  ContinuousMap.measurable_iff_eval.2 fun s ↦ (measurable_brownian s.1).const_mul σ

/-- The law `P_σ` of `t ↦ σ W_t`, `t ≤ T`. -/
noncomputable def volLaw (σ : ℝ) (T : ℝ≥0) : ProbabilityMeasure (HorizonPath T) :=
  ⟨gaussianLimit.map (volPath σ T),
    inferInstance⟩

/-- The past of the path is known to the Brownian motion. -/
theorem comap_volPath_le (σ : ℝ) (t : ℝ≥0) :
    (horizonPathFiltration T t).comap (volPath σ T) ≤ brownianFiltration t := by
  change (MeasurableSpace.comap (stopPath t) _).comap (volPath σ T) ≤ _
  rw [MeasurableSpace.comap_comp]
  refine Measurable.comap_le ?_
  refine (@ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _ (brownianFiltration t) _).2
    fun s ↦ ?_
  refine Measurable.const_mul ?_ σ
  exact ((brownian_filtered.stronglyAdapted _).mono
    (brownianFiltration.mono (min_le_right s.1 t))).measurable

/-- The Brownian motion started at `0`, a Brownian motion of the usual filtration. -/
private theorem filtered_brownian_sub_zero :
    @IsFilteredPreBrownian (ℝ≥0 → ℝ) (completedMeasurableSpace gaussianLimit)
      (fun t ω ↦ brownian t ω - brownian 0 ω) brownianUsualFiltration
      (completedMeasure gaussianLimit) := by
  have hW : @IsFilteredPreBrownian (ℝ≥0 → ℝ) (completedMeasurableSpace gaussianLimit) brownian
      brownianUsualFiltration (completedMeasure gaussianLimit) :=
    brownian_filtered.completion.nullAugmentation_rightCont continuous_brownian
  refine hW.congr (fun t ↦ (hW.stronglyAdapted t).sub
    ((hW.stronglyAdapted 0).mono (brownianUsualFiltration.mono zero_le))) fun t ↦ ?_
  filter_upwards [hW.eval_zero_ae_eq_zero] with ω h
  simp [h]

/-- A process on another space whose composition with `p` is a martingale of the Brownian motion is
a local martingale in the usual filtration under the image law. -/
private theorem isLocalMartingale_of_comp {Z : Type*} {mZ : MeasurableSpace Z}
    {𝓕 : Filtration ℝ≥0 mZ} {p : (ℝ≥0 → ℝ) → Z} (hp : Measurable p)
    (hpa : ∀ t, (𝓕 t).comap p ≤ brownianFiltration.rightCont t) {Y : ℝ≥0 → Z → ℝ}
    (hY : StronglyAdapted (usualFiltration 𝓕 (gaussianLimit.map p)) Y)
    (hc : ∀ z, Continuous fun t ↦ Y t z)
    (h : Martingale (fun t ω ↦ Y t (p ω)) brownianUsualFiltration
      (completedMeasure gaussianLimit)) :
    IsLocalMartingale Y (usualFiltration 𝓕 (gaussianLimit.map p))
      (completedMeasure (gaussianLimit.map p)) := by
  have hmp := measurePreserving_completion (hp.measurePreserving gaussianLimit)
  have hle (s : ℝ≥0) : (usualFiltration 𝓕 (gaussianLimit.map p) s).comap p
      ≤ brownianUsualFiltration s := by
    have := comap_usualFiltration_le (hp.measurePreserving gaussianLimit) hpa s
    rwa [usualFiltration_rightCont] at this
  have hi (t : ℝ≥0) : Integrable (Y t) (completedMeasure (gaussianLimit.map p)) := by
    have hm := (hY t).mono ((usualFiltration 𝓕 _).le t)
    let : MeasurableSpace Z := completedMeasurableSpace (gaussianLimit.map p)
    let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
    exact (hmp.integrable_comp hm.aestronglyMeasurable).1 (h.integrable t)
  refine Locally.of_prop ⟨⟨hY, fun s t hst ↦ ?_⟩, fun z ↦ (hc z).isCadlag⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((usualFiltration 𝓕 _).le s) (hi t)
    (fun _ _ _ ↦ (hi s).integrableOn) (fun S hS _ ↦ ?_) (hY s).aestronglyMeasurable).symm
  have e (u : ℝ≥0) : ∫ z in S, Y u z ∂completedMeasure (gaussianLimit.map p)
      = ∫ ω in p ⁻¹' S, Y u (p ω) ∂completedMeasure gaussianLimit := by
    have hm := (hY u).mono ((usualFiltration 𝓕 _).le u)
    have hS' := (usualFiltration 𝓕 _).le s _ hS
    let : MeasurableSpace Z := completedMeasurableSpace (gaussianLimit.map p)
    let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
    conv_lhs => rw [← hmp.map_eq]
    exact setIntegral_map hS' (hmp.map_eq.symm ▸ hm.aestronglyMeasurable)
      hmp.measurable.aemeasurable
  rw [e, e]
  exact h.setIntegral_eq hst (hle s _ ⟨S, hS, rfl⟩)

/-- The path started at `0`. -/
def centred (T : ℝ≥0) (t : ℝ≥0) (x : HorizonPath T) : ℝ :=
  horizonProcess T t x - horizonProcess T 0 x

/-- The path started at `0` is continuous in time. -/
theorem continuous_centred (x : HorizonPath T) : Continuous fun t ↦ centred T t x :=
  (x.continuous.comp (Continuous.subtype_mk (continuous_id.min continuous_const) _)).sub
    continuous_const

/-- The path started at `0` is adapted to the usual filtration. -/
theorem stronglyAdapted_centred (μ : Measure (HorizonPath T)) :
    StronglyAdapted (usualFiltration (horizonPathFiltration T) μ) (centred T) := fun t ↦
  ((stronglyAdapted_horizonProcess t).mono (le_usualFiltration _ _ t)).sub
    ((stronglyAdapted_horizonProcess 0).mono ((le_usualFiltration _ _ 0).trans
      ((usualFiltration _ _).mono zero_le)))

theorem centred_volPath (σ : ℝ) (t : ℝ≥0) (ω : ℝ≥0 → ℝ) :
    centred T t (volPath σ T ω) = σ * (brownian (min t T) ω - brownian 0 ω) := by
  simp [centred, horizonProcess, volPath, mul_sub]

/-- The decomposition `x = x₀ + (x - x₀) + 0` of the path under `P_σ`. -/
theorem isSemimartingaleDecomposition_volLaw (σ : ℝ) :
    IsSemimartingaleDecomposition (lawFiltration (volLaw σ T))
      (completedMeasure (volLaw σ T).toMeasure) (horizonProcess T) (centred T) 0 := by
  refine
    { localMartingale := ?_
      adapted := stronglyAdapted_centred _
      continuous := continuous_centred
      zero := fun x ↦ sub_self _
      finiteVariation :=
        { adapted := fun _ ↦ stronglyMeasurable_const
          continuous := fun _ ↦ continuous_const
          zero := fun _ ↦ rfl
          boundedVariation := fun _ ↦ (monotone_const.monotoneOn _).locallyBoundedVariationOn }
      eq_add := fun t x ↦ by simp [centred] }
  refine isLocalMartingale_of_comp (measurable_volPath σ) (fun t ↦ (comap_volPath_le σ t).trans
    (brownianFiltration.le_rightCont t)) (stronglyAdapted_centred _) continuous_centred ?_
  simp only [centred_volPath]
  have := filtered_brownian_sub_zero
  exact (martingale_min_of_martingale (IsPreBrownianReal.isMartingale
    (fun t ω ↦ brownian t ω - brownian 0 ω) brownianUsualFiltration
    (completedMeasure gaussianLimit)) T).smul σ

/-- A process whose composition with `p` is `c (W_{t∧T} - W_0)` has bracket `c² (t∧T)` in the
usual filtration under the image law. -/
private theorem isLocalBracket_of_comp {Z : Type*} {mZ : MeasurableSpace Z}
    {𝓕 : Filtration ℝ≥0 mZ} {p : (ℝ≥0 → ℝ) → Z} (hp : Measurable p)
    (hpa : ∀ t, (𝓕 t).comap p ≤ brownianFiltration.rightCont t) {X : ℝ≥0 → Z → ℝ}
    (hX : StronglyAdapted (usualFiltration 𝓕 (gaussianLimit.map p)) X)
    (hXc : ∀ z, Continuous fun t ↦ X t z) (c : ℝ)
    (he : ∀ t ω, X t (p ω) = c * (brownian (min t T) ω - brownian 0 ω)) :
    IsLocalBracket (usualFiltration 𝓕 (gaussianLimit.map p))
      (completedMeasure (gaussianLimit.map p)) X
      fun t _ ↦ c ^ 2 * ((min t T : ℝ≥0) : ℝ) := by
  have hD : Continuous fun t : ℝ≥0 ↦ c ^ 2 * ((min t T : ℝ≥0) : ℝ) :=
    continuous_const.mul (NNReal.continuous_coe.comp (continuous_id.min continuous_const))
  refine
    { adapted := fun _ ↦ stronglyMeasurable_const
      continuous := fun _ ↦ hD
      zero := fun _ ↦ by simp
      mono := fun _ _ _ h ↦ mul_le_mul_of_nonneg_left
        (NNReal.coe_le_coe.2 (min_le_min_right T h)) (sq_nonneg c)
      localMartingale := ?_ }
  refine isLocalMartingale_of_comp hp hpa (fun t ↦ ((hX t).pow 2).sub stronglyMeasurable_const)
    (fun z ↦ ((hXc z).pow 2).sub hD) ?_
  have := filtered_brownian_sub_zero
  have e : (fun t ω ↦ X t (p ω) ^ 2 - c ^ 2 * ((min t T : ℝ≥0) : ℝ))
      = c ^ 2 • fun t ω ↦
        (brownian (min t T) ω - brownian 0 ω) ^ 2 - ((min t T : ℝ≥0) : ℝ) := by
    funext t ω
    simp only [he, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact (martingale_min_of_martingale (isBracket_brownian this).martingale T).smul (c ^ 2)

/-- The path starts at `0` under `P_σ`. -/
theorem ae_horizonProcess_zero (σ : ℝ) :
    ∀ᵐ x ∂(volLaw σ T).toMeasure, horizonProcess T 0 x = 0 := by
  have hm : Measurable (horizonProcess T 0) := (ContinuousMap.measurable_eval _)
  refine (ae_map_iff (measurable_volPath σ).aemeasurable
    (measurableSet_eq_fun hm measurable_const)).2 ?_
  filter_upwards [brownian_filtered.eval_zero_ae_eq_zero] with ω h
  simp [horizonProcess, volPath, h]

/-- **`P_σ` is a semimartingale law.** -/
theorem isSemimartingaleLaw_volLaw (σ : ℝ) : IsSemimartingaleLaw (volLaw σ T) := by
  have hD := isLocalBracket_of_comp (T := T) (measurable_volPath σ)
    (fun t ↦ (comap_volPath_le σ t).trans (brownianFiltration.le_rightCont t))
    (stronglyAdapted_centred _) continuous_centred σ (centred_volPath σ)
  refine ⟨_, _, _, isSemimartingaleDecomposition_volLaw σ, hD, ?_⟩
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (σ ^ 2 * T) ^ (1 / 2 : ℝ)) (by simp)
    (le_of_eq ?_)
  refine (lintegral_congr_ae ((ae_horizonProcess_zero σ).mono fun x hx ↦ ?_)).trans
    (lintegral_const _ |>.trans (by rw [measure_univ, mul_one]))
  simp [hx, eVariationOn.constant_on]

/-- The past of the path just after `t` is known to the Brownian motion just after `t`. -/
theorem comap_volPath_rightCont_le (σ : ℝ) (t : ℝ≥0) :
    ((horizonPathFiltration T).rightCont t).comap (volPath σ T)
      ≤ brownianFiltration.rightCont t := by
  rw [Filtration.rightCont_eq_of_not_isMax _ (not_isMax t),
    Filtration.rightCont_eq_of_not_isMax _ (not_isMax t)]
  exact le_iInf₂ fun j hj ↦
    (MeasurableSpace.comap_mono (iInf₂_le j hj)).trans (comap_volPath_le σ j)

/-- Scaling the path does not look into the future. -/
theorem measurable_smul_rightCont (c : ℝ) (t : ℝ≥0) :
    Measurable[(horizonPathFiltration T).rightCont t, (horizonPathFiltration T).rightCont t]
      fun x : HorizonPath T ↦ c • x := by
  have h (s : ℝ≥0) : Measurable[horizonPathFiltration T s, horizonPathFiltration T s]
      fun x : HorizonPath T ↦ c • x := by
    refine measurable_iff_comap_le.2 ?_
    change (MeasurableSpace.comap (stopPath s) _).comap _ ≤ MeasurableSpace.comap (stopPath s) _
    rw [MeasurableSpace.comap_comp]
    exact (((continuous_const_smul c).measurable).comp (comap_measurable (stopPath s))).comap_le
  refine measurable_iff_comap_le.2 ?_
  rw [Filtration.rightCont_eq_of_not_isMax _ (not_isMax t)]
  exact le_iInf₂ fun j hj ↦
    (MeasurableSpace.comap_mono (iInf₂_le j hj)).trans (measurable_iff_comap_le.1 (h j))

/-- The coupling of `σ₁ W` and `σ₂ W` through the same `W`. -/
noncomputable def volCoupling (σ₁ σ₂ : ℝ) (T : ℝ≥0) : ProbabilityMeasure (HorizonPair T) :=
  ⟨gaussianLimit.map fun ω ↦ (volPath σ₁ T ω, volPath σ₂ T ω), inferInstance⟩

/-- In the coupling, the second path does not look into the future of the first. -/
theorem isPathCausal_volCoupling {σ₁ : ℝ} (h₁ : σ₁ ≠ 0) (σ₂ : ℝ) :
    IsPathCausal (volCoupling σ₁ σ₂ T).toMeasure := by
  have hr : Measurable fun x : HorizonPath T ↦ (σ₂ / σ₁) • x :=
    (continuous_const_smul _).measurable
  have e : (volCoupling σ₁ σ₂ T).toMeasure
      = (volLaw σ₁ T).toMeasure.map fun x ↦ (x, (σ₂ / σ₁) • x) := by
    refine Eq.trans ?_ (Measure.map_map (measurable_id.prodMk hr) (measurable_volPath σ₁)).symm
    refine congrArg (gaussianLimit.map ·) (funext fun ω ↦ Prod.ext rfl ?_)
    refine ContinuousMap.ext fun s ↦ ?_
    change σ₂ * brownian s.1 ω = σ₂ / σ₁ * (σ₁ * brownian s.1 ω)
    field_simp
  unfold IsPathCausal
  convert isCausalCoupling_map_graph (volLaw σ₁ T).toMeasure hr
    (measurable_smul_rightCont (T := T) _) using 1

/-- The coupling through the same Brownian motion is bicausal. -/
theorem isBicausalPathCoupling_volCoupling {σ₁ σ₂ : ℝ} (h₁ : σ₁ ≠ 0) (h₂ : σ₂ ≠ 0) :
    IsBicausalPathCoupling (volLaw σ₁ T) (volLaw σ₂ T) (volCoupling σ₁ σ₂ T) := by
  have hswap : (volCoupling σ₁ σ₂ T).toMeasure.map Prod.swap
      = (volCoupling σ₂ σ₁ T).toMeasure :=
    Measure.map_map measurable_swap ((measurable_volPath σ₁).prodMk (measurable_volPath σ₂))
  refine ⟨?_, ?_, isPathCausal_volCoupling h₁ σ₂, ?_⟩
  · exact Measure.fst_map_prodMk (measurable_volPath σ₁) (measurable_volPath σ₂)
  · exact Measure.snd_map_prodMk (measurable_volPath σ₁) (measurable_volPath σ₂)
  · simpa only [hswap] using isPathCausal_volCoupling (T := T) h₂ σ₁

/-- **The distance of the two models** is at most `|σ₁ - σ₂| √T`. -/
theorem semimartingaleDist_volLaw_le {σ₁ σ₂ : ℝ} (h₁ : σ₁ ≠ 0) (h₂ : σ₂ ≠ 0) :
    semimartingaleDist (volLaw σ₁ T) (volLaw σ₂ T) ≤ ENNReal.ofReal (|σ₁ - σ₂| * √T) := by
  have h := isBicausalPathCoupling_volCoupling (T := T) h₁ h₂
  have hX := isSemimartingaleDecomposition_volLaw (T := T) σ₁
  have hY := isSemimartingaleDecomposition_volLaw (T := T) σ₂
  have hZ := h.isSemimartingaleDecomposition_sub hX hY
  have hp : Measurable fun ω ↦ (volPath σ₁ T ω, volPath σ₂ T ω) :=
    (measurable_volPath σ₁).prodMk (measurable_volPath σ₂)
  have hpa (t : ℝ≥0) : (pairFiltration T t).comap (fun ω ↦ (volPath σ₁ T ω, volPath σ₂ T ω))
      ≤ brownianFiltration.rightCont t := by
    change (MeasurableSpace.comap Prod.fst _ ⊔ MeasurableSpace.comap Prod.snd _).comap _ ≤ _
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    exact sup_le (comap_volPath_rightCont_le σ₁ t) (comap_volPath_rightCont_le σ₂ t)
  have hD := isLocalBracket_of_comp (T := T) hp hpa hZ.adapted hZ.continuous (σ₁ - σ₂)
    fun t ω ↦ by simp only [centred_volPath, sub_mul]
  refine (semimartingaleDist_le h hX hY hD).trans (le_of_eq ?_)
  have h0 : ∀ᵐ z ∂(volCoupling σ₁ σ₂ T).toMeasure,
      horizonProcess T 0 z.1 = 0 ∧ horizonProcess T 0 z.2 = 0 := by
    have h1 : ∀ᵐ x ∂(volCoupling σ₁ σ₂ T).toMeasure.fst, horizonProcess T 0 x = 0 :=
      h.fst_eq.symm ▸ ae_horizonProcess_zero σ₁
    have h2 : ∀ᵐ x ∂(volCoupling σ₁ σ₂ T).toMeasure.snd, horizonProcess T 0 x = 0 :=
      h.snd_eq.symm ▸ ae_horizonProcess_zero σ₂
    exact (ae_of_ae_map measurable_fst.aemeasurable h1).and
      (ae_of_ae_map measurable_snd.aemeasurable h2)
  refine (lintegral_congr_ae (g := fun _ ↦ ENNReal.ofReal (|σ₁ - σ₂| * √T))
    (h0.mono fun z hz ↦ ?_)).trans (by rw [lintegral_const, measure_univ, mul_one])
  have e : ENNReal.ofReal ((σ₁ - σ₂) ^ 2 * T) ^ (1 / 2 : ℝ)
      = ENNReal.ofReal (|σ₁ - σ₂| * √T) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  simp only [hz.1, hz.2, sub_self, eNorm_zero, zero_add, Pi.zero_apply, min_self]
  rw [e, eVariationOn.constant_on (by rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩; rfl), add_zero]

/-- **The hedging errors of the two models** differ by at most `16 (L + k) |σ₁ - σ₂| √T`, for a
claim `C` which is `L`-Lipschitz in the path, capital `m` and holdings bounded by `k`. -/
theorem abs_hedgingError_volLaw_sub_le {σ₁ σ₂ : ℝ} (h₁ : σ₁ ≠ 0) (h₂ : σ₂ ≠ 0)
    {C : HorizonPath T → ℝ} {L : ℝ≥0} (hC : LipschitzWith L C) (m : ℝ) (k : ℝ≥0) :
    |(pathHedgingError (volLaw σ₁ T) C m k).toReal
        - (pathHedgingError (volLaw σ₂ T) C m k).toReal|
      ≤ 16 * (L + k) * (|σ₁ - σ₂| * √T) := by
  refine (abs_pathHedgingError_sub_le (isSemimartingaleLaw_volLaw σ₁)
    (isSemimartingaleLaw_volLaw σ₂) hC m k).trans ?_
  rw [bdgConst_one]
  push_cast
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity)
    (semimartingaleDist_volLaw_le h₁ h₂)) (by positivity)

end MathFinLib.Examples.VolatilityMisspecification
