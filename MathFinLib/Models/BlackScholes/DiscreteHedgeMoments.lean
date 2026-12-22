/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.BlackScholesStockDelta
public import MathFinLib.Models.BlackScholes.PricingMeasureUnique
public import MathFinLib.Probability.Analysis.IndepFreezing

/-!
# Second moments of Black–Scholes delta increments

The square of the discounted stock, divided by its mean, is a Wald exponential.
Under the terminal law tilted by this exponential, the call delta before expiry is
the conditional probability of a Gaussian exercise event whose threshold decreases
with time. Its second moments then control the squared change in delta on each cell.

## Main definitions

* `deltaSecondMoment` is the tilted delta second moment before expiry, with the upper
  bound one at expiry.

## Main results

* `deltaSecondMoment_mono` gives monotonicity on the trading horizon.
* `integral_sq_deltaDifference_le` bounds the diffusion-weighted squared change in delta.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII],
  §5.2, §9.2

## Tags

delta hedging, geometric Brownian motion, expected shortfall, time discretisation,
Girsanov theorem, MSC 60H05, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathFinLib.ItoIntegralL2 (natFiltration stronglyAdapted_natFiltration)
open scoped NNReal ENNReal

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {B : ℝ≥0 → Ω → ℝ} {S₀ K r σ : ℝ} {s u T : ℝ≥0}

/-- The call delta at any fixed date is measurable for the Brownian past at that date. -/
theorem hedgeDelta_stronglyMeasurable (hBm : ∀ t, Measurable (B t)) (t : ℝ≥0) :
    StronglyMeasurable[natFiltration hBm t] (hedgeDelta K r σ S₀ T B t) := by
  have h := measurable_pathAssets_natFiltration hBm S₀ r σ () t
  unfold hedgeDelta bsd1
  exact (continuous_Phi.measurable.comp
    (((Real.measurable_log.comp (h.div_const K)).add_const _).div_const _)).stronglyMeasurable

private theorem integrable_delta_sq (hBm : ∀ t, Measurable (B t)) (R : Measure Ω)
    [IsFiniteMeasure R] (t : ℝ≥0) :
    Integrable (fun ω ↦ hedgeDelta K r σ S₀ T B t ω ^ 2) R := by
  have hm := (hedgeDelta_stronglyMeasurable (K := K) (r := r) (σ := σ) (S₀ := S₀)
    (T := T) hBm t).mono ((natFiltration hBm).le t)
  refine (integrable_const (1 : ℝ)).mono' (hm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (Phi_nonneg _) (Phi_le_one _)

private theorem condExp_brownian_upperTail {R : Measure Ω} [IsProbabilityMeasure R]
    {C : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hC : IsFilteredPreBrownian C 𝓕 R)
    (hs : s < T) (k : ℝ) :
    R[(C T ⁻¹' Ioi k).indicator (fun _ ↦ (1 : ℝ)) | 𝓕 s] =ᵐ[R]
      fun ω ↦ Phi ((C s ω - k) / Real.sqrt ((T : ℝ) - s)) := by
  let g : ℝ × ℝ → ℝ := {p | k < p.1 + p.2}.indicator (fun _ ↦ 1)
  have hg : Measurable g := measurable_const.indicator
    (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))
  have hY := MathFinLib.hasLaw_increment hC.toIsPreBrownianReal hs.le
  have heq : (C T ⁻¹' Ioi k).indicator (fun _ ↦ (1 : ℝ))
      = fun ω ↦ g (C s ω, C T ω - C s ω) := by
    funext ω
    simp [g, Set.indicator, add_sub_cancel]
  have hCT := ((hC.stronglyAdapted T).mono (𝓕.le T)).measurable
  have hi : Integrable ((C T ⁻¹' Ioi k).indicator (fun _ ↦ (1 : ℝ))) R :=
    (integrable_const 1).indicator (hCT measurableSet_Ioi)
  have h := condExp_comp_prodMk_of_indep (𝓕.le s) (hC.stronglyAdapted s).measurable
    hY.aemeasurable (hC.indep s T hs.le) hg.stronglyMeasurable (heq ▸ hi)
  rw [← heq, hY.map_eq] at h
  filter_upwards [h] with ω hw
  rw [hw]
  have hf : (fun y ↦ g (C s ω, y)) = (Ioi (k - C s ω)).indicator (fun _ ↦ 1) := by
    funext y
    simp [g, Set.indicator, sub_lt_iff_lt_add']
  rw [hf]
  change ∫ y, (Ioi (k - C s ω)).indicator (1 : ℝ → ℝ) y ∂(gaussianReal 0 (T - s)) = _
  rw [integral_indicator_one measurableSet_Ioi, measureReal_def,
    gaussianReal_Ioi_eq_ofReal_Phi (ne_of_gt (tsub_pos_of_lt hs)) 0,
    ENNReal.toReal_ofReal (Phi_nonneg _),
    zero_sub, neg_sub, NNReal.coe_sub hs.le]

omit mΩ in
private theorem delta_eq_tiltedTail (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) (hs : s < T)
    (ω : Ω) :
    hedgeDelta K r σ S₀ T B s ω =
      Phi ((girsanovDriver B (-2 * σ) T s ω -
        (-(Real.log (S₀ / K) + (r + σ ^ 2 / 2) * T) / σ - σ * s)) /
          Real.sqrt ((T : ℝ) - s)) := by
  unfold hedgeDelta bsd1 pathAssets girsanovDriver
  rw [min_eq_left hs.le,
    show S₀ * Real.exp ((r - σ ^ 2 / 2) * s + σ * B s ω) / K =
      (S₀ / K) * Real.exp ((r - σ ^ 2 / 2) * s + σ * B s ω) from by ring,
    Real.log_mul (div_ne_zero hS.ne' hK.ne')
    (Real.exp_pos _).ne', Real.log_exp]
  congr 1
  field_simp [hσ.ne', (Real.sqrt_pos.2 (sub_pos.2 (NNReal.coe_lt_coe.2 hs))).ne']
  ring

private theorem condExp_tilted_delta_ge (hB : IsPreBrownianReal B Q)
    (hBm : ∀ t, Measurable (B t)) (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ)
    (hsu : s ≤ u) (hu : u < T) :
    let R := constGirsanovMeasure hB hBm (-2 * σ) T
    hedgeDelta K r σ S₀ T B s ≤ᵐ[R] R[hedgeDelta K r σ S₀ T B u | natFiltration hBm s] := by
  let R := constGirsanovMeasure hB hBm (-2 * σ) T
  let : IsProbabilityMeasure R := constGirsanovMeasure_isProbabilityMeasure hB hBm _ _
  let C := girsanovDriver B (-2 * σ) T
  have hC : IsFilteredPreBrownian C (natFiltration hBm) R := by
    rw [← natFiltration_girsanovDriver hBm (-2 * σ) T]
    exact (isPreBrownianReal_girsanovDriver hB hBm (-2 * σ) T).isFilteredPreBrownian
      (measurable_girsanovDriver hBm (-2 * σ) T)
  let k (t : ℝ≥0) : ℝ := -(Real.log (S₀ / K) + (r + σ ^ 2 / 2) * T) / σ - σ * t
  let I (t : ℝ≥0) := (C T ⁻¹' Ioi (k t)).indicator (fun _ ↦ (1 : ℝ))
  have hI (t : ℝ≥0) : Integrable (I t) R := (integrable_const 1).indicator
    (measurable_girsanovDriver hBm (-2 * σ) T T measurableSet_Ioi)
  have hδ (t : ℝ≥0) (ht : t < T) :
      R[I t | natFiltration hBm t] =ᵐ[R] hedgeDelta K r σ S₀ T B t :=
    (condExp_brownian_upperTail hC ht (k t)).mono
      (fun ω hw ↦ hw.trans (delta_eq_tiltedTail hS hK hσ ht ω).symm)
  have hmon : I s ≤ᵐ[R] I u := ae_of_all _ fun ω ↦ by
    have hk : k u ≤ k s := sub_le_sub_left
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hsu) hσ.le) _
    simp only [I, Set.indicator, mem_preimage, mem_Ioi]
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact ((not_lt.1 h₂).not_gt (hk.trans_lt h₁)).elim
    · exact zero_le_one
    · exact le_rfl
  have hce := condExp_mono (m := natFiltration hBm s) (hI s) (hI u) hmon
  have htower := condExp_condExp_of_le ((natFiltration hBm).mono hsu) ((natFiltration hBm).le u)
    (f := I u) (μ := R)
  filter_upwards [hce, hδ s (hsu.trans_lt hu), htower,
    condExp_congr_ae (m := natFiltration hBm s) (hδ u hu)] with ω hle hleft htower hright
  rw [hleft, ← htower, hright] at hle
  exact hle

private theorem integral_sq_delta_le_one (R : Measure Ω)
    [IsProbabilityMeasure R] (t : ℝ≥0) :
    ∫ ω, hedgeDelta K r σ S₀ T B t ω ^ 2 ∂R ≤ 1 := by
  let Δ := hedgeDelta K r σ S₀ T B t
  have h0 (ω : Ω) : 0 ≤ Δ ω := Phi_nonneg _
  have h1 (ω : Ω) : Δ ω ≤ 1 := Phi_le_one _
  calc ∫ ω, Δ ω ^ 2 ∂R ≤ ∫ _ : Ω, (1 : ℝ) ∂R :=
        integral_mono_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg (Δ ω))
          (integrable_const _) (ae_of_all _ fun ω ↦ pow_le_one₀ (h0 ω) (h1 ω))
    _ = 1 := by simp


/-- The expected squared delta under the law tilted by the squared discounted stock.
The value one at expiry is an upper bound used for the final interval. -/
noncomputable def deltaSecondMoment (hB : IsPreBrownianReal B Q)
    (hBm : ∀ t, Measurable (B t)) (K r σ S₀ : ℝ) (T t : ℝ≥0) : ℝ :=
  if t < T then ∫ ω, hedgeDelta K r σ S₀ T B t ω ^ 2 ∂(constGirsanovMeasure hB hBm (-2 * σ) T)
  else 1

private theorem integral_sq_delta_sub_le (hB : IsPreBrownianReal B Q)
    (hBm : ∀ t, Measurable (B t)) (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ)
    (hsu : s ≤ u) (hu : u < T) :
    let R := constGirsanovMeasure hB hBm (-2 * σ) T
    ∫ ω, (hedgeDelta K r σ S₀ T B u ω - hedgeDelta K r σ S₀ T B s ω) ^ 2 ∂R
      ≤ deltaSecondMoment hB hBm K r σ S₀ T u - deltaSecondMoment hB hBm K r σ S₀ T s := by
  let R := constGirsanovMeasure hB hBm (-2 * σ) T
  let : IsProbabilityMeasure R := constGirsanovMeasure_isProbabilityMeasure hB hBm _ _
  let Δ := hedgeDelta K r σ S₀ T B
  have hΔ (t : ℝ≥0) : StronglyMeasurable[natFiltration hBm t] (Δ t) :=
    hedgeDelta_stronglyMeasurable hBm t
  have hbd (t : ℝ≥0) (ω : Ω) : ‖Δ t ω‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (show 0 ≤ Δ t ω from Phi_nonneg _)]
    exact Phi_le_one _
  have hI (t : ℝ≥0) : Integrable (Δ t) R :=
    (integrable_const (1 : ℝ)).mono' ((hΔ t).mono ((natFiltration hBm).le t)).aestronglyMeasurable
      (ae_of_all _ (hbd t))
  have hsq (t : ℝ≥0) : Integrable (fun ω ↦ Δ t ω ^ 2) R :=
    integrable_delta_sq hBm R t
  have hp : Integrable (Δ s * Δ u) R :=
    (hI u).bdd_mul (hI s).aestronglyMeasurable (ae_of_all _ (hbd s))
  have hce : Integrable (Δ s * R[Δ u | natFiltration hBm s]) R :=
    integrable_condExp.bdd_mul (hI s).aestronglyMeasurable (ae_of_all _ (hbd s))
  have hle : (∫ ω, Δ s ω ^ 2 ∂R) ≤ ∫ ω, (Δ s * Δ u) ω ∂R := by
    rw [← integral_condExp ((natFiltration hBm).le s) (f := Δ s * Δ u),
      integral_congr_ae (condExp_mul_of_stronglyMeasurable_left (hΔ s) hp (hI u))]
    exact integral_mono_ae (hsq s) hce <|
      (condExp_tilted_delta_ge (r := r) hB hBm hS hK hσ hsu hu).mono fun ω hw ↦ by
        change Δ s ω ^ 2 ≤ Δ s ω * R[Δ u | natFiltration hBm s] ω
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left hw (show 0 ≤ Δ s ω from Phi_nonneg _)
  change ∫ ω, (Δ u ω - Δ s ω) ^ 2 ∂R ≤ _
  simp only [deltaSecondMoment, hu, hsu.trans_lt hu, ite_true]
  change ∫ ω, (Δ u ω - Δ s ω) ^ 2 ∂R ≤ (∫ ω, Δ u ω ^ 2 ∂R) - ∫ ω, Δ s ω ^ 2 ∂R
  have hrew (ω : Ω) : (Δ u ω - Δ s ω) ^ 2 =
      Δ u ω ^ 2 - 2 * (Δ s * Δ u) ω + Δ s ω ^ 2 := by rw [Pi.mul_apply]; ring
  simp_rw [hrew]
  have hp₂ : Integrable (fun ω ↦ 2 * (Δ s * Δ u) ω) R := hp.const_mul 2
  have hi : Integrable (fun ω ↦ Δ u ω ^ 2 - 2 * (Δ s * Δ u) ω) R := (hsq u).sub hp₂
  rw [integral_add hi (hsq s), integral_sub (hsq u) hp₂, integral_const_mul]
  linarith only [hle]

/-- The tilted delta second moment is nondecreasing up to expiry. -/
theorem deltaSecondMoment_mono (hB : IsPreBrownianReal B Q)
    (hBm : ∀ t, Measurable (B t)) (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ)
    (hsu : s ≤ u) (hu : u ≤ T) :
    deltaSecondMoment hB hBm K r σ S₀ T s ≤ deltaSecondMoment hB hBm K r σ S₀ T u := by
  rcases lt_or_eq_of_le hu with hu | rfl
  · exact sub_nonneg.1 ((integral_nonneg fun _ ↦ sq_nonneg _).trans
      (integral_sq_delta_sub_le hB hBm hS hK hσ hsu hu))
  · simp only [deltaSecondMoment, lt_irrefl, ite_false]
    split
    · let := constGirsanovMeasure_isProbabilityMeasure hB hBm (-2 * σ) u
      exact integral_sq_delta_le_one _ s
    · rfl

/-- The tilted second moment at time zero is nonnegative. -/
theorem deltaSecondMoment_nonneg (hB : IsPreBrownianReal B Q)
    (hBm : ∀ t, Measurable (B t)) (K r σ S₀ : ℝ) (T t : ℝ≥0) :
    0 ≤ deltaSecondMoment hB hBm K r σ S₀ T t := by
  unfold deltaSecondMoment
  split
  · exact integral_nonneg fun _ ↦ sq_nonneg _
  · exact zero_le_one

private theorem integral_mul_sqDiffusion_eq_tilted (hB : IsPreBrownianReal B Q)
    (hBm : ∀ t, Measurable (B t)) (hu : u ≤ T) {f : Ω → ℝ}
    (hf : StronglyMeasurable[natFiltration hBm u] f) {c : ℝ} (hbd : ∀ ω, ‖f ω‖ ≤ c) :
    ∫ ω, (σ * pathAssets S₀ 0 σ B () u ω) ^ 2 * f ω ∂Q =
      (σ ^ 2 * S₀ ^ 2 * Real.exp (σ ^ 2 * u)) *
        ∫ ω, f ω ∂(constGirsanovMeasure hB hBm (-2 * σ) T) := by
  let Z (t : ℝ≥0) (ω : Ω) := Real.exp ((2 * σ) * B t ω - (2 * σ) ^ 2 * t / 2)
  let C (t : ℝ≥0) := σ ^ 2 * S₀ ^ 2 * Real.exp (σ ^ 2 * t)
  have hZ : Martingale Z (natFiltration hBm) Q :=
    (hB.isFilteredPreBrownian hBm).waldExponential_isMartingale (2 * σ)
  have hZm : Measurable (Z T) := ((hZ.stronglyAdapted T).mono ((natFiltration hBm).le T)).measurable
  have hi (t : ℝ≥0) : Integrable (f * Z t) Q :=
    (hZ.integrable t).bdd_mul (hf.mono ((natFiltration hBm).le u)).aestronglyMeasurable
      (ae_of_all _ hbd)
  have htransport : ∫ ω, f ω ∂(constGirsanovMeasure hB hBm (-2 * σ) T) = ∫ ω, (f * Z T) ω ∂Q := by
    rw [constGirsanovMeasure_eq_withDensity_wald]
    have he : (fun ω ↦ ENNReal.ofReal (Real.exp (-(-2 * σ) * B T ω - (-2 * σ) ^ 2 * (T : ℝ) / 2)))
        = fun ω ↦ ENNReal.ofReal (Z T ω) := by
      funext ω
      congr 2
      ring
    rw [he, integral_withDensity_eq_integral_toReal_smul hZm.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact ae_of_all _ fun ω ↦ by
      change (ENNReal.ofReal (Z T ω)).toReal • f ω = (f * Z T) ω
      rw [ENNReal.toReal_ofReal (show 0 ≤ Z T ω from (Real.exp_pos _).le), smul_eq_mul,
        Pi.mul_apply, mul_comm]
  have hswap : ∫ ω, (f * Z T) ω ∂Q = ∫ ω, (f * Z u) ω ∂Q := by
    rw [← integral_condExp ((natFiltration hBm).le u) (f := f * Z T)]
    apply integral_congr_ae
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hf (hi T) (hZ.integrable T),
      hZ.condExp_ae_eq hu] with ω h₁ h₂
    rw [h₁, Pi.mul_apply, h₂, Pi.mul_apply]
  rw [htransport, hswap, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun ω ↦ by
    have he : (σ * pathAssets S₀ 0 σ B () u ω) ^ 2 = C u * Z u ω := by
      unfold C Z pathAssets
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul, mul_assoc, mul_assoc, ← Real.exp_add]
      congr 1
      congr 1
      push_cast
      congr 1
      ring
    change (σ * pathAssets S₀ 0 σ B () u ω) ^ 2 * f ω = C u * (f * Z u) ω
    rw [he, Pi.mul_apply]
    ring

/-- The discounted-stock diffusion weights the squared delta error by the increase of the
tilted second moment. The bound is uniform in the cell's location on `[0,T]`. -/
theorem integral_sq_deltaDifference_le (hB : IsPreBrownianReal B Q)
    (hBm : ∀ t, Measurable (B t)) (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ)
    (hsu : s ≤ u) (hu : u < T) :
    ∫ ω, ((hedgeDelta K r σ S₀ T B u ω - hedgeDelta K r σ S₀ T B s ω)
      * (σ * pathAssets S₀ 0 σ B () u ω)) ^ 2 ∂Q
      ≤ (σ ^ 2 * S₀ ^ 2 * Real.exp (σ ^ 2 * T)) *
        (deltaSecondMoment hB hBm K r σ S₀ T u - deltaSecondMoment hB hBm K r σ S₀ T s) := by
  let f (ω : Ω) := (hedgeDelta K r σ S₀ T B u ω - hedgeDelta K r σ S₀ T B s ω) ^ 2
  have hf : StronglyMeasurable[natFiltration hBm u] f :=
    ((hedgeDelta_stronglyMeasurable hBm u).sub
      ((hedgeDelta_stronglyMeasurable hBm s).mono ((natFiltration hBm).mono hsu))).pow 2
  have hb (ω : Ω) : ‖f ω‖ ≤ 1 := by
    let Δ t := hedgeDelta K r σ S₀ T B t ω
    have hlo (t : ℝ≥0) : 0 ≤ Δ t := Phi_nonneg _
    have hhi (t : ℝ≥0) : Δ t ≤ 1 := Phi_le_one _
    have hm : |Δ u - Δ s| ≤ 1 := abs_le.2 ⟨by linarith only [hlo u, hhi s],
      by linarith only [hhi u, hlo s]⟩
    change ‖(Δ u - Δ s) ^ 2‖ ≤ 1
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) hm
  have he (ω : Ω) : ((hedgeDelta K r σ S₀ T B u ω - hedgeDelta K r σ S₀ T B s ω) *
      (σ * pathAssets S₀ 0 σ B () u ω)) ^ 2 =
        (σ * pathAssets S₀ 0 σ B () u ω) ^ 2 * f ω :=
    (mul_pow _ _ _).trans (mul_comm _ _)
  simp_rw [he]
  rw [integral_mul_sqDiffusion_eq_tilted hB hBm hu.le hf hb]
  refine (mul_le_mul_of_nonneg_left (integral_sq_delta_sub_le hB hBm hS hK hσ hsu hu)
    (by positivity)).trans ?_
  gcongr
  · exact sub_nonneg.2 (deltaSecondMoment_mono hB hBm hS hK hσ hsu hu.le)

end MathFinLib.Contracts.BlackScholes
