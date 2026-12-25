/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue, Raphael Coelho
-/
module

public import Mathlib.Probability.Kernel.Condexp
public import MathFinLib.Models.Rates.Caplet
public import MathFinLib.Probability.Brownian.BrownianExpMoment
public import MathFinLib.Probability.Brownian.Ito.AdaptedDrift
public import MathFinLib.Probability.Brownian.Ito.Filtered.CorrelatedNoise
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralFiltration
public import MathFinLib.Probability.Martingales.MartingaleSetIntegral

/-!
# Forward LIBOR under the payment-date measure

The discounted forward on an event known before fixing has a time-independent
integral. Its two terms are the discount factors at fixing and payment.

## Main definitions

* `forwardLibor`: the bond-implied rate observed at the earlier of the current time and fixing.
* `HasLiborDiffusion`: conditional mean-square expansions of two rate increments.
* `liborEarlier`, `liborLater`: global adjacent rates driven by independent noise.
* `liborLogDrift`, `liborExpPath`: log drift and exponential solution.
* `liborErrorBound`, `liborErrorMean`: squared error control for a single increment.

## Main results

* `martingale_forwardLibor`: the bond-implied rate stopped at fixing is a martingale
  under the forward measure of the payment date.
* `forwardLibor_wiener` and `BondModel.caplet_wiener`: the process and the
  Black caplet formula from an exponential Wiener fixing.
* `BondModel.libor_consistency`: the martingale, forward path and caplet in one model;
  `BondModel.libor_consistency_filtered` and `forwardLibor_wiener_filtered` for a Brownian
  motion of any filtration of the model.
* `BondModel.adjacent_measure`: the next gross return changes payment measures.
* `forwardLibor_adjacent_drift` and `forwardLibor_adjacent_drift_limit`: the
  conditional mean adjustment and its instantaneous limit.
* `HasLiborDiffusion.covariance`: derive the instantaneous covariance from both expansions.
* `libor_global_paths`: positive continuous adapted solutions of both log equations.
* `libor_diffusion_of_independent`: conditional expansions from two independent drivers.
* `libor_global_covariance`: the resulting conditional covariance rate.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models*][BrigoMercurio2006], ch. 6

## Tags

LIBOR, forward measure, caplet, MSC 91G30, JEL E43
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace MathFinLib.Contracts

variable {Ω : Type*} {m : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 m} {D : ℝ≥0 → Ω → ℝ} {S T : ℝ≥0} {δ : ℝ}

/-- The simply compounded forward rate from two bonds, frozen at the fixing date. -/
noncomputable def forwardLibor (Q : Measure Ω) (𝓕 : Filtration ℝ≥0 m)
    (D : ℝ≥0 → Ω → ℝ) (S T : ℝ≥0) (δ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  fraForwardRate (bondPrice Q 𝓕 D (min t S) S ω) (bondPrice Q 𝓕 D (min t S) T ω) δ

omit [IsProbabilityMeasure Q] in
private lemma libor_eq (hD : ∀ t, t ≤ S → ∀ ω, 0 < D t ω) (t : ℝ≥0) :
    forwardLibor Q 𝓕 D S T δ t = fun ω ↦
      ((Q[D S | 𝓕 (min t S)]) ω / (Q[D T | 𝓕 (min t S)]) ω - 1) / δ := by
  funext ω
  unfold forwardLibor fraForwardRate bondPrice
  rw [div_div_div_cancel_right₀ (hD _ (min_le_right t S) ω).ne']

omit [IsProbabilityMeasure Q] in
private lemma libor_sm (hD : ∀ t, t ≤ S → ∀ ω, 0 < D t ω) (t : ℝ≥0) :
    StronglyMeasurable[𝓕 (min t S)] (forwardLibor Q 𝓕 D S T δ t) := by
  rw [libor_eq hD]
  exact (((stronglyMeasurable_condExp.measurable.div
    stronglyMeasurable_condExp.measurable).sub measurable_const).div
    measurable_const).stronglyMeasurable

/-- Pricing an event at any later observation up to fixing gives the same two discount
factors. The mixed integrability hypothesis permits pulling the rate out of conditioning. -/
private lemma libor_event (hD : ∀ t, t ≤ S → ∀ ω, 0 < D t ω)
    (hT : ∀ ω, 0 < D T ω) (hm : Measurable (D T))
    (hi : Integrable (D T) Q) (hiS : Integrable (D S) Q)
    (hp : ∀ t, t ≤ S → ∀ᵐ ω ∂Q, 0 < (Q[D T | 𝓕 t]) ω)
    (t : ℝ≥0) (hx : Integrable (fun ω ↦ D T ω * forwardLibor Q 𝓕 D S T δ t ω) Q)
    {A : Set Ω} (hA : MeasurableSet[𝓕 (min t S)] A) :
    (∫ ω, D T ω ∂Q) * (∫ ω in A, forwardLibor Q 𝓕 D S T δ t ω
      ∂(forwardMeasure Q fun ω ↦ 1 / D T ω)) =
      ((∫ ω in A, D S ω ∂Q) - ∫ ω in A, D T ω ∂Q) / δ := by
  let L := forwardLibor Q 𝓕 D S T δ t
  have ha : MeasurableSet A := 𝓕.le _ _ hA
  have he := (integral_discount_mul_eq_forward hT hm hi (A.indicator L)).2
  rw [integral_indicator ha] at he
  have hd : (fun ω ↦ D T ω * A.indicator L ω) = A.indicator (fun ω ↦ D T ω * L ω) := by
    funext ω
    by_cases hw : ω ∈ A <;> simp [Set.indicator, hw]
  rw [hd, integral_indicator ha] at he
  rw [he, ← setIntegral_condExp (𝓕.le _) hx hA, ← setIntegral_condExp (𝓕.le _) hiS hA,
    ← setIntegral_condExp (𝓕.le _) hi hA, ← integral_sub integrable_condExp.integrableOn
      integrable_condExp.integrableOn, ← integral_div]
  refine setIntegral_congr_ae ha ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_right (libor_sm hD t) hx hi,
    hp _ (min_le_right t S)] with ω hw hω _
  refine hw.trans ?_
  simp only [Pi.mul_apply, libor_eq hD]
  field_simp

/-- Forward LIBOR is a martingale in the payment-date measure up to fixing and
constant thereafter. Positivity and integrability refer to the two discounted bonds.
No assumption on the distribution of the rate is needed. -/
theorem martingale_forwardLibor (hD : ∀ t, t ≤ S → ∀ ω, 0 < D t ω)
    (hT : ∀ ω, 0 < D T ω) (hm : Measurable (D T))
    (hi : Integrable (D T) Q) (hiS : Integrable (D S) Q)
    (hp : ∀ t, t ≤ S → ∀ᵐ ω ∂Q, 0 < (Q[D T | 𝓕 t]) ω)
    (hx : ∀ t, Integrable (fun ω ↦ D T ω * forwardLibor Q 𝓕 D S T δ t ω) Q) :
    Martingale (forwardLibor Q 𝓕 D S T δ) 𝓕 (forwardMeasure Q fun ω ↦ 1 / D T ω) := by
  have : IsProbabilityMeasure (forwardMeasure Q fun ω ↦ 1 / D T ω) :=
    forwardMeasure_isProbabilityMeasure (fun ω ↦ one_div_pos.mpr (hT ω)) (by simpa using hi)
  have h0 := (integral_discount_mul_eq_forward hT hm hi (fun _ ↦ 1)).1
  refine martingale_iff_setIntegral_eq.mpr ⟨fun t ↦ (libor_sm hD t).mono
    (𝓕.mono (min_le_left _ _)), ?_, ?_⟩
  · intro t
    simp only [forwardMeasure, numeraireMeasure, one_div, inv_inv]
    unfold numeraireDensity
    refine (integrable_withDensity_iff_integrable_smul'
      (show Measurable (fun ω ↦ ENNReal.ofReal (1 * 1 /
        ((∫ ω, D T ω ∂Q) * (D T ω)⁻¹))) from by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr ?_
    refine ((hx t).div_const (∫ ω, D T ω ∂Q)).congr ?_
    filter_upwards with ω
    simp only [smul_eq_mul]
    field_simp [hT ω]
    rw [ENNReal.toReal_ofReal (div_nonneg (hT ω).le h0.le)]
    field_simp
  · intro s t hst A hA
    rcases le_total S s with h | h
    · simp only [forwardLibor, min_eq_right h, min_eq_right (h.trans hst)]
    have hs : MeasurableSet[𝓕 (min s S)] A := by rwa [min_eq_left h]
    have ht := 𝓕.mono (min_le_min_right S hst) A hs
    exact mul_left_cancel₀ h0.ne' ((libor_event hD hT hm hi hiS hp s (hx s) hs).trans
      (libor_event hD hT hm hi hiS hp t (hx t) ht).symm)

/-- At fixing the rate is the underlying LIBOR of the caplet model. -/
theorem BondModel.forwardLibor_fixing {ι : Type*} {X : ι → ℝ≥0 → Ω → ℝ} {b ℓ : ι}
    (h : BondModel Q 𝓕 D X b ℓ S T δ) (hiS : Integrable (D S) Q)
    (hm : StronglyMeasurable[𝓕 S] (D S)) :
    forwardLibor Q 𝓕 D S T δ S =ᵐ[Q] X ℓ S := by
  filter_upwards [h.libor_eq, h.bond_eq] with ω he hb
  rw [he, hb, forwardLibor, min_self]
  have hs : bondPrice Q 𝓕 D S S ω = 1 := by
    rw [bondPrice, condExp_of_stronglyMeasurable (𝓕.le S) hm hiS, div_self (h.D_pos ω).ne']
  rw [hs]

/-- At every observation before fixing, the forward is the conditional expectation
of the caplet fixing under the payment-date forward measure. -/
theorem BondModel.condExp_libor_forward {ι : Type*} {X : ι → ℝ≥0 → Ω → ℝ} {b ℓ : ι}
    (h : BondModel Q 𝓕 D X b ℓ S T δ) (hD : ∀ t, t ≤ S → ∀ ω, 0 < D t ω)
    (hT : ∀ ω, 0 < D T ω) (hm : Measurable (D T))
    (hiS : Integrable (D S) Q) (hmS : StronglyMeasurable[𝓕 S] (D S))
    (hp : ∀ t, t ≤ S → ∀ᵐ ω ∂Q, 0 < (Q[D T | 𝓕 t]) ω)
    (hx : ∀ t, Integrable (fun ω ↦ D T ω * forwardLibor Q 𝓕 D S T δ t ω) Q)
    {t : ℝ≥0} (ht : t ≤ S) :
    let P := forwardMeasure Q fun ω ↦ 1 / D T ω
    P[X ℓ S | 𝓕 t] =ᵐ[P] forwardLibor Q 𝓕 D S T δ t := by
  have hac : (forwardMeasure Q fun ω ↦ 1 / D T ω) ≪ Q := withDensity_absolutelyContinuous _ _
  have hf : forwardLibor Q 𝓕 D S T δ S =ᵐ[forwardMeasure Q fun ω ↦ 1 / D T ω] X ℓ S :=
    hac.ae_le (h.forwardLibor_fixing hiS hmS)
  exact (condExp_congr_ae hf.symm).trans
    ((martingale_forwardLibor hD hT hm h.integrable_D hiS hp hx).condExp_ae_eq ht)

open ProbabilityTheory WienerIntegralL2

/-- For an exponential Wiener fixing under the payment measure the zero curve
determines the scale, and the kernel norm gives total volatility. -/
theorem BondModel.caplet_wiener {ι : Type*} {X : ι → ℝ≥0 → Ω → ℝ} {b ℓ : ι}
    (h : BondModel Q 𝓕 D X b ℓ S T δ) {P : Measure Ω} [IsProbabilityMeasure P]
    (hp : P = forwardMeasure Q fun ω ↦ 1 / D T ω)
    (hd : ∀ ω, 0 < D T ω) (hm : Measurable (D T)) (hi : Integrable (D S) Q)
    (hx : Integrable (fun ω ↦ D T ω * X ℓ S ω) Q)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) S))) (hf : 0 < ‖f‖)
    {F K : ℝ} (hF : 0 < F) (hK : 0 < K)
    (hl : X ℓ S =ᵐ[P] fun ω ↦ F * Real.exp
      (wienerIntegralLp B hB S f ω - ‖f‖ ^ 2 / 2)) :
    (caplet ℓ S T δ K).value Q D X = zeroCurve Q D T *
      blackCaplet (fraForwardRate (zeroCurve Q D S) (zeroCurve Q D T) δ) K ‖f‖ 1 δ := by
  have hz := wienerIntegralLp_hasLaw_const_add_mul hB S f 0 (1 / ‖f‖)
  rw [← lp_two_norm_sq, show (1 / ‖f‖) ^ 2 * ‖f‖ ^ 2 = 1 by field_simp,
    Real.toNNReal_one] at hz
  refine value_caplet_black76_forwardRate h hp hd hm hi hx
    ⟨⟨hF, hf, one_pos, hz⟩, hK⟩ (hl.trans ?_)
  filter_upwards with ω
  rw [bsTerminal, Real.sqrt_one]
  congr 2
  field_simp
  ring

omit [IsProbabilityMeasure Q] in
/-- An exponential fixing and the own-measure martingale property determine
every earlier forward. Only volatility accumulated before observation remains.
`B` may be a Brownian motion of any filtration `𝓕` (`IsFilteredPreBrownian`). -/
theorem forwardLibor_wiener_filtered {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownian B 𝓕 P)
    (hL : Martingale (forwardLibor Q 𝓕 D S T δ) 𝓕 P)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) S))) (F : ℝ)
    (hl : forwardLibor Q 𝓕 D S T δ S =ᵐ[P] fun ω ↦ F * Real.exp
      (wienerIntegralLp B hB.toIsPreBrownianReal S f ω - ‖f‖ ^ 2 / 2)) {t : ℝ≥0} (ht : t ≤ S) :
    forwardLibor Q 𝓕 D S T δ t =ᵐ[P] fun ω ↦ F * Real.exp
      (wienerIntegralLp B hB.toIsPreBrownianReal t (kernelRestrict ht f) ω -
        ‖kernelRestrict ht f‖ ^ 2 / 2) := by
  refine (hL.condExp_ae_eq ht).symm.trans ((condExp_congr_ae hl).trans ?_)
  refine (condExp_smul F (fun ω ↦ Real.exp
    (wienerIntegralLp B hB.toIsPreBrownianReal S f ω - ‖f‖ ^ 2 / 2)) _).trans ?_
  have h := condExp_exp_wienerIntegralLp_filtered hB ht 0 f (-(‖f‖ ^ 2 / 2)) 0 (-1)
  simp only [zero_mul, add_zero, neg_one_mul, sub_neg_eq_add, neg_add_eq_sub,
    neg_sq, one_pow, one_mul] at h
  have he : (∫ s in Set.Ioc (0 : ℝ) t, kernelRestrict ht f s ^ 2) =
      ∫ s in Set.Ioc (0 : ℝ) t, f s ^ 2 :=
    integral_congr_ae ((kernelRestrict_coeFn ht f).pow_const 2)
  filter_upwards [h] with ω hw
  rw [Pi.smul_apply, smul_eq_mul, hw, ← Real.exp_add, lp_two_norm_sq,
    lp_two_norm_sq, he, integral_sq_Ioc_split ht f]
  congr 2
  ring

omit [IsProbabilityMeasure Q] in
/-- An exponential fixing and the own-measure martingale property determine
every earlier forward. Only volatility accumulated before observation remains.
The natural filtration of `B` is the case of `forwardLibor_wiener_filtered`. -/
theorem forwardLibor_wiener {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hm : ∀ s, Measurable (B s))
    (h𝓕 : 𝓕 = Filtration.natural B (fun s ↦ (hm s).stronglyMeasurable))
    (hL : Martingale (forwardLibor Q 𝓕 D S T δ) 𝓕 P)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) S))) (F : ℝ)
    (hl : forwardLibor Q 𝓕 D S T δ S =ᵐ[P] fun ω ↦ F * Real.exp
      (wienerIntegralLp B hB S f ω - ‖f‖ ^ 2 / 2)) {t : ℝ≥0} (ht : t ≤ S) :
    forwardLibor Q 𝓕 D S T δ t =ᵐ[P] fun ω ↦ F * Real.exp
      (wienerIntegralLp B hB t (kernelRestrict ht f) ω - ‖kernelRestrict ht f‖ ^ 2 / 2) := by
  subst 𝓕
  exact forwardLibor_wiener_filtered (hB.isFilteredPreBrownian hm) hL f F hl ht

/-- Single-tenor consistency. An exponential Wiener fixing in the payment
measure determines the whole stopped forward before fixing and the price of
the caplet in the original measure. Both use the same bond model. `B` may be a Brownian motion
of any filtration `𝓕` for which the model is set up (`IsFilteredPreBrownian`). -/
theorem BondModel.libor_consistency_filtered {ι : Type*} {X : ι → ℝ≥0 → Ω → ℝ} {b ℓ : ι}
    (h : BondModel Q 𝓕 D X b ℓ S T δ) {P : Measure Ω} [IsProbabilityMeasure P]
    (hP : P = forwardMeasure Q fun ω ↦ 1 / D T ω)
    (hD : ∀ t, t ≤ S → ∀ ω, 0 < D t ω) (hd : ∀ ω, 0 < D T ω)
    (hm : Measurable (D T)) (hi : Integrable (D S) Q)
    (hs : StronglyMeasurable[𝓕 S] (D S))
    (hp : ∀ t, t ≤ S → ∀ᵐ ω ∂Q, 0 < (Q[D T | 𝓕 t]) ω)
    (hx : ∀ t, Integrable (fun ω ↦ D T ω * forwardLibor Q 𝓕 D S T δ t ω) Q)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownian B 𝓕 P)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) S))) (hf : 0 < ‖f‖)
    {F K : ℝ} (hF : 0 < F) (hK : 0 < K)
    (hl : X ℓ S =ᵐ[P] fun ω ↦ F * Real.exp
      (wienerIntegralLp B hB.toIsPreBrownianReal S f ω - ‖f‖ ^ 2 / 2)) :
    Martingale (forwardLibor Q 𝓕 D S T δ) 𝓕 P ∧
    (∀ t (ht : t ≤ S), forwardLibor Q 𝓕 D S T δ t =ᵐ[P] fun ω ↦ F * Real.exp
      (wienerIntegralLp B hB.toIsPreBrownianReal t (kernelRestrict ht f) ω -
        ‖kernelRestrict ht f‖ ^ 2 / 2)) ∧
    (caplet ℓ S T δ K).value Q D X = zeroCurve Q D T *
      blackCaplet (fraForwardRate (zeroCurve Q D S) (zeroCurve Q D T) δ) K ‖f‖ 1 δ := by
  have hL : Martingale (forwardLibor Q 𝓕 D S T δ) 𝓕 P := by
    rw [hP]
    exact martingale_forwardLibor hD hd hm h.integrable_D hi hp hx
  have ha : P ≪ Q := by
    rw [hP]
    exact withDensity_absolutelyContinuous _ _
  have he := h.forwardLibor_fixing hi hs
  have hfix : Integrable (fun ω ↦ D T ω * X ℓ S ω) Q := by
    refine (hx S).congr ?_
    filter_upwards [he] with ω hw
    rw [hw]
  exact ⟨hL, fun _ ht ↦ forwardLibor_wiener_filtered hB hL f F
      (Filter.EventuallyEq.trans (ha.ae_le he) hl) ht,
    h.caplet_wiener hP hd hm hi hfix hB.toIsPreBrownianReal f hf hF hK hl⟩

/-- Single-tenor consistency. An exponential Wiener fixing in the payment
measure determines the whole stopped forward before fixing and the price of
the caplet in the original measure. Both use the same bond model. The natural filtration of `B`
is the case of `BondModel.libor_consistency_filtered`. -/
theorem BondModel.libor_consistency {ι : Type*} {X : ι → ℝ≥0 → Ω → ℝ} {b ℓ : ι}
    (h : BondModel Q 𝓕 D X b ℓ S T δ) {P : Measure Ω} [IsProbabilityMeasure P]
    (hP : P = forwardMeasure Q fun ω ↦ 1 / D T ω)
    (hD : ∀ t, t ≤ S → ∀ ω, 0 < D t ω) (hd : ∀ ω, 0 < D T ω)
    (hm : Measurable (D T)) (hi : Integrable (D S) Q)
    (hs : StronglyMeasurable[𝓕 S] (D S))
    (hp : ∀ t, t ≤ S → ∀ᵐ ω ∂Q, 0 < (Q[D T | 𝓕 t]) ω)
    (hx : ∀ t, Integrable (fun ω ↦ D T ω * forwardLibor Q 𝓕 D S T δ t ω) Q)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hb : ∀ s, Measurable (B s))
    (h𝓕 : 𝓕 = Filtration.natural B (fun s ↦ (hb s).stronglyMeasurable))
    (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) S))) (hf : 0 < ‖f‖)
    {F K : ℝ} (hF : 0 < F) (hK : 0 < K)
    (hl : X ℓ S =ᵐ[P] fun ω ↦ F * Real.exp
      (wienerIntegralLp B hB S f ω - ‖f‖ ^ 2 / 2)) :
    Martingale (forwardLibor Q 𝓕 D S T δ) 𝓕 P ∧
    (∀ t (ht : t ≤ S), forwardLibor Q 𝓕 D S T δ t =ᵐ[P] fun ω ↦ F * Real.exp
      (wienerIntegralLp B hB t (kernelRestrict ht f) ω - ‖kernelRestrict ht f‖ ^ 2 / 2)) ∧
    (caplet ℓ S T δ K).value Q D X = zeroCurve Q D T *
      blackCaplet (fraForwardRate (zeroCurve Q D S) (zeroCurve Q D T) δ) K ‖f‖ 1 δ := by
  subst 𝓕
  exact h.libor_consistency_filtered hP hD hd hm hi hs hp hx (hB.isFilteredPreBrownian hb) f hf
    hF hK hl

/-- Change between consecutive payment measures. For any payoff known by the
earlier payment date, the density is the next gross return scaled by the
ratio of the two initial bond prices. -/
theorem BondModel.adjacent_measure {ι : Type*} {X : ι → ℝ≥0 → Ω → ℝ} {b ℓ : ι}
    (h : BondModel Q 𝓕 D X b ℓ S T δ) (hs : Measurable (D S)) (hi : Integrable (D S) Q)
    (ht : ∀ ω, 0 < D T ω) (hm : Measurable (D T))
    {Y : Ω → ℝ} (hy : StronglyMeasurable[𝓕 S] Y)
    (hx : Integrable (fun ω ↦ D T ω * ((1 + δ * X ℓ S ω) * Y ω)) Q) :
    zeroCurve Q D S * (∫ ω, Y ω ∂(forwardMeasure Q fun ω ↦ 1 / D S ω)) =
      zeroCurve Q D T * (∫ ω, (1 + δ * X ℓ S ω) * Y ω
        ∂(forwardMeasure Q fun ω ↦ 1 / D T ω)) := by
  have hw : StronglyMeasurable[𝓕 S] (fun ω ↦ (1 + δ * X ℓ S ω) * Y ω) :=
    (stronglyMeasurable_const.add (stronglyMeasurable_const.mul h.libor_meas)).mul hy
  rw [zeroCurve, zeroCurve, (integral_discount_mul_eq_forward h.D_pos hs hi Y).2,
    (integral_discount_mul_eq_forward ht hm h.integrable_D _).2,
    h.integral_discount_mul hw hx]
  apply integral_congr_ae
  filter_upwards [h.libor_eq, h.bond_pos] with ω he hp
  rw [he, fraForwardRate, mul_div_cancel₀ _ h.δ_pos.ne']
  field_simp
  ring

section Adjacent

variable {U t u : ℝ≥0} {ε : ℝ} {P : Measure Ω}

local notation "L" => forwardLibor Q 𝓕 D S T δ
local notation "N" => forwardLibor Q 𝓕 D T U ε
local notation "G" => forwardLibor Q 𝓕 D S U δ

omit [IsProbabilityMeasure Q] in
private lemma adjacent_portfolio (hst : S ≤ T) (ht : t ≤ S)
    (hδ : 0 < δ) (hε : 0 < ε)
    (hb : ∀ᵐ ω ∂P, 0 < bondPrice Q 𝓕 D t T ω) :
    L t + ε • (L t * N t) =ᵐ[P] G t - (ε / δ) • N t := by
  filter_upwards [hb] with ω hw
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul,
    forwardLibor, min_eq_left ht, min_eq_left (ht.trans hst), fraForwardRate]
  simp only [div_eq_mul_inv]
  field_simp
  ring

omit [IsProbabilityMeasure Q] in
/-- Under the later payment measure the conditional mean change of the earlier
rate is minus its conditional covariance with the next rate times the accrual
divided by the current gross return. The two martingale premises are for bonds
ending at the same later date, as in `martingale_forwardLibor`. -/
theorem forwardLibor_adjacent_drift (hst : S ≤ T) (htu : t ≤ u) (hu : u ≤ S)
    (hδ : 0 < δ) (hε : 0 < ε)
    (hb : ∀ v, v ≤ S → ∀ᵐ ω ∂P, 0 < bondPrice Q 𝓕 D v T ω)
    (hc : ∀ᵐ ω ∂P, 0 < bondPrice Q 𝓕 D t U ω)
    (hg : Martingale G 𝓕 P) (hn : Martingale N 𝓕 P)
    (hi : Integrable (L u) P) (hx : Integrable (L u * N u) P) :
    ∀ᵐ ω ∂P, P[L u | 𝓕 t] ω - L t ω =
      (-ε / (1 + ε * N t ω)) *
        (P[L u * N u | 𝓕 t] ω - P[L u | 𝓕 t] ω * P[N u | 𝓕 t] ω) := by
  have ht := htu.trans hu
  have he := condExp_congr_ae (m := 𝓕 t) (adjacent_portfolio (U := U) hst hu hδ hε (hb u hu))
  filter_upwards [he, condExp_add hi (hx.smul ε) (𝓕 t),
    condExp_sub (hg.integrable u) ((hn.integrable u).smul (ε / δ)) (𝓕 t),
    condExp_smul (μ := P) ε (L u * N u) (𝓕 t),
    condExp_smul (μ := P) (ε / δ) (N u) (𝓕 t), hg.condExp_ae_eq htu,
    hn.condExp_ae_eq htu, adjacent_portfolio (U := U) hst ht hδ hε (hb t ht),
    hb t ht, hc] with ω he ha hs hm hk hgu hnu hp hT hU
  have hpos : 0 < 1 + ε * N t ω := by
    rw [forwardLibor, min_eq_left (ht.trans hst), fraForwardRate, mul_div_cancel₀ _ hε.ne']
    simpa using div_pos hT hU
  rw [Pi.add_apply, hm, Pi.smul_apply, smul_eq_mul] at ha
  rw [Pi.sub_apply, hk, Pi.smul_apply, smul_eq_mul, hgu, hnu] at hs
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at hp
  rw [hnu]
  field_simp
  linear_combination he - ha + hs - hp

open ProbabilityTheory Filter Topology

open scoped InnerProductSpace

/-- A conditional mean-square expansion for a pair of increments.
The normalized increments approach the spot volatilities times unit shocks
in mean square. The shocks can change with the step size. -/
def HasLiborDiffusion (K : Measure Ω) (x y : ℕ → Ω → ℝ) (a b : ℝ)
    (dt : ℕ → ℝ) (ρ σ τ : ℝ) : Prop :=
  ∃ f g Z W : ℕ → Lp ℝ 2 K,
    (∀ i, ∀ᵐ ω ∂K, x i ω - a = Real.sqrt (dt i) * f i ω) ∧
    (∀ i, ∀ᵐ ω ∂K, y i ω - b = Real.sqrt (dt i) * g i ω) ∧
    (∀ i, ‖Z i‖ = 1) ∧ (∀ i, ‖W i‖ = 1) ∧
    (∀ i, ⟪Z i, W i⟫_ℝ = ρ) ∧
    Tendsto (fun i ↦ ‖f i - (σ * a) • Z i‖) atTop (𝓝 0) ∧
    Tendsto (fun i ↦ ‖g i - (τ * b) • W i‖) atTop (𝓝 0)

omit [IsProbabilityMeasure Q] in
/-- The covariance rate follows from separate mean-square approximations
of the two rates. Only the later rate needs to have unchanged mean. -/
theorem HasLiborDiffusion.covariance {K : Measure Ω} [IsProbabilityMeasure K]
    {x y : ℕ → Ω → ℝ} {a b : ℝ} {dt : ℕ → ℝ} {ρ σ τ : ℝ}
    (h : HasLiborDiffusion K x y a b dt ρ σ τ) (hd : ∀ i, 0 < dt i)
    (hy : ∀ i, ∫ ω, y i ω ∂K = b) :
    Tendsto (fun i ↦ ((∫ ω, x i ω * y i ω ∂K) -
      (∫ ω, x i ω ∂K) * b) / dt i) atTop (𝓝 (ρ * σ * τ * a * b)) := by
  obtain ⟨f, g, Z, W, hf, hg, hz, hw, hc, h₁, h₂⟩ := h
  have he (i : ℕ) : ((∫ ω, x i ω * y i ω ∂K) - (∫ ω, x i ω ∂K) * b) / dt i =
      ⟪f i, g i⟫_ℝ := by
    have hx : MemLp (x i) 2 K := by
      refine (((Lp.memLp (f i)).const_mul (Real.sqrt (dt i))).add
        (memLp_const a)).ae_eq ?_
      filter_upwards [hf i] with ω hh
      exact (sub_eq_iff_eq_add.mp hh).symm
    have hy' : MemLp (y i) 2 K := by
      refine (((Lp.memLp (g i)).const_mul (Real.sqrt (dt i))).add
        (memLp_const b)).ae_eq ?_
      filter_upwards [hg i] with ω hh
      exact (sub_eq_iff_eq_add.mp hh).symm
    have hx' := hx.integrable (by norm_num)
    have hyr := hy'.integrable (by norm_num)
    have hxy : Integrable (fun ω ↦ x i ω * y i ω) K := hx.integrable_mul hy'
    rw [inner_eq_integral_mul, div_eq_iff (hd i).ne', ← integral_mul_const, ← integral_mul_const]
    calc
      _ = ∫ ω, (x i ω - a) * (y i ω - b) ∂K := by
        simp only [sub_mul]
        simp only [mul_sub]
        erw [integral_sub (hxy.sub (hx'.mul_const b))
          ((hyr.const_mul a).sub (integrable_const (a * b))), integral_sub hxy (hx'.mul_const b),
          integral_sub (hyr.const_mul a) (integrable_const (a * b)), integral_const_mul, hy,
          integral_const]
        simp
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hf i, hg i] with ω hu hv
        rw [hu, hv]
        linear_combination f i ω * g i ω * Real.sq_sqrt (hd i).le
  simp_rw [he]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hbd := (h₁.mul (h₂.add_const |τ * b|)).add (h₂.const_mul |σ * a|)
  simp only [zero_add, zero_mul, mul_zero, add_zero] at hbd
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hbd
  have hb : ‖g i‖ ≤ ‖g i - (τ * b) • W i‖ + |τ * b| := by
    simpa [norm_smul, hw] using sub_le_iff_le_add.mp (norm_sub_norm_le (g i) ((τ * b) • W i))
  have hde : ⟪f i, g i⟫_ℝ - ρ * σ * τ * a * b =
      ⟪f i - (σ * a) • Z i, g i⟫_ℝ + ⟪(σ * a) • Z i, g i - (τ * b) • W i⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, hc]
    ring
  rw [hde]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))) ?_)
  simpa [norm_smul, hz] using norm_inner_le_norm (𝕜 := ℝ) ((σ * a) • Z i)
    (g i - (τ * b) • W i)

/-- The one-step BGM drift under the U-payment measure along observation dates after the current
date, from local mean-square diffusion expansions. Countably many observations
allow one exceptional null set for the whole limit. -/
theorem forwardLibor_adjacent_drift_limit [StandardBorelSpace Ω] [IsProbabilityMeasure P]
    (hst : S ≤ T)
    (hδ : 0 < δ) (hε : 0 < ε)
    (hP : P = forwardMeasure Q fun ω ↦ 1 / D U ω)
    (hD : ∀ z, z ≤ T → ∀ ω, 0 < D z ω) (hU : ∀ ω, 0 < D U ω)
    (hmU : Measurable (D U)) (hiU : Integrable (D U) Q)
    (hiT : Integrable (D T) Q) (hiS : Integrable (D S) Q)
    (hpT : ∀ z, z ≤ S → ∀ᵐ ω ∂Q, 0 < (Q[D T | 𝓕 z]) ω)
    (hpU : ∀ z, z ≤ T → ∀ᵐ ω ∂Q, 0 < (Q[D U | 𝓕 z]) ω)
    (hf : ∀ z, Integrable (fun ω ↦ D U ω * G z ω) Q)
    (hj : ∀ z, Integrable (fun ω ↦ D U ω * N z ω) Q)
    (v : ℕ → ℝ≥0) (ht : ∀ i, t < v i) (hu : ∀ i, v i ≤ S)
    (hv : Tendsto v atTop (𝓝[>] t))
    (hi : ∀ i, Integrable (L (v i)) P) (hx : ∀ i, Integrable (L (v i) * N (v i)) P)
    (ρ σ τ : ℝ)
    (hdiff : ∀ w : ℕ → ℝ≥0, (∀ i, t < w i) → (∀ i, w i ≤ S) →
      Tendsto w atTop (𝓝[>] t) → ∀ᵐ ω ∂P, HasLiborDiffusion (condExpKernel P (𝓕 t) ω)
      (fun i ↦ L (w i)) (fun i ↦ N (w i)) (L t ω) (N t ω)
      (fun i ↦ (w i : ℝ) - t) ρ σ τ) :
    ∀ᵐ ω ∂P, Tendsto (fun i ↦
      (P[L (v i) | 𝓕 t] ω - L t ω) / ((v i : ℝ) - t))
      atTop (𝓝 (-ρ * σ * τ * L t ω * (ε * N t ω / (1 + ε * N t ω)))) := by
  have hac : P ≪ Q := by
    rw [hP]
    exact withDensity_absolutelyContinuous _ _
  have hb (z) (hz : z ≤ S) : ∀ᵐ ω ∂P, 0 < bondPrice Q 𝓕 D z T ω := by
    apply hac.ae_le
    filter_upwards [hpT z hz] with ω h
    exact div_pos h (hD z (hz.trans hst) ω)
  have htT := (ht 0).le.trans ((hu 0).trans hst)
  have hc : ∀ᵐ ω ∂P, 0 < bondPrice Q 𝓕 D t U ω := by
    apply hac.ae_le
    filter_upwards [hpU t htT] with ω h
    exact div_pos h (hD t htT ω)
  have hg : Martingale G 𝓕 P := by
    rw [hP]
    exact martingale_forwardLibor (fun z hz ↦ hD z (hz.trans hst)) hU hmU hiU hiS
      (fun z hz ↦ hpU z (hz.trans hst)) hf
  have hn : Martingale N 𝓕 P := by
    rw [hP]
    exact martingale_forwardLibor hD hU hmU hiU hiT hpU hj
  have hall := ae_all_iff.mpr (fun i ↦ forwardLibor_adjacent_drift hst
    (ht i).le (hu i) hδ hε hb hc hg hn (hi i) (hx i))
  have hN := ae_all_iff.mpr (fun i ↦ (condExp_ae_eq_integral_condExpKernel
    (𝓕.le t) (hn.integrable (v i))).symm.trans (hn.condExp_ae_eq (ht i).le))
  have hL := ae_all_iff.mpr (fun i ↦ condExp_ae_eq_integral_condExpKernel (𝓕.le t) (hi i))
  have hX := ae_all_iff.mpr (fun i ↦ condExp_ae_eq_integral_condExpKernel (𝓕.le t) (hx i))
  have hm := ae_all_iff.mpr (fun i ↦ hn.condExp_ae_eq (ht i).le)
  filter_upwards [hall, hdiff v ht hu hv, hN, hL, hX, hm] with ω ha h hN hL hX hm
  have hl := h.covariance (fun i ↦ sub_pos.mpr (NNReal.coe_lt_coe.mpr (ht i))) hN
  have hlim := hl.const_mul (-ε / (1 + ε * N t ω))
  convert hlim using 2
  · rename_i i
    rw [ha i, hm i, hX i, hL i, mul_div_assoc]
    rfl
  · ring_nf

end Adjacent

end MathFinLib.Contracts

namespace MathFinLib.Contracts

open ProbabilityTheory Filter Topology
open scoped InnerProductSpace
open FilteredIto.CommonNoise AdaptedDrift
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {B Z : ℝ≥0 → Ω → ℝ}

/-- Upper bound on squared exponential linearization error. The drift
increment may depend on the Brownian path. -/
noncomputable def liborErrorBound (x d : ℝ) : ℝ :=
  Real.exp (4*x) + Real.exp (-4*x) + 6 - 4 * (Real.exp (2*x) + Real.exp (-2*x)) +
    (Real.exp (2*d) - 1) ^ 2

/-- The bound is uniform over every drift increment of magnitude at most d. -/
theorem libor_error_sq_le {x b d : ℝ} (hb : |b| ≤ d) :
    (Real.exp (x + b) - 1 - x) ^ 2 ≤ liborErrorBound x d := by
  let A := Real.exp (2*x) + Real.exp (-2*x) - 2
  let D := Real.exp (2*d) - 1
  have ha : 0 ≤ A := by
    unfold A
    linarith [Real.add_one_le_exp (2*x), Real.add_one_le_exp (-2*x)]
  have hd : 2*d ≤ D := by unfold D; linarith [Real.add_one_le_exp (2*d)]
  have he (z : ℝ) : Real.exp z ^ 2 = Real.exp (2*z) := by
    rw [pow_two, ← Real.exp_add, two_mul]
  have hu : 2 * Real.exp (x + b) ≤ Real.exp (2*x) + Real.exp (2*d) := by
    rw [Real.exp_add, ← he, ← he]
    have h := Real.exp_le_exp.mpr (abs_le.mp hb).2
    nlinarith [sq_nonneg (Real.exp x - Real.exp d), Real.exp_pos x]
  have h : |Real.exp (x + b) - 1 - x| ≤ (A + D) / 2 := by
    refine abs_le.mpr ⟨by linarith [(abs_le.mp hb).1, Real.add_one_le_exp (x+b)], ?_⟩
    unfold A D
    linarith [Real.add_one_le_exp (-2*x)]
  have hh : A ^ 2 + D ^ 2 = liborErrorBound x d := by
    have h₁ := he (2*x)
    have h₂ := he (-2*x)
    rw [show 2*(2*x) = 4*x by ring] at h₁
    rw [show 2*(-2*x) = -4*x by ring] at h₂
    have hp : Real.exp (2*x) * Real.exp (-2*x) = 1 := by
      rw [← Real.exp_add, show 2*x + -2*x = 0 by ring, Real.exp_zero]
    unfold A D liborErrorBound
    linear_combination h₁ + h₂ + 2 * hp
  rw [← hh, ← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (by nlinarith [sq_nonneg (A-D)])


/-- Gaussian expectation of the error majorant over a step of length h. -/
noncomputable def liborErrorMean (σ C h : ℝ) : ℝ :=
  2 * Real.exp ((4*σ)^2 * h / 2) + 6 - 8 * Real.exp ((2*σ)^2 * h / 2) +
    (Real.exp (2 * (C*h)) - 1)^2

/-- The Gaussian moment of the error bound has a closed form. -/
theorem liborErrorMean_moment {X : Ω → ℝ} {v : ℝ≥0}
    (h : HasLaw X (gaussianReal 0 v) P) (σ C : ℝ) :
    Integrable (fun ω ↦ liborErrorBound (σ * X ω) (C*v)) P ∧
    (∫ ω, liborErrorBound (σ * X ω) (C*v) ∂P) = liborErrorMean σ C v := by
  have hi (a : ℝ) := h.integrable_fun_comp (integrable_exp_mul_gaussianReal (a*σ))
  have h₁ := ((hi 4).add (hi (-4))).add (integrable_const (6 : ℝ))
  have h₂ := ((hi 2).add (hi (-2))).const_mul 4
  simp only [liborErrorBound, ← mul_assoc]
  constructor
  · exact (h₁.sub h₂).add (integrable_const _)
  · erw [integral_add (h₁.sub h₂) (integrable_const _), integral_sub h₁ h₂,
      integral_add ((hi 4).add (hi (-4))) (integrable_const _), integral_add (hi 4) (hi (-4)),
      integral_const_mul, integral_add (hi 2) (hi (-2))]
    simp only [integral_exp_mul_of_hasLaw_gaussianReal h, integral_const, probReal_univ,
      one_smul, zero_mul, zero_add, liborErrorMean]
    ring_nf

/-- The expected squared error is of smaller order than the time step. -/
theorem liborErrorMean_limit (σ C : ℝ) :
    Tendsto (fun h ↦ liborErrorMean σ C h / h) (𝓝[>] 0) (𝓝 0) := by
  have h (a : ℝ) := (((hasDerivAt_id' (0 : ℝ)).const_mul ((a*σ)^2)).div_const 2).exp
  have h' := (((((hasDerivAt_id' (0 : ℝ)).const_mul C).const_mul 2).exp).sub_const 1).pow 2
  have hd : HasDerivAt (liborErrorMean σ C) 0 0 := by
    convert ((((h 4).const_mul 2).add_const 6).sub ((h 2).const_mul 8)).add h' using 1
    all_goals first | rfl | (simp; ring)
  have he : liborErrorMean σ C 0 = 0 := by norm_num [liborErrorMean]
  simpa only [zero_add, he, sub_zero, smul_eq_mul, div_eq_inv_mul] using
    hd.tendsto_slope_zero_right

variable [StandardBorelSpace Ω]

/-- An observable real variable stays at its current value under almost every
conditional law. The bounded arctangent avoids moment assumptions. -/
theorem condExpKernel_known_real {t : ℝ≥0} {X : Ω → ℝ} (hx : Measurable[𝓕 t] X) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂condExpKernel P (𝓕 t) ω, X z = X ω := by
  let Y := fun z ↦ Real.arctan (X z)
  have hm : Measurable[𝓕 t] Y := Real.continuous_arctan.measurable.comp hx
  have hi : MemLp Y 2 P := MemLp.of_bound
    (hm.mono (𝓕.le t) le_rfl).aestronglyMeasurable (Real.pi / 2)
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)
  have h₁ := hi.integrable (by norm_num)
  have h₂ := hi.integrable_sq
  have e₁ := condExp_ae_eq_integral_condExpKernel (𝓕.le t) h₁
  have e₂ := condExp_ae_eq_integral_condExpKernel (𝓕.le t) h₂
  rw [condExp_of_stronglyMeasurable (𝓕.le t) hm.stronglyMeasurable h₁] at e₁
  rw [condExp_of_stronglyMeasurable (𝓕.le t) (hm.pow_const 2).stronglyMeasurable h₂] at e₂
  filter_upwards [e₁, e₂, h₁.condExpKernel_ae (m := 𝓕 t),
    h₂.condExpKernel_ae (m := 𝓕 t)] with ω ea eb ha hb
  have hr := (hb.sub (ha.const_mul (2 * Y ω))).add (integrable_const (Y ω ^ 2))
  have he : (∫ z, (Y z ^ 2 - 2 * Y ω * Y z) + Y ω ^ 2 ∂condExpKernel P (𝓕 t) ω) = 0 := by
    erw [integral_add (hb.sub (ha.const_mul (2 * Y ω))) (integrable_const _),
      integral_sub hb (ha.const_mul _), integral_const_mul, ← ea, ← eb, integral_const,
      probReal_univ, one_smul]
    ring
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun z ↦
    show (0 : ℝ) ≤ (Y z ^ 2 - 2 * Y ω * Y z) + Y ω ^ 2 by
      nlinarith [sq_nonneg (Y z - Y ω)]) hr).mp he
  filter_upwards [hz] with z h
  change Y z ^ 2 - 2 * Y ω * Y z + Y ω ^ 2 = 0 at h
  exact Real.arctan_injective (show Y z = Y ω by nlinarith [sq_nonneg (Y z - Y ω)])

private lemma libor_step_moments (h : IsFilteredPreBrownian B 𝓕 P)
    {s t : ℝ≥0} (hst : s ≤ t) (σ C : ℝ) :
    ∀ᵐ ω ∂P, let K := condExpKernel P (𝓕 s) ω
      let Δ := fun z ↦ B t z - B s z
      let u := (t : ℝ) - s
      (Integrable (fun z ↦ Δ z ^ 2) K ∧ (∫ z, Δ z ^ 2 ∂K) = u) ∧
      (Integrable (fun z ↦ liborErrorBound (σ * Δ z) (C*u)) K ∧
        (∫ z, liborErrorBound (σ * Δ z) (C*u) ∂K) = liborErrorMean σ C u) := by
  have hm := (h.measurable_eval t).sub (h.measurable_eval s)
  have hi := (memLp_increment h.toIsPreBrownianReal s t).integrable_sq
  obtain ⟨hj, he⟩ := liborErrorMean_moment (hasLaw_increment h.toIsPreBrownianReal hst) σ C
  rw [NNReal.coe_sub hst] at hj he
  have hq := IsFilteredPreBrownian.condExp_comp_increment_eq_const (𝓕 := 𝓕) (P := P)
    (X := B) hst hm (φ := fun x ↦ liborErrorBound (σ*x) (C*((t : ℝ)-s)))
    (by unfold liborErrorBound; fun_prop) he
  filter_upwards [hi.condExpKernel_ae (m := 𝓕 s), hj.condExpKernel_ae (m := 𝓕 s),
    (condExp_ae_eq_integral_condExpKernel (𝓕.le s) hi).symm.trans
      (IsFilteredPreBrownian.condExp_increment_sq (X := B) (𝓕 := 𝓕) (P := P) hst),
    (condExp_ae_eq_integral_condExpKernel (𝓕.le s) hj).symm.trans hq]
    with ω h₁ h₂ h₃ h₄
  exact ⟨⟨h₁, h₃⟩, h₂, h₄⟩

private lemma libor_step_cross (h : IsBrownianFamily ![B, Z] 𝓕 P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, (∫ z, (B t z - B s z) * (Z t z - Z s z) ∂condExpKernel P (𝓕 s) ω) = 0 := by
  let Y := fun z ↦ (B t z - B s z) * (Z t z - Z s z)
  let F := fun z i u ↦ ![B, Z] i (s + u) z - ![B, Z] i s z
  have hm : MeasurableSpace.comap F inferInstance ≤ m := by
    apply Measurable.comap_le
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro u
    exact ((h.filtered i).measurable_eval (s+u)).sub ((h.filtered i).measurable_eval s)
  have hy : Measurable[MeasurableSpace.comap F inferInstance] Y := by
    have hm' : Measurable[MeasurableSpace.comap F inferInstance] F := Measurable.of_comap_le le_rfl
    have he := (show Measurable (fun p : Fin 2 → ℝ≥0 → ℝ ↦
      p 0 (t-s) * p 1 (t-s)) by fun_prop).comp hm'
    simpa [Y, F, Function.comp_def, add_tsub_cancel_of_le hst] using he
  have hi := (memLp_increment h.left_law s t).integrable_mul
    (memLp_increment h.right_law s t)
  have he := condExp_indep_eq hm (𝓕.le s) hy.stronglyMeasurable
    (h.future_independent s).symm
  have h0 : ∫ z, Y z ∂P = 0 := h.integral_increment_mul s t s t
  rw [h0] at he
  exact (condExp_ae_eq_integral_condExpKernel (𝓕.le s) hi).symm.trans he

omit [StandardBorelSpace Ω] in
omit [IsProbabilityMeasure P] in
/-- A rate with a bounded, possibly random, log drift has the same local
mean-square diffusion as its driftless exponential. -/
theorem libor_expansion (x W : ℕ → Ω → ℝ) (a σ C : ℝ) (dt : ℕ → ℝ)
    (hd : ∀ i, 0 < dt i) (ht : Tendsto dt atTop (𝓝[>] 0))
    (hx : ∀ i, Measurable (x i)) (hw : ∀ i, Measurable (W i))
    (hW : ∀ i, Integrable (fun ω ↦ W i ω ^ 2) P ∧ (∫ ω, W i ω ^ 2 ∂P) = dt i)
    (he : ∀ i, Integrable (fun ω ↦ liborErrorBound (σ * W i ω) (C * dt i)) P ∧
      (∫ ω, liborErrorBound (σ * W i ω) (C * dt i) ∂P) = liborErrorMean σ C (dt i))
    (hb : ∀ i, ∀ᵐ ω ∂P, ∃ b, |b| ≤ C * dt i ∧ x i ω = a * Real.exp (σ * W i ω + b)) :
    ∃ f Z : ℕ → Lp ℝ 2 P,
      (∀ i, ∀ᵐ ω ∂P, x i ω - a = Real.sqrt (dt i) * f i ω) ∧
      (∀ i, ∀ᵐ ω ∂P, Z i ω = W i ω / Real.sqrt (dt i)) ∧
      (∀ i, ‖Z i‖ = 1) ∧ Tendsto (fun i ↦ ‖f i - (σ * a) • Z i‖) atTop (𝓝 0) := by
  let r := fun i ω ↦ x i ω - a - σ * a * W i ω
  have hr (i) : (fun ω ↦ r i ω ^ 2) ≤ᵐ[P]
      fun ω ↦ a ^ 2 * liborErrorBound (σ * W i ω) (C * dt i) := by
    filter_upwards [hb i] with ω h
    obtain ⟨b, h₁, h₂⟩ := h
    dsimp [r]
    rw [h₂, show a * Real.exp (σ * W i ω + b) - a - σ * a * W i ω =
      a * (Real.exp (σ * W i ω + b) - 1 - σ * W i ω) by ring, mul_pow]
    exact mul_le_mul_of_nonneg_left (libor_error_sq_le h₁) (sq_nonneg _)
  have hi (i) : Integrable (fun ω ↦ r i ω ^ 2) P := by
    refine ((he i).1.const_mul (a^2)).mono' (by unfold r; fun_prop) ?_
    filter_upwards [hr i] with ω h
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hw' (i) := (memLp_two_iff_integrable_sq (hw i).aestronglyMeasurable).mpr (hW i).1
  have hr' (i) : MemLp (r i) 2 P :=
    (memLp_two_iff_integrable_sq (by unfold r; fun_prop)).mpr (hi i)
  let Z := fun i ↦ (Real.sqrt (dt i))⁻¹ • (hw' i).toLp _
  let R := fun i ↦ (Real.sqrt (dt i))⁻¹ • (hr' i).toLp _
  let f := fun i ↦ R i + (σ * a) • Z i
  have hz (i) : ⇑(Z i) =ᵐ[P] fun ω ↦ W i ω / Real.sqrt (dt i) := by
    filter_upwards [Lp.coeFn_smul (Real.sqrt (dt i))⁻¹ ((hw' i).toLp _),
      (hw' i).coeFn_toLp] with ω h₁ h₂
    unfold Z
    rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, div_eq_inv_mul]
  refine ⟨f, Z, ?_, hz, ?_, ?_⟩
  · intro i
    filter_upwards [hz i, Lp.coeFn_add (R i) ((σ*a) • Z i), Lp.coeFn_smul (σ*a) (Z i),
      Lp.coeFn_smul (Real.sqrt (dt i))⁻¹ ((hr' i).toLp _), (hr' i).coeFn_toLp]
      with ω h₁ h₂ h₃ h₄ h₅
    unfold f
    rw [h₂, Pi.add_apply, h₃, Pi.smul_apply, smul_eq_mul, h₁]
    unfold R
    rw [h₄, Pi.smul_apply, smul_eq_mul, h₅]
    unfold r
    have hp := Real.sqrt_pos.mpr (hd i)
    field_simp
    ring
  · intro i
    have heq : ‖Z i‖ ^ 2 = 1 := by
      rw [lp_two_norm_sq]
      refine (integral_congr_ae ((hz i).pow_const 2)).trans ?_
      simp only [Pi.pow_apply, div_pow, Real.sq_sqrt (hd i).le, integral_div,
        (hW i).2, div_self (hd i).ne']
    nlinarith [norm_nonneg (Z i)]
  · simp only [f, add_sub_cancel_right]
    have hl : Tendsto (fun i ↦ ‖R i‖ ^ 2) atTop (𝓝 0) := by
      have hlim := ((liborErrorMean_limit σ C).comp ht).const_mul (a ^ 2)
      rw [mul_zero] at hlim
      refine squeeze_zero (fun i ↦ sq_nonneg _) (fun i ↦ ?_) hlim
      have hle := integral_mono_ae (hi i) ((he i).1.const_mul (a^2)) (hr i)
      rw [integral_const_mul, (he i).2] at hle
      have heq : ‖(hr' i).toLp _‖ ^ 2 = ∫ ω, r i ω ^ 2 ∂P := by
        rw [lp_two_norm_sq]
        exact integral_congr_ae ((hr' i).coeFn_toLp.pow_const 2)
      simp only [Function.comp_apply, R, norm_smul, norm_inv, Real.norm_eq_abs, div_pow,
        sq_abs, Real.sq_sqrt (hd i).le, heq, ← div_eq_inv_mul, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hle (hd i).le
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hl.sqrt

section Global

open ItoIntegralL2 ItoIntegralBrownian ItoIntegralRiemannBridge QuadraticVariationL2

/-- Exponential rate driven by one Brownian motion with an adapted log drift. -/
noncomputable def liborExpPath (B β : ℝ≥0 → Ω → ℝ) (a σ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  a * Real.exp (σ * B t ω + driftPath β t ω)

/-- The later forward in its own payment measure. -/
noncomputable def liborLater (B : ℝ≥0 → Ω → ℝ) (b τ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  b * Real.exp (τ * B t ω - τ ^ 2 / 2 * t)

/-- Log drift of the earlier forward under the later payment measure. -/
noncomputable def liborLogDrift (B : ℝ≥0 → Ω → ℝ) (b τ ε ρ σ : ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  -σ ^ 2 / 2 - ρ * σ * τ * (ε * liborLater B b τ t ω / (1 + ε * liborLater B b τ t ω))

/-- The earlier forward on the entire time axis under the later payment measure. -/
noncomputable def liborEarlier (B Z : ℝ≥0 → Ω → ℝ) (a b σ τ ε ρ : ℝ) :=
  liborExpPath (correlatedNoise ρ B Z) (liborLogDrift B b τ ε ρ σ) a σ

omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] in
private lemma libor_adapted {β : ℝ≥0 → Ω → ℝ} {C : ℝ} (hB : StronglyAdapted 𝓕 B)
    (ha : StronglyAdapted 𝓕 β) (hc : ∀ ω, Continuous fun s ↦ β s ω)
    (hb : ∀ s ω, |β s ω| ≤ C) (a σ : ℝ) : StronglyAdapted 𝓕 (liborExpPath B β a σ) := by
  intro t
  have hm : StronglyMeasurable[𝓕 t] (driftPath β t) :=
    AdaptedDrift.stronglyAdapted_driftPath ha hc hb t
  exact (measurable_const.mul ((measurable_const.mul (hB t).measurable).add
    hm.measurable).exp).stronglyMeasurable

private theorem libor_local (hB : IsFilteredPreBrownian B 𝓕 P)
    {β : ℝ≥0 → Ω → ℝ} {C : ℝ} (ha : StronglyAdapted 𝓕 β)
    (hc : ∀ ω, Continuous fun s ↦ β s ω) (hb : ∀ s ω, |β s ω| ≤ C)
    (a σ : ℝ) (s : ℝ≥0) (v : ℕ → ℝ≥0) (hv : ∀ i, s < v i)
    (ht : Tendsto v atTop (𝓝[>] s)) :
    let X := liborExpPath B β a σ
    let dt := fun i ↦ (v i : ℝ) - s
    ∀ᵐ ω ∂P, ∃ f W : ℕ → Lp ℝ 2 (condExpKernel P (𝓕 s) ω),
      (∀ i, ∀ᵐ z ∂condExpKernel P (𝓕 s) ω, X (v i) z - X s ω = Real.sqrt (dt i) * f i z) ∧
      (∀ i, ∀ᵐ z ∂condExpKernel P (𝓕 s) ω,
        W i z = (B (v i) z - B s z) / Real.sqrt (dt i)) ∧
      (∀ i, ‖W i‖ = 1) ∧ Tendsto (fun i ↦ ‖f i - (σ * X s ω) • W i‖) atTop (𝓝 0) := by
  intro X dt
  have hX := libor_adapted hB.stronglyAdapted ha hc hb a σ
  have hd (i) : 0 < dt i := sub_pos.mpr (NNReal.coe_lt_coe.mpr (hv i))
  have hdt : Tendsto dt atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hd⟩
    simpa [dt] using (NNReal.continuous_coe.continuousAt.tendsto.comp
      (ht.mono_right nhdsWithin_le_nhds)).sub_const (s : ℝ)
  filter_upwards [condExpKernel_known_real (P := P) (𝓕 := 𝓕) (t := s) (hX s).measurable,
    ae_all_iff.mpr (fun i ↦ libor_step_moments hB (hv i).le σ C)] with ω hω hm
  refine libor_expansion (fun i ↦ X (v i)) (fun i z ↦ B (v i) z - B s z) (X s ω) σ C dt
    hd hdt (fun i ↦ ((hX _).mono (𝓕.le _)).measurable)
    (fun i ↦ (hB.measurable_eval _).sub (hB.measurable_eval _))
    (fun i ↦ (hm i).1) (fun i ↦ (hm i).2) ?_
  intro i
  filter_upwards [hω] with z hz
  refine ⟨_, abs_driftPath_sub_le hc hb (hv i).le z, ?_⟩
  unfold X
  rw [← hz, liborExpPath, liborExpPath, mul_assoc, ← Real.exp_add]
  congr 2
  ring


private theorem libor_cross_normalized (h : IsBrownianFamily ![B, Z] 𝓕 P)
    (ρ : ℝ) {s t : ℝ≥0} (hst : s < t) :
    ∀ᵐ ω ∂P, ∫ z, ((correlatedNoise ρ B Z t z - correlatedNoise ρ B Z s z) /
      Real.sqrt ((t : ℝ) - s)) * ((B t z - B s z) / Real.sqrt ((t : ℝ) - s))
        ∂condExpKernel P (𝓕 s) ω = ρ := by
  have hi := (memLp_increment h.left_law s t).integrable_mul
    (memLp_increment h.right_law s t)
  filter_upwards [libor_step_cross h hst.le, hi.condExpKernel_ae (m := 𝓕 s),
    libor_step_moments h.left hst.le 0 0] with ω he hi hm
  have hp : 0 < (t : ℝ) - s := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
  let K := condExpKernel P (𝓕 s) ω
  calc
    _ = ∫ z, (ρ * (B t z - B s z)^2 +
        orthogonalWeight ρ * ((B t z - B s z) * (Z t z - Z s z))) / ((t : ℝ) - s) ∂K := by
      apply integral_congr_ae
      filter_upwards with z
      rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt hp.le,
        correlatedNoise, linearNoise, linearNoise]
      ring
    _ = _ := by
      erw [integral_div, integral_add (hm.1.1.const_mul ρ) (hi.const_mul (orthogonalWeight ρ)),
        integral_const_mul, integral_const_mul, hm.1.2, he, mul_zero, add_zero,
        mul_div_cancel_right₀ _ hp.ne']

omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] in
private lemma libor_drift_regular (hB : StronglyAdapted 𝓕 B) (hc : ∀ ω, Continuous fun s ↦ B s ω)
    {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) (τ ρ σ : ℝ) :
    let β := liborLogDrift B b τ ε ρ σ
    StronglyAdapted 𝓕 β ∧ (∀ ω, Continuous fun s ↦ β s ω) ∧
      ∀ s ω, |β s ω| ≤ |-σ ^ 2 / 2| + |ρ * σ * τ| := by
  intro β
  have hp (s ω) : 0 < ε * liborLater B b τ s ω := by unfold liborLater; positivity
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have hm := (hB t).measurable
    apply Measurable.stronglyMeasurable
    unfold β liborLogDrift liborLater
    fun_prop
  · intro ω
    have hy : Continuous fun s ↦ liborLater B b τ s ω := by unfold liborLater; fun_prop
    have hx := hy.const_mul ε
    exact continuous_const.sub (continuous_const.mul (hx.div (continuous_const.add hx)
      fun s ↦ (add_pos one_pos (hp s ω)).ne'))
  · intro s ω
    have hh := hp s ω
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_pos (div_pos hh (add_pos one_pos hh))]
    exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (add_pos one_pos hh)).mpr
      (le_add_of_nonneg_left zero_le_one))

/-- Global two-rate construction under the later payment measure. The second
forward is a driftless exponential. The first uses the correlated driver and
the bounded state-dependent log drift. Their conditional diffusion expansion
holds at every deterministic date along every sequence approaching from above. -/
theorem libor_diffusion_of_independent (h : IsBrownianFamily ![B, Z] 𝓕 P)
    (hc : ∀ ω, Continuous fun s ↦ B s ω) (a : ℝ) {b ε ρ : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hρ : |ρ| ≤ 1) (σ τ : ℝ)
    (s : ℝ≥0) (v : ℕ → ℝ≥0) (hv : ∀ i, s < v i) (ht : Tendsto v atTop (𝓝[>] s)) :
    let X := liborEarlier B Z a b σ τ ε ρ
    let Y := liborLater B b τ
    ∀ᵐ ω ∂P, HasLiborDiffusion (condExpKernel P (𝓕 s) ω)
      (fun i ↦ X (v i)) (fun i ↦ Y (v i)) (X s ω) (Y s ω)
      (fun i ↦ (v i : ℝ) - s) ρ σ τ := by
  obtain ⟨ha, hcont, hbd⟩ := libor_drift_regular h.left.stronglyAdapted hc hb hε τ ρ σ
  have hx := libor_local (h.correlated_brownian hρ) ha hcont hbd a σ s v hv ht
  have hy := libor_local h.left (β := fun _ _ ↦ -τ ^ 2 / 2)
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const)
    (C := |-τ ^ 2 / 2|) (fun _ _ ↦ le_rfl) b τ s v hv ht
  have he : liborExpPath B (fun _ _ ↦ -τ ^ 2 / 2) b τ = liborLater B b τ := by
    funext t ω
    rw [liborExpPath, driftPath, setIntegral_const, smul_eq_mul, measureReal_def,
      timeMeasure_Ioc, NNReal.coe_zero, sub_zero, ENNReal.toReal_ofReal t.coe_nonneg, liborLater]
    congr 2
    ring
  rw [he] at hy
  filter_upwards [hx, hy, ae_all_iff.mpr (fun i ↦ libor_cross_normalized h ρ (hv i))]
    with ω h₁ h₂ heq
  obtain ⟨f, U, hf, hu, hU, hl⟩ := h₁
  obtain ⟨g, V, hg, hw, hV, hm⟩ := h₂
  refine ⟨f, g, U, V, hf, hg, hU, hV, ?_, hl, hm⟩
  intro i
  rw [inner_eq_integral_mul, ← heq i]
  apply integral_congr_ae
  filter_upwards [hu i, hw i] with z h₁ h₂
  rw [h₁, h₂]


omit [StandardBorelSpace Ω] in
/-- The later rate is a true martingale on the entire time axis. -/
theorem liborLater_martingale (h : IsFilteredPreBrownian B 𝓕 P) (b τ : ℝ) :
    Martingale (liborLater B b τ) 𝓕 P := by
  have he : liborLater B b τ =
      b • (fun t ω ↦ Real.exp (τ * B t ω - τ ^ 2 * (t : ℝ≥0) / 2)) := by
    funext t ω
    simp only [liborLater, Pi.smul_apply, smul_eq_mul]
    ring_nf
  rw [he]
  exact (IsFilteredPreBrownian.waldExponential_isMartingale (X := B) (𝓕 := 𝓕)
    (P := P) τ).smul b

omit [StandardBorelSpace Ω] in
/-- The two positive continuous adapted rates satisfy the integrated log
equations simultaneously, with initial levels `a` and `b`. -/
theorem libor_global_paths (h : IsBrownianFamily ![B, Z] 𝓕 P)
    (hc : ∀ ω, Continuous fun s ↦ B s ω) (hz : ∀ ω, Continuous fun s ↦ Z s ω)
    {a b ε ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (hρ : |ρ| ≤ 1) (σ τ : ℝ) :
    let X := liborEarlier B Z a b σ τ ε ρ
    let Y := liborLater B b τ
    StronglyAdapted 𝓕 X ∧ Martingale Y 𝓕 P ∧
      ∀ᵐ ω ∂P, X 0 ω = a ∧ Y 0 ω = b ∧ Continuous (fun t ↦ X t ω) ∧
        Continuous (fun t ↦ Y t ω) ∧ ∀ t, 0 < X t ω ∧ 0 < Y t ω ∧
          Real.log (X t ω) = Real.log a + σ * correlatedNoise ρ B Z t ω +
            driftPath (liborLogDrift B b τ ε ρ σ) t ω ∧
          Real.log (Y t ω) = Real.log b + τ * B t ω - τ ^ 2 / 2 * t := by
  intro X Y
  obtain ⟨had, hcont, hbd⟩ := libor_drift_regular h.left.stronglyAdapted hc hb hε τ ρ σ
  refine ⟨libor_adapted (h.correlated_brownian hρ).stronglyAdapted had hcont hbd a σ,
    liborLater_martingale h.left b τ, ?_⟩
  filter_upwards [h.left_law.eval_zero_ae_eq_zero, h.right_law.eval_zero_ae_eq_zero]
    with ω h₁ h₂
  have hd := continuous_driftPath hcont hbd ω
  refine ⟨?_, ?_, ?_, ?_, fun t ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · simp [X, liborEarlier, liborExpPath, correlatedNoise, linearNoise, driftPath, h₁, h₂]
  · simp [Y, liborLater, h₁]
  · unfold X liborEarlier liborExpPath correlatedNoise linearNoise
    fun_prop
  · unfold Y liborLater
    fun_prop
  · exact mul_pos ha (Real.exp_pos _)
  · exact mul_pos hb (Real.exp_pos _)
  · unfold X
    rw [liborEarlier, liborExpPath, Real.log_mul ha.ne'
      (Real.exp_pos _).ne', Real.log_exp, add_assoc]
  · unfold Y
    rw [liborLater, Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring

/-- Conditional covariance of the constructed pair per unit time, from
independent Brownian drivers without a local covariance assumption. -/
theorem libor_global_covariance (h : IsBrownianFamily ![B, Z] 𝓕 P)
    (hc : ∀ ω, Continuous fun s ↦ B s ω) (a : ℝ) {b ε ρ : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hρ : |ρ| ≤ 1) (σ τ : ℝ)
    (s : ℝ≥0) (v : ℕ → ℝ≥0) (hv : ∀ i, s < v i) (ht : Tendsto v atTop (𝓝[>] s)) :
    let X := liborEarlier B Z a b σ τ ε ρ
    let Y := liborLater B b τ
    ∀ᵐ ω ∂P, let K := condExpKernel P (𝓕 s) ω
      Tendsto (fun i ↦ ((∫ z, X (v i) z * Y (v i) z ∂K) -
        (∫ z, X (v i) z ∂K) * Y s ω) / ((v i : ℝ) - s)) atTop
        (𝓝 (ρ * σ * τ * X s ω * Y s ω)) := by
  intro X Y
  have hm := liborLater_martingale h.left b τ
  have hy := ae_all_iff.mpr (fun i ↦ (condExp_ae_eq_integral_condExpKernel
    (𝓕.le s) (hm.integrable (v i))).symm.trans (hm.condExp_ae_eq (hv i).le))
  filter_upwards [libor_diffusion_of_independent h hc a hb hε hρ σ τ s v hv ht, hy]
    with ω hx hω
  exact hx.covariance (fun i ↦ sub_pos.mpr (NNReal.coe_lt_coe.mpr (hv i))) hω

end Global


end MathFinLib.Contracts
