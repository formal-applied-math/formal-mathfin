/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue
-/
module

public import MathFin.Models.Rates.Caplet
public import MathFin.Probability.Martingales.MartingaleSetIntegral

/-!
# Forward LIBOR under the payment-date measure

The discounted forward on an event known before fixing has a time-independent
integral. Its two terms are the discount factors at fixing and payment.

## Main definitions

* `forwardLibor`: the bond-implied rate observed at the earlier of the current time and fixing.

## Main results

* `martingale_forwardLibor`: the bond-implied rate stopped at fixing is a martingale
  under the forward measure of the payment date.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models*][BrigoMercurio2006], ch. 6

## Tags

LIBOR, forward measure, caplet, MSC 91G30, JEL E43
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace MathFin.Contracts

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

end MathFin.Contracts
