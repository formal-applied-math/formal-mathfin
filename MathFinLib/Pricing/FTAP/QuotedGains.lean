/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.TradedGainsSubmodule
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Discrete trading with static quotes

Bounded predictable stock holdings generate the existing submodule of dynamic gains.
Adding the net payoffs of a family of quoted terminal claims permits a finite static
portfolio, even when the menu of claims is infinite. On a finite state space with full
physical support, no arbitrage in the combined gains is equivalent to existence of an
equivalent martingale measure that respects every quote.

## Main definitions

* `quotedGainsSubmodule` consists of dynamic gains and finite static positions.
* `quoteCalibratedMartingaleMeasures` consists of EMMs pricing the whole quote family.

## Main results

* `mem_quotedGainsSubmodule_iff` exposes the predictable holdings and the static positions.
* `ftap_finite_quotedGains` gives the first FTAP with quotes.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §1.2 and §7.4.

## Tags

static quotes, semistatic trading, calibrated martingale measure, finite-state FTAP,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω F κ : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {𝓕 : Filtration ℕ mΩ} {S : ℕ → Ω → F} {T : ℕ} {P Q : Measure Ω}
  {H : κ → Ω → ℝ} {p : κ → ℝ}

/-- Dynamic trading together with finite positions in claims bought or sold at the quotes `p`. -/
noncomputable def quotedGainsSubmodule (𝓕 : Filtration ℕ mΩ) (S : ℕ → Ω → F) (T : ℕ)
    (H : κ → Ω → ℝ) (p : κ → ℝ) : Submodule ℝ (Ω → ℝ) :=
  tradedGainsSubmodule 𝓕 S T ⊔ Submodule.span ℝ (Set.range fun k ω ↦ H k ω - p k)

/-- The gain of a bounded predictable strategy plus the net payoff of a finite static position. -/
theorem mem_quotedGainsSubmodule_iff {g : Ω → ℝ} :
    g ∈ quotedGainsSubmodule 𝓕 S T H p ↔
      ∃ (φ : ℕ → Ω → F) (θ : κ →₀ ℝ), (∀ n < T, StronglyMeasurable[𝓕 n] (φ (n + 1))) ∧
        (∃ K : ℝ, ∀ n ≤ T, ∀ ω, ‖φ n ω‖ ≤ K) ∧
        g = fun ω ↦ martingaleTransform φ S T ω + ∑ k ∈ θ.support, θ k * (H k ω - p k) := by
  classical
  unfold quotedGainsSubmodule
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨φ, hφ, hb, rfl⟩, _, hs, rfl⟩
    obtain ⟨θ, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
    refine ⟨φ, θ, hφ, hb, funext fun ω ↦ ?_⟩
    simp only [Pi.add_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · rintro ⟨φ, θ, hφ, hb, rfl⟩
    refine ⟨_, martingaleTransform_mem_tradedGains hφ hb, _,
      Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨θ, rfl⟩, funext fun ω ↦ ?_⟩
    simp only [Pi.add_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Each quoted contract can be held once with no dynamic position. -/
theorem quote_sub_price_mem_quotedGainsSubmodule (k : κ) :
    (fun ω ↦ H k ω - p k) ∈ quotedGainsSubmodule 𝓕 S T H p :=
  Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self k))

variable [CompleteSpace F]

/-- Equivalent martingale measures under which each quoted claim is integrable and worth
its quote. -/
def quoteCalibratedMartingaleMeasures (𝓕 : Filtration ℕ mΩ) (P : Measure Ω)
    (S : ℕ → Ω → F) (T : ℕ) (H : κ → Ω → ℝ) (p : κ → ℝ) : Set (Measure Ω) :=
  {Q | IsEMM 𝓕 P S T Q ∧ ∀ k, Integrable (H k) Q ∧ (∫ ω, H k ω ∂Q) = p k}

section Finite

variable [Finite Ω] [MeasurableSingletonClass Ω]

/-- With an adapted price and an equivalent probability, calibration is precisely the
zero-mean condition on dynamic and static gains. -/
theorem mem_quoteCalibratedMartingaleMeasures_iff_integral_eq_zero
    (hS : ∀ n ≤ T, StronglyMeasurable[𝓕 n] (S n)) (hQ : IsEquivProbMeasure P Q) :
    Q ∈ quoteCalibratedMartingaleMeasures 𝓕 P S T H p ↔
      ∀ g ∈ quotedGainsSubmodule 𝓕 S T H p, (∫ ω, g ω ∂Q) = 0 := by
  have := hQ.isProb
  have hquote (k : κ) :
      (∫ ω, (H k ω - p k) ∂Q) = (∫ ω, H k ω ∂Q) - p k := by
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_const,
      probReal_univ, one_smul]
  constructor
  · rintro ⟨hM, hH⟩ g hg
    obtain ⟨φ, θ, hφ, hb, rfl⟩ := mem_quotedGainsSubmodule_iff.mp hg
    have hd := hM.integrable_and_integral_gains (martingaleTransform_mem_tradedGains hφ hb)
    rw [integral_add hd.1 Integrable.of_finite, hd.2, zero_add, integral_finsetSum]
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [integral_const_mul, hquote, (hH k).2, sub_self, mul_zero]
    · exact fun _ _ ↦ Integrable.of_finite
  · intro h
    refine ⟨(isEMM_iff_integral_tradedGainsSubmodule_eq_zero hS hQ).mpr
      (fun g hg ↦ h g (Submodule.mem_sup_left hg)), fun k ↦ ⟨Integrable.of_finite, ?_⟩⟩
    have hk := h _ (quote_sub_price_mem_quotedGainsSubmodule (𝓕 := 𝓕) (S := S) (T := T) k)
    rwa [hquote, sub_eq_zero] at hk

/-- An equivalent calibrated law precludes arbitrage in the joint gain submodule. -/
theorem noArbitrage_quotedGains_of_calibrated
    (hQ : Q ∈ quoteCalibratedMartingaleMeasures 𝓕 P S T H p) :
    ∀ g ∈ quotedGainsSubmodule 𝓕 S T H p, 0 ≤ᵐ[P] g → g =ᵐ[P] 0 := by
  intro g hg hnonneg
  have := hQ.1.isProb
  have hz := (mem_quoteCalibratedMartingaleMeasures_iff_integral_eq_zero
    (fun _ hn ↦ hQ.1.adapted hn) hQ.1.toIsEquivProbMeasure).mp hQ g hg
  exact hQ.1.ac'.ae_le
    ((integral_eq_zero_iff_of_nonneg_ae (hQ.1.ac.ae_le hnonneg) Integrable.of_finite).mp hz)

end Finite

section Vectors

variable [Fintype Ω] [MeasurableSingletonClass Ω]

/-- Every strictly positive pricing vector for the quoted gains induces an EMM with those
state weights and with all the quoted moments. -/
theorem exists_quoteCalibratedMartingaleMeasures_of_pricingProbVector
    (hS : ∀ n ≤ T, StronglyMeasurable[𝓕 n] (S n)) (hP : ∀ ω, 0 < P {ω})
    {q : Ω → ℝ} (hq : q ∈ pricingProbVectorsForGains (quotedGainsSubmodule 𝓕 S T H p))
    (hpos : ∀ ω, 0 < q ω) :
    ∃ Q ∈ quoteCalibratedMartingaleMeasures 𝓕 P S T H p, ∀ ω, Q.real {ω} = q ω := by
  obtain ⟨R, hR, hr⟩ := exists_isEMM_real_singleton_tradedGainsSubmodule hS hP hpos hq.2.1
    fun g hg ↦ hq.2.2 g (Submodule.mem_sup_left hg)
  have := hR.isProb
  have hval : (fun ω ↦ R.real {ω}) = q := funext hr
  refine ⟨R, (mem_quoteCalibratedMartingaleMeasures_iff_integral_eq_zero hS
    hR.toIsEquivProbMeasure).mpr ?_, hr⟩
  exact real_singleton_mem_pricingProbVectorsForGains_iff.mp (hval.symm ▸ hq)

/-- Singleton weights of an EMM pricing all the quotes give a pricing vector for the
joint gain submodule. -/
theorem mem_pricingProbVectorsForGains_of_quoteCalibrated
    (hQ : Q ∈ quoteCalibratedMartingaleMeasures 𝓕 P S T H p) :
    (fun ω ↦ Q.real {ω}) ∈ pricingProbVectorsForGains (quotedGainsSubmodule 𝓕 S T H p) := by
  have := hQ.1.isProb
  exact real_singleton_mem_pricingProbVectorsForGains_iff.mpr
    ((mem_quoteCalibratedMartingaleMeasures_iff_integral_eq_zero
      (fun _ hn ↦ hQ.1.adapted hn) hQ.1.toIsEquivProbMeasure).mp hQ)

end Vectors

/-- The first FTAP on a finite, full-support state space with an arbitrary menu of static quotes.
A single equivalent martingale measure calibrates all claims in the menu. -/
theorem ftap_finite_quotedGains [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure P]
    (hS : ∀ n ≤ T, StronglyMeasurable[𝓕 n] (S n)) (hP : ∀ ω, 0 < P {ω}) :
    (∀ g ∈ quotedGainsSubmodule 𝓕 S T H p, 0 ≤ᵐ[P] g → g =ᵐ[P] 0) ↔
      (quoteCalibratedMartingaleMeasures 𝓕 P S T H p).Nonempty := by
  refine ⟨fun hNA ↦ ?_, fun ⟨_, hQ⟩ ↦ noArbitrage_quotedGains_of_calibrated hQ⟩
  let _ := Fintype.ofFinite Ω
  let _ := nonempty_of_isProbabilityMeasure P
  have horder (g : Ω → ℝ) (hg : g ∈ quotedGainsSubmodule 𝓕 S T H p) (hge : 0 ≤ g) : g = 0 :=
    funext ((ae_iff_forall_of_singleton_ne_zero (fun ω ↦ (hP ω).ne')).mp
      (hNA g hg (Filter.Eventually.of_forall hge)))
  obtain ⟨q, hq, hpos⟩ := exists_pos_mem_pricingProbVectorsForGains horder
  obtain ⟨Q, hQ, -⟩ := exists_quoteCalibratedMartingaleMeasures_of_pricingProbVector hS hP hq hpos
  exact ⟨Q, hQ⟩

end MathFinLib
