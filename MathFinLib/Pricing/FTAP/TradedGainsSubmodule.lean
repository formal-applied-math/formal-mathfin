/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.FTAPDiscrete
public import MathFinLib.Pricing.FTAP.FTAPMultiState
public import MathFinLib.Pricing.FTAP.PricingProbVectorsForGains

/-!
# The subspace of traded gains in discrete time

Bounded predictable trading gains form a real subspace. An adapted integrable discounted
price process is a martingale up to the horizon whenever every traded gain has mean zero.
Trading a fixed vector of holdings on one event for one period tests the set-integral
identity for that step. This characterisation gives the finite-state first FTAP for vector prices.

## Main definitions

* `tradedGainsSubmodule` equips the existing set `tradedGains` with its subspace operations.
* `emmPriceRange` collects the expectations of a discounted claim under the EMMs.

## Main results

* `martingale_min_of_integral_tradedGainsSubmodule_eq_zero_of_integrable`
* `martingale_min_of_integral_tradedGainsSubmodule_eq_zero`
* `isEMM_iff_integral_tradedGainsSubmodule_eq_zero`
* `ftap_finite_tradedGains`
* `gainsSubspace_eq_tradedGainsSubmodule`

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §5.2.

## Tags

predictable strategy, traded gains, economic arbitrage, equivalent martingale measure,
finite-state FTAP, MSC 91G20, MSC 60G42, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The traded gains of bounded predictable strategies as a submodule of real claims. -/
noncomputable def tradedGainsSubmodule (𝓕 : Filtration ℕ mΩ) (S : ℕ → Ω → F) (T : ℕ) :
    Submodule ℝ (Ω → ℝ) where
  carrier := tradedGains 𝓕 S T
  zero_mem' := by
    refine ⟨0, fun _ _ ↦ stronglyMeasurable_zero, ⟨0, fun _ _ _ ↦ by simp⟩, ?_⟩
    funext ω
    simp [martingaleTransform]
  add_mem' := by
    rintro _ _ ⟨φ, hφ, ⟨K, hK⟩, rfl⟩ ⟨ψ, hψ, ⟨L, hL⟩, rfl⟩
    refine ⟨φ + ψ, fun t ht ↦ (hφ t ht).add (hψ t ht), ⟨K + L, fun n hn ω ↦ ?_⟩, ?_⟩
    · exact (norm_add_le _ _).trans (add_le_add (hK n hn ω) (hL n hn ω))
    · funext ω
      simp [martingaleTransform, inner_add_left, Finset.sum_add_distrib]
  smul_mem' := by
    rintro a _ ⟨φ, hφ, ⟨K, hK⟩, rfl⟩
    refine ⟨a • φ, fun t ht ↦ (hφ t ht).const_smul a, ⟨‖a‖ * K, fun n hn ω ↦ ?_⟩, ?_⟩
    · simpa only [Pi.smul_apply, norm_smul] using
        mul_le_mul_of_nonneg_left (hK n hn ω) (norm_nonneg a)
    · funext ω
      simp [martingaleTransform, real_inner_smul_left, Finset.mul_sum]

@[simp] theorem mem_tradedGainsSubmodule {𝓕 : Filtration ℕ mΩ} {S : ℕ → Ω → F} {T : ℕ}
    {g : Ω → ℝ} : g ∈ tradedGainsSubmodule 𝓕 S T ↔ g ∈ tradedGains 𝓕 S T :=
  Iff.rfl

/-- The expectations of a claim under the equivalent martingale measures of the market. On a
finite state space the claim is integrable under every such measure. -/
noncomputable def emmPriceRange [CompleteSpace F] (𝓕 : Filtration ℕ mΩ) (P : Measure Ω)
    (S : ℕ → Ω → F) (T : ℕ) (X : Ω → ℝ) : Set ℝ :=
  (fun Q ↦ ∫ ω, X ω ∂Q) '' {Q | IsEMM 𝓕 P S T Q}

/-- Finite state-space claim values under equivalent martingale measures are bounded from above
and below by bounds on the state payoffs. -/
theorem emmPriceRange_bounded [CompleteSpace F] [Finite Ω] [MeasurableSingletonClass Ω]
    (𝓕 : Filtration ℕ mΩ) (P : Measure Ω) (S : ℕ → Ω → F) (T : ℕ) (X : Ω → ℝ) :
    BddBelow (emmPriceRange 𝓕 P S T X) ∧ BddAbove (emmPriceRange 𝓕 P S T X) := by
  obtain ⟨l, hl⟩ := (Set.finite_range X).bddBelow
  obtain ⟨u, hu⟩ := (Set.finite_range X).bddAbove
  constructor
  · refine ⟨l, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    have := hQ.isProb
    simpa using integral_mono (μ := Q) (integrable_const l) Integrable.of_finite
      (fun ω ↦ hl (Set.mem_range_self ω))
  · refine ⟨u, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    have := hQ.isProb
    simpa using integral_mono (μ := Q) Integrable.of_finite (integrable_const u)
      (fun ω ↦ hu (Set.mem_range_self ω))

section Martingale

variable [CompleteSpace F] {𝓕 : Filtration ℕ mΩ} {S : ℕ → Ω → F} {T : ℕ}
  {P Q : Measure Ω}

/-- Zero value for all traded gains makes an adapted, integrable price a martingale up to the
horizon. Single-period indicator holdings recover the martingale set-integral identities. -/
theorem martingale_min_of_integral_tradedGainsSubmodule_eq_zero_of_integrable [IsFiniteMeasure Q]
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) (hI : ∀ t ≤ T, Integrable (S t) Q)
    (hFair : ∀ g ∈ tradedGainsSubmodule 𝓕 S T, ∫ ω, g ω ∂Q = 0) :
    Martingale (fun t ↦ S (min t T)) 𝓕 Q := by
  classical
  refine martingale_min_of_condExp_succ hS hI fun t ht ↦ ?_
  have hi₀ := hI t ht.le
  have hi₁ := hI (t + 1) ht
  refine ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le t) hi₁
    (fun _ _ _ ↦ hi₀.integrableOn) (fun A hA _ ↦ ?_) (hS t ht.le).aestronglyMeasurable
  let Δ : Ω → F := fun ω ↦ S (t + 1) ω - S t ω
  have hzero : ∫ ω in A, Δ ω ∂Q = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).1
    let v := ∫ ω in A, Δ ω ∂Q
    change ⟪v, ∫ ω in A, Δ ω ∂Q⟫_ℝ = 0
    let φ : ℕ → Ω → F := fun n ↦ if n = t + 1 then A.indicator (fun _ ↦ v) else 0
    have hpred (n : ℕ) (_ : n < T) : StronglyMeasurable[𝓕 n] (φ (n + 1)) := by
      by_cases h : n = t
      · subst n
        simpa [φ] using (stronglyMeasurable_const (b := v)).indicator hA
      · simp [φ, h, stronglyMeasurable_zero]
    have hbdd : ∃ K : ℝ, ∀ n ≤ T, ∀ ω, ‖φ n ω‖ ≤ K := by
      refine ⟨‖v‖, fun n _ ω ↦ ?_⟩
      by_cases hω : ω ∈ A <;> by_cases hn : n = t + 1 <;> simp [φ, hω, hn]
    have hgain : martingaleTransform φ S T =
        A.indicator (fun ω ↦ ⟪v, Δ ω⟫_ℝ) := by
      funext ω
      rw [martingaleTransform, Finset.sum_eq_single_of_mem t (Finset.mem_range.mpr ht)]
      · by_cases hω : ω ∈ A <;> simp [φ, Δ, hω]
      · intro j _ hj
        simp [φ, hj]
    have h := hFair _ (martingaleTransform_mem_tradedGains hpred hbdd)
    rw [hgain, integral_indicator (𝓕.le t A hA)] at h
    exact ((innerSL ℝ v).integral_comp_comm
      (μ := Q.restrict A) (φ := Δ) ((hi₁.sub hi₀).integrableOn)).symm.trans h
  rw [show (∫ ω in A, Δ ω ∂Q) =
    (∫ ω in A, S (t + 1) ω ∂Q) - ∫ ω in A, S t ω ∂Q from
    integral_sub hi₁.integrableOn hi₀.integrableOn] at hzero
  exact (sub_eq_zero.mp hzero).symm

variable [Finite Ω] [MeasurableSingletonClass Ω]

/-- On a finite state space, integrability of the price is automatic. -/
theorem martingale_min_of_integral_tradedGainsSubmodule_eq_zero [IsFiniteMeasure Q]
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t))
    (hFair : ∀ g ∈ tradedGainsSubmodule 𝓕 S T, ∫ ω, g ω ∂Q = 0) :
    Martingale (fun t ↦ S (min t T)) 𝓕 Q :=
  martingale_min_of_integral_tradedGainsSubmodule_eq_zero_of_integrable hS
    (fun _ _ ↦ Integrable.of_finite) hFair

/-- Given equivalence with the reference law, zero pricing of all traded gains characterises an
equivalent martingale measure on a finite state space. -/
theorem isEMM_iff_integral_tradedGainsSubmodule_eq_zero
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) (hQ : IsEquivProbMeasure P Q) :
    IsEMM 𝓕 P S T Q ↔ ∀ g ∈ tradedGainsSubmodule 𝓕 S T, ∫ ω, g ω ∂Q = 0 := by
  have := hQ.isProb
  exact ⟨fun h _ hg ↦ (h.integrable_and_integral_gains hg).2,
    fun hFair ↦ ⟨hQ, martingale_min_of_integral_tradedGainsSubmodule_eq_zero hS hFair⟩⟩

end Martingale

section FiniteFTAP

variable [Fintype Ω] [MeasurableSingletonClass Ω] [CompleteSpace F]
  {𝓕 : Filtration ℕ mΩ} {S : ℕ → Ω → F} {T : ℕ} {P : Measure Ω}

/-- A positive normalised weight vector that annihilates the traded gains gives an EMM with those
singleton masses. -/
theorem exists_isEMM_real_singleton_tradedGainsSubmodule
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) (hP : ∀ ω, 0 < P {ω})
    {q : Ω → ℝ} (hq : ∀ ω, 0 < q ω) (hsum : ∑ ω, q ω = 1)
    (hFair : ∀ g ∈ tradedGainsSubmodule 𝓕 S T, ∑ ω, q ω * g ω = 0) :
    ∃ Q, IsEMM 𝓕 P S T Q ∧ ∀ ω, Q.real {ω} = q ω := by
  obtain ⟨Q, hQprob, hmass⟩ := exists_isProbabilityMeasure_real_singleton hq hsum
  have hQpos (ω : Ω) : 0 < Q {ω} :=
    pos_iff_ne_zero.2 fun h ↦ (hq ω).ne' (by simpa [measureReal_def, h] using (hmass ω).symm)
  have hQP : Q ≪ P := fun s hs ↦ by rw [eq_empty_of_pos_singleton hP hs, measure_empty]
  have hPQ : P ≪ Q := fun s hs ↦ by rw [eq_empty_of_pos_singleton hQpos hs, measure_empty]
  refine ⟨Q, (isEMM_iff_integral_tradedGainsSubmodule_eq_zero hS ⟨hQprob, hQP, hPQ⟩).2 ?_, hmass⟩
  intro g hg
  rw [integral_fintype Integrable.of_finite]
  simpa only [hmass, smul_eq_mul] using hFair g hg

/-- Singleton masses of an equivalent martingale measure price every traded gain at zero. -/
theorem IsEMM.mem_pricingProbVectorsForGains {Q : Measure Ω} (hQ : IsEMM 𝓕 P S T Q) :
    (fun ω ↦ Q.real {ω}) ∈ pricingProbVectorsForGains (tradedGainsSubmodule 𝓕 S T) := by
  have := hQ.isProb
  refine ⟨fun _ ↦ measureReal_nonneg, by simp, fun g hg ↦ ?_⟩
  simpa only [integral_fintype (hQ.integrable_and_integral_gains hg).1, smul_eq_mul] using
    (hQ.integrable_and_integral_gains hg).2

omit [Fintype Ω] [MeasurableSingletonClass Ω] [CompleteSpace F] in
/-- An equivalent martingale measure assigns positive mass to every state charged by
the physical law. -/
theorem IsEMM.positive_state_weights {Q : Measure Ω} (hQ : IsEMM 𝓕 P S T Q)
    (hP : ∀ ω, 0 < P {ω}) (ω : Ω) : 0 < Q.real {ω} :=
  have := hQ.isProb
  ENNReal.toReal_pos (fun h ↦ (hP ω).ne' (hQ.ac' h)) (measure_ne_top _ _)

omit [Fintype Ω] in
/-- The finite-state first FTAP for an adapted discounted price in a real Hilbert space. -/
theorem ftap_finite_tradedGains [Finite Ω] [Nonempty Ω]
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) (hP : ∀ ω, 0 < P {ω}) :
    NoArbitrage 𝓕 P S T ↔ ∃ Q, IsEMM 𝓕 P S T Q := by
  refine ⟨fun hNA ↦ ?_, fun ⟨_, hQ⟩ ↦ hQ.noArbitrage⟩
  cases nonempty_fintype Ω
  have hdisj (g : Ω → ℝ) (hge : ∀ ω, 0 ≤ g ω) (hsum : ∑ ω, g ω = 1) :
      g ∉ tradedGainsSubmodule 𝓕 S T := by
    intro hg
    obtain ⟨φ, hφ, hK, rfl⟩ := mem_tradedGainsSubmodule.mp hg
    have hz := hNA φ hφ hK (Filter.Eventually.of_forall hge)
    have hz' := (ae_iff_forall_of_singleton_ne_zero (fun ω ↦ (hP ω).ne')).1 hz
    simp [hz'] at hsum
  obtain ⟨q, hq, hFair⟩ := exists_pos_dual_of_disjoint_stdSimplex
    (tradedGainsSubmodule 𝓕 S T) hdisj
  have hpos : 0 < ∑ ω, q ω := Finset.sum_pos (fun ω _ ↦ hq ω) Finset.univ_nonempty
  have hnorm : ∑ ω, q ω / (∑ ν, q ν) = 1 := by
    rw [← Finset.sum_div, div_self hpos.ne']
  refine (exists_isEMM_real_singleton_tradedGainsSubmodule hS hP
    (fun ω ↦ div_pos (hq ω) hpos) hnorm fun g hg ↦ ?_).imp fun _ h ↦ h.1
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, hFair g hg, zero_div]

end FiniteFTAP

section Scalar

variable [Finite Ω] (𝓕 : Filtration ℕ mΩ) (S : ℕ → Ω → ℝ) (T : ℕ)

/-- On a finite state space, the scalar span of predictable increment indicators equals the
submodule of traded gains. The converse inclusion expands each holding over its finite range. -/
theorem gainsSubspace_eq_tradedGainsSubmodule :
    gainsSubspace 𝓕 S T = tradedGainsSubmodule 𝓕 S T := by
  classical
  cases nonempty_fintype Ω
  apply le_antisymm
  · intro g hg
    obtain ⟨φ, hφ, rfl⟩ := mem_gains_imp_predictable 𝓕 S T hg
    exact martingaleTransform_mem_tradedGains (fun t _ ↦ hφ t) (exists_bound_horizon T φ)
  · intro g hg
    obtain ⟨φ, hφ, _, rfl⟩ := mem_tradedGainsSubmodule.mp hg
    let V (t : ℕ) := Finset.univ.image (φ (t + 1))
    let A (t : ℕ) (a : ℝ) := {ω | φ (t + 1) ω = a}
    have heq :
        martingaleTransform φ S T =
          ∑ t ∈ Finset.range T, ∑ a ∈ V t, a • incrementIndicator S t (A t a) := by
      funext ω
      rw [martingaleTransform_real, Finset.sum_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (φ (t + 1) ω)
        (Finset.mem_image_of_mem _ (Finset.mem_univ ω))]
      · simp [incrementIndicator, A]
      · intro a _ ha
        simp [incrementIndicator, A, Ne.symm ha]
    rw [heq]
    refine Submodule.sum_mem _ fun t ht ↦ Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ a (Submodule.subset_span ⟨t, Finset.mem_range.mp ht, A t a, ?_, rfl⟩)
    exact (hφ t (Finset.mem_range.mp ht)).measurable (measurableSet_singleton a)

end Scalar

end MathFinLib
