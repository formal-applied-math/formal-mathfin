/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.AffineChange
public import MathFinLib.Probability.Martingales.MartingaleFrozen
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Perturbing a martingale law

A bounded random variable with mean zero and zero moments against all elementary trades
can be used to tilt a martingale probability. The new law is equivalent and preserves the
martingale identities over the same time interval. Agreement on the information revealing the
variable already forces it to vanish almost surely.

## Main results

* `Martingale.setIntegral_smul_sub_eq_zero` tests one martingale increment against a bounded
  position on a past event.
* `Martingale.affineTilt`: a small affine change of measure whose direction is orthogonal to
  every increment on every past event preserves a martingale.
* `Martingale.ae_eq_zero_of_unique_of_setIntegral_smul_sub_eq_zero` rules out any nonzero
  bounded perturbation orthogonal to cash and those trades under a unique martingale law.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance*][FollmerSchied], Chapter 5

## Tags

martingale, change of measure, completeness, JEL G13, MSC 60G42
-/

@[expose] public section

open MathFinLib

namespace MeasureTheory

variable {Ω E : Type*} {I m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {𝓕 : Filtration ℕ m}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → E}

/-- If a perturbation is observable at the start of a period it already has zero
moments against that period's martingale increments. -/
theorem Martingale.setIntegral_smul_sub_eq_zero (hM : Martingale S 𝓕 P)
    {t : ℕ} {z : Ω → ℝ} (hz : StronglyMeasurable[𝓕 t] z)
    (hb : ∃ C : ℝ, ∀ ω, ‖z ω‖ ≤ C) {A : Set Ω} (hA : MeasurableSet[𝓕 t] A) :
    (∫ ω in A, z ω • (S (t + 1) ω - S t ω) ∂P) = 0 := by
  obtain ⟨C, hC⟩ := hb
  have hi : Integrable (S (t + 1) - S t) P := (hM.integrable _).sub (hM.integrable _)
  have hz' := hi.bdd_smul C (hz.mono (𝓕.le t)).aestronglyMeasurable (ae_of_all _ hC)
  have he : P[S (t + 1) - S t | 𝓕 t] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (hM.integrable (t + 1)) (hM.integrable t) (𝓕 t),
      hM.condExp_ae_eq t.le_succ] with ω hs hω
    rw [hs, Pi.sub_apply, hω,
      condExp_of_stronglyMeasurable (𝓕.le t) (hM.1 t) (hM.integrable t), sub_self, Pi.zero_apply]
  have he' : P[z • (S (t + 1) - S t) | 𝓕 t] =ᵐ[P] 0 := by
    refine (condExp_smul_of_aestronglyMeasurable_left hz.aestronglyMeasurable hz' hi).trans ?_
    filter_upwards [he] with ω hω
    simp [hω]
  change (∫ ω in A, (z • (S (t + 1) - S t)) ω ∂P) = 0
  rw [← setIntegral_condExp (𝓕.le t) hz' hA]
  exact integral_eq_zero_of_ae (ae_restrict_of_ae he')

omit [IsProbabilityMeasure P] in
/-- **A small affine change of measure preserves a martingale whose increments its direction does
not see.** If `∫_A z (X_{t+1} − X_t) dP = 0` for every date `t` and every `A ∈ 𝓕_t`, then `X` stays
a martingale under the density `1 + ε z`. The direction need not have mean zero: total mass plays
no part in the martingale property. -/
theorem Martingale.affineTilt [IsFiniteMeasure P] {X : ℕ → Ω → E} (hX : Martingale X 𝓕 P)
    {z : Ω → ℝ} {C ε : ℝ} (hzm : Measurable z) (hz : ∀ᵐ ω ∂P, ‖z ω‖ ≤ C) (hε : |ε| * C < 1)
    (horth : ∀ t, ∀ A : Set Ω, MeasurableSet[𝓕 t] A →
      (∫ ω in A, z ω • (X (t + 1) ω - X t ω) ∂P) = 0) :
    Martingale X 𝓕 (MathFinLib.affineTilt P z ε) := by
  have : IsFiniteMeasure (MathFinLib.affineTilt P z ε) :=
    isFiniteMeasure_withDensity_ofReal ((integrable_const (1 : ℝ)).add
      ((Integrable.of_bound hzm.aestronglyMeasurable C hz).const_mul ε)).2
  have hint (t : ℕ) : Integrable (X t) (MathFinLib.affineTilt P z ε) :=
    (integrable_and_integral_affineTilt hzm hz hε _ (hX.integrable t)).1
  refine martingale_of_setIntegral_eq_succ hX.stronglyAdapted hint fun t A hA ↦ ?_
  suffices h : (∫ ω in A, X (t + 1) ω - X t ω ∂MathFinLib.affineTilt P z ε) = 0 by
    rw [integral_sub (hint (t + 1)).integrableOn (hint t).integrableOn] at h
    exact (sub_eq_zero.mp h).symm
  have hΔ : Integrable (fun ω ↦ X (t + 1) ω - X t ω) (P.restrict A) :=
    ((hX.integrable (t + 1)).sub (hX.integrable t)).integrableOn
  rw [show (MathFinLib.affineTilt P z ε).restrict A = MathFinLib.affineTilt (P.restrict A) z ε from
      restrict_withDensity (𝓕.le t A hA) _,
    (integrable_and_integral_affineTilt hzm (ae_restrict_of_ae hz) hε _ hΔ).2, horth t A hA,
    smul_zero, add_zero, integral_sub (hX.integrable (t + 1)).integrableOn
      (hX.integrable t).integrableOn, hX.setIntegral_eq t.le_succ hA, sub_self]

/-- **The perturbation argument for uniqueness.** Suppose all equivalent martingale laws
agree on `I`. A bounded `I`-measurable mean-zero variable orthogonal to the event-restricted
increments then vanishes almost surely. -/
theorem Martingale.ae_eq_zero_of_unique_of_setIntegral_smul_sub_eq_zero
    (hM : Martingale S 𝓕 P) {T : ℕ}
    (hI : I ≤ m)
    (hu : ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P → P ≪ Q →
      Martingale (fun n ↦ S (min n T)) 𝓕 Q → Q.trim hI = P.trim hI)
    {z : Ω → ℝ} (hzI : StronglyMeasurable[I] z) (hb : ∃ C : ℝ, ∀ ω, ‖z ω‖ ≤ C)
    (hz : (∫ ω, z ω ∂P) = 0)
    (horth : ∀ t < T, ∀ A : Set Ω, MeasurableSet[𝓕 t] A →
      (∫ ω in A, z ω • (S (t + 1) ω - S t ω) ∂P) = 0) :
    z =ᵐ[P] 0 := by
  obtain ⟨C, hC⟩ := hb
  have hm := hzI.mono hI
  obtain ⟨c, hc, hsmall⟩ := exists_pos_abs_mul_lt_one C
  have hb' := ae_of_all P hC
  let Q := MathFinLib.affineTilt P z c
  have hQP := isEquivProbMeasure_affineTilt hm.measurable hb' hsmall hz
  have hQ : Martingale (fun t ↦ S (min t T)) 𝓕 Q :=
    (martingale_min_of_martingale hM T).affineTilt hm.measurable hb' hsmall fun t A hA ↦ by
      rcases lt_or_ge t T with ht | ht
      · rw [min_eq_left ht.le, min_eq_left (Nat.succ_le_of_lt ht)]
        exact horth t ht A hA
      · simp [min_eq_right ht, min_eq_right (ht.trans t.le_succ)]
  have he := hu Q hQP.isProb hQP.ac hQP.ac' hQ
  let w (ω : Ω) := 1 + c * z ω
  have hwI : Measurable[I] w := measurable_const.add (measurable_const.mul hzI.measurable)
  have hd : (fun ω ↦ ENNReal.ofReal (w ω)) =ᵐ[P] 1 := by
    unfold Q MathFinLib.affineTilt at he
    rw [trim_withDensity hI hwI.ennreal_ofReal] at he
    exact ae_eq_of_ae_eq_trim ((withDensity_eq_iff_of_sigmaFinite hwI.ennreal_ofReal.aemeasurable
      aemeasurable_const).mp (he.trans withDensity_one.symm))
  filter_upwards [hd, ae_pos_affineDensity hb' hsmall] with ω hω hp
  have h : w ω = 1 := by
    simpa [ENNReal.toReal_ofReal (show 0 < w ω from hp).le] using congrArg ENNReal.toReal hω
  exact (mul_eq_zero.mp (add_eq_left.mp h)).resolve_left hc.ne'

end MeasureTheory
