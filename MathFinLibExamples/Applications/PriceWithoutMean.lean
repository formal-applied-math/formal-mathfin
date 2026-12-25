/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A price with no mean still has a pricing measure

A share is bought today for nothing down, as a forward, and is worth `X` next year. It can gain and
it can lose. Under the physical probability `X` may be so heavy-tailed that it has no mean, as for a
Cauchy law, so "price it at its expected value" means nothing. Is there still an equivalent
probability under which the forward is fair?

There is: a probability with the same null events under which `X` is integrable with mean `0`. Today
nothing is known, so a holding is a number, and a number other than `0` loses with positive
probability. This is the case of no arbitrage in the theorem of Dalang, Morton and Willinger, which
asks for no integrability of the price.

## Main results

* `pricing_measure_without_a_mean`: an equivalent martingale measure exists and gives `X` mean `0`.

## References

* [R. C. Dalang, A. Morton and W. Willinger, *Equivalent martingale measures and no-arbitrage in
  stochastic securities market models*][DalangMortonWillinger1990]

## Tags

fundamental theorem of asset pricing, Dalang–Morton–Willinger, heavy tails, martingale measure,
MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory MathFinLib

namespace MathFinLib.Examples.PriceWithoutMean

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℕ m0}
  {S : ℕ → Ω → ℝ}

/-- One period, nothing known today, the price `0` today and a value next year which is positive
with positive probability and negative with positive probability: there is an equivalent martingale
measure, and under it the value next year is integrable with mean `0`. No integrability under `P`
is assumed. -/
theorem pricing_measure_without_a_mean [IsProbabilityMeasure P] (h0 : 𝓕 0 = ⊥)
    (hS : ∀ t ≤ 1, StronglyMeasurable[𝓕 t] (S t)) (hS0 : S 0 = 0)
    (hup : P {ω | 0 < S 1 ω} ≠ 0) (hdown : P {ω | S 1 ω < 0} ≠ 0) :
    ∃ Q, IsEMM 𝓕 P S 1 Q ∧ Integrable (S 1) Q ∧ ∫ ω, S 1 ω ∂Q = 0 := by
  have hNA : NoArbitrage 𝓕 P S 1 := by
    intro φ hφ _ hg
    have h1 := hφ 0 Nat.one_pos
    rw [h0] at h1
    obtain ⟨c, hc⟩ := stronglyMeasurable_bot_iff.1 h1
    have hgain (ω : Ω) : martingaleTransform φ S 1 ω = c * S 1 ω := by
      have hcω : φ 1 ω = c := congrFun hc ω
      rw [martingaleTransform_real, Finset.sum_range_one, zero_add, hcω, hS0, Pi.zero_apply,
        sub_zero]
    have hc0 : c = 0 := by
      rcases lt_trichotomy c 0 with h | h | h
      · refine absurd ?_ hup
        have : ∀ᵐ ω ∂P, ¬ 0 < S 1 ω := hg.mono fun ω hω hpos ↦ by
          rw [Pi.zero_apply, hgain] at hω
          exact absurd hω (not_le.2 (mul_neg_of_neg_of_pos h hpos))
        simpa only [ae_iff, not_not] using this
      · exact h
      · refine absurd ?_ hdown
        have : ∀ᵐ ω ∂P, ¬ S 1 ω < 0 := hg.mono fun ω hω hneg ↦ by
          rw [Pi.zero_apply, hgain] at hω
          exact absurd hω (not_le.2 (mul_neg_of_pos_of_neg h hneg))
        simpa only [ae_iff, not_not] using this
    exact Filter.Eventually.of_forall fun ω ↦ by rw [hgain, hc0, zero_mul, Pi.zero_apply]
  obtain ⟨Q, hQ⟩ := (noArbitrage_iff_exists_isEMM hS).1 hNA
  have := hQ.isProb
  have hm := hQ.martingale
  have hi : Integrable (S 1) Q := by simpa only [min_self] using hm.integrable 1
  refine ⟨Q, hQ, hi, ?_⟩
  have h1 := hm.setIntegral_eq (Nat.zero_le 1) MeasurableSet.univ
  simp only [setIntegral_univ, min_self, Nat.zero_min, hS0, Pi.zero_apply, integral_zero] at h1
  exact h1.symm

end MathFinLib.Examples.PriceWithoutMean
