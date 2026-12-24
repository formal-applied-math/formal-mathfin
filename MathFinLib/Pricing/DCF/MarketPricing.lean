/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.DCF.DiscountedGains
public import MathFinLib.Pricing.Market

/-!
# Discounted cash flow and market pricing

For integrable cash flows and ex-payment values, the bounded-density witness
in Dalang–Morton–Willinger supplies integrability under the pricing measure.
The conditional market price of a contract representing the payments still
due and the cutoff continuation then equals the ex-payment value.

## Main results

* `noArbitrage_discountedGains_iff_exists_riskNeutral_of_integrable`: the
  dividend-paying FTAP with integrability under the reference probability.
* `priceAt_eq_of_discountedGains`: the DCF value equals the conditional market
  price when the contract represents the remaining discounted payments and
  cutoff continuation.

## References

* [R. C. Dalang, A. Morton, W. Willinger, *Equivalent martingale measures and no-arbitrage in
  stochastic securities market models*][DalangMortonWillinger1990], Theorems 2.9 and 3.3.
* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027],
  Chapter 1.

## Tags

discounted cash flow, risk-neutral valuation, conditional price, MSC 91G50, JEL G32
-/

@[expose] public section

namespace MathFinLib.DCF

open MeasureTheory Contracts
open scoped ENNReal NNReal

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- Integrability under the reference probability suffices for the dividend-paying FTAP.
The witness can be chosen with bounded density, which preserves that integrability. -/
theorem noArbitrage_discountedGains_iff_exists_riskNeutral_of_integrable
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℕ m}
    {CF V : ℕ → Ω → ℝ} {r : ℕ → ℝ} {T : ℕ}
    (hr : ∀ i < T, 0 < 1 + r i)
    (hCFknown : ∀ i ≤ T, Measurable[F i] (CF i))
    (hVknown : ∀ i ≤ T, Measurable[F i] (V i))
    (hCF : ∀ i ≤ T, Integrable (CF i) P) (hV : ∀ i ≤ T, Integrable (V i) P) :
    NoArbitrage F P (discountedGains r CF V) T ↔
      ∃ (Q : Measure Ω) (C : ℝ≥0∞), IsEquivProbMeasure P Q ∧ C ≠ ∞ ∧ Q ≤ C • P ∧
        ∀ i < T, (1 + r i) • V i =ᵐ[Q] Q[CF (i + 1) + V (i + 1) | F i] := by
  have bridge (Q : Measure Ω) (hequiv : IsEquivProbMeasure P Q) {C : ℝ≥0∞}
      (hC : C ≠ ∞) (hle : Q ≤ C • P) :=
    isEMM_discountedGains_iff hequiv hr
      (fun i hi ↦ ((hCF i hi).smul_measure hC).mono_measure hle)
      (fun i hi ↦ ((hV i hi).smul_measure hC).mono_measure hle) hCFknown hVknown
  constructor
  · intro hNA
    obtain ⟨Q, hQ, C, hC, hle⟩ := exists_isEMM_le_smul_of_noArbitrage
      (fun i hi ↦ stronglyMeasurable_discountedGains r (fun s hs ↦ hCFknown s (hs.trans hi))
        (hVknown i hi)) hNA
    exact ⟨Q, C, hQ.toIsEquivProbMeasure, hC, hle,
      (bridge Q hQ.toIsEquivProbMeasure hC hle).1 hQ⟩
  · rintro ⟨Q, C, hequiv, hC, hle, hrec⟩
    exact ((bridge Q hequiv hC hle).2 hrec).noArbitrage

/-- At date `t`, a contract whose present value represents the payments over `(t, u]`
and the continuation at `u` has the ex-payment DCF value. The equality identifies the
conditional pricing functional under the law of the discounted-gains martingale.
Its pricing interpretation in `M` uses a pricing measure of `M` through the cutoff. -/
theorem priceAt_eq_of_discountedGains {ι : Type*} {P Q : Measure Ω}
    {F : Filtration ℕ m} {M : Market ι Ω} {CF V : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    {T t u : ℕ} (htu : t ≤ u) (hu : u ≤ T)
    (hQ : IsEMM F P (discountedGains r CF V) T Q)
    (hr : ∀ i < T, 0 < 1 + r i)
    (hCF : ∀ i ≤ t, Integrable (CF i) Q) (hknown : ∀ i ≤ t, Measurable[F i] (CF i))
    (hF : M.𝓕 t = F t) (hD : ∀ ω, M.deflator t ω = (discountDenom r 0 t)⁻¹)
    (c : Contract ι)
    (hPV : (fun ω ↦ c.pathPV (fun s ↦ M.deflator s ω) (scenarioAt M.asset ω)) =
      discountedGains r CF V u - discountedPayments r CF t) :
    M.priceAt Q t c =ᵐ[Q] V t := by
  have := hQ.isProb
  have hA := integrable_discountedPayments r hCF
  have hce : Q[discountedGains r CF V u - discountedPayments r CF t | F t] =ᵐ[Q]
      discountedGains r CF V t - discountedPayments r CF t := by
    refine (condExp_sub (hQ.integrable hu) hA _).trans ?_
    rw [condExp_of_stronglyMeasurable (F.le t)
      (stronglyMeasurable_discountedPayments r hknown) hA]
    exact (hQ.condExp_eq htu hu).sub .rfl
  have hd : discountDenom r 0 t ≠ 0 :=
    discountDenom_ne_zero (fun i hi ↦ (hr i hi).ne') (htu.trans hu)
  unfold Market.priceAt
  rw [hPV, hF]
  filter_upwards [hce] with ω hω
  rw [hω, hD]
  simp [discountedGains]
  rw [mul_right_comm, inv_mul_cancel₀ hd, one_mul]

end MathFinLib.DCF
