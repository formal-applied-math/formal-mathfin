/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# A spread option quoted from a covariance matrix

Two shares cost 80 and 74 dollars, and a fund that holds one of each costs 154. A desk has a
covariance matrix of the price changes and nothing else: per year, the first share has variance
400 (a normal volatility of 20 dollars), the second 256 (16 dollars), and their covariance is 256
(a correlation of 0.8). What is a three-month option on the spread between the two shares worth,
struck at the forward spread?

The spread has the variance `400 + 256 - 2 × 256 = 144` a year, so 36 over the quarter, and the
option costs `6 / √(2π)`, about 2.39 dollars. The desk need not know what drives the prices: every
market with these covariance rates gives this price, at every interest rate.

The matrix of the three prices is singular, because the fund is the sum of the shares, so it has no
inverse. Two Brownian motions still drive all three prices up to the maturity. They are found on a
larger space, because a Brownian motion runs for all time and the market says nothing after the
maturity. The matrix alone also says that the discounted gain of the fund is the sum of those of its
members.

The covariance rates are those of the discounted prices. They are assumed constant and known, and
the prices to have no jumps.

## Main definitions

* `rates`: the covariance matrix per year, `factors`: a volatility matrix for it with two columns.

## Main results

* `price_spreadCall`: the price of the option.
* `fund_tracks`: the discounted gain of the fund is the sum of those of the shares.
* `exists_two_drivers`: two Brownian motions drive the three prices.
* `exists_market`: there is a market with these covariance rates.

## References

* [L. Bachelier, *Théorie de la spéculation*][Bachelier1900]
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.4.2

## Tags

spread option, covariance matrix, Bachelier model, factor model, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.SpreadFromCovariance

open MeasureTheory ProbabilityTheory MathFinLib.Contracts MathFinLib.FilteredIto.CommonNoise
open scoped NNReal Matrix

universe u

/-- The covariance of the discounted prices of the two shares and of the fund, in squared dollars
per year. -/
def rates : Matrix (Fin 3) (Fin 3) ℝ := !![400, 256, 656; 256, 256, 512; 656, 512, 1168]

/-- A volatility matrix with two factors, in dollars per square root of a year. -/
noncomputable def factors : Matrix (Fin 3) (Fin 2) ℝ := !![20, 0; 64 / 5, 48 / 5; 164 / 5, 48 / 5]

/-- The spot prices of the two shares and of the fund, in dollars. -/
def spot : Fin 3 → ℝ := ![80, 74, 154]

theorem factors_mul_transpose : factors * factorsᵀ = rates := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [factors, rates, Matrix.mul_apply, Fin.sum_univ_two]

theorem posSemidef_rates : rates.PosSemidef := by
  rw [← factors_mul_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose factors

/-- The matrix is singular: the fund is the sum of the two shares. -/
theorem det_rates : rates.det = 0 := by
  norm_num [rates, Matrix.det_fin_three]

variable {Ω : Type u} {mΩ : MeasurableSpace Ω} {M : Market (Fin 3) Ω} {Q : Measure Ω}

/-- **The three-month call on the spread, struck at the forward spread, costs `6 / √(2π)`** dollars,
in every market with these covariance rates and at every interest rate `r`. -/
theorem price_spreadCall {r : ℝ} (hr : M.IsMoneyMarket r) (hQ : M.IsPricingMeasure (1 / 4) Q)
    (h : M.HasCovarianceRate (1 / 4) Q fun _ _ ↦ rates)
    (hx : ∀ i, ∀ᵐ ω ∂Q, M.asset i 0 ω = spot i) :
    M.price Q (.basketCall ![1, -1, 0] (Real.exp (r * (1 / 4)) * 6) (1 / 4) : TerminalClaim _)
      = 6 / √(2 * Real.pi) := by
  have hv : ![1, -1, 0] ⬝ᵥ rates *ᵥ ![1, -1, 0] * ((1 / 4 : ℝ≥0) : ℝ) = 36 := by
    norm_num [rates, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hK : ![1, -1, 0] ⬝ᵥ spot - Real.exp (-r * ((1 / 4 : ℝ≥0) : ℝ)) * (Real.exp (r * (1 / 4)) * 6)
      = 0 := by
    rw [← mul_assoc, ← Real.exp_add]
    norm_num [spot, dotProduct, Fin.sum_univ_three]
  have h6 : √(36 : ℝ) = 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h.price_basketCall hQ hr hx _ _ hv (by norm_num), hK, h6]
  simp [gaussianPDFReal, div_eq_mul_inv]

/-- **The fund moves with its members.** Over the quarter its discounted gain is the sum of the
discounted gains of the two shares, almost surely. -/
theorem fund_tracks (hQ : M.IsPricingMeasure (1 / 4) Q)
    (h : M.HasCovarianceRate (1 / 4) Q fun _ _ ↦ rates) :
    ∀ᵐ ω ∂Q, M.deflated 2 (1 / 4) ω - M.deflated 2 0 ω
      = (M.deflated 0 (1 / 4) ω - M.deflated 0 0 ω)
        + (M.deflated 1 (1 / 4) ω - M.deflated 1 0 ω) := by
  have hlaw := h.hasLaw_gain hQ ![1, 1, -1]
  have hv : ![1, 1, -1] ⬝ᵥ rates *ᵥ ![1, 1, -1] * ((1 / 4 : ℝ≥0) : ℝ) = 0 := by
    norm_num [rates, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hv, Real.toNNReal_zero, gaussianReal_zero_var] at hlaw
  have h0 := ae_of_ae_map hlaw.aemeasurable (p := (· = 0)) (by
    rw [hlaw.map_eq]
    exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl)
  filter_upwards [h0] with ω hω
  simp only [Fin.sum_univ_three, Matrix.cons_val] at hω
  linarith

/-- **Two Brownian motions drive the three prices**, on an extension of the space. -/
theorem exists_two_drivers (hQ : M.IsPricingMeasure (1 / 4) Q)
    (h : M.HasCovarianceRate (1 / 4) Q fun _ _ ↦ rates) :
    ∃ (Ω₁ : Type u) (m₁ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (𝓕₁ : Filtration ℝ≥0 m₁)
      (π : Ω₁ → Ω) (B : Fin 2 → ℝ≥0 → Ω₁ → ℝ), MeasurePreserving π P₁ Q ∧
        IsBrownianFamily B 𝓕₁ P₁ ∧ ∀ i, ∀ᵐ z ∂P₁, ∀ t ≤ 1 / 4, M.deflated i t (π z)
          = M.deflated i 0 (π z) + factors i 0 * B 0 t z + factors i 1 * B 1 t z := by
  rw [← factors_mul_transpose] at h
  obtain ⟨Ω₁, m₁, P₁, -, 𝓕₁, π, B, hπ, hB, hrep⟩ := h.exists_brownianFamily_const hQ
  refine ⟨Ω₁, m₁, P₁, 𝓕₁, π, B, hπ, hB, fun i ↦ (hrep i).mono fun z hz t ht ↦ ?_⟩
  rw [hz t ht, Fin.sum_univ_two, add_assoc]

/-- There is a market with these covariance rates and spot prices, for every interest rate. -/
theorem exists_market (r : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (M : Market (Fin 3) Ω), M.IsMoneyMarket r ∧
      (∀ i ω, M.asset i 0 ω = spot i) ∧
      ∀ T, M.IsPricingMeasure T M.P ∧ M.HasCovarianceRate T M.P fun _ _ ↦ rates :=
  Market.exists_hasCovarianceRate posSemidef_rates r spot

end MathFinLib.Examples.SpreadFromCovariance
