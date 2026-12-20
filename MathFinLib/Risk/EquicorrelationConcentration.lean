/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.Concentration
public import MathFinLib.Choice.Portfolio.Equicorrelation

/-!
# Equicorrelated variance is concentration plus a systematic floor

For a covariance matrix with a common variance `v` and a common pairwise covariance `ρ v`
(`σᵢᵢ = v`, and `σᵢⱼ = ρ v` for `i ≠ j`), the Markowitz portfolio variance `w ⬝ᵥ (σ *ᵥ w)` splits as

  `Var(w) = v · ((1 − ρ) · HHI(w) + ρ · (∑ wᵢ)²)`

(`dotProduct_mulVec_equicorrelated_eq_herfindahl`). For fully invested weights (`∑ wᵢ = 1`) this
reads `Var(w) = v · ((1 − ρ) · HHI(w) + ρ)` (`dotProduct_mulVec_equicorrelated_of_sum_eq_one`).

* The diversifiable part `(1 − ρ) v · HHI(w)` is the Herfindahl–Hirschman concentration of the
  weights. Since `HHI ≥ 1/n` on a fully invested portfolio (`herfindahl_card_inv_le_of_sum_one`),
  for `ρ ≤ 1` no fully invested portfolio has variance below `v ((1 − ρ)/n + ρ)`
  (`dotProduct_mulVec_equicorrelated_ge`), and equal weights attain it
  (`dotProduct_mulVec_equicorrelated_equal_weights`).
* The systematic part `ρ v` does not depend on the weights at all. For `v ≥ 0` and `ρ ≤ 1` no
  fully invested portfolio, however diversified, has variance below `ρ v`
  (`mul_le_dotProduct_mulVec_equicorrelated`).

The uncorrelated case `ρ = 0` is `Risk/ConcentrationVariance.lean`
(`dotProduct_mulVec_diag_eq_herfindahl`): there the floor vanishes and variance is pure
concentration.
The floor `ρ v` is the Markowitz face of the large-portfolio limit of the one-factor credit model
(`Risk/Credit/VasicekIRB.lean`): there too the idiosyncratic risk averages out and the factor risk
remains. A certified unification of two known textbook facts, not new finance.

## Main results

* `dotProduct_mulVec_equicorrelated_eq_herfindahl`: `Var(w) = v ((1 − ρ) HHI(w) + ρ (∑ wᵢ)²)`.
* `dotProduct_mulVec_equicorrelated_of_sum_eq_one`: `Var(w) = v ((1 − ρ) HHI(w) + ρ)` when fully
  invested.
* `dotProduct_mulVec_equicorrelated_ge`, `dotProduct_mulVec_equicorrelated_equal_weights`: equal
  weights minimize the variance of a fully invested equicorrelated portfolio (`ρ ≤ 1`, `v ≥ 0`).
* `isMinOn_dotProduct_mulVec_equicorrelated`: the same optimum on the budget set.
* `mul_le_dotProduct_mulVec_equicorrelated`: the systematic floor `ρ v ≤ Var(w)`.

## References

* [*QRM Exercise Book*][QRMExerciseBook], Ex. 6.16

## Tags

equicorrelation, Herfindahl index, minimum variance portfolio, systematic risk, diversification,
MSC 91G10, JEL G11
-/

@[expose] public section

namespace MathFinLib

open Matrix

variable {ι : Type*} [Fintype ι] {σ : Matrix ι ι ℝ} {w : ι → ℝ} {v ρ : ℝ}

/-- **Equicorrelation ✕ concentration bridge.** A kernel with common variance `v` and common
covariance `ρ v` ⇒ `Var(w) = v · ((1 − ρ) · HHI(w) + ρ · (∑ wᵢ)²)`. At `ρ = 0` this is
`dotProduct_mulVec_diag_eq_herfindahl`. -/
theorem dotProduct_mulVec_equicorrelated_eq_herfindahl (w : ι → ℝ) (σ : Matrix ι ι ℝ) (v ρ : ℝ)
    (h_var : ∀ i, σ i i = v) (h_cov : ∀ i j, i ≠ j → σ i j = ρ * v) :
    w ⬝ᵥ (σ *ᵥ w) = v * ((1 - ρ) * herfindahl Finset.univ w + ρ * (∑ i, w i) ^ 2) := by
  classical
  rw [eq_smul_equicorrelationMatrix σ v h_var h_cov, smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_mulVec_equicorrelation, herfindahl]

/-- For fully invested weights the equicorrelated variance is `v · ((1 − ρ) · HHI(w) + ρ)`. -/
theorem dotProduct_mulVec_equicorrelated_of_sum_eq_one (h_var : ∀ i, σ i i = v)
    (h_cov : ∀ i j, i ≠ j → σ i j = ρ * v) (h_sum : ∑ i, w i = 1) :
    w ⬝ᵥ (σ *ᵥ w) = v * ((1 - ρ) * herfindahl Finset.univ w + ρ) := by
  rw [dotProduct_mulVec_equicorrelated_eq_herfindahl w σ v ρ h_var h_cov, h_sum, one_pow,
    mul_one]

/-- **Equal weights are variance-minimal** under equicorrelation: for `v ≥ 0` and `ρ ≤ 1`, every
fully invested portfolio of `n` assets has `Var(w) ≥ v · ((1 − ρ)/n + ρ)`, because `HHI ≥ 1/n`. -/
theorem dotProduct_mulVec_equicorrelated_ge (h_var : ∀ i, σ i i = v)
    (h_cov : ∀ i j, i ≠ j → σ i j = ρ * v) (h_sum : ∑ i, w i = 1) (hv : 0 ≤ v)
    (hρ : ρ ≤ 1) :
    v * ((1 - ρ) / Fintype.card ι + ρ) ≤ w ⬝ᵥ (σ *ᵥ w) := by
  have hH := herfindahl_card_inv_le_of_sum_one Finset.univ w h_sum
  rw [Finset.card_univ] at hH
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.2 hρ
  rw [dotProduct_mulVec_equicorrelated_of_sum_eq_one h_var h_cov h_sum, div_eq_mul_inv]
  gcongr

/-- Equal weights attain the bound of `dotProduct_mulVec_equicorrelated_ge`:
`Var(1/n, …, 1/n) = v · ((1 − ρ)/n + ρ)`. -/
theorem dotProduct_mulVec_equicorrelated_equal_weights [Nonempty ι] (h_var : ∀ i, σ i i = v)
    (h_cov : ∀ i j, i ≠ j → σ i j = ρ * v) :
    (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) ⬝ᵥ (σ *ᵥ fun _ ↦ (Fintype.card ι : ℝ)⁻¹) =
      v * ((1 - ρ) / Fintype.card ι + ρ) := by
  classical
  rw [eq_smul_equicorrelationMatrix σ v h_var h_cov, smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_mulVec_equicorrelation_equal_weights, add_comm ρ]

/-- Equal weights minimize the equicorrelation quadratic form among all fully invested
portfolios, including those with short positions. -/
theorem isMinOn_dotProduct_mulVec_equicorrelated [Nonempty ι] (hv : 0 ≤ v) (hρ : ρ ≤ 1)
    (h_var : ∀ i, σ i i = v) (h_cov : ∀ i j, i ≠ j → σ i j = ρ * v) :
    IsMinOn (fun w ↦ w ⬝ᵥ (σ *ᵥ w)) {w | ∑ i, w i = 1}
      (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) := by
  refine isMinOn_iff.2 fun w hw ↦ ?_
  rw [dotProduct_mulVec_equicorrelated_equal_weights h_var h_cov]
  exact dotProduct_mulVec_equicorrelated_ge h_var h_cov hw hv hρ

/-- **The systematic floor**: for `v ≥ 0` and `ρ ≤ 1`, no fully invested equicorrelated portfolio,
however diversified, has variance below `ρ v`. -/
theorem mul_le_dotProduct_mulVec_equicorrelated (h_var : ∀ i, σ i i = v)
    (h_cov : ∀ i j, i ≠ j → σ i j = ρ * v) (h_sum : ∑ i, w i = 1) (hv : 0 ≤ v)
    (hρ : ρ ≤ 1) :
    ρ * v ≤ w ⬝ᵥ (σ *ᵥ w) := by
  rw [dotProduct_mulVec_equicorrelated_of_sum_eq_one h_var h_cov h_sum]
  nlinarith [mul_nonneg hv (mul_nonneg (sub_nonneg.2 hρ) (herfindahl_nonneg Finset.univ w))]

end MathFinLib
