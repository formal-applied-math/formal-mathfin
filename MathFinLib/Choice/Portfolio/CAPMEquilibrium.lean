/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Portfolio.CAPM
public import MathFinLib.Choice.Portfolio.ConvexQPKKT
public import MathFinLib.Choice.Portfolio.CovariancePSD
public import MathFinLib.Choice.Portfolio.MarkowitzNAsset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# CAPM from market clearing

Finitely many investors `k` with risk tolerances `tₖ > 0` share the excess expected returns `m`
and the covariance matrix `S` of the assets. Investor `k` holds a position `wₖ` maximizing
`w ⬝ᵥ m − w ⬝ᵥ (S *ᵥ w) / (2 tₖ)`, with no constraint (the riskless asset absorbs the rest).

* The optimum is the first-order condition `S wₖ = tₖ m` (`isMaxOn_meanVariance_iff`).
* Summing over investors, market clearing `∑ wₖ = w_M` forces `S w_M = (∑ tₖ) m`, and conversely
  an equilibrium with supply `w_M` exists exactly when `m = S w_M / ∑ tₖ`
  (`exists_meanVariance_clearing_iff`). So the equilibrium excess returns exist and are unique.
* For positive definite `S` the positions are unique too: `wₖ = (tₖ / ∑ tⱼ) w_M`, so every investor
  holds the market portfolio (`meanVariance_equilibrium_iff`).
* The market portfolio is therefore tangent, which gives the beta relation
  `mᵢ = βᵢ (w_M ⬝ᵥ m)` for random returns (`capm_of_market_clearing`) and the market premium
  `w_M ⬝ᵥ m = Var(R_M) / ∑ tₖ` (`marketPremium_of_market_clearing`).

The preferences are mean–variance and one-period. They are not derived from expected utility.

The second half is the algebra behind it, stated for a portfolio that satisfies the tangency
cross-product condition `μ_excess k · (Σ w_M)_j = μ_excess j · (Σ w_M)_k` (`IsTangentPortfolioN`
of `Choice.Portfolio.TangentPortfolio` at `w = w_M`):
`μ_excess i = ((Σ w_M)_i / Var(R_M)) · μ_M`.

## Main results

* `isMaxOn_meanVariance_iff`: the optimal positions of a mean–variance investor.
* `exists_meanVariance_clearing_iff`, `meanVariance_equilibrium_iff`: existence and uniqueness of
  the equilibrium excess returns and positions.
* `capm_of_market_clearing`, `marketPremium_of_market_clearing`: the beta relation and the market
  premium in every equilibrium.
* `CAPM_from_market_equilibrium`: if `w_M` satisfies the tangent-portfolio cross-product
  condition and its variance is nonzero, then `μ_excess i = ((Σw_M)_i / Var(R_M)) · μ_M`.
* `capm_from_market_equilibrium_covariance`: the same for square-integrable returns, with the
  genuine beta `β_i = Cov(R_i, R_M) / Var(R_M)` of the market return `R_M = ∑ w_k R_k`.
* `expectedReturn_eq_SML_from_equilibrium`: with weights summing to one, the same condition for
  `μ − r_f` gives the security market line.

## References

* [Sharpe, *Capital asset prices*][Sharpe1964]

## Tags

capital asset pricing model, market equilibrium, market clearing, risk tolerance, tangent
portfolio, security market line, beta pricing, MSC 91G10, JEL G12, JEL D53
-/

@[expose] public section

namespace MathFinLib

open Finset Matrix

variable {ι : Type*} [Fintype ι]

/-- **CAPM from market equilibrium**: under the equilibrium hypothesis that
the market portfolio satisfies the tangent-portfolio cross-product FOC,
every asset's excess return is its beta times the market excess return.

The proof is a discrete-Lagrangian argument:

1. From `h_FOC i j` (with `i` fixed): `μ_excess(j) · (Σw_M)_i = μ_excess(i) · (Σw_M)_j`.
2. Multiply both sides by `w_M(j)` and sum over `j`.
3. LHS becomes `(∑_j w_M(j) μ_excess(j)) · (Σw_M)_i = μ_M · (Σw_M)_i`.
4. RHS becomes `μ_excess(i) · (∑_j w_M(j) (Σw_M)_j) = μ_excess(i) · Var(R_M)`.
5. So `μ_M · (Σw_M)_i = μ_excess(i) · Var(R_M)`, and dividing by `Var(R_M) ≠ 0`
   yields `μ_excess(i) = (Σw_M)_i / Var(R_M) · μ_M = β_i · μ_M`. -/
theorem CAPM_from_market_equilibrium (w_M μ_excess : ι → ℝ) (Sg : Matrix ι ι ℝ) (i : ι)
    (h_var : w_M ⬝ᵥ (Sg *ᵥ w_M) ≠ 0)
    (h_FOC : ∀ j k, μ_excess k * (Sg *ᵥ w_M) j = μ_excess j * (Sg *ᵥ w_M) k) :
    μ_excess i = beta ((Sg *ᵥ w_M) i) (w_M ⬝ᵥ (Sg *ᵥ w_M)) * (w_M ⬝ᵥ μ_excess) := by
  -- Sum w_M(j) · (h_FOC i j) over j
  have h_sum : ∑ j, w_M j * (μ_excess i * (Sg *ᵥ w_M) j) =
      ∑ j, w_M j * (μ_excess j * (Sg *ᵥ w_M) i) :=
    sum_congr rfl fun j _ ↦ by rw [h_FOC i j]
  -- LHS = μ_excess i · Var(R_M)
  have h_LHS : ∑ j, w_M j * (μ_excess i * (Sg *ᵥ w_M) j) =
      μ_excess i * (w_M ⬝ᵥ (Sg *ᵥ w_M)) := by
    rw [dotProduct, mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  -- RHS = μ_M · (Σw_M)_i
  have h_RHS : ∑ j, w_M j * (μ_excess j * (Sg *ᵥ w_M) i) =
      (w_M ⬝ᵥ μ_excess) * (Sg *ᵥ w_M) i := by
    rw [dotProduct, sum_mul]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [h_LHS, h_RHS] at h_sum
  -- h_sum: μ_excess i * Var(R_M) = μ_M * (Σw_M)_i
  rw [beta, div_mul_eq_mul_div, eq_div_iff h_var]
  linarith

/-- **CAPM equilibrium ⟹ Security Market Line**: the equilibrium CAPM
identity in the standard SML form `E[R_i] = R_f + β_i (E[R_M] − R_f)`.

This packages `CAPM_from_market_equilibrium` together with the relations
`μ_excess(i) = E[R_i] − R_f` and `μ_excess(M) = E[R_M] − R_f`. -/
theorem expectedReturn_eq_SML_from_equilibrium (w_M μ : ι → ℝ) (rf : ℝ) (Sg : Matrix ι ι ℝ)
    (i : ι) (h_weights : ∑ k, w_M k = 1) (h_var : w_M ⬝ᵥ (Sg *ᵥ w_M) ≠ 0)
    (h_FOC : ∀ j k, (μ k - rf) * (Sg *ᵥ w_M) j = (μ j - rf) * (Sg *ᵥ w_M) k) :
    μ i = securityMarketLine rf (beta ((Sg *ᵥ w_M) i) (w_M ⬝ᵥ (Sg *ᵥ w_M))) (w_M ⬝ᵥ μ) := by
  unfold securityMarketLine
  have h := CAPM_from_market_equilibrium w_M (fun k ↦ μ k - rf) Sg i h_var h_FOC
  -- h: μ i - rf = β_i · (∑ k w_M(k) (μ k - rf))
  -- We want: μ i = rf + β_i · ((∑ k w_M(k) μ k) - rf)
  have h_mu_M : (w_M ⬝ᵥ fun k ↦ μ k - rf) = (w_M ⬝ᵥ μ) - rf := by
    simp only [dotProduct, mul_sub, sum_sub_distrib, ← sum_mul, h_weights, one_mul]
  rw [h_mu_M] at h
  linarith

section Random

open MeasureTheory ProbabilityTheory

/-- **CAPM from market equilibrium, for random returns.** Let `R_i` be square-integrable returns
and `R_M = ∑ w_k R_k` the return of the market portfolio `w`. If the excess expected returns
`μ_excess` meet the tangency cross-product condition against the covariances with the market,
`μ_excess k · Cov(R_j, R_M) = μ_excess j · Cov(R_k, R_M)`, and `Var(R_M) ≠ 0`, then every
asset's excess return is its beta times the market's:
`μ_excess i = (Cov(R_i, R_M) / Var(R_M)) · (w ⬝ᵥ μ_excess)`. This is
`CAPM_from_market_equilibrium` for the covariance matrix of the returns. The tangency condition is
a hypothesis here; `capm_of_market_clearing` derives it from market clearing among mean–variance
investors. -/
theorem capm_from_market_equilibrium_covariance {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (R : ι → Ω → ℝ) (hR : ∀ i, MemLp (R i) 2 P)
    (w μ_excess : ι → ℝ) (i : ι) (h_var : Var[∑ k, w k • R k; P] ≠ 0)
    (h_FOC : ∀ j k, μ_excess k * cov[R j, ∑ l, w l • R l; P] =
      μ_excess j * cov[R k, ∑ l, w l • R l; P]) :
    μ_excess i =
      beta cov[R i, ∑ k, w k • R k; P] Var[∑ k, w k • R k; P] * (w ⬝ᵥ μ_excess) := by
  have h := CAPM_from_market_equilibrium w μ_excess (Matrix.of fun j k ↦ cov[R j, R k; P]) i
    (by rwa [dotProduct_mulVec_covariance_eq_variance w R hR]) fun j k ↦ by
      simpa only [mulVec_covariance_eq_covariance R hR w] using h_FOC j k
  rwa [dotProduct_mulVec_covariance_eq_variance w R hR,
    mulVec_covariance_eq_covariance R hR w i] at h

end Random

/-! ### Market clearing among mean–variance investors -/

section Clearing

open MeasureTheory ProbabilityTheory

variable {κ : Type*} [Fintype κ] {S : Matrix ι ι ℝ} {m w_M : ι → ℝ} {t : κ → ℝ}

/-- **The optimal mean–variance position**: for a positive semidefinite covariance matrix `S` and
a risk tolerance `t > 0`, `w` maximizes `w ⬝ᵥ m − w ⬝ᵥ (S *ᵥ w) / (2 t)` over all positions
exactly when `S w = t m`. -/
theorem isMaxOn_meanVariance_iff (hS : S.PosSemidef) {t : ℝ} (ht : 0 < t) (m w : ι → ℝ) :
    IsMaxOn (fun x ↦ x ⬝ᵥ m - x ⬝ᵥ (S *ᵥ x) / (2 * t)) Set.univ w ↔ S *ᵥ w = t • m := by
  have hC : (t⁻¹ • S).PosSemidef := hS.smul (inv_nonneg.2 ht.le)
  have hobj (x : ι → ℝ) : ConvexQP.obj (-m) (t⁻¹ • S) x =
      -(x ⬝ᵥ m - x ⬝ᵥ (S *ᵥ x) / (2 * t)) := by
    rw [ConvexQP.obj, neg_dotProduct, smul_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_comm m]
    ring
  have hmax : IsMaxOn (fun x ↦ x ⬝ᵥ m - x ⬝ᵥ (S *ᵥ x) / (2 * t)) Set.univ w ↔
      ∀ y, ConvexQP.obj (-m) (t⁻¹ • S) w ≤ ConvexQP.obj (-m) (t⁻¹ • S) y := by
    simp only [isMaxOn_iff, Set.mem_univ, true_implies, hobj, neg_le_neg_iff]
  have hfoc : -m + (t⁻¹ • S) *ᵥ w = 0 ↔ S *ᵥ w = t • m := by
    rw [neg_add_eq_zero, smul_mulVec, eq_inv_smul_iff₀ ht.ne', eq_comm]
  rw [hmax, ← hfoc]
  refine ⟨fun h ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨ν, hν⟩ := kkt_necessary_of_eq (κ := Empty) (a := isEmptyElim) (b := isEmptyElim)
      (isHermitian_iff_isSymm.1 hC.isHermitian) isEmptyElim fun y _ ↦ h y
    simpa using hν
  · exact kkt_sufficient_of_eq (κ := Empty) (a := isEmptyElim) (b := isEmptyElim) hC
      isEmptyElim (ν := isEmptyElim) (by simpa using h) y isEmptyElim

/-- **Equilibrium excess returns exist and are unique**: with mean–variance investors of risk
tolerances `tₖ > 0` and a supply `w_M` of the risky assets, there are optimal positions absorbing
the supply exactly when `m = S w_M / ∑ tₖ`. -/
theorem exists_meanVariance_clearing_iff [Nonempty κ] (hS : S.PosSemidef) (ht : ∀ k, 0 < t k) :
    (∃ w : κ → ι → ℝ, (∀ k, IsMaxOn (fun x ↦ x ⬝ᵥ m - x ⬝ᵥ (S *ᵥ x) / (2 * t k)) Set.univ (w k))
      ∧ ∑ k, w k = w_M) ↔ m = (∑ k, t k)⁻¹ • (S *ᵥ w_M) := by
  have hT : (∑ k, t k) ≠ 0 := (sum_pos (fun k _ ↦ ht k) univ_nonempty).ne'
  simp only [isMaxOn_meanVariance_iff hS (ht _)]
  constructor
  · rintro ⟨w, hw, hsum⟩
    rw [← hsum, mulVec_sum, sum_congr rfl fun k _ ↦ hw k, ← sum_smul, inv_smul_smul₀ hT]
  · intro hm
    refine ⟨fun k ↦ (t k / ∑ j, t j) • w_M, fun k ↦ ?_, ?_⟩
    · rw [mulVec_smul, hm, smul_smul, div_eq_mul_inv]
    · rw [← sum_smul, ← sum_div, div_self hT, one_smul]

/-- **The equilibrium, positions included**: for positive definite `S`, positions `w` are optimal
and absorb the supply `w_M` exactly when the excess returns are `S w_M / ∑ tₖ` and every investor
holds the share `tₖ / ∑ tⱼ` of the market portfolio. -/
theorem meanVariance_equilibrium_iff [Nonempty κ] (hS : S.PosDef)
    (ht : ∀ k, 0 < t k) (w : κ → ι → ℝ) :
    (∀ k, IsMaxOn (fun x ↦ x ⬝ᵥ m - x ⬝ᵥ (S *ᵥ x) / (2 * t k)) Set.univ (w k)) ∧
        ∑ k, w k = w_M ↔
      m = (∑ k, t k)⁻¹ • (S *ᵥ w_M) ∧ ∀ k, w k = (t k / ∑ j, t j) • w_M := by
  classical
  have hT : (∑ k, t k) ≠ 0 := (sum_pos (fun k _ ↦ ht k) univ_nonempty).ne'
  have hmax := fun k ↦ isMaxOn_meanVariance_iff hS.posSemidef (ht k) m (w k)
  refine ⟨fun ⟨hw, hsum⟩ ↦ ?_, fun ⟨hm, hw⟩ ↦ ⟨fun k ↦ (hmax k).2 ?_, ?_⟩⟩
  · have hm := (exists_meanVariance_clearing_iff hS.posSemidef ht).1 ⟨w, hw, hsum⟩
    refine ⟨hm, fun k ↦ mulVec_injective_of_isUnit hS.isUnit ?_⟩
    rw [(hmax k).1 (hw k), hm, mulVec_smul, smul_smul, div_eq_mul_inv]
  · rw [hw, hm, mulVec_smul, smul_smul, div_eq_mul_inv]
  · simp only [hw]
    rw [← sum_smul, ← sum_div, div_self hT, one_smul]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {R : ι → Ω → ℝ} {w : κ → ι → ℝ}

/-- **The market premium in equilibrium**: it is the variance of the market return divided by the
aggregate risk tolerance, `w_M ⬝ᵥ m = Var(R_M) / ∑ tₖ`. -/
theorem marketPremium_of_market_clearing [Nonempty κ] (hR : ∀ i, MemLp (R i) 2 P)
    (ht : ∀ k, 0 < t k)
    (hopt : ∀ k, IsMaxOn (fun x ↦ x ⬝ᵥ m -
      x ⬝ᵥ (Matrix.of (fun i j ↦ cov[R i, R j; P]) *ᵥ x) / (2 * t k)) Set.univ (w k))
    (hclear : ∑ k, w k = w_M) :
    w_M ⬝ᵥ m = Var[∑ i, w_M i • R i; P] / ∑ k, t k := by
  have hm := (exists_meanVariance_clearing_iff (posSemidef_covariance R hR) ht).1 ⟨w, hopt, hclear⟩
  rw [hm, dotProduct_smul, smul_eq_mul, dotProduct_mulVec_covariance_eq_variance w_M R hR,
    div_eq_inv_mul]

/-- **The CAPM from market clearing**: if finitely many mean–variance investors hold optimal
positions in assets with square-integrable returns `R` and these positions add up to the market
portfolio `w_M`, whose return has nonzero variance, then every asset's excess return is its beta
to the market return times the market premium. -/
theorem capm_of_market_clearing [Nonempty κ] (hR : ∀ i, MemLp (R i) 2 P) (ht : ∀ k, 0 < t k)
    (hopt : ∀ k, IsMaxOn (fun x ↦ x ⬝ᵥ m -
      x ⬝ᵥ (Matrix.of (fun i j ↦ cov[R i, R j; P]) *ᵥ x) / (2 * t k)) Set.univ (w k))
    (hclear : ∑ k, w k = w_M) (h_var : Var[∑ i, w_M i • R i; P] ≠ 0) (i : ι) :
    m i = beta cov[R i, ∑ k, w_M k • R k; P] Var[∑ k, w_M k • R k; P] * (w_M ⬝ᵥ m) := by
  have hT : (∑ k, t k) ≠ 0 := (sum_pos (fun k _ ↦ ht k) univ_nonempty).ne'
  have hm := (exists_meanVariance_clearing_iff (posSemidef_covariance R hR) ht).1 ⟨w, hopt, hclear⟩
  have hcov (j : ι) : cov[R j, ∑ l, w_M l • R l; P] = (∑ k, t k) * m j := by
    rw [← mulVec_covariance_eq_covariance R hR w_M j, hm, Pi.smul_apply, smul_eq_mul,
      mul_inv_cancel_left₀ hT]
  refine capm_from_market_equilibrium_covariance R hR w_M m i h_var fun j k ↦ ?_
  rw [hcov, hcov]
  ring

end Clearing

end MathFinLib
