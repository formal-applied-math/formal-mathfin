/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Portfolio.FuturesHedge
public import MathFinLib.Choice.Portfolio.MarkowitzLagrangian
public import MathFinLib.Choice.Portfolio.PosSemidefCauchySchwarz
public import MathFinLib.Risk.EquicorrelationConcentration
public import MathFinLib.Risk.GaussianRiskMarkowitz

/-!
# Portfolio risk minimization

A perfect hedge can attain the universal lower bound on expected shortfall, the mean
loss. For two perfectly anticorrelated losses of equal mean and positive volatility,
only the minimum-variance weight attains it. This argument needs no distributional model.

Fix the budget and mean loss of a portfolio of jointly Gaussian losses. Every objective
`mean loss + κ · standard deviation` with `κ > 0` has the same minimizers as variance. By
`IsLawInvariant.portfolio_gaussian` this is every law-invariant, cash-additive, positively
homogeneous risk functional that is positive on standard normal losses, with expected shortfall and
value at risk above the median as instances. The Markowitz condition
therefore characterizes each optimum: the vector of marginal covariances lies in the span of
the budget and mean-loss vectors. The covariance can be singular.

For varying mean losses the objective is a mean–standard-deviation tradeoff. On a polyhedron, a
feasible point satisfying the mean–variance KKT conditions also minimizes Gaussian risk when
the variance penalty is `(t/2) Var(L)` and `t` times the candidate’s standard deviation equals
the coefficient of standard deviation in the risk objective. The comparison follows from
Yang Ye’s `pricedReturn_le_of_kkt` in `Choice/Portfolio/PosSemidefCauchySchwarz.lean`.

## Main results

* `isMinOn_iff_lagrangian_FOC_of_meanStdDev`, `le_of_kkt_of_meanStdDev`,
  `isMinOn_equal_weight_equicorrelated_of_meanStdDev`, `isMinOn_hedged_beta_of_meanStdDev`: the
  optimality results for any mean–standard-deviation objective of square-integrable losses; the VaR
  and expected shortfall statements below are instances.
* `IsLawInvariant.isMinOn_hedged_beta`: one hedge ratio is optimal for every law-invariant,
  cash-additive, positively homogeneous risk functional nonnegative on standard normal losses.
* `isMinOn_expectedShortfall_iff_of_perfect_anticorr`: unique expected shortfall minimizer
  for equal-mean, perfectly anticorrelated losses.
* `isMinOn_valueAtRisk_iff_lagrangian_FOC`, `isMinOn_expectedShortfall_iff_lagrangian_FOC`:
  the Markowitz first-order conditions for fully invested Gaussian portfolios of fixed mean loss.
* `valueAtRisk_portfolio_eq_neg_pricedReturn`, `expectedShortfall_portfolio_eq_neg_pricedReturn`:
  the risk objectives as negative priced returns at the corresponding price of risk.
* `valueAtRisk_portfolio_le_of_kkt`, `expectedShortfall_portfolio_le_of_kkt`: KKT sufficient
  conditions for the risk comparison against feasible competitors with varying mean loss.
* `isMinOn_expectedShortfall_equal_weight_equicorrelated`: equal weights minimize expected
  shortfall for a fully invested portfolio of equicorrelated Gaussian losses with common mean
  and variance.
* `isMinOn_expectedShortfall_hedged_beta`: the minimum-variance hedge ratio also minimizes
  expected shortfall for a jointly Gaussian loss and centered hedging instrument.

## References

* [H. Markowitz, *Portfolio selection*][Markowitz1952]
* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques and
  Tools*][McNeilFreyEmbrechts], Section 8.3
* [*QRM Exercise Book*][QRMExerciseBook], Ex. 8.6 (VaR) and 8.17 (normal ES formula)
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 3 (minimum-variance hedge)

## Tags

Markowitz, Gaussian, value at risk, expected shortfall, mean–standard-deviation,
constrained optimization, MSC 91G10, MSC 91G70, JEL G11
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Matrix

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → ℝ} {α m : ℝ} {w : ι → ℝ}

/-- For equal-mean losses with positive standard deviations and correlation `-1`, the
minimum-variance weight is the unique minimizer of expected shortfall at every interior
level. No assumption on the shape of the joint law is needed. -/
theorem isMinOn_expectedShortfall_iff_of_perfect_anticorr [IsProbabilityMeasure P]
    {Y Z : Ω → ℝ} (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) (hm : P[Y] = P[Z])
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hv₁ : Var[Y; P] = σ₁ ^ 2) (hv₂ : Var[Z; P] = σ₂ ^ 2)
    (hc : cov[Y, Z; P] = (-1) * σ₁ * σ₂) (hα : α ∈ Ioo 0 1) (u : ℝ) :
    IsMinOn (fun t : ℝ ↦ expectedShortfall (t • Y + (1 - t) • Z) P α) univ u ↔
      u = minVarWeightTwo σ₁ σ₂ (-1) := by
  let L := fun t : ℝ ↦ t • Y + (1 - t) • Z
  let w₀ := minVarWeightTwo σ₁ σ₂ (-1)
  have hL (t : ℝ) : MemLp (L t) 2 P := (hY.const_smul t).add (hZ.const_smul (1 - t))
  have hmean (t : ℝ) : P[L t] = P[Z] := by
    change ∫ ω, t * Y ω + (1 - t) * Z ω ∂P = _
    rw [integral_add ((hY.integrable one_le_two).const_mul _)
      ((hZ.integrable one_le_two).const_mul _), integral_const_mul, integral_const_mul, hm]
    ring
  have hbound (t : ℝ) : P[Z] ≤ expectedShortfall (L t) P α :=
    (hmean t).symm.le.trans (integral_le_expectedShortfall ((hL t).integrable one_le_two) hα)
  have hzero : Var[L w₀; P] = 0 :=
    variance_two_asset_min_eq_zero_of_perfect_anticorr hY hZ hσ₁ hσ₂ hv₁ hv₂ hc
  have heq : expectedShortfall (L w₀) P α = P[Z] :=
    ((expectedShortfall_eq_integral_iff ((hL w₀).integrable one_le_two) hα).2
      (ae_eq_integral_of_variance_eq_zero (hL w₀) hzero)).trans (hmean w₀)
  refine ⟨fun hmin ↦ ?_, fun hu ↦ ?_⟩
  · have hu : expectedShortfall (L u) P α = P[L u] :=
      (le_antisymm ((isMinOn_iff.1 hmin w₀ (mem_univ _)).trans_eq heq) (hbound u)).trans
        (hmean u).symm
    have hconst := (expectedShortfall_eq_integral_iff ((hL u).integrable one_le_two) hα).1 hu
    have hv : Var[L u; P] = 0 := by
      rw [variance_eq_integral (hL u).aemeasurable]
      apply integral_eq_zero_of_ae
      filter_upwards [hconst] with ω hω
      simp [hω]
    have hD := minVarDenom_pos_of_perfect_anticorr hσ₁ hσ₂
    by_contra hne
    have hlt := portfolioVarTwo_gt_min hD hne
    rw [minPortfolioVarTwo_perfect_anticorr, portfolioVarTwo_eq_variance hY hZ hv₁ hv₂ hc] at hlt
    exact (ne_of_gt hlt) hv
  · subst u
    exact isMinOn_iff.2 fun t _ ↦ heq.le.trans (hbound t)

/-- For square-integrable losses, a fully invested portfolio of fixed mean loss minimizes a
mean–standard-deviation objective with `κ > 0` exactly when its marginal covariances are affine
in the asset mean losses. For Gaussian losses this covers, by `IsLawInvariant.portfolio_gaussian`,
every law-invariant, cash-additive, positively homogeneous risk functional that is positive on
standard normal losses. -/
theorem isMinOn_iff_lagrangian_FOC_of_meanStdDev [IsFiniteMeasure P]
    (hX : ∀ i, MemLp (X i) 2 P)
    {F : (ι → ℝ) → ℝ} {κ : ℝ}
    (hF : ∀ w, F w =
      ∑ i, w i * P[X i] + √(w ⬝ᵥ (Matrix.of (fun i j ↦ cov[X i, X j; P]) *ᵥ w)) * κ)
    (hκ : 0 < κ) (hw₁ : ∑ i, w i = 1) (hwm : ∑ i, w i * P[X i] = m) :
    IsMinOn F {v | (∑ i, v i) = 1 ∧ (∑ i, v i * P[X i]) = m} w ↔
      ∃ l₁ l₂ : ℝ, ∀ i, cov[X i, ∑ j, w j • X j; P] = l₁ + l₂ * P[X i] := by
  rw [isMinOn_iff_isMinOn_dotProduct_mulVec_of_meanStdDev hX hF hκ
    (S := {v | (∑ i, v i) = 1 ∧ (∑ i, v i * P[X i]) = m}) (c := m) (fun _ hv ↦ hv.2) ⟨hw₁, hwm⟩]
  simp_rw [dotProduct_mulVec_covariance_eq_variance _ X hX]
  simpa only [dotProduct] using
    isMinOn_variance_iff_lagrangian_FOC X hX hw₁
      (show w ⬝ᵥ (fun i ↦ P[X i]) = m from hwm)

/-- A fully invested Gaussian portfolio of fixed mean loss minimizes VaR above the median
exactly when its marginal covariances are affine in the asset mean losses. -/
theorem isMinOn_valueAtRisk_iff_lagrangian_FOC (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P)
    (hα : α ∈ Ioo (1 / 2) 1) (hw₁ : ∑ i, w i = 1) (hwm : ∑ i, w i * P[X i] = m) :
    IsMinOn (fun v ↦ valueAtRisk (fun ω ↦ ∑ i, v i * X i ω) P α)
        {v | (∑ i, v i) = 1 ∧ (∑ i, v i * P[X i]) = m} w ↔
      ∃ l₁ l₂ : ℝ, ∀ i, cov[X i, ∑ j, w j • X j; P] = l₁ + l₂ * P[X i] :=
  have := hX.isProbabilityMeasure
  isMinOn_iff_lagrangian_FOC_of_meanStdDev (fun i ↦ (hX.eval i).memLp_two)
    (fun v ↦ valueAtRisk_portfolio_gaussian hX v ⟨by linarith [hα.1], hα.2⟩)
    (valueAtRisk_id_gaussianReal α ▸ zero_lt_valueAtRisk_id_gaussianReal hα) hw₁ hwm

/-- A fully invested Gaussian portfolio of fixed mean loss minimizes ES at any interior level
exactly when its marginal covariances are affine in the asset mean losses. -/
theorem isMinOn_expectedShortfall_iff_lagrangian_FOC
    (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P)
    (hα : α ∈ Ioo 0 1) (hw₁ : ∑ i, w i = 1) (hwm : ∑ i, w i * P[X i] = m) :
    IsMinOn (fun v ↦ expectedShortfall (fun ω ↦ ∑ i, v i * X i ω) P α)
        {v | (∑ i, v i) = 1 ∧ (∑ i, v i * P[X i]) = m} w ↔
      ∃ l₁ l₂ : ℝ, ∀ i, cov[X i, ∑ j, w j • X j; P] = l₁ + l₂ * P[X i] :=
  have := hX.isProbabilityMeasure
  isMinOn_iff_lagrangian_FOC_of_meanStdDev (fun i ↦ (hX.eval i).memLp_two)
    (fun v ↦ expectedShortfall_portfolio_gaussian hX v hα)
    (zero_lt_expectedShortfall_id_gaussianReal hα) hw₁ hwm

section Tradeoff

variable {t : ℝ} {v : ι → ℝ}
local notation "Σ" => Matrix.of (fun i j ↦ cov[X i, X j; P])

variable {F : (ι → ℝ) → ℝ} {κ : ℝ}

/-- A mean–standard-deviation objective is the negative priced return when the price of standard
deviation agrees with the coefficient `κ`. -/
theorem eq_neg_pricedReturn_of_meanStdDev
    (hF : ∀ v, F v = ∑ i, v i * P[X i] + √(v ⬝ᵥ (Σ *ᵥ v)) * κ)
    (hc : κ = t * √(w ⬝ᵥ (Σ *ᵥ w))) (v : ι → ℝ) :
    F v = -pricedReturn (fun i ↦ -P[X i]) t Σ w v := by
  rw [hF, hc, pricedReturn]
  simp only [dotProduct, neg_mul, Finset.sum_neg_distrib, mul_comm (P[X _])]
  ring

/-- Gaussian portfolio VaR is the negative priced return when the price of standard deviation
agrees with the standard normal quantile. -/
theorem valueAtRisk_portfolio_eq_neg_pricedReturn (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P)
    (hα : α ∈ Ioo 0 1) (hc : PhiInv α = t * √(w ⬝ᵥ (Σ *ᵥ w))) :
    valueAtRisk (fun ω ↦ ∑ i, v i * X i ω) P α =
      -pricedReturn (fun i ↦ -P[X i]) t Σ w v :=
  eq_neg_pricedReturn_of_meanStdDev (fun v ↦ valueAtRisk_portfolio_gaussian hX v hα) hc v

/-- Gaussian portfolio expected shortfall is the negative priced return when the price of
standard deviation agrees with the standard normal expected shortfall. -/
theorem expectedShortfall_portfolio_eq_neg_pricedReturn
    (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P) (hα : α ∈ Ioo 0 1)
    (hc : expectedShortfall id (gaussianReal 0 1) α = t * √(w ⬝ᵥ (Σ *ᵥ w))) :
    expectedShortfall (fun ω ↦ ∑ i, v i * X i ω) P α =
      -pricedReturn (fun i ↦ -P[X i]) t Σ w v :=
  eq_neg_pricedReturn_of_meanStdDev (fun v ↦ expectedShortfall_portfolio_gaussian hX v hα) hc v

variable {κ' : Type*} [Fintype κ'] {a : κ' → ι → ℝ} {b u : κ' → ℝ}

/-- For square-integrable losses, a mean–variance KKT candidate has no greater value of a
mean–standard-deviation objective than any feasible competitor, when the nonnegative variance
penalty `t / 2` matches its coefficient via `κ = t · sd(w)`. A feasible candidate is therefore a
global minimizer. -/
theorem le_of_kkt_of_meanStdDev [IsFiniteMeasure P] (hX : ∀ i, MemLp (X i) 2 P)
    (hF : ∀ v, F v = ∑ i, v i * P[X i] + √(v ⬝ᵥ (Σ *ᵥ v)) * κ)
    (ht : 0 ≤ t) (hc : κ = t * √(w ⬝ᵥ (Σ *ᵥ w)))
    (hu : ∀ k, 0 ≤ u k) (hstat : (fun i ↦ P[X i]) + t • Σ *ᵥ w = -∑ k, u k • a k)
    (hcs : ∀ k, u k * (a k ⬝ᵥ w - b k) = 0) (hv : ∀ k, a k ⬝ᵥ v ≤ b k) :
    F w ≤ F v := by
  rw [eq_neg_pricedReturn_of_meanStdDev hF hc, eq_neg_pricedReturn_of_meanStdDev hF hc]
  exact neg_le_neg (pricedReturn_le_of_kkt
    (posSemidef_covariance X hX) ht hu
    (by simpa only [Pi.neg_def, neg_neg] using hstat) hcs hv)

/-- A Gaussian mean–variance KKT candidate has no greater VaR than any feasible competitor
when the nonnegative variance penalty `t / 2` matches the upper-tail VaR coefficient via
`Φ⁻¹(α) = t · sd(w)`. A feasible candidate is therefore a global minimizer. -/
theorem valueAtRisk_portfolio_le_of_kkt (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P)
    (hα : α ∈ Ioo (1 / 2) 1) (ht : 0 ≤ t) (hc : PhiInv α = t * √(w ⬝ᵥ (Σ *ᵥ w)))
    (hu : ∀ k, 0 ≤ u k) (hstat : (fun i ↦ P[X i]) + t • Σ *ᵥ w = -∑ k, u k • a k)
    (hcs : ∀ k, u k * (a k ⬝ᵥ w - b k) = 0) (hv : ∀ k, a k ⬝ᵥ v ≤ b k) :
    valueAtRisk (fun ω ↦ ∑ i, w i * X i ω) P α ≤ valueAtRisk (fun ω ↦ ∑ i, v i * X i ω) P α :=
  have := hX.isProbabilityMeasure
  le_of_kkt_of_meanStdDev (fun i ↦ (hX.eval i).memLp_two)
    (fun v ↦ valueAtRisk_portfolio_gaussian hX v ⟨by linarith [hα.1], hα.2⟩) ht hc hu hstat hcs hv

/-- A Gaussian mean–variance KKT candidate has no greater expected shortfall than any feasible
competitor when the nonnegative variance penalty `t / 2` matches the standard normal expected
shortfall coefficient via `ES_α(N(0, 1)) = t · sd(w)`. A feasible candidate is a global
minimizer. -/
theorem expectedShortfall_portfolio_le_of_kkt (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P)
    (hα : α ∈ Ioo 0 1) (ht : 0 ≤ t)
    (hc : expectedShortfall id (gaussianReal 0 1) α = t * √(w ⬝ᵥ (Σ *ᵥ w)))
    (hu : ∀ k, 0 ≤ u k) (hstat : (fun i ↦ P[X i]) + t • Σ *ᵥ w = -∑ k, u k • a k)
    (hcs : ∀ k, u k * (a k ⬝ᵥ w - b k) = 0) (hv : ∀ k, a k ⬝ᵥ v ≤ b k) :
    expectedShortfall (fun ω ↦ ∑ i, w i * X i ω) P α ≤
      expectedShortfall (fun ω ↦ ∑ i, v i * X i ω) P α :=
  have := hX.isProbabilityMeasure
  le_of_kkt_of_meanStdDev (fun i ↦ (hX.eval i).memLp_two)
    (fun v ↦ expectedShortfall_portfolio_gaussian hX v hα)
    ht hc hu hstat hcs hv

end Tradeoff

/-! ### Equicorrelation and hedging -/

/-- Equal weights minimize a mean–standard-deviation objective with `κ ≥ 0` over the budget set
when square-integrable factors have common mean, common variance `v`, and common cross-covariance
`ρ v` with `ρ ≤ 1`. -/
theorem isMinOn_equal_weight_equicorrelated_of_meanStdDev [Nonempty ι]
    [IsFiniteMeasure P] (hX : ∀ i, MemLp (X i) 2 P) {F : (ι → ℝ) → ℝ} {κ : ℝ}
    (hF : ∀ w, F w =
      ∑ i, w i * P[X i] + √(w ⬝ᵥ (Matrix.of (fun i j ↦ cov[X i, X j; P]) *ᵥ w)) * κ)
    (hκ : 0 ≤ κ) {v ρ : ℝ} (hρ : ρ ≤ 1) (hmean : ∀ i, P[X i] = m) (hvar : ∀ i, Var[X i; P] = v)
    (hcov : ∀ i j, i ≠ j → cov[X i, X j; P] = ρ * v) :
    IsMinOn F {w | (∑ i, w i) = 1} (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hv : 0 ≤ v := (variance_nonneg (X i) P).trans_eq (hvar i)
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h₁ : ∑ _ : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hd]
  have hμ {w : ι → ℝ} (hw : ∑ i, w i = 1) : ∑ i, w i * P[X i] = m := by
    simp only [hmean, ← Finset.sum_mul, hw, one_mul]
  refine isMinOn_iff.2 fun w hw ↦ ?_
  rw [hF, hF, hμ h₁, hμ hw]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt <|
    isMinOn_iff.1 (isMinOn_dotProduct_mulVec_equicorrelated hv hρ
      (fun j ↦ (covariance_self (hX j).aemeasurable).trans (hvar j)) hcov) w hw) hκ) _

/-- Equal weights minimize expected shortfall over the budget set when the Gaussian factors
have common mean, common variance `v`, and common cross-covariance `ρ v` with `ρ ≤ 1`. -/
theorem isMinOn_expectedShortfall_equal_weight_equicorrelated [Nonempty ι]
    (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P) (hα : α ∈ Ioo 0 1)
    {v ρ : ℝ} (hρ : ρ ≤ 1) (hmean : ∀ i, P[X i] = m) (hvar : ∀ i, Var[X i; P] = v)
    (hcov : ∀ i j, i ≠ j → cov[X i, X j; P] = ρ * v) :
    IsMinOn (fun w ↦ expectedShortfall (fun ω ↦ ∑ i, w i * X i ω) P α)
      {w | (∑ i, w i) = 1} (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) :=
  have := hX.isProbabilityMeasure
  isMinOn_equal_weight_equicorrelated_of_meanStdDev (fun i ↦ (hX.eval i).memLp_two)
    (fun w ↦ expectedShortfall_portfolio_gaussian hX w hα)
    (zero_lt_expectedShortfall_id_gaussianReal hα).le hρ hmean hvar hcov

/-- For a square-integrable exposure and hedging instrument, the latter of nonzero variance, the
minimum-variance hedge ratio also minimizes every objective `E Y + sd(Y − h Z) κ` with `κ ≥ 0`. -/
theorem isMinOn_hedged_beta_of_meanStdDev [IsFiniteMeasure P] {Y Z : Ω → ℝ}
    (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) {F : ℝ → ℝ} {κ : ℝ}
    (hF : ∀ h, F h = P[Y] + √Var[fun ω ↦ Y ω - h * Z ω; P] * κ) (hκ : 0 ≤ κ)
    (hZvar : Var[Z; P] ≠ 0) :
    IsMinOn F univ (beta cov[Y, Z; P] Var[Z; P]) := by
  refine isMinOn_iff.2 fun h _ ↦ ?_
  rw [hF, hF]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
    (variance_hedged_min_eq_beta hY hZ hZvar h)) hκ) _

/-- **One hedge ratio for every law-invariant risk measure.** For a jointly Gaussian exposure and
a mean-zero hedging instrument of nonzero variance, the minimum-variance hedge ratio minimizes
`ρ(Y − h Z)` for every law-invariant, cash-additive, positively homogeneous `ρ` that is
nonnegative on standard normal losses. -/
theorem IsLawInvariant.isMinOn_hedged_beta {ρ : (Ω → ℝ) → ℝ} {κ : ℝ} (hρ : IsLawInvariant P ρ)
    (hcash : ∀ L, Integrable L P → ∀ c : ℝ, ρ (fun ω ↦ L ω + c) = ρ L + c)
    (hhom : ∀ L, Integrable L P → ∀ c : ℝ, 0 ≤ c → ρ (fun ω ↦ c * L ω) = c * ρ L)
    (hκ : ∀ N, HasLaw N (gaussianReal 0 1) P → ρ N = κ) (hκ0 : 0 ≤ κ) {Y Z : Ω → ℝ}
    (hYZ : HasGaussianLaw (fun ω ↦ (Y ω, Z ω)) P) (hZmean : P[Z] = 0) (hZvar : Var[Z; P] ≠ 0) :
    IsMinOn (fun h ↦ ρ (fun ω ↦ Y ω - h * Z ω)) univ (beta cov[Y, Z; P] Var[Z; P]) := by
  have := hYZ.isProbabilityMeasure
  refine isMinOn_hedged_beta_of_meanStdDev hYZ.fst.memLp_two hYZ.snd.memLp_two
    (fun h ↦ ?_) hκ0 hZvar
  have hL : HasGaussianLaw (fun ω ↦ Y ω - h * Z ω) P := by
    simpa using hYZ.map_fun
      ((ContinuousLinearMap.fst ℝ ℝ ℝ) - h • (ContinuousLinearMap.snd ℝ ℝ ℝ))
  rw [hρ.eq_of_hasGaussianLaw hcash hhom hκ hL,
    integral_sub hYZ.fst.integrable (hYZ.snd.integrable.const_mul h), integral_const_mul,
    hZmean, mul_zero, sub_zero]

/-- For a jointly Gaussian exposure and a mean-zero hedging instrument of nonzero variance,
the minimum-variance hedge ratio also minimizes expected shortfall at every interior level. -/
theorem isMinOn_expectedShortfall_hedged_beta {Y Z : Ω → ℝ}
    (hYZ : HasGaussianLaw (fun ω ↦ (Y ω, Z ω)) P) (hα : α ∈ Ioo 0 1)
    (hZmean : P[Z] = 0) (hZvar : Var[Z; P] ≠ 0) :
    IsMinOn (fun h ↦ expectedShortfall (fun ω ↦ Y ω - h * Z ω) P α) univ
      (beta cov[Y, Z; P] Var[Z; P]) :=
  have := hYZ.isProbabilityMeasure
  (isLawInvariant_expectedShortfall α).isMinOn_hedged_beta
    (fun _ hL m ↦ expectedShortfall_add_const hL hα m)
    (fun _ hL _ hc ↦ expectedShortfall_const_mul hL hα hc)
    (fun _ hN ↦ expectedShortfall_congr_map (hN.map_eq.trans Measure.map_id.symm) α)
    (zero_lt_expectedShortfall_id_gaussianReal hα).le hYZ hZmean hZvar

end MathFinLib
