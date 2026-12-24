/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Hedging a claim when borrowing costs more than lending earns

In the Black–Scholes market the bank usually pays the rate on savings that it charges on loans. Here
it lends at `R` and pays `r ≤ R`. A trader holds the stock, an account that earns `r` and never
goes below zero, and a loan that costs `R`. The rules of the market are no longer linear: the wealth
`y` of a trader with the amount `z / σ` in the stock changes at a rate that contains the penalty
`(R - r) (z / σ - y)⁺` on the money borrowed. The cost of a hedge is then not an expectation under
one pricing measure. It is the solution of a backward stochastic differential equation, with the
driver `hedgeDriver`.

For a square-integrable claim `ξ` at `T`:

* the solution `Y` is the value of a hedge, which holds the amount `Z / σ` in the stock and lends or
  borrows the rest, never both at once;
* no hedge has a smaller value at any time, so `Y` is the least cost of hedging;
* `Y` is at least the price with any single rate between `r` and `R`, in particular with the lending
  rate and with the borrowing rate. With `r = R` it is the price with that rate.

The last point is the comparison theorem: the driver with two rates is larger than the driver with
one rate between them. With one rate the equation is linear, and its solution is the price
`E[H_T ξ | ℱ_t] / H_t` for the state-price density `H` of the Black–Scholes market with this rate.

Limits: the coefficients are constant, there is one stock, and hedges have a value and a stock
position that are square integrable in time and outcome. That the price with one rate is the
expectation of the discounted claim under the risk-neutral measure of the library's Black–Scholes
market is not shown here. Only the seller of the claim is treated. What a buyer can pay is `-Y` for
the claim `-ξ`, and need not be the same number.

## Main definitions

* `IsHedge`: self-financing holdings that respect the two accounts and cover the claim.
* `hedgeDriver`, `hedgeHoldings`: the driver, and the hedge read off a solution.
* `singleRatePrice`: the price of the claim in the market with one rate.

## Main results

* `exists_least_hedge`: the least cost of a hedge, and its comparison with the prices with one rate.
* `isHedge_hedgeHoldings`, `IsHedge.le_value`: a solution is the value of a hedge, and no hedge is
  cheaper.
* `ae_eq_singleRatePrice`: with one rate the solution is the price under the state-price density.

## References

* [N. El Karoui, S. Peng and M. C. Quenez, *Backward Stochastic Differential Equations in
  Finance*][ElKarouiPengQuenez1997]
* [W. Yang, *Backward Stochastic Differential Equations in Financial Mathematics*][Yang2023BSDE],
  Example 3.15

## Tags

borrowing rate, lending rate, superhedging, backward stochastic differential equation, comparison
theorem, Black–Scholes model, MSC 60H10, MSC 91G20
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ContinuousMarket MathFinLib.Contracts.BlackScholes
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc natFiltration)
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation)
open MathFinLib.FilteredIto.CommonPredictable (timeMeasureT)
open scoped NNReal ENNReal

namespace MathFinLib.Examples.TwoInterestRates

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {S₀ m σ r R ρ : ℝ} {ξ : Ω → ℝ}

/-! ### The market -/

/-- The prices of the stock, of the account that lends at the rate `r` and of the account that
borrows at the rate `R`. The stock is the one of the Black–Scholes market. -/
def prices (S₀ m σ r R : ℝ) (W : ℝ≥0 → Ω → ℝ) : Fin 3 → ℝ≥0 → Ω → ℝ :=
  ![pathAssets S₀ m σ W (), fun t _ ↦ Real.exp (r * t), fun t _ ↦ Real.exp (R * t)]

/-- The value of the holdings `φ`. -/
def value (S₀ m σ r R : ℝ) (W : ℝ≥0 → Ω → ℝ) (φ : Fin 3 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i, φ i t ω * prices S₀ m σ r R W i t ω

/-- The Brownian motion as a family with one member, on its own information with the null events
added. -/
theorem isBrownianFamily (hW : IsPreBrownianReal W μ) (hWm : ∀ t, Measurable (W t)) :
    IsBrownianFamily (fun _ : Unit ↦ W) (nullAugmentation (natFiltration hWm) μ) μ :=
  (IsBrownianFamily.singleton (hW.isFilteredPreBrownian hWm)).nullAugmentation

/-- **A hedge of the claim `ξ` at `T`**: self-financing holdings that never borrow on the lending
account and never lend on the borrowing account, whose value at `T` covers the claim. The value of
the portfolio and the amount in the stock are square integrable in time and outcome. -/
structure IsHedge (hW : IsPreBrownianReal W μ) (hWm : ∀ t, Measurable (W t)) (T : ℝ≥0)
    (S₀ m σ r R : ℝ) (ξ : Ω → ℝ) (φ : Fin 3 → ℝ≥0 → Ω → ℝ) : Prop where
  selfFinancing : IsSelfFinancingPortfolio (isBrownianFamily hW hWm) T (prices S₀ m σ r R W) φ
  lending : ∀ t ω, 0 ≤ φ 1 t ω
  borrowing : ∀ t ω, φ 2 t ω ≤ 0
  value_sq : ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖value S₀ m σ r R W φ t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞
  stock_sq : ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖φ 0 t ω * pathAssets S₀ m σ W () t ω‖ₑ ^ 2
    ∂timeMeasure ∂μ ≠ ∞
  covers : ∀ᵐ ω ∂μ, ξ ω ≤ value S₀ m σ r R W φ T ω

/-- The driver of the hedging equation. With wealth `y` and `z = σ` times the amount in the stock,
interest is earned at the rate `r` on `y`, the premium `m - r` on the amount in the stock, and the
spread `R - r` is paid on the loan `(z / σ - y)⁺`. -/
def hedgeDriver (m σ r R y z : ℝ) : ℝ :=
  -(r * y) - (m - r) / σ * z + (R - r) * max (z / σ - y) 0

/-- The state-price density of the Black–Scholes market with the single rate `ρ`:
`H_t = exp(-(ρ + θ² / 2) t - θ W_t)` with `θ = (m - ρ) / σ`. The market has `σ ≠ 0`; for `σ = 0`
Lean reads `θ` as `0`. -/
def stateDensity (m σ ρ : ℝ) (W : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  pathAssets 1 (-ρ) (-((m - ρ) / σ)) W ()

/-- The price at the time `t` of a square-integrable claim `ξ` in the Black–Scholes market with the
single rate `ρ`, `E[H_T ξ | ℱ_t] / H_t` for the state-price density `H`. -/
def singleRatePrice (μ : Measure Ω) (hWm : ∀ t, Measurable (W t)) (T : ℝ≥0) (m σ ρ : ℝ)
    (ξ : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (stateDensity m σ ρ W t ω)⁻¹ * (μ[fun ω ↦ stateDensity m σ ρ W T ω * ξ ω |
    nullAugmentation (natFiltration hWm) μ t]) ω

/-! ### The driver -/

/-- The driver with two rates is the largest of the drivers with one rate between them. -/
theorem hedgeDriver_self_le (hρ : ρ ∈ Icc r R) (y z : ℝ) :
    hedgeDriver m σ ρ ρ y z ≤ hedgeDriver m σ r R y z := by
  have h1 : hedgeDriver m σ ρ ρ y z = hedgeDriver m σ r r y z + (ρ - r) * (z / σ - y) := by
    simp only [hedgeDriver]
    ring
  have h2 : hedgeDriver m σ r R y z
      = hedgeDriver m σ r r y z + (R - r) * max (z / σ - y) 0 := by
    simp only [hedgeDriver]
    ring
  rw [h1, h2]
  refine (add_le_add_iff_left _).2 ?_
  rcases le_total (z / σ - y) 0 with h | h
  · rw [max_eq_right h, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hρ.1) h
  · rw [max_eq_left h]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right hρ.2 r) h

omit [IsProbabilityMeasure μ] in
/-- The driver with two rates satisfies the Lipschitz condition of the existence theorem. -/
theorem exists_isLipschitzDriver (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (T : ℝ≥0) (m σ r R : ℝ) :
    ∃ K, IsLipschitzDriver ℱ μ T K fun _ _ y (z : Unit → ℝ) ↦ hedgeDriver m σ r R y (z ()) := by
  let K : ℝ≥0 := ‖r‖₊ + ‖(m - r) / σ‖₊ + ‖R - r‖₊ * (‖σ⁻¹‖₊ + 1)
  refine ⟨K, fun _ _ ↦ stronglyMeasurable_const, fun _ _ _ ↦ LipschitzWith.of_dist_le_mul
    fun p q ↦ ?_, by simp [hedgeDriver]⟩
  have hy : |p.1 - q.1| ≤ dist p q := (Real.dist_eq _ _).ge.trans (le_max_left _ _)
  have hz : |p.2 () - q.2 ()| ≤ dist p q :=
    (Real.dist_eq _ _).ge.trans ((dist_le_pi_dist p.2 q.2 ()).trans (le_max_right _ _))
  have hmax : |max (p.2 () / σ - p.1) 0 - max (q.2 () / σ - q.1) 0| ≤ (|σ⁻¹| + 1) * dist p q := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show p.2 () / σ - p.1 - (q.2 () / σ - q.1) = σ⁻¹ * (p.2 () - q.2 ()) - (p.1 - q.1) by ring,
      add_mul, one_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ hy)
    rw [abs_mul]
    gcongr
  rw [Real.dist_eq, show hedgeDriver m σ r R p.1 (p.2 ()) - hedgeDriver m σ r R q.1 (q.2 ())
    = -r * (p.1 - q.1) + -((m - r) / σ) * (p.2 () - q.2 ())
      + (R - r) * (max (p.2 () / σ - p.1) 0 - max (q.2 () / σ - q.1) 0) by
    simp only [hedgeDriver]; ring]
  refine (abs_add_three _ _ _).trans ?_
  simp only [abs_mul, abs_neg]
  calc |r| * |p.1 - q.1| + |(m - r) / σ| * |p.2 () - q.2 ()|
        + |R - r| * |max (p.2 () / σ - p.1) 0 - max (q.2 () / σ - q.1) 0|
    _ ≤ |r| * dist p q + |(m - r) / σ| * dist p q + |R - r| * ((|σ⁻¹| + 1) * dist p q) := by
      gcongr
    _ = K * dist p q := by
      simp only [K, NNReal.coe_add, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
      ring

/-! ### The prices as Itô processes -/

/-- Exponentials of time have no noise. -/
theorem hasItoDifferential_prices (hW : IsPreBrownianReal W μ) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (T : ℝ≥0) (S₀ m σ r R : ℝ) (i : Fin 3) :
    HasItoDifferential (isBrownianFamily hW hWm) T (prices S₀ m σ r R W i)
      ((![fun t ω ↦ m * pathAssets S₀ m σ W () t ω, fun t _ ↦ r * Real.exp (r * t),
        fun t _ ↦ R * Real.exp (R * t)] : Fin 3 → ℝ≥0 → Ω → ℝ) i)
      fun _ ↦ (![fun t ω ↦ σ * pathAssets S₀ m σ W () t ω, fun _ _ ↦ 0, fun _ _ ↦ 0] :
        Fin 3 → ℝ≥0 → Ω → ℝ) i := by
  let : IsProbabilityMeasure (market μ hWm S₀ m r σ).P := ‹IsProbabilityMeasure μ›
  let : IsProbabilityMeasure (market μ hWm S₀ m R σ).P := ‹IsProbabilityMeasure μ›
  fin_cases i
  · exact (itoMarket hW hWm hWc T S₀ m r σ).hasItoDifferential_asset
  · exact (itoMarket hW hWm hWc T S₀ m r σ).hasItoDifferential_numeraire
  · exact (itoMarket hW hWm hWc T S₀ m R σ).hasItoDifferential_numeraire

/-- The representation property on the information of the Brownian motion. -/
theorem hasPredictableRepresentation (hW : IsPreBrownianReal W μ) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (T : ℝ≥0) :
    HasPredictableRepresentation (isBrownianFamily hW hWm) T := by
  have h1 := IsBrownianFamily.singleton (hW.isFilteredPreBrownian hWm)
  have key : ∀ (𝓖 : Filtration ℝ≥0 mΩ) (_ : jointNatFiltration (fun _ : Unit ↦ hWm) = 𝓖)
      (h : IsBrownianFamily (fun _ : Unit ↦ W) 𝓖 μ), HasPredictableRepresentation h T := by
    rintro 𝓖 rfl h
    exact hasPredictableRepresentation_jointNatFiltration h (fun _ ↦ hWc) T
  exact (key _ (jointNatFiltration_of_unique _) h1).nullAugmentation

/-! ### The hedge from the backward equation -/

/-- The hedge with the wealth `y` and the amount `z / σ` in the stock: what is left of the wealth
is lent, what is missing is borrowed, and never both at once. -/
def hedgeHoldings (S₀ m σ r R : ℝ) (W Y : ℝ≥0 → Ω → ℝ) (Z : ℝ≥0 → Ω → Unit → ℝ) :
    Fin 3 → ℝ≥0 → Ω → ℝ :=
  ![fun t ω ↦ Z t ω () / σ / pathAssets S₀ m σ W () t ω,
    fun t ω ↦ max (Y t ω - Z t ω () / σ) 0 / Real.exp (r * t),
    fun t ω ↦ -(max (Z t ω () / σ - Y t ω) 0 / Real.exp (R * t))]

omit mΩ in
private lemma pathAssets_ne_zero (hS₀ : S₀ ≠ 0) (t : ℝ≥0) (ω : Ω) :
    pathAssets S₀ m σ W () t ω ≠ 0 := mul_ne_zero hS₀ (Real.exp_pos _).ne'

private lemma max_sub_max (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]

omit mΩ in
/-- The hedge has the value `Y` at every time and outcome. -/
theorem value_hedgeHoldings (hS₀ : S₀ ≠ 0) (Y : ℝ≥0 → Ω → ℝ) (Z : ℝ≥0 → Ω → Unit → ℝ) (t : ℝ≥0)
    (ω : Ω) : value S₀ m σ r R W (hedgeHoldings S₀ m σ r R W Y Z) t ω = Y t ω := by
  have h1 := pathAssets_ne_zero (m := m) (σ := σ) (W := W) hS₀ t ω
  have h2 := max_sub_max (Y t ω - Z t ω () / σ)
  rw [neg_sub] at h2
  simp only [value, hedgeHoldings, prices, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ (Real.exp_pos _).ne', neg_mul,
    div_mul_cancel₀ _ (Real.exp_pos _).ne']
  linarith

/-- **A solution of the backward equation is the value of a hedge.** The hedge covers the claim
exactly, and its value is `Y` at every time and outcome. -/
theorem isHedge_hedgeHoldings (hW : IsPreBrownianReal W μ) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hσ : σ ≠ 0) (hS₀ : S₀ ≠ 0) {Y : ℝ≥0 → Ω → ℝ}
    {Z : ℝ≥0 → Ω → Unit → ℝ}
    (h : IsScalarBSDESolution (isBrownianFamily hW hWm) T
      (fun _ _ y z ↦ hedgeDriver m σ r R y (z ())) ξ Y Z) :
    IsHedge hW hWm T S₀ m σ r R ξ (hedgeHoldings S₀ m σ r R W Y Z) := by
  obtain ⟨hYa, hYc, hY2, hZ2, -, hZ, heq⟩ := isScalarBSDESolution_iff.1 h
  have hv := value_hedgeHoldings (m := m) (σ := σ) (r := r) (R := R) (W := W) hS₀ Y Z
  have hS1 (t : ℝ≥0) (ω : Ω) : hedgeHoldings S₀ m σ r R W Y Z 0 t ω * pathAssets S₀ m σ W () t ω
      = σ⁻¹ * Z t ω () := by
    simp only [hedgeHoldings, Matrix.cons_val_zero]
    rw [div_mul_cancel₀ _ (pathAssets_ne_zero hS₀ t ω), div_eq_inv_mul]
  have hYp : IsStronglyPredictable (nullAugmentation (natFiltration hWm) μ) Y :=
    hYa.isStronglyPredictable_of_leftContinuous fun ω _ ↦ (hYc ω).continuousWithinAt
  have hSp : IsStronglyPredictable (nullAugmentation (natFiltration hWm) μ)
      (pathAssets S₀ m σ W ()) :=
    CommonLift.predictable_mono (fun _ ↦ le_sup_left)
      (isStronglyPredictable_pathAssets hWm hWc S₀ m σ)
  have hZp := (hZ ()).predictable
  have hexp (a : ℝ) : IsStronglyPredictable (nullAugmentation (natFiltration hWm) μ)
      fun (t : ℝ≥0) (_ : Ω) ↦ Real.exp (a * t) :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous (fun _ ↦ stronglyMeasurable_const)
      fun _ _ ↦ (by fun_prop : Continuous fun t : ℝ≥0 ↦ Real.exp (a * t)).continuousWithinAt
  refine ⟨(isSelfFinancingPortfolio_iff (fun _ ↦ hWc)
    (hasItoDifferential_prices hW hWm hWc T S₀ m σ r R)).2 ⟨fun i ↦ ?_, ?_⟩, fun t ω ↦ ?_,
    fun t ω ↦ ?_, by simpa only [hv] using hY2, ?_, ?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := (nullAugmentation (natFiltration hWm) μ).predictable
    have h1 : Measurable (Function.uncurry Y) := hYp.measurable
    have h2 : Measurable fun p : ℝ≥0 × Ω ↦ Z p.1 p.2 () := hZp.measurable
    have h3 : Measurable (Function.uncurry (pathAssets S₀ m σ W ())) := hSp.measurable
    have h4 (a : ℝ) : Measurable fun p : ℝ≥0 × Ω ↦ Real.exp (a * p.1) := (hexp a).measurable
    fin_cases i
    · exact ((h2.div_const σ).div h3).stronglyMeasurable
    · exact (((h1.sub (h2.div_const σ)).max measurable_const).div (h4 r)).stronglyMeasurable
    · exact ((((h2.div_const σ).sub h1).max measurable_const).div (h4 R)).neg.stronglyMeasurable
  · refine (IsBSDESolution.hasItoDifferential h (fun _ ↦ hWc) ()).congr
      (ae_of_all _ fun ω t _ ↦ (hv t ω).symm) (ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ ?_)
      fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ ?_
    · have h1 := pathAssets_ne_zero (m := m) (σ := σ) (W := W) hS₀ t ω
      have h2 := max_sub_max (Y t ω - Z t ω () / σ)
      rw [neg_sub] at h2
      simp only [hedgeHoldings, hedgeDriver, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      have h3 : Z t ω () / σ / pathAssets S₀ m σ W () t ω * (m * pathAssets S₀ m σ W () t ω)
          = m * (Z t ω () / σ) := by field_simp
      have h4 (a x : ℝ) : x / Real.exp (a * t) * (a * Real.exp (a * t)) = a * x := by field_simp
      rw [h3, h4, neg_mul, h4, eq_add_of_sub_eq h2]
      ring
    · have h1 := pathAssets_ne_zero (m := m) (σ := σ) (W := W) hS₀ t ω
      simp only [hedgeHoldings, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_zero, add_zero]
      field_simp
  · exact div_nonneg (le_max_right _ _) (Real.exp_pos _).le
  · exact neg_nonpos.2 (div_nonneg (le_max_right _ _) (Real.exp_pos _).le)
  · have h1 (t : ℝ≥0) (ω : Ω) : ‖Z t ω‖ₑ = ‖Z t ω ()‖ₑ := enorm_const_unit (Z t ω ())
    simp only [hS1, eNorm_mul, mul_pow, h1] at hZ2 ⊢
    simp only [lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
    exact ENNReal.mul_ne_top (by finiteness) hZ2
  · filter_upwards [heq] with ω h1
    rw [hv, h1 T le_rfl]
    simp

/-- **No hedge is cheaper**: at every time up to `T`, the value of a hedge is at least the solution
of the backward equation, almost surely. -/
theorem IsHedge.le_value {hW : IsPreBrownianReal W μ} {hWm : ∀ t, Measurable (W t)}
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hσ : σ ≠ 0) (hrR : r ≤ R)
    {φ : Fin 3 → ℝ≥0 → Ω → ℝ} (hφ : IsHedge hW hWm T S₀ m σ r R ξ φ) {Y : ℝ≥0 → Ω → ℝ}
    {Z : ℝ≥0 → Ω → Unit → ℝ}
    (h : IsScalarBSDESolution (isBrownianFamily hW hWm) T
      (fun _ _ y z ↦ hedgeDriver m σ r R y (z ())) ξ Y Z) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω ≤ value S₀ m σ r R W φ t ω := by
  obtain ⟨-, -, hY2, hZ2, -, _, heq⟩ := isScalarBSDESolution_iff.1 h
  obtain ⟨hφp, hV⟩ := (isSelfFinancingPortfolio_iff (fun _ ↦ hWc)
    (hasItoDifferential_prices hW hWm hWc T S₀ m σ r R)).1 hφ.selfFinancing
  obtain ⟨K, hK⟩ := exists_isLipschitzDriver (nullAugmentation (natFiltration hWm) μ) μ T m σ r R
  let V := value S₀ m σ r R W φ
  let p (t : ℝ≥0) (ω : Ω) : ℝ := φ 0 t ω * pathAssets S₀ m σ W () t ω
  let D (t : ℝ≥0) (ω : Ω) : ℝ := -φ 2 t ω * Real.exp (R * t)
  have hSp : IsStronglyPredictable (nullAugmentation (natFiltration hWm) μ)
      (pathAssets S₀ m σ W ()) :=
    CommonLift.predictable_mono (fun _ ↦ le_sup_left)
      (isStronglyPredictable_pathAssets hWm hWc S₀ m σ)
  have hle := (nullAugmentation (natFiltration hWm) μ).predictable_le_prod
  have hφm (i : Fin 3) : Measurable fun q : ℝ≥0 × Ω ↦ φ i q.1 q.2 := ((hφp i).mono hle).measurable
  have hSm : Measurable fun q : ℝ≥0 × Ω ↦ pathAssets S₀ m σ W () q.1 q.2 :=
    (hSp.mono hle).measurable
  have hVe (t : ℝ≥0) (ω : Ω) : V t ω = p t ω + φ 1 t ω * Real.exp (r * t) - D t ω := by
    simp only [V, p, D, value, prices, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  -- the difference of the solution and the value of the hedge
  have hX : HasItoDifferential (isBrownianFamily hW hWm) T (fun t ω ↦ Y t ω - V t ω)
      (fun t ω ↦ -(hedgeDriver m σ r R (Y t ω) (Z t ω ()) + (m * p t ω
        + r * (φ 1 t ω * Real.exp (r * t)) - R * D t ω)))
      fun j t ω ↦ Z t ω j - σ * p t ω := by
    refine ((IsBSDESolution.hasItoDifferential h (fun _ ↦ hWc) ()).sub hV (fun _ ↦ hWc)).congr
      (ae_of_all _ fun ω t _ ↦ rfl) (ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ ?_)
      fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ ?_
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        p, D]
      ring
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        p, mul_zero, add_zero]
      ring
  have hVm : Measurable (Function.uncurry V) := by
    have h1 : Function.uncurry V = fun q : ℝ≥0 × Ω ↦ φ 0 q.1 q.2 * pathAssets S₀ m σ W () q.1 q.2
        + φ 1 q.1 q.2 * Real.exp (r * q.1) - -φ 2 q.1 q.2 * Real.exp (R * q.1) :=
      funext fun q ↦ hVe q.1 q.2
    rw [h1]
    exact (((hφm 0).mul hSm).add ((hφm 1).mul (by fun_prop))).sub
      ((hφm 2).neg.mul (by fun_prop))
  have hpm : Measurable (Function.uncurry fun t ω (_ : Unit) ↦ σ * p t ω) :=
    measurable_pi_iff.2 fun _ ↦ ((hφm 0).mul hSm).const_mul σ
  have hp2 : ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖fun _ : Unit ↦ σ * p t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞ := by
    simp only [enorm_const_unit, eNorm_mul, mul_pow]
    simp only [lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
    exact ENNReal.mul_ne_top (by finiteness) hφ.stock_sq
  have key := hX.ae_forall_nonpos_of_terminal (K := K) (fun _ ↦ hWc)
    (lintegral_setLIntegral_sub_sq_ne_top hVm hY2 hφ.value_sq)
    (lintegral_setLIntegral_sub_sq_ne_top hpm hZ2 hp2) (ae_of_all _ fun ω ↦ ?_) ?_
  · exact key.mono fun ω h1 t ht ↦ sub_nonpos.1 (h1 t ht)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    -- the loan is at least what the wealth lacks to pay for the stock
    have hD : max (σ * p t ω / σ - V t ω) 0 ≤ D t ω := by
      have h1 : 0 ≤ φ 1 t ω * Real.exp (r * t) := mul_nonneg (hφ.lending t ω) (Real.exp_pos _).le
      have h2 : 0 ≤ D t ω := mul_nonneg (neg_nonneg.2 (hφ.borrowing t ω)) (Real.exp_pos _).le
      rw [mul_div_cancel_left₀ _ hσ, hVe]
      exact max_le (by linarith) h2
    have hdr : m * p t ω + r * (φ 1 t ω * Real.exp (r * t)) - R * D t ω
        ≤ -hedgeDriver m σ r R (V t ω) (σ * p t ω) := by
      have h1 := mul_le_mul_of_nonneg_left hD (sub_nonneg.2 hrR)
      have h2 : (m - r) / σ * (σ * p t ω) = (m - r) * p t ω := by field_simp
      have h3 : φ 1 t ω * Real.exp (r * t) = V t ω - p t ω + D t ω := by rw [hVe]; ring
      rw [hedgeDriver, h2, h3]
      linarith
    have hLip := (le_abs_self _).trans ((Real.dist_eq _ _).ge.trans
      ((hK.lipschitz t ht.2 ω).dist_le_mul (Y t ω, Z t ω) (V t ω, fun _ ↦ σ * p t ω)))
    refine (add_le_add_right hdr _).trans (le_trans (by simpa [sub_eq_add_neg] using hLip)
      (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg))
    rw [dist_eq_norm, Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  · filter_upwards [heq, hφ.covers] with ω h1 h2
    have h3 : Y T ω = ξ ω := by
      rw [h1 T le_rfl]
      simp
    rw [h3]
    exact sub_nonpos.2 h2

/-! ### The price with one rate -/

omit [IsProbabilityMeasure μ] in
/-- Second moments of a geometric Brownian motion are bounded up to `T`. -/
private lemma lintegral_sq_pathAssets_le (hW : IsPreBrownianReal W μ) (a b : ℝ) {s : ℝ≥0}
    (hs : s ≤ T) : ∫⁻ ω, ‖pathAssets 1 a b W () s ω‖ₑ ^ 2 ∂μ
      ≤ ENNReal.ofReal (Real.exp (|2 * a + b ^ 2| * T)) := by
  have hlaw := hW.hasLaw_eval s
  have hint : Integrable (fun ω ↦ Real.exp ((2 * b) * W s ω)) μ := by
    refine Integrable.comp_aemeasurable (g := fun x ↦ Real.exp ((2 * b) * x)) ?_ hlaw.aemeasurable
    rw [hlaw.map_eq]
    exact integrable_exp_mul_gaussianReal _
  have hmgf : ∫ ω, Real.exp ((2 * b) * W s ω) ∂μ
      = Real.exp (0 * (2 * b) + (s : ℝ) * (2 * b) ^ 2 / 2) := mgf_gaussianReal hlaw (2 * b)
  have h1 (ω : Ω) : ‖pathAssets 1 a b W () s ω‖ₑ ^ 2
      = ENNReal.ofReal (Real.exp ((2 * a - b ^ 2) * s) * Real.exp ((2 * b) * W s ω)) := by
    have h2 := pathAssets_nonneg W zero_le_one a b s ω
    rw [Real.eNorm_of_nonneg h2, ← ENNReal.ofReal_pow h2]
    simp only [pathAssets, one_mul]
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  simp only [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
    (ae_of_all _ fun _ ↦ by positivity), integral_const_mul, hmgf, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  calc (2 * a - b ^ 2) * s + (0 * (2 * b) + s * (2 * b) ^ 2 / 2)
    _ = (2 * a + b ^ 2) * s := by ring
    _ ≤ |2 * a + b ^ 2| * T := mul_le_mul (le_abs_self _) hs s.coe_nonneg (abs_nonneg _)

/-- The maximum of a state-price density has a second moment. -/
theorem lintegral_iSup_stateDensity_sq_ne_top (hW : IsPreBrownianReal W μ)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun t ↦ W t ω) (T : ℝ≥0) (m σ ρ : ℝ) :
    ∫⁻ ω, (⨆ t ≤ T, ‖stateDensity m σ ρ W t ω‖ₑ) ^ 2 ∂μ ≠ ∞ := by
  let θ := -((m - ρ) / σ)
  let H := stateDensity m σ ρ W
  have hH := hasItoDifferential_prices hW hWm hWc T 1 (-ρ) θ 0 0 0
  have hHm : Measurable fun q : ℝ≥0 × Ω ↦ ‖H q.1 q.2‖ₑ :=
    ((isStronglyPredictable_pathAssets hWm hWc 1 (-ρ) θ).mono
      (natFiltration hWm).predictable_le_prod).measurable.eNorm
  have hE : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖H s ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞ := by
    rw [lintegral_lintegral_swap
      (by exact ((hHm.pow_const 2).comp measurable_swap).aemeasurable)]
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Ioc 0 T,
      ENNReal.ofReal (Real.exp (|2 * -ρ + θ ^ 2| * T)) ∂timeMeasure) ?_
      (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ lintegral_sq_pathAssets_le hW _ _ hs.2)
    rw [setLIntegral_const, timeMeasure_Ioc]
    finiteness
  have hcE (a : ℝ) : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖a * H s ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞ := by
    simp only [eNorm_mul, mul_pow, lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
    exact ENNReal.mul_ne_top (by finiteness) hE
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.add_ne_top.2 ⟨?_, ?_⟩, ENNReal.sum_ne_top.2 fun j _ ↦ ?_⟩))
    (hH.lintegral_runningSup_sq_le fun _ ↦ hWc)
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_sq_pathAssets_le hW _ _ le_rfl)
  · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := T)) (hcE (-ρ))) ?_
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun ω ↦ sq_setLIntegral_timeMeasure_le ?_
    change Measurable fun s ↦ ‖-ρ * H s ω‖ₑ
    simp only [eNorm_mul]
    exact (hHm.comp measurable_prodMk_right).const_mul _
  · exact hcE θ

/-- **With one rate the solution of the backward equation is the price under the state-price
density.** The model is the case `σ ≠ 0`; for `σ = 0` the market price of risk is read as `0`. -/
theorem ae_eq_singleRatePrice (hW : IsPreBrownianReal W μ) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hξ : MemLp ξ 2 μ) {Y : ℝ≥0 → Ω → ℝ}
    {Z : ℝ≥0 → Ω → Unit → ℝ}
    (h : IsScalarBSDESolution (isBrownianFamily hW hWm) T
      (fun _ _ y z ↦ hedgeDriver m σ ρ ρ y (z ())) ξ Y Z) {t : ℝ≥0} (ht : t ≤ T) :
    Y t =ᵐ[μ] singleRatePrice μ hWm T m σ ρ ξ t := by
  have hd : (fun (_ : ℝ≥0) (_ : Ω) (y : ℝ) (z : Unit → ℝ) ↦ hedgeDriver m σ ρ ρ y (z ()))
      = fun _ _ y z ↦ -ρ * y + ∑ j, (fun _ ↦ -((m - ρ) / σ) : Unit → ℝ) j * z j + 0 := by
    funext _ _ y z
    simp only [hedgeDriver, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
    ring
  obtain ⟨K, hK⟩ := exists_isLipschitzDriver (nullAugmentation (natFiltration hWm) μ) μ T m σ ρ ρ
  rw [hd] at h hK
  have key := h.mul_ae_eq_condExp (Γ := stateDensity m σ ρ W) (β := fun _ _ ↦ -ρ)
    (γ := fun _ _ _ ↦ -((m - ρ) / σ)) (φ := fun _ _ ↦ 0) (fun _ ↦ hWc) hK hξ
    (hasItoDifferential_prices hW hWm hWc T 1 (-ρ) (-((m - ρ) / σ)) 0 0 0)
    (fun s ↦ (CommonLift.predictable_mono (fun _ ↦ le_sup_left)
      (isStronglyPredictable_pathAssets hWm hWc 1 (-ρ) (-((m - ρ) / σ)))).stronglyAdapted s)
    (lintegral_iSup_stateDensity_sq_ne_top hW hWm hWc T m σ ρ) ht
  filter_upwards [key] with ω h1
  have h2 : stateDensity m σ ρ W t ω ≠ 0 := pathAssets_ne_zero one_ne_zero t ω
  simp only [mul_zero, integral_zero, add_zero] at h1
  rw [singleRatePrice, ← h1, inv_mul_cancel_left₀ h2]

/-! ### The least cost of a hedge -/

/-- **The price of a claim when borrowing costs more than lending earns.** In the Black–Scholes
market with `σ ≠ 0`, `S₀ ≠ 0`, a lending rate `r` and a borrowing rate `R ≥ r`, let `ξ` be a
square-integrable claim known at `T`. There is a process `Y` that solves, with some `Z`, the
backward equation with the driver `hedgeDriver`, and

* `Y` is the value of a hedge, at all times and outcomes;
* every hedge has at least the value `Y` at all times up to `T`, almost surely;
* `Y` is at least the price of the claim with any single rate between `r` and `R`
  (`singleRatePrice`), at each time up to `T`, almost surely; in particular with either of the two
  rates. -/
theorem exists_least_hedge (hW : IsPreBrownianReal W μ) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hσ : σ ≠ 0) (hS₀ : S₀ ≠ 0) (hrR : r ≤ R)
    (hξ : AEStronglyMeasurable[nullAugmentation (natFiltration hWm) μ T] ξ μ) (hξ2 : MemLp ξ 2 μ) :
    ∃ (Y : ℝ≥0 → Ω → ℝ) (Z : ℝ≥0 → Ω → Unit → ℝ),
      IsScalarBSDESolution (isBrownianFamily hW hWm) T
        (fun _ _ y z ↦ hedgeDriver m σ r R y (z ())) ξ Y Z ∧
      (∃ φ, IsHedge hW hWm T S₀ m σ r R ξ φ ∧ ∀ t ω, value S₀ m σ r R W φ t ω = Y t ω) ∧
      (∀ φ, IsHedge hW hWm T S₀ m σ r R ξ φ →
        ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω ≤ value S₀ m σ r R W φ t ω) ∧
      ∀ ρ ∈ Icc r R, ∀ t ≤ T, singleRatePrice μ hWm T m σ ρ ξ t ≤ᵐ[μ] Y t := by
  have hrep := hasPredictableRepresentation hW hWm hWc T
  have h0 : nullsAlg mΩ μ ≤ nullAugmentation (natFiltration hWm) μ 0 := le_sup_right
  obtain ⟨K, hK⟩ := exists_isLipschitzDriver (nullAugmentation (natFiltration hWm) μ) μ T m σ r R
  obtain ⟨Y, Z, h, -⟩ :=
    hK.exists_unique_isScalarBSDESolution hrep h0 (fun _ ↦ hWc) hξ hξ2
  refine ⟨Y, Z, h, ⟨_, isHedge_hedgeHoldings hW hWm hWc hσ hS₀ h, value_hedgeHoldings hS₀ Y Z⟩,
    fun φ hφ ↦ hφ.le_value hWc hσ hrR h, fun ρ hρ t ht ↦ ?_⟩
  obtain ⟨K', hK'⟩ := exists_isLipschitzDriver (nullAugmentation (natFiltration hWm) μ) μ T m σ ρ ρ
  obtain ⟨Y', Z', h', -⟩ :=
    hK'.exists_unique_isScalarBSDESolution hrep h0 (fun _ ↦ hWc) hξ hξ2
  filter_upwards [ae_eq_singleRatePrice hW hWm hWc hξ2 h' ht, h'.ae_le (fun _ ↦ hWc) hK'.lipschitz h
    (ae_of_all _ fun _ ↦ le_rfl) (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦
      hedgeDriver_self_le hρ _ _)] with ω h1 h2
  exact h1.ge.trans (h2 t ht)

end MathFinLib.Examples.TwoInterestRates
