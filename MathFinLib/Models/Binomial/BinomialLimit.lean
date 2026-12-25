/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Binomial.Binomial
public import MathFinLib.Models.BlackScholes.BlackScholes
public import MathFinLib.Models.Binomial.CRRClosedForm
public import MathFinLib.Models.Binomial.CRRDigital
public import MathFinLib.Models.Binomial.CRRFourierUpper
public import MathFinLib.Models.Binomial.Market
public import MathFinLib.Models.BlackScholes.Price

/-!
# One contract in two models: the tree's value converges to the Black–Scholes value

`europeanCall K T` is one term. Priced in the `n`-step Cox–Ross–Rubinstein tree over `[0, T]`
(`Models/Binomial/Binomial.lean`) it has one value for each `n`; priced in the Black–Scholes
model (`Models/BlackScholes/BlackScholes.lean`) it has another. This file proves the first converges
to the second.

The tree has step `T / n` (`crrStep`), per-step rate `r T / n` (`crrPerStepRate`), up and down
factors `e^{±σ √(T/n)}` (`crrUp`, `crrDown`), and flips that go up with probability
`crrProb r σ T n`. That probability is in `[0, 1]` for every `n` once `|r| √T < σ`
(`binomialNoArb_crr`, `crrProb_mem_Icc`), which is the one hypothesis added to the
Black–Scholes ones.

Nothing about the limit is proved here. Each tree value is the tree price
(`Binomial.value_europeanCall`), and the tree prices converge to the Black–Scholes closed form
(`binomialPrice_call_tendsto_bs_closed`, proved in `Models/Binomial/CRRCharFun.lean` and
`Models/Binomial/CRRClosedForm.lean`). That closed form is the Black–Scholes value of the same
contract (`BlackScholes.value_europeanCall`). This file only composes the three. The cash-or-nothing
call composes `Binomial.value_digitalCall`, `binomialPrice_cash_or_nothing_tendsto_bs` and
`BlackScholes.value_digitalCall` in the same way.

At the market level Adam Benenson's Fourier error bound in `CRRFourierUpper.lean` gives eventual
no-arbitrage for any real interest rate. Every pricing measure of such a tree gives the
backward-induction price, so the same inverse-step bound holds for the difference between the
market price and `bsCallPrice`.

## Main definitions

* `Binomial.crrMarket` — the binomial market with the Cox–Ross–Rubinstein calibration.

## Main results

* `tendsto_binomial_value_europeanCall` — the call's value in the `n`-step CRR tree tends to its
  Black–Scholes value.
* `tendsto_binomial_value_digitalCall` — the same for the cash-or-nothing call, whose closed-form
  limit is `binomialPrice_cash_or_nothing_tendsto_bs` (`Models/Binomial/CRRDigital.lean`).
* `Binomial.abs_crr_price_europeanCall_sub_le` and `Binomial.tendsto_crr_price_europeanCall` —
  the market call prices have the explicit inverse-step error bound and converge to `bsCallPrice`.
* `Binomial.tendsto_crr_price_europeanPut` — the market put prices converge to `bsPutPrice`.

## References

* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]
* [J. C. Cox, S. A. Ross and M. Rubinstein, *Option pricing: a simplified
  approach*][CoxRossRubinstein1979]
* [D. Leisen and M. Reimer, *Binomial models for option valuation*][LeisenReimer1996], convergence.
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 13

## Tags

binomial convergence, Cox–Ross–Rubinstein limit, Black–Scholes limit, tree approximation, MSC 91G60,
MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal Topology

namespace MathFinLib.Contracts

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The tree's value of a European call converges to its Black–Scholes value.** The contract
`europeanCall K T` priced in the `n`-step CRR tree over `[0, T]` tends, as `n → ∞`, to the same
contract priced in the Black–Scholes model, provided the volatility dominates the drift over the
horizon (`|r| √T < σ`), which makes every tree with `n ≥ 1` arbitrage-free. -/
theorem tendsto_binomial_value_europeanCall {Q : Measure Ω} [IsProbabilityMeasure Q]
    {S₀ K r σ : ℝ} {T : ℝ≥0} {Z : Ω → ℝ} (hbs : BSCallHyp Q S₀ K r σ T Z)
    (hrT : |r| * Real.sqrt T < σ) :
    Tendsto (fun n : ℕ ↦ (europeanCall K T).value
        (coinFlipMeasure (crrProb r σ T n).toNNReal (Real.toNNReal_le_one.mpr
          (crrProb_mem_Icc (fun _ hn ↦ binomialNoArb_crr hbs.T_pos hrT hn) n).2))
        (fun t _ ↦ Binomial.discount (crrPerStepRate r T n) (crrStep T n) t)
        (Binomial.assets S₀ (crrUp σ T n) (crrDown σ T n) (crrStep T n))) atTop
      (𝓝 ((europeanCall K T).value Q (fun _ _ ↦ Real.exp (-r * T))
        (BlackScholes.assets S₀ r σ T Z))) := by
  have hna (n : ℕ) (hn : 0 < n) := binomialNoArb_crr hbs.T_pos hrT hn
  have hTN (n : ℕ) : (T : ℝ) / crrStep T n = n := div_div_cancel₀ hbs.T_pos.ne'
  rw [BlackScholes.value_europeanCall hbs, neg_mul]
  exact (binomialPrice_call_tendsto_bs_closed hbs.σ_pos hbs.T_pos hbs.S_0_pos hbs.K_pos hna).congr
    fun n ↦ (Binomial.value_europeanCall _
      (Real.coe_toNNReal _ (crrProb_mem_Icc hna n).1).symm S₀ K (hTN n)).symm

/-- **The tree's value of a cash-or-nothing call converges to its Black–Scholes value.** The
contract `digitalCall K T` priced in the `n`-step CRR tree over `[0, T]` tends, as `n → ∞`, to the
same contract priced in the Black–Scholes model, under the same hypothesis `|r| √T < σ` as the
call, which makes every tree with `n ≥ 1` arbitrage-free: the no-arbitrage assumption of the
closed-form limit `binomialPrice_cash_or_nothing_tendsto_bs` is derived (`binomialNoArb_crr`), not
assumed. -/
theorem tendsto_binomial_value_digitalCall {Q : Measure Ω} [IsProbabilityMeasure Q]
    {S₀ K r σ : ℝ} {T : ℝ≥0} {Z : Ω → ℝ} (hbs : BSCallHyp Q S₀ K r σ T Z)
    (hrT : |r| * Real.sqrt T < σ) :
    Tendsto (fun n : ℕ ↦ (digitalCall K T).value
        (coinFlipMeasure (crrProb r σ T n).toNNReal (Real.toNNReal_le_one.mpr
          (crrProb_mem_Icc (fun _ hn ↦ binomialNoArb_crr hbs.T_pos hrT hn) n).2))
        (fun t _ ↦ Binomial.discount (crrPerStepRate r T n) (crrStep T n) t)
        (Binomial.assets S₀ (crrUp σ T n) (crrDown σ T n) (crrStep T n))) atTop
      (𝓝 ((digitalCall K T).value Q (fun _ _ ↦ Real.exp (-r * T))
        (BlackScholes.assets S₀ r σ T Z))) := by
  have hna (n : ℕ) (hn : 0 < n) := binomialNoArb_crr hbs.T_pos hrT hn
  have hTN (n : ℕ) : (T : ℝ) / crrStep T n = n := div_div_cancel₀ hbs.T_pos.ne'
  have hind : (fun S : ℝ ↦ if K < S then (1 : ℝ) else 0) = (Set.Ioi K).indicator fun _ ↦ 1 := by
    funext S
    by_cases h : K < S <;> simp [Set.indicator, h]
  rw [BlackScholes.value_digitalCall hbs, neg_mul]
  exact (binomialPrice_cash_or_nothing_tendsto_bs hbs.σ_pos hbs.T_pos hbs.S_0_pos hbs.K_pos
    hna).congr fun n ↦ by
      rw [← hind]
      exact (Binomial.value_digitalCall _
        (Real.coe_toNNReal _ (crrProb_mem_Icc hna n).1).symm S₀ K (hTN n)).symm

end MathFinLib.Contracts

namespace MathFinLib.Contracts.Binomial

/-- The `n`-step Cox–Ross–Rubinstein market, with physical law `P` for the flips. -/
noncomputable def crrMarket (P : Measure (ℕ → Bool)) (S r σ : ℝ) (T : ℝ≥0)
    (n : ℕ) : Market Unit (ℕ → Bool) :=
  market P S (crrUp σ T n) (crrDown σ T n) (crrPerStepRate r T n)
    (div_nonneg T.coe_nonneg (Nat.cast_nonneg n) : 0 ≤ crrStep T n)

/-- Beyond the Fourier cutoff, the CRR market with any full-support i.i.d. physical flip law
has a pricing measure. -/
theorem exists_isPricingMeasure_crrMarket {p : ℝ≥0} (hp₀ : 0 < p) (hp₁ : p < 1)
    {r σ : ℝ} {T : ℝ≥0} {n : ℕ} (hσ : 0 < σ) (hT : 0 < (T : ℝ))
    (hn : crrFourierCutoff r σ T ≤ n) (S : ℝ) :
    ∃ Q, (crrMarket (coinFlipMeasure p hp₁.le) S r σ T n).IsPricingMeasure T Q := by
  obtain ⟨_, _, _, _, _, _, _, hna⟩ := crr_fourier_calibration hσ hT hn
  obtain ⟨q, hq, hprob⟩ := hna.exists_nnreal_crrUpProb
  exact ⟨coinFlipMeasure q hq,
    isPricingMeasure_coinFlipMeasure hq hna hprob S
      (div_nonneg T.coe_nonneg (Nat.cast_nonneg n)) hp₀ hp₁ T⟩

/-- In a sufficiently fine CRR market, every pricing measure prices the call within the
explicit Fourier error bound of its canonical Black–Scholes price. -/
theorem abs_crr_price_europeanCall_sub_le {P Q : Measure (ℕ → Bool)}
    {r σ S K : ℝ} {T : ℝ≥0} {n : ℕ} (hσ : 0 < σ) (hT : 0 < (T : ℝ))
    (hS : 0 < S) (hK : 0 < K) (hn : crrFourierCutoff r σ T ≤ n)
    (hQ : (crrMarket P S r σ T n).IsPricingMeasure T Q) :
    |(crrMarket P S r σ T n).price Q (europeanCall K T) - bsCallPrice K r σ S T| ≤
      K * Real.exp (-(r * T)) * crrFourierCoefficient r σ T / (Real.pi * n) := by
  obtain ⟨hn₂, _, _, _, _, _, _, hna⟩ := crr_fourier_calibration hσ hT hn
  have hh : 0 < crrStep T n := div_pos hT (Nat.cast_pos.mpr (by omega))
  have hTN : (T : ℝ) / crrStep T n = n := div_div_cancel₀ hT.ne'
  have hp : (crrMarket P S r σ T n).price Q (europeanCall K T) =
      binomialPrice (crrUp σ T n) (crrDown σ T n) (crrPerStepRate r T n)
        (fun x ↦ max (x - K) 0) n S :=
    price_pay_eq_binomialPrice_of_isPricingMeasure (a := europeanCallPayoff K T) hS hna hh hTN
      (fun _ ↦ rfl) hQ
  rw [hp, bsCallPrice_eq_formula hS hK hσ hT]
  exact abs_binomialPrice_call_sub_bs_le_inverse_steps hσ hT hS hK hn

/-- For positive spot, strike, volatility and maturity, the CRR market prices of the
European call converge to `bsCallPrice` under any sequence of measures that price the
trees for all sufficiently large step counts. The interest rate can be any real number. -/
theorem tendsto_crr_price_europeanCall {P Q : ℕ → Measure (ℕ → Bool)}
    {r σ S K : ℝ} {T : ℝ≥0} (hσ : 0 < σ) (hT : 0 < (T : ℝ))
    (hS : 0 < S) (hK : 0 < K)
    (hQ : ∀ᶠ n in atTop, (crrMarket (P n) S r σ T n).IsPricingMeasure T (Q n)) :
    Tendsto (fun n ↦ (crrMarket (P n) S r σ T n).price (Q n) (europeanCall K T))
      atTop (𝓝 (bsCallPrice K r σ S T)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (g := fun n : ℕ ↦
    K * Real.exp (-(r * T)) * crrFourierCoefficient r σ T / (Real.pi * n))
    (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ ?_
  · filter_upwards [hQ, eventually_ge_atTop (crrFourierCutoff r σ T)] with n hQn hn
    simpa only [Real.dist_eq] using abs_crr_price_europeanCall_sub_le hσ hT hS hK hn hQn
  · simpa only [div_div, mul_comm (Real.pi)] using
      (tendsto_const_div_atTop_nhds_zero_nat
        (K * Real.exp (-(r * T)) * crrFourierCoefficient r σ T / Real.pi))

/-- **The European put of the Cox–Ross–Rubinstein market converges to the Black–Scholes put.** For
positive spot, strike, volatility and maturity and any real rate, the prices of the put under any
measures that price the trees for all sufficiently large step counts converge to `bsPutPrice`: the
limit of the call (`tendsto_crr_price_europeanCall`) and put–call parity on both sides. -/
theorem tendsto_crr_price_europeanPut {P Q : ℕ → Measure (ℕ → Bool)}
    {r σ S K : ℝ} {T : ℝ≥0} (hσ : 0 < σ) (hT : 0 < (T : ℝ))
    (hS : 0 < S) (hK : 0 < K)
    (hQ : ∀ᶠ n in atTop, (crrMarket (P n) S r σ T n).IsPricingMeasure T (Q n)) :
    Tendsto (fun n ↦ (crrMarket (P n) S r σ T n).price (Q n) (europeanPut K T))
      atTop (𝓝 (bsPutPrice K r σ S T)) := by
  have h1 := (tendsto_crr_price_europeanCall hσ hT hS hK hQ).sub_const
    (S - K * Real.exp (-r * T))
  have h2 := bsCallPrice_sub_bsPutPrice K r σ S T
  rw [Real.toNNReal_coe] at h2
  rw [show bsPutPrice K r σ S T = bsCallPrice K r σ S T - (S - K * Real.exp (-r * T)) by
    linarith]
  refine h1.congr' ?_
  filter_upwards [hQ, eventually_ge_atTop (crrFourierCutoff r σ T)] with n hQn hn
  obtain ⟨hn₂, _, _, _, _, _, _, hna⟩ := crr_fourier_calibration hσ hT hn
  have hh : 0 < crrStep T n := div_pos hT (Nat.cast_pos.mpr (by omega))
  have hTN : (T : ℝ) / crrStep T n = n := div_div_cancel₀ hT.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hcall : (crrMarket (P n) S r σ T n).price (Q n) (europeanCall K T) = _ :=
    price_pay_eq_binomialPrice_of_isPricingMeasure (a := europeanCallPayoff K T)
      (g := fun x ↦ max (x - K) 0) hS hna hh hTN (fun _ ↦ rfl) hQn
  have hput : (crrMarket (P n) S r σ T n).price (Q n) (europeanPut K T) = _ :=
    price_pay_eq_binomialPrice_of_isPricingMeasure (a := europeanPutPayoff K T)
      (g := fun x ↦ max (K - x) 0) hS hna hh hTN (fun _ ↦ rfl) hQn
  rw [hcall, hput, binomialPrice_callPut_parity hna,
    show -(n : ℝ) * crrPerStepRate r T n = -r * T by
      rw [crrPerStepRate, crrStep]
      field_simp]
  ring

end MathFinLib.Contracts.Binomial
