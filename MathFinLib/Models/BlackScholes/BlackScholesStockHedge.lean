/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.ContractHedge
public import MathFinLib.Models.BlackScholes.BlackScholesContractHedge
public import MathFinLib.Models.BlackScholes.BlackScholesSDE
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralPredictableL2

/-!
# In Black–Scholes, a contract on the stock is replicated by a holding in the stock

`BlackScholesContractHedge` replicates a contract by a holding in a Brownian price
`S₀ + (vol●B)` for an arbitrary nonzero `L²` volatility. Here the volatility is the stock's. The
discounted Black–Scholes stock is `S̃_t = e^{−rt} S_t = S₀ exp(−σ²t/2 + σB_t)`, a geometric
Brownian motion with volatility `σ S̃`, so its price in the sense of `pricePath` is the one with
`vol = σ S̃`.

* `stockVol` is the class of `σ S̃` in `Lp ℝ 2 (trimMeasureT T)`. It exists because `σ S̃` is
  predictable (`isStronglyPredictable_diffusion_pathAssets`) and its second moments are bounded on
  `[0, T]` by the lognormal moment (`memLp_two_diffusion_pathAssets`, `BlackScholesSDE`).
* `pricePath_stockVol_ae_eq`: `pricePath` with volatility `stockVol` is, at every `t ≤ T`, almost
  surely the discounted stock. The product rule gives the discounted stock SDE
  (`discounted_pathAssets_solves_sde`), and for a square-integrable integrand
  that integral is the `L²` one behind `pricePath` (`ae_predItoIntegral_eq_itoProcessCLM`).
* `exists_unique_hedge_in_stock`: for every contract on the stock that pays at fixed dates in
  `[0, T]` and whose discounted cash flows are square-integrable, a unique holding in this price
  — the discounted stock — has terminal wealth the contract's discounted cash flow, at initial
  wealth `Contract.value`.
* `europeanCall_hedge_in_stock`: the call, at initial wealth the Black–Scholes price `bsCallPrice`.

## Scope

The wealth is in discounted units, as in `Pricing/ContractHedge.lean`, and the contract is on the
stock `pathAssets S₀ r σ B` with the deterministic discount `e^{−ru}`. The statements here do not
say what the holding `ψ` is: it is an `L²` class, given by the representation theorem. That it is
the delta `Φ(d₁)` of `europeanCall_deltaHedge` is `europeanCall_hedge_in_stock_eq_delta`
(`BlackScholesStockDelta`), which passes from that theorem's localised integral on `[0, T']`,
`T' < T`, to the `L²` integral on `[0, T]`.
Square-integrability of the cash flows is a hypothesis (`hL2`), discharged for the call.

## Main definitions

* `BlackScholes.stockVol`: the class of the discounted stock's volatility `σ S̃` on `(0, T] × Ω`.

## Main results

* `BlackScholes.pricePath_stockVol_ae_eq`: the price with volatility `stockVol` is the
  discounted stock.
* `BlackScholes.exists_unique_hedge_in_stock`, `BlackScholes.europeanCall_hedge_in_stock`; the
  holding of the call is the delta in `BlackScholesStockDelta`.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 5.4
* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]

## Tags

replication, hedging strategy, geometric Brownian motion, Black–Scholes model, complete market,
contract value, MSC 91G20, MSC 60H05, JEL G13
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open MeasureTheory ProbabilityTheory Set
open MathFinLib ItoIntegralCLM ItoIntegralAgainstMartingale ItoIntegralL2 ItoIntegralLocalised
open scoped NNReal

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-! ### The discounted stock as a price -/

/-- **The volatility of the discounted stock**, as a class of `Lp ℝ 2 (trimMeasureT T)`: the
process `σ S̃_s = σ S₀ exp(−σ²s/2 + σB_s)`, the diffusion coefficient of `pathAssets S₀ 0 σ B`. -/
noncomputable def stockVol (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0) (S_0 σ : ℝ) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) :=
  (memLp_two_diffusion_pathAssets hB hBmeas hBcont T S_0 0 σ).toLp _

/-- The class `stockVol` is the process `σ S̃` almost everywhere. -/
theorem stockVol_ae_eq (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0) (S_0 σ : ℝ) :
    stockVol hB hBmeas hBcont T S_0 σ =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)]
      Function.uncurry fun (s : ℝ≥0) ω ↦ σ * pathAssets S_0 0 σ B () s ω :=
  MemLp.coeFn_toLp _

/-- **The volatility of the discounted stock is nonzero** almost everywhere, for a positive spot
and a nonzero volatility `σ`: it is `σ S̃` with `S̃ > 0`. -/
theorem stockVol_ne_zero (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0) {S_0 σ : ℝ} (hS₀ : 0 < S_0)
    (hσ : σ ≠ 0) :
    ∀ᵐ z ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas)),
      (stockVol hB hBmeas hBcont T S_0 σ : ℝ≥0 × Ω → ℝ) z ≠ 0 := by
  filter_upwards [stockVol_ae_eq hB hBmeas hBcont T S_0 σ] with z hz
  rw [hz]
  exact mul_ne_zero hσ (mul_pos hS₀ (Real.exp_pos _)).ne'

omit mΩ in
/-- Discounting the stock at the rate `r` gives the geometric Brownian path with rate zero. -/
theorem exp_neg_mul_pathAssets (S_0 r σ : ℝ) (t : ℝ≥0) (ω : Ω) :
    Real.exp (-r * t) * pathAssets S_0 r σ B () t ω = pathAssets S_0 0 σ B () t ω := by
  simp only [pathAssets]
  rw [mul_left_comm, ← Real.exp_add]
  exact congrArg (fun x ↦ S_0 * Real.exp x) (by ring)

/-- The price process whose volatility is `stockVol` agrees with the discounted stock.
The product rule gives the stock's discounted SDE, and its stochastic integral agrees
with the square-integrable price integral. -/
theorem pricePath_stockVol_ae_eq_discounted (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0) (S_0 r σ : ℝ) {t : ℝ≥0}
    (ht : t ≤ T) :
    MarketCompletenessInPrice.pricePath hB T hBmeas S_0 (stockVol hB hBmeas hBcont T S_0 σ) t
      =ᵐ[μ] fun ω ↦ Real.exp (-r * t) * pathAssets S_0 r σ B () t ω := by
  have hpred := isStronglyPredictable_discountedDiffusion hBmeas hBcont S_0 r r σ
  have hVol := stockVol_ae_eq hB hBmeas hBcont T S_0 σ
  have hEq : stockVol hB hBmeas hBcont T S_0 σ
      =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)]
        Function.uncurry (fun (s : ℝ≥0) ω ↦
          Real.exp (-r * s) * (σ * pathAssets S_0 r σ B () s ω)) :=
    hVol.mono fun z hz ↦ by
      change stockVol hB hBmeas hBcont T S_0 σ z
        = Real.exp (-r * z.1) * (σ * pathAssets S_0 r σ B () z.1 z.2)
      rw [mul_left_comm, exp_neg_mul_pathAssets]
      exact hz
  have hcont : Continuous fun s : ℝ≥0 ↦ Real.exp (-r * s) := by fun_prop
  have hA := ae_predItoIntegral_eq_itoProcessCLM hB T hBmeas hBcont hpred
    (ae_of_all _ fun ω ↦ hcont.continuousOn.mul
      (continuousOn_diffusion_pathAssets hBcont S_0 r σ T ω))
    (stockVol hB hBmeas hBcont T S_0 σ) hEq ht
  filter_upwards [discounted_pathAssets_solves_sde hB hBmeas hBcont T S_0 r σ, hA]
    with ω hS hI
  rw [hS t ⟨zero_le, ht⟩, hI]
  rfl

/-- The volatility class of the discounted stock yields the rate-zero geometric Brownian price. -/
theorem pricePath_stockVol_ae_eq (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0) (S_0 σ : ℝ) {t : ℝ≥0}
    (ht : t ≤ T) :
    MarketCompletenessInPrice.pricePath hB T hBmeas S_0 (stockVol hB hBmeas hBcont T S_0 σ) t
      =ᵐ[μ] pathAssets S_0 0 σ B () t :=
  (pricePath_stockVol_ae_eq_discounted hB hBmeas hBcont T S_0 0 σ ht).trans
    (ae_of_all _ fun ω ↦ exp_neg_mul_pathAssets S_0 0 σ t ω)

/-! ### The hedge in the stock -/

/-- **In Black–Scholes, every contract on the stock is replicated by a unique holding in the
stock.** Let `B` be a Brownian motion with continuous paths, `S = pathAssets S₀ r σ B` the
Black–Scholes stock with `S₀ > 0`, `σ ≠ 0`, and `c` a contract that pays at fixed dates,
observing and paying at dates `≤ T`, whose discounted cash flows at the discount `e^{−ru}` are
square-integrable. Then

* the price `S₀ + (stockVol●B)` is, at every `t ≤ T`, almost surely the discounted stock
  `e^{−rt} S_t`; and
* there is a **unique** holding `ψ` in it with `c.pathPV = c.value + ∫₀ᵀ ψ dS̃` almost surely.

So the contract's value is the initial cost of replicating it in the stock. The wealth is in
discounted units, and this statement does not identify `ψ` (for the call it is the delta,
`europeanCall_hedge_in_stock_eq_delta`). -/
theorem exists_unique_hedge_in_stock (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0)
    {S_0 r σ : ℝ} (hS₀ : 0 < S_0) (hσ : σ ≠ 0) {c : Contract Unit} (hc : c.FixedDated)
    (hobs : ∀ p ∈ c.obsList, p.2 ≤ T) (hdates : ∀ t ∈ c.dates, t ≤ T)
    (hL2 : MemLp (fun ω ↦ c.pathPV (fun u ↦ Real.exp (-r * u))
      (scenarioAt (pathAssets S_0 r σ B) ω)) 2 μ) :
    (∀ t : ℝ≥0, t ≤ T →
      MarketCompletenessInPrice.pricePath hB T hBmeas S_0 (stockVol hB hBmeas hBcont T S_0 σ) t
        =ᵐ[μ] fun ω ↦ Real.exp (-r * t) * pathAssets S_0 r σ B () t ω) ∧
    ∃! ψ : Lp ℝ 2 (bracketMeasure (μ := μ) T hBmeas (stockVol hB hBmeas hBcont T S_0 σ)),
      (fun ω ↦ c.pathPV (fun u ↦ Real.exp (-r * u)) (scenarioAt (pathAssets S_0 r σ B) ω))
        =ᵐ[μ] fun ω ↦ c.value μ (fun u _ ↦ Real.exp (-r * u)) (pathAssets S_0 r σ B)
          + (itoIntegralAgainstCLM hB T hBmeas (stockVol hB hBmeas hBcont T S_0 σ) ψ :
              Ω → ℝ) ω := by
  refine ⟨fun _ ht ↦ pricePath_stockVol_ae_eq_discounted hB hBmeas hBcont T S_0 r σ ht, ?_⟩
  exact Contract.exists_unique_hedge_in_price hB hBmeas hBcont T
    (stockVol hB hBmeas hBcont T S_0 σ) (stockVol_ne_zero hB hBmeas hBcont T hS₀ hσ) hc
    (D := fun u _ ↦ Real.exp (-r * u)) (X := pathAssets S_0 r σ B) (fun _ ↦ measurable_const)
    (measurable_pathAssets_natFiltration hBmeas S_0 r σ) hobs hdates hL2

/-- **The Black–Scholes call is replicated by a unique holding in the stock, at the Black–Scholes
price.** The discounted payoff of `europeanCall K T` on the stock is `bsCallPrice K r σ S₀ T + ∫₀ᵀ ψ
dS̃`
almost surely for a unique holding `ψ` in the price `S₀ + (stockVol●B)`, which is the discounted
stock at every `t ≤ T`. That `ψ` is the delta `Φ(d₁)` is `europeanCall_hedge_in_stock_eq_delta`. -/
theorem europeanCall_hedge_in_stock (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) {T : ℝ≥0}
    (hT : 0 < (T : ℝ)) {S_0 K r σ : ℝ} (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) :
    (∀ t : ℝ≥0, t ≤ T →
      MarketCompletenessInPrice.pricePath hB T hBmeas S_0 (stockVol hB hBmeas hBcont T S_0 σ) t
        =ᵐ[μ] fun ω ↦ Real.exp (-r * t) * pathAssets S_0 r σ B () t ω) ∧
    ∃! ψ : Lp ℝ 2 (bracketMeasure (μ := μ) T hBmeas (stockVol hB hBmeas hBcont T S_0 σ)),
      (fun ω ↦ (europeanCall K T).pathPV (fun u ↦ Real.exp (-r * u))
          (scenarioAt (pathAssets S_0 r σ B) ω)) =ᵐ[μ]
        fun ω ↦ bsCallPrice K r σ S_0 T
          + (itoIntegralAgainstCLM hB T hBmeas (stockVol hB hBmeas hBcont T S_0 σ) ψ :
              Ω → ℝ) ω := by
  have hfix : (europeanCall K T).FixedDated := by simp [europeanCall, Contract.FixedDated]
  have hobs : ∀ p ∈ (europeanCall K T).obsList, p.2 ≤ T := by
    simp [europeanCall, europeanCallPayoff, Contract.obsList, Payoff.obsList]
  have hdates : ∀ t ∈ (europeanCall K T).dates, t ≤ T := by
    simp [europeanCall, Contract.dates]
  obtain ⟨h1, h2⟩ := exists_unique_hedge_in_stock hB hBmeas hBcont T hS₀ hσ.ne' hfix hobs hdates
    (memLp_two_europeanCall_pathPV hB hBmeas hT hS₀ hK hσ)
  exact ⟨h1, by rwa [value_europeanCall_pathAssets hB hT] at h2⟩

end MathFinLib.Contracts.BlackScholes
