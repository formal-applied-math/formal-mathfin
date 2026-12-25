/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Huishu Xue
-/
module

public import MathFinLib.Models.BlackScholes.BlackScholesHedge
public import MathFinLib.Models.BlackScholes.Market
public import MathFinLib.Probability.Brownian.Ito.Filtered.FiltrationChange

/-!
# Trading in the Black–Scholes market

Two strategies in the market `BlackScholes.market`, whose stock has the drift `m` and the volatility
`σ` and whose numéraire is the bank account `e^{rt}`. The drift may differ from the rate.

**The delta hedge of a call.** Write `C(t, x)` for the call price and `Δ_t = Φ(d₁(S_t, T − t))`. The
hedge holds `Δ_t` shares and `(C(t, S_t) − Δ_t S_t) / e^{rt}` units of the bank account. It is worth
`C(t, S_t)`, so it is never negative, and it is self-financing up to and including the maturity
(`europeanCall_isSelfFinancing`). As functions of the stock path, neither the holdings nor the value
depend on `m`.

**One share.** Constant holdings of Itô prices are self-financing
(`isSelfFinancingPortfolio_elim_const`), and one share of this stock is an instance. In the units of
the bank account its value has the drift `(m − r) S̃`, the premium of the stock over the rate
(`longStock_isSelfFinancing`).

A filtration that is larger than the natural one of the Brownian motion is allowed: the hedge needs
the null events at time zero, which the natural filtration does not contain.

## Main results

* `BlackScholes.portfolioValue_hedge`: the hedge is worth the call price.
* `BlackScholes.europeanCall_isSelfFinancing`, `BlackScholes.europeanCall_admissible`: the hedge is
  self-financing and admissible on `[0, T]`.
* `BlackScholes.europeanCall_isSelfFinancing_stockNumeraire`: the same holdings are self-financing
  in the market with the stock as numéraire.
* `BlackScholes.longStock_isSelfFinancing`: one share is self-financing and admissible, and its
  discounted value earns the premium of the stock.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], §4.5
* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]

## Tags

self-financing strategy, delta hedging, replication, European call, geometric Brownian motion,
MSC 91G20, MSC 60H05, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathFinLib.ContinuousMarket
open MathFinLib.FilteredIto.CommonNoise (IsBrownianFamily)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **The hedge is worth the call price**, at every date and in every scenario. -/
theorem portfolioValue_hedge (hBmeas : ∀ t, Measurable (B t)) (K S_0 m r σ : ℝ) (T t : ℝ≥0)
    (ω : Ω) :
    portfolioValue (market μ hBmeas S_0 m r σ)
      (fun _ ↦ hedgeDelta K r σ T (pathAssets S_0 m σ B ()))
      (hedgeBankUnits K r σ T (pathAssets S_0 m σ B ())) t ω
      = bsCallPrice K r σ (pathAssets S_0 m σ B () t ω) (T - t) := by
  change hedgeBankUnits K r σ T (pathAssets S_0 m σ B ()) t ω * Real.exp (r * t)
    + ∑ _i : Unit, hedgeDelta K r σ T (pathAssets S_0 m σ B ()) t ω * pathAssets S_0 m σ B () t ω
      = _
  rw [hedgeBankUnits_mul_exp, Fintype.sum_unique, sub_add_cancel]

/-- **The delta hedge of a call is admissible**: its value is never negative. -/
theorem europeanCall_admissible (hBmeas : ∀ t, Measurable (B t)) (K S_0 m r σ : ℝ) (T : ℝ≥0) :
    Admissible (market μ hBmeas S_0 m r σ) T
      (fun _ ↦ hedgeDelta K r σ T (pathAssets S_0 m σ B ()))
      (hedgeBankUnits K r σ T (pathAssets S_0 m σ B ())) :=
  ⟨0, ae_of_all _ fun ω t _ ↦ by
    rw [portfolioValue_hedge]
    exact div_nonneg (bsCallPrice_nonneg K r σ _ _) (Real.exp_pos (r * t)).le⟩

variable [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} (hBmeas : ∀ t, Measurable (B t))
  (hB : IsFilteredPreBrownian B ℱ μ) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
include hBcont

/-- **The Black–Scholes delta hedge of a call is self-financing up to and including the maturity**,
in the market with any drift `m` of the stock: `Φ(d₁(S_t, T − t))` shares and the rest of the call
price in the bank account. The filtration contains the null events at time zero. -/
theorem europeanCall_isSelfFinancing (h0 : nullsAlg mΩ μ ≤ ℱ 0) {T : ℝ≥0} (hT : 0 < T)
    {S_0 K σ : ℝ} (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (m r : ℝ) :
    IsSelfFinancing (market μ hB.measurable_eval S_0 m r σ) (.singleton hB) T
      (fun _ ↦ hedgeDelta K r σ T (pathAssets S_0 m σ B ()))
      (hedgeBankUnits K r σ T (pathAssets S_0 m σ B ())) :=
  { toIsSelfFinancingPortfolio :=
      isSelfFinancingPortfolio_hedge (S := pathAssets S_0 m σ B ()) (fun _ ↦ hBcont) h0 hT hK hσ
        (isStronglyPredictable_pathAssets hB.stronglyAdapted hBcont S_0 m σ)
        (hasItoDifferential_pathAssets hB hBcont T S_0 m σ)
        (ae_of_all _ fun ω t _ ↦ mul_pos hS₀ (Real.exp_pos _))
        (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by simp)
    ac := Measure.AbsolutelyContinuous.rfl
    ac' := Measure.AbsolutelyContinuous.rfl
    le_filtration := FilteredIto.CommonLift.natural_le hB }

/-- **One share of the stock.** Holding one share and nothing in the bank account is self-financing
and, for a nonnegative spot, admissible. Its value in units of the bank account is the discounted
stock `S̃`, with `dS̃ = (m − r) S̃ dt + σ S̃ dB`: under the physical law it earns the premium
`m − r`. -/
theorem longStock_isSelfFinancing (T : ℝ≥0) {S_0 : ℝ} (hS₀ : 0 ≤ S_0) (m r σ : ℝ) :
    IsSelfFinancing (market μ hB.measurable_eval S_0 m r σ) (.singleton hB) T
      (fun _ _ _ ↦ 1) (fun _ _ ↦ 0) ∧
      Admissible (market μ hB.measurable_eval S_0 m r σ) T (fun _ _ _ ↦ 1) (fun _ _ ↦ 0) ∧
      HasItoDifferential (.singleton hB) T ((market μ hB.measurable_eval S_0 m r σ).deflated ())
        (fun s ω ↦ (m - r) * (market μ hB.measurable_eval S_0 m r σ).deflated () s ω)
        fun _ s ω ↦ σ * (market μ hB.measurable_eval S_0 m r σ).deflated () s ω := by
  refine ⟨
    { toIsSelfFinancingPortfolio := isSelfFinancingPortfolio_elim_const (fun _ ↦ hBcont)
        (HasItoDifferential.exp_mul (.singleton hB) (fun _ ↦ hBcont) T r)
        (fun _ ↦ hasItoDifferential_pathAssets hB hBcont T S_0 m σ) 0 fun _ ↦ 1
      ac := Measure.AbsolutelyContinuous.rfl
      ac' := Measure.AbsolutelyContinuous.rfl
      le_filtration := FilteredIto.CommonLift.natural_le hB },
    ⟨0, ae_of_all _ fun ω t _ ↦ ?_⟩, ?_⟩
  · simpa [portfolioValue, market] using
      div_nonneg (pathAssets_nonneg B hS₀ m σ t ω) (Real.exp_pos (r * t)).le
  · have h : (market μ hB.measurable_eval S_0 m r σ).deflated () = pathAssets S_0 (m - r) σ B
        () := by
      funext t ω
      exact deflated_market μ hB.measurable_eval S_0 m r σ t ω
    simpa only [h] using hasItoDifferential_pathAssets hB hBcont T S_0 (m - r) σ

/-- **The hedge stays self-financing when the stock is the unit of account.** In the market with
the stock as numéraire and the bank account as the traded asset, `ψ_t` units of the bank account
and `Φ(d₁(S_t, T − t))` units of the numéraire are self-financing on `[0, T]`. -/
theorem europeanCall_isSelfFinancing_stockNumeraire (h0 : nullsAlg mΩ μ ≤ ℱ 0) {T : ℝ≥0}
    (hT : 0 < T) {S_0 K σ : ℝ} (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (m r : ℝ) :
    IsSelfFinancing
      ((market μ hB.measurable_eval S_0 m r σ).exchangeNumeraire ()
        fun _ _ ↦ mul_pos hS₀ (Real.exp_pos _)) (.singleton hB) T
      (fun _ ↦ hedgeBankUnits K r σ T (pathAssets S_0 m σ B ()))
      (hedgeDelta K r σ T (pathAssets S_0 m σ B ())) := by
  have h := (isSelfFinancing_exchangeNumeraire_iff (i₀ := ())
    (M := market μ hB.measurable_eval S_0 m r σ) fun _ _ ↦ mul_pos hS₀ (Real.exp_pos _)).mpr
    (europeanCall_isSelfFinancing hB hBcont h0 hT hS₀ hK hσ m r)
  have e : Function.update (fun _ : Unit ↦ hedgeDelta K r σ T (pathAssets S_0 m σ B ())) ()
      (hedgeBankUnits K r σ T (pathAssets S_0 m σ B ()))
      = fun _ ↦ hedgeBankUnits K r σ T (pathAssets S_0 m σ B ()) :=
    funext fun _ ↦ Function.update_self ..
  rwa [e] at h

end MathFinLib.Contracts.BlackScholes
