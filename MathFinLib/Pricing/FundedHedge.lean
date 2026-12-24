/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.DynamicValue
public import MathFinLib.Pricing.FTAP.Continuous.AdmissibleHedge
public import MathFinLib.Pricing.FTAP.GridCompleteness

/-!
# The funded hedge of a dated contract

In a complete market, the account that starts at the price of a fixed-dated contract and holds
the replicating portfolio is the contract's cashflow process. In continuous time the contract
must have all its observations and payments by the horizon `T`, and a present value that is
bounded below and integrable. At each date up to the horizon the account equals the
deflated payments already made plus the deflated ex-dividend value of the payments still due.
So the account net of those payments is the deflated ex-dividend price.

The payments are not withdrawn from the account: the trading gain is that of a self-financing
portfolio, and the payments already made are subtracted from its value afterwards. Each
identity holds almost surely at each date, under a pricing measure for which the cashflow
valuation hypotheses (`Market.CashflowValueInputs`) hold. It is not a statement that the two
processes are indistinguishable.

Two markets are covered: continuous deflated prices on `[0, T]` with a unique terminal pricing
law, and a market sampled on a trading grid that is complete on that grid.

## Main results

* `Market.IsPricingMeasure.exists_admissibleGain_deflatedGains`: in a complete continuous
  market, for a contract observed and paid by `T` with an integrable present value bounded below,
  price plus admissible gain is the cashflow process at every date up to `T`.
* `Market.IsPricingMeasure.exists_predictable_gains_deflatedGains`: the same identity at the
  grid dates of a complete sampled market, with bounded predictable holdings.

## References

* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [H. Föllmer and A. Schied, *Stochastic Finance*][FollmerSchied], Chapter 5

## Tags

replication, dividend stream, ex-dividend price, market completeness, self-financing,
JEL G13, MSC 91G20, MSC 60G44
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib.Contracts
open scoped NNReal ENNReal

namespace MathFinLib.Market

variable {ι Ω : Type*} {m : MeasurableSpace Ω} {M : Market ι Ω}

/-- **The funded hedge in continuous time.** With continuous deflated prices and a unique
terminal pricing law, a fixed-dated contract observed and paid by `T`, whose present value is
bounded below and integrable, has an admissible gain `X` delivering it from its price. Under
each pricing measure with the cashflow valuation hypotheses, price plus gain at `t` is the
deflated cashflow process, and net of the payments made it is the deflated ex-dividend price. -/
theorem IsPricingMeasure.exists_admissibleGain_deflatedGains [IsProbabilityMeasure M.P]
    {T : ℝ≥0} {Q : Measure Ω}
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Set.Icc 0 T))
    (hQ : M.IsPricingMeasure T Q)
    (hu : ∃! ν, ∃ R, M.IsPricingMeasure T R ∧ R.trim (M.𝓕.le T) = ν)
    {c : Contract ι} {b : ℝ} (hfix : c.FixedDated) (hobs : ∀ p ∈ c.obsList, p.2 ≤ T)
    (hdates : ∀ t ∈ c.dates, t ≤ T)
    (hb : ∀ᵐ ω ∂M.P, b ≤ M.cashflowPV c ω) (hi : Integrable (M.cashflowPV c) Q) :
    ∃ X, IsAdmissibleGain (M.intervalFiltration T) M.P (M.continuousGains T) X ∧
      X ⊤ =ᵐ[M.P] (fun ω ↦ M.cashflowPV c ω - M.price Q c) ∧
      ∀ R, M.IsPricingMeasure T R → M.CashflowValueInputs R c → ∀ t : Set.Icc 0 T,
        (fun ω ↦ M.price Q c + X t ω) =ᵐ[R] M.deflatedGains R c t ∧
        (fun ω ↦ M.price Q c + X t ω - M.paidPV t c ω) =ᵐ[R]
          fun ω ↦ M.deflator t ω * M.exDividendPriceAt R t c ω := by
  obtain ⟨X, hx, he, h⟩ := hQ.replicates_contract_of_bddBelow hc hu hfix hobs hdates hb hi
  refine ⟨X, hx, he, fun R hR hI t ↦ ?_⟩
  have := hR.isProb
  have hv : (fun ω ↦ M.price Q c + X t ω) =ᵐ[R] M.deflatedGains R c t :=
    ((h R hR).2 t).symm.trans (deflator_mul_priceAt_ae_eq_deflatedGains hI t)
  refine ⟨hv, hv.mono fun ω hω ↦ ?_⟩
  simp only [hω, deflatedGains, Pi.add_apply, add_sub_cancel_left]

/-- **The funded hedge on a trading grid.** In a market complete on the grid `t 0, …, t N`,
a fixed-dated contract known by `t N` has bounded predictable holdings whose gains, added to
the price, give the deflated cashflow process at every grid date. No bound on the payments is
needed. -/
theorem IsPricingMeasure.exists_predictable_gains_deflatedGains [Fintype ι]
    [IsFiniteMeasure M.P] {t : ℕ → ℝ≥0} (ht : Monotone t) {N : ℕ} {Q : Measure Ω}
    (hQ : M.IsPricingMeasure (t N) Q)
    (hc : IsCompleteMarket (ContinuousMarket.sampledFiltration M.𝓕 ht)
      M.P (fun n ↦ M.deflatedVector (t n)) N)
    {c : Contract ι} (hfix : c.FixedDated) (hobs : ∀ p ∈ c.obsList, p.2 ≤ t N)
    (hdates : ∀ d ∈ c.dates, d ≤ t N) (hI : M.CashflowValueInputs Q c) :
    ∃ φ : ℕ → Ω → EuclideanSpace ℝ ι,
      (∀ n < N, StronglyMeasurable[M.𝓕 (t n)] (φ (n + 1))) ∧
      (∃ K : ℝ, ∀ n ≤ N, ∀ ω, ‖φ n ω‖ ≤ K) ∧
      ∀ n ≤ N, (fun ω ↦ M.price Q c +
        martingaleTransform φ (fun k ↦ M.deflatedVector (t k)) n ω)
          =ᵐ[Q] M.deflatedGains Q c (t n) := by
  have := hQ.isProb
  obtain ⟨R, hRP, hR, he⟩ := hQ.exists_isEquivProbMeasure
  have := hR.isProb
  have hE : IsEMM M.𝓕 M.P M.deflatedVector (t N) R :=
    ⟨hRP, martingale_euclidean_iff.2 hR.martingale⟩
  have hS := hE.sampled ht N le_rfl
  have hH : Measurable[M.𝓕 (t N)] (M.cashflowPV c) := M.measurable_contractPV hfix hobs hdates
  obtain ⟨-, g, ⟨φ, hφ, hb, rfl⟩, hrep⟩ := hS.exists_gain_of_isCompleteMarket hc hH
  obtain ⟨G, hG, hpref⟩ := hS.exists_martingale_gains_eq_through_horizon hφ hb
  have hx : (∫ ω, M.cashflowPV c ω ∂R) = M.price Q c :=
    M.price_contract_eq_of_trim_eq hfix hobs hdates he
  refine ⟨φ, hφ, hb, fun n hn ↦ ?_⟩
  have hW : Martingale (fun k ω ↦ M.price Q c + G k ω)
      (ContinuousMarket.sampledFiltration M.𝓕 ht) R := (martingale_const _ _ _).add hG
  have hT : (fun ω ↦ M.price Q c + G N ω) =ᵐ[R] M.cashflowPV c := by
    rw [hx, ← hpref N le_rfl] at hrep
    exact (hS.ac.ae_eq hrep).symm
  have hval : (fun ω ↦ M.price Q c + G n ω) =ᵐ[R] R[M.cashflowPV c | M.𝓕 (t n)] :=
    (hW.condExp_ae_eq hn).symm.trans (condExp_congr_ae hT)
  have htrim : R.trim (M.𝓕.le (t n)) = Q.trim (M.𝓕.le (t n)) := by
    have h := congrArg (fun μ : @Measure Ω (M.𝓕 (t N)) ↦
      @Measure.trim Ω (M.𝓕 (t n)) (M.𝓕 (t N)) μ (M.𝓕.mono (ht hn))) he
    simpa only [trim_trim] using h
  have hQval : (fun ω ↦ M.price Q c + G n ω) =ᵐ[Q] R[M.cashflowPV c | M.𝓕 (t n)] := by
    refine ae_eq_of_ae_eq_trim (hm := M.𝓕.le (t n)) ?_
    rw [← htrim]
    exact (hW.stronglyAdapted n).ae_eq_trim_of_stronglyMeasurable (M.𝓕.le (t n))
      stronglyMeasurable_condExp hval
  filter_upwards [hQval, M.priceAt_contract_eq_of_trim_eq hfix hobs hdates (ht hn) he,
    deflator_mul_priceAt_ae_eq_deflatedGains hI (t n)] with ω h₁ h₂ h₃
  rw [← hpref n hn, h₁, ← h₃, ← h₂, M.deflator_mul_priceAt]
  rfl

end MathFinLib.Market
