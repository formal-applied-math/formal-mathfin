/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.ContinuousMarket
public import MathFinLib.Pricing.Market
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonLocality
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonPredictableProcess

/-!
# Self-financing trading in a one-stock Brownian market

An `ItoMarket` specifies the dynamics of an existing `Market Unit Ω` on a finite horizon:
the stock has a drift rate and Brownian diffusion, and the bank account has an absolutely
continuous path. Their gains are Lebesgue integrals of the traded quantities against the
respective rates and an Itô integral of shares times the stock's diffusion.

## Main definitions

* `ItoMarket` equips the market with a filtered Brownian driver and verifies both price equations.
* `portfolioValue` marks the stock and bank holdings to market.
* `IsSelfFinancing` requires predictable holdings, integrability of the actual gain integrands
  and the self-financing equation, almost surely at all dates on the horizon at once.
* `Admissible` is a uniform lower wealth bound in units of the bank account.

The stochastic integrals here use the filtered square-integrable Itô integral. The price and
wealth identities use its continuous modification.

`IsSelfFinancing` asks for the integrability of the stock gain and of the bank gain separately, and
these conditions can depend on the unit in which prices are quoted.
`MathFinLib.Pricing.SelfFinancingNumeraire` has the notion for finitely many assets that asks only
for the gain of the whole portfolio, `IsSelfFinancingPortfolio`. It proves that this notion does not
depend on the numéraire, and compares the two.

## Main results

* `ItoMarket.isSelfFinancing_const` constructs the buy-and-hold strategy for any fixed stock
  and bank quantities.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], §4.5
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

self-financing strategy, market, stochastic integral, admissible trading, MSC 91G20, MSC 60H05,
JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonContinuous
  MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable
open MathFinLib.ItoIntegralL2 (timeMeasure)
open scoped NNReal

namespace MathFinLib.ContinuousMarket

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Brownian stock and finite-variation bank dynamics on the same market and horizon. -/
structure ItoMarket (M : Market Unit Ω) (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    [IsProbabilityMeasure M.P] where
  driver : IsFilteredPreBrownian B M.𝓕 M.P
  driver_measurable : ∀ t, Measurable (B t)
  driver_continuous : ∀ ω, Continuous fun t ↦ B t ω
  /-- The drift rate of the stock, in currency units per unit time. -/
  stockDrift : ℝ≥0 → Ω → ℝ
  /-- The coefficient of the stock's Brownian increment. -/
  stockVol : ℝ≥0 → Ω → ℝ
  /-- The rate of change of the bank account, in currency units per unit time. -/
  bankRate : ℝ≥0 → Ω → ℝ
  stockDrift_predictable : IsStronglyPredictable M.𝓕 stockDrift
  stockVol_predictable : IsStronglyPredictable M.𝓕 stockVol
  bankRate_predictable : IsStronglyPredictable M.𝓕 bankRate
  stockDrift_integrable : ∀ᵐ ω ∂M.P, IntegrableOn (fun s ↦ stockDrift s ω) (Ioc 0 T) timeMeasure
  bankRate_integrable : ∀ᵐ ω ∂M.P, IntegrableOn (fun s ↦ bankRate s ω) (Ioc 0 T) timeMeasure
  stockVol_memLp : MemLp (Function.uncurry stockVol) 2 (trimMeasureT (μ := M.P) T M.𝓕)
  asset_eq : ∀ᵐ ω ∂M.P, ∀ t ≤ T, M.asset () t ω = M.asset () 0 ω
    + ∫ s in Ioc 0 t, stockDrift s ω ∂timeMeasure
    + itoContinuousMod T driver_measurable (stockVol_memLp.toLp _) t ω
  numeraire_eq : ∀ᵐ ω ∂M.P, ∀ t ≤ T, M.numeraire t ω = M.numeraire 0 ω
    + ∫ s in Ioc 0 t, bankRate s ω ∂timeMeasure

/-- The liquidation value of `Δ` shares and `ψ` units of the bank account. -/
noncomputable def portfolioValue (M : Market Unit Ω) (Δ ψ : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Δ t ω * M.asset () t ω + ψ t ω * M.numeraire t ω

/-- The liquidation value has a deterministic lower bound in bank-account units, on one
full-measure set of scenarios for the whole horizon. -/
def Admissible (M : Market Unit Ω) (T : ℝ≥0) (Δ ψ : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ a : ℝ, ∀ᵐ ω ∂M.P, ∀ t ≤ T, a ≤ portfolioValue M Δ ψ t ω / M.numeraire t ω

variable {M : Market Unit Ω} {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} [IsProbabilityMeasure M.P]

/-- Gain against the stock `∫ Δ dS = ∫ Δ b ds + ∫ Δ σ dB`. -/
noncomputable def ItoMarket.stockGain (D : ItoMarket M B T) (Δ : ℝ≥0 → Ω → ℝ)
    (hΔ : MemLp (Function.uncurry fun s ω ↦ Δ s ω * D.stockVol s ω) 2
      (trimMeasureT (μ := M.P) T M.𝓕)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (∫ s in Ioc 0 t, Δ s ω * D.stockDrift s ω ∂timeMeasure)
    + itoContinuousMod T D.driver_measurable (hΔ.toLp _) t ω

/-- Gain against the bank account `∫ ψ dN = ∫ ψ a ds`, where `a` is the rate of the account. -/
noncomputable def ItoMarket.bankGain (D : ItoMarket M B T) (ψ : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Ioc 0 t, ψ s ω * D.bankRate s ω ∂timeMeasure

/-- Predictable stock and bank holdings are self-financing when the marked portfolio wealth
changes only through integrals against the two assets. -/
structure IsSelfFinancing (D : ItoMarket M B T) (Δ ψ : ℝ≥0 → Ω → ℝ) : Prop where
  stock_predictable : IsStronglyPredictable M.𝓕 Δ
  bank_predictable : IsStronglyPredictable M.𝓕 ψ
  stockDrift_integrable : ∀ᵐ ω ∂M.P,
    IntegrableOn (fun s ↦ Δ s ω * D.stockDrift s ω) (Ioc 0 T) timeMeasure
  bankRate_integrable : ∀ᵐ ω ∂M.P,
    IntegrableOn (fun s ↦ ψ s ω * D.bankRate s ω) (Ioc 0 T) timeMeasure
  stockVol_memLp : MemLp (Function.uncurry fun s ω ↦ Δ s ω * D.stockVol s ω) 2
    (trimMeasureT (μ := M.P) T M.𝓕)
  value_eq : ∀ᵐ ω ∂M.P, ∀ t ≤ T, portfolioValue M Δ ψ t ω = portfolioValue M Δ ψ 0 ω
    + D.stockGain Δ stockVol_memLp t ω + D.bankGain ψ t ω

/-- A fixed number of shares and bank units can be held without any additional funding. -/
theorem ItoMarket.isSelfFinancing_const (D : ItoMarket M B T) (d p : ℝ) :
    IsSelfFinancing D (fun _ _ ↦ d) (fun _ _ ↦ p) := by
  have hd : MemLp (Function.uncurry fun s ω ↦ d * D.stockVol s ω) 2
      (trimMeasureT (μ := M.P) T M.𝓕) := D.stockVol_memLp.const_mul d
  refine ⟨stronglyMeasurable_const, stronglyMeasurable_const,
    D.stockDrift_integrable.mono (fun _ h ↦ h.const_mul _),
    D.bankRate_integrable.mono (fun _ h ↦ h.const_mul _), hd, ?_⟩
  have hlp : hd.toLp _ = d • D.stockVol_memLp.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [hd.coeFn_toLp, D.stockVol_memLp.coeFn_toLp,
      Lp.coeFn_smul d (D.stockVol_memLp.toLp _)] with z h1 h2 h3
    rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2]
    rfl
  have hmod : ∀ᵐ ω ∂M.P, ∀ t ≤ T,
      itoContinuousMod T D.driver_measurable (hd.toLp _) t ω
        = d * itoContinuousMod T D.driver_measurable (D.stockVol_memLp.toLp _) t ω := by
    refine ae_forall_eq_of_continuousOn T
      (itoContinuousMod_continuousOn D.driver T D.driver_measurable D.driver_continuous _)
      ((itoContinuousMod_continuousOn D.driver T D.driver_measurable D.driver_continuous _).mono
        fun _ h ↦ continuousOn_const.mul h) fun t ht ↦ ?_
    filter_upwards
      [itoContinuousMod_modification D.driver T D.driver_measurable D.driver_continuous
        (hd.toLp _) ht,
       itoContinuousMod_modification D.driver T D.driver_measurable D.driver_continuous
        (D.stockVol_memLp.toLp _) ht,
       Lp.coeFn_smul d (CommonProcessGeneral.itoProcessCLM D.driver T t
          (D.stockVol_memLp.toLp _))] with ω h1 h2 h3
    rw [h1, h2, hlp, map_smul, h3]
    rfl
  filter_upwards [D.asset_eq, D.numeraire_eq, hmod] with ω hS hN hI t ht
  rw [portfolioValue, portfolioValue, ItoMarket.stockGain, ItoMarket.bankGain, hS t ht, hN t ht,
    hI t ht, integral_const_mul, integral_const_mul]
  ring

end MathFinLib.ContinuousMarket
