/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.PricingMeasureUnique
public import MathFinLib.Pricing.FTAP.Continuous.ContractValue
public import MathFinLib.Pricing.FTAP.Continuous.GridCompleteness
public import MathFinLib.Models.BlackScholes.PutGreeks
import MathFinLib.Probability.Gaussian.NormalQuantile

/-!
# The Black–Scholes pricing law without a density restriction

The natural filtration is that of the physical Brownian motion. Positive
initial stock and positive volatility give one terminal pricing law. To
identify it with the Girsanov law it suffices to test measures dominated by
twice that law. Their densities are square-integrable, so the Brownian
martingale representation argument in `PricingMeasureUnique` applies. The
bounded-change theorem then removes the restriction, even for equivalent
local martingale laws.

Continuous trading in the deflated stock replicates every bounded terminal
payoff by bounded trading limits. Every finite trading grid ending at a
positive date is incomplete with the original information. The sign of the
driving Brownian motion at that date has probability one half on either side
of zero.

## Main results

* `existsUnique_localPricingLaw` and `existsUnique_pricingLaw` give uniqueness at maturity.
* `trim_eq_of_isPricingMeasure` identifies every terminal pricing law with the Girsanov law.
* `price_europeanCall_eq_bsCallPrice_of_isPricingMeasure` and
  `price_europeanPut_eq_bsPutPrice_of_isPricingMeasure` give the canonical values for any strike.
* `price_europeanCall_of_isPricingMeasure` and `price_europeanPut_of_isPricingMeasure`
  give the closed forms under every pricing measure.
* `boundedReplication_of_measurable` replicates bounded claims at their discounted expectation.
* `not_isCompleteMarket_onGrid` rules out complete finite grids.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II*][ShreveSCFII]
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of
  asset pricing*][DelbaenSchachermayer1994], for the NFLVR criterion. Here the gains
  are limits of localized trades in a continuous model on a compact time interval.

## Tags

Black–Scholes, Girsanov, unique pricing law, replication, JEL G13, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open MathFinLib MathFinLib.Market MathFinLib.ItoIntegralL2
open MathFinLib.ItoIntegralProcessContinuousModification

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hWcont : ∀ ω, Continuous fun t ↦ W t ω)
    {S_0 m r σ : ℝ} {T : ℝ≥0} {Q : Measure Ω}

include hWcont

omit [IsProbabilityMeasure μ] in
/-- Continuity of the physical paths gives continuity after deflation. -/
lemma continuousOn_deflated_market (i : Unit) (ω : Ω) :
    ContinuousOn (fun t ↦ (market μ hWmeas S_0 m r σ).deflated i t ω) (Icc 0 T) := by
  cases i
  simp only [deflated_market]
  apply Continuous.continuousOn
  have h := hWcont ω
  fun_prop

include hW

/-- The physical Black–Scholes market satisfies NFLVR for localized trading
on every compact horizon. -/
theorem noFreeLunchVanishingRisk (hσ : σ ≠ 0) :
    let M := market μ hWmeas S_0 m r σ
    NoFreeLunchVanishingRisk (M.intervalFiltration T) μ (M.continuousGains T) := by
  have : IsProbabilityMeasure (market μ hWmeas S_0 m r σ).P :=
    inferInstanceAs (IsProbabilityMeasure μ)
  exact (isPricingMeasure_constGirsanovMeasure hW hWmeas hσ le_rfl).noFreeLunchVanishingRisk
    (continuousOn_deflated_market hWmeas hWcont)

/-- **Uniqueness without a density condition.** Every equivalent local martingale
law induces the same law on the Brownian information at maturity. -/
theorem existsUnique_localPricingLaw (hS₀ : 0 < S_0) (hσ : 0 < σ) :
    let M := market μ hWmeas S_0 m r σ
    ∃! ν, ∃ R ∈ M.localPricingLaws T, R.trim (M.𝓕.le T) = ν := by
  let M := market μ hWmeas S_0 m r σ
  let G := constGirsanovMeasure hW hWmeas ((m - r) / σ) T
  have : IsProbabilityMeasure M.P := inferInstanceAs (IsProbabilityMeasure μ)
  have hg : IsEquivProbMeasure M.P G :=
    isEquivProbMeasure_constGirsanovMeasure hW hWmeas _ _
  have hG : M.IsPricingMeasure T G :=
    isPricingMeasure_constGirsanovMeasure hW hWmeas hσ.ne' le_rfl
  exact hG.existsUnique_localPricingLaw_of_withDensity
    (continuousOn_deflated_market hWmeas hWcont) hg 2 fun _ hR ↦
      trim_eq_of_isPricingMeasure_withDensity hW hWmeas hWcont hS₀ hσ le_rfl hR

/-- There is exactly one pricing law on the terminal information. -/
theorem existsUnique_pricingLaw (hS₀ : 0 < S_0) (hσ : 0 < σ) :
    let M := market μ hWmeas S_0 m r σ
    ∃! ν, ∃ R, M.IsPricingMeasure T R ∧ R.trim (M.𝓕.le T) = ν := by
  let M := market μ hWmeas S_0 m r σ
  have : IsProbabilityMeasure M.P := inferInstanceAs (IsProbabilityMeasure μ)
  have he : ∃ R, M.IsPricingMeasure T R :=
    ⟨_, isPricingMeasure_constGirsanovMeasure hW hWmeas hσ.ne' le_rfl⟩
  exact (existsUnique_pricingLaw_iff_existsUnique_localPricingLaw
    (continuousOn_deflated_market hWmeas hWcont) he).mpr
      (existsUnique_localPricingLaw hW hWmeas hWcont hS₀ hσ)

/-- Every pricing measure agrees on the information at maturity with the
Girsanov measure taken at any horizon beyond or equal to maturity. -/
theorem trim_eq_of_isPricingMeasure (hS₀ : 0 < S_0) (hσ : 0 < σ) {H : ℝ≥0} (hTH : T ≤ H)
    (hQ : (market μ hWmeas S_0 m r σ).IsPricingMeasure T Q) :
    Q.trim ((natFiltration hWmeas).le T) =
      (constGirsanovMeasure hW hWmeas ((m - r) / σ) H).trim ((natFiltration hWmeas).le T) := by
  have hu := existsUnique_pricingLaw hW hWmeas hWcont (T := T) (m := m) (r := r) hS₀ hσ
  exact ExistsUnique.unique hu ⟨Q, hQ, rfl⟩
    ⟨_, isPricingMeasure_constGirsanovMeasure hW hWmeas hσ.ne' hTH, rfl⟩

/-- All pricing measures give the same value to any fixed-dated contract whose
observations and payments are known at maturity. A price has its financial
meaning for integrable discounted cashflows. -/
theorem price_eq_of_isPricingMeasure (hS₀ : 0 < S_0) (hσ : 0 < σ)
    (hQ : (market μ hWmeas S_0 m r σ).IsPricingMeasure T Q)
    {c : Contract Unit} (hfix : c.FixedDated) (hobs : ∀ p ∈ c.obsList, p.2 ≤ T)
    (hdates : ∀ t ∈ c.dates, t ≤ T) :
    let M := market μ hWmeas S_0 m r σ
    M.price Q c = M.price (constGirsanovMeasure hW hWmeas ((m - r) / σ) T) c :=
  Market.price_contract_eq_of_trim_eq hfix hobs hdates (market μ hWmeas S_0 m r σ)
    (trim_eq_of_isPricingMeasure hW hWmeas hWcont hS₀ hσ le_rfl hQ)

/-- The canonical call value for an arbitrary strike under every pricing measure. -/
theorem price_europeanCall_eq_bsCallPrice_of_isPricingMeasure {K : ℝ}
    (hS₀ : 0 < S_0) (hσ : 0 < σ) (hT : 0 < (T : ℝ))
    (hQ : (market μ hWmeas S_0 m r σ).IsPricingMeasure T Q) :
    (market μ hWmeas S_0 m r σ).price Q (europeanCall K T) = bsCallPrice K r σ S_0 T := by
  refine (price_eq_of_isPricingMeasure hW hWmeas hWcont hS₀ hσ hQ
    (c := europeanCall K T) ?_ ?_ ?_).trans
      (price_europeanCall_eq_bsCallPrice hW hWmeas le_rfl hσ.ne' hT)
  · simp [europeanCall, Contract.FixedDated]
  · simp [obsList_europeanCall]
  · simp [europeanCall, Contract.dates]

/-- The canonical put value for an arbitrary strike under every pricing measure. -/
theorem price_europeanPut_eq_bsPutPrice_of_isPricingMeasure {K : ℝ}
    (hS₀ : 0 < S_0) (hσ : 0 < σ) (hT : 0 < (T : ℝ))
    (hQ : (market μ hWmeas S_0 m r σ).IsPricingMeasure T Q) :
    (market μ hWmeas S_0 m r σ).price Q (europeanPut K T) = bsPutPrice K r σ S_0 T := by
  refine (price_eq_of_isPricingMeasure hW hWmeas hWcont hS₀ hσ hQ
    (c := europeanPut K T) ?_ ?_ ?_).trans
      (price_europeanPut_eq_bsPutPrice hW hWmeas le_rfl hσ.ne' hT)
  · simp [europeanPut, Contract.FixedDated]
  · simp [europeanPut, europeanPutPayoff, Contract.obsList, Payoff.obsList]
  · simp [europeanPut, Contract.dates]

/-- **The Black–Scholes call formula under any pricing measure.** -/
theorem price_europeanCall_of_isPricingMeasure {K : ℝ} (hS₀ : 0 < S_0) (hK : 0 < K)
    (hσ : 0 < σ) (hT : 0 < (T : ℝ))
    (hQ : (market μ hWmeas S_0 m r σ).IsPricingMeasure T Q) :
    (market μ hWmeas S_0 m r σ).price Q (europeanCall K T) = bsCallFormula K r σ S_0 T := by
  rw [price_europeanCall_eq_bsCallPrice_of_isPricingMeasure hW hWmeas hWcont hS₀ hσ hT hQ,
    bsCallPrice_eq_formula hS₀ hK hσ hT]

/-- **The Black–Scholes put formula under any pricing measure.** -/
theorem price_europeanPut_of_isPricingMeasure {K : ℝ} (hS₀ : 0 < S_0) (hK : 0 < K)
    (hσ : 0 < σ) (hT : 0 < (T : ℝ))
    (hQ : (market μ hWmeas S_0 m r σ).IsPricingMeasure T Q) :
    (market μ hWmeas S_0 m r σ).price Q (europeanPut K T) = bsPutFormula K r σ S_0 T := by
  rw [price_europeanPut_eq_bsPutPrice_of_isPricingMeasure hW hWmeas hWcont hS₀ hσ hT hQ,
    bsPutPrice_eq_formula hS₀ hK hσ hT]

/-- Every bounded terminal payoff has a bounded replication at the expectation
of that payoff under any pricing measure. The payoff is in deflated units. -/
theorem boundedReplication_of_measurable (hS₀ : 0 < S_0) (hσ : 0 < σ)
    (hQ : (market μ hWmeas S_0 m r σ).IsPricingMeasure T Q)
    {f : Ω → ℝ} (hm : Measurable[natFiltration hWmeas T] f) (hf : MemLp f ∞ μ) :
    let M := market μ hWmeas S_0 m r σ
    Integrable f Q ∧ BoundedReplication (M.intervalFiltration T) μ (M.continuousGains T)
      (fun ω ↦ f ω - ∫ ω, f ω ∂Q) := by
  have : IsProbabilityMeasure (market μ hWmeas S_0 m r σ).P :=
    inferInstanceAs (IsProbabilityMeasure μ)
  exact hQ.boundedReplication_of_unique (continuousOn_deflated_market hWmeas hWcont)
    hm hf (existsUnique_pricingLaw hW hWmeas hWcont hS₀ hσ)

/-- A finite grid ending at any positive date cannot be complete. The original
filtration contains a Brownian sign event of probability one half. -/
theorem not_isCompleteMarket_onGrid (hσ : σ ≠ 0)
    {t : ℕ → ℝ≥0} (ht : Monotone t) {N : ℕ} (hT : t N ≠ 0) :
    let M := market μ hWmeas S_0 m r σ
    ¬ IsCompleteMarket (ContinuousMarket.sampledFiltration M.𝓕 ht)
      μ (fun n ↦ M.deflatedVector (t n)) N := by
  let M := market μ hWmeas S_0 m r σ
  have : IsProbabilityMeasure M.P := inferInstanceAs (IsProbabilityMeasure μ)
  have hG : M.IsPricingMeasure (t N) _ :=
    isPricingMeasure_constGirsanovMeasure hW hWmeas hσ (le_refl (t N))
  intro _ hcomp
  let A := {ω | 0 < W (t N) ω}
  have hm : MeasurableSet[M.𝓕 (t N)] A := (stronglyAdapted_natFiltration hWmeas
    (t N)).measurable measurableSet_Ioi
  have hp : μ A = ENNReal.ofReal (1 / 2) := by
    rw [show μ A = gaussianReal 0 (t N) (Ioi 0) from
      (hW.hasLaw_eval (t N)).measure_eq (p := fun x ↦ 0 < x) measurableSet_Ioi,
      gaussianReal_Ioi_eq_ofReal_Phi hT, sub_self, zero_div, Phi_zero]
  have h := (hG.isCompleteMarket_onGrid_iff_zero_one ht
    (continuousOn_deflated_market hWmeas hWcont)).mp hcomp A hm
  change μ A = 0 ∨ μ A = 1 at h
  rw [hp] at h
  rcases h with h | h <;> have := congrArg ENNReal.toReal h <;> norm_num at this

end MathFinLib.Contracts.BlackScholes
