/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.GirsanovDriver
public import MathFinLib.Models.BlackScholes.BlackScholesSDE
public import MathFinLib.Pricing.FTAP.Continuous.BrownianPricing
public import MathFinLib.Pricing.FTAP.Continuous.ContractValue
public import MathFinLib.Pricing.FTAP.Continuous.GridCompleteness
public import MathFinLib.Models.BlackScholes.PutGreeks
import MathFinLib.Probability.Gaussian.NormalQuantile

/-!
# The Black–Scholes pricing law without a density restriction

The natural filtration is that of the physical Brownian motion, whose paths are
continuous. A nonzero initial stock and a nonzero volatility give one terminal
pricing law. Under the Girsanov law the deflated stock has the Itô differential
`dS̃ = σ S̃ dW*` of the Girsanov driver, and `σ S̃` never vanishes. So every pricing
measure agrees with the Girsanov law on the information at maturity
(`trim_eq_of_martingale_of_hasItoDifferential`), with no condition on its density.
The same holds for equivalent local martingale laws.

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
open MathFinLib.FilteredIto.CommonNoise (IsBrownianFamily)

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

/-- **Uniqueness without a density condition.** Every pricing measure agrees on the information at
maturity with the Girsanov measure taken at any horizon beyond or equal to maturity. -/
theorem trim_eq_of_isPricingMeasure (hS₀ : S_0 ≠ 0) (hσ : σ ≠ 0) {H : ℝ≥0} (hTH : T ≤ H)
    (hQ : (market μ hWmeas S_0 m r σ).IsPricingMeasure T Q) :
    Q.trim ((natFiltration hWmeas).le T) =
      (constGirsanovMeasure hW hWmeas ((m - r) / σ) H).trim ((natFiltration hWmeas).le T) := by
  have : IsProbabilityMeasure (market μ hWmeas S_0 m r σ).P :=
    inferInstanceAs (IsProbabilityMeasure μ)
  set G := constGirsanovMeasure hW hWmeas ((m - r) / σ) H with hGdef
  have : IsProbabilityMeasure G := constGirsanovMeasure_isProbabilityMeasure hW hWmeas _ H
  -- an equivalent version of `Q`, with the same law at maturity
  obtain ⟨R, hr, hR, he⟩ := hQ.exists_isEquivProbMeasure
  refine he.symm.trans ?_
  have := hr.isProb
  have hRG : R ≪ G :=
    hr.ac.trans (isEquivProbMeasure_constGirsanovMeasure hW hWmeas ((m - r) / σ) H).ac'
  -- under `G` the deflated stock is a driftless geometric Brownian motion of the driver
  have hBm := measurable_girsanovDriver hWmeas ((m - r) / σ) H
  have hB : IsPreBrownianReal (girsanovDriver W ((m - r) / σ) H) G :=
    isPreBrownianReal_girsanovDriver hW hWmeas ((m - r) / σ) H
  have hBc (ω : Ω) := continuous_girsanovDriver (hWcont ω) ((m - r) / σ) H
  have hfil := natFiltration_girsanovDriver hWmeas ((m - r) / σ) H
  set S := pathAssets S_0 0 σ (girsanovDriver W ((m - r) / σ) H) () with hSdef
  have hdefl {t : ℝ≥0} (ht : t ≤ H) (ω : Ω) :
      (market μ hWmeas S_0 m r σ).deflated () t ω = S t ω :=
    (deflated_market_eq_girsanovDriver hWmeas hσ ht ω).trans <|
      congrArg (fun x ↦ S_0 * Real.exp x) (by ring)
  have hdS : HasItoDifferential (IsBrownianFamily.singleton
      (hB.isFilteredPreBrownian hBm)).nullAugmentation T S (fun _ _ ↦ 0) fun _ s ω ↦ σ * S s ω :=
    ((hasItoDifferential_pathAssets (hB.isFilteredPreBrownian hBm) hBc T S_0 0 σ).nullAugmentation
      fun _ ↦ hBc).congr (ae_of_all _ fun _ _ _ ↦ rfl)
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ zero_mul _)
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
  have hS0 : S 0 =ᵐ[G] fun _ ↦ S_0 := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω h0
    simp [hSdef, pathAssets, h0]
  have hstop : (fun t ↦ S (min t T)) =
      fun t ↦ (market μ hWmeas S_0 m r σ).deflated () (min t T) :=
    funext fun t ↦ funext fun ω ↦ (hdefl ((min_le_right t T).trans hTH) ω).symm
  -- its volatility `σ S` never vanishes
  have key := trim_eq_of_martingale_of_hasItoDifferential hB hBm hBc hdS hS0
    (memLp_two_diffusion_pathAssets hB hBm hBc T S_0 0 σ)
    (ae_of_all _ fun _ ↦ mul_ne_zero hσ (mul_ne_zero hS₀ (Real.exp_pos _).ne')) hRG
    (by rw [hstop, hfil]; exact hR.martingale ())
  have hgen : ∀ F : Filtration ℝ≥0 mΩ, F = natFiltration hBm →
      R.trim (F.le T) = G.trim (F.le T) := by
    rintro F rfl
    exact key
  exact hgen _ hfil.symm

/-- There is exactly one pricing law on the terminal information. -/
theorem existsUnique_pricingLaw (hS₀ : S_0 ≠ 0) (hσ : σ ≠ 0) :
    let M := market μ hWmeas S_0 m r σ
    ∃! ν, ∃ R, M.IsPricingMeasure T R ∧ R.trim (M.𝓕.le T) = ν := by
  intro M
  have : IsProbabilityMeasure M.P := inferInstanceAs (IsProbabilityMeasure μ)
  have hG : M.IsPricingMeasure T (constGirsanovMeasure hW hWmeas ((m - r) / σ) T) :=
    isPricingMeasure_constGirsanovMeasure hW hWmeas hσ le_rfl
  exact (hG.existsUnique_pricingLaws (continuousOn_deflated_market hWmeas hWcont)
    fun _ hR ↦ trim_eq_of_isPricingMeasure hW hWmeas hWcont hS₀ hσ le_rfl hR).1

/-- Every equivalent local martingale law induces the same law on the Brownian information at
maturity. -/
theorem existsUnique_localPricingLaw (hS₀ : S_0 ≠ 0) (hσ : σ ≠ 0) :
    let M := market μ hWmeas S_0 m r σ
    ∃! ν, ∃ R ∈ M.localPricingLaws T, R.trim (M.𝓕.le T) = ν := by
  intro M
  have : IsProbabilityMeasure M.P := inferInstanceAs (IsProbabilityMeasure μ)
  have hG : M.IsPricingMeasure T (constGirsanovMeasure hW hWmeas ((m - r) / σ) T) :=
    isPricingMeasure_constGirsanovMeasure hW hWmeas hσ le_rfl
  exact (hG.existsUnique_pricingLaws (continuousOn_deflated_market hWmeas hWcont)
    fun _ hR ↦ trim_eq_of_isPricingMeasure hW hWmeas hWcont hS₀ hσ le_rfl hR).2

/-- All pricing measures give the same value to any fixed-dated contract whose
observations and payments are known at maturity. A price has its financial
meaning for integrable discounted cashflows. -/
theorem price_eq_of_isPricingMeasure (hS₀ : S_0 ≠ 0) (hσ : σ ≠ 0)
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
  refine (price_eq_of_isPricingMeasure hW hWmeas hWcont hS₀.ne' hσ.ne' hQ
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
  refine (price_eq_of_isPricingMeasure hW hWmeas hWcont hS₀.ne' hσ.ne' hQ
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
    hm hf (existsUnique_pricingLaw hW hWmeas hWcont hS₀.ne' hσ.ne')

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
