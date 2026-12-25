/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.ContractHedge
public import MathFinLib.Models.BlackScholes.BlackScholesHedge

/-!
# The call on the Black–Scholes path as a square-integrable claim on the Brownian filtration

Two facts that the hedges of the European call use: the Black–Scholes path `pathAssets S₀ r σ B`
is adapted to the filtration of `B`, and the discounted call payoff `e^{−rT} max (S_T − K) 0` on it
is square-integrable, because the lognormal terminal price is (`memLp_two_bsTerminal`).
`BlackScholesStockHedge` uses them to replicate the call in the discounted stock.

## Main results

* `BlackScholes.measurable_pathAssets_natFiltration`: the Black–Scholes path is adapted to the
  Brownian filtration.
* `BlackScholes.memLp_two_europeanCall_pathPV`: the discounted call payoff is square-integrable.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 5.4
* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]

## Tags

European call, Black–Scholes model, Brownian filtration, square-integrability, MSC 91G20,
MSC 60H05, JEL G13
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open MeasureTheory ProbabilityTheory
open MathFinLib ItoIntegralAgainstMartingale ItoIntegralL2
open scoped NNReal

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]


/-- **The Black–Scholes path is adapted to the Brownian filtration**: `S_t` is a continuous
function of `B_t`, which is `𝓕ᴮ_t`-measurable. -/
theorem measurable_pathAssets_natFiltration {B : ℝ≥0 → Ω → ℝ} (hBmeas : ∀ t, Measurable (B t))
    (S_0 r σ : ℝ) (i : Unit) (t : ℝ≥0) :
    Measurable[natFiltration hBmeas t] (pathAssets S_0 r σ B i t) := by
  have hBt : Measurable[natFiltration hBmeas t] (B t) :=
    (stronglyAdapted_natFiltration hBmeas t).measurable
  exact (Real.measurable_exp.comp
    ((hBt.const_mul σ).const_add ((r - σ ^ 2 / 2) * (t : ℝ)))).const_mul S_0

/-- **The discounted call payoff on the Black–Scholes path is square-integrable.** It is dominated
by the discounted terminal price, which is square-integrable by the lognormal second moment
(`memLp_two_bsTerminal`). -/
theorem memLp_two_europeanCall_pathPV {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    {T : ℝ≥0} (hT : 0 < (T : ℝ)) {S_0 K r σ : ℝ} (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) :
    MemLp (fun ω ↦ (europeanCall K T).pathPV (fun u ↦ Real.exp (-r * u))
      (scenarioAt (pathAssets S_0 r σ B) ω)) 2 μ := by
  have hfix : (europeanCall K T).FixedDated := by simp [europeanCall, Contract.FixedDated]
  have hpv (ω : Ω) : (europeanCall K T).pathPV (fun u ↦ Real.exp (-r * u))
      (scenarioAt (pathAssets S_0 r σ B) ω)
        = Real.exp (-r * T) * max (pathAssets S_0 r σ B () T ω - K) 0 := by
    simp [Contract.pathPV, Contract.cashflows, europeanCall, europeanCallPayoff, Payoff.eval,
      scenarioAt]
  have hZ : HasLaw (fun ω ↦ B T ω / Real.sqrt T) (gaussianReal 0 1) μ := by
    have hyp : BSCallHyp μ S_0 K r σ T (fun ω ↦ B T ω / Real.sqrt T) := by
      simpa using BSCallHyp.of_isPreBrownian μ B hB hS₀ hK hσ hT
    exact hyp.Z_law
  have hmemS : MemLp (fun ω ↦ pathAssets S_0 r σ B () T ω) 2 μ := by
    simp only [pathAssets_eq_bsTerminal B hT]
    exact memLp_two_bsTerminal hZ S_0 r σ T
  have hmeas := Contract.measurable_pathPV hfix (D := fun u _ ↦ Real.exp (-r * u))
    (fun _ ↦ measurable_const) (X := pathAssets S_0 r σ B)
    (fun i t ↦ (measurable_pathAssets_natFiltration hBmeas S_0 r σ i t).mono
      ((natFiltration hBmeas).le t) le_rfl)
  refine MemLp.of_le (g := fun ω ↦ Real.exp (-r * T) * pathAssets S_0 r σ B () T ω)
    (hmemS.const_mul _) hmeas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  have hS : 0 ≤ pathAssets S_0 r σ B () T ω := pathAssets_nonneg B hS₀.le r σ T ω
  show ‖(europeanCall K T).pathPV (fun u ↦ Real.exp (-r * u))
      (scenarioAt (pathAssets S_0 r σ B) ω)‖
    ≤ ‖Real.exp (-r * T) * pathAssets S_0 r σ B () T ω‖
  rw [hpv ω, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (le_max_right _ _)),
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hS)]
  exact mul_le_mul_of_nonneg_left (max_le (by linarith) hS) (Real.exp_pos _).le

end MathFinLib.Contracts.BlackScholes
