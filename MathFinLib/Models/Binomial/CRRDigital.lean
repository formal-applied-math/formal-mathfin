/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
module

public import MathFinLib.Models.Binomial.CRRCharFun
public import MathFinLib.Models.BlackScholes.Digital
import MathFinLib.Models.BlackScholes.BlackScholes
import MathFinLib.Probability.Gaussian.GaussianMoments
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# CRR convergence for a cash-or-nothing call

Exercise of a cash-or-nothing call corresponds to a half-line in the log return. Its boundary
is a singleton, which has zero mass under the nondegenerate Black–Scholes Gaussian. Portmanteau
therefore gives convergence of the exercise probabilities. Valuing the same digital contract under
the Black–Scholes model identifies the discounted limit.

## Main results

* `binomialPrice_cash_or_nothing_tendsto_bs` gives the limit of the CRR price of the payoff
  `1` on `S_T > K` and `0` elsewhere.

## References

* [J. C. Cox, S. A. Ross and M. Rubinstein, *Option pricing: a simplified
  approach*][CoxRossRubinstein1979]
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 26.10

## Tags

Cox–Ross–Rubinstein, digital option, cash-or-nothing, Portmanteau, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Contracts
open scoped Topology NNReal

private lemma digitalCall_value_logReturn {S₀ K : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K)
    (T : ℝ≥0) (r : ℝ) (μ : ProbabilityMeasure ℝ) :
    (digitalCall K T).value μ (fun _ _ ↦ Real.exp (-(r * T))) (fun _ _ x ↦ S₀ * Real.exp x) =
      Real.exp (-(r * T)) * (μ : Measure ℝ).real (Set.Ioi (Real.log (K / S₀))) := by
  rw [digitalCall, Contract.value_pay, integral_const_mul]
  congr 1
  have exercise (x : ℝ) : K < S₀ * Real.exp x ↔ Real.log (K / S₀) < x := by
    rw [mul_comm S₀, ← div_lt_iff₀ hS₀, Real.log_lt_iff_lt_exp (div_pos hK hS₀)]
  simpa only [Payoff.eval, scenarioAt, Set.indicator, Set.mem_Ioi, Pi.one_apply, exercise] using
    (integral_indicator_one (μ := μ) (s := Set.Ioi (Real.log (K / S₀))) measurableSet_Ioi)

private lemma discounted_bsLimit_exercise {r σ T S₀ K : ℝ}
    (hσ : 0 < σ) (hT : 0 < T) (hS₀ : 0 < S₀) (hK : 0 < K) :
    Real.exp (-(r * T)) *
        (bsLimitProbMeasure r σ T : Measure ℝ).real (Set.Ioi (Real.log (K / S₀))) =
      Real.exp (-(r * T)) * Phi (bsd2 S₀ K r σ T) := by
  let μ := (r - σ ^ 2 / 2) * T
  let v := (σ ^ 2 * T).toNNReal
  let s := σ * Real.sqrt T
  have hs : 0 < s := mul_pos hσ (Real.sqrt_pos.mpr hT)
  have hv : (v : ℝ) = s ^ 2 := by
    change ((σ ^ 2 * T).toNNReal : ℝ) = (σ * Real.sqrt T) ^ 2
    rw [Real.coe_toNNReal _ (by positivity), mul_pow, Real.sq_sqrt hT.le]
  have hbs : BSCallHyp (gaussianReal μ v) S₀ K r σ T (fun x ↦ (x - μ) / s) :=
    ⟨⟨hS₀, hσ, hT, hasLaw_sub_div_of_gaussianReal (HasLaw.id (μ := gaussianReal μ v)) hs hv⟩, hK⟩
  have terminal (x : ℝ) : bsTerminal S₀ r σ T ((x - μ) / s) = S₀ * Real.exp x := by
    change S₀ * Real.exp (μ + s * ((x - μ) / s)) = S₀ * Real.exp x
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hs.ne']
    congr 2
    abel
  let t : ℝ≥0 := ⟨T, hT.le⟩
  have assets : BlackScholes.assets S₀ r σ T (fun x ↦ (x - μ) / s) =
      fun _ _ x ↦ S₀ * Real.exp x := by
    funext i u x
    exact terminal x
  calc
    _ = (digitalCall K t).value (gaussianReal μ v) (fun _ _ ↦ Real.exp (-r * T))
          (fun _ _ x ↦ S₀ * Real.exp x) := by
      simpa only [show (t : ℝ) = T from rfl, bsLimitProbMeasure, ProbabilityMeasure.coe_mk, μ, v,
        neg_mul] using
        (digitalCall_value_logReturn hS₀ hK t r ⟨gaussianReal μ v, inferInstance⟩).symm
    _ = _ := by
      simpa only [show (t : ℝ) = T from rfl, assets, neg_mul] using
        (BlackScholes.value_digitalCall (T := t) hbs)

/-- For positive spot, strike, volatility and maturity, the CRR cash-or-nothing call price
converges to `e^{−rT} Φ(d₂)` if every positive-step tree is arbitrage-free.

The hypothesis `hna` holds whenever `|r| √T < σ`: `binomialNoArb_crr` gives `BinomialNoArb` for
every `n > 0` under that bound (it fails for fixed `n` once `|r|` is large enough that `e^{rΔt}`
leaves `[d, u]`, so the bound is a sufficient condition, not a necessary one). -/
theorem binomialPrice_cash_or_nothing_tendsto_bs {r σ T S₀ K : ℝ}
    (hσ : 0 < σ) (hT : 0 < T) (hS₀ : 0 < S₀) (hK : 0 < K)
    (hna : ∀ n, 0 < n → BinomialNoArb (crrUp σ T n) (crrDown σ T n) (crrPerStepRate r T n)) :
    Tendsto (fun n : ℕ ↦ binomialPrice (crrUp σ T n) (crrDown σ T n) (crrPerStepRate r T n)
        ((Set.Ioi K).indicator (fun _ ↦ (1 : ℝ))) n S₀) atTop
      (𝓝 (Real.exp (-(r * T)) * Phi (bsd2 S₀ K r σ T))) := by
  let E := Set.Ioi (Real.log (K / S₀))
  have hp (n : ℕ) : 0 ≤ crrProb r σ T n ∧ crrProb r σ T n ≤ 1 := crrProb_mem_Icc hna n
  let μ (n : ℕ) := crrRowProbMeasure r σ T n (hp n).1 (hp n).2
  have hnull : bsLimitProbMeasure r σ T (frontier E) = 0 := by
    rw [ProbabilityMeasure.null_iff_toMeasure_null]
    change gaussianReal ((r - σ ^ 2 / 2) * T) (σ ^ 2 * T).toNNReal
      (frontier (Set.Ioi (Real.log (K / S₀)))) = 0
    rw [frontier_Ioi]
    have hv : (σ ^ 2 * T).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
    exact gaussianReal_absolutelyContinuous _ hv (by simp)
  have hexercise : Tendsto (fun n ↦ (μ n : Measure ℝ).real E) atTop
      (𝓝 ((bsLimitProbMeasure r σ T : Measure ℝ).real E)) := by
    simpa only [ProbabilityMeasure.measureReal_eq_coe_coeFn, Function.comp_def, μ] using
      (NNReal.continuous_coe.tendsto _).comp
        (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto
          (crr_tendsto_gaussian_inDistribution hσ hT hp) hnull)
  let payoff := (Set.Ioi K).indicator (fun _ ↦ (1 : ℝ))
  have hmeas : Measurable payoff := measurable_const.indicator measurableSet_Ioi
  have hbound (x : ℝ) (_ : 0 < x) : |payoff x| ≤ 1 := by
    by_cases hx : x ∈ Set.Ioi K <;> simp [payoff, hx]
  rw [← discounted_bsLimit_exercise hσ hT hS₀ hK]
  refine (hexercise.const_mul _).congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  change Real.exp (-(r * T)) * (μ n : Measure ℝ).real E =
    binomialPrice (crrUp σ T n) (crrDown σ T n) (crrPerStepRate r T n) payoff n S₀
  have hdiscount : -(crrPerStepRate r T n) * (n : ℝ) = -(r * T) := by
    have hn₀ : (n : ℝ) ≠ 0 := by positivity
    rw [neg_mul, crrPerStepRate, crrStep, mul_assoc, div_mul_cancel₀ _ hn₀]
  let t : ℝ≥0 := ⟨T, hT.le⟩
  have hvalue := digitalCall_value_logReturn hS₀ hK t r (μ n)
  rw [show (t : ℝ) = T from rfl] at hvalue
  rw [binomialPrice_eq_integral_convPow (hp n).1 (hp n).2 hmeas hbound n S₀ hS₀,
    hdiscount, ← hvalue, digitalCall, Contract.value_pay, integral_const_mul]
  congr 1

end MathFinLib
