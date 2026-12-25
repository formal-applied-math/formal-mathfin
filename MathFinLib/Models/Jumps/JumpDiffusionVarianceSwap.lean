/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Models.Jumps.JumpDiffusionMoments
public import MathFinLib.Models.ModelFree.ModelFreeVariance
public import MathFinLib.Models.ModelFree.VarianceSwap
public import MathFinLib.Models.Jumps.JumpDiffusionMerton
public import MathFinLib.Models.Jumps.JumpDiffusionBrownian
public import MathFinLib.Models.Jumps.Market

/-!
# Variance swaps with jumps: the log contract against the variance

In the Black–Scholes model two functionals of the price give the variance swap's fair strike `σ²`:
the log contract of Demeterfi, Derman, Kamal and Zou, `(2/τ)·𝔼[log(F/S_τ) + (S_τ − F)/F]` with the
forward `F = Se^{rτ}` (`varianceSwap_fairStrike`), and the expected realized variance
(`tendsto_expected_bsLogPrice_equipartition_sum`, in `VarianceSwapEquivalence.lean`, which builds
on this module and records that they agree). With jumps they differ by the jump bias
`2Λ𝔼[e^J − 1 − J − J²/2]`, which vanishes without jumps and, for downward jumps, is `≤ 0`, and
`< 0` once `Λ > 0` and `ν{J < 0} ≠ 0`.

At the compensated drift `b = r − σ²/2 − Λ(𝔼[e^J] − 1)`, for a jump law whose moment-generating
function is finite near `0` and at `1`, `S > 0` and `τ > 0`:

* `jumpDiffusion_logContract`: the log contract's expected payoff, scaled as a variance rate, is
  `σ² + 2Λ𝔼[e^J − 1 − J]`. It is `(2/τ)(rτ − 𝔼[Y])` (`integral_logContract_of_integral_exp`) with
  the mean of `JumpDiffusionMoments.lean`; in Black–Scholes `rτ − 𝔼[Y]` is half the variance, and
  with jumps it differs from half the variance by `Λτ𝔼[e^J − 1 − J − J²/2]`;
* `varianceSwap_fairStrike`: its case `Λ = 0`, the Black–Scholes fair strike `σ²`, stated for the
  standard normal driver of the lognormal price;
* `jumpDiffusion_logContract_sub_variance`: the log contract minus the variance of the log-return
  per unit time, `σ² + Λ𝔼[J²]`, is the jump bias;
* `integral_jumpBias_nonpos`, `integral_jumpBias_neg`: the sign of `𝔼[e^J − 1 − J − J²/2]`, the
  bias per unit of `2Λ`, is a fact about the jump law: `≤ 0` for jumps `≤ 0`, as
  `e^x ≤ 1 + x + x²/2` for `x ≤ 0`, and `< 0` if moreover the jumps are negative with positive
  probability and the moment-generating function is finite near `0`, as the inequality is strict
  for `x < 0` (`MathFinLib.exp_le_quadratic_of_nonpos`, `MathFinLib.exp_lt_quadratic_of_neg`);
* `jumpDiffusion_logContract_le_variance`, `jumpDiffusion_logContract_lt_variance`: so for jumps
  `≤ 0` the log contract is at most the variance, and strictly below it if `Λ > 0` and the jumps
  are negative with positive probability;
* `mertonJump_logContract_variance`: with Merton's log-jumps `N(log(1 + k) − δ²/2, δ²)`, the log
  contract is `σ² + 2Λ(k − log(1 + k) + δ²/2)` and the variance per unit time is
  `σ² + Λ((log(1 + k) − δ²/2)² + δ²)`.

On a jump-diffusion process `X` (`JumpDiffusionProcess`, a hypothesis structure that is satisfiable
for every jump rate, `exists_jumpDiffusionProcess`), both functionals are taken under one measure
`P`:

* `integral_sum_comp_increment_equipartition`: for any process whose increments have laws that
  depend only on their length, `𝔼[∑ f(ΔX)]` along `n + 1` equal steps is `n + 1` times the mean of
  `f` under the law of one step;
* `JumpDiffusionProcess.integral_sum_sq_increment_equipartition`,
  `JumpDiffusionProcess.tendsto_integral_sum_sq_increment_equipartition`: so the expected realized
  variance is `(σ² + Λ𝔼[J²])T + (b + Λ𝔼[J])²T²/(n + 1)`, which tends to `(σ² + Λ𝔼[J²])T` whatever
  the drift, as in Black–Scholes (`expected_bsLogPrice_equipartition_sum`,
  `tendsto_expected_bsLogPrice_equipartition_sum`);
* `JumpDiffusionProcess.variance_sum_sq_increment_equipartition`,
  `JumpDiffusionProcess.tendsto_variance_sum_sq_increment_equipartition`: the increments are
  independent with one law, so the variance of the realized variance is `n + 1` times the variance
  of the square of one step (`variance_sq_jumpDiffusionIncrementLaw`), and it tends to `Λ𝔼[J⁴]T`:
  the realized variance does not concentrate when `Λ > 0` and `𝔼[J⁴] > 0`;
* `JumpDiffusionProcess.integral_logContract_of_martingale`: if the discounted price
  `e^{−rt}Se^{X_t}` is a `P`-martingale, the log contract on `S_T = Se^{X_T}` has expected payoff
  `σ² + 2Λ𝔼[e^J − 1 − J]` under `P` (the martingale forces the compensated drift,
  `JumpDiffusionProcess.martingale_iff`, and `X_T` has the log-return law,
  `JumpDiffusionProcess.hasLaw`);
* `JumpDiffusionProcess.logContract_sub_realizedVariance_of_martingale`: then at every sampling
  frequency the log contract minus the expected realized variance per unit time is
  `2Λ𝔼[e^J − 1 − J − J²/2] − (b + Λ𝔼[J])²T/(n + 1)`, the jump bias less a discrete-sampling term;
* `JumpDiffusionProcess.tendsto_logContract_sub_realizedVariance_of_martingale`: so the difference
  tends to the jump bias;
* `JumpDiffusionProcess.logContract_le_realizedVariance_of_martingale` and
  `JumpDiffusionProcess.logContract_lt_realizedVariance_of_martingale`: for jumps `≤ 0` the log
  contract is at most the expected realized variance per unit time at every sampling frequency,
  strictly if `Λ > 0` and the jumps are negative with positive probability;
* `IsFilteredPreBrownian.logContract_realizedVariance`: without jumps, for Brownian motion with
  the risk-neutral drift, the log contract is `σ²` and the difference is `−(r − σ²/2)²T/(n + 1)`.

The expectations are under a measure `P` that makes the discounted price a martingale and keeps
the characteristics `σ`, `Λ` and `ν` of `X`. A change of measure that moves `Λ` or `ν`, such as the
Esscher transform, is not covered.

## Main results

* `varianceSwap_fairStrike`: in Black–Scholes the log contract on the forward `F = S₀e^{rT}`,
  scaled as a variance rate `2/T`, has expected payoff `σ²`.
* `jumpDiffusion_logContract`: at the compensated drift, for `𝔼[e^J] < ∞` and exponential moments
  near `0`, the scaled log-contract payoff is `σ² + 2Λ𝔼[e^J − 1 − J]`.
* `jumpDiffusion_logContract_sub_variance`: the log contract minus `Var[Y]/τ = σ² + Λ𝔼[J²]` is
  the jump bias `2Λ𝔼[e^J − 1 − J − J²/2]`.
* `jumpDiffusion_logContract_le_variance`, `jumpDiffusion_logContract_lt_variance`: with downward
  jumps (`J ≤ 0` a.e.) the log contract is at most the variance, and strictly below it when
  `Λ > 0` and `ν{J < 0} ≠ 0`.
* `mertonJump_logContract_variance`: Merton's log-jumps give the log contract
  `σ² + 2Λ(k − log(1 + k) + δ²/2)` and the variance `σ² + Λ((log(1 + k) − δ²/2)² + δ²)`.
* `tendsto_integral_sum_sq_increment_equipartition`: the expected realized variance of a
  jump-diffusion along equipartitions of `[0, T]` tends to `(σ² + Λ𝔼[J²])T`.
* `logContract_sub_realizedVariance_of_martingale`: for a discounted-martingale price process, the
  log contract minus the expected realized variance per unit time is the jump bias less a
  nonnegative discrete-sampling term;
  `tendsto_logContract_sub_realizedVariance_of_martingale` has limit the jump bias.
* `logContract_le_realizedVariance_of_martingale`, `logContract_lt_realizedVariance_of_martingale`:
  with downward (crash) jumps the log contract is below (strictly below) the sampled variance at
  every sampling frequency.
* `logContract_realizedVariance`: for a pre-Brownian motion, the Black–Scholes log contract has
  expected payoff `σ²` and differs from the sampled variance only by the discrete-sampling term
  `−(r − σ²/2)²T/(n + 1)`.

In the market the strip of options quotes the log contract:

* `JumpDiffusion.varianceSwap_strip`: under the Merton pricing measure of the one-date market the
  model-free implied variance is `σ² + 2Λ𝔼[e^J − 1 − J]`;
* `JumpDiffusion.varianceSwap_strip_sub_variance`: it exceeds the variance rate
  `σ² + Λ𝔼[J²]` by the jump bias;
* `JumpDiffusionProcess.tendsto_strip_sub_realizedVariance`: and it exceeds the expected realized
  variance by the jump bias in the fine-sampling limit.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [Broadie and Jain, *The effect of jumps and discrete sampling on volatility and variance
  swaps*][BroadieJain2008]
* [Carr and Wu, *Variance risk premiums*][CarrWu2009]
* [Cont and Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]
* [Demeterfi et al., *More than you ever wanted to know about volatility
  swaps*][DemeterfiDermanKamalZou1999]
* [R. C. Merton, *Option pricing when underlying stock returns are discontinuous*][Merton1976]

## Tags

variance swap, log contract, fair strike, realized variance, Demeterfi–Derman–Kamal–Zou, jump risk,
MSC 91G20, JEL G13
-/
@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped NNReal Topology

namespace MathFinLib

/-- `eˣ < 1 + x + x²/2` for `x < 0`, the strict reverse of Mathlib's
`Real.quadratic_le_exp_of_nonneg`: `eˣ − (1 + x + x²/2)` is strictly increasing on `(−∞, 0]`, its
derivative `eˣ − (1 + x)` being positive off `0` (`Real.add_one_lt_exp`), and it vanishes at `0`. -/
theorem exp_lt_quadratic_of_neg {x : ℝ} (hx : x < 0) : rexp x < 1 + x + x ^ 2 / 2 := by
  have hsq (y : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) y y := by
    simpa using (hasDerivAt_pow 2 y).div_const 2
  have hd (y : ℝ) : HasDerivAt (fun y ↦ rexp y - (1 + y + y ^ 2 / 2)) (rexp y - (1 + y)) y :=
    (Real.hasDerivAt_exp y).fun_sub (((hasDerivAt_id' y).const_add 1).fun_add (hsq y))
  have hmono : StrictMonoOn (fun y ↦ rexp y - (1 + y + y ^ 2 / 2)) (Iic 0) :=
    strictMonoOn_of_deriv_pos (convex_Iic 0) (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
      fun y hy ↦ by
        rw [interior_Iic] at hy
        rw [(hd y).deriv]
        linarith [Real.add_one_lt_exp (mem_Iio.1 hy).ne]
  simpa using hmono (mem_Iic.2 hx.le) (mem_Iic.2 le_rfl) hx

/-- `eˣ ≤ 1 + x + x²/2` for `x ≤ 0`, the reverse of Mathlib's `Real.quadratic_le_exp_of_nonneg`
(`MathFinLib.exp_lt_quadratic_of_neg`, with equality at `0`). -/
theorem exp_le_quadratic_of_nonpos {x : ℝ} (hx : x ≤ 0) : rexp x ≤ 1 + x + x ^ 2 / 2 := by
  rcases hx.lt_or_eq with hx | rfl
  · exact (MathFinLib.exp_lt_quadratic_of_neg hx).le
  · simp

/-- With jumps `≤ 0` almost surely, `e^J ≤ 1`, so the jump law has a finite exponential moment. -/
lemma integrable_exp_of_ae_nonpos {ν : Measure ℝ} [IsFiniteMeasure ν] (hJ : ∀ᵐ x ∂ν, x ≤ 0) :
    Integrable rexp ν :=
  .of_bound measurable_exp.aestronglyMeasurable 1 (hJ.mono fun x hx ↦ by
    rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x), Real.exp_le_one_iff])

/-- **The jump-bias integral is `≤ 0` for downward jumps**: if `J ≤ 0` almost surely,
`𝔼[e^J − 1 − J − J²/2] ≤ 0`, since `e^x ≤ 1 + x + x²/2` for `x ≤ 0`
(`MathFinLib.exp_le_quadratic_of_nonpos`). -/
lemma integral_jumpBias_nonpos {ν : Measure ℝ} (hJ : ∀ᵐ x ∂ν, x ≤ 0) :
    ∫ x, (rexp x - 1 - x - x ^ 2 / 2) ∂ν ≤ 0 := by
  have hle : ∀ᵐ x ∂ν, rexp x - 1 - x - x ^ 2 / 2 ≤ 0 :=
    hJ.mono fun x hx ↦ by linarith [MathFinLib.exp_le_quadratic_of_nonpos hx]
  exact integral_nonpos_of_ae hle

/-- **The jump-bias integral is `< 0` for crash jumps**: if `J ≤ 0` almost surely and moreover
the jumps are negative with positive probability, for a jump law with exponential moments near `0`
(so that `J` and `J²` are integrable), `𝔼[e^J − 1 − J − J²/2] < 0`: the integrand is `< 0` where
`J < 0` (`MathFinLib.exp_lt_quadratic_of_neg`). -/
lemma integral_jumpBias_neg {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : 0 ∈ interior (integrableExpSet id ν)) (hJ : ∀ᵐ x ∂ν, x ≤ 0) (hJ' : ν {x | x < 0} ≠ 0) :
    ∫ x, (rexp x - 1 - x - x ^ 2 / 2) ∂ν < 0 := by
  have hJ1 : Integrable (fun x ↦ x) ν := integrable_of_mem_interior_integrableExpSet hν
  have hJ2 : Integrable (fun x ↦ x ^ 2) ν := integrable_pow_of_mem_interior_integrableExpSet hν 2
  have hg : Integrable (fun x ↦ -(rexp x - 1 - x - x ^ 2 / 2)) ν :=
    ((((integrable_exp_of_ae_nonpos hJ).sub (integrable_const 1)).sub hJ1).sub
      (hJ2.div_const 2)).neg
  have hle : ∀ᵐ x ∂ν, 0 ≤ -(rexp x - 1 - x - x ^ 2 / 2) :=
    hJ.mono fun x hx ↦ by linarith [MathFinLib.exp_le_quadratic_of_nonpos hx]
  -- the negated integrand is positive where the jumps are negative
  have hpos : 0 < ∫ x, -(rexp x - 1 - x - x ^ 2 / 2) ∂ν := by
    refine (integral_pos_iff_support_of_nonneg_ae hle hg).2 (pos_iff_ne_zero.2 fun h0 ↦
      hJ' (measure_mono_null (fun x (hx : x < 0) ↦ ?_) h0))
    exact Function.mem_support.2 (ne_of_gt (by linarith [MathFinLib.exp_lt_quadratic_of_neg hx]))
  rwa [integral_neg, neg_pos] at hpos

/-! ### The log contract -/

/-- **The log contract with jumps.** At the compensated drift `b = r − σ²/2 − Λ(𝔼[e^J] − 1)`, for a
jump law with `𝔼[e^J] < ∞` and exponential moments near `0`, `S > 0` and `τ > 0`, the
Demeterfi–Derman–Kamal–Zou log contract on the forward `F = Se^{rτ}` has, scaled as a variance
rate, the expected payoff `(2/τ)·𝔼[log(F/S_τ) + (S_τ − F)/F] = σ² + 2Λ𝔼[e^J − 1 − J]`. The forward
is the mean of `S_τ` (`integral_exp_jumpDiffusionIncrementLaw_of_compensated`), so its expected
payoff is `(2/τ)(rτ − 𝔼[Y])` (`integral_logContract_of_integral_exp`), and `𝔼[Y] = (b + Λ𝔼[J])τ`
(`integral_id_jumpDiffusionIncrementLaw`). Without jumps it is `σ²`, the Black–Scholes value
(`varianceSwap_fairStrike`, its `Λ = 0` case). -/
theorem jumpDiffusion_logContract {S r b σ : ℝ} (hS : 0 < S) {Λ : ℝ≥0} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : 0 ∈ interior (integrableExpSet id ν))
    (hν1 : Integrable rexp ν) (hb : b = r - σ ^ 2 / 2 - Λ * (∫ x, rexp x ∂ν - 1)) {τ : ℝ≥0}
    (hτ : 0 < τ) :
    2 / τ * ∫ y, (Real.log (S * rexp (r * τ) / (S * rexp y))
        + (S * rexp y - S * rexp (r * τ)) / (S * rexp (r * τ)))
      ∂(jumpDiffusionIncrementLaw b σ Λ ν τ)
      = σ ^ 2 + 2 * Λ * ∫ x, (rexp x - 1 - x) ∂ν := by
  have hJ : Integrable (fun x ↦ x) ν := integrable_of_mem_interior_integrableExpSet hν
  have hE1 : Integrable (fun x ↦ rexp x - 1) ν := hν1.sub (integrable_const 1)
  rw [integral_logContract_of_integral_exp hS r τ (integrable_of_mem_interior_integrableExpSet
      (zero_mem_interior_integrableExpSet_jumpDiffusionIncrementLaw b σ Λ hν τ))
      (integral_exp_jumpDiffusionIncrementLaw_of_compensated hν1 hb τ),
    integral_id_jumpDiffusionIncrementLaw b σ Λ hν τ, hb, integral_sub hE1 hJ,
    integral_sub hν1 (integrable_const 1), integral_const, probReal_univ, one_smul,
    div_mul_eq_mul_div, div_eq_iff (NNReal.coe_ne_zero.2 hτ.ne')]
  ring

/-- **Variance swap fair strike** (Demeterfi–Derman–Kamal): in Black–Scholes the log contract's
expected payoff, scaled as a variance rate, is the squared volatility,
`(2/T)·𝔼[log(F/S_T) + (S_T − F)/F] = σ²` with `F = S_0e^{rT}` and `S_T` driven by a standard
normal. It is the case `Λ = 0` of `jumpDiffusion_logContract`: without jumps the log-return has the
Gaussian law `N((r − σ²/2)T, σ²T)` (`jumpDiffusionIncrementLaw_zero`), which is the image of the
standard normal under `z ↦ (r − σ²/2)T + σ√T·z`, and the jump bias `2Λ𝔼[e^J − 1 − J]` vanishes. -/
theorem varianceSwap_fairStrike {S_0 : ℝ} (hS : 0 < S_0) (r σ T : ℝ) (hT : 0 < T) :
    (2 / T) * ∫ z, (Real.log ((S_0 * Real.exp (r * T)) /
              (S_0 * Real.exp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * z)))
         + (S_0 * Real.exp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * z)
              - S_0 * Real.exp (r * T)) / (S_0 * Real.exp (r * T))) ∂(gaussianReal 0 1)
      = σ ^ 2 := by
  have hν : 0 ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
    rw [integrableExpSet_id_gaussianReal, interior_univ]
    exact Set.mem_univ 0
  have hτ : 0 < T.toNNReal := Real.toNNReal_pos.2 hT
  have h := jumpDiffusion_logContract (b := r - σ ^ 2 / 2) (r := r) (σ := σ) (Λ := 0) hS hν
    (integrable_exp_gaussianReal 0 1) (by simp) hτ
  have hlaw : HasLaw (fun z ↦ (r - σ ^ 2 / 2) * (T.toNNReal : ℝ) + σ * Real.sqrt T.toNNReal * z)
      (gaussianReal ((r - σ ^ 2 / 2) * T.toNNReal) (.mk (σ ^ 2) (sq_nonneg _) * T.toNNReal))
      (gaussianReal 0 1) := by
    have := gaussianReal_const_add (gaussianReal_const_mul (HasLaw.id : HasLaw id (gaussianReal 0 1)
      (gaussianReal 0 1)) (σ * Real.sqrt T.toNNReal)) ((r - σ ^ 2 / 2) * T.toNNReal)
    rw [show σ * Real.sqrt T.toNNReal * 0 + (r - σ ^ 2 / 2) * T.toNNReal
        = (r - σ ^ 2 / 2) * T.toNNReal by ring,
      show (NNReal.mk ((σ * Real.sqrt T.toNNReal) ^ 2) (sq_nonneg _) * 1)
        = .mk (σ ^ 2) (sq_nonneg _) * T.toNNReal from NNReal.eq (by
          simp [mul_pow])] at this
    exact this
  rw [jumpDiffusionIncrementLaw_zero, ← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop),
    Real.coe_toNNReal _ hT.le, NNReal.coe_zero, mul_zero, zero_mul, add_zero] at h
  exact h

/-- **The jump bias of the log contract.** Under the hypotheses of `jumpDiffusion_logContract`,
the log contract minus the variance of the log-return per unit time, `Var[Y]/τ = σ² + Λ𝔼[J²]`
(`variance_id_jumpDiffusionIncrementLaw`), is `2Λ𝔼[e^J − 1 − J − J²/2]`, whose integrand vanishes
to third order at `0`. Without jumps (`Λ = 0`) the two agree. -/
theorem jumpDiffusion_logContract_sub_variance {S r b σ : ℝ} (hS : 0 < S) {Λ : ℝ≥0}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : 0 ∈ interior (integrableExpSet id ν))
    (hν1 : Integrable rexp ν) (hb : b = r - σ ^ 2 / 2 - Λ * (∫ x, rexp x ∂ν - 1)) {τ : ℝ≥0}
    (hτ : 0 < τ) :
    2 / τ * ∫ y, (Real.log (S * rexp (r * τ) / (S * rexp y))
        + (S * rexp y - S * rexp (r * τ)) / (S * rexp (r * τ)))
      ∂(jumpDiffusionIncrementLaw b σ Λ ν τ)
      - Var[id; jumpDiffusionIncrementLaw b σ Λ ν τ] / τ
      = 2 * Λ * ∫ x, (rexp x - 1 - x - x ^ 2 / 2) ∂ν := by
  have hJ : Integrable (fun x ↦ x) ν := integrable_of_mem_interior_integrableExpSet hν
  have hJ2 : Integrable (fun x ↦ x ^ 2) ν := integrable_pow_of_mem_interior_integrableExpSet hν 2
  have hE1 : Integrable (fun x ↦ rexp x - 1 - x) ν := (hν1.sub (integrable_const 1)).sub hJ
  rw [jumpDiffusion_logContract hS hν hν1 hb hτ, variance_id_jumpDiffusionIncrementLaw b σ Λ hν τ,
    mul_div_cancel_right₀ _ (NNReal.coe_ne_zero.2 hτ.ne'), integral_sub hE1 (hJ2.div_const 2),
    integral_div]
  ring

/-- **With downward jumps the log contract is at most the variance.** If the jumps are
nonpositive (`J ≤ 0` `ν`-a.e.; then `𝔼[e^J] ≤ 1` is finite, `integrable_exp_of_ae_nonpos`), at the
compensated drift, for a jump law with exponential moments near `0`, `S > 0` and `τ > 0`, the log
contract is at most the variance of the log-return per unit time: the jump bias
(`jumpDiffusion_logContract_sub_variance`) is `≤ 0` (`integral_jumpBias_nonpos`). -/
theorem jumpDiffusion_logContract_le_variance {S r b σ : ℝ} (hS : 0 < S) {Λ : ℝ≥0}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : 0 ∈ interior (integrableExpSet id ν))
    (hJ : ∀ᵐ x ∂ν, x ≤ 0) (hb : b = r - σ ^ 2 / 2 - Λ * (∫ x, rexp x ∂ν - 1)) {τ : ℝ≥0}
    (hτ : 0 < τ) :
    2 / τ * ∫ y, (Real.log (S * rexp (r * τ) / (S * rexp y))
        + (S * rexp y - S * rexp (r * τ)) / (S * rexp (r * τ)))
      ∂(jumpDiffusionIncrementLaw b σ Λ ν τ)
      ≤ Var[id; jumpDiffusionIncrementLaw b σ Λ ν τ] / τ := by
  rw [← sub_nonpos,
    jumpDiffusion_logContract_sub_variance hS hν (integrable_exp_of_ae_nonpos hJ) hb hτ]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (integral_jumpBias_nonpos hJ)

/-- **With crash jumps the log contract is strictly below the variance.** If moreover `Λ > 0` and
the jumps are negative with positive probability (`ν {J < 0} ≠ 0`), the inequality of
`jumpDiffusion_logContract_le_variance` is strict: the jump bias is negative
(`integral_jumpBias_neg`). -/
theorem jumpDiffusion_logContract_lt_variance {S r b σ : ℝ} (hS : 0 < S) {Λ : ℝ≥0} (hΛ : 0 < Λ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : 0 ∈ interior (integrableExpSet id ν))
    (hJ : ∀ᵐ x ∂ν, x ≤ 0) (hJ' : ν {x | x < 0} ≠ 0)
    (hb : b = r - σ ^ 2 / 2 - Λ * (∫ x, rexp x ∂ν - 1)) {τ : ℝ≥0} (hτ : 0 < τ) :
    2 / τ * ∫ y, (Real.log (S * rexp (r * τ) / (S * rexp y))
        + (S * rexp y - S * rexp (r * τ)) / (S * rexp (r * τ)))
      ∂(jumpDiffusionIncrementLaw b σ Λ ν τ)
      < Var[id; jumpDiffusionIncrementLaw b σ Λ ν τ] / τ := by
  rw [← sub_neg,
    jumpDiffusion_logContract_sub_variance hS hν (integrable_exp_of_ae_nonpos hJ) hb hτ]
  exact mul_neg_of_pos_of_neg (mul_pos two_pos (NNReal.coe_pos.2 hΛ))
    (integral_jumpBias_neg hν hJ hJ')

/-- **Merton's model: the log contract against the variance.** With Merton's log-jumps
`N(log(1 + k) − δ²/2, δ²)` (`k > −1`) at the compensated drift `b = r − σ²/2 − Λk`
(`mertonJump_compensated`), `S > 0` and `τ > 0`, the log contract is
`σ² + 2Λ(k − log(1 + k) + δ²/2)` and the variance of the log-return per unit time is
`σ² + Λ((log(1 + k) − δ²/2)² + δ²)`: the jump multipliers have mean `1 + k`
(`integral_exp_mertonJump`), and the log-jumps mean `log(1 + k) − δ²/2` and variance `δ²` (Mathlib's
`integral_id_gaussianReal`, `variance_id_gaussianReal`). The jump bias, their difference, is
`2Λ(k − log(1 + k)) − Λ(log(1 + k) − δ²/2)²`. -/
theorem mertonJump_logContract_variance {S r b σ k δ : ℝ} (hS : 0 < S) (hk : -1 < k) {Λ : ℝ≥0}
    (hb : b = r - σ ^ 2 / 2 - Λ * k) {τ : ℝ≥0} (hτ : 0 < τ) :
    2 / τ * ∫ y, (Real.log (S * rexp (r * τ) / (S * rexp y))
        + (S * rexp y - S * rexp (r * τ)) / (S * rexp (r * τ)))
      ∂(jumpDiffusionIncrementLaw b σ Λ
        (gaussianReal (Real.log (1 + k) - δ ^ 2 / 2) (δ ^ 2).toNNReal) τ)
      = σ ^ 2 + 2 * Λ * (k - Real.log (1 + k) + δ ^ 2 / 2) ∧
    Var[id; jumpDiffusionIncrementLaw b σ Λ
        (gaussianReal (Real.log (1 + k) - δ ^ 2 / 2) (δ ^ 2).toNNReal) τ] / τ
      = σ ^ 2 + Λ * ((Real.log (1 + k) - δ ^ 2 / 2) ^ 2 + δ ^ 2) := by
  have hν : 0 ∈ interior
      (integrableExpSet id (gaussianReal (Real.log (1 + k) - δ ^ 2 / 2) (δ ^ 2).toNNReal)) := by
    rw [integrableExpSet_id_gaussianReal, interior_univ]
    exact mem_univ 0
  have hE : Integrable rexp (gaussianReal (Real.log (1 + k) - δ ^ 2 / 2) (δ ^ 2).toNNReal) :=
    integrable_exp_gaussianReal _ _
  have hE1 : Integrable (fun x ↦ rexp x - 1)
      (gaussianReal (Real.log (1 + k) - δ ^ 2 / 2) (δ ^ 2).toNNReal) :=
    hE.sub (integrable_const 1)
  have hJ : Integrable (fun x ↦ x)
      (gaussianReal (Real.log (1 + k) - δ ^ 2 / 2) (δ ^ 2).toNNReal) :=
    integrable_of_mem_interior_integrableExpSet hν
  -- the second moment of the log-jumps: the variance plus the squared mean
  have h2 : ∫ x, x ^ 2 ∂(gaussianReal (Real.log (1 + k) - δ ^ 2 / 2) (δ ^ 2).toNNReal)
      = (Real.log (1 + k) - δ ^ 2 / 2) ^ 2 + δ ^ 2 := by
    have h := variance_eq_sub (memLp_of_mem_interior_integrableExpSet hν 2)
    rw [variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg δ)] at h
    simp only [Pi.pow_apply, id_eq] at h
    rw [integral_id_gaussianReal] at h
    linarith
  refine ⟨?_, ?_⟩
  · rw [jumpDiffusion_logContract hS hν hE (mertonJump_compensated hk δ hb) hτ,
      integral_sub hE1 hJ, integral_sub hE (integrable_const 1), integral_exp_mertonJump hk δ,
      integral_const, probReal_univ, one_smul, integral_id_gaussianReal]
    ring
  · rw [variance_id_jumpDiffusionIncrementLaw b σ Λ hν τ,
      mul_div_cancel_right₀ _ (NNReal.coe_ne_zero.2 hτ.ne'), h2]

/-! ### The realized variance of the process -/

/-- **The increments along an equipartition have the law of one step.** If each increment
`X_t − X_s` (`s ≤ t`) has a law `μ (t − s)` that depends only on `t − s`, then each of the `n + 1`
equal steps of `[0, T]` has the law `μ (T/(n + 1))`. -/
lemma hasLaw_increment_equipartition {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {μ : ℝ≥0 → Measure ℝ}
    (hX : ∀ s t, s ≤ t → HasLaw (fun ω ↦ X t ω - X s ω) (μ (t - s)) P) (T : ℝ≥0) (n k : ℕ) :
    HasLaw (fun ω ↦ X ((k + 1) * T / (n + 1)) ω - X (k * T / (n + 1)) ω)
      (μ (T / (n + 1))) P := by
  have hstep : ((k + 1) * T / (n + 1) : ℝ≥0) = k * T / (n + 1) + T / (n + 1) := by
    rw [add_mul, one_mul, add_div]
  have hle : (k * T / (n + 1) : ℝ≥0) ≤ (k + 1) * T / (n + 1) := by
    rw [hstep]
    exact le_self_add
  have hlen : ((k + 1) * T / (n + 1) - k * T / (n + 1) : ℝ≥0) = T / (n + 1) := by
    rw [hstep, add_tsub_cancel_left]
  rw [← hlen]
  exact hX _ _ hle

/-- **The expected sum of a function of the increments along an equipartition.** If each increment
`X_t − X_s` (`s ≤ t`) has a law `μ (t − s)` that depends only on `t − s`, then along `n + 1` equal
steps of `[0, T]`, `𝔼[∑ₖ f(X_{(k+1)T/(n+1)} − X_{kT/(n+1)})] = (n + 1)·∫ f dμ(T/(n + 1))`, for any
`f` integrable under every `μ τ` (Mathlib's `HasLaw.integral_comp`). -/
theorem integral_sum_comp_increment_equipartition {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {μ : ℝ≥0 → Measure ℝ}
    (hX : ∀ s t, s ≤ t → HasLaw (fun ω ↦ X t ω - X s ω) (μ (t - s)) P) {f : ℝ → ℝ}
    (hf : ∀ τ, Integrable f (μ τ)) (T : ℝ≥0) (n : ℕ) :
    ∫ ω, ∑ k ∈ Finset.range (n + 1), f (X ((k + 1) * T / (n + 1)) ω - X (k * T / (n + 1)) ω) ∂P
      = (n + 1) * ∫ y, f y ∂(μ (T / (n + 1))) := by
  have hlaw (k : ℕ) := hasLaw_increment_equipartition hX T n k
  have hint (k : ℕ) :
      Integrable (fun ω ↦ f (X ((k + 1) * T / (n + 1)) ω - X (k * T / (n + 1)) ω)) P := by
    refine Integrable.comp_aemeasurable (g := f) ?_ (hlaw k).aemeasurable
    rw [(hlaw k).map_eq]
    exact hf _
  have h_each : ∀ k ∈ Finset.range (n + 1),
      ∫ ω, f (X ((k + 1) * T / (n + 1)) ω - X (k * T / (n + 1)) ω) ∂P
        = ∫ y, f y ∂(μ (T / (n + 1))) :=
    fun k _ ↦ (hlaw k).integral_comp (hf _).aestronglyMeasurable
  rw [integral_finsetSum _ fun k _ ↦ hint k, Finset.sum_congr rfl h_each, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Nat.cast_add_one]

namespace JumpDiffusionProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X : ℝ≥0 → Ω → ℝ} {b σ : ℝ} {Λ : ℝ≥0} {ν : Measure ℝ}

/-- **The expected realized variance of a jump-diffusion along an equipartition**: over `n + 1`
equal steps of `[0, T]`,
`𝔼[∑ₖ (X_{(k+1)T/(n+1)} − X_{kT/(n+1)})²] = (σ² + Λ𝔼[J²])T + (b + Λ𝔼[J])²T²/(n + 1)`, `n + 1` times
the second moment of the log-return over one step (`integral_sum_comp_increment_equipartition`,
`integral_sq_jumpDiffusionIncrementLaw`). The Black–Scholes form is
`expected_bsLogPrice_equipartition_sum`. -/
theorem integral_sum_sq_increment_equipartition (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν)
    [IsProbabilityMeasure ν] (hν : 0 ∈ interior (integrableExpSet id ν)) (T : ℝ≥0) (n : ℕ) :
    ∫ ω, ∑ k ∈ Finset.range (n + 1),
        (X ((k + 1) * T / (n + 1)) ω - X (k * T / (n + 1)) ω) ^ 2 ∂P
      = (σ ^ 2 + Λ * ∫ x, x ^ 2 ∂ν) * T + (b + Λ * ∫ x, x ∂ν) ^ 2 * T ^ 2 / (n + 1) := by
  rw [integral_sum_comp_increment_equipartition (μ := jumpDiffusionIncrementLaw b σ Λ ν) h.law
      (f := fun y ↦ y ^ 2) (fun τ ↦ integrable_pow_of_mem_interior_integrableExpSet
        (zero_mem_interior_integrableExpSet_jumpDiffusionIncrementLaw b σ Λ hν τ) 2) T n,
    integral_sq_jumpDiffusionIncrementLaw b σ Λ hν]
  push_cast
  field_simp

/-- **The expected realized variance of a jump-diffusion tends to `(σ² + Λ𝔼[J²])T`** as the
equipartition of `[0, T]` refines: the drift term `(b + Λ𝔼[J])²T²/(n + 1)` vanishes, so the limit
is the variance of the log-return over `T` (`variance_id_jumpDiffusionIncrementLaw`), whatever the
drift. The Black–Scholes form is `tendsto_expected_bsLogPrice_equipartition_sum`. -/
theorem tendsto_integral_sum_sq_increment_equipartition (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν)
    [IsProbabilityMeasure ν] (hν : 0 ∈ interior (integrableExpSet id ν)) (T : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ∑ k ∈ Finset.range (n + 1),
        (X ((k + 1) * T / (n + 1)) ω - X (k * T / (n + 1)) ω) ^ 2 ∂P)
      atTop (𝓝 ((σ ^ 2 + Λ * ∫ x, x ^ 2 ∂ν) * T)) := by
  simp only [h.integral_sum_sq_increment_equipartition hν T]
  have h0 : Tendsto (fun n : ℕ ↦ (b + Λ * ∫ x, x ∂ν) ^ 2 * (T : ℝ) ^ 2 / ((n : ℝ) + 1)) atTop
      (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((b + Λ * ∫ x, x ∂ν) ^ 2 * (T : ℝ) ^ 2)
  simpa only [add_zero] using h0.const_add ((σ ^ 2 + Λ * ∫ x, x ^ 2 ∂ν) * (T : ℝ))

/-- **The variance of a sum of a function of the increments along an equipartition.** If `X` has
independent increments, each increment `X_t − X_s` (`s ≤ t`) has a law `μ (t − s)`, and `f` is
measurable and square-integrable under the law of one step, then along `n + 1` equal steps of
`[0, T]`, `Var[∑ₖ f(ΔXₖ)] = (n + 1)·Var[f; μ(T/(n + 1))]`: the terms are independent with one law
(Mathlib's `IndepFun.variance_sum`). -/
theorem variance_sum_comp_increment_equipartition {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {μ : ℝ≥0 → Measure ℝ}
    (hX : ∀ s t, s ≤ t → HasLaw (fun ω ↦ X t ω - X s ω) (μ (t - s)) P)
    (hind : HasIndepIncrements X P) {f : ℝ → ℝ} (hf : Measurable f) (T : ℝ≥0) (n : ℕ)
    (hL2 : MemLp f 2 (μ (T / (n + 1)))) :
    Var[fun ω ↦ ∑ k ∈ Finset.range (n + 1),
        f (X ((k + 1) * T / (n + 1)) ω - X (k * T / (n + 1)) ω); P]
      = (n + 1) * Var[f; μ (T / (n + 1))] := by
  obtain ⟨t, htdef⟩ : ∃ t : Fin (n + 2) → ℝ≥0, ∀ i, t i = ((i : ℕ) : ℝ≥0) * T / (n + 1) :=
    ⟨_, fun _ ↦ rfl⟩
  have ht : Monotone t := fun i j hij ↦ by
    have : (i : ℕ) ≤ j := hij
    rw [htdef, htdef]
    gcongr
  have hsucc (i : Fin (n + 1)) : t i.succ = (((i : ℕ) : ℝ≥0) + 1) * T / (n + 1) := by
    rw [htdef]
    simp [Fin.val_succ]
  have hcast (i : Fin (n + 1)) : t i.castSucc = ((i : ℕ) : ℝ≥0) * T / (n + 1) := by
    rw [htdef]
    simp
  have hZ (i : Fin (n + 1)) : (fun ω ↦ X (t i.succ) ω - X (t i.castSucc) ω)
      = fun ω ↦ X ((((i : ℕ) : ℝ≥0) + 1) * T / (n + 1)) ω
          - X (((i : ℕ) : ℝ≥0) * T / (n + 1)) ω := by
    rw [hsucc i, hcast i]
  have hlaw (i : Fin (n + 1)) : HasLaw (fun ω ↦ X (t i.succ) ω - X (t i.castSucc) ω)
      (μ (T / (n + 1))) P := by
    rw [hZ i]
    exact hasLaw_increment_equipartition hX T n i
  have hsum : (fun ω ↦ ∑ k ∈ Finset.range (n + 1),
        f (X ((k + 1) * T / (n + 1)) ω - X (k * T / (n + 1)) ω))
      = ∑ i : Fin (n + 1), fun ω ↦ f (X (t i.succ) ω - X (t i.castSucc) ω) := by
    funext ω
    rw [Finset.sum_range, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (congrArg f (congrFun (hZ i) ω)).symm
  have hv (i : Fin (n + 1)) :
      Var[fun ω ↦ f (X (t i.succ) ω - X (t i.castSucc) ω); P] = Var[f; μ (T / (n + 1))] := by
    rw [← (hlaw i).map_eq, variance_map hf.aemeasurable (hlaw i).aemeasurable]
    rfl
  have hmem (i : Fin (n + 1)) :
      MemLp (fun ω ↦ f (X (t i.succ) ω - X (t i.castSucc) ω)) 2 P := (hlaw i).memLp_comp hL2
  have hpair (i j : Fin (n + 1)) (hij : i ≠ j) :
      IndepFun (fun ω ↦ f (X (t i.succ) ω - X (t i.castSucc) ω))
        (fun ω ↦ f (X (t j.succ) ω - X (t j.castSucc) ω)) P :=
    ((hind (n + 1) t ht).indepFun hij).comp hf hf
  rw [hsum, IndepFun.variance_sum (fun i _ ↦ hmem i) fun i _ j _ hij ↦ hpair i j hij,
    Finset.sum_congr rfl fun i _ ↦ hv i]
  simp

/-- **The variance of the realized variance along an equipartition**: over `n + 1` equal steps of
`[0, T]`, the increments of a jump-diffusion are independent with one law, so the variance of
`∑ₖ (X_{(k+1)T/(n+1)} − X_{kT/(n+1)})²` is `n + 1` times the variance of the square of the
log-return over one step (`variance_sq_jumpDiffusionIncrementLaw`, the sum of the variances of
independent terms, `variance_sum_comp_increment_equipartition`). -/
theorem variance_sum_sq_increment_equipartition (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν)
    [IsProbabilityMeasure ν] (hν : 0 ∈ interior (integrableExpSet id ν)) (T : ℝ≥0) (n : ℕ) :
    Var[fun ω ↦ ∑ k ∈ Finset.range (n + 1),
        (X ((k + 1) * T / (n + 1)) ω - X (k * T / (n + 1)) ω) ^ 2; P]
      = (n + 1) * Var[fun y ↦ y ^ 2; jumpDiffusionIncrementLaw b σ Λ ν (T / (n + 1))] := by
  have := h.isProbabilityMeasure
  exact variance_sum_comp_increment_equipartition (f := fun y : ℝ ↦ y ^ 2)
    (μ := jumpDiffusionIncrementLaw b σ Λ ν) h.law
    h.hasIndepIncrements (by fun_prop) T n (memLp_two_sq_jumpDiffusionIncrementLaw b σ Λ hν _)

/-- **The realized variance does not concentrate at the jump-diffusion rate**: along the
equipartition of `[0, T]`, `Var[∑ₖ (X_{(k+1)T/(n+1)} − X_{kT/(n+1)})²] → Λ𝔼[J⁴]T`. It is
`Λ𝔼[J⁴]T + O(1/n)`: the Gaussian part's contribution vanishes (`Var[RV_n] → 0` for Brownian motion),
and the fourth cumulant of the compound-Poisson part stays, so for `Λ > 0` and a nonzero jump law
the realized variance does not converge to a constant. Moments from the cumulants,
`variance_sq_jumpDiffusionIncrementLaw`. -/
theorem tendsto_variance_sum_sq_increment_equipartition
    (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν) [IsProbabilityMeasure ν]
    (hν : 0 ∈ interior (integrableExpSet id ν)) (T : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ Var[fun ω ↦ ∑ k ∈ Finset.range (n + 1),
        (X ((k + 1) * T / (n + 1)) ω - X (k * T / (n + 1)) ω) ^ 2; P])
      atTop (𝓝 (Λ * (∫ x, x ^ 4 ∂ν) * T)) := by
  set A : ℝ := (4 * (b + Λ * ∫ x, x ∂ν) * (Λ * ∫ x, x ^ 3 ∂ν)
    + 2 * (σ ^ 2 + Λ * ∫ x, x ^ 2 ∂ν) ^ 2) * T ^ 2
  set B : ℝ := 4 * (b + Λ * ∫ x, x ∂ν) ^ 2 * (σ ^ 2 + Λ * ∫ x, x ^ 2 ∂ν) * T ^ 3
  have key (n : ℕ) : Var[fun ω ↦ ∑ k ∈ Finset.range (n + 1),
        (X ((k + 1) * T / (n + 1)) ω - X (k * T / (n + 1)) ω) ^ 2; P]
      = Λ * (∫ x, x ^ 4 ∂ν) * T + A * (1 / ((n : ℝ) + 1)) + B * (1 / ((n : ℝ) + 1)) ^ 2 := by
    rw [h.variance_sum_sq_increment_equipartition hν,
      variance_sq_jumpDiffusionIncrementLaw b σ Λ hν]
    push_cast
    field_simp
    ring
  simp only [key]
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa using ((tendsto_const_nhds (x := Λ * (∫ x, x ^ 4 ∂ν) * T)).add (h0.const_mul A)).add
    ((h0.pow 2).const_mul B)

/-! ### The log contract on the process -/

/-- **The log contract on the process.** If the discounted price `e^{−rt}Se^{X_t}` is a
`P`-martingale, with `S > 0`, `T > 0` and a jump law whose moment-generating function is finite near
`0` and at `1`, the log contract on `S_T = Se^{X_T}` with the forward `F = Se^{rT}` has, under `P`,
the expected payoff `(2/T)·𝔼_P[log(F/S_T) + (S_T − F)/F] = σ² + 2Λ𝔼[e^J − 1 − J]`: the martingale
property forces the compensated drift (`martingale_iff`), `X_T` has the log-return law over `T`
(`hasLaw`), and the law gives `jumpDiffusion_logContract`. -/
theorem integral_logContract_of_martingale (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν)
    [IsProbabilityMeasure ν] (hν : 0 ∈ interior (integrableExpSet id ν))
    (hν1 : Integrable rexp ν) {S r : ℝ} (hS : 0 < S)
    (hM : Martingale (fun (t : ℝ≥0) ω ↦ rexp (-r * t) * (S * rexp (X t ω))) 𝓕 P) {T : ℝ≥0}
    (hT : 0 < T) :
    2 / T * ∫ ω, (Real.log (S * rexp (r * T) / (S * rexp (X T ω)))
        + (S * rexp (X T ω) - S * rexp (r * T)) / (S * rexp (r * T))) ∂P
      = σ ^ 2 + 2 * Λ * ∫ x, (rexp x - 1 - x) ∂ν := by
  rw [← jumpDiffusion_logContract hS hν hν1 ((h.martingale_iff hν1 hS.ne' r).1 hM) hT]
  congr 1
  exact (h.hasLaw T).integral_comp (f := fun y ↦ Real.log (S * rexp (r * T) / (S * rexp y))
    + (S * rexp y - S * rexp (r * T)) / (S * rexp (r * T))) (Measurable.aestronglyMeasurable
      (by fun_prop))

/-- **The log contract against the discretely sampled variance swap.** Under the hypotheses of
`integral_logContract_of_martingale`, along `n + 1` equal steps of `[0, T]` the log contract minus
the expected realized variance of `X` per unit time is
`2Λ𝔼[e^J − 1 − J − J²/2] − (b + Λ𝔼[J])²T/(n + 1)`: the jump bias, less a discrete-sampling term
that is `≥ 0` (from `integral_sum_sq_increment_equipartition`) and vanishes as `n → ∞`
(`tendsto_logContract_sub_realizedVariance_of_martingale`). The drift `b` is the compensated
drift, which the martingale property forces. -/
theorem logContract_sub_realizedVariance_of_martingale (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν)
    [IsProbabilityMeasure ν] (hν : 0 ∈ interior (integrableExpSet id ν))
    (hν1 : Integrable rexp ν) {S r : ℝ} (hS : 0 < S)
    (hM : Martingale (fun (t : ℝ≥0) ω ↦ rexp (-r * t) * (S * rexp (X t ω))) 𝓕 P) {T : ℝ≥0}
    (hT : 0 < T) (n : ℕ) :
    2 / T * ∫ ω, (Real.log (S * rexp (r * T) / (S * rexp (X T ω)))
        + (S * rexp (X T ω) - S * rexp (r * T)) / (S * rexp (r * T))) ∂P
      - (∫ ω, ∑ k ∈ Finset.range (n + 1),
          (X ((k + 1) * T / (n + 1)) ω - X (k * T / (n + 1)) ω) ^ 2 ∂P) / T
      = 2 * Λ * ∫ x, (rexp x - 1 - x - x ^ 2 / 2) ∂ν - (b + Λ * ∫ x, x ∂ν) ^ 2 * T / (n + 1) := by
  have hJ : Integrable (fun x ↦ x) ν := integrable_of_mem_interior_integrableExpSet hν
  have hJ2 : Integrable (fun x ↦ x ^ 2) ν := integrable_pow_of_mem_interior_integrableExpSet hν 2
  have hE1 : Integrable (fun x ↦ rexp x - 1 - x) ν := (hν1.sub (integrable_const 1)).sub hJ
  have hT' : (T : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hT.ne'
  rw [h.integral_logContract_of_martingale hν hν1 hS hM hT,
    h.integral_sum_sq_increment_equipartition hν T n, integral_sub hE1 (hJ2.div_const 2),
    integral_div]
  field_simp
  ring

/-- **With jumps the log contract misses the variance swap by the jump bias.** Under the
hypotheses of `integral_logContract_of_martingale`, the log contract minus the expected realized
variance of `X` per unit time along equipartitions of `[0, T]` tends to the jump bias
`2Λ𝔼[e^J − 1 − J − J²/2]`: the discrete-sampling term of
`logContract_sub_realizedVariance_of_martingale` vanishes. In Black–Scholes the limit is `0`
(`varianceSwap_log_eq_QV_limit_value`, `IsFilteredPreBrownian.logContract_realizedVariance`). -/
theorem tendsto_logContract_sub_realizedVariance_of_martingale
    (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν) [IsProbabilityMeasure ν]
    (hν : 0 ∈ interior (integrableExpSet id ν)) (hν1 : Integrable rexp ν) {S r : ℝ} (hS : 0 < S)
    (hM : Martingale (fun (t : ℝ≥0) ω ↦ rexp (-r * t) * (S * rexp (X t ω))) 𝓕 P) {T : ℝ≥0}
    (hT : 0 < T) :
    Tendsto (fun n : ℕ ↦
        2 / T * ∫ ω, (Real.log (S * rexp (r * T) / (S * rexp (X T ω)))
            + (S * rexp (X T ω) - S * rexp (r * T)) / (S * rexp (r * T))) ∂P
        - (∫ ω, ∑ k ∈ Finset.range (n + 1),
            (X ((k + 1) * T / (n + 1)) ω - X (k * T / (n + 1)) ω) ^ 2 ∂P) / T)
      atTop (𝓝 (2 * Λ * ∫ x, (rexp x - 1 - x - x ^ 2 / 2) ∂ν)) := by
  simp only [h.logContract_sub_realizedVariance_of_martingale hν hν1 hS hM hT]
  have h0 : Tendsto (fun n : ℕ ↦ (b + Λ * ∫ x, x ∂ν) ^ 2 * (T : ℝ) / ((n : ℝ) + 1)) atTop
      (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((b + Λ * ∫ x, x ∂ν) ^ 2 * (T : ℝ))
  simpa only [sub_zero] using h0.const_sub (2 * Λ * ∫ x, (rexp x - 1 - x - x ^ 2 / 2) ∂ν : ℝ)

/-- **With downward jumps the log contract is below the variance swap at every sampling
frequency.** Under the hypotheses of `integral_logContract_of_martingale`, except finiteness of
`𝔼[e^J]`, which follows, if the jumps are `≤ 0` then along `n + 1` equal steps of `[0, T]` the log
contract is at most the expected realized variance of `X` per unit time, for every `n`: the jump
bias is `≤ 0` (`integral_jumpBias_nonpos`) and the discrete-sampling term `≥ 0`
(`logContract_sub_realizedVariance_of_martingale`). -/
theorem logContract_le_realizedVariance_of_martingale (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν)
    [IsProbabilityMeasure ν] (hν : 0 ∈ interior (integrableExpSet id ν)) (hJ : ∀ᵐ x ∂ν, x ≤ 0)
    {S r : ℝ} (hS : 0 < S)
    (hM : Martingale (fun (t : ℝ≥0) ω ↦ rexp (-r * t) * (S * rexp (X t ω))) 𝓕 P) {T : ℝ≥0}
    (hT : 0 < T) (n : ℕ) :
    2 / T * ∫ ω, (Real.log (S * rexp (r * T) / (S * rexp (X T ω)))
        + (S * rexp (X T ω) - S * rexp (r * T)) / (S * rexp (r * T))) ∂P
      ≤ (∫ ω, ∑ k ∈ Finset.range (n + 1),
          (X ((k + 1) * T / (n + 1)) ω - X (k * T / (n + 1)) ω) ^ 2 ∂P) / T := by
  have hdisc : 0 ≤ (b + Λ * ∫ x, x ∂ν) ^ 2 * T / (n + 1) := by positivity
  rw [← sub_nonpos, h.logContract_sub_realizedVariance_of_martingale hν
    (integrable_exp_of_ae_nonpos hJ) hS hM hT n]
  linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2 * Λ)
    (integral_jumpBias_nonpos hJ)]

/-- **With crash jumps the log contract is strictly below the variance swap at every sampling
frequency.** If moreover `Λ > 0` and the jumps are negative with positive probability, the
inequality of `logContract_le_realizedVariance_of_martingale` is strict for every `n`: the jump
bias is `< 0` (`integral_jumpBias_neg`). -/
theorem logContract_lt_realizedVariance_of_martingale (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν)
    [IsProbabilityMeasure ν] (hν : 0 ∈ interior (integrableExpSet id ν)) (hΛ : 0 < Λ)
    (hJ : ∀ᵐ x ∂ν, x ≤ 0) (hJ' : ν {x | x < 0} ≠ 0) {S r : ℝ} (hS : 0 < S)
    (hM : Martingale (fun (t : ℝ≥0) ω ↦ rexp (-r * t) * (S * rexp (X t ω))) 𝓕 P) {T : ℝ≥0}
    (hT : 0 < T) (n : ℕ) :
    2 / T * ∫ ω, (Real.log (S * rexp (r * T) / (S * rexp (X T ω)))
        + (S * rexp (X T ω) - S * rexp (r * T)) / (S * rexp (r * T))) ∂P
      < (∫ ω, ∑ k ∈ Finset.range (n + 1),
          (X ((k + 1) * T / (n + 1)) ω - X (k * T / (n + 1)) ω) ^ 2 ∂P) / T := by
  have hdisc : 0 ≤ (b + Λ * ∫ x, x ∂ν) ^ 2 * T / (n + 1) := by positivity
  rw [← sub_neg, h.logContract_sub_realizedVariance_of_martingale hν
    (integrable_exp_of_ae_nonpos hJ) hS hM hT n]
  linarith [mul_neg_of_pos_of_neg (mul_pos two_pos (NNReal.coe_pos.2 hΛ))
    (integral_jumpBias_neg hν hJ hJ')]

end JumpDiffusionProcess

/-! ### The variance swap in the market: the strip, the realized variance and their difference -/

namespace JumpDiffusion

variable {b c σ r S : ℝ} {Λ : ℝ≥0} {ν : Measure ℝ} [IsProbabilityMeasure ν] {τ : ℝ≥0}

/-- **The strip quotes `σ² + 2Λ𝔼[e^J − 1 − J]`.** In the one-date jump-diffusion market with any
physical drift `b`, `σ ≠ 0`, take the Merton pricing measure (the log-return law with the
compensated drift `c = r − σ²/2 − Λ(𝔼[e^J] − 1)`). The model-free implied variance of the market,
`(2/τ)·e^{rτ}(∫₀^F P(K)/K² dK + ∫_F^∞ C(K)/K² dK)` with `F = Se^{rτ}` and `P`, `C` its put and
call prices, is `σ² + 2Λ𝔼[e^J − 1 − J]`: the strip is the log contract
(`Market.IsPricingMeasure.integral_log_eq_strip_of_numeraire_exp`), whose value is
`jumpDiffusion_logContract`. -/
theorem varianceSwap_strip (hσ : σ ≠ 0) (hν : 0 ∈ interior (integrableExpSet id ν))
    (hν1 : Integrable rexp ν) (hc : c = r - σ ^ 2 / 2 - Λ * (∫ x, rexp x ∂ν - 1)) (hS : 0 < S)
    (hτ : 0 < τ) :
    2 / τ * (rexp (r * τ) *
        ((∫ K in Ioc 0 (S * rexp (r * τ)), (market b σ Λ ν S r τ).price
            (jumpDiffusionIncrementLaw c σ Λ ν τ) (Contracts.europeanPut K τ) / K ^ 2)
          + ∫ K in Ioi (S * rexp (r * τ)), (market b σ Λ ν S r τ).price
            (jumpDiffusionIncrementLaw c σ Λ ν τ) (Contracts.europeanCall K τ) / K ^ 2))
      = σ ^ 2 + 2 * Λ * ∫ x, (rexp x - 1 - x) ∂ν := by
  set M := market b σ Λ ν S r τ with hMdef
  set Q := jumpDiffusionIncrementLaw c σ Λ ν τ with hQdef
  set F := S * rexp (r * τ) with hFdef
  have hF0 : 0 < F := mul_pos hS (exp_pos _)
  have hQ : M.IsPricingMeasure τ Q := isPricingMeasure_merton hσ hν1 hc hτ
  have := hQ.isProb
  have hN : M.IsMoneyMarket r := Market.isMoneyMarket_oneDate ..
  have hA (y : ℝ) : M.asset () τ y = S * rexp y := by
    simp [hMdef, market, Market.oneDate]
  have hpos : ∀ᵐ y ∂Q, 0 < M.asset () τ y :=
    ae_of_all _ fun y ↦ by rw [hA]; exact mul_pos hS (exp_pos y)
  have hSi : Integrable (fun y ↦ S * rexp y) Q :=
    (integrable_exp_jumpDiffusionIncrementLaw c σ Λ hν1 τ).const_mul S
  have hmean : ∫ y, S * rexp y ∂Q = F := by
    rw [integral_const_mul, hQdef,
      integral_exp_jumpDiffusionIncrementLaw_of_compensated hν1 hc τ]
  have hFm : ∫ y, M.asset () τ y ∂Q = F := by simpa only [hA] using hmean
  have hY : Integrable (fun y : ℝ ↦ y) Q := integrable_of_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_jumpDiffusionIncrementLaw c σ Λ hν τ)
  have hlogS (y : ℝ) : Real.log (S * rexp y) = Real.log S + y := by
    rw [Real.log_mul hS.ne' (exp_pos y).ne', Real.log_exp]
  have hlog : Integrable (fun y ↦ Real.log (M.asset () τ y)) Q :=
    ((integrable_const (Real.log S)).add hY).congr
      (ae_of_all _ fun y ↦ by simp [hA, hlogS])
  obtain ⟨hP, hC⟩ := hQ.integrableOn_strip_of_integrable_log hN hpos hFm hlog
  rw [← (hQ.integral_log_eq_strip_of_numeraire_exp hN hpos hFm hP hC).2,
    ← jumpDiffusion_logContract hS hν hν1 hc hτ]
  simp only [hA, ← hFdef, ← hQdef]
  have hl : Integrable (fun y ↦ Real.log (F / (S * rexp y))) Q :=
    ((integrable_const (Real.log F - Real.log S)).sub hY).congr
      (ae_of_all _ fun y ↦ by
        simp only [Pi.sub_apply]
        rw [Real.log_div hF0.ne' (mul_pos hS (exp_pos y)).ne']
        simp only [hFdef, hlogS]
        ring)
  have hf : Integrable (fun y ↦ (S * rexp y - F) / F) Q :=
    (hSi.sub (integrable_const F)).div_const F
  have h0 : ∫ y, (S * rexp y - F) / F ∂Q = 0 := by
    rw [integral_div, integral_sub hSi (integrable_const F), hmean, integral_const,
      probReal_univ, one_smul, sub_self, zero_div]
  rw [integral_add hl hf, h0, add_zero]

/-- **The strip minus the variance rate is the jump bias.** Under the hypotheses of
`varianceSwap_strip`, the market's strip exceeds the variance of the log-return per unit time under
the Merton measure, `σ² + Λ𝔼[J²]`, by `2Λ𝔼[e^J − 1 − J − J²/2]`, which vanishes without jumps
(`Λ = 0`). -/
theorem varianceSwap_strip_sub_variance (hσ : σ ≠ 0) (hν : 0 ∈ interior (integrableExpSet id ν))
    (hν1 : Integrable rexp ν) (hc : c = r - σ ^ 2 / 2 - Λ * (∫ x, rexp x ∂ν - 1)) (hS : 0 < S)
    (hτ : 0 < τ) :
    2 / τ * (rexp (r * τ) *
        ((∫ K in Ioc 0 (S * rexp (r * τ)), (market b σ Λ ν S r τ).price
            (jumpDiffusionIncrementLaw c σ Λ ν τ) (Contracts.europeanPut K τ) / K ^ 2)
          + ∫ K in Ioi (S * rexp (r * τ)), (market b σ Λ ν S r τ).price
            (jumpDiffusionIncrementLaw c σ Λ ν τ) (Contracts.europeanCall K τ) / K ^ 2))
        - Var[id; jumpDiffusionIncrementLaw c σ Λ ν τ] / τ
      = 2 * Λ * ∫ x, (rexp x - 1 - x - x ^ 2 / 2) ∂ν := by
  have hJ : Integrable (fun x ↦ x) ν := integrable_of_mem_interior_integrableExpSet hν
  have hJ2 : Integrable (fun x ↦ x ^ 2) ν := integrable_pow_of_mem_interior_integrableExpSet hν 2
  have hE1 : Integrable (fun x ↦ rexp x - 1 - x) ν := (hν1.sub (integrable_const 1)).sub hJ
  rw [varianceSwap_strip hσ hν hν1 hc hS hτ, variance_id_jumpDiffusionIncrementLaw c σ Λ hν,
    integral_sub hE1 (hJ2.div_const 2), integral_div]
  field_simp [NNReal.coe_ne_zero.2 hτ.ne']
  ring

end JumpDiffusion

namespace JumpDiffusionProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X : ℝ≥0 → Ω → ℝ} {b σ : ℝ} {Λ : ℝ≥0} {ν : Measure ℝ}

/-- **The quoted variance swap against the sampled one.** Let the discounted price
`e^{−rt}Se^{X_t}` be a `P`-martingale with `σ ≠ 0`, so `b` is the compensated drift. The strip of
the one-date market at `T`, priced under the law of `X_T`, minus the expected realized variance per
unit time along `n + 1` equal steps of `[0, T]` tends to the jump bias
`2Λ𝔼[e^J − 1 − J − J²/2]` as the sampling is refined. -/
theorem tendsto_strip_sub_realizedVariance (h : JumpDiffusionProcess P 𝓕 X b σ Λ ν)
    [IsProbabilityMeasure ν] (hσ : σ ≠ 0) (hν : 0 ∈ interior (integrableExpSet id ν))
    (hν1 : Integrable rexp ν) {S r : ℝ} (hS : 0 < S)
    (hM : Martingale (fun (t : ℝ≥0) ω ↦ rexp (-r * t) * (S * rexp (X t ω))) 𝓕 P) {T : ℝ≥0}
    (hT : 0 < T) :
    Tendsto (fun n : ℕ ↦
        2 / T * (rexp (r * T) *
          ((∫ K in Ioc 0 (S * rexp (r * T)), (JumpDiffusion.market b σ Λ ν S r T).price
              (jumpDiffusionIncrementLaw b σ Λ ν T) (Contracts.europeanPut K T) / K ^ 2)
            + ∫ K in Ioi (S * rexp (r * T)), (JumpDiffusion.market b σ Λ ν S r T).price
              (jumpDiffusionIncrementLaw b σ Λ ν T) (Contracts.europeanCall K T) / K ^ 2))
        - (∫ ω, ∑ k ∈ Finset.range (n + 1),
            (X ((k + 1) * T / (n + 1)) ω - X (k * T / (n + 1)) ω) ^ 2 ∂P) / T)
      atTop (𝓝 (2 * Λ * ∫ x, (rexp x - 1 - x - x ^ 2 / 2) ∂ν)) := by
  have hb := (h.martingale_iff hν1 hS.ne' r).1 hM
  rw [JumpDiffusion.varianceSwap_strip hσ hν hν1 hb hS hT,
    ← h.integral_logContract_of_martingale hν hν1 hS hM hT]
  exact h.tendsto_logContract_sub_realizedVariance_of_martingale hν hν1 hS hM hT

end JumpDiffusionProcess

end MathFinLib

namespace ProbabilityTheory.IsFilteredPreBrownian

open MeasureTheory MathFinLib Real
open scoped NNReal

/-- **Black–Scholes: the log contract against the discretely sampled variance swap.** For a
pre-Brownian motion `B` for a filtration `𝓕`, the price `S_t = Se^{(r − σ²/2)t + σB_t}` with
`S > 0` and `T > 0`: the log contract on `S_T`, scaled as a variance rate, has expected payoff
`σ²`, and minus the expected realized variance per unit time along `n + 1` equal steps of `[0, T]`
it is `−(r − σ²/2)²T/(n + 1)`: no jump bias, only the discrete-sampling term, which vanishes as
`n → ∞`. The filtration is explicit, since the statement does not mention it. It is the case
`Λ = 0` of `JumpDiffusionProcess.integral_logContract_of_martingale` and
`JumpDiffusionProcess.logContract_sub_realizedVariance_of_martingale`, through
`IsFilteredPreBrownian.jumpDiffusionProcess`. The expected realized variance it implies,
`σ²T + (r − σ²/2)²T²/(n + 1)`, is the formula that `expected_bsLogPrice_equipartition_sum` proves
separately on `ℝ` time. -/
theorem logContract_realizedVariance {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (𝓕 : Filtration ℝ≥0 mΩ) {B : ℝ≥0 → Ω → ℝ} [hB : IsFilteredPreBrownian B 𝓕 P] {S r σ : ℝ}
    (hS : 0 < S) {T : ℝ≥0} (hT : 0 < T) :
    2 / T * ∫ ω, (Real.log (S * rexp (r * T) / (S * rexp ((r - σ ^ 2 / 2) * T + σ * B T ω)))
        + (S * rexp ((r - σ ^ 2 / 2) * T + σ * B T ω) - S * rexp (r * T)) / (S * rexp (r * T)))
          ∂P = σ ^ 2 ∧
    ∀ n : ℕ, 2 / T * ∫ ω, (Real.log (S * rexp (r * T) / (S * rexp ((r - σ ^ 2 / 2) * T
          + σ * B T ω)))
        + (S * rexp ((r - σ ^ 2 / 2) * T + σ * B T ω) - S * rexp (r * T)) / (S * rexp (r * T)))
          ∂P
      - (∫ ω, ∑ k ∈ Finset.range (n + 1),
          ((r - σ ^ 2 / 2) * ((k + 1) * T / (n + 1) : ℝ≥0) + σ * B ((k + 1) * T / (n + 1)) ω
            - ((r - σ ^ 2 / 2) * (k * T / (n + 1) : ℝ≥0) + σ * B (k * T / (n + 1)) ω)) ^ 2 ∂P)
          / T
      = -((r - σ ^ 2 / 2) ^ 2 * T / (n + 1)) := by
  have h := hB.jumpDiffusionProcess (r - σ ^ 2 / 2) σ (gaussianReal 0 1)
  have hν : 0 ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
    rw [integrableExpSet_id_gaussianReal, interior_univ]
    exact Set.mem_univ 0
  have hM := (h.martingale_iff (integrable_exp_gaussianReal 0 1) hS.ne' r).2
    (by rw [NNReal.coe_zero, zero_mul, sub_zero])
  refine ⟨?_, fun n ↦ ?_⟩
  · have h1 := h.integral_logContract_of_martingale hν (integrable_exp_gaussianReal 0 1) hS hM hT
    simp only [NNReal.coe_zero, mul_zero, zero_mul, add_zero] at h1
    exact h1
  · have h2 := h.logContract_sub_realizedVariance_of_martingale hν (integrable_exp_gaussianReal 0 1)
      hS hM hT n
    simp only [NNReal.coe_zero, mul_zero, zero_mul, add_zero, zero_sub] at h2
    exact h2

end ProbabilityTheory.IsFilteredPreBrownian
