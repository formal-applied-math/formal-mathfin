/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Jumps.JumpDiffusionOptionPrices
public import MathFinLib.Models.BlackScholes.GaussianSmoothing
public import MathFinLib.Models.BlackScholes.Put
public import MathFinLib.Models.BlackScholes.American.Stopping.Brownian.Model
public import MathFinLib.Probability.Brownian.BrownianMartingale

/-!
# Brownian motion with drift is a jump-diffusion without jumps

With jump rate `0` the Poisson count vanishes (`poissonMeasure_zero`), so the jump-diffusion
log-return over `τ` is Gaussian, `N(bτ, σ²τ)` (`jumpDiffusionIncrementLaw_zero`). For a filtered
pre-Brownian motion `B` (`IsFilteredPreBrownian B 𝓕 P`) the log-price `X_t = bt + σB_t` is
therefore a `JumpDiffusionProcess` with rate `0`, for any jump law
(`IsFilteredPreBrownian.jumpDiffusionProcess`). The Brownian motion constructed on path space
(`brownian_filtered`) makes the structure satisfiable without jumps
(`jumpDiffusionProcess_brownian`).

The process-level jump-diffusion results then specialize to the Black–Scholes model driven by a
Brownian motion:

* `IsFilteredPreBrownian.martingale_discounted_iff`: the discounted price `e^{−rt}S₀e^{bt + σB_t}`
  (`S₀ ≠ 0`) is a martingale if and only if `b = r − σ²/2`. The "if" direction is also
  `discountedGBM_isMartingale` (`Pricing/FTAP/ContinuousFTAP.lean`), proved there from the Wald
  martingale; the converse says no other drift gives a martingale.
* `IsFilteredPreBrownian.condExp_call_eq_bsCallFormula` and
`IsFilteredPreBrownian.condExp_put_eq_bsPut`, the
  **Black–Scholes formulas at every date**: at `b = r − σ²/2` and `t < T`, the conditional values
  of the call and the put given `𝓕_t` are the Black–Scholes prices at the current price `S_t` and
  the remaining maturity `T − t`. With no jumps the price functions are the Black–Scholes formulas
  (`jumpDiffusionCallPrice_zero`, `jumpDiffusionPutPrice_zero`).

## Main results

* `jumpDiffusionIncrementLaw_zero`: at jump rate `0` the log-return over `τ` has law
  `N(bτ, σ²τ)`, whatever the jump law.
* `jumpDiffusionCallPrice_zero`, `jumpDiffusionPutPrice_zero`: at rate `0` and drift
  `r − σ²/2`, for `S, K, σ, τ > 0`, the jump-diffusion call and put price functions are the
  Black–Scholes formulas `bsCallFormula K r σ S τ` and `K e^{−rτ} Φ(−d₂) − S Φ(−d₁)`.
* `IsFilteredPreBrownian.jumpDiffusionProcess`: for a filtered pre-Brownian motion `B`, the
  log-price `b t + σ B_t` is a `JumpDiffusionProcess` with rate `0`, for any jump law.
* `JumpDiffusionProcess.isFilteredPreBrownian`: the converse, a jump-diffusion with drift `0`,
  volatility `1` and rate `0` is a filtered pre-Brownian motion.
* `IsFilteredPreBrownian.martingale_discounted_iff`: for `S₀ ≠ 0`, the discounted price
  `e^{−rt} S₀ e^{bt + σB_t}` is a martingale iff `b = r − σ²/2`.
* `IsFilteredPreBrownian.condExp_call_eq_bsCallFormula`,
`IsFilteredPreBrownian.condExp_put_eq_bsPut`:
  at drift `r − σ²/2`, `S₀, K, σ > 0` and `t < T`, the conditional value of the discounted call
  (put) payoff given `𝓕_t` is the Black–Scholes price at the current price `S_t` and remaining
  maturity `T − t`.
* `jumpDiffusionProcess_brownian`: on the path space of the constructed Brownian motion the
  log-price `b t + σ B_t` is a `JumpDiffusionProcess` with rate `0`.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [Cont and Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]
* [Y. F. Saporito, *Stochastic Processes*][Saporito], Ch 9
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], Ch 5

## Tags

Brownian motion with drift, jump-diffusion, zero jump rate, Poisson process, log-price process,
MSC 91G20, MSC 60G51
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- The Poisson law of rate `0` is the point mass at `0`. -/
lemma poissonMeasure_zero : poissonMeasure 0 = Measure.dirac 0 := by
  refine Measure.ext_iff_singleton.2 fun n ↦ ?_
  rw [poissonMeasure_singleton, Measure.dirac_apply]
  rcases n with _ | n
  · rw [Set.indicator_of_mem (Set.mem_singleton 0), Pi.one_apply]
    simp
  · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 (Nat.succ_ne_zero n).symm)]
    simp

/-- **With no jumps the log-return is Gaussian**: at rate `0` the log-return over `τ` has law
`N(bτ, σ²τ)`, whatever the jump law. -/
lemma jumpDiffusionIncrementLaw_zero (b σ : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (τ : ℝ≥0) :
    jumpDiffusionIncrementLaw b σ 0 ν τ
      = gaussianReal (b * τ) (.mk (σ ^ 2) (sq_nonneg _) * τ) := by
  rw [jumpDiffusionIncrementLaw, zero_mul]
  obtain ⟨h, -⟩ := jumpDiffusionHyp_canonical 0 ν
  -- with rate `0` the jump count vanishes almost surely
  have hN : (fun ω : ℝ × ℕ × (ℕ → ℝ) ↦ ω.2.1) =ᵐ[jumpDiffusionMeasure 0 ν] fun _ ↦ 0 := by
    have hlaw := h.N_law
    rw [poissonMeasure_zero] at hlaw
    exact hlaw.ae_eq_of_dirac
  have hX : jumpDiffusionLogReturn b σ τ
      =ᵐ[jumpDiffusionMeasure 0 ν] fun ω ↦ b * τ + σ * Real.sqrt τ * ω.1 :=
    Filter.Eventually.mono hN fun ω (hω : ω.2.1 = 0) ↦ by
      simp only [jumpDiffusionLogReturn, hω, Finset.range_zero, Finset.sum_empty, add_zero]
  rw [Measure.map_congr hX,
    (gaussianReal_const_add (gaussianReal_const_mul h.Z_law (σ * Real.sqrt τ)) (b * τ)).map_eq]
  congr 1
  · ring
  · ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, mul_one]
    rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg τ)]

/-- With no jumps and the risk-neutral drift `r − σ²/2`, the log-return over `τ > 0`, standardized,
is standard normal. -/
lemma hasLaw_std_jumpDiffusionIncrementLaw_zero {r σ : ℝ} (hσ : 0 < σ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {τ : ℝ≥0} (hτ : 0 < τ) :
    HasLaw (fun y ↦ (id y - (r - σ ^ 2 / 2) * τ) / (σ * Real.sqrt τ)) (gaussianReal 0 1)
      (jumpDiffusionIncrementLaw (r - σ ^ 2 / 2) σ 0 ν τ) := by
  have hlaw : HasLaw id (gaussianReal ((r - σ ^ 2 / 2) * τ) (.mk (σ ^ 2) (sq_nonneg _) * τ))
      (jumpDiffusionIncrementLaw (r - σ ^ 2 / 2) σ 0 ν τ) := by
    rw [jumpDiffusionIncrementLaw_zero]
    exact HasLaw.id
  refine hasLaw_sub_div_of_gaussianReal hlaw (mul_pos hσ (Real.sqrt_pos.2 (NNReal.coe_pos.2 hτ))) ?_
  simp only [NNReal.coe_mul, NNReal.coe_mk]
  rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg τ)]

/-- **With no jumps the call price function is the Black–Scholes formula**: at rate `0` and the
drift `r − σ²/2`, `C(S, τ) = C_BS(S, τ)` for `S, K, σ, τ > 0`. The standardized log-return is
standard normal (`hasLaw_std_jumpDiffusionIncrementLaw_zero`), and it drives the Black–Scholes
terminal price. -/
theorem jumpDiffusionCallPrice_zero {S K r σ : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {τ : ℝ≥0} (hτ : 0 < τ) :
    jumpDiffusionCallPrice S K r (r - σ ^ 2 / 2) σ 0 ν τ = bsCallFormula K r σ S τ := by
  rw [jumpDiffusionCallPrice_eq_integral, ← integral_bsCall_payoff_eq_bsCallFormula (r := r)
    ⟨⟨hS, hσ, NNReal.coe_pos.2 hτ,
      hasLaw_std_jumpDiffusionIncrementLaw_zero (r := r) hσ ν hτ⟩, hK⟩]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hw : σ * Real.sqrt τ * ((id y - (r - σ ^ 2 / 2) * τ) / (σ * Real.sqrt τ))
      = y - (r - σ ^ 2 / 2) * τ :=
    mul_div_cancel₀ _ (mul_pos hσ (Real.sqrt_pos.2 (NNReal.coe_pos.2 hτ))).ne'
  change rexp (-r * τ) * max (S * rexp y - K) 0
    = rexp (-r * τ) * max (bsTerminal S r σ τ
      ((id y - (r - σ ^ 2 / 2) * τ) / (σ * Real.sqrt τ)) - K) 0
  rw [bsTerminal, hw, show (r - σ ^ 2 / 2) * (τ : ℝ) + (y - (r - σ ^ 2 / 2) * τ) = y by ring]

/-- **With no jumps the put price function is the Black–Scholes put formula**: at rate `0` and the
drift `r − σ²/2`, `P(S, τ) = Ke^{−rτ}Φ(−d₂) − SΦ(−d₁)` for `S, K, σ, τ > 0`. -/
theorem jumpDiffusionPutPrice_zero {S K r σ : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {τ : ℝ≥0} (hτ : 0 < τ) :
    jumpDiffusionPutPrice S K r (r - σ ^ 2 / 2) σ 0 ν τ
      = K * rexp (-r * τ) * Phi (-(bsd2 S K r σ τ)) - S * Phi (-(bsd1 S K r σ τ)) := by
  rw [jumpDiffusionPutPrice_eq_integral, ← bs_put_formula (r := r)
    ⟨⟨hS, hσ, NNReal.coe_pos.2 hτ,
      hasLaw_std_jumpDiffusionIncrementLaw_zero (r := r) hσ ν hτ⟩, hK⟩]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hw : σ * Real.sqrt τ * ((id y - (r - σ ^ 2 / 2) * τ) / (σ * Real.sqrt τ))
      = y - (r - σ ^ 2 / 2) * τ :=
    mul_div_cancel₀ _ (mul_pos hσ (Real.sqrt_pos.2 (NNReal.coe_pos.2 hτ))).ne'
  change rexp (-r * τ) * max (K - S * rexp y) 0
    = rexp (-r * τ) * max (K - bsTerminal S r σ τ
      ((id y - (r - σ ^ 2 / 2) * τ) / (σ * Real.sqrt τ))) 0
  rw [bsTerminal, hw, show (r - σ ^ 2 / 2) * (τ : ℝ) + (y - (r - σ ^ 2 / 2) * τ) = y by ring]

end MathFinLib

namespace MathFinLib.JumpDiffusionProcess

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X : ℝ≥0 → Ω → ℝ} {ν : Measure ℝ}

/-- **The converse bridge.** A jump-diffusion with no drift, unit diffusion and no jumps is a
filtered pre-Brownian motion: its marginals are `N(0, t)` (`jumpDiffusionIncrementLaw_zero`), its
increments are independent (`JumpDiffusionProcess.hasIndepIncrements`), so it is pre-Brownian
(`HasIndepIncrements.isPreBrownianReal_of_hasLaw`), and it is adapted with increments independent
of the past. With `IsFilteredPreBrownian.jumpDiffusionProcess` the two models are interchanged. -/
theorem isFilteredPreBrownian [IsProbabilityMeasure ν] (h : JumpDiffusionProcess P 𝓕 X 0 1 0 ν) :
    IsFilteredPreBrownian X 𝓕 P where
  toIsPreBrownianReal := h.hasIndepIncrements.isPreBrownianReal_of_hasLaw fun t ↦ by
    have hl : jumpDiffusionIncrementLaw 0 1 0 ν t = gaussianReal 0 t := by
      rw [jumpDiffusionIncrementLaw_zero, zero_mul]
      congr 1
      ext
      simp
    exact hl ▸ h.hasLaw t
  stronglyAdapted := h.adapted
  indep s t hst := h.indep s t hst

end MathFinLib.JumpDiffusionProcess

namespace ProbabilityTheory.IsFilteredPreBrownian

open MeasureTheory MathFinLib Real
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} [hB : IsFilteredPreBrownian B 𝓕 P]

/-- **Brownian motion with drift is a jump-diffusion without jumps.** For a filtered pre-Brownian
motion `B`, the log-price `X_t = bt + σB_t` is a `JumpDiffusionProcess` with rate `0`, for any
jump law: it is adapted, starts at `0`, and its increment `b(t − s) + σ(B_t − B_s)` is
independent of `𝓕_s` with law `N(b(t − s), σ²(t − s))` (`jumpDiffusionIncrementLaw_zero`). -/
theorem jumpDiffusionProcess (b σ : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    JumpDiffusionProcess P 𝓕 (fun t ω ↦ b * t + σ * B t ω) b σ 0 ν where
  adapted t :=
    (((hB.stronglyAdapted t).measurable.const_mul σ).const_add (b * t)).stronglyMeasurable
  zero := hB.eval_zero_ae_eq_zero.mono fun ω hω ↦ by simp [hω]
  -- the increment of `X` is an affine function of the Brownian increment
  indep s t hst := hB.indep_comap_of_eq_comp_increment hst
    (f := fun y ↦ b * ((t : ℝ) - s) + σ * y) (by fun_prop) fun ω ↦ by ring
  law s t hst := by
    rw [jumpDiffusionIncrementLaw_zero]
    have h := gaussianReal_const_add
      (gaussianReal_const_mul (MathFinLib.hasLaw_increment hB.toIsPreBrownianReal hst) σ)
      (b * ((t - s : ℝ≥0) : ℝ))
    rw [mul_zero, zero_add] at h
    refine h.congr (ae_of_all _ fun ω ↦ ?_)
    change (b * (t : ℝ) + σ * B t ω) - (b * s + σ * B s ω)
      = b * ((t - s : ℝ≥0) : ℝ) + σ * (B t ω - B s ω)
    rw [NNReal.coe_sub hst]
    ring

/-- **The risk-neutral drift is the only martingale drift.** For a filtered pre-Brownian motion
`B` and `S₀ ≠ 0`, the discounted price `e^{−rt}S₀e^{bt + σB_t}` is an `𝓕`-martingale if and only
if `b = r − σ²/2`: `JumpDiffusionProcess.martingale_iff` at rate `0`. The "if" direction is also
`discountedGBM_isMartingale` (`Pricing/FTAP/ContinuousFTAP.lean`). -/
theorem martingale_discounted_iff (b σ : ℝ) {S_0 : ℝ} (hS_0 : S_0 ≠ 0) (r : ℝ) :
    Martingale (fun (t : ℝ≥0) ω ↦ rexp (-r * t) * (S_0 * rexp (b * t + σ * B t ω))) 𝓕 P ↔
      b = r - σ ^ 2 / 2 := by
  rw [(hB.jumpDiffusionProcess b σ (gaussianReal 0 1)).martingale_iff
    (integrable_exp_gaussianReal 0 1) hS_0 r, NNReal.coe_zero, zero_mul, sub_zero]

/-- **The Black–Scholes call formula at every date.** For a filtered pre-Brownian motion `B`, the
price `S_t = S₀e^{(r − σ²/2)t + σB_t}` with `S₀, K, σ > 0`, and dates `t < T`, the conditional
value of the call given `𝓕_t` is the Black–Scholes price at the current price and the remaining
maturity: `𝔼[e^{−r(T−t)}(S_T − K)⁺ | 𝓕_t] = C_BS(S_t, T − t)` almost surely
(`JumpDiffusionProcess.condExp_call`, `jumpDiffusionCallPrice_zero`). -/
theorem condExp_call_eq_bsCallFormula {r σ S_0 K : ℝ} (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ)
    {t T : ℝ≥0} (htT : t < T) :
    P[fun ω ↦ rexp (-r * (T - t : ℝ≥0)) * max (S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * B T ω) - K) 0
        | 𝓕 t]
      =ᵐ[P] fun ω ↦ bsCallFormula K r σ (S_0 * rexp ((r - σ ^ 2 / 2) * t + σ * B t ω)) (T - t : ℝ≥0)
        :=
  ((hB.jumpDiffusionProcess (r - σ ^ 2 / 2) σ (gaussianReal 0 1)).condExp_call
    (integrable_exp_gaussianReal 0 1) S_0 K r htT.le).trans <|
      ae_of_all _ fun _ ↦ jumpDiffusionCallPrice_zero (mul_pos hS_0 (Real.exp_pos _)) hK hσ _
        (tsub_pos_of_lt htT)

/-- **The Black–Scholes put formula at every date.** Under the hypotheses of
`condExp_call_eq_bsCallFormula`, the conditional value of the put given `𝓕_t` is
`Ke^{−r(T−t)}Φ(−d₂) − S_tΦ(−d₁)` at the current price `S_t` and the remaining maturity `T − t`
(`JumpDiffusionProcess.condExp_put`, `jumpDiffusionPutPrice_zero`). -/
theorem condExp_put_eq_bsPut {r σ S_0 K : ℝ} (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ)
    {t T : ℝ≥0} (htT : t < T) :
    P[fun ω ↦ rexp (-r * (T - t : ℝ≥0)) * max (K - S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * B T ω)) 0
        | 𝓕 t]
      =ᵐ[P] fun ω ↦ K * rexp (-r * (T - t : ℝ≥0))
          * Phi (-(bsd2 (S_0 * rexp ((r - σ ^ 2 / 2) * t + σ * B t ω)) K r σ (T - t : ℝ≥0)))
        - S_0 * rexp ((r - σ ^ 2 / 2) * t + σ * B t ω)
          * Phi (-(bsd1 (S_0 * rexp ((r - σ ^ 2 / 2) * t + σ * B t ω)) K r σ (T - t : ℝ≥0))) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact ((hB.jumpDiffusionProcess (r - σ ^ 2 / 2) σ (gaussianReal 0 1)).condExp_put
    hS_0.le K r htT.le).trans <|
      ae_of_all _ fun _ ↦ jumpDiffusionPutPrice_zero (mul_pos hS_0 (Real.exp_pos _)) hK hσ _
        (tsub_pos_of_lt htT)

end ProbabilityTheory.IsFilteredPreBrownian

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **A jump-diffusion process without jumps exists.** On the path space of the constructed
Brownian motion (`brownian_filtered`, with its natural filtration and Gaussian measure), the
log-price `bt + σB_t` is a `JumpDiffusionProcess` with rate `0`, for any jump law. -/
theorem jumpDiffusionProcess_brownian (b σ : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    JumpDiffusionProcess gaussianLimit BlackScholes.AmericanPut.Stopping.brownianFiltration
      (fun t ω ↦ b * t + σ * brownian t ω) b σ 0 ν :=
  have := BlackScholes.AmericanPut.Stopping.brownian_filtered
  IsFilteredPreBrownian.jumpDiffusionProcess b σ ν

end MathFinLib
