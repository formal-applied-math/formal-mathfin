/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# A stop at a square-root distance from the trend is met at once and at arbitrarily late dates

A stock follows the Black–Scholes model `S_t = S₀ exp((μ − σ²/2) t + σ W_t)` with `S₀, σ > 0`. From
a date `t₀ > 0` on, an investor sells as soon as the price is down to `exp(−c √t)` times its median
path `S₀ exp((μ − σ²/2) t)`. The distance `c √t` grows like the standard deviation `σ √t` of the
log-price: at each single date `t > 0` the price is at or below the stop with the same probability
`Φ(−c/σ)` (`measure_price_le_stop`), about `0.13 %` for `c = 3σ`.

This small probability says little about the path. Whatever `c` and `t₀` are, almost surely the
price is exactly at the stop at some date `t ≥ t₀` (`exists_ge_price_eq_stop`), so without an end
date the stock is sold. The start date `t₀` is needed for the rule to mean anything: almost surely
the price is at the stop at arbitrarily small dates `t > 0` too
(`price_eq_stop_frequently_nhdsGT_zero`), and a stop that is active from the beginning is met at
once. A negative `c` is a profit target above the median path.

A stop that the price leaves behind for good must grow faster. By the law of the iterated logarithm
the distance that separates the two cases is `σ √(2 t log log t)`. The price is below a stop at `c`
times this distance at arbitrarily late dates if `c < 1` (`price_lt_stop_frequently`), and above it
at all dates after some random date if `c > 1` (`stop_lt_price_eventually`).

The parameters `S₀, μ, σ` and the Brownian motion `W` are inputs, and `σ` is constant. The
statements about late dates concern the infinite horizon: they give neither the law of the date of
the sale nor a rate, and they do not treat `c = 1`. The iterated logarithm grows very slowly: with
time counted in days, `√(2 log log t)` is about `2.1` after 7500 days.
-/

@[expose] public section

namespace MathFinLib.Examples.SquareRootStop

open Filter MeasureTheory ProbabilityTheory Real Topology
open MathFinLib
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {S₀ μ σ : ℝ}

/-- **At a single date the stop is reached with the probability `Φ(−c/σ)`**, whatever the date
`t > 0`. -/
theorem measure_price_le_stop (hW : IsBrownianReal W P) (hS : 0 < S₀) (hσ : 0 < σ) (c : ℝ)
    {t : ℝ≥0} (ht : t ≠ 0) :
    P {ω | gbmValue S₀ μ σ t (W t ω) ≤ S₀ * exp ((μ - σ ^ 2 / 2) * t - c * √t)}
      = ENNReal.ofReal (Phi (-c / σ)) := by
  have hst : 0 < √(t : ℝ) := sqrt_pos.2 (mod_cast pos_iff_ne_zero.2 ht)
  have hset (x : ℝ) : gbmValue S₀ μ σ t x ≤ S₀ * exp ((μ - σ ^ 2 / 2) * t - c * √t)
      ↔ x ≤ -c * √t / σ := by
    rw [gbmValue, mul_le_mul_iff_right₀ hS, exp_le_exp, le_div_iff₀ hσ]
    constructor <;> intro h <;> linarith
  simp only [hset]
  rw [(hW.hasLaw_eval t).measure_eq (p := fun x ↦ x ≤ -c * √t / σ) measurableSet_Iic,
    show {x : ℝ | x ≤ -c * √t / σ} = Set.Iic (-c * √t / σ) from rfl,
    gaussianReal_Iic_eq_ofReal_Phi ht, sub_zero, div_right_comm, mul_div_cancel_right₀ _ hst.ne']

/-- The price is at the stop when the Brownian motion is at `−(c/σ) √t`. -/
private theorem gbmValue_eq_stop (hσ : σ ≠ 0) {c x : ℝ} {t : ℝ≥0} (hx : x = -c / σ * √t) :
    gbmValue S₀ μ σ t x = S₀ * exp ((μ - σ ^ 2 / 2) * t - c * √t) := by
  rw [gbmValue, hx]
  congr 2
  field_simp
  ring

/-- **A stop at a square-root distance is met at arbitrarily small dates**, for every width `c`:
almost surely, for all `c` at once, `S_t = S₀ exp((μ − σ²/2) t − c √t)` for arbitrarily small
`t > 0`. -/
theorem price_eq_stop_frequently_nhdsGT_zero (hW : IsBrownianReal W P) (hσ : σ ≠ 0) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, ∃ᶠ t : ℝ≥0 in 𝓝[>] 0,
      gbmValue S₀ μ σ t (W t ω) = S₀ * exp ((μ - σ ^ 2 / 2) * t - c * √t) := by
  filter_upwards [hW.ae_frequently_eq_mul_sqrt_nhdsGT_zero] with ω hω c
  exact (hω (-c / σ)).mono fun t ht ↦ gbmValue_eq_stop hσ ht

/-- **A stop at a square-root distance is met after every start date**: almost surely, for every
width `c` and every date `t₀`, there is a date `t ≥ t₀` with `S_t = S₀ exp((μ − σ²/2) t − c √t)`. -/
theorem exists_ge_price_eq_stop (hW : IsBrownianReal W P) (hσ : σ ≠ 0) :
    ∀ᵐ ω ∂P, ∀ (c : ℝ) (t₀ : ℝ≥0), ∃ t ≥ t₀,
      gbmValue S₀ μ σ t (W t ω) = S₀ * exp ((μ - σ ^ 2 / 2) * t - c * √t) := by
  filter_upwards [hW.ae_frequently_eq_mul_sqrt] with ω hω c
  exact frequently_atTop.1 ((hω (-c / σ)).mono fun t ht ↦ gbmValue_eq_stop hσ ht)

/-- **A stop outside the envelope is left behind for good**: almost surely, for every
`c > 1` and all large `t`, `S_t > S₀ exp((μ − σ²/2) t − c σ √(2 t log log t))`. -/
theorem stop_lt_price_eventually (hW : IsBrownianReal W P) (hS : 0 < S₀) (hσ : 0 < σ) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, 1 < c → ∀ᶠ t : ℝ≥0 in atTop,
      S₀ * exp ((μ - σ ^ 2 / 2) * t - c * (σ * √(2 * t * log (log t))))
        < gbmValue S₀ μ σ t (W t ω) := by
  filter_upwards [hW.neg.ae_eventually_forall_le_lt_sqrt_log_log] with ω hω c hc
  filter_upwards [hω c hc] with t ht
  have h := mul_lt_mul_of_pos_left (ht t le_rfl) hσ
  simp only [Pi.neg_apply] at h
  exact mul_lt_mul_of_pos_left (exp_lt_exp.2 (by linarith)) hS

/-- **The price is below a stop inside the envelope at arbitrarily late dates**: almost surely, for
every `c < 1`, `S_t < S₀ exp((μ − σ²/2) t − c σ √(2 t log log t))` for arbitrarily large `t`. -/
theorem price_lt_stop_frequently (hW : IsBrownianReal W P) (hS : 0 < S₀) (hσ : 0 < σ) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, c < 1 → ∃ᶠ t : ℝ≥0 in atTop,
      gbmValue S₀ μ σ t (W t ω)
        < S₀ * exp ((μ - σ ^ 2 / 2) * t - c * (σ * √(2 * t * log (log t)))) := by
  filter_upwards [hW.neg.ae_frequently_sqrt_log_log_lt] with ω hω c hc
  refine (hω c hc).mono fun t ht ↦ ?_
  have h := mul_lt_mul_of_pos_left ht hσ
  simp only [Pi.neg_apply] at h
  exact mul_lt_mul_of_pos_left (exp_lt_exp.2 (by linarith)) hS

end MathFinLib.Examples.SquareRootStop
