/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# The Poisson probability generating function

Mathlib's `poissonMeasure` (the Poisson distribution over `ℕ`) ships the
normalisation `hasSum_one_poissonMeasure` but no generating function: there
is no lemma computing `E[x^N]` for `N ∼ Poisson(r)`. This file proves it:

  `∫ n, x ^ n ∂(poissonMeasure r) = exp (r · (x − 1))`   for every `x : ℝ`,

together with the underlying `HasSum`/`tsum` forms of the weighted series
`∑ₙ e^{−r} rⁿ/n! · xⁿ = e^{r(x−1)}`. The proof is the exponential series at
`r·x` rescaled by `e^{−r}` — the same `NormedSpace.expSeries_div_hasSum_exp`
route Mathlib itself uses for the normalisation, so the identity holds for
*all* real `x` (absolute convergence everywhere), not just `|x| ≤ 1`.

The pgf is the engine behind compensation ("recombination") identities for
Poisson mixtures: in `Models/Jumps/MertonJumpDiffusion.lean` it is what makes
the jump-compensated conditional spots average back to the true spot
(`E[S₀ e^{−kΛ}(1+k)^N] = S₀`) — Merton's risk-neutral consistency condition.

## Main results

* `PoissonPgf.hasSum_poisson_weights_mul_pow` — the `HasSum` form.
* `PoissonPgf.tsum_poisson_weights_mul_pow` — the `tsum` form.
* `PoissonPgf.integral_pow_poissonMeasure` — the pgf `E[x^N] = e^{r(x−1)}`.
* `PoissonPgf.integrable_pow_poissonMeasure` — `n ↦ xⁿ` is integrable against `Poisson(r)`.
* `PoissonPgf.integrable_natCast_poissonMeasure` — `n ↦ n` is integrable against `Poisson(r)`: the
  mean exists.
* `poissonMeasure_zero` — the Poisson law of rate `0` is the point mass at `0`.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Ch 3

## Tags

probability generating function, Poisson distribution, Poisson mixture, jump compensation,
Merton jump diffusion, MSC 60E10, MSC 60G55
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal Nat

/-- The Poisson law of rate `0` is the point mass at `0`. -/
lemma poissonMeasure_zero : poissonMeasure 0 = Measure.dirac 0 := by
  refine Measure.ext_iff_singleton.2 fun n ↦ ?_
  rw [poissonMeasure_singleton, Measure.dirac_apply]
  rcases n with _ | n
  · rw [Set.indicator_of_mem (Set.mem_singleton 0), Pi.one_apply]
    simp
  · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 (Nat.succ_ne_zero n).symm)]
    simp

namespace PoissonPgf

/-- **Weighted Poisson series** (`HasSum` form): for every `x : ℝ`,
`∑ₙ e^{−r} rⁿ/n! · xⁿ = e^{r(x−1)}` — absolute convergence included, this
being the exponential series at `r·x` rescaled by `e^{−r}`. -/
lemma hasSum_poisson_weights_mul_pow (r : ℝ≥0) (x : ℝ) :
    HasSum (fun n : ℕ ↦ rexp (-(r : ℝ)) * (r : ℝ) ^ n / n ! * x ^ n)
      (rexp ((r : ℝ) * (x - 1))) := by
  convert (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * x)).mul_left
    (rexp (-(r : ℝ))) using 1 <;>
    first
      | (funext n; rw [mul_pow]; ring)
      | (rw [← exp_eq_exp_ℝ, ← Real.exp_add]; congr 1; ring)

/-- **Weighted Poisson series** (`tsum` form). -/
lemma tsum_poisson_weights_mul_pow (r : ℝ≥0) (x : ℝ) :
    ∑' n : ℕ, rexp (-(r : ℝ)) * (r : ℝ) ^ n / n ! * x ^ n
      = rexp ((r : ℝ) * (x - 1)) :=
  (hasSum_poisson_weights_mul_pow r x).tsum_eq

/-- **Poisson probability generating function**: `E[x^N] = e^{r(x−1)}` for
`N ∼ Poisson(r)` and every `x : ℝ`. Stated as an honest expectation against
`poissonMeasure`; no integrability hypothesis is needed since the codomain
is finite-dimensional (`integral_poissonMeasure`). -/
theorem integral_pow_poissonMeasure (r : ℝ≥0) (x : ℝ) :
    ∫ n, x ^ n ∂(poissonMeasure r) = rexp ((r : ℝ) * (x - 1)) := by
  rw [integral_poissonMeasure r (fun n ↦ x ^ n)]
  simp_rw [smul_eq_mul]
  exact tsum_poisson_weights_mul_pow r x

/-- **Poisson probability generating function over `ℂ`**: `E[zᴺ] = e^{r(z−1)}` for `N ∼ Poisson(r)`
and every `z : ℂ`. It evaluates the characteristic function of a compound Poisson sum at
`z = 𝔼[e^{itX}]` (`charFun_compoundPoissonMeasure`). -/
theorem integral_pow_poissonMeasure_complex (r : ℝ≥0) (z : ℂ) :
    ∫ n, z ^ n ∂(poissonMeasure r) = Complex.exp ((r : ℂ) * (z - 1)) := by
  rw [integral_poissonMeasure r (fun n ↦ z ^ n)]
  have h (n : ℕ) : (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n ! : ℝ) • z ^ n
      = (Real.exp (-(r : ℝ)) : ℂ) * (((r : ℂ) * z) ^ n / n !) := by
    rw [Complex.real_smul]
    push_cast
    ring
  simp_rw [h]
  rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * z)).tsum_eq,
    ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `n ↦ xⁿ` is integrable against `Poisson(r)` for every `x : ℝ`: the weighted absolute values
`∑ₙ e^{−r} rⁿ/n! · |x|ⁿ` sum to `e^{r(|x|−1)}`. -/
lemma integrable_pow_poissonMeasure (r : ℝ≥0) (x : ℝ) :
    Integrable (fun n : ℕ ↦ x ^ n) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simp_rw [norm_pow, Real.norm_eq_abs]
  exact (hasSum_poisson_weights_mul_pow r |x|).summable

/-- `n ↦ n` is integrable against `Poisson(r)`: the mean exists. It is dominated by `n ↦ 2ⁿ`. -/
lemma integrable_natCast_poissonMeasure (r : ℝ≥0) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) :=
  (integrable_pow_poissonMeasure r 2).mono' Measurable.of_discrete.aestronglyMeasurable
    (ae_of_all _ fun n ↦ by rw [Real.norm_natCast]; exact_mod_cast Nat.lt_two_pow_self.le)

end PoissonPgf

end MathFinLib
