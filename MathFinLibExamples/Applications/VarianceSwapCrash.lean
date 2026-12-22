/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A variance swap quoted from the strip, with one crash size

A one-year variance swap on an asset with diffusion volatility `20 %` that also crashes: at the
jumps of a Poisson process of intensity `1/2` the log-price drops by `1/5`. The desk quotes the fair
strike from the strip of out-of-the-money options. In the jump-diffusion market under the Merton
pricing measure that quote is `σ² + 2Λ(e^J − 1 − J)`, while the variance of the log-return under
that measure is `σ² + ΛJ²` per year. The quote is a volatility of `24.2 %`, the variance is a
volatility of `24.5 %`, and the gap is between `0.25` and `0.27` volatility points: here the strip
underquotes.

The physical drift `b` of the market is arbitrary. The statements are about the variance of the
one-year log-return under the pricing measure, not about the sampled variance of a path; for the
process-level limit see `JumpDiffusionProcess.tendsto_strip_sub_realizedVariance`.

## Main results

* `strip_quote`: the market's strip is `σ² + 2Λ(e^J − 1 − J)`.
* `strip_vol_bounds`: the quoted volatility lies in `(24.23 %, 24.24 %)`.
* `variance_logReturn`: the variance of the log-return under the pricing measure is `0.06`.
* `bias_vol_points`: the volatility of the log-return exceeds the quoted one by `0.25` to `0.27`
  points.

## References

* [Demeterfi et al., *More than you ever wanted to know about volatility
  swaps*][DemeterfiDermanKamalZou1999]
* [Broadie and Jain, *The effect of jumps and discrete sampling on volatility and variance
  swaps*][BroadieJain2008]

## Tags

variance swap, strip of options, jump risk, crash, volatility points, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set MathFinLib MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.Examples.VarianceSwapCrash

/-- The law of the log-jump: a drop of `1/5` in the log-price. -/
noncomputable abbrev crash : Measure ℝ := Measure.dirac (-(1 / 5))

/-- The compensated drift at rate `3 %`, volatility `20 %` and intensity `1/2`. -/
noncomputable abbrev drift : ℝ :=
  3 / 100 - (1 / 5) ^ 2 / 2 - ((1 / 2 : ℝ≥0) : ℝ) * (∫ x, rexp x ∂crash - 1)

/-- The strip quote for a one-year swap on a spot `100`, under the Merton pricing measure of the
market whose physical drift is `b`. -/
noncomputable def quote (b : ℝ) : ℝ :=
  let M := JumpDiffusion.market b (1 / 5) (1 / 2) crash 100 (3 / 100) 1
  let Q := jumpDiffusionIncrementLaw drift (1 / 5) (1 / 2) crash 1
  2 / ((1 : ℝ≥0) : ℝ) * (rexp (3 / 100 * ((1 : ℝ≥0) : ℝ)) *
    ((∫ K in Ioc 0 (100 * rexp (3 / 100 * ((1 : ℝ≥0) : ℝ))),
        M.price Q (europeanPut K 1) / K ^ 2)
      + ∫ K in Ioi (100 * rexp (3 / 100 * ((1 : ℝ≥0) : ℝ))),
        M.price Q (europeanCall K 1) / K ^ 2))

private lemma integrable_exp_crash (t : ℝ) : Integrable (fun x ↦ rexp (t * x)) crash :=
  integrable_dirac (by simp)

private lemma mem_interior_crash : 0 ∈ interior (integrableExpSet id crash) := by
  have h : integrableExpSet id crash = univ :=
    eq_univ_of_forall fun t ↦ integrable_exp_crash t
  rw [h, interior_univ]
  exact mem_univ 0

private lemma integrable_crash : Integrable rexp crash := by
  simpa only [one_mul] using integrable_exp_crash 1

/-- **The strip quotes `σ² + 2Λ(e^J − 1 − J)`**, whatever the physical drift. -/
theorem strip_quote (b : ℝ) : quote b = 1 / 25 + (rexp (-(1 / 5)) - 4 / 5) := by
  have h := JumpDiffusion.varianceSwap_strip (b := b) (c := drift) (σ := 1 / 5) (r := 3 / 100)
    (S := 100) (Λ := 1 / 2) (ν := crash) (τ := 1) (by norm_num) mem_interior_crash
    integrable_crash rfl (by norm_num) one_pos
  rw [quote, h, integral_dirac]
  push_cast
  ring

/-- **The quoted volatility** is between `24.23 %` and `24.24 %`. -/
theorem strip_vol_bounds (b : ℝ) : √(quote b) ∈ Ioo (2423 / 10000 : ℝ) (2424 / 10000) := by
  have h := Real.exp_bound (x := -(1 / 5)) (by rw [abs_neg, abs_of_pos] <;> norm_num)
    (n := 6) (by norm_num)
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have h1 : (81873 / 100000 : ℝ) < rexp (-(1 / 5)) := by linarith [h.1]
  have h2 : rexp (-(1 / 5)) < (81874 / 100000 : ℝ) := by linarith [h.2]
  rw [strip_quote]
  refine ⟨(lt_sqrt (by norm_num)).2 ?_, (sqrt_lt' (by norm_num)).2 ?_⟩ <;>
    norm_num at * <;> linarith

/-- **The variance of the log-return** under the pricing measure is `σ² + ΛJ² = 0.06`. -/
theorem variance_logReturn :
    Var[id; jumpDiffusionIncrementLaw drift (1 / 5) (1 / 2) crash 1] = 6 / 100 := by
  rw [variance_id_jumpDiffusionIncrementLaw _ _ _ mem_interior_crash, integral_dirac]
  norm_num

/-- **The bias in volatility points**: the volatility of the log-return exceeds the strip quote by
between `0.25` and `0.27` points. -/
theorem bias_vol_points (b : ℝ) :
    √(Var[id; jumpDiffusionIncrementLaw drift (1 / 5) (1 / 2) crash 1]) - √(quote b)
      ∈ Ioo (25 / 10000 : ℝ) (27 / 10000) := by
  obtain ⟨h1, h2⟩ := strip_vol_bounds b
  have h3 : √(6 / 100 : ℝ) ∈ Ioo (24494 / 100000 : ℝ) (24495 / 100000) :=
    ⟨(lt_sqrt (by norm_num)).2 (by norm_num), (sqrt_lt' (by norm_num)).2 (by norm_num)⟩
  rw [variance_logReturn]
  exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

end MathFinLib.Examples.VarianceSwapCrash
