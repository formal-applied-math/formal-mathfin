/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.AlgebraicSeries.CutRecurrence.QKernel
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.Rate

/-!
# Taylor splitting of the rate transform of the kernel

For `k > 0` and `h ≥ 0`, the remainder `qRem γ r (logGap k h t) n` decays like
`exp (-(n + 1) speed k h ^ 2 t)`, uniformly for `r` in a bounded disc, so its rate transform
converges for `Re z < (n + 1) speed k h ^ 2`, up to the next threshold. On the common half-plane
`Re z < speed k h ^ 2`, the rate transform of the kernel of the log gap splits into the transforms
of the powers of the log gap up to degree `n` and the transform of the remainder.

## Main results

* `qRem_decay`: exponential decay of the remainder along the log gap, uniform in `r`.
* `qRem_rate_integrable`: integrability of the remainder's rate kernel up to the next threshold.
* `logGap_power_rate_integrable`: integrability of the powers of the log gap on
  `Re z < speed k h ^ 2`.
* `qKernel_rate_split`: the split of the rate transform for `n ≥ 1`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

rate transform, Taylor remainder, exponential decay, Laplace transform, exercise boundary,
MSC 44A10, MSC 35R35
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper

open MeasureTheory Set Stopping

variable {k h : ℝ} {z : ℂ}

/-- For `k > 0`, `h ≥ 0`, some `B ≥ 0` gives
`‖qRem γ r (logGap k h t) n‖ ≤ B exp (-(n + 1) speed k h ^ 2 t)` for all `t > 0` and all `r`
with `‖r‖ ≤ A`. -/
theorem qRem_decay (hk : 0 < k) (hh : 0 ≤ h) (γ : ℂ) (n : ℕ) (A : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℂ, ‖r‖ ≤ A → ∀ t > (0 : ℝ),
      ‖qRem γ r (logGap k h t) n‖ ≤
        B * Real.exp (-(((n + 1 : ℕ) : ℝ) * speed k h ^ 2) * t) := by
  obtain ⟨M, hM, hm⟩ := power_decay hk hh 1
  obtain ⟨D, hD, hd⟩ := power_decay hk hh (n + 1)
  obtain ⟨C, hC, hc⟩ := qRem_bound γ n A M
  refine ⟨C * D, mul_nonneg hC hD, ?_⟩
  intro r hr t ht
  have hf : ‖logGap k h t‖ ≤ M := by
    have h₁ := hm t ht
    rw [pow_one, Nat.cast_one, one_mul] at h₁
    exact h₁.trans (mul_le_of_le_one_right hM (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ht.le)))
  have h₂ := hd t ht
  rw [Pi.pow_apply, norm_pow] at h₂
  rw [mul_assoc C]
  exact (hc r _ hr hf).trans (mul_le_mul_of_nonneg_left h₂ hC)

/-- For `Re z < (n + 1) speed k h ^ 2`, the rate kernel of the remainder along the log gap is
integrable on `(0, ∞)`. -/
theorem qRem_rate_integrable (hk : 0 < k) (hh : 0 ≤ h) (γ r : ℂ) (n : ℕ)
    (hz : z.re < ((n + 1 : ℕ) : ℝ) * speed k h ^ 2) :
    IntegrableOn (rateKernel (fun t => qRem γ r (logGap k h t) n) z) (Ioi 0) := by
  obtain ⟨_, _, hb⟩ := qRem_decay hk hh γ n ‖r‖
  exact rate_integrable ((qRem_measurable γ r n).comp (measurable_log_gap hk h))
    (hb r le_rfl) hz

private theorem lt_multiple_speed_sq (hz : z.re < speed k h ^ 2) {m : ℕ} (hm : 1 ≤ m) :
    z.re < (m : ℝ) * speed k h ^ 2 :=
  hz.trans_le (le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hm))

/-- For `Re z < speed k h ^ 2` and `m ≥ 1`, the rate kernel of `logGap k h ^ m` is integrable on
`(0, ∞)`. -/
theorem logGap_power_rate_integrable (hk : 0 < k) (hh : 0 ≤ h)
    (hz : z.re < speed k h ^ 2) {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (rateKernel (logGap k h ^ m) z) (Ioi 0) := by
  obtain ⟨_, _, hb⟩ := power_decay hk hh m
  exact rate_integrable ((measurable_log_gap hk h).pow_const m) hb
    (lt_multiple_speed_sq hz hm)

private theorem rateKernel_qKernel (k h : ℝ) (z γ r : ℂ) (n : ℕ) :
    rateKernel (fun t => qKernel γ r (logGap k h t)) z =
      fun t => (∑ m ∈ Finset.Icc 1 n, recurrenceCoeff γ r m * rateKernel (logGap k h ^ m) z t) +
        rateKernel (fun x => qRem γ r (logGap k h x) n) z t := by
  funext t
  simp only [rateKernel, qRem, Pi.pow_apply, mul_sub, Finset.mul_sum]
  simp only [mul_left_comm (recurrenceCoeff γ r _) (Complex.exp _), add_sub_cancel]

/-- For `Re z < speed k h ^ 2` and `n ≥ 1`, the rate transform of the kernel along the log gap is
the transform of the log gap, plus `∑_{m=2}^n recurrenceCoeff γ r m` times the transforms of its
  powers, plus
the transform of the remainder. -/
theorem qKernel_rate_split (hk : 0 < k) (hh : 0 ≤ h) (hz : z.re < speed k h ^ 2)
    (γ r : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    rateTransform 0 (fun t => qKernel γ r (logGap k h t)) z =
      rateTransform 0 (logGap k h) z +
        ∑ m ∈ Finset.Icc 2 n, recurrenceCoeff γ r m * rateTransform 0 (logGap k h ^ m) z +
        rateTransform 0 (fun t => qRem γ r (logGap k h t) n) z := by
  have hi : ∀ m ∈ Finset.Icc 1 n,
      Integrable (fun t => recurrenceCoeff γ r m * rateKernel (logGap k h ^ m) z t)
        (volume.restrict (Ioi 0)) := by
    intro m hm
    exact Integrable.const_mul
      (logGap_power_rate_integrable hk hh hz (Finset.mem_Icc.mp hm).1) _
  have hj := qRem_rate_integrable hk hh γ r n (lt_multiple_speed_sq hz (by omega))
  unfold rateTransform
  rw [rateKernel_qKernel k h z γ r n, integral_add (integrable_finsetSum _ hi) hj,
    integral_finsetSum _ hi, ← Finset.insert_Icc_add_one_left_eq_Icc hn,
    Finset.sum_insert (by simp)]
  have hq : recurrenceCoeff γ r 1 = 1 := by simp [recurrenceCoeff, weight]
  simp only [integral_const_mul, hq, one_mul, pow_one, one_add_one_eq_two]

end MathFinLib.BlackScholes.AmericanPut.Hyper
