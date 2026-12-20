/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Discrete.DoobLpMaximalInequality
public import MathFinLib.Probability.Gaussian.GaussianMoments
public import BrownianMotion.Gaussian.BrownianMotion
public import BrownianMotion.Auxiliary.Martingale

/-!
# Doob's `L²` maximal inequality for Brownian motion

For a filtered pre-Brownian motion `B` with continuous paths, `E[sup_{s ≤ t} |B_s|²] ≤ 4t`: Doob's
`Lᵖ` inequality for right-continuous martingales (`Probability/Martingales/DoobLp`) at `p = 2`,
with `E[B_t²] = t`.

On a finite grid no path regularity is needed. Sampled along a monotone schedule
`t₀ ≤ t₁ ≤ …`, `B` is a discrete-time martingale of the sampled filtration
(`Martingale.indexComap`), and the same Doob inequality, over the index `ℕ` (every path is
right-continuous there), bounds the running maximum of `|B|` over the grid by `4 t_n` in the
same `⨆`/`lintegral` shape.

## Main results

* `ProbabilityTheory.IsFilteredPreBrownian.eLpNorm_two_eq`: `‖B_t‖_{L²} = √t`
* `ProbabilityTheory.IsFilteredPreBrownian.lintegral_iSup_le_sq_le`:
  `E[sup_{s ≤ t} |B_s|²] ≤ 4t` for continuous paths
* `ProbabilityTheory.IsFilteredPreBrownian.lintegral_iSup_le_sq_le_grid`:
  `E[max_{k ≤ n} |B_{t_k}|²] ≤ 4 t_n` on a monotone grid

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem 2.4.6
* [I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 1.3.8 (iv)

## Tags

Doob maximal inequality, Brownian motion, running maximum, running supremum, discrete grid,
MSC 60G42, MSC 60G44, MSC 60J65
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- **The `L²` norm of Brownian motion at time `t` is `√t`.** -/
theorem IsFilteredPreBrownian.eLpNorm_two_eq (hB : IsFilteredPreBrownian B 𝓕 P) (s : ℝ≥0) :
    eLpNorm (B s) 2 P = ENNReal.ofReal (√s) := by
  have hmem : MemLp (B s) 2 P := (hB.hasLaw_eval s).memLp (memLp_id_gaussianReal 2)
  have hint : ∫ ω, B s ω ^ 2 ∂P = s := by
    have h := (hB.hasLaw_eval s).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    simpa only [Function.comp_def, MathFinLib.integral_sq_gaussianReal] using h
  have hnorm : ∫ ω, ‖B s ω‖ ^ (2 : ℝ) ∂P = s := by
    rw [← hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    change ‖B s ω‖ ^ (2 : ℝ) = B s ω ^ 2
    rw [Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast,
      sq_abs]
  rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), ENNReal.toReal_ofNat,
    ← one_div, ← Real.sqrt_eq_rpow, hnorm]

/-- The second moment of Brownian motion at time `s`, in `lintegral` form: `E[|B_s|²] = s`. -/
theorem IsFilteredPreBrownian.lintegral_enorm_sq_eq [IsProbabilityMeasure P]
    (hB : IsFilteredPreBrownian B 𝓕 P) (s : ℝ≥0) :
    ∫⁻ ω, ‖B s ω‖ₑ ^ (2 : ℝ) ∂P = s := by
  have h2 := hB.eLpNorm_two_eq s
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    ((IsPreBrownianReal.isMartingale B 𝓕 P |>.stronglyMeasurable s).mono
      (𝓕.le s)).aestronglyMeasurable, ENNReal.toReal_ofNat] at h2
  calc ∫⁻ ω, ‖B s ω‖ₑ ^ (2 : ℝ) ∂P
      = ((∫⁻ ω, ‖B s ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
        rw [← ENNReal.rpow_mul]; norm_num
    _ = ENNReal.ofReal (√s) ^ (2 : ℝ) := by rw [h2]
    _ = s := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) zero_le_two, Real.rpow_two,
          Real.sq_sqrt s.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- **Doob's `L²` maximal inequality for Brownian motion.** For a filtered pre-Brownian motion
`B` with continuous paths, `E[sup_{s ≤ t} |B_s|²] ≤ 4t`: Doob's inequality
(`Martingale.lintegral_iSup_le_enorm_rpow_le`) at `p = 2`, whose constant is `(2 / (2 - 1))² = 4`,
with `E[B_t²] = t`. -/
theorem IsFilteredPreBrownian.lintegral_iSup_le_sq_le [IsProbabilityMeasure P]
    (hB : IsFilteredPreBrownian B 𝓕 P) (hpath : ∀ ω, Continuous fun s ↦ B s ω) (t : ℝ≥0) :
    ∫⁻ ω, (⨆ s ≤ t, ‖B s ω‖ₑ) ^ 2 ∂P ≤ 4 * t := by
  have hM := IsPreBrownianReal.isMartingale B 𝓕 P
  have hmax := hM.lintegral_iSup_le_enorm_rpow_le t (fun ω ↦ (hpath ω).isRightContinuous)
    one_lt_two
  have hc : ENNReal.ofReal ((2 / (2 - 1)) ^ (2 : ℝ)) = 4 := by rw [Real.rpow_two]; norm_num
  simp_rw [← ENNReal.rpow_two]
  rwa [hc, hB.lintegral_enorm_sq_eq t] at hmax

/-- **Doob's `L²` maximal inequality for Brownian motion on a finite grid.** For a filtered
pre-Brownian motion `B` and a monotone schedule `t`, the running maximum of `|B|` over the first
`n + 1` grid times satisfies `E[max_{k ≤ n} |B_{t_k}|²] ≤ 4 t_n`: Doob's inequality
(`Martingale.lintegral_iSup_le_enorm_rpow_le`) at `p = 2` for the sampled martingale `k ↦ B_{t_k}`
of the sampled filtration, indexed by `ℕ` where every path is right-continuous, with
`E[B_{t_n}²] = t_n`. -/
theorem IsFilteredPreBrownian.lintegral_iSup_le_sq_le_grid [IsProbabilityMeasure P]
    (hB : IsFilteredPreBrownian B 𝓕 P) {t : ℕ → ℝ≥0} (ht : Monotone t) (n : ℕ) :
    ∫⁻ ω, (⨆ k ≤ n, ‖B (t k) ω‖ₑ) ^ 2 ∂P ≤ 4 * t n := by
  have hM : Martingale (fun k ω ↦ B (t k) ω) (𝓕.indexComap ht) P :=
    (IsPreBrownianReal.isMartingale B 𝓕 P).indexComap ht
  have hmax := hM.lintegral_iSup_le_enorm_rpow_le n
    (fun ω ↦ continuous_of_discreteTopology.isRightContinuous) one_lt_two
  have hc : ENNReal.ofReal ((2 / (2 - 1)) ^ (2 : ℝ)) = 4 := by rw [Real.rpow_two]; norm_num
  simp_rw [← ENNReal.rpow_two]
  rwa [hc, hB.lintegral_enorm_sq_eq (t n)] at hmax

end ProbabilityTheory
