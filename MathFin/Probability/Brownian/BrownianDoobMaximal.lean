/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Probability.Discrete.DoobLpMaximalInequality
public import MathFin.Probability.Gaussian.GaussianMoments
public import BrownianMotion.Gaussian.BrownianMotion
public import BrownianMotion.Auxiliary.Martingale

/-!
# Doob's `L²` maximal inequality for Brownian motion

For a filtered pre-Brownian motion `B` with continuous paths, `E[sup_{s ≤ t} |B_s|²] ≤ 4t`: Doob's
`Lᵖ` inequality for right-continuous martingales (`Probability/Martingales/DoobLp`) at `p = 2`,
with `E[B_t²] = t`.

On a finite grid no path regularity is needed. Sampled along a monotone schedule
`t₀ ≤ t₁ ≤ …`, `B` is a discrete-time martingale of the sampled filtration
(`Martingale.indexComap`), and Doob's inequality in discrete time
(`Probability/Discrete/DoobLpMaximalInequality`) bounds the running maximum of `|B|` over the grid
in `L²` by twice the `L²` norm of the last value, which is `√(t_n)`.

## Main results

* `ProbabilityTheory.IsFilteredPreBrownian.eLpNorm_two_eq`: `‖B_t‖_{L²} = √t`
* `ProbabilityTheory.IsFilteredPreBrownian.lintegral_iSup_le_sq_le`:
  `E[sup_{s ≤ t} |B_s|²] ≤ 4t` for continuous paths
* `ProbabilityTheory.IsFilteredPreBrownian.eLpNorm_runMax_le`:
  `‖max_{k ≤ n} |B_{t_k}|‖_{L²} ≤ 2 √(t_n)`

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
    simpa only [Function.comp_def, MathFin.integral_sq_gaussianReal] using h
  have hnorm : ∫ ω, ‖B s ω‖ ^ (2 : ℝ) ∂P = s := by
    rw [← hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    change ‖B s ω‖ ^ (2 : ℝ) = B s ω ^ 2
    rw [Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast,
      sq_abs]
  rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), ENNReal.toReal_ofNat,
    ← one_div, ← Real.sqrt_eq_rpow, hnorm]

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
  have hI : ∫⁻ ω, ‖B t ω‖ₑ ^ (2 : ℝ) ∂P = t := by
    have h2 := hB.eLpNorm_two_eq t
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      ((hM.stronglyMeasurable t).mono (𝓕.le t)).aestronglyMeasurable,
      ENNReal.toReal_ofNat] at h2
    calc ∫⁻ ω, ‖B t ω‖ₑ ^ (2 : ℝ) ∂P
        = ((∫⁻ ω, ‖B t ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_mul]; norm_num
      _ = ENNReal.ofReal (√t) ^ (2 : ℝ) := by rw [h2]
      _ = t := by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) zero_le_two, Real.rpow_two,
            Real.sq_sqrt t.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  simp_rw [← ENNReal.rpow_two]
  rwa [hc, hI] at hmax

/-- **Doob's `L²` maximal inequality for Brownian motion on a finite grid.** For a filtered
pre-Brownian motion `B` and a monotone schedule `t`, the running maximum of `|B|` over the first
`n + 1` grid times satisfies `‖max_{k ≤ n} |B_{t_k}|‖_{L²} ≤ 2 √(t_n)`: Doob's inequality
(`maximal_ineq_Lp` through `Martingale.eLpNorm_norm_runMax_le`) for the sampled martingale
`k ↦ B_{t_k}` of the sampled filtration, whose last `L²` norm is `√(t_n)`. -/
theorem IsFilteredPreBrownian.eLpNorm_runMax_le [IsProbabilityMeasure P]
    (hB : IsFilteredPreBrownian B 𝓕 P) {t : ℕ → ℝ≥0} (ht : Monotone t) (n : ℕ) :
    eLpNorm (fun ω ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ |B (t k) ω|)) 2 P ≤ 2 * ENNReal.ofReal (√(t n)) := by
  have hM : Martingale (B ∘ t) (𝓕.indexComap ht) P :=
    (IsPreBrownianReal.isMartingale B 𝓕 P).indexComap ht
  have h : eLpNorm (fun ω ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ |B (t k) ω|)) (ENNReal.ofReal 2) P
      ≤ ENNReal.ofReal (2 / (2 - 1)) * eLpNorm (B (t n)) (ENNReal.ofReal 2) P :=
    hM.eLpNorm_norm_runMax_le one_lt_two n
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  have h3 : ENNReal.ofReal (2 / (2 - 1)) = 2 := by norm_num
  rw [h2, h3, hB.eLpNorm_two_eq] at h
  exact h

end ProbabilityTheory
