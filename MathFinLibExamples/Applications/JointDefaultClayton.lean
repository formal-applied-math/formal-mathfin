/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# Using the library: joint default of two names under a Clayton copula

Two loans each default within a year with probability `p`. Name `i` defaults when its uniform
`v i` is at most `p`, and the pair of uniforms follows the Clayton copula with `θ > 0`. The
question is how likely the second default is once the first has happened, as the names get safer.

Each name keeps its own default probability `p`. The joint default probability is
`p (2 − p^θ)^{−1/θ}`, and its ratio to `p` tends to `2^{−1/θ} > 0` as `p → 0⁺`. With
independent uniforms the same ratio tends to `0`. At `θ = 1` and `p = 2%` both names default with
probability `1/99`, against `1/2500` under independence, and the second default given the first has
probability `50/99`.

## Main results

* `measureReal_default`: each name defaults with probability `p`.
* `measureReal_jointDefault`: the joint default probability in closed form.
* `tendsto_defaultGivenDefault`, `tendsto_defaultGivenDefault_independent`: the probability of the
  second default given the first, as `p → 0⁺`, under the Clayton and the independence copula.
* `sample_checked`: the numbers at `θ = 1` and `p = 2%`.

## What it does not

There are two names, one horizon and one common default probability. The parameter `θ` is taken as
given: nothing here fits it to data. Recoveries and the timing of defaults are not modelled.

## References

The parameters are illustrative.

* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques and
  Tools*][McNeilFreyEmbrechts], Chapter 7

## Tags

Clayton copula, joint default, tail dependence, credit portfolio, MSC 62H05, MSC 91G40
-/

@[expose] public section

namespace MathFinLib.Examples.JointDefaultClayton

open MeasureTheory Set Filter Topology

variable {θ p : ℝ}

/-- Name `i` defaults when its uniform `v i` is at most the default probability `p`. -/
def Default (p : ℝ) (i : Fin 2) : Set (Fin 2 → ℝ) := {v | v i ≤ p}

private lemma default_inter_eq_Iic (p : ℝ) : Default p 0 ∩ Default p 1 = Iic fun _ ↦ p := by
  ext v
  simp [Default, Pi.le_def, Fin.forall_fin_two]

/-- Each name defaults with probability `p`, whatever the dependence parameter. -/
theorem measureReal_default (hθ : 0 < θ) (hp : p ∈ Icc (0 : ℝ) 1) (i : Fin 2) :
    (claytonCopula θ).real (Default p i) = p :=
  (isCopula_claytonCopula hθ).measureReal_coord_le i hp.1 hp.2

/-- Both names default with probability `p (2 − p^θ)^{−1/θ}`. -/
theorem measureReal_jointDefault (hθ : 0 < θ) (hp : p ∈ Ioc (0 : ℝ) 1) :
    (claytonCopula θ).real (Default p 0 ∩ Default p 1) = p * (2 - p ^ θ) ^ (-1 / θ) := by
  rw [default_inter_eq_Iic, claytonCopula_real_Iic hθ _ fun _ ↦ hp,
    claytonCopulaFun_diag hθ hp.1 hp.2]

/-- Under the Clayton copula the probability of the second default given the first tends to
`2^{−1/θ}`, which is positive, as the names get safer. -/
theorem tendsto_defaultGivenDefault (hθ : 0 < θ) :
    Tendsto (fun p ↦ (claytonCopula θ).real (Default p 0 ∩ Default p 1) /
      (claytonCopula θ).real (Default p 0)) (𝓝[>] 0) (𝓝 (2 ^ (-1 / θ))) := by
  refine (tendsto_claytonCopulaFun_diag_div hθ).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with p hp
  rw [measureReal_default hθ ⟨hp.1.le, hp.2.le⟩, default_inter_eq_Iic,
    claytonCopula_real_Iic hθ _ fun _ ↦ ⟨hp.1, hp.2.le⟩]

/-- Under independence the probability of the second default given the first tends to `0`. -/
theorem tendsto_defaultGivenDefault_independent :
    Tendsto (fun p ↦ (independenceCopula (Fin 2)).real (Default p 0 ∩ Default p 1) /
      (independenceCopula (Fin 2)).real (Default p 0)) (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with p hp
  have hp' : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  rw [default_inter_eq_Iic, independenceCopula_real_Iic _ fun _ ↦ hp', Fin.prod_univ_two,
    show (independenceCopula (Fin 2)).real (Default p 0) = p from
      isCopula_independenceCopula.measureReal_coord_le 0 hp'.1 hp'.2,
    mul_div_cancel_right₀ _ hp.1.ne', id]

/-- **The sample pair**: at `θ = 1` and `p = 2%` both names default with probability `1/99`,
against `1/2500` under independence, and the second default given the first has probability
`50/99`. -/
theorem sample_checked :
    (claytonCopula 1).real (Default (1 / 50) 0 ∩ Default (1 / 50) 1) = 1 / 99 ∧
    (independenceCopula (Fin 2)).real (Default (1 / 50) 0 ∩ Default (1 / 50) 1) = 1 / 2500 ∧
    (claytonCopula 1).real (Default (1 / 50) 0 ∩ Default (1 / 50) 1) /
      (claytonCopula 1).real (Default (1 / 50) 0) = 50 / 99 := by
  have hjoint : (claytonCopula 1).real (Default (1 / 50) 0 ∩ Default (1 / 50) 1) = 1 / 99 := by
    rw [measureReal_jointDefault one_pos ⟨by norm_num, by norm_num⟩, Real.rpow_one,
      show (-1 / 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  refine ⟨hjoint, ?_, ?_⟩
  · rw [default_inter_eq_Iic, independenceCopula_real_Iic _ fun _ ↦ ⟨by norm_num, by norm_num⟩,
      Fin.prod_univ_two]
    norm_num
  · rw [hjoint, measureReal_default one_pos ⟨by norm_num, by norm_num⟩]
    norm_num

end MathFinLib.Examples.JointDefaultClayton
