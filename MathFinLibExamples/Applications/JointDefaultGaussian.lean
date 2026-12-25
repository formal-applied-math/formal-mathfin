/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# Using the library: fitting the correlation of two default times

Two names have the same flat hazard rate `λ`, so each defaults by `T` with probability
`p = 1 − exp(−λT)`. Their default times are joined by Li's one-factor Gaussian copula model with
loading `ρ`. A desk has the credit curves and one more number, the probability `q` that both names
default by `T`. The question is whether some loading explains `q`, and what the fitted model then
says about early defaults.

The loading leaves each name's own default probability at `p`. The joint default probability runs
continuously from `p²` at `ρ = 0` to `p` at `ρ = 1`, so every `q ∈ [p², p]` is explained by some
loading in `[0, 1]`. With a loading in `[0, 1)`, the probability that the second name defaults
given the first tends to `0` as the horizon shrinks. At `p = 10%` the joint probability can be any
number from `1%` to `10%`.

## Main results

* `measureReal_default`: each name defaults by `T` with probability `p`, whatever the loading.
* `jointDefault_zero`, `jointDefault_one`: the joint default probability at loading `0` and `1`.
* `exists_loading`: every `q ∈ [p², p]` is the joint default probability at some loading.
* `tendsto_jointDefault_div`: the second default given the first, as `T → 0⁺`.
* `sample_checked`: the case `p = 10%` at a one-year horizon.

## What the library supplies

* `measureReal_liDefaultTime_le`: the joint law of the default times through the copula.
* `continuousOn_gaussianFactorCopula_real_Iic`: continuity of the copula in the loading.
* `gaussianFactorCopula_zero`, `gaussianFactorCopula_one`: the copula at the two ends.
* `tendsto_gaussianFactorCopula_lowerTail`: the Gaussian copula has no lower tail dependence.

## What it does not

There are two names with one common flat hazard rate, and one joint probability to fit. The loading
is shown to exist. It is not computed, and its uniqueness is not proved. That no loading explains a
`q` outside `[p², p]` is not proved. Recoveries and prices are not modelled.

## References

The parameters are illustrative.

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 18, Example 18.1: two
  names that default with probability `10%` each default together with probability `1%` if they are
  independent and `10%` if they are comonotone

## Tags

Gaussian copula, Li model, joint default, implied correlation, credit portfolio, MSC 91G40,
MSC 62H05
-/

@[expose] public section

namespace MathFinLib.Examples.JointDefaultGaussian

open MeasureTheory Set Filter Topology

variable {lam T ρ q : ℝ}

/-- Name `i` defaults by `T` in Li's model with flat hazard rate `lam` and loading `ρ`. -/
def Default (lam T ρ : ℝ) (i : Fin 2) : Set (ℝ × (Fin 2 → ℝ)) :=
  {z | liDefaultTime (fun _ ↦ lam) (gaussianFactorVec ρ z i) ≤ T}

/-- The default probability of one name by `T`. -/
noncomputable def defaultProb (lam T : ℝ) : ℝ := 1 - Real.exp (-(lam * T))

/-- The probability that both names default by `T`. -/
noncomputable def jointDefault (lam T ρ : ℝ) : ℝ :=
  (stdNormalFactors 2).real (Default lam T ρ 0 ∩ Default lam T ρ 1)

private lemma tendsto_cumHazard_const (hlam : 0 < lam) :
    Tendsto (cumHazard fun _ ↦ lam) atTop atTop := by
  rw [show cumHazard (fun _ ↦ lam) = fun t ↦ lam * t from funext (cumHazard_const lam)]
  exact tendsto_id.const_mul_atTop hlam

private lemma hazardSurvival_const (lam T : ℝ) :
    hazardSurvival (fun _ ↦ lam) T = Real.exp (-(lam * T)) := by
  rw [← cumHazard_const lam T]
  rfl

private lemma default_eq (hlam : 0 < lam) (T ρ : ℝ) (i : Fin 2) :
    Default lam T ρ i = {z | Phi (gaussianFactorVec ρ z i) ≤ defaultProb lam T} := by
  ext z
  simp only [Default, mem_ofPred_eq, defaultProb, hazardSurvival_const,
    liDefaultTime_le_iff continuous_const (fun _ ↦ hlam) (tendsto_cumHazard_const hlam)]

private lemma defaultProb_mem_Ioo (hlam : 0 < lam) (hT : 0 < T) :
    defaultProb lam T ∈ Ioo 0 1 :=
  ⟨sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hlam hT))),
    sub_lt_self _ (Real.exp_pos _)⟩

/-- Each name defaults by `T` with probability `p = 1 − exp(−λT)`, whatever the loading. -/
theorem measureReal_default (hlam : 0 < lam) (hT : 0 < T) (hρ : ρ ∈ Icc (-1) 1) (i : Fin 2) :
    (stdNormalFactors 2).real (Default lam T ρ i) = defaultProb lam T := by
  have hp := defaultProb_mem_Ioo hlam hT
  rw [← (isCopula_gaussianFactorCopula hρ).measureReal_coord_le i hp.1.le hp.2.le,
    gaussianFactorCopula_eq_map hρ, map_measureReal_apply (by fun_prop)
      (measurableSet_le (measurable_pi_apply i) measurable_const), default_eq hlam]
  rfl

/-- The joint default probability is the copula at the common default probability. -/
theorem jointDefault_eq (hlam : 0 < lam) (T : ℝ) (hρ : ρ ∈ Icc (-1) 1) :
    jointDefault lam T ρ = (gaussianFactorCopula 2 ρ).real (Iic fun _ ↦ defaultProb lam T) := by
  have h := measureReal_liDefaultTime_le (n := 2) (h := fun _ _ ↦ lam)
    (fun _ ↦ continuous_const) (fun _ _ ↦ hlam) (fun _ ↦ tendsto_cumHazard_const hlam) hρ fun _ ↦ T
  simp only [hazardSurvival_const, Fin.forall_fin_two] at h
  exact h

/-- At loading `0` the names default independently: `p²`. -/
theorem jointDefault_zero (hlam : 0 < lam) (hT : 0 < T) :
    jointDefault lam T 0 = defaultProb lam T ^ 2 := by
  have hp := defaultProb_mem_Ioo hlam hT
  rw [jointDefault_eq hlam T (by norm_num), gaussianFactorCopula_zero,
    independenceCopula_real_Iic _ fun _ ↦ ⟨hp.1.le, hp.2.le⟩, Fin.prod_univ_two, sq]

/-- At loading `1` the names default together: `p`. -/
theorem jointDefault_one (hlam : 0 < lam) (hT : 0 < T) :
    jointDefault lam T 1 = defaultProb lam T := by
  have hp := defaultProb_mem_Ioo hlam hT
  rw [jointDefault_eq hlam T (by norm_num), gaussianFactorCopula_one,
    comonotoneCopula_real_Iic _ fun _ ↦ ⟨hp.1.le, hp.2.le⟩, Finset.inf'_const]

/-- **The joint default probabilities that Li's model can fit** include all of `[p², p]`: each is
attained at some loading in `[0, 1]`. -/
theorem exists_loading (hlam : 0 < lam) (hT : 0 < T)
    (hq : q ∈ Icc (defaultProb lam T ^ 2) (defaultProb lam T)) :
    ∃ ρ ∈ Icc 0 1, jointDefault lam T ρ = q := by
  have hcont : ContinuousOn (jointDefault lam T) (Icc 0 1) :=
    ((continuousOn_gaussianFactorCopula_real_Iic _).congr
      fun ρ hρ ↦ jointDefault_eq hlam T hρ).mono (Icc_subset_Icc_left (by norm_num))
  rw [← jointDefault_zero hlam hT, ← jointDefault_one hlam hT] at hq
  exact intermediate_value_Icc zero_le_one hcont hq

/-- **Early defaults come alone**: for a loading with `ρ² < 1`, the probability that the second name
defaults by `T` given that the first does tends to `0` as `T → 0⁺`. -/
theorem tendsto_jointDefault_div (hlam : 0 < lam) (hρ : ρ ^ 2 < 1) :
    Tendsto (fun T ↦ jointDefault lam T ρ / defaultProb lam T) (𝓝[>] 0) (𝓝 0) := by
  have hp : Tendsto (defaultProb lam) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous (defaultProb lam) := by
        unfold defaultProb
        fun_prop
      simpa [defaultProb] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with T hT
      exact (defaultProb_mem_Ioo hlam hT).1
  refine ((tendsto_gaussianFactorCopula_lowerTail (n := 2) hρ zero_ne_one).comp hp).congr fun T ↦ ?_
  rw [Function.comp_apply, jointDefault_eq hlam T (abs_le.1 ((sq_lt_one_iff_abs_lt_one ρ).1 hρ).le)]
  congr 2
  ext u
  simp [Pi.le_def]

/-- Two names that each default within a year with probability `10%`: for every joint default
probability from `1%` to `10%` there is a loading in `[0, 1]` that gives it, and at that loading
each name still defaults with probability `10%`. -/
theorem sample_checked (hq : q ∈ Icc (1 / 100) (1 / 10)) :
    ∃ ρ ∈ Icc 0 1, jointDefault (-Real.log (9 / 10)) 1 ρ = q ∧
      ∀ i, (stdNormalFactors 2).real (Default (-Real.log (9 / 10)) 1 ρ i) = 1 / 10 := by
  have hlam : 0 < -Real.log (9 / 10) := neg_pos.2 (Real.log_neg (by norm_num) (by norm_num))
  have hp : defaultProb (-Real.log (9 / 10)) 1 = 1 / 10 := by
    rw [defaultProb, mul_one, neg_neg, Real.exp_log (by norm_num)]
    norm_num
  obtain ⟨ρ, hρ, h⟩ := exists_loading hlam one_pos (q := q) (by rw [hp]; norm_num at hq ⊢; exact hq)
  exact ⟨ρ, hρ, h, fun i ↦
    (measureReal_default hlam one_pos ⟨by linarith [hρ.1], hρ.2⟩ i).trans hp⟩

end MathFinLib.Examples.JointDefaultGaussian
