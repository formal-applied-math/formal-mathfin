/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Measure.Tilted

/-!
# The Donsker–Varadhan formula

For two probability measures `Q` and `P` on a measurable space, the relative entropy is

`H(Q | P) = sup_Φ (∫ Φ dQ - log ∫ exp Φ dP)`

over the bounded measurable functions `Φ`, with the value `∞` on both sides if `Q` is not absolutely
continuous with respect to `P` or `log (dQ/dP)` is not integrable under `Q`.

An expectation under `Q` is at most the relative entropy plus the logarithm of the exponential
moment under `P`, because the difference is the relative entropy of `Q` with respect to the
exponential tilt of `P`. For the other inequality take for `Φ` the logarithm of the density `f`,
truncated to the interval from `1/(n+1)` to `n+1`. With the truncated density `cₙ`, the integral of
`f log cₙ - cₙ + 1` is at most `∫ Φ dQ - log ∫ exp Φ dP`, and this integrand is nonnegative and
converges to the integrand `f log f - f + 1` of the relative entropy. Fatou's lemma gives the bound,
with no assumption that the entropy is finite.

## Main results

* `exists_bounded_lt_of_lt_klDiv`: every number below the relative entropy is exceeded by
  `∫ Φ dQ - log ∫ exp Φ dP` for some bounded measurable `Φ`.
* `isLUB_klDiv_donskerVaradhan`: the Donsker–Varadhan formula.

## References

* [M. D. Donsker and S. R. S. Varadhan, *Asymptotic evaluation of certain Markov process
  expectations for large time, IV*][DonskerVaradhan1983]

## Tags

relative entropy, Kullback-Leibler divergence, Donsker-Varadhan formula, variational formula,
convex conjugate, MSC 94A17
-/

@[expose] public section

open MeasureTheory InformationTheory Real Filter Set
open scoped ENNReal Topology

namespace MathFinLib

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω}

/-- The density truncated to the interval from `1/(n+1)` to `n+1`. -/
private noncomputable def truncation (n : ℕ) (x : ℝ) : ℝ := max (1 / (n + 1)) (min x (n + 1))

private lemma truncation_mem_Icc (n : ℕ) (x : ℝ) :
    truncation n x ∈ Icc (1 / (n + 1) : ℝ) (n + 1) := by
  refine ⟨le_max_left _ _, max_le ?_ (min_le_right _ _)⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith [n.cast_nonneg (α := ℝ)]

private lemma truncation_pos (n : ℕ) (x : ℝ) : 0 < truncation n x :=
  (by positivity : (0 : ℝ) < 1 / (n + 1)).trans_le (truncation_mem_Icc n x).1

/-- Between `x` and `1`, the function `c ↦ x log c - c + 1` is nonnegative. -/
private lemma mul_log_truncation_nonneg (n : ℕ) (x : ℝ) :
    0 ≤ x * log (truncation n x) - truncation n x + 1 := by
  have hpos := truncation_pos n x
  have h1 : (1 : ℝ) / (n + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  have h2 : 0 ≤ (x - truncation n x) * log (truncation n x) := by
    rcases le_total x (1 / (n + 1)) with h | h
    · have he : truncation n x = 1 / (n + 1) := max_eq_left ((min_le_left _ _).trans h)
      rw [he] at hpos ⊢
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (log_nonpos hpos.le h1)
    · rcases le_total x (n + 1) with h' | h'
      · have he : truncation n x = x := by rw [truncation, min_eq_left h', max_eq_right h]
        simp [he]
      · have he : truncation n x = n + 1 := by
          rw [truncation, min_eq_right h', max_eq_right (h1.trans (by simp))]
        rw [he]
        exact mul_nonneg (sub_nonneg.2 h') (log_nonneg (by simp))
  have h3 := klFun_nonneg hpos.le
  rw [klFun_apply] at h3
  linarith

private lemma tendsto_mul_log_truncation {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ x * log (truncation n x) - truncation n x + 1) atTop (𝓝 (klFun x)) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rcases hx.eq_or_lt with rfl | hx
  · have he (n : ℕ) : truncation n 0 = 1 / (n + 1) := by
      rw [truncation, min_eq_left (by positivity), max_eq_left (by positivity)]
    simpa [he, klFun_zero] using h0.neg.add_const 1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [h0.eventually_le_const hx, eventually_ge_atTop ⌈x⌉₊] with n hn hn'
    have h' : x ≤ n + 1 := (Nat.ceil_le.1 hn').trans (by simp)
    rw [truncation, min_eq_left h', max_eq_right hn, klFun_apply]
    ring

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- **The hard half of the Donsker–Varadhan formula.** Every real number below the relative entropy
of `Q` with respect to `P` is exceeded by `∫ Φ dQ - log ∫ exp Φ dP` for some bounded measurable
function `Φ`. -/
theorem exists_bounded_lt_of_lt_klDiv {c : ℝ} (hc : (c : EReal) < klDiv Q P) :
    ∃ Φ : Ω → ℝ, Measurable Φ ∧ (∃ C, ∀ ω, |Φ ω| ≤ C) ∧
      c < ∫ ω, Φ ω ∂Q - log (∫ ω, exp (Φ ω) ∂P) := by
  by_cases hac : Q ≪ P
  swap
  · -- a multiple of the indicator of a `P`-null event that `Q` charges
    obtain ⟨A, hA, hPA, hQA⟩ : ∃ A, MeasurableSet A ∧ P A = 0 ∧ Q A ≠ 0 := by
      by_contra! h
      exact hac (Measure.AbsolutelyContinuous.mk h)
    have hq : 0 < Q.real A := ENNReal.toReal_pos hQA (measure_ne_top Q A)
    obtain ⟨m, hm⟩ := exists_nat_gt (c / Q.real A)
    refine ⟨A.indicator fun _ ↦ (m : ℝ), measurable_const.indicator hA, ⟨m, fun ω ↦ ?_⟩, ?_⟩
    · by_cases h : ω ∈ A <;> simp [h]
    · have he : ∫ ω, exp (A.indicator (fun _ ↦ (m : ℝ)) ω) ∂P = 1 := by
        rw [integral_congr_ae (g := fun _ ↦ 1)]
        · simp
        · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hPA] with ω hω
          simp [hω]
      rw [he, log_one, sub_zero, integral_indicator_const _ hA, smul_eq_mul, mul_comm]
      exact (div_lt_iff₀ hq).1 hm
  by_contra! hle
  let f (ω : Ω) : ℝ := (Q.rnDeriv P ω).toReal
  have hf : Measurable f := (Measure.measurable_rnDeriv Q P).ennreal_toReal
  have hf0 (ω : Ω) : 0 ≤ f ω := ENNReal.toReal_nonneg
  have hT (n : ℕ) : Measurable fun ω ↦ truncation n (f ω) :=
    measurable_const.max (hf.min measurable_const)
  let g (n : ℕ) (ω : Ω) : ℝ := f ω * log (truncation n (f ω)) - truncation n (f ω) + 1
  have hg (n : ℕ) : Measurable (g n) :=
    ((hf.mul (measurable_log.comp (hT n))).sub (hT n)).add_const 1
  have hlog (n : ℕ) (ω : Ω) : |log (truncation n (f ω))| ≤ log (n + 1) := by
    obtain ⟨h1, h2⟩ := truncation_mem_Icc n (f ω)
    have hpos := truncation_pos n (f ω)
    rw [abs_le]
    refine ⟨?_, log_le_log hpos h2⟩
    rw [← log_inv, ← one_div]
    exact log_le_log (by positivity) h1
  have hi1 (n : ℕ) : Integrable (fun ω ↦ f ω * log (truncation n (f ω))) P :=
    Measure.integrable_toReal_rnDeriv.mul_bdd (c := log (n + 1))
      (measurable_log.comp (hT n)).aestronglyMeasurable (ae_of_all _ (hlog n))
  have hi2 (n : ℕ) : Integrable (fun ω ↦ truncation n (f ω)) P := by
    refine .of_bound (hT n).aestronglyMeasurable (n + 1) (ae_of_all _ fun ω ↦ ?_)
    rw [norm_of_nonneg (truncation_pos n _).le]
    exact (truncation_mem_Icc n _).2
  have hi12 (n : ℕ) : Integrable (fun ω ↦ f ω * log (truncation n (f ω)) - truncation n (f ω)) P :=
    (hi1 n).sub (hi2 n)
  have hgi (n : ℕ) : Integrable (g n) P := (hi12 n).add (integrable_const 1)
  have hbound (n : ℕ) : ∫ ω, g n ω ∂P ≤ c := by
    have hpos : 0 < ∫ ω, truncation n (f ω) ∂P := by
      refine (by positivity : (0 : ℝ) < 1 / (n + 1)).trans_le ?_
      simpa using integral_mono (integrable_const (1 / (n + 1) : ℝ)) (hi2 n)
        fun ω ↦ (truncation_mem_Icc n (f ω)).1
    have h := hle (fun ω ↦ log (truncation n (f ω))) (measurable_log.comp (hT n)) ⟨_, hlog n⟩
    simp only [exp_log (truncation_pos n _)] at h
    have hQ : ∫ ω, f ω * log (truncation n (f ω)) ∂P = ∫ ω, log (truncation n (f ω)) ∂Q :=
      integral_toReal_rnDeriv_mul hac
    have hlog1 := log_le_sub_one_of_pos hpos
    have hg1 : ∫ ω, g n ω ∂P =
        ∫ ω, f ω * log (truncation n (f ω)) ∂P - ∫ ω, truncation n (f ω) ∂P + 1 := by
      unfold g
      rw [integral_add (hi12 n) (integrable_const 1), integral_sub (hi1 n) (hi2 n)]
      simp
    linarith
  have hg0 (n : ℕ) : 0 ≤ᵐ[P] g n := ae_of_all _ fun ω ↦ mul_log_truncation_nonneg n (f ω)
  have hint (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (g n ω) ∂P ≤ ENNReal.ofReal c := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hgi n) (hg0 n)]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hkl : klDiv Q P ≤ ENNReal.ofReal c := by
    rw [klDiv_eq_lintegral_klFun_of_ac hac]
    calc ∫⁻ ω, ENNReal.ofReal (klFun (f ω)) ∂P
        = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (g n ω)) atTop ∂P := by
          refine lintegral_congr fun ω ↦ ?_
          exact ((ENNReal.continuous_ofReal.tendsto _).comp
            (tendsto_mul_log_truncation (hf0 ω))).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (g n ω) ∂P) atTop :=
          lintegral_liminf_le fun n ↦ (hg n).ennreal_ofReal
      _ ≤ ENNReal.ofReal c := liminf_le_of_frequently_le' (.of_forall hint)
  have hc0 : 0 ≤ c := (integral_nonneg_of_ae (hg0 0)).trans (hbound 0)
  refine hc.not_ge ((EReal.coe_ennreal_le_coe_ennreal_iff.2 hkl).trans_eq ?_)
  rw [EReal.coe_ennreal_ofReal, max_eq_left hc0]

/-- **The Donsker–Varadhan formula.** The relative entropy of a probability measure `Q` with respect
to a probability measure `P` is the supremum of `∫ Φ dQ - log ∫ exp Φ dP` over the bounded
measurable functions `Φ`. Both sides can be `∞`. -/
theorem isLUB_klDiv_donskerVaradhan :
    IsLUB ((fun Φ : Ω → ℝ ↦ ((∫ ω, Φ ω ∂Q - log (∫ ω, exp (Φ ω) ∂P) : ℝ) : EReal)) ''
      {Φ | Measurable Φ ∧ ∃ C, ∀ ω, |Φ ω| ≤ C}) (klDiv Q P) := by
  refine ⟨forall_mem_image.2 fun Φ ⟨hm, C, hC⟩ ↦ ?_, fun b hb ↦ ?_⟩
  · by_cases h : klDiv Q P = ∞
    · rw [h, EReal.coe_ennreal_top]
      exact le_top
    obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.1 h
    have hΦ : Integrable Φ Q := .of_bound hm.aestronglyMeasurable C (ae_of_all _ hC)
    have hexp : Integrable (fun ω ↦ exp (Φ ω)) P := by
      refine .of_bound (measurable_exp.comp hm).aestronglyMeasurable (exp C)
        (ae_of_all _ fun ω ↦ ?_)
      rw [norm_of_nonneg (exp_pos _).le]
      exact exp_le_exp.2 ((le_abs_self _).trans (hC ω))
    -- the difference is the relative entropy with respect to the exponential tilt
    have : IsProbabilityMeasure (P.tilted Φ) := isProbabilityMeasure_tilted hexp
    have h0 : 0 ≤ (klDiv Q (P.tilted Φ)).toReal := ENNReal.toReal_nonneg
    rw [toReal_klDiv_of_measure_eq (hac.trans (absolutelyContinuous_tilted hexp)) (by simp),
      integral_llr_tilted_right hac hΦ hexp hllr,
      ← toReal_klDiv_of_measure_eq hac (by simp)] at h0
    rw [← EReal.coe_ennreal_toReal h, EReal.coe_le_coe_iff]
    linarith
  · refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    induction a with
    | bot => exact bot_le
    | top => exact absurd ha not_top_lt
    | coe c =>
      obtain ⟨Φ, hm, hC, h⟩ := exists_bounded_lt_of_lt_klDiv ha
      exact (EReal.coe_le_coe_iff.2 h.le).trans (hb ⟨Φ, ⟨hm, hC⟩, rfl⟩)

end MathFinLib
