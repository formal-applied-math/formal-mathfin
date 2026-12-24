/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.DoobLp

/-!
# Doob's Lᵖ maximal inequality in discrete time

For a non-negative submartingale `f : ℕ → Ω → ℝ` and `p > 1`,
`‖max_{k ≤ n} f_k‖_{L^p} ≤ (p / (p - 1)) · ‖f_n‖_{L^p}`. This is the strong-type companion to
`MeasureTheory.maximal_ineq` (the weak-type form of Doob's maximal inequality).

It is the case `ι = ℕ` of Doob's Lᵖ inequality for right-continuous submartingales,
`Submartingale.lintegral_iSup_le_rpow_le` in `Probability/Martingales/DoobLp`: every path indexed
by `ℕ` is right-continuous, and taking `p`-th roots turns that `lintegral` bound into the
`eLpNorm` bound here. The all-time form, `Martingale.lintegral_iSup_enorm_rpow_le` at `ι = ℕ`,
gives the `Lᵖ` dominator of an `Lᵖ`-bounded martingale in the last section.

## Main definitions

* `MeasureTheory.LpDominator.enormSup`: the all-time envelope `⨆ₖ ‖f k ω‖ₑ` of a sequence, in
  `ℝ≥0∞`.
* `MeasureTheory.LpDominator.dominator`: the real-valued envelope `(enormSup f ω).toReal`.

## Main results

* `MeasureTheory.maximal_ineq_Lp`: Doob's Lᵖ maximal inequality for discrete-time non-negative
  submartingales.
* `MeasureTheory.Martingale.eLpNorm_norm_runMax_le`: the same for the norm of a martingale with
  values in a Banach space.
* `MeasureTheory.LpDominator.norm_le_dominator_of_bddAbove`: the real-valued envelope dominates a
  sequence at every point where the sequence is bounded.
* `MeasureTheory.LpDominator.dominator_memLp`, `MeasureTheory.LpDominator.norm_le_dominator`: an
  `Lᵖ`-bounded martingale has a dominator in `Lᵖ`.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem 2.4.6

## Tags

Doob maximal inequality, submartingale, running maximum, Lp dominator, uniform integrability,
MSC 60G42, MSC 60E15
-/

@[expose] public section

open ProbabilityTheory ENNReal Filter Set Finset
open scoped NNReal

namespace MeasureTheory

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω}

/-- **Doob's Lᵖ maximal inequality** for a non-negative submartingale `f : ℕ → Ω → ℝ` and
`p > 1`: `‖max_{k ≤ n} f_k‖_{L^p} ≤ (p / (p - 1)) · ‖f_n‖_{L^p}`. It is the case `ι = ℕ` of
`Submartingale.lintegral_iSup_le_rpow_le`, after taking `p`-th roots. -/
theorem maximal_ineq_Lp
    [IsFiniteMeasure μ] {𝒢 : Filtration ℕ m0} {f : ℕ → Ω → ℝ} {p : ℝ}
    (hsub : Submartingale f 𝒢 μ) (hnonneg : ∀ n ω, 0 ≤ f n ω)
    (hp : 1 < p) (n : ℕ) :
    eLpNorm (fun ω ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ f k ω)) (ENNReal.ofReal p) μ
      ≤ ENNReal.ofReal (p / (p - 1)) * eLpNorm (f n) (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hmax (ω : Ω) : ‖(Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k ↦ f k ω)‖ₑ = ⨆ k ≤ n, ENNReal.ofReal (f k ω) := by
    have h0 : 0 ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ f k ω) :=
      (hnonneg 0 ω).trans (Finset.le_sup' (fun k ↦ f k ω) (by simp))
    rw [Real.eNorm_of_nonneg h0,
      Finset.apply_sup'_eq_sup'_comp _ ENNReal.ofReal ENNReal.ofReal_max, Finset.sup'_eq_sup,
      Finset.sup_eq_iSup]
    simp
  have hfn (ω : Ω) : ‖f n ω‖ₑ = ENNReal.ofReal (f n ω) := Real.eNorm_of_nonneg (hnonneg n ω)
  have key := hsub.lintegral_iSup_le_rpow_le (fun k ω ↦ hnonneg k ω) n
    (fun _ ↦ continuous_of_discreteTopology.isRightContinuous) hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ofReal_ne_top
      (Finset.measurable_range_sup'' fun k _ ↦
        ((hsub.stronglyMeasurable k).mono (𝒢.le k)).measurable).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ofReal_ne_top
      ((hsub.stronglyMeasurable n).mono (𝒢.le n)).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  simp_rw [hmax, hfn]
  calc (∫⁻ ω, (⨆ k ≤ n, ENNReal.ofReal (f k ω)) ^ p ∂μ) ^ (1 / p)
      ≤ (ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ENNReal.ofReal (f n ω) ^ p ∂μ) ^ (1 / p) :=
        ENNReal.rpow_le_rpow key (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg (div_pos hp0 (by linarith)).le hp0.le,
          ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- Doob's L^p maximal inequality, Banach-valued martingale form.

For a Banach-valued martingale `f : ℕ → Ω → E` and `1 < p`,
`‖max_{k ≤ n} ‖f_k‖‖_{L^p} ≤ (p / (p - 1)) · ‖f_n‖_{L^p}`.

Derived from `MeasureTheory.maximal_ineq_Lp` by applying it to the non-negative
real-valued submartingale `‖f‖`. -/
theorem Martingale.eLpNorm_norm_runMax_le
    [IsFiniteMeasure μ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {𝒢 : Filtration ℕ m0} {f : ℕ → Ω → E} {p : ℝ}
    (hf : Martingale f 𝒢 μ) (hp : 1 < p) (n : ℕ) :
    eLpNorm (fun ω ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ ‖f k ω‖)) (ENNReal.ofReal p) μ
      ≤ ENNReal.ofReal (p / (p - 1)) * eLpNorm (f n) (ENNReal.ofReal p) μ := by
  have hsub := hf.submartingale_norm
  have hbound := maximal_ineq_Lp hsub (fun _ _ ↦ norm_nonneg _) hp n
  rwa [eLpNorm_norm (f n)
    ((hf.stronglyMeasurable n).mono (𝒢.le n)).aestronglyMeasurable] at hbound

/-! ## The `L^p` dominator of an `L^p`-bounded `ℕ`-indexed martingale

Doob's maximal inequality says the running max of `‖f‖` is controlled in `L^p`; monotone
convergence promotes that to the all-time envelope `⨆ₙ ‖fₙ‖`, which is therefore finite a.e.
and itself in `L^p`. That envelope dominates every `fₙ`, which is exactly the hypothesis
`uniformIntegrable_of_dominated_singleton` wants — so this is the bridge from an `L^p` bound
to uniform integrability, and it is the one producer Mathlib does not have (its
`unifIntegrable_of` family takes uniform integrability as input, not an `L^p` bound).

Stated once here for an abstract `f : ℕ → Ω → ℝ`. `L2MartingaleConvergence` uses it at `p = 2`
and `LpContinuousMartingaleConvergence` at the discrete sample of a continuous martingale;
both previously carried their own copy of this construction. The `Lᵖ` bound on the envelope
is the case `ι = ℕ` of Doob's inequality over all times,
`Martingale.lintegral_iSup_enorm_rpow_le`. -/

namespace LpDominator

variable {𝒢 : Filtration ℕ m0} {f : ℕ → Ω → ℝ} {p R : ℝ}

/-- The all-time envelope `⨆ₖ ‖f k ω‖ₑ`, in `ℝ≥0∞`. -/
noncomputable def enormSup (f : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ := ⨆ k : ℕ, ‖f k ω‖ₑ

lemma measurable_enormSup (hf : ∀ k, Measurable (f k)) : Measurable (enormSup f) :=
  Measurable.iSup fun k ↦ (hf k).eNorm

/-- Doob's Lᵖ inequality over all times for an `Lᵖ`-bounded `ℕ`-indexed martingale:
`∫⁻ (⨆ₖ ‖f k‖)^p ≤ ((p / (p - 1)) R)^p`, the case `ι = ℕ` of
`Martingale.lintegral_iSup_enorm_rpow_le`. -/
lemma lintegral_enormSup_rpow_le [IsFiniteMeasure μ] (hp : 1 < p) (hf : Martingale f 𝒢 μ)
    (hbound : ∀ n, eLpNorm (f n) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal R) :
    ∫⁻ ω, enormSup f ω ^ p ∂μ ≤ (ENNReal.ofReal (p / (p - 1)) * ENNReal.ofReal R) ^ p := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  refine (hf.lintegral_iSup_enorm_rpow_le
    (fun _ ↦ continuous_of_discreteTopology.isRightContinuous) hp).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ENNReal.ofReal_rpow_of_nonneg (div_pos hp0 (by linarith)).le hp0.le]
  refine mul_le_mul' le_rfl (iSup_le fun n ↦ ?_)
  have h := ENNReal.rpow_le_rpow (hbound n) hp0.le
  rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
      ((hf.stronglyMeasurable n).mono (𝒢.le n)).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
    ENNReal.rpow_one] at h

private lemma enormSup_rpow_lintegral_lt_top [IsFiniteMeasure μ] (hp : 1 < p)
    (hf : Martingale f 𝒢 μ)
    (hbound : ∀ n, eLpNorm (f n) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal R) :
    ∫⁻ ω, enormSup f ω ^ p ∂μ < ⊤ :=
  (lintegral_enormSup_rpow_le hp hf hbound).trans_lt <|
    ENNReal.rpow_lt_top_of_nonneg (lt_trans zero_lt_one hp).le
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

lemma enormSup_lt_top_ae [IsFiniteMeasure μ] (hp : 1 < p) (hf : Martingale f 𝒢 μ)
    (hbound : ∀ n, eLpNorm (f n) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal R) :
    ∀ᵐ ω ∂μ, enormSup f ω < ⊤ := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  filter_upwards [ae_lt_top ((measurable_enormSup fun k ↦
      ((hf.stronglyMeasurable k).mono (𝒢.le k)).measurable).pow_const p)
    (enormSup_rpow_lintegral_lt_top hp hf hbound).ne] with ω hω
  exact (ENNReal.rpow_lt_top_iff_of_pos hp_pos).mp hω

/-- The real-valued envelope `f*(ω) = (⨆ₖ ‖f k ω‖ₑ).toReal`. -/
noncomputable def dominator (f : ℕ → Ω → ℝ) (ω : Ω) : ℝ := (enormSup f ω).toReal

lemma measurable_dominator (hf : ∀ k, Measurable (f k)) : Measurable (dominator f) :=
  (measurable_enormSup hf).ennreal_toReal

omit m0 in
/-- The real-valued envelope dominates the sequence at every point where the sequence is
bounded. -/
lemma norm_le_dominator_of_bddAbove {ω : Ω} (h : BddAbove (range fun n ↦ ‖f n ω‖₊)) (n : ℕ) :
    ‖f n ω‖ ≤ dominator f ω := by
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono (ENNReal.iSup_coe_lt_top.2 h).ne (le_iSup (fun k : ℕ ↦ ‖f k ω‖ₑ) n)

lemma dominator_memLp [IsFiniteMeasure μ] (hp : 1 < p) (hf : Martingale f 𝒢 μ)
    (hbound : ∀ n, eLpNorm (f n) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal R) :
    MemLp (dominator f) (ENNReal.ofReal p) μ := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hmeas : AEStronglyMeasurable (dominator f) μ :=
    (measurable_dominator fun k ↦
      ((hf.stronglyMeasurable k).mono (𝒢.le k)).measurable).aestronglyMeasurable
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp_pos]) ENNReal.ofReal_ne_top
    hmeas, ENNReal.toReal_ofReal hp_pos.le]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (lt_of_le_of_lt ?_
    (enormSup_rpow_lintegral_lt_top hp hf hbound)).ne
  refine lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow ?_ hp_pos.le
  rw [dominator, Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

lemma norm_le_dominator [IsFiniteMeasure μ] (hp : 1 < p) (hf : Martingale f 𝒢 μ)
    (hbound : ∀ n, eLpNorm (f n) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal R) (n : ℕ) :
    ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ dominator f ω := by
  filter_upwards [enormSup_lt_top_ae hp hf hbound] with ω hlt
  exact norm_le_dominator_of_bddAbove (ENNReal.iSup_coe_lt_top.1 hlt) n

end LpDominator

end MeasureTheory
