/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.Jumps.JumpDiffusionEsscher

/-!
# The Esscher parameter with and without a Gaussian part

Let `κ` be the Laplace exponent of a jump-diffusion with drift `b`, volatility `σ`, jump rate `Λ`
and jump law `ν`, and let `ν` have exponential moments of every order. A number `θ` with
`κ (1 + θ) - κ θ = r` is an Esscher parameter for the interest rate `r`. If `σ ≠ 0`, there is
exactly one (`existsUnique_esscher`). If `σ = 0`, there is exactly one for every `r` if and only if
there are jumps of both signs. With jumps of one sign only, there is one for the `r` on one side of
`b`: for `r > b` if the jumps are upward, for `r < b` if they are downward.

The reason is the formula `κ (1 + θ) - κ θ = b + σ² / 2 + σ² θ + Λ ∫ e^{θ x} (eˣ - 1) dν`. The
integral increases with `θ`, strictly if there are jumps other than `0`
(`strictMonoOn_integral_exp_one_add_sub`). Upward jumps make it tend
to `+∞` at `+∞`, and without them it tends to `0` there. Downward jumps make it tend to `-∞` at
`-∞`, and without them it tends to `0` there.

## Main results

* `tendsto_integral_exp_one_add_sub_atTop`, `tendsto_integral_exp_one_add_sub_atBot`,
  `tendsto_integral_exp_one_add_sub_atTop_zero`, `tendsto_integral_exp_one_add_sub_atBot_zero`:
  the jump part of the Esscher map at `+∞` and `-∞`, with and without jumps in this direction.
* `exists_esscher_iff`, `existsUnique_esscher_iff`: when a given interest rate has an Esscher
  parameter, and when it has exactly one.
* `forall_existsUnique_esscher_iff`: every interest rate has exactly one Esscher parameter if and
  only if `σ ≠ 0` or there are jumps of both signs.

## References

* [H. U. Gerber and E. S. W. Shiu, *Option pricing by Esscher transforms*][GerberShiu1994]
* [R. Cont and P. Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]

## Tags

Esscher parameter, Esscher transform, pure jump model, compound Poisson process, Laplace exponent,
MSC 91G20, MSC 60G51, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology

variable {ν : Measure ℝ}

/-- The jump part of the Esscher map as one integral, for a law `ν` of the jumps with exponential
moments of every order. -/
theorem integral_exp_one_add_sub_eq (hν : ∀ u, Integrable (fun x ↦ rexp (u * x)) ν) (θ : ℝ) :
    ∫ x, rexp ((1 + θ) * x) ∂ν - ∫ x, rexp (θ * x) ∂ν = ∫ x, rexp (θ * x) * (rexp x - 1) ∂ν := by
  rw [← integral_sub (hν _) (hν _)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [add_mul, one_mul, Real.exp_add]
  ring

/-- `e^{θ x} (eˣ - 1)` is integrable if `ν` has exponential moments of every order. -/
theorem integrable_exp_mul_exp_sub_one (hν : ∀ u, Integrable (fun x ↦ rexp (u * x)) ν)
    (θ : ℝ) : Integrable (fun x ↦ rexp (θ * x) * (rexp x - 1)) ν := by
  refine ((hν (1 + θ)).sub (hν θ)).congr (.of_forall fun x ↦ ?_)
  simp only [Pi.sub_apply, add_mul, one_mul, Real.exp_add]
  ring

/-- **Upward jumps** make the jump part of the Esscher map tend to `+∞` at `+∞`, for a law `ν` of
the jumps with exponential moments of every order. -/
theorem tendsto_integral_exp_one_add_sub_atTop (hν : ∀ u, Integrable (fun x ↦ rexp (u * x)) ν)
    (hpos : 0 < ν (Ioi 0)) :
    Tendsto (fun θ ↦ ∫ x, rexp ((1 + θ) * x) ∂ν - ∫ x, rexp (θ * x) ∂ν) atTop atTop := by
  have : IsFiniteMeasure ν := by
    simpa [integrable_const_iff] using hν 0
  obtain ⟨δ, hδ, hνδ⟩ : ∃ δ > 0, 0 < ν (Ici δ) := by
    by_contra! h
    refine hpos.ne' (measure_mono_null (t := ⋃ n : ℕ, Ici (1 / ((n : ℝ) + 1))) (fun x hx ↦ ?_)
      (measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.1 (h _ (by positivity))))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (mem_Ioi.1 hx)
    exact mem_iUnion.2 ⟨n, hn.le⟩
  have hbound (θ : ℝ) (hθ : 0 ≤ θ) :
      -ν.real univ + θ * (δ ^ 2 * ν.real (Ici δ))
        ≤ ∫ x, rexp ((1 + θ) * x) ∂ν - ∫ x, rexp (θ * x) ∂ν := by
    have h1 : -ν.real univ + θ * (δ ^ 2 * ν.real (Ici δ))
        = ∫ x, (-1 + (Ici δ).indicator (fun _ ↦ θ * δ ^ 2) x) ∂ν := by
      rw [integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Ici),
        integral_indicator_const _ measurableSet_Ici, integral_const]
      simp only [smul_eq_mul]
      ring
    rw [h1, integral_exp_one_add_sub_eq hν]
    refine integral_mono ((integrable_const _).add
      ((integrable_const _).indicator measurableSet_Ici)) (integrable_exp_mul_exp_sub_one hν θ)
      fun x ↦ ?_
    by_cases hx : x ∈ Ici δ
    · have h2 : δ ≤ rexp x - 1 := by linarith [Real.add_one_le_exp x, mem_Ici.1 hx]
      have h3 : θ * δ ≤ rexp (θ * x) :=
        (mul_le_mul_of_nonneg_left (mem_Ici.1 hx) hθ).trans
          (by linarith [Real.add_one_le_exp (θ * x)])
      simp only [indicator_of_mem hx]
      nlinarith [mul_le_mul h3 h2 hδ.le (Real.exp_pos _).le]
    · simp only [indicator_of_notMem hx, add_zero]
      rcases le_total 0 x with h2 | h2
      · exact (by norm_num : (-1 : ℝ) ≤ 0).trans
          (mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (Real.one_le_exp h2)))
      · nlinarith [Real.exp_pos (θ * x), Real.exp_pos x,
          Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hθ h2)]
  refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono hbound)
    (tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const ?_))
  exact mul_pos (by positivity) (ENNReal.toReal_pos hνδ.ne' (measure_ne_top _ _))

/-- **Reflection of the jumps.** The jump part of the Esscher map at `θ` is minus the jump part at
`-1 - θ` for the reflected jumps. -/
theorem integral_exp_one_add_sub_eq_neg (ν : Measure ℝ) (θ : ℝ) :
    ∫ x, rexp ((1 + θ) * x) ∂ν - ∫ x, rexp (θ * x) ∂ν
      = -(∫ x, rexp ((1 + (-1 - θ)) * x) ∂(ν.map Neg.neg)
        - ∫ x, rexp ((-1 - θ) * x) ∂(ν.map Neg.neg)) := by
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop), neg_sub]
  congr 3 <;> ext x <;> ring_nf

/-- **Downward jumps** make the jump part of the Esscher map tend to `-∞` at `-∞`, for a law `ν` of
the jumps with exponential moments of every order. -/
theorem tendsto_integral_exp_one_add_sub_atBot (hν : ∀ u, Integrable (fun x ↦ rexp (u * x)) ν)
    (hneg : 0 < ν (Iio 0)) :
    Tendsto (fun θ ↦ ∫ x, rexp ((1 + θ) * x) ∂ν - ∫ x, rexp (θ * x) ∂ν) atBot atBot := by
  have hν' (u : ℝ) : Integrable (fun x ↦ rexp (u * x)) (ν.map Neg.neg) := by
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def, mul_neg, neg_mul] using hν (-u)
  have h1 := tendsto_integral_exp_one_add_sub_atTop hν' (by
    rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    simpa using hneg)
  simp only [integral_exp_one_add_sub_eq_neg ν]
  exact tendsto_neg_atTop_atBot.comp
    (h1.comp (tendsto_atTop_add_const_left _ (-1) tendsto_neg_atBot_atTop))

/-- **Without downward jumps** the jump part of the Esscher map tends to `0` at `-∞`, for a law `ν`
of the jumps with exponential moments of every order. -/
theorem tendsto_integral_exp_one_add_sub_atBot_zero
    (hν : ∀ u, Integrable (fun x ↦ rexp (u * x)) ν) (hneg : ν (Iio 0) = 0) :
    Tendsto (fun θ ↦ ∫ x, rexp ((1 + θ) * x) ∂ν - ∫ x, rexp (θ * x) ∂ν) atBot (𝓝 0) := by
  simp only [integral_exp_one_add_sub_eq hν]
  have h0 := measure_eq_zero_iff_ae_notMem.1 hneg
  rw [← integral_zero ℝ ℝ (μ := ν)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ rexp x - 1)
    (.of_forall fun θ ↦ by fun_prop) ?_ ?_ ?_
  · filter_upwards [eventually_le_atBot 0] with θ hθ
    filter_upwards [h0] with x hx
    have hx' : 0 ≤ x := not_lt.1 hx
    have h1 : 0 ≤ rexp x - 1 := sub_nonneg.2 (Real.one_le_exp hx')
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le h1)]
    exact mul_le_of_le_one_left h1 (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hθ hx'))
  · simpa using integrable_exp_mul_exp_sub_one hν 0
  · filter_upwards [h0] with x hx
    rcases (not_lt.1 hx : 0 ≤ x).eq_or_lt with rfl | hx'
    · simp
    · simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const hx')).mul_const
        (rexp x - 1)

/-- **Without upward jumps** the jump part of the Esscher map tends to `0` at `+∞`, for a law `ν` of
the jumps with exponential moments of every order. -/
theorem tendsto_integral_exp_one_add_sub_atTop_zero
    (hν : ∀ u, Integrable (fun x ↦ rexp (u * x)) ν) (hpos : ν (Ioi 0) = 0) :
    Tendsto (fun θ ↦ ∫ x, rexp ((1 + θ) * x) ∂ν - ∫ x, rexp (θ * x) ∂ν) atTop (𝓝 0) := by
  have hν' (u : ℝ) : Integrable (fun x ↦ rexp (u * x)) (ν.map Neg.neg) := by
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def, mul_neg, neg_mul] using hν (-u)
  have h1 := tendsto_integral_exp_one_add_sub_atBot_zero hν' (by
    rw [Measure.map_apply measurable_neg measurableSet_Iio]
    simpa using hpos)
  simp only [integral_exp_one_add_sub_eq_neg ν]
  rw [← neg_zero]
  exact (h1.comp (tendsto_atBot_add_const_left _ (-1) tendsto_neg_atTop_atBot)).neg

/-- **When an interest rate has an Esscher parameter.** Let the jump law `ν` have exponential
moments of every order. Some `θ` satisfies `κ (1 + θ) - κ θ = r` if and only if one of three cases
holds: there is a Gaussian part, `σ ≠ 0`; or there are no jumps and `r = b`; or there are jumps, and
they make up for the difference between `r` and `b`: there are downward jumps or `b < r`, and there
are upward jumps or `r < b`. -/
theorem exists_esscher_iff (b σ r : ℝ) (Λ : ℝ≥0) (hν : ∀ u, Integrable (fun x ↦ rexp (u * x)) ν) :
    (∃ θ, jumpDiffusionExponent b σ Λ ν (1 + θ) - jumpDiffusionExponent b σ Λ ν θ = r) ↔
      σ ≠ 0 ∨ (r = b ∧ (Λ = 0 ∨ ν {0}ᶜ = 0)) ∨
        0 < Λ ∧ (0 < ν (Iio 0) ∨ b < r) ∧ (0 < ν (Ioi 0) ∨ r < b) := by
  rcases ne_or_eq σ 0 with hσ | rfl
  · simp only [hσ, ne_eq, not_false_eq_true, true_or, iff_true]
    exact (existsUnique_esscher b σ r hσ Λ hν).exists
  set g : ℝ → ℝ := fun θ ↦ ∫ x, rexp ((1 + θ) * x) ∂ν - ∫ x, rexp (θ * x) ∂ν
  have hF (θ : ℝ) : jumpDiffusionExponent b 0 Λ ν (1 + θ) - jumpDiffusionExponent b 0 Λ ν θ
      = b + Λ * g θ := by
    rw [jumpDiffusionExponent_one_add_sub]
    ring
  have hzero (h : ν {0}ᶜ = 0) (θ : ℝ) : g θ = 0 := integral_exp_one_add_sub_eq_zero h θ
  have hor (A : Set ℝ) : 0 < ν A ∨ ν A = 0 := (eq_zero_or_pos (a := ν A)).symm
  have hmono (h : ν {0}ᶜ ≠ 0) : StrictMono g := fun _ _ hθ ↦
    strictMonoOn_integral_exp_one_add_sub h ⟨hν _, hν _⟩ ⟨hν _, hν _⟩ hθ
  simp only [hF, ne_eq, not_true_eq_false, false_or]
  constructor
  · rintro ⟨θ, hθ⟩
    rcases eq_or_ne (ν {0}ᶜ) 0 with h0 | h0
    · exact .inl ⟨by simpa [hzero h0] using hθ.symm, .inr h0⟩
    rcases Λ.2.eq_or_lt with hΛ | hΛ
    · have hΛ' : Λ = 0 := NNReal.coe_eq_zero.1 hΛ.symm
      exact .inl ⟨by simpa [hΛ'] using hθ.symm, .inl hΛ'⟩
    refine .inr ⟨NNReal.coe_pos.1 hΛ, ?_, ?_⟩
    · refine (hor (Iio 0)).imp_right fun h1 ↦ ?_
      have h2 := (hmono h0).monotone.le_of_tendsto
        (tendsto_integral_exp_one_add_sub_atBot_zero hν h1) (θ - 1)
      have h3 : 0 < Λ * g θ := mul_pos hΛ (h2.trans_lt (hmono h0 (sub_one_lt θ)))
      linarith
    · refine (hor (Ioi 0)).imp_right fun h1 ↦ ?_
      have h2 := (hmono h0).monotone.ge_of_tendsto
        (tendsto_integral_exp_one_add_sub_atTop_zero hν h1) (θ + 1)
      have h3 : Λ * g θ < 0 :=
        mul_neg_of_pos_of_neg hΛ ((hmono h0 (lt_add_one θ)).trans_le h2)
      linarith
  · rintro (⟨rfl, h⟩ | ⟨hΛ, h1, h2⟩)
    · rcases h with rfl | h
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hzero h]⟩
    have hΛ' : (0 : ℝ) < Λ := NNReal.coe_pos.2 hΛ
    have hκ := continuous_jumpDiffusionExponent b 0 Λ hν
    have hcont : Continuous fun θ ↦ b + Λ * g θ := by
      simp only [← hF]
      exact (hκ.comp (continuous_const.add continuous_id)).sub hκ
    have h3 : ∃ θ, b + Λ * g θ ≤ r := by
      rcases hor (Iio 0) with h4 | h4
      · exact ((tendsto_atBot_add_const_left _ b ((tendsto_integral_exp_one_add_sub_atBot hν
          h4).const_mul_atBot hΛ')).eventually_le_atBot r).exists
      · have h5 := ((tendsto_integral_exp_one_add_sub_atBot_zero hν h4).const_mul
          (Λ : ℝ)).const_add b
        rw [mul_zero, add_zero] at h5
        exact (h5.eventually_le_const (h1.resolve_left h4.not_gt)).exists
    have h4 : ∃ θ, r ≤ b + Λ * g θ := by
      rcases hor (Ioi 0) with h4 | h4
      · exact ((tendsto_atTop_add_const_left _ b ((tendsto_integral_exp_one_add_sub_atTop hν
          h4).const_mul_atTop hΛ')).eventually_ge_atTop r).exists
      · have h5 := ((tendsto_integral_exp_one_add_sub_atTop_zero hν h4).const_mul
          (Λ : ℝ)).const_add b
        rw [mul_zero, add_zero] at h5
        exact (h5.eventually_const_le (h2.resolve_left h4.not_gt)).exists
    exact mem_range_of_exists_le_of_exists_ge hcont h3 h4

/-- **When an interest rate has exactly one Esscher parameter.** Let the jump law `ν` have
exponential moments of every order. Exactly one `θ` satisfies `κ (1 + θ) - κ θ = r` if and only if
there is a Gaussian part, `σ ≠ 0`, or there are jumps which make up for the difference between `r`
and `b`: downward jumps or `b < r`, and upward jumps or `r < b`. In the remaining case of
`exists_esscher_iff`, no jumps and `r = b`, every `θ` is a parameter. -/
theorem existsUnique_esscher_iff (b σ r : ℝ) (Λ : ℝ≥0)
    (hν : ∀ u, Integrable (fun x ↦ rexp (u * x)) ν) :
    (∃! θ, jumpDiffusionExponent b σ Λ ν (1 + θ) - jumpDiffusionExponent b σ Λ ν θ = r) ↔
      σ ≠ 0 ∨ 0 < Λ ∧ (0 < ν (Iio 0) ∨ b < r) ∧ (0 < ν (Ioi 0) ∨ r < b) := by
  rcases ne_or_eq σ 0 with hσ | rfl
  · simp only [hσ, ne_eq, not_false_eq_true, true_or, iff_true]
    exact existsUnique_esscher b σ r hσ Λ hν
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases (exists_esscher_iff b 0 r Λ hν).1 h.exists with h1 | ⟨rfl, h1⟩ | h1
    · exact .inl h1
    · -- without jumps `0` and `1` are both parameters
      have h2 (θ : ℝ) : jumpDiffusionExponent r 0 Λ ν (1 + θ) - jumpDiffusionExponent r 0 Λ ν θ
          = r := by
        rw [jumpDiffusionExponent_one_add_sub]
        rcases h1 with rfl | h1
        · simp
        · rw [integral_exp_one_add_sub_eq_zero h1]
          simp
      exact absurd (h.unique (h2 0) (h2 1)) zero_ne_one
    · exact .inr h1
  · obtain ⟨hΛ, h1, h2⟩ := h.resolve_left (not_not.2 rfl)
    have h0 : ν {0}ᶜ ≠ 0 := fun h0 ↦ by
      have h3 : ν (Iio 0) = 0 := measure_mono_null (fun x hx ↦ (mem_Iio.1 hx).ne) h0
      have h4 : ν (Ioi 0) = 0 := measure_mono_null (fun x hx ↦ (mem_Ioi.1 hx).ne') h0
      exact lt_asymm (h1.resolve_left h3.not_gt) (h2.resolve_left h4.not_gt)
    obtain ⟨θ, hθ⟩ := (exists_esscher_iff b 0 r Λ hν).2 (.inr (.inr ⟨hΛ, h1, h2⟩))
    refine ⟨θ, hθ, fun θ' hθ' ↦ (strictMonoOn_integral_exp_one_add_sub h0).injOn
      ⟨hν _, hν _⟩ ⟨hν _, hν _⟩ ?_⟩
    have h3 := hθ'.trans hθ.symm
    rw [jumpDiffusionExponent_one_add_sub, jumpDiffusionExponent_one_add_sub] at h3
    exact mul_left_cancel₀ (NNReal.coe_pos.2 hΛ).ne' (by linarith)

/-- **When every interest rate has an Esscher parameter.** Let the jump law `ν` have exponential
moments of every order. For every `r` exactly one `θ` satisfies `κ (1 + θ) - κ θ = r`, if and only
if there is a Gaussian part, `σ ≠ 0`, or there are jumps of both signs: `Λ > 0`, and `ν` charges the
positive and the negative numbers. -/
theorem forall_existsUnique_esscher_iff (b σ : ℝ) (Λ : ℝ≥0)
    (hν : ∀ u, Integrable (fun x ↦ rexp (u * x)) ν) :
    (∀ r, ∃! θ, jumpDiffusionExponent b σ Λ ν (1 + θ) - jumpDiffusionExponent b σ Λ ν θ = r) ↔
      σ ≠ 0 ∨ 0 < Λ ∧ 0 < ν (Ioi 0) ∧ 0 < ν (Iio 0) := by
  simp only [existsUnique_esscher_iff b σ _ Λ hν]
  refine ⟨fun h ↦ or_iff_not_imp_left.2 fun hσ ↦ ?_, fun h r ↦ h.imp_right fun h1 ↦
    ⟨h1.1, .inl h1.2.2, .inl h1.2.1⟩⟩
  obtain ⟨hΛ, h1, -⟩ := (h b).resolve_left hσ
  obtain ⟨-, -, h2⟩ := (h b).resolve_left hσ
  exact ⟨hΛ, h2.resolve_right (lt_irrefl b), h1.resolve_right (lt_irrefl b)⟩

end MathFinLib
