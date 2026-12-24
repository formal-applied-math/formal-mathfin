/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Bounds by the relative entropy, and for it

Relative entropy controls the distance of two laws and the expectations under one of them. In the
other direction a bound of the density gives a bound of the entropy.

* **Distance.** If `Q` has finite relative entropy with respect to `Q'`, then the `L¹` distance of
  their densities with respect to any reference measure is at most `2 √H(Q | Q')`. The constant is
  not the best one (Pinsker's inequality has `√2` in place of `2`), but the proof is a pointwise
  inequality, `(√x - 1)² ≤ x log x + 1 - x`, and the bound is enough to turn small entropies into
  convergence of densities.
* **Expectations.** If `exp Φ` is integrable under `M`, then the expectation of `Φ` under a law `Q`
  is at most `H(Q | M) + log ∫ exp Φ ∂M`, with equality only for the tilted law `M.tilted Φ`. This
  is the easy half of the Donsker-Varadhan formula: the gap is `H(Q | M.tilted Φ)`. In particular
  the positive part of such a `Φ` is integrable under every law of finite entropy. The entropic risk
  measure is this bound with a scale, see `integral_sub_inv_mul_klDiv_le_entropicRisk`.
* **Chain rule.** `dQ/dR = dQ/dQ' · dQ'/dR` gives the expectation of `log (dQ'/dR)` under a law `Q`
  other than `Q'` as a difference of two entropies.
* **Density.** If `dQ/dP ≤ D`, then `H(Q | P)` is at most the mean of `log⁺ D` under `Q`. If
  `dQ/dQ'` is bounded and `H(Q' | R)` is finite, then `H(Q | R)` is finite.

## Main results

* `integral_abs_rnDeriv_sub_le`: `∫ |dQ/dM - dQ'/dM| ∂M ≤ 2 √H(Q | Q')`.
* `toReal_klDiv_tilted_right`: `H(Q | M.tilted Φ) = H(Q | M) - ∫ Φ ∂Q + log ∫ exp Φ ∂M`.
* `integral_le_toReal_klDiv_add_log`, `integral_eq_toReal_klDiv_add_log_iff`: the bound on
  expectations and its equality case.
* `integrable_max_zero_of_klDiv_ne_top`, `integral_max_zero_le_toReal_klDiv_add_log`: the positive
  part of a function with an exponential moment, under a law of finite entropy.
* `integrable_of_klDiv_ne_top_of_exp_mul`: a function with an exponential moment of each sign under
  `M` is integrable under every law of finite entropy with respect to `M`.
* `llr_add_llr`: the chain rule for log-likelihood ratios.
* `integrable_llr_of_klDiv_ne_top`, `integral_llr_eq_toReal_klDiv_sub`: if `H(Q | R)` and
  `H(Q | Q')` are finite, `log (dQ'/dR)` is `Q`-integrable with expectation `H(Q | R) - H(Q | Q')`.
* `klDiv_le_lintegral_posLog`: the bound of the entropy by a bound of the density.
* `klDiv_ne_top_of_le_smul`: a law with a bounded density relative to a law of finite entropy.

## References

* [M. D. Donsker and S. R. S. Varadhan, *Asymptotic evaluation of certain Markov process
  expectations for large time, I*][DonskerVaradhan1975]
* [I. Csiszár, *I-divergence geometry of probability distributions and minimization
  problems*][Csiszar1975]

## Tags

relative entropy, Kullback-Leibler divergence, Hellinger distance, Pinsker's inequality,
Donsker-Varadhan formula, log-likelihood ratio, chain rule, MSC 94A17, MSC 60E15
-/

@[expose] public section

open MeasureTheory InformationTheory Real Set
open scoped ENNReal

namespace MathFinLib

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q Q' R M : Measure Ω} {Φ : Ω → ℝ}

/-! ### Entropy bounds the distance of densities -/

/-- The integrand of the squared Hellinger distance is at most the integrand of the entropy. -/
theorem sq_sqrt_sub_one_le_klFun {x : ℝ} (hx : 0 ≤ x) : (√x - 1) ^ 2 ≤ klFun x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [klFun_zero]
  · have hs : 0 < √x := sqrt_pos.2 hx
    have hsq : √x ^ 2 = x := sq_sqrt hx.le
    have hlog : log x = 2 * log √x := by rw [← log_rpow hs]; norm_num [hsq]
    have h := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hs) (sq_nonneg √x)
    have h' : √x ^ 2 * (1 - (√x)⁻¹) = √x ^ 2 - √x := by field_simp
    rw [klFun_apply, hlog]
    rw [h', hsq] at h
    nlinarith

/-- **Entropy bounds the `L¹` distance of densities.** For two laws `Q` and `Q'` and any σ-finite
reference measure `M`, `∫ |dQ/dM - dQ'/dM| ∂M ≤ 2 √H(Q | Q')`. Absolute continuity with respect to
`M` is not needed: the absolutely continuous parts are not further apart than the laws. -/
theorem integral_abs_rnDeriv_sub_le [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    [SigmaFinite M] (h : klDiv Q Q' ≠ ∞) :
    ∫ ω, |(Q.rnDeriv M ω).toReal - (Q'.rnDeriv M ω).toReal| ∂M ≤ 2 * √(klDiv Q Q').toReal := by
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.1 h
  set x : Ω → ℝ := fun ω ↦ (Q.rnDeriv Q' ω).toReal with hx
  have hx0 (ω : Ω) : 0 ≤ x ω := ENNReal.toReal_nonneg
  have hxi : Integrable x Q' := Measure.integrable_toReal_rnDeriv
  have hki : Integrable (fun ω ↦ klFun (x ω)) Q' := (integrable_klFun_rnDeriv_iff hac).2 hllr
  have hK : ∫ ω, klFun (x ω) ∂Q' = (klDiv Q Q').toReal :=
    (toReal_klDiv_eq_integral_klFun hac).symm
  have hdi : Integrable (fun ω ↦ |x ω - 1|) Q' := (hxi.sub (integrable_const 1)).abs
  -- the reference measure `M` sees at most what `Q'` sees
  have hM : ∫ ω, |(Q.rnDeriv M ω).toReal - (Q'.rnDeriv M ω).toReal| ∂M ≤
      ∫ ω, |x ω - 1| ∂Q' := by
    calc ∫ ω, |(Q.rnDeriv M ω).toReal - (Q'.rnDeriv M ω).toReal| ∂M
        = ∫ ω, (Q'.rnDeriv M ω).toReal • |x ω - 1| ∂M := by
          refine integral_congr_ae ?_
          filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := M) hac] with ω hω
          rw [← hω, Pi.mul_apply, ENNReal.toReal_mul, smul_eq_mul, hx,
            ← abs_of_nonneg (ENNReal.toReal_nonneg (a := Q'.rnDeriv M ω)), ← abs_mul,
            abs_of_nonneg (ENNReal.toReal_nonneg (a := Q'.rnDeriv M ω))]
          ring_nf
      _ = ∫ ω, |x ω - 1| ∂(M.withDensity (Q'.rnDeriv M)) :=
          (integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
            (Measure.rnDeriv_lt_top _ _) _).symm
      _ ≤ ∫ ω, |x ω - 1| ∂Q' :=
          integral_mono_measure (Measure.withDensity_rnDeriv_le _ _)
            (ae_of_all _ fun _ ↦ abs_nonneg _) hdi
  refine hM.trans (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  -- `|x - 1| = |√x - 1| (√x + 1)`, and the arithmetic-geometric mean inequality with weight `s`
  set K := (klDiv Q Q').toReal
  set s := √K + ε with hs
  have hsK : √K ≤ s := by linarith
  have hs0 : 0 < s := by positivity
  have hpt (ω : Ω) : |x ω - 1| ≤ s⁻¹ * klFun (x ω) + s / 2 * (x ω + 1) := by
    have hq : √(x ω) ^ 2 = x ω := sq_sqrt (hx0 ω)
    have h1 : |x ω - 1| = |√(x ω) - 1| * (√(x ω) + 1) := by
      rw [← abs_of_nonneg (a := √(x ω) + 1) (by positivity), ← abs_mul]
      congr 1
      linear_combination -hq
    have h2 : |√(x ω) - 1| ^ 2 ≤ klFun (x ω) := by
      rw [sq_abs]
      exact sq_sqrt_sub_one_le_klFun (hx0 ω)
    have h3 : (√(x ω) + 1) ^ 2 ≤ 2 * (x ω + 1) := by nlinarith [sq_nonneg (√(x ω) - 1)]
    have h4 : |√(x ω) - 1| * (√(x ω) + 1) ≤
        s⁻¹ * |√(x ω) - 1| ^ 2 + s / 4 * (√(x ω) + 1) ^ 2 := by
      have h5 : s⁻¹ * |√(x ω) - 1| ^ 2 + s / 4 * (√(x ω) + 1) ^ 2 -
          |√(x ω) - 1| * (√(x ω) + 1) =
          s⁻¹ * (|√(x ω) - 1| - s / 2 * (√(x ω) + 1)) ^ 2 := by field_simp; ring
      have h6 : 0 ≤ s⁻¹ * (|√(x ω) - 1| - s / 2 * (√(x ω) + 1)) ^ 2 := by positivity
      linarith
    rw [h1]
    refine h4.trans (add_le_add (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hs0.le)) ?_)
    calc s / 4 * (√(x ω) + 1) ^ 2 ≤ s / 4 * (2 * (x ω + 1)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = s / 2 * (x ω + 1) := by ring
  have hx1 : ∫ ω, x ω ∂Q' = 1 := by
    rw [hx, Measure.integral_toReal_rnDeriv hac, probReal_univ]
  have hxi1 : Integrable (fun ω ↦ s / 2 * (x ω + 1)) Q' :=
    (hxi.add (integrable_const 1)).const_mul _
  calc ∫ ω, |x ω - 1| ∂Q'
      ≤ ∫ ω, (s⁻¹ * klFun (x ω) + s / 2 * (x ω + 1)) ∂Q' :=
        integral_mono hdi ((hki.const_mul _).add hxi1) hpt
    _ = s⁻¹ * K + s := by
        rw [integral_add (hki.const_mul _) hxi1, integral_const_mul, integral_const_mul, hK,
          integral_add hxi (integrable_const 1), hx1, integral_const, probReal_univ, one_smul]
        ring
    _ ≤ √K + s := by
        gcongr
        rw [inv_mul_le_iff₀ hs0]
        calc K = √K * √K := (mul_self_sqrt ENNReal.toReal_nonneg).symm
          _ ≤ s * √K := mul_le_mul_of_nonneg_right hsK (sqrt_nonneg _)
    _ = 2 * √K + ε := by rw [hs]; ring

/-! ### Entropy bounds expectations -/

/-- A law of finite entropy with respect to `M` has finite entropy with respect to an exponential
tilt of `M` by a `Q`-integrable function. -/
theorem klDiv_tilted_right_ne_top [IsFiniteMeasure Q] [SigmaFinite M] (h : klDiv Q M ≠ ∞)
    (hΦ : Integrable Φ Q) (hexp : Integrable (fun ω ↦ exp (Φ ω)) M) : klDiv Q (M.tilted Φ) ≠ ∞ :=
  have ⟨hac, hllr⟩ := klDiv_ne_top_iff.1 h
  klDiv_ne_top (hac.trans (absolutelyContinuous_tilted hexp))
    (integrable_llr_tilted_right hac hΦ hllr hexp)

/-- If the tilted measure is not zero, the exponential is integrable. -/
theorem integrable_exp_of_tilted_ne_zero (h : M.tilted Φ ≠ 0) :
    Integrable (fun ω ↦ exp (Φ ω)) M :=
  by_contra fun hn ↦ h (tilted_of_not_integrable hn)

section Expectations

variable [IsProbabilityMeasure Q] [IsProbabilityMeasure M]

/-- **Entropy with respect to a tilted law**:
`H(Q | M.tilted Φ) = H(Q | M) - ∫ Φ ∂Q + log ∫ exp Φ ∂M`. -/
theorem toReal_klDiv_tilted_right (h : klDiv Q M ≠ ∞) (hΦ : Integrable Φ Q)
    (hexp : Integrable (fun ω ↦ exp (Φ ω)) M) :
    (klDiv Q (M.tilted Φ)).toReal =
      (klDiv Q M).toReal - ∫ ω, Φ ω ∂Q + log (∫ ω, exp (Φ ω) ∂M) := by
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.1 h
  have : IsProbabilityMeasure (M.tilted Φ) := isProbabilityMeasure_tilted hexp
  rw [toReal_klDiv_of_measure_eq (hac.trans (absolutelyContinuous_tilted hexp))
      (by rw [measure_univ, measure_univ]),
    toReal_klDiv_of_measure_eq hac (by rw [measure_univ, measure_univ]),
    integral_llr_tilted_right hac hΦ hexp hllr]

/-- **The easy half of the Donsker-Varadhan formula.** An expectation under `Q` is at most the
entropy of `Q` with respect to `M` plus the logarithm of the exponential moment under `M`. -/
theorem integral_le_toReal_klDiv_add_log (h : klDiv Q M ≠ ∞) (hΦ : Integrable Φ Q)
    (hexp : Integrable (fun ω ↦ exp (Φ ω)) M) :
    ∫ ω, Φ ω ∂Q ≤ (klDiv Q M).toReal + log (∫ ω, exp (Φ ω) ∂M) := by
  have h0 : 0 ≤ (klDiv Q (M.tilted Φ)).toReal := ENNReal.toReal_nonneg
  rw [toReal_klDiv_tilted_right h hΦ hexp] at h0
  linarith

/-- Equality in the bound on expectations holds only for the tilted law. -/
theorem integral_eq_toReal_klDiv_add_log_iff (h : klDiv Q M ≠ ∞) (hΦ : Integrable Φ Q)
    (hexp : Integrable (fun ω ↦ exp (Φ ω)) M) :
    ∫ ω, Φ ω ∂Q = (klDiv Q M).toReal + log (∫ ω, exp (Φ ω) ∂M) ↔ Q = M.tilted Φ := by
  have : IsProbabilityMeasure (M.tilted Φ) := isProbabilityMeasure_tilted hexp
  have h0 : (klDiv Q (M.tilted Φ)).toReal = 0 ↔ Q = M.tilted Φ := by
    rw [ENNReal.toReal_eq_zero_iff, or_iff_left (klDiv_tilted_right_ne_top h hΦ hexp),
      klDiv_eq_zero_iff]
  rw [← h0, toReal_klDiv_tilted_right h hΦ hexp]
  constructor <;> intro H <;> linarith

end Expectations

/-- **Young's inequality for the entropy**: `x y ≤ (x log x + 1 - x) + (exp y - 1)`. -/
theorem mul_le_klFun_add_exp_sub_one {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    x * y ≤ klFun x + (exp y - 1) := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [klFun_zero]
    linarith [exp_pos y]
  · have h := mul_le_mul_of_nonneg_left (add_one_le_exp (y - log x)) hx.le
    rw [exp_sub, exp_log hx, mul_div_cancel₀ _ hx.ne'] at h
    rw [klFun_apply]
    linarith

/-- If `exp Φ` is integrable under `M`, the positive part of `Φ` is integrable under every measure
of finite entropy with respect to `M`. -/
theorem integrable_max_zero_of_klDiv_ne_top [IsFiniteMeasure Q] [IsFiniteMeasure M]
    (h : klDiv Q M ≠ ∞) (hexp : Integrable (fun ω ↦ exp (Φ ω)) M) :
    Integrable (fun ω ↦ max (Φ ω) 0) Q := by
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.1 h
  have hΦ : AEMeasurable Φ M :=
    (measurable_log.comp_aemeasurable hexp.aemeasurable).congr (ae_of_all _ fun ω ↦ log_exp _)
  rw [← integrable_rnDeriv_smul_iff hac]
  refine (((integrable_klFun_rnDeriv_iff hac).2 hllr).add hexp).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
  · exact ((Measure.measurable_rnDeriv _ _).ennreal_toReal.aemeasurable.smul
      (hΦ.max aemeasurable_const)).aestronglyMeasurable
  · have h1 : (0 : ℝ) ≤ (Q.rnDeriv M ω).toReal := ENNReal.toReal_nonneg
    rw [smul_eq_mul, norm_of_nonneg (mul_nonneg h1 (le_max_right _ _))]
    refine (mul_le_klFun_add_exp_sub_one h1 _).trans (add_le_add le_rfl ?_)
    rcases max_cases (Φ ω) 0 with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he]
    · linarith
    · simpa using (exp_pos (Φ ω)).le

/-- A nonnegative function with an exponential moment under `M` is integrable under every measure
of finite entropy with respect to `M`. -/
theorem integrable_of_klDiv_ne_top_of_nonneg [IsFiniteMeasure Q] [IsFiniteMeasure M]
    (h : klDiv Q M ≠ ∞) (hΦ : 0 ≤ᵐ[M] Φ) (hexp : Integrable (fun ω ↦ exp (Φ ω)) M) :
    Integrable Φ Q :=
  (integrable_max_zero_of_klDiv_ne_top h hexp).congr <|
    (klDiv_ne_top_iff.1 h).1.ae_le (hΦ.mono fun _ hω ↦ max_eq_left hω)

/-- The mean of the positive part of `Φ` under a law of finite entropy is at most the entropy plus
the logarithm of `1 + ∫ exp Φ ∂M`. -/
theorem integral_max_zero_le_toReal_klDiv_add_log [IsProbabilityMeasure Q] [IsProbabilityMeasure M]
    (h : klDiv Q M ≠ ∞) (hexp : Integrable (fun ω ↦ exp (Φ ω)) M) :
    ∫ ω, max (Φ ω) 0 ∂Q ≤ (klDiv Q M).toReal + log (1 + ∫ ω, exp (Φ ω) ∂M) := by
  have hm : AEMeasurable Φ M := aemeasurable_of_aemeasurable_exp hexp.aemeasurable
  have hle (ω : Ω) : exp (max (Φ ω) 0) ≤ 1 + exp (Φ ω) := by
    rcases max_cases (Φ ω) 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · linarith
    · simpa using (exp_pos _).le
  have hi : Integrable (fun ω ↦ 1 + exp (Φ ω)) M := (integrable_const 1).add hexp
  have hmax : Integrable (fun ω ↦ exp (max (Φ ω) 0)) M :=
    hi.mono' (by fun_prop : AEMeasurable _ M).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [norm_of_nonneg (exp_pos _).le]; exact hle ω)
  refine (integral_le_toReal_klDiv_add_log h (integrable_max_zero_of_klDiv_ne_top h hexp)
    hmax).trans ?_
  gcongr
  · exact integral_exp_pos hmax
  · refine (integral_mono hmax hi hle).trans_eq ?_
    rw [integral_add (integrable_const 1) hexp, integral_const, probReal_univ, one_smul]

/-- A function with an exponential moment is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_of_exp_mul {a : ℝ} (ha : a ≠ 0)
    (h : Integrable (fun ω ↦ exp (a * Φ ω)) M) : AEStronglyMeasurable Φ M :=
  (aemeasurable_of_aemeasurable_exp_mul ha h.aemeasurable).aestronglyMeasurable

/-- A function with an exponential moment of each sign under `M` is integrable under every measure
of finite entropy with respect to `M`. The two exponents may be small and different. -/
theorem integrable_of_klDiv_ne_top_of_exp_mul [IsFiniteMeasure Q] [IsFiniteMeasure M]
    (h : klDiv Q M ≠ ∞) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : Integrable (fun ω ↦ exp (a * Φ ω)) M)
    (h₂ : Integrable (fun ω ↦ exp (-b * Φ ω)) M) : Integrable Φ Q := by
  have hm := (aestronglyMeasurable_of_exp_mul ha.ne' h₁).mono_ac (klDiv_ne_top_iff.1 h).1
  refine (((integrable_max_zero_of_klDiv_ne_top h h₁).const_mul a⁻¹).add
    ((integrable_max_zero_of_klDiv_ne_top h h₂).const_mul b⁻¹)).mono' hm
    (.of_forall fun ω ↦ ?_)
  have h3 : Φ ω ≤ a⁻¹ * max (a * Φ ω) 0 := by
    rw [le_inv_mul_iff₀ ha]
    exact le_max_left _ _
  have h4 : -Φ ω ≤ b⁻¹ * max (-b * Φ ω) 0 := by
    rw [le_inv_mul_iff₀ hb, mul_neg, ← neg_mul]
    exact le_max_left _ _
  have h5 : 0 ≤ a⁻¹ * max (a * Φ ω) 0 := by positivity
  have h6 : 0 ≤ b⁻¹ * max (-b * Φ ω) 0 := by positivity
  rw [norm_eq_abs, abs_le]
  constructor <;> simp only [Pi.add_apply] <;> linarith

/-- A function `Φ` with `exp Φ` and `exp (-Φ)` integrable under `M` is integrable under every
measure of finite entropy with respect to `M`. -/
theorem integrable_of_klDiv_ne_top_of_exp [IsFiniteMeasure Q] [IsFiniteMeasure M]
    (h : klDiv Q M ≠ ∞) (h₁ : Integrable (fun ω ↦ exp (Φ ω)) M)
    (h₂ : Integrable (fun ω ↦ exp (-Φ ω)) M) : Integrable Φ Q :=
  integrable_of_klDiv_ne_top_of_exp_mul h one_pos one_pos (by simpa using h₁) (by simpa using h₂)

/-! ### The chain rule for log-likelihood ratios -/

/-- **The chain rule for log-likelihood ratios**: `log (dQ/dQ') + log (dQ'/dR) = log (dQ/dR)`. -/
theorem llr_add_llr [SigmaFinite Q] [SigmaFinite Q'] [SigmaFinite R] (h₁ : Q ≪ Q') (h₂ : Q' ≪ R) :
    (fun ω ↦ llr Q Q' ω + llr Q' R ω) =ᵐ[Q] llr Q R := by
  filter_upwards [(h₁.trans h₂).ae_le (Measure.rnDeriv_mul_rnDeriv (κ := R) h₁),
    Measure.rnDeriv_pos h₁, h₁.ae_le (Q.rnDeriv_lt_top Q'), h₁.ae_le (Measure.rnDeriv_pos h₂),
    (h₁.trans h₂).ae_le (Q'.rnDeriv_lt_top R)] with ω h3 h4 h5 h6 h7
  rw [llr, llr, llr, ← h3, Pi.mul_apply, ENNReal.toReal_mul,
    log_mul (ENNReal.toReal_pos h4.ne' h5.ne).ne' (ENNReal.toReal_pos h6.ne' h7.ne).ne']

/-- If `Q` has finite entropy with respect to `R` and to `Q' ≪ R`, the log-density of `Q'` with
respect to `R` is `Q`-integrable. -/
theorem integrable_llr_of_klDiv_ne_top [SigmaFinite Q] [SigmaFinite Q'] [SigmaFinite R]
    (h₁ : klDiv Q R ≠ ∞) (h₂ : klDiv Q Q' ≠ ∞) (h₃ : Q' ≪ R) : Integrable (llr Q' R) Q := by
  obtain ⟨-, hi⟩ := klDiv_ne_top_iff.1 h₁
  obtain ⟨hac, hi'⟩ := klDiv_ne_top_iff.1 h₂
  refine (hi.sub hi').congr ?_
  filter_upwards [llr_add_llr hac h₃] with ω hω
  rw [Pi.sub_apply, ← hω, add_sub_cancel_left]

/-- The expectation of the log-density of `Q'` under another law is a difference of entropies. -/
theorem integral_llr_eq_toReal_klDiv_sub [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    [IsProbabilityMeasure R] (h₁ : klDiv Q R ≠ ∞) (h₂ : klDiv Q Q' ≠ ∞) (h₃ : Q' ≪ R) :
    ∫ ω, llr Q' R ω ∂Q = (klDiv Q R).toReal - (klDiv Q Q').toReal := by
  obtain ⟨hac₁, hi₁⟩ := klDiv_ne_top_iff.1 h₁
  obtain ⟨hac₂, hi₂⟩ := klDiv_ne_top_iff.1 h₂
  rw [toReal_klDiv_of_measure_eq hac₁ (by simp), toReal_klDiv_of_measure_eq hac₂ (by simp),
    ← integral_congr_ae (llr_add_llr hac₂ h₃),
    integral_add hi₂ (integrable_llr_of_klDiv_ne_top h₁ h₂ h₃), add_sub_cancel_left]

/-! ### Entropy from a bound of the density -/

/-- **Entropy from a bound of the density**: if `Q` has a density of at most `D` with respect to
`P`, its entropy is at most the mean of `log⁺ D`. Both measures are finite; the two total masses
correct for the normalisation. -/
theorem klDiv_add_measure_univ_le {P : Measure Ω} [IsFiniteMeasure Q] [IsFiniteMeasure P]
    {D : Ω → ℝ} (hD : AEMeasurable D P) (h : Q ≤ P.withDensity fun ω ↦ ENNReal.ofReal (D ω)) :
    klDiv Q P + Q univ ≤ ∫⁻ ω, ENNReal.ofReal (log⁺ (D ω)) ∂Q + P univ := by
  have hac : Q ≪ P := (Measure.absolutelyContinuous_of_le h).trans
    (withDensity_absolutelyContinuous _ _)
  have hle : Q.rnDeriv P ≤ᵐ[P] fun ω ↦ ENNReal.ofReal (D ω) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Q.measurable_rnDeriv P) fun s hs _ ↦ ?_
    exact (Measure.setLIntegral_rnDeriv_le s).trans ((h s).trans_eq (withDensity_apply _ hs))
  have hm : AEMeasurable (fun ω ↦ ENNReal.ofReal (log⁺ (D ω))) P :=
    (continuous_posLog.measurable.comp_aemeasurable hD).ennreal_ofReal
  rw [klDiv_eq_lintegral_klFun_of_ac hac, ← Measure.lintegral_rnDeriv hac,
    ← lintegral_rnDeriv_mul hac hm, ← lintegral_one (μ := P),
    ← lintegral_add_right _ (Q.measurable_rnDeriv P), ← lintegral_add_right _ measurable_const]
  refine lintegral_mono_ae (hle.mono fun ω hω ↦ ?_)
  obtain ⟨q, hq, hqe⟩ : ∃ q : ℝ, 0 ≤ q ∧ Q.rnDeriv P ω = ENNReal.ofReal q :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (hω.trans_lt ENNReal.ofReal_lt_top).ne).symm⟩
  rw [hqe] at hω ⊢
  rw [ENNReal.toReal_ofReal hq, ← ENNReal.ofReal_add (klFun_nonneg hq) hq,
    ← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (mul_nonneg hq posLog_nonneg) zero_le_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₁ : q * log q ≤ q * log⁺ (D ω) := by
    rcases hq.eq_or_lt with rfl | hq'
    · simp
    · have h₂ : q ≤ D ω := (ENNReal.ofReal_le_ofReal_iff' .. |>.1 hω).resolve_right hq'.not_ge
      exact mul_le_mul_of_nonneg_left
        ((le_max_right 0 _).trans (posLog_le_posLog (by linarith) h₂)) hq
  rw [klFun_apply]
  linarith

/-- **Entropy from a bound of the density**, for probability measures: if `Q` has a density of at
most `D` with respect to `P`, its entropy is at most the mean of `log⁺ D`. -/
theorem klDiv_le_lintegral_posLog {P : Measure Ω} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] {D : Ω → ℝ} (hD : AEMeasurable D P)
    (h : Q ≤ P.withDensity fun ω ↦ ENNReal.ofReal (D ω)) :
    klDiv Q P ≤ ∫⁻ ω, ENNReal.ofReal (log⁺ (D ω)) ∂Q := by
  have h₁ := klDiv_add_measure_univ_le hD h
  rw [measure_univ, measure_univ] at h₁
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 h₁

/-- **A bounded density keeps the entropy finite**: if `Q` is at most a multiple of `Q'` and `Q'`
has finite entropy with respect to `R`, so has `Q`. -/
theorem klDiv_ne_top_of_le_smul [IsFiniteMeasure Q] [IsFiniteMeasure Q'] [SigmaFinite R] {c : ℝ}
    (h : Q ≤ ENNReal.ofReal c • Q') (hfin : klDiv Q' R ≠ ∞) : klDiv Q R ≠ ∞ := by
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.1 hfin
  have h₁ : klDiv Q Q' ≠ ∞ := by
    have h₂ := klDiv_add_measure_univ_le (Q := Q) (D := fun _ ↦ c) (P := Q') aemeasurable_const
      (by rwa [withDensity_const])
    refine ne_top_of_le_ne_top ?_ (le_self_add.trans h₂)
    rw [lintegral_const]
    finiteness
  obtain ⟨hQ, hi'⟩ := klDiv_ne_top_iff.1 h₁
  exact klDiv_ne_top (hQ.trans hac) ((hi'.add ((hi.smul_measure ENNReal.ofReal_ne_top).mono_measure
    h)).congr (llr_add_llr hQ hac))

end MathFinLib
