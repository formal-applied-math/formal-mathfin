/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Laws.Entropy.Bounds
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The law of least entropy in a convex set

Let `R` be a finite measure and `𝒬` a convex set of laws, one of which has finite relative entropy
with respect to `R`. If `𝒬` is closed under `L¹(R)` convergence of densities along sequences of
bounded entropy, there is exactly one `Q₀ ∈ 𝒬` with the least entropy `H(Q₀ | R)`, the *entropy
projection* of `R` on `𝒬`. It charges every event that some law of finite entropy in `𝒬` charges. In
particular, if one law of finite entropy in `𝒬` has the null sets of `R`, so has `Q₀`.

No weak compactness is used. Everything follows from two facts.

* **The compensation identity.** For weights `a + b = 1` and `N = a Q₁ + b Q₂`,
  `a H(Q₁ | R) + b H(Q₂ | R) = H(N | R) + a H(Q₁ | N) + b H(Q₂ | N)`, in `[0, ∞]` and without any
  assumption of absolute continuity. It makes a minimising sequence Cauchy: the entropies with
  respect to the midpoints vanish, and they bound the `L¹` distances of the densities.
* **Joint lower semicontinuity.** If the densities of `Q n` and `Q' n` converge in measure, the
  entropy of the limits is at most the lower limit of `H(Q n | Q' n)`. This is Fatou's lemma for the
  integrand `(s, t) ↦ s log (s / t) + t - s`, which is lower semicontinuous on the closed quadrant.

Together they give Csiszár's inequality `H(Q | Q₀) + H(Q₀ | R) ≤ H(Q | R)` for every `Q ∈ 𝒬`: move
from `Q₀` a little towards `Q`, compare the entropies, and let the step vanish. The statement on
null sets is then immediate, because `H(Q | Q₀) < ∞` contains `Q ≪ Q₀`.

The last section says when a constraint on an expectation is closed in this sense. Expectations of
bounded functions converge if the densities converge in `L¹(R)`; for an unbounded `h` that is false
in general. It is true along laws of bounded entropy if `exp (t h)` is `R`-integrable for every real
`t`, because the entropy then bounds the tails of `h` uniformly:

  `t ∫ (|h| - L)⁺ ∂Q ≤ H(Q | R) + log ∫ exp (t (|h| - L)⁺) ∂R`,

where one chooses `t` large first, and then `L` so large that the logarithm is at most one.

All this is classical. The minimiser and the inequality are due to Csiszár, who works with sets that
are closed in variation.

## Main definitions

* `IsEntropyClosed R 𝒬`: the limit in `L¹(R)` of laws of `𝒬` with bounded entropy is in `𝒬`.
* `IsMinEntropy 𝒬 R Q`: `Q` lies in `𝒬`, has finite entropy with respect to `R`, and no law in `𝒬`
  has a smaller one.

## Main results

* `klDiv_eq_lintegral_entropyIntegrand`: the entropy as an integral over a common reference measure.
* `klDiv_le_liminf_of_tendstoInMeasure`, `klDiv_le_liminf`: joint lower semicontinuity.
* `klDiv_compensation_identity`, `klDiv_convex_left`: the identity above, and convexity.
* `exists_tendsto_integral_abs_rnDeriv_sub`: laws with a Cauchy sequence of densities converge.
* `existsUnique_isMinEntropy_of_isEntropyClosed`: there is exactly one entropy projection.
* `IsMinEntropy.klDiv_eq_zero_iff`: the least entropy is zero exactly if `R` is in the set.
* `IsMinEntropy.klDiv_add_klDiv_le`: **Csiszár's inequality**.
* `IsMinEntropy.absolutelyContinuous`: the entropy projection dominates every law of finite entropy
  in `𝒬`.
* `IsMinEntropy.integrable_llr`, `IsMinEntropy.toReal_klDiv_le_integral_llr`: the log-density of the
  entropy projection under the other laws of `𝒬`.
* `isMinEntropy_iff_isMinOn_toReal`: the same minimiser in terms of the real number `H(Q | R)` on
  the laws of finite entropy, the form in which the hedging duality states it.
* `tendsto_integral_of_klDiv_le`: expectations of functions with all exponential moments converge
  when the densities converge in `L¹` and the entropies are bounded.

## References

* [I. Csiszár, *I-divergence geometry of probability distributions and minimization
  problems*][Csiszar1975]
* [M. D. Donsker and S. R. S. Varadhan, *Asymptotic evaluation of certain Markov process
  expectations for large time, I*][DonskerVaradhan1975]

## Tags

relative entropy, Kullback-Leibler divergence, entropy projection, I-projection, Csiszár's
inequality, lower semicontinuity, uniform integrability, MSC 94A17, MSC 60E15
-/

@[expose] public section

open MeasureTheory InformationTheory ProbabilityTheory Filter Topology Real
open scoped ENNReal

namespace MathFinLib

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### The entropy over a common reference measure -/

/-- The integrand `s log (s / t) + t - s` of the relative entropy of a law with density `s` with
respect to a law with density `t`; it is infinite where `t` vanishes and `s` does not. -/
noncomputable def entropyIntegrand (s t : ℝ) : ℝ≥0∞ :=
  if t = 0 ∧ s ≠ 0 then ∞ else ENNReal.ofReal (t * klFun (s / t))

@[fun_prop] lemma measurable_entropyIntegrand :
    Measurable fun p : ℝ × ℝ ↦ entropyIntegrand p.1 p.2 := by
  refine Measurable.ite ?_ measurable_const (by fun_prop)
  exact (measurableSet_eq_fun measurable_snd measurable_const).inter
    (measurableSet_eq_fun measurable_fst measurable_const).compl

lemma entropyIntegrand_of_ne_zero (s : ℝ) {t : ℝ} (ht : t ≠ 0) :
    entropyIntegrand s t = ENNReal.ofReal (t * klFun (s / t)) := by
  simp [entropyIntegrand, ht]

lemma entropyIntegrand_zero_right {s : ℝ} (hs : s ≠ 0) : entropyIntegrand s 0 = ∞ := by
  simp [entropyIntegrand, hs]

@[simp] lemma entropyIntegrand_zero_zero : entropyIntegrand 0 0 = 0 := by
  simp [entropyIntegrand]

@[simp] lemma entropyIntegrand_one_right (s : ℝ) :
    entropyIntegrand s 1 = ENNReal.ofReal (klFun s) := by
  simp [entropyIntegrand]

/-- Each affine minorant `(s, t) ↦ s y - t (exp y - 1)` is below the integrand. -/
lemma ofReal_le_entropyIntegrand {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (y : ℝ) :
    ENNReal.ofReal (s * y - t * (exp y - 1)) ≤ entropyIntegrand s t := by
  rcases ht.eq_or_lt with rfl | ht
  · rcases eq_or_ne s 0 with rfl | hs'
    · simp
    · simp [entropyIntegrand_zero_right hs']
  · rw [entropyIntegrand_of_ne_zero s ht.ne']
    refine ENNReal.ofReal_le_ofReal ?_
    have h := mul_le_mul_of_nonneg_left (mul_le_klFun_add_exp_sub_one (div_nonneg hs ht.le) y) ht.le
    rw [← mul_assoc, mul_div_cancel₀ _ ht.ne', mul_add] at h
    linarith

/-- The integrand of the entropy is lower semicontinuous on the closed quadrant. -/
lemma entropyIntegrand_le_liminf {s t : ℕ → ℝ} {s₀ t₀ : ℝ} (hs : ∀ n, 0 ≤ s n) (ht : ∀ n, 0 ≤ t n)
    (hs₀ : Tendsto s atTop (𝓝 s₀)) (ht₀ : Tendsto t atTop (𝓝 t₀)) :
    entropyIntegrand s₀ t₀ ≤ liminf (fun n ↦ entropyIntegrand (s n) (t n)) atTop := by
  have hs₀' : 0 ≤ s₀ := ge_of_tendsto' hs₀ hs
  rcases eq_or_ne t₀ 0 with rfl | ht₀'
  · rcases hs₀'.eq_or_lt with rfl | hpos
    · simp
    · refine le_top.trans_eq (ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_).symm
      have hlim : Tendsto (fun n ↦ ENNReal.ofReal (s n * (r / s₀) - t n * (exp (r / s₀) - 1))) atTop
          (𝓝 (ENNReal.ofReal (s₀ * (r / s₀) - 0 * (exp (r / s₀) - 1)))) :=
        ENNReal.tendsto_ofReal ((hs₀.mul_const _).sub (ht₀.mul_const _))
      rw [mul_div_cancel₀ _ hpos.ne', zero_mul, sub_zero, ENNReal.ofReal_coe_nnreal] at hlim
      rw [← hlim.liminf_eq]
      exact liminf_le_liminf (Eventually.of_forall fun n ↦
        ofReal_le_entropyIntegrand (hs n) (ht n) _)
  · rw [entropyIntegrand_of_ne_zero s₀ ht₀']
    refine (Tendsto.liminf_eq ?_).ge
    have hlim : Tendsto (fun n ↦ ENNReal.ofReal (t n * klFun (s n / t n))) atTop
        (𝓝 (ENNReal.ofReal (t₀ * klFun (s₀ / t₀)))) :=
      ENNReal.tendsto_ofReal
        (ht₀.mul ((continuous_klFun.tendsto _).comp (hs₀.div ht₀ ht₀')))
    refine hlim.congr' ?_
    filter_upwards [ht₀.eventually_ne ht₀'] with n hn
    rw [entropyIntegrand_of_ne_zero _ hn]

section Reference

variable {Q Q' M : Measure Ω} [IsFiniteMeasure Q] [IsFiniteMeasure Q'] [SigmaFinite M]

variable (Q Q' M) in
/-- The entropy of the absolutely continuous parts is at most the entropy. -/
theorem lintegral_entropyIntegrand_le_klDiv :
    ∫⁻ ω, entropyIntegrand (Q.rnDeriv M ω).toReal (Q'.rnDeriv M ω).toReal ∂M ≤ klDiv Q Q' := by
  by_cases hac : Q ≪ Q'
  swap; · simp [klDiv_of_not_ac hac]
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  set f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (klFun (Q.rnDeriv Q' ω).toReal) with hf
  have hfm : Measurable f := by fun_prop
  calc ∫⁻ ω, entropyIntegrand (Q.rnDeriv M ω).toReal (Q'.rnDeriv M ω).toReal ∂M
      = ∫⁻ ω, (Q'.rnDeriv M * f) ω ∂M := by
        refine lintegral_congr_ae ?_
        filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := M) hac, Q'.rnDeriv_lt_top M] with ω h1 h2
        rw [← h1, Pi.mul_apply, Pi.mul_apply, ENNReal.toReal_mul]
        rcases eq_or_ne (Q'.rnDeriv M ω) 0 with h0 | h0
        · simp [h0]
        · have h0' : (Q'.rnDeriv M ω).toReal ≠ 0 := (ENNReal.toReal_pos h0 h2.ne).ne'
          rw [entropyIntegrand_of_ne_zero _ h0', mul_div_cancel_right₀ _ h0',
            ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h2.ne]
    _ = ∫⁻ ω, f ω ∂(M.withDensity (Q'.rnDeriv M)) :=
        (lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _) hfm).symm
    _ ≤ ∫⁻ ω, f ω ∂Q' := lintegral_mono' (Measure.withDensity_rnDeriv_le _ _) le_rfl

/-- **The entropy over a common reference measure**: for `Q` and `Q'` absolutely continuous with
respect to `M`, with densities `q` and `q'`, `H(Q | Q') = ∫ (q log (q / q') + q' - q) ∂M`. -/
theorem klDiv_eq_lintegral_entropyIntegrand (hQ : Q ≪ M) (hQ' : Q' ≪ M) :
    klDiv Q Q' =
      ∫⁻ ω, entropyIntegrand (Q.rnDeriv M ω).toReal (Q'.rnDeriv M ω).toReal ∂M := by
  refine le_antisymm ?_ (lintegral_entropyIntegrand_le_klDiv Q Q' M)
  by_cases hac : Q ≪ Q'
  · rw [klDiv_eq_lintegral_klFun_of_ac hac, ← lintegral_rnDeriv_mul hQ' (by fun_prop)]
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := M) hac, Q'.rnDeriv_lt_top M] with ω h1 h2
    rw [← h1, Pi.mul_apply, ENNReal.toReal_mul]
    rcases eq_or_ne (Q'.rnDeriv M ω) 0 with h0 | h0
    · simp [h0]
    · have h0' : (Q'.rnDeriv M ω).toReal ≠ 0 := (ENNReal.toReal_pos h0 h2.ne).ne'
      rw [entropyIntegrand_of_ne_zero _ h0', mul_div_cancel_right₀ _ h0',
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h2.ne]
  · -- where `q'` vanishes and `q` does not, the integrand is infinite
    rw [klDiv_of_not_ac hac, top_le_iff]
    by_contra htop
    refine hac (Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_)
    have hfin := ae_lt_top (by fun_prop) htop
    rw [← Measure.setLIntegral_rnDeriv hQ', setLIntegral_eq_zero_iff hs
      (Measure.measurable_rnDeriv _ _)] at hs0
    rw [← Measure.setLIntegral_rnDeriv hQ, setLIntegral_eq_zero_iff hs
      (Measure.measurable_rnDeriv _ _)]
    filter_upwards [hs0, hfin, Q.rnDeriv_lt_top M] with ω h0 h1 h2 hω
    by_contra hne
    rw [h0 hω, ENNReal.toReal_zero,
      entropyIntegrand_zero_right (ENNReal.toReal_pos hne h2.ne).ne'] at h1
    exact h1.ne rfl

end Reference

/-! ### Lower semicontinuity -/

/-- **The relative entropy is jointly lower semicontinuous** under convergence in measure of the
densities with respect to a σ-finite measure that dominates the limits. -/
theorem klDiv_le_liminf_of_tendstoInMeasure {Q Q' : ℕ → Measure Ω} {Q₀ Q₀' M : Measure Ω}
    [∀ n, IsFiniteMeasure (Q n)] [∀ n, IsFiniteMeasure (Q' n)] [IsFiniteMeasure Q₀]
    [IsFiniteMeasure Q₀'] [SigmaFinite M] (h₀ : Q₀ ≪ M) (h₀' : Q₀' ≪ M)
    (hQ : TendstoInMeasure M (fun n ω ↦ ((Q n).rnDeriv M ω).toReal) atTop
      fun ω ↦ (Q₀.rnDeriv M ω).toReal)
    (hQ' : TendstoInMeasure M (fun n ω ↦ ((Q' n).rnDeriv M ω).toReal) atTop
      fun ω ↦ (Q₀'.rnDeriv M ω).toReal) :
    klDiv Q₀ Q₀' ≤ liminf (fun n ↦ klDiv (Q n) (Q' n)) atTop := by
  by_contra! hlt
  obtain ⟨c, hc, hc'⟩ := exists_between hlt
  -- a subsequence along which the entropies stay below `c` and both densities converge
  obtain ⟨φ, hφ, hφc⟩ :=
    extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hc)
  obtain ⟨ψ, hψ, hψlim⟩ := (hQ.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨χ, hχ, hχlim⟩ := ((hQ'.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop).exists_seq_tendsto_ae
  set ν : ℕ → ℕ := fun n ↦ φ (ψ (χ n))
  refine hc'.not_ge ?_
  rw [klDiv_eq_lintegral_entropyIntegrand h₀ h₀']
  calc ∫⁻ ω, entropyIntegrand (Q₀.rnDeriv M ω).toReal (Q₀'.rnDeriv M ω).toReal ∂M
      ≤ ∫⁻ ω, liminf (fun n ↦ entropyIntegrand ((Q (ν n)).rnDeriv M ω).toReal
          ((Q' (ν n)).rnDeriv M ω).toReal) atTop ∂M := by
        refine lintegral_mono_ae ?_
        filter_upwards [hψlim, hχlim] with ω h1 h2
        exact entropyIntegrand_le_liminf (fun _ ↦ ENNReal.toReal_nonneg)
          (fun _ ↦ ENNReal.toReal_nonneg) (h1.comp hχ.tendsto_atTop) h2
    _ ≤ liminf (fun n ↦ ∫⁻ ω, entropyIntegrand ((Q (ν n)).rnDeriv M ω).toReal
          ((Q' (ν n)).rnDeriv M ω).toReal ∂M) atTop :=
        lintegral_liminf_le fun n ↦ by fun_prop
    _ ≤ liminf (fun _ : ℕ ↦ c) atTop := liminf_le_liminf (Eventually.of_forall fun n ↦
        (lintegral_entropyIntegrand_le_klDiv _ _ M).trans (hφc _).le)
    _ = c := liminf_const c

/-- `L¹` convergence of densities implies convergence in measure. -/
lemma tendstoInMeasure_of_tendsto_integral_abs_rnDeriv_sub {ι : Type*} {l : Filter ι}
    {Q : ι → Measure Ω} {Q₀ M : Measure Ω} [∀ i, IsFiniteMeasure (Q i)] [IsFiniteMeasure Q₀]
    (h : Tendsto (fun i ↦ ∫ ω, |((Q i).rnDeriv M ω).toReal - (Q₀.rnDeriv M ω).toReal| ∂M) l
      (𝓝 0)) :
    TendstoInMeasure M (fun i ω ↦ ((Q i).rnDeriv M ω).toReal) l
      fun ω ↦ (Q₀.rnDeriv M ω).toReal := by
  refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
  have h' := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at h'
  refine h'.congr fun i ↦ ?_
  have hi := (Measure.integrable_toReal_rnDeriv (μ := Q i) (ν := M)).sub
    (Measure.integrable_toReal_rnDeriv (μ := Q₀) (ν := M))
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable]
  exact ofReal_integral_norm_eq_lintegral_eNorm hi

/-- **The relative entropy is jointly lower semicontinuous** under `L¹` convergence of the
densities with respect to a σ-finite measure that dominates the limits. -/
theorem klDiv_le_liminf {Q Q' : ℕ → Measure Ω} {Q₀ Q₀' M : Measure Ω}
    [∀ n, IsFiniteMeasure (Q n)] [∀ n, IsFiniteMeasure (Q' n)] [IsFiniteMeasure Q₀]
    [IsFiniteMeasure Q₀'] [SigmaFinite M] (h₀ : Q₀ ≪ M) (h₀' : Q₀' ≪ M)
    (hQ : Tendsto (fun n ↦ ∫ ω, |((Q n).rnDeriv M ω).toReal - (Q₀.rnDeriv M ω).toReal| ∂M) atTop
      (𝓝 0))
    (hQ' : Tendsto (fun n ↦ ∫ ω, |((Q' n).rnDeriv M ω).toReal - (Q₀'.rnDeriv M ω).toReal| ∂M) atTop
      (𝓝 0)) :
    klDiv Q₀ Q₀' ≤ liminf (fun n ↦ klDiv (Q n) (Q' n)) atTop :=
  klDiv_le_liminf_of_tendstoInMeasure h₀ h₀'
    (tendstoInMeasure_of_tendsto_integral_abs_rnDeriv_sub hQ)
    (tendstoInMeasure_of_tendsto_integral_abs_rnDeriv_sub hQ')

/-- The entropy with respect to a fixed finite measure `R` is lower semicontinuous under `L¹(R)`
convergence of the densities. -/
theorem klDiv_le_liminf_left {Q : ℕ → Measure Ω} {Q₀ R : Measure Ω} [∀ n, IsFiniteMeasure (Q n)]
    [IsFiniteMeasure Q₀] [IsFiniteMeasure R] (h₀ : Q₀ ≪ R)
    (hQ : Tendsto (fun n ↦ ∫ ω, |((Q n).rnDeriv R ω).toReal - (Q₀.rnDeriv R ω).toReal| ∂R) atTop
      (𝓝 0)) :
    klDiv Q₀ R ≤ liminf (fun n ↦ klDiv (Q n) R) atTop :=
  klDiv_le_liminf h₀ Measure.AbsolutelyContinuous.rfl hQ (by simp)

/-! ### The compensation identity -/

section Mixture

variable {Q₁ Q₂ R : Measure Ω} [IsFiniteMeasure Q₁] [IsFiniteMeasure Q₂] {a b : ℝ≥0∞}

/-- The density of a mixture is the mixture of the densities, as real functions. -/
theorem toReal_rnDeriv_smul_add_smul (Q₁ Q₂ R : Measure Ω) [IsFiniteMeasure Q₁]
    [IsFiniteMeasure Q₂] [SigmaFinite R] (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ∀ᵐ ω ∂R, ((a • Q₁ + b • Q₂).rnDeriv R ω).toReal =
      a.toReal * (Q₁.rnDeriv R ω).toReal + b.toReal * (Q₂.rnDeriv R ω).toReal := by
  have := Q₁.smul_finite ha
  have := Q₂.smul_finite hb
  filter_upwards [Measure.rnDeriv_add (a • Q₁) (b • Q₂) R,
    Measure.rnDeriv_smul_left_of_ne_top Q₁ R ha, Measure.rnDeriv_smul_left_of_ne_top Q₂ R hb,
    Q₁.rnDeriv_lt_top R, Q₂.rnDeriv_lt_top R] with ω h h1 h2 h3 h4
  rw [h, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ha h3.ne) (ENNReal.mul_ne_top hb h4.ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul]

/-- The pointwise compensation identity. -/
private lemma entropyIntegrand_mixture {a b s₁ s₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (h₁ : 0 ≤ s₁) (h₂ : 0 ≤ s₂) :
    ENNReal.ofReal a * entropyIntegrand s₁ 1 + ENNReal.ofReal b * entropyIntegrand s₂ 1 =
      entropyIntegrand (a * s₁ + b * s₂) 1 +
        (ENNReal.ofReal a * entropyIntegrand s₁ (a * s₁ + b * s₂) +
          ENNReal.ofReal b * entropyIntegrand s₂ (a * s₁ + b * s₂)) := by
  have hm : 0 ≤ a * s₁ + b * s₂ := by positivity
  set m := a * s₁ + b * s₂ with hm_def
  rcases hm.eq_or_lt with h0 | h0
  · obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg ha.le h₁) (mul_nonneg hb.le h₂)).1
      (hm_def ▸ h0.symm)
    have h1' : s₁ = 0 := (mul_eq_zero.1 h1).resolve_left ha.ne'
    have h2' : s₂ = 0 := (mul_eq_zero.1 h2).resolve_left hb.ne'
    rw [← h0, h1', h2']
    simp [klFun_zero, ← ENNReal.ofReal_add ha.le hb.le, hab]
  · have key (s : ℝ) (hs : 0 ≤ s) : m * klFun (s / m) = s * log s - s * log m + m - s := by
      rcases hs.eq_or_lt with rfl | hs
      · simp [klFun_zero]
      · rw [klFun_apply, log_div hs.ne' h0.ne']
        field_simp
    have hnn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ m * klFun (s / m) :=
      mul_nonneg h0.le (klFun_nonneg (div_nonneg hs h0.le))
    rw [entropyIntegrand_of_ne_zero _ h0.ne', entropyIntegrand_of_ne_zero _ h0.ne']
    simp only [entropyIntegrand_one_right]
    have hk₁ := klFun_nonneg h₁
    have hk₂ := klFun_nonneg h₂
    have hn₁ := hnn s₁ h₁
    have hn₂ := hnn s₂ h₂
    rw [← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul hb.le, ← ENNReal.ofReal_mul ha.le,
      ← ENNReal.ofReal_mul hb.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (klFun_nonneg h0.le) (by positivity), key s₁ h₁, key s₂ h₂]
    congr 1
    simp only [klFun_apply]
    have : m * log m = a * s₁ * log m + b * s₂ * log m := by rw [hm_def]; ring
    linear_combination -this + (1 - m) * hab

/-- **The compensation identity.** The mean entropy of two finite measures is the entropy of the
mixture plus the mean entropy with respect to the mixture. Both sides may be infinite. -/
theorem klDiv_compensation_identity (Q₁ Q₂ R : Measure Ω) [IsFiniteMeasure Q₁] [IsFiniteMeasure Q₂]
    [IsFiniteMeasure R] (hab : a + b = 1) :
    a * klDiv Q₁ R + b * klDiv Q₂ R =
      klDiv (a • Q₁ + b • Q₂) R +
        (a * klDiv Q₁ (a • Q₁ + b • Q₂) + b * klDiv Q₂ (a • Q₁ + b • Q₂)) := by
  have ha : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  have hb : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  rcases eq_or_ne a 0 with rfl | ha0
  · obtain rfl : b = 1 := by simpa using hab
    simp
  rcases eq_or_ne b 0 with rfl | hb0
  · obtain rfl : a = 1 := by simpa using hab
    simp
  have := Q₁.smul_finite ha
  have := Q₂.smul_finite hb
  set N := a • Q₁ + b • Q₂ with hN
  by_cases h₁ : Q₁ ≪ R
  swap
  · have hNR : ¬ N ≪ R := fun h ↦ h₁ <| (Measure.absolutelyContinuous_smul ha0).trans <|
      (Measure.AbsolutelyContinuous.rfl.add_right _).trans h
    simp [klDiv_of_not_ac h₁, klDiv_of_not_ac hNR, ENNReal.mul_top ha0]
  by_cases h₂ : Q₂ ≪ R
  swap
  · have hNR : ¬ N ≪ R := fun h ↦ h₂ <| (Measure.absolutelyContinuous_smul hb0).trans <|
      (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)).trans h
    simp [klDiv_of_not_ac h₂, klDiv_of_not_ac hNR, ENNReal.mul_top hb0]
  have hNR : N ≪ R := (h₁.smul_left a).add_left (h₂.smul_left b)
  have hR {S : Measure Ω} [IsFiniteMeasure S] (hS : S ≪ R) :
      klDiv S R = ∫⁻ ω, entropyIntegrand (S.rnDeriv R ω).toReal 1 ∂R := by
    simp [klDiv_eq_lintegral_klFun_of_ac hS]
  rw [hR h₁, hR h₂, hR hNR, klDiv_eq_lintegral_entropyIntegrand h₁ hNR,
    klDiv_eq_lintegral_entropyIntegrand h₂ hNR,
    ← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_add_left (by fun_prop), ← lintegral_add_left (by fun_prop),
    ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [toReal_rnDeriv_smul_add_smul Q₁ Q₂ R ha hb] with ω hω
  have h := entropyIntegrand_mixture (ENNReal.toReal_pos ha0 ha) (ENNReal.toReal_pos hb0 hb)
    (by rw [← ENNReal.toReal_add ha hb, hab, ENNReal.toReal_one])
    (ENNReal.toReal_nonneg (a := Q₁.rnDeriv R ω)) (ENNReal.toReal_nonneg (a := Q₂.rnDeriv R ω))
  rw [ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb] at h
  rw [hω, h]

/-- The relative entropy is convex in its first argument. -/
theorem klDiv_convex_left (Q₁ Q₂ R : Measure Ω) [IsFiniteMeasure Q₁] [IsFiniteMeasure Q₂]
    [IsFiniteMeasure R] (hab : a + b = 1) :
    klDiv (a • Q₁ + b • Q₂) R ≤ a * klDiv Q₁ R + b * klDiv Q₂ R :=
  (klDiv_compensation_identity Q₁ Q₂ R hab).symm ▸ le_self_add

end Mixture

/-! ### Limits of laws with converging densities -/

/-- **Completeness.** If the densities of a sequence of laws, absolutely continuous with respect to
a σ-finite measure `M`, are Cauchy in `L¹(M)`, they converge in `L¹(M)` to the density of a law. -/
theorem exists_tendsto_integral_abs_rnDeriv_sub {Q : ℕ → Measure Ω} {M : Measure Ω}
    [∀ n, IsProbabilityMeasure (Q n)] [SigmaFinite M] (hQ : ∀ n, Q n ≪ M)
    (h : Tendsto (fun p : ℕ × ℕ ↦
      ∫ ω, |((Q p.1).rnDeriv M ω).toReal - ((Q p.2).rnDeriv M ω).toReal| ∂M) atTop (𝓝 0)) :
    ∃ Q₀ : Measure Ω, IsProbabilityMeasure Q₀ ∧ Q₀ ≪ M ∧
      Tendsto (fun n ↦ ∫ ω, |((Q n).rnDeriv M ω).toReal - (Q₀.rnDeriv M ω).toReal| ∂M) atTop
        (𝓝 0) := by
  have hi (n : ℕ) : Integrable (fun ω ↦ ((Q n).rnDeriv M ω).toReal) M :=
    Measure.integrable_toReal_rnDeriv
  have hcauchy : CauchySeq fun n ↦ (hi n).toL1 := by
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 (h.congr fun p ↦ ?_)
    rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]
    rfl
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hgi : Integrable g M := L1.integrable_coeFn g
  have hgm : Measurable fun ω ↦ ENNReal.ofReal (g ω) :=
    (Lp.stronglyMeasurable g).measurable.ennreal_ofReal
  set Q₀ := M.withDensity fun ω ↦ ENNReal.ofReal (g ω) with hQ₀
  have : IsFiniteMeasure Q₀ := isFiniteMeasure_withDensity_ofReal hgi.hasFiniteIntegral
  have hd : ∀ᵐ ω ∂M, (Q₀.rnDeriv M ω).toReal = max (g ω) 0 := by
    filter_upwards [Measure.rnDeriv_withDensity M hgm] with ω hω
    rw [hQ₀, hω, ENNReal.toReal_ofReal']
  have hlim : Tendsto (fun n ↦ ∫ ω, |((Q n).rnDeriv M ω).toReal - (Q₀.rnDeriv M ω).toReal| ∂M)
      atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n ↦ ∫ ω, |((Q n).rnDeriv M ω).toReal - g ω| ∂M) atTop (𝓝 0) := by
      refine (tendsto_iff_norm_sub_tendsto_zero.1 hg).congr fun n ↦ ?_
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hi n).toL1 g, (hi n).coeFn_toL1] with ω h1 h2
      rw [h1, Pi.sub_apply, h2, norm_eq_abs]
    refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hnorm
    refine integral_mono_ae ((hi n).sub Measure.integrable_toReal_rnDeriv).abs
      ((hi n).sub hgi).abs ?_
    filter_upwards [hd] with ω hω
    have h0 : ((Q n).rnDeriv M ω).toReal = max ((Q n).rnDeriv M ω).toReal 0 :=
      (max_eq_left ENNReal.toReal_nonneg).symm
    simp only [hω]
    nth_rw 1 [h0]
    exact abs_max_sub_max_le_abs _ _ _
  have hac : Q₀ ≪ M := withDensity_absolutelyContinuous _ _
  have hmass : ∫ ω, (Q₀.rnDeriv M ω).toReal ∂M = 1 := by
    have h1 : Tendsto (fun n ↦ ∫ ω, ((Q n).rnDeriv M ω).toReal ∂M) atTop
        (𝓝 (∫ ω, (Q₀.rnDeriv M ω).toReal ∂M)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim)
      rw [← integral_sub (hi n) Measure.integrable_toReal_rnDeriv]
      exact norm_integral_le_integral_norm _
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n ↦ ?_)
    rw [Measure.integral_toReal_rnDeriv (hQ n), probReal_univ]
  refine ⟨Q₀, ⟨?_⟩, hac, hlim⟩
  rw [Measure.integral_toReal_rnDeriv hac, measureReal_def] at hmass
  rwa [ENNReal.toReal_eq_one_iff] at hmass

/-! ### The entropy projection -/

section Projection

variable {R : Measure Ω} {𝒬 : Set (Measure Ω)} {Q Q₀ : Measure Ω}

/-- A set of measures is **entropy closed** with respect to `R` if it contains the law `Q₀` as soon
as the densities of some `Q n ∈ 𝒬`, with entropies bounded by a finite constant, converge to the
density of `Q₀` in `L¹(R)`. A set that is closed under `L¹(R)` convergence of densities is entropy
closed (`IsEntropyClosed.of_forall_tendsto`). The bound on the entropies matters for constraints on
the expectations of unbounded functions, which `L¹(R)` convergence alone does not keep. -/
def IsEntropyClosed (R : Measure Ω) (𝒬 : Set (Measure Ω)) : Prop :=
  ∀ (Q : ℕ → Measure Ω) (Q₀ : Measure Ω) (C : ℝ≥0∞), C ≠ ∞ → (∀ n, Q n ∈ 𝒬) →
    (∀ n, klDiv (Q n) R ≤ C) → IsProbabilityMeasure Q₀ → Q₀ ≪ R →
    Tendsto (fun n ↦ ∫ ω, |((Q n).rnDeriv R ω).toReal - (Q₀.rnDeriv R ω).toReal| ∂R) atTop
      (𝓝 0) → Q₀ ∈ 𝒬

/-- A set that is closed under `L¹(R)` convergence of densities is entropy closed. -/
theorem IsEntropyClosed.of_forall_tendsto
    (h : ∀ (Q : ℕ → Measure Ω) (Q₀ : Measure Ω), (∀ n, Q n ∈ 𝒬) → (∀ n, Q n ≪ R) →
      IsProbabilityMeasure Q₀ → Q₀ ≪ R →
      Tendsto (fun n ↦ ∫ ω, |((Q n).rnDeriv R ω).toReal - (Q₀.rnDeriv R ω).toReal| ∂R) atTop
        (𝓝 0) → Q₀ ∈ 𝒬) :
    IsEntropyClosed R 𝒬 :=
  fun Q Q₀ _ hC hQ hb hp hac hlim ↦ h Q Q₀ hQ
    (fun n ↦ (klDiv_ne_top_iff.1 (ne_top_of_le_ne_top hC (hb n))).1) hp hac hlim

/-- `Q` is a law of *least entropy* relative to `R` in the set `𝒬`: it lies in `𝒬`, its relative
entropy is finite, and no law in `𝒬` has a smaller one. -/
structure IsMinEntropy (𝒬 : Set (Measure Ω)) (R Q : Measure Ω) : Prop where
  mem : Q ∈ 𝒬
  klDiv_ne_top : klDiv Q R ≠ ∞
  klDiv_le : ∀ Q' ∈ 𝒬, klDiv Q R ≤ klDiv Q' R

/-- The least entropy relative to `R` is zero exactly if `R` itself is in the set. -/
theorem IsMinEntropy.klDiv_eq_zero_iff [IsFiniteMeasure R] [IsFiniteMeasure Q]
    (h : IsMinEntropy 𝒬 R Q) : klDiv Q R = 0 ↔ R ∈ 𝒬 :=
  ⟨fun h₀ ↦ InformationTheory.klDiv_eq_zero_iff.1 h₀ ▸ h.mem,
    fun hR ↦ le_antisymm ((h.klDiv_le R hR).trans_eq (klDiv_self R)) zero_le⟩

/-- **Csiszár's inequality.** If `Q₀` has the least entropy with respect to `R` in a convex set,
then `H(Q | Q₀) + H(Q₀ | R) ≤ H(Q | R)` for every `Q` in the set. No closedness is needed. -/
theorem IsMinEntropy.klDiv_add_klDiv_le [IsFiniteMeasure R] [IsFiniteMeasure Q]
    [IsFiniteMeasure Q₀] (h : IsMinEntropy 𝒬 R Q₀) (hconv : Convex ℝ≥0∞ 𝒬) (hQ : Q ∈ 𝒬) :
    klDiv Q Q₀ + klDiv Q₀ R ≤ klDiv Q R := by
  by_cases hfin : klDiv Q R = ∞
  · simp [hfin]
  have hle : klDiv Q₀ R ≤ klDiv Q R := h.klDiv_le Q hQ
  have hfin₀ : klDiv Q₀ R ≠ ∞ := h.klDiv_ne_top
  have hac : Q ≪ R := (klDiv_ne_top_iff.1 hfin).1
  have hac₀ : Q₀ ≪ R := (klDiv_ne_top_iff.1 hfin₀).1
  -- a step of length `t n` from `Q₀` towards `Q`
  set t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) with ht
  have ht0 (n : ℕ) : 0 < t n := by positivity
  have ht1 (n : ℕ) : 0 ≤ 1 - t n := by
    rw [sub_nonneg, ht]
    exact (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])
  have hab (n : ℕ) : ENNReal.ofReal (1 - t n) + ENNReal.ofReal (t n) = 1 := by
    rw [← ENNReal.ofReal_add (ht1 n) (ht0 n).le, sub_add_cancel, ENNReal.ofReal_one]
  set N : ℕ → Measure Ω := fun n ↦ ENNReal.ofReal (1 - t n) • Q₀ + ENNReal.ofReal (t n) • Q
  have hN (n : ℕ) : IsFiniteMeasure (N n) := by
    have := Q₀.smul_finite (c := ENNReal.ofReal (1 - t n)) ENNReal.ofReal_ne_top
    have := Q.smul_finite (c := ENNReal.ofReal (t n)) ENNReal.ofReal_ne_top
    exact inferInstanceAs (IsFiniteMeasure (_ + _))
  have hbound (n : ℕ) : klDiv Q (N n) ≤ klDiv Q R - klDiv Q₀ R := by
    set a := ENNReal.ofReal (1 - t n)
    set b := ENNReal.ofReal (t n)
    have hb0 : b ≠ 0 := (ENNReal.ofReal_pos.2 (ht0 n)).ne'
    have hmem : N n ∈ 𝒬 := hconv h.mem hQ zero_le zero_le (hab n)
    have h1 : a * klDiv Q₀ R + b * (klDiv Q (N n) + klDiv Q₀ R) ≤
        a * klDiv Q₀ R + b * klDiv Q R := by
      calc a * klDiv Q₀ R + b * (klDiv Q (N n) + klDiv Q₀ R)
          = (a + b) * klDiv Q₀ R + b * klDiv Q (N n) := by ring
        _ ≤ klDiv (N n) R + (a * klDiv Q₀ (N n) + b * klDiv Q (N n)) := by
            rw [hab n, one_mul]
            exact add_le_add (h.klDiv_le _ hmem) le_add_self
        _ = a * klDiv Q₀ R + b * klDiv Q R := (klDiv_compensation_identity Q₀ Q R (hab n)).symm
    have h2 := (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₀)).1 h1
    exact ENNReal.le_sub_of_add_le_right hfin₀
      ((ENNReal.mul_le_mul_iff_right hb0 ENNReal.ofReal_ne_top).1 h2)
  have hlim : Tendsto (fun n ↦ ∫ ω, |((N n).rnDeriv R ω).toReal - (Q₀.rnDeriv R ω).toReal| ∂R)
      atTop (𝓝 0) := by
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
      (∫ ω, |(Q.rnDeriv R ω).toReal - (Q₀.rnDeriv R ω).toReal| ∂R)
    rw [zero_mul] at h0
    refine h0.congr fun n ↦ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [toReal_rnDeriv_smul_add_smul Q₀ Q R (a := ENNReal.ofReal (1 - t n))
      (b := ENNReal.ofReal (t n)) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top] with ω hω
    rw [hω, ENNReal.toReal_ofReal (ht1 n), ENNReal.toReal_ofReal (ht0 n).le]
    change t n * _ = _
    rw [← abs_of_pos (ht0 n), ← abs_mul, abs_of_pos (ht0 n)]
    congr 1
    ring
  have h1 := klDiv_le_liminf (Q := fun _ ↦ Q) hac hac₀ (by simp) hlim
  calc klDiv Q Q₀ + klDiv Q₀ R ≤ (klDiv Q R - klDiv Q₀ R) + klDiv Q₀ R := by
        gcongr
        exact h1.trans ((liminf_le_liminf (Eventually.of_forall hbound)).trans_eq
          (liminf_const _))
    _ = klDiv Q R := tsub_add_cancel_of_le hle

namespace IsMinEntropy

variable {Q' : Measure Ω}

/-- The minimiser is absolutely continuous with respect to the reference measure. -/
theorem ac (h : IsMinEntropy 𝒬 R Q) : Q ≪ R := (klDiv_ne_top_iff.1 h.klDiv_ne_top).1

/-- The minimiser charges every event that some law of finite entropy in the convex set charges. -/
theorem absolutelyContinuous [IsFiniteMeasure R] [IsFiniteMeasure Q] [IsFiniteMeasure Q']
    (h : IsMinEntropy 𝒬 R Q) (hconv : Convex ℝ≥0∞ 𝒬) (hQ' : Q' ∈ 𝒬) (hfin : klDiv Q' R ≠ ∞) :
    Q' ≪ Q :=
  (klDiv_ne_top_iff.1 (ne_top_of_le_ne_top hfin
    (le_self_add.trans (h.klDiv_add_klDiv_le hconv hQ')))).1

/-- The log-density of the minimiser is integrable under every law of finite entropy in the convex
set. -/
theorem integrable_llr [IsFiniteMeasure R] [IsFiniteMeasure Q] [IsFiniteMeasure Q']
    (h : IsMinEntropy 𝒬 R Q) (hconv : Convex ℝ≥0∞ 𝒬) (hQ' : Q' ∈ 𝒬) (hfin : klDiv Q' R ≠ ∞) :
    Integrable (llr Q R) Q' :=
  integrable_llr_of_klDiv_ne_top hfin
    (ne_top_of_le_ne_top hfin (le_self_add.trans (h.klDiv_add_klDiv_le hconv hQ'))) h.ac

/-- The expectation of the log-density of the minimiser, under a law of finite entropy in the convex
set, is at least the least entropy. For probability measures this is Csiszár's inequality again. -/
theorem toReal_klDiv_le_integral_llr [IsProbabilityMeasure R] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure Q'] (h : IsMinEntropy 𝒬 R Q) (hconv : Convex ℝ≥0∞ 𝒬) (hQ' : Q' ∈ 𝒬)
    (hfin : klDiv Q' R ≠ ∞) : (klDiv Q R).toReal ≤ ∫ ω, llr Q R ω ∂Q' := by
  have h1 := h.klDiv_add_klDiv_le hconv hQ'
  have h2 : klDiv Q' Q ≠ ∞ := ne_top_of_le_ne_top hfin (le_self_add.trans h1)
  rw [integral_llr_eq_toReal_klDiv_sub hfin h2 h.ac, le_sub_iff_add_le',
    ← ENNReal.toReal_add h2 h.klDiv_ne_top]
  exact ENNReal.toReal_mono hfin h1

end IsMinEntropy

/-- Two laws whose entropies exceed that of their midpoint by little have close densities. -/
theorem integral_abs_rnDeriv_sub_le_of_midpoint {Q₁ Q₂ : Measure Ω} [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure Q₂] [IsFiniteMeasure R] {I : ℝ≥0∞} {e₁ e₂ : ℝ} (hI : I ≠ ∞)
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (h₁ : klDiv Q₁ R ≤ I + ENNReal.ofReal e₁)
    (h₂ : klDiv Q₂ R ≤ I + ENNReal.ofReal e₂)
    (hN : I ≤ klDiv ((2⁻¹ : ℝ≥0∞) • Q₁ + (2⁻¹ : ℝ≥0∞) • Q₂) R) :
    ∫ ω, |(Q₁.rnDeriv R ω).toReal - (Q₂.rnDeriv R ω).toReal| ∂R ≤ 4 * √(e₁ + e₂) := by
  set N := (2⁻¹ : ℝ≥0∞) • Q₁ + (2⁻¹ : ℝ≥0∞) • Q₂ with hNdef
  have : IsProbabilityMeasure N :=
    ⟨by simp [hNdef, ENNReal.inv_two_add_inv_two]⟩
  have hsum : klDiv Q₁ N + klDiv Q₂ N ≤ ENNReal.ofReal (e₁ + e₂) := by
    have h1 : I + 2⁻¹ * (klDiv Q₁ N + klDiv Q₂ N) ≤ I + 2⁻¹ * ENNReal.ofReal (e₁ + e₂) := by
      calc I + 2⁻¹ * (klDiv Q₁ N + klDiv Q₂ N)
          ≤ klDiv N R + (2⁻¹ * klDiv Q₁ N + 2⁻¹ * klDiv Q₂ N) := by
            rw [mul_add]
            gcongr
        _ = 2⁻¹ * klDiv Q₁ R + 2⁻¹ * klDiv Q₂ R :=
            (klDiv_compensation_identity Q₁ Q₂ R ENNReal.inv_two_add_inv_two).symm
        _ ≤ 2⁻¹ * (I + ENNReal.ofReal e₁) + 2⁻¹ * (I + ENNReal.ofReal e₂) := by gcongr
        _ = (2⁻¹ + 2⁻¹) * I + 2⁻¹ * ENNReal.ofReal (e₁ + e₂) := by
            rw [ENNReal.ofReal_add he₁ he₂]; ring
        _ = I + 2⁻¹ * ENNReal.ofReal (e₁ + e₂) := by rw [ENNReal.inv_two_add_inv_two, one_mul]
    exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1
      ((ENNReal.add_le_add_iff_left hI).1 h1)
  have hD {S : Measure Ω} [IsProbabilityMeasure S] (hS : klDiv S N ≤ ENNReal.ofReal (e₁ + e₂)) :
      ∫ ω, |(S.rnDeriv R ω).toReal - (N.rnDeriv R ω).toReal| ∂R ≤ 2 * √(e₁ + e₂) := by
    refine (integral_abs_rnDeriv_sub_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS)).trans ?_
    gcongr
    exact ENNReal.toReal_le_of_le_ofReal (add_nonneg he₁ he₂) hS
  have hi {S : Measure Ω} [IsProbabilityMeasure S] :
      Integrable (fun ω ↦ |(S.rnDeriv R ω).toReal - (N.rnDeriv R ω).toReal|) R :=
    (Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv).abs
  calc ∫ ω, |(Q₁.rnDeriv R ω).toReal - (Q₂.rnDeriv R ω).toReal| ∂R
      ≤ ∫ ω, (|(Q₁.rnDeriv R ω).toReal - (N.rnDeriv R ω).toReal| +
          |(Q₂.rnDeriv R ω).toReal - (N.rnDeriv R ω).toReal|) ∂R := by
        refine integral_mono
          (Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv).abs
          (hi.add hi) fun ω ↦ ?_
        dsimp only
        rw [abs_sub_comm (Q₂.rnDeriv R ω).toReal]
        exact abs_sub_le _ _ _
    _ ≤ 2 * √(e₁ + e₂) + 2 * √(e₁ + e₂) := by
        rw [integral_add hi hi]
        exact add_le_add (hD (le_self_add.trans hsum)) (hD (le_add_self.trans hsum))
    _ = 4 * √(e₁ + e₂) := by ring

/-- **The entropy projection.** Let `𝒬` be a convex set of laws, entropy closed with respect to a
finite measure `R`. If some law in `𝒬` has finite entropy with respect to `R`, there is exactly one
law in `𝒬` of least entropy. -/
theorem existsUnique_isMinEntropy_of_isEntropyClosed [IsFiniteMeasure R]
    (hprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q) (hconv : Convex ℝ≥0∞ 𝒬)
    (hclosed : IsEntropyClosed R 𝒬) (hfin : ∃ Q ∈ 𝒬, klDiv Q R ≠ ∞) :
    ∃! Q₀, IsMinEntropy 𝒬 R Q₀ := by
  obtain ⟨Q₁, hQ₁, hfin₁⟩ := hfin
  set I : ℝ≥0∞ := ⨅ Q ∈ 𝒬, klDiv Q R with hIdef
  have hIle {Q : Measure Ω} (hQ : Q ∈ 𝒬) : I ≤ klDiv Q R := iInf₂_le Q hQ
  have hI : I ≠ ∞ := ne_top_of_le_ne_top hfin₁ (hIle hQ₁)
  set e : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have he0 (n : ℕ) : 0 < e n := by positivity
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (n : ℕ) : ∃ Q ∈ 𝒬, klDiv Q R < I + ENNReal.ofReal (e n) := by
    have h : I < I + ENNReal.ofReal (e n) :=
      ENNReal.lt_add_right hI (ENNReal.ofReal_pos.2 (he0 n)).ne'
    simpa only [hIdef, iInf_lt_iff, exists_prop] using h
  choose Q hQ hlt using hex
  have hp (n : ℕ) : IsProbabilityMeasure (Q n) := hprob _ (hQ n)
  have hac (n : ℕ) : Q n ≪ R := (klDiv_ne_top_iff.1 (hlt n).ne_top).1
  -- the minimising sequence converges
  obtain ⟨Q₀, hp₀, hac₀, hlim⟩ := exists_tendsto_integral_abs_rnDeriv_sub hac <| by
    have h0 : Tendsto (fun p : ℕ × ℕ ↦ 4 * √(e p.1 + e p.2)) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      have h := ((he.comp tendsto_fst).add (he.comp tendsto_snd)).sqrt.const_mul 4
      simpa using h
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun p ↦
      integral_abs_rnDeriv_sub_le_of_midpoint hI (he0 _).le (he0 _).le (hlt _).le (hlt _).le
        (hIle (hconv (hQ _) (hQ _) zero_le zero_le ENNReal.inv_two_add_inv_two))) h0
  have hmem : Q₀ ∈ 𝒬 := by
    refine hclosed Q Q₀ (I + 1) (by simp [hI]) hQ (fun n ↦ (hlt n).le.trans ?_) hp₀ hac₀ hlim
    gcongr
    exact ENNReal.ofReal_le_one.2 ((div_le_one (by positivity)).2
      (by linarith [n.cast_nonneg (α := ℝ)]))
  have hle : klDiv Q₀ R ≤ I := by
    have h1 : Tendsto (fun n ↦ I + ENNReal.ofReal (e n)) atTop (𝓝 I) := by
      simpa using tendsto_const_nhds.add (ENNReal.tendsto_ofReal he)
    refine (klDiv_le_liminf_left hac₀ hlim).trans ?_
    rw [← h1.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n ↦ (hlt n).le)
  have hmin : IsMinEntropy 𝒬 R Q₀ :=
    ⟨hmem, ne_top_of_le_ne_top hI hle, fun Q hQ ↦ hle.trans (hIle hQ)⟩
  refine ⟨Q₀, hmin, fun Q' hmin' ↦ ?_⟩
  have := hprob _ hmin'.mem
  -- the entropy of a second minimiser with respect to the first vanishes
  have h := (hmin.klDiv_add_klDiv_le hconv hmin'.mem).trans (hmin'.klDiv_le Q₀ hmem)
  rw [← zero_add (klDiv Q₀ R), ← add_assoc, add_zero] at h
  exact klDiv_eq_zero_iff.1 (le_antisymm
    ((ENNReal.add_le_add_iff_right hmin.klDiv_ne_top).1 h) zero_le)

/-- The minimiser in terms of the real number `H(Q | R)`: it lies among the laws of finite entropy
in `𝒬` and minimises the real entropy there. The restriction to finite entropy cannot be left out,
because the real number is `0` for a law of infinite entropy. -/
theorem isMinEntropy_iff_isMinOn_toReal :
    IsMinEntropy 𝒬 R Q ↔ Q ∈ {Q ∈ 𝒬 | klDiv Q R ≠ ∞} ∧
      IsMinOn (fun Q ↦ (klDiv Q R).toReal) {Q ∈ 𝒬 | klDiv Q R ≠ ∞} Q := by
  refine ⟨fun h ↦ ⟨⟨h.mem, h.klDiv_ne_top⟩, isMinOn_iff.2 fun Q' hQ' ↦
    ENNReal.toReal_mono hQ'.2 (h.klDiv_le Q' hQ'.1)⟩, fun ⟨h, hmin⟩ ↦ ⟨h.1, h.2, fun Q' hQ' ↦ ?_⟩⟩
  by_cases hfin : klDiv Q' R = ∞
  · exact hfin ▸ le_top
  · exact (ENNReal.toReal_le_toReal h.2 hfin).1 (isMinOn_iff.1 hmin Q' ⟨hQ', hfin⟩)

end Projection

/-! ### Expectations of unbounded functions under laws of bounded entropy -/

section Expectation

variable {R Q : Measure Ω} {h : Ω → ℝ}

/-- The laws of bounded entropy have uniformly small tails: the level `L` depends on the bound `K`
and not on the law. -/
theorem exists_forall_integral_tail_le_of_klDiv_le [IsProbabilityMeasure R]
    (hexp : ∀ t : ℝ, Integrable (fun ω ↦ exp (t * h ω)) R) {K : ℝ≥0∞} (hK : K ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ Q : Measure Ω, IsProbabilityMeasure Q → klDiv Q R ≤ K →
      Integrable (fun ω ↦ max (|h ω| - L) 0) Q ∧ ∫ ω, max (|h ω| - L) 0 ∂Q ≤ ε := by
  have hm : AEMeasurable h R :=
    aemeasurable_of_aemeasurable_exp (by simpa using (hexp 1).aemeasurable)
  set t := (K.toReal + 1) / ε with ht
  have ht0 : 0 < t := by positivity
  have habs : Integrable (fun ω ↦ exp (t * |h ω|)) R := integrable_exp_mul_abs (hexp t) (hexp (-t))
  have hle (n : ℕ) (ω : Ω) : ‖exp (t * max (|h ω| - n) 0)‖ ≤ exp (t * |h ω|) := by
    rw [norm_of_nonneg (exp_pos _).le]
    gcongr
    exact max_le (by linarith [n.cast_nonneg (α := ℝ)]) (abs_nonneg _)
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun ω ↦ exp (t * max (|h ω| - n) 0)) R :=
    (by fun_prop : AEMeasurable (fun ω ↦ exp (t * max (|h ω| - n) 0)) R).aestronglyMeasurable
  have hint (n : ℕ) : Integrable (fun ω ↦ exp (t * max (|h ω| - n) 0)) R :=
    habs.mono' (hmeas n) (ae_of_all _ (hle n))
  have hlim : Tendsto (fun n : ℕ ↦ log (∫ ω, exp (t * max (|h ω| - n) 0) ∂R)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ∫ ω, exp (t * max (|h ω| - n) 0) ∂R) atTop
        (𝓝 (∫ _, 1 ∂R)) := by
      refine tendsto_integral_of_dominated_convergence _ hmeas habs
        (fun n ↦ ae_of_all _ (hle n)) (ae_of_all _ fun ω ↦ tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop ⌈|h ω|⌉₊] with n hn
      rw [max_eq_right (sub_nonpos.2 (Nat.ceil_le.1 hn)), mul_zero, exp_zero]
    rw [integral_const, probReal_univ, one_smul] at h1
    simpa using h1.log one_ne_zero
  obtain ⟨n, hn⟩ := (hlim.eventually_le_const one_pos).exists
  refine ⟨n, n.cast_nonneg, fun Q _ hQ ↦ ?_⟩
  have hQ' : klDiv Q R ≠ ∞ := ne_top_of_le_ne_top hK hQ
  have hi := integrable_of_klDiv_ne_top_of_nonneg hQ'
    (ae_of_all _ fun ω ↦ mul_nonneg ht0.le (le_max_right (|h ω| - n) 0)) (hint n)
  refine ⟨by simpa [ht0.ne'] using hi.const_mul t⁻¹, le_of_mul_le_mul_left ?_ ht0⟩
  have h2 := integral_le_toReal_klDiv_add_log hQ' hi (hint n)
  rw [integral_const_mul] at h2
  have h3 : t * ε = K.toReal + 1 := by rw [ht]; field_simp
  linarith [ENNReal.toReal_mono hK hQ]

/-- **Expectations pass to the limit under a bound on the entropy.** Let the densities of the laws
`Qs n` converge in `L¹(R)` to the density of `Q`, with entropies bounded by a finite constant. Then
the expectations of every function with all exponential moments under `R` converge. -/
theorem tendsto_integral_of_klDiv_le [IsProbabilityMeasure R] [IsProbabilityMeasure Q]
    {Qs : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (Qs n)] {K : ℝ≥0∞} (hQ : Q ≪ R)
    (hK : K ≠ ∞) (hQs : ∀ n, klDiv (Qs n) R ≤ K)
    (hlim : Tendsto (fun n ↦ ∫ ω, |((Qs n).rnDeriv R ω).toReal - (Q.rnDeriv R ω).toReal| ∂R)
      atTop (𝓝 0)) (hexp : ∀ t : ℝ, Integrable (fun ω ↦ exp (t * h ω)) R) :
    Tendsto (fun n ↦ ∫ ω, h ω ∂(Qs n)) atTop (𝓝 (∫ ω, h ω ∂Q)) := by
  have hm : AEMeasurable h R :=
    aemeasurable_of_aemeasurable_exp (by simpa using (hexp 1).aemeasurable)
  have hQK : klDiv Q R ≤ K := (klDiv_le_liminf_left hQ hlim).trans
    ((liminf_le_liminf (Eventually.of_forall hQs)).trans_eq (liminf_const K))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨L, hL, htail⟩ := exists_forall_integral_tail_le_of_klDiv_le hexp hK
    (show 0 < ε / 4 by positivity)
  -- `g` is the function `h` cut off at the levels `-L` and `L`
  set g : Ω → ℝ := fun ω ↦ max (-L) (min (h ω) L) with hg
  have hgm : AEMeasurable g R := by fun_prop
  have hgL (ω : Ω) : |g ω| ≤ L :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hgh (ω : Ω) : |h ω - g ω| ≤ max (|h ω| - L) 0 := by
    simp only [hg]
    rcases le_total (h ω) L with h1 | h1
    · rcases le_total (-L) (h ω) with h2 | h2
      · simp [min_eq_left h1, max_eq_right h2]
      · rw [min_eq_left h1, max_eq_left h2, abs_of_nonpos (by linarith)]
        exact le_max_of_le_left (by linarith [neg_abs_le (h ω)])
    · rw [min_eq_right h1, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      exact le_max_of_le_left (by linarith [le_abs_self (h ω)])
  -- the cut-off changes the expectations by at most `ε / 4`, uniformly
  have hcut (Q' : Measure Ω) (_ : IsProbabilityMeasure Q') (hQ' : klDiv Q' R ≤ K) :
      |∫ ω, h ω ∂Q' - ∫ ω, (Q'.rnDeriv R ω).toReal * g ω ∂R| ≤ ε / 4 := by
    obtain ⟨hi, hle⟩ := htail Q' ‹_› hQ'
    have hac := (klDiv_ne_top_iff.1 (ne_top_of_le_ne_top hK hQ')).1
    have hgi : Integrable g Q' := .of_bound (hgm.mono_ac hac).aestronglyMeasurable L
      (ae_of_all _ hgL)
    have hdi : Integrable (fun ω ↦ h ω - g ω) Q' :=
      hi.mono' ((hm.sub hgm).mono_ac hac).aestronglyMeasurable (ae_of_all _ hgh)
    have hhi : Integrable h Q' :=
      (hdi.add hgi).congr (ae_of_all _ fun ω ↦ sub_add_cancel (h ω) (g ω))
    rw [integral_toReal_rnDeriv_mul hac, ← integral_sub hhi hgi]
    exact abs_integral_le_integral_abs.trans ((integral_mono hdi.abs hi hgh).trans hle)
  -- the expectations of the bounded function converge
  have hmain (n : ℕ) : |∫ ω, ((Qs n).rnDeriv R ω).toReal * g ω ∂R -
      ∫ ω, (Q.rnDeriv R ω).toReal * g ω ∂R| ≤
      L * ∫ ω, |((Qs n).rnDeriv R ω).toReal - (Q.rnDeriv R ω).toReal| ∂R := by
    have hbdd (Q' : Measure Ω) [IsProbabilityMeasure Q'] :
        Integrable (fun ω ↦ (Q'.rnDeriv R ω).toReal * g ω) R :=
      Measure.integrable_toReal_rnDeriv.mul_bdd hgm.aestronglyMeasurable (ae_of_all _ hgL)
    rw [← integral_sub (hbdd _) (hbdd _), ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono ((hbdd _).sub (hbdd _)).abs
      ((Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv).abs.const_mul L)
      fun ω ↦ ?_)
    simp only [← sub_mul, abs_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hgL ω) (abs_nonneg _)
  have hsmall := (hlim.const_mul L).eventually_lt_const
    (show L * 0 < ε / 4 by rw [mul_zero]; positivity)
  filter_upwards [hsmall] with n hn
  rw [Real.dist_eq]
  have h1 := abs_le.1 (hcut (Qs n) inferInstance (hQs n))
  have h2 := abs_le.1 (hcut Q inferInstance hQK)
  have h3 := abs_le.1 ((hmain n).trans hn.le)
  rw [abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end Expectation

end MathFinLib
