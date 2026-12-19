/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import MathFinLib.Models.Jumps.JumpDiffusionLevy
public import MathFinLib.Models.Jumps.JumpDiffusionProcess
public import MathFinLib.Probability.Laws.Esscher
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The law at one date determines the drift, the Gaussian variance and the Lévy measure

The log-return law over a time `τ > 0` of a jump-diffusion with drift `b`, volatility coefficient
`σ`, jump rate `Λ` and jump law `ν` (`jumpDiffusionIncrementLaw`) determines the drift `b`, the
Gaussian variance `σ²` and the Lévy measure `Λν` away from `0`, with no condition on `ν`. The sign
of `σ` is not determined, since the Gaussian part is symmetric, and the rate `Λ` and the jump law
`ν` enter only through their product off `0`: jumps of size `0` do not move the log-price. This is
the uniqueness in the Lévy–Khintchine representation for compound-Poisson jumps, read off a single
date.

* `eq_zero_of_continuous_of_exp_eq_one`: a continuous `g : ℝ → ℂ` with `exp ∘ g = 1` and `g 0 = 0`
  vanishes, since its imaginary part takes values in `2πℤ` and cannot cross `π`.
* `jumpDiffusionCharExponent_eq_levy`: `ψ(u) = ibu − σ²u²/2 + ∫ (e^{iux} − 1) Π(dx)`, where `Π` is
  `Λν` restricted to `x ≠ 0`. The exponent sees the jumps only through `Π`.
* `eq_zero_of_abs_le`: a real quadratic and linear term bounded for all `u` vanish.
* `jumpDiffusionIncrementLaw_eq_iff`: two log-return laws at the same date `τ > 0` are equal iff
  their drifts agree, their Gaussian variances agree and their Lévy measures agree off `0`.

The proof reads `ψ` off the law: the characteristic functions `exp(τψ)` agree, and the continuous
difference `τ(ψ₁ − ψ₂)` takes values in `2πiℤ` and vanishes at `0`, so it vanishes. The jump
parts of `ψ₁` and `ψ₂` are characteristic functions of finite measures, hence bounded, while the
Gaussian and drift parts are a polynomial of degree two; a bounded polynomial is constant, which
gives `b` and `σ²`. What remains is `Λ₁φ₁ − Λ₂φ₂ = Λ₁ − Λ₂`, the equality of the characteristic
functions of the finite measures `Λ₁ν₁ + Λ₂δ₀` and `Λ₂ν₂ + Λ₁δ₀`, which are therefore equal
(`Measure.ext_of_charFun`); off `0` they are the Lévy measures.

## Main results

* `eq_zero_of_continuous_of_exp_eq_one`, `eq_zero_of_abs_le`: the two elementary steps above.
* `jumpDiffusionCharExponent_eq_levy`: the Lévy–Khintchine form of the exponent.
* `jumpDiffusionIncrementLaw_eq_iff`: two log-return laws at a date `τ > 0` agree iff the drifts
  agree, the Gaussian variances `σ²` agree and the Lévy measures `Λν` agree off `0`.

## References

* [Cont and Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]
* [Sato, *Lévy Processes and Infinitely Divisible Distributions*][Sato1999]

## Tags

identifiability, Lévy measure, calibration from one date, characteristic function,
drift and variance recovery, MSC 60G51, MSC 91G20, MSC 62F10
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

/-- A continuous function into `ℂ` with `exp ∘ g = 1` that vanishes at `0` vanishes: each value
is `2πi·n` for an integer `n`, so the imaginary part is continuous with values in `2πℤ`, and by the
intermediate value theorem it cannot leave `0` without passing through `π` or `−π`. -/
lemma eq_zero_of_continuous_of_exp_eq_one {g : ℝ → ℂ} (hg : Continuous g)
    (h : ∀ u, Complex.exp (g u) = 1) (h0 : g 0 = 0) (u : ℝ) : g u = 0 := by
  have hn (x : ℝ) : ∃ n : ℤ, g x = ((2 * π * n : ℝ) : ℂ) * Complex.I := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h x)
    exact ⟨n, by rw [hn]; push_cast; ring⟩
  have him (x : ℝ) : ∃ n : ℤ, (g x).im = 2 * π * n := by
    obtain ⟨n, hx⟩ := hn x
    exact ⟨n, by rw [hx]; simp⟩
  have hcont : Continuous fun x ↦ (g x).im := Complex.continuous_im.comp hg
  -- the imaginary part cannot take the value `±π`
  have hπ (x : ℝ) (v : ℝ) (hv : v = π ∨ v = -π) : (g x).im ≠ v := by
    intro hx
    obtain ⟨n, hn⟩ := him x
    have h2 : (2 * n : ℝ) = 1 ∨ (2 * n : ℝ) = -1 := by
      rcases hv with rfl | rfl
      · have h1 : π * (2 * n - 1) = 0 := by linarith
        have := (mul_eq_zero.1 h1).resolve_left Real.pi_pos.ne'
        left
        linarith
      · have h1 : π * (2 * n + 1) = 0 := by linarith
        have := (mul_eq_zero.1 h1).resolve_left Real.pi_pos.ne'
        right
        linarith
    rcases h2 with h2 | h2
    · have : (2 * n : ℤ) = 1 := by exact_mod_cast h2
      omega
    · have : (2 * n : ℤ) = -1 := by exact_mod_cast h2
      omega
  have himu : (g u).im = 0 := by
    obtain ⟨n, hu⟩ := him u
    by_contra hne
    have h00 : (g 0).im = 0 := by rw [h0]; simp
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `(g u).im < 0`, so `(g u).im ≤ −2π ≤ −π`
      have hn1 : n ≤ -1 := by
        by_contra hn1
        have : (0 : ℝ) ≤ n := by exact_mod_cast (by omega : (0 : ℤ) ≤ n)
        linarith [mul_nonneg Real.pi_pos.le this]
      have hle : (g u).im ≤ -π := by
        have : (n : ℝ) ≤ -1 := by exact_mod_cast hn1
        linarith [mul_le_mul_of_nonneg_left this Real.pi_pos.le, Real.pi_pos]
      obtain ⟨c, -, hc⟩ := intermediate_value_uIcc (a := 0) (b := u)
        hcont.continuousOn (show -π ∈ uIcc ((g 0).im) ((g u).im) from
          Set.mem_uIcc.2 (Or.inr ⟨hle, by rw [h00]; linarith [Real.pi_pos]⟩))
      exact hπ c (-π) (Or.inr rfl) hc
    · have hn1 : 1 ≤ n := by
        by_contra hn1
        have : (n : ℝ) ≤ 0 := by exact_mod_cast (by omega : n ≤ 0)
        linarith [mul_nonneg Real.pi_pos.le (neg_nonneg.2 this)]
      have hle : π ≤ (g u).im := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        linarith [mul_le_mul_of_nonneg_left this Real.pi_pos.le, Real.pi_pos]
      obtain ⟨c, -, hc⟩ := intermediate_value_uIcc (a := 0) (b := u)
        hcont.continuousOn (show π ∈ uIcc ((g 0).im) ((g u).im) from
          Set.mem_uIcc.2 (Or.inl ⟨by rw [h00]; linarith [Real.pi_pos], hle⟩))
      exact hπ c π (Or.inl rfl) hc
  obtain ⟨n, hx⟩ := hn u
  have : (2 * π * n : ℝ) = 0 := by
    rw [hx] at himu
    simpa using himu
  rw [hx, this]
  simp

/-- A real quadratic term and a real linear term that are bounded for all `u` vanish. -/
lemma eq_zero_of_abs_le {A C M : ℝ} (hA : ∀ u : ℝ, |A * u ^ 2 / 2| ≤ M)
    (hC : ∀ u : ℝ, |C * u| ≤ M) : A = 0 ∧ C = 0 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hA 0)
  constructor
  · by_contra hA0
    have hpos : 0 < |A| := abs_pos.2 hA0
    obtain ⟨t, ht0, htA⟩ : ∃ t : ℝ, 0 ≤ t ∧ |A| * t = 2 * M :=
      ⟨2 * M / |A|, by positivity, by field_simp⟩
    have h := hA (t + 1)
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (t + 1)), abs_two] at h
    nlinarith [mul_nonneg hpos.le (sq_nonneg t)]
  · by_contra hC0
    have hpos : 0 < |C| := abs_pos.2 hC0
    obtain ⟨t, ht0, htC⟩ : ∃ t : ℝ, 0 ≤ t ∧ |C| * t = M :=
      ⟨M / |C|, by positivity, by field_simp⟩
    have h := hC (t + 1)
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ t + 1)] at h
    nlinarith

/-- The character `x ↦ e^{itx}` is integrable for a finite measure: it has norm `1`. -/
lemma integrable_cexp_mul_I {μ : Measure ℝ} [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (t * x * Complex.I)) μ :=
  (integrable_const (1 : ℝ)).mono
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (t * x * Complex.I)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      simpa only [norm_one, ← Complex.ofReal_mul] using
        (Complex.norm_exp_ofReal_mul_I (t * x)).le)

/-- **The characteristic function of the finite measure `Λν + c·δ₀`** is `Λφ_ν + c`. -/
lemma charFun_smul_add_dirac (Λ c : ℝ≥0) (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℝ) :
    charFun (Λ • ν + c • Measure.dirac (0 : ℝ)) t = Λ * charFun ν t + c := by
  rw [charFun_apply_real, integral_add_measure (integrable_cexp_mul_I t).smul_measure_nnreal
      ((integrable_dirac (f := fun x : ℝ ↦ Complex.exp (t * x * Complex.I)) (a := 0)
        eNorm_lt_top).smul_measure_nnreal),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac,
    ← charFun_apply_real, NNReal.smul_def, NNReal.smul_def, Complex.real_smul, Complex.real_smul]
  simp

/-- **The Lévy–Khintchine form of the exponent**: `ψ(u) = ibu − σ²u²/2 + ∫ (e^{iux} − 1) Π(dx)`,
where `Π` is the Lévy measure `Λν` restricted to `x ≠ 0`. Jumps of size `0` contribute nothing. -/
lemma jumpDiffusionCharExponent_eq_levy (b σ : ℝ) (Λ : ℝ≥0) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (u : ℝ) :
    jumpDiffusionCharExponent b σ Λ ν u
      = b * u * Complex.I - σ ^ 2 * u ^ 2 / 2
        + ∫ x, (Complex.exp (u * x * Complex.I) - 1) ∂((Λ • ν).restrict {0}ᶜ) := by
  have hf : Integrable (fun x : ℝ ↦ Complex.exp (u * x * Complex.I) - 1) (Λ • ν) :=
    ((integrable_cexp_mul_I u).sub (integrable_const 1)).smul_measure_nnreal
  have h0 : ∫ x in {0}, (Complex.exp (u * x * Complex.I) - 1) ∂(Λ • ν) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [mem_singleton_iff.1 hx]
  have h := integral_add_compl (measurableSet_singleton (0 : ℝ)) hf
  rw [h0, zero_add, integral_smul_nnreal_measure,
    integral_sub (μ := ν) (integrable_cexp_mul_I u) (integrable_const 1), ← charFun_apply_real,
    integral_const, probReal_univ, one_smul, NNReal.smul_def, Complex.real_smul] at h
  rw [jumpDiffusionCharExponent, h]

/-- **The law at one date determines the drift, the Gaussian variance and the Lévy measure.**
Two jump-diffusion log-return laws at the same date `τ > 0` are equal iff their drifts agree, their
Gaussian variances `σ²` agree and their Lévy measures `Λν` agree off `0`. No condition on the jump
laws is needed. -/
theorem jumpDiffusionIncrementLaw_eq_iff {b₁ b₂ σ₁ σ₂ : ℝ} {Λ₁ Λ₂ : ℝ≥0} {ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] {τ : ℝ≥0} (hτ : 0 < τ) :
    jumpDiffusionIncrementLaw b₁ σ₁ Λ₁ ν₁ τ = jumpDiffusionIncrementLaw b₂ σ₂ Λ₂ ν₂ τ ↔
      b₁ = b₂ ∧ σ₁ ^ 2 = σ₂ ^ 2 ∧ (Λ₁ • ν₁).restrict {0}ᶜ = (Λ₂ • ν₂).restrict {0}ᶜ := by
  have hlaw (b σ : ℝ) (Λ : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν] (u : ℝ) :
      charFun (jumpDiffusionIncrementLaw b σ Λ ν τ) u
        = Complex.exp (τ * jumpDiffusionCharExponent b σ Λ ν u) :=
    charFun_jumpDiffusionIncrementLaw (b := b) (σ := σ) (Λ := Λ) (ν := ν) τ u
  constructor
  · intro h
    -- the exponents agree: the difference is continuous, `exp = 1`, and vanishes at `0`
    have hψ (u : ℝ) : jumpDiffusionCharExponent b₁ σ₁ Λ₁ ν₁ u
        = jumpDiffusionCharExponent b₂ σ₂ Λ₂ ν₂ u := by
      have hcont (b σ : ℝ) (Λ : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
          Continuous (jumpDiffusionCharExponent b σ Λ ν) := by
        have := continuous_charFun (μ := ν)
        unfold jumpDiffusionCharExponent
        fun_prop
      have hz (b σ : ℝ) (Λ : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
          jumpDiffusionCharExponent b σ Λ ν 0 = 0 := by
        simp [jumpDiffusionCharExponent, probReal_univ]
      have key := eq_zero_of_continuous_of_exp_eq_one
        (g := fun u ↦ τ * (jumpDiffusionCharExponent b₁ σ₁ Λ₁ ν₁ u
          - jumpDiffusionCharExponent b₂ σ₂ Λ₂ ν₂ u))
        (by have := hcont b₁ σ₁ Λ₁ ν₁; have := hcont b₂ σ₂ Λ₂ ν₂; fun_prop)
        (fun u ↦ by
          have e : Complex.exp (τ * jumpDiffusionCharExponent b₁ σ₁ Λ₁ ν₁ u)
              = Complex.exp (τ * jumpDiffusionCharExponent b₂ σ₂ Λ₂ ν₂ u) := by
            rw [← hlaw b₁ σ₁ Λ₁ ν₁ u, ← hlaw b₂ σ₂ Λ₂ ν₂ u, h]
          rw [mul_sub, Complex.exp_sub, e, div_self (Complex.exp_ne_zero _)])
        (by simp [hz]) u
      have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
      exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hτ')
    -- the polynomial parts are bounded, hence agree
    have hbd (u : ℝ) : ‖((((σ₁ ^ 2 - σ₂ ^ 2) * u ^ 2 / 2 : ℝ)) : ℂ)
        + (((b₂ - b₁) * u : ℝ) : ℂ) * Complex.I‖ ≤ 2 * (Λ₁ + Λ₂) := by
      have heq : ((((σ₁ ^ 2 - σ₂ ^ 2) * u ^ 2 / 2 : ℝ)) : ℂ)
          + (((b₂ - b₁) * u : ℝ) : ℂ) * Complex.I
          = Λ₁ * charFun ν₁ u - Λ₂ * charFun ν₂ u - ((Λ₁ : ℂ) - Λ₂) := by
        have := hψ u
        simp only [jumpDiffusionCharExponent] at this
        push_cast
        linear_combination -this
      rw [heq]
      calc _ ≤ ‖(Λ₁ : ℂ) * charFun ν₁ u - Λ₂ * charFun ν₂ u‖ + ‖((Λ₁ : ℂ) - Λ₂)‖ := norm_sub_le _ _
        _ ≤ (Λ₁ + Λ₂) + (Λ₁ + Λ₂) := by
          refine add_le_add ?_ ?_
          · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
              exact mul_le_of_le_one_right (NNReal.coe_nonneg _) (norm_charFun_le_one _)
            · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
              exact mul_le_of_le_one_right (NNReal.coe_nonneg _) (norm_charFun_le_one _)
          · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
              simp [Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        _ = 2 * (Λ₁ + Λ₂) := by ring
    have hre (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp
    have him' (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp
    obtain ⟨hA, hC⟩ := eq_zero_of_abs_le (A := σ₁ ^ 2 - σ₂ ^ 2) (C := b₂ - b₁)
      (M := 2 * (Λ₁ + Λ₂))
      (fun u ↦ by
        have := (Complex.abs_re_le_norm _).trans (hbd u)
        rwa [hre] at this)
      (fun u ↦ by
        have := (Complex.abs_im_le_norm _).trans (hbd u)
        rwa [him'] at this)
    have hσ : σ₁ ^ 2 = σ₂ ^ 2 := by linarith
    have hb : b₁ = b₂ := by linarith
    -- what remains is the equality of two finite measures
    have hM : (Λ₁ • ν₁ + Λ₂ • Measure.dirac (0 : ℝ)) = Λ₂ • ν₂ + Λ₁ • Measure.dirac (0 : ℝ) := by
      refine Measure.ext_of_charFun (funext fun u ↦ ?_)
      rw [charFun_smul_add_dirac, charFun_smul_add_dirac]
      have := hψ u
      simp only [jumpDiffusionCharExponent, hb] at this
      have hσ' : (σ₁ : ℂ) ^ 2 = σ₂ ^ 2 := by exact_mod_cast hσ
      rw [hσ'] at this
      linear_combination this
    have hδ : (Measure.dirac (0 : ℝ)).restrict {0}ᶜ = 0 :=
      Measure.restrict_eq_zero.2 ((dirac_eq_zero_iff_notMem (measurableSet_singleton 0).compl).2
        (by simp))
    refine ⟨hb, hσ, ?_⟩
    have := congrArg (fun m : Measure ℝ ↦ m.restrict {0}ᶜ) hM
    simpa only [Measure.restrict_add, Measure.restrict_smul, hδ, smul_zero, add_zero] using this
  · rintro ⟨hb, hσ, hLevy⟩
    refine Measure.ext_of_charFun (funext fun u ↦ ?_)
    rw [hlaw, hlaw, jumpDiffusionCharExponent_eq_levy, jumpDiffusionCharExponent_eq_levy, hb,
      hLevy]
    have hσ' : (σ₁ : ℂ) ^ 2 = σ₂ ^ 2 := by exact_mod_cast hσ
    rw [hσ']

end MathFinLib
