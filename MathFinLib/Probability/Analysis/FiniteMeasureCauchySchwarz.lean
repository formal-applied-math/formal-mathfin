/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

/-! # Cauchy–Schwarz in expectation

The real `L²` inequality `∫|f·g| ≤ √(∫ f²)·√(∫ g²)`, read off Mathlib's Hölder inequality
`integral_mul_norm_le_Lp_mul_Lq` at exponents `2, 2`, and its cases against the constant `1`:
`(∫ f)² ≤ ν(univ)·∫ f²` on a finite measure, and `∫|f| ≤ √(∫ f²)` on a probability measure.
Mathlib's `L²` Cauchy–Schwarz is stated for inner products of `Lp` classes, and Jensen
(`ConvexOn.map_integral_le`) gives only the probability case of the second, so the real forms are
assembled once here.

Used in the convergence of the drifts in Girsanov's theorem (`GirsanovPredictableTheta`), at `ν`
the Lebesgue measure on an interval of times, and in the `L¹` bounds of the adapted quadratic
variation (`AdaptedQuadraticVariation`).

The same inequality at the centred variables `X − E X`, `Y − E Y` is Cauchy–Schwarz for the
covariance, `cov(X, Y) ≤ √Var X · √Var Y` (`covariance_le_sqrt_mul_sqrt`). Expanding
`Var(X + Y)` makes the standard deviation subadditive (`sqrt_variance_add_le`). Mathlib has the
covariance calculus but neither inequality. Consumed by the standard-deviation principle and the
Gaussian VaR subadditivity.

## Main results

* `integral_abs_mul_le_sqrt_mul_sqrt`: `∫|f·g| ≤ √(∫ f²)·√(∫ g²)` for `f, g` in `L²(ν)`.
* `abs_integral_mul_le_sqrt_mul_sqrt`: the same bound for `|∫ f·g|`.
* `sqrt_integral_sq_le_add`: Minkowski's inequality `√(∫ g²) ≤ √(∫ f²) + √(∫ (f - g)²)`.
* `le_of_le_sqrt_mul_sqrt`: `a ≤ √C·√a` gives `a ≤ C`, the step that ends a duality argument.
* `sum_sq_integral_mul_le`: for bounded `φ` and a bounded vector `g`, the sum over `j` of the
  squares of `∫ φ g_j` is at most the squared bound times the squared mass.
* `sq_integral_le_measureReal_mul`: `(∫ f)² ≤ ν(univ)·∫ f²` on a finite measure.
* `rpow_lintegral_le_measure_univ_rpow_mul`: `(∫⁻ f)^p ≤ ν(univ)^(p-1)·∫⁻ f^p` for `p ≥ 1`, on any
  measure and for any function.
* `sq_lintegral_le_measure_univ_mul`: its case `p = 2`.
* `lintegral_mul_rpow_le`: Cauchy–Schwarz for `∫⁻ (f g)^p`.
* `memLp_two_iff_lintegral`: `f` is in `L²(ν)` exactly when `∫⁻ ‖f‖²` is finite.
* `sq_sum_le_card_mul`: `(∑ f)² ≤ n ∑ f²` for a finite sum in `ℝ≥0∞`, with the cases of two and
  three terms.
* `integral_abs_le_sqrt_integral_sq`: `∫|f| ≤ √(∫ f²)` on a probability measure.
* `covariance_sq_le_variance_mul`: `Cov(X, Y)² ≤ Var X · Var Y`, from the discriminant of
  `t ↦ Var(X + t Y)`.
* `covariance_le_sqrt_mul_sqrt`: `cov(X, Y) ≤ √Var X · √Var Y` for `X, Y` in `L²(P)`.
* `sqrt_variance_add_le`: `√Var(X + Y) ≤ √Var X + √Var Y` for `X, Y` in `L²(P)`.
* `sqrt_variance_add_of_covariance_eq`: equality when `cov(X, Y) = √Var X · √Var Y`.

## References

* [*QRM Exercise Book*][QRMExerciseBook], Ex. 8.11

## Tags

Cauchy–Schwarz inequality, Hölder inequality, covariance bound, standard deviation subadditivity,
L2 bound, MSC 60E15, MSC 28A25
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MathFinLib

variable {α : Type*} {m : MeasurableSpace α} {ν : Measure α}

/-- **Cauchy–Schwarz in expectation**: `∫|f·g| ≤ √(∫ f²)·√(∫ g²)`, Hölder at exponents `2, 2`. -/
theorem integral_abs_mul_le_sqrt_mul_sqrt {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ∫ a, |f a * g a| ∂ν ≤ √(∫ a, f a ^ 2 ∂ν) * √(∫ a, g a ^ 2 ∂ν) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := ν) Real.HolderConjugate.two_two (f := f) (g := g)
    (by rwa [ENNReal.ofReal_ofNat]) (by rwa [ENNReal.ofReal_ofNat])
  have hsq (x : ℝ) : |x| ^ (2 : ℝ) = x ^ 2 := by rw [Real.rpow_two, sq_abs]
  simpa only [Real.norm_eq_abs, hsq, ← Real.sqrt_eq_rpow, ← abs_mul] using h

/-- Cauchy–Schwarz with the absolute value outside: `|∫ f·g| ≤ √(∫ f²)·√(∫ g²)`. -/
theorem abs_integral_mul_le_sqrt_mul_sqrt {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    |∫ a, f a * g a ∂ν| ≤ √(∫ a, f a ^ 2 ∂ν) * √(∫ a, g a ^ 2 ∂ν) :=
  abs_integral_le_integral_abs.trans (integral_abs_mul_le_sqrt_mul_sqrt hf hg)

/-- **Minkowski's inequality in `L²`**, in the form of a perturbation bound:
`√(∫ g²) ≤ √(∫ f²) + √(∫ (f - g)²)`. -/
theorem sqrt_integral_sq_le_add {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    √(∫ a, g a ^ 2 ∂ν) ≤ √(∫ a, f a ^ 2 ∂ν) + √(∫ a, (f a - g a) ^ 2 ∂ν) := by
  have hd : MemLp (fun a ↦ f a - g a) 2 ν := hf.sub hg
  have h := (abs_le.1 (abs_integral_mul_le_sqrt_mul_sqrt hf hd)).1
  have hs : ∫ a, g a ^ 2 ∂ν = ∫ a, f a ^ 2 ∂ν + ∫ a, (f a - g a) ^ 2 ∂ν
      - 2 * ∫ a, f a * (f a - g a) ∂ν := by
    have h1 (a : α) : g a ^ 2 = f a ^ 2 + (f a - g a) ^ 2 - 2 * (f a * (f a - g a)) := by ring
    have h2 : Integrable (fun a ↦ f a ^ 2 + (f a - g a) ^ 2) ν :=
      hf.integrable_sq.add hd.integrable_sq
    have h3 : Integrable (fun a ↦ 2 * (f a * (f a - g a))) ν := (hf.integrable_mul hd).const_mul 2
    simp_rw [h1]
    rw [integral_sub h2 h3, integral_add hf.integrable_sq hd.integrable_sq, integral_const_mul]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), hs]
  linarith

/-- A number that is at most the geometric mean of `C` and itself is at most `C`. After
Cauchy–Schwarz this bounds a squared norm. -/
theorem le_of_le_sqrt_mul_sqrt {C a : ℝ} (hC : 0 ≤ C) (h : a ≤ √C * √a) : a ≤ C := by
  rw [← Real.sqrt_mul hC] at h
  by_contra hlt
  have h2 := (Real.le_sqrt' (lt_of_le_of_lt hC (not_le.1 hlt))).1 h
  nlinarith [not_le.1 hlt]

/-- The squared length of the vector `(κ(φ g_j))_j` is at most `(C Cg)² κ(E)²`. -/
lemma sum_sq_integral_mul_le {E J : Type*} [MeasurableSpace E] [Fintype J] (κ : Measure E)
    [IsFiniteMeasure κ] {φ : E → ℝ} (hφ : AEStronglyMeasurable φ κ) {C Cg : ℝ}
    (hC : ∀ x, |φ x| ≤ C) {g : E → EuclideanSpace ℝ J} (hg : AEStronglyMeasurable g κ)
    (hgC : ∀ x, ‖g x‖ ≤ Cg) :
    ∑ j, (∫ x, φ x * g x j ∂κ) ^ 2 ≤ (C * Cg) ^ 2 * κ.real Set.univ ^ 2 := by
  have hb (x : E) : ‖φ x • g x‖ ≤ C * Cg := by
    rw [norm_smul]
    exact mul_le_mul (hC x) (hgC x) (norm_nonneg _) ((abs_nonneg _).trans (hC x))
  have hi : Integrable (fun x ↦ φ x • g x) κ :=
    .of_bound (hφ.smul hg) _ (ae_of_all _ hb)
  have h1 (j : J) : ∫ x, φ x * g x j ∂κ = (∫ x, φ x • g x ∂κ) j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hi
  simp_rw [h1]
  rw [← EuclideanSpace.real_norm_sq_eq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_of_norm_le_const (ae_of_all _ hb)) 2

/-- **Cauchy–Schwarz on a finite measure**: `(∫ f)² ≤ ν(univ)·∫ f²`, the case `g ≡ 1`. -/
theorem sq_integral_le_measureReal_mul [IsFiniteMeasure ν] {f : α → ℝ} (hf : MemLp f 2 ν) :
    (∫ a, f a ∂ν) ^ 2 ≤ (ν Set.univ).toReal * ∫ a, (f a) ^ 2 ∂ν := by
  have h := integral_abs_mul_le_sqrt_mul_sqrt hf (memLp_const (1 : ℝ))
  simp only [mul_one, one_pow, integral_const, smul_eq_mul] at h
  calc (∫ a, f a ∂ν) ^ 2 = |∫ a, f a ∂ν| ^ 2 := (sq_abs _).symm
    _ ≤ (√(∫ a, f a ^ 2 ∂ν) * √(ν.real Set.univ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_integral_le_integral_abs.trans h) 2
    _ = (ν Set.univ).toReal * ∫ a, (f a) ^ 2 ∂ν := by
        rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
          Real.sq_sqrt measureReal_nonneg, mul_comm, measureReal_def]

/-- **Jensen's inequality for a power**: for `p ≥ 1` the `p`-th power of an integral is at most the
total mass to the power `p - 1` times the integral of the `p`-th power. The mass may be infinite,
and nothing is assumed on the function. -/
theorem rpow_lintegral_le_measure_univ_rpow_mul (ν : Measure α) (f : α → ℝ≥0∞) {p : ℝ}
    (hp : 1 ≤ p) :
    (∫⁻ a, f a ∂ν) ^ p ≤ ν Set.univ ^ (p - 1) * ∫⁻ a, f a ^ p ∂ν := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨g, hg, hgf, hfg⟩ := exists_measurable_le_lintegral_eq ν f
  rw [hfg]
  refine le_trans ?_ (mul_le_mul_right (lintegral_mono fun a ↦
    ENNReal.rpow_le_rpow (hgf a) hp0.le) _)
  have hq : p.HolderConjugate p.conjExponent := .conjExponent hp1
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hq hg.aemeasurable (aemeasurable_const (b := 1))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one] at h
  refine (ENNReal.rpow_le_rpow h hp0.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, mul_comm]
  congr 2
  rw [Real.conjExponent]
  field_simp

/-- **Cauchy–Schwarz against the constant one, in `ℝ≥0∞`**: `(∫⁻ f)² ≤ ν(univ) · ∫⁻ f²`, for every
function `f`. -/
theorem sq_lintegral_le_measure_univ_mul (ν : Measure α) (f : α → ℝ≥0∞) :
    (∫⁻ a, f a ∂ν) ^ 2 ≤ ν Set.univ * ∫⁻ a, f a ^ 2 ∂ν := by
  have h := rpow_lintegral_le_measure_univ_rpow_mul ν f one_le_two
  simpa only [ENNReal.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] using h

/-- **Cauchy–Schwarz for a power of a product**:
`∫ (f g)^p ≤ (∫ f^{2p})^{1/2} (∫ g^{2p})^{1/2}`. -/
theorem lintegral_mul_rpow_le {f g : α → ℝ≥0∞} (hf : AEMeasurable f ν) (hg : AEMeasurable g ν)
    {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ a, (f a * g a) ^ p ∂ν
      ≤ (∫⁻ a, f a ^ (2 * p) ∂ν) ^ (2⁻¹ : ℝ) * (∫⁻ a, g a ^ (2 * p) ∂ν) ^ (2⁻¹ : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    (hf.pow_const p) (hg.pow_const p)
  simpa only [Pi.mul_apply, ← ENNReal.mul_rpow_of_nonneg _ _ hp, ← ENNReal.rpow_mul, one_div,
    mul_comm p 2] using h

/-- A function is in `L²(ν)` exactly when the integral of its squared norm in `ℝ≥0∞` is finite. -/
theorem memLp_two_iff_lintegral {E : Type*} [NormedAddCommGroup E] {f : α → E}
    (hf : AEStronglyMeasurable f ν) : MemLp f 2 ν ↔ ∫⁻ a, ‖f a‖ₑ ^ 2 ∂ν ≠ ∞ := by
  have h := eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (f := f) (μ := ν) two_ne_zero
    ENNReal.ofNat_ne_top hf
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two, lt_top_iff_ne_top, memLp_iff] using h

/-- **Cauchy–Schwarz for a finite sum in `ℝ≥0∞`**: `(∑ f)² ≤ n ∑ f²`. Mathlib has it for ordered
rings (`sq_sum_le_card_mul_sum_sq`). -/
theorem sq_sum_le_card_mul {κ : Type*} (s : Finset κ) (f : κ → ℝ≥0∞) :
    (∑ k ∈ s, f k) ^ 2 ≤ s.card * ∑ k ∈ s, f k ^ 2 := by
  have h := ENNReal.rpow_sum_le_const_mul_sum_rpow s f one_le_two
  simpa only [ENNReal.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] using h

/-- The square of a sum of three terms in `ℝ≥0∞`. -/
theorem sq_add_three_le (a b c : ℝ≥0∞) :
    (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  have h := sq_sum_le_card_mul (Finset.univ : Finset (Fin 3)) ![a, b, c]
  simpa [Fin.sum_univ_three, mul_add] using h

/-- The square of a sum of two terms in `ℝ≥0∞`. -/
theorem sq_add_two_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h := sq_sum_le_card_mul (Finset.univ : Finset (Fin 2)) ![a, b]
  simpa [Fin.sum_univ_two, mul_add] using h

/-- `∫|f| ≤ √(∫ f²)` on a probability measure, the case `g ≡ 1`. -/
theorem integral_abs_le_sqrt_integral_sq [IsProbabilityMeasure ν] {f : α → ℝ}
    (hf : MemLp f 2 ν) : ∫ a, |f a| ∂ν ≤ √(∫ a, f a ^ 2 ∂ν) := by
  simpa using integral_abs_mul_le_sqrt_mul_sqrt hf (memLp_const (1 : ℝ))

section Covariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- **Cauchy–Schwarz for the covariance**: `Cov(X, Y)² ≤ Var X · Var Y` for square-integrable
`X` and `Y`. The quadratic `t ↦ Var(X + t Y) = Var Y t² + 2 Cov(X, Y) t + Var X` is non-negative,
so its discriminant is non-positive (`discrim_le_zero`). -/
theorem covariance_sq_le_variance_mul [IsFiniteMeasure P] (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[X, Y; P] ^ 2 ≤ Var[X; P] * Var[Y; P] := by
  have h (t : ℝ) : 0 ≤ Var[Y; P] * (t * t) + 2 * cov[X, Y; P] * t + Var[X; P] := by
    have := variance_nonneg (X + t • Y) P
    rw [variance_add hX (hY.const_smul t), covariance_smul_right, variance_smul] at this
    nlinarith [this]
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith [this]

/-- **Cauchy–Schwarz for covariance**: `cov(X, Y) ≤ √Var X · √Var Y`, the square root of
`covariance_sq_le_variance_mul`. -/
theorem covariance_le_sqrt_mul_sqrt (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[X, Y; P] ≤ √Var[X; P] * √Var[Y; P] := by
  rw [← Real.sqrt_mul (variance_nonneg X P)]
  exact (Real.le_sqrt_of_sq_le (covariance_sq_le_variance_mul hX hY))

/-- **The standard deviation is subadditive**: `sd(X + Y) ≤ sd(X) + sd(Y)`. -/
theorem sqrt_variance_add_le (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    √Var[fun ω ↦ X ω + Y ω; P] ≤ √Var[X; P] + √Var[Y; P] := by
  rw [variance_fun_add hX hY]
  have hcs := covariance_le_sqrt_mul_sqrt hX hY
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  nlinarith [Real.sq_sqrt (variance_nonneg X P), Real.sq_sqrt (variance_nonneg Y P)]

/-- Standard deviations add up when the covariance is as large as it can be, that is, when the
correlation is one: `sd(X + Y) = sd(X) + sd(Y)`. -/
theorem sqrt_variance_add_of_covariance_eq (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (h : cov[X, Y; P] = √Var[X; P] * √Var[Y; P]) :
    √Var[fun ω ↦ X ω + Y ω; P] = √Var[X; P] + √Var[Y; P] := by
  rw [variance_fun_add hX hY, h, ← Real.sqrt_sq (by positivity : 0 ≤ √Var[X; P] + √Var[Y; P]),
    add_sq, Real.sq_sqrt (variance_nonneg X P), Real.sq_sqrt (variance_nonneg Y P), mul_assoc]

end Covariance

end MathFinLib
