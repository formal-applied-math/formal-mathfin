/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFin.Probability.Gaussian.NormalQuantile
public import MathFin.Probability.Gaussian.GaussianCDFDeriv
public import MathFin.Probability.Gaussian.BivariateGaussian
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# The standard bivariate normal CDF `N₂(a, b; r)`

For independent standard normals `Z₁, Z₂` (the coordinates of `N(0,1) ⊗ N(0,1)`) and
`r ∈ [-1, 1]`, the Cholesky construction

    X = r Z₂ + √(1 − r²) Z₁,   Y = Z₂

gives a standard bivariate normal pair with correlation `r`, and
`N₂(a, b; r) = P(X ≤ a, Y ≤ b)`.

The Cholesky map is a continuous linear map, so `bivariateNormalLaw r` is Gaussian in Mathlib's
sense (`IsGaussian`, via `isGaussian_map` and Mathlib's instance for products of Gaussian
measures). A Gaussian measure is determined by its mean and covariance (Mathlib's
characteristic-function `Measure.ext_of_charFunDual` with `IsGaussian.charFunDual_eq'`); on `ℝ²`
this says that a centred Gaussian law with unit variances and covariance `r` is
`bivariateNormalLaw r` (`eq_bivariateNormalLaw`). The swap symmetry is derived from it.

## Main definitions

* `stdNormalPair`: the law `N(0,1) ⊗ N(0,1)` of two independent standard normals on `ℝ × ℝ`.
* `stdNormalVec`: the law of a vector of independent standard normals indexed by a finite type.
* `choleskyPair`: the continuous linear map `(z₁, z₂) ↦ (r z₂ + √(1 − r²) z₁, z₂)`.
* `bivariateNormalLaw`: the law of the Cholesky pair; for `r² ≤ 1` the standard bivariate normal
  law with correlation `r`.
* `bivariateNormalCDF`: `N₂(a, b; r) = P(X ≤ a, Y ≤ b)` for the Cholesky pair `(X, Y)`.
* `gaussianPair`: the Cholesky pair shifted and scaled, coordinate `i` being `μᵢ + σᵢ Zᵢ`.

## Main results

* `stdNormalPair`, `map_linear_stdNormalPair`: `c Z₁ + d Z₂ ∼ N(0, c² + d²)`.
* `stdNormalVec ι`: the law `N(0, 1)^ι` of a vector of independent standard normals, and its
  `IsGaussian` instance (Mathlib's `iIndepFun.hasGaussianLaw`). Pushed to
  `EuclideanSpace ℝ ι` it is Mathlib's `stdGaussian` (`map_pi_eq_stdGaussian`).
* `isGaussian_bivariateNormalLaw`: the law of the Cholesky pair is Gaussian, for every `r`.
* `covariance_fst_snd_bivariateNormalLaw`, `variance_snd_bivariateNormalLaw`: `Cov(X, Y) = r` and
  `Var Y = 1` for every `r`; `variance_fst_bivariateNormalLaw`: `Var X = 1` for `r² ≤ 1`.
* `map_fst_bivariateNormalLaw`, `map_snd_bivariateNormalLaw`: both margins are `N(0, 1)`, read
  off Mathlib's `IsGaussian.map_eq_gaussianReal`.
* `eq_bivariateNormalLaw`: a Gaussian law on `ℝ²` with centred coordinates, unit variances and
  covariance `r` (`r² ≤ 1`) is `bivariateNormalLaw r`.
* `gaussianPair`, `hasGaussianLaw_gaussianPair`, `integral_gaussianPair`,
  `variance_gaussianPair`, `covariance_gaussianPair`: `(μ₀ + σ₀ X, μ₁ + σ₁ Y)` is a Gaussian pair
  with means `μ`, variances `σ²` and covariance `r σ₀ σ₁` (`r² ≤ 1` for the variances), so every
  two-asset Gaussian model has a realization.
* `bivariateGaussianHyp_bivariateNormalLaw`, `condExp_fst_bivariateNormalLaw`: the pair satisfies
  the hypotheses `BivariateGaussianHyp` of `Probability/Gaussian/BivariateGaussian.lean`, so
  `E[X | Y] = r Y` almost surely.
* `bivariateNormalLaw_map_swap`, `bivariateNormalCDF_comm`: `(Y, X)` has the same law as
  `(X, Y)`, so `N₂(a, b; r) = N₂(b, a; r)`.
* `bivariateNormalCDF_zero`, `bivariateNormalCDF_one`, `bivariateNormalCDF_neg_one`: the
  independent, comonotone and countermonotone cases; `posPart_Phi_sub_Phi`:
  `(Φ(t) − Φ(k))⁺` is the standard normal probability of `(k, t]`.
* `bivariateNormalCDF_flip_snd`: **`N₂(a, b; r) + N₂(a, -b; -r) = Φ(a)`**, the two-asset
  analogue of `Phi_add_Phi_neg` — the key algebraic ingredient behind exact two-asset closed
  forms (Stulz 1982, Heynen & Kat 1994/96) that package `N₂(·,·;ρ)` / `N₂(·,·;-ρ)` pairs.
* `bivariateNormalCDF_neg_neg`: **`N₂(-a, -b; r) = 1 - Φ(a) - Φ(b) + N₂(a, b; r)`**, the joint
  survival identity, derived purely algebraically from `bivariateNormalCDF_flip_snd`,
  `bivariateNormalCDF_comm` and `Phi_neg` (no new measure-theoretic argument). Reading either
  side as the joint survival `P(X > a, Y > b)` is not stated here.
* `hasDerivAt_bivariateNormalCDF_corr`, `strictMonoOn_bivariateNormalCDF_corr`: Plackett's
  identity and the strict monotonicity of `N₂(a, b; ·)` in its correlation on `(-1, 1)`.
* `gaussianReal_integral_eq_volume_mul_pdf`: integrating against `N(0, 1)` is integrating
  against `volume` with the density `ϕ` multiplying the integrand.
* `hasDerivAt_condCDFArg_corr`: the derivative in the correlation of the conditional-CDF
  argument `r ↦ (a − r·y)/√(1 − r²)`.
* `integral_condDeriv_Iic`: the half-line integration-by-parts identity behind Plackett's
  evaluation step.
* `hasDerivAt_bivariateNormalCondPDF`: the derivative in `y` of the conditional density
  `y ↦ ϕ(y)·ϕ((b − r·y)/√(1 − r²))`.
* `strictMonoOn_bivariateNormalCondPDF_Iic`: that conditional density is strictly increasing
  on `(-∞, r·b]`.
* `strictAntiOn_bivariateNormalCondPDF_Ici`: that conditional density is strictly decreasing
  on `[r·b, ∞)`.

Outside `r ∈ [-1, 1]` the square root truncates to `0` and the construction is no longer the
standard bivariate normal with correlation `r` (it degenerates to the law of `(rY, Y)`, still with
`Cov(X, Y) = r` but `Var X = r²`); every result that needs unit variances carries the hypothesis
`r ^ 2 ≤ 1`.

Mathlib's `ProbabilityTheory.multivariateGaussian` lives on `EuclideanSpace ℝ (Fin 2)` rather
than `ℝ × ℝ`; the identification of `bivariateNormalLaw r` with it is not stated here.

## References

* [P. Billingsley, *Probability and Measure*][Billingsley1995], §29

## Tags

bivariate normal distribution, Cholesky construction, correlation, Gaussian vector,
two-asset option, joint distribution function, MSC 60E05, MSC 60G15, JEL C02
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Real Set

/-- The law of two independent standard normals, `N(0,1) ⊗ N(0,1)`. It is Gaussian by Mathlib's
instance for products of Gaussian measures. -/
noncomputable abbrev stdNormalPair : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- The law of a vector of independent standard normals indexed by `ι`: Mathlib's product measure
`Measure.pi` of `N(0, 1)`. Its image under `WithLp.toLp 2` is Mathlib's
`stdGaussian (EuclideanSpace ℝ ι)` (`map_pi_eq_stdGaussian`). -/
noncomputable abbrev stdNormalVec (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ gaussianReal 0 1

/-- **A vector of independent standard normals is Gaussian**: Mathlib's
`iIndepFun.hasGaussianLaw` applied to the coordinates of `Measure.pi`. -/
instance isGaussian_stdNormalVec (ι : Type*) [Fintype ι] : IsGaussian (stdNormalVec ι) := by
  have h : HasGaussianLaw id (stdNormalVec ι) :=
    iIndepFun.hasGaussianLaw (X := fun i (x : ι → ℝ) ↦ x i)
      (fun i ↦ (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).hasLaw.hasGaussianLaw)
      (iIndepFun_pi (X := fun _ : ι ↦ id) fun _ ↦ aemeasurable_id)
  simpa using h.isGaussian_map

/-- A coordinate of a vector of independent standard normals is square integrable. -/
lemma memLp_eval_stdNormalVec {ι : Type*} [Fintype ι] (i : ι) :
    MemLp (fun w : ι → ℝ ↦ w i) 2 (stdNormalVec ι) :=
  (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).hasLaw.memLp (memLp_id_gaussianReal 2)

/-- The Cholesky map `(z₁, z₂) ↦ (r z₂ + √(1 − r²) z₁, z₂)`, as a continuous linear map. -/
noncomputable def choleskyPair (r : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (r • ContinuousLinearMap.snd ℝ ℝ ℝ + √(1 - r ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp]
lemma choleskyPair_apply (r : ℝ) (p : ℝ × ℝ) :
    choleskyPair r p = (r * p.2 + √(1 - r ^ 2) * p.1, p.2) := by
  simp [choleskyPair]

@[fun_prop]
lemma measurable_choleskyPair (r : ℝ) : Measurable (choleskyPair r) :=
  (choleskyPair r).measurable

/-- The law of the Cholesky pair. For `r ^ 2 ≤ 1` it is the standard bivariate normal law with
correlation `r` (`eq_bivariateNormalLaw`, `map_fst_bivariateNormalLaw`,
`covariance_fst_snd_bivariateNormalLaw`); for `r ^ 2 > 1` it is the law of `(rY, Y)`. -/
noncomputable def bivariateNormalLaw (r : ℝ) : Measure (ℝ × ℝ) :=
  stdNormalPair.map (choleskyPair r)

instance (r : ℝ) : IsProbabilityMeasure (bivariateNormalLaw r) :=
  inferInstanceAs (IsProbabilityMeasure (stdNormalPair.map (choleskyPair r)))

/-- **The Cholesky pair is Gaussian**, for every `r`: the image of the Gaussian measure
`N(0,1) ⊗ N(0,1)` under a continuous linear map (Mathlib's `isGaussian_map`). -/
instance isGaussian_bivariateNormalLaw (r : ℝ) : IsGaussian (bivariateNormalLaw r) :=
  inferInstanceAs (IsGaussian (stdNormalPair.map (choleskyPair r)))

/-- **The standard bivariate normal CDF** `N₂(a, b; r) = P(X ≤ a, Y ≤ b)` for the Cholesky pair
`X = r Z₂ + √(1 − r²) Z₁`, `Y = Z₂`. -/
noncomputable def bivariateNormalCDF (a b r : ℝ) : ℝ :=
  stdNormalPair.real {p : ℝ × ℝ | r * p.2 + √(1 - r ^ 2) * p.1 ≤ a ∧ p.2 ≤ b}

/-- `N₂(a, b; r)` is the `bivariateNormalLaw r`-measure of the quadrant `(-∞, a] × (-∞, b]`. -/
lemma bivariateNormalCDF_eq_law (a b r : ℝ) :
    bivariateNormalCDF a b r = (bivariateNormalLaw r).real (Iic a ×ˢ Iic b) := by
  rw [bivariateNormalCDF, bivariateNormalLaw, map_measureReal_apply (measurable_choleskyPair r)
    (measurableSet_Iic.prod measurableSet_Iic)]
  congr 1

/-- A linear combination of independent standard normals: `c Z₁ + d Z₂ ∼ N(0, c² + d²)`. -/
lemma map_linear_stdNormalPair (c d : ℝ) :
    stdNormalPair.map (fun p ↦ c * p.1 + d * p.2) =
      gaussianReal 0 (c ^ 2 + d ^ 2).toNNReal := by
  have hf : (fun p : ℝ × ℝ ↦ c * p.1 + d * p.2) =
      (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ Prod.map (c * ·) (d * ·) := rfl
  rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_prod_map _ _
    (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_const_mul]
  change gaussianReal _ _ ∗ gaussianReal _ _ = _
  rw [gaussianReal_conv_gaussianReal]
  congr 1
  · simp
  · ext; rw [Real.coe_toNNReal _ (by positivity)]; simp

/-- A linear functional of the Cholesky pair, for every `r`:
`c X + d Y ∼ N(0, (c √(1 − r²))² + (c r + d)²)`. -/
lemma map_linear_bivariateNormalLaw' (r c d : ℝ) :
    (bivariateNormalLaw r).map (fun q ↦ c * q.1 + d * q.2) =
      gaussianReal 0 ((c * √(1 - r ^ 2)) ^ 2 + (c * r + d) ^ 2).toNNReal := by
  rw [bivariateNormalLaw, Measure.map_map (by fun_prop) (measurable_choleskyPair r)]
  have hf : (fun q : ℝ × ℝ ↦ c * q.1 + d * q.2) ∘ choleskyPair r =
      fun p ↦ (c * √(1 - r ^ 2)) * p.1 + (c * r + d) * p.2 := by
    ext p; simp only [Function.comp, choleskyPair_apply]; ring
  rw [hf, map_linear_stdNormalPair]

/-- A linear functional of the bivariate normal pair: `c X + d Y ∼ N(0, c² + 2cdr + d²)`. -/
lemma map_linear_bivariateNormalLaw {r : ℝ} (hr : r ^ 2 ≤ 1) (c d : ℝ) :
    (bivariateNormalLaw r).map (fun q ↦ c * q.1 + d * q.2) =
      gaussianReal 0 (c ^ 2 + 2 * c * d * r + d ^ 2).toNNReal := by
  rw [map_linear_bivariateNormalLaw', mul_pow, sq_sqrt (by linarith)]
  congr 2
  ring

/-- `c X + d Y ∈ L²(bivariateNormalLaw r)`, for every `r`. -/
lemma memLp_linear_bivariateNormalLaw (r c d : ℝ) :
    MemLp (fun q : ℝ × ℝ ↦ c * q.1 + d * q.2) 2 (bivariateNormalLaw r) :=
  HasLaw.memLp ⟨by fun_prop, map_linear_bivariateNormalLaw' r c d⟩ (memLp_id_gaussianReal 2)

lemma memLp_fst_bivariateNormalLaw (r : ℝ) : MemLp Prod.fst 2 (bivariateNormalLaw r) := by
  simpa using memLp_linear_bivariateNormalLaw r 1 0

lemma memLp_snd_bivariateNormalLaw (r : ℝ) : MemLp Prod.snd 2 (bivariateNormalLaw r) := by
  simpa using memLp_linear_bivariateNormalLaw r 0 1

/-- `E[c X + d Y] = 0`, for every `r`. -/
lemma integral_linear_bivariateNormalLaw (r c d : ℝ) :
    ∫ q, c * q.1 + d * q.2 ∂bivariateNormalLaw r = 0 := by
  have h := integral_id_gaussianReal (μ := 0)
    (v := ((c * √(1 - r ^ 2)) ^ 2 + (c * r + d) ^ 2).toNNReal)
  rw [← map_linear_bivariateNormalLaw' r c d, integral_map (by fun_prop) (by fun_prop)] at h
  exact h

lemma integral_fst_bivariateNormalLaw (r : ℝ) : ∫ q, q.1 ∂bivariateNormalLaw r = 0 := by
  simpa using integral_linear_bivariateNormalLaw r 1 0

lemma integral_snd_bivariateNormalLaw (r : ℝ) : ∫ q, q.2 ∂bivariateNormalLaw r = 0 := by
  simpa using integral_linear_bivariateNormalLaw r 0 1

/-- `Var[c X + d Y] = (c √(1 − r²))² + (c r + d)²`, for every `r`. -/
private lemma variance_linear_bivariateNormalLaw' (r c d : ℝ) :
    Var[fun q ↦ c * q.1 + d * q.2; bivariateNormalLaw r] =
      (c * √(1 - r ^ 2)) ^ 2 + (c * r + d) ^ 2 := by
  rw [← variance_id_map (by fun_prop), map_linear_bivariateNormalLaw' r c d,
    variance_id_gaussianReal, Real.coe_toNNReal _ (by positivity)]

/-- `Var[c X + d Y] = c ^ 2 + 2 c d r + d ^ 2` for `r² ≤ 1`. -/
lemma variance_linear_bivariateNormalLaw {r : ℝ} (hr : r ^ 2 ≤ 1) (c d : ℝ) :
    Var[fun q ↦ c * q.1 + d * q.2; bivariateNormalLaw r] = c ^ 2 + 2 * c * d * r + d ^ 2 := by
  rw [variance_linear_bivariateNormalLaw', mul_pow, sq_sqrt (by linarith)]
  ring

/-- `Var Y = 1`, for every `r` (`Y = Z₂` never involves the root). -/
lemma variance_snd_bivariateNormalLaw (r : ℝ) : Var[Prod.snd; bivariateNormalLaw r] = 1 := by
  rw [show (Prod.snd : ℝ × ℝ → ℝ) = fun q ↦ 0 * q.1 + 1 * q.2 by ext; simp,
    variance_linear_bivariateNormalLaw']
  ring

/-- `Var X = 1` for `r² ≤ 1` (for `r² > 1`, `X = rY` and `Var X = r²`). -/
lemma variance_fst_bivariateNormalLaw {r : ℝ} (hr : r ^ 2 ≤ 1) :
    Var[Prod.fst; bivariateNormalLaw r] = 1 := by
  rw [show (Prod.fst : ℝ × ℝ → ℝ) = fun q ↦ 1 * q.1 + 0 * q.2 by ext; simp,
    variance_linear_bivariateNormalLaw hr]
  ring

/-- **The parameter is the covariance**: `Cov(X, Y) = r`, for every `r` (for `r² > 1` the pair is
`(rY, Y)`, whose covariance is still `r`). With `variance_fst_bivariateNormalLaw` and
`variance_snd_bivariateNormalLaw`, `r` is the correlation when `r² ≤ 1`. -/
theorem covariance_fst_snd_bivariateNormalLaw (r : ℝ) :
    cov[Prod.fst, Prod.snd; bivariateNormalLaw r] = r := by
  have v₁ : Var[Prod.fst; bivariateNormalLaw r] = √(1 - r ^ 2) ^ 2 + r ^ 2 := by
    rw [show (Prod.fst : ℝ × ℝ → ℝ) = fun q ↦ 1 * q.1 + 0 * q.2 by ext; simp,
      variance_linear_bivariateNormalLaw']
    ring
  have v₃ : Var[Prod.fst + Prod.snd; bivariateNormalLaw r] = √(1 - r ^ 2) ^ 2 + (r + 1) ^ 2 := by
    rw [show (Prod.fst + Prod.snd : ℝ × ℝ → ℝ) = fun q ↦ 1 * q.1 + 1 * q.2 by ext; simp,
      variance_linear_bivariateNormalLaw']
    ring
  have hadd := variance_add (memLp_fst_bivariateNormalLaw r) (memLp_snd_bivariateNormalLaw r)
  rw [v₁, v₃, variance_snd_bivariateNormalLaw] at hadd
  linear_combination (-1 / 2 : ℝ) * hadd

/-- The first margin `X ∼ N(0, 1)`, read off Mathlib's `IsGaussian.map_eq_gaussianReal` (needs
`r ^ 2 ≤ 1`: for `|r| > 1` the junk-valued root makes `X = r Y`, which is not `N(0, 1)`). -/
lemma map_fst_bivariateNormalLaw {r : ℝ} (hr : r ^ 2 ≤ 1) :
    (bivariateNormalLaw r).map Prod.fst = gaussianReal 0 1 := by
  have h := IsGaussian.map_eq_gaussianReal (μ := bivariateNormalLaw r)
    (ContinuousLinearMap.fst ℝ ℝ ℝ)
  simp only [ContinuousLinearMap.coe_fst'] at h
  rw [h, integral_fst_bivariateNormalLaw, variance_fst_bivariateNormalLaw hr, Real.toNNReal_one]

/-- The second margin `Y = Z₂ ∼ N(0, 1)`, for every `r`, read off Mathlib's
`IsGaussian.map_eq_gaussianReal`. -/
lemma map_snd_bivariateNormalLaw (r : ℝ) :
    (bivariateNormalLaw r).map Prod.snd = gaussianReal 0 1 := by
  have h := IsGaussian.map_eq_gaussianReal (μ := bivariateNormalLaw r)
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
  simp only [ContinuousLinearMap.coe_snd'] at h
  rw [h, integral_snd_bivariateNormalLaw, variance_snd_bivariateNormalLaw, Real.toNNReal_one]

/-! ### A Gaussian law on `ℝ²` is determined by its first two moments -/

/-- `L q = L(1, 0) q₁ + L(0, 1) q₂` for a continuous linear functional on `ℝ²`. -/
lemma strongDual_prod_apply (L : StrongDual ℝ (ℝ × ℝ)) (q : ℝ × ℝ) :
    L q = L (1, 0) * q.1 + L (0, 1) * q.2 := by
  have : q = q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [this]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

/-- The mean of a law on `ℝ²` with integrable coordinates is the pair of coordinate means. -/
lemma integral_id_prod_eq {μ : Measure (ℝ × ℝ)} (h₁ : Integrable Prod.fst μ)
    (h₂ : Integrable Prod.snd μ) : μ[id] = (∫ q, q.1 ∂μ, ∫ q, q.2 ∂μ) :=
  integral_pair h₁ h₂

/-- The variance of `a X + b Y` from the second moments of the coordinates. -/
lemma variance_linear_of_memLp {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h₁ : MemLp Prod.fst 2 μ) (h₂ : MemLp Prod.snd 2 μ) (a b : ℝ) :
    Var[fun q ↦ a * q.1 + b * q.2; μ] = a ^ 2 * Var[Prod.fst; μ]
      + 2 * a * b * cov[Prod.fst, Prod.snd; μ] + b ^ 2 * Var[Prod.snd; μ] := by
  rw [variance_fun_add (h₁.const_mul a) (h₂.const_mul b), variance_const_mul, variance_const_mul,
    covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- The variance of a continuous linear functional on `ℝ²` from the second moments of the
coordinates. -/
lemma variance_strongDual {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h₁ : MemLp Prod.fst 2 μ) (h₂ : MemLp Prod.snd 2 μ) (L : StrongDual ℝ (ℝ × ℝ)) :
    Var[L; μ] = L (1, 0) ^ 2 * Var[Prod.fst; μ]
      + 2 * L (1, 0) * L (0, 1) * cov[Prod.fst, Prod.snd; μ] + L (0, 1) ^ 2 * Var[Prod.snd; μ] := by
  set a := L (1, 0)
  set b := L (0, 1)
  have hL : ⇑L = fun q ↦ a * q.1 + b * q.2 := funext (strongDual_prod_apply L)
  rw [hL, variance_linear_of_memLp h₁ h₂]

/-- **A Gaussian law on `ℝ²` with standardized coordinates is the Cholesky law.** If `μ` is
Gaussian, its coordinates are centred with unit variances, and their covariance is `r` with
`r² ≤ 1`, then `μ = bivariateNormalLaw r`. Both laws are Gaussian with the same mean and the same
variance on every linear functional, so their characteristic functions agree (Mathlib's
`IsGaussian.charFunDual_eq'` and `Measure.ext_of_charFunDual`). -/
theorem eq_bivariateNormalLaw {μ : Measure (ℝ × ℝ)} [IsGaussian μ] {r : ℝ} (hr : r ^ 2 ≤ 1)
    (h₁ : ∫ q, q.1 ∂μ = 0) (h₂ : ∫ q, q.2 ∂μ = 0) (v₁ : Var[Prod.fst; μ] = 1)
    (v₂ : Var[Prod.snd; μ] = 1) (hc : cov[Prod.fst, Prod.snd; μ] = r) :
    μ = bivariateNormalLaw r := by
  have m₁ : MemLp Prod.fst 2 μ := by
    simpa using IsGaussian.memLp_dual μ (ContinuousLinearMap.fst ℝ ℝ ℝ) 2 (by simp)
  have m₂ : MemLp Prod.snd 2 μ := by
    simpa using IsGaussian.memLp_dual μ (ContinuousLinearMap.snd ℝ ℝ ℝ) 2 (by simp)
  have hmean : μ[id] = (bivariateNormalLaw r)[id] := by
    rw [integral_id_prod_eq (m₁.integrable one_le_two) (m₂.integrable one_le_two),
      integral_id_prod_eq ((memLp_fst_bivariateNormalLaw r).integrable one_le_two)
        ((memLp_snd_bivariateNormalLaw r).integrable one_le_two),
      h₁, h₂, integral_fst_bivariateNormalLaw, integral_snd_bivariateNormalLaw]
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [IsGaussian.charFunDual_eq', IsGaussian.charFunDual_eq', hmean,
    covarianceBilinDual_self_eq_variance (IsGaussian.memLp_two_id (μ := μ)),
    covarianceBilinDual_self_eq_variance (IsGaussian.memLp_two_id (μ := bivariateNormalLaw r)),
    variance_strongDual m₁ m₂, v₁, v₂, hc,
    variance_strongDual (memLp_fst_bivariateNormalLaw r) (memLp_snd_bivariateNormalLaw r),
    variance_fst_bivariateNormalLaw hr, variance_snd_bivariateNormalLaw,
    covariance_fst_snd_bivariateNormalLaw]

/-- **Exchangeability**: for `r ∈ [-1, 1]`, `(Y, X)` has the same law as `(X, Y)`. The swapped
law is Gaussian (the swap is a continuous linear equivalence) with the same moments, so
`eq_bivariateNormalLaw` applies. -/
theorem bivariateNormalLaw_map_swap {r : ℝ} (hr : r ^ 2 ≤ 1) :
    (bivariateNormalLaw r).map Prod.swap = bivariateNormalLaw r := by
  have hswap : ⇑(ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) = Prod.swap := funext fun _ ↦ by simp
  have : IsGaussian ((bivariateNormalLaw r).map Prod.swap) := by
    rw [← hswap]
    infer_instance
  refine eq_bivariateNormalLaw hr ?_ ?_ ?_ ?_ ?_
  · rw [integral_map measurable_swap.aemeasurable (by fun_prop)]
    exact integral_snd_bivariateNormalLaw r
  · rw [integral_map measurable_swap.aemeasurable (by fun_prop)]
    exact integral_fst_bivariateNormalLaw r
  · rw [variance_map (by fun_prop) measurable_swap.aemeasurable]
    exact variance_snd_bivariateNormalLaw r
  · rw [variance_map (by fun_prop) measurable_swap.aemeasurable]
    exact variance_fst_bivariateNormalLaw hr
  · rw [covariance_map_fun (by fun_prop) (by fun_prop) measurable_swap.aemeasurable]
    exact (covariance_comm _ _).trans (covariance_fst_snd_bivariateNormalLaw r)

/-- **The Cholesky pair satisfies `BivariateGaussianHyp`**
(`Probability/Gaussian/BivariateGaussian.lean`)
with means `0`, `σ_X = σ_Y = 1` and `ρ = r`, for every `r`. The structure does not constrain
`Var X`; for `r² > 1` the pair is `(rY, Y)` with `Var X = r²`, and the hypotheses still hold. -/
theorem bivariateGaussianHyp_bivariateNormalLaw (r : ℝ) :
    BivariateGaussianHyp (bivariateNormalLaw r) Prod.fst Prod.snd 0 0 1 1 r where
  σ_X_pos := one_pos
  σ_Y_pos := one_pos
  X_meas := measurable_fst
  Y_meas := measurable_snd
  joint_gaussian := IsGaussian.hasGaussianLaw_id
  mean_X := integral_fst_bivariateNormalLaw r
  mean_Y := integral_snd_bivariateNormalLaw r
  var_Y := by rw [variance_snd_bivariateNormalLaw]; norm_num
  cov_XY := by rw [covariance_fst_snd_bivariateNormalLaw]; ring

/-- **Regression of `X` on `Y`**: for the Cholesky pair, `E[X | Y] = r Y` almost surely, for every
`r`. The bivariate Gaussian conditional-expectation formula
(`BivariateGaussianHyp.conditional_expectation_formula`) at
`bivariateGaussianHyp_bivariateNormalLaw`. -/
theorem condExp_fst_bivariateNormalLaw (r : ℝ) :
    (bivariateNormalLaw r)[Prod.fst | MeasurableSpace.comap Prod.snd inferInstance]
      =ᵐ[bivariateNormalLaw r] fun p ↦ r * p.2 := by
  filter_upwards [(bivariateGaussianHyp_bivariateNormalLaw r).conditional_expectation_formula]
    with p hp
  rw [hp]
  ring

/-- **Symmetry**: `N₂(a, b; r) = N₂(b, a; r)` for `r ∈ [-1, 1]`. -/
theorem bivariateNormalCDF_comm (a b : ℝ) {r : ℝ} (hr : r ^ 2 ≤ 1) :
    bivariateNormalCDF a b r = bivariateNormalCDF b a r := by
  rw [bivariateNormalCDF_eq_law, bivariateNormalCDF_eq_law]
  conv_lhs => rw [← bivariateNormalLaw_map_swap hr]
  rw [map_measureReal_apply measurable_swap (measurableSet_Iic.prod measurableSet_Iic),
    preimage_swap_prod]

/-- `N₂(a, b; r)` in terms of `Y = Z₂` alone, when the `Z₁` coefficient vanishes. -/
private lemma bivariateNormalCDF_of_sqrt_eq_zero {a b r : ℝ} (h : √(1 - r ^ 2) = 0) :
    bivariateNormalCDF a b r = (gaussianReal 0 1).real {y | r * y ≤ a ∧ y ≤ b} := by
  have hset : {p : ℝ × ℝ | r * p.2 + √(1 - r ^ 2) * p.1 ≤ a ∧ p.2 ≤ b} =
      Prod.snd ⁻¹' {y | r * y ≤ a ∧ y ≤ b} := by ext p; simp [h]
  have hm : MeasurableSet {y : ℝ | r * y ≤ a ∧ y ≤ b} :=
    (measurableSet_le (measurable_id.const_mul r) measurable_const).inter
      (measurableSet_le measurable_id measurable_const)
  rw [bivariateNormalCDF, hset, ← map_measureReal_apply measurable_snd hm, Measure.map_snd_prod]
  simp

/-- **Independence** (`r = 0`): `N₂(a, b; 0) = Φ(a) Φ(b)`. -/
theorem bivariateNormalCDF_zero (a b : ℝ) : bivariateNormalCDF a b 0 = Phi a * Phi b := by
  have hset : {p : ℝ × ℝ | 0 * p.2 + √(1 - 0 ^ 2) * p.1 ≤ a ∧ p.2 ≤ b} = Iic a ×ˢ Iic b := by
    ext p; simp only [mem_ofPred_eq, mem_prod, mem_Iic]; norm_num
  rw [bivariateNormalCDF, hset, measureReal_prod_prod]
  rfl

/-- **Comonotone** (`r = 1`): `N₂(a, b; 1) = Φ(min a b)`. -/
theorem bivariateNormalCDF_one (a b : ℝ) : bivariateNormalCDF a b 1 = Phi (min a b) := by
  rw [bivariateNormalCDF_of_sqrt_eq_zero (by simp)]
  congr 1
  ext y; simp

/-- `(Φ(t) − Φ(k))⁺` is the standard normal probability of `(k, t]`. -/
lemma posPart_Phi_sub_Phi (k t : ℝ) :
    (Phi t - Phi k)⁺ = (gaussianReal 0 1).real (Ioc k t) := by
  rcases le_total t k with h | h
  · rw [Ioc_eq_empty (not_lt.2 h), measureReal_empty, posPart_eq_zero]
    exact sub_nonpos.2 (strictMono_Phi.monotone h)
  · rw [posPart_eq_self.2 (sub_nonneg.2 (strictMono_Phi.monotone h)), ← Iic_sdiff_Iic,
      measureReal_sdiff (Iic_subset_Iic.2 h) measurableSet_Iic, ← cdf_eq_real, ← cdf_eq_real,
      cdf_gaussianReal_zero_one]

/-- **Countermonotone** (`r = -1`): `N₂(a, b; -1) = (Φ(b) − Φ(−a))⁺`. -/
theorem bivariateNormalCDF_neg_one (a b : ℝ) :
    bivariateNormalCDF a b (-1) = (Phi b - Phi (-a))⁺ := by
  rw [bivariateNormalCDF_of_sqrt_eq_zero (by simp), posPart_Phi_sub_Phi]
  have hset : {y : ℝ | -1 * y ≤ a ∧ y ≤ b} = Icc (-a) b := by
    ext y; simp only [mem_ofPred_eq, mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;>
      linarith
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  rw [hset, measureReal_congr Ioc_ae_eq_Icc.symm]

/-! ## A sign-flip identity: `N₂(a, b; r) + N₂(a, -b; -r) = Φ(a)`

Negating the second coordinate of the Cholesky pair sends correlation `r` to `-r` without
touching the `X`-margin, so splitting the real line into the closed rays `Iic b` and `Ici b`
(covering `ℝ`, meeting only at the null set `{b}` for the atom-free `Y`-margin) gives the
identity below. It is the two-asset analogue of `Phi_add_Phi_neg`. -/

/-- The sign-flip map `(x, y) ↦ (x, -y)` sends `bivariateNormalLaw r` to `bivariateNormalLaw
(-r)`: negating `Y` negates the correlation, unconditionally in `r`. -/
lemma bivariateNormalLaw_map_negSnd (r : ℝ) :
    (bivariateNormalLaw r).map (fun p : ℝ × ℝ ↦ (p.1, -p.2)) = bivariateNormalLaw (-r) := by
  have hnegStd : stdNormalPair.map (fun p : ℝ × ℝ ↦ (p.1, -p.2)) = stdNormalPair := by
    have hf : (fun p : ℝ × ℝ ↦ (p.1, -p.2)) = Prod.map id (fun x : ℝ ↦ -x) := rfl
    rw [hf, stdNormalPair, ← Measure.map_prod_map _ _ measurable_id (by fun_prop),
      Measure.map_id, gaussianReal_map_neg, neg_zero]
  have hcomm : (fun p : ℝ × ℝ ↦ (p.1, -p.2)) ∘ choleskyPair r =
      choleskyPair (-r) ∘ (fun p : ℝ × ℝ ↦ (p.1, -p.2)) := by
    funext p
    simp only [Function.comp, choleskyPair_apply, neg_sq, Prod.mk.injEq]
    constructor <;> first | ring | trivial
  rw [bivariateNormalLaw, bivariateNormalLaw,
    Measure.map_map (by fun_prop) (measurable_choleskyPair r), hcomm,
    ← Measure.map_map (measurable_choleskyPair (-r)) (by fun_prop), hnegStd]

/-- **The sign-flip identity**: `N₂(a, b; r) + N₂(a, -b; -r) = Φ(a)`. Splits `(bivariateNormalLaw
r).real (Iic a ×ˢ ·)` across the closed-ray cover `Iic b ∪ Ici b = univ` (meeting at the null
set `{b}`, since the `Y`-margin `map_snd_bivariateNormalLaw` is atom-free), then reads off the
`X`-margin via `map_fst_bivariateNormalLaw`. -/
theorem bivariateNormalCDF_flip_snd (a b : ℝ) {r : ℝ} (hr : r ^ 2 ≤ 1) :
    bivariateNormalCDF a b r + bivariateNormalCDF a (-b) (-r) = Phi a := by
  have hflip : bivariateNormalCDF a (-b) (-r) = (bivariateNormalLaw r).real (Iic a ×ˢ Ici b) := by
    rw [bivariateNormalCDF_eq_law, ← bivariateNormalLaw_map_negSnd r,
      map_measureReal_apply (by fun_prop) (measurableSet_Iic.prod measurableSet_Iic)]
    congr 1
    ext p
    simp only [mem_preimage, mem_prod, mem_Iic, mem_Ici]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  have hsingleton : (bivariateNormalLaw r).real (Iic a ×ˢ ({b} : Set ℝ)) = 0 := by
    have hsub : (Iic a ×ˢ ({b} : Set ℝ) : Set (ℝ × ℝ)) ⊆ univ ×ˢ ({b} : Set ℝ) :=
      prod_mono (subset_univ _) subset_rfl
    have hzero : (bivariateNormalLaw r).real (univ ×ˢ ({b} : Set ℝ)) = 0 := by
      have : NullSingletonClass (gaussianReal (0 : ℝ) (1 : NNReal)) :=
        nullSingletonClass_gaussianReal one_ne_zero
      rw [show (univ ×ˢ ({b} : Set ℝ) : Set (ℝ × ℝ)) = Prod.snd ⁻¹' {b} by ext p; simp,
        ← map_measureReal_apply measurable_snd (measurableSet_singleton b),
        map_snd_bivariateNormalLaw]
      simp [measureReal_def]
    exact le_antisymm (hzero ▸ measureReal_mono hsub) measureReal_nonneg
  have hunion : (Iic a ×ˢ Iic b : Set (ℝ × ℝ)) ∪ (Iic a ×ˢ Ici b) = Iic a ×ˢ univ := by
    rw [← prod_union]; congr 1; ext x; simp
  have hinter : (Iic a ×ˢ Iic b : Set (ℝ × ℝ)) ∩ (Iic a ×ˢ Ici b) = Iic a ×ˢ {b} := by
    rw [← prod_inter]; congr 1; ext x; simp [le_antisymm_iff]
  have hkey := measureReal_union_add_inter (μ := bivariateNormalLaw r)
    (s := Iic a ×ˢ Iic b) (t := Iic a ×ˢ Ici b) (measurableSet_Iic.prod measurableSet_Ici)
  rw [hunion, hinter, hsingleton, add_zero] at hkey
  have hmargin : (bivariateNormalLaw r).real (Iic a ×ˢ (univ : Set ℝ)) = Phi a := by
    rw [show (Iic a ×ˢ (univ : Set ℝ) : Set (ℝ × ℝ)) = Prod.fst ⁻¹' Iic a by ext p; simp,
      ← map_measureReal_apply measurable_fst measurableSet_Iic,
      map_fst_bivariateNormalLaw hr]
    simp [measureReal_def, Phi_def]
  rw [bivariateNormalCDF_eq_law, hflip, ← hkey, hmargin]

/-- **Joint survival identity**: `N₂(-a, -b; r) = 1 - Φ(a) - Φ(b) + N₂(a, b; r)`, derived purely
algebraically from the sign-flip identity `bivariateNormalCDF_flip_snd`, the symmetry
`bivariateNormalCDF_comm` and `Phi_neg` — no new measure-theoretic content. (Reading either side
as `P(X > a, Y > b)` is not stated here.) This is the identity that collapses the strike-side
terms of Stulz-style two-asset closed forms. -/
theorem bivariateNormalCDF_neg_neg (a b : ℝ) {r : ℝ} (hr : r ^ 2 ≤ 1) :
    bivariateNormalCDF (-a) (-b) r = 1 - Phi a - Phi b + bivariateNormalCDF a b r := by
  have hr' : (-r) ^ 2 ≤ 1 := by rwa [neg_sq]
  have h1 := bivariateNormalCDF_flip_snd a b hr
  have h2 := bivariateNormalCDF_flip_snd (-b) a hr'
  rw [neg_neg, Phi_neg, bivariateNormalCDF_comm (-b) a hr',
    bivariateNormalCDF_comm (-b) (-a) hr] at h2
  linarith

end MathFin

/-! ### The first threshold to `+∞` -/

namespace MathFin

open MeasureTheory ProbabilityTheory Real Set Filter Topology

/-- **Sending the first threshold to `+∞` recovers the second margin**: `N₂(a, b; r) → Φ(b)` as
`a → ∞`, for every `r`. The quadrants `(-∞, a] × (-∞, b]` increase to `ℝ × (-∞, b]`
(continuity of measure from below, `tendsto_measure_iUnion_atTop`), whose
`bivariateNormalLaw r`-measure is `Φ(b)` by the second margin `map_snd_bivariateNormalLaw`,
which needs no condition on `r`. -/
theorem tendsto_bivariateNormalCDF_atTop_fst (b r : ℝ) :
    Tendsto (fun a ↦ bivariateNormalCDF a b r) atTop (𝓝 (Phi b)) := by
  have hmono : Monotone fun a : ℝ ↦ (Iic a ×ˢ Iic b : Set (ℝ × ℝ)) :=
    fun _ _ h ↦ prod_mono (Iic_subset_Iic.mpr h) subset_rfl
  have hU : (⋃ a : ℝ, (Iic a ×ˢ Iic b : Set (ℝ × ℝ))) = univ ×ˢ Iic b := by
    ext p
    simp only [mem_iUnion, mem_prod, mem_Iic, mem_univ, true_and]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨p.1, le_rfl, h⟩⟩
  have hlim : Tendsto (fun a : ℝ ↦ bivariateNormalLaw r (Iic a ×ˢ Iic b)) atTop
      (𝓝 (bivariateNormalLaw r (univ ×ˢ Iic b))) := by
    rw [← hU]
    exact tendsto_measure_iUnion_atTop hmono
  have hPhi : Phi b = (bivariateNormalLaw r (univ ×ˢ Iic b)).toReal := by
    rw [show (univ ×ˢ Iic b : Set (ℝ × ℝ)) = Prod.snd ⁻¹' Iic b by ext p; simp,
      ← Measure.map_apply measurable_snd measurableSet_Iic, map_snd_bivariateNormalLaw, Phi_def]
  rw [hPhi]
  simp only [bivariateNormalCDF_eq_law, measureReal_def]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim

/-! ### Monotonicity in the correlation parameter

The correlation `r` enters `bivariateNormalCDF a b r` through the Cholesky set, so the
monotonicity in `r` is an integral statement, not a set inclusion. The proof runs through the
one-dimensional conditional representation: for `r ^ 2 < 1`,

    `N₂(a, b; r) = ∫ y ≤ b, Φ((a − r·y)/√(1 − r²)) dY`,

where `Y` is the second margin. Differentiating under that integral (`ParametricIntegral`'s
dominated-derivative lemma) and integrating the resulting density kernel by parts on the
half-line gives Plackett's identity: the derivative in `r` is the product
`ϕ(b)·ϕ((a − r·b)/√(1 − r²))/√(1 − r²)`, strictly positive for `r ^ 2 < 1`. So `N₂(a, b; ·)` is
strictly increasing on `(-1, 1)`. -/

/-- The signed density bridge for the standard Gaussian measure: integrating against
`gaussianReal 0 1` is integrating against `volume` with the density `ϕ` multiplying the
integrand. -/
lemma gaussianReal_integral_eq_volume_mul_pdf {F : ℝ → ℝ} :
    ∫ y, F y ∂(gaussianReal 0 1) = ∫ y, gaussianPDFReal 0 1 y * F y := by
  have hpdf : Measurable (gaussianPDF 0 1) :=
    (measurable_gaussianPDFReal 0 1).ennreal_ofReal
  have htop : ∀ᵐ y : ℝ ∂volume, gaussianPDF 0 1 y < ⊤ :=
    Filter.Eventually.of_forall fun y ↦ by
      rw [gaussianPDF_def]
      exact ENNReal.ofReal_lt_top
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul hpdf htop F]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    change (ENNReal.ofReal (gaussianPDFReal 0 1 y)).toReal • F y = gaussianPDFReal 0 1 y * F y
    rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 y), smul_eq_mul])

/-- **The one-dimensional conditional representation.** For `r ^ 2 < 1`, the bivariate normal
CDF integrates the conditional CDF of the first margin against the law of the second:

    `N₂(a, b; r) = ∫ y, (if y ≤ b then Φ((a − r·y)/√(1 − r²)) else 0) dY`,

with `Y` standard normal. The correlation swaps sides through `Measure.prod_swap` (both margins
are the same law), the slices are `(-∞, (a − r·y)/√(1 − r²)]`, and `Φ` is the slice measure by
definition. -/
private lemma bivariateNormalCDF_eq_condIntegral (a b : ℝ) {r : ℝ} (hr : r ^ 2 < 1) :
    bivariateNormalCDF a b r
      = ∫ y, (if y ≤ b then Phi ((a - r * y) / Real.sqrt (1 - r ^ 2)) else 0)
          ∂(gaussianReal 0 1) := by
  set s : ℝ := Real.sqrt (1 - r ^ 2) with hsdef
  have hr' : 0 < 1 - r ^ 2 := by have := sq_nonneg r; linarith
  have hs : 0 < s := Real.sqrt_pos.2 hr'
  set S₀ : Set (ℝ × ℝ) := {p : ℝ × ℝ | r * p.2 + s * p.1 ≤ a ∧ p.2 ≤ b} with hS₀def
  have hmeas : Measurable fun p : ℝ × ℝ ↦ r * p.2 + s * p.1 := by fun_prop
  have hmeasS₀ : MeasurableSet S₀ :=
    (measurableSet_le hmeas (measurable_const : Measurable fun _ : ℝ × ℝ ↦ a)).inter
      (measurableSet_le measurable_snd
        (measurable_const : Measurable fun _ : ℝ × ℝ ↦ b))
  have hmeasSwap : MeasurableSet (Prod.swap ⁻¹' S₀) := hmeasS₀.preimage measurable_swap
  have hswapmap : stdNormalPair.map Prod.swap = stdNormalPair := by
    unfold stdNormalPair
    rw [Measure.prod_swap]
  have hpre : stdNormalPair (Prod.swap ⁻¹' S₀) = stdNormalPair S₀ := by
    rw [← Measure.map_apply measurable_swap hmeasS₀, hswapmap]
  -- the vertical slice of the swapped set at first coordinate `x`
  have hslice (x : ℝ) :
      Prod.mk x ⁻¹' (Prod.swap ⁻¹' S₀)
        = if x ≤ b then Set.Iic ((a - r * x) / s) else (∅ : Set ℝ) := by
    ext q
    by_cases hx : x ≤ b
    · rw [ite_eq_left hx]
      simp only [Set.mem_preimage, Set.mem_Iic, Prod.swap]
      rw [le_div_iff₀ hs]
      constructor
      · rintro ⟨h1, _⟩; linarith [mul_comm q s]
      · intro h; exact ⟨by linarith [mul_comm q s], hx⟩
    · rw [ite_eq_right hx]
      simp [Prod.swap, hx, hS₀def]
  have hif (x : ℝ) : (if x ≤ b then Phi ((a - r * x) / s) else (0 : ℝ))
      = ((gaussianReal 0 1) (Prod.mk x ⁻¹' (Prod.swap ⁻¹' S₀))).toReal := by
    by_cases hx : x ≤ b
    · rw [ite_eq_left hx, hslice, ite_eq_left hx, Phi_def]
    · rw [ite_eq_right hx, hslice, ite_eq_right hx, measure_empty]
      rfl
  have hPhiDiff : Differentiable ℝ Phi := fun x ↦ (hasDerivAt_Phi x).differentiableAt
  have hPhiC : Continuous Phi := hPhiDiff.continuous
  have hcondMeas : Measurable fun x : ℝ ↦ Phi ((a - r * x) / s) :=
    hPhiC.measurable.comp (by fun_prop)
  have hifMeas : AEStronglyMeasurable
      (fun x : ℝ ↦ if x ≤ b then Phi ((a - r * x) / s) else (0 : ℝ)) (gaussianReal 0 1) :=
    (hcondMeas.indicator
      (measurableSet_le measurable_id
        (measurable_const : Measurable fun _ : ℝ ↦ b))).aestronglyMeasurable
  calc bivariateNormalCDF a b r = stdNormalPair.real S₀ := by
        rw [bivariateNormalCDF]
    _ = stdNormalPair.real (Prod.swap ⁻¹' S₀) := by
        rw [measureReal_def, measureReal_def, hpre]
    _ = ∫ x, (if x ≤ b then Phi ((a - r * x) / s) else (0 : ℝ)) ∂(gaussianReal 0 1) := by
        symm
        rw [measureReal_def, Measure.prod_apply hmeasSwap,
          integral_eq_lintegral_of_nonneg_ae
            (ae_of_all _ fun x ↦ by
              by_cases hx : x ≤ b
              · rw [ite_eq_left hx]; exact Phi_nonneg _
              · rw [ite_eq_right hx]; exact le_refl 0)
            hifMeas]
        congr 1
        exact lintegral_congr fun x ↦ by rw [hif x, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The derivative of the conditional map `r ↦ (a − r·y)/√(1 − r²)` in the correlation is
`(r·a − y)/(1 − r²)^(3/2)`. The map is the argument of `Φ` in the conditional representation
`P(X ≤ a | Y = y) = Φ((a − r·y)/√(1 − r²))`, i.e. the conditional-CDF argument. -/
lemma hasDerivAt_condCDFArg_corr (a y r : ℝ) (hr : r ^ 2 < 1) :
    HasDerivAt (fun r'' : ℝ ↦ (a - r'' * y) / Real.sqrt (1 - r'' ^ 2))
      ((r * a - y) / (Real.sqrt (1 - r ^ 2)) ^ 3) r := by
  have hid : HasDerivAt (fun w : ℝ ↦ w * y) y r := by
    simpa [mul_comm] using (hasDerivAt_id r).const_mul y
  have hu : HasDerivAt (fun w : ℝ ↦ a - w * y) (0 - y) r := by
    refine ((hasDerivAt_const (c := a) (x := r)).sub hid).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ ?_)
    simp [mul_comm]
  have hpow : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hpow2 : HasDerivAt (fun w : ℝ ↦ 1 - w ^ 2) ((0:ℝ) - 2 * r) r := by
    refine ((hasDerivAt_const (c := (1:ℝ)) (x := r)).sub hpow).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ ?_)
    simp
  have hr' : 0 < 1 - r ^ 2 := by have := sq_nonneg r; linarith
  have hsqarg : (1:ℝ) - r ^ 2 ≠ 0 := by have := sq_nonneg r; linarith
  have hne : Real.sqrt (1 - r ^ 2) ≠ 0 :=
    (Real.sqrt_ne_zero (by have := sq_nonneg r; linarith)).2 hsqarg
  have hval2 : (1 / (2 * Real.sqrt (1 - r ^ 2))) * ((0:ℝ) - 2 * r)
      = -(r / Real.sqrt (1 - r ^ 2)) := by
    field_simp [hr'.ne']
    ring
  have hsqf : HasDerivAt (fun w : ℝ ↦ Real.sqrt (1 - w ^ 2)) (-(r / Real.sqrt (1 - r ^ 2))) r := by
    refine (HasDerivAt.comp r (hasDerivAt_sqrt hsqarg) hpow2).congr_deriv hval2
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
    simp
  have hq := hu.div hsqf hne
  have hnorm : (((0:ℝ) - y) * Real.sqrt (1 - r ^ 2)
        - (a - r * y) * (-(r / Real.sqrt (1 - r ^ 2)))) / (Real.sqrt (1 - r ^ 2)) ^ 2
      = (r * a - y) / (Real.sqrt (1 - r ^ 2)) ^ 3 := by
    field_simp
    rw [Real.sq_sqrt hr'.le]
    ring
  refine (hq.congr_deriv hnorm).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ ?_)
  simp

/-- **The half-line integration-by-parts identity.** The conditional derivative kernel of
`N₂(a, b; ·)`, integrated against the first margin's density over `y ≤ b`, reduces to the single
boundary value: the derivative kernel is `(1/√(1 − r²))·(ϕ·(ϕ ∘ g))'` for the conditional map
`g y = (a − r·y)/√(1 − r²)`, and `(ϕ·(ϕ ∘ g))` vanishes at `−∞`. This is Plackett's identity's
evaluation step. -/
lemma integral_condDeriv_Iic (a b : ℝ) {r : ℝ} (hr : r ^ 2 < 1) :
    ∫ y in Set.Iic b, gaussianPDFReal 0 1 y
        * (gaussianPDFReal 0 1 ((a - r * y) / Real.sqrt (1 - r ^ 2))
            * ((r * a - y) / (Real.sqrt (1 - r ^ 2)) ^ 3))
      = gaussianPDFReal 0 1 b * gaussianPDFReal 0 1 ((a - r * b) / Real.sqrt (1 - r ^ 2))
        / Real.sqrt (1 - r ^ 2) := by
  set s : ℝ := Real.sqrt (1 - r ^ 2) with hsdef
  have hr' : 0 < 1 - r ^ 2 := by have := sq_nonneg r; linarith
  have hs : 0 < s := Real.sqrt_pos.2 hr'
  have hs2 : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt hr'.le
  set g : ℝ → ℝ := fun y ↦ (a - r * y) / s with hgdef
  set H : ℝ → ℝ := fun y ↦ gaussianPDFReal 0 1 y * gaussianPDFReal 0 1 (g y) with hHdef
  have hphi0 : ∀ z : ℝ, gaussianPDFReal 0 1 z ≤ (Real.sqrt (2 * π))⁻¹ := by
    intro z
    have hex : Real.exp (-(z ^ 2 / 2)) ≤ 1 := by
      have h : Real.exp (-(z ^ 2 / 2)) ≤ Real.exp 0 :=
        Real.exp_le_exp.2 (by have := sq_nonneg z; linarith)
      rwa [Real.exp_zero] at h
    have hc : (0:ℝ) ≤ (Real.sqrt (2 * π))⁻¹ := inv_nonneg.2 (by positivity)
    rw [gaussianPDFReal, NNReal.coe_one]
    simp only [mul_one, sub_zero, neg_div]
    exact le_trans (mul_le_mul_of_nonneg_left hex hc) (le_of_eq (mul_one _))
  have hHderiv (y : ℝ) : HasDerivAt H (H y * ((r * a - y) / s ^ 2)) y := by
    have hid : HasDerivAt (fun w : ℝ ↦ r * w) r y := by
      simpa using (hasDerivAt_id y).const_mul r
    have hgy : HasDerivAt g (((0:ℝ) - r) / s) y := by
      simp only [hgdef]
      exact ((hasDerivAt_const (c := a) (x := y)).sub hid).div_const s
    have hcomp : HasDerivAt (fun w : ℝ ↦ gaussianPDFReal 0 1 (g w))
        (-(g y * gaussianPDFReal 0 1 (g y)) * (((0:ℝ) - r) / s)) y :=
      (hasDerivAt_gaussianPDFReal_zero_one (g y)).comp y hgy
    have hprod : HasDerivAt H
        (-(y * gaussianPDFReal 0 1 y) * gaussianPDFReal 0 1 (g y)
          + gaussianPDFReal 0 1 y
            * (-(g y * gaussianPDFReal 0 1 (g y)) * (((0:ℝ) - r) / s))) y :=
      (hasDerivAt_gaussianPDFReal_zero_one y).mul hcomp
    have hval : (-(y * gaussianPDFReal 0 1 y) * gaussianPDFReal 0 1 (g y)
          + gaussianPDFReal 0 1 y
            * (-(g y * gaussianPDFReal 0 1 (g y)) * (((0:ℝ) - r) / s)))
        = H y * ((r * a - y) / s ^ 2) := by
      simp only [hHdef, hgdef]
      field_simp
      rw [hs2]
      ring
    rw [hval] at hprod
    exact hprod
  set D : ℝ → ℝ := fun y ↦ H y * ((r * a - y) / s ^ 3) with hDdef
  have hintEq : ∫ y in Set.Iic b, gaussianPDFReal 0 1 y
        * (gaussianPDFReal 0 1 ((a - r * y) / s) * ((r * a - y) / s ^ 3))
      = ∫ y in Set.Iic b, D y := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    change gaussianPDFReal 0 1 y * (gaussianPDFReal 0 1 ((a - r * y) / s) * _) = D y
    simp only [hDdef, hHdef]
    rw [mul_assoc]
  have hpdf1int : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
  have hpdf4int : Integrable (gaussianPDFReal 0 4) volume := integrable_gaussianPDFReal 0 4
  have hDomInt : Integrable (fun y ↦
      ((Real.sqrt (2 * π))⁻¹ / s ^ 3) * (|r * a| * gaussianPDFReal 0 1 y
        + 2 * gaussianPDFReal 0 4 y)) volume := by
    refine ((hpdf1int.const_mul (((Real.sqrt (2 * π))⁻¹ / s ^ 3) * |r * a|)).add
      (hpdf4int.const_mul (2 * ((Real.sqrt (2 * π))⁻¹ / s ^ 3)))).congr
      (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.add_apply]
    ring
  have hC : (0:ℝ) ≤ (Real.sqrt (2 * π))⁻¹ / s ^ 3 :=
    div_nonneg (inv_nonneg.2 (by positivity : (0:ℝ) ≤ Real.sqrt (2 * π)))
      (pow_pos hs 3).le
  have hDom : ∀ y : ℝ, |D y| ≤
      ((Real.sqrt (2 * π))⁻¹ / s ^ 3) * (|r * a| * gaussianPDFReal 0 1 y
        + 2 * gaussianPDFReal 0 4 y) := by
    intro y
    have hy : |y| * gaussianPDFReal 0 1 y ≤ 2 * gaussianPDFReal 0 4 y := by
      have e1 : |y| ≤ Real.exp (3 * y ^ 2 / 8) := by
        have h1a : 3 * y ^ 2 / 8 + 1 ≤ Real.exp (3 * y ^ 2 / 8) := Real.add_one_le_exp _
        have h1b : |y| ≤ 3 * y ^ 2 / 8 + 1 := by
          nlinarith [sq_abs y, sq_nonneg (3 * |y| - 4)]
        exact le_trans h1b h1a
      have e2 : |y| * Real.exp (-(y ^ 2 / 2)) ≤ Real.exp (-(y ^ 2 / 8)) := by
        calc |y| * Real.exp (-(y ^ 2 / 2))
            ≤ Real.exp (3 * y ^ 2 / 8) * Real.exp (-(y ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_right e1 (Real.exp_nonneg _)
          _ = Real.exp (3 * y ^ 2 / 8 - y ^ 2 / 2) := (Real.exp_add _ _).symm
          _ = Real.exp (-(y ^ 2 / 8)) := by congr 1; ring
      have e3 : (Real.sqrt (2 * π))⁻¹ * (|y| * Real.exp (-(y ^ 2 / 2)))
          ≤ (Real.sqrt (2 * π))⁻¹ * Real.exp (-(y ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_left e2
          (inv_nonneg.2 (by positivity : (0:ℝ) ≤ Real.sqrt (2 * π)))
      have hpdf1 : gaussianPDFReal 0 1 y
          = (Real.sqrt (2 * π))⁻¹ * Real.exp (-(y ^ 2 / 2)) := by
        rw [gaussianPDFReal, NNReal.coe_one]
        simp only [mul_one, sub_zero, neg_div]
      have hpdf4 : 2 * gaussianPDFReal 0 4 y
          = (Real.sqrt (2 * π))⁻¹ * Real.exp (-(y ^ 2 / 8)) := by
        have h2 : (0:ℝ) ≤ 2 * π := by positivity
        have hsq4 : Real.sqrt (2 * π * 4) = 2 * Real.sqrt (2 * π) := by
          rw [Real.sqrt_mul h2 4, show (4:ℝ) = 2 * 2 by norm_num,
            Real.sqrt_mul_self (by norm_num : (0:ℝ) ≤ 2), mul_comm (Real.sqrt (2 * π)) 2]
        rw [gaussianPDFReal, NNReal.coe_ofNat 4, sub_zero, neg_div, hsq4, mul_inv, ← mul_assoc,
          ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul, show (2:ℝ) * 4 = 8 by norm_num]
      rw [hpdf4, hpdf1]
      linear_combination e3
    have habssub : |r * a - y| ≤ |r * a| + |y| := by
      have h := abs_add_le (r * a) (-y)
      rw [sub_eq_add_neg]
      simpa using h
    have hHnn : 0 ≤ H y :=
      mul_nonneg (gaussianPDFReal_nonneg 0 1 _) (gaussianPDFReal_nonneg 0 1 _)
    calc |D y| = H y * |r * a - y| / s ^ 3 := by
          simp only [hDdef, abs_mul, abs_div, abs_of_nonneg hHnn,
            abs_of_pos (pow_pos hs 3), mul_div_assoc]
      _ ≤ gaussianPDFReal 0 1 y * ((Real.sqrt (2 * π))⁻¹ * (|r * a| + |y|)) / s ^ 3 := by
          refine div_le_div_of_nonneg_right ?_ (pow_pos hs 3).le
          simp only [hHdef]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hphi0 (g y)) habssub (abs_nonneg _)
              (inv_nonneg.2 (by positivity : (0:ℝ) ≤ Real.sqrt (2 * π))))
            (gaussianPDFReal_nonneg 0 1 y)
      _ ≤ ((Real.sqrt (2 * π))⁻¹ / s ^ 3) * (|r * a| * gaussianPDFReal 0 1 y
            + 2 * gaussianPDFReal 0 4 y) := by
          linear_combination (mul_le_mul_of_nonneg_left hy hC)
  have hφcont : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    exact (continuous_const).mul (by fun_prop)
  have hgcont : Continuous g := by
    unfold g
    fun_prop
  have hHcont : Continuous H := hφcont.mul (hφcont.comp hgcont)
  have hDcont : Continuous D := hHcont.mul (by fun_prop)
  have hDint : Integrable (fun y ↦ D y) volume := by
    refine Integrable.mono hDomInt hDcont.measurable.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    have hbn : (0:ℝ) ≤ ((Real.sqrt (2 * π))⁻¹ / s ^ 3) * (|r * a| * gaussianPDFReal 0 1 y
        + 2 * gaussianPDFReal 0 4 y) :=
      mul_nonneg hC (add_nonneg (mul_nonneg (abs_nonneg _) (gaussianPDFReal_nonneg 0 1 y))
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (gaussianPDFReal_nonneg 0 4 y)))
    simp only [Real.norm_eq_abs, abs_of_nonneg hbn]
    exact hDom y
  have huint (n : ℕ) (hn : (-(n:ℝ)) ≤ b) :
      ∫ y, (Set.Ioc (-(n:ℝ)) b).indicator D y ∂volume = ∫ y in (-(n:ℝ))..b, D y := by
    rw [intervalIntegral.integral_of_le hn, ← integral_indicator measurableSet_Ioc]
  have hlim : Tendsto (fun n : ℕ ↦ ∫ y, (Set.Ioc (-(n:ℝ)) b).indicator D y ∂volume)
      Filter.atTop (𝓝 (∫ y, (Set.Iic b).indicator D y ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence (fun y ↦ |D y|)
      (fun m ↦ ((hDcont.measurable).indicator measurableSet_Ioc).aestronglyMeasurable)
      hDint.abs (fun m ↦ ae_of_all _ fun y ↦ ?_) ?_
    · by_cases hy : y ∈ Set.Ioc (-(m:ℝ)) b
      · rw [Set.indicator_of_mem hy, Real.norm_eq_abs]
      · rw [Set.indicator_of_notMem hy, norm_zero]
        exact abs_nonneg _
    · filter_upwards with y
      by_cases hy : y ≤ b
      · rw [Set.indicator_of_mem (Set.mem_Iic.2 hy)]
        obtain ⟨N, hN⟩ := exists_nat_gt (-y)
        refine Filter.Tendsto.congr'
          (Filter.eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩) tendsto_const_nhds
        change D y = (Set.Ioc (-(k:ℝ)) b).indicator D y
        have hk' : ((N:ℝ) ≤ (k:ℝ)) := Nat.cast_le.2 hk
        rw [Set.indicator_of_mem (Set.mem_Ioc.2 ⟨by linarith, hy⟩)]
      · have hy' : b < y := not_le.1 hy
        rw [Set.indicator_of_notMem (notMem_Iic.2 hy')]
        refine Filter.Tendsto.congr'
          (Filter.eventually_atTop.2 ⟨0, fun k _ ↦ ?_⟩) tendsto_const_nhds
        change (0:ℝ) = (Set.Ioc (-(k:ℝ)) b).indicator D y
        rw [Set.indicator_of_notMem
          (fun hm ↦ absurd ((Set.mem_Ioc.1 hm).2) (not_le.2 hy'))]
  have hJ (n : ℕ) (hn : (-(n:ℝ)) ≤ b) : ∫ y in (-(n:ℝ))..b, D y = (H b - H (-(n:ℝ))) / s := by
    have hH'cont : Continuous fun y ↦ H y * ((r * a - y) / s ^ 2) :=
      hHcont.mul (by fun_prop)
    have hkey : ∫ y in (-(n:ℝ))..b, H y * ((r * a - y) / s ^ 2)
        = H b - H (-(n:ℝ)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H)
        (f' := fun y ↦ H y * ((r * a - y) / s ^ 2)) (fun z _ ↦ hHderiv z)
        (hH'cont.intervalIntegrable _ _)
    have hsmul : (∫ y in (-(n:ℝ))..b, D y) * s = H b - H (-(n:ℝ)) := by
      have hp : ∀ y : ℝ, s * D y = H y * ((r * a - y) / s ^ 2) := by
        intro y
        simp only [hDdef]
        field_simp [hs.ne']
      calc (∫ y in (-(n:ℝ))..b, D y) * s
          = s * (∫ y in (-(n:ℝ))..b, D y) := mul_comm _ _
        _ = ∫ y in (-(n:ℝ))..b, H y * ((r * a - y) / s ^ 2) := by
              rw [← intervalIntegral.integral_const_mul s D]
              exact intervalIntegral.integral_congr (fun y _ ↦ hp y)
        _ = H b - H (-(n:ℝ)) := hkey
    rw [eq_div_iff hs.ne']
    exact hsmul
  have hH0 : Tendsto (fun n : ℕ ↦ H (-(n:ℝ))) Filter.atTop (𝓝 0) := by
    have hcast : Tendsto (fun n : ℕ ↦ (-(n:ℝ))) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-(n:ℝ) ^ 2 / 2)) Filter.atTop (𝓝 0) := by
      have h2 : Tendsto (fun n : ℕ ↦ (-(n:ℝ)) / 2) Filter.atTop Filter.atBot :=
        (Filter.tendsto_div_const_atBot_of_pos (by norm_num : (0:ℝ) < 2)).mpr
          (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      have hle : ∀ n : ℕ, Real.exp (-(n:ℝ) ^ 2 / 2) ≤ Real.exp (-(n:ℝ) / 2) := by
        intro n
        refine Real.exp_le_exp.2 ?_
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn; simp
        · have h1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
          have h3 : (0:ℝ) ≤ (n:ℝ) * ((n:ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
          nlinarith [h3]
      exact squeeze_zero (fun n ↦ Real.exp_nonneg _) hle (Real.tendsto_exp_atBot.comp h2)
    have hle2 : ∀ n : ℕ, H (-(n:ℝ))
        ≤ (Real.sqrt (2 * π))⁻¹ * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(n:ℝ) ^ 2 / 2)) := by
      intro n
      have h1 : H (-(n:ℝ)) = gaussianPDFReal 0 1 (-(n:ℝ))
          * gaussianPDFReal 0 1 (g (-(n:ℝ))) := rfl
      have hpdfn : gaussianPDFReal 0 1 (-(n:ℝ))
          = (Real.sqrt (2 * π))⁻¹ * Real.exp (-((-(n:ℝ)) ^ 2 / 2)) := by
        rw [gaussianPDFReal, NNReal.coe_one]
        simp only [mul_one, sub_zero, neg_div]
      have hpdfg : gaussianPDFReal 0 1 (g (-(n:ℝ)))
          = (Real.sqrt (2 * π))⁻¹ * Real.exp (-((g (-(n:ℝ))) ^ 2 / 2)) := by
        rw [gaussianPDFReal, NNReal.coe_one]
        simp only [mul_one, sub_zero, neg_div]
      rw [h1, hpdfn, hpdfg, neg_sq]
      simp only [neg_div']
      have hexp2le1 : Real.exp (-(g (-(n:ℝ))) ^ 2 / 2) ≤ 1 := by
        have h := Real.exp_le_exp.2 (by linarith [sq_nonneg (g (-(n:ℝ)))] :
          -(g (-(n:ℝ))) ^ 2 / 2 ≤ 0)
        rwa [Real.exp_zero] at h
      calc (√(2 * π))⁻¹ * Real.exp (-(n:ℝ) ^ 2 / 2)
            * ((√(2 * π))⁻¹ * Real.exp (-(g (-(n:ℝ))) ^ 2 / 2))
          ≤ (√(2 * π))⁻¹ * Real.exp (-(n:ℝ) ^ 2 / 2) * (√(2 * π))⁻¹ :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
              (inv_nonneg.2 (by positivity : (0:ℝ) ≤ Real.sqrt (2 * π)))
              hexp2le1)
              (mul_nonneg (inv_nonneg.2 (by positivity : (0:ℝ) ≤ Real.sqrt (2 * π)))
                (Real.exp_nonneg _))
        _ = (√(2 * π))⁻¹ * ((√(2 * π))⁻¹ * Real.exp (-(n:ℝ) ^ 2 / 2)) := by ring
    refine squeeze_zero (fun n ↦ mul_nonneg (gaussianPDFReal_nonneg 0 1 _)
      (gaussianPDFReal_nonneg 0 1 _)) hle2 ?_
    simpa [mul_assoc] using
      hexp0.const_mul ((Real.sqrt (2 * π))⁻¹ * (Real.sqrt (2 * π))⁻¹)
  have hbN : ∀ n : ℕ, (max 1 (Nat.ceil (-b) + 1) : ℕ) ≤ n → (-(n:ℝ)) ≤ b := by
    intro n hn
    have h1 : (Nat.ceil (-b) + 1 : ℕ) ≤ n := le_trans (Nat.le_max_right _ _) hn
    have h2 : ((Nat.ceil (-b):ℕ):ℝ) + 1 ≤ (n:ℝ) := by
      rw [← Nat.cast_add_one]
      exact Nat.cast_le.2 h1
    have h3 : (-b:ℝ) ≤ ((Nat.ceil (-b):ℕ):ℝ) := Nat.le_ceil (-b)
    linarith
  have hfinal : ∫ y in Set.Iic b, D y = H b / s := by
    have h1 := hlim
    have hlim2 : Tendsto (fun n : ℕ ↦ H b - H (-(n:ℝ))) Filter.atTop (𝓝 (H b)) := by
      simpa using hH0.const_sub (H b)
    have h2 : Tendsto (fun n : ℕ ↦ ∫ y in (-(n:ℝ))..b, D y) Filter.atTop (𝓝 (H b / s)) :=
      Filter.Tendsto.congr'
        (Filter.eventually_atTop.2 ⟨max 1 (Nat.ceil (-b) + 1), fun n hn ↦
          (hJ n (hbN n hn)).symm⟩) (hlim2.div_const s)
    have hE : (fun n : ℕ ↦ ∫ y in (-(n:ℝ))..b, D y)
        =ᶠ[Filter.atTop] (fun n : ℕ ↦ ∫ y, (Set.Ioc (-(n:ℝ)) b).indicator D y ∂volume) :=
      Filter.eventually_atTop.2 ⟨max 1 (Nat.ceil (-b) + 1), fun n hn ↦
        (huint n (hbN n hn)).symm⟩
    have h3 := tendsto_nhds_unique' (by infer_instance) h1 (Filter.Tendsto.congr' hE h2)
    rw [integral_indicator measurableSet_Iic] at h3
    exact h3
  rw [hintEq, hfinal]

/-- **Plackett's identity**: for `r ^ 2 < 1`, the derivative of `N₂(a, b; ·)` in the correlation
is the product `ϕ(b) · ϕ((a − r·b)/√(1 − r²)) / √(1 − r²)`, proved by differentiating the
one-dimensional conditional representation under the integral
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`) and evaluating the half-line integral by
parts (`integral_condDeriv_Iic`). -/
theorem hasDerivAt_bivariateNormalCDF_corr (a b : ℝ) {r : ℝ} (hr : r ^ 2 < 1) :
    HasDerivAt (fun r' : ℝ ↦ bivariateNormalCDF a b r')
      (gaussianPDFReal 0 1 b * gaussianPDFReal 0 1 ((a - r * b) / Real.sqrt (1 - r ^ 2))
        / Real.sqrt (1 - r ^ 2)) r := by
  have hr' : 0 < 1 - r ^ 2 := by have := sq_nonneg r; linarith
  have hr1 : |r| ≤ 1 := by
    have h := sq_abs r
    nlinarith [hr, h]
  have hr1' : |r| < 1 := by
    have h := sq_abs r
    nlinarith [hr, h]
  set δ : ℝ := (1 - r ^ 2) / 4 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hδ1 : (1 - r ^ 2) = (1 - |r|) * (1 + |r|) := by
    rw [← sq_abs r]; ring
  have hkey : |r| + δ < 1 := by
    rw [hδdef, hδ1]
    have h2 : (1:ℝ) + |r| ≤ 2 := by linarith
    have h4 : (0:ℝ) ≤ 1 - |r| := by linarith
    calc |r| + (1 - |r|) * (1 + |r|) / 4
        ≤ |r| + (1 - |r|) * 2 / 4 :=
          add_le_add (le_refl _)
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h4)
              (by norm_num))
      _ < 1 := by nlinarith [hr1']
  have hsq2 : ∀ x : ℝ, 0 < x → x < 1 → x ^ 2 < 1 := by
    intro x hx0 hx1
    calc x ^ 2 = x * x := sq x
      _ < 1 * x := mul_lt_mul_of_pos_right hx1 hx0
      _ = x := one_mul _
      _ < 1 := hx1
  have hrdpos : (0:ℝ) < |r| + δ := by linarith [abs_nonneg r, hδ]
  have hsq1 : (|r| + δ) ^ 2 < 1 := hsq2 _ hrdpos hkey
  have hsqin : ∀ r' ∈ Metric.ball r δ, r' ^ 2 < 1 := by
    intro r' hm
    rw [Metric.mem_ball, Real.dist_eq] at hm
    have hab : |r'| ≤ |r| + |r' - r| := by
      have h := abs_add_le r (r' - r)
      simpa using h
    have hlt : |r'| < |r| + δ := lt_of_le_of_lt hab (by linarith)
    calc r' ^ 2 = |r'| ^ 2 := (sq_abs r').symm
      _ ≤ (|r| + δ) ^ 2 := by
          nlinarith [hlt, abs_nonneg r', abs_nonneg (|r| + δ), sq_abs r']
      _ < 1 := hsq1
  set F : ℝ → ℝ → ℝ := fun r' y ↦
      if y ≤ b then Phi ((a - r' * y) / Real.sqrt (1 - r' ^ 2)) else 0 with hFdef
  set F' : ℝ → ℝ → ℝ := fun r' y ↦
      if y ≤ b then gaussianPDFReal 0 1 ((a - r' * y) / Real.sqrt (1 - r' ^ 2))
        * ((r' * a - y) / (Real.sqrt (1 - r' ^ 2)) ^ 3) else 0 with hF'def
  have hPhiDiff : Differentiable ℝ Phi := fun x ↦ (hasDerivAt_Phi x).differentiableAt
  have hPhiC : Continuous Phi := hPhiDiff.continuous
  have hphiMeas : ∀ r'' : ℝ,
      Measurable fun y : ℝ ↦ Phi ((a - r'' * y) / Real.sqrt (1 - r'' ^ 2)) :=
    fun r'' ↦ hPhiC.measurable.comp (by fun_prop)
  have hphi2Meas : ∀ r'' : ℝ, Measurable fun y : ℝ ↦
      gaussianPDFReal 0 1 ((a - r'' * y) / Real.sqrt (1 - r'' ^ 2))
        * ((r'' * a - y) / (Real.sqrt (1 - r'' ^ 2)) ^ 3) := by
    intro r''
    exact ((measurable_gaussianPDFReal 0 1).comp (by fun_prop)).mul (by fun_prop)
  have hdiff : ∀ y : ℝ, ∀ r'' ∈ Metric.ball r δ, HasDerivAt (F · y) (F' r'' y) r'' := by
    intro y r'' hm
    have hr'' := hsqin r'' hm
    by_cases hy : y ≤ b
    · have hFeq : (fun r''' : ℝ ↦ F r''' y)
          = fun r''' : ℝ ↦ Phi ((a - r''' * y) / Real.sqrt (1 - r''' ^ 2)) := by
        funext r'''
        simp only [hFdef]
        rw [ite_eq_left hy]
      rw [hFeq]
      simp only [hF'def]
      rw [ite_eq_left hy]
      exact (hasDerivAt_Phi ((a - r'' * y) / Real.sqrt (1 - r'' ^ 2))).comp r''
        (hasDerivAt_condCDFArg_corr a y r'' hr'')
    · simp only [hFdef, hF'def, ite_eq_right hy]
      exact hasDerivAt_const (x := r'') (c := (0:ℝ))
  have hF_meas : ∀ᶠ r'' in 𝓝 r, AEStronglyMeasurable (F r'') (gaussianReal 0 1) :=
    Filter.Eventually.of_forall (fun r'' ↦ ((hphiMeas r'').indicator
      (measurableSet_le measurable_id measurable_const)).aestronglyMeasurable)
  have hF_int : Integrable (F r) (gaussianReal 0 1) := by
    refine Integrable.of_bound
      (((hphiMeas r).indicator
        (measurableSet_le measurable_id measurable_const)).aestronglyMeasurable) 1 ?_
    filter_upwards with y
    simp only [hFdef]
    by_cases hy : y ≤ b
    · rw [ite_eq_left hy, Real.norm_eq_abs]
      exact abs_le.2 ⟨by
        linarith [Phi_nonneg ((a - r * y) / Real.sqrt (1 - r ^ 2))], Phi_le_one _⟩
    · rw [ite_eq_right hy, norm_zero]
      exact zero_le_one
  have hF'_meas : AEStronglyMeasurable (F' r) (gaussianReal 0 1) :=
    ((hphi2Meas r).indicator
      (measurableSet_le measurable_id measurable_const)).aestronglyMeasurable
  have hσpos : (0:ℝ) < (|r| + δ) ^ 2 ∧ (|r| + δ) ^ 2 < 1 := by
    constructor
    · rw [sq (|r| + δ)]
      exact mul_pos hrdpos hrdpos
    · exact hsq1
  set σ : ℝ := Real.sqrt (1 - (|r| + δ) ^ 2) with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.2 (by linarith [hσpos.2])
  have hκ : (0:ℝ) ≤ (Real.sqrt (2 * π))⁻¹ / σ ^ 3 :=
    div_nonneg (inv_nonneg.2 (by positivity : (0:ℝ) ≤ Real.sqrt (2 * π)))
      (pow_pos hσ 3).le
  have hbound : ∀ᵐ y ∂(gaussianReal 0 1), ∀ r'' ∈ Metric.ball r δ,
      ‖F' r'' y‖ ≤ (Real.sqrt (2 * π))⁻¹ / σ ^ 3 * ((1 + δ) * |a| + |y|) := by
    refine ae_of_all _ fun y r'' hm ↦ ?_
    simp only [hF'def]
    by_cases hy : y ≤ b
    · rw [ite_eq_left hy, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
      have hs'' : (0:ℝ) < Real.sqrt (1 - r'' ^ 2) := by
        have h := sq_nonneg r''
        have := hsqin r'' hm
        exact Real.sqrt_pos.2 (by linarith)
      rw [abs_of_pos (pow_pos hs'' 3)]
      have hr2 : |r''| ≤ |r| + δ := by
        rw [Metric.mem_ball, Real.dist_eq] at hm
        have hab : |r''| ≤ |r| + |r'' - r| := by
          have h := abs_add_le r (r'' - r)
          simpa using h
        exact le_trans hab (by linarith)
      have hab : |r'' * a - y| ≤ (|r| + δ) * |a| + |y| := by
        have h1 := abs_add_le (r'' * a) (-y)
        have h2 : |r'' * a - y| ≤ |r'' * a| + |y| := by
          simpa [sub_eq_add_neg] using h1
        rw [abs_mul] at h2
        calc |r'' * a - y| ≤ |r''| * |a| + |y| := h2
          _ ≤ (|r| + δ) * |a| + |y| := by
              nlinarith [hr2, abs_nonneg a, abs_nonneg r'']
      have hge : σ ≤ Real.sqrt (1 - r'' ^ 2) := by
        have h3 : r'' ^ 2 ≤ (|r| + δ) ^ 2 := by
          nlinarith [hr2, abs_nonneg r'', sq_abs r'', sq_abs (|r| + δ)]
        exact Real.sqrt_le_sqrt (by linarith [h3, hσpos.2])
      have hpow : σ ^ 3 ≤ Real.sqrt (1 - r'' ^ 2) ^ 3 := by
        calc σ ^ 3 = σ * σ * σ := by ring
          _ ≤ Real.sqrt (1 - r'' ^ 2) * Real.sqrt (1 - r'' ^ 2)
                * Real.sqrt (1 - r'' ^ 2) :=
              mul_le_mul (mul_le_mul hge hge hσ.le hs''.le) hge hσ.le
                (by positivity : (0:ℝ) ≤ Real.sqrt (1 - r'' ^ 2)
                  * Real.sqrt (1 - r'' ^ 2))
          _ = Real.sqrt (1 - r'' ^ 2) ^ 3 := by ring
      have hAnonneg : (0:ℝ) ≤ (Real.sqrt (2 * π))⁻¹ * ((|r| + δ) * |a| + |y|) := by
        positivity
      calc gaussianPDFReal 0 1 ((a - r'' * y) / Real.sqrt (1 - r'' ^ 2))
            * (|r'' * a - y| / Real.sqrt (1 - r'' ^ 2) ^ 3)
          ≤ (Real.sqrt (2 * π))⁻¹ * ((|r| + δ) * |a| + |y|)
              / Real.sqrt (1 - r'' ^ 2) ^ 3 := by
              rw [← mul_div_assoc]
              refine div_le_div_of_nonneg_right ?_ (pow_pos hs'' 3).le
              have hpdfle : ∀ z : ℝ, gaussianPDFReal 0 1 z ≤ (Real.sqrt (2 * π))⁻¹ := by
                intro z
                have hex : Real.exp (-(z ^ 2 / 2)) ≤ 1 := by
                  have h : Real.exp (-(z ^ 2 / 2)) ≤ Real.exp 0 :=
                    Real.exp_le_exp.2 (by have := sq_nonneg z; linarith)
                  rwa [Real.exp_zero] at h
                have hc : (0:ℝ) ≤ (Real.sqrt (2 * π))⁻¹ := inv_nonneg.2 (by positivity)
                rw [gaussianPDFReal, NNReal.coe_one]
                simp only [mul_one, sub_zero, neg_div]
                exact le_trans (mul_le_mul_of_nonneg_left hex hc) (le_of_eq (mul_one _))
              exact mul_le_mul (hpdfle _) hab (abs_nonneg _)
                (inv_nonneg.2 (by positivity : (0:ℝ) ≤ Real.sqrt (2 * π)))
        _ ≤ (Real.sqrt (2 * π))⁻¹ * ((|r| + δ) * |a| + |y|) / σ ^ 3 := by
            refine div_le_div_of_nonneg_left hAnonneg (pow_pos hσ 3) hpow
        _ ≤ (Real.sqrt (2 * π))⁻¹ / σ ^ 3 * ((1 + δ) * |a| + |y|) := by
            rw [← div_mul_eq_mul_div]
            refine mul_le_mul_of_nonneg_left ?_ hκ
            nlinarith [hr1, hδ.le, abs_nonneg a]
    · rw [ite_eq_right hy, norm_zero]
      exact mul_nonneg hκ (by positivity)
  have hboundint : Integrable
      (fun y : ℝ ↦ (Real.sqrt (2 * π))⁻¹ / σ ^ 3 * ((1 + δ) * |a| + |y|))
      (gaussianReal 0 1) := by
    have hid : Integrable id (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable le_rfl
    refine ((integrable_const
      (((Real.sqrt (2 * π))⁻¹ / σ ^ 3) * ((1 + δ) * |a|))).add
      ((hid.abs).const_mul ((Real.sqrt (2 * π))⁻¹ / σ ^ 3))).congr
      (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.add_apply, id_eq]
    ring
  have hint : ∫ y, gaussianPDFReal 0 1 y * F' r y ∂volume
      = ∫ y in Set.Iic b, gaussianPDFReal 0 1 y
          * (gaussianPDFReal 0 1 ((a - r * y) / Real.sqrt (1 - r ^ 2))
              * ((r * a - y) / (Real.sqrt (1 - r ^ 2)) ^ 3)) := by
    rw [← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [hF'def]
    by_cases hy : y ≤ b
    · rw [ite_eq_left hy, Set.indicator_of_mem (Set.mem_Iic.2 hy)]
    · rw [ite_eq_right hy, Set.indicator_of_notMem (notMem_Iic.2 (not_le.1 hy)), mul_zero]
  obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds r hδ) hF_meas hF_int hF'_meas hbound hboundint
    (ae_of_all _ hdiff)
  rw [← integral_condDeriv_Iic a b hr, ← hint,
    ← gaussianReal_integral_eq_volume_mul_pdf]
  exact hd.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.ball_mem_nhds r hδ) fun r'' hm ↦
      bivariateNormalCDF_eq_condIntegral a b (hsqin r'' hm))

/-- **Strict monotonicity in the correlation**: for `r ^ 2 < 1` the bivariate normal CDF is
strictly increasing in `r` on `(-1, 1)`, by `strictMonoOn_of_deriv_pos` and the positivity of
Plackett's density (`hasDerivAt_bivariateNormalCDF_corr`). -/
theorem strictMonoOn_bivariateNormalCDF_corr (a b : ℝ) :
    StrictMonoOn (fun r : ℝ ↦ bivariateNormalCDF a b r) (Set.Ioo (-1) 1) := by
  have hsq1 : ∀ r : ℝ, r ∈ Set.Ioo (-1) 1 → r ^ 2 < 1 := by
    intro r hr
    have ha : |r| < 1 := abs_lt.2 ⟨hr.1, hr.2⟩
    have h := sq_abs r
    nlinarith [ha, abs_nonneg r, h]
  refine strictMonoOn_of_deriv_pos (D := Set.Ioo (-1 : ℝ) 1) (convex_Ioo (-1) 1) ?_ ?_
  · intro r hr
    exact (hasDerivAt_bivariateNormalCDF_corr a b (hsq1 r hr)).differentiableAt
      |>.differentiableWithinAt.continuousWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    have h := hasDerivAt_bivariateNormalCDF_corr a b (hsq1 r hr)
    rw [h.deriv]
    exact div_pos (mul_pos (gaussianPDFReal_pos 0 1 b one_ne_zero)
      (gaussianPDFReal_pos 0 1 ((a - r * b) / Real.sqrt (1 - r ^ 2)) one_ne_zero))
      (Real.sqrt_pos.2 (sub_pos.2 (hsq1 r hr)))

/-- For `r ^ 2 < 1` the conditional density `y ↦ ϕ(y)·ϕ((b − r·y)/√(1 − r²))` has derivative
the density itself times `(r·b − y)/(1 − r²)`: the product rule with `ϕ' = −z·ϕ(z)` and
`(√(1 − r²))² = 1 − r²`. -/
lemma hasDerivAt_bivariateNormalCondPDF (b r y : ℝ) (hr : r ^ 2 < 1) :
    HasDerivAt
      (fun y' : ℝ ↦ gaussianPDFReal 0 1 y' *
        gaussianPDFReal 0 1 ((b - r * y') / Real.sqrt (1 - r ^ 2)))
      (gaussianPDFReal 0 1 y * gaussianPDFReal 0 1 ((b - r * y) / Real.sqrt (1 - r ^ 2)) *
        ((r * b - y) / (1 - r ^ 2))) y := by
  have hr' : (0:ℝ) < 1 - r ^ 2 := by have := sq_nonneg r; linarith
  have hs2 : (Real.sqrt (1 - r ^ 2)) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt hr'.le
  have hgy : HasDerivAt (fun y' : ℝ ↦ (b - r * y') / Real.sqrt (1 - r ^ 2))
      (-r / Real.sqrt (1 - r ^ 2)) y := by
    simpa using ((hasDerivAt_const y b).sub ((hasDerivAt_id y).const_mul r)).div_const
      (Real.sqrt (1 - r ^ 2))
  have hcomp := (hasDerivAt_gaussianPDFReal_zero_one
    ((b - r * y) / Real.sqrt (1 - r ^ 2))).comp y hgy
  have hcomp' := hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hval : (-(y * gaussianPDFReal 0 1 y) *
        gaussianPDFReal 0 1 ((b - r * y) / Real.sqrt (1 - r ^ 2))
      + gaussianPDFReal 0 1 y *
        (-((b - r * y) / Real.sqrt (1 - r ^ 2) *
          gaussianPDFReal 0 1 ((b - r * y) / Real.sqrt (1 - r ^ 2))) *
          (-r / Real.sqrt (1 - r ^ 2))))
      = gaussianPDFReal 0 1 y * gaussianPDFReal 0 1 ((b - r * y) / Real.sqrt (1 - r ^ 2)) *
        ((r * b - y) / (1 - r ^ 2)) := by
    field_simp [hr'.ne']
    rw [hs2]
    ring
  refine ((hasDerivAt_gaussianPDFReal_zero_one y).mul hcomp).congr_deriv hval
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- For `r ^ 2 < 1` the conditional density is strictly increasing on `(-∞, r·b]`: its
derivative there is the positive density `ϕ(y)·ϕ((b − r·y)/√(1 − r²))` times `r·b − y > 0`
over `1 − r² > 0`. -/
lemma strictMonoOn_bivariateNormalCondPDF_Iic (b r : ℝ) (hr : r ^ 2 < 1) :
    StrictMonoOn
      (fun y : ℝ ↦ gaussianPDFReal 0 1 y *
        gaussianPDFReal 0 1 ((b - r * y) / Real.sqrt (1 - r ^ 2)))
      (Set.Iic (r * b)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic (r * b)) ?_ ?_
  · intro y _
    exact (hasDerivAt_bivariateNormalCondPDF b r y hr).differentiableAt
      |>.differentiableWithinAt.continuousWithinAt
  · intro y hy
    rw [interior_Iic] at hy
    have hylt : y < r * b := mem_Iio.1 hy
    rw [HasDerivAt.deriv (hasDerivAt_bivariateNormalCondPDF b r y hr)]
    refine mul_pos (mul_pos (gaussianPDFReal_pos 0 1 y one_ne_zero)
      (gaussianPDFReal_pos 0 1 ((b - r * y) / Real.sqrt (1 - r ^ 2)) one_ne_zero))
      (div_pos (by linarith) (by have := sq_nonneg r; linarith))

/-- For `r ^ 2 < 1` the conditional density is strictly decreasing on `[r·b, ∞)`: its
derivative there is the positive density times `r·b − y < 0` over `1 − r² > 0`. -/
lemma strictAntiOn_bivariateNormalCondPDF_Ici (b r : ℝ) (hr : r ^ 2 < 1) :
    StrictAntiOn
      (fun y : ℝ ↦ gaussianPDFReal 0 1 y *
        gaussianPDFReal 0 1 ((b - r * y) / Real.sqrt (1 - r ^ 2)))
      (Set.Ici (r * b)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (r * b)) ?_ ?_
  · intro y _
    exact (hasDerivAt_bivariateNormalCondPDF b r y hr).differentiableAt
      |>.differentiableWithinAt.continuousWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    have hylt : r * b < y := mem_Ioi.1 hy
    rw [HasDerivAt.deriv (hasDerivAt_bivariateNormalCondPDF b r y hr)]
    have hH : (0:ℝ) < gaussianPDFReal 0 1 y *
        gaussianPDFReal 0 1 ((b - r * y) / Real.sqrt (1 - r ^ 2)) :=
      mul_pos (gaussianPDFReal_pos 0 1 y one_ne_zero)
        (gaussianPDFReal_pos 0 1 ((b - r * y) / Real.sqrt (1 - r ^ 2)) one_ne_zero)
    have hsign : (r * b - y) / (1 - r ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by have := sq_nonneg r; linarith)
    exact mul_neg_of_pos_of_neg hH hsign

/-! ### A Gaussian pair with any means, volatilities and correlation -/

/-- The Cholesky pair shifted and scaled: coordinate `i` is `μᵢ + σᵢ Zᵢ`, where `(Z₀, Z₁)` is the
pair of coordinates of `ℝ × ℝ`. Under `bivariateNormalLaw r` with `r² ≤ 1` it is a Gaussian pair
with means `μ`, volatilities `|σ|` and covariance `r σ₀ σ₁`, so a two-asset model with any such
parameters has a realization. -/
noncomputable def gaussianPair (μ σ : Fin 2 → ℝ) : Fin 2 → ℝ × ℝ → ℝ :=
  fun i q ↦ μ i + σ i * ![q.1, q.2] i

lemma gaussianPair_zero (μ σ : Fin 2 → ℝ) :
    gaussianPair μ σ 0 = fun q ↦ μ 0 + σ 0 * q.1 := rfl

lemma gaussianPair_one (μ σ : Fin 2 → ℝ) :
    gaussianPair μ σ 1 = fun q ↦ μ 1 + σ 1 * q.2 := rfl

/-- **The pair is jointly Gaussian**, for every `r`: it is a translate of a continuous linear
image of the Gaussian measure `bivariateNormalLaw r`. -/
theorem hasGaussianLaw_gaussianPair (r : ℝ) (μ σ : Fin 2 → ℝ) :
    HasGaussianLaw (fun q i ↦ gaussianPair μ σ i q) (bivariateNormalLaw r) := by
  let L : ℝ × ℝ →L[ℝ] Fin 2 → ℝ :=
    ContinuousLinearMap.pi ![σ 0 • ContinuousLinearMap.fst ℝ ℝ ℝ,
      σ 1 • ContinuousLinearMap.snd ℝ ℝ ℝ]
  have h : (fun q i ↦ gaussianPair μ σ i q) = (μ + ·) ∘ L := by
    ext q i
    fin_cases i <;> simp [gaussianPair, L]
  refine ⟨by rw [h]; fun_prop, ?_⟩
  rw [h, ← Measure.map_map (measurable_const_add μ) L.measurable]
  infer_instance

lemma memLp_gaussianPair (r : ℝ) (μ σ : Fin 2 → ℝ) (i : Fin 2) :
    MemLp (gaussianPair μ σ i) 2 (bivariateNormalLaw r) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [gaussianPair_zero]
    exact (memLp_const (μ 0)).add ((memLp_fst_bivariateNormalLaw r).const_mul (σ 0))
  · rw [gaussianPair_one]
    exact (memLp_const (μ 1)).add ((memLp_snd_bivariateNormalLaw r).const_mul (σ 1))

lemma integral_gaussianPair (r : ℝ) (μ σ : Fin 2 → ℝ) (i : Fin 2) :
    ∫ q, gaussianPair μ σ i q ∂bivariateNormalLaw r = μ i := by
  have h₀ := (memLp_fst_bivariateNormalLaw r).integrable one_le_two
  have h₁ := (memLp_snd_bivariateNormalLaw r).integrable one_le_two
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp [gaussianPair_zero, integral_add (integrable_const _) (h₀.const_mul _),
      integral_const_mul, integral_fst_bivariateNormalLaw]
  · simp [gaussianPair_one, integral_add (integrable_const _) (h₁.const_mul _),
      integral_const_mul, integral_snd_bivariateNormalLaw]

lemma variance_gaussianPair {r : ℝ} (hr : r ^ 2 ≤ 1) (μ σ : Fin 2 → ℝ) (i : Fin 2) :
    Var[gaussianPair μ σ i; bivariateNormalLaw r] = σ i ^ 2 := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [gaussianPair_zero, variance_const_add (by fun_prop), variance_const_mul,
      variance_fst_bivariateNormalLaw hr]
    simp
  · rw [gaussianPair_one, variance_const_add (by fun_prop), variance_const_mul,
      variance_snd_bivariateNormalLaw]
    simp

/-- **The parameter `r` is the correlation of the pair**: `Cov = r σ₀ σ₁`, for every `r`. -/
theorem covariance_gaussianPair (r : ℝ) (μ σ : Fin 2 → ℝ) :
    cov[gaussianPair μ σ 0, gaussianPair μ σ 1; bivariateNormalLaw r] = r * σ 0 * σ 1 := by
  have h₀ := ((memLp_fst_bivariateNormalLaw r).const_mul (σ 0)).integrable one_le_two
  have h₁ := ((memLp_snd_bivariateNormalLaw r).const_mul (σ 1)).integrable one_le_two
  rw [gaussianPair_zero, gaussianPair_one, covariance_const_add_left h₀,
    covariance_const_add_right h₁, covariance_const_mul_left, covariance_const_mul_right,
    covariance_fst_snd_bivariateNormalLaw]
  ring

end MathFin
