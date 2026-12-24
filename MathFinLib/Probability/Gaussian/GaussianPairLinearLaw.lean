/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Probability.Gaussian.BivariateNormalCDF
public import MathFinLib.Probability.Gaussian.GaussianMoments
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Independence.Integration

/-!
# Linear laws, translates and regression of a correlated standard Gaussian pair

Let `(U, V)` be jointly Gaussian, each standard normal, with covariance `ρ`. Then `ρ² ≤ 1`
(`sq_le_one_of_covariance_unit`, from `Var[U − ρV] = 1 − ρ² ≥ 0`), and the pair has the
standard bivariate normal law `bivariateNormalLaw ρ` of
`Probability/Gaussian/BivariateNormalCDF.lean`:
a Gaussian law on `ℝ²` is pinned by its means, variances and covariance
(`eq_bivariateNormalLaw`). Every linear combination `aU + bV` is therefore the centred
Gaussian `N(0, a² + 2abρ + b²)` (`map_linear_bivariateNormalLaw`), and its exponential moment
follows from the Gaussian moment generating function:

  `𝔼[e^{aU + bV}] = e^{(a² + 2abρ + b²)/2}`.

This is the computation behind every second moment of a pair of correlated lognormal prices,
such as the cross-moment of a basket (`Models/BlackScholes/BasketMomentMatching.lean`).

## Main results

* `variance_linear_of_unit` — `Var[aU + bV] = a² + 2abρ + b²` for unit variances.
* `covariance_linear_of_unit` — `cov(pU + qV, aU + bV) = pa + (pb + qa)ρ + qb`.
* `sq_le_one_of_covariance_unit` — a covariance of unit-variance variables has `ρ² ≤ 1`.
* `hasLaw_bivariateNormalLaw_of_gaussianPair` — `(U, V) ~ bivariateNormalLaw ρ`.
* `hasLaw_linear_gaussianPair` — `aU + bV ~ N(0, a² + 2abρ + b²)`.
* `integral_exp_linear_gaussianPair` — `𝔼[e^{aU + bV}] = e^{(a² + 2abρ + b²)/2}`.
* `hasGaussianLaw_fun_add_const`: a translate of a Gaussian random vector is Gaussian.
* `integral_exp_sub_mul_of_gaussianPair`: the residual `V − cov[V, Z] Z` of a Gaussian pair
  `(V, Z)` with `Z ~ N(0, 1)` is Gaussian, independent of `Z`, with the lognormal mean
  `𝔼[e^R] = e^{𝔼V + (Var V − cov²)/2}`.
* `setIntegral_exp_eq_of_gaussianPair`: over every `σ(Z)`-set the integral of `e^V` equals that
  of `e^{𝔼V + cov[V, Z] Z + (Var V − cov²)/2}` (the conditional mean of `e^V` given `Z`).

## Tags

correlated Gaussians, linear combination, basket option, lognormal cross-moment,
moment generating function, bivariate normal, MSC 60E05, MSC 60G15, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Variance of a linear combination of unit-variance variables**:
`Var[aU + bV] = a² + 2abρ + b²` when `Var U = Var V = 1` and `cov(U, V) = ρ`. -/
theorem variance_linear_of_unit [IsFiniteMeasure P] {U V : Ω → ℝ} {ρ : ℝ}
    (hmU : MemLp U 2 P) (hmV : MemLp V 2 P) (hU : Var[U; P] = 1) (hV : Var[V; P] = 1)
    (hcov : cov[U, V; P] = ρ) (a b : ℝ) :
    Var[fun ω ↦ a * U ω + b * V ω; P] = a ^ 2 + 2 * a * b * ρ + b ^ 2 := by
  rw [variance_fun_add (hmU.const_mul a) (hmV.const_mul b), variance_const_mul,
    variance_const_mul, covariance_const_mul_left, covariance_const_mul_right, hcov, hU, hV]
  ring

/-- **Covariance of two linear combinations of unit-variance variables**:
`cov(pU + qV, aU + bV) = pa + (pb + qa)ρ + qb` when `Var U = Var V = 1` and
`cov(U, V) = ρ` (covariance bilinearity). -/
theorem covariance_linear_of_unit [IsFiniteMeasure P] {U V : Ω → ℝ} {ρ : ℝ}
    (hmU : MemLp U 2 P) (hmV : MemLp V 2 P) (hU : Var[U; P] = 1) (hV : Var[V; P] = 1)
    (hcov : cov[U, V; P] = ρ) (p q a b : ℝ) :
    cov[fun ω ↦ p * U ω + q * V ω, fun ω ↦ a * U ω + b * V ω; P]
      = p * a + (p * b + q * a) * ρ + q * b := by
  change cov[(fun ω ↦ p * U ω) + (fun ω ↦ q * V ω), (fun ω ↦ a * U ω) + (fun ω ↦ b * V ω); P] = _
  rw [covariance_add_left (hmU.const_mul p) (hmV.const_mul q)
      ((hmU.const_mul a).add (hmV.const_mul b)),
    covariance_add_right (hmU.const_mul p) (hmU.const_mul a) (hmV.const_mul b),
    covariance_add_right (hmV.const_mul q) (hmU.const_mul a) (hmV.const_mul b)]
  simp only [covariance_const_mul_left, covariance_const_mul_right]
  rw [covariance_self hmU.aemeasurable, covariance_self hmV.aemeasurable, covariance_comm V U,
    hcov, hU, hV]
  ring

/-- **Correlations are at most one in absolute value**: if `Var U = Var V = 1` and
`cov(U, V) = ρ`, then `ρ² ≤ 1`, since `0 ≤ Var[U − ρV] = 1 − ρ²`. -/
theorem sq_le_one_of_covariance_unit [IsFiniteMeasure P] {U V : Ω → ℝ} {ρ : ℝ}
    (hmU : MemLp U 2 P) (hmV : MemLp V 2 P) (hU : Var[U; P] = 1) (hV : Var[V; P] = 1)
    (hcov : cov[U, V; P] = ρ) : ρ ^ 2 ≤ 1 := by
  have h := variance_nonneg (fun ω ↦ 1 * U ω + -ρ * V ω) P
  rw [variance_linear_of_unit hmU hmV hU hV hcov] at h
  nlinarith [h]

/-- **A standardized Gaussian pair has the standard bivariate normal law**: if `(U, V)` is
jointly Gaussian with `U, V ~ N(0, 1)` and `cov(U, V) = ρ`, then
`(U, V) ~ bivariateNormalLaw ρ`. The law of the pair is Gaussian with the coordinate means,
variances and covariance of `bivariateNormalLaw ρ`, so `eq_bivariateNormalLaw` identifies it. -/
theorem hasLaw_bivariateNormalLaw_of_gaussianPair {U V : Ω → ℝ} {ρ : ℝ}
    (hUV : HasGaussianLaw (fun ω ↦ (U ω, V ω)) P)
    (hU : HasLaw U (gaussianReal 0 1) P) (hV : HasLaw V (gaussianReal 0 1) P)
    (hcov : cov[U, V; P] = ρ) :
    HasLaw (fun ω ↦ (U ω, V ω)) (bivariateNormalLaw ρ) P := by
  have := hUV.isProbabilityMeasure
  have := hUV.isGaussian_map
  have hU1 : Var[U; P] = 1 := by
    rw [hU.variance_eq, variance_id_gaussianReal, NNReal.coe_one]
  have hV1 : Var[V; P] = 1 := by
    rw [hV.variance_eq, variance_id_gaussianReal, NNReal.coe_one]
  have hρ := sq_le_one_of_covariance_unit hU.hasGaussianLaw.memLp_two
    hV.hasGaussianLaw.memLp_two hU1 hV1 hcov
  have hpair : AEMeasurable (fun ω ↦ (U ω, V ω)) P := hUV.aemeasurable
  refine ⟨hpair, eq_bivariateNormalLaw hρ ?_ ?_ ?_ ?_ ?_⟩
  · rw [integral_map hpair measurable_fst.aestronglyMeasurable]
    exact hU.integral_eq.trans integral_id_gaussianReal
  · rw [integral_map hpair measurable_snd.aestronglyMeasurable]
    exact hV.integral_eq.trans integral_id_gaussianReal
  · rw [variance_map measurable_fst.aemeasurable hpair]
    exact hU1
  · rw [variance_map measurable_snd.aemeasurable hpair]
    exact hV1
  · rw [covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
      hpair]
    exact hcov

/-- **A translate of a Gaussian random vector is Gaussian**: for `Z` with a Gaussian law
under `P`, the translate `ω ↦ Z ω + c` also has a Gaussian law under `P`. The Gaussianity is
the packaged-Mathlib instance `IsGaussian (Measure.map (fun x ↦ x + c) μ)`; the lemma adds the
`HasGaussianLaw` measurability field and the pushforward rewrite. -/
theorem hasGaussianLaw_fun_add_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Z : Ω → E} (c : E) (hZ : HasGaussianLaw Z P) :
    HasGaussianLaw (fun ω ↦ Z ω + c) P := by
  have hmap : Measure.map (fun ω ↦ Z ω + c) P = Measure.map (fun x ↦ x + c) (Measure.map Z P) := by
    rw [show (fun ω ↦ Z ω + c) = (fun x ↦ x + c) ∘ Z from rfl]
    exact (AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable).symm
  have hinst : IsGaussian (Measure.map Z P) := hZ.isGaussian_map
  exact ⟨by fun_prop, by rw [hmap]; exact inferInstanceAs (IsGaussian _)⟩

/-- **A linear combination of a correlated standard Gaussian pair is Gaussian**: for `(U, V)`
jointly Gaussian with `U, V ~ N(0, 1)` and `cov(U, V) = ρ`, `aU + bV ~ N(0, a² + 2abρ + b²)`:
the law `map_linear_bivariateNormalLaw` of a linear functional of `bivariateNormalLaw ρ`,
transported along `hasLaw_bivariateNormalLaw_of_gaussianPair`. -/
theorem hasLaw_linear_gaussianPair {U V : Ω → ℝ} {ρ : ℝ}
    (hUV : HasGaussianLaw (fun ω ↦ (U ω, V ω)) P)
    (hU : HasLaw U (gaussianReal 0 1) P) (hV : HasLaw V (gaussianReal 0 1) P)
    (hcov : cov[U, V; P] = ρ) (a b : ℝ) :
    HasLaw (fun ω ↦ a * U ω + b * V ω)
      (gaussianReal 0 (a ^ 2 + 2 * a * b * ρ + b ^ 2).toNNReal) P := by
  have := hUV.isProbabilityMeasure
  have hρ := sq_le_one_of_covariance_unit hU.hasGaussianLaw.memLp_two
    hV.hasGaussianLaw.memLp_two
    (by rw [hU.variance_eq, variance_id_gaussianReal, NNReal.coe_one])
    (by rw [hV.variance_eq, variance_id_gaussianReal, NNReal.coe_one]) hcov
  exact HasLaw.comp ⟨by fun_prop, map_linear_bivariateNormalLaw hρ a b⟩
    (hasLaw_bivariateNormalLaw_of_gaussianPair hUV hU hV hcov)

/-- **Exponential moment of a linear combination of a correlated standard Gaussian pair**:
`𝔼[e^{aU + bV}] = e^{(a² + 2abρ + b²)/2}`, the moment generating function of
`N(0, a² + 2abρ + b²)` (`hasLaw_linear_gaussianPair`) at `1`. -/
theorem integral_exp_linear_gaussianPair {U V : Ω → ℝ} {ρ : ℝ}
    (hUV : HasGaussianLaw (fun ω ↦ (U ω, V ω)) P)
    (hU : HasLaw U (gaussianReal 0 1) P) (hV : HasLaw V (gaussianReal 0 1) P)
    (hcov : cov[U, V; P] = ρ) (a b : ℝ) :
    ∫ ω, Real.exp (a * U ω + b * V ω) ∂P = Real.exp ((a ^ 2 + 2 * a * b * ρ + b ^ 2) / 2) := by
  have := hUV.isProbabilityMeasure
  have hL := hasLaw_linear_gaussianPair hUV hU hV hcov a b
  have hnn : 0 ≤ a ^ 2 + 2 * a * b * ρ + b ^ 2 := by
    rw [← variance_linear_of_unit hU.hasGaussianLaw.memLp_two hV.hasGaussianLaw.memLp_two
      (by rw [hU.variance_eq, variance_id_gaussianReal, NNReal.coe_one])
      (by rw [hV.variance_eq, variance_id_gaussianReal, NNReal.coe_one]) hcov a b]
    exact variance_nonneg _ _
  have hmgf := congrFun (mgf_fun_id_gaussianReal (μ := 0)
    (v := (a ^ 2 + 2 * a * b * ρ + b ^ 2).toNNReal)) 1
  simp only [mgf, one_mul, mul_one, one_pow, zero_add] at hmgf
  rw [← Real.coe_toNNReal _ hnn, ← hmgf]
  exact hL.integral_comp (f := Real.exp) Real.continuous_exp.aestronglyMeasurable

/-! ### Regression of a Gaussian on a standard normal -/

/-- **The residual of a Gaussian regression** (the general-variance companion of
`conditional_expectation_formula`). For `(V, Z)` jointly Gaussian with `Z ~ N(0,1)`
and `c = cov[V, Z]`, the residual `R = V − c Z` is Gaussian, independent of `Z`, and
`E[exp R] = exp(E V + (Var V − c²)/2)`. -/
lemma integral_exp_sub_mul_of_gaussianPair [IsProbabilityMeasure P] {V Z : Ω → ℝ}
    (hVZ : HasGaussianLaw (fun ω ↦ (V ω, Z ω)) P) (hZ : HasLaw Z (gaussianReal 0 1) P) :
    HasGaussianLaw (fun ω ↦ V ω - cov[V, Z; P] * Z ω) P ∧
    IndepFun (fun ω ↦ V ω - cov[V, Z; P] * Z ω) Z P ∧
    ∫ ω, Real.exp (V ω - cov[V, Z; P] * Z ω) ∂P
      = Real.exp (P[V] + (Var[V; P] - cov[V, Z; P] ^ 2) / 2) := by
  set c := cov[V, Z; P] with hc
  have hV : MemLp V 2 P := hVZ.fst.memLp_two
  have hZ2 : MemLp Z 2 P := hZ.hasGaussianLaw.memLp_two
  have hZ1 : Var[Z; P] = 1 := by
    rw [hZ.variance_eq, variance_id_gaussianReal, NNReal.coe_one]
  have hZ0 : P[Z] = 0 := by rw [hZ.integral_eq, integral_id_gaussianReal]
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ - c • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hRZ : HasGaussianLaw (fun ω ↦ (V ω - c * Z ω, Z ω)) P := by
    have := hVZ.map_fun L
    simpa [L] using this
  have hcov0 : cov[fun ω ↦ V ω - c * Z ω, Z; P] = 0 := by
    rw [covariance_fun_sub_left hV (hZ2.const_mul c) hZ2, covariance_const_mul_left,
      covariance_self hZ2.aemeasurable, hZ1, ← hc]
    ring
  have hind := hRZ.indepFun_of_covariance_eq_zero hcov0
  have hR : HasGaussianLaw (fun ω ↦ V ω - c * Z ω) P := hRZ.fst
  refine ⟨hR, hind, ?_⟩
  have hmean : P[fun ω ↦ V ω - c * Z ω] = P[V] := by
    rw [integral_sub (hV.integrable one_le_two) ((hZ2.const_mul c).integrable one_le_two),
      integral_const_mul, hZ0]
    simp
  have hvar : Var[fun ω ↦ V ω - c * Z ω; P] = Var[V; P] - c ^ 2 := by
    rw [variance_fun_sub hV (hZ2.const_mul c), covariance_const_mul_right, variance_const_mul,
      hZ1, ← hc]
    ring
  have hlaw : HasLaw (fun ω ↦ V ω - c * Z ω)
      (gaussianReal P[V] (Var[V; P] - c ^ 2).toNNReal) P := by
    refine ⟨hR.aemeasurable, ?_⟩
    rw [hR.map_eq_gaussianReal, hmean, hvar]
  have hnn : 0 ≤ Var[V; P] - c ^ 2 := by rw [← hvar]; exact variance_nonneg _ _
  have := MathFinLib.integral_exp_mul_of_hasLaw_gaussianReal hlaw 1
  simp only [one_mul, Real.coe_toNNReal _ hnn, one_pow, mul_one] at this
  rw [this]

/-- **Set integrals of a lognormal factor over `σ(Z)`-sets.** For `(V, Z)` jointly Gaussian with
`Z ~ N(0,1)`, over every `σ(Z)`-measurable set `s`,
`∫_s exp V = ∫_s exp(E V + c Z + (Var V − c²)/2)` with `c = cov[V, Z]`: the conditional mean of
`exp V` given `Z` is `exp(E V + c Z + (Var V − c²)/2)`. -/
lemma setIntegral_exp_eq_of_gaussianPair [IsProbabilityMeasure P] {V Z : Ω → ℝ}
    (hVZ : HasGaussianLaw (fun ω ↦ (V ω, Z ω)) P) (hZ : HasLaw Z (gaussianReal 0 1) P)
    (hZm : Measurable Z)
    {s : Set Ω} (hs : MeasurableSet[MeasurableSpace.comap Z inferInstance] s) :
    ∫ ω in s, Real.exp (V ω) ∂P
      = ∫ ω in s, Real.exp (P[V] + cov[V, Z; P] * Z ω + (Var[V; P] - cov[V, Z; P] ^ 2) / 2) ∂P := by
  obtain ⟨B, hB, rfl⟩ := hs
  obtain ⟨hR, hind, hE⟩ := integral_exp_sub_mul_of_gaussianPair hVZ hZ
  set c := cov[V, Z; P]
  set g : ℝ → ℝ := B.indicator fun z ↦ Real.exp (c * z) with hg
  have hgm : Measurable g :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).indicator hB
  have hRm : AEMeasurable (fun ω ↦ V ω - c * Z ω) P := hR.aemeasurable
  have hpre : MeasurableSet (Z ⁻¹' B) := hZm hB
  rw [← integral_indicator hpre, ← integral_indicator hpre]
  have h1 : (Z ⁻¹' B).indicator (fun ω ↦ Real.exp (V ω))
      = fun ω ↦ Real.exp (V ω - c * Z ω) * g (Z ω) := by
    funext ω
    by_cases h : Z ω ∈ B
    · simp only [Set.indicator_of_mem (show ω ∈ Z ⁻¹' B from h), hg, Set.indicator_of_mem h,
        ← Real.exp_add]
      congr 1; ring
    · simp [Set.indicator_of_notMem (show ω ∉ Z ⁻¹' B from h), hg, Set.indicator_of_notMem h]
  have h2 : (Z ⁻¹' B).indicator
        (fun ω ↦ Real.exp (P[V] + c * Z ω + (Var[V; P] - c ^ 2) / 2))
      = fun ω ↦ Real.exp (P[V] + (Var[V; P] - c ^ 2) / 2) * g (Z ω) := by
    funext ω
    by_cases h : Z ω ∈ B
    · simp only [Set.indicator_of_mem (show ω ∈ Z ⁻¹' B from h), hg, Set.indicator_of_mem h,
        ← Real.exp_add]
      congr 1; ring
    · simp [Set.indicator_of_notMem (show ω ∉ Z ⁻¹' B from h), hg, Set.indicator_of_notMem h]
  rw [h1, h2, integral_const_mul, ← hE]
  exact hind.comp Real.measurable_exp hgm |>.integral_fun_mul_eq_mul_integral
    (Real.measurable_exp.comp_aemeasurable hRm).aestronglyMeasurable
    (hgm.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable

end MathFinLib
