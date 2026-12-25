/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Dependence.Sklar
public import MathFinLib.Probability.Laws.StudentT

/-!
# The Student-t copula and its tail dependence

The **Student-t copula** with correlation `ρ` and `ν` degrees of freedom is the copula of the
bivariate Student-t law, the law on `ℝ × ℝ` with density
`(1 + (x² − 2ρxy + y²)/(ν(1 − ρ²)))^(−(ν+2)/2) / (2π√(1 − ρ²))`. Given that one coordinate is
extreme, the probability that the other is too does not vanish:

  `lim_{q → 1⁻} P(U > q | V > q) = λ = 2 t_{ν+1}(−√((ν + 1)(1 − ρ)/(1 + ρ))) > 0`

for every `ρ ∈ (−1, 1)` and every `ν > 0`, where `t_{ν+1}` is the distribution function of the
Student-t law. The Gaussian copula has the coefficient `0` (`tendsto_gaussianFactorCopula_upperTail`
in `Probability/Dependence/GaussianCopulaLimits.lean`).

The proof reads the law through its regression form. If `Y ~ t_ν` and `W ~ t_{ν+1}` are independent,
then `(ρY + s(Y) W, Y)` with `s(y) = √((1 − ρ²)(ν + y²)/(ν + 1))` has the bivariate law
(`studentTPair_eq_map`). So `P(X ≤ y | Y = y) = t_{ν+1}((1 − ρ)y/s(y))`, and since the scale `s(y)`
grows as fast as `|y|` the argument converges as `y → −∞`. The pair is exchangeable, so
`P(X ≤ t, Y ≤ t)/P(Y ≤ t)` is twice the average of this conditional probability over `y ≤ t`, and an
average of a convergent function converges to the same limit. No differentiation is needed.

## Main definitions

* `studentTPair`: the bivariate Student-t law, with density `studentTPairPDFReal`.
* `studentTCondScale`: the scale `s(y)` of one coordinate given the other.
* `studentTCopula`: the Student-t copula.
* `studentTTailDependence`: the coefficient `λ`.

## Main results

* `studentTPair_eq_map`: the regression form of the bivariate law.
* `studentTPair_map_fst`, `studentTPair_map_snd`: its margins are `t_ν`.
* `isCopula_studentTCopula`, `studentTCopula_real_Iic`: the copula and its distribution function.
* `studentTCopula_map_one_sub`: the copula is unchanged by reflecting both coordinates.
* `tendsto_studentTPair_corner_div`: `P(X ≤ t, Y ≤ t)/P(Y ≤ t) → λ` as `t → −∞`.
* `tendsto_studentTCopula_lowerTail`, `tendsto_studentTCopula_upperTail`: both tail dependence
  coefficients of the copula are `λ`.
* `studentTTailDependence_pos`: `λ > 0`, for negative correlations too.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 18, Definition 18.3 and
  Theorem 18.4 (the Student-t half, eq. (18.6)), whose proof finds the limit by L'Hôpital's rule
* [P. Embrechts, A. J. McNeil and D. Straumann, *Correlation and Dependence in Risk Management:
  Properties and Pitfalls*][EmbrechtsMcNeilStraumann2002], §4.4

## Tags

Student-t copula, tail dependence, joint extremes, bivariate Student-t distribution, heavy tails,
radial symmetry, MSC 62H05, MSC 60E05, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology

variable {ρ ν : ℝ}

/-! ### The bivariate law -/

/-- The bivariate Student-t density with correlation `ρ` and `ν` degrees of freedom,
`(1 + (x² − 2ρxy + y²)/(ν(1 − ρ²)))^(−(ν+2)/2) / (2π√(1 − ρ²))`. Junk for `|ρ| ≥ 1` or `ν ≤ 0`. -/
noncomputable def studentTPairPDFReal (ρ ν : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 + (p.1 ^ 2 - 2 * ρ * p.1 * p.2 + p.2 ^ 2) / (ν * (1 - ρ ^ 2))) ^ (-(ν + 2) / 2) /
    (2 * π * √(1 - ρ ^ 2))

@[fun_prop]
lemma measurable_studentTPairPDFReal (ρ ν : ℝ) : Measurable (studentTPairPDFReal ρ ν) := by
  unfold studentTPairPDFReal
  fun_prop

/-- The **bivariate Student-t law** with correlation `ρ` and `ν` degrees of freedom, a probability
measure for `ρ² < 1` and `ν > 0` (`isProbabilityMeasure_studentTPair`); junk otherwise. -/
noncomputable def studentTPair (ρ ν : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity fun p ↦ ENNReal.ofReal (studentTPairPDFReal ρ ν p)

/-- The scale of the first coordinate given that the second is `y`:
`√((1 − ρ²)(ν + y²)/(ν + 1))`. It grows with `|y|`. -/
noncomputable def studentTCondScale (ρ ν y : ℝ) : ℝ := √((1 - ρ ^ 2) * (ν + y ^ 2) / (ν + 1))

@[fun_prop]
lemma measurable_studentTCondScale (ρ ν : ℝ) : Measurable (studentTCondScale ρ ν) := by
  unfold studentTCondScale
  fun_prop

lemma studentTCondScale_pos (hρ : ρ ^ 2 < 1) (hν : 0 < ν) (y : ℝ) :
    0 < studentTCondScale ρ ν y :=
  sqrt_pos.2 (div_pos (mul_pos (sub_pos.2 hρ) (by positivity)) (by positivity))

/-- `C_ν C_{ν+1} = 2π √(ν+1)/√ν` for the Student-t normalizing constants. -/
private lemma studentTNormConst_mul_succ (hν : 0 < ν) :
    studentTNormConst ν * studentTNormConst (ν + 1) = 2 * π * (√(ν + 1) / √ν) := by
  have hν1 : 0 < ν + 1 := by linarith
  have hΓ : Gamma ((ν + 1 + 1) / 2) = ν / 2 * Gamma (ν / 2) := by
    rw [← Gamma_add_one (by positivity)]
    ring_nf
  have h1 := Gamma_pos_of_pos (half_pos hν)
  have h2 := Gamma_pos_of_pos (half_pos hν1)
  rw [studentTNormConst_eq hν, studentTNormConst_eq hν1, hΓ, sqrt_mul hν.le, sqrt_mul hν1.le]
  field_simp
  rw [sq_sqrt pi_pos.le, sq_sqrt hν.le]

/-- **The conditional density**: at `x = ρy + s(y) w` the joint density times the scale `s(y)` is
`g_ν(y) g_{ν+1}(w)`. -/
private lemma studentTPairPDFReal_mul_condScale (hρ : ρ ^ 2 < 1) (hν : 0 < ν) (y w : ℝ) :
    studentTCondScale ρ ν y * studentTPairPDFReal ρ ν (ρ * y + studentTCondScale ρ ν y * w, y) =
      studentTPDFReal ν y * studentTPDFReal (ν + 1) w := by
  have hr : 0 < 1 - ρ ^ 2 := sub_pos.2 hρ
  have hA : 0 < 1 + y ^ 2 / ν := by positivity
  have hB : 0 < 1 + w ^ 2 / (ν + 1) := by positivity
  have hs2 : studentTCondScale ρ ν y ^ 2 = (1 - ρ ^ 2) * (ν + y ^ 2) / (ν + 1) :=
    sq_sqrt (by positivity)
  have hs : studentTCondScale ρ ν y = √(1 - ρ ^ 2) * (√ν / √(ν + 1)) * √(1 + y ^ 2 / ν) := by
    rw [← sqrt_div hν.le, ← sqrt_mul hr.le, ← sqrt_mul (by positivity), studentTCondScale]
    congr 1
    field_simp
  have hbase : 1 + ((ρ * y + studentTCondScale ρ ν y * w) ^ 2 -
      2 * ρ * (ρ * y + studentTCondScale ρ ν y * w) * y + y ^ 2) / (ν * (1 - ρ ^ 2)) =
      (1 + y ^ 2 / ν) * (1 + w ^ 2 / (ν + 1)) := by
    rw [show (ρ * y + studentTCondScale ρ ν y * w) ^ 2 -
      2 * ρ * (ρ * y + studentTCondScale ρ ν y * w) * y + y ^ 2 =
      (1 - ρ ^ 2) * y ^ 2 + studentTCondScale ρ ν y ^ 2 * w ^ 2 by ring, hs2]
    field_simp
    ring
  have hpow : √(1 + y ^ 2 / ν) * (1 + y ^ 2 / ν) ^ (-(ν + 2) / 2) =
      (1 + y ^ 2 / ν) ^ (-(ν + 1) / 2) := by
    rw [sqrt_eq_rpow, ← rpow_add hA]
    ring_nf
  have hC := studentTNormConst_mul_succ hν
  have hC1 := studentTNormConst_pos hν
  have hC2 := studentTNormConst_pos (by linarith : 0 < ν + 1)
  simp only [studentTPairPDFReal, studentTPDFReal, studentTKernel]
  rw [hbase, mul_rpow hA.le hB.le, div_mul_div_comm, hC, ← hpow,
    show -(ν + 1 + 1) / 2 = -(ν + 2) / 2 by ring]
  nth_rw 1 [hs]
  field_simp

/-- **The Student-t pair as a scaled regression** (`BagariaFIDP`, ch. 18, proof of Theorem 18.4):
for independent `Y ~ t_ν` and `W ~ t_{ν+1}`, the pair `(ρY + √((1 − ρ²)(ν + Y²)/(ν + 1)) W, Y)` has
the bivariate Student-t law. Given `Y = y`, the first coordinate is a `t_{ν+1}` variable centred at
`ρy` with a scale that grows with `|y|`. -/
theorem studentTPair_eq_map (hρ : ρ ^ 2 < 1) (hν : 0 < ν) :
    studentTPair ρ ν = ((studentT ν).prod (studentT (ν + 1))).map
      fun p ↦ (ρ * p.1 + studentTCondScale ρ ν p.1 * p.2, p.1) := by
  have hν1 : 0 < ν + 1 := by linarith
  have := isProbabilityMeasure_studentT hν
  have := isProbabilityMeasure_studentT hν1
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hd : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (studentTPairPDFReal ρ ν p) := by fun_prop
  have hg : Measurable fun y ↦
      ∫⁻ w, f (ρ * y + studentTCondScale ρ ν y * w, y) ∂studentT (ν + 1) :=
    Measurable.lintegral_prod_right'
      (f := fun p : ℝ × ℝ ↦ f (ρ * p.1 + studentTCondScale ρ ν p.1 * p.2, p.1)) (by fun_prop)
  rw [lintegral_map hf (by fun_prop), lintegral_prod _ (by fun_prop), studentTPair,
    lintegral_withDensity_eq_lintegral_mul _ hd hf, Measure.volume_eq_prod,
    lintegral_prod_symm _ (by fun_prop), studentT,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_studentTPDF ν) hg]
  refine lintegral_congr fun y ↦ ?_
  have hs := studentTCondScale_pos hρ hν y
  rw [Pi.mul_apply, studentT, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_add_left_eq_self _ (ρ * y)]
  nth_rw 1 [← Real.smul_map_volume_mul_left hs.ne']
  rw [lintegral_smul_measure, lintegral_map (by fun_prop) (by fun_prop), smul_eq_mul,
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun w ↦ ?_
  simp only [Pi.mul_apply, studentTPDF]
  rw [← mul_assoc, ← mul_assoc, abs_of_pos hs, ← ENNReal.ofReal_mul hs.le,
    ← ENNReal.ofReal_mul (studentTPDFReal_pos hν y).le, studentTPairPDFReal_mul_condScale hρ hν]

lemma isProbabilityMeasure_studentTPair (hρ : ρ ^ 2 < 1) (hν : 0 < ν) :
    IsProbabilityMeasure (studentTPair ρ ν) := by
  have := isProbabilityMeasure_studentT hν
  have := isProbabilityMeasure_studentT (by linarith : 0 < ν + 1)
  rw [studentTPair_eq_map hρ hν]
  infer_instance

/-- The pair is exchangeable. -/
theorem studentTPair_map_swap (ρ ν : ℝ) :
    (studentTPair ρ ν).map Prod.swap = studentTPair ρ ν := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf measurable_swap, studentTPair,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf, Measure.volume_eq_prod,
    ← lintegral_prod_swap]
  refine lintegral_congr fun p ↦ ?_
  simp only [Pi.mul_apply, Prod.swap_swap, studentTPairPDFReal, Prod.fst_swap, Prod.snd_swap]
  ring_nf

/-- The pair is symmetric about the origin. -/
theorem studentTPair_map_neg (ρ ν : ℝ) :
    (studentTPair ρ ν).map (fun p ↦ -p) = studentTPair ρ ν := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf measurable_neg, studentTPair,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf, Measure.volume_eq_prod,
    ← lintegral_neg_eq_self]
  refine lintegral_congr fun p ↦ ?_
  simp [studentTPairPDFReal]

/-- The second margin of the bivariate Student-t law is `t_ν`. -/
theorem studentTPair_map_snd (hρ : ρ ^ 2 < 1) (hν : 0 < ν) :
    (studentTPair ρ ν).map Prod.snd = studentT ν := by
  have := isProbabilityMeasure_studentT (by linarith : 0 < ν + 1)
  rw [studentTPair_eq_map hρ hν, Measure.map_map measurable_snd (by fun_prop)]
  exact Measure.map_fst_prod.trans (by simp)

/-- The first margin of the bivariate Student-t law is `t_ν`. -/
theorem studentTPair_map_fst (hρ : ρ ^ 2 < 1) (hν : 0 < ν) :
    (studentTPair ρ ν).map Prod.fst = studentT ν := by
  rw [← studentTPair_map_swap, Measure.map_map measurable_fst measurable_swap]
  exact studentTPair_map_snd hρ hν

/-! ### The copula -/

/-- The **Student-t copula** with correlation `ρ` and `ν` degrees of freedom: the copula of the
bivariate Student-t law. -/
noncomputable def studentTCopula (ρ ν : ℝ) : Measure (Fin 2 → ℝ) :=
  copulaOf (fun p : ℝ × ℝ ↦ ![p.1, p.2]) (studentTPair ρ ν)

private lemma studentTPair_map_coord (hρ : ρ ^ 2 < 1) (hν : 0 < ν) (i : Fin 2) :
    (studentTPair ρ ν).map (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ) i) = studentT ν := by
  fin_cases i
  · exact studentTPair_map_fst hρ hν
  · exact studentTPair_map_snd hρ hν

/-- **The Student-t copula is a copula**, for `ρ² < 1` and `ν > 0`. -/
theorem isCopula_studentTCopula (hρ : ρ ^ 2 < 1) (hν : 0 < ν) : IsCopula (studentTCopula ρ ν) := by
  have := isProbabilityMeasure_studentTPair hρ hν
  have := isProbabilityMeasure_studentT hν
  refine isCopula_copulaOf (by fun_prop) fun i ↦ ?_
  rw [studentTPair_map_coord hρ hν i]
  exact continuous_cdf

/-- **The distribution function of the Student-t copula**: for `u, v ∈ (0, 1)`, `C(u, v)` is the
probability under the bivariate Student-t law that the coordinates are at most the quantiles
`t_ν⁻¹(u)` and `t_ν⁻¹(v)`. -/
theorem studentTCopula_real_Iic (hρ : ρ ^ 2 < 1) (hν : 0 < ν) {u v : ℝ} (hu : u ∈ Ioo 0 1)
    (hv : v ∈ Ioo 0 1) :
    (studentTCopula ρ ν).real (Iic ![u, v]) =
      (studentTPair ρ ν).real
        {p | p.1 ≤ quantile (studentT ν) u ∧ p.2 ≤ quantile (studentT ν) v} := by
  have := isProbabilityMeasure_studentTPair hρ hν
  have := isProbabilityMeasure_studentT hν
  have h := measureReal_le_eq_copulaOf (P := studentTPair ρ ν)
    (X := fun p : ℝ × ℝ ↦ ![p.1, p.2]) (by fun_prop)
    (fun i ↦ by rw [studentTPair_map_coord hρ hν i]; exact continuous_cdf)
    ![quantile (studentT ν) u, quantile (studentT ν) v]
  simp only [studentTPair_map_coord hρ hν] at h
  rw [studentTCopula, show ![u, v] = fun i ↦ cdf (studentT ν)
    (![quantile (studentT ν) u, quantile (studentT ν) v] i) from ?_, ← h]
  · congr 1
    ext p
    simp [Pi.le_def]
  · ext i
    fin_cases i
    · exact (cdf_quantile continuous_cdf hu).symm
    · exact (cdf_quantile continuous_cdf hv).symm

private lemma cdf_studentT_neg (hν : 0 < ν) (x : ℝ) :
    cdf (studentT ν) (-x) = 1 - cdf (studentT ν) x := by
  have := isProbabilityMeasure_studentT hν
  have hmap : (studentT ν).map (fun y ↦ -y) = studentT ν := by
    rw [← studentTPair_map_fst (ρ := 0) (by norm_num) hν, Measure.map_map measurable_neg
      measurable_fst]
    conv_rhs => rw [← studentTPair_map_neg, Measure.map_map measurable_fst measurable_neg]
    rfl
  rw [cdf_eq_real, cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]
  conv_lhs => rw [← hmap]
  rw [map_measureReal_apply measurable_neg measurableSet_Iic,
    show (fun y : ℝ ↦ -y) ⁻¹' Iic (-x) = Ici x by ext; simp]
  exact measureReal_congr Ioi_ae_eq_Ici.symm

/-- **Radial symmetry**: the Student-t copula is unchanged by the reflection `u ↦ 1 − u` of both
coordinates, so its upper and its lower tails agree. -/
theorem studentTCopula_map_one_sub (hρ : ρ ^ 2 < 1) (hν : 0 < ν) :
    (studentTCopula ρ ν).map (fun u ↦ 1 - u) = studentTCopula ρ ν := by
  have hF : Measurable (cdf (studentT ν)) := (monotone_cdf _).measurable
  simp only [studentTCopula, copulaOf, studentTPair_map_coord hρ hν]
  have hm : Measurable fun (p : ℝ × ℝ) (i : Fin 2) ↦ cdf (studentT ν) (![p.1, p.2] i) :=
    .of_eval fun i ↦ hF.comp (by fun_prop)
  rw [Measure.map_map (by fun_prop) hm]
  conv_rhs => rw [← studentTPair_map_neg, Measure.map_map hm measurable_neg]
  congr 1
  ext p i
  fin_cases i <;> simp [cdf_studentT_neg hν]

/-! ### Tail dependence -/

/-- The **tail dependence coefficient of the Student-t copula**, `BagariaFIDP` eq. (18.6):
`λ = 2 t_{ν+1}(−√((ν + 1)(1 − ρ)/(1 + ρ)))`, with `t_{ν+1}` the distribution function. That it is
the coefficient of the copula for `ρ² < 1` and `ν > 0` is `tendsto_studentTCopula_upperTail`;
outside `ρ² < 1` the formula is not claimed to be the coefficient, and at `ρ = −1` it is junk. -/
noncomputable def studentTTailDependence (ρ ν : ℝ) : ℝ :=
  2 * cdf (studentT (ν + 1)) (-√((ν + 1) * (1 - ρ) / (1 + ρ)))

private lemma cdf_studentT_pos (hν : 0 < ν) (x : ℝ) : 0 < cdf (studentT ν) x := by
  have := isProbabilityMeasure_studentT hν
  have : (studentT ν).IsOpenPosMeasure :=
    (withDensity_absolutelyContinuous' (measurable_studentTPDF ν).aemeasurable (ae_of_all _
      fun x ↦ (ENNReal.ofReal_pos.2 (studentTPDFReal_pos hν x)).ne')).isOpenPosMeasure
  rw [cdf_eq_real]
  exact (ENNReal.toReal_pos (isOpen_Iio.measure_pos _ nonempty_Iio).ne'
    (measure_ne_top _ _)).trans_le (measureReal_mono Iio_subset_Iic_self)

/-- The closed form is positive for every `ν > 0` and every `ρ`; it is the tail dependence
coefficient only for `ρ² < 1`, and at `ρ = −1` it is junk. -/
theorem studentTTailDependence_pos (ρ : ℝ) (hν : 0 < ν) : 0 < studentTTailDependence ρ ν :=
  mul_pos two_pos (cdf_studentT_pos (by linarith) _)

/-- The standardized threshold `(y − ρy)/s(y)` settles at a finite level as `y → −∞`: the scale
grows as fast as the distance. -/
private lemma tendsto_div_condScale (hρ : ρ ^ 2 < 1) (hν : 0 < ν) :
    Tendsto (fun y ↦ (1 - ρ) * y / studentTCondScale ρ ν y) atBot
      (𝓝 (-√((ν + 1) * (1 - ρ) / (1 + ρ)))) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one ρ).1 hρ)
  have hlim : Tendsto (fun y : ℝ ↦ 1 - ν / (ν + y ^ 2)) atBot (𝓝 1) := by
    have hsq : Tendsto (fun y : ℝ ↦ ν + y ^ 2) atBot atTop :=
      tendsto_atTop_add_const_left _ _ (((tendsto_pow_atTop two_ne_zero).comp
        tendsto_neg_atBot_atTop).congr fun y ↦ by simp)
    simpa using (hsq.const_div_atTop ν).const_sub 1
  have := ((hlim.const_mul ((ν + 1) * (1 - ρ) / (1 + ρ))).sqrt).neg
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with y hy
  have hy2 : 0 < ν + y ^ 2 := by positivity
  have ha : 0 < 1 - ρ := by linarith
  have hb : 0 < 1 + ρ := by linarith
  rw [studentTCondScale, show (1 - ρ) * y = -√(((1 - ρ) * y) ^ 2) by
      rw [sqrt_sq_eq_abs, abs_of_neg (mul_neg_of_pos_of_neg ha hy), neg_neg],
    neg_div, ← sqrt_div (sq_nonneg _), show 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) by ring]
  congr 2
  field_simp
  ring

/-- Below the diagonal: `P(X ≤ Y ≤ t) = ∫_{−∞}^t t_{ν+1}((1 − ρ)y/s(y)) dt_ν(y)`. -/
private lemma studentTPair_real_le_le (hρ : ρ ^ 2 < 1) (hν : 0 < ν) (t : ℝ) :
    (studentTPair ρ ν).real {p | p.1 ≤ p.2 ∧ p.2 ≤ t} =
      ∫ y in Iic t, cdf (studentT (ν + 1)) ((1 - ρ) * y / studentTCondScale ρ ν y) ∂studentT ν := by
  have := isProbabilityMeasure_studentT hν
  have := isProbabilityMeasure_studentT (by linarith : 0 < ν + 1)
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ t} :=
    (measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  rw [studentTPair_eq_map hρ hν, map_measureReal_apply (by fun_prop) hS, measureReal_def,
    Measure.prod_apply (hS.preimage (by fun_prop))]
  simp only [cdf_eq_real, measureReal_def]
  rw [integral_toReal ?_ (ae_of_all _ fun _ ↦ measure_lt_top _ _),
    ← lintegral_indicator measurableSet_Iic]
  · congr 1
    refine lintegral_congr fun y ↦ ?_
    have hs := studentTCondScale_pos hρ hν y
    by_cases hy : y ≤ t
    · rw [indicator_of_mem (mem_Iic.2 hy)]
      congr 1
      ext w
      simp only [mem_preimage, mem_ofPred_eq, mem_Iic, hy, and_true, le_div_iff₀ hs]
      constructor <;> intro h <;> linarith
    · rw [indicator_of_notMem (by simpa using hy)]
      simp [hy]
  · simp only [← ofReal_cdf]
    exact (((monotone_cdf _).measurable.comp (by fun_prop)).ennreal_ofReal).aemeasurable

/-- Ties have probability zero. -/
private lemma studentTPair_ae_ne (hρ : ρ ^ 2 < 1) (hν : 0 < ν) :
    ∀ᵐ p ∂studentTPair ρ ν, p.1 ≠ p.2 := by
  have hν1 : 0 < ν + 1 := by linarith
  have := isProbabilityMeasure_studentT hν
  have := isProbabilityMeasure_studentT hν1
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [studentTPair_eq_map hρ hν, ae_map_iff (by fun_prop) hS]
  refine (Measure.ae_prod_iff_ae_ae (hS.preimage (by fun_prop))).2 (ae_of_all _ fun y ↦ ?_)
  filter_upwards [Measure.ae_ne (studentT (ν + 1)) ((1 - ρ) * y / studentTCondScale ρ ν y)]
    with w hw h
  refine hw ((eq_div_iff (studentTCondScale_pos hρ hν y).ne').2 ?_)
  linarith [show ρ * y + studentTCondScale ρ ν y * w = y from h]

/-- The corner `{X ≤ t, Y ≤ t}` is twice its half below the diagonal. -/
private lemma studentTPair_real_corner (hρ : ρ ^ 2 < 1) (hν : 0 < ν) (t : ℝ) :
    (studentTPair ρ ν).real {p | p.1 ≤ t ∧ p.2 ≤ t} =
      2 * (studentTPair ρ ν).real {p | p.1 ≤ p.2 ∧ p.2 ≤ t} := by
  have := isProbabilityMeasure_studentTPair hρ hν
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ t} :=
    (measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hswap : (studentTPair ρ ν).real {p | p.2 ≤ p.1 ∧ p.1 ≤ t} =
      (studentTPair ρ ν).real {p | p.1 ≤ p.2 ∧ p.2 ≤ t} := by
    conv_rhs => rw [← studentTPair_map_swap, map_measureReal_apply measurable_swap hS]
    rfl
  have hdisj : AEDisjoint (studentTPair ρ ν) {p | p.1 ≤ p.2 ∧ p.2 ≤ t}
      {p | p.2 ≤ p.1 ∧ p.1 ≤ t} := by
    refine measure_mono_null (fun p hp ↦ ?_) (studentTPair_ae_ne hρ hν)
    simpa using le_antisymm hp.1.1 hp.2.1
  rw [two_mul]
  nth_rw 2 [← hswap]
  rw [← measureReal_union₀ (show MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.1 ≤ t} from
    hS.preimage measurable_swap).nullMeasurableSet hdisj]
  congr 1
  ext p
  simp only [mem_ofPred_eq, mem_union]
  grind

/-- **Tail dependence of the bivariate Student-t law** (`BagariaFIDP`, ch. 18, Theorem 18.4): for
`ρ² < 1` and `ν > 0`, `P(X ≤ t, Y ≤ t)/P(Y ≤ t) → λ = 2 t_{ν+1}(−√((ν + 1)(1 − ρ)/(1 + ρ)))` as
`t → −∞`. By exchangeability the ratio is twice the average, over `y ≤ t`, of the conditional
probability `P(X ≤ y | Y = y)`, and that probability converges. -/
theorem tendsto_studentTPair_corner_div (hρ : ρ ^ 2 < 1) (hν : 0 < ν) :
    Tendsto (fun t ↦ (studentTPair ρ ν).real {p | p.1 ≤ t ∧ p.2 ≤ t} / cdf (studentT ν) t) atBot
      (𝓝 (studentTTailDependence ρ ν)) := by
  have := isProbabilityMeasure_studentT hν
  have := isProbabilityMeasure_studentT (by linarith : 0 < ν + 1)
  set h : ℝ → ℝ := fun y ↦ cdf (studentT (ν + 1)) ((1 - ρ) * y / studentTCondScale ρ ν y)
  set L := cdf (studentT (ν + 1)) (-√((ν + 1) * (1 - ρ) / (1 + ρ))) with hL
  have hh : Tendsto h atBot (𝓝 L) :=
    (continuous_cdf.tendsto _).comp (tendsto_div_condScale hρ hν)
  have hint : Integrable h (studentT ν) :=
    .of_bound ((monotone_cdf _).measurable.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ by
        rw [norm_of_nonneg (cdf_nonneg _ _)]
        exact cdf_le_one _ _)
  suffices Tendsto (fun t ↦ (∫ y in Iic t, h y ∂studentT ν) / cdf (studentT ν) t) atBot (𝓝 L) from
    (this.const_mul 2).congr fun t ↦ by
      rw [studentTPair_real_corner hρ hν, studentTPair_real_le_le hρ hν, mul_div_assoc]
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨b, hb⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 hh (ε / 2) (half_pos hε))
  filter_upwards [eventually_le_atBot b] with t ht
  have hF := cdf_studentT_pos hν t
  have hsub : (∫ y in Iic t, h y ∂studentT ν) / cdf (studentT ν) t - L =
      (∫ y in Iic t, (h y - L) ∂studentT ν) / cdf (studentT ν) t := by
    rw [integral_sub hint.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul,
      ← cdf_eq_real]
    field_simp
  have hle : ‖∫ y in Iic t, (h y - L) ∂studentT ν‖ ≤ ε / 2 * cdf (studentT ν) t := by
    rw [cdf_eq_real]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun y hy ↦
      (hb y (le_trans hy ht)).le
  rw [dist_eq_norm, hsub, norm_div, norm_of_nonneg hF.le, div_lt_iff₀ hF]
  nlinarith

/-- **Lower tail dependence of the Student-t copula**: for `ρ² < 1` and `ν > 0`,
`P(U ≤ q, V ≤ q)/q → λ` as `q → 0⁺`. -/
theorem tendsto_studentTCopula_lowerTail (hρ : ρ ^ 2 < 1) (hν : 0 < ν) :
    Tendsto (fun q ↦ (studentTCopula ρ ν).real {u | u 0 ≤ q ∧ u 1 ≤ q} / q) (𝓝[>] 0)
      (𝓝 (studentTTailDependence ρ ν)) := by
  have := isProbabilityMeasure_studentT hν
  have hQ : Tendsto (quantile (studentT ν)) (𝓝[>] 0) atBot := by
    refine tendsto_atBot.2 fun b ↦ ?_
    filter_upwards [Ioo_mem_nhdsGT (cdf_studentT_pos hν b)] with q hq
    exact (quantile_le_iff ⟨hq.1, hq.2.trans_le (cdf_le_one _ _)⟩).2 hq.2.le
  refine ((tendsto_studentTPair_corner_div hρ hν).comp hQ).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with q hq
  rw [Function.comp_apply, cdf_quantile continuous_cdf hq, ← studentTCopula_real_Iic hρ hν hq hq]
  congr 2
  ext u
  simp [Pi.le_def]

/-- **Upper tail dependence of the Student-t copula** (`BagariaFIDP`, ch. 18, Definition 18.3 and
Theorem 18.4): for `ρ² < 1` and `ν > 0`,
`P(U > q, V > q)/(1 − q) → λ = 2 t_{ν+1}(−√((ν + 1)(1 − ρ)/(1 + ρ)))` as `q → 1⁻`. The limit is
positive (`studentTTailDependence_pos`), where the Gaussian copula's is `0`. -/
theorem tendsto_studentTCopula_upperTail (hρ : ρ ^ 2 < 1) (hν : 0 < ν) :
    Tendsto (fun q ↦ (studentTCopula ρ ν).real {u | q < u 0 ∧ q < u 1} / (1 - q)) (𝓝[<] 1)
      (𝓝 (studentTTailDependence ρ ν)) := by
  have hC := isCopula_studentTCopula hρ hν
  have hr : Tendsto (fun q : ℝ ↦ 1 - q) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((by fun_prop : Continuous fun q : ℝ ↦ 1 - q).tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Iio 1))
    · filter_upwards [self_mem_nhdsWithin] with q hq using sub_pos.2 hq
  refine ((tendsto_studentTCopula_lowerTail hρ hν).comp hr).congr fun q ↦ ?_
  have hS : MeasurableSet {u : Fin 2 → ℝ | q < u 0 ∧ q < u 1} :=
    (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
      (measurableSet_lt measurable_const (measurable_pi_apply 1))
  have hne (i : Fin 2) : ∀ᵐ u ∂studentTCopula ρ ν, u i ≠ 1 - q :=
    ae_of_ae_map (p := (· ≠ 1 - q)) (hC.hasLaw_eval i).aemeasurable (by
      rw [(hC.hasLaw_eval i).map_eq]
      exact Measure.ae_ne _ _)
  rw [Function.comp_apply]
  congr 1
  conv_rhs => rw [← studentTCopula_map_one_sub hρ hν, map_measureReal_apply (by fun_prop) hS]
  refine measureReal_congr ?_
  filter_upwards [hne 0, hne 1] with u h0 h1
  change (u 0 ≤ 1 - q ∧ u 1 ≤ 1 - q) ↔ (q < 1 - u 0 ∧ q < 1 - u 1)
  rw [h0.le_iff_lt, h1.le_iff_lt, lt_sub_comm, lt_sub_comm (a := u 1)]

end MathFinLib
