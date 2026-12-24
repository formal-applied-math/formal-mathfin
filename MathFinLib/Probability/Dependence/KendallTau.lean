/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Dependence.CopulaFamilies

/-!
# Kendall's tau of a bivariate copula

**Kendall's tau** of a bivariate copula `C` is the concordance measure carried entirely by the
copula measure: `4 ∫ C(u) dC(u) − 1`, where `C(u)` is the copula's own distribution function
(`kendallTau`). Unlike the Pearson correlation, which mixes the dependence with the marginals,
it depends only on the copula: for a random pair with continuous margins it is invariant under
strictly increasing transformations of each coordinate (Bagaria, §18.2, the remark "Correlation
is not invariant"; Kendall's tau is the fix). The formula is the copula form of Kendall's tau of
Nelsen's *An Introduction to Copulas* §5.1; the measure form `4∫∫ C(u, v) dC(u, v) − 1` was
verified against two open secondary sources, the preprint Lu (2024), whose introduction states
the integral representation, and Blier-Wong (2026), §2.3, which carries the general tau
integral form.

For every copula the tau lies in `[−1, 1]` (`neg_one_le_kendallTau`,
`IsCopula.kendallTau_le_one`): the distribution function is at most `min(u₀, u₁)`, whose average
against a copula is at most `1/2` since `min ≤ (u₀ + u₁)/2` and the margins are uniform. The
three fundamental copulas attain the ends and the middle: `1` for the comonotonicity copula
(`kendallTau_comonotoneCopula`), `−1` for the countermonotonicity copula
(`kendallTau_countermonotoneCopula`), and `0` for independence
(`kendallTau_independenceCopula`). For the Farlie–Gumbel–Morgenstern family the tau is linear:
`kendallTau (fgmCopula θ) = 2 * θ / 9` (`kendallTau_fgmCopula`), so the family reaches only
`[−2/9, 2/9]` in tau, mirroring the `[−1/3, 1/3]` range of `spearmanRho_fgmCopula`; the value
was checked against the open secondary sources above; the `|τ| ≤ 2/9` bound with `τ` linear in
`θ` is stated in Blier-Wong (2026), §1.

## Main definitions

* `kendallTau`: Kendall's tau of a bivariate copula, `4 ∫ C(u) dC(u) − 1`.

## Main results

* `neg_one_le_kendallTau`, `IsCopula.kendallTau_le_one`: the range `[−1, 1]`.
* `kendallTau_comonotoneCopula`, `kendallTau_countermonotoneCopula`,
  `kendallTau_independenceCopula`: the values `1`, `−1`, `0`.
* `kendallTau_fgmCopula`: `τ = 2θ/9` for the FGM family.

## References

* [R. B. Nelsen, *An Introduction to Copulas*][Nelsen2006], Theorem 5.1.3,
  equation (5.1.7) and Examples 5.1–5.2.
* [Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], §18.2
* [Y. Lu, *Kendall's tau and Spearman's rho for normal location-scale and skew-normal scale
  mixture copulas*][Lu2024Kendall], introduction
* [C. Blier-Wong, *Stochastic representation of Sarmanov copulas*][BlierWong2026Sarmanov], §1, §2.3
* [Embrechts, McNeil and Straumann (2002)][EmbrechtsMcNeilStraumann2002], §4.1, §5 (Example 5), §6.1

## Tags

Kendall's tau, rank correlation, concordance, copula, Farlie–Gumbel–Morgenstern,
dependence modelling, MSC 62H05, MSC 91G70, JEL C02
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

/-! ### The distribution function of a measure on the plane, as a function -/

/-- The distribution function of a measure on `Fin 2 → ℝ`, read as a function of the point, is
Borel measurable. -/
lemma measurable_measureReal_Iic {μ : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure μ] :
    Measurable fun u => μ.real (Iic u) := by
  classical
  have hcoord (i : Fin 2) :
      MeasurableSet {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) | p.2 i ≤ p.1 i} := by
    exact measurableSet_le ((measurable_pi_apply i).comp measurable_snd)
      ((measurable_pi_apply i).comp measurable_fst)
  have hset : MeasurableSet {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) | p.2 ≤ p.1} := by
    have heq : {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) | p.2 ≤ p.1}
        = {p | p.2 0 ≤ p.1 0} ∩ {p | p.2 1 ≤ p.1 1} := by
      ext p
      simp [Pi.le_def, Fin.forall_fin_two]
    rw [heq]
    exact (hcoord 0).inter (hcoord 1)
  have hjoint : Measurable fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      (Iic p.1).indicator (fun _ => (1 : ℝ≥0∞)) p.2 := by
    have heq : (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        (Iic p.1).indicator (fun _ => (1 : ℝ≥0∞)) p.2)
        = {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) | p.2 ≤ p.1}.indicator fun _ => (1 : ℝ≥0∞) := by
      funext p
      by_cases h : p.2 ≤ p.1
      · simp [h, Set.indicator_of_mem, Set.mem_Iic]
      · simp [h, Set.indicator_of_notMem, Set.mem_Iic]
    rw [heq]
    exact measurable_const.indicator hset
  have hint : Measurable fun u => ∫⁻ w, (Iic u).indicator (fun _ => (1 : ℝ≥0∞)) w ∂μ :=
    hjoint.lintegral_prod_right
  have hint' : Measurable fun u => μ (Iic u) := by
    have hrew : (fun u => μ (Iic u))
        = fun u => ∫⁻ w, (Iic u).indicator (fun _ => (1 : ℝ≥0∞)) w ∂μ := by
      funext u
      rw [MeasureTheory.lintegral_indicator measurableSet_Iic, MeasureTheory.setLIntegral_one]
    rw [hrew]
    exact hint
  rw [show (fun u => μ.real (Iic u)) = ENNReal.toReal ∘ fun u => μ (Iic u) from rfl]
  exact ENNReal.measurable_toReal.comp hint'

/-! ### Kendall's tau and its range -/

/-- **Kendall's tau** of a bivariate copula: `4 ∫ C(u) dC(u) − 1`, where `C(u)` is the copula's
own distribution function. For a random pair with continuous margins this is the copula form of
Kendall's tau (Nelsen, §5.1), which depends only on the copula, not on the margins. The
definition is total on every measure: for an argument that is not a probability measure the
value is junk (a scaling leaves the integral's shape but rescales the value), and only the
copula instances below carry the reading. -/
noncomputable def kendallTau (C : Measure (Fin 2 → ℝ)) : ℝ :=
  4 * ∫ v, C.real (Iic v) ∂C - 1

/-- Kendall's tau of a copula is at most `1`: the distribution function is bounded by
`min(u₀, u₁)`, whose average against a copula is at most `1/2` because `min ≤ (u₀ + u₁)/2` and
both margins are uniform on `(0, 1)`. -/
theorem IsCopula.kendallTau_le_one {C : Measure (Fin 2 → ℝ)} (hC : IsCopula C) :
    kendallTau C ≤ 1 := by
  have hprob := hC.isProbabilityMeasure
  have hmean (i : Fin 2) : ∫ v, v i ∂C = 1 / 2 := by
    rw [show (fun v : Fin 2 → ℝ ↦ v i) = id ∘ fun v ↦ v i from rfl,
      (hC.hasLaw_eval i).integral_comp aestronglyMeasurable_id, integral_uniformIoo]
    simp [integral_id]
  have hint : ∫ v, C.real (Iic v) ∂C ≤ 1 / 2 := by
    have hle : (fun v : Fin 2 → ℝ => C.real (Iic v)) ≤ᵐ[C]
        fun v => 2⁻¹ * (v 0 + v 1) := by
      filter_upwards [hC.ae_mem_Ioo] with v hv
      have hmin := le_min (hC.measureReal_Iic_le v 0 ⟨(hv 0).1.le, (hv 0).2.le⟩)
        (hC.measureReal_Iic_le v 1 ⟨(hv 1).1.le, (hv 1).2.le⟩)
      rcases le_total (v 0) (v 1) with h | h
      · rw [min_eq_left h] at hmin
        linarith
      · rw [min_eq_right h] at hmin
        linarith
    have hintg : Integrable (fun v => 2⁻¹ * (v 0 + v 1)) C :=
      ((hC.memLp_eval 0).integrable one_le_two).add
        ((hC.memLp_eval 1).integrable one_le_two) |>.const_mul 2⁻¹
    have hintIic : Integrable (fun v => C.real (Iic v)) C :=
      Integrable.of_bound (measurable_measureReal_Iic).aestronglyMeasurable 1
        (by
          filter_upwards with v
          have h1 : 0 ≤ C.real (Iic v) := measureReal_nonneg
          have h2 : C.real (Iic v) ≤ 1 := measureReal_le_one
          rw [Real.norm_eq_abs]
          exact abs_le.2 ⟨by linarith, h2⟩)
    refine le_trans (integral_mono_ae hintIic hintg hle) ?_
    rw [integral_const_mul, integral_add ((hC.memLp_eval 0).integrable one_le_two)
      ((hC.memLp_eval 1).integrable one_le_two), hmean 0, hmean 1]
    norm_num
  rw [kendallTau]
  linarith

/-- Kendall's tau of a measure on the square is at least `−1`: the distribution function is
nonnegative. -/
theorem neg_one_le_kendallTau {C : Measure (Fin 2 → ℝ)} :
    -1 ≤ kendallTau C := by
  rw [kendallTau]
  have h : 0 ≤ ∫ v, C.real (Iic v) ∂C :=
    integral_nonneg fun v ↦ measureReal_nonneg
  linarith

/-! ### The three fundamental copulas -/

/-- **Kendall's tau of the comonotonicity copula is `1`**: on the diagonal the copula's own
distribution function is `t`, whose average against the diagonal law is `1/2`. -/
theorem kendallTau_comonotoneCopula :
    kendallTau (comonotoneCopula (Fin 2)) = 1 := by
  have hint : ∫ v, (comonotoneCopula (Fin 2)).real (Iic v)
      ∂(comonotoneCopula (Fin 2)) = 1 / 2 := by
    have hmap : (comonotoneCopula (Fin 2))
        = (volume.restrict (Ioo (0 : ℝ) 1)).map fun (t : ℝ) (_ : Fin 2) => t := rfl
    have hae : (fun t : ℝ =>
        ((volume.restrict (Ioo (0 : ℝ) 1)).map fun (t : ℝ) (_ : Fin 2) => t).real
          (Iic (fun (_ : Fin 2) ↦ t))) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun t : ℝ => t := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
      rw [← comonotoneCopula, comonotoneCopula_real_Iic (fun _ ↦ t)
        fun i ↦ ⟨ht.1.le, ht.2.le⟩]
      simp
    rw [hmap, integral_map (f := fun v : Fin 2 → ℝ =>
        ((volume.restrict (Ioo (0 : ℝ) 1)).map fun (t : ℝ) (_ : Fin 2) => t).real (Iic v))
      (by fun_prop) measurable_measureReal_Iic.aestronglyMeasurable,
      integral_congr_ae hae]
    rw [integral_uniformIoo, integral_id]
    norm_num
  rw [kendallTau, hint]
  norm_num

/-- **Kendall's tau of the countermonotonicity copula is `−1`**: the copula's own distribution
function vanishes on the antidiagonal, where its law concentrates. -/
theorem kendallTau_countermonotoneCopula :
    kendallTau (countermonotoneCopula) = -1 := by
  have hint : ∫ v, countermonotoneCopula.real (Iic v)
      ∂countermonotoneCopula = 0 := by
    have hmap : countermonotoneCopula
        = (volume.restrict (Ioo (0 : ℝ) 1)).map fun t : ℝ ↦ ![t, 1 - t] := rfl
    have hae : (fun t : ℝ =>
        ((volume.restrict (Ioo (0 : ℝ) 1)).map fun t : ℝ ↦ ![t, 1 - t]).real
          (Iic ![t, 1 - t])) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun _ : ℝ => (0 : ℝ) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
      rw [← countermonotoneCopula, countermonotoneCopula_real_Iic ![t, 1 - t] fun i ↦ by
        fin_cases i <;> simp <;> constructor <;> linarith [ht.1, ht.2]]
      simp
    rw [hmap, integral_map (f := fun v : Fin 2 → ℝ =>
        ((volume.restrict (Ioo (0 : ℝ) 1)).map fun t : ℝ ↦ ![t, 1 - t]).real (Iic v))
      (by fun_prop) measurable_measureReal_Iic.aestronglyMeasurable,
      integral_congr_ae hae]
    simp
  rw [kendallTau, hint]
  norm_num

/-- **Kendall's tau of the independence copula is `0`**: `∫∫ uv = 1/4`. -/
theorem kendallTau_independenceCopula :
    kendallTau (independenceCopula (Fin 2)) = 0 := by
  have hprob := (isCopula_independenceCopula (ι := Fin 2)).isProbabilityMeasure
  have hint : ∫ v, (independenceCopula (Fin 2)).real (Iic v)
      ∂(independenceCopula (Fin 2)) = 1 / 4 := by
    have hIic : (fun v : Fin 2 → ℝ => (independenceCopula (Fin 2)).real (Iic v))
        =ᵐ[independenceCopula (Fin 2)] fun v => v 0 * v 1 := by
      filter_upwards [(isCopula_independenceCopula (ι := Fin 2)).ae_mem_Ioo] with v hv
      rw [independenceCopula_real_Iic v fun i ↦ ⟨(hv i).1.le, (hv i).2.le⟩]
      simp
    rw [integral_congr_ae hIic, integral_independenceCopula_two (fun x ↦ x) (fun x ↦ x),
      integral_uniformIoo, integral_id]
    norm_num
  rw [kendallTau, hint]
  norm_num

/-! ### The Farlie–Gumbel–Morgenstern family -/

/-- **Kendall's tau of the FGM copula is `2θ/9`**, so the family reaches tau only in
`[−2/9, 2/9]`. The integrand `C(u) c_θ(u)` with `C(u) = u₀u₁ + θu₀u₁(1−u₀)(1−u₁)` and
`c_θ = 1 + θ(1−2u₀)(1−2u₁)` expands into four products of one-coordinate factors, whose
integrals are `1/4`, `θ/36`, `θ/36` and `0`. -/
theorem kendallTau_fgmCopula {θ : ℝ} (hθ : |θ| ≤ 1) :
    kendallTau (fgmCopula θ) = 2 * θ / 9 := by
  have hprob := (isCopula_fgmCopula hθ).isProbabilityMeasure
  have hnn : ∀ᵐ v ∂(independenceCopula (Fin 2)), 0 ≤ fgmDensity θ v := by
    filter_upwards [(isCopula_independenceCopula (ι := Fin 2)).ae_mem_Ioo] with v hv
    exact fgmDensity_nonneg hθ hv
  have hpt : (fun v : Fin 2 → ℝ ↦ (ENNReal.ofReal (fgmDensity θ v)).toReal
        • (fgmCopula θ).real (Iic v))
      =ᵐ[independenceCopula (Fin 2)]
        (fun v : Fin 2 → ℝ ↦ v 0 * v 1)
        + (fun v : Fin 2 → ℝ ↦ θ * (v 0 * (1 - v 0) * (v 1 * (1 - v 1))))
        + (fun v : Fin 2 → ℝ ↦ θ * (v 0 * (1 - 2 * v 0) * (v 1 * (1 - 2 * v 1))))
        + (fun v : Fin 2 → ℝ ↦ θ ^ 2 *
        (v 0 * (1 - v 0) * (1 - 2 * v 0) * (v 1 * (1 - v 1) * (1 - 2 * v 1)))) := by
    filter_upwards [hnn, (isCopula_independenceCopula (ι := Fin 2)).ae_mem_Ioo] with v hv hv01
    simp only [Pi.add_apply]
    have hcd : (fgmCopula θ).real (Iic v)
        = v 0 * v 1 + θ * v 0 * v 1 * (1 - v 0) * (1 - v 1) := by
      rw [fgmCopula_real_Iic hθ v fun i ↦ ⟨(hv01 i).1.le, (hv01 i).2.le⟩]
    rw [ENNReal.toReal_ofReal hv, smul_eq_mul, hcd]
    simp only [fgmDensity]
    ring
  have hint1 : Integrable (fun v : Fin 2 → ℝ ↦ v 0 * v 1) (independenceCopula (Fin 2)) :=
    integrable_independenceCopula_two (by fun_prop) 1 fun v hv ↦ by
      rw [abs_mul, abs_of_pos (hv 0).1, abs_of_pos (hv 1).1]
      exact (mul_le_of_le_one_left (hv 1).1.le (hv 0).2.le).trans (hv 1).2.le
  have hint2 : Integrable (fun v : Fin 2 → ℝ ↦ θ * (v 0 * (1 - v 0) * (v 1 * (1 - v 1))))
      (independenceCopula (Fin 2)) :=
    (integrable_independenceCopula_two
      (h := fun v : Fin 2 → ℝ ↦ v 0 * (1 - v 0) * (v 1 * (1 - v 1))) (by fun_prop) 1
        fun v hv ↦ by
        have hb (i : Fin 2) : |v i * (1 - v i)| ≤ 1 := by
          rw [abs_mul, abs_of_pos (hv i).1, abs_of_nonneg (sub_nonneg.2 (hv i).2.le)]
          calc v i * (1 - v i) ≤ 1 - v i :=
              mul_le_of_le_one_left (sub_nonneg.2 (hv i).2.le) (hv i).2.le
            _ ≤ 1 := by linarith [(hv i).1]
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hb 0)).trans (hb 1)).const_mul θ
  have hint3 : Integrable (fun v : Fin 2 → ℝ ↦ θ * (v 0 * (1 - 2 * v 0) * (v 1 * (1 - 2 * v 1))))
      (independenceCopula (Fin 2)) :=
    (integrable_independenceCopula_two
      (h := fun v : Fin 2 → ℝ ↦ v 0 * (1 - 2 * v 0) * (v 1 * (1 - 2 * v 1))) (by fun_prop) 1
        fun v hv ↦ by
        have hb (i : Fin 2) : |v i * (1 - 2 * v i)| ≤ 1 := by
          rw [abs_mul, abs_of_pos (hv i).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hv i).2.le).trans
            (abs_le.2 ⟨by linarith [(hv i).2], by linarith [(hv i).1]⟩)
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hb 0)).trans (hb 1)).const_mul θ
  have hint4 : Integrable (fun v : Fin 2 → ℝ ↦ θ ^ 2 *
        (v 0 * (1 - v 0) * (1 - 2 * v 0) * (v 1 * (1 - v 1) * (1 - 2 * v 1))))
      (independenceCopula (Fin 2)) :=
    (integrable_independenceCopula_two
      (h := fun v : Fin 2 → ℝ ↦ v 0 * (1 - v 0) * (1 - 2 * v 0)
        * (v 1 * (1 - v 1) * (1 - 2 * v 1))) (by fun_prop) 1 fun v hv ↦ by
        have hb (i : Fin 2) : |v i * (1 - v i) * (1 - 2 * v i)| ≤ 1 := by
          rw [abs_mul, abs_mul, abs_of_pos (hv i).1, abs_of_nonneg (sub_nonneg.2 (hv i).2.le)]
          have h1 : v i * (1 - v i) ≤ 1 := by
            exact (mul_le_of_le_one_left (sub_nonneg.2 (hv i).2.le) (hv i).2.le).trans
              (by linarith [(hv i).1])
          have h2 : |1 - 2 * v i| ≤ 1 :=
            abs_le.2 ⟨by linarith [(hv i).2], by linarith [(hv i).1]⟩
          calc (v i * (1 - v i)) * |1 - 2 * v i| ≤ 1 * 1 := by gcongr
            _ = 1 := by norm_num
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hb 0)).trans (hb 1)).const_mul (θ ^ 2)
  have hx : ∫ x in (0 : ℝ)..1, x = 1 / 2 := by rw [integral_id]; norm_num
  have hx11 : ∫ x in (0 : ℝ)..1, x * (1 - x) = 1 / 6 := by
    rw [show (fun x : ℝ ↦ x * (1 - x)) = fun x ↦ x - x ^ 2 by ext x; ring,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).intervalIntegrable _ _), integral_id,
      integral_pow]
    norm_num
  have hx12 : ∫ x in (0 : ℝ)..1, x * (1 - 2 * x) = -1 / 6 := by
    rw [show (fun x : ℝ ↦ x * (1 - 2 * x)) = fun x ↦ x - 2 * x ^ 2 by ext x; ring,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x : ℝ ↦ 2 * x ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num
  have hx112 : ∫ x in (0 : ℝ)..1, x * (1 - x) * (1 - 2 * x) = 0 := by
    rw [show (fun x : ℝ ↦ x * (1 - x) * (1 - 2 * x)) = fun x ↦ x - 3 * x ^ 2 + 2 * x ^ 3 by
      ext x; ring,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x : ℝ ↦ x - 3 * x ^ 2).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x : ℝ ↦ 2 * x ^ 3).intervalIntegrable _ _),
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x : ℝ ↦ 3 * x ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow, integral_pow]
    norm_num
  have hint12 : Integrable (fun a : Fin 2 → ℝ ↦ a 0 * a 1
      + θ * (a 0 * (1 - a 0) * (a 1 * (1 - a 1)))) (independenceCopula (Fin 2)) :=
    hint1.add hint2
  have hint123 : Integrable (fun a : Fin 2 → ℝ ↦ a 0 * a 1
      + θ * (a 0 * (1 - a 0) * (a 1 * (1 - a 1)))
      + θ * (a 0 * (1 - 2 * a 0) * (a 1 * (1 - 2 * a 1))))
      (independenceCopula (Fin 2)) :=
    (hint1.add hint2).add hint3
  have key : ∫ v, (fgmCopula θ).real (Iic v) ∂(fgmCopula θ)
      = ∫ v, (ENNReal.ofReal (fgmDensity θ v)).toReal • (fgmCopula θ).real (Iic v)
        ∂(independenceCopula (Fin 2)) := by
    rw [fgmCopula, integral_withDensity_eq_integral_toReal_smul
      (measurable_fgmDensity θ).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      ← fgmCopula]
  rw [kendallTau, key, integral_congr_ae hpt]
  simp only [Pi.add_apply]
  rw [integral_add hint123 hint4, integral_add hint12 hint3, integral_add hint1 hint2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_independenceCopula_two (fun x ↦ x) (fun x ↦ x),
    integral_independenceCopula_two (fun x ↦ x * (1 - x)) (fun x ↦ x * (1 - x)),
    integral_independenceCopula_two (fun x ↦ x * (1 - 2 * x)) (fun x ↦ x * (1 - 2 * x)),
    integral_independenceCopula_two (fun x ↦ x * (1 - x) * (1 - 2 * x))
      (fun x ↦ x * (1 - x) * (1 - 2 * x))]
  simp only [integral_uniformIoo, hx, hx11, hx12, hx112]
  ring

end MathFinLib
