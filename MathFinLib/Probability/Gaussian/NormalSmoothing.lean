/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Gaussian.GaussianCDFDeriv
public import MathFinLib.Probability.Gaussian.GaussianMoments
public import MathFinLib.Probability.Gaussian.NormalQuantile
public import MathFinLib.Probability.Gaussian.StandardNormal

/-!
# Smoothing of the normal distribution function over a Gaussian

For `X ∼ N(m, v)` the mean of `Φ(μ + s·X)` is `Φ((μ + s·m)/√(1 + s²v))`. The left side is the
probability that `Z ≤ μ + s·X` for a standard normal `Z` independent of `X`, and `Z − s·X` is
normal. Dividend recursions use it for the smoothed delta
(`Models/BlackScholes/SpotStrikeProxy.lean`), and the one-factor credit model for the mean of the
conditional default probability (`Risk/Credit/OneFactorCopula.lean`).

## Main results

* `gaussianReal_Iic_eq_ofReal_Phi`: `N(c, T)((−∞, b]) = Φ((b − c)/√T)` for `T ≠ 0`.
* `integral_Phi_smul_add_gaussianReal`: `𝔼[Φ(μ + s·X)] = Φ((μ + s·m)/√(1 + s²v))` for
  `X ∼ N(m, v)`.

## Tags

standard normal CDF, Gaussian convolution, Gaussian smoothing, probit mean, MSC 60E05, MSC 91G20
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The left-tail mass of a real Gaussian as `Φ` of the standardized endpoint: for a nonzero
variance `T`, `N(c, T)((-∞, b]) = Φ((b - c)/√T)`. -/
lemma gaussianReal_Iic_eq_ofReal_Phi {T : ℝ≥0} (hT : T ≠ 0) (c b : ℝ) :
    gaussianReal c T (Set.Iic b) = ENNReal.ofReal (Phi ((b - c) / Real.sqrt T)) := by
  have hcompl : (Set.Ioi b)ᶜ = Set.Iic b := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_Ioi, Set.mem_Iic, not_lt]
  have hA : gaussianReal c T (Set.Iic b) = 1 - gaussianReal c T (Set.Ioi b) := by
    rw [← hcompl, prob_compl_eq_one_sub measurableSet_Ioi]
  have hB : gaussianReal c T (Set.Ioi b) = ENNReal.ofReal (Phi ((c - b) / Real.sqrt T)) :=
    gaussianReal_Ioi_eq_ofReal_Phi hT c b
  have hflip : 1 - ENNReal.ofReal (Phi ((c - b) / Real.sqrt T))
      = ENNReal.ofReal (Phi ((b - c) / Real.sqrt T)) := by
    have hneg : -((c - b) / Real.sqrt T) = (b - c) / Real.sqrt T := by ring
    have hof : ENNReal.ofReal (1 - Phi ((c - b) / Real.sqrt T))
        = 1 - ENNReal.ofReal (Phi ((c - b) / Real.sqrt T)) := by
      rw [ENNReal.ofReal_sub 1 (Phi_nonneg _), ENNReal.ofReal_one]
    rw [← hof, ← Phi_neg ((c - b) / Real.sqrt T), hneg]
  rw [hA, hB, hflip]

/-- **Smoothing of the normal distribution function over a Gaussian**: for `X ∼ N(m, v)`,
`𝔼[Φ(μ + s·X)] = Φ((μ + s·m)/√(1 + s²v))`. It is the probability that
`Z ≤ μ + s·X` for a standard normal `Z` independent of `X`. -/
theorem integral_Phi_smul_add_gaussianReal (μ s m : ℝ) (v : ℝ≥0) :
    ∫ x, Phi (μ + s * x) ∂(gaussianReal m v)
      = Phi ((μ + s * m) / Real.sqrt (1 + s ^ 2 * v)) := by
  set Tw : ℝ≥0 := ⟨1 + s ^ 2 * (v : ℝ), by positivity⟩ with hTwdef
  set ν : Measure ℝ := gaussianReal m v
  have hY : HasLaw (fun ω : ℝ × ℝ ↦ ω.2) (gaussianReal 0 1) (ν.prod (gaussianReal 0 1)) :=
    measurePreserving_snd.hasLaw
  have hX : HasLaw (fun ω : ℝ × ℝ ↦ ω.1) ν (ν.prod (gaussianReal 0 1)) :=
    measurePreserving_fst.hasLaw
  have hlin := (indepFun_prod (μ := ν) (ν := gaussianReal 0 1)
      (X := fun z : ℝ ↦ -s * z) (Y := fun z : ℝ ↦ z)
      (by fun_prop : Measurable fun z : ℝ ↦ -s * z) measurable_id).hasLaw_fun_add
      (gaussianReal_const_mul hX (-s)) hY
  rw [gaussianReal_conv_gaussianReal] at hlin
  have hlaw : gaussianReal (-s * m + 0) (NNReal.mk ((-s) ^ 2) (sq_nonneg (-s)) * v + 1)
      = gaussianReal (-s * m) Tw := by
    rw [add_zero, hTwdef]
    exact congrArg _ (NNReal.eq
      (by ring : ((-s) ^ 2 * (v : ℝ)) + 1 = 1 + s ^ 2 * (v : ℝ)))
  rw [hlaw] at hlin
  have hset : {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1}
      = (fun ω : ℝ × ℝ ↦ -s * ω.1 + ω.2) ⁻¹' (Set.Iic μ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, neg_mul, Set.mem_preimage, Set.mem_Iic,
      neg_add_le_iff_le_add]
    constructor <;> intro h <;> linarith
  have hlawmeas : (ν.prod (gaussianReal 0 1))
        ((fun ω : ℝ × ℝ ↦ -s * ω.1 + ω.2) ⁻¹' (Set.Iic μ))
      = gaussianReal (-s * m) Tw (Set.Iic μ) :=
    hlin.measure_eq measurableSet_Iic
  have hslice : ∀ a : ℝ, (gaussianReal 0 1) (Prod.mk a ⁻¹' {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1})
      = ENNReal.ofReal (Phi (μ + s * a)) := by
    intro a
    have hs : Prod.mk a ⁻¹' {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1} = Set.Iic (μ + s * a) := by
      ext y
      simp
    rw [hs, gaussianReal_Iic_eq_ofReal_Phi one_ne_zero 0 (μ + s * a)]
    simp
  have hmeasH : MeasurableSet {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1} := by
    have hfun : {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1}
        = (fun ω : ℝ × ℝ ↦ ω.2 + -s * ω.1) ⁻¹' (Set.Iic μ) := by
      ext ω
      simp
    rw [hfun]
    exact measurableSet_preimage (by fun_prop) measurableSet_Iic
  have hTcoe : ((Tw : ℝ)) = 1 + s ^ 2 * (v : ℝ) := by rw [hTwdef]; rfl
  have hTwne : Tw ≠ 0 := by
    intro h
    have hcoe : ((Tw : ℝ)) = ((0 : ℝ≥0) : ℝ) := by rw [h]
    rw [NNReal.coe_zero, hTcoe] at hcoe
    exact absurd hcoe (by linarith [mul_nonneg (sq_nonneg s) (NNReal.coe_nonneg v)])
  have hpoint : ∀ x : ℝ,
      ((gaussianReal 0 1) (Prod.mk x ⁻¹' {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1})).toReal
        = Phi (μ + s * x) := by
    intro x
    rw [hslice, ENNReal.toReal_ofReal (Phi_nonneg _)]
  have hmeasF : AEMeasurable
      (fun x : ℝ ↦ (gaussianReal 0 1) (Prod.mk x ⁻¹' {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1})) ν := by
    have hfeq : (fun x : ℝ ↦ (gaussianReal 0 1) (Prod.mk x ⁻¹' {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1}))
        = fun x : ℝ ↦ ENNReal.ofReal (Phi (μ + s * x)) := funext hslice
    rw [hfeq]
    exact (((continuous_Phi.measurable.comp
      (by fun_prop : Measurable fun x : ℝ ↦ μ + s * x))).ennreal_ofReal).aemeasurable
  have htopF : ∀ᵐ x ∂ν,
      (fun x : ℝ ↦ (gaussianReal 0 1) (Prod.mk x ⁻¹' {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1})) x < ∞ := by
    filter_upwards with x
    rw [hslice]
    exact ENNReal.ofReal_lt_top
  calc ∫ x, Phi (μ + s * x) ∂ν
      = ∫ x, ((gaussianReal 0 1) (Prod.mk x ⁻¹' {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1})).toReal ∂ν :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hpoint x).symm)
    _ = (∫⁻ x, (gaussianReal 0 1) (Prod.mk x ⁻¹' {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1}) ∂ν).toReal :=
        integral_toReal hmeasF htopF
    _ = ((ν.prod (gaussianReal 0 1)) {ω : ℝ × ℝ | ω.2 ≤ μ + s * ω.1}).toReal := by
        rw [Measure.prod_apply hmeasH]
    _ = Phi ((μ + s * m) / Real.sqrt (1 + s ^ 2 * v)) := by
        rw [hset, hlawmeas, gaussianReal_Iic_eq_ofReal_Phi hTwne (-s * m) μ,
          ENNReal.toReal_ofReal (Phi_nonneg _), hTcoe]
        congr 1
        ring

end MathFinLib
