/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.PricingLaw
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralProcessLocalMartingaleGeneral

/-!
# Testing uniqueness of a martingale law on densities

To show that every absolutely continuous martingale law agrees with the reference law `μ` on the
information at the horizon, it is enough to treat laws with a density in `Lᵖ`, provided the prices
have continuous adapted versions on the null augmentation. For a square-integrable density `D`,
the integral of a square-integrable variable under `D·μ` is its inner product with `D`.

## Main results

* `trim_eq_of_martingales_of_continuous_versions` removes a density restriction.
* `PricingMeasureL2Density.integral_eq_inner_density` and
  `PricingMeasureL2Density.integrable_of_density` compute under a square-integrable density.

## References

* [J. Jacod and M. Yor, *Étude des solutions extrémales et représentation intégrale des
  solutions pour certains problèmes de martingales*][JacodYor1977]

## Tags

pricing measure, density, martingale law, uniqueness, JEL G13, MSC 60G44
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal InnerProductSpace

namespace MathFinLib

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ Q : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure Q] {T : ℝ≥0}

open ItoLocalMartingale in
/-- **Transferring a uniqueness test across modifications.** Fix martingales `X`
and continuous versions on the null augmentation up to `T`. If every
martingale probability with a density in `Lp` agrees on `𝓕 T`, so does every
absolutely continuous martingale probability, with no bound on the density. -/
theorem trim_eq_of_martingales_of_continuous_versions
    {𝓕 : Filtration ℝ≥0 m} {J : Type*} {X Y : J → ℝ≥0 → Ω → ℝ}
    (hx : ∀ j, Martingale (X j) 𝓕 μ)
    (hy : ∀ j, StronglyAdapted (nullAugmentation 𝓕 μ) (Y j))
    (hc : ∀ j ω, ContinuousOn (fun t ↦ Y j t ω) (Icc 0 T))
    (he : ∀ j, ∀ t ≤ T, Y j t =ᵐ[μ] X j t) (p : ℝ≥0∞)
    (hu : ∀ R : Measure Ω, IsProbabilityMeasure R → ∀ D : Lp ℝ p μ, (∀ᵐ ω ∂μ, 0 ≤ D ω) →
      R = μ.withDensity (fun ω ↦ ENNReal.ofReal (D ω)) →
      (∀ j, Martingale (fun t ↦ X j (min t T)) 𝓕 R) → R.trim (𝓕.le T) = μ.trim (𝓕.le T))
    (hQ : Q ≪ μ) (hm : ∀ j, Martingale (fun t ↦ X j (min t T)) 𝓕 Q) :
    Q.trim (𝓕.le T) = μ.trim (𝓕.le T) := by
  let M : Market J Ω :=
    ⟨μ, nullAugmentation 𝓕 μ, Y, fun _ _ ↦ 1, fun _ _ ↦ one_pos,
      hy, stronglyAdapted_const _ 1⟩
  have hd (i : J) (t) (ω) : M.deflated i t ω = Y i t ω := div_one _
  have hmc (i : J) (ω) : ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T) := by
    simp only [hd]
    exact hc i ω
  have hev (i : J) (t) : M.deflated i (min t T) =ᵐ[μ] X i (min t T) :=
    (he i _ (min_le_right t T)).mono fun ω hω ↦ (hd i _ ω).trans hω
  have liftLaw {R : Measure Ω} [IsProbabilityMeasure R] (hr : R ≪ μ)
      (h : ∀ j, Martingale (fun t ↦ X j (min t T)) 𝓕 R) (i : J) :
      Martingale (fun t ↦ M.deflated i (min t T)) M.𝓕 R :=
    (martingale_nullAugmentation_of_ac hr (h i)).congr_ae
      (fun t ↦ (M.stronglyAdapted_deflated i _).mono (M.𝓕.mono (min_le_left _ _)))
      (fun t ↦ hr.ae_eq (hev i t).symm)
  have hxT (i) := martingale_min_of_martingale (hx i) T
  have hμ : IsEquivProbMeasure M.P μ := ⟨inferInstance, .rfl, .rfl⟩
  have hM : M.IsPricingMeasure T μ := .of_isEquivProbMeasure hμ (liftLaw .rfl hxT)
  have : IsProbabilityMeasure M.P := inferInstanceAs (IsProbabilityMeasure μ)
  refine Market.trim_eq_of_unique_localPricingLaw hmc ?_ hQ .rfl
    (liftLaw hQ hm) hM.martingale
  refine hM.existsUnique_localPricingLaw_of_withDensity hmc hμ p ?_
  intro R hR D hD hRD
  have := hR.isProb
  have hr : R ≪ μ := by rw [hRD]; exact withDensity_absolutelyContinuous _ _
  have hle : 𝓕 ≤ M.𝓕 := le_sup_left
  apply hu R hR.isProb D hD hRD
  intro i
  exact martingale_smaller_filtration hle ((hR.martingale i).congr_ae
    (fun t ↦ ((hxT i).stronglyAdapted t).mono (hle t)) (fun t ↦ hr.ae_eq (hev i t)))
    (hxT i).stronglyAdapted

namespace PricingMeasureL2Density

omit [IsProbabilityMeasure μ] in
/-- **Change of measure, as an inner product.** With `Q = D·μ` and `D ≥ 0` square-integrable,
the `Q`-integral of a square-integrable `X` is `⟪D, X⟫`. Both the integrability and the bound
that make the gains functional continuous come from this one identity.

`D` needs no measurability hypothesis: an `Lp` element carries a strongly measurable
representative (`Lp.stronglyMeasurable`). -/
theorem integral_eq_inner_density {D : Lp ℝ 2 μ} (hD : ∀ᵐ ω ∂μ, 0 ≤ (D : Ω → ℝ) ω)
    {Q : Measure Ω}
    (hQ : Q = μ.withDensity fun ω ↦ ENNReal.ofReal ((D : Ω → ℝ) ω)) (X : Lp ℝ 2 μ) :
    ∫ ω, (X : Ω → ℝ) ω ∂Q = ⟪D, X⟫_ℝ := by
  rw [hQ, integral_withDensity_eq_integral_toReal_smul
    (Lp.stronglyMeasurable D).measurable.ennreal_ofReal
    (Eventually.of_forall fun ω ↦ ENNReal.ofReal_lt_top), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hD] with ω hω
  simp only [smul_eq_mul, ENNReal.toReal_ofReal hω, RCLike.inner_apply, conj_trivial]
  ring

omit [IsProbabilityMeasure μ] in
/-- `Q`-integrability of a square-integrable variable, from the same identity. -/
theorem integrable_of_density {D : Lp ℝ 2 μ} (hD : ∀ᵐ ω ∂μ, 0 ≤ (D : Ω → ℝ) ω)
    {Q : Measure Ω}
    (hQ : Q = μ.withDensity fun ω ↦ ENNReal.ofReal ((D : Ω → ℝ) ω)) (X : Lp ℝ 2 μ) :
    Integrable (⇑X) Q := by
  rw [hQ, integrable_withDensity_iff_integrable_smul'
    (Lp.stronglyMeasurable D).measurable.ennreal_ofReal
    (Eventually.of_forall fun ω ↦ ENNReal.ofReal_lt_top)]
  refine Integrable.congr (L2.integrable_inner D X) ?_
  filter_upwards [hD] with ω hω
  simp only [smul_eq_mul, ENNReal.toReal_ofReal hω, RCLike.inner_apply, conj_trivial]
  ring

end PricingMeasureL2Density

end MathFinLib
