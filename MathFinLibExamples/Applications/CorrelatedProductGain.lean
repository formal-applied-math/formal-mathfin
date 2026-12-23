/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# The drift of a product of two correlated prices

Two prices follow Bachelier dynamics with correlation `ρ`: `X = U + σ B⁰` and
`Y = V + τ (ρ B⁰ + √(1 - ρ²) B¹)`.  The starting prices `U`, `V` are random, known at time zero
and independent of the drivers, with no integrability assumed.  A contract pays the product
`X_T Y_T`.  How much must be deducted from the product so that what remains is a fair game?

The covariation of the two prices is `ρ σ τ` per unit of time.  Deducting it,
`X_t Y_t - ρ σ τ t - U V` is a local martingale up to the horizon.  Without the deduction,
`X_t Y_t - U V` is not one when `ρ σ τ ≠ 0`: the error is the drift `ρ σ τ t`, which is `t / 50`
for `ρ = 1/2` and `σ = τ = 1/5`.

The filtration is the one of the drivers, enlarged at time zero by `U`, `V` and the null sets.

## Main definitions

* `drivers`, `price`

## Main results

* `product_less_covariation`
* `product_not_localMartingale`
* `half_correlation_drift`

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.3.6

## Tags

correlation, covariation, local martingale, initial enlargement, MSC 60H05, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.Examples.CorrelatedProductGain

open MeasureTheory ProbabilityTheory Set
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonIto
  MathFinLib.FilteredIto.LocalIto MathFinLib.ItoLocalMartingale
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {U V : Ω → ℝ}

/-- The filtration of the drivers, with the two starting prices and the null sets known at time
zero. -/
noncomputable def drivers (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (hU : Measurable U)
    (hV : Measurable V) :
    Filtration ℝ≥0 mΩ :=
  nullAugmentation
    (ℱ ⊔ Filtration.const ℝ≥0 (MeasurableSpace.comap (fun ω ↦ (U ω, V ω)) inferInstance)
      (hU.prodMk hV).comap_le) μ

/-- The loadings of the two prices on the two drivers. -/
noncomputable def loading (σ τ ρ : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![σ, 0], ![τ * ρ, τ * Real.sqrt (1 - ρ ^ 2)]]

/-- The two prices: price `0` starts at `U`, price `1` at `V`. -/
noncomputable def price {𝒢 : Filtration ℝ≥0 mΩ} (hB : IsBrownianFamily B 𝒢 μ) (T : ℝ≥0)
    (U V : Ω → ℝ) (σ τ ρ : ℝ) : Fin 2 → ℝ≥0 → Ω → ℝ :=
  localState hB ![U, V] (fun _ _ _ ↦ 0) (T := T) (b := fun i j _ _ ↦ loading σ τ ρ i j)
    (fun _ _ ↦ PathwiseSquareIntegrable.ofContinuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ continuous_const))

/-- **The product less its covariation is a local martingale** up to the horizon. -/
theorem product_less_covariation (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hU : Measurable U) (hV : Measurable V)
    (hUV : Indep (MeasurableSpace.comap (fun ω ↦ (U ω, V ω)) inferInstance) (⨆ t, ℱ t) μ)
    (σ τ : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    ∃ hG : IsBrownianFamily B (drivers ℱ μ hU hV) μ, ∃ M : ℝ≥0 → Ω → ℝ,
      (∀ ω, Continuous fun t ↦ M t ω) ∧ StronglyAdapted (drivers ℱ μ hU hV) M ∧
      IsLocalMartingale M (drivers ℱ μ hU hV) μ ∧
      ∀ᵐ ω ∂μ, ∀ t, M t ω
        = price hG T U V σ τ ρ 0 (min t T) ω * price hG T U V σ τ ρ 1 (min t T) ω
          - ρ * σ * τ * (min t T : ℝ≥0) - U ω * V ω := by
  have hG : IsBrownianFamily B (drivers ℱ μ hU hV) μ :=
    (hB.sup_const (hU.prodMk hV).comap_le hUV).nullAugmentation
  refine ⟨hG, ?_⟩
  have h0 : nullsAlg mΩ μ ≤ drivers ℱ μ hU hV 0 := le_sup_right
  have hm : MeasurableSpace.comap (fun ω ↦ (U ω, V ω)) inferInstance ≤ drivers ℱ μ hU hV 0 :=
    le_sup_of_le_left le_sup_right
  have hUV' : Measurable[drivers ℱ μ hU hV 0] fun ω ↦ (U ω, V ω) :=
    (comap_measurable (fun ω ↦ (U ω, V ω))).mono hm le_rfl
  have hy : ∀ i, Measurable[drivers ℱ μ hU hV 0] (![U, V] i) :=
    Fin.forall_fin_two.mpr ⟨measurable_fst.comp hUV', measurable_snd.comp hUV'⟩
  let c : ℝ := ρ * σ * τ
  let u (p : ℝ × (Fin 2 → ℝ)) : ℝ := p.2 0 * p.2 1 - c * p.1
  let u_x : Fin 2 → ℝ × (Fin 2 → ℝ) → ℝ := ![fun p ↦ p.2 1, fun p ↦ p.2 0]
  let u_xx : Fin 2 → Fin 2 → ℝ × (Fin 2 → ℝ) → ℝ :=
    ![![fun _ ↦ 0, fun _ ↦ 1], ![fun _ ↦ 1, fun _ ↦ 0]]
  have hu_t (p : ℝ × (Fin 2 → ℝ)) : HasLineDerivAt ℝ u (-c) p (1, 0) := by
    have h := (((hasDerivAt_id' (0 : ℝ)).const_add p.1).const_mul c).const_sub (p.2 0 * p.2 1)
    simpa [HasLineDerivAt, u] using h
  have hu_x : ∀ i p, HasLineDerivAt ℝ u (u_x i p) p (0, Pi.single i 1) := by
    refine Fin.forall_fin_two.mpr ⟨fun p ↦ ?_, fun p ↦ ?_⟩
    · have h := (((hasDerivAt_id' (0 : ℝ)).const_add (p.2 0)).mul_const (p.2 1)).sub_const
        (c * p.1)
      simpa [HasLineDerivAt, u, u_x] using h
    · have h := (((hasDerivAt_id' (0 : ℝ)).const_add (p.2 1)).const_mul (p.2 0)).sub_const
        (c * p.1)
      simpa [HasLineDerivAt, u, u_x] using h
  have hu_xx : ∀ i k p, HasLineDerivAt ℝ (u_x i) (u_xx i k p) p (0, Pi.single k 1) := by
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun p ↦ ?_, fun p ↦ ?_⟩,
      Fin.forall_fin_two.mpr ⟨fun p ↦ ?_, fun p ↦ ?_⟩⟩
    · simpa [HasLineDerivAt, u_x, u_xx] using hasDerivAt_const (0 : ℝ) (p.2 1)
    · simpa [HasLineDerivAt, u_x, u_xx] using (hasDerivAt_id' (0 : ℝ)).const_add (p.2 1)
    · simpa [HasLineDerivAt, u_x, u_xx] using (hasDerivAt_id' (0 : ℝ)).const_add (p.2 0)
    · simpa [HasLineDerivAt, u_x, u_xx] using hasDerivAt_const (0 : ℝ) (p.2 0)
  have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one ρ).mpr hρ))
  obtain ⟨M, hMc, hMa, hM, hMeq⟩ := exists_isLocalMartingale_discounted_of_pde (T := T) h0 hG hBc
    hy (a := fun _ _ _ ↦ 0) (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ continuous_const)
    (b := fun i j _ _ ↦ loading σ τ ρ i j) (fun _ _ _ ↦ stronglyMeasurable_const)
    (fun _ _ _ ↦ continuous_const) (u := u) (u_t := fun _ ↦ -c) (u_x := u_x) (u_xx := u_xx)
    hu_t hu_x hu_xx (by fun_prop) continuous_const
    (Fin.forall_fin_two.mpr ⟨(continuous_apply 1).comp continuous_snd,
      (continuous_apply 0).comp continuous_snd⟩)
    (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨continuous_const, continuous_const⟩,
      Fin.forall_fin_two.mpr ⟨continuous_const, continuous_const⟩⟩) 0
    (ae_of_all _ fun ω s _ ↦ by
      simp only [Fin.sum_univ_two, u_xx, loading, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add, c]
      ring)
  refine ⟨M, hMc, hMa, hM, ?_⟩
  filter_upwards [hMeq] with ω h t
  rw [h t]
  simp [u, c, price]

/-- **Ignoring the correlation is an error**: when `ρ σ τ ≠ 0` and the horizon is positive, the
product less its initial value has no local martingale version. -/
theorem product_not_localMartingale (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hU : Measurable U) (hV : Measurable V)
    (hUV : Indep (MeasurableSpace.comap (fun ω ↦ (U ω, V ω)) inferInstance) (⨆ t, ℱ t) μ)
    {σ τ ρ : ℝ} (hρ : |ρ| ≤ 1) (hc : ρ * σ * τ ≠ 0) (hT : 0 < T) :
    ∃ hG : IsBrownianFamily B (drivers ℱ μ hU hV) μ, ¬ ∃ N : ℝ≥0 → Ω → ℝ,
      (∀ ω, Continuous fun t ↦ N t ω) ∧ StronglyAdapted (drivers ℱ μ hU hV) N ∧
      IsLocalMartingale N (drivers ℱ μ hU hV) μ ∧
      ∀ᵐ ω ∂μ, ∀ t, N t ω
        = price hG T U V σ τ ρ 0 (min t T) ω * price hG T U V σ τ ρ 1 (min t T) ω
          - U ω * V ω := by
  obtain ⟨hG, M, hMc, hMa, hM, hMeq⟩ := product_less_covariation (T := T) hB hBc hU hV hUV σ τ hρ
  refine ⟨hG, fun ⟨N, hNc, hNa, hN, hNeq⟩ ↦ hc ?_⟩
  have hD : ∀ᵐ ω ∂μ, ∀ t, N t ω - M t ω = ρ * σ * τ * (min t T : ℝ≥0) := by
    filter_upwards [hNeq, hMeq] with ω h1 h2 t
    rw [h1 t, h2 t]
    ring
  have hDa : StronglyAdapted (drivers ℱ μ hU hV) fun t ω ↦ N t ω - M t ω :=
    fun t ↦ (hNa t).sub (hMa t)
  have hmart : Martingale (fun t ω ↦ N t ω - M t ω) (drivers ℱ μ hU hV) μ := by
    refine Locally.martingale_of_dominated (Locally.mono (fun _ h ↦ h.1)
      (isLocalMartingale_sub hN hM)) hDa fun t ↦
        ⟨fun _ ↦ |ρ * σ * τ| * T, integrable_const _, hD.mono fun ω h s _ ↦ ?_⟩
    rw [h s, Real.norm_eq_abs, abs_mul, NNReal.abs_eq]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (min_le_right s T)) (abs_nonneg _)
  have hmean := hmart.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hmean
  rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (hD.mono fun ω h ↦ show N 0 ω - M 0 ω = 0 by
      rw [h 0, min_eq_left zero_le, NNReal.coe_zero, mul_zero]),
    integral_congr_ae (g := fun _ ↦ ρ * σ * τ * (T : ℝ)) (hD.mono fun ω h ↦
      show N T ω - M T ω = ρ * σ * τ * (T : ℝ) by rw [h T, min_self])]
    at hmean
  simp only [integral_zero, integral_const, probReal_univ, one_smul] at hmean
  exact (mul_eq_zero.mp hmean.symm).resolve_right (by exact_mod_cast hT.ne')

/-- With correlation one half and both volatilities one fifth the neglected drift is `t / 50`. -/
theorem half_correlation_drift (t : ℝ) : (1 / 2 : ℝ) * (1 / 5) * (1 / 5) * t = t / 50 := by
  ring

end MathFinLib.Examples.CorrelatedProductGain
