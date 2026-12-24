/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.SDE.BackwardComparison
public import MathFinLib.Probability.Martingales.BMOMartingale

/-!
# Estimates for bounded Itô processes with a drift of quadratic growth

Let `Y` be a bounded process with `dY_t = -F_t dt + ∑ⱼ Zʲ_t dBʲ_t` on `[0, T]`, where the drift may
grow with the square of the noise, `|F| ≤ K (1 + |Z|²)`. The bounded solutions of backward equations
with a quadratic driver are of this kind, and the usual `L²` estimates do not apply to them. This
module proves the estimates that take their place. They hold for every filtration that contains the
null sets, and no representation of martingales is used.

**Bounded mean oscillation.** The energy still to come has a bounded conditional mean,
`E[∫_t^T |Z_s|² ds | ℱ_t] ≤ C(K, sup |Y|, T)`. This is Itô's formula for `exp (l Y)`, with `l` so
large that its second-order term absorbs the drift.

**The sup bound.** If `F ≤ K (1 + Y + (1 + |Z|) |Z|)` where `Y > 0`, and `Y_T ≤ M`, then
`Y ≤ e^{(2K + K²/2) T} (M + 1 + K T)`. The bound does not depend on the bound of `Y` that is known
beforehand.

**The main estimate.** Let `D` be a second bounded process, with drift `-G` and noise `ζ`, and
suppose that `G ≤ K (D + (1 + |Z| + |ζ|) |ζ|) + φ` where `D > 0`. If `D_T ≤ η`, then
`D ≤ C (η + m)`, where `m` bounds the conditional means of `∫ φ`, and `C` depends only on `K`, `T`
and the bounds of `Y` and `D`. For the difference of two solutions this is comparison (`φ = 0`,
`η = 0`) and stability at once.

The usual proof removes the term `|Z| |ζ|` by a change of measure. Here Itô's formula is applied to
`(D⁺)ᵖ w(Y)` with `w(y) = exp (exp (k (y + R)) / k)`. The second derivative of `w` produces
`(D⁺)ᵖ |Z|²`, and the power `p` is chosen so large that this and `p (p - 1) (D⁺)^{p - 2} |ζ|²`
together absorb the mixed terms. The measure is not changed, and no exponential of an integral has
to be shown to be a martingale.

## Main definitions

* `CondIntegralLE ℱ μ T u K`: `E[∫_t^T u⁺_s ds | ℱ_t] ≤ K` for all `t ≤ T`.
* `IsBoundedItoProcess hB T Y F Z R`: `dY = -F dt + ∑ⱼ Zʲ dBʲ` on `[0, T]` with `|Y| ≤ R`.
* `quadraticConst`, `quadraticBMO`, `quadraticEnergy`: the constants of the estimates.

## Main results

* `CondIntegralLE.lintegral_sq_le`: the energy inequality of order two for a time integral.
* `HasItoDifferential.setLIntegral_add_le`: Itô's formula in the mean, over an event known at `t`.
* `HasItoDifferential.ae_forall_le_of_drift`: a Gronwall bound for a nonnegative bounded process.
* `IsBoundedItoProcess.condIntegralLE_sq`: the noise has bounded mean oscillation.
* `IsBoundedItoProcess.le_of_drift_le`: the sup bound.
* `IsBoundedItoProcess.le_of_quadratic`, `IsBoundedItoProcess.abs_le_of_quadratic`: the main
  estimate, on one side and on both sides, with a bound for the noise.

## References

* [M. Kobylanski, *Backward stochastic differential equations and partial differential equations
  with quadratic growth*][Kobylanski2000]
* [N. Kazamaki, *Continuous Exponential Martingales and BMO*][Kazamaki1994]

## Tags

backward stochastic differential equation, quadratic growth, a priori estimate, BMO martingale,
Itô's formula, MSC 60H10, MSC 60H05
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation)
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
open MathFinLib.FilteredIto.CommonPredictable (timeMeasureT trimMeasureT)
open scoped NNReal ENNReal

namespace MathFinLib

/-! ### Conditional means of integrals over time -/

/-- **`E[∫_t^T u⁺_s ds | 𝓕_t] ≤ K` for all `t ≤ T`**: `CondMeanLE` for the integral that is still to
come. For a process `Z` and `u = |Z|²` it says that `∫ Z dB` has bounded mean oscillation. -/
def CondIntegralLE {Ω : Type*} {mΩ : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (T : ℝ≥0) (u : ℝ≥0 → Ω → ℝ) (K : ℝ) : Prop :=
  CondMeanLE 𝓕 P T (fun t ω ↦ ∫⁻ s in Ioc t T, ENNReal.ofReal (u s ω) ∂timeMeasure)
    (ENNReal.ofReal K)

namespace CondIntegralLE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
  {u v w : ℝ≥0 → Ω → ℝ} {K L a b c : ℝ}

/-- The bound for `w ≤ a u + b v + c`, from the bounds for `u` and `v`. -/
theorem of_le_add (hu : CondIntegralLE 𝓕 P T u K) (hv : CondIntegralLE 𝓕 P T v L)
    (hum : Measurable (Function.uncurry u)) (hK : 0 ≤ K) (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c)
    (h : ∀ᵐ ω ∂P, ∀ᵐ s ∂timeMeasureT T, w s ω ≤ a * u s ω + b * v s ω + c) :
    CondIntegralLE 𝓕 P T w (a * K + b * L + c * T) := by
  intro t ht F hF
  have hsub : Ioc t T ⊆ Ioc 0 T := Ioc_subset_Ioc_left zero_le
  have hum' : Measurable fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal a * ENNReal.ofReal (u p.1 p.2) :=
    hum.ennreal_ofReal.const_mul _
  have h1 : ∀ᵐ ω ∂P, ∫⁻ s in Ioc t T, ENNReal.ofReal (w s ω) ∂timeMeasure
      ≤ ENNReal.ofReal a * ∫⁻ s in Ioc t T, ENNReal.ofReal (u s ω) ∂timeMeasure
        + (ENNReal.ofReal b * ∫⁻ s in Ioc t T, ENNReal.ofReal (v s ω) ∂timeMeasure
          + ENNReal.ofReal (c * T)) := by
    filter_upwards [h] with ω h1
    have h3 : Measurable fun s ↦ ENNReal.ofReal a * ENNReal.ofReal (u s ω) :=
      hum'.comp measurable_prodMk_right
    calc ∫⁻ s in Ioc t T, ENNReal.ofReal (w s ω) ∂timeMeasure
      _ ≤ ∫⁻ s in Ioc t T, (ENNReal.ofReal a * ENNReal.ofReal (u s ω)
          + (ENNReal.ofReal b * ENNReal.ofReal (v s ω) + ENNReal.ofReal c)) ∂timeMeasure := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h1] with s hs
        rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb, ← add_assoc]
        exact (ENNReal.ofReal_le_ofReal hs).trans
          (ENNReal.ofReal_add_le.trans (by gcongr; exact ENNReal.ofReal_add_le))
      _ = ENNReal.ofReal a * ∫⁻ s in Ioc t T, ENNReal.ofReal (u s ω) ∂timeMeasure
          + (ENNReal.ofReal b * ∫⁻ s in Ioc t T, ENNReal.ofReal (v s ω) ∂timeMeasure
            + ENNReal.ofReal c * timeMeasure (Ioc t T)) := by
        rw [lintegral_add_left h3, lintegral_add_right _ measurable_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const]
      _ ≤ _ := by
        gcongr
        rw [timeMeasure_Ioc, ← ENNReal.ofReal_mul hc]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc)
        linarith [t.coe_nonneg]
  have h2 : Measurable fun ω ↦ ENNReal.ofReal a
      * ∫⁻ s in Ioc t T, ENNReal.ofReal (u s ω) ∂timeMeasure :=
    (Measurable.lintegral_prod_left' (f := fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (u p.1 p.2))
      hum.ennreal_ofReal).const_mul _
  refine (lintegral_mono_ae (ae_restrict_of_ae h1)).trans ?_
  rw [lintegral_add_left h2, lintegral_add_right _ measurable_const,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const]
  have h3 := hu t ht F hF
  have h4 := hv t ht F hF
  calc _ ≤ ENNReal.ofReal a * (ENNReal.ofReal K * P F)
        + (ENNReal.ofReal b * (ENNReal.ofReal L * P F) + ENNReal.ofReal (c * T) * P F) := by gcongr
    _ = _ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul ha,
        ENNReal.ofReal_mul hb]
      ring

/-- The bound for the zero process. -/
theorem zero : CondIntegralLE 𝓕 P T (fun _ _ ↦ 0) 0 := fun t _ F _ ↦ by simp

/-- The bound for a process `w ≤ c`. -/
theorem of_le_const (hc : 0 ≤ c) (h : ∀ᵐ ω ∂P, ∀ᵐ s ∂timeMeasureT T, w s ω ≤ c) :
    CondIntegralLE 𝓕 P T w (c * T) := by
  simpa using of_le_add (a := 0) (b := 0) zero zero measurable_const le_rfl le_rfl le_rfl le_rfl hc
    (by simpa using h)

/-- The bound for `w ≤ b v + c`, from the bound for `v`. -/
theorem of_le_mul (hv : CondIntegralLE 𝓕 P T v L) (hL : 0 ≤ L) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ᵐ ω ∂P, ∀ᵐ s ∂timeMeasureT T, w s ω ≤ b * v s ω + c) :
    CondIntegralLE 𝓕 P T w (b * L + c * T) := by
  simpa using of_le_add (a := 0) zero hv measurable_const le_rfl hL le_rfl hb hc
    (by simpa using h)

/-- A smaller process has a larger bound. -/
theorem mono (hv : CondIntegralLE 𝓕 P T v K)
    (h : ∀ᵐ ω ∂P, ∀ᵐ s ∂timeMeasureT T, w s ω ≤ v s ω) (hK : K ≤ L) :
    CondIntegralLE 𝓕 P T w L := by
  intro t ht F hF
  refine (lintegral_mono_ae (ae_restrict_of_ae ?_)).trans ((hv t ht F hF).trans (by gcongr))
  filter_upwards [h] with ω h1
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left zero_le) h1] with s hs
  exact ENNReal.ofReal_le_ofReal hs

/-- The bound passes to limits almost everywhere (Fatou). -/
theorem of_tendsto {u : ℕ → ℝ≥0 → Ω → ℝ} (hu : ∀ᶠ m in atTop, CondIntegralLE 𝓕 P T (u m) K)
    (hum : ∀ m, Measurable (Function.uncurry (u m)))
    (h : ∀ᵐ ω ∂P, ∀ᵐ s ∂timeMeasureT T, Tendsto (fun m ↦ u m s ω) atTop (𝓝 (w s ω))) :
    CondIntegralLE 𝓕 P T w K := by
  intro t ht F hF
  have h1 (m : ℕ) : Measurable fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (u m p.1 p.2) :=
    (hum m).ennreal_ofReal
  calc ∫⁻ ω in F, ∫⁻ s in Ioc t T, ENNReal.ofReal (w s ω) ∂timeMeasure ∂P
    _ ≤ ∫⁻ ω in F, liminf (fun m ↦ ∫⁻ s in Ioc t T, ENNReal.ofReal (u m s ω) ∂timeMeasure) atTop
        ∂P := by
      refine lintegral_mono_ae (ae_restrict_of_ae ?_)
      filter_upwards [h] with ω h2
      refine le_trans (lintegral_mono_ae ?_)
        (lintegral_liminf_le fun m ↦ (h1 m).comp measurable_prodMk_right)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left zero_le) h2]
        with s hs
      exact ((ENNReal.continuous_ofReal.tendsto _).comp hs).liminf_eq.ge
    _ ≤ liminf (fun m ↦ ∫⁻ ω in F, ∫⁻ s in Ioc t T, ENNReal.ofReal (u m s ω) ∂timeMeasure ∂P)
        atTop := lintegral_liminf_le fun m ↦ Measurable.lintegral_prod_left' (h1 m)
    _ ≤ _ := by
      exact (liminf_le_liminf (hu.mono fun m hm ↦ hm t ht F hF)).trans_eq (liminf_const _)

end CondIntegralLE

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ}

/-- **The energy inequality of order two for a time integral**: if `E[∫_t^T u⁺ ds | ℱ_t] ≤ K` for
`t ≤ T`, then `E (∫_0^T u⁺ ds)² ≤ 2 K²`. -/
theorem CondIntegralLE.lintegral_sq_le {u : ℝ≥0 → Ω → ℝ} {K : ℝ} (hu : IsStronglyPredictable ℱ u)
    (h : CondIntegralLE ℱ μ T u K) :
    ∫⁻ ω, (∫⁻ s in Ioc 0 T, ENNReal.ofReal (u s ω) ∂timeMeasure) ^ 2 ∂μ
      ≤ 2 * ENNReal.ofReal K ^ 2 := by
  let v (s : ℝ≥0) (ω : Ω) : ℝ := max (u s ω) 0
  have hv0 (s : ℝ≥0) (ω : Ω) : 0 ≤ v s ω := le_max_right _ _
  have hve (s : ℝ≥0) (ω : Ω) : ENNReal.ofReal (v s ω) = ENNReal.ofReal (u s ω) := by simp [v]
  have hv : IsStronglyPredictable ℱ v := (hu.measurable.max measurable_const).stronglyMeasurable
  have hvm : Measurable fun p : ℝ≥0 × Ω ↦ v p.1 p.2 :=
    (hv.mono ℱ.predictable_le_prod).measurable
  -- the time integral is finite almost surely, and is then the increment of a continuous path
  have hvi : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ v s ω) (Ioc 0 T) timeMeasure := by
    have h1 : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (v s ω) ∂timeMeasure ∂μ ≠ ∞ := by
      simp only [hve]
      exact ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := K))
        (by simpa using h 0 zero_le univ .univ)
    filter_upwards [ae_lt_top (Measurable.lintegral_prod_left' hvm.ennreal_ofReal) h1] with ω h2
    exact ⟨(hvm.comp measurable_prodMk_right).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s ↦ hv0 s ω)).2 h2⟩
  have hA : ∀ᵐ ω ∂μ, ∀ t ≤ T, ENNReal.ofReal (driftPath v T ω - driftPath v t ω)
      = ∫⁻ s in Ioc t T, ENNReal.ofReal (u s ω) ∂timeMeasure := by
    filter_upwards [hvi] with ω h1 t ht
    rw [AdaptedDrift.driftPath_sub_of_integrableOn ht h1, ofReal_integral_eq_lintegral_ofReal
      (h1.mono_set (Ioc_subset_Ioc_left zero_le)) (ae_of_all _ fun s ↦ hv0 s ω)]
    simp only [hve]
  have h1 := condMeanLE_pow (AdaptedDrift.stronglyAdapted_driftPath_of_isStronglyPredictable hv)
    (hvi.mono fun ω h1 s _ t ht hst ↦ AdaptedDrift.driftPath_le_driftPath
      (h1.mono_set (Ioc_subset_Ioc_right ht)) (hv0 · ω) hst)
    (hvi.mono fun ω h1 ↦ (AdaptedDrift.continuousOn_setIntegral_Ioc h1).mono
      fun _ ht ↦ ⟨zero_le, ht⟩)
    (CondMeanLE.mono h (fun t ht ↦ hA.mono fun ω h1 ↦ (h1 t ht).le) le_rfl) 2 0 zero_le univ .univ
  simp only [Measure.restrict_univ, measure_univ, mul_one, Nat.factorial_two, Nat.cast_ofNat] at h1
  exact (lintegral_congr_ae (hA.mono fun ω h2 ↦ by simp only [h2 0 zero_le])).symm.trans_le h1

/-! ### Itô differentials in the mean -/

/-- **Itô's formula in the mean.** Let `X ≥ 0` have the drift `a` and a square-integrable noise, and
let `0 ≤ p ≤ q + a`. Then `E[X_t; F] + E[∫_t^T p ds; F] ≤ E[X_T; F] + E[∫_t^T q⁺ ds; F]` for every
event `F` known at `t`. All terms may be infinite. -/
theorem HasItoDifferential.setLIntegral_add_le (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {X a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}
    (hX : HasItoDifferential hB T X a σ)
    (hσ : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ j s ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞)
    (hX0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ X t ω) {p q : ℝ≥0 → Ω → ℝ}
    (hpq : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, 0 ≤ p s ω ∧ p s ω ≤ q s ω + a s ω)
    {t : ℝ≥0} (ht : t ≤ T) {F : Set Ω} (hF : MeasurableSet[ℱ t] F) :
    ∫⁻ ω in F, ENNReal.ofReal (X t ω) ∂μ
        + ∫⁻ ω in F, ∫⁻ s in Ioc t T, ENNReal.ofReal (p s ω) ∂timeMeasure ∂μ
      ≤ ∫⁻ ω in F, ENNReal.ofReal (X T ω) ∂μ
        + ∫⁻ ω in F, ∫⁻ s in Ioc t T, ENNReal.ofReal (q s ω) ∂timeMeasure ∂μ := by
  obtain ⟨Z, hZa, -, hZ⟩ := hX.exists_version hBc h0
  obtain ⟨x, a', σ', hσ', -, -, hai, hae, hσe, he⟩ := hX
  have hσ2 (j : J) : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ' j s ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (hσ j) (lintegral_mono_ae ?_)
    filter_upwards [hσe j] with ω h1
    exact lintegral_mono_ae (h1.mono fun s hs ↦ by rw [hs])
  obtain ⟨M, -, hM, hMe⟩ := exists_martingale_sum_localItoMod h0 hB hBc hσ' hσ2
  let N (ω : Ω) : ℝ := M T ω - M t ω
  have hNm : Measurable N := (((hM.stronglyAdapted T).mono (ℱ.le T)).sub
    ((hM.stronglyAdapted t).mono (ℱ.le t))).measurable
  have hNi : Integrable N (μ.restrict F) := ((hM.integrable T).sub (hM.integrable t)).restrict
  -- the positive and the negative part of the noise have the same mean on `F`
  have hN0 : ∫⁻ ω in F, ENNReal.ofReal (N ω) ∂μ = ∫⁻ ω in F, ENNReal.ofReal (-N ω) ∂μ := by
    have h1 : ∫ ω in F, N ω ∂μ = 0 := by
      rw [integral_sub (hM.integrable T).restrict (hM.integrable t).restrict,
        hM.setIntegral_eq ht hF, sub_self]
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hNi, sub_eq_zero] at h1
    exact (ENNReal.toReal_eq_toReal_iff' hNi.lintegral_lt_top.ne
      hNi.neg.lintegral_lt_top.ne).1 h1
  have hNfin : ∫⁻ ω in F, ENNReal.ofReal (N ω) ∂μ ≠ ∞ := hNi.lintegral_lt_top.ne
  have hXm (s : ℝ≥0) (hs : s ≤ T) : AEMeasurable (fun ω ↦ ENNReal.ofReal (X s ω)) (μ.restrict F) :=
    ((((hZa s).mono (ℱ.le s)).measurable.ennreal_ofReal.aemeasurable.congr
      (hZ.mono fun ω h ↦ congrArg ENNReal.ofReal (h s hs)))).restrict
  have hsub : Ioc t T ⊆ Ioc 0 T := Ioc_subset_Ioc_left zero_le
  -- the inequality along each path
  have key : ∀ᵐ ω ∂μ, ENNReal.ofReal (X t ω) + ENNReal.ofReal (N ω)
        + ∫⁻ s in Ioc t T, ENNReal.ofReal (p s ω) ∂timeMeasure
      ≤ ENNReal.ofReal (X T ω) + ENNReal.ofReal (-N ω)
        + ∫⁻ s in Ioc t T, ENNReal.ofReal (q s ω) ∂timeMeasure := by
    filter_upwards [he, hae, hMe, hpq, hX0] with ω h1 h2 h3 h4 h5
    have h6 : IntegrableOn (fun s ↦ a' s ω) (Ioc t T) timeMeasure :=
      IntegrableOn.mono_set (hai ω) hsub
    set P : ℝ≥0∞ := ∫⁻ s in Ioc t T, ENNReal.ofReal (p s ω) ∂timeMeasure
    set Q : ℝ≥0∞ := ∫⁻ s in Ioc t T, ENNReal.ofReal (q s ω) ∂timeMeasure
    set U : ℝ≥0∞ := ∫⁻ s in Ioc t T, ENNReal.ofReal (a' s ω) ∂timeMeasure with hU
    set V : ℝ≥0∞ := ∫⁻ s in Ioc t T, ENNReal.ofReal (-a' s ω) ∂timeMeasure with hV
    have hUf : U ≠ ∞ := h6.lintegral_lt_top.ne
    have hVf : V ≠ ∞ := h6.neg.lintegral_lt_top.ne
    have h7 : P + V ≤ Q + U := by
      have hm := h6.aestronglyMeasurable.aemeasurable
      have hm' : AEMeasurable (fun s ↦ ENNReal.ofReal (-a' s ω)) (timeMeasure.restrict (Ioc t T)) :=
        hm.neg.ennreal_ofReal
      rw [hU, hV, ← lintegral_add_right' _ hm', ← lintegral_add_right' _ hm.ennreal_ofReal]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h4,
        ae_restrict_of_ae_restrict_of_subset hsub h2] with s hs hs'
      rw [hs']
      rcases le_total 0 (a s ω) with h | h
      · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 h), add_zero]
        exact (ENNReal.ofReal_le_ofReal hs.2).trans ENNReal.ofReal_add_le
      · rw [ENNReal.ofReal_of_nonpos h, add_zero, ← ENNReal.ofReal_add hs.1 (neg_nonneg.2 h)]
        exact ENNReal.ofReal_le_ofReal (by linarith [hs.2])
    have h8 : driftPath a' T ω = driftPath a' t ω + (U.toReal - V.toReal) := by
      rw [hU, hV, ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part h6, driftPath, driftPath,
        ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (IntegrableOn.mono_set (hai ω) (Ioc_subset_Ioc_right ht)) h6,
        Ioc_union_Ioc_eq_Ioc zero_le ht]
    have h9 : X T ω = X t ω + (U.toReal - V.toReal) + N ω := by
      simp only [N, h3, min_self, min_eq_left ht, h1 T le_rfl, h1 t ht, h8]
      ring
    have h10 : ENNReal.ofReal (X t ω) + ENNReal.ofReal (N ω) + U
        = ENNReal.ofReal (X T ω) + ENNReal.ofReal (-N ω) + V := by
      refine (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1 ?_
      rw [ENNReal.toReal_add (by finiteness) hUf, ENNReal.toReal_add (by finiteness) hVf,
        ENNReal.toReal_add (by finiteness) (by finiteness),
        ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal (h5 t ht),
        ENNReal.toReal_ofReal (h5 T le_rfl), ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
      have := max_zero_sub_eq_self (N ω)
      linarith
    refine (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.2 ⟨hUf, hVf⟩)).1 ?_
    calc _ = (ENNReal.ofReal (X t ω) + ENNReal.ofReal (N ω) + U) + (P + V) := by ring
      _ ≤ (ENNReal.ofReal (X T ω) + ENNReal.ofReal (-N ω) + V) + (Q + U) := by
        rw [h10]
        gcongr
      _ = _ := by ring
  refine (ENNReal.add_le_add_iff_right hNfin).1 ?_
  calc _ = ∫⁻ ω in F, (ENNReal.ofReal (X t ω) + ENNReal.ofReal (N ω)
          + ∫⁻ s in Ioc t T, ENNReal.ofReal (p s ω) ∂timeMeasure) ∂μ := by
        have h1 : AEMeasurable (fun ω ↦ ENNReal.ofReal (X t ω) + ENNReal.ofReal (N ω))
          (μ.restrict F) := (hXm t ht).add hNm.ennreal_ofReal.aemeasurable
        rw [lintegral_add_left' h1, lintegral_add_left' (hXm t ht)]
        ring
    _ ≤ ∫⁻ ω in F, (ENNReal.ofReal (X T ω) + ENNReal.ofReal (-N ω)
          + ∫⁻ s in Ioc t T, ENNReal.ofReal (q s ω) ∂timeMeasure) ∂μ :=
        lintegral_mono_ae (ae_restrict_of_ae key)
    _ = _ := by
        have h1 : AEMeasurable (fun ω ↦ ENNReal.ofReal (X T ω) + ENNReal.ofReal (-N ω))
          (μ.restrict F) := (hXm T le_rfl).add hNm.neg.ennreal_ofReal.aemeasurable
        rw [lintegral_add_left' h1, lintegral_add_left' (hXm T le_rfl), ← hN0]
        ring

/-- **A Gronwall bound.** Let `0 ≤ X ≤ C` have the drift `a` and a square-integrable noise, let
`a ≥ -(κ X + q)`, `E[∫_t^T q⁺ ds | ℱ_t] ≤ m` for `t ≤ T`, and `X_T ≤ η`. Then
`X ≤ (η + m) e^{κ T}` on `[0, T]`, almost surely. The bound does not depend on `C`. -/
theorem HasItoDifferential.ae_forall_le_of_drift (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {X a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}
    (hX : HasItoDifferential hB T X a σ)
    (hσ : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ j s ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞)
    {C : ℝ} (hX0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ X t ω ∧ X t ω ≤ C) {κ m η : ℝ≥0} {q : ℝ≥0 → Ω → ℝ}
    (ha : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, 0 ≤ κ * X s ω + q s ω + a s ω)
    (hqm : CondIntegralLE ℱ μ T q m)
    (hT : ∀ᵐ ω ∂μ, X T ω ≤ η) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω ≤ (η + m) * Real.exp (κ * T) := by
  obtain ⟨Z, hZa, hZc, hZ⟩ := hX.exists_version hBc h0
  have hZm : Measurable (Function.uncurry Z) :=
    ((hZa.isStronglyPredictable_of_leftContinuous
      fun ω _ ↦ (hZc ω).continuousWithinAt).mono ℱ.predictable_le_prod).measurable
  let c : ℝ≥0 := ⟨(η + m) * Real.exp (κ * T), by positivity⟩
  suffices h : ∀ t ≤ T, ∀ᵐ ω ∂μ, Z t ω ≤ c by
    have h1 : ∀ᵐ ω ∂μ, ∀ n, Z (min (TopologicalSpace.denseSeq ℝ≥0 n) T) ω ≤ c :=
      ae_all_iff.2 fun n ↦ h _ (min_le_right _ _)
    filter_upwards [h1, hZ] with ω h2 h3 t ht
    have h4 : IsClosed {s : ℝ≥0 | Z (min s T) ω ≤ c} :=
      isClosed_le ((hZc ω).comp (continuous_id.min continuous_const)) continuous_const
    have h5 : t ∈ {s : ℝ≥0 | Z (min s T) ω ≤ c} := by
      refine h4.closure_subset_iff.2 ?_ (TopologicalSpace.denseRange_denseSeq ℝ≥0 t)
      rintro _ ⟨n, rfl⟩
      exact h2 n
    rw [← h3 t ht]
    simp only [mem_ofPred_eq, min_eq_left ht] at h5
    exact h5
  intro t ht
  -- the bound on each event known at `t`
  have key (F : Set Ω) (hF : MeasurableSet[ℱ t] F) :
      ∫⁻ ω in F, ENNReal.ofReal (Z t ω) ∂μ ≤ c * μ F := by
    have hFm : MeasurableSet F := ℱ.le t F hF
    let e (r : ℝ≥0) : ℝ≥0∞ := if t ≤ r then ∫⁻ ω in F, ENNReal.ofReal (Z r ω) ∂μ else 0
    have heC (r : ℝ≥0) (hr : r ≤ T) : e r ≤ ENNReal.ofReal C := by
      by_cases h : t ≤ r
      · simp only [e, ite_eq_left h]
        calc ∫⁻ ω in F, ENNReal.ofReal (Z r ω) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (Z r ω) ∂μ :=
              setLIntegral_le_lintegral _ _
          _ ≤ ∫⁻ _, ENNReal.ofReal C ∂μ := by
              refine lintegral_mono_ae ?_
              filter_upwards [hZ, hX0] with ω h1 h2
              rw [h1 r hr]
              exact ENNReal.ofReal_le_ofReal (h2 r hr).2
          _ = _ := by simp
      · simp [e, ite_eq_right h]
    have h1 := Volterra.le_mul_exp_of_le_add_lintegral_Ioc (T := T) (e := e)
      (A := (η + m) * μ F) (L := κ)
      (ne_top_of_le_ne_top (b := ENNReal.ofReal C * timeMeasure (Ioc 0 T))
        (by rw [timeMeasure_Ioc]; finiteness)
        ((setLIntegral_mono' measurableSet_Ioc fun r hr ↦ heC r hr.2).trans_eq
          (setLIntegral_const _ _))) (fun r hr ↦ ?_) ht
    · simp only [e, ite_eq_left le_rfl] at h1
      refine h1.trans_eq ?_
      have h2 : (c : ℝ≥0∞) = (η + m) * ENNReal.ofReal (Real.exp (κ * T)) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        change ENNReal.ofReal ((η + m) * Real.exp (κ * T)) = _
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_add η.coe_nonneg m.coe_nonneg]
        simp
      rw [h2]
      ring
    by_cases h : t ≤ r
    swap
    · simp [e, ite_eq_right h]
    have hFr : MeasurableSet[ℱ r] F := ℱ.mono h _ hF
    have h2 := HasItoDifferential.setLIntegral_add_le h0 hBc hX hσ
      (hX0.mono fun ω h t ht ↦ (h t ht).1) (p := fun _ _ ↦ 0)
      (q := fun s ω ↦ κ * X s ω + q s ω)
      (by
        filter_upwards [ha] with ω h3
        filter_upwards [h3] with s h4 using ⟨le_rfl, h4⟩) hr hFr
    simp only [ENNReal.ofReal_zero, lintegral_zero, add_zero] at h2
    have h3 : ∫⁻ ω in F, ENNReal.ofReal (X T ω) ∂μ ≤ η * μ F := by
      rw [← setLIntegral_const]
      refine lintegral_mono_ae (ae_restrict_of_ae ?_)
      filter_upwards [hT] with ω h4
      exact (ENNReal.ofReal_le_ofReal h4).trans_eq ENNReal.ofReal_coe_nnreal
    have h4 : ∫⁻ ω in F, ∫⁻ s in Ioc r T, ENNReal.ofReal (κ * X s ω + q s ω) ∂timeMeasure ∂μ
        ≤ κ * ∫⁻ s in Ioc r T, e s ∂timeMeasure + m * μ F := by
      have h5 : Measurable fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (Z p.1 p.2) := hZm.ennreal_ofReal
      have h6 : Measurable fun ω ↦ ∫⁻ s in Ioc r T, ENNReal.ofReal (Z s ω) ∂timeMeasure :=
        Measurable.lintegral_prod_left' h5
      have h7 : ∫⁻ ω in F, ∫⁻ s in Ioc r T, ENNReal.ofReal (Z s ω) ∂timeMeasure ∂μ
          = ∫⁻ s in Ioc r T, e s ∂timeMeasure := by
        rw [lintegral_lintegral_swap (f := fun ω s ↦ ENNReal.ofReal (Z s ω))
          (h5.comp measurable_swap).aemeasurable]
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        simp only [e, ite_eq_left (h.trans hs.1.le)]
      rw [← h7, ← lintegral_const_mul _ h6]
      have hqm' := hqm r hr F hFr
      rw [ENNReal.ofReal_coe_nnreal] at hqm'
      refine le_trans ?_ (add_le_add_right hqm' _)
      rw [← lintegral_add_left (h6.const_mul _)]
      refine lintegral_mono_ae (ae_restrict_of_ae ?_)
      filter_upwards [hZ, hX0] with ω h8 h9
      have h10 : Measurable fun s ↦ ENNReal.ofReal (Z s ω) := h5.comp measurable_prodMk_right
      rw [← lintegral_const_mul _ h10, ← lintegral_add_left (h10.const_mul _)]
      refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
      refine ENNReal.ofReal_add_le.trans ?_
      gcongr
      rw [ENNReal.ofReal_mul κ.coe_nonneg, ENNReal.ofReal_coe_nnreal, h8 s hs.2]
    simp only [e, ite_eq_left h]
    calc ∫⁻ ω in F, ENNReal.ofReal (Z r ω) ∂μ = ∫⁻ ω in F, ENNReal.ofReal (X r ω) ∂μ :=
          lintegral_congr_ae (ae_restrict_of_ae
            (hZ.mono fun ω h ↦ congrArg ENNReal.ofReal (h r hr)))
      _ ≤ η * μ F + (κ * ∫⁻ s in Ioc r T, e s ∂timeMeasure + m * μ F) :=
          h2.trans (add_le_add h3 h4)
      _ = _ := by ring
  -- the event where the bound fails
  have hG : MeasurableSet[ℱ t] {ω | (c : ℝ) < Z t ω} :=
    stronglyMeasurable_const.measurableSet_lt (hZa t)
  have h1 := ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ := μ.trim (ℱ.le t))
    (f := fun ω ↦ ENNReal.ofReal (Z t ω)) (g := fun _ ↦ (c : ℝ≥0∞))
    (hZa t).measurable.ennreal_ofReal (fun F hF _ ↦ by
      rw [setLIntegral_trim (ℱ.le t) (hZa t).measurable.ennreal_ofReal hF, setLIntegral_const,
        trim_measurableSet_eq _ hF]
      exact key F hF)
  filter_upwards [ae_of_ae_trim (ℱ.le t) h1] with ω h2
  rw [← ENNReal.ofReal_coe_nnreal] at h2
  exact (ENNReal.ofReal_le_ofReal_iff c.2).1 h2

/-! ### Bounded Itô processes -/

omit [IsProbabilityMeasure μ] in
/-- The squared Euclidean norm of a jointly measurable process is jointly measurable. -/
lemma measurable_sum_sq {Z : ℝ≥0 → Ω → J → ℝ} (hZ : Measurable (Function.uncurry Z)) :
    Measurable (Function.uncurry fun s ω ↦ ∑ j, Z s ω j ^ 2) := by
  have h1 (j : J) : Measurable fun p : ℝ≥0 × Ω ↦ Z p.1 p.2 j ^ 2 :=
    ((measurable_pi_apply j).comp hZ).pow_const 2
  exact Finset.measurable_fun_sum _ fun j _ ↦ h1 j


/-- **`Y` is a bounded Itô process** with `dY_t = -F_t dt + ∑ⱼ Zʲ_t dBʲ_t` on `[0, T]` and
`|Y| ≤ R`, where `Z` is jointly measurable and square integrable. The sign of `F` is that of a
backward equation. -/
structure IsBoundedItoProcess (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (Y F : ℝ≥0 → Ω → ℝ)
    (Z : ℝ≥0 → Ω → J → ℝ) (R : ℝ) : Prop where
  /-- The differential of `Y`. -/
  ito : HasItoDifferential hB T Y (fun s ω ↦ -F s ω) fun j s ω ↦ Z s ω j
  /-- The noise is jointly measurable. -/
  meas : Measurable (Function.uncurry Z)
  /-- The noise is square integrable. -/
  sq : ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖Z t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞
  /-- `Y` is bounded by `R`. -/
  bdd : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y t ω| ≤ R

/-- The difference of two bounded Itô processes. -/
theorem IsBoundedItoProcess.sub {Y Y' F F' : ℝ≥0 → Ω → ℝ} {Z Z' : ℝ≥0 → Ω → J → ℝ} {R R' : ℝ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsBoundedItoProcess hB T Y F Z R) (h' : IsBoundedItoProcess hB T Y' F' Z' R') :
    IsBoundedItoProcess hB T (fun t ω ↦ Y t ω - Y' t ω) (fun t ω ↦ F t ω - F' t ω)
      (fun t ω ↦ Z t ω - Z' t ω) (R + R') where
  ito := (h.ito.sub h'.ito hBc).congr (ae_of_all _ fun ω t _ ↦ rfl)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by ring)
    fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ rfl
  meas := h.meas.sub h'.meas
  sq := lintegral_setLIntegral_sub_sq_ne_top h'.meas h.sq h'.sq
  bdd := by
    filter_upwards [h.bdd, h'.bdd] with ω h1 h2 t ht
    exact (abs_sub _ _).trans (add_le_add (h1 t ht) (h2 t ht))

/-- A bounded Itô process with another bound. -/
theorem IsBoundedItoProcess.of_bdd {Y F : ℝ≥0 → Ω → ℝ} {Z : ℝ≥0 → Ω → J → ℝ} {R R' : ℝ}
    (h : IsBoundedItoProcess hB T Y F Z R) (hY : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y t ω| ≤ R') :
    IsBoundedItoProcess hB T Y F Z R' :=
  { h with bdd := hY }

omit [IsProbabilityMeasure μ] in
/-- A process is square integrable if it is bounded by a multiple of two that are. -/
private lemma lintegral_sq_ne_top_of_le {Z ζ : ℝ≥0 → Ω → J → ℝ}
    (hZ : Measurable (Function.uncurry Z))
    (hZ2 : ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖Z t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞)
    (hζ2 : ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖ζ t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞) {τ : ℝ≥0 → Ω → ℝ} {C : ℝ}
    (h : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, |τ s ω| ≤ C * (‖ζ s ω‖ + ‖Z s ω‖)) :
    ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖τ t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞ := by
  refine ne_top_of_le_ne_top (lintegral_setLIntegral_add_sq_ne_top (T := T) (μ := μ) C C
    (X := fun s ω ↦ ‖ζ s ω‖) (Y := fun s ω ↦ ‖Z s ω‖) hZ.norm (by simpa using hζ2)
    (by simpa using hZ2)) (lintegral_mono_ae ?_)
  filter_upwards [h] with ω h1
  refine lintegral_mono_ae (h1.mono fun s hs ↦ ?_)
  gcongr
  refine eNorm_le_iff_norm_le.2 ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, smul_eq_mul, ← mul_add]
  exact hs.trans (le_abs_self _)

omit [IsProbabilityMeasure μ] [Fintype J] in
private lemma ae_ae_of_forall_le {p : ℝ≥0 → Ω → Prop} (h : ∀ᵐ ω ∂μ, ∀ t ≤ T, p t ω) :
    ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, p s ω := by
  filter_upwards [h] with ω h1
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using h1 s hs.2

/-- A continuous function is bounded along a bounded process. -/
private lemma IsBoundedItoProcess.exists_abs_comp_le {Y F : ℝ≥0 → Ω → ℝ} {Z : ℝ≥0 → Ω → J → ℝ}
    {R : ℝ} (h : IsBoundedItoProcess hB T Y F Z R) {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ C, 0 ≤ C ∧ ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, |g (Y s ω)| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hg.continuousOn
  exact ⟨max C 0, le_max_right _ _, (ae_ae_of_forall_le h.bdd).mono fun ω h1 ↦
    h1.mono fun s hs ↦ (hC _ (abs_le.1 hs)).trans (le_max_left _ _)⟩

/-- Itô's formula for a function of a bounded process; the noise is again square integrable. -/
private lemma IsBoundedItoProcess.comp (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {Y F : ℝ≥0 → Ω → ℝ} {Z : ℝ≥0 → Ω → J → ℝ} {R : ℝ} (h : IsBoundedItoProcess hB T Y F Z R)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    HasItoDifferential hB T (fun t ω ↦ g (Y t ω))
      (fun s ω ↦ 1 / 2 * deriv (deriv g) (Y s ω) * ∑ j, Z s ω j ^ 2 - deriv g (Y s ω) * F s ω)
      (fun j s ω ↦ deriv g (Y s ω) * Z s ω j) ∧
    ∀ j, ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖deriv g (Y t ω) * Z t ω j‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞ := by
  refine ⟨(h.ito.comp_scalar hBc h0 isOpen_univ hg.contDiffOn
    (ae_of_all _ fun _ _ _ ↦ mem_univ _)).congr (ae_of_all _ fun _ _ _ ↦ rfl)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
    fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ rfl, fun j ↦ ?_⟩
  · simp only [pow_two]
    ring
  · obtain ⟨C, hC, hgC⟩ := h.exists_abs_comp_le (hg.continuous_deriv (by norm_num))
    refine lintegral_sq_ne_top_of_le (C := C) h.meas h.sq h.sq
      (hgC.mono fun ω h1 ↦ h1.mono fun s hs ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul hs ((norm_le_pi_norm (Z s ω) j).trans
      (le_add_of_nonneg_left (norm_nonneg _))) (abs_nonneg _) hC

/-- The bound that Itô's formula for `g(Y)` gives for a process `p`. -/
private lemma IsBoundedItoProcess.condIntegralLE (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {Y F : ℝ≥0 → Ω → ℝ} {Z : ℝ≥0 → Ω → J → ℝ} {R : ℝ} (h : IsBoundedItoProcess hB T Y F Z R)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hg0 : ∀ y, 0 ≤ g y) {p q : ℝ≥0 → Ω → ℝ} {η m : ℝ}
    (hη : 0 ≤ η) (hm : 0 ≤ m)
    (hpq : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, 0 ≤ p s ω ∧ p s ω ≤ q s ω
      + (1 / 2 * deriv (deriv g) (Y s ω) * ∑ j, Z s ω j ^ 2 - deriv g (Y s ω) * F s ω))
    (hq : CondIntegralLE ℱ μ T q m) (hT : ∀ᵐ ω ∂μ, g (Y T ω) ≤ η) :
    CondIntegralLE ℱ μ T p (η + m) := by
  intro t ht A hA
  obtain ⟨h1, h2⟩ := h.comp h0 hBc hg
  refine (le_add_self.trans (HasItoDifferential.setLIntegral_add_le h0 hBc h1 h2
    (ae_of_all _ fun ω t _ ↦ hg0 _) hpq ht hA)).trans ?_
  rw [ENNReal.ofReal_add hη hm, add_mul, ← setLIntegral_const]
  exact add_le_add (lintegral_mono_ae (ae_restrict_of_ae
    (hT.mono fun ω h3 ↦ ENNReal.ofReal_le_ofReal h3))) (hq t ht A hA)

/-! ### The energy of a bounded process -/

/-- The negative of a bounded Itô process. -/
theorem IsBoundedItoProcess.neg {Y F : ℝ≥0 → Ω → ℝ} {Z : ℝ≥0 → Ω → J → ℝ} {R : ℝ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h : IsBoundedItoProcess hB T Y F Z R) :
    IsBoundedItoProcess hB T (fun t ω ↦ -Y t ω) (fun t ω ↦ -F t ω) (fun t ω ↦ -Z t ω) R where
  ito := ((HasItoDifferential.const hB hBc T 0).sub h.ito hBc).congr
    (ae_of_all _ fun ω t _ ↦ by simp) (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by simp)
    fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by simp
  meas := h.meas.neg
  sq := by simpa only [eNorm_neg] using h.sq
  bdd := by simpa only [abs_neg] using h.bdd

/-- **The noise of a bounded process has bounded mean oscillation.** Let `|Y| ≤ R` and
`F ≤ K (1 + |Z|²) + φ`, where `φ ≥ 0` and `E[∫_t^T φ ds | ℱ_t] ≤ m` for `t ≤ T`. Then
`E[∫_t^T |Z|² ds | ℱ_t] ≤ e^{(2K + 2) 2R} (1 + (2K + 2) (m + K T))` for `t ≤ T`. -/
theorem IsBoundedItoProcess.condIntegralLE_sq (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {Y F φ : ℝ≥0 → Ω → ℝ} {Z : ℝ≥0 → Ω → J → ℝ} {K R m : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m)
    (h : IsBoundedItoProcess hB T Y F Z R) (hφ : ∀ s ω, 0 ≤ φ s ω)
    (hF : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, F s ω ≤ K * (1 + ∑ j, Z s ω j ^ 2) + φ s ω)
    (hφm : CondIntegralLE ℱ μ T φ m) :
    CondIntegralLE ℱ μ T (fun s ω ↦ ∑ j, Z s ω j ^ 2)
      (Real.exp ((2 * K + 2) * (2 * R)) * (1 + (2 * K + 2) * (m + K * T))) := by
  let l : ℝ := 2 * K + 2
  let W : ℝ := Real.exp (l * (2 * R))
  have hW : 0 ≤ W := (Real.exp_pos _).le
  have hl : 0 ≤ l := by positivity
  have hg1 : deriv (fun y : ℝ ↦ Real.exp (l * (y + R))) = fun y ↦ l * Real.exp (l * (y + R)) := by
    ext y
    have h1 : HasDerivAt (fun y : ℝ ↦ l * (y + R)) (l * 1) y :=
      ((hasDerivAt_id y).add_const R).const_mul l
    rw [h1.exp.deriv]
    ring
  have hg2 : deriv (deriv fun y : ℝ ↦ Real.exp (l * (y + R)))
      = fun y ↦ l ^ 2 * Real.exp (l * (y + R)) := by
    rw [hg1]
    ext y
    rw [deriv_const_mul_field, hg1]
    ring
  have h1 := h.condIntegralLE h0 hBc (g := fun y ↦ Real.exp (l * (y + R))) (by fun_prop)
    (fun y ↦ (Real.exp_pos _).le) (p := fun s ω ↦ ∑ j, Z s ω j ^ 2)
    (q := fun s ω ↦ l * W * φ s ω + l * W * K) (η := W) (m := l * W * m + l * W * K * T) hW
    (by positivity) ?_ (hφm.of_le_mul hm (by positivity) (by positivity)
      (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ le_rfl)) ?_
  · refine h1.mono (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ le_rfl) (le_of_eq ?_)
    simp only [W, l]
    ring
  · filter_upwards [hF, ae_ae_of_forall_le h.bdd] with ω h2 h3
    filter_upwards [h2, h3] with s h4 h5
    rw [hg2, hg1]
    have hs : 0 ≤ ∑ j, Z s ω j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    refine ⟨hs, ?_⟩
    dsimp only
    set e : ℝ := Real.exp (l * (Y s ω + R)) with he
    set x : ℝ := ∑ j, Z s ω j ^ 2
    have he1 : 1 ≤ e := Real.one_le_exp (mul_nonneg hl (by linarith [(abs_le.1 h5).1]))
    have heW : e ≤ W := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.1 h5).2]) hl)
    have h6 : 0 ≤ l * e * (K * (1 + x) + φ s ω - F s ω) :=
      mul_nonneg (by positivity) (sub_nonneg.2 h4)
    have h7 : 0 ≤ l * (W - e) * (K + φ s ω) :=
      mul_nonneg (mul_nonneg hl (sub_nonneg.2 heW)) (add_nonneg hK (hφ s ω))
    have h8 : 0 ≤ (l * e - 1) * x := mul_nonneg (by nlinarith) hs
    have h9 : l ^ 2 * e * x = 2 * K * (l * e * x) + 2 * (l * e * x) := by simp only [l]; ring
    linarith
  · filter_upwards [h.bdd] with ω h2
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.1 (h2 T le_rfl)).2]) hl)

/-- **The energy of a small process.** Let `|D| ≤ S` with `8 K S ≤ 1`, let
`|G| ≤ K (|D| + (1 + |Z| + |ζ|) |ζ|) + φ`, and let `β` and `S` bound the conditional means of
`∫ |Z|²` and `∫ φ`. Then `E[∫_t^T |ζ|² ds | ℱ_t] ≤ (6 + (4K + 16K²) T + 16K² β) S²` for `t ≤ T`. -/
theorem IsBoundedItoProcess.condIntegralLE_sq_of_small (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {D G φ : ℝ≥0 → Ω → ℝ} {Z ζ : ℝ≥0 → Ω → J → ℝ} {K S β : ℝ} (hK : 0 ≤ K) (hS : 0 ≤ S)
    (hβ : 0 ≤ β) (hKS : 8 * K * S ≤ 1)
    (h : IsBoundedItoProcess hB T D G ζ S) (hZ : Measurable (Function.uncurry Z))
    (hG : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, |G s ω| ≤ K * (|D s ω|
      + (1 + √(∑ j, Z s ω j ^ 2) + √(∑ j, ζ s ω j ^ 2)) * √(∑ j, ζ s ω j ^ 2)) + φ s ω)
    (hZβ : CondIntegralLE ℱ μ T (fun s ω ↦ ∑ j, Z s ω j ^ 2) β)
    (hφS : CondIntegralLE ℱ μ T φ S) :
    CondIntegralLE ℱ μ T (fun s ω ↦ ∑ j, ζ s ω j ^ 2)
      ((6 + (4 * K + 16 * K ^ 2) * T + 16 * K ^ 2 * β) * S ^ 2) := by
  have hZm : Measurable (Function.uncurry fun s ω ↦ ∑ j, Z s ω j ^ 2) := by
    have h1 (j : J) : Measurable fun p : ℝ≥0 × Ω ↦ Z p.1 p.2 j ^ 2 :=
      ((measurable_pi_apply j).comp hZ).pow_const 2
    exact Finset.measurable_fun_sum _ fun j _ ↦ h1 j
  have hg1 : deriv (fun y : ℝ ↦ 2 * y ^ 2) = fun y ↦ 4 * y := by
    ext y
    rw [deriv_const_mul_field, deriv_pow_field]
    norm_num
    ring
  have hg2 : deriv (deriv fun y : ℝ ↦ 2 * y ^ 2) = fun _ ↦ 4 := by
    rw [hg1]
    ext y
    simp
  have h1 := h.condIntegralLE h0 hBc (g := fun y ↦ 2 * y ^ 2) (by fun_prop)
    (fun y ↦ by positivity) (p := fun s ω ↦ ∑ j, ζ s ω j ^ 2)
    (q := fun s ω ↦ 16 * K ^ 2 * S ^ 2 * ∑ j, Z s ω j ^ 2 + 4 * S * φ s ω
      + (4 * K + 16 * K ^ 2) * S ^ 2) (η := 2 * S ^ 2)
    (m := 16 * K ^ 2 * S ^ 2 * β + 4 * S * S + (4 * K + 16 * K ^ 2) * S ^ 2 * T) (by positivity)
    (by positivity) ?_ (CondIntegralLE.of_le_add hZβ hφS hZm hβ hS (by positivity)
      (by positivity) (by positivity) (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ le_rfl)) ?_
  · refine h1.mono (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ le_rfl) (le_of_eq ?_)
    ring
  · filter_upwards [hG, ae_ae_of_forall_le h.bdd] with ω h2 h3
    filter_upwards [h2, h3] with s h4 h5
    rw [hg2, hg1]
    have ha : 0 ≤ ∑ j, ζ s ω j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hb : 0 ≤ ∑ j, Z s ω j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    refine ⟨ha, ?_⟩
    dsimp only
    rw [← Real.sq_sqrt ha, ← Real.sq_sqrt hb]
    set a : ℝ := √(∑ j, ζ s ω j ^ 2)
    set b : ℝ := √(∑ j, Z s ω j ^ 2)
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have h6 : D s ω * G s ω ≤ S * (K * (S + (1 + b + a) * a) + φ s ω) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul h5 (h4.trans ?_) (abs_nonneg _) hS
      gcongr
    have h7 : 0 ≤ (1 - 8 * K * S) * a ^ 2 := mul_nonneg (sub_nonneg.2 hKS) (sq_nonneg _)
    nlinarith [sq_nonneg (a - 4 * K * S * (1 + b)), sq_nonneg (4 * K * S * (1 - b))]
  · filter_upwards [h.bdd] with ω h2
    have := sq_le_sq' (abs_le.1 (h2 T le_rfl)).1 (abs_le.1 (h2 T le_rfl)).2
    linarith

/-! ### The bound of the supremum -/

/-- **The sup bound.** Let `Y` be a bounded Itô process with `Y_T ≤ M` and
`F ≤ K (1 + Y + (1 + |Z|) |Z|)` where `Y > 0`. Then `Y ≤ e^{(2K + K²/2) T} (M + 1 + K T)` on
`[0, T]`, almost surely. The bound `R` of `Y` does not enter. -/
theorem IsBoundedItoProcess.le_of_drift_le (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {Y F : ℝ≥0 → Ω → ℝ} {Z : ℝ≥0 → Ω → J → ℝ} {K R M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (h : IsBoundedItoProcess hB T Y F Z R)
    (hF : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, 0 < Y s ω → F s ω ≤ K * (1 + Y s ω
      + (1 + √(∑ j, Z s ω j ^ 2)) * √(∑ j, Z s ω j ^ 2)))
    (hT : ∀ᵐ ω ∂μ, Y T ω ≤ M) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω ≤ Real.exp ((2 * K + K ^ 2 / 2) * T) * (M + (1 + K * T)) := by
  have hT0 := T.coe_nonneg
  let n : ℕ := ⌈2 * K * R⌉₊
  have hn : 2 * K * R ≤ n := Nat.le_ceil _
  have hP : (0 : ℝ) < n + 3 := by positivity
  obtain ⟨h1, h2⟩ := h.comp h0 hBc (contDiff_two_max_zero_pow n)
  let κ : ℝ≥0 := ⟨(n + 3) * (2 * K + K ^ 2 / 2), by positivity⟩
  let m : ℝ≥0 := ⟨(n + 3) * K * T, by positivity⟩
  let η : ℝ≥0 := ⟨M ^ (n + 3), by positivity⟩
  have hR (ω : Ω) (t : ℝ≥0) (h3 : |Y t ω| ≤ R) : max (Y t ω) 0 ≤ R :=
    max_le ((le_abs_self _).trans h3) ((abs_nonneg _).trans h3)
  have h3 := h1.ae_forall_le_of_drift h0 hBc h2 (C := R ^ (n + 3)) (κ := κ) (m := m) (η := η)
    (q := fun _ _ ↦ (n + 3) * K)
    (h.bdd.mono fun ω h3 t ht ↦ ⟨by positivity, pow_le_pow_left₀ (le_max_right _ _)
      (hR ω t (h3 t ht)) _⟩) ?_ (CondIntegralLE.of_le_const (by positivity)
        (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ le_rfl)) ?_
  · filter_upwards [h3] with ω h4 t ht
    have h5 : max (Y t ω) 0 ^ (n + 3)
        ≤ (Real.exp ((2 * K + K ^ 2 / 2) * T) * (M + (1 + K * T))) ^ (n + 3) := by
      refine (h4 t ht).trans ?_
      have h6 : 1 + ((n + 3 : ℕ) : ℝ) * (K * T) ≤ (1 + K * T) ^ (n + 3) :=
        one_add_mul_le_pow (by linarith [mul_nonneg hK hT0]) _
      have h7 : M ^ (n + 3) + (1 + K * T) ^ (n + 3) ≤ (M + (1 + K * T)) ^ (n + 3) :=
        pow_add_pow_le hM (by positivity) (by omega)
      have h8 : Real.exp (κ * T) = Real.exp ((2 * K + K ^ 2 / 2) * T) ^ (n + 3) := by
        rw [← Real.exp_nat_mul]
        congr 1
        change (n + 3) * (2 * K + K ^ 2 / 2) * (T : ℝ) = _
        push_cast
        ring
      rw [h8, mul_pow, mul_comm]
      gcongr
      refine le_trans ?_ h7
      change M ^ (n + 3) + (n + 3) * K * (T : ℝ) ≤ _
      push_cast at h6
      linarith
    exact (le_max_left _ _).trans (le_of_pow_le_pow_left₀ (by omega) (by positivity) h5)
  · filter_upwards [hF, ae_ae_of_forall_le h.bdd] with ω h4 h5
    filter_upwards [h4, h5] with s h6 h7
    rw [deriv_deriv_max_zero_pow, deriv_max_zero_pow (n + 1)]
    change 0 ≤ (n + 3) * (2 * K + K ^ 2 / 2) * _ + _ + _
    rcases le_or_gt (Y s ω) 0 with h8 | h8
    · have h9 : 0 ≤ ((n : ℝ) + 3) * K := by positivity
      simpa [max_eq_right h8] using h9
    have ha : 0 ≤ ∑ j, Z s ω j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hxR := (le_abs_self _).trans h7
    replace h6 := h6 h8
    simp only [max_eq_left h8.le]
    rw [← Real.sq_sqrt ha]
    set a : ℝ := √(∑ j, Z s ω j ^ 2)
    set x : ℝ := Y s ω
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hx1 : x ^ (n + 2) ≤ x ^ (n + 3) + 1 := by
      rcases le_total x 1 with h9 | h9
      · linarith [pow_le_one₀ (n := n + 2) h8.le h9, pow_nonneg h8.le (n + 3)]
      · linarith [pow_le_pow_right₀ h9 (show n + 2 ≤ n + 3 by omega)]
    have h9 : 0 ≤ x ^ (n + 2) * (K * (1 + x + (1 + a) * a) - F s ω) :=
      mul_nonneg (by positivity) (sub_nonneg.2 h6)
    have h10 : 0 ≤ x ^ (n + 1) * (K * (R - x) * a ^ 2 + (K * x - a) ^ 2 / 2
        + (n - 2 * K * R) * a ^ 2 / 2) :=
      mul_nonneg (by positivity) (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hK
        (sub_nonneg.2 hxR)) (sq_nonneg _)) (by positivity))
        (div_nonneg (mul_nonneg (sub_nonneg.2 hn) (sq_nonneg _)) zero_le_two))
    have h11 : 0 ≤ K * (x ^ (n + 3) + 1 - x ^ (n + 2)) := mul_nonneg hK (by linarith)
    have h12 : 0 ≤ x ^ (n + 1) * a ^ 2 / 2 := by positivity
    have key : 0 ≤ (n + 3) * (x ^ (n + 2) * (K * (1 + x + (1 + a) * a) - F s ω)
        + x ^ (n + 1) * (K * (R - x) * a ^ 2 + (K * x - a) ^ 2 / 2 + (n - 2 * K * R) * a ^ 2 / 2)
        + K * (x ^ (n + 3) + 1 - x ^ (n + 2)) + x ^ (n + 1) * a ^ 2 / 2) := by positivity
    refine key.trans_eq ?_
    push_cast
    ring
  · filter_upwards [hT] with ω h4
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le h4 hM) _

/-! ### The main estimate -/

/-- The bound of `exp (k (Y + R))` for `|Y| ≤ R`, with `k = K² + 4K + 2`. -/
def quadraticRate (K R : ℝ) : ℝ := Real.exp ((K ^ 2 + 4 * K + 2) * (2 * R))

/-- The power of `D⁺` in the main estimate, less three. -/
def quadraticPow (K R L : ℝ) : ℕ :=
  ⌈(K * L + 1) * (quadraticRate K R + K ^ 2 + 2 * K + 2)⌉₊

/-- The factor that the Gronwall bound and the weight contribute to the main estimate. -/
def quadraticExp (K R L T : ℝ) : ℝ :=
  Real.exp ((quadraticRate K R * K + (quadraticPow K R L + 3) * K
      + (quadraticPow K R L + 3) * K ^ 2 / 2) * T)
    * Real.exp (quadraticRate K R / (K ^ 2 + 4 * K + 2))

/-- **The constant of the main estimate**, for a driver constant `K`, the bounds `R` of `Y` and `L`
of `D`, and the horizon `T`. -/
def quadraticConst (K R L T : ℝ) : ℝ :=
  2 * quadraticExp K R L T * quadraticRate K R * (quadraticPow K R L + 3)

lemma one_le_quadraticRate {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) : 1 ≤ quadraticRate K R :=
  Real.one_le_exp (by positivity)

lemma one_le_quadraticExp {K R L T : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hT : 0 ≤ T) :
    1 ≤ quadraticExp K R L T := by
  have h1 := zero_le_one.trans (one_le_quadraticRate hK hR)
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
    (Real.one_le_exp (by positivity))

lemma one_le_quadraticConst {K R L T : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hT : 0 ≤ T) :
    1 ≤ quadraticConst K R L T := by
  have h1 := one_le_quadraticRate hK hR
  have h2 := one_le_quadraticExp (L := L) hK hR hT
  have h3 : (1 : ℝ) ≤ quadraticPow K R L + 3 := by
    linarith [(Nat.cast_nonneg (quadraticPow K R L) : (0 : ℝ) ≤ _)]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) h1) h3

/-- The main estimate for the power `n + 3` of `D⁺`, with an upper bound `S` of `D` on the right. -/
private lemma IsBoundedItoProcess.pow_le_of_quadratic (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {Y F D G φ φ' : ℝ≥0 → Ω → ℝ} {Z ζ : ℝ≥0 → Ω → J → ℝ} {K R L m m' η S k U C₀ : ℝ} {n : ℕ}
    (hK : 0 ≤ K) (hm : 0 ≤ m) (hm' : 0 ≤ m') (hη : 0 ≤ η) (hS : 0 ≤ S)
    (hY : IsBoundedItoProcess hB T Y F Z R) (hD : IsBoundedItoProcess hB T D G ζ L)
    (hφ : ∀ s ω, 0 ≤ φ s ω) (hφ' : ∀ s ω, 0 ≤ φ' s ω) (hφm : Measurable (Function.uncurry φ))
    (hF : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, F s ω ≤ K * (1 + ∑ j, Z s ω j ^ 2) + φ' s ω)
    (hG : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, 0 < D s ω → G s ω ≤ K * (D s ω
      + (1 + √(∑ j, Z s ω j ^ 2) + √(∑ j, ζ s ω j ^ 2)) * √(∑ j, ζ s ω j ^ 2)) + φ s ω)
    (hφ2 : CondIntegralLE ℱ μ T φ m) (hφ2' : CondIntegralLE ℱ μ T φ' m')
    (hT : ∀ᵐ ω ∂μ, D T ω ≤ η)
    (hk : k = K ^ 2 + 4 * K + 2) (hU : U = Real.exp (k * (2 * R)))
    (hn : (K * L + 1) * (U + K ^ 2 + 2 * K + 2) ≤ n)
    (hC : C₀ = Real.exp ((U * K + (n + 3) * K + (n + 3) * K ^ 2 / 2) * T) * Real.exp (U / k))
    (hDS : ∀ᵐ ω ∂μ, ∀ t ≤ T, D t ω ≤ S) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, max (D t ω) 0 ^ (n + 3)
      ≤ C₀ * (η ^ (n + 3) + ((n + 3) * S ^ (n + 2) * m + S ^ (n + 3) * U * m')) := by
  have hT0 := T.coe_nonneg
  have hk0 : 0 < k := by rw [hk]; positivity
  have hU0 : 0 < U := hU ▸ Real.exp_pos _
  let W : ℝ := Real.exp (U / k)
  have hW : 0 < W := Real.exp_pos _
  let g (x : ℝ) : ℝ := max x 0 ^ (n + 3)
  let w (y : ℝ) : ℝ := Real.exp (Real.exp (k * (y + R)) / k)
  have hw : ContDiff ℝ 2 w := by fun_prop
  have hwd1 : deriv w = fun y ↦ Real.exp (k * (y + R)) * w y := by
    ext y
    have h : HasDerivAt (fun y : ℝ ↦ k * (y + R)) (k * 1) y :=
      ((hasDerivAt_id y).add_const R).const_mul k
    rw [(h.exp.div_const k).exp.deriv]
    simp only [w]
    field_simp
  have hwd2 : deriv (deriv w)
      = fun y ↦ (k * Real.exp (k * (y + R)) + Real.exp (k * (y + R)) ^ 2) * w y := by
    rw [hwd1]
    ext y
    have h : HasDerivAt (fun y : ℝ ↦ k * (y + R)) (k * 1) y :=
      ((hasDerivAt_id y).add_const R).const_mul k
    rw [(h.exp.fun_mul (h.exp.div_const k).exp).deriv]
    simp only [w]
    field_simp
  -- the values of the weight
  have hw1 {y : ℝ} (hy : |y| ≤ R) : 1 ≤ Real.exp (k * (y + R)) :=
    Real.one_le_exp (mul_nonneg hk0.le (by linarith [(abs_le.1 hy).1]))
  have hw2 {y : ℝ} (hy : |y| ≤ R) : Real.exp (k * (y + R)) ≤ U := by
    rw [hU]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hy).2]) hk0.le)
  have hw3 (y : ℝ) : 1 ≤ w y := Real.one_le_exp (by positivity)
  have hw4 {y : ℝ} (hy : |y| ≤ R) : w y ≤ W :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (hw2 hy) hk0.le)
  -- the quadratic form of the drift is nonnegative. Here `x = D⁺`, `a = |ζ|`, `b = |Z|`,
  -- `c = ζ · Z`, and `u` and `k u + u²` are the two derivatives of `w`, divided by `w`, at `Y`
  have hquad {u x a b c G H φ φ' : ℝ} (hu1 : 1 ≤ u) (huU : u ≤ U) (hx : 0 ≤ x) (hxL : x ≤ L)
      (hc : |c| ≤ a * b) (hG : G ≤ K * (x + (1 + b + a) * a) + φ) (hH : H ≤ K * (1 + b ^ 2) + φ') :
      0 ≤ (U * K + (n + 3) * K + (n + 3) * K ^ 2 / 2) * x ^ 2 + (n + 3) * x * φ + x ^ 2 * u * φ'
        + (x ^ 2 * (-(u * H) + (k * u + u ^ 2) * b ^ 2 / 2) - (n + 3) * x * G
          + (n + 3) * ((n + 3) - 1) * a ^ 2 / 2 + (n + 3) * x * u * c) := by
    have hL : 0 ≤ L := hx.trans hxL
    have hu0 : 0 ≤ u := zero_le_one.trans hu1
    have hP : (2 * K * L + 2) * (U + K ^ 2 + 2 * K + 2) ≤ 2 * (n + 3 : ℝ) := by linarith
    have hP0 : (0 : ℝ) ≤ n + 3 := by positivity
    generalize (n + 3 : ℝ) = P at *
    have h1 : 0 ≤ x ^ 2 * u * (K * (1 + b ^ 2) + φ' - H) :=
      mul_nonneg (by positivity) (sub_nonneg.2 hH)
    have h2 : 0 ≤ P * x * (K * (x + (1 + b + a) * a) + φ - G) :=
      mul_nonneg (by positivity) (sub_nonneg.2 hG)
    have h3 : 0 ≤ P * x * u * (c + a * b) :=
      mul_nonneg (by positivity) (by linarith [neg_abs_le c])
    have h4 : 0 ≤ (U - u) * K * x ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.2 huU) hK) (sq_nonneg _)
    have h5 : 0 ≤ P * K * (L - x) * a ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hxL)) (sq_nonneg _)
    have h6 : 0 ≤ P * (K * x - a) ^ 2 / 2 := by positivity
    let V : ℝ := (k - 2 * K) * u + u ^ 2
    have hV : 0 < V := by
      have : 0 ≤ (k - 2 * K) * u := mul_nonneg (by rw [hk]; nlinarith) hu0
      have : 0 < u ^ 2 := by positivity
      linarith
    have h7 : P * (K + u) ^ 2 ≤ (P - (2 * K * L + 2)) * V := by
      have h8 : (2 * K * L + 2) * (u ^ 2 + (K ^ 2 + 2 * K + 2) * u) ≤ 2 * P * u := by
        calc (2 * K * L + 2) * (u ^ 2 + (K ^ 2 + 2 * K + 2) * u)
          _ = (2 * K * L + 2) * (u + K ^ 2 + 2 * K + 2) * u := by ring
          _ ≤ (2 * K * L + 2) * (U + K ^ 2 + 2 * K + 2) * u := by gcongr
          _ ≤ 2 * P * u := by gcongr
      have h9 : 0 ≤ P * K ^ 2 * (u - 1) := mul_nonneg (by positivity) (sub_nonneg.2 hu1)
      simp only [V, hk]
      linarith
    have h8 : 0 ≤ P * (P - (2 * K * L + 2)) * a ^ 2 - 2 * P * (K + u) * a * (x * b)
        + V * (x * b) ^ 2 := by
      refine nonneg_of_mul_nonneg_right (a := V) ?_ hV
      have h9 : 0 ≤ P * ((P - (2 * K * L + 2)) * V - P * (K + u) ^ 2) * a ^ 2 :=
        mul_nonneg (mul_nonneg hP0 (sub_nonneg.2 h7)) (sq_nonneg _)
      linarith [sq_nonneg (V * (x * b) - P * (K + u) * a)]
    simp only [V] at h8
    linarith
  obtain ⟨h1, h1'⟩ := hD.comp h0 hBc (contDiff_two_max_zero_pow n)
  obtain ⟨h2, h2'⟩ := hY.comp h0 hBc hw
  have hX := h1.mul hBc h0 h2
  have hg0 (x : ℝ) : 0 ≤ g x := by positivity
  have hgS {x : ℝ} (hx : x ≤ S) : max x 0 ≤ S := max_le hx hS
  let κ : ℝ≥0 := ⟨U * K + (n + 3) * K + (n + 3) * K ^ 2 / 2, by positivity⟩
  let M : ℝ≥0 := ⟨(n + 3) * S ^ (n + 2) * W * m + S ^ (n + 3) * U * W * m', by positivity⟩
  let E : ℝ≥0 := ⟨η ^ (n + 3) * W, by positivity⟩
  obtain ⟨c1, hc1, hgc⟩ := hD.exists_abs_comp_le
    ((contDiff_two_max_zero_pow n).continuous_deriv (by norm_num))
  obtain ⟨c2, hc2, hwc⟩ := hY.exists_abs_comp_le (hw.continuous_deriv (by norm_num))
  have h3 := hX.ae_forall_le_of_drift h0 hBc (fun j ↦ ?_) (C := S ^ (n + 3) * W) (κ := κ) (m := M)
    (η := E) (q := fun s ω ↦ (n + 3) * S ^ (n + 2) * W * φ s ω + S ^ (n + 3) * U * W * φ' s ω + 0)
    ?_ ?_ ?_ ?_
  · filter_upwards [h3] with ω h4 t ht
    refine (le_mul_of_one_le_right (hg0 _) (hw3 (Y t ω))).trans ((h4 t ht).trans_eq ?_)
    change (η ^ (n + 3) * W + ((n + 3) * S ^ (n + 2) * W * m + S ^ (n + 3) * U * W * m'))
      * Real.exp ((U * K + (n + 3) * K + (n + 3) * K ^ 2 / 2) * T) = _
    rw [hC]
    ring
  · refine lintegral_sq_ne_top_of_le (C := S ^ (n + 3) * c2 + W * c1) hY.meas hY.sq hD.sq ?_
    filter_upwards [hgc, hwc, ae_ae_of_forall_le hY.bdd, ae_ae_of_forall_le hDS] with ω h4 h5 h6 h7
    filter_upwards [h4, h5, h6, h7] with s h12 h13 h8 h9
    have h10 : |g (D s ω)| ≤ S ^ (n + 3) := by
      rw [abs_of_nonneg (hg0 _)]
      exact pow_le_pow_left₀ (le_max_right _ _) (hgS h9) _
    have h11 : |w (Y s ω)| ≤ W := by
      rw [abs_of_nonneg (zero_le_one.trans (hw3 _))]
      exact hw4 h8
    have h14 : |Z s ω j| ≤ ‖Z s ω‖ := norm_le_pi_norm (Z s ω) j
    have h15 : |ζ s ω j| ≤ ‖ζ s ω‖ := norm_le_pi_norm (ζ s ω) j
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    calc _ ≤ S ^ (n + 3) * (c2 * ‖Z s ω‖) + W * (c1 * ‖ζ s ω‖) := by gcongr
      _ ≤ S ^ (n + 3) * (c2 * (‖ζ s ω‖ + ‖Z s ω‖)) + W * (c1 * (‖ζ s ω‖ + ‖Z s ω‖)) := by
        gcongr
        · exact le_add_of_nonneg_left (norm_nonneg _)
        · exact le_add_of_nonneg_right (norm_nonneg _)
      _ = _ := by ring
  · filter_upwards [hDS, hY.bdd] with ω h4 h5 t ht
    refine ⟨mul_nonneg (hg0 _) (zero_le_one.trans (hw3 _)), ?_⟩
    exact mul_le_mul (pow_le_pow_left₀ (le_max_right _ _) (hgS (h4 t ht)) _) (hw4 (h5 t ht))
      (zero_le_one.trans (hw3 _)) (by positivity)
  · filter_upwards [hF, hG, ae_ae_of_forall_le hD.bdd, ae_ae_of_forall_le hY.bdd,
      ae_ae_of_forall_le hDS] with ω h4 h5 h6 h7 h8
    filter_upwards [h4, h5, h6, h7, h8] with s h9 h10 h11 h12 h13
    simp only [deriv_deriv_max_zero_pow, hwd2]
    simp only [deriv_max_zero_pow (n + 1), hwd1, w]
    change 0 ≤ (U * K + (n + 3) * K + (n + 3) * K ^ 2 / 2) * _ + _ + _
    have hu1 := hw1 h12
    have huU := hw2 h12
    have hwW := hw4 h12
    have hw0 := hw3 (Y s ω)
    dsimp only [w] at hwW hw0
    set u : ℝ := Real.exp (k * (Y s ω + R))
    set v : ℝ := Real.exp (u / k)
    have hxS := hgS h13
    have hx0 : 0 ≤ max (D s ω) 0 := le_max_right _ _
    have hφs := hφ s ω
    have hφs' := hφ' s ω
    have hq : ((n : ℝ) + 3) * max (D s ω) 0 ^ (n + 2) * v * φ s ω
        + max (D s ω) 0 ^ (n + 3) * u * v * φ' s ω
        ≤ (n + 3) * S ^ (n + 2) * W * φ s ω + S ^ (n + 3) * U * W * φ' s ω := by gcongr
    refine le_trans ?_ (add_le_add_left (add_le_add_right (hq.trans_eq (add_zero _).symm) _) _)
    have hsum : ∑ j, (n + 1 + 2 : ℝ) * max (D s ω) 0 ^ (n + 1 + 1) * ζ s ω j * (u * v * Z s ω j)
        = (n + 3) * max (D s ω) 0 ^ (n + 2) * (u * v) * ∑ j, ζ s ω j * Z s ω j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    push_cast
    rw [hsum]
    rcases le_or_gt (D s ω) 0 with h14 | h14
    · rw [max_eq_right h14]
      simp
    have ha : 0 ≤ ∑ j, ζ s ω j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hb : 0 ≤ ∑ j, Z s ω j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hc : |∑ j, ζ s ω j * Z s ω j| ≤ √(∑ j, ζ s ω j ^ 2) * √(∑ j, Z s ω j ^ 2) := by
      rw [← Real.sqrt_mul ha, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    have h15 := hquad (H := F s ω) (φ' := φ' s ω) hu1 huU h14.le ((le_abs_self _).trans h11) hc
      (h10 h14) (by rw [Real.sq_sqrt hb]; exact h9)
    rw [Real.sq_sqrt ha, Real.sq_sqrt hb] at h15
    rw [max_eq_left h14.le]
    have h16 : 0 ≤ v * D s ω ^ (n + 1) := by positivity
    refine (mul_nonneg h16 h15).trans_eq ?_
    ring
  · exact (CondIntegralLE.of_le_add hφ2 hφ2' hφm hm hm' (by positivity) (by positivity) le_rfl
      (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ le_rfl)).mono
      (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ le_rfl) (by
        simp only [zero_mul, add_zero]
        exact le_rfl)
  · filter_upwards [hT, hY.bdd] with ω h4 h5
    exact mul_le_mul (pow_le_pow_left₀ (le_max_right _ _) (max_le h4 hη) _) (hw4 (h5 T le_rfl))
      (zero_le_one.trans (hw3 _)) (by positivity)

/-- **The main estimate, on one side.** Let `|Y| ≤ R` and `|D| ≤ L` be Itô processes with
`F ≤ K (1 + |Z|²) + φ'`, and `G ≤ K (D + (1 + |Z| + |ζ|) |ζ|) + φ` where `D > 0`. Let `m` and `m'`
bound the conditional means of `∫ φ` and `∫ φ'`, with `C m' ≤ 1` for `C = quadraticConst K R L T`.
If `D_T ≤ η`, then `D ≤ C (η + m)` on `[0, T]`, almost surely. -/
theorem IsBoundedItoProcess.le_of_quadratic (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {Y F D G φ φ' : ℝ≥0 → Ω → ℝ} {Z ζ : ℝ≥0 → Ω → J → ℝ} {K R L m m' η : ℝ}
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hm : 0 ≤ m) (hm' : 0 ≤ m') (hη : 0 ≤ η)
    (hY : IsBoundedItoProcess hB T Y F Z R) (hD : IsBoundedItoProcess hB T D G ζ L)
    (hφ : ∀ s ω, 0 ≤ φ s ω) (hφ' : ∀ s ω, 0 ≤ φ' s ω) (hφm : Measurable (Function.uncurry φ))
    (hF : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, F s ω ≤ K * (1 + ∑ j, Z s ω j ^ 2) + φ' s ω)
    (hG : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, 0 < D s ω → G s ω ≤ K * (D s ω
      + (1 + √(∑ j, Z s ω j ^ 2) + √(∑ j, ζ s ω j ^ 2)) * √(∑ j, ζ s ω j ^ 2)) + φ s ω)
    (hφ2 : CondIntegralLE ℱ μ T φ m) (hφ2' : CondIntegralLE ℱ μ T φ' m')
    (hc : quadraticConst K R L T * m' ≤ 1) (hT : ∀ᵐ ω ∂μ, D T ω ≤ η) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, D t ω ≤ quadraticConst K R L T * (η + m) := by
  have hT0 := T.coe_nonneg
  -- the least nonnegative upper bound of `D`
  obtain ⟨S, hS, hDS, hSm⟩ : ∃ S, 0 ≤ S ∧ (∀ᵐ ω ∂μ, ∀ t ≤ T, D t ω ≤ S) ∧
      ∀ S', 0 ≤ S' → (∀ᵐ ω ∂μ, ∀ t ≤ T, D t ω ≤ S') → S ≤ S' := by
    let A : Set ℝ := {S | 0 ≤ S ∧ ∀ᵐ ω ∂μ, ∀ t ≤ T, D t ω ≤ S}
    have hA : A.Nonempty := ⟨max L 0, le_max_right _ _, hD.bdd.mono fun ω h1 t ht ↦
      (le_abs_self _).trans ((h1 t ht).trans (le_max_left _ _))⟩
    refine ⟨sInf A, le_csInf hA fun S hS ↦ hS.1, ?_,
      fun S' h0 h1 ↦ csInf_le ⟨0, fun S hS ↦ hS.1⟩ ⟨h0, h1⟩⟩
    have h1 (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ T, D t ω ≤ sInf A + 1 / ((n : ℝ) + 1) := by
      obtain ⟨S, hS, hS'⟩ := exists_lt_of_csInf_lt hA
        (lt_add_of_pos_right (sInf A) (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))
      exact hS.2.mono fun ω h2 t ht ↦ (h2 t ht).trans hS'.le
    filter_upwards [ae_all_iff.2 h1] with ω h2 t ht
    have h3 : Tendsto (fun n : ℕ ↦ sInf A + 1 / ((n : ℝ) + 1)) atTop (𝓝 (sInf A)) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).const_add (sInf A)
    exact ge_of_tendsto' h3 fun n ↦ h2 n t ht
  have h1 := hY.pow_le_of_quadratic h0 hBc hK hm hm' hη hS hD hφ hφ' hφm hF hG hφ2 hφ2' hT rfl rfl
    (n := quadraticPow K R L) (Nat.le_ceil _) rfl hDS
  change ∀ᵐ ω ∂μ, ∀ t ≤ T, max (D t ω) 0 ^ (quadraticPow K R L + 3) ≤ quadraticExp K R L T
    * (η ^ (quadraticPow K R L + 3) + ((quadraticPow K R L + 3) * S ^ (quadraticPow K R L + 2) * m
      + S ^ (quadraticPow K R L + 3) * quadraticRate K R * m')) at h1
  have hU := one_le_quadraticRate hK hR
  have hC := one_le_quadraticExp (L := L) hK hR hT0
  have hc1 := one_le_quadraticConst (L := L) hK hR hT0
  suffices h : S ≤ quadraticConst K R L T * (η + m) from
    hDS.mono fun ω h2 t ht ↦ (h2 t ht).trans h
  by_contra! h2
  rw [quadraticConst] at hc h2 hc1
  set n := quadraticPow K R L
  set U := quadraticRate K R
  set C := quadraticExp K R L T
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hηS : η ≤ S := by
    refine le_trans ?_ h2.le
    exact (le_add_of_nonneg_right hm).trans (le_mul_of_one_le_left (add_nonneg hη hm) hc1)
  have hS0 : 0 < S := lt_of_le_of_lt (by positivity) h2
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  let r : ℝ := C * (η ^ (n + 3) + ((n + 3) * S ^ (n + 2) * m + S ^ (n + 3) * U * m'))
  have hr0 : 0 ≤ r := by positivity
  have hr : r < S ^ (n + 3) := by
    have h3 : η ^ (n + 3) ≤ η * S ^ (n + 2) := by
      rw [pow_succ']
      gcongr
    have h4 : C * U * m' ≤ 1 / 2 := by
      have h5 : 0 ≤ C * U * m' * (n + 2) := by positivity
      linarith
    have h5 : C * η + C * (n + 3) * m < S / 2 := by
      have h6 : 0 ≤ C * η * (U * (n + 3) - 1) :=
        mul_nonneg (by positivity) (by nlinarith)
      have h7 : 0 ≤ C * (n + 3) * m * (U - 1) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    calc r ≤ C * (η * S ^ (n + 2) + ((n + 3) * S ^ (n + 2) * m + S ^ (n + 3) * U * m')) := by
          simp only [r]
          gcongr
      _ = S ^ (n + 2) * (C * η + C * (n + 3) * m) + S ^ (n + 3) * (C * U * m') := by ring
      _ < S ^ (n + 2) * (S / 2) + S ^ (n + 3) * (1 / 2) :=
          add_lt_add_of_lt_of_le (by gcongr) (by gcongr)
      _ = _ := by ring
  have hs : (r ^ (((n + 3 : ℕ) : ℝ)⁻¹)) ^ (n + 3) = r := Real.rpow_inv_natCast_pow hr0 (by omega)
  have hs0 : 0 ≤ r ^ (((n + 3 : ℕ) : ℝ)⁻¹) := Real.rpow_nonneg hr0 _
  have h3 := hSm _ hs0 (h1.mono fun ω h4 t ht ↦ (le_max_left _ _).trans
    (le_of_pow_le_pow_left₀ (by omega : n + 3 ≠ 0) hs0 ((h4 t ht).trans_eq hs.symm)))
  exact absurd (pow_le_pow_left₀ hS h3 (n + 3)) (not_le.2 (hs.trans_lt hr))

/-- The bound of the conditional energy of a process with `|Y| ≤ R` and `F ≤ K (1 + |Z|²) + φ`, if
the conditional means of `∫ φ` are at most `1`. -/
def quadraticBMO (K R T : ℝ) : ℝ :=
  Real.exp ((2 * K + 2) * (2 * R)) * (1 + (2 * K + 2) * (1 + K * T))

/-- The factor of the squared sup bound in the energy of a small process. -/
def quadraticEnergy (K R T : ℝ) : ℝ :=
  6 + (4 * K + 16 * K ^ 2) * T + 16 * K ^ 2 * quadraticBMO K R T

/-- **The main estimate, on both sides.** As in `IsBoundedItoProcess.le_of_quadratic`, with a bound
for `|G|` and with `|D_T| ≤ η`. Then `|D| ≤ S` on `[0, T]` for `S = C (η + m)`, and if `8 K S ≤ 1`,
the conditional means of `∫ |ζ|²` are at most `quadraticEnergy K R T · S²`. -/
theorem IsBoundedItoProcess.abs_le_of_quadratic (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {Y F D G φ φ' : ℝ≥0 → Ω → ℝ} {Z ζ : ℝ≥0 → Ω → J → ℝ} {K R L m m' η : ℝ}
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hm : 0 ≤ m) (hm' : 0 ≤ m') (hη : 0 ≤ η)
    (hY : IsBoundedItoProcess hB T Y F Z R) (hD : IsBoundedItoProcess hB T D G ζ L)
    (hφ : ∀ s ω, 0 ≤ φ s ω) (hφ' : ∀ s ω, 0 ≤ φ' s ω) (hφm : Measurable (Function.uncurry φ))
    (hF : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, F s ω ≤ K * (1 + ∑ j, Z s ω j ^ 2) + φ' s ω)
    (hG : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, |G s ω| ≤ K * (|D s ω|
      + (1 + √(∑ j, Z s ω j ^ 2) + √(∑ j, ζ s ω j ^ 2)) * √(∑ j, ζ s ω j ^ 2)) + φ s ω)
    (hφ2 : CondIntegralLE ℱ μ T φ m) (hφ2' : CondIntegralLE ℱ μ T φ' m')
    (hc : quadraticConst K R L T * m' ≤ 1) (hT : ∀ᵐ ω ∂μ, |D T ω| ≤ η) :
    IsBoundedItoProcess hB T D G ζ (quadraticConst K R L T * (η + m)) ∧
    (8 * K * (quadraticConst K R L T * (η + m)) ≤ 1 →
      CondIntegralLE ℱ μ T (fun s ω ↦ ∑ j, ζ s ω j ^ 2)
        (quadraticEnergy K R T * (quadraticConst K R L T * (η + m)) ^ 2)) := by
  have hT0 := T.coe_nonneg
  have hc1 := one_le_quadraticConst (L := L) hK hR hT0
  have h1 := hY.le_of_quadratic h0 hBc hK hR hm hm' hη hD hφ hφ' hφm hF
    (hG.mono fun ω h1 ↦ h1.mono fun s h2 h3 ↦ (le_abs_self _).trans
      (by rwa [abs_of_pos h3] at h2)) hφ2 hφ2' hc
    (hT.mono fun ω h ↦ (le_abs_self _).trans h)
  have h2 := hY.le_of_quadratic h0 hBc hK hR hm hm' hη (hD.neg hBc) hφ hφ' hφm hF
    (hG.mono fun ω h1 ↦ h1.mono fun s h2 h3 ↦ (neg_le_abs _).trans (by
      rw [← abs_neg (D s ω), abs_of_pos h3] at h2
      simpa only [Pi.neg_apply, neg_sq] using h2)) hφ2 hφ2' hc
    (hT.mono fun ω h ↦ (neg_le_abs _).trans h)
  have h3 : IsBoundedItoProcess hB T D G ζ (quadraticConst K R L T * (η + m)) :=
    { hD with
      bdd := by
        filter_upwards [h1, h2] with ω h3 h4 t ht
        exact abs_le.2 ⟨by linarith [h4 t ht], h3 t ht⟩ }
  refine ⟨h3, fun h4 ↦ ?_⟩
  have hS : 0 ≤ quadraticConst K R L T * (η + m) := by positivity
  have hm1 : m' ≤ 1 := (le_mul_of_one_le_left hm' hc1).trans hc
  have hβ : 0 ≤ quadraticBMO K R T := by unfold quadraticBMO; positivity
  refine h3.condIntegralLE_sq_of_small h0 hBc hK hS hβ h4 hY.meas hG
    ((hY.condIntegralLE_sq h0 hBc hK hm' hφ' hF hφ2').mono
      (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ le_rfl) ?_)
    (hφ2.mono (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ le_rfl) ?_)
  · unfold quadraticBMO
    gcongr
  · exact (le_add_of_nonneg_left hη).trans (le_mul_of_one_le_left (add_nonneg hη hm) hc1)

end MathFinLib
