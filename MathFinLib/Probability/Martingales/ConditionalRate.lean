/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.MartingaleSetIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The drift of a process from its conditional rate

Let `Y` be an adapted integrable process whose conditional increments
`E[Y_{t+δ} - Y_t | 𝓕_t]` are at most `C δ` in `L¹`, and suppose that `δ⁻¹ E[Y_{t+δ} - Y_t | 𝓕_t]`
tends to `a_t` in `L¹` as `δ ↓ 0`, at every `t > 0`. Then `Y_t - ∫₀ᵗ a_u du` is a martingale.

This finds the drift of a value process without Itô's formula: no derivative of the value in space
is taken, and the rate may jump. For a supermartingale it is the classical construction of the
Doob–Meyer compensator from the quotients `δ⁻¹ (Y_t - E[Y_{t+δ} | 𝓕_t])`, in the case where they
converge at each time.

## Main results

* `stronglyMeasurable_min_of_isStronglyProgressive`: a strongly progressive process stopped at `t`
  is jointly measurable in the sample and time, for the information at `t`.
* `stronglyAdapted_integral_of_isStronglyProgressive`: the time integral `∫₀ᵗ a_u du` of a strongly
  progressive process is adapted.
* `integrable_and_eLpNorm_le_of_condExp_rate`: the conditional rate is integrable.
* `martingale_sub_integral_of_condExp_rate`: a process with conditional rate `a` is a martingale
  plus `∫₀ᵗ a_u du`.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §1.4, for the Doob–Meyer decomposition

## Tags

Doob–Meyer decomposition, compensator, conditional rate, approximate Laplacian, drift, martingale,
MSC 60G44, MSC 60G07
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace MathFinLib

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- A strongly progressive process, stopped in time at `t`, is jointly strongly measurable in the
sample and real time, for the information at `t`. -/
theorem stronglyMeasurable_min_of_isStronglyProgressive [TopologicalSpace E] {a : ℝ≥0 → Ω → E}
    (ha : IsStronglyProgressive 𝓕 a) (t : ℝ≥0) :
    StronglyMeasurable[(𝓕 t).prod inferInstance]
      fun p : Ω × ℝ ↦ a (min p.2.toNNReal t) p.1 := by
  have h := ha t
  let : MeasurableSpace Ω := 𝓕 t
  exact h.comp_measurable (g := fun p : Ω × ℝ ↦
      ((⟨min p.2.toNNReal t, min_le_right _ _⟩ : Iic t), p.1))
    (((measurable_snd.real_toNNReal.min measurable_const).subtype_mk).prodMk measurable_fst)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The time integral of a strongly progressive process is adapted.** Where the path is not
integrable on `[0, t]` the integral is `0` by convention, and the statement still holds. -/
theorem stronglyAdapted_integral_of_isStronglyProgressive {a : ℝ≥0 → Ω → E}
    (ha : IsStronglyProgressive 𝓕 a) :
    StronglyAdapted 𝓕 fun t ω ↦ ∫ u in (0 : ℝ)..t, a u.toNNReal ω := by
  intro t
  have hm := stronglyMeasurable_min_of_isStronglyProgressive ha t
  have he : (fun ω ↦ ∫ u in (0 : ℝ)..t, a u.toNNReal ω) =
      fun ω ↦ ∫ u in Ioc (0 : ℝ) t, a (min u.toNNReal t) ω := by
    funext ω
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    simp only [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hu.2)]
  change StronglyMeasurable[𝓕 t] fun ω ↦ ∫ u in (0 : ℝ)..t, a u.toNNReal ω
  rw [he]
  let : MeasurableSpace Ω := 𝓕 t
  exact hm.integral_prod_right'

variable {Y a : ℝ≥0 → Ω → E} {C : ℝ≥0}

/-- **A conditional rate is in `L¹`.** If `‖E[Y_{t+δ} - Y_t | 𝓕_t]‖₁ ≤ C δ` and
`δ⁻¹ E[Y_{t+δ} - Y_t | 𝓕_t] → a_t` in `L¹` as `δ ↓ 0`, then `a_t` is integrable and
`‖a_t‖₁ ≤ C`. -/
theorem integrable_and_eLpNorm_le_of_condExp_rate
    (hlip : ∀ t δ : ℝ≥0, eLpNorm (P[Y (t + δ) - Y t | 𝓕 t]) 1 P ≤ C * δ) {t : ℝ≥0}
    (hrate : Tendsto (fun δ : ℝ≥0 ↦
      eLpNorm ((δ : ℝ)⁻¹ • P[Y (t + δ) - Y t | 𝓕 t] - a t) 1 P) (𝓝[>] 0) (𝓝 0)) :
    Integrable (a t) P ∧ eLpNorm (a t) 1 P ≤ C := by
  have hq (δ : ℝ≥0) (hδ : 0 < δ) : eLpNorm ((δ : ℝ)⁻¹ • P[Y (t + δ) - Y t | 𝓕 t]) 1 P ≤ C := by
    rw [eLpNorm_const_smul]
    calc _ ≤ ‖(δ : ℝ)⁻¹‖ₑ * (C * δ) := by gcongr; exact hlip t δ
      _ = C := by
        rw [eNorm_inv (by exact_mod_cast hδ.ne'), Real.eNorm_eq_ofReal δ.coe_nonneg,
          ENNReal.ofReal_coe_nnreal, mul_comm (C : ℝ≥0∞), ← mul_assoc,
          ENNReal.inv_mul_cancel (by exact_mod_cast hδ.ne') ENNReal.coe_ne_top, one_mul]
  have hb : eLpNorm (a t) 1 P ≤ C := by
    refine ge_of_tendsto (by simpa using hrate.const_add (C : ℝ≥0∞)) ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    calc eLpNorm (a t) 1 P = eLpNorm ((δ : ℝ)⁻¹ • P[Y (t + δ) - Y t | 𝓕 t] -
          ((δ : ℝ)⁻¹ • P[Y (t + δ) - Y t | 𝓕 t] - a t)) 1 P := by rw [sub_sub_cancel]
      _ ≤ _ := (eLpNorm_sub_le le_rfl).trans
          (by gcongr; exact hq δ hδ)
  exact ⟨memLp_one_iff_integrable.mp (memLp_iff.mpr (hb.trans_lt ENNReal.coe_lt_top)), hb⟩

/-- **A process with a conditional rate is a martingale plus the integral of the rate.** On a finite
measure space let `Y` be adapted and integrable with `‖E[Y_{t+δ} - Y_t | 𝓕_t]‖₁ ≤ C δ`, and let
`a` be strongly progressive with `δ⁻¹ E[Y_{t+δ} - Y_t | 𝓕_t] → a_t` in `L¹` as `δ ↓ 0`, for every
`t > 0`. Then `Y_t - ∫₀ᵗ a_u du` is a martingale. Nothing is asked of the paths of `Y` or of `a`,
and nothing at `t = 0`. -/
theorem martingale_sub_integral_of_condExp_rate [CompleteSpace E] [IsFiniteMeasure P]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ t, Integrable (Y t) P) (ha : IsStronglyProgressive 𝓕 a)
    (hlip : ∀ t δ : ℝ≥0, eLpNorm (P[Y (t + δ) - Y t | 𝓕 t]) 1 P ≤ C * δ)
    (hrate : ∀ t : ℝ≥0, 0 < t → Tendsto (fun δ : ℝ≥0 ↦
      eLpNorm ((δ : ℝ)⁻¹ • P[Y (t + δ) - Y t | 𝓕 t] - a t) 1 P) (𝓝[>] 0) (𝓝 0)) :
    Martingale (fun t ω ↦ Y t ω - ∫ u in (0 : ℝ)..t, a u.toNNReal ω) 𝓕 P := by
  have ham (t : ℝ≥0) : StronglyMeasurable (a t) := (ha.stronglyAdapted t).mono (𝓕.le t)
  have hai (t : ℝ≥0) (ht : 0 < t) := integrable_and_eLpNorm_le_of_condExp_rate hlip (hrate t ht)
  -- the rate is integrable on `(0, t] × Ω`
  have hprod (t : ℝ≥0) : Integrable (fun p : ℝ × Ω ↦ a p.1.toNNReal p.2)
      ((volume.restrict (Ioc (0 : ℝ) t)).prod P) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × Ω ↦ a p.1.toNNReal p.2)
        ((volume.restrict (Ioc (0 : ℝ) t)).prod P) := by
      have h : StronglyMeasurable fun p : Ω × ℝ ↦ a (min p.2.toNNReal t) p.1 :=
        (stronglyMeasurable_min_of_isStronglyProgressive ha t).mono
          (sup_le_sup (MeasurableSpace.comap_mono (𝓕.le t)) le_rfl)
      refine ⟨_, h.comp_measurable measurable_swap, ?_⟩
      have hmem : ∀ᵐ p : ℝ × Ω ∂(volume.restrict (Ioc (0 : ℝ) t)).prod P, p.1 ∈ Ioc (0 : ℝ) t :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hmem] with p hp
      simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap,
        min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hp.2)]
    refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact (hai _ (Real.toNNReal_pos.mpr hu.1)).1
    · refine .of_bound hm.norm.integral_prod_right' C ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      obtain ⟨hi, hb⟩ := hai _ (Real.toNNReal_pos.mpr hu.1)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable,
        ← eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable]
      exact ENNReal.toReal_le_coe_of_le_coe hb
  have hII (t : ℝ≥0) : Integrable (fun ω ↦ ∫ u in (0 : ℝ)..t, a u.toNNReal ω) P := by
    simp only [intervalIntegral.integral_of_le t.coe_nonneg]
    exact (hprod t).integral_prod_right
  refine martingale_iff_setIntegral_eq.mpr
    ⟨fun t ↦ (hY t).sub (stronglyAdapted_integral_of_isStronglyProgressive ha t),
      fun t ↦ (hint t).sub (hII t), fun s t hst A hA ↦ ?_⟩
  -- the increment of the set integrals of `Y` is that of the integral of the rate
  have hstep (u v : ℝ≥0) (hsu : s ≤ u) (huv : u ≤ v) :
      ∫ ω in A, Y v ω ∂P - ∫ ω in A, Y u ω ∂P = ∫ ω in A, (P[Y v - Y u | 𝓕 u]) ω ∂P := by
    rw [setIntegral_condExp (𝓕.le u) ((hint v).sub (hint u)) (𝓕.mono hsu _ hA)]
    exact (integral_sub (hint v).integrableOn (hint u).integrableOn).symm
  have hdiff (u v : ℝ≥0) (hsu : s ≤ u) (huv : u ≤ v) :
      ‖∫ ω in A, Y v ω ∂P - ∫ ω in A, Y u ω ∂P‖ ≤ C * ((v : ℝ) - u) := by
    obtain ⟨δ, rfl⟩ := exists_add_of_le huv
    rw [hstep _ _ hsu huv]
    calc _ ≤ ∫ ω in A, ‖(P[Y (u + δ) - Y u | 𝓕 u]) ω‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, ‖(P[Y (u + δ) - Y u | 𝓕 u]) ω‖ ∂P :=
        setIntegral_le_integral integrable_condExp.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
      _ ≤ _ := by
        rw [integral_norm_eq_lintegral_eNorm integrable_condExp.aestronglyMeasurable,
          ← eLpNorm_one_eq_lintegral_eNorm integrable_condExp.aestronglyMeasurable,
          NNReal.coe_add, add_sub_cancel_left]
        exact ENNReal.toReal_le_coe_of_le_coe (b := C * δ) (by exact_mod_cast hlip u δ)
  let g : ℝ → E := fun x ↦ ∫ ω in A, Y x.toNNReal ω ∂P
  have hg : ContinuousOn g (Icc (s : ℝ) t) := by
    have hL : LipschitzOnWith C g (Icc (s : ℝ) t) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      wlog hxy : x ≤ y generalizing x y
      · rw [dist_comm, dist_comm x]
        exact this y hy x hx (le_of_not_ge hxy)
      have hx0 : 0 ≤ x := s.coe_nonneg.trans hx.1
      have h := hdiff x.toNNReal y.toNNReal (NNReal.le_toNNReal_of_coe_le hx.1)
        (Real.toNNReal_le_toNNReal hxy)
      rw [Real.coe_toNNReal _ hx0, Real.coe_toNNReal _ (hx0.trans hxy)] at h
      rw [dist_comm, dist_eq_norm, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact h
    exact hL.continuousOn
  have hderiv : ∀ x ∈ Ioo (s : ℝ) t,
      HasDerivWithinAt g (∫ ω in A, a x.toNNReal ω ∂P) (Ioi x) x := by
    intro x hx
    have hx0 : 0 < x := s.coe_nonneg.trans_lt hx.1
    set u := x.toNNReal with hu
    have hux : (u : ℝ) = x := Real.coe_toNNReal _ hx0.le
    have hsu : s ≤ u := NNReal.le_toNNReal_of_coe_le hx.1.le
    have hlim := tendsto_setIntegral_of_L1' (a u)
      (Eventually.of_forall fun δ : ℝ≥0 ↦ (integrable_condExp (m := 𝓕 u) (μ := P)
        (f := Y (u + δ) - Y u)).smul (δ : ℝ)⁻¹) (hrate u (Real.toNNReal_pos.mpr hx0)) A
    rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
    have hmap : Tendsto (fun y : ℝ ↦ (y - x).toNNReal) (𝓝[>] x) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Tendsto (fun y : ℝ ↦ (y - x).toNNReal) (𝓝 x) (𝓝 (x - x).toNNReal) :=
          (continuous_real_toNNReal.comp (continuous_id.sub continuous_const)).tendsto x
        rw [sub_self, Real.toNNReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact Real.toNNReal_pos.mpr (sub_pos.mpr hy)
    refine (hlim.comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hxy : x ≤ y := (mem_Ioi.mp hy).le
    have hy' : u + (y - x).toNNReal = y.toNNReal := by
      rw [hu, ← Real.toNNReal_add hx0.le (sub_nonneg.mpr hxy), add_sub_cancel]
    simp only [Function.comp_apply, Pi.smul_apply]
    rw [integral_smul, ← hstep _ _ hsu le_self_add, hy', Real.coe_toNNReal _ (sub_nonneg.mpr hxy)]
    rfl
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hsub : Ioc (s : ℝ) t ⊆ Ioc (0 : ℝ) t := Ioc_subset_Ioc_left s.coe_nonneg
  have hprodA : Integrable (fun p : ℝ × Ω ↦ a p.1.toNNReal p.2)
      ((volume.restrict (Ioc (s : ℝ) t)).prod (P.restrict A)) :=
    (hprod t).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl)
      Measure.restrict_le_self)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst' hg hderiv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst').mpr hprodA.integral_prod_left)
  have hswap : ∫ u in (s : ℝ)..t, ∫ ω in A, a u.toNNReal ω ∂P =
      ∫ ω in A, (∫ u in (s : ℝ)..t, a u.toNNReal ω) ∂P := by
    simp only [intervalIntegral.integral_of_le hst']
    exact integral_integral_swap (f := fun (u : ℝ) ω ↦ a u.toNNReal ω) hprodA
  have hae : ∀ᵐ ω ∂P, IntegrableOn (fun u : ℝ ↦ a u.toNNReal ω) (Ioc 0 t) :=
    (hprod t).prod_left_ae
  have hsplit : ∫ ω in A, (∫ u in (s : ℝ)..t, a u.toNNReal ω) ∂P =
      ∫ ω in A, (∫ u in (0 : ℝ)..t, a u.toNNReal ω) ∂P -
        ∫ ω in A, (∫ u in (0 : ℝ)..s, a u.toNNReal ω) ∂P := by
    rw [← integral_sub (hII t).integrableOn (hII s).integrableOn]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hae] with ω hω
    refine (intervalIntegral.integral_interval_sub_left ?_ ?_).symm
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mpr hω
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le s.coe_nonneg).mpr
        (hω.mono_set (Ioc_subset_Ioc_right hst'))
  rw [integral_sub (hint s).integrableOn (hII s).integrableOn,
    integral_sub (hint t).integrableOn (hII t).integrableOn]
  rw [hswap, hsplit] at hftc
  simp only [g, Real.toNNReal_coe] at hftc
  rw [sub_eq_sub_iff_sub_eq_sub, ← neg_sub, ← hftc, neg_sub]

end MathFinLib
