/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Martingales.ContinuousMartingaleIntegral
public import MathFinLib.Probability.Martingales.LocalBracket

/-!
# Stopping the `L²` integral against a continuous martingale

Properties of the `L²` integral `∫₀ᵀ H dM` of `ContinuousMartingaleIntegral` which a localisation
argument uses. Stopping `M` at a stopping time only removes mass from the Doléans measure, so an
integrand bounded up to that time is square integrable for the stopped martingale. The integral is
linear in `H`, stopping it at `τ` gives the integral against `M` stopped at `τ`, and beyond the
horizon at which `M` has stopped moving it does not depend on that horizon. The comparisons are
made through terminal values and Doob's `L²` inequality; no covariation of martingales is used.

## Main results

* `ae_eq_of_tendsto_lintegral_iSup`: a limit uniform in time in `L²` is unique.
* `ae_forall_eq_zero_of_martingale_of_terminal`: a continuous martingale stopped at `T` is
  determined by its value at `T`.
* `IsBracket.lintegral_iSup_sq_integralProcess_sub`: Doob's inequality for the integral.
* `IsBracket.tendsto_lintegral_simple_sub`: simple integrands approximate the integral.
* `IsBracket.integralProcess_add`, `IsBracket.integralProcess_smul`: linearity.
* `IsBracket.integralProcess_stopped`: stopping the integral stops the integrator.
* `IsBracket.integralProcess_horizon`: independence of the horizon.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], §3.2

## Tags

stochastic integral, stopping, Doléans measure, Doob inequality, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto.CommonPredictable
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {M A M' A' : ℝ≥0 → Ω → ℝ}

/-! ### Uniform `L²` limits -/

/-- Two continuous adapted processes which are uniform `L²` limits of the same sequence are
indistinguishable. -/
theorem ae_eq_of_tendsto_lintegral_iSup {X : ℕ → ℝ≥0 → Ω → ℝ} {Y Z : ℝ≥0 → Ω → ℝ}
    (hX : ∀ n, StronglyAdapted 𝓕 (X n)) (hXc : ∀ n ω, Continuous fun t ↦ X n t ω)
    (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, Continuous fun t ↦ Y t ω)
    (hZ : StronglyAdapted 𝓕 Z) (hZc : ∀ ω, Continuous fun t ↦ Z t ω)
    (h1 : Tendsto (fun n ↦ ∫⁻ ω, (⨆ t, ‖X n t ω - Y t ω‖ₑ) ^ 2 ∂P) atTop (𝓝 0))
    (h2 : Tendsto (fun n ↦ ∫⁻ ω, (⨆ t, ‖X n t ω - Z t ω‖ₑ) ^ 2 ∂P) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω = Z t ω := by
  have hm := measurable_iSup_enorm_sub hY hZ hYc hZc
  have hle (n : ℕ) : ∫⁻ ω, (⨆ t, ‖Y t ω - Z t ω‖ₑ) ^ 2 ∂P
      ≤ 4 * ∫⁻ ω, (⨆ t, ‖X n t ω - Y t ω‖ₑ) ^ 2 ∂P
        + 4 * ∫⁻ ω, (⨆ t, ‖X n t ω - Z t ω‖ₑ) ^ 2 ∂P := by
    have hmY := (measurable_iSup_enorm_sub (hX n) hY (hXc n) hYc).pow_const 2
    rw [← lintegral_const_mul' _ _ (by norm_num), ← lintegral_const_mul' _ _ (by norm_num),
      ← lintegral_add_left (hmY.const_mul 4)]
    refine lintegral_mono fun ω ↦ ?_
    set a := ⨆ t, ‖X n t ω - Y t ω‖ₑ with ha
    set b := ⨆ t, ‖X n t ω - Z t ω‖ₑ with hb
    have h : (⨆ t, ‖Y t ω - Z t ω‖ₑ) ≤ a + b := iSup_le fun t ↦ by
      have e : Y t ω - Z t ω = (X n t ω - Z t ω) - (X n t ω - Y t ω) := by ring
      rw [e, add_comm a]
      exact eNorm_sub_le.trans (add_le_add (le_iSup (fun t ↦ ‖X n t ω - Z t ω‖ₑ) t)
        (le_iSup (fun t ↦ ‖X n t ω - Y t ω‖ₑ) t))
    have hsq : (a + b) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 := by
      have h4 (c : ℝ≥0∞) : (2 * c) ^ 2 = 4 * c ^ 2 := by
        rw [mul_pow]
        norm_num
      rcases le_total a b with hab | hab
      · refine le_trans ?_ (le_add_self)
        rw [← h4, two_mul]
        exact pow_le_pow_left' (add_le_add hab le_rfl) 2
      · refine le_trans ?_ (le_self_add)
        rw [← h4, two_mul]
        exact pow_le_pow_left' (add_le_add le_rfl hab) 2
    exact (pow_le_pow_left' h 2).trans hsq
  have h0 : ∫⁻ ω, (⨆ t, ‖Y t ω - Z t ω‖ₑ) ^ 2 ∂P = 0 := by
    have h := (ENNReal.Tendsto.const_mul (a := 4) h1 (.inr (by norm_num))).add
      (ENNReal.Tendsto.const_mul (a := 4) h2 (.inr (by norm_num)))
    rw [mul_zero, add_zero] at h
    exact le_antisymm (ge_of_tendsto' h hle) zero_le
  filter_upwards [(lintegral_eq_zero_iff (hm.pow_const 2)).1 h0] with ω hω t
  have hs : (⨆ t, ‖Y t ω - Z t ω‖ₑ) = 0 := pow_eq_zero_iff two_ne_zero |>.1 hω
  exact sub_eq_zero.1 (eNorm_eq_zero.1 (nonpos_iff_eq_zero.1
    ((le_iSup (fun t ↦ ‖Y t ω - Z t ω‖ₑ) t).trans hs.le)))

/-- **Doob's inequality** for a continuous martingale stopped at `T`:
`E[supₜ Dₜ²] ≤ 4 E[D_T²]`. -/
theorem lintegral_iSup_sq_le_of_martingale [IsFiniteMeasure P] {D : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hD : Martingale D 𝓕 P)
    (hDc : ∀ ω, Continuous fun t ↦ D t ω) (hDT : ∀ t ω, D (min t T) ω = D t ω) :
    ∫⁻ ω, (⨆ t, ‖D t ω‖ₑ) ^ 2 ∂P ≤ 4 * ∫⁻ ω, ‖D T ω‖ₑ ^ 2 ∂P := by
  have hsup (ω : Ω) : (⨆ t, ‖D t ω‖ₑ) = ⨆ t ≤ T, ‖D t ω‖ₑ := by
    refine le_antisymm (iSup_le fun t ↦ ?_) (iSup₂_le fun t _ ↦ le_iSup (fun t ↦ ‖D t ω‖ₑ) t)
    rw [← hDT t ω]
    exact le_iSup₂_of_le (min t T) (min_le_right _ _) le_rfl
  have h := hD.lintegral_iSup_le_enorm_rpow_le T (fun ω ↦ (hDc ω).isCadlag.isRightContinuous)
    (p := 2) one_lt_two
  rw [show ((2 : ℝ) / (2 - 1)) ^ (2 : ℝ) = 4 by norm_num, ENNReal.ofReal_ofNat] at h
  simpa only [hsup, ENNReal.rpow_two] using h

/-- A continuous martingale stopped at `T` which vanishes at `T` is indistinguishable from `0`. -/
theorem ae_forall_eq_zero_of_martingale_of_terminal [IsFiniteMeasure P] {D : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} (hD : Martingale D 𝓕 P) (hDc : ∀ ω, Continuous fun t ↦ D t ω)
    (hDT : ∀ t ω, D (min t T) ω = D t ω) (hT : ∀ᵐ ω ∂P, D T ω = 0) :
    ∀ᵐ ω ∂P, ∀ t, D t ω = 0 := by
  have h0 : ∫⁻ ω, (⨆ t, ‖D t ω‖ₑ) ^ 2 ∂P = 0 := by
    refine le_antisymm ((lintegral_iSup_sq_le_of_martingale hD hDc hDT).trans_eq ?_) zero_le
    rw [lintegral_eq_zero_of_ae_eq_zero (hT.mono fun ω hω ↦ by simp [hω]), mul_zero]
  have hm : Measurable fun ω ↦ ⨆ t, ‖D t ω‖ₑ := by
    simpa only [sub_zero] using measurable_iSup_enorm_sub (Y := fun _ _ ↦ 0) hD.stronglyAdapted
      (fun _ ↦ stronglyMeasurable_const) hDc fun _ ↦ continuous_const
  filter_upwards [(lintegral_eq_zero_iff (hm.pow_const 2)).1 h0] with ω hω t
  have hs : (⨆ t, ‖D t ω‖ₑ) = 0 := pow_eq_zero_iff two_ne_zero |>.1 hω
  exact eNorm_eq_zero.1 (nonpos_iff_eq_zero.1 ((le_iSup (fun t ↦ ‖D t ω‖ₑ) t).trans hs.le))

namespace IsBracket

variable (hA : IsBracket 𝓕 P M A)

/-! ### Stopping and the Doléans measure -/

/-- Stopping the bracket makes the Doléans measure smaller. -/
theorem doleans_stopped_le [SFinite P] {τ : Ω → WithTop ℝ≥0}
    (hA' : IsBracket 𝓕 P M' (MeasureTheory.stoppedProcess A τ)) (T : ℝ≥0) :
    hA'.doleans T P ≤ hA.doleans T P := by
  have hpath (ω : Ω) : hA'.pathMeasure T ω ≤ hA.pathMeasure T ω := by
    have key (ν : Measure ℝ≥0) (hν : hA'.pathMeasure T ω = ν) (hle : ν ≤ hA.pathMeasure T ω) :
        hA'.pathMeasure T ω ≤ hA.pathMeasure T ω := hν ▸ hle
    induction h : τ ω using WithTop.recTopCoe with
    | top =>
      refine key _ (Measure.ext_of_Iic _ _ fun x ↦ ?_) le_rfl
      rw [IsCadlagIncreasing.pathMeasure_Iic, IsCadlagIncreasing.pathMeasure_Iic]
      simp only [MeasureTheory.stoppedProcess, h, min_top_right, coe_untopA]
    | coe u =>
      refine key ((hA.pathMeasure T ω).restrict (Iic u))
        (Measure.ext_of_Iic _ _ fun x ↦ ?_) Measure.restrict_le_self
      rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic,
        IsCadlagIncreasing.pathMeasure_Iic,
        IsCadlagIncreasing.pathMeasure_Iic]
      simp only [MeasureTheory.stoppedProcess, h, ← WithTop.coe_min, coe_untopA]
      rw [min_right_comm]
  refine Measure.le_iff.2 fun S hS ↦ ?_
  rw [hA'.doleans_apply T hS, hA.doleans_apply T hS]
  exact lintegral_mono fun ω ↦ hpath ω _

/-- A bracket stopped at `τ` carries no mass after `τ`: a predictable integrand bounded on
`(0, τ]` is bounded almost everywhere. -/
theorem ae_abs_le_doleans_of_stopped [SFinite P] {τ : Ω → WithTop ℝ≥0} (T : ℝ≥0)
    (hstop : ∀ t ω, A t ω = MeasureTheory.stoppedProcess A τ t ω)
    {H : ℝ≥0 × Ω → ℝ} (hH : StronglyMeasurable[𝓕.predictable] H) {c : ℝ}
    (hb : ∀ ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ τ ω → |H (t, ω)| ≤ c) :
    ∀ᵐ z ∂hA.doleans T P, |H z| ≤ c := by
  have hS : MeasurableSet[𝓕.predictable] {z | c < |H z|} :=
    (show Measurable[𝓕.predictable] fun z ↦ |H z| from
      continuous_abs.measurable.comp hH.measurable) measurableSet_Ioi
  have h0 : hA.doleans T P {z | c < |H z|} = 0 := by
    rw [hA.doleans_apply T hS]
    refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun ω ↦ ?_)
    change hA.pathMeasure T ω ((fun t ↦ (t, ω)) ⁻¹' {z | c < |H z|}) = 0
    have hsub : (fun t ↦ (t, ω)) ⁻¹' {z | c < |H z|}
        ⊆ Iic 0 ∪ {t : ℝ≥0 | τ ω < (t : WithTop ℝ≥0)} := by
      intro t ht
      rcases eq_or_ne t 0 with rfl | h0
      · exact .inl (mem_Iic.2 le_rfl)
      change t ∈ Iic 0 ∨ τ ω < (t : WithTop ℝ≥0)
      refine .inr (lt_of_not_ge fun hle ↦ ?_)
      exact not_lt.2 (hb ω t (pos_iff_ne_zero.2 h0) hle) ht
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [IsCadlagIncreasing.pathMeasure_Iic, zero_min, hA.zero, ENNReal.ofReal_zero]
    · induction h : τ ω using WithTop.recTopCoe with
      | top =>
        have e : {t : ℝ≥0 | (⊤ : WithTop ℝ≥0) < t} = ∅ :=
          Set.eq_empty_of_forall_notMem fun t ht ↦
            not_top_lt (show (⊤ : WithTop ℝ≥0) < t by rwa [mem_ofPred_eq] at ht)
        rw [e, measure_empty]
      | coe u =>
        have hcover : {t : ℝ≥0 | (u : WithTop ℝ≥0) < t} = ⋃ n : ℕ, Ioc u (u + n) := by
          ext t
          simp only [mem_ofPred_eq, WithTop.coe_lt_coe, mem_iUnion, mem_Ioc, exists_and_left,
            iff_self_and]
          intro _
          obtain ⟨n, hn⟩ := exists_nat_ge t
          exact ⟨n, hn.trans le_add_self⟩
        rw [hcover]
        refine measure_iUnion_null fun n ↦ ?_
        have hc (v : ℝ≥0) (hv : u ≤ v) : A (min v T) ω = A (min u T) ω := by
          rw [hstop, hstop (min u T)]
          simp only [MeasureTheory.stoppedProcess, h, ← WithTop.coe_min, coe_untopA]
          congr 1
          rw [min_eq_left ((min_le_left u T)), min_right_comm, min_eq_right hv]
        rw [IsCadlagIncreasing.pathMeasure_Ioc, hc _ le_self_add, sub_self, ENNReal.ofReal_zero]
  refine ae_iff.2 ?_
  simpa only [not_le] using h0

/-- A predictable integrand bounded on `(0, τ]` is square integrable for a bracket stopped at
`τ`. -/
theorem memLp_doleans_of_stopped [IsFiniteMeasure P] {τ : Ω → WithTop ℝ≥0} (T : ℝ≥0)
    (hstop : ∀ t ω, A t ω = MeasureTheory.stoppedProcess A τ t ω) (hfin : Integrable (A T) P)
    {H : ℝ≥0 × Ω → ℝ} (hH : StronglyMeasurable[𝓕.predictable] H) {c : ℝ}
    (hb : ∀ ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ τ ω → |H (t, ω)| ≤ c) :
    MemLp H 2 (hA.doleans T P) := by
  have := hA.isFiniteMeasure_doleans T hfin
  exact MemLp.of_bound hH.aestronglyMeasurable c (hA.ae_abs_le_doleans_of_stopped T hstop hH hb)

/-- A bracket which has stopped moving at `T` has the same Doléans measure on every longer
horizon. -/
theorem doleans_eq_of_const [SFinite P] {T T' : ℝ≥0} (hTT' : T ≤ T')
    (hconst : ∀ t ω, A (min t T) ω = A t ω) : hA.doleans T' P = hA.doleans T P := by
  have hpath (ω : Ω) : hA.pathMeasure T' ω = hA.pathMeasure T ω := by
    refine Measure.ext_of_Iic _ _ fun x ↦ ?_
    rw [IsCadlagIncreasing.pathMeasure_Iic, IsCadlagIncreasing.pathMeasure_Iic,
      ← hconst (min x T'), min_assoc,
      min_eq_right hTT']
  refine @Measure.ext _ 𝓕.predictable _ _ fun S hS ↦ ?_
  rw [hA.doleans_apply T' hS, hA.doleans_apply T hS]
  simp only [hpath]

/-! ### The integral under stopping -/

variable [IsProbabilityMeasure P] [𝓕.IsComplete P] (hM : Martingale M 𝓕 P)
  (hL2 : ∀ t, MemLp (M t) 2 P) (T : ℝ≥0) (hc : ∀ ω, Continuous fun t ↦ M t ω)

include hM hL2 hc

/-- **Doob's inequality for the integral**: `E[supₜ (∫₀ᵗ (H − G) dM)²] ≤ 4 ‖H − G‖²`. -/
theorem lintegral_iSup_sq_integralProcess_sub (H G : Lp ℝ 2 (hA.doleans T P)) :
    ∫⁻ ω, (⨆ t, ‖hA.integralProcess hM hL2 T hc H t ω
      - hA.integralProcess hM hL2 T hc G t ω‖ₑ) ^ 2 ∂P ≤ 4 * ENNReal.ofReal (‖H - G‖ ^ 2) := by
  set D : ℝ≥0 → Ω → ℝ := fun t ω ↦ hA.integralProcess hM hL2 T hc H t ω
    - hA.integralProcess hM hL2 T hc G t ω with hD
  have hDm : Martingale D 𝓕 P := (hA.martingale_integralProcess hM hL2 T hc H).sub
    (hA.martingale_integralProcess hM hL2 T hc G)
  have hDc (ω : Ω) : Continuous fun t ↦ D t ω :=
    (hA.continuous_integralProcess hM hL2 T hc H ω).sub
      (hA.continuous_integralProcess hM hL2 T hc G ω)
  have hDT : D T =ᵐ[P] ⇑(hA.integralCLM hL2 T (H - G)) := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (hA.integralCLM hL2 T H) (hA.integralCLM hL2 T G),
      hA.integralProcess_terminal hM hL2 T hc H, hA.integralProcess_terminal hM hL2 T hc G]
      with ω h1 h2 h3
    rw [h1, Pi.sub_apply, ← h2, ← h3]
  have hDL2 : MemLp (D T) 2 P := (Lp.memLp _).ae_eq hDT.symm
  have hnorm : ∫ ω, D T ω ^ 2 ∂P = ‖H - G‖ ^ 2 := by
    rw [← hA.norm_integralCLM hM hL2 T (H - G), ← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hDT.mono fun ω hω ↦ by simp [hω, sq])
  have hlin : ∫⁻ ω, ‖D T ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (‖H - G‖ ^ 2) := by
    rw [← hnorm, ofReal_integral_eq_lintegral_ofReal hDL2.integrable_sq
      (.of_forall fun ω ↦ sq_nonneg _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [← hlin]
  exact lintegral_iSup_sq_le_of_martingale hDm hDc fun t ω ↦ by
    simp only [hA.integralProcess_min]

/-- On a simple integrand the integral process is the elementary integral. -/
theorem integralProcess_simple (V : TBoundedSP T 𝓕) {H : ℝ≥0 × Ω → ℝ}
    (hH : H = Function.uncurry ⇑V.val) (h : MemLp H 2 (hA.doleans T P)) :
    ∀ᵐ ω ∂P, ∀ t, hA.integralProcess hM hL2 T hc (h.toLp H) t ω
      = SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V.val M t ω := by
  subst hH
  have := hA.isFiniteMeasure_doleans_of_memLp T hL2
  have e : h.toLp _ = simpleAssemblyOfMeasure T 𝓕 (hA.doleans T P) V :=
    Lp.ext (h.coeFn_toLp.trans (coeFn_simpleAssemblyOfMeasure T 𝓕 _ V).symm)
  refine (ae_forall_eq_zero_of_martingale_of_terminal (T := T)
    ((hA.martingale_integralProcess hM hL2 T hc _).sub (martingale_simpleIntegral hM V.val))
    (fun ω ↦ (hA.continuous_integralProcess hM hL2 T hc _ ω).sub
      (continuous_simpleIntegral V.val (hc ω)))
    (fun t ω ↦ by simp only [Pi.sub_apply, hA.integralProcess_min, simpleIntegral_min])
    ?_).mono fun ω hω t ↦ sub_eq_zero.1 (hω t)
  filter_upwards [hA.integralProcess_terminal hM hL2 T hc (h.toLp _),
    hA.integralCLM_simple hM hL2 T V] with ω h1 h2
  rw [Pi.sub_apply, Pi.sub_apply, h1, e, h2, sub_self]

/-- Elementary integrals of simple integrands approximating `H` in `L²(ν)` converge to the
integral of `H`, uniformly in time in `L²`. -/
theorem tendsto_lintegral_simple_sub (H : Lp ℝ 2 (hA.doleans T P)) (V : ℕ → TBoundedSP T 𝓕)
    [IsFiniteMeasure (hA.doleans T P)]
    (hV : Tendsto (fun n ↦ simpleAssemblyOfMeasure T 𝓕 (hA.doleans T P) (V n)) atTop (𝓝 H)) :
    Tendsto (fun n ↦ ∫⁻ ω, (⨆ t,
      ‖SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) (V n).val M t ω
        - hA.integralProcess hM hL2 T hc H t ω‖ₑ) ^ 2 ∂P) atTop (𝓝 0) := by
  set I := hA.integralProcess hM hL2 T hc H with hI
  set S : ℕ → Lp ℝ 2 (hA.doleans T P) :=
    fun n ↦ simpleAssemblyOfMeasure T 𝓕 (hA.doleans T P) (V n) with hS
  have hb (n : ℕ) : ∫⁻ ω, (⨆ t,
      ‖SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) (V n).val M t ω - I t ω‖ₑ) ^ 2 ∂P
      ≤ 4 * ENNReal.ofReal (‖S n - H‖ ^ 2) := by
    have h : ∀ᵐ ω ∂P, ∀ t, hA.integralProcess hM hL2 T hc (S n) t ω
        = SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) (V n).val M t ω := by
      have := hA.isFiniteMeasure_doleans_of_memLp T hL2
      have hm : MemLp (Function.uncurry ⇑(V n).val) 2 (hA.doleans T P) :=
        (Lp.memLp (S n)).ae_eq (coeFn_simpleAssemblyOfMeasure T 𝓕 _ (V n))
      have e : hm.toLp _ = S n :=
        Lp.ext (hm.coeFn_toLp.trans (coeFn_simpleAssemblyOfMeasure T 𝓕 _ (V n)).symm)
      rw [← e]
      exact hA.integralProcess_simple hM hL2 T hc (V n) rfl hm
    refine le_trans (le_of_eq (lintegral_congr_ae (h.mono fun ω hω ↦ by simp only [hω, hI])))
      (hA.lintegral_iSup_sq_integralProcess_sub hM hL2 T hc (S n) H)
  have h0 : Tendsto (fun n ↦ 4 * ENNReal.ofReal (‖S n - H‖ ^ 2)) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal ((tendsto_iff_norm_sub_tendsto_zero.1 hV).pow 2)
    rw [zero_pow two_ne_zero, ENNReal.ofReal_zero] at h1
    simpa using ENNReal.Tendsto.const_mul (a := 4) h1 (.inr (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le) hb

omit hM hL2 hc [IsProbabilityMeasure P] [𝓕.IsComplete P] in
/-- Simple integrands converge to `H` in `L²(ν)`. -/
theorem exists_tendsto_simple [SFinite P] [IsFiniteMeasure (hA.doleans T P)]
    (H : Lp ℝ 2 (hA.doleans T P)) : ∃ V : ℕ → TBoundedSP T 𝓕,
      Tendsto (fun n ↦ simpleAssemblyOfMeasure T 𝓕 (hA.doleans T P) (V n)) atTop (𝓝 H) := by
  have happ (n : ℕ) : ∃ V : TBoundedSP T 𝓕,
      ‖H - simpleAssemblyOfMeasure T 𝓕 (hA.doleans T P) V‖ < (1 / 2) ^ n := by
    obtain ⟨V, hV⟩ := (hA.denseRange_simple T).exists_dist_lt H (ε := (1 / 2) ^ n) (by positivity)
    exact ⟨V, by rwa [dist_eq_norm] at hV⟩
  choose V hV using happ
  refine ⟨V, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ (norm_sub_rev _ _).le.trans (hV n).le)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))⟩

/-- The integral is additive in the integrand, up to indistinguishability. -/
theorem integralProcess_add (H G : Lp ℝ 2 (hA.doleans T P)) :
    ∀ᵐ ω ∂P, ∀ t, hA.integralProcess hM hL2 T hc (H + G) t ω
      = hA.integralProcess hM hL2 T hc H t ω + hA.integralProcess hM hL2 T hc G t ω := by
  have hm := hA.martingale_integralProcess hM hL2 T hc
  have hct := hA.continuous_integralProcess hM hL2 T hc
  refine (ae_forall_eq_zero_of_martingale_of_terminal (T := T)
    ((hm (H + G)).sub ((hm H).add (hm G)))
    (fun ω ↦ (hct _ ω).sub ((hct H ω).add (hct G ω)))
    (fun t ω ↦ by simp only [Pi.sub_apply, Pi.add_apply, hA.integralProcess_min])
    ?_).mono fun ω hω t ↦ sub_eq_zero.1 (hω t)
  filter_upwards [hA.integralProcess_terminal hM hL2 T hc (H + G),
    hA.integralProcess_terminal hM hL2 T hc H, hA.integralProcess_terminal hM hL2 T hc G,
    Lp.coeFn_add (hA.integralCLM hL2 T H) (hA.integralCLM hL2 T G)] with ω h1 h2 h3 h4
  rw [Pi.sub_apply, Pi.sub_apply, Pi.add_apply, Pi.add_apply, h1, h2, h3, map_add, h4,
    Pi.add_apply, sub_self]

/-- Scaling the integrand scales the integral. -/
theorem integralProcess_smul (a : ℝ) (H : Lp ℝ 2 (hA.doleans T P)) :
    ∀ᵐ ω ∂P, ∀ t, hA.integralProcess hM hL2 T hc (a • H) t ω
      = a * hA.integralProcess hM hL2 T hc H t ω := by
  have hm := hA.martingale_integralProcess hM hL2 T hc
  have hct := hA.continuous_integralProcess hM hL2 T hc
  refine (ae_forall_eq_zero_of_martingale_of_terminal (T := T) ((hm (a • H)).sub ((hm H).smul a))
    (fun ω ↦ (hct _ ω).sub ((hct H ω).const_smul a))
    (fun t ω ↦ by simp only [Pi.sub_apply, Pi.smul_apply, hA.integralProcess_min])
    ?_).mono fun ω hω t ↦ sub_eq_zero.1 (hω t)
  filter_upwards [hA.integralProcess_terminal hM hL2 T hc (a • H),
    hA.integralProcess_terminal hM hL2 T hc H,
    Lp.coeFn_smul a (hA.integralCLM hL2 T H)] with ω h1 h2 h3
  rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, h1, h2, map_smul, h3,
    Pi.smul_apply, sub_self]

/-- **Stopping the integral stops the integrator.** -/
theorem integralProcess_stopped {τ : Ω → WithTop ℝ≥0} (hτs : IsStoppingTime 𝓕 τ)
    (hA' : IsBracket 𝓕 P M' A')
    (hM' : Martingale M' 𝓕 P) (hL2' : ∀ t, MemLp (M' t) 2 P)
    (hc' : ∀ ω, Continuous fun t ↦ M' t ω) (eM : M' = MeasureTheory.stoppedProcess M τ)
    (eA : A' = MeasureTheory.stoppedProcess A τ) {H : ℝ≥0 × Ω → ℝ} (h1 : MemLp H 2 (hA.doleans T P))
    (h2 : MemLp H 2 (hA'.doleans T P)) :
    ∀ᵐ ω ∂P, ∀ t, MeasureTheory.stoppedProcess (hA.integralProcess hM hL2 T hc (h1.toLp H)) τ t ω
      = hA'.integralProcess hM' hL2' T hc' (h2.toLp H) t ω := by
  subst eM eA
  have := hA.isFiniteMeasure_doleans_of_memLp T hL2
  have := hA'.isFiniteMeasure_doleans_of_memLp T hL2'
  have hle := hA.doleans_stopped_le hA' T
  obtain ⟨V, hV⟩ := hA.exists_tendsto_simple T (h1.toLp H)
  have hV' : Tendsto (fun n ↦ simpleAssemblyOfMeasure T 𝓕 (hA'.doleans T P) (V n)) atTop
      (𝓝 (h2.toLp H)) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 ?_
    have h0 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hV
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
      fun n ↦ ?_
    have e (ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable) [IsFiniteMeasure ν] (h : MemLp H 2 ν) :
        eLpNorm (⇑(simpleAssemblyOfMeasure T 𝓕 ν (V n)) - ⇑(h.toLp H)) 2 ν
          = eLpNorm (Function.uncurry ⇑(V n).val - H) 2 ν :=
      eLpNorm_congr_ae ((coeFn_simpleAssemblyOfMeasure T 𝓕 ν (V n)).sub h.coeFn_toLp)
    simp only [e _ h1, e _ h2]
    exact eLpNorm_mono_measure _ hle
  set I := hA.integralProcess hM hL2 T hc (h1.toLp H) with hI
  have hIa := (hA.martingale_integralProcess hM hL2 T hc (h1.toLp H)).stronglyAdapted
  have hIc := hA.continuous_integralProcess hM hL2 T hc (h1.toLp H)
  have hI0 := hA.integralProcess_zero hM hL2 T hc (h1.toLp H)
  have hτ : StronglyAdapted 𝓕 (MeasureTheory.stoppedProcess I τ) :=
    stronglyAdapted_stoppedProcess hIa (fun ω ↦ (hIc ω).isRightContinuous) hτs
  refine ae_eq_of_tendsto_lintegral_iSup (X := fun n ↦
      SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) (V n).val
        (MeasureTheory.stoppedProcess M τ))
    (fun n ↦ (martingale_simpleIntegral hM' (V n).val).stronglyAdapted)
    (fun n ω ↦ continuous_simpleIntegral _ (hc' ω)) hτ (fun ω ↦ (hIc ω).stoppedProcess τ)
    (hA'.martingale_integralProcess hM' hL2' T hc' _).stronglyAdapted
    (hA'.continuous_integralProcess hM' hL2' T hc' _) ?_
    (hA'.tendsto_lintegral_simple_sub hM' hL2' T hc' _ V hV')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hA.tendsto_lintegral_simple_sub hM hL2 T hc _ V hV) (fun _ ↦ zero_le) fun n ↦
    lintegral_mono fun ω ↦ pow_le_pow_left' (iSup_le fun t ↦ ?_) 2
  rw [← SimpleProcess.stoppedProcess_integral]
  exact le_iSup (fun u ↦ ‖SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) (V n).val M u ω
    - I u ω‖ₑ) (min (t : WithTop ℝ≥0) (τ ω)).untopA

/-- The integral does not depend on the horizon once the bracket has stopped moving. -/
theorem integralProcess_horizon {T' : ℝ≥0} (hTT' : T ≤ T')
    (hconst : ∀ t ω, A (min t T) ω = A t ω) {H : ℝ≥0 × Ω → ℝ} (h1 : MemLp H 2 (hA.doleans T P))
    (h2 : MemLp H 2 (hA.doleans T' P)) :
    ∀ᵐ ω ∂P, ∀ t, hA.integralProcess hM hL2 T hc (h1.toLp H) t ω
      = hA.integralProcess hM hL2 T' hc (h2.toLp H) t ω := by
  have := hA.isFiniteMeasure_doleans_of_memLp T hL2
  have := hA.isFiniteMeasure_doleans_of_memLp T' hL2
  have hν := hA.doleans_eq_of_const hTT' hconst
  obtain ⟨V, hV⟩ := hA.exists_tendsto_simple T (h1.toLp H)
  set W : ℕ → TBoundedSP T' 𝓕 := fun n ↦
    ⟨(V n).val, fun p hp ↦ ((V n).property p hp).trans hTT'⟩ with hW
  have hW' : Tendsto (fun n ↦ simpleAssemblyOfMeasure T' 𝓕 (hA.doleans T' P) (W n)) atTop
      (𝓝 (h2.toLp H)) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 ?_
    have h0 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hV
    refine h0.congr fun n ↦ ?_
    have e (S : ℝ≥0) (U : TBoundedSP S 𝓕) (ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable)
        [IsFiniteMeasure ν] (h : MemLp H 2 ν) :
        eLpNorm (⇑(simpleAssemblyOfMeasure S 𝓕 ν U) - ⇑(h.toLp H)) 2 ν
          = eLpNorm (Function.uncurry ⇑U.val - H) 2 ν :=
      eLpNorm_congr_ae ((coeFn_simpleAssemblyOfMeasure S 𝓕 ν U).sub h.coeFn_toLp)
    rw [e _ _ _ h1, e _ _ _ h2, hν]
  have hIa (S : ℝ≥0) (K : Lp ℝ 2 (hA.doleans S P)) :=
    (hA.martingale_integralProcess hM hL2 S hc K).stronglyAdapted
  exact ae_eq_of_tendsto_lintegral_iSup (X := fun n ↦
      SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) (V n).val M)
    (fun n ↦ (martingale_simpleIntegral hM (V n).val).stronglyAdapted)
    (fun n ω ↦ continuous_simpleIntegral _ (hc ω)) (hIa _ _)
    (hA.continuous_integralProcess hM hL2 T hc _) (hIa _ _)
    (hA.continuous_integralProcess hM hL2 T' hc _)
    (hA.tendsto_lintegral_simple_sub hM hL2 T hc _ V hV)
    (hA.tendsto_lintegral_simple_sub hM hL2 T' hc _ W hW')

end IsBracket

end MathFinLib
