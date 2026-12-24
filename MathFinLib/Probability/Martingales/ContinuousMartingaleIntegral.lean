/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Martingales.ContinuousBracket
public import MathFinLib.Probability.Brownian.BrownianMartingale
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.SubmartingaleDoleans

/-!
# The `L²` stochastic integral against a continuous martingale

Let `M` be a square-integrable martingale with a bracket `A`, `T` a horizon and `ν` the Doléans
measure of `A` on `(0, T]`. For a simple predictable integrand `V` the elementary integral
`V ● M` satisfies the Itô isometry `E[(V ● M)_T²] = ∫ V² dν`. Simple integrands are dense in
`L²(ν)`, so the integral extends to a linear isometry from `L²(ν)` to `L²(P)`. For a filtration
complete for `P` and `M` with continuous paths, `t ↦ ∫₀ᵗ H dM` has a version that is a continuous
martingale. For Brownian motion `ν` is the time-probability product measure and the integral is
the Itô integral `itoIntegralCLMT`.

## Main definitions

* `IsBracket.integralCLM`: the integral on `(0, T]`, from `L²(ν)` to `L²(P)`.
* `IsBracket.integralProcess`: the continuous martingale `t ↦ ∫₀ᵗ H dM`.

## Main results

* `IsBracket.integral_sq_simple`: the isometry for simple integrands.
* `IsBracket.norm_integralCLM`: the isometry on `L²(ν)`.
* `IsBracket.martingale_integralProcess`, `IsBracket.continuous_integralProcess`,
  `IsBracket.integralProcess_terminal`.
* `IsBracket.integralCLM_brownian`: for Brownian motion it is the Itô integral.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], §3.2

## Tags

stochastic integral, continuous martingale, Itô isometry, predictable process, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto.CommonPredictable
open scoped NNReal ENNReal Topology InnerProductSpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {M A : ℝ≥0 → Ω → ℝ}

/-- On the horizon the elementary integral of a `T`-bounded simple process is the sum over its
intervals. -/
theorem simpleIntegral_horizon {T : ℝ≥0} (V : TBoundedSP T 𝓕) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V.val X T ω
      = ∑ p ∈ V.val.value.support, V.val.value p ω * (X p.2 ω - X p.1 ω) := by
  rw [simpleIntegral_apply]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [min_eq_left (V.property p hp),
    min_eq_left ((V.val.le_of_mem_support_value p hp).trans (V.property p hp))]

theorem simpleIntegral_min {T : ℝ≥0} (V : TBoundedSP T 𝓕) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) :
    SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V.val X (min t T) ω
      = SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V.val X t ω := by
  have h (c : ℝ≥0) (hc : c ≤ T) : min c (min t T) = min c t := by
    rw [min_comm t, ← min_assoc, min_eq_left hc]
  simp only [simpleIntegral_apply]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [h _ (V.property p hp),
    h _ ((V.val.le_of_mem_support_value p hp).trans (V.property p hp))]

theorem continuous_simpleIntegral (V : SimpleProcess ℝ 𝓕) {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous fun t ↦ X t ω) :
    Continuous fun t ↦ SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V X t ω := by
  simp only [simpleIntegral_apply]
  exact continuous_finsetSum _ fun p _ ↦ continuous_const.mul
    ((hc.comp (continuous_const.min continuous_id)).sub
      (hc.comp (continuous_const.min continuous_id)))

/-- The terminal elementary integral, as a linear map into `L²(P)`. -/
noncomputable def simpleTerminal (hL2 : ∀ t, MemLp (M t) 2 P) (T : ℝ≥0) :
    TBoundedSP T 𝓕 →ₗ[ℝ] Lp ℝ 2 P where
  toFun V := (memLp_simpleInt hL2 V.val T).toLp _
  map_add' V W := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (.of_forall fun ω ↦ ?_)
    simp only [Submodule.coe_add, SimpleProcess.integral_add_left, Pi.add_apply]
  map_smul' c V := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (.of_forall fun ω ↦ ?_)
    simp only [Submodule.coe_smul, SimpleProcess.integral_smul_left, Pi.smul_apply]

namespace IsBracket

variable (hA : IsBracket 𝓕 P M A)

/-! ### The mean of a squared increment -/

section Covariance

variable [IsFiniteMeasure P] (hM : Martingale M 𝓕 P) (hL2 : ∀ t, MemLp (M t) 2 P)

include hA hM hL2

/-- `E[Y (M_b − M_a)²] = E[Y (A_b − A_a)]` for a bounded weight `Y` known at `a`. -/
theorem integral_mul_sq_increment {a b : ℝ≥0} (hab : a ≤ b) {Y : Ω → ℝ}
    (hY : StronglyMeasurable[𝓕 a] Y) {C : ℝ} (hC : ∀ ω, ‖Y ω‖ ≤ C) :
    ∫ ω, Y ω * (M b ω - M a ω) ^ 2 ∂P = ∫ ω, Y ω * (A b ω - A a ω) ∂P := by
  have hYm : AEStronglyMeasurable Y P := (hY.mono (𝓕.le a)).aestronglyMeasurable
  have hsq (t : ℝ≥0) : Integrable (fun ω ↦ M t ω ^ 2) P := (hL2 t).integrable_sq
  have hAi (t : ℝ≥0) : Integrable (A t) P := hA.integrable (hsq t)
  have hΔ : MemLp (fun ω ↦ M b ω - M a ω) 2 P := (hL2 b).sub (hL2 a)
  -- the martingale `M² − A` has no weighted increment
  set X : ℝ≥0 → Ω → ℝ := fun t ω ↦ M t ω ^ 2 - A t ω with hX
  have hXi : Integrable (fun ω ↦ Y ω * (X b ω - X a ω)) P :=
    ((hA.martingale.integrable b).sub (hA.martingale.integrable a)).bdd_mul hYm (.of_forall hC)
  have h1 : ∫ ω, Y ω * (X b ω - X a ω) ∂P = 0 := by
    have h := integral_mul_increment_min_eq_zero hA.martingale hab (t := b) hY
      (by rwa [min_self, min_eq_left hab])
    rwa [min_self, min_eq_left hab] at h
  have hZ : StronglyMeasurable[𝓕 a] fun ω ↦ Y ω * M a ω := hY.mul (hM.stronglyAdapted a)
  have hZi : Integrable (fun ω ↦ Y ω * M a ω * (M b ω - M a ω)) P :=
    ((MemLp.of_bound (p := ∞) hYm C (.of_forall hC)).mul (hL2 a) :
      MemLp (fun ω ↦ Y ω * M a ω) 2 P).integrable_mul hΔ
  have h2 : ∫ ω, Y ω * M a ω * (M b ω - M a ω) ∂P = 0 := by
    have h := integral_mul_increment_min_eq_zero hM hab (t := b) hZ
      (by rwa [min_self, min_eq_left hab])
    rwa [min_self, min_eq_left hab] at h
  have hAd : Integrable (fun ω ↦ Y ω * (A b ω - A a ω)) P :=
    ((hAi b).sub (hAi a)).bdd_mul hYm (.of_forall hC)
  calc ∫ ω, Y ω * (M b ω - M a ω) ^ 2 ∂P
      = ∫ ω, (Y ω * (X b ω - X a ω) - 2 * (Y ω * M a ω * (M b ω - M a ω))
          + Y ω * (A b ω - A a ω)) ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ by simp only [hX]; ring)
    _ = ∫ ω, Y ω * (A b ω - A a ω) ∂P := by
        have h3 : Integrable (fun ω ↦
            Y ω * (X b ω - X a ω) - 2 * (Y ω * M a ω * (M b ω - M a ω))) P :=
          hXi.sub (hZi.const_mul 2)
        rw [integral_add h3 hAd, integral_sub hXi (hZi.const_mul 2), integral_const_mul, h1, h2]
        ring

end Covariance

/-! ### The isometry for simple integrands -/

variable [IsProbabilityMeasure P] (hM : Martingale M 𝓕 P) (hL2 : ∀ t, MemLp (M t) 2 P)
  (T : ℝ≥0)

include hM hL2

/-- **The Itô isometry for simple integrands**: `E[(V ● M)_T²] = ∫ V² dν`. The left side is the mean
of `∫₀ᵀ V² dM²` (`integral_sq_simpleInt`), and `M² - A` is a martingale, so `A` may be put in the
place of `M²`. -/
theorem integral_sq_simple (V : TBoundedSP T 𝓕) :
    ∫ ω, (SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V.val M T ω) ^ 2 ∂P
      = ∫ z, (V.val z.1 z.2) ^ 2 ∂hA.doleans T P := by
  have hint (t : ℝ≥0) : Integrable (A t) P := hA.integrable (hL2 t).integrable_sq
  have := hA.isFiniteMeasure_doleans T (hint T)
  set W := V.val.map₂ (ContinuousLinearMap.mul ℝ ℝ) V.val with hW
  have hWV (z : ℝ≥0 × Ω) : V.val z.1 z.2 ^ 2 = Function.uncurry ⇑W z := by
    simp [hW, sq, Function.uncurry]
  obtain ⟨C, hC⟩ := W.coe_bounded
  have hWi : Integrable (Function.uncurry ⇑W) (hA.doleans T P) :=
    .of_bound W.isStronglyPredictable.aestronglyMeasurable C (.of_forall fun z ↦ hC z.1 z.2)
  -- the elementary integral against the martingale `M² - A` has mean zero
  have hm := martingale_simpleIntegral hA.martingale W
  have h0 : ∫ ω, simpleInt W (fun t ω ↦ M t ω ^ 2 - A t ω) T ω ∂P = 0 := by
    have h := hm.setIntegral_eq (zero_le (a := T)) .univ
    simp only [setIntegral_univ] at h
    exact h.symm.trans (by simp [simpleIntegral_apply])
  have e (ω : Ω) : simpleInt W (fun t ω ↦ M t ω ^ 2) T ω
      = simpleInt W (fun t ω ↦ M t ω ^ 2 - A t ω) T ω + simpleInt W A T ω := by
    simp only [simpleInt, simpleIntegral_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [integral_congr_ae (.of_forall hWV), hA.integral_doleans T W.isStronglyPredictable hWi]
  refine (integral_sq_simpleInt hM hL2 V.val T).trans ?_
  rw [integral_congr_ae (.of_forall e), integral_add (hm.integrable T)
    (integrable_simpleInt hint W T), h0, zero_add]
  exact integral_congr_ae (.of_forall fun ω ↦ (hA.pathIntegral_simple W T ω).symm)

/-! ### The integral on `L²(ν)` -/

omit hM hL2 [IsProbabilityMeasure P] in
/-- The Doléans measure as a finite measure, when `M_T` is square integrable. -/
theorem isFiniteMeasure_doleans_of_memLp [IsFiniteMeasure P] (hL2 : ∀ t, MemLp (M t) 2 P) :
    IsFiniteMeasure (hA.doleans T P) :=
  hA.isFiniteMeasure_doleans T (hA.integrable (hL2 T).integrable_sq)

theorem norm_simpleTerminal (V : TBoundedSP T 𝓕)
    [IsFiniteMeasure (hA.doleans T P)] :
    ‖simpleTerminal hL2 T V‖ = ‖simpleAssemblyOfMeasure T 𝓕 (hA.doleans T P) V‖ := by
  have h (ρ : Type _) [MeasurableSpace ρ] (μ : Measure ρ) (f : Lp ℝ 2 μ) :
      ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [sq])
  have h2 : ‖simpleAssemblyOfMeasure T 𝓕 (hA.doleans T P) V‖ ^ 2
      = ∫ z, (V.val z.1 z.2) ^ 2 ∂hA.doleans T P := by
    rw [@h (ℝ≥0 × Ω) 𝓕.predictable]
    exact integral_congr_ae ((coeFn_simpleAssemblyOfMeasure T 𝓕 _ V).mono fun z hz ↦ by
      change _ ^ 2 = _ ^ 2
      rw [hz]
      rfl)
  have h1 : ‖simpleTerminal hL2 T V‖ ^ 2
      = ∫ ω, (SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V.val M T ω) ^ 2 ∂P := by
    rw [h]
    exact integral_congr_ae ((memLp_simpleInt hL2 V.val T).coeFn_toLp.mono fun ω hω ↦ by
      change ((memLp_simpleInt hL2 V.val T).toLp _ ω) ^ 2 = _
      rw [hω])
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    ((h1.trans (hA.integral_sq_simple hM hL2 T V)).trans h2.symm)

omit hM hL2 [IsProbabilityMeasure P] in
/-- Simple integrands are dense in `L²(ν)`. -/
theorem denseRange_simple [SFinite P] [IsFiniteMeasure (hA.doleans T P)] :
    DenseRange (simpleAssemblyOfMeasure T 𝓕 (hA.doleans T P)) :=
  (dense_span_rectangles T 𝓕 _ (hA.ae_fst_mem_Ioc_doleans T)).mono fun _ hf ↦
    LinearMap.mem_range.1 <| Submodule.span_le.2
      (by rintro _ ⟨a, b, hab, hbT, F, hF, rfl⟩; exact LinearMap.mem_range_self _ _) hf

/-- **The stochastic integral on `(0, T]`** against a square-integrable martingale with bracket
`A`, on `L²` of the Doléans measure. -/
noncomputable def integralCLM : Lp ℝ 2 (hA.doleans T P) →L[ℝ] Lp ℝ 2 P :=
  have := hA.isFiniteMeasure_doleans_of_memLp T hL2
  (simpleTerminal hL2 T).extendOfNorm (simpleAssemblyOfMeasure T 𝓕 (hA.doleans T P))

/-- **The Itô isometry**: `‖∫₀ᵀ H dM‖_{L²(P)} = ‖H‖_{L²(ν)}`. -/
theorem norm_integralCLM (H : Lp ℝ 2 (hA.doleans T P)) : ‖hA.integralCLM hL2 T H‖ = ‖H‖ := by
  have := hA.isFiniteMeasure_doleans_of_memLp T hL2
  exact LinearMap.norm_extendOfNorm_eq_of_isometry (hA.denseRange_simple T)
    (fun V ↦ hA.norm_simpleTerminal hM hL2 T V) H

/-- On a simple integrand the integral is the elementary one. -/
theorem integralCLM_simple [IsFiniteMeasure (hA.doleans T P)] (V : TBoundedSP T 𝓕) :
    hA.integralCLM hL2 T (simpleAssemblyOfMeasure T 𝓕 (hA.doleans T P) V)
      =ᵐ[P] SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V.val M T := by
  have h : hA.integralCLM hL2 T (simpleAssemblyOfMeasure T 𝓕 (hA.doleans T P) V)
      = simpleTerminal hL2 T V :=
    LinearMap.extendOfNorm_eq (hA.denseRange_simple T)
      ⟨1, fun W ↦ by rw [one_mul]; exact (hA.norm_simpleTerminal hM hL2 T W).le⟩ V
  rw [h]
  exact (memLp_simpleInt hL2 V.val T).coeFn_toLp

/-! ### The integral as a continuous martingale -/

variable [𝓕.IsComplete P] (hc : ∀ ω, Continuous fun t ↦ M t ω)

include hc

/-- There is a continuous martingale, started at `0` and constant after `T`, whose terminal value
is `∫₀ᵀ H dM`. -/
theorem exists_integralProcess (H : Lp ℝ 2 (hA.doleans T P)) :
    ∃ N : ℝ≥0 → Ω → ℝ, Martingale N 𝓕 P ∧ (∀ ω, Continuous fun t ↦ N t ω) ∧
      (∀ t ω, N (min t T) ω = N t ω) ∧ (∀ t, MemLp (N t) 2 P) ∧ (∀ ω, N 0 ω = 0) ∧
      N T =ᵐ[P] hA.integralCLM hL2 T H := by
  have := hA.isFiniteMeasure_doleans_of_memLp T hL2
  -- simple integrands converging fast to `H`
  have happ (n : ℕ) : ∃ V : TBoundedSP T 𝓕,
      ‖H - simpleAssemblyOfMeasure T 𝓕 (hA.doleans T P) V‖ < (1 / 2) ^ n := by
    obtain ⟨V, hV⟩ := (hA.denseRange_simple T).exists_dist_lt H (ε := (1 / 2) ^ n) (by positivity)
    exact ⟨V, by rwa [dist_eq_norm] at hV⟩
  choose V hV using happ
  set X : ℕ → ℝ≥0 → Ω → ℝ := fun n ↦
    SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) (V n).val M with hX
  have hXT (n : ℕ) : (simpleTerminal hL2 T (V n) : Ω → ℝ) =ᵐ[P] X n T :=
    (memLp_simpleInt hL2 (V n).val T).coeFn_toLp
  set β : ℕ → ℝ := fun n ↦ (2 * (1 / 2) ^ n) ^ 2 with hβ
  have hβ0 : Tendsto β atTop (𝓝 0) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 2).pow 2
    rw [mul_zero, zero_pow two_ne_zero] at h
    exact h
  have hgap (n m : ℕ) (hnm : n ≤ m) : ∫ ω, (X n T ω - X m T ω) ^ 2 ∂P ≤ β n := by
    have hd : simpleTerminal hL2 T (V n - V m)
        = simpleTerminal hL2 T (V n) - simpleTerminal hL2 T (V m) := map_sub _ _ _
    have h1 : ∫ ω, (X n T ω - X m T ω) ^ 2 ∂P
        = ‖simpleTerminal hL2 T (V n - V m)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, hd]
      refine integral_congr_ae ?_
      filter_upwards [hXT n, hXT m, Lp.coeFn_sub (simpleTerminal hL2 T (V n))
        (simpleTerminal hL2 T (V m))] with ω h1 h2 h3
      rw [h3, Pi.sub_apply, h1, h2]
      simp [sq]
    rw [h1, hA.norm_simpleTerminal hM hL2 T, hβ, map_sub]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_sub_le_norm_sub_add_norm_sub _ H _).trans ?_
    rw [norm_sub_rev, two_mul]
    refine add_le_add (hV n).le ((hV m).le.trans ?_)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hnm
  obtain ⟨N, hN, hNc, hNT, hNL2, hN0, hsup, -⟩ :=
    exists_martingale_limit (ItoLocalMartingale.nullsAlg_le_of_isComplete 0) (T := T) (X := X)
      (fun n ↦ martingale_simpleIntegral hM (V n).val)
      (fun n ω ↦ continuous_simpleIntegral (V n).val (hc ω))
      (fun n t ω ↦ simpleIntegral_min (V n) M t ω)
      (fun n ↦ memLp_simpleInt hL2 (V n).val T) hβ0 hgap
  refine ⟨N, hN, hNc, hNT, hNL2, fun ω ↦ hN0 ω fun n ↦ ?_, ?_⟩
  · simp only [hX, simpleIntegral_apply]
    exact Finset.sum_eq_zero fun p _ ↦ by simp
  -- identify the terminal value as the limit in `L²`
  have h1 : Tendsto (fun n ↦ simpleTerminal hL2 T (V n)) atTop
      (𝓝 (hA.integralCLM hL2 T H)) := by
    have hH : Tendsto (fun n ↦ simpleAssemblyOfMeasure T 𝓕 (hA.doleans T P) (V n)) atTop
        (𝓝 H) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (norm_sub_rev _ _).le.trans (hV n).le)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
    refine (((hA.integralCLM hL2 T).continuous.tendsto H).comp hH).congr fun n ↦ ?_
    exact LinearMap.extendOfNorm_eq (hA.denseRange_simple T)
      ⟨1, fun W ↦ by rw [one_mul]; exact (hA.norm_simpleTerminal hM hL2 T W).le⟩ (V n)
  have h2 : Tendsto (fun n ↦ simpleTerminal hL2 T (V n)) atTop (𝓝 ((hNL2 T).toLp _)) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 ?_
    have h3 (n : ℕ) : eLpNorm (⇑(simpleTerminal hL2 T (V n)) - ⇑((hNL2 T).toLp _)) 2 P
        = eLpNorm (X n T - N T) 2 P :=
      eLpNorm_congr_ae ((hXT n).sub (hNL2 T).coeFn_toLp)
    simp only [h3]
    have h4 (n : ℕ) : eLpNorm (X n T - N T) 2 P
        ≤ (∫⁻ ω, (⨆ t, ‖X n t ω - N t ω‖ₑ) ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (((martingale_simpleIntegral hM (V n).val).stronglyAdapted T).mono
          (𝓕.le T) |>.aestronglyMeasurable.sub (hNL2 T).aestronglyMeasurable)]
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
      exact ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ pow_le_pow_left'
        (le_iSup (fun t ↦ ‖X n t ω - N t ω‖ₑ) T) 2) (by norm_num)
    have h5 := hsup.ennrpow_const (1 / 2 : ℝ)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h5
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ ↦ zero_le) h4
  rw [tendsto_nhds_unique h1 h2]
  exact (hNL2 T).coeFn_toLp.symm

/-- The integral `t ↦ ∫₀ᵗ H dM` for `t ≤ T`, constant after `T`: a continuous martingale. -/
noncomputable def integralProcess (H : Lp ℝ 2 (hA.doleans T P)) : ℝ≥0 → Ω → ℝ :=
  (hA.exists_integralProcess hM hL2 T hc H).choose

variable (H : Lp ℝ 2 (hA.doleans T P))

theorem martingale_integralProcess : Martingale (hA.integralProcess hM hL2 T hc H) 𝓕 P :=
  (hA.exists_integralProcess hM hL2 T hc H).choose_spec.1

theorem continuous_integralProcess (ω : Ω) :
    Continuous fun t ↦ hA.integralProcess hM hL2 T hc H t ω :=
  (hA.exists_integralProcess hM hL2 T hc H).choose_spec.2.1 ω

theorem integralProcess_min (t : ℝ≥0) (ω : Ω) :
    hA.integralProcess hM hL2 T hc H (min t T) ω = hA.integralProcess hM hL2 T hc H t ω :=
  (hA.exists_integralProcess hM hL2 T hc H).choose_spec.2.2.1 t ω

theorem memLp_integralProcess (t : ℝ≥0) : MemLp (hA.integralProcess hM hL2 T hc H t) 2 P :=
  (hA.exists_integralProcess hM hL2 T hc H).choose_spec.2.2.2.1 t

theorem integralProcess_zero (ω : Ω) : hA.integralProcess hM hL2 T hc H 0 ω = 0 :=
  (hA.exists_integralProcess hM hL2 T hc H).choose_spec.2.2.2.2.1 ω

theorem integralProcess_terminal :
    hA.integralProcess hM hL2 T hc H T =ᵐ[P] hA.integralCLM hL2 T H :=
  (hA.exists_integralProcess hM hL2 T hc H).choose_spec.2.2.2.2.2

end IsBracket

/-! ### Brownian motion -/

variable {B : ℝ≥0 → Ω → ℝ}

/-- The bracket of a filtered pre-Brownian motion is `t`. -/
theorem isBracket_brownian [IsProbabilityMeasure P] (hB : IsFilteredPreBrownian B 𝓕 P) :
    IsBracket 𝓕 P B fun t _ ↦ (t : ℝ) where
  adapted _ := stronglyMeasurable_const
  continuous _ := NNReal.continuous_coe
  zero _ := NNReal.coe_zero
  mono _ := NNReal.coe_mono
  martingale := hB.squareSubTime_isMartingale

/-- **For Brownian motion the integral against it is the Itô integral** `itoIntegralCLMT`. -/
theorem integralCLM_brownian [IsProbabilityMeasure P] (hB : IsFilteredPreBrownian B 𝓕 P)
    (hL2 : ∀ t, MemLp (B t) 2 P) (hBm : Martingale B 𝓕 P) (T : ℝ≥0)
    (H : Lp ℝ 2 ((isBracket_brownian hB).doleans T P))
    (H' : Lp ℝ 2 (trimMeasureT (μ := P) T 𝓕)) (h : ⇑H =ᵐ[(isBracket_brownian hB).doleans T P] ⇑H') :
    (isBracket_brownian hB).integralCLM hL2 T H
      = FilteredIto.CommonIntegral.itoIntegralCLMT hB T H' := by
  have hν : (isBracket_brownian hB).doleans T P = trimMeasureT (μ := P) T 𝓕 :=
    (isBracket_brownian hB).doleans_eq_trimMeasureT T fun _ _ ↦ rfl
  have key : ∀ (ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable) (e : ν = trimMeasureT (μ := P) T 𝓕)
      (I : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 P) [IsFiniteMeasure ν],
      (∀ V : TBoundedSP T 𝓕, I (simpleAssemblyOfMeasure T 𝓕 ν V)
        = FilteredIto.CommonIntegral.itoIntegralCLMT hB T (simpleAssemblyT (μ := P) T 𝓕 V)) →
      DenseRange (simpleAssemblyOfMeasure T 𝓕 ν) → ∀ (G : Lp ℝ 2 ν), ⇑G =ᵐ[ν] ⇑H' →
      I G = FilteredIto.CommonIntegral.itoIntegralCLMT hB T H' := by
    rintro ν rfl I _ hI hd G hG
    obtain rfl : G = H' := Lp.ext hG
    have : I = FilteredIto.CommonIntegral.itoIntegralCLMT hB T :=
      ContinuousLinearMap.coeFn_injective
        (hd.equalizer I.continuous (FilteredIto.CommonIntegral.itoIntegralCLMT hB T).continuous
          (funext hI))
    rw [this]
  have := (isBracket_brownian hB).isFiniteMeasure_doleans_of_memLp T hL2
  refine key _ hν _ (fun V ↦ ?_) ((isBracket_brownian hB).denseRange_simple T) H h
  refine Lp.ext (((isBracket_brownian hB).integralCLM_simple hBm hL2 T V).trans ?_)
  rw [FilteredIto.CommonIntegral.itoIntegralCLMT_simpleAssembly]
  refine (EventuallyEq.trans ?_ (FilteredIto.CommonL2.memLp_itoSimple hB hB.measurable_eval
    V.val).coeFn_toLp.symm)
  refine .of_forall fun ω ↦ ?_
  rw [simpleIntegral_horizon]
  rfl

end MathFinLib
