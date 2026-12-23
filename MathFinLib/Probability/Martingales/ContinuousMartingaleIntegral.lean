/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.DoleansMeasure
public import MathFinLib.Probability.Brownian.BrownianMartingale
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonIntegral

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

/-- The elementary integral of a simple process, written out. -/
theorem simpleIntegral_apply (V : SimpleProcess ℝ 𝓕) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V X t ω
      = ∑ p ∈ V.value.support, V.value p ω * (X (min p.2 t) ω - X (min p.1 t) ω) := by
  simp only [SimpleProcess.integral, ContinuousLinearMap.mul_apply', Finsupp.sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [stoppedProcess, ← WithTop.coe_min, coe_untopA]

/-- **The elementary integral against a martingale is a martingale.** -/
theorem martingale_simpleIntegral [IsFiniteMeasure P] (hM : Martingale M 𝓕 P)
    (V : SimpleProcess ℝ 𝓕) :
    Martingale (SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V M) 𝓕 P := by
  have e : SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V M
      = ∑ p ∈ V.value.support,
        fun t ω ↦ V.value p ω * (M (min p.2 t) ω - M (min p.1 t) ω) := by
    funext t ω
    simp only [simpleIntegral_apply, Finset.sum_apply]
  rw [e]
  exact Finset.sum_induction _ (fun X ↦ Martingale X 𝓕 P) (fun _ _ ↦ Martingale.add)
    (martingale_zero _ _ _) fun p hp ↦
      martingale_mul_increment hM (V.le_of_mem_support_value p hp)
        (V.measurable_value p).stronglyMeasurable (C := V.valueBound)
        fun ω ↦ V.value_le_valueBound p ω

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

/-- A simple integral against an `L²` process is square integrable. -/
theorem memLp_simpleIntegral [IsFiniteMeasure P] (hL2 : ∀ t, MemLp (M t) 2 P) (T : ℝ≥0)
    (V : TBoundedSP T 𝓕) :
    MemLp (SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V.val M T) 2 P := by
  have e : SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V.val M T
      = fun ω ↦ ∑ p ∈ V.val.value.support, V.val.value p ω * (M p.2 ω - M p.1 ω) :=
    funext (simpleIntegral_horizon V M)
  rw [e]
  exact memLp_finsetSum _ fun p _ ↦ (MemLp.of_bound (p := ∞)
    ((V.val.measurable_value p).mono (𝓕.le _) le_rfl).aestronglyMeasurable _
    (.of_forall fun ω ↦ V.val.value_le_valueBound p ω)).mul ((hL2 p.2).sub (hL2 p.1))

/-- The terminal elementary integral, as a linear map into `L²(P)`. -/
noncomputable def simpleTerminal [IsFiniteMeasure P] (hL2 : ∀ t, MemLp (M t) 2 P)
    (T : ℝ≥0) : TBoundedSP T 𝓕 →ₗ[ℝ] Lp ℝ 2 P where
  toFun V := (memLp_simpleIntegral hL2 T V).toLp _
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

/-! ### The covariance of two increments -/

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

/-- **The covariance of two weighted increments** is the mean of the product of the weights times
the increase of the bracket over the overlap of the two intervals. -/
theorem integral_increment_mul_increment {a b c d : ℝ≥0} (hab : a ≤ b) (hcd : c ≤ d)
    {W Z : Ω → ℝ} (hW : StronglyMeasurable[𝓕 a] W) (hZ : StronglyMeasurable[𝓕 c] Z)
    {C D : ℝ} (hC : ∀ ω, ‖W ω‖ ≤ C) (hD : ∀ ω, ‖Z ω‖ ≤ D) :
    ∫ ω, W ω * (M b ω - M a ω) * (Z ω * (M d ω - M c ω)) ∂P
      = ∫ ω, W ω * Z ω * (A (max (max a c) (min b d)) ω - A (max a c) ω) ∂P := by
  wlog hac : a ≤ c generalizing a b c d W Z C D
  · have h := this hcd hab hZ hW hD hC (le_of_not_ge hac)
    rw [max_comm c a, min_comm d b] at h
    calc ∫ ω, W ω * (M b ω - M a ω) * (Z ω * (M d ω - M c ω)) ∂P
        = ∫ ω, Z ω * (M d ω - M c ω) * (W ω * (M b ω - M a ω)) ∂P :=
          integral_congr_ae (.of_forall fun ω ↦ by ring)
      _ = _ := h.trans (integral_congr_ae (.of_forall fun ω ↦ by ring))
  have hWm : MemLp W ∞ P :=
    .of_bound (hW.mono (𝓕.le a)).aestronglyMeasurable C (.of_forall hC)
  have hZm : MemLp Z ∞ P :=
    .of_bound (hZ.mono (𝓕.le c)).aestronglyMeasurable D (.of_forall hD)
  have hΔ (x y : ℝ≥0) : MemLp (fun ω ↦ M y ω - M x ω) 2 P := (hL2 y).sub (hL2 x)
  have hprod (x y z w : ℝ≥0) : Integrable
      (fun ω ↦ W ω * (M y ω - M x ω) * (Z ω * (M w ω - M z ω))) P :=
    (hWm.mul (hΔ x y) : MemLp (fun ω ↦ W ω * (M y ω - M x ω)) 2 P).integrable_mul
      (hZm.mul (hΔ z w) : MemLp (fun ω ↦ Z ω * (M w ω - M z ω)) 2 P)
  -- increments that do not overlap are orthogonal
  have horth {x y z w : ℝ≥0} (hzw : z ≤ w) (hax : a ≤ z) (hcx : c ≤ z) (hy : y ≤ z)
      (hxy : x ≤ y) :
      ∫ ω, W ω * (M y ω - M x ω) * (Z ω * (M w ω - M z ω)) ∂P = 0 := by
    have hm : StronglyMeasurable[𝓕 z] fun ω ↦ W ω * (M y ω - M x ω) * Z ω :=
      ((hW.mono (𝓕.mono hax)).mul (((hM.stronglyAdapted y).mono (𝓕.mono hy)).sub
        ((hM.stronglyAdapted x).mono (𝓕.mono (hxy.trans hy))))).mul (hZ.mono (𝓕.mono hcx))
    have e : (fun ω ↦ W ω * (M y ω - M x ω) * Z ω * (M w ω - M z ω))
        = fun ω ↦ W ω * (M y ω - M x ω) * (Z ω * (M w ω - M z ω)) := by
      funext ω
      ring
    have h := integral_mul_increment_min_eq_zero hM hzw (t := w) hm
      (by rw [min_self, min_eq_left hzw, e]; exact hprod x y z w)
    rwa [min_self, min_eq_left hzw, e] at h
  rw [max_eq_right hac]
  rcases le_or_gt b c with hbc | hcb
  · rw [max_eq_left ((min_le_left b d).trans hbc), horth hcd hac le_rfl hbc hab]
    simp
  set h := min b d with hh
  have hch : c ≤ h := le_min hcb.le hcd
  have hhb : h ≤ b := min_le_left _ _
  have hhd : h ≤ d := min_le_right _ _
  rw [max_eq_right hch]
  have hWZ : StronglyMeasurable[𝓕 c] fun ω ↦ W ω * Z ω := (hW.mono (𝓕.mono hac)).mul hZ
  have hWZb (ω : Ω) : ‖W ω * Z ω‖ ≤ C * D := by
    rw [norm_mul]
    exact mul_le_mul (hC ω) (hD ω) (norm_nonneg _) ((norm_nonneg _).trans (hC ω))
  have h1 : ∫ ω, W ω * (M c ω - M a ω) * (Z ω * (M d ω - M c ω)) ∂P = 0 :=
    horth hcd hac le_rfl le_rfl hac
  have h2 : ∫ ω, W ω * (M h ω - M c ω) * (Z ω * (M d ω - M h ω)) ∂P = 0 :=
    horth hhd (hac.trans hch) hch le_rfl hch
  have h3 : ∫ ω, W ω * (M b ω - M h ω) * (Z ω * (M h ω - M c ω)) ∂P = 0 := by
    have hm : StronglyMeasurable[𝓕 h] fun ω ↦ W ω * Z ω * (M h ω - M c ω) :=
      (hWZ.mono (𝓕.mono hch)).mul
        ((hM.stronglyAdapted h).sub ((hM.stronglyAdapted c).mono (𝓕.mono hch)))
    have e : (fun ω ↦ W ω * Z ω * (M h ω - M c ω) * (M b ω - M h ω))
        = fun ω ↦ W ω * (M b ω - M h ω) * (Z ω * (M h ω - M c ω)) := by
      funext ω
      ring
    have h' := integral_mul_increment_min_eq_zero hM hhb (t := b) hm
      (by rw [min_self, min_eq_left hhb, e]; exact hprod h b c h)
    rwa [min_self, min_eq_left hhb, e] at h'
  have h4 (ω : Ω) : (M b ω - M h ω) * (M d ω - M h ω) = 0 := by
    rcases le_total b d with hbd | hdb
    · rw [hh, min_eq_left hbd, sub_self, zero_mul]
    · rw [hh, min_eq_right hdb, sub_self, mul_zero]
  have hsplit : ∫ ω, W ω * (M b ω - M a ω) * (Z ω * (M d ω - M c ω)) ∂P
      = ∫ ω, W ω * Z ω * (M h ω - M c ω) ^ 2 ∂P := by
    have hsq : Integrable (fun ω ↦ W ω * Z ω * (M h ω - M c ω) ^ 2) P :=
      (hprod c h c h).congr (.of_forall fun ω ↦ by ring)
    calc ∫ ω, W ω * (M b ω - M a ω) * (Z ω * (M d ω - M c ω)) ∂P
        = ∫ ω, (W ω * (M c ω - M a ω) * (Z ω * (M d ω - M c ω))
            + W ω * (M h ω - M c ω) * (Z ω * (M d ω - M h ω))
            + W ω * (M b ω - M h ω) * (Z ω * (M h ω - M c ω))
            + W ω * Z ω * (M h ω - M c ω) ^ 2) ∂P :=
          integral_congr_ae (.of_forall fun ω ↦ by
            linear_combination W ω * Z ω * h4 ω)
      _ = ∫ ω, W ω * Z ω * (M h ω - M c ω) ^ 2 ∂P := by
          have i1 := hprod a c c d
          have i2 := hprod c h h d
          have i3 := hprod h b c h
          have i12 : Integrable (fun ω ↦ W ω * (M c ω - M a ω) * (Z ω * (M d ω - M c ω))
              + W ω * (M h ω - M c ω) * (Z ω * (M d ω - M h ω))) P := i1.add i2
          have i123 : Integrable (fun ω ↦ W ω * (M c ω - M a ω) * (Z ω * (M d ω - M c ω))
              + W ω * (M h ω - M c ω) * (Z ω * (M d ω - M h ω))
              + W ω * (M b ω - M h ω) * (Z ω * (M h ω - M c ω))) P := i12.add i3
          rw [integral_add i123 hsq, integral_add i12 i3, integral_add i1 i2, h1, h2, h3]
          ring
  rw [hsplit, hA.integral_mul_sq_increment hM hL2 hch hWZ hWZb]

end Covariance

/-! ### The isometry for simple integrands -/

variable [IsProbabilityMeasure P] (hM : Martingale M 𝓕 P) (hL2 : ∀ t, MemLp (M t) 2 P)
  (T : ℝ≥0)

include hM hL2

/-- **The Itô isometry for simple integrands**: `E[(V ● M)_T²] = ∫ V² dν`. -/
theorem integral_sq_simple (V : TBoundedSP T 𝓕) :
    ∫ ω, (SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V.val M T ω) ^ 2 ∂P
      = ∫ z, (V.val z.1 z.2) ^ 2 ∂hA.doleans T := by
  have hint := hA.integrable (hL2 T).integrable_sq
  have := hA.isFiniteMeasure_doleans T hint
  set S := V.val.value.support with hS
  set v := V.val.value with hv
  have hle (p) (hp : p ∈ S) : p.1 ≤ p.2 := V.val.le_of_mem_support_value p hp
  have hvm (p : ℝ≥0 × ℝ≥0) : StronglyMeasurable[𝓕 p.1] (v p) :=
    (V.val.measurable_value p).stronglyMeasurable
  have hvb (p : ℝ≥0 × ℝ≥0) (ω : Ω) : ‖v p ω‖ ≤ V.val.valueBound := V.val.value_le_valueBound p ω
  have hXL2 (p : ℝ≥0 × ℝ≥0) : MemLp (fun ω ↦ v p ω * (M p.2 ω - M p.1 ω)) 2 P :=
    (MemLp.of_bound (p := ∞) ((hvm p).mono (𝓕.le _)).aestronglyMeasurable _
      (.of_forall (hvb p))).mul ((hL2 p.2).sub (hL2 p.1))
  set g : ℝ≥0 × ℝ≥0 → ℝ≥0 × Ω → ℝ := fun p z ↦
    (Ioc p.1 p.2).indicator (fun _ ↦ v p z.2) z.1 with hg
  have hgm (p : ℝ≥0 × ℝ≥0) : StronglyMeasurable[𝓕.predictable] (g p) :=
    stronglyMeasurable_predictable_band p.1 p.2 (hvm p)
  have hgL2 (p : ℝ≥0 × ℝ≥0) : MemLp (g p) 2 (hA.doleans T) :=
    MemLp.of_bound (hgm p).aestronglyMeasurable V.val.valueBound (.of_forall fun z ↦
      (norm_indicator_le_norm_self (fun _ ↦ v p z.2) z.1).trans (hvb p z.2))
  have hcov (p) (hp : p ∈ S) (q) (hq : q ∈ S) :
      ∫ ω, v p ω * (M p.2 ω - M p.1 ω) * (v q ω * (M q.2 ω - M q.1 ω)) ∂P
        = ∫ z, g p z * g q z ∂hA.doleans T := by
    rw [hA.integral_increment_mul_increment hM hL2 (hle p hp) (hle q hq) (hvm p) (hvm q)
      (hvb p) (hvb q)]
    set lo := max p.1 q.1 with hlo
    set hi := max lo (min p.2 q.2) with hhi
    have hW : StronglyMeasurable[𝓕 lo] fun ω ↦ v p ω * v q ω :=
      ((hvm p).mono (𝓕.mono (le_max_left _ _))).mul ((hvm q).mono (𝓕.mono (le_max_right _ _)))
    have hloT : lo ≤ T := max_le ((hle p hp).trans (V.property p hp))
      ((hle q hq).trans (V.property q hq))
    have hb := hA.integral_doleans_band T hint (le_max_left lo (min p.2 q.2))
      (max_le hloT ((min_le_left _ _).trans (V.property p hp))) hW
      (C := V.val.valueBound * V.val.valueBound) fun ω ↦ by
        rw [norm_mul]
        exact mul_le_mul (hvb p ω) (hvb q ω) (norm_nonneg _) (V.val.valueBound_nonneg)
    refine hb.symm.trans (integral_congr_ae (.of_forall fun z ↦ ?_))
    have hI : Ioc lo hi = Ioc p.1 p.2 ∩ Ioc q.1 q.2 := by
      rw [Ioc_inter_Ioc, hhi]
      rcases le_total lo (min p.2 q.2) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h, Ioc_self, Ioc_eq_empty h.not_gt]
    change (Ioc lo hi).indicator (fun _ ↦ v p z.2 * v q z.2) z.1 = g p z * g q z
    rw [hI, hg]
    exact Set.inter_indicator_mul (fun _ ↦ v p z.2) (fun _ ↦ v q z.2) z.1
  have hae : ∀ᵐ z ∂hA.doleans T, (V.val z.1 z.2) ^ 2 = ∑ p ∈ S, ∑ q ∈ S, g p z * g q z := by
    filter_upwards [hA.ae_fst_mem_Ioc_doleans T] with z hz
    have h0 : z.1 ∉ ({⊥} : Set ℝ≥0) := by
      simpa [NNReal.bot_eq_zero] using hz.1.ne'
    rw [SimpleProcess.apply_eq, Set.indicator_of_notMem h0, zero_add, Finsupp.sum, sq,
      Finset.sum_mul_sum]
  calc ∫ ω, (SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V.val M T ω) ^ 2 ∂P
      = ∫ ω, ∑ p ∈ S, ∑ q ∈ S,
          v p ω * (M p.2 ω - M p.1 ω) * (v q ω * (M q.2 ω - M q.1 ω)) ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ by
          simp only [simpleIntegral_horizon, sq, Finset.sum_mul_sum, hS, hv])
    _ = ∑ p ∈ S, ∑ q ∈ S, ∫ z, g p z * g q z ∂hA.doleans T := by
        have hi (p q : ℝ≥0 × ℝ≥0) : Integrable (fun ω ↦
            v p ω * (M p.2 ω - M p.1 ω) * (v q ω * (M q.2 ω - M q.1 ω))) P :=
          (hXL2 p).integrable_mul (hXL2 q)
        rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hi p q]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [integral_finsetSum _ fun q _ ↦ hi p q]
        exact Finset.sum_congr rfl fun q hq ↦ hcov p hp q hq
    _ = ∫ z, (V.val z.1 z.2) ^ 2 ∂hA.doleans T := by
        have hi (p q : ℝ≥0 × ℝ≥0) : Integrable (fun z ↦ g p z * g q z) (hA.doleans T) :=
          (hgL2 p).integrable_mul (hgL2 q)
        rw [integral_congr_ae hae,
          integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hi p q]
        exact Finset.sum_congr rfl fun p _ ↦ (integral_finsetSum _ fun q _ ↦ hi p q).symm

/-! ### The integral on `L²(ν)` -/

omit hM hL2 [IsProbabilityMeasure P] in
/-- The Doléans measure as a finite measure, when `M_T` is square integrable. -/
theorem isFiniteMeasure_doleans_of_memLp [IsFiniteMeasure P] (hL2 : ∀ t, MemLp (M t) 2 P) :
    IsFiniteMeasure (hA.doleans T) :=
  hA.isFiniteMeasure_doleans T (hA.integrable (hL2 T).integrable_sq)

theorem norm_simpleTerminal (V : TBoundedSP T 𝓕)
    [IsFiniteMeasure (hA.doleans T)] :
    ‖simpleTerminal hL2 T V‖ = ‖simpleAssemblyOfMeasure T 𝓕 (hA.doleans T) V‖ := by
  have h (ρ : Type _) [MeasurableSpace ρ] (μ : Measure ρ) (f : Lp ℝ 2 μ) :
      ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [sq])
  have h2 : ‖simpleAssemblyOfMeasure T 𝓕 (hA.doleans T) V‖ ^ 2
      = ∫ z, (V.val z.1 z.2) ^ 2 ∂hA.doleans T := by
    rw [@h (ℝ≥0 × Ω) 𝓕.predictable]
    exact integral_congr_ae ((coeFn_simpleAssemblyOfMeasure T 𝓕 _ V).mono fun z hz ↦ by
      change _ ^ 2 = _ ^ 2
      rw [hz]
      rfl)
  have h1 : ‖simpleTerminal hL2 T V‖ ^ 2
      = ∫ ω, (SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V.val M T ω) ^ 2 ∂P := by
    rw [h]
    exact integral_congr_ae ((memLp_simpleIntegral hL2 T V).coeFn_toLp.mono fun ω hω ↦ by
      change ((memLp_simpleIntegral hL2 T V).toLp _ ω) ^ 2 = _
      rw [hω])
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    ((h1.trans (hA.integral_sq_simple hM hL2 T V)).trans h2.symm)

omit hM hL2 [IsProbabilityMeasure P] in
/-- Simple integrands are dense in `L²(ν)`. -/
theorem denseRange_simple [SFinite P] [IsFiniteMeasure (hA.doleans T)] :
    DenseRange (simpleAssemblyOfMeasure T 𝓕 (hA.doleans T)) :=
  (dense_span_rectangles T 𝓕 _ (hA.ae_fst_mem_Ioc_doleans T)).mono fun _ hf ↦
    LinearMap.mem_range.1 <| Submodule.span_le.2
      (by rintro _ ⟨a, b, hab, hbT, F, hF, rfl⟩; exact LinearMap.mem_range_self _ _) hf

/-- **The stochastic integral on `(0, T]`** against a square-integrable martingale with bracket
`A`, on `L²` of the Doléans measure. -/
noncomputable def integralCLM : Lp ℝ 2 (hA.doleans T) →L[ℝ] Lp ℝ 2 P :=
  have := hA.isFiniteMeasure_doleans_of_memLp T hL2
  (simpleTerminal hL2 T).extendOfNorm (simpleAssemblyOfMeasure T 𝓕 (hA.doleans T))

/-- **The Itô isometry**: `‖∫₀ᵀ H dM‖_{L²(P)} = ‖H‖_{L²(ν)}`. -/
theorem norm_integralCLM (H : Lp ℝ 2 (hA.doleans T)) : ‖hA.integralCLM hL2 T H‖ = ‖H‖ := by
  have := hA.isFiniteMeasure_doleans_of_memLp T hL2
  exact LinearMap.norm_extendOfNorm_eq_of_isometry (hA.denseRange_simple T)
    (fun V ↦ hA.norm_simpleTerminal hM hL2 T V) H

/-- On a simple integrand the integral is the elementary one. -/
theorem integralCLM_simple [IsFiniteMeasure (hA.doleans T)] (V : TBoundedSP T 𝓕) :
    hA.integralCLM hL2 T (simpleAssemblyOfMeasure T 𝓕 (hA.doleans T) V)
      =ᵐ[P] SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V.val M T := by
  have h : hA.integralCLM hL2 T (simpleAssemblyOfMeasure T 𝓕 (hA.doleans T) V)
      = simpleTerminal hL2 T V :=
    LinearMap.extendOfNorm_eq (hA.denseRange_simple T)
      ⟨1, fun W ↦ by rw [one_mul]; exact (hA.norm_simpleTerminal hM hL2 T W).le⟩ V
  rw [h]
  exact (memLp_simpleIntegral hL2 T V).coeFn_toLp

/-! ### The integral as a continuous martingale -/

variable [𝓕.IsComplete P] (hc : ∀ ω, Continuous fun t ↦ M t ω)

include hc

/-- There is a continuous martingale, started at `0` and constant after `T`, whose terminal value
is `∫₀ᵀ H dM`. -/
theorem exists_integralProcess (H : Lp ℝ 2 (hA.doleans T)) :
    ∃ N : ℝ≥0 → Ω → ℝ, Martingale N 𝓕 P ∧ (∀ ω, Continuous fun t ↦ N t ω) ∧
      (∀ t ω, N (min t T) ω = N t ω) ∧ (∀ t, MemLp (N t) 2 P) ∧ (∀ ω, N 0 ω = 0) ∧
      N T =ᵐ[P] hA.integralCLM hL2 T H := by
  have := hA.isFiniteMeasure_doleans_of_memLp T hL2
  -- simple integrands converging fast to `H`
  have happ (n : ℕ) : ∃ V : TBoundedSP T 𝓕,
      ‖H - simpleAssemblyOfMeasure T 𝓕 (hA.doleans T) V‖ < (1 / 2) ^ n := by
    obtain ⟨V, hV⟩ := (hA.denseRange_simple T).exists_dist_lt H (ε := (1 / 2) ^ n) (by positivity)
    exact ⟨V, by rwa [dist_eq_norm] at hV⟩
  choose V hV using happ
  set X : ℕ → ℝ≥0 → Ω → ℝ := fun n ↦
    SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) (V n).val M with hX
  have hXT (n : ℕ) : (simpleTerminal hL2 T (V n) : Ω → ℝ) =ᵐ[P] X n T :=
    (memLp_simpleIntegral hL2 T (V n)).coeFn_toLp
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
      (fun n ↦ memLp_simpleIntegral hL2 T (V n)) hβ0 hgap
  refine ⟨N, hN, hNc, hNT, hNL2, fun ω ↦ hN0 ω fun n ↦ ?_, ?_⟩
  · simp only [hX, simpleIntegral_apply]
    exact Finset.sum_eq_zero fun p _ ↦ by simp
  -- identify the terminal value as the limit in `L²`
  have h1 : Tendsto (fun n ↦ simpleTerminal hL2 T (V n)) atTop
      (𝓝 (hA.integralCLM hL2 T H)) := by
    have hH : Tendsto (fun n ↦ simpleAssemblyOfMeasure T 𝓕 (hA.doleans T) (V n)) atTop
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
noncomputable def integralProcess (H : Lp ℝ 2 (hA.doleans T)) : ℝ≥0 → Ω → ℝ :=
  (hA.exists_integralProcess hM hL2 T hc H).choose

variable (H : Lp ℝ 2 (hA.doleans T))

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
    (H : Lp ℝ 2 ((isBracket_brownian hB).doleans T))
    (H' : Lp ℝ 2 (trimMeasureT (μ := P) T 𝓕)) (h : ⇑H =ᵐ[(isBracket_brownian hB).doleans T] ⇑H') :
    (isBracket_brownian hB).integralCLM hL2 T H
      = FilteredIto.CommonIntegral.itoIntegralCLMT hB T H' := by
  have hν : (isBracket_brownian hB).doleans T = trimMeasureT (μ := P) T 𝓕 :=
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
