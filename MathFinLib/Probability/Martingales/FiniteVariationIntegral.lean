/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Martingales.ContinuousBracket
public import MathFinLib.Probability.Martingales.DriftUniqueness
public import MathFinLib.Probability.Martingales.FiniteVariationLocalMartingale
public import MathFinLib.Probability.Martingales.Semimartingale.IntegralOperator
public import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Mathlib.Order.SuccPred.IntervalSucc

/-!
# The integral against a finite-variation process

For an adapted càdlàg process `A` with paths of locally bounded variation, started at `0`, and a
predictable `H` bounded on bounded time intervals, `∫ H dA` over `(0, t]` is defined path by path as
the difference of the Lebesgue–Stieltjes integrals against the total variation `V` of `A` and
against `V − A`. The paths may jump. Any other way of writing `A` as a difference of increasing
processes gives the same integral. It is linear in `H`, adapted, càdlàg in `t` with the jumps
`H ΔA`, of locally bounded variation, equal to the elementary integral on simple integrands, and
continuous under dominated convergence. If the paths of the process are continuous, so are those of
the integral.

* **`A` is an integrator** for every finite measure `P`. The finite measure
  `ν(S) = E[∫_{(0,T]} 1_S |dA| / (1 + V_T)]` controls `A` on `[0, T]`: the supremum of `|∫ H dA|` up
  to `T` is at most `∫ |H| |dA|`, and `V_T` is bounded outside a set of small probability.
* **The integral along the paths is the integral against `A`** in the sense of `IsIntegralOperator`,
  for a finite measure and a complete filtration. A locally bounded `H` is bounded on bounded time
  intervals along almost every path. On the other paths the integral is set to `0`, and completeness
  makes the result adapted.
* **The vector measure of a path.** A path stopped at `T` has bounded variation, and `∫ H dA` is the
  integral of `H` against its vector measure (`BoundedVariationOn.vectorMeasure`).

## Main definitions

* `IsCadlagFiniteVariation`: adapted, càdlàg, of locally bounded variation, started at `0`.
* `IsCadlagFiniteVariation.integral`: the pathwise integral `∫_{(0,t]} H dA`.
* `IsCadlagFiniteVariation.controlMeasure`: the measure `ν` above.
* `IsCadlagFiniteVariation.stieltjesOperator`: the integral, set to `0` along the paths on which `H`
  is unbounded on a bounded time interval.
* `IsFiniteVariationProcess`: the processes of finite variation with continuous paths.

## Main results

* `IsCadlagFiniteVariation.add`, `const_smul`, `sub`, `stoppedProcess`: processes of finite
  variation form a vector space, closed under stopping.
* `IsCadlagFiniteVariation.integral_eq_sub`: independence of the decomposition of `A`.
* `IsCadlagIncreasing.integral_eq_pathIntegral`: the integral against an increasing process.
* `IsCadlagFiniteVariation.integral_simple`: on simple integrands it is the elementary sum.
* `IsCadlagFiniteVariation.eNorm_integral_le`: `|∫ H dA| ≤ ∫ |H| |dA|`.
* `IsCadlagFiniteVariation.integral_sub_leftLim`, `IsCadlagFiniteVariation.integral_of_single_jump`:
  the jumps of the integral, and the integral against a path which jumps once.
* `IsCadlagFiniteVariation.isIntegrator`, `IsCadlagFiniteVariation.isIntegralOperator`: a process of
  finite variation is an integrator, and its integral is the Stieltjes integral.
* `IsCadlagFiniteVariation.tendstoUcp_integral`: dominated convergence, uniformly on bounded time
  intervals in probability.
* `IsCadlagFiniteVariation.setIntegral_vectorMeasure_eq`: the integral against the vector measure.
* `isFiniteVariationProcess_const_mul_time`: the process `b t` has finite variation.
* `isFiniteVariationProcess_driftPath_min`: the integral of a predictable rate that is integrable
  on `(0, T]`, stopped at `T`, is a continuous process of finite variation.
* `IsFiniteVariationProcess.continuous_integral`: the integral against a continuous process is
  continuous.

## References

* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], chapter 0, §4, and
  IV.1
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter II

## Tags

finite variation, Lebesgue–Stieltjes integral, semimartingale, predictable integrand, càdlàg, jumps,
integrator, vector measure, MSC 60H05, MSC 60G07, MSC 28A25
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open IsCadlagIncreasing (mass mass_ne_zero mass_ne_top)
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {A B C F : ℝ≥0 → Ω → ℝ} {H G : ℝ≥0 × Ω → ℝ}

/-- `A` has **finite variation**, jumps allowed: adapted, started at `0`, with càdlàg paths which
have bounded variation on bounded time intervals. -/
structure IsCadlagFiniteVariation (𝓕 : Filtration ℝ≥0 mΩ) (A : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : StronglyAdapted 𝓕 A
  cadlag : ∀ ω, IsCadlag (A · ω)
  zero : ∀ ω, A 0 ω = 0
  boundedVariation : ∀ ω, LocallyBoundedVariationOn (A · ω) univ

/-- The variation of a right-continuous path of locally bounded variation is right-continuous. -/
theorem isRightContinuous_variationOnFromTo {g : ℝ≥0 → ℝ} (hg : IsRightContinuous g)
    (hbv : LocallyBoundedVariationOn g univ) (a : ℝ≥0) :
    IsRightContinuous (variationOnFromTo g univ a) := fun x ↦ by
  set b := min a x
  set s := Icc b (max a x + 1)
  have hx : x ∈ s := ⟨min_le_right _ _, (le_max_right _ _).trans le_self_add⟩
  have ha : a ∈ s := ⟨min_le_left _ _, (le_max_left _ _).trans le_self_add⟩
  have hs : BoundedVariationOn g s := by
    simpa only [univ_inter] using hbv b (max a x + 1) (mem_univ _) (mem_univ _)
  have h := hs.continuousWithinAt_variationOnFromTo_inter_Ici ha hx
    ((continuousWithinAt_Ioi_iff_Ici.1 (hg x)).mono inter_subset_right)
  have hsx : s ∈ 𝓝[Ioi x] x := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds ((le_max_right a x).trans_lt (lt_add_one _)))] with t h1 h2
    exact ⟨(min_le_right _ _).trans (le_of_lt h1), le_of_lt h2⟩
  have e {t : ℝ≥0} (ht : t ∈ s) : variationOnFromTo g s a t = variationOnFromTo g univ a t := by
    simp only [variationOnFromTo, univ_inter]
    rw [inter_eq_self_of_subset_right (Icc_subset_Icc ha.1 ht.2),
      inter_eq_self_of_subset_right (Icc_subset_Icc ht.1 ha.2)]
  have h2 : ContinuousWithinAt (variationOnFromTo g s a) (Ioi x) x := by
    refine h.mono_of_mem_nhdsWithin ?_
    exact inter_mem hsx (mem_of_superset self_mem_nhdsWithin fun t ht ↦ le_of_lt ht)
  exact h2.congr_of_eventuallyEq (mem_of_superset hsx fun t ht ↦ (e ht).symm) (e hx).symm

/-- The deterministic process which jumps by `x ≥ 0` at the time `a > 0` is increasing. -/
theorem isCadlagIncreasing_single_jump (𝓕 : Filtration ℝ≥0 mΩ) {a : ℝ≥0} (ha : 0 < a) {x : ℝ}
    (hx : 0 ≤ x) : IsCadlagIncreasing 𝓕 fun (t : ℝ≥0) (_ : Ω) ↦ if a ≤ t then x else 0 where
  adapted _ := stronglyMeasurable_const
  rightContinuous _ s := by
    refine (continuousWithinAt_const (b := if a ≤ s then x else 0)).congr_of_eventuallyEq ?_ rfl
    rcases le_or_gt a s with h | h
    · filter_upwards [self_mem_nhdsWithin] with r (hr : s < r)
      rw [ite_eq_left h, ite_eq_left (h.trans hr.le)]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with r (hr : r < a)
      rw [ite_eq_right h.not_ge, ite_eq_right hr.not_ge]
  zero _ := ite_eq_right ha.not_ge
  mono _ r s hrs := by
    by_cases h : a ≤ r
    · simp only [ite_eq_left h, ite_eq_left (h.trans hrs), le_refl]
    · simp only [ite_eq_right h]
      exact ite_nonneg hx le_rfl

/-- **A process which jumps once has finite variation**: an adapted process whose path is `0` before
the time `a ω > 0` and `c ω` from `a ω` on. -/
theorem isCadlagFiniteVariation_of_single_jump (hA : StronglyAdapted 𝓕 A) {a : Ω → ℝ≥0}
    (ha : ∀ ω, 0 < a ω) {c : Ω → ℝ} (h : ∀ t ω, A t ω = if a ω ≤ t then c ω else 0) :
    IsCadlagFiniteVariation 𝓕 A := by
  have hp (ω : Ω) := isCadlagIncreasing_single_jump 𝓕 (ha ω) (le_max_right (c ω) 0)
  have hn (ω : Ω) := isCadlagIncreasing_single_jump 𝓕 (ha ω) (le_max_right (-c ω) 0)
  have e (ω : Ω) : (A · ω) = fun t ↦
      (if a ω ≤ t then max (c ω) 0 else 0) - if a ω ≤ t then max (-c ω) 0 else 0 := by
    funext t
    rw [h]
    split_ifs
    · exact (max_zero_sub_max_neg_zero_eq_self _).symm
    · exact (sub_zero 0).symm
  refine ⟨hA, fun ω ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_⟩
  · rw [e]
    exact ((hp ω).cadlag ω).sub ((hn ω).cadlag ω)
  · rw [h, ite_eq_right (ha ω).not_ge]
  · rw [e]
    exact locallyBoundedVariationOn_sub (((hp ω).mono ω).monotoneOn _).locallyBoundedVariationOn
      (((hn ω).mono ω).monotoneOn _).locallyBoundedVariationOn

/-- An increasing process has finite variation. -/
theorem IsCadlagIncreasing.isCadlagFiniteVariation (hB : IsCadlagIncreasing 𝓕 B) :
    IsCadlagFiniteVariation 𝓕 B :=
  ⟨hB.adapted, hB.cadlag, hB.zero, fun ω ↦ ((hB.mono ω).monotoneOn _).locallyBoundedVariationOn⟩

theorem IsCadlagFiniteVariation.add (hA : IsCadlagFiniteVariation 𝓕 A)
    (hB : IsCadlagFiniteVariation 𝓕 B) : IsCadlagFiniteVariation 𝓕 (A + B) where
  adapted := hA.adapted.add hB.adapted
  cadlag ω := (hA.cadlag ω).add (hB.cadlag ω)
  zero ω := by simp [hA.zero, hB.zero]
  boundedVariation ω :=
    locallyBoundedVariationOn_add (hA.boundedVariation ω) (hB.boundedVariation ω)

/-- A multiple of a process of finite variation has finite variation. -/
theorem IsCadlagFiniteVariation.const_smul (hA : IsCadlagFiniteVariation 𝓕 A) (a : ℝ) :
    IsCadlagFiniteVariation 𝓕 (a • A) where
  adapted t := (hA.adapted t).const_smul a
  cadlag ω := (hA.cadlag ω).const_smul a
  zero ω := by simp [hA.zero]
  boundedVariation ω :=
    (lipschitzWith_smul a).comp_locallyBoundedVariationOn (hA.boundedVariation ω)

/-- The negative of a process of finite variation has finite variation. -/
theorem IsCadlagFiniteVariation.neg (hA : IsCadlagFiniteVariation 𝓕 A) :
    IsCadlagFiniteVariation 𝓕 (-A) := by
  simpa only [neg_one_smul] using hA.const_smul (-1)

/-- The difference of two processes of finite variation has finite variation. -/
theorem IsCadlagFiniteVariation.sub (hA : IsCadlagFiniteVariation 𝓕 A)
    (hB : IsCadlagFiniteVariation 𝓕 B) : IsCadlagFiniteVariation 𝓕 (A - B) :=
  sub_eq_add_neg A B ▸ hA.add hB.neg

/-- A process of finite variation stopped at a stopping time has finite variation. -/
theorem IsCadlagFiniteVariation.stoppedProcess (hA : IsCadlagFiniteVariation 𝓕 A)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsCadlagFiniteVariation 𝓕 (MeasureTheory.stoppedProcess A τ) where
  adapted := stronglyAdapted_stoppedProcess hA.adapted (fun ω ↦ (hA.cadlag ω).isRightContinuous) hτ
  cadlag ω := (hA.cadlag ω).comp_of_monotone_of_continuous (monotone_untopA_min (τ ω))
    (continuous_untopA_min (τ ω))
  zero ω := by simp only [MeasureTheory.stoppedProcess, untopA_min_zero, hA.zero]
  boundedVariation ω := fun a b _ _ ↦ by
    have hm := monotone_untopA_min (τ ω)
    exact ne_top_of_le_ne_top (hA.boundedVariation ω _ _ (mem_univ _) (mem_univ _))
      (eVariationOn.comp_le_of_monotoneOn (A · ω) _ (hm.monotoneOn _)
        fun _ ht ↦ ⟨mem_univ _, hm ht.2.1, hm ht.2.2⟩)

namespace IsCadlagFiniteVariation

variable (hA : IsCadlagFiniteVariation 𝓕 A)

include hA

/-- The total variation of `A` is an increasing process. -/
theorem variation : IsCadlagIncreasing 𝓕 (variationProcess A 0) where
  adapted _ := (hA.adapted.measurable_variationProcess_of_continuousWithinAt_Ioi
    (fun ω ↦ (hA.cadlag ω).isRightContinuous) zero_le).stronglyMeasurable
  rightContinuous ω :=
    isRightContinuous_variationOnFromTo (hA.cadlag ω).isRightContinuous (hA.boundedVariation ω) 0
  zero _ := variationOnFromTo.self _ _ _
  mono ω := monotone_variationProcess (hA.boundedVariation ω) 0

/-- The variation minus `A` is an increasing process. -/
theorem variationSub : IsCadlagIncreasing 𝓕 (variationProcess A 0 - A) where
  adapted := hA.variation.adapted.sub hA.adapted
  rightContinuous ω :=
    (hA.variation.rightContinuous ω).sub (hA.cadlag ω).isRightContinuous
  zero ω := by simp [hA.variation.zero, hA.zero]
  mono ω := monotoneOn_univ.1
    (variationOnFromTo.sub_self_monotoneOn (hA.boundedVariation ω) (mem_univ 0))

/-- The variation plus `A` is an increasing process. -/
theorem variationAdd : IsCadlagIncreasing 𝓕 (variationProcess A 0 + A) where
  adapted := hA.variation.adapted.add hA.adapted
  rightContinuous ω :=
    (hA.variation.rightContinuous ω).add (hA.cadlag ω).isRightContinuous
  zero ω := by simp [hA.variation.zero, hA.zero]
  mono ω := monotoneOn_univ.1
    (variationOnFromTo.add_self_monotoneOn (hA.boundedVariation ω) (mem_univ 0))

/-- **The integral `∫_{(0,t]} H dA`**, path by path: the difference of the integrals against the
variation of `A` and against the variation minus `A`. It is over `(0, t]`: the value of `H` at time
`0` does not matter (`integral_congr_integrand`), and the integral is `0` at time `0`
(`integral_zero`). It has its meaning along the paths on which `H` is integrable against both, in
particular where a predictable `H` is bounded on bounded time intervals. -/
noncomputable def integral (H : ℝ≥0 × Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  hA.variation.pathIntegral H t ω - hA.variationSub.pathIntegral H t ω

/-- **The integral does not depend on how `A` is written** as a difference of increasing processes,
for a predictable `H` which is bounded on bounded time intervals along the path. -/
theorem integral_eq_sub (hB : IsCadlagIncreasing 𝓕 B) (hC : IsCadlagIncreasing 𝓕 C) {ω : Ω}
    (h : ∀ t, A t ω = B t ω - C t ω) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : IsPathBounded H ω) (t : ℝ≥0) :
    hA.integral H t ω = hB.pathIntegral H t ω - hC.pathIntegral H t ω := by
  have hV := hA.variation
  have hW := hA.variationSub
  have hm : hV.pathMeasure t ω + hC.pathMeasure t ω = hW.pathMeasure t ω + hB.pathMeasure t ω := by
    rw [← hV.pathMeasure_add hC, ← hW.pathMeasure_add hB]
    refine IsCadlagIncreasing.pathMeasure_congr _ _ _ fun s _ ↦ ?_
    simp only [Pi.add_apply, Pi.sub_apply, h]
    ring
  have e := congrArg (fun μ : Measure ℝ≥0 ↦ ∫ s, H (s, ω) ∂μ) hm
  rw [integral_add_measure (hV.integrable_pathMeasure hH hb t) (hC.integrable_pathMeasure hH hb t),
    integral_add_measure (hW.integrable_pathMeasure hH hb t)
      (hB.integrable_pathMeasure hH hb t)] at e
  simp only [integral, IsCadlagIncreasing.pathIntegral]
  linarith

/-- The integral is over `(0, t]`: only the values of `H` there matter. -/
theorem integral_congr_integrand {t : ℝ≥0} {ω : Ω} (h : ∀ s ∈ Ioc 0 t, H (s, ω) = G (s, ω)) :
    hA.integral H t ω = hA.integral G t ω := by
  rw [integral, integral, hA.variation.pathIntegral_congr h,
    hA.variationSub.pathIntegral_congr h]

/-- The integral depends on the process only through its path. -/
theorem integral_congr (hB : IsCadlagFiniteVariation 𝓕 B) {ω : Ω} (h : ∀ t, A t ω = B t ω)
    (H : ℝ≥0 × Ω → ℝ) (t : ℝ≥0) : hA.integral H t ω = hB.integral H t ω := by
  have hV (s : ℝ≥0) : variationProcess A 0 s ω = variationProcess B 0 s ω :=
    congrArg (fun g ↦ variationOnFromTo g univ 0 s) (funext h)
  have h1 := hA.variation.pathMeasure_congr t hB.variation fun s _ ↦ hV s
  have h2 := hA.variationSub.pathMeasure_congr t hB.variationSub (ω := ω) fun s _ ↦ by
    simp only [Pi.sub_apply, hV, h]
  simp only [integral, IsCadlagIncreasing.pathIntegral, h1, h2]

/-- The integral is `0` at time `0`. -/
theorem integral_zero (H : ℝ≥0 × Ω → ℝ) (ω : Ω) : hA.integral H 0 ω = 0 := by
  rw [integral, IsCadlagIncreasing.pathIntegral_zero, IsCadlagIncreasing.pathIntegral_zero,
    sub_zero]

/-- The integral of a predictable process is adapted. -/
theorem stronglyAdapted_integral (hH : StronglyMeasurable[𝓕.predictable] H) :
    StronglyAdapted 𝓕 (hA.integral H) := fun t ↦
  (hA.variation.stronglyAdapted_pathIntegral hH t).sub
    (hA.variationSub.stronglyAdapted_pathIntegral hH t)

/-- Let `H` be predictable. Along a path on which `H` is bounded on bounded time intervals the
integral is càdlàg. -/
theorem isCadlag_integral (hH : StronglyMeasurable[𝓕.predictable] H) {ω : Ω}
    (hb : IsPathBounded H ω) : IsCadlag fun t ↦ hA.integral H t ω :=
  (hA.variation.isCadlag_pathIntegral hH hb).sub
    (hA.variationSub.isCadlag_pathIntegral hH hb)

/-- **The jump of the integral** at `t` is `H t` times the jump of `A`, for a predictable `H` which
is bounded on bounded time intervals along the path. -/
theorem integral_sub_leftLim (hH : StronglyMeasurable[𝓕.predictable] H) {ω : Ω}
    (hb : IsPathBounded H ω) (t : ℝ≥0) :
    hA.integral H t ω - Function.leftLim (hA.integral H · ω) t
      = H (t, ω) * (A t ω - Function.leftLim (A · ω) t) := by
  have hV := hA.variation
  have hW := hA.variationSub
  have hs {f g : ℝ≥0 → ℝ} (hf : IsCadlag f) (hg : IsCadlag g) :
      Function.leftLim (fun s ↦ f s - g s) t = Function.leftLim f t - Function.leftLim g t := by
    rcases eq_or_neBot (𝓝[<] t) with h | h
    · simp only [leftLim_eq_of_eq_bot _ h]
    · exact leftLim_eq_of_tendsto
        ((hf.tendsto_nhdsLT_leftLim t).sub (hg.tendsto_nhdsLT_leftLim t))
  have h1 := hs (hV.isCadlag_pathIntegral hH hb) (hW.isCadlag_pathIntegral hH hb)
  have h2 := hs (hV.cadlag ω) (hA.cadlag ω)
  have h3 := hV.pathIntegral_sub_leftLim hH hb t
  have h4 := hW.pathIntegral_sub_leftLim hH hb t
  simp only [Pi.sub_apply] at h4
  rw [h2] at h4
  simp only [integral]
  rw [h1]
  linear_combination h3 - h4

/-- **The integral against a single jump.** If the path of `A` is `0` before the time `a > 0` and
`c` from `a` on, then `∫ H dA` is `0` before `a` and `H a * c` from `a` on, for a predictable `H`
which is bounded on bounded time intervals along the path. -/
theorem integral_of_single_jump {ω : Ω} {a : ℝ≥0} (ha : 0 < a) {c : ℝ}
    (h : ∀ t, A t ω = if a ≤ t then c else 0) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : IsPathBounded H ω) (t : ℝ≥0) :
    hA.integral H t ω = if a ≤ t then H (a, ω) * c else 0 := by
  -- the positive and the negative part of the jump, as deterministic processes
  have hs {x : ℝ} (hx : 0 ≤ x) := isCadlagIncreasing_single_jump 𝓕 ha hx
  have hi {x : ℝ} (hx : 0 ≤ x) :
      (hs hx).pathIntegral H t ω = if a ≤ t then H (a, ω) * x else 0 := by
    have hm : (hs hx).pathMeasure t ω
        = if a ≤ t then ENNReal.ofReal x • Measure.dirac a else 0 := by
      refine Measure.ext_of_Iic _ _ fun y ↦ ?_
      rw [IsCadlagIncreasing.pathMeasure_Iic]
      by_cases hat : a ≤ t
      · by_cases hay : a ≤ y <;> simp [hat, hay]
      · simp [hat]
    rw [IsCadlagIncreasing.pathIntegral, hm]
    split_ifs with hat
    · rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]
    · exact integral_zero_measure _
  have hp : 0 ≤ max c 0 := le_max_right _ _
  have hn : 0 ≤ max (-c) 0 := le_max_right _ _
  have he (s : ℝ≥0) :
      A s ω = (if a ≤ s then max c 0 else 0) - if a ≤ s then max (-c) 0 else 0 := by
    rw [h]
    split_ifs
    · exact (max_zero_sub_max_neg_zero_eq_self c).symm
    · exact (sub_zero 0).symm
  rw [hA.integral_eq_sub (hs hp) (hs hn) he hH hb, hi hp, hi hn]
  split_ifs
  · rw [← mul_sub, max_zero_sub_max_neg_zero_eq_self]
  · exact sub_zero 0

/-- At a time at which the path of `A` is continuous the integral is continuous, for a predictable
`H` which is bounded on bounded time intervals along the path. -/
theorem continuousAt_integral (hH : StronglyMeasurable[𝓕.predictable] H) {ω : Ω}
    (hb : IsPathBounded H ω) {t : ℝ≥0} (hc : ContinuousAt (A · ω) t) :
    ContinuousAt (fun s ↦ hA.integral H s ω) t := by
  have hJ := hA.isCadlag_integral hH hb
  have h := hA.integral_sub_leftLim hH hb t
  rw [hc.continuousWithinAt.leftLim_eq, sub_self, mul_zero, sub_eq_zero] at h
  have hl := hJ.tendsto_nhdsLT_leftLim t
  rw [← h] at hl
  exact continuousAt_iff_continuous_left'_right'.2 ⟨hl, hJ.isRightContinuous t⟩

theorem integral_add (hH : StronglyMeasurable[𝓕.predictable] H)
    (hG : StronglyMeasurable[𝓕.predictable] G) {ω : Ω} (hb : IsPathBounded H ω)
    (hb' : IsPathBounded G ω) (t : ℝ≥0) :
    hA.integral (H + G) t ω = hA.integral H t ω + hA.integral G t ω := by
  simp only [integral, hA.variation.pathIntegral_add hH hG hb hb',
    hA.variationSub.pathIntegral_add hH hG hb hb']
  ring

theorem integral_smul (a : ℝ) (H : ℝ≥0 × Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    hA.integral (a • H) t ω = a * hA.integral H t ω := by
  simp only [integral, IsCadlagIncreasing.pathIntegral_smul, mul_sub]

/-- The integral is linear in predictable integrands, along a path on which both are bounded on
bounded time intervals. -/
theorem integral_add_smul (a : ℝ) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hG : StronglyMeasurable[𝓕.predictable] G) {ω : Ω} (hb : IsPathBounded H ω)
    (hb' : IsPathBounded G ω) (t : ℝ≥0) :
    hA.integral (H + a • G) t ω = hA.integral H t ω + a * hA.integral G t ω := by
  rw [hA.integral_add hH (hG.const_smul a) hb (hb'.const_smul a), hA.integral_smul]

/-- Let `H` be predictable. Along a path on which `H` is bounded on bounded time intervals the
integral has locally bounded variation. -/
theorem locallyBoundedVariationOn_integral (hH : StronglyMeasurable[𝓕.predictable] H) {ω : Ω}
    (hb : IsPathBounded H ω) : LocallyBoundedVariationOn (fun t ↦ hA.integral H t ω) univ := by
  -- the positive and the negative part of `H`
  set Hp : ℝ≥0 × Ω → ℝ := fun z ↦ max (H z) 0
  set Hm : ℝ≥0 × Ω → ℝ := fun z ↦ max (-H z) 0
  have hp : StronglyMeasurable[𝓕.predictable] Hp :=
    (continuous_id.max continuous_const).comp_stronglyMeasurable hH
  have hm : StronglyMeasurable[𝓕.predictable] Hm :=
    (continuous_neg.max continuous_const).comp_stronglyMeasurable hH
  have hbp : IsPathBounded Hp ω := hb.of_abs_le fun s ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hbm : IsPathBounded Hm ω := hb.of_abs_le fun s ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have hsplit : H = Hp + (-1 : ℝ) • Hm := by
    funext z
    simp [Hp, Hm, ← sub_eq_add_neg]
  have hV := hA.variation
  have hW := hA.variationSub
  have e : (fun t ↦ hA.integral H t ω)
      = fun t ↦ (hV.pathIntegral Hp t ω + hW.pathIntegral Hm t ω)
        - (hV.pathIntegral Hm t ω + hW.pathIntegral Hp t ω) := by
    funext t
    rw [hsplit, hA.integral_add_smul _ hp hm hbp hbm, integral, integral]
    ring
  rw [e]
  exact locallyBoundedVariationOn_sub
    ((((hV.monotone_pathIntegral hp hbp fun _ ↦ le_max_right _ _).add
      (hW.monotone_pathIntegral hm hbm fun _ ↦ le_max_right _ _)).monotoneOn
        _).locallyBoundedVariationOn)
    ((((hV.monotone_pathIntegral hm hbm fun _ ↦ le_max_right _ _).add
      (hW.monotone_pathIntegral hp hbp fun _ ↦ le_max_right _ _)).monotoneOn
        _).locallyBoundedVariationOn)

/-- **`|∫ H dA| ≤ ∫ |H| |dA|`** for a predictable `H`, where `|dA|` is the measure of the variation
of `A`. The right side may be infinite. -/
theorem eNorm_integral_le (hH : StronglyMeasurable[𝓕.predictable] H) (t : ℝ≥0) (ω : Ω) :
    ‖hA.integral H t ω‖ₑ
      ≤ ∫⁻ s, ‖H (s, ω)‖ₑ ∂hA.variation.pathMeasure t ω := by
  have hV := hA.variation
  have hW := hA.variationSub
  -- the positive variation `B` and the negative variation `C`
  have hB := hA.variationAdd.const_smul (c := 2⁻¹) (by norm_num)
  have hC := hW.const_smul (c := 2⁻¹) (by norm_num)
  have hVm : hV.pathMeasure t ω = hB.pathMeasure t ω + hC.pathMeasure t ω := by
    rw [← hB.pathMeasure_add hC]
    refine IsCadlagIncreasing.pathMeasure_congr _ _ _ fun s _ ↦ ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hWm : hW.pathMeasure t ω = hC.pathMeasure t ω + hC.pathMeasure t ω := by
    rw [← hC.pathMeasure_add hC]
    refine IsCadlagIncreasing.pathMeasure_congr _ _ _ fun s _ ↦ ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rcases eq_or_ne (∫⁻ s, ‖H (s, ω)‖ₑ ∂hV.pathMeasure t ω) ∞ with h | h
  · exact h ▸ le_top
  have hm : StronglyMeasurable fun s ↦ H (s, ω) :=
    (hH.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right
  have hi : Integrable (fun s ↦ H (s, ω)) (hB.pathMeasure t ω + hC.pathMeasure t ω) :=
    hVm ▸ ⟨hm.aestronglyMeasurable, h.lt_top⟩
  have e : hA.integral H t ω = hB.pathIntegral H t ω - hC.pathIntegral H t ω := by
    simp only [integral, IsCadlagIncreasing.pathIntegral]
    rw [hVm, hWm, integral_add_measure hi.left_of_add_measure hi.right_of_add_measure,
      integral_add_measure hi.right_of_add_measure hi.right_of_add_measure]
    ring
  rw [e, hVm, lintegral_add_measure]
  exact eNorm_sub_le.trans (add_le_add (eNorm_integral_le_lintegral_eNorm _)
    (eNorm_integral_le_lintegral_eNorm _))

/-- On a simple integrand the integral is the elementary sum. -/
theorem integral_simple (V : SimpleProcess ℝ 𝓕) (t : ℝ≥0) (ω : Ω) :
    hA.integral (Function.uncurry ⇑V) t ω = simpleInt V A t ω := by
  rw [integral, IsCadlagIncreasing.pathIntegral_simple, IsCadlagIncreasing.pathIntegral_simple]
  simp only [simpleIntegral_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Pi.sub_apply]
  ring

/-- The running supremum of an elementary integral is at most the integral of `|V|` against the
variation. -/
theorem supUpTo_simpleInt_le (V : SimpleProcess ℝ 𝓕) (T : ℝ≥0) (ω : Ω) :
    supUpTo T (simpleInt V A) ω
      ≤ ∫⁻ s, ‖V s ω‖ₑ ∂hA.variation.pathMeasure T ω := by
  refine supUpTo_le_iff.2 fun t ht ↦ ?_
  rw [← hA.integral_simple V t ω]
  refine (hA.eNorm_integral_le V.isStronglyPredictable t ω).trans ?_
  rw [hA.variation.pathMeasure_eq_restrict ht]
  exact setLIntegral_le_lintegral _ _

/-- The control measure `S ↦ E[∫_{(0,T]} 1_S |dA| / (1 + Var_T A)]`: the Doléans measure of the
variation of `A`, for the finite measure with density `1 / (1 + Var_T A)` with respect to `P`. -/
noncomputable def controlMeasure (P : Measure Ω) (T : ℝ≥0) : @Measure (ℝ≥0 × Ω) 𝓕.predictable :=
  hA.variation.doleans T
    (P.withDensity fun ω ↦ (mass (variationProcess A 0) T ω)⁻¹)

/-- Integration against the control measure is integration in time against `|dA| / (1 + Var_T A)`,
then in `ω`. -/
theorem lintegral_controlMeasure [SFinite P] (T : ℝ≥0) {f : ℝ≥0 × Ω → ℝ≥0∞}
    (hf : Measurable[𝓕.predictable] f) : ∫⁻ z, f z ∂hA.controlMeasure P T
      = ∫⁻ ω, ∫⁻ s, f (s, ω) ∂hA.variation.unitKernel T ω ∂P := by
  have hV := hA.variation
  have hm : Measurable fun ω ↦ (mass (variationProcess A 0) T ω)⁻¹ := (hV.measurable_mass T).inv
  rw [controlMeasure, hV.lintegral_doleans T hf,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
      (.of_forall fun ω ↦ (ENNReal.inv_ne_top.2 (mass_ne_zero T ω)).lt_top)]
  refine lintegral_congr fun ω ↦ ?_
  rw [Pi.mul_apply, ← hV.mass_mul_lintegral_unitKernel, ← mul_assoc,
    ENNReal.inv_mul_cancel (mass_ne_zero T ω) (mass_ne_top T ω), one_mul]

/-- For a finite measure `P` the measure `S ↦ E[∫_{(0,T]} 1_S |dA| / (1 + Var_T A)]` controls `A` on
`[0, T]`. -/
theorem isControlMeasure [IsFiniteMeasure P] (T : ℝ≥0) :
    IsControlMeasure 𝓕 P A T (hA.controlMeasure P T) where
  finite := by
    refine ⟨?_⟩
    have h := hA.lintegral_controlMeasure (P := P) T
      (@measurable_const _ _ _ 𝓕.predictable (1 : ℝ≥0∞))
    simp only [lintegral_const, one_mul] at h
    rw [h]
    exact (lintegral_mono fun ω ↦ hA.variation.unitKernel_univ_le_one T ω).trans_lt
      (by simp)
  small _ ε hε := by
    rcases eq_or_ne ε ∞ with rfl | hε'
    · exact ⟨1, one_pos, fun _ _ _ ↦ le_top⟩
    have hV := hA.variation
    set D := mass (variationProcess A 0) T
    -- the variation is bounded by some `n` outside a set of probability `ε / 2`
    obtain ⟨n, hn⟩ : ∃ n : ℕ, P {ω | (n : ℝ≥0∞) < D ω} ≤ ε / 2 := by
      obtain ⟨n, hn⟩ := exists_nat_forall_measure_le (P := P) (hV.measurable_mass T)
        (mass_ne_top T) (ENNReal.half_pos hε.ne')
      exact ⟨n, le_trans (measure_mono fun ω (hω : (n : ℝ≥0∞) < D ω) ↦
        show (n : ℝ≥0∞) ≤ D ω from hω.le) (hn n le_rfl)⟩
    set r := ε / (n + 1)
    have hr0 : r ≠ 0 := (ENNReal.div_pos hε.ne' (by finiteness)).ne'
    have hrt : r ≠ ∞ := ENNReal.div_ne_top hε' (by simp)
    refine ⟨r * (ε / 2), ENNReal.mul_pos hr0 (ENNReal.half_pos hε.ne').ne', fun W _ hW ↦ ?_⟩
    have hWm : Measurable[𝓕.predictable] fun z : ℝ≥0 × Ω ↦ ‖W z.1 z.2‖ₑ := by
      have h : StronglyMeasurable[𝓕.predictable] (Function.uncurry ⇑W) := W.isStronglyPredictable
      let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
      exact h.measurable.eNorm
    rw [hA.lintegral_controlMeasure T hWm] at hW
    set Z : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ s, ‖W s ω‖ₑ ∂hV.unitKernel T ω
    have hZ : Measurable Z := Measurable.lintegral_kernel_prod_right'
      ((hWm.mono 𝓕.predictable_le_prod le_rfl).comp measurable_swap)
    calc P {ω | ε ≤ supUpTo T (simpleInt W A) ω}
        ≤ P ({ω | (n : ℝ≥0∞) < D ω} ∪ {ω | r ≤ Z ω}) := by
          refine measure_mono fun ω hω ↦ or_iff_not_imp_left.2 fun hD ↦ ?_
          refine ENNReal.div_le_of_le_mul' ((show ε ≤ _ from hω).trans
            ((hA.supUpTo_simpleInt_le W T ω).trans ?_))
          rw [← hV.mass_mul_lintegral_unitKernel]
          exact mul_le_mul_left ((not_lt.1 hD).trans le_self_add) _
      _ ≤ ε / 2 + ε / 2 := by
          refine (measure_union_le _ _).trans (add_le_add hn ?_)
          refine (meas_ge_le_lintegral_div hZ.aemeasurable hr0 hrt).trans ?_
          exact ENNReal.div_le_of_le_mul' hW
      _ = ε := ENNReal.add_halves ε

/-- **A process of finite variation is an integrator**, for every finite measure `P`. Jumps are
allowed. -/
theorem isIntegrator [IsFiniteMeasure P] : IsIntegrator 𝓕 P A where
  adapted := hA.adapted
  cadlag := hA.cadlag
  control T := ⟨_, hA.isControlMeasure T⟩

/-! ### The integral as an operator -/

/-- **The Stieltjes integral `∫_{(0,t]} H dA`** as an operator on processes. It is taken path by
path, and is `0` along the paths on which `H` is unbounded on a bounded time interval. The integral
is over `(0, t]`, so the value of `H` at time `0` does not matter. For a locally bounded `H` it is
`IsCadlagFiniteVariation.integral` along almost every path (`stieltjesOperator_ae_eq`). -/
noncomputable def stieltjesOperator (H : ℝ≥0 × Ω → ℝ) (t : ℝ≥0) : Ω → ℝ :=
  {ω | IsPathBounded H ω}.indicator (hA.integral H t)

theorem stieltjesOperator_of_isPathBounded {ω : Ω} (hb : IsPathBounded H ω) (t : ℝ≥0) :
    hA.stieltjesOperator H t ω = hA.integral H t ω :=
  indicator_of_mem (s := {ω | IsPathBounded H ω}) hb _

theorem stieltjesOperator_of_not_isPathBounded {ω : Ω} (hb : ¬IsPathBounded H ω) (t : ℝ≥0) :
    hA.stieltjesOperator H t ω = 0 :=
  indicator_of_notMem (s := {ω | IsPathBounded H ω}) hb _

/-- For a locally bounded `H` the operator is the integral path by path, along almost every path. -/
theorem stieltjesOperator_ae_eq (hH : IsLocallyBounded 𝓕 P H) :
    ∀ᵐ ω ∂P, ∀ t, hA.stieltjesOperator H t ω = hA.integral H t ω :=
  hH.ae_isPathBounded.mono fun _ hb t ↦ hA.stieltjesOperator_of_isPathBounded hb t

/-- For a complete filtration the integral of a locally bounded predictable process is again an
adapted càdlàg process of finite variation. -/
theorem isCadlagFiniteVariation_stieltjesOperator [𝓕.IsComplete P]
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : IsLocallyBounded 𝓕 P H) :
    IsCadlagFiniteVariation 𝓕 (hA.stieltjesOperator H) where
  adapted t := by
    refine (hA.stronglyAdapted_integral hH t).indicator ?_
    have h : MeasurableSet[𝓕 t] {ω | IsPathBounded H ω}ᶜ :=
      Filtration.IsComplete.measurableSet_of_null (ae_iff.1 hb.ae_isPathBounded) t
    simpa using h.compl
  cadlag ω := by
    by_cases hω : IsPathBounded H ω
    · simpa only [hA.stieltjesOperator_of_isPathBounded hω] using hA.isCadlag_integral hH hω
    · simpa only [hA.stieltjesOperator_of_not_isPathBounded hω] using IsCadlag.const
  zero ω := by
    by_cases hω : IsPathBounded H ω
    · rw [hA.stieltjesOperator_of_isPathBounded hω, hA.integral_zero]
    · exact hA.stieltjesOperator_of_not_isPathBounded hω 0
  boundedVariation ω := by
    by_cases hω : IsPathBounded H ω
    · simpa only [hA.stieltjesOperator_of_isPathBounded hω] using
        hA.locallyBoundedVariationOn_integral hH hω
    · simpa only [hA.stieltjesOperator_of_not_isPathBounded hω] using
        (monotone_const.monotoneOn _).locallyBoundedVariationOn

/-- **Dominated convergence** for the Stieltjes integral of predictable processes, uniformly on
bounded time intervals in probability, for a finite measure `P`. Along almost every path the
integrands must have a common bound on each `(0, T]` and converge at every time `s > 0`. -/
theorem tendstoUcp_integral [IsFiniteMeasure P] {Hn : ℕ → ℝ≥0 × Ω → ℝ}
    (hHn : ∀ n, StronglyMeasurable[𝓕.predictable] (Hn n))
    (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ c, ∀ n, ∀ s ∈ Ioc 0 T, |Hn n (s, ω)| ≤ c)
    (hlim : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < s → Tendsto (fun n ↦ Hn n (s, ω)) atTop (𝓝 (H (s, ω)))) :
    TendstoUcp P (fun n ↦ hA.integral (Hn n)) atTop (hA.integral H) := by
  intro T ε hε
  have hV := hA.variation
  -- the integral of `|Hₙ - H|` against the variation bounds the error on `[0, T]`
  set Y : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ∫⁻ s, ‖Hn n (s, ω) - H (s, ω)‖ₑ ∂hV.pathMeasure T ω
  have hm (n : ℕ) : Measurable fun z ↦ ‖Hn n z - H z‖ₑ :=
    ((hHn n).mono 𝓕.predictable_le_prod |>.sub (hH.mono 𝓕.predictable_le_prod)).measurable.eNorm
  have hle {ω : Ω} {S : ℝ≥0} {c : ℝ} (hc : ∀ n, ∀ s ∈ Ioc 0 S, |Hn n (s, ω)| ≤ c)
      (hl : ∀ s : ℝ≥0, 0 < s → Tendsto (fun n ↦ Hn n (s, ω)) atTop (𝓝 (H (s, ω)))) :
      ∀ s ∈ Ioc 0 S, |H (s, ω)| ≤ c := fun s hs ↦
    le_of_tendsto' (hl s hs.1).abs fun n ↦ hc n s hs
  have hY : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 0) := by
    filter_upwards [hb, hlim] with ω hω hl
    obtain ⟨c, hc⟩ := hω T
    have h := tendsto_lintegral_of_dominated_convergence (μ := hV.pathMeasure T ω)
      (F := fun n s ↦ ‖Hn n (s, ω) - H (s, ω)‖ₑ) (f := fun _ ↦ 0)
      (fun _ ↦ ENNReal.ofReal (c + c)) (fun n ↦ (hm n).comp measurable_prodMk_right)
      (fun n ↦ (hV.ae_mem_Ioc_pathMeasure T ω).mono fun s hs ↦ ?_)
      (by simp [ENNReal.mul_eq_top]) ((hV.ae_mem_Ioc_pathMeasure T ω).mono fun s hs ↦ ?_)
    · simpa using h
    · change ‖Hn n (s, ω) - H (s, ω)‖ₑ ≤ ENNReal.ofReal (c + c)
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal
        ((abs_sub _ _).trans (add_le_add (hc n s hs) (hle hc hl s hs)))
    · simpa using ((hl s hs.1).sub_const (H (s, ω))).eNorm
  have h0 : Tendsto (fun n ↦ P {ω | ε ≤ Y n ω}) atTop (𝓝 (P ∅)) :=
    tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
      (fun n ↦ measurableSet_le measurable_const (hV.measurable_lintegral_pathMeasure T (hm n)))
      (hY.mono fun ω hω ↦ by
        filter_upwards [hω.eventually (eventually_lt_nhds hε)] with n hn
        exact iff_of_false (not_le.2 hn) (notMem_empty ω))
  rw [measure_empty] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
    fun n ↦ measure_mono_ae ?_
  filter_upwards [hb, hlim] with ω hω hl h
  have hbn : IsPathBounded (Hn n) ω := fun S ↦ (hω S).imp fun c hc ↦ hc n
  have hbH : IsPathBounded H ω := fun S ↦ (hω S).imp fun c hc ↦ hle hc hl
  refine le_trans (show ε ≤ _ from h) (supUpTo_le_iff.2 fun t ht ↦ ?_)
  have e : hA.integral (Hn n) t ω - hA.integral H t ω
      = hA.integral (Hn n + (-1 : ℝ) • H) t ω := by
    rw [hA.integral_add_smul _ (hHn n) hH hbn hbH]
    ring
  rw [Pi.sub_apply, Pi.sub_apply, e]
  refine (hA.eNorm_integral_le ((hHn n).add (hH.const_smul _)) t ω).trans ?_
  rw [hV.pathMeasure_eq_restrict ht]
  refine (setLIntegral_le_lintegral _ _).trans (le_of_eq (lintegral_congr fun s ↦ ?_))
  simp [← sub_eq_add_neg]

/-- **The Stieltjes integral along the paths is the integral against `A`**: for a finite measure `P`
and a complete filtration it satisfies the conditions of `IsIntegralOperator`. -/
theorem isIntegralOperator [IsFiniteMeasure P] [𝓕.IsComplete P] :
    IsIntegralOperator 𝓕 P A hA.stieltjesOperator where
  adapted _ hH hb := (hA.isCadlagFiniteVariation_stieltjesOperator hH hb).adapted
  cadlag _ hH hb := (hA.isCadlagFiniteVariation_stieltjesOperator hH hb).cadlag
  simple V := by
    filter_upwards [hA.stieltjesOperator_ae_eq (isLocallyBounded_simpleProcess V)] with ω hω t
    rw [hω t, hA.integral_simple]
  add_smul a H G hH hHb hG hGb := by
    filter_upwards [hHb.ae_isPathBounded, hGb.ae_isPathBounded] with ω h1 h2 t
    rw [hA.stieltjesOperator_of_isPathBounded (h1.add (h2.const_smul a)),
      hA.stieltjesOperator_of_isPathBounded h1, hA.stieltjesOperator_of_isPathBounded h2,
      hA.integral_add_smul a hH hG h1 h2]
  tendsto Hn H K hHn hH hK hle hlim := by
    have hb (n : ℕ) : IsLocallyBounded 𝓕 P (Hn n) :=
      hK.of_abs_le fun z ↦ (hle n z).trans (le_abs_self _)
    have hbH : IsLocallyBounded 𝓕 P H := hK.of_abs_le fun z ↦
      (le_of_tendsto' (hlim z).abs fun n ↦ hle n z).trans (le_abs_self _)
    refine (hA.tendstoUcp_integral hHn hH (hK.ae_isPathBounded.mono fun ω hω T ↦ ?_)
      (.of_forall fun ω s _ ↦ hlim (s, ω))).congr
      (fun n ↦ (hA.stieltjesOperator_ae_eq (hb n)).mono fun ω h t ↦ (h t).symm)
      ((hA.stieltjesOperator_ae_eq hbH).mono fun ω h t ↦ (h t).symm)
    exact (hω T).imp fun c hc n s hs ↦ (hle n _).trans ((le_abs_self _).trans (hc s hs))

end IsCadlagFiniteVariation

/-- For an increasing process the integral along the paths is the one against its path measure, for
every integrand. -/
theorem IsCadlagIncreasing.integral_eq_pathIntegral (hA : IsCadlagIncreasing 𝓕 A)
    (H : ℝ≥0 × Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    hA.isCadlagFiniteVariation.integral H t ω = hA.pathIntegral H t ω := by
  have hv (s : ℝ≥0) : variationProcess A 0 s ω = A s ω := by
    rw [variationProcess_eq_toReal_eVariationOn_Icc A zero_le, ← univ_inter (Icc 0 s),
      ((hA.mono ω).monotoneOn univ).eVariationOn_eq (mem_univ _) (mem_univ _), hA.zero, sub_zero,
      ENNReal.toReal_ofReal (hA.nonneg s ω)]
  have h1 := hA.isCadlagFiniteVariation.variation.pathMeasure_congr t hA fun s _ ↦ hv s
  have h2 : hA.isCadlagFiniteVariation.variationSub.pathMeasure t ω = 0 := by
    rw [← Measure.measure_univ_eq_zero, IsCadlagIncreasing.pathMeasure_univ, Pi.sub_apply,
      Pi.sub_apply, hv, sub_self, ENNReal.ofReal_zero]
  simp only [IsCadlagFiniteVariation.integral, IsCadlagIncreasing.pathIntegral, h1, h2,
    integral_zero_measure, sub_zero]

/-! ### The vector measure of a path -/

/-- Two vector measures on `ℝ≥0` which agree on the intervals `[0, x]` are equal. -/
theorem vectorMeasure_ext_of_Iic {E : Type*} [NormedAddCommGroup E] {μ κ : VectorMeasure ℝ≥0 E}
    (h : ∀ x, μ (Iic x) = κ (Iic x)) : μ = κ := by
  refine VectorMeasure.ext_of_generateFrom (range Iic) (by rintro _ ⟨x, rfl⟩; exact h x)
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ≥0)) isPiSystem_Iic ?_
  have hm : Monotone fun x : ℝ≥0 ↦ Iic x := fun _ _ h ↦ Iic_subset_Iic.2 h
  have hm' : Monotone fun n : ℕ ↦ Iic (n : ℝ≥0) := hm.comp Nat.mono_cast
  have hU : ⋃ n : ℕ, Iic (n : ℝ≥0) = univ := eq_univ_of_forall fun x ↦
    mem_iUnion.2 (exists_nat_ge x)
  rw [← hU]
  exact tendsto_nhds_unique
    (VectorMeasure.tendsto_vectorMeasure_iUnion_atTop_nat hm' fun _ ↦ measurableSet_Iic)
    ((VectorMeasure.tendsto_vectorMeasure_iUnion_atTop_nat hm' fun _ ↦ measurableSet_Iic).congr
      fun n ↦ (h n).symm)

namespace IsCadlagFiniteVariation

variable (hA : IsCadlagFiniteVariation 𝓕 A) {a : ℝ≥0 → ℝ} {t : ℝ≥0} {ω : Ω}

include hA

/-- Let `a` be a right-continuous function of bounded variation on `ℝ≥0` which agrees with the path
of `A` up to time `t`. On `(0, t]` its vector measure is the difference of the measures of the
variation of `A` and of the variation minus `A`. -/
theorem restrict_vectorMeasure_eq (ha : BoundedVariationOn a univ) (hr : IsRightContinuous a)
    (h : ∀ s ≤ t, a s = A s ω) : ha.vectorMeasure.restrict (Ioc 0 t)
      = (hA.variation.pathMeasure t ω).toSignedMeasure
        - (hA.variationSub.pathMeasure t ω).toSignedMeasure := by
  have hV := hA.variation
  have hW := hA.variationSub
  have hrl (s : ℝ≥0) : a.rightLim s = a s :=
    (continuousWithinAt_Ioi_iff_Ici.1 (hr s)).rightLim_eq
  refine vectorMeasure_ext_of_Iic fun x ↦ ?_
  have hI : Iic x ∩ Ioc 0 t = Ioc 0 (min x t) := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]
    tauto
  rw [VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Iic, hI,
    ha.vectorMeasure_Ioc zero_le, hrl, hrl, h _ (min_le_right _ _), h 0 zero_le, hA.zero, sub_zero,
    Measure.toSignedMeasure_sub_apply measurableSet_Iic, measureReal_def, measureReal_def,
    hV.pathMeasure_Iic, hW.pathMeasure_Iic, ENNReal.toReal_ofReal (hV.nonneg _ _),
    ENNReal.toReal_ofReal (hW.nonneg _ _)]
  simp only [Pi.sub_apply]
  ring

/-- **The variation of the vector measure of a path is the measure of the variation of `A`.** Let
`a` be a right-continuous function of bounded variation on `ℝ≥0` which agrees with the path of `A`
up to time `t`. The two measures agree on `(0, t]`. -/
theorem variation_restrict_vectorMeasure (ha : BoundedVariationOn a univ)
    (hr : IsRightContinuous a) (h : ∀ s ≤ t, a s = A s ω) :
    ha.vectorMeasure.variation.restrict (Ioc 0 t)
      = hA.variation.pathMeasure t ω := by
  have hrl : a.rightLim = a :=
    funext fun s ↦ (continuousWithinAt_Ioi_iff_Ici.1 (hr s)).rightLim_eq
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  have hI : Iic x ∩ Ioc 0 t = Ioc 0 (min x t) := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]
    tauto
  have hle : min x t ≤ t := min_le_right x t
  have hfin : BoundedVariationOn (A · ω) (Icc 0 (min x t)) := by
    simpa only [univ_inter] using hA.boundedVariation ω 0 _ (mem_univ _) (mem_univ _)
  rw [Measure.restrict_apply measurableSet_Iic, hI, hA.variation.pathMeasure_Iic,
    variationProcess_eq_toReal_eVariationOn_Icc _ zero_le, ENNReal.ofReal_toReal hfin,
    ← eVariationOn.congr fun s (hs : s ∈ Icc 0 (min x t)) ↦ h s (hs.2.trans hle)]
  refine le_antisymm ?_ (iSup_le ?_)
  · rw [ha.variation_vectorMeasure_Ioc, hrl]
    exact eVariationOn.mono _ Ioc_subset_Icc_self
  · rintro ⟨n, u, hu, hus⟩
    have hstep (i : ℕ) : edist (a (u (i + 1))) (a (u i))
        ≤ ha.vectorMeasure.variation (Ioc (u i) (u (i + 1))) := by
      have hI : ha.vectorMeasure (Ioc (u i) (u (i + 1))) = a (u (i + 1)) - a (u i) := by
        rw [ha.vectorMeasure_Ioc (hu i.le_succ), hrl]
      rw [eDist_eq_eNorm_sub, ← hI]
      exact VectorMeasure.eNorm_measure_le_variation _ _
    refine (Finset.sum_le_sum fun i _ ↦ hstep i).trans ?_
    have hd : Pairwise (Function.onFun Disjoint fun i ↦ Ioc (u i) (u (i + 1))) :=
      Monotone.pairwise_disjoint_on_Ioc_succ hu
    rw [← measure_biUnion_finset (hd.set_pairwise _) fun _ _ ↦ measurableSet_Ioc]
    exact measure_mono (iUnion₂_subset fun i _ ↦ Ioc_subset_Ioc zero_le (hus _).2)

/-- **The integral as an integral against the vector measure of a path.** Let `a` be a
right-continuous function of bounded variation on `ℝ≥0` which agrees with the path of `A` up to
time `t`, and let `H` be predictable and bounded on bounded time intervals along the path. Then the
integral of `H` over `(0, t]` against the vector measure of `a` is `∫_{(0,t]} H dA`. -/
theorem setIntegral_vectorMeasure_eq (ha : BoundedVariationOn a univ) (hr : IsRightContinuous a)
    (h : ∀ s ≤ t, a s = A s ω) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : IsPathBounded H ω) :
    ∫ᵛ s in Ioc 0 t, H (s, ω) ∂•ha.vectorMeasure = hA.integral H t ω := by
  have hflip : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
      = (ContinuousLinearMap.lsmul ℝ ℝ).flip := by
    ext
    simp
  have hi {B : ℝ≥0 → Ω → ℝ} (hB : IsCadlagIncreasing 𝓕 B) :
      (hB.pathMeasure t ω).toSignedMeasure.Integrable fun s ↦ H (s, ω) := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact hB.integrable_pathMeasure hH hb t
  rw [hA.restrict_vectorMeasure_eq ha hr h, VectorMeasure.integral_sub_vectorMeasure
    (hi hA.variation) (hi hA.variationSub), hflip,
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
  rfl

/-- The path of `A` stopped at `T` has bounded variation on `ℝ≥0`. -/
theorem boundedVariationOn_stopped (T : ℝ≥0) (ω : Ω) :
    BoundedVariationOn (fun s ↦ A (min s T) ω) univ := by
  have h := hA.boundedVariation ω 0 T (mem_univ _) (mem_univ _)
  rw [univ_inter] at h
  exact ne_top_of_le_ne_top h (eVariationOn.comp_le_of_monotoneOn (A · ω) (fun s ↦ min s T)
    (fun _ _ _ _ h ↦ min_le_min h le_rfl) fun s _ ↦ ⟨zero_le, min_le_right _ _⟩)

/-- For `t ≤ T` the integral over `(0, t]` is the one against the vector measure of the path stopped
at `T`, for a predictable `H` which is bounded on bounded time intervals along the path. -/
theorem integral_eq_setIntegral_stopped {T : ℝ≥0} (htT : t ≤ T)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : IsPathBounded H ω) : hA.integral H t ω
      = ∫ᵛ s in Ioc 0 t, H (s, ω) ∂•(hA.boundedVariationOn_stopped T ω).vectorMeasure :=
  (hA.setIntegral_vectorMeasure_eq _ ((hA.cadlag ω).isRightContinuous.comp_of_monotone_of_continuous
    (fun _ _ h ↦ min_le_min h le_rfl) (continuous_id.min continuous_const))
    (fun _ hs ↦ congrArg (A · ω) (min_eq_left (hs.trans htT))) hH hb).symm

end IsCadlagFiniteVariation

/-! ### Continuous paths -/

namespace IsIncreasingProcess

variable (hB : IsIncreasingProcess 𝓕 B)

include hB

theorem add (hC : IsIncreasingProcess 𝓕 C) : IsIncreasingProcess 𝓕 (B + C) where
  toIsCadlagIncreasing := hB.toIsCadlagIncreasing.add hC.toIsCadlagIncreasing
  continuous ω := (hB.continuous ω).add (hC.continuous ω)

/-- The path measures of a continuous increasing process have no atoms. -/
theorem pathMeasure_singleton (T : ℝ≥0) (ω : Ω) (x : ℝ≥0) : hB.pathMeasure T ω {x} = 0 := by
  have hc : Continuous (hB.pathStieltjes T ω) :=
    (hB.continuous ω).comp (continuous_id.min continuous_const)
  rw [IsCadlagIncreasing.pathMeasure, StieltjesFunction.measure_singleton,
    hc.continuousWithinAt.leftLim_eq, sub_self, ENNReal.ofReal_zero]

/-- Along a path on which `H` is bounded on bounded intervals the integral is continuous. -/
theorem continuous_pathIntegral (hH : StronglyMeasurable[𝓕.predictable] H) {ω : Ω}
    (hb : IsPathBounded H ω) : Continuous fun t ↦ hB.pathIntegral H t ω :=
  continuous_iff_continuousAt.2 fun t ↦ by
    have hJ := hB.isCadlag_pathIntegral hH hb
    have h := hB.pathIntegral_sub_leftLim hH hb t
    rw [(hB.continuous ω).continuousWithinAt.leftLim_eq, sub_self, mul_zero, sub_eq_zero] at h
    have hl := hJ.tendsto_nhdsLT_leftLim t
    rw [← h] at hl
    exact continuousAt_iff_continuous_left'_right'.2 ⟨hl, hJ.isRightContinuous t⟩

end IsIncreasingProcess

/-- `F` has finite variation and continuous paths: a continuous adapted process with paths of
locally bounded variation, started at `0`. -/
structure IsFiniteVariationProcess (𝓕 : Filtration ℝ≥0 mΩ) (F : ℝ≥0 → Ω → ℝ) : Prop
    extends IsCadlagFiniteVariation 𝓕 F where
  continuous : ∀ ω, Continuous fun t ↦ F t ω
  cadlag := fun ω ↦ (continuous ω).isCadlag

theorem IsIncreasingProcess.isFiniteVariationProcess_sub (hB : IsIncreasingProcess 𝓕 B)
    (hC : IsIncreasingProcess 𝓕 C) : IsFiniteVariationProcess 𝓕 (B - C) where
  adapted := hB.adapted.sub hC.adapted
  continuous ω := (hB.continuous ω).sub (hC.continuous ω)
  zero ω := by simp [hB.zero, hC.zero]
  boundedVariation ω := locallyBoundedVariationOn_sub
    ((hB.mono ω).monotoneOn _).locallyBoundedVariationOn
    ((hC.mono ω).monotoneOn _).locallyBoundedVariationOn

/-- The process `b t` has finite variation. -/
theorem isFiniteVariationProcess_const_mul_time (b : ℝ) :
    IsFiniteVariationProcess 𝓕 fun (t : ℝ≥0) (_ : Ω) ↦ b * t where
  adapted _ := stronglyMeasurable_const
  continuous _ := by fun_prop
  zero _ := by simp
  boundedVariation _ := by
    have h {c : ℝ} (hc : 0 ≤ c) : LocallyBoundedVariationOn (fun t : ℝ≥0 ↦ c * (t : ℝ)) univ :=
      ((NNReal.coe_mono.const_mul hc).monotoneOn _).locallyBoundedVariationOn
    convert locallyBoundedVariationOn_sub (h (le_max_right b 0)) (h (le_max_right (-b) 0)) using 2
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]

/-- The integral of a predictable rate that is integrable on `(0, T]`, stopped at `T`, is a
continuous process of finite variation. -/
theorem isFiniteVariationProcess_driftPath_min {b : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hb : IsStronglyPredictable 𝓕 b)
    (hbi : ∀ ω, IntegrableOn (fun s ↦ b s ω) (Ioc 0 T) ItoIntegralL2.timeMeasure) :
    IsFiniteVariationProcess 𝓕 fun t ω ↦ AdaptedDrift.driftPath b (min t T) ω where
  adapted t := (AdaptedDrift.stronglyAdapted_driftPath_of_isStronglyProgressive
    hb.isStronglyProgressive (min t T)).mono (𝓕.mono (min_le_left t T))
  continuous ω := (AdaptedDrift.continuousOn_setIntegral_Ioc (hbi ω)).comp_continuous
    (continuous_id.min continuous_const) fun t ↦ ⟨zero_le, min_le_right t T⟩
  zero ω := by
    show AdaptedDrift.driftPath b (min 0 T) ω = 0
    rw [min_eq_left zero_le, AdaptedDrift.driftPath_zero]
  boundedVariation ω := DriftUniqueness.locallyBoundedVariationOn_driftPath_comp
    (τ := fun t ↦ min t T) (fun _ _ h ↦ min_le_min_right T h) fun t ↦
      (hbi ω).mono_set (Ioc_subset_Ioc_right (min_le_right t T))

/-- The time `t` is an integrator, for a finite measure. -/
theorem isIntegrator_time [IsFiniteMeasure P] :
    IsIntegrator 𝓕 P fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ) :=
  isCadlagIncreasing_time.isCadlagFiniteVariation.isIntegrator

namespace IsFiniteVariationProcess

variable (hF : IsFiniteVariationProcess 𝓕 F)

include hF

/-- The total variation of a continuous process of finite variation is continuous. -/
theorem variation : IsIncreasingProcess 𝓕 (variationProcess F 0) where
  toIsCadlagIncreasing := hF.toIsCadlagFiniteVariation.variation
  continuous ω :=
    continuous_variationOnFromTo_of_continuous (hF.continuous ω) (hF.boundedVariation ω)

/-- The variation minus `F` is a continuous increasing process. -/
theorem variationSub : IsIncreasingProcess 𝓕 (variationProcess F 0 - F) where
  toIsCadlagIncreasing := hF.toIsCadlagFiniteVariation.variationSub
  continuous ω := (hF.variation.continuous ω).sub (hF.continuous ω)

/-- Along a path on which `H` is bounded on bounded intervals the integral is continuous. -/
theorem continuous_integral (hH : StronglyMeasurable[𝓕.predictable] H) {ω : Ω}
    (hb : IsPathBounded H ω) : Continuous fun t ↦ hF.integral H t ω :=
  continuous_iff_continuousAt.2 fun _ ↦
    hF.continuousAt_integral hH hb (hF.continuous ω).continuousAt

/-- For a complete filtration the integral of a locally bounded predictable process against a
continuous process of finite variation is again one. -/
theorem isFiniteVariationProcess_stieltjesOperator [𝓕.IsComplete P]
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : IsLocallyBounded 𝓕 P H) :
    IsFiniteVariationProcess 𝓕 (hF.stieltjesOperator H) where
  toIsCadlagFiniteVariation := hF.isCadlagFiniteVariation_stieltjesOperator hH hb
  continuous ω := by
    by_cases hω : IsPathBounded H ω
    · simpa only [hF.stieltjesOperator_of_isPathBounded hω] using hF.continuous_integral hH hω
    · simpa only [hF.stieltjesOperator_of_not_isPathBounded hω] using continuous_const

/-- **Dominated convergence** for the pathwise integral, uniformly on `[0, T]` in probability. -/
theorem tendsto_measure_integral_sub [IsFiniteMeasure P] {Hk : ℕ → ℝ≥0 × Ω → ℝ}
    (hHk : ∀ k, StronglyMeasurable[𝓕.predictable] (Hk k))
    (hH : StronglyMeasurable[𝓕.predictable] H) {ρ : ℕ → Ω → WithTop ℝ≥0} {c : ℕ → ℝ}
    (hρ : IsLocalizingSequence 𝓕 ρ P)
    (hbk : ∀ k n ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ ρ n ω → |Hk k (t, ω)| ≤ c n)
    (hlim : ∀ ω (t : ℝ≥0), 0 < t → Tendsto (fun k ↦ Hk k (t, ω)) atTop (𝓝 (H (t, ω))))
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ P {ω | ∃ t ≤ T, ε ≤ |hF.integral (Hk k) t ω - hF.integral H t ω|}) atTop
      (𝓝 0) := by
  refine tendstoUcp_iff_forall_exists_le.1 (hF.tendstoUcp_integral hHk hH ?_
    (.of_forall fun ω s hs ↦ hlim ω s hs)) T ε hε
  filter_upwards [hρ.tendsto_top] with ω hω S
  obtain ⟨n, hn⟩ := (hω.eventually (eventually_gt_nhds (WithTop.coe_lt_top S))).exists
  exact ⟨c n, fun k s hs ↦ hbk k n ω s hs.1 ((WithTop.coe_le_coe.2 hs.2).trans hn.le)⟩

end IsFiniteVariationProcess

end MathFinLib
