/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.ConcaveDeriv
public import MathFinLib.Probability.Martingales.LocalTime.Tanaka
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The Itô–Tanaka–Meyer formula and occupation times

Let `X` be a continuous semimartingale with the local time `L`, for a finite measure and a complete
filtration. Tanaka's formula is Itô's formula for the hinge `(x - a)⁺`. A mixture of hinges with a
measure `ν` on the levels `a` is a function with the second derivative `ν`, and the stochastic
Fubini theorem gives the mixture of the formulas (`IsLocalTime.integral_tanaka`). Two results
follow.

* **Itô–Tanaka–Meyer.** For a convex function `f` on `ℝ`, with the left derivative `f'_-` and the
  second derivative `f''` as a measure (`ConvexOn.secondDerivMeasure`), almost surely for all `t`
  `f (X_t) = f (X_0) + ∫₀ᵗ f'_- (X) dX + ½ ∫ L^a_t f'' (da)`. The formula extends to differences of
  convex functions, and to a primitive `f` of a function `g` whose increments are those of a
  difference of two locally finite measures (`IsLocalTime.ito_tanaka_of_measure`).
* **Occupation times.** Compared with Itô's formula for a `C²` function this gives, almost surely
  for all `t` and all measurable `h ≥ 0` at once, `∫₀ᵗ h (X_s) d[X, X]_s = ∫ h (a) L^a_t da`. In
  words: the image of the measure `d[X, X]` on `(0, t]` under the path of `X` has the density `L_t`.

From occupation times follow: `X` spends no time in a Lebesgue null set, in particular at one level,
if time is measured by `[X, X]`; `L^a_t` is the limit of `ε⁻¹ ∫₀ᵗ 1_{a ≤ X < a + ε} d[X, X]` for
almost every `a`, and for every `a` at which `L_t` is right-continuous; and Itô's formula holds for
functions whose second derivative is only locally integrable.

The bracket enters as a continuous increasing process `A` which is indistinguishable from the
covariation of `X` with itself; it exists by `exists_isIncreasingProcess_covariation_self`. The
integrals against `A` are integrals along each path (`IsCadlagIncreasing.pathMeasure`).

All functions are defined on `ℝ`; a semimartingale with values in an open interval and a function
which is convex only there are not treated.

## Main definitions

* `ConvexOn.secondDerivMeasure`: the second derivative of a convex function on `ℝ`, as a measure.

## Main results

* `IsLocalTime.ito_tanaka_meyer`, `IsLocalTime.ito_tanaka_meyer_sub`: the Itô–Tanaka–Meyer formula
  for a convex function and for a difference of convex functions.
* `IsLocalTime.integral_integral_eq_of_martingale`: the mean of a convex function of a continuous
  martingale.
* `IsLocalTime.ito_tanaka_of_measure`: the same for a function whose second derivative is a
  difference of two locally finite measures.
* `IsLocalTime.map_pathMeasure_eq_withDensity`, `IsLocalTime.lintegral_pathMeasure_eq`,
  `IsLocalTime.integral_pathMeasure_eq`: the occupation times formula.
* `IsLocalTime.pathMeasure_preimage_eq_zero`: no time is spent in a Lebesgue null set.
* `IsLocalTime.ae_tendsto_occupation`, `IsLocalTime.tendsto_occupation`: the local time as a limit
  of the time spent near the level.
* `IsLocalTime.ito_formula_of_locallyIntegrable`: Itô's formula for a function whose second
  derivative is locally integrable.

## References

* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], chapter VI
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  chapter 3
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter IV

## Tags

local time, Itô–Tanaka formula, Meyer–Itô formula, occupation times, convex function, second
derivative measure, MSC 60H05, MSC 60J55, MSC 60G48, MSC 26A51
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-! ### Mixtures of hinges -/

/-- **A mixture of hinges is a primitive of the distribution function**: for a finite measure `ν`,
`∫ ((x - a)⁺ - (y - a)⁺) dν(a) = ∫_y^x ν (-∞, u) du`. For a book of calls with the strikes
distributed as `ν` this is the change of the payoff between two prices of the underlying. -/
theorem integral_max_sub_max_eq (ν : Measure ℝ) [IsFiniteMeasure ν] (x y : ℝ) :
    ∫ a, (max (x - a) 0 - max (y - a) 0) ∂ν = ∫ u in y..x, ν.real (Iio u) := by
  have key {x y : ℝ} (hyx : y ≤ x) :
      ∫ a, (max (x - a) 0 - max (y - a) 0) ∂ν = ∫ u in y..x, ν.real (Iio u) := by
    have h1 (a : ℝ) : max (x - a) 0 - max (y - a) 0
        = ∫ u in Ioc y x, (Ioi a).indicator (fun _ ↦ (1 : ℝ)) u := by
      rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        inter_comm, Ioc_inter_Ioi, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc]
      rcases le_total a y with h | h
      · rw [max_eq_left h, max_eq_left (sub_nonneg.2 (h.trans hyx)), max_eq_left (sub_nonneg.2 h),
          max_eq_left (sub_nonneg.2 hyx)]
        ring
      · rw [max_eq_right h, max_eq_right (sub_nonpos.2 h), sub_zero]
    have h2 (u : ℝ) : ν.real (Iio u) = ∫ a, (Ioi a).indicator (fun _ ↦ (1 : ℝ)) u ∂ν := by
      have e : (fun a ↦ (Ioi a).indicator (fun _ ↦ (1 : ℝ)) u) = (Iio u).indicator 1 := by
        ext a
        simp [indicator]
      rw [e, integral_indicator_one measurableSet_Iio]
    simp only [h1, h2, intervalIntegral.integral_of_le hyx]
    refine integral_integral_swap (f := fun a u ↦ (Ioi a).indicator (fun _ ↦ (1 : ℝ)) u) ?_
    refine Integrable.of_bound (C := 1) (Measurable.aestronglyMeasurable ?_)
      (.of_forall fun p ↦ ?_)
    · have e : (Function.uncurry fun a u : ℝ ↦ (Ioi a).indicator (fun _ ↦ (1 : ℝ)) u)
          = {p : ℝ × ℝ | p.1 < p.2}.indicator fun _ ↦ 1 := by
        ext p
        simp [indicator, Function.uncurry]
      rw [e]
      exact measurable_const.indicator (measurableSet_lt measurable_fst measurable_snd)
    · by_cases hp : p.1 < p.2 <;> simp [Function.uncurry, indicator, hp]
  rcases le_total y x with h | h
  · exact key h
  · rw [intervalIntegral.integral_symm, ← key h, ← integral_neg]
    exact integral_congr_ae (.of_forall fun a ↦ by ring)

/-! ### The second derivative of a convex function -/

section Convex

variable {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)

include hf

/-- **The second derivative of a convex function**, as a measure: the mass of `[x, y)` is the
increment `f'_- y - f'_- x` of the left derivative. -/
noncomputable def _root_.ConvexOn.secondDerivMeasure : Measure ℝ :=
  hf.monotone_leftDeriv.stieltjesFunction.measure

instance _root_.ConvexOn.isLocallyFiniteMeasure_secondDerivMeasure :
    IsLocallyFiniteMeasure hf.secondDerivMeasure :=
  inferInstanceAs (IsLocallyFiniteMeasure hf.monotone_leftDeriv.stieltjesFunction.measure)

/-- The mass which the second derivative of a convex function gives to `[x, y)`. -/
theorem _root_.ConvexOn.secondDerivMeasure_Ico (x y : ℝ) : hf.secondDerivMeasure (Ico x y)
    = ENNReal.ofReal (derivWithin f (Iio y) y - derivWithin f (Iio x) x) := by
  have h (z : ℝ) : Function.leftLim hf.monotone_leftDeriv.stieltjesFunction z
      = derivWithin f (Iio z) z :=
    (leftLim_rightLim (hf.monotone_leftDeriv.tendsto_leftLim z)).trans
      (leftLim_eq_of_tendsto
        ((hf.continuousWithinAt_Iic_leftDeriv isOpen_univ (mem_univ z)).mono Iio_subset_Iic_self))
  rw [ConvexOn.secondDerivMeasure, StieltjesFunction.measure_Ico, h, h]

end Convex

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X A : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ} [IsFiniteMeasure P] [𝓕.IsComplete P]

namespace IsLocalTime

/-! ### Mixtures of Tanaka's formulas -/

/-- The mixture of Tanaka's formulas with a finite measure on the levels, at one time. -/
private theorem integral_tanaka_aux (h : IsLocalTime 𝓕 P X L) (hX : IsSemimartingale 𝓕 P X)
    (hXc : ∀ ω, Continuous (X · ω)) (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Integrable (L · t ω) ν ∧ ∫ u in (X 0 ω)..(X t ω), ν.real (Iio u)
      = stochInt 𝓕 P X (fun z ↦ ν.real (Iio (X z.1 z.2))) t ω + (∫ a, L a t ω ∂ν) / 2 := by
  have hI := hX.isIntegralOperator_stochInt
  have ha := hX.isIntegrator.adapted
  have hXm (s : ℝ≥0) : Measurable (X s) := ((ha s).mono (𝓕.le s)).measurable
  have hmax (s : ℝ≥0) : Measurable fun p : ℝ × Ω ↦ max (X s p.2 - p.1) 0 :=
    (((hXm s).comp measurable_snd).sub measurable_fst).max measurable_const
  have hU (ω : Ω) : Integrable (fun a ↦ max (X t ω - a) 0 - max (X 0 ω - a) 0) ν :=
    Integrable.of_bound (((hmax t).sub (hmax 0)).comp
      measurable_prodMk_right).aestronglyMeasurable |X t ω - X 0 ω| (.of_forall fun a ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_max_sub_max_le_abs _ _ _).trans_eq (by rw [sub_sub_sub_cancel_right]))
  set H : ℝ × (ℝ≥0 × Ω) → ℝ := {p | p.1 < X p.2.1 p.2.2}.indicator 1 with hHdef
  have hH : @Measurable _ _ (@Prod.instMeasurableSpace _ _ _ 𝓕.predictable) _ H := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact measurable_one.indicator (measurableSet_lt measurable_fst
      ((stronglyMeasurable_uncurry_of_continuous ha hXc).measurable.comp measurable_snd))
  have hH1 (p : ℝ × (ℝ≥0 × Ω)) : |H p| ≤ 1 := by
    by_cases hp : p.1 < X p.2.1 p.2.2 <;> simp [H, hp]
  -- the version of the integral which Tanaka's formula gives
  set Y : ℝ → Ω → ℝ := fun a ω ↦ max (X t ω - a) 0 - max (X 0 ω - a) 0 - L a t ω / 2 with hYdef
  have hYm : Measurable fun p : ℝ × Ω ↦ Y p.1 p.2 :=
    ((hmax t).sub (hmax 0)).sub ((h.measurable t).div_const 2)
  have hY (a : ℝ) : ∀ᵐ ω ∂P, Y a ω = stochInt 𝓕 P X (fun z ↦ H (a, z)) t ω := by
    filter_upwards [h.tanaka a] with ω hω
    have e : (fun z ↦ H (a, z)) = {z : ℝ≥0 × Ω | a < X z.1 z.2}.indicator 1 := rfl
    simp only [hYdef, e, hω t]
    ring
  have hi (ω : Ω) : Integrable (fun a ↦ max (Y a ω) 0) ν := by
    refine Integrable.of_bound ((hYm.comp measurable_prodMk_right).max
      measurable_const).aestronglyMeasurable |X t ω - X 0 ω| (.of_forall fun a ↦ ?_)
    have h1 : max (X t ω - a) 0 - max (X 0 ω - a) 0 ≤ |X t ω - X 0 ω| :=
      (le_abs_self _).trans ((abs_max_sub_max_le_abs _ _ _).trans_eq
        (by rw [sub_sub_sub_cancel_right]))
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (abs_nonneg _)
    have h2 : 0 ≤ L a t ω := (h.increasing a).nonneg t ω
    simp only [hYdef]
    linarith
  filter_upwards [hI.stochFubini hX.isIntegrator (μ := ν) hH hH1 hYm (.of_forall hY)
    (.of_forall hi)] with ω ⟨h1, h2⟩
  have e (z : ℝ≥0 × Ω) : ∫ a, H (a, z) ∂ν = ν.real (Iio (X z.1 z.2)) := by
    have e1 : (fun a ↦ H (a, z)) = (Iio (X z.1 z.2)).indicator 1 := rfl
    rw [e1, integral_indicator_one measurableSet_Iio]
  have hL : Integrable (L · t ω) ν := by
    refine (((hU ω).sub h1).const_mul 2).congr (.of_forall fun a ↦ ?_)
    simp only [hYdef, Pi.sub_apply]
    ring
  refine ⟨hL, ?_⟩
  simp only [e] at h2
  rw [← h2, ← integral_max_sub_max_eq, hYdef, integral_sub (hU ω) (hL.div_const 2),
    integral_div]
  ring

/-- **The mixture of Tanaka's formulas** with a finite measure `ν` on the levels. Almost surely, for
all `t`, the local time `L^a_t` is `ν`-integrable in `a`, and
`∫_{X_0}^{X_t} ν (-∞, u) du = ∫₀ᵗ ν (-∞, X) dX + ½ ∫ L^a_t dν(a)`. -/
theorem integral_tanaka (h : IsLocalTime 𝓕 P X L) (hX : IsSemimartingale 𝓕 P X)
    (hXc : ∀ ω, Continuous (X · ω)) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∀ᵐ ω ∂P, ∀ t, Integrable (L · t ω) ν ∧ ∫ u in (X 0 ω)..(X t ω), ν.real (Iio u)
      = stochInt 𝓕 P X (fun z ↦ ν.real (Iio (X z.1 z.2))) t ω + (∫ a, L a t ω ∂ν) / 2 := by
  have hI := hX.isIntegralOperator_stochInt
  have ha := hX.isIntegrator.adapted
  have hmono : Monotone fun u : ℝ ↦ ν.real (Iio u) := fun u v huv ↦
    measureReal_mono (Iio_subset_Iio huv)
  have hH : StronglyMeasurable[𝓕.predictable] fun z : ℝ≥0 × Ω ↦ ν.real (Iio (X z.1 z.2)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact (hmono.measurable.comp
      (stronglyMeasurable_uncurry_of_continuous ha hXc).measurable).stronglyMeasurable
  have hb : IsLocallyBounded 𝓕 P fun z : ℝ≥0 × Ω ↦ ν.real (Iio (X z.1 z.2)) :=
    isLocallyBounded_of_bounded (c := ν.real univ) fun z ↦ by
      rw [abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (subset_univ _)
  filter_upwards [ae_all_iff.2 fun n : ℕ ↦ h.integral_tanaka_aux hX hXc ν (n : ℝ≥0),
    ae_all_iff.2 fun n : ℕ ↦ h.integral_tanaka_aux hX hXc ν (TopologicalSpace.denseSeq ℝ≥0 n),
    hI.ae_continuous (.of_forall hXc) hH hb] with ω h1 h2 h3
  have hLm (t : ℝ≥0) : AEStronglyMeasurable (L · t ω) ν :=
    ((h.measurable t).comp measurable_prodMk_right).aestronglyMeasurable
  have hle {s t : ℝ≥0} (hst : s ≤ t) (a : ℝ) : ‖L a s ω‖ ≤ L a t ω := by
    rw [Real.norm_eq_abs, abs_of_nonneg ((h.increasing a).nonneg s ω)]
    exact (h.increasing a).mono ω hst
  have hint (t : ℝ≥0) : Integrable (L · t ω) ν :=
    have ⟨n, hn⟩ := exists_nat_ge t
    (h1 n).1.mono' (hLm t) (.of_forall (hle hn))
  have hc1 : Continuous fun t ↦ ∫ a, L a t ω ∂ν := by
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    refine continuousAt_of_dominated (bound := (L · (t + 1) ω)) (.of_forall hLm) ?_ (hint _)
      (.of_forall fun a ↦ ((h.increasing a).continuous ω).continuousAt)
    filter_upwards [Iic_mem_nhds (lt_add_one t)] with s hs
    exact .of_forall (hle hs)
  have hc2 : Continuous fun t ↦ ∫ u in (X 0 ω)..(X t ω), ν.real (Iio u) :=
    (intervalIntegral.continuous_primitive (fun a b ↦ hmono.intervalIntegrable) _).comp (hXc ω)
  exact fun t ↦ ⟨hint t, congrFun (hc2.ext_on (TopologicalSpace.denseRange_denseSeq ℝ≥0)
    (h3.add (hc1.div_const 2)) (by rintro _ ⟨n, rfl⟩; exact (h2 n).2)) t⟩

/-! ### The Itô–Tanaka–Meyer formula -/

section Meyer

variable {f g : ℝ → ℝ} {μ ν : Measure ℝ} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]

/-- **The Itô–Tanaka–Meyer formula, for measures.** Let `f` be a primitive of `g`, and let `g` have
the increments `g y - g x = μ [x, y) - ν [x, y)` with two locally finite measures `μ`, `ν`: the
second derivative of `f` is the signed measure `μ - ν`. Then almost surely, for all `t`, the local
time `L^a_t` is integrable in `a` for `μ` and `ν`, and
`f (X_t) = f (X_0) + ∫₀ᵗ g (X) dX + ½ (∫ L^a_t dμ(a) - ∫ L^a_t dν(a))`. -/
theorem ito_tanaka_of_measure (h : IsLocalTime 𝓕 P X L) (hX : IsSemimartingale 𝓕 P X)
    (hXc : ∀ ω, Continuous (X · ω)) (hf : ∀ x y, f y - f x = ∫ u in x..y, g u)
    (hg : ∀ x y, x ≤ y → g y - g x = μ.real (Ico x y) - ν.real (Ico x y)) :
    ∀ᵐ ω ∂P, ∀ t, Integrable (L · t ω) μ ∧ Integrable (L · t ω) ν ∧
      f (X t ω) = f (X 0 ω) + stochInt 𝓕 P X (fun z ↦ g (X z.1 z.2)) t ω
        + (∫ a, L a t ω ∂μ - ∫ a, L a t ω ∂ν) / 2 := by
  have hI := hX.isIntegralOperator_stochInt
  have ha := hX.isIntegrator.adapted
  have hXm := stronglyMeasurable_uncurry_of_continuous ha hXc
  have hfin (ρ : Measure ℝ) [IsLocallyFiniteMeasure ρ] (K : ℕ) :
      IsFiniteMeasure (ρ.restrict (Ico (-(K : ℝ)) K)) := ⟨by simpa using measure_Ico_lt_top⟩
  have hμ := hfin μ
  have hν := hfin ν
  have hmono (ρ : Measure ℝ) [IsFiniteMeasure ρ] : Monotone fun x ↦ ρ.real (Iio x) :=
    fun u v huv ↦ measureReal_mono (Iio_subset_Iio huv)
  have hms (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      StronglyMeasurable[𝓕.predictable] fun z : ℝ≥0 × Ω ↦ ρ.real (Iio (X z.1 z.2)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact ((hmono ρ).measurable.comp hXm.measurable).stronglyMeasurable
  have hbd (ρ : Measure ℝ) [IsFiniteMeasure ρ] (x : ℝ) : |ρ.real (Iio x)| ≤ ρ.real univ := by
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _)
  -- on `[-K, K]` the function `g` is a difference of two distribution functions
  have hgK {K : ℕ} {x : ℝ} (hx : |x| ≤ K) : g x = g (-K)
      + ((μ.restrict (Ico (-K) K)).real (Iio x) - (ν.restrict (Ico (-K) K)).real (Iio x)) := by
    have hx' := abs_le.1 hx
    have e : Iio x ∩ Ico (-(K : ℝ)) K = Ico (-(K : ℝ)) x := by
      ext y
      simp only [mem_inter_iff, mem_Iio, mem_Ico]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans_le hx'.2⟩⟩
    rw [measureReal_restrict_apply measurableSet_Iio, measureReal_restrict_apply measurableSet_Iio,
      e, ← hg _ _ hx'.1]
    ring
  have hgM : Measurable g := by
    refine measurable_of_tendsto_metrizable (f := fun (K : ℕ) x ↦ g (-K)
      + ((μ.restrict (Ico (-K) K)).real (Iio x) - (ν.restrict (Ico (-K) K)).real (Iio x)))
      (fun K ↦ ((hmono _).measurable.sub (hmono _).measurable).const_add _)
      (tendsto_pi_nhds.2 fun x ↦ tendsto_const_nhds.congr' ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    filter_upwards [eventually_ge_atTop N] with K hK
    exact hgK (hN.trans (Nat.cast_le.2 hK))
  have hb (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      IsLocallyBounded 𝓕 P fun z : ℝ≥0 × Ω ↦ ρ.real (Iio (X z.1 z.2)) :=
    isLocallyBounded_of_bounded fun z ↦ hbd ρ (X z.1 z.2)
  have hgm : StronglyMeasurable[𝓕.predictable] fun z : ℝ≥0 × Ω ↦ g (X z.1 z.2) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact (hgM.comp hXm.measurable).stronglyMeasurable
  have hgb : IsLocallyBounded 𝓕 P fun z : ℝ≥0 × Ω ↦ g (X z.1 z.2) := by
    refine ⟨_, fun K ↦ |g (-K)| + ((μ.restrict (Ico (-(K : ℝ)) K)).real univ
      + (ν.restrict (Ico (-(K : ℝ)) K)).real univ),
      isLocalizingSequence_supReachTime ha fun ω ↦ (hXc ω).isCadlag, fun K ω t h0 ht ↦ ?_⟩
    beta_reduce
    rw [hgK (abs_le_of_le_supReachTime (hXc ω) h0 ht)]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sub _ _).trans
      (add_le_add (hbd _ _) (hbd _ _))))
  -- the integrand which is cut off outside `[-K, K]`
  have h1 : StronglyMeasurable[𝓕.predictable] (1 : ℝ≥0 × Ω → ℝ) := stronglyMeasurable_one
  have hb1 : IsLocallyBounded 𝓕 P (1 : ℝ≥0 × Ω → ℝ) :=
    isLocallyBounded_of_bounded (c := 1) fun _ ↦ by simp
  have hsub (K : ℕ) := hI.sub_ae_eq (hms (μ.restrict (Ico (-(K : ℝ)) K))) (hb _)
    (hms (ν.restrict (Ico (-(K : ℝ)) K))) (hb _)
  have hcut (K : ℕ) := hI.add_smul (g (-K)) _ 1 ((hms (μ.restrict (Ico (-(K : ℝ)) K))).sub
    (hms (ν.restrict (Ico (-(K : ℝ)) K)))) ((hb _).sub (hb _)) h1 hb1
  have hloc (K : ℕ) := hI.ae_eq_of_eqOn
    (isStoppingTime_supReachTime ha (fun ω ↦ (hXc ω).isRightContinuous) K) hgm hgb
    (((hms (μ.restrict (Ico (-(K : ℝ)) K))).sub
      (hms (ν.restrict (Ico (-(K : ℝ)) K)))).add (h1.const_smul (g (-K))))
    (((hb _).sub (hb _)).add (hb1.const_mul (g (-K)))) fun ω t h0 ht ↦ by
      rw [hgK (abs_le_of_le_supReachTime (hXc ω) h0 ht)]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
      ring
  obtain ⟨L', hL', hsupp⟩ := hX.exists_isLocalTime hXc
  filter_upwards [ae_all_iff.2 fun K : ℕ ↦ h.integral_tanaka hX hXc (μ.restrict (Ico (-(K : ℝ)) K)),
    ae_all_iff.2 fun K : ℕ ↦ h.integral_tanaka hX hXc (ν.restrict (Ico (-(K : ℝ)) K)),
    ae_all_iff.2 hsub, ae_all_iff.2 hcut, ae_all_iff.2 hloc, hI.one_ae_eq, h.ae_ae_eq hL' μ,
    h.ae_ae_eq hL' ν] with ω hTμ hTν h2 h3 h4 h5 h6 h7 t
  obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt (supUpTo_lt_top (hXc ω).isCadlag t).ne
  have hXK {s : ℝ≥0} (hs : s ≤ t) : |X s ω| < K := by
    have h8 := (enorm_le_supUpTo X hs ω).trans_lt hK
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_natCast] at h8
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).1 h8
  have htK : (t : WithTop ℝ≥0) ≤ supReachTime X K ω :=
    (not_le.1 (mt (supReachTime_le_iff (hXc ω).isRightContinuous).1 (not_le.2 hK))).le
  -- no local time is spent outside `[-K, K)`
  have hout {ρ : Measure ℝ} (hρ : ∀ᵐ a ∂ρ, ∀ t, L a t ω = L' a t ω) :
      ∀ᵐ a ∂ρ, a ∉ Ico (-(K : ℝ)) K → L a t ω = 0 := by
    filter_upwards [hρ] with a h8 ha'
    rw [h8, ← hsupp a ω 0 t zero_le fun u hu hua ↦ ha' ?_, (hL'.increasing a).zero]
    have h9 := abs_lt.1 (hXK hu.2)
    rw [hua] at h9
    exact ⟨h9.1.le, h9.2⟩
  have hint {ρ : Measure ℝ} (hρ : ∀ᵐ a ∂ρ, ∀ t, L a t ω = L' a t ω)
      (h8 : Integrable (L · t ω) (ρ.restrict (Ico (-(K : ℝ)) K))) : Integrable (L · t ω) ρ :=
    IntegrableOn.integrable_of_ae_notMem_eq_zero h8 (hout hρ)
  refine ⟨hint h6 (hTμ K t).1, hint h7 (hTν K t).1, ?_⟩
  have hi (ρ : Measure ℝ) [IsFiniteMeasure ρ] (x y : ℝ) :
      IntervalIntegrable (fun u ↦ ρ.real (Iio u)) volume x y := (hmono ρ).intervalIntegrable
  have h8 : f (X t ω) - f (X 0 ω) = g (-K) * (X t ω - X 0 ω)
      + ((∫ u in (X 0 ω)..(X t ω), (μ.restrict (Ico (-(K : ℝ)) K)).real (Iio u))
        - ∫ u in (X 0 ω)..(X t ω), (ν.restrict (Ico (-(K : ℝ)) K)).real (Iio u)) := by
    rw [hf, ← intervalIntegral.integral_sub (hi _ _ _) (hi _ _ _), mul_comm, ← smul_eq_mul,
      ← intervalIntegral.integral_const, ← intervalIntegral.integral_add
        (continuous_const.intervalIntegrable _ _) ((hi _ _ _).sub (hi _ _ _))]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have h9 := abs_le.1 (hXK (zero_le (a := t))).le
    have h10 := abs_le.1 (hXK le_rfl).le
    exact hgK (abs_le.2 ⟨(le_inf h9.1 h10.1).trans hu.1,
      hu.2.trans (sup_le h9.2 h10.2)⟩)
  rw [(hTμ K t).2, (hTν K t).2, setIntegral_eq_integral_of_ae_compl_eq_zero (hout h6),
    setIntegral_eq_integral_of_ae_compl_eq_zero (hout h7)] at h8
  have h9 := h4 K t htK
  have h10 := h3 K t
  rw [h2, h5] at h10
  rw [h10] at h9
  linarith

/-- **The Itô–Tanaka–Meyer formula for a convex function.** Let `P` be a finite measure, let `𝓕` be
complete, let `X` be a continuous semimartingale with the local time `L`, and let `f` be convex on
`ℝ`. Then almost surely, for all `t`,
`f (X_t) = f (X_0) + ∫₀ᵗ f'_- (X) dX + ½ ∫ L^a_t f'' (da)`, with the left derivative `f'_-` and the
second derivative measure `f''` of `f`. -/
theorem ito_tanaka_meyer (h : IsLocalTime 𝓕 P X L) (hX : IsSemimartingale 𝓕 P X)
    (hXc : ∀ ω, Continuous (X · ω)) (hf : ConvexOn ℝ univ f) :
    ∀ᵐ ω ∂P, ∀ t, Integrable (L · t ω) hf.secondDerivMeasure ∧ f (X t ω) = f (X 0 ω)
      + stochInt 𝓕 P X (fun z ↦ derivWithin f (Iio (X z.1 z.2)) (X z.1 z.2)) t ω
      + (∫ a, L a t ω ∂hf.secondDerivMeasure) / 2 := by
  filter_upwards [h.ito_tanaka_of_measure (μ := hf.secondDerivMeasure) (ν := 0) hX hXc
    (fun x y ↦ hf.sub_eq_integral_leftDeriv isOpen_univ (mem_univ x) (mem_univ y)) fun x y hxy ↦ by
      rw [measureReal_def, hf.secondDerivMeasure_Ico, ENNReal.toReal_ofReal
        (sub_nonneg.2 (hf.monotone_leftDeriv hxy))]
      simp] with ω hω t
  refine ⟨(hω t).1, ?_⟩
  simpa using (hω t).2.2

/-- **The Itô–Tanaka–Meyer formula for a difference `f - g` of convex functions**, with the
assumptions of `ito_tanaka_meyer`. The local time is integrable in the level for both second
derivative measures. -/
theorem ito_tanaka_meyer_sub (h : IsLocalTime 𝓕 P X L) (hX : IsSemimartingale 𝓕 P X)
    (hXc : ∀ ω, Continuous (X · ω)) (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ univ g) :
    ∀ᵐ ω ∂P, ∀ t, Integrable (L · t ω) hf.secondDerivMeasure ∧
      Integrable (L · t ω) hg.secondDerivMeasure ∧ f (X t ω) - g (X t ω) = f (X 0 ω) - g (X 0 ω)
      + stochInt 𝓕 P X (fun z ↦ derivWithin f (Iio (X z.1 z.2)) (X z.1 z.2)
        - derivWithin g (Iio (X z.1 z.2)) (X z.1 z.2)) t ω
      + (∫ a, L a t ω ∂hf.secondDerivMeasure - ∫ a, L a t ω ∂hg.secondDerivMeasure) / 2 := by
  filter_upwards [h.ito_tanaka_of_measure (f := fun x ↦ f x - g x)
    (g := fun x ↦ derivWithin f (Iio x) x - derivWithin g (Iio x) x)
    (μ := hf.secondDerivMeasure) (ν := hg.secondDerivMeasure) hX hXc (fun x y ↦ by
      rw [intervalIntegral.integral_sub hf.monotone_leftDeriv.intervalIntegrable
        hg.monotone_leftDeriv.intervalIntegrable,
        ← hf.sub_eq_integral_leftDeriv isOpen_univ (mem_univ x) (mem_univ y),
        ← hg.sub_eq_integral_leftDeriv isOpen_univ (mem_univ x) (mem_univ y)]
      ring) fun x y hxy ↦ by
      rw [measureReal_def, measureReal_def, hf.secondDerivMeasure_Ico, hg.secondDerivMeasure_Ico,
        ENNReal.toReal_ofReal (sub_nonneg.2 (hf.monotone_leftDeriv hxy)),
        ENNReal.toReal_ofReal (sub_nonneg.2 (hg.monotone_leftDeriv hxy))]
      ring] with ω hω t
  exact hω t

/-- **The mean of a convex function of a continuous martingale.** Let `X` be a martingale with
continuous paths, for a finite measure and a complete filtration, let `f` be convex on `ℝ` and let
`f (X_t)` be integrable. Then `∫ L^a_t f'' (da)` is integrable, with the mean
`2 (E f (X_t) - E f (X_0))`. -/
theorem integral_integral_eq_of_martingale (h : IsLocalTime 𝓕 P X L) (hX : Martingale X 𝓕 P)
    (hXc : ∀ ω, Continuous (X · ω)) (hf : ConvexOn ℝ univ f) {t : ℝ≥0}
    (hi : Integrable (fun ω ↦ f (X t ω)) P) :
    Integrable (fun ω ↦ ∫ a, L a t ω ∂hf.secondDerivMeasure) P ∧
      ∫ ω, ∫ a, L a t ω ∂hf.secondDerivMeasure ∂P
        = 2 * (∫ ω, f (X t ω) ∂P - ∫ ω, f (X 0 ω) ∂P) := by
  have hc (ω : Ω) := (hXc ω).isCadlag
  have ha := hX.stronglyAdapted
  have hXl : IsLocalMartingale X 𝓕 P := .of_prop ⟨hX, hc⟩
  have hXs := isSemimartingale_of_isLocalMartingale hXl ha hc
  have hm := hf.monotone_leftDeriv
  have hH : StronglyMeasurable[𝓕.predictable]
      fun z : ℝ≥0 × Ω ↦ derivWithin f (Iio (X z.1 z.2)) (X z.1 z.2) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact (hm.measurable.comp
      (stronglyMeasurable_uncurry_of_continuous ha hXc).measurable).stronglyMeasurable
  have hN := hXs.isIntegralOperator_stochInt.isLocalMartingale hXl hH
    ⟨_, fun K ↦ max |derivWithin f (Iio (-(K : ℝ))) (-K)| |derivWithin f (Iio (K : ℝ)) K|,
      isLocalizingSequence_supReachTime ha hc, fun K ω s h0 hs ↦
        have h1 := abs_le.1 (abs_le_of_le_supReachTime (hXc ω) h0 hs)
        abs_le_max_abs_abs (hm h1.1) (hm h1.2)⟩
  have hM := h.ito_tanaka_meyer hXs hXc hf
  obtain ⟨h1, h2⟩ := hX.integral_increasing_part_eq
    (Λ := fun s ω ↦ (∫ a, L a s ω ∂hf.secondDerivMeasure) / 2)
    (fun ω ↦ (hc ω).isRightContinuous) hf hi hN
    (hM.mono fun ω hω ↦ ⟨by simp [(h.increasing _).zero], fun s u hsu ↦
      div_le_div_of_nonneg_right (integral_mono (hω s).1 (hω u).1
        fun a ↦ (h.increasing a).mono ω hsu) zero_le_two⟩)
    (hM.mono fun ω hω s ↦ (hω s).2)
  rw [integral_div] at h2
  exact ⟨(h1.const_mul 2).congr (.of_forall fun ω ↦ mul_div_cancel₀ _ two_ne_zero), by linarith⟩

end Meyer

/-! ### Occupation times -/

section Occupation

variable (h : IsLocalTime 𝓕 P X L) (hX : IsSemimartingale 𝓕 P X)
  (hXc : ∀ ω, Continuous (X · ω)) (hA : IsIncreasingProcess 𝓕 A)
  (hAX : ∀ᵐ ω ∂P, ∀ t, covariation (stochInt 𝓕 P X) (stochInt 𝓕 P X) X X t ω = A t ω)

include h hX hXc hAX

/-- Occupation times for one continuous test function, from a comparison of Itô's formula with the
Itô–Tanaka–Meyer formula. -/
private theorem lintegral_pathMeasure_continuous {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h0 : ∀ x, 0 ≤ φ x) : ∀ᵐ ω ∂P, ∀ t,
      ∫⁻ s, ENNReal.ofReal (φ (X s ω)) ∂hA.toIsCadlagIncreasing.pathMeasure t ω
        = ∫⁻ a, ENNReal.ofReal (φ a) * ENNReal.ofReal (L a t ω) := by
  have ha := hX.isIntegrator.adapted
  have hA' := hA.toIsCadlagIncreasing
  set g : ℝ → ℝ := fun y ↦ ∫ u in 0..y, φ u with hg
  set f : ℝ → ℝ := fun x ↦ ∫ y in 0..x, g y with hf
  have hgd (y : ℝ) : HasDerivAt g (φ y) y := (hφ.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun y ↦ (hgd y).continuousAt
  have hfd (x : ℝ) : HasDerivAt f (g x) x := (hgc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hf' : deriv f = g := funext fun x ↦ (hfd x).deriv
  have hg' : deriv g = φ := funext fun x ↦ (hgd x).deriv
  have hf2 : ContDiff ℝ 2 f := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, hf',
      contDiff_one_iff_deriv, hg']
    exact ⟨fun x ↦ (hfd x).differentiableAt, fun h ↦ absurd h (by simp),
      fun x ↦ (hgd x).differentiableAt, hφ⟩
  set μ : Measure ℝ := volume.withDensity fun a ↦ ENNReal.ofReal (φ a) with hμ
  have hμf : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal hφ
  have hinc (x y : ℝ) (hxy : x ≤ y) :
      g y - g x = μ.real (Ico x y) - (0 : Measure ℝ).real (Ico x y) := by
    rw [hg, intervalIntegral.integral_interval_sub_left (hφ.intervalIntegrable _ _)
      (hφ.intervalIntegrable _ _), intervalIntegral.integral_of_le hxy, measureReal_def, hμ,
      withDensity_apply _ measurableSet_Ico, ← integral_Ico_eq_integral_Ioc,
      integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hφ.aestronglyMeasurable]
    simp
  have hφX : StronglyMeasurable[𝓕.predictable] fun z : ℝ≥0 × Ω ↦ φ (X z.1 z.2) :=
    hφ.comp_stronglyMeasurable (stronglyMeasurable_uncurry_of_continuous ha hXc)
  have hφb : IsLocallyBounded 𝓕 P fun z : ℝ≥0 × Ω ↦ φ (X z.1 z.2) :=
    isLocallyBounded_of_continuous (X := fun t ω ↦ φ (X t ω))
      (fun t ↦ hφ.comp_stronglyMeasurable (ha t)) fun ω ↦ hφ.comp (hXc ω)
  filter_upwards [h.ito_tanaka_of_measure (f := f) (g := g) (μ := μ) (ν := 0) hX hXc
    (fun x y ↦ (intervalIntegral.integral_interval_sub_left (hgc.intervalIntegrable _ _)
      (hgc.intervalIntegrable _ _))) hinc,
    ito_formula_continuous_real hX hXc isOpen_univ hf2.contDiffOn (.of_forall fun _ _ ↦ mem_univ _),
    stochInt_covariation_self_ae_eq hX.isIntegralOperator_stochInt ha
      (fun ω ↦ (hXc ω).isCadlag) hA' hAX hφX hφb] with ω h1 h2 h3 t
  obtain ⟨h4, -, h5⟩ := h1 t
  have h6 := h2 t
  rw [hf', hg', h3, h5] at h6
  simp only [integral_zero_measure, sub_zero] at h6
  have h7 : ∫ a, L a t ω ∂μ = ∫ s, φ (X s ω) ∂hA'.pathMeasure t ω := by
    have h8 : hA'.pathIntegral (fun z ↦ φ (X z.1 z.2)) t ω
        = ∫ s, φ (X s ω) ∂hA'.pathMeasure t ω := rfl
    rw [← h8]
    linarith
  have hL0 (a : ℝ) : 0 ≤ L a t ω := (h.increasing a).nonneg t ω
  have hLm : Measurable (L · t ω) := (h.measurable t).comp measurable_prodMk_right
  have h9 : Integrable (fun s ↦ φ (X s ω)) (hA'.pathMeasure t ω) :=
    hA'.integrable_pathMeasure hφX (fun T ↦ ?_) t
  · rw [← ofReal_integral_eq_lintegral_ofReal h9 (.of_forall fun s ↦ h0 _), ← h7,
      ofReal_integral_eq_lintegral_ofReal h4 (.of_forall hL0), hμ,
      lintegral_withDensity_eq_lintegral_mul _ hφ.measurable.ennreal_ofReal hLm.ennreal_ofReal]
    rfl
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      (hφ.comp (hXc ω)).continuousOn
    exact ⟨C, fun s hs ↦ hC s ⟨hs.1.le, hs.2⟩⟩

/-- **The occupation times formula**, as an equality of measures. Let `A` be an increasing version
of the bracket `[X, X]`. Almost surely, for all `t`, the image of `dA` on `(0, t]` under the path of
`X` has the density `L^a_t` in `a` for the Lebesgue measure. -/
theorem map_pathMeasure_eq_withDensity : ∀ᵐ ω ∂P, ∀ t,
    (hA.toIsCadlagIncreasing.pathMeasure t ω).map (X · ω)
      = volume.withDensity fun a ↦ ENNReal.ofReal (L a t ω) := by
  -- the tents over rational intervals
  set φ : ℚ × ℚ × ℕ → ℝ → ℝ := fun q x ↦ min 1 (q.2.2 * max 0 (min (x - q.1) (q.2.1 - x))) with hφ
  have hφc (q : ℚ × ℚ × ℕ) : Continuous (φ q) := by fun_prop
  have hφ0 (q : ℚ × ℚ × ℕ) (x : ℝ) : 0 ≤ φ q x :=
    le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _))
  have hsup (p q : ℚ) (x : ℝ) :
      (Ioo (p : ℝ) q).indicator (1 : ℝ → ℝ≥0∞) x = ⨆ n : ℕ, ENNReal.ofReal (φ (p, q, n) x) := by
    by_cases hx : x ∈ Ioo (p : ℝ) q
    · rw [indicator_of_mem hx, Pi.one_apply]
      refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
      · have hc : 0 < min (x - p) (q - x) := lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2)
        obtain ⟨n, hn⟩ := exists_nat_ge (min (x - p) (q - x))⁻¹
        refine le_iSup_of_le n ?_
        simp only [hφ]
        rw [max_eq_right hc.le, min_eq_left ((inv_le_iff_one_le_mul₀ hc).1 hn), ENNReal.ofReal_one]
      · rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
    · rw [indicator_of_notMem hx]
      refine (ENNReal.iSup_eq_zero.2 fun n ↦ ?_).symm
      have hc : min (x - p) (q - x) ≤ 0 := by
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
        exact hx.elim (fun hx ↦ (min_le_left _ _).trans (sub_nonpos.2 hx))
          fun hx ↦ (min_le_right _ _).trans (sub_nonpos.2 hx)
      simp only [hφ]
      rw [max_eq_left hc, mul_zero, min_eq_right zero_le_one, ENNReal.ofReal_zero]
  have hmono (p q : ℚ) : Monotone fun (n : ℕ) x ↦ ENNReal.ofReal (φ (p, q, n) x) := fun m n hmn x ↦
    ENNReal.ofReal_le_ofReal (min_le_min le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hmn) (le_max_left _ _)))
  filter_upwards [ae_all_iff.2 fun q ↦ h.lintegral_pathMeasure_continuous hX hXc hA hAX (hφc q)
    (hφ0 q)] with ω hω t
  have hA' := hA.toIsCadlagIncreasing
  have hXm : Measurable (X · ω) := (hXc ω).measurable
  have hLm : Measurable fun a ↦ ENNReal.ofReal (L a t ω) :=
    ((h.measurable t).comp measurable_prodMk_right).ennreal_ofReal
  have : IsFiniteMeasure ((hA'.pathMeasure t ω).map (X · ω)) := inferInstance
  refine Real.measure_ext_Ioo_rat fun p q ↦ ?_
  rw [← lintegral_indicator_one measurableSet_Ioo, ← lintegral_indicator_one measurableSet_Ioo]
  simp only [hsup]
  rw [lintegral_iSup (fun n ↦ (hφc _).measurable.ennreal_ofReal) (hmono p q),
    lintegral_iSup (fun n ↦ (hφc _).measurable.ennreal_ofReal) (hmono p q)]
  refine iSup_congr fun n ↦ ?_
  rw [lintegral_map (hφc _).measurable.ennreal_ofReal hXm, hω (p, q, n) t,
    lintegral_withDensity_eq_lintegral_mul _ hLm (hφc _).measurable.ennreal_ofReal]
  simp only [Pi.mul_apply, mul_comm]

/-- **The occupation times formula**: almost surely, for all `t` and all measurable `g ≥ 0`,
`∫₀ᵗ g (X_s) dA_s = ∫ g (a) L^a_t da`, where `A` is an increasing version of `[X, X]`. -/
theorem lintegral_pathMeasure_eq : ∀ᵐ ω ∂P, ∀ t, ∀ g : ℝ → ℝ≥0∞, AEMeasurable g →
    ∫⁻ s, g (X s ω) ∂hA.toIsCadlagIncreasing.pathMeasure t ω
      = ∫⁻ a, g a * ENNReal.ofReal (L a t ω) := by
  filter_upwards [h.map_pathMeasure_eq_withDensity hX hXc hA hAX] with ω hω t g hg
  have hLm : Measurable fun a ↦ ENNReal.ofReal (L a t ω) :=
    ((h.measurable t).comp measurable_prodMk_right).ennreal_ofReal
  have hg' : AEMeasurable g ((hA.toIsCadlagIncreasing.pathMeasure t ω).map (X · ω)) := by
    rw [hω t]
    exact hg.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [← lintegral_map' hg' (hXc ω).measurable.aemeasurable, hω t,
    lintegral_withDensity_eq_lintegral_mul₀ hLm.aemeasurable hg]
  simp only [Pi.mul_apply, mul_comm]

/-- **The occupation times formula for real functions**: almost surely, for all `t` and all
measurable `g`, the function `g (X)` is integrable for `dA` on `(0, t]` if and only if `g L_t` is
integrable, and `∫₀ᵗ g (X_s) dA_s = ∫ g (a) L^a_t da`. -/
theorem integral_pathMeasure_eq : ∀ᵐ ω ∂P, ∀ t, ∀ g : ℝ → ℝ, AEStronglyMeasurable g →
    (Integrable (fun s ↦ g (X s ω)) (hA.toIsCadlagIncreasing.pathMeasure t ω)
      ↔ Integrable fun a ↦ g a * L a t ω) ∧
    ∫ s, g (X s ω) ∂hA.toIsCadlagIncreasing.pathMeasure t ω = ∫ a, g a * L a t ω := by
  filter_upwards [h.map_pathMeasure_eq_withDensity hX hXc hA hAX] with ω hω t g hg
  have hLm : Measurable fun a ↦ ENNReal.ofReal (L a t ω) :=
    ((h.measurable t).comp measurable_prodMk_right).ennreal_ofReal
  have hg' : AEStronglyMeasurable g ((hA.toIsCadlagIncreasing.pathMeasure t ω).map (X · ω)) := by
    rw [hω t]
    exact hg.mono_ac (withDensity_absolutelyContinuous _ _)
  have hm := (hXc ω).measurable.aemeasurable (μ := hA.toIsCadlagIncreasing.pathMeasure t ω)
  have e (a : ℝ) : (ENNReal.ofReal (L a t ω)).toReal • g a = g a * L a t ω := by
    rw [ENNReal.toReal_ofReal ((h.increasing a).nonneg t ω), smul_eq_mul, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [show (fun s ↦ g (X s ω)) = g ∘ (X · ω) from rfl, ← integrable_map_measure hg' hm,
      hω t, integrable_withDensity_iff_integrable_smul₀' hLm.aemeasurable
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [e]
  · rw [← integral_map hm hg', hω t, integral_withDensity_eq_integral_toReal_smul₀
      hLm.aemeasurable (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [e]

include hA in
/-- The local times at all levels add up to the bracket: `∫ L^a_t da = [X, X]_t`. -/
theorem integral_eq_bracket : ∀ᵐ ω ∂P, ∀ t, Integrable (L · t ω) ∧ ∫ a, L a t ω = A t ω := by
  filter_upwards [h.integral_pathMeasure_eq hX hXc hA hAX] with ω hω t
  obtain ⟨h1, h2⟩ := hω t (fun _ ↦ 1) aestronglyMeasurable_const
  simp only [one_mul] at h1 h2
  refine ⟨h1.1 (integrable_const 1), ?_⟩
  rw [← h2, integral_const, smul_eq_mul, mul_one, measureReal_def,
    hA.toIsCadlagIncreasing.pathMeasure_univ, ENNReal.toReal_ofReal (hA.nonneg t ω)]

/-- **A continuous semimartingale spends no time, on the clock of its bracket, in a Lebesgue null
set**: almost surely `∫₀ᵗ 1_{X ∈ N} d[X, X] = 0` for all `t` and all null sets `N` at once. For
`N = {a}` this is `∫₀ᵗ 1_{X = a} d[X, X] = 0`. -/
theorem pathMeasure_preimage_eq_zero : ∀ᵐ ω ∂P, ∀ t, ∀ N : Set ℝ, volume N = 0 →
    hA.toIsCadlagIncreasing.pathMeasure t ω {s | X s ω ∈ N} = 0 := by
  filter_upwards [h.map_pathMeasure_eq_withDensity hX hXc hA hAX] with ω hω t N hN
  have h1 : (hA.toIsCadlagIncreasing.pathMeasure t ω).map (X · ω) N = 0 := by
    rw [hω t]
    exact withDensity_absolutelyContinuous _ _ hN
  exact Measure.preimage_null_of_map_null (hXc ω).measurable.aemeasurable h1

/-- The mass which the bracket spends in `[a, b)` is the integral of the local times. -/
private theorem measureReal_pathMeasure_Ico : ∀ᵐ ω ∂P, ∀ t a b, a ≤ b →
    (hA.toIsCadlagIncreasing.pathMeasure t ω).real {s | X s ω ∈ Ico a b}
      = ∫ u in a..b, L u t ω := by
  filter_upwards [h.integral_pathMeasure_eq hX hXc hA hAX] with ω hω t a b hab
  have h1 := (hω t ((Ico a b).indicator 1)
    (stronglyMeasurable_one.indicator measurableSet_Ico).aestronglyMeasurable).2
  have e : (fun s ↦ (Ico a b).indicator (1 : ℝ → ℝ) (X s ω))
      = {s | X s ω ∈ Ico a b}.indicator 1 := rfl
  have e2 : (fun u ↦ (Ico a b).indicator (1 : ℝ → ℝ) u * L u t ω)
      = (Ico a b).indicator (L · t ω) := by
    ext u
    by_cases hu : u ∈ Ico a b <;> simp [hu]
  have hm : MeasurableSet {s | X s ω ∈ Ico a b} := (hXc ω).measurable measurableSet_Ico
  rw [e, integral_indicator_one hm, e2,
    integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc] at h1
  rw [h1, intervalIntegral.integral_of_le hab]

private theorem tendsto_occupation_of_hasDerivWithinAt : ∀ᵐ ω ∂P, ∀ t a,
    HasDerivWithinAt (fun x ↦ ∫ u in a..x, L u t ω) (L a t ω) (Ioi a) a → Tendsto
    (fun ε ↦ ε⁻¹ * (hA.toIsCadlagIncreasing.pathMeasure t ω).real {s | X s ω ∈ Ico a (a + ε)})
    (𝓝[>] 0) (𝓝 (L a t ω)) := by
  filter_upwards [h.measureReal_pathMeasure_Ico hX hXc hA hAX] with ω hω t a hd
  have h3 : Tendsto (fun ε : ℝ ↦ a + ε) (𝓝[>] 0) (𝓝[>] a) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h4 : Tendsto (fun ε : ℝ ↦ a + ε) (𝓝 0) (𝓝 (a + 0)) :=
        (continuous_const.add continuous_id).tendsto 0
      rw [add_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact lt_add_of_pos_right a hε
  refine (((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd).comp h3).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Function.comp_apply, slope_def_field, intervalIntegral.integral_same, sub_zero,
    add_sub_cancel_left, hω t a (a + ε) (le_add_of_nonneg_right (le_of_lt hε)), div_eq_inv_mul]

/-- **The local time as a density of occupation, for almost every level**: almost surely, for all
`t` and almost every `a`, `L^a_t` is the limit of `ε⁻¹ ∫₀ᵗ 1_{a ≤ X < a + ε} dA` for `ε → 0`, where
`A` is an increasing version of `[X, X]`. -/
theorem ae_tendsto_occupation : ∀ᵐ ω ∂P, ∀ t, ∀ᵐ a, Tendsto
    (fun ε ↦ ε⁻¹ * (hA.toIsCadlagIncreasing.pathMeasure t ω).real {s | X s ω ∈ Ico a (a + ε)})
    (𝓝[>] 0) (𝓝 (L a t ω)) := by
  filter_upwards [h.tendsto_occupation_of_hasDerivWithinAt hX hXc hA hAX,
    h.integral_eq_bracket hX hXc hA hAX] with ω hω h1 t
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral (h1 t).1.locallyIntegrable]
    with a ha
  exact hω t a (ha a).hasDerivWithinAt

/-- **The local time as a density of occupation, at a level where it is right-continuous**: almost
surely, for all `t` and every `a` at which `L_t` is right-continuous, `L^a_t` is the limit of
`ε⁻¹ ∫₀ᵗ 1_{a ≤ X < a + ε} dA` for `ε → 0`, where `A` is an increasing version of `[X, X]`. -/
theorem tendsto_occupation : ∀ᵐ ω ∂P, ∀ t a, ContinuousWithinAt (L · t ω) (Ioi a) a → Tendsto
    (fun ε ↦ ε⁻¹ * (hA.toIsCadlagIncreasing.pathMeasure t ω).real {s | X s ω ∈ Ico a (a + ε)})
    (𝓝[>] 0) (𝓝 (L a t ω)) := by
  filter_upwards [h.tendsto_occupation_of_hasDerivWithinAt hX hXc hA hAX,
    h.integral_eq_bracket hX hXc hA hAX] with ω hω h1 t a hc
  exact hω t a ((intervalIntegral.integral_hasDerivWithinAt_right (s := Ici a) (t := Ioi a)
    IntervalIntegrable.refl (h1 t).1.aestronglyMeasurable.stronglyMeasurableAtFilter hc).mono
      Ioi_subset_Ici_self)

/-- **Itô's formula for functions with an integrable second derivative**, the case `W^{2,1}_loc`.
Let `f` be a primitive of `g` and `g` a primitive of the locally integrable `φ`; `φ` is determined
only up to null sets. Then almost surely, for all `t`,
`f (X_t) = f (X_0) + ∫₀ᵗ g (X) dX + ½ ∫₀ᵗ φ (X) dA`, where `A` is an increasing version of
`[X, X]`, and the last integral converges absolutely. For a `C²` function this is
`ito_formula_continuous_real` with the last term as an integral along each path. -/
theorem ito_formula_of_locallyIntegrable {f g φ : ℝ → ℝ}
    (hf : ∀ x y, f y - f x = ∫ u in x..y, g u) (hg : ∀ x y, g y - g x = ∫ u in x..y, φ u)
    (hφ : LocallyIntegrable φ) : ∀ᵐ ω ∂P, ∀ t,
      Integrable (fun s ↦ φ (X s ω)) (hA.toIsCadlagIncreasing.pathMeasure t ω) ∧
      f (X t ω) = f (X 0 ω) + stochInt 𝓕 P X (fun z ↦ g (X z.1 z.2)) t ω
        + (∫ s, φ (X s ω) ∂hA.toIsCadlagIncreasing.pathMeasure t ω) / 2 := by
  have hfin {ψ : ℝ → ℝ} (hψ : LocallyIntegrable ψ) :
      IsLocallyFiniteMeasure (volume.withDensity fun a ↦ ENNReal.ofReal (ψ a)) := by
    refine ⟨fun x ↦ ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩⟩
    rw [withDensity_apply _ measurableSet_Icc]
    exact (lintegral_mono fun a ↦ Real.ofReal_le_eNorm (ψ a)).trans_lt
      (hψ.integrableOn_isCompact isCompact_Icc).2
  have h1 := hfin hφ
  have h2 := hfin hφ.neg
  have hinc (x y : ℝ) (hxy : x ≤ y) : g y - g x
      = (volume.withDensity fun a ↦ ENNReal.ofReal (φ a)).real (Ico x y)
        - (volume.withDensity fun a ↦ ENNReal.ofReal ((-φ) a)).real (Ico x y) := by
    have h3 : IntegrableOn φ (Ico x y) :=
      (hφ.integrableOn_isCompact isCompact_Icc).mono_set Ico_subset_Icc_self
    rw [hg, intervalIntegral.integral_of_le hxy, ← integral_Ico_eq_integral_Ioc, measureReal_def,
      measureReal_def, withDensity_apply _ measurableSet_Ico, withDensity_apply _ measurableSet_Ico]
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part h3
  filter_upwards [h.ito_tanaka_of_measure hX hXc hf hinc, h.integral_pathMeasure_eq hX hXc hA hAX]
    with ω h3 h4 t
  obtain ⟨h5, h6, h7⟩ := h3 t
  obtain ⟨h8, h9⟩ := h4 t φ hφ.aestronglyMeasurable
  have hm {ψ : ℝ → ℝ} (hψ : AEStronglyMeasurable ψ) :
      AEMeasurable fun a ↦ ENNReal.ofReal (ψ a) := hψ.aemeasurable.ennreal_ofReal
  have hlt (ψ : ℝ → ℝ) : ∀ᵐ a, ENNReal.ofReal (ψ a) < ∞ :=
    .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hφm := hm hφ.aestronglyMeasurable
  have hφm' := hm hφ.neg.aestronglyMeasurable
  rw [integrable_withDensity_iff_integrable_smul₀' hφm (hlt _)] at h5
  rw [integrable_withDensity_iff_integrable_smul₀' hφm' (hlt _)] at h6
  rw [integral_withDensity_eq_integral_toReal_smul₀ hφm (hlt _),
    integral_withDensity_eq_integral_toReal_smul₀ hφm' (hlt _), ← integral_sub h5 h6] at h7
  have e (a : ℝ) : (ENNReal.ofReal (φ a)).toReal • L a t ω
      - (ENNReal.ofReal ((-φ) a)).toReal • L a t ω = φ a * L a t ω := by
    rw [Pi.neg_apply, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', ← sub_smul, smul_eq_mul]
    rcases le_total (φ a) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
  simp only [e] at h7
  refine ⟨h8.2 ((h5.sub h6).congr (.of_forall e)), ?_⟩
  rw [h9, h7]

end Occupation

end IsLocalTime

end MathFinLib
