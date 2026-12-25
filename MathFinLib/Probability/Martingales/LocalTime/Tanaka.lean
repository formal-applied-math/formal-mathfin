/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.CallPayoff
public import MathFinLib.Probability.Martingales.ClassD
public import MathFinLib.Probability.Martingales.ContinuousBracket
public import MathFinLib.Probability.Martingales.Semimartingale.ItoFormulaContinuous
public import MathFinLib.Probability.Martingales.Semimartingale.PredictableBracket
public import MathFinLib.Probability.Martingales.Semimartingale.RightContinuousFiltration
public import MathFinLib.Probability.Martingales.Semimartingale.StochasticFubini
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Local time of continuous semimartingales and Tanaka's formula

Let `X` be a continuous semimartingale, for a finite measure and a complete filtration. The function
`(x - a)⁺` is not `C²`, and Itô's formula for it has an additional term, the **local time** `L^a` of
`X` at the level `a`. Almost surely, for all `t`,

* `(X_t - a)⁺ = (X_0 - a)⁺ + ∫₀ᵗ 1_{X > a} dX + ½ L^a_t`,
* `(X_t - a)⁻ = (X_0 - a)⁻ - ∫₀ᵗ 1_{X ≤ a} dX + ½ L^a_t`,
* `|X_t - a| = |X_0 - a| + ∫₀ᵗ sgn (X - a) dX + L^a_t`, with `sgn 0 = -1`.

`IsLocalTime` takes the first formula as the definition and asks for continuous increasing processes
`L^a` which are measurable in `(a, ω)`. With `1_{X > a}` this is the right local time. The left one,
which belongs to `1_{X ≥ a}`, is the local time of `-X` at `-a`; the two differ by
`2 ∫₀ᵗ 1_{X = a} dX`. Here "right" and "left" name the indicator. That `a ↦ L^a_t` has a version
which is right-continuous with left limits, and that the left limit is the left local time, is not
proved in this file.

The local time exists and is unique, and `L^a` increases only at times at which `X = a`. For the
version constructed here `L^a` is constant on each interval on which `X` avoids `a`, for every level
and every scenario; for an arbitrary version this holds almost surely at each level.

The proof applies Itô's formula to smooth hinges `fₙ`, whose slopes rise from `0` to `1` on
`[a, a + 1 / n]`. Then `∫₀ᵗ fₙ'' (X) d[X, X]` is increasing and continuous in `t`, constant while
`X` stays away from `a`, and measurable in `(a, ω)`, and it converges uniformly on bounded time
intervals in probability. `exists_measurable_version_of_tendstoUcp` carries these properties to the
limit.

No decomposition of `X` into a local martingale and a process of finite variation occurs in the
statements: the integral is `stochInt`, and the bracket is the covariation of `X` with itself.

## Main definitions

* `IsLocalTime 𝓕 P X L`: `L a t` is the local time of `X` at the level `a` up to the time `t`.

## Main results

* `IsSemimartingale.exists_isLocalTime`: a continuous semimartingale has a local time.
* `IsLocalTime.ae_eq`: it is unique, up to indistinguishability at each level.
* `IsLocalTime.measurable_uncurry`: it is measurable in the time, the level and the scenario
  together.
* `IsLocalTime.tanaka_neg`, `IsLocalTime.tanaka_abs`: Tanaka's formulas for the negative part and
  the absolute value.
* `IsLocalTime.ae_eq_of_forall_ne`, `IsLocalTime.ae_pathMeasure_ne_eq_zero`: the local time at `a`
  increases only at times at which `X = a`.
* `IsLocalTime.neg_ae_eq`: the difference of the right and the left local time.
* `IsLocalTime.integral_eq_of_martingale`: for a continuous martingale the mean of `½ L^a_t` is
  `E (X_t - a)⁺ - E (X_0 - a)⁺`.

## References

* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], chapter VI
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  chapter 3
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter IV

## Tags

local time, Tanaka's formula, continuous semimartingale, positive part, right local time, MSC 60H05,
MSC 60J55, MSC 60G48
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X A : ℝ≥0 → Ω → ℝ} {L L' : ℝ → ℝ≥0 → Ω → ℝ}

/-- `L a t` is the **local time** of `X` at the level `a` up to the time `t`: for each `a` a
continuous increasing process from `0`, measurable in the level and the scenario together, with
`(X_t - a)⁺ = (X_0 - a)⁺ + ∫₀ᵗ 1_{X > a} dX + ½ L^a_t` almost surely for all `t`. The indicator is
that of the open half-line, so `L^a` is the right local time. The definition is meant for a
semimartingale `X` with continuous paths, and the theorems on it assume this. -/
structure IsLocalTime (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (L : ℝ → ℝ≥0 → Ω → ℝ) : Prop where
  increasing : ∀ a, IsIncreasingProcess 𝓕 (L a)
  measurable : ∀ t, Measurable fun p : ℝ × Ω ↦ L p.1 t p.2
  tanaka : ∀ a, ∀ᵐ ω ∂P, ∀ t, max (X t ω - a) 0 = max (X 0 ω - a) 0
    + stochInt 𝓕 P X ({z | a < X z.1 z.2}.indicator 1) t ω + L a t ω / 2

/-- A local time is measurable in the time, the level and the scenario together. -/
theorem IsLocalTime.measurable_uncurry (h : IsLocalTime 𝓕 P X L) :
    Measurable fun q : ℝ≥0 × ℝ × Ω ↦ L q.2.1 q.1 q.2.2 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun t (p : ℝ × Ω) ↦ L p.1 t p.2)
    (fun p ↦ (h.increasing p.1).continuous p.2) h.measurable

/-! ### Smooth hinges -/

/-- The primitive of the smooth step from `0` to `1` on `[0, 1]`. -/
private noncomputable def hinge (x : ℝ) : ℝ := ∫ u in 0..x, Real.smoothTransition u

private theorem hasDerivAt_hinge (x : ℝ) : HasDerivAt hinge (Real.smoothTransition x) x :=
  Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 x |>.hasDerivAt

private theorem contDiff_hinge : ContDiff ℝ 2 hinge := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_hinge x).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
  rw [funext fun x ↦ (hasDerivAt_hinge x).deriv]
  exact Real.smoothTransition.contDiff

private theorem abs_hinge_sub_le (x : ℝ) : |hinge x - max x 0| ≤ 1 := by
  have h1 {y : ℝ} (hy : 0 ≤ y) : 0 ≤ hinge y ∧ hinge y ≤ y := by
    refine ⟨intervalIntegral.integral_nonneg hy fun u _ ↦ Real.smoothTransition.nonneg u, ?_⟩
    refine (intervalIntegral.integral_mono_on hy
      (Real.smoothTransition.continuous.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
      fun u _ ↦ Real.smoothTransition.le_one u).trans_eq ?_
    simp
  rcases le_total x 0 with hx | hx
  · have h : hinge x = 0 := by
      rw [hinge, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_ge hx] at hu
      exact Real.smoothTransition.zero_of_nonpos hu.2
    rw [h, max_eq_right hx]
    simp
  · rw [max_eq_left hx]
    rcases le_total x 1 with h | h
    · rw [abs_le]
      constructor <;> linarith [(h1 hx).1, (h1 hx).2]
    · have e : hinge x = hinge 1 + (x - 1) := by
        rw [hinge, ← intervalIntegral.integral_add_adjacent_intervals (b := 1)
          (Real.smoothTransition.continuous.intervalIntegrable _ _)
          (Real.smoothTransition.continuous.intervalIntegrable _ _), ← hinge]
        congr 1
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun u hu ↦ ?_]
        · simp
        · rw [uIcc_of_le h] at hu
          exact Real.smoothTransition.one_of_one_le hu.1
      rw [e, abs_le]
      constructor <;> linarith [(h1 zero_le_one).1, (h1 zero_le_one).2]

/-- A `C²` approximation of `(x - a)⁺`. -/
private noncomputable def hingeAt (n : ℕ) (a x : ℝ) : ℝ := (n + 1 : ℝ)⁻¹ * hinge ((n + 1) * (x - a))

/-- The second derivative of `hingeAt n a`, a bump on `[a, a + 1 / (n + 1)]`. -/
private noncomputable def bump (n : ℕ) (a x : ℝ) : ℝ :=
  (n + 1) * deriv Real.smoothTransition ((n + 1) * (x - a))

private theorem contDiff_hingeAt (n : ℕ) (a : ℝ) : ContDiff ℝ 2 (hingeAt n a) :=
  contDiff_const.mul (contDiff_hinge.comp (by fun_prop))

private theorem deriv_hingeAt (n : ℕ) (a : ℝ) :
    deriv (hingeAt n a) = fun x ↦ Real.smoothTransition ((n + 1) * (x - a)) := by
  ext x
  have h := ((hasDerivAt_hinge ((n + 1) * (x - a))).comp x
    (((hasDerivAt_id x).sub_const a).const_mul (n + 1 : ℝ))).const_mul (n + 1 : ℝ)⁻¹
  refine h.deriv.trans ?_
  field_simp

private theorem deriv_deriv_hingeAt (n : ℕ) (a : ℝ) : deriv (deriv (hingeAt n a)) = bump n a := by
  rw [deriv_hingeAt]
  ext x
  have hd : DifferentiableAt ℝ Real.smoothTransition ((n + 1) * (x - a)) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _
  have h := hd.hasDerivAt.comp x (((hasDerivAt_id x).sub_const a).const_mul (n + 1 : ℝ))
  refine h.deriv.trans ?_
  rw [bump]
  ring

private theorem abs_hingeAt_sub_le (n : ℕ) (a x : ℝ) :
    |hingeAt n a x - max (x - a) 0| ≤ (n + 1 : ℝ)⁻¹ := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have e : hingeAt n a x - max (x - a) 0
      = (n + 1 : ℝ)⁻¹ * (hinge ((n + 1) * (x - a)) - max ((n + 1) * (x - a)) 0) := by
    have h := mul_max_of_nonneg (x - a) 0 hn.le
    rw [mul_zero] at h
    rw [hingeAt, ← h, mul_sub (n + 1 : ℝ)⁻¹, inv_mul_cancel_left₀ hn.ne']
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hn)]
  exact mul_le_of_le_one_right (inv_pos.2 hn).le (abs_hinge_sub_le _)

private theorem continuous_bump (n : ℕ) : Continuous fun p : ℝ × ℝ ↦ bump n p.1 p.2 := by
  have h : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  exact continuous_const.mul (h.comp (by fun_prop))

private theorem bump_nonneg (n : ℕ) (a x : ℝ) : 0 ≤ bump n a x :=
  mul_nonneg (by positivity) (Real.smoothTransition.monotone.deriv_nonneg)

/-- The bumps contract to the level `a`. -/
private theorem bump_eq_zero {n : ℕ} {a x : ℝ} (h : (n + 1 : ℝ)⁻¹ < |x - a|) : bump n a x = 0 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 : 1 < (n + 1) * |x - a| := by
    rwa [inv_lt_iff_one_lt_mul₀' hn] at h
  rw [bump, mul_eq_zero]
  refine .inr ?_
  rcases le_total (x - a) 0 with hx | hx
  · rw [abs_of_nonpos hx] at h1
    have h2 : Real.smoothTransition =ᶠ[𝓝 ((n + 1) * (x - a))] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds (show (n + 1) * (x - a) < 0 by linarith)] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [h2.deriv_eq, deriv_const]
  · rw [abs_of_nonneg hx] at h1
    have h2 : Real.smoothTransition =ᶠ[𝓝 ((n + 1) * (x - a))] fun _ ↦ 1 := by
      filter_upwards [Ioi_mem_nhds h1] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [h2.deriv_eq, deriv_const]

/-- The slopes of the hinges converge to the indicator of `(a, ∞)`. -/
private theorem tendsto_deriv_hingeAt (a x : ℝ) :
    Tendsto (fun n ↦ deriv (hingeAt n a) x) atTop (𝓝 ((Ioi a).indicator 1 x)) := by
  simp only [deriv_hingeAt]
  rcases le_or_gt x a with hx | hx
  · rw [indicator_of_notMem (by simpa using hx)]
    refine tendsto_const_nhds.congr fun n ↦ ?_
    exact (Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 hx))).symm
  · rw [indicator_of_mem hx, Pi.one_apply]
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (x - a)⁻¹
    filter_upwards [eventually_ge_atTop N] with n hn
    refine (Real.smoothTransition.one_of_one_le ?_).symm
    rw [← div_le_iff₀ (sub_pos.2 hx), one_div]
    exact (hN.trans (Nat.cast_le.2 hn)).trans (by linarith)

private theorem exists_abs_bump_le (n : ℕ) : ∃ C, ∀ a x, |bump n a x| ≤ C := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    h.continuousOn
  refine ⟨(n + 1) * max C 0, fun a x ↦ ?_⟩
  rcases lt_or_ge (n + 1 : ℝ)⁻¹ |x - a| with hx | hx
  · rw [bump_eq_zero hx, abs_zero]
    positivity
  · rw [bump, abs_mul, abs_of_pos hn]
    refine mul_le_mul_of_nonneg_left ((hC _ (abs_le.1 ?_)).trans (le_max_left _ _)) hn.le
    rw [abs_mul, abs_of_pos hn]
    exact (mul_le_mul_of_nonneg_left hx hn.le).trans_eq (mul_inv_cancel₀ hn.ne')

/-! ### Approximation of the local time -/

private theorem stronglyMeasurable_bump (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, Continuous (X · ω)) (n : ℕ) (a : ℝ) :
    StronglyMeasurable[𝓕.predictable] fun z : ℝ≥0 × Ω ↦ bump n a (X z.1 z.2) :=
  ((continuous_bump n).comp (Continuous.prodMk_right a)).comp_stronglyMeasurable
    (stronglyMeasurable_uncurry_of_continuous hX hXc)

private theorem isPathBounded_bump (n : ℕ) (a : ℝ) (ω : Ω) :
    IsPathBounded (fun z : ℝ≥0 × Ω ↦ bump n a (X z.1 z.2)) ω := fun _ ↦
  (exists_abs_bump_le n).imp fun _ hC _ _ ↦ hC _ _

section Approximation

variable (hA : IsIncreasingProcess 𝓕 A) (hX : StronglyAdapted 𝓕 X)
  (hXc : ∀ ω, Continuous (X · ω))

/-- The approximations `∫₀ᵗ f'' (X) dA` of the local time at `a`. -/
private noncomputable def approx (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (a : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  hA.toIsCadlagIncreasing.pathIntegral (fun z ↦ bump n a (X z.1 z.2)) t ω

private theorem approx_zero (n : ℕ) (a : ℝ) (ω : Ω) : approx hA X n a 0 ω = 0 :=
  hA.toIsCadlagIncreasing.pathIntegral_zero _ ω

include hX hXc

private theorem monotone_approx (n : ℕ) (a : ℝ) (ω : Ω) : Monotone (approx hA X n a · ω) :=
  hA.toIsCadlagIncreasing.monotone_pathIntegral (stronglyMeasurable_bump hX hXc n a)
    (isPathBounded_bump n a ω) fun _ ↦ bump_nonneg _ _ _

private theorem continuous_approx (n : ℕ) (a : ℝ) (ω : Ω) : Continuous (approx hA X n a · ω) := by
  have hF := hA.toIsCadlagIncreasing.isCadlagFiniteVariation
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  have h := hF.continuousAt_integral (stronglyMeasurable_bump hX hXc n a)
    (isPathBounded_bump n a ω) (hA.continuous ω).continuousAt (t := t)
  simp only [hA.toIsCadlagIncreasing.integral_eq_pathIntegral] at h
  exact h

private theorem measurable_approx (n : ℕ) (t : ℝ≥0) :
    Measurable fun p : ℝ × Ω ↦ approx hA X n p.1 t p.2 := by
  have hB : IsCadlagIncreasing (Filtration.const ℝ≥0 (inferInstance : MeasurableSpace (ℝ × Ω))
      le_rfl) fun s (p : ℝ × Ω) ↦ A s p.2 :=
    { adapted := fun s ↦ ((hA.toIsCadlagIncreasing.measurable s).comp
        measurable_snd).stronglyMeasurable
      rightContinuous := fun p ↦ hA.rightContinuous p.2
      zero := fun p ↦ hA.zero p.2
      mono := fun p ↦ hA.mono p.2 }
  have hXm : Measurable fun q : ℝ≥0 × ℝ × Ω ↦ X q.1 q.2.2 :=
    ((stronglyMeasurable_uncurry_of_continuous hX hXc).mono 𝓕.predictable_le_prod).measurable.comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hbm : Measurable fun q : ℝ≥0 × ℝ × Ω ↦ bump n q.2.1 (X q.1 q.2.2) :=
    (continuous_bump n).measurable.comp ((measurable_fst.comp measurable_snd).prodMk hXm)
  have h := (hB.measurable_lintegral_pathMeasure t hbm.ennreal_ofReal).ennreal_toReal
  convert h using 1
  ext p
  have h1 : StronglyMeasurable fun s ↦ bump n p.1 (X s p.2) :=
    (hbm.comp measurable_prodMk_right).stronglyMeasurable
  rw [approx, IsCadlagIncreasing.pathIntegral, integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun _ ↦ bump_nonneg _ _ _) h1.aestronglyMeasurable]
  rfl

omit hX hXc in
private theorem approx_eq_of_forall_lt {n : ℕ} {a : ℝ} {ω : Ω} {s t : ℝ≥0} (hst : s ≤ t)
    (h : ∀ u ∈ Icc s t, (n + 1 : ℝ)⁻¹ < |X u ω - a|) :
    approx hA X n a s ω = approx hA X n a t ω := by
  have hA' := hA.toIsCadlagIncreasing
  change ∫ u, bump n a (X u ω) ∂hA'.pathMeasure s ω = ∫ u, bump n a (X u ω) ∂hA'.pathMeasure t ω
  rw [hA'.pathMeasure_eq_restrict hst]
  refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
  filter_upwards [hA'.ae_mem_Ioc_pathMeasure t ω] with u hu hu'
  exact bump_eq_zero (h u ⟨(not_le.1 hu').le, hu.2⟩)

end Approximation

/-- The indicator of `{X ∈ S}` is predictable for a continuous adapted `X` and a Borel set `S`. -/
theorem stronglyMeasurable_indicator_preimage (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, Continuous (X · ω)) {S : Set ℝ} (hS : MeasurableSet S) :
    StronglyMeasurable[𝓕.predictable]
      ({z : ℝ≥0 × Ω | X z.1 z.2 ∈ S}.indicator (1 : ℝ≥0 × Ω → ℝ)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  exact stronglyMeasurable_one.indicator
    ((stronglyMeasurable_uncurry_of_continuous hX hXc).measurable hS)

/-- The indicator of `{X > a}` is predictable for a continuous adapted `X`. -/
theorem stronglyMeasurable_indicator_lt (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, Continuous (X · ω)) (a : ℝ) :
    StronglyMeasurable[𝓕.predictable]
      ({z : ℝ≥0 × Ω | a < X z.1 z.2}.indicator (1 : ℝ≥0 × Ω → ℝ)) :=
  stronglyMeasurable_indicator_preimage hX hXc measurableSet_Ioi

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

/-- The approximations converge to what Tanaka's formula asks for. -/
private theorem tendstoUcp_approx (hX : IsSemimartingale 𝓕 P X) (hXc : ∀ ω, Continuous (X · ω))
    (hA : IsIncreasingProcess 𝓕 A)
    (h : ∀ᵐ ω ∂P, ∀ t, covariation (stochInt 𝓕 P X) (stochInt 𝓕 P X) X X t ω = A t ω) (a : ℝ) :
    TendstoUcp P (fun n ↦ approx hA X n a) atTop fun t ω ↦ 2 * (max (X t ω - a) 0
      - max (X 0 ω - a) 0 - stochInt 𝓕 P X ({z | a < X z.1 z.2}.indicator 1) t ω) := by
  have ha := hX.isIntegrator.adapted
  have hI := hX.isIntegralOperator_stochInt
  have hstep (n : ℕ) : StronglyMeasurable[𝓕.predictable] fun z : ℝ≥0 × Ω ↦
      Real.smoothTransition ((n + 1) * (X z.1 z.2 - a)) :=
    (show Continuous fun x : ℝ ↦ Real.smoothTransition ((n + 1) * (x - a)) from
      Real.smoothTransition.continuous.comp (by fun_prop)).comp_stronglyMeasurable
        (stronglyMeasurable_uncurry_of_continuous ha hXc)
  -- the integrals of the smooth steps converge
  have h1 : TendstoUcp P (fun n : ℕ ↦ stochInt 𝓕 P X fun z ↦
      Real.smoothTransition ((n + 1) * (X z.1 z.2 - a))) atTop
        (stochInt 𝓕 P X ({z | a < X z.1 z.2}.indicator 1)) :=
    hI.tendsto _ _ (fun _ ↦ 1) hstep (stronglyMeasurable_indicator_lt ha hXc a)
      (isLocallyBounded_of_bounded (c := 1) fun _ ↦ by simp)
      (fun n z ↦ by
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _)
      fun z ↦ by
        have h := tendsto_deriv_hingeAt a (X z.1 z.2)
        simp only [deriv_hingeAt] at h
        exact h
  -- the smooth hinges converge uniformly
  have h2 : TendstoUcp P (fun (n : ℕ) t ω ↦ hingeAt n a (X t ω) - hingeAt n a (X 0 ω)) atTop
      fun t ω ↦ max (X t ω - a) 0 - max (X 0 ω - a) 0 := by
    refine tendstoUcp_of_eventually_le fun T ε hε ↦ ?_
    have h3 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * (n + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
      have h4 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      simp only [one_div, mul_zero] at h4
      simpa using ENNReal.tendsto_ofReal h4
    filter_upwards [h3.eventually (eventually_lt_nhds hε)] with n hn
    refine (measure_mono_null (t := ∅) (fun ω hω ↦ ?_) measure_empty).trans_le zero_le
    refine absurd ((show ε ≤ _ from hω).trans (supUpTo_le_iff.2 fun t _ ↦ ?_)) (not_le.2 hn)
    rw [Pi.sub_apply, Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 := abs_le.1 (abs_hingeAt_sub_le n a (X t ω))
    have h6 := abs_le.1 (abs_hingeAt_sub_le n a (X 0 ω))
    rw [abs_le]
    constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
  refine ((h2.add (h1.const_smul (-1))).const_smul 2).congr (fun n ↦ ?_) (.of_forall fun ω t ↦ ?_)
  · -- Itô's formula for the hinge
    have hb : IsLocallyBounded 𝓕 P fun z : ℝ≥0 × Ω ↦ bump n a (X z.1 z.2) :=
      (exists_abs_bump_le n).elim fun _ hC ↦ isLocallyBounded_of_bounded fun _ ↦ hC _ _
    filter_upwards [ito_formula_continuous_real hX hXc isOpen_univ (contDiff_hingeAt n a).contDiffOn
      (.of_forall fun _ _ ↦ mem_univ _), stochInt_covariation_self_ae_eq hI ha
        (fun ω ↦ (hXc ω).isCadlag) hA.toIsCadlagIncreasing h
        (stronglyMeasurable_bump ha hXc n a) hb] with ω h3 h4 t
    have h5 := h3 t
    rw [deriv_deriv_hingeAt, deriv_hingeAt, h4] at h5
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h5, approx]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **A continuous semimartingale has a local time.** For a finite measure and a complete filtration
there is a local time `L` of `X` for which, at every level `a` and in every scenario, `L^a` is
constant on each interval on which `X` avoids `a`. -/
theorem IsSemimartingale.exists_isLocalTime (hX : IsSemimartingale 𝓕 P X)
    (hXc : ∀ ω, Continuous (X · ω)) : ∃ L, IsLocalTime 𝓕 P X L ∧
      ∀ a ω s t, s ≤ t → (∀ u ∈ Icc s t, X u ω ≠ a) → L a s ω = L a t ω := by
  have ha := hX.isIntegrator.adapted
  have hI := hX.isIntegralOperator_stochInt
  obtain ⟨A, hA, h⟩ := exists_isIncreasingProcess_covariation_self hI ha hXc
  obtain ⟨L, hLm, hLa, hL⟩ := exists_measurable_version_of_tendstoUcp
    (fun n t ↦ measurable_approx hA ha hXc n t)
    (fun n a ω ↦ (continuous_approx hA ha hXc n a ω).isRightContinuous)
    (tendstoUcp_approx hX hXc hA h)
  have hpt {a : ℝ} {ω : Ω} {φ : ℕ → ℕ}
      (hu : ∀ T, TendstoUniformlyOn (fun k t ↦ approx hA X (φ k) a t ω) (L a · ω) atTop (Iic T))
      (t : ℝ≥0) : Tendsto (fun k ↦ approx hA X (φ k) a t ω) atTop (𝓝 (L a t ω)) :=
    (hu t).tendsto_at (mem_Iic.2 le_rfl)
  refine ⟨L, ⟨fun a ↦
    { adapted := fun t ↦ ?adapted
      continuous := fun ω ↦ ?continuous
      zero := fun ω ↦ ?zero
      mono := fun ω ↦ ?mono }, hLm, fun a ↦ ?tanaka⟩, fun a ω s t hst hne ↦ ?support⟩
  case adapted =>
    refine stronglyMeasurable_congr_of_isComplete (P := P) (f := fun ω ↦ 2 * (max (X t ω - a) 0
      - max (X 0 ω - a) 0 - stochInt 𝓕 P X ({z | a < X z.1 z.2}.indicator 1) t ω)) ?_
      ((hLa a).mono fun ω h ↦ (h t).symm)
    have h1 : Continuous fun x : ℝ ↦ max (x - a) 0 := by fun_prop
    exact (((h1.comp_stronglyMeasurable (ha t)).sub ((h1.comp_stronglyMeasurable (ha 0)).mono
      (𝓕.mono zero_le))).sub (hI.adapted _ (stronglyMeasurable_indicator_lt ha hXc a)
        (isLocallyBounded_indicator_one _) t)).const_mul 2
  case continuous =>
    rcases hL a ω with h0 | ⟨φ, hφ, hu⟩
    · simp only [h0]
      exact continuous_const
    · exact continuous_iff_continuousAt.2 fun t ↦ ((hu (t + 1)).continuousOn
        (.of_forall fun k ↦ (continuous_approx hA ha hXc _ a ω).continuousOn)).continuousAt
          (Iic_mem_nhds (lt_add_one t))
  case zero =>
    rcases hL a ω with h0 | ⟨φ, hφ, hu⟩
    · exact h0 0
    · exact tendsto_nhds_unique (hpt hu 0) (tendsto_const_nhds.congr fun k ↦
        (approx_zero hA (φ k) a ω).symm)
  case mono =>
    rcases hL a ω with h0 | ⟨φ, hφ, hu⟩
    · intro s t _
      simp only [h0, le_refl]
    · exact fun s t hst ↦ le_of_tendsto_of_tendsto' (hpt hu s) (hpt hu t) fun k ↦
        monotone_approx hA ha hXc (φ k) a ω hst
  case tanaka =>
    filter_upwards [hLa a] with ω hω t
    rw [hω t]
    ring
  case support =>
    rcases hL a ω with h0 | ⟨φ, hφ, hu⟩
    · rw [h0, h0]
    obtain ⟨u, hu1, hu2⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hst)
      (((hXc ω).sub continuous_const).abs.continuousOn (s := Icc s t) (f := fun u ↦ |X u ω - a|))
    have h0 : 0 < |X u ω - a| := abs_pos.2 (sub_ne_zero.2 (hne u hu1))
    refine tendsto_nhds_unique_of_eventuallyEq (hpt hu s) (hpt hu t) ?_
    obtain ⟨N, hN⟩ := exists_nat_gt |X u ω - a|⁻¹
    filter_upwards [hφ.eventually_ge_atTop N] with k hk
    refine approx_eq_of_forall_lt hA hst fun v hv ↦ lt_of_lt_of_le ?_ (hu2 hv)
    rw [inv_lt_comm₀ (by positivity) h0]
    exact (hN.trans_le (Nat.cast_le.2 hk)).trans (lt_add_one _)

/-! ### Tanaka's formulas -/

namespace IsLocalTime

omit [IsFiniteMeasure P] [𝓕.IsComplete P] in
/-- **The local time is unique**: at each level two local times of `X` are indistinguishable. -/
theorem ae_eq (h : IsLocalTime 𝓕 P X L) (h' : IsLocalTime 𝓕 P X L') (a : ℝ) :
    ∀ᵐ ω ∂P, ∀ t, L a t ω = L' a t ω := by
  filter_upwards [h.tanaka a, h'.tanaka a] with ω h1 h2 t
  linarith [h1 t, h2 t]

omit [𝓕.IsComplete P] in
/-- Two local times of `X` agree almost surely for almost every level and all times. -/
theorem ae_ae_eq (h : IsLocalTime 𝓕 P X L) (h' : IsLocalTime 𝓕 P X L') (μ : Measure ℝ)
    [SFinite μ] : ∀ᵐ ω ∂P, ∀ᵐ a ∂μ, ∀ t, L a t ω = L' a t ω := by
  have h1 (t : ℝ≥0) : ∀ᵐ ω ∂P, ∀ᵐ a ∂μ, L a t ω = L' a t ω :=
    (Measure.ae_ae_comm (p := fun a ω ↦ L a t ω = L' a t ω)
      (measurableSet_eq_fun (h.measurable t) (h'.measurable t))).1
        (.of_forall fun a ↦ (h.ae_eq h' a).mono fun _ hω ↦ hω t)
  filter_upwards [ae_all_iff.2 fun n ↦ h1 (TopologicalSpace.denseSeq ℝ≥0 n)] with ω h2
  filter_upwards [ae_all_iff.2 h2] with a h3 t
  exact congrFun (((h.increasing a).continuous ω).ext_on (TopologicalSpace.denseRange_denseSeq ℝ≥0)
    ((h'.increasing a).continuous ω) (by rintro _ ⟨n, rfl⟩; exact h3 n)) t

/-- **Tanaka's formula for the negative part**:
`(X_t - a)⁻ = (X_0 - a)⁻ - ∫₀ᵗ 1_{X ≤ a} dX + ½ L^a_t`. -/
theorem tanaka_neg (h : IsLocalTime 𝓕 P X L) (hX : IsSemimartingale 𝓕 P X)
    (hXc : ∀ ω, Continuous (X · ω)) (a : ℝ) : ∀ᵐ ω ∂P, ∀ t, max (a - X t ω) 0
      = max (a - X 0 ω) 0 - stochInt 𝓕 P X ({z | X z.1 z.2 ≤ a}.indicator 1) t ω
        + L a t ω / 2 := by
  have hI := hX.isIntegralOperator_stochInt
  have hm := stronglyMeasurable_indicator_lt hX.isIntegrator.adapted hXc a
  have e : ({z : ℝ≥0 × Ω | X z.1 z.2 ≤ a}.indicator 1 : ℝ≥0 × Ω → ℝ)
      = 1 - {z | a < X z.1 z.2}.indicator 1 := by
    ext z
    rcases le_or_gt (X z.1 z.2) a with hz | hz
    · simp [indicator, hz, not_lt.2 hz]
    · simp [indicator, hz, not_le.2 hz]
  filter_upwards [h.tanaka a, hI.one_ae_eq, hI.sub_ae_eq stronglyMeasurable_one
    (isLocallyBounded_of_bounded (c := 1) fun _ ↦ by simp) hm (isLocallyBounded_indicator_one _)]
    with ω h1 h2 h3 t
  have h4 (x : ℝ) : max (a - x) 0 = max (x - a) 0 - (x - a) := by
    rcases le_total x a with hx | hx
    · rw [max_eq_left (sub_nonneg.2 hx), max_eq_right (sub_nonpos.2 hx)]
      ring
    · rw [max_eq_right (sub_nonpos.2 hx), max_eq_left (sub_nonneg.2 hx)]
      ring
  rw [e, h3, h2, h4, h4, h1 t]
  ring

/-- **Tanaka's formula**: `|X_t - a| = |X_0 - a| + ∫₀ᵗ sgn (X - a) dX + L^a_t` almost surely for all
`t`, with `sgn 0 = -1`. -/
theorem tanaka_abs (h : IsLocalTime 𝓕 P X L) (hX : IsSemimartingale 𝓕 P X)
    (hXc : ∀ ω, Continuous (X · ω)) (a : ℝ) : ∀ᵐ ω ∂P, ∀ t, |X t ω - a|
      = |X 0 ω - a| + stochInt 𝓕 P X (fun z ↦ if a < X z.1 z.2 then 1 else -1) t ω
        + L a t ω := by
  have hI := hX.isIntegralOperator_stochInt
  have hm := stronglyMeasurable_indicator_lt hX.isIntegrator.adapted hXc a
  have e : (fun z : ℝ≥0 × Ω ↦ if a < X z.1 z.2 then (1 : ℝ) else -1)
      = {z | a < X z.1 z.2}.indicator 1 - {z | X z.1 z.2 ≤ a}.indicator 1 := by
    ext z
    rcases le_or_gt (X z.1 z.2) a with hz | hz
    · simp [indicator, hz, not_lt.2 hz]
    · simp [indicator, hz, not_le.2 hz]
  have hm' : StronglyMeasurable[𝓕.predictable]
      ({z : ℝ≥0 × Ω | X z.1 z.2 ≤ a}.indicator (1 : ℝ≥0 × Ω → ℝ)) :=
    stronglyMeasurable_indicator_preimage hX.isIntegrator.adapted hXc measurableSet_Iic
  filter_upwards [h.tanaka a, h.tanaka_neg hX hXc a, hI.sub_ae_eq hm
    (isLocallyBounded_indicator_one _) hm' (isLocallyBounded_indicator_one _)] with ω h1 h2 h3 t
  have h4 (x : ℝ) : |x - a| = max (x - a) 0 + max (a - x) 0 := by
    rcases le_total x a with hx | hx
    · rw [max_eq_left (sub_nonneg.2 hx), max_eq_right (sub_nonpos.2 hx),
        abs_of_nonpos (sub_nonpos.2 hx)]
      ring
    · rw [max_eq_right (sub_nonpos.2 hx), max_eq_left (sub_nonneg.2 hx),
        abs_of_nonneg (sub_nonneg.2 hx)]
      ring
  rw [e, h3, h4, h4, h1 t, h2 t]
  ring

/-! ### The local time grows only at its level -/

/-- **The local time at `a` is constant while `X` avoids `a`.** -/
theorem ae_eq_of_forall_ne (h : IsLocalTime 𝓕 P X L) (hX : IsSemimartingale 𝓕 P X)
    (hXc : ∀ ω, Continuous (X · ω)) (a : ℝ) : ∀ᵐ ω ∂P, ∀ s t, s ≤ t →
      (∀ u ∈ Icc s t, X u ω ≠ a) → L a s ω = L a t ω := by
  obtain ⟨L', hL', h'⟩ := hX.exists_isLocalTime hXc
  filter_upwards [h.ae_eq hL' a] with ω hω s t hst hne
  rw [hω, hω, h' a ω s t hst hne]

/-- **The measure `dL^a` is carried by the times at which `X = a`.** -/
theorem ae_pathMeasure_ne_eq_zero (h : IsLocalTime 𝓕 P X L) (hX : IsSemimartingale 𝓕 P X)
    (hXc : ∀ ω, Continuous (X · ω)) (a : ℝ) : ∀ᵐ ω ∂P, ∀ t,
      (h.increasing a).toIsCadlagIncreasing.pathMeasure t ω {s | X s ω ≠ a} = 0 := by
  filter_upwards [h.ae_eq_of_forall_ne hX hXc a] with ω hω t
  have hA := (h.increasing a).toIsCadlagIncreasing
  set d := TopologicalSpace.denseSeq ℝ≥0
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq ℝ≥0
  have hsub : {s | X s ω ≠ a} ⊆ Iic 0 ∪
      ⋃ p : ℕ × ℕ, ⋃ (_ : ∀ u ∈ Icc (d p.1) (d p.2), X u ω ≠ a), Ioc (d p.1) (d p.2) := by
    intro s hs
    rcases eq_or_ne s 0 with rfl | h0
    · exact .inl le_rfl
    have hU : {s | X s ω ≠ a} ∈ 𝓝 s := (isOpen_ne_fun (hXc ω) continuous_const).mem_nhds hs
    obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, pos_iff_ne_zero.2 h0⟩
      ⟨s + 1, lt_add_one s⟩).1 hU
    obtain ⟨p, hp⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hl)
    obtain ⟨q, hq⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hu)
    refine .inr (mem_iUnion.2 ⟨(p, q), mem_iUnion.2 ⟨fun v hv ↦ hlu ?_, hp.2, hq.1.le⟩⟩)
    exact ⟨hp.1.trans_le hv.1, hv.2.trans_lt hq.2⟩
  refine measure_mono_null hsub (measure_union_null ?_ (measure_iUnion_null fun p ↦
    measure_iUnion_null fun hp ↦ ?_))
  · rw [hA.pathMeasure_Iic, zero_min, hA.zero, ENNReal.ofReal_zero]
  · rw [hA.pathMeasure_Ioc, ENNReal.ofReal_eq_zero, sub_nonpos]
    rcases le_total (min (d p.2) t) (min (d p.1) t) with hle | hle
    · exact hA.mono ω hle
    rcases le_total (d p.1) t with h1 | h1
    · refine (hω _ _ hle fun u hu ↦ hp u ?_).ge
      rw [min_eq_left h1] at hu
      exact ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
    · rw [min_eq_right h1]
      exact hA.mono ω (min_le_right _ _)

/-- **Right and left local times**: the local time of `-X` at `-a` is
`L^a_t - 2 ∫₀ᵗ 1_{X = a} dX`. It is the left local time of `X` at `a`: its defining formula is
Tanaka's formula for `(X - a)⁻` with the integrand `1_{X < a}`, that is Tanaka's formula for
`(X - a)⁺` with `1_{X ≥ a}` in place of `1_{X > a}`. -/
theorem neg_ae_eq (h : IsLocalTime 𝓕 P X L) (h' : IsLocalTime 𝓕 P (-X) L')
    (hX : IsSemimartingale 𝓕 P X) (hXc : ∀ ω, Continuous (X · ω)) (a : ℝ) : ∀ᵐ ω ∂P, ∀ t,
      L' (-a) t ω = L a t ω - 2 * stochInt 𝓕 P X ({z | X z.1 z.2 = a}.indicator 1) t ω := by
  have hI := hX.isIntegralOperator_stochInt
  have ha := hX.isIntegrator.adapted
  have hs {S : Set ℝ} (hS : MeasurableSet S) := stronglyMeasurable_indicator_preimage ha hXc hS
  have hJ : IsIntegralOperator 𝓕 P (-X) fun H ↦ -stochInt 𝓕 P X H := by
    simpa only [neg_one_smul] using hI.const_smul (-1)
  have hJ' := isIntegralOperator_stochInt ⟨_, hJ⟩
  have e : {z : ℝ≥0 × Ω | -a < (-X) z.1 z.2} = {z | X z.1 z.2 ∈ Iio a} := by
    ext z
    simp
  have e2 : ({z : ℝ≥0 × Ω | X z.1 z.2 ≤ a}.indicator 1 : ℝ≥0 × Ω → ℝ)
      = {z | X z.1 z.2 ∈ Iio a}.indicator 1 + {z | X z.1 z.2 ∈ ({a} : Set ℝ)}.indicator 1 := by
    ext z
    rcases lt_trichotomy (X z.1 z.2) a with hz | hz | hz
    · simp [indicator, hz, hz.le, hz.ne]
    · simp [indicator, hz]
    · simp [indicator, hz.not_ge, hz.ne', hz.not_gt]
  filter_upwards [h.tanaka_neg hX hXc a, h'.tanaka (-a), hJ'.ae_eq hJ (hs measurableSet_Iio)
    (isLocallyBounded_indicator_one _), hI.add_ae_eq (hs measurableSet_Iio)
    (isLocallyBounded_indicator_one _) (hs (measurableSet_singleton a))
    (isLocallyBounded_indicator_one _)] with ω h1 h2 h3 h4 t
  have h5 := h1 t
  have h6 := h2 t
  rw [e, h3] at h6
  rw [e2, h4] at h5
  have h7 (s : ℝ≥0) : (-X) s ω - -a = a - X s ω := by
    simp only [Pi.neg_apply]
    ring
  rw [h7, h7] at h6
  simp only [Pi.neg_apply, mem_singleton_iff] at h5 h6
  linarith

/-! ### The mean of the local time -/

/-- **The mean of the local time of a continuous martingale**: for a finite measure, a complete
filtration and a martingale `X` with continuous paths, `L^a_t` is integrable and
`E L^a_t = 2 (E (X_t - a)⁺ - E (X_0 - a)⁺)`. If `X` is a forward price with a constant `X_0` and `P`
is a pricing measure, then `½ E L^a_t` is the value of a call with the strike `a` above its
intrinsic value `(X_0 - a)⁺`. -/
theorem integral_eq_of_martingale (h : IsLocalTime 𝓕 P X L) (hX : Martingale X 𝓕 P)
    (hXc : ∀ ω, Continuous (X · ω)) (a : ℝ) (t : ℝ≥0) : Integrable (L a t) P ∧
      ∫ ω, L a t ω ∂P = 2 * (∫ ω, max (X t ω - a) 0 ∂P - ∫ ω, max (X 0 ω - a) 0 ∂P) := by
  have hc (ω : Ω) := (hXc ω).isCadlag
  have ha := hX.stronglyAdapted
  have hXl : IsLocalMartingale X 𝓕 P := .of_prop ⟨hX, hc⟩
  have hI := (isSemimartingale_of_isLocalMartingale hXl ha hc).isIntegralOperator_stochInt
  have hN := hI.isLocalMartingale hXl (stronglyMeasurable_indicator_lt ha hXc a)
    (isLocallyBounded_indicator_one _)
  obtain ⟨h1, h2⟩ := hX.integral_increasing_part_eq (Λ := fun s ω ↦ L a s ω / 2)
    (fun ω ↦ (hc ω).isRightContinuous) (convexOn_call_payoff_spot a)
    (((hX.integrable t).sub (integrable_const a)).pos_part) hN
    (.of_forall fun ω ↦ ⟨by rw [(h.increasing a).zero, zero_div],
      fun s u hsu ↦ div_le_div_of_nonneg_right ((h.increasing a).mono ω hsu) zero_le_two⟩)
    (h.tanaka a)
  rw [integral_div] at h2
  exact ⟨(h1.const_mul 2).congr (.of_forall fun ω ↦ mul_div_cancel₀ _ two_ne_zero), by linarith⟩

end IsLocalTime

end MathFinLib
