/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.SDE.BackwardComparison

/-!
# Stochastic differential utility

Time-additive expected utility ties the aversion to risk to the willingness to substitute
consumption over time. Recursive utility separates the two: the utility `V_t` of what is still to
come is a function of present consumption and of the utility to come. In continuous time (Duffie and
Epstein), for an aggregator `f(c, v)`, a consumption rate `c` and a terminal variable `ξ`,

`V_t = E[ξ + ∫_t^T f(c_s, V_s) ds | ℱ_t]`, `0 ≤ t ≤ T`.

With `f(c, v) = u(c) - β v` this is expected discounted utility (`ae_eq_condExp_discounted`). In
general `V` stands on both sides, and the recursion is a backward stochastic differential equation
whose driver does not depend on `z`.

On a filtration that contains the null sets and has the predictable representation property for a
finite family of Brownian motions, in particular on the one the family generates with the null sets,
for `ξ` square integrable and `f(c, ·)` a Lipschitz driver:

* `V` is the utility process of `(c, ξ)` exactly when it solves the backward equation, with some `Z`
  and with the terminal value `E[ξ | ℱ_T]`;
* it exists and is unique;
* it increases with `c` and `ξ` when `f` increases with `c`;
* it is concave in `(c, ξ)` when `f` is concave in `(c, v)`.

The consumption rate may have values in any space: several goods, or the state of the economy with
them. `ξ` need not be known at `T`. Consumption after `T`, and utilities on an infinite horizon, are
not covered. The Epstein–Zin aggregator is not Lipschitz in `v` and is not covered.

## Main definitions

* `IsStochasticDifferentialUtility`: `V` is the utility process of `c` and `ξ` for the aggregator
  `f`. Integrability of `ξ` and of `f(c, V)` is part of it, so the conditional expectation is a
  genuine one.

## Main results

* `isStochasticDifferentialUtility_iff_exists_isScalarBSDESolution`: the backward equation.
* `exists_unique_isStochasticDifferentialUtility`,
  `exists_unique_isStochasticDifferentialUtility_jointNatFiltration`: existence and uniqueness.
* `IsStochasticDifferentialUtility.ae_le`, `IsStochasticDifferentialUtility.ae_le_of_le`:
  comparison, and monotonicity in consumption.
* `IsStochasticDifferentialUtility.smul_add_smul_ae_le`: concavity.
* `IsStochasticDifferentialUtility.ae_eq_condExp_discounted`: discounted utility as a special case.
* `isLipschitzDriver_aggregator`: aggregators that give a Lipschitz driver.

## References

* [D. Duffie and L. G. Epstein, *Stochastic Differential Utility*][DuffieEpstein1992]
* [N. El Karoui, S. Peng and M. C. Quenez, *Backward Stochastic Differential Equations in
  Finance*][ElKarouiPengQuenez1997]

## Tags

stochastic differential utility, recursive utility, aggregator, intertemporal substitution, backward
stochastic differential equation, MSC 60H10, MSC 91B16, JEL D81
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.CommonPredictable (timeMeasureT)
open scoped NNReal ENNReal

namespace MathFinLib

variable {Ω C J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {T K K' : ℝ≥0} {f f' : C → ℝ → ℝ} {c c' : ℝ≥0 → Ω → C}
  {ξ ξ' : Ω → ℝ} {V V' W : ℝ≥0 → Ω → ℝ}

/-- **Stochastic differential utility** (Duffie and Epstein): `V` is the utility process on `[0, T]`
of the consumption rate `c` and the terminal variable `ξ` for the aggregator `f(c, v)`. It is
adapted, has continuous paths and is square integrable in time and outcome, `ξ` is integrable,
`f(c, V)` is integrable in time and outcome, and at each `t ≤ T`, almost surely,
`V_t = E[ξ + ∫_t^T f(c_s, V_s) ds | ℱ_t]`. -/
structure IsStochasticDifferentialUtility (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (T : ℝ≥0)
    (f : C → ℝ → ℝ) (c : ℝ≥0 → Ω → C) (ξ : Ω → ℝ) (V : ℝ≥0 → Ω → ℝ) : Prop where
  /-- `V` is adapted to `ℱ`. -/
  adapted : StronglyAdapted ℱ V
  /-- Every path of `V` is continuous. -/
  continuous : ∀ ω, Continuous fun t ↦ V t ω
  /-- `V` is square integrable in time and outcome. -/
  lintegral_sq_ne_top : ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖V t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞
  /-- The terminal variable is integrable. -/
  integrable_terminal : Integrable ξ μ
  /-- The aggregator along `c` and `V` is integrable in time and outcome. -/
  integrable_aggregator :
    Integrable (fun p : ℝ≥0 × Ω ↦ f (c p.1 p.2) (V p.1 p.2)) ((timeMeasureT T).prod μ)
  /-- The recursion. -/
  recursion : ∀ t ≤ T, V t =ᵐ[μ]
    μ[fun ω ↦ ξ ω + ∫ s in Ioc t T, f (c s ω) (V s ω) ∂timeMeasure | ℱ t]

/-- The driver `(t, ω, v, z) ↦ f(c_t(ω), v)` of the backward equation is Lipschitz when `f(·, v)` is
measurable, `f(x, ·)` is `K`-Lipschitz, the consumption rate is predictable, and the integral of
`f(c, 0)` over `[0, T]` has a second moment. -/
theorem isLipschitzDriver_aggregator [MeasurableSpace C] (hf : ∀ v, Measurable fun x ↦ f x v)
    (hfK : ∀ x, LipschitzWith K (f x)) (hc : Measurable[ℱ.predictable] (Function.uncurry c))
    (hc0 : ∫⁻ ω, (∫⁻ t in Ioc 0 T, ‖f (c t ω) 0‖ₑ ∂timeMeasure) ^ 2 ∂μ ≠ ∞) :
    IsLipschitzDriver ℱ μ T K fun t ω v (_ : J → ℝ) ↦ f (c t ω) v where
  predictable v _ := ((hf v).comp hc).stronglyMeasurable
  lipschitz t _ ω := by
    have h := (hfK (c t ω)).comp (LipschitzWith.prod_fst (α := ℝ) (β := J → ℝ))
    rwa [mul_one] at h
  lintegral_zero_ne_top := hc0

variable [IsProbabilityMeasure μ] {hB : IsBrownianFamily B ℱ μ}

omit [IsProbabilityMeasure μ] in
private lemma integrable_integral_aggregator [IsFiniteMeasure μ]
    {φ : ℝ≥0 × Ω → ℝ} (h : Integrable φ ((timeMeasureT T).prod μ)) (t : ℝ≥0) :
    Integrable (fun ω ↦ ∫ s in Ioc t T, φ (s, ω) ∂timeMeasure) μ :=
  (h.mono_measure (Measure.prod_mono (Measure.restrict_mono_set _
    (Ioc_subset_Ioc_left zero_le)) le_rfl)).integral_prod_right

/-- Only the conditional expectation of the terminal variable given `ℱ_T` enters the utility
process. -/
theorem isStochasticDifferentialUtility_condExp_iff (hξ : Integrable ξ μ) :
    IsStochasticDifferentialUtility ℱ μ T f c (μ[ξ | ℱ T]) V ↔
      IsStochasticDifferentialUtility ℱ μ T f c ξ V := by
  have key (h : Integrable (fun p : ℝ≥0 × Ω ↦ f (c p.1 p.2) (V p.1 p.2)) ((timeMeasureT T).prod μ))
      (t : ℝ≥0) (ht : t ≤ T) :
      μ[fun ω ↦ (μ[ξ | ℱ T]) ω + ∫ s in Ioc t T, f (c s ω) (V s ω) ∂timeMeasure | ℱ t]
        =ᵐ[μ] μ[fun ω ↦ ξ ω + ∫ s in Ioc t T, f (c s ω) (V s ω) ∂timeMeasure | ℱ t] := by
    have h1 := integrable_integral_aggregator h t
    filter_upwards [condExp_add integrable_condExp h1 (ℱ t), condExp_add hξ h1 (ℱ t),
      condExp_condExp_of_le (f := ξ) (ℱ.mono ht) (ℱ.le T)] with ω h2 h3 h4
    exact h2.trans ((congrArg (· + _) h4).trans h3.symm)
  exact ⟨fun h ↦ ⟨h.adapted, h.continuous, h.lintegral_sq_ne_top, hξ, h.integrable_aggregator,
      fun t ht ↦ (h.recursion t ht).trans (key h.integrable_aggregator t ht)⟩,
    fun h ↦ ⟨h.adapted, h.continuous, h.lintegral_sq_ne_top, integrable_condExp,
      h.integrable_aggregator,
      fun t ht ↦ (h.recursion t ht).trans (key h.integrable_aggregator t ht).symm⟩⟩

/-- The aggregator along `c` and a square-integrable process, by a predictable version. -/
private lemma exists_isStronglyPredictable_aggregator
    (hf : IsLipschitzDriver ℱ μ T K fun t ω v (_ : J → ℝ) ↦ f (c t ω) v) (hVa : StronglyAdapted ℱ V)
    (hVc : ∀ ω, Continuous fun t ↦ V t ω)
    (hV2 : ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖V t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞) :
    ∃ φ : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ φ ∧ (∀ t ≤ T, ∀ ω, φ t ω = f (c t ω) (V t ω)) ∧
      ∫⁻ ω, (∫⁻ t in Ioc 0 T, ‖φ t ω‖ₑ ∂timeMeasure) ^ 2 ∂μ ≠ ∞ ∧
      Integrable (fun p : ℝ≥0 × Ω ↦ f (c p.1 p.2) (V p.1 p.2)) ((timeMeasureT T).prod μ) := by
  obtain ⟨φ, hφ, hφe, hφ2⟩ := hf.exists_isStronglyPredictable_comp (Z := fun _ _ ↦ 0)
    (hVa.isStronglyPredictable_of_leftContinuous fun ω _ ↦ (hVc ω).continuousWithinAt)
    stronglyMeasurable_const hV2 (by simp)
  have hφm : StronglyMeasurable fun p : ℝ≥0 × Ω ↦ φ p.1 p.2 := hφ.mono ℱ.predictable_le_prod
  have hfin : ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖φ t ω‖ₑ ∂timeMeasure ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ ω, (1 + (∫⁻ t in Ioc 0 T, ‖φ t ω‖ₑ ∂timeMeasure) ^ 2) ∂μ)
      ?_ (lintegral_mono fun ω ↦ ?_)
    · rw [lintegral_add_left measurable_const]
      simpa using hφ2
    · rcases le_total (∫⁻ t in Ioc 0 T, ‖φ t ω‖ₑ ∂timeMeasure) 1 with h | h
      · exact h.trans le_self_add
      · exact (le_self_pow₀ h two_ne_zero).trans le_add_self
  have hint : Integrable (fun p : ℝ≥0 × Ω ↦ φ p.1 p.2) ((timeMeasureT T).prod μ) := by
    refine ⟨hφm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm' _ hφm.measurable.eNorm]
    exact hfin.lt_top
  refine ⟨φ, hφ, hφe, hφ2, hint.congr ?_⟩
  have h1 : ∀ᵐ p : ℝ≥0 × Ω ∂(timeMeasureT T).prod μ, p.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [h1] with p hp
  exact hφe p.1 hp.2 p.2

/-- The first component of a solution of the backward equation with driver `f(c, y)` is the utility
process. -/
theorem isStochasticDifferentialUtility_of_isScalarBSDESolution {Z : ℝ≥0 → Ω → J → ℝ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hf : IsLipschitzDriver ℱ μ T K fun t ω v (_ : J → ℝ) ↦ f (c t ω) v) (hξ : MemLp ξ 2 μ)
    (h : IsScalarBSDESolution hB T (fun t ω v _ ↦ f (c t ω) v) ξ V Z) :
    IsStochasticDifferentialUtility ℱ μ T f c ξ V := by
  obtain ⟨hVa, hVc, hV2, -⟩ := isScalarBSDESolution_iff.1 h
  obtain ⟨φ, -, -, -, hint⟩ := exists_isStronglyPredictable_aggregator hf hVa hVc hV2
  refine ⟨hVa, hVc, hV2, hξ.integrable one_le_two, hint, fun t ht ↦ h.ae_eq_condExp hBc ht ?_⟩
  -- `V t` has a second moment
  have h1 := h.lintegral_sq_le hBc hf
  have h2 := (memLp_two_iff_lintegral hξ.aestronglyMeasurable).1 hξ
  have h3 : ∫⁻ ω, ‖V t ω‖ₑ ^ 2 ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.2 ⟨h2, hf.lintegral_zero_ne_top⟩)) (le_trans ?_ (le_self_add.trans h1))
    exact lintegral_mono fun ω ↦
      pow_le_pow_left₀ zero_le (le_iSup₂ (f := fun s _ ↦ ‖V s ω‖ₑ) t ht) 2
  exact ((memLp_two_iff_lintegral ((hVa t).mono (ℱ.le t)).aestronglyMeasurable).2 h3).integrable
    one_le_two

/-- **The utility process and the backward equation.** On a filtration that contains the null sets
and has the predictable representation property for the Brownian family `B`, let the driver
`(t, ω, v) ↦ f(c_t(ω), v)` be Lipschitz and `ξ` square integrable. Then `V` is the utility process
of `(c, ξ)` exactly when, with some `Z`, it solves the backward equation with this driver and
terminal value `E[ξ | ℱ_T]`. -/
theorem isStochasticDifferentialUtility_iff_exists_isScalarBSDESolution
    (hrep : HasPredictableRepresentation hB T) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hf : IsLipschitzDriver ℱ μ T K fun t ω v (_ : J → ℝ) ↦ f (c t ω) v) (hξ : MemLp ξ 2 μ) :
    IsStochasticDifferentialUtility ℱ μ T f c ξ V ↔
      ∃ Z, IsScalarBSDESolution hB T (fun t ω v _ ↦ f (c t ω) v) (μ[ξ | ℱ T]) V Z := by
  rw [← isStochasticDifferentialUtility_condExp_iff (hξ.integrable one_le_two)]
  have hξ₁ : MemLp (μ[ξ | ℱ T]) 2 μ := hξ.condExp one_le_two
  refine ⟨fun h ↦ ?_, fun ⟨Z, h⟩ ↦ isStochasticDifferentialUtility_of_isScalarBSDESolution
    hBc hf hξ₁ h⟩
  obtain ⟨φ, hφ, hφe, hφ2, -⟩ :=
    exists_isStronglyPredictable_aggregator hf h.adapted h.continuous h.lintegral_sq_ne_top
  -- the equation whose driver is the process `φ = f(c, V)`
  have hφd : IsLipschitzDriver ℱ μ T 0 fun t ω (_ : ℝ) (_ : J → ℝ) ↦ φ t ω :=
    ⟨fun _ _ ↦ hφ, fun _ _ _ ↦ LipschitzWith.const _, hφ2⟩
  obtain ⟨Y, Z, hY, -⟩ := hφd.exists_unique_isScalarBSDESolution hrep h0 hBc
    stronglyMeasurable_condExp.aestronglyMeasurable hξ₁
  have hYu := isStochasticDifferentialUtility_of_isScalarBSDESolution
    (f := fun (x : ℝ) (_ : ℝ) ↦ x) (c := φ) hBc hφd hξ₁ hY
  have hVY : ∀ᵐ ω ∂μ, ∀ t ∈ Icc 0 T, V t ω = Y t ω := by
    refine LocalisationInMeasure.ae_forall_eq_of_continuousOn
      (ae_of_all _ fun ω ↦ (h.continuous ω).continuousOn)
      (ae_of_all _ fun ω ↦ (hYu.continuous ω).continuousOn) fun t ht ↦ ?_
    refine (h.recursion t ht.2).trans (.trans (.of_eq ?_) (hYu.recursion t ht.2).symm)
    congr 1
    ext ω
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (hφe s hs.2 ω).symm
  obtain ⟨-, -, -, hZ2, hdr, hZ, heq⟩ := isScalarBSDESolution_iff.1 hY
  refine ⟨Z, isScalarBSDESolution_iff.2 ⟨h.adapted, h.continuous, h.lintegral_sq_ne_top, hZ2,
    hdr.congr (ae_of_all _ fun ω ↦ ?_), hZ, ?_⟩⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hφe t ht.2 ω
  · filter_upwards [heq, hVY] with ω h1 h2 t ht
    rw [h2 t ⟨zero_le, ht⟩, h1 t ht]
    congr 2
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hφe s hs.2 ω

/-- **Existence and uniqueness of the utility process**, on a filtration that contains the null sets
and has the predictable representation property. -/
theorem exists_unique_isStochasticDifferentialUtility
    (hrep : HasPredictableRepresentation hB T) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hf : IsLipschitzDriver ℱ μ T K fun t ω v (_ : J → ℝ) ↦ f (c t ω) v) (hξ : MemLp ξ 2 μ) :
    ∃ V, IsStochasticDifferentialUtility ℱ μ T f c ξ V ∧
      ∀ V', IsStochasticDifferentialUtility ℱ μ T f c ξ V' → ∀ᵐ ω ∂μ, ∀ t ≤ T, V' t ω = V t ω := by
  have key := fun V ↦ isStochasticDifferentialUtility_iff_exists_isScalarBSDESolution (V := V)
    hrep h0 hBc hf hξ
  obtain ⟨V, Z, h, hu⟩ := hf.exists_unique_isScalarBSDESolution hrep h0 hBc
    stronglyMeasurable_condExp.aestronglyMeasurable (hξ.condExp one_le_two)
  refine ⟨V, (key V).2 ⟨Z, h⟩, fun V' h' ↦ ?_⟩
  obtain ⟨Z', h'⟩ := (key V').1 h'
  exact (hu V' Z' h').1

omit [Fintype J] in
/-- **Existence and uniqueness of the utility process on the Brownian filtration.** Take the
filtration generated by a finite family of independent Brownian motions with continuous paths,
together with the null sets. Let `c` be predictable, `f(·, v)` measurable, `f(x, ·)` `K`-Lipschitz,
and let `ξ` be square integrable and the integral of `f(c, 0)` over `[0, T]` have a second moment.
Then `(c, ξ)` has a utility process, and every other one agrees with it on `[0, T]` almost surely.
The Epstein–Zin aggregator is not Lipschitz in `v` and is not covered. -/
theorem exists_unique_isStochasticDifferentialUtility_jointNatFiltration [Finite J]
    [MeasurableSpace C] {hBm : ∀ j t, Measurable (B j t)}
    (h : IsBrownianFamily B (jointNatFiltration hBm) μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hf : ∀ v, Measurable fun x ↦ f x v)
    (hfK : ∀ x, LipschitzWith K (f x))
    (hc : Measurable[(nullAugmentation (jointNatFiltration hBm) μ).predictable]
      (Function.uncurry c))
    (hc0 : ∫⁻ ω, (∫⁻ t in Ioc 0 T, ‖f (c t ω) 0‖ₑ ∂timeMeasure) ^ 2 ∂μ ≠ ∞) (hξ : MemLp ξ 2 μ) :
    ∃ V, IsStochasticDifferentialUtility (nullAugmentation (jointNatFiltration hBm) μ) μ T f c ξ V ∧
      ∀ V', IsStochasticDifferentialUtility (nullAugmentation (jointNatFiltration hBm) μ) μ T
        f c ξ V' → ∀ᵐ ω ∂μ, ∀ t ≤ T, V' t ω = V t ω :=
  have := Fintype.ofFinite J
  exists_unique_isStochasticDifferentialUtility
    (hasPredictableRepresentation_jointNatFiltration h hBc T).nullAugmentation le_sup_right
    hBc (isLipschitzDriver_aggregator hf hfK hc hc0) hξ

/-- **Comparison of utility processes.** On a filtration that contains the null sets and has the
predictable representation property, let `f(c, ·)` and `f'(c', ·)` be Lipschitz drivers and `ξ, ξ'`
square integrable. If `ξ ≤ ξ'` and `f(c, V') ≤ f'(c', V')` along the second utility process, then
`V ≤ V'` on `[0, T]`, almost surely. -/
theorem IsStochasticDifferentialUtility.ae_le (hrep : HasPredictableRepresentation hB T)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hf : IsLipschitzDriver ℱ μ T K fun t ω v (_ : J → ℝ) ↦ f (c t ω) v)
    (hf' : IsLipschitzDriver ℱ μ T K' fun t ω v (_ : J → ℝ) ↦ f' (c' t ω) v)
    (hξ : MemLp ξ 2 μ) (hξ' : MemLp ξ' 2 μ)
    (h : IsStochasticDifferentialUtility ℱ μ T f c ξ V)
    (h' : IsStochasticDifferentialUtility ℱ μ T f' c' ξ' V') (hξξ' : ξ ≤ᵐ[μ] ξ')
    (hff' : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, f (c t ω) (V' t ω) ≤ f' (c' t ω) (V' t ω)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, V t ω ≤ V' t ω := by
  obtain ⟨Z, h⟩ := (isStochasticDifferentialUtility_iff_exists_isScalarBSDESolution
    hrep h0 hBc hf hξ).1 h
  obtain ⟨Z', h'⟩ := (isStochasticDifferentialUtility_iff_exists_isScalarBSDESolution
    hrep h0 hBc hf' hξ').1 h'
  exact h.ae_le hBc hf.lipschitz h' (condExp_mono (hξ.integrable one_le_two)
    (hξ'.integrable one_le_two) hξξ') hff'

/-- **The utility process increases with consumption.** On a filtration that contains the null sets
and has the predictable representation property, let `f(c, ·)` and `f(c', ·)` be Lipschitz drivers
and `ξ, ξ'` square integrable. If the aggregator increases with its first argument, then `c ≤ c'`
and `ξ ≤ ξ'` give `V ≤ V'` on `[0, T]`, almost surely. -/
theorem IsStochasticDifferentialUtility.ae_le_of_le [Preorder C]
    (hrep : HasPredictableRepresentation hB T) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hmono : ∀ v, Monotone fun x ↦ f x v)
    (hf : IsLipschitzDriver ℱ μ T K fun t ω v (_ : J → ℝ) ↦ f (c t ω) v)
    (hf' : IsLipschitzDriver ℱ μ T K' fun t ω v (_ : J → ℝ) ↦ f (c' t ω) v)
    (hξ : MemLp ξ 2 μ) (hξ' : MemLp ξ' 2 μ)
    (h : IsStochasticDifferentialUtility ℱ μ T f c ξ V)
    (h' : IsStochasticDifferentialUtility ℱ μ T f c' ξ' V') (hξξ' : ξ ≤ᵐ[μ] ξ')
    (hcc' : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, c t ω ≤ c' t ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, V t ω ≤ V' t ω :=
  h.ae_le hrep h0 hBc hf hf' hξ hξ' h' hξξ'
    (hcc'.mono fun _ h1 ↦ h1.mono fun _ h2 ↦ hmono _ h2)

/-- **The utility process is concave in consumption.** On a filtration that contains the null sets
and has the predictable representation property, let `ξ, ξ'` be square integrable, let the
aggregator be concave in `(c, v)` for `c` in a convex set `S`, and let `c` and `c'` take values in
`S`. With weights `a, b ≥ 0`, `a + b = 1`, the utility process `W` of `(a c + b c', a ξ + b ξ')`
satisfies `a V + b V' ≤ W` on `[0, T]`, almost surely. The aggregator is a Lipschitz driver along
each of the three consumption rates; for the mixture this does not follow from the other two. -/
theorem IsStochasticDifferentialUtility.smul_add_smul_ae_le [AddCommGroup C] [Module ℝ C]
    {S : Set C} (hrep : HasPredictableRepresentation hB T) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hconc : ConcaveOn ℝ (S ×ˢ univ) fun p : C × ℝ ↦ f p.1 p.2) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) {K₁ : ℝ≥0}
    (hf : IsLipschitzDriver ℱ μ T K fun t ω v (_ : J → ℝ) ↦ f (c t ω) v)
    (hf' : IsLipschitzDriver ℱ μ T K' fun t ω v (_ : J → ℝ) ↦ f (c' t ω) v)
    (hf₁ : IsLipschitzDriver ℱ μ T K₁ fun t ω v (_ : J → ℝ) ↦ f (a • c t ω + b • c' t ω) v)
    (hξ : MemLp ξ 2 μ) (hξ' : MemLp ξ' 2 μ)
    (h : IsStochasticDifferentialUtility ℱ μ T f c ξ V)
    (h' : IsStochasticDifferentialUtility ℱ μ T f c' ξ' V')
    (hW : IsStochasticDifferentialUtility ℱ μ T f (fun t ω ↦ a • c t ω + b • c' t ω)
      (fun ω ↦ a * ξ ω + b * ξ' ω) W)
    (hcS : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, c t ω ∈ S ∧ c' t ω ∈ S) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, a * V t ω + b * V' t ω ≤ W t ω := by
  have hξ₁ : MemLp (fun ω ↦ a * ξ ω + b * ξ' ω) 2 μ := (hξ.const_mul a).add (hξ'.const_mul b)
  obtain ⟨Z, h⟩ := (isStochasticDifferentialUtility_iff_exists_isScalarBSDESolution
    hrep h0 hBc hf hξ).1 h
  obtain ⟨Z', h'⟩ := (isStochasticDifferentialUtility_iff_exists_isScalarBSDESolution
    hrep h0 hBc hf' hξ').1 h'
  obtain ⟨Z₁, hW⟩ := (isStochasticDifferentialUtility_iff_exists_isScalarBSDESolution
    hrep h0 hBc hf₁ hξ₁).1 hW
  refine (h.linearCombination h' hBc a b).ae_le' hBc hf₁.lipschitz hW ?_ ?_
  · filter_upwards [condExp_add ((hξ.const_mul a).integrable one_le_two)
      ((hξ'.const_mul b).integrable one_le_two) (ℱ T), condExp_smul a ξ (ℱ T),
      condExp_smul b ξ' (ℱ T)] with ω h1 h2 h3
    exact (h1.trans (congrArg₂ (· + ·) h2 h3)).ge
  · filter_upwards [hcS] with ω h1
    filter_upwards [h1] with t h2
    have h3 := hconc.2 (x := (c t ω, V t ω)) (y := (c' t ω, V' t ω)) ⟨h2.1, mem_univ _⟩
      ⟨h2.2, mem_univ _⟩ ha hb hab
    simpa using h3

/-- **Discounted expected utility** is the utility process of the aggregator `u(c) - β v`. On a
filtration that contains the null sets and has the predictable representation property, let this
aggregator along `c` be a Lipschitz driver and `ξ` square integrable. Then at each `t ≤ T`, almost
surely, `V_t = E[e^{-β (T - t)} ξ + ∫_t^T e^{-β (s - t)} u(c_s) ds | ℱ_t]`. The rate `β` may have
either sign. -/
theorem IsStochasticDifferentialUtility.ae_eq_condExp_discounted {u : C → ℝ} {β : ℝ}
    (hrep : HasPredictableRepresentation hB T) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hf : IsLipschitzDriver ℱ μ T K fun t ω v (_ : J → ℝ) ↦ u (c t ω) - β * v) (hξ : MemLp ξ 2 μ)
    (h : IsStochasticDifferentialUtility ℱ μ T (fun x v ↦ u x - β * v) c ξ V) {t : ℝ≥0}
    (ht : t ≤ T) :
    V t =ᵐ[μ] μ[fun ω ↦ Real.exp (-(β * (T - t))) * ξ ω
      + ∫ s in Ioc t T, Real.exp (-(β * (s - t))) * u (c s ω) ∂timeMeasure | ℱ t] := by
  obtain ⟨Z, h⟩ := (isStochasticDifferentialUtility_iff_exists_isScalarBSDESolution
    hrep h0 hBc hf hξ).1 h
  have hexp : Continuous fun s : ℝ≥0 ↦ Real.exp (-(β * s)) := by fun_prop
  have hle (s : ℝ≥0) (hs : s ≤ T) : ‖Real.exp (-(β * s))‖ ≤ Real.exp (|β| * T) := by
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp, ← neg_mul]
    exact mul_le_mul (neg_le_abs β) (NNReal.coe_le_coe.2 hs) s.coe_nonneg (abs_nonneg β)
  -- the discounted flow of utility has a mean
  obtain ⟨-, -, -, -, hint⟩ := exists_isStronglyPredictable_aggregator
    (f := fun x v ↦ u x - β * v) (c := c) (V := fun _ _ ↦ 0) hf
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const) (by simp)
  have hI : Integrable
      (fun ω ↦ ∫ s in Ioc t T, Real.exp (-(β * s)) * u (c s ω) ∂timeMeasure) μ := by
    refine integrable_integral_aggregator
      (φ := fun p ↦ Real.exp (-(β * p.1)) * u (c p.1 p.2)) ?_ t
    refine (hint.congr (ae_of_all _ fun p ↦ by simp)).bdd_mul (c := Real.exp (|β| * T))
      (hexp.measurable.comp measurable_fst).aestronglyMeasurable ?_
    have h1 : ∀ᵐ p : ℝ≥0 × Ω ∂(timeMeasureT T).prod μ, p.1 ∈ Ioc 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    exact h1.mono fun p hp ↦ hle p.1 hp.2
  -- the discount factor solves `dΓ = -β Γ dt`
  have hΓ : HasItoDifferential hB T (fun s _ ↦ Real.exp (-(β * s)))
      (fun s _ ↦ -β * Real.exp (-(β * s)))
      fun j s ω ↦ (0 : ℝ≥0 → Ω → J → ℝ) s ω j * Real.exp (-(β * s)) := by
    have hexp' : Continuous fun s : ℝ≥0 ↦ -β * Real.exp (-(β * s)) := by fun_prop
    have hp : PredictableMemLp ℱ μ T 1 fun s (_ : Ω) ↦ -β * Real.exp (-(β * s)) :=
      .of_ae h0 (StronglyAdapted.isStronglyPredictable_of_leftContinuous
        (fun _ ↦ stronglyMeasurable_const) fun _ _ ↦ hexp'.continuousWithinAt) <|
        ae_of_all _ fun _ ↦ memLp_one_iff_integrable.2
          ((hexp'.integrableOn_Icc (a := 0) (b := T)).mono_set Ioc_subset_Icc_self)
    refine (HasItoDifferential.of_driftPath hB hBc (x := fun _ ↦ 1) measurable_const hp
      (ae_of_all _ fun ω s _ ↦ ?_)).congr (ae_of_all _ fun _ _ _ ↦ rfl)
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
      fun j ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ (zero_mul _).symm
    have hd (x : ℝ) (_ : x ∈ uIcc (0 : ℝ) s) :
        HasDerivAt (fun x ↦ Real.exp (-(β * x))) (-β * Real.exp (-(β * x))) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-β)).exp
    rw [AdaptedDrift.driftPath, ItoIntegralL2.setIntegral_timeMeasure_Ioc_eq_intervalIntegral
      zero_le fun x ↦ -β * Real.exp (-(β * x)), NNReal.coe_zero,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  have hΓ2 : ∫⁻ ω, (⨆ s ≤ T, ‖Real.exp (-(β * s))‖ₑ) ^ 2 ∂μ ≠ ∞ := by
    rw [lintegral_const, measure_univ, mul_one]
    refine ENNReal.pow_ne_top (ne_top_of_le_ne_top (b := ENNReal.ofReal (Real.exp (|β| * T)))
      ENNReal.ofReal_ne_top (iSup₂_le fun s hs ↦ ?_))
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hle s hs)
  have hfe : (fun (t : ℝ≥0) (ω : Ω) (v : ℝ) (_ : J → ℝ) ↦ u (c t ω) - β * v)
      = fun t ω v z ↦ -β * v + ∑ j, (0 : ℝ≥0 → Ω → J → ℝ) t ω j * z j + u (c t ω) := by
    ext t ω v z
    simp [neg_mul, sub_eq_neg_add]
  rw [hfe] at hf h
  have h1 := h.mul_ae_eq_condExp hBc hf (hξ.condExp one_le_two) hΓ
    (fun s ↦ stronglyMeasurable_const) hΓ2 ht
  have hξi := hξ.integrable one_le_two
  have he (s : ℝ≥0) : Real.exp (-(β * (s - t))) = Real.exp (β * t) * Real.exp (-(β * s)) := by
    rw [← Real.exp_add]; ring_nf
  have hG : (fun ω ↦ Real.exp (-(β * (T - t))) * ξ ω
      + ∫ s in Ioc t T, Real.exp (-(β * (s - t))) * u (c s ω) ∂timeMeasure)
      = Real.exp (β * t) • fun ω ↦ Real.exp (-(β * T)) * ξ ω
        + ∫ s in Ioc t T, Real.exp (-(β * s)) * u (c s ω) ∂timeMeasure := by
    ext ω
    simp only [he, mul_assoc, integral_const_mul, Pi.smul_apply, smul_eq_mul, mul_add]
  rw [hG]
  filter_upwards [h1, condExp_smul (Real.exp (β * t)) (fun ω ↦ Real.exp (-(β * T)) * ξ ω
      + ∫ s in Ioc t T, Real.exp (-(β * s)) * u (c s ω) ∂timeMeasure) (m := ℱ t) (μ := μ),
    condExp_add (hξi.const_mul (Real.exp (-(β * T)))) hI (ℱ t),
    condExp_add ((integrable_condExp (f := ξ) (m := ℱ T) (μ := μ)).const_mul
      (Real.exp (-(β * T)))) hI (ℱ t),
    condExp_smul (Real.exp (-(β * T))) ξ (m := ℱ t) (μ := μ),
    condExp_smul (Real.exp (-(β * T))) (μ[ξ | ℱ T]) (m := ℱ t) (μ := μ),
    condExp_condExp_of_le (f := ξ) (μ := μ) (ℱ.mono ht) (ℱ.le T)] with ω k1 k2 k3 k4 k5 k6 k7
  have k8 := k3.trans ((congrArg (· + _) (k5.trans ((congrArg (_ * ·) k7.symm).trans
    k6.symm))).trans (k4.symm.trans k1.symm))
  refine (Eq.trans ?_ (congrArg (Real.exp (β * t) * ·) k8).symm).trans k2.symm
  simp only [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

end MathFinLib
