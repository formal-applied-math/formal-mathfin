/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.ItoIntegralProcessGeneral
public import MathFinLib.Probability.Brownian.Ito.AdaptedProcessToLp
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralRiemannBridgeAdapted
public import MathFinLib.Probability.Discrete.DiscreteIto
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralProcessIsometry
public import MathFinLib.Probability.Brownian.Ito.ItoIsometryAdapted
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralBrownian
public import MathFinLib.Probability.Brownian.QuadraticVariationL2
public import MathFinLib.Probability.Gaussian.GaussianMoments
public import MathFinLib.Probability.Discrete.MartingaleTransform

/-! # The increment energy of an adapted Itô integral (the discrete route, stages 2–3)

The first layer of the integrated Itô–drift identity for adapted coefficients
(`ItoFormulaAdaptedDrift`): the band-to-slice conversion of the predictable trim measure, the
bundle `IsAdaptedItoDrift` (a bounded adapted path-continuous integrand `δ`, `IsAdaptedIntegrand`,
and a `natFiltration`-adapted version `M` of its Itô integral) that every later layer of the stack
takes, the martingale property `martingale_M` of `M` and the exact first-order kill
`mul_trueIncr_expect_eq_zero` it gives, the increment-energy law `incrementEnergy`
(`𝔼[(M_v − M_u)²] = ∫_{(u,v]} δ² d(trim)`, the transfer of `clm_band_energy` to `M`), and the
left-endpoint step approximants `deltaStepLp` with their `L²` convergence `deltaStepLp_tendsto`.
`M` is a hypothesis: the stack is conditional on the bundle.

## Main definitions

* `IsAdaptedIntegrand`: a bounded `natFiltration`-adapted path-continuous process `δ`.
* `IsAdaptedItoDrift`: the setting of the adapted Itô–drift stack: a pre-Brownian motion `B`, an
  `IsAdaptedIntegrand` `δ` and a `natFiltration`-adapted version `M` of its Itô integral.
* `deltaStepLp`: the `n`-th left-endpoint step approximant of `δ` in the Itô-integrand space.

## Main results

* `martingale_M`: `M` is a martingale for the natural filtration of `B`.
* `mul_trueIncr_expect_eq_zero`: `𝔼[h·(M_v − M_u)] = 0` for bounded `𝓕_u`-measurable `h` and
  `u ≤ v`.
* `incrementEnergy`: for `u ≤ v ≤ T`, `𝔼[(M_v − M_u)²] = ∫_u^v 𝔼[δ_s²] ds`.
* `deltaStepLp_tendsto`: the step approximants converge to `δ` in `L²` of the trim measure.

## Tags

increment energy, Itô isometry, adapted integrand, step approximants, martingale property,
Itô integral, MSC 60H05, MSC 60G44
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT timeMeasureT simpleAssemblyT)
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace MathFinLib.ItoDriftConditional

open MathFinLib ItoIntegralL2 ItoIntegralCLM ItoIntegralProcessGeneral ItoIntegralRiemannBridge
  ItoIsometryAdapted QuadraticVariationL2 ItoIntegralBrownian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-! ### Stage 2 — the bounded *adapted* coefficients (`β`, `δ` random)

(Stage 1, the constant-coefficient identity, is `ito_drift_expectation_identity` in
`MathFinLib/Probability/Brownian/Ito/ItoDriftExpectation`.)

The data of the integrated Itô–drift identity for an Itô process with random adapted
coefficients: a pre-Brownian motion `B` with measurable sections (path continuity of `B` is not
assumed), bounded adapted path-continuous `β, δ`, and a `natFiltration`-adapted `M` with
`M t =ᵐ (δ●B)_t` for every `t ≥ 0` (`hD.ae_eq`, the process values of `itoProcessCLM` at the
σ-realization `processToLp δ`). The `δ`-part is `IsAdaptedIntegrand`, the whole is
`IsAdaptedItoDrift`. For `B` with continuous paths, the constructed Itô process provides such an
`M` (see the module docstring of `ItoFormulaAdaptedDrift`). The blocks use `M` through
`hD.ae_eq` and `hD.adaptedM`.

The conversion below is the first ingredient: for a bounded adapted path-continuous `ψ`, the
`(u,v]`-band integral of its uncurried form over the predictable trim measure equals the plain
slice integral `∫_u^v 𝔼[ψ_s] ds`. -/

/-- **The band-slice conversion**: for a bounded adapted path-continuous `ψ`, the
`(u,v]`-band integral of its uncurried form over the predictable trim measure equals the
plain slice integral `∫_u^v 𝔼[ψ_s] ds`. Route: predictability of `(s,ω) ↦ ψ s ω`
(`isStronglyPredictable_of_bdd_adapted_cont`) drops the trim (`integral_trim`), the band
restriction moves to the time coordinate (`Measure.restrict_prod_eq_prod_univ` +
`Measure.restrict_restrict`), and the product integral Fubini-factors (`integral_prod`). -/
private theorem bandIntegral_slice (hBmeas : ∀ t, Measurable (B t)) (ψ : ℝ≥0 → Ω → ℝ)
    (hψadap : ∀ t, StronglyMeasurable[natFiltration hBmeas t] (ψ t))
    (hψcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ ψ s ω)
    {Cψ : ℝ} (hψbdd : ∀ s ω, |ψ s ω| ≤ Cψ)
    (u v : ℝ≥0) (hvT : v ≤ T) :
    ∫ z in Set.Ioc u v ×ˢ (Set.univ : Set Ω), Function.uncurry ψ z
        ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas))
      = ∫ s in Set.Ioc u v, (∫ ω, ψ s ω ∂μ) ∂ItoIntegralL2.timeMeasure := by
  have hpred : IsStronglyPredictable (natFiltration hBmeas) ψ :=
    isStronglyPredictable_of_bdd_adapted_cont hBmeas hψadap hψcont
  have hband : MeasurableSet[(natFiltration hBmeas).predictable]
      (Set.Ioc u v ×ˢ (Set.univ : Set Ω)) :=
    MeasureTheory.measurableSet_predictable_Ioc_prod u v MeasurableSet.univ
  -- measurability/integrability of the band-indicatored integrand
  have hsm : StronglyMeasurable[(natFiltration hBmeas).predictable]
      ((Set.Ioc u v ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry ψ)) :=
    (show StronglyMeasurable[(natFiltration hBmeas).predictable] (Function.uncurry ψ) from
      hpred).indicator hband
  have hint : Integrable (Function.uncurry ψ) (trimMeasureT (μ := μ) T (natFiltration hBmeas)) :=
    (MemLp.of_bound hpred.aestronglyMeasurable Cψ
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hψbdd z.1 z.2)).integrable one_le_two
  have hUVamb : MeasurableSet (Set.Ioc u v ×ˢ (Set.univ : Set Ω)) :=
    MeasurableSet.prod measurableSet_Ioc MeasurableSet.univ
  have : IsFiniteMeasure (ItoIntegralL2.timeMeasure.restrict (Set.Ioc u v)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      ItoIntegralL2.timeMeasure_Ioc]
    exact ENNReal.ofReal_lt_top
  have haesm : AEStronglyMeasurable ((Set.Ioc u v ×ˢ (Set.univ : Set Ω)).indicator
      (Function.uncurry ψ)) ((ItoIntegralL2.timeMeasure.restrict (Set.Ioc u v)).prod μ) :=
    ⟨_, StronglyMeasurable.mono hsm (natFiltration hBmeas).predictable_le_prod,
      Eventually.of_forall fun _ ↦ rfl⟩
  have hint' : Integrable ((Set.Ioc u v ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry ψ))
      ((ItoIntegralL2.timeMeasure.restrict (Set.Ioc u v)).prod μ) := by
    refine Integrable.of_bound haesm (max Cψ 0) ?_
    refine Filter.Eventually.of_forall fun z ↦ ?_
    rw [Real.norm_eq_abs]
    by_cases hz : z ∈ (Set.Ioc u v ×ˢ (Set.univ : Set Ω))
    · rw [Set.indicator_of_mem hz]
      exact le_trans (hψbdd z.1 z.2) (le_max_left Cψ 0)
    · rw [Set.indicator_of_notMem hz]
      simp
  calc ∫ z in Set.Ioc u v ×ˢ (Set.univ : Set Ω), Function.uncurry ψ z
        ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas))
      = ∫ z, (Set.Ioc u v ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry ψ) z
          ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas)) :=
        (integral_indicator (μ := trimMeasureT (μ := μ) T (natFiltration hBmeas))
          (f := Function.uncurry ψ) hband).symm
    _ = ∫ z, (Set.Ioc u v ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry ψ) z
          ∂(((timeMeasureT T).prod μ).trim
            (natFiltration hBmeas).predictable_le_prod) := rfl
    _ = ∫ z, (Set.Ioc u v ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry ψ) z
          ∂((timeMeasureT T).prod μ) :=
        (integral_trim (natFiltration hBmeas).predictable_le_prod hsm).symm
    _ = ∫ z, (Set.Ioc u v ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry ψ) z
          ∂((ItoIntegralL2.timeMeasure.prod μ).restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω))) := by
        rw [show (((timeMeasureT T).prod μ : Measure (ℝ≥0 × Ω))
            = (ItoIntegralL2.timeMeasure.prod μ).restrict
              (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω))) from by
          rw [timeMeasureT, Measure.restrict_prod_eq_prod_univ]]
    _ = ∫ z, (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)).indicator
          ((Set.Ioc u v ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry ψ)) z
          ∂(ItoIntegralL2.timeMeasure.prod μ) :=
        (integral_indicator (MeasurableSet.prod measurableSet_Ioc
          MeasurableSet.univ)).symm
    _ = ∫ z, (Set.Ioc u v ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry ψ) z
          ∂(ItoIntegralL2.timeMeasure.prod μ) := by
        have hsub : (Set.Ioc u v ×ˢ (Set.univ : Set Ω))
            ⊆ (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)) := by
          rintro z hz
          exact ⟨⟨lt_of_le_of_lt (NNReal.coe_nonneg _) hz.1.1, le_trans hz.1.2 hvT⟩, hz.2⟩
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        by_cases hz : z ∈ (Set.Ioc u v ×ˢ (Set.univ : Set Ω))
        · rw [Set.indicator_of_mem (hsub hz), Set.indicator_of_mem hz]
        · rw [Set.indicator_of_notMem hz]
          by_cases hz2 : z ∈ (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω))
          · rw [Set.indicator_of_mem hz2, Set.indicator_of_notMem hz]
          · rw [Set.indicator_of_notMem hz2]
    _ = ∫ z in Set.Ioc u v ×ˢ (Set.univ : Set Ω), Function.uncurry ψ z
          ∂(ItoIntegralL2.timeMeasure.prod μ) := integral_indicator hUVamb
    _ = ∫ z, (Set.Ioc u v ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry ψ) z
          ∂((ItoIntegralL2.timeMeasure.restrict (Set.Ioc u v)).prod μ) := by
        have : SFinite ItoIntegralL2.timeMeasure := inferInstance
        have hmeas : ((ItoIntegralL2.timeMeasure.restrict (Set.Ioc u v)).prod μ)
            = (ItoIntegralL2.timeMeasure.prod μ).restrict
              (Set.Ioc u v ×ˢ (Set.univ : Set Ω)) := by
          rw [Measure.restrict_prod_eq_prod_univ]
        rw [hmeas, integral_indicator hUVamb,
          Measure.restrict_restrict_of_subset
            (Set.Subset.refl (Set.Ioc u v ×ˢ (Set.univ : Set Ω)))]
    _ = ∫ s, (∫ ω, (Set.Ioc u v ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry ψ) (s, ω) ∂μ)
          ∂(ItoIntegralL2.timeMeasure.restrict (Set.Ioc u v)) :=
        integral_prod _ hint'
    _ = ∫ s in Set.Ioc u v, (∫ ω, ψ s ω ∂μ) ∂ItoIntegralL2.timeMeasure := by
        refine setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦ ?_)
        have hslice : ∀ ω' : Ω, (Set.Ioc u v ×ˢ (Set.univ : Set Ω)).indicator
            (Function.uncurry ψ) (s, ω') = ψ s ω' := by
          intro ω'
          rw [Set.indicator_of_mem
            (Set.mem_prod.mpr ⟨hs, Set.mem_univ ω'⟩)]
          rfl
        exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
          change (Set.Ioc u v ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry ψ) (s, ω) = _
          rw [hslice ω])

/-! ### Stage 3 — the bundle, the increment energy, and the step approximants

* `IsAdaptedIntegrand`, `IsAdaptedItoDrift` — the hypothesis bundles of the stack;
* `mul_trueIncr_expect_eq_zero` — `𝔼[h·(M_v − M_u)] = 0` for bounded `𝓕_u`-measurable `h`
  (the martingale property of `M` against `integral_inner_sub_eq_zero` at `F = ℝ`);
* `incrementEnergy` — the unweighted increment isometry `𝔼[(M_v − M_u)²] = ∫_u^v 𝔼[δ_s²] ds`:
  `clm_band_energy` (`ItoIntegralProcessGeneral`, the version-free band energy of the CLM Itô
  integral) transferred to `M` along `hD.ae_eq`, and the band integral turned into the slice
  integral by `bandIntegral_slice`;
* `deltaStepLp`, `deltaStepLp_tendsto` — the left-endpoint step approximants of `δ` on the
  uniform partition and their `L²` convergence. The terminal Itô isometry is an isometry, so
  it transfers the Riemann bridge's `L²` convergence of the Itô sums
  (`itoIntegralCLM_of_bdd_adapted_cont`) to the integrand classes. -/

/-- The `n`-th left-endpoint step approximant of the integrand `δ`, as an element of
the Itô-integrand space (the `simpleAssemblyT` embedding of `stepσ n`). -/
noncomputable def deltaStepLp (hBmeas : ∀ t, Measurable (B t))
    {δ : ℝ≥0 → Ω → ℝ} {Dd : ℝ}
    (hδadap : ∀ t, StronglyMeasurable[natFiltration hBmeas t] (δ t))
    (hδbdd : ∀ t ω, |δ t ω| ≤ Dd) (n : ℕ) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) :=
  simpleAssemblyT (μ := μ) T (natFiltration hBmeas) (stepσ hBmeas hδadap hδbdd T n)

/-- **`L²`-convergence of the step approximants**: `‖δⁿ − δ‖_{L²(trim)} → 0`. The
terminal Itô isometry `itoIntegralCLM_norm` is an isometry, so the norm of the
integrand difference equals the norm of the difference of the Itô sums — the
Riemann bridge's `L²` convergence (`itoIntegralCLM_of_bdd_adapted_cont`), with the
step-integrand sum identified with the Riemann sum by `itoIntegralCLM_stepσ`. -/
theorem deltaStepLp_tendsto (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    {δ : ℝ≥0 → Ω → ℝ} {Dd : ℝ}
    (hδadap : ∀ t, StronglyMeasurable[natFiltration hBmeas t] (δ t))
    (hδcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ δ s ω)
    (hδbdd : ∀ t ω, |δ t ω| ≤ Dd) :
    Tendsto (fun n : ℕ ↦ (deltaStepLp hBmeas hδadap hδbdd n :
        Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))) atTop
      (𝓝 (processToLp T hBmeas hδadap hδcont hδbdd)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hiso : ∀ ψ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)),
      ‖ψ‖ = ‖itoIntegralCLM hB T hBmeas ψ‖ := fun ψ ↦
    (itoIntegralCLM_norm hB T hBmeas ψ).symm
  have hstep : ∀ n : ℕ, itoIntegralCLM hB T hBmeas (deltaStepLp hBmeas hδadap hδbdd n)
      = (memLp_riemannσ hB hBmeas hδadap hδbdd T n).toLp (riemannσ δ T n) :=
    fun n ↦ itoIntegralCLM_stepσ hB hBmeas hδadap hδbdd T n
  have key : ∀ n : ℕ,
      ‖(deltaStepLp hBmeas hδadap hδbdd n
          - processToLp T hBmeas hδadap hδcont hδbdd : Lp ℝ 2
              (trimMeasureT (μ := μ) T (natFiltration hBmeas)))‖
      = ‖((memLp_riemannσ hB hBmeas hδadap hδbdd T n).toLp (riemannσ δ T n)
          - itoIntegralCLM hB T hBmeas (processToLp T hBmeas hδadap hδcont hδbdd) :
            Lp ℝ 2 μ)‖ := by
    intro n
    rw [hiso _]
    congr 1
    rw [map_sub, hstep n]
  have hbridge := itoIntegralCLM_of_bdd_adapted_cont hB hBmeas hδadap hδcont hδbdd T
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hbridge ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hN' := hN n hn
  rw [dist_eq_norm] at hN'
  rw [key n, dist_eq_norm, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  exact hN'

/-- **The integrand of the adapted Itô–drift stack**: a bounded (by `Dd`) `natFiltration`-adapted
path-continuous process `δ`, the data of the σ-realization `processToLp δ` in the Itô-integrand
space. -/
structure IsAdaptedIntegrand {B : ℝ≥0 → Ω → ℝ} (hBmeas : ∀ t, Measurable (B t))
    (δ : ℝ≥0 → Ω → ℝ) (Dd : ℝ) : Prop where
  /-- `δ` is adapted to the natural filtration of `B`. -/
  adapted : ∀ t, StronglyMeasurable[natFiltration hBmeas t] (δ t)
  /-- `δ` has continuous paths. -/
  continuous : ∀ ω, Continuous fun s : ℝ≥0 ↦ δ s ω
  /-- `δ` is bounded by `Dd`. -/
  bdd : ∀ t ω, |δ t ω| ≤ Dd

/-- **The setting of the adapted Itô–drift stack.** For a pre-Brownian motion `B` with measurable
sections, a bounded `natFiltration`-adapted path-continuous integrand `δ` (`IsAdaptedIntegrand`,
bound `Dd`), and a process `M` that is `natFiltration`-adapted and, at every time, a.e. equal to
the Itô integral process `(δ●B)_t` of `itoProcessCLM` at horizon `T` (the σ-realization
`processToLp δ`): `M` is a hypothesized version of `∫ δ dB`. The drift stack (`incrementEnergy`
through `itoDrift_expectation_identity_adapted`, the Gyöngy and Dupire consumers) is conditional
on this bundle for `δ` and `M`. -/
structure IsAdaptedItoDrift {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (T : ℝ≥0) (δ : ℝ≥0 → Ω → ℝ) (Dd : ℝ)
    (M : ℝ≥0 → Ω → ℝ) : Prop extends IsAdaptedIntegrand hBmeas δ Dd where
  /-- `M` is adapted to the natural filtration of `B`. -/
  adaptedM : ∀ t, StronglyMeasurable[natFiltration hBmeas t] (M t)
  /-- `M t` is a.e. the CLM Itô integral process of `δ` at time `t`, horizon `T`. -/
  ae_eq : ∀ t, M t =ᵐ[μ] (itoProcessCLM hB T t hBmeas
    (processToLp T hBmeas adapted continuous bdd) : Ω → ℝ)

section Integrand

variable {hB : IsPreBrownianReal B μ} {hBmeas : ∀ t, Measurable (B t)}
  {δ : ℝ≥0 → Ω → ℝ} {Dd : ℝ} {M : ℝ≥0 → Ω → ℝ} (hD : IsAdaptedItoDrift hB hBmeas T δ Dd M)

/-- The σ-realization `processToLp δ` of the integrand of `hD`, as an element of the
Itô-integrand space: the `φ` whose Itô integral process `M` is a version of. -/
noncomputable abbrev IsAdaptedItoDrift.integrand : Lp ℝ 2
    (trimMeasureT (μ := μ) T (natFiltration hBmeas)) :=
  processToLp T hBmeas hD.adapted hD.continuous hD.bdd

/-- The integrand of `hD` is a.e. the process `δ` itself. -/
theorem IsAdaptedItoDrift.integrand_coeFn :
    ⇑hD.integrand =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry δ :=
  processToLp_coeFn T hBmeas hD.adapted hD.continuous hD.bdd

end Integrand

section AdaptedData

variable (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  {δ : ℝ≥0 → Ω → ℝ} {Dd : ℝ} {M : ℝ≥0 → Ω → ℝ} (hD : IsAdaptedItoDrift hB hBmeas T δ Dd M)

include hD

/-- The Itô-integral process `M` is square-integrable at every time (its values are
a.e.-equal to `L²` CLM values). -/
theorem memLp_M (t : ℝ≥0) : MemLp (M t) 2 μ :=
  (Lp.memLp (itoProcessCLM hB T t hBmeas hD.integrand)).ae_eq (hD.ae_eq t).symm

/-- The hypothesized Itô-integral process `M` is a martingale for the natural filtration of `B`:
the martingale property of `itoProcessCLM` (`itoIntegralProcessGen_isMartingale`) transferred
along the a.e. identification `hD.ae_eq`. -/
theorem martingale_M : Martingale M (natFiltration hBmeas) μ :=
  ⟨hD.adaptedM, fun u v huv ↦ condExp_congr_ae (hD.ae_eq v) |>.trans
    ((itoIntegralProcessGen_isMartingale hB T hBmeas _ huv).trans (hD.ae_eq u).symm)⟩

/-- **The martingale-kill lemma** (the exact first-order cross-term zero of the adapted
assembly): for `h` bounded and `𝓕_u`-measurable, `u ≤ v`,

  `𝔼[h·(M_v − M_u)] = 0`.

This is `integral_inner_sub_eq_zero` (a bounded predictable weight against a martingale
increment) at `F = ℝ`, for the martingale `martingale_M`. -/
theorem mul_trueIncr_expect_eq_zero {u v : ℝ≥0} (huv : u ≤ v)
    {h : Ω → ℝ} {Ch : ℝ}
    (hmadap : StronglyMeasurable[natFiltration hBmeas u] h)
    (hbdd : ∀ ω, |h ω| ≤ Ch) :
    ∫ ω, h ω * (M v ω - M u ω) ∂μ = 0 := by
  simpa only [Real.inner_apply] using
    integral_inner_sub_eq_zero (martingale_M hB hBmeas hD) huv hmadap
      (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).le.trans (hbdd ω))

/-- **The increment-energy law** (the unweighted half of stage 3): for `u ≤ v ≤ T`,

  `𝔼[(M_v − M_u)²] = ∫_u^v 𝔼[δ_s²] ds`,

the energy of the Itô-integral increment over a time band is the predictable energy
of the band. Route: `M` agrees a.e. with the CLM process (`hD.ae_eq`), whose increment energy is the
band energy of the integrand (`clm_band_energy`), and the band-to-slice conversion of stage 2
(`bandIntegral_slice` at `δ²`) turns that into the slice integral. -/
theorem incrementEnergy {u v : ℝ≥0} (huv : u ≤ v) (hvT : v ≤ T) :
    ∫ ω, (M v ω - M u ω) ^ 2 ∂μ
      = ∫ s in Set.Ioc u v, (∫ ω, δ s ω * δ s ω ∂μ) ∂ItoIntegralL2.timeMeasure := by
  calc ∫ ω, (M v ω - M u ω) ^ 2 ∂μ
      = ∫ ω, ((itoProcessCLM hB T v hBmeas hD.integrand : Ω → ℝ) ω
          - (itoProcessCLM hB T u hBmeas hD.integrand : Ω → ℝ) ω) ^ 2 ∂μ :=
        integral_congr_ae (((hD.ae_eq v).sub (hD.ae_eq u)).fun_comp (· ^ 2))
    _ = ∫ z in Set.Ioc u v ×ˢ (Set.univ : Set Ω), (hD.integrand z) ^ 2
          ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas)) := clm_band_energy hB hBmeas _ huv hvT
    _ = ∫ z in Set.Ioc u v ×ˢ (Set.univ : Set Ω), Function.uncurry (fun s ω ↦ δ s ω * δ s ω) z
          ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas)) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae hD.integrand_coeFn] with z hz
        rw [hz, sq]
        rfl
    _ = ∫ s in Set.Ioc u v, (∫ ω, δ s ω * δ s ω ∂μ) ∂ItoIntegralL2.timeMeasure :=
        bandIntegral_slice hBmeas (fun t ω ↦ δ t ω * δ t ω)
          (fun t ↦ (hD.adapted t).mul (hD.adapted t))
          (fun ω ↦ (hD.continuous ω).mul (hD.continuous ω))
          (fun s ω ↦ by
            rw [abs_mul]
            exact mul_self_le_mul_self (abs_nonneg _) (hD.bdd s ω))
          u v hvT

end AdaptedData

end MathFinLib.ItoDriftConditional
