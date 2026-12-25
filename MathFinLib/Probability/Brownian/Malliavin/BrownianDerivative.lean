/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.JointVersion
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonLift
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralProcessLocalMartingaleGeneral
public import MathFinLib.Probability.Brownian.VectorMartingaleRepresentation
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralIto
public import MathFinLib.Probability.Gaussian.MalliavinDerivative

/-!
# The Malliavin derivative on Brownian paths

Let `Bʲ`, `j ∈ J`, be finitely many Brownian motions on a filtration `ℱ`, independent of each other
and with increments after `s` independent of `ℱ s`. The integral `f ↦ ∑ⱼ ∫₀ᵀ fʲ(t) dBʲ_t` of
deterministic functions is an isonormal process on `L²((0, T]; ℝᴶ)`, so a square-integrable
functional `F` of the paths in `𝔻^{1,2}` has a Malliavin derivative with values in
`L²((0, T]; ℝᴶ)`. It has a jointly measurable version, the process `(t, ω) ↦ Dʲ_t F(ω)`.

This file proves the duality of the derivative and the Itô integral,
`E[F ∑ⱼ ∫₀ᵀ φʲ_t dBʲ_t] = ∑ⱼ E[∫₀ᵀ Dʲ_t F φʲ_t dt]` for all predictable square-integrable `φʲ`.
This is the identity that defines the adjoint of the derivative on such integrands. The adjoint
itself, and integrands that are not predictable, are not treated.

Both sides are continuous and linear in the integrand, so it is enough to prove the formula for
`φ = 1_A 1_{(a, b]}` with `A` in `ℱ a`. If `A` depends on the paths up to time `a`, this is the
integration by parts `HasMalliavinDeriv.setIntegral_inner_eq`, because the indicators of `(0, s]`,
`s ≤ a`, are orthogonal to the one of `(a, b]`. For a general `A` in `ℱ a` one uses that the larger
filtration does not help to predict a functional of the paths (`IsBrownianFamily.condExp_eq`).

The horizon `T` is fixed and finite. The derivatives for two horizons are not compared here.

## Main definitions

* `wienerIsometry`: the Wiener integral of a family of independent Brownian motions, the
  `vectorItoIsometry` of deterministic integrands.
* `HasMalliavinDerivProcess`: `F` lies in `𝔻^{1,2}` and its derivative is the process `D`.

## Main results

* `isIsonormal_wienerIsometry`: the Wiener integral is an isonormal process.
* `wienerIsometry_eq_sum_wienerIntegralLp`: it is the sum of the integrals `wienerIntegralLp`.
* `topologicalClosure_domain_malliavinDeriv_wienerIsometry`: `𝔻^{1,2}` is dense in the
  square-integrable functionals of the paths up to time `T`.
* `HasMalliavinDeriv.exists_process`: every element of `𝔻^{1,2}` has a derivative process.
* `HasMalliavinDerivProcess.comp_lipschitz`, `HasMalliavinDerivProcess.posPart_sub`: the chain rule
  for Lipschitz functions of one variable, and the payoff of a call.
* `HasMalliavinDerivProcess.eval`, `HasMalliavinDerivProcess.exp_wienerIsometry`: the derivatives of
  the Brownian motion and of a geometric Brownian motion.
* `HasMalliavinDerivProcess.integral_mul_vectorItoIsometry`: the duality of the derivative and the
  Itô integral.

## References

* [D. Nualart, *The Malliavin Calculus and Related Topics*][Nualart2006], ch. 1
* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

Malliavin derivative, Brownian motion, Wiener integral, Itô integral, duality, integration by parts,
MSC 60H07, MSC 60H05
-/

@[expose] public section
noncomputable section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter
open FilteredIto.CommonNoise FilteredIto.CommonPredictable
open FilteredIto.CommonIntegral (itoIntegralCLMT itoIntegralCLMT_norm
  itoIntegralCLMT_simpleAssembly)
open ItoIntegralL2 (natFiltration)
open WienerIntegralIto (timeEmbed coeFn_timeEmbed)
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### Deterministic integrands -/

/-- A square-integrable function on `(0, T]` is zero if its integrals over all `(0, t]` are zero. -/
theorem eq_zero_of_forall_setIntegral_Ioc_eq_zero {T : ℝ≥0} (g : Lp ℝ 2 (timeMeasureT T))
    (h : ∀ t ≤ T, ∫ s in Set.Ioc 0 t, g s ∂timeMeasureT T = 0) : g = 0 := by
  have hgi : Integrable g (timeMeasureT T) := (Lp.memLp g).integrable one_le_two
  have hsupp : ∀ᵐ s ∂timeMeasureT T, s ∈ Set.Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine ae_eq_zero_of_forall_setIntegral_Iic_eq_zero hgi fun t ↦ ?_
  rw [← h (min t T) (min_le_right _ _)]
  refine setIntegral_congr_set (eventuallyEqSet_iff.2 (hsupp.mono fun s hs ↦ ?_))
  simp only [Set.mem_Iic, Set.mem_Ioc, le_min_iff]
  exact ⟨fun h ↦ ⟨hs.1, h, hs.2⟩, fun h ↦ h.2.1⟩

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

/-- The indicator of `(a, b]` as a deterministic integrand. -/
def timeIndicator (T a b : ℝ≥0) : Lp ℝ 2 (timeMeasureT T) :=
  indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b)) (measure_ne_top _ _) 1

theorem timeEmbed_timeIndicator {a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) :
    timeEmbed (μ := μ) T ℱ (timeIndicator T a b)
      = simpleAssemblyT T ℱ (iocSPT ℱ hab hbT (F := Set.univ) MeasurableSet.univ) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  refine Lp.ext ?_
  have hfst := WienerIntegralIto.measurePreserving_fst_trimMeasure (μ := μ) T ℱ
  filter_upwards [coeFn_timeEmbed (μ := μ) (𝓕 := ℱ) (timeIndicator T a b),
    hfst.quasiMeasurePreserving.ae_eq_comp
      (indicatorConstLp_coeFn (p := 2) (c := (1 : ℝ)) (hs := measurableSet_Ioc (a := a) (b := b))
        (hμs := measure_ne_top (timeMeasureT T) _)),
    ae_simpleAssemblyT_iocSPT (μ := μ) ℱ hab hbT (F := Set.univ) MeasurableSet.univ]
    with z h1 h2 h3
  rw [h1, h3]
  refine h2.trans ?_
  by_cases hz : z.1 ∈ Set.Ioc a b
  · rw [Function.comp_apply, Set.indicator_of_mem hz,
      Set.indicator_of_mem (show z ∈ Set.Ioc a b ×ˢ Set.univ from ⟨hz, Set.mem_univ _⟩)]
  · rw [Function.comp_apply, Set.indicator_of_notMem hz,
      Set.indicator_of_notMem (show z ∉ Set.Ioc a b ×ˢ Set.univ from fun h ↦ hz h.1)]

/-! ### The Wiener integral of a Brownian family -/

variable [Fintype J]

/-- A function of time with values in `ℝᴶ` as a family of predictable integrands: `timeEmbed` in
every coordinate. -/
def timeEmbedPi (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) :
    PiLp 2 (fun _ : J ↦ Lp ℝ 2 (timeMeasureT T)) →ₗᵢ[ℝ]
      PiLp 2 fun _ : J ↦ Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) where
  toFun f := WithLp.toLp 2 fun j ↦ timeEmbed T ℱ (f j)
  map_add' f g := by ext1 j; simp
  map_smul' c f := by ext1 j; simp
  norm_map' f := by
    change ‖WithLp.toLp 2 fun j ↦ timeEmbed (μ := μ) T ℱ (f j)‖ = ‖f‖
    simp only [PiLp.norm_eq_of_L2, LinearIsometry.norm_map]

/-- **The Wiener integral** `f ↦ ∑ⱼ ∫₀ᵀ fⱼ(t) dBʲ_t` of a family of independent Brownian motions,
an isometry of `L²((0, T]; ℝᴶ)` into `L²(μ)`: the vector Itô integral of deterministic integrands.
It is the sum of the integrals `wienerIntegralLp` (`wienerIsometry_eq_sum_wienerIntegralLp`). -/
def wienerIsometry (h : IsBrownianFamily B ℱ μ) (T : ℝ≥0) :
    PiLp 2 (fun _ : J ↦ Lp ℝ 2 (timeMeasureT T)) →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  (vectorItoIsometry h T).comp (timeEmbedPi T ℱ)

theorem wienerIsometry_apply (h : IsBrownianFamily B ℱ μ)
    (f : PiLp 2 fun _ : J ↦ Lp ℝ 2 (timeMeasureT T)) :
    wienerIsometry h T f = ∑ j, itoIntegralCLMT (h.filtered j) T (timeEmbed T ℱ (f j)) := rfl

/-- The integral of the indicator of `(a, b]` against `Bʲ` is the increment `Bʲ_b - Bʲ_a`. -/
theorem wienerIsometry_single_timeIndicator [DecidableEq J] (h : IsBrownianFamily B ℱ μ) (j : J)
    {a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) :
    wienerIsometry h T (PiLp.single 2 j (timeIndicator T a b))
      =ᵐ[μ] fun ω ↦ B j b ω - B j a ω := by
  have h1 : wienerIsometry h T (PiLp.single 2 j (timeIndicator T a b))
      = itoIntegralCLMT (h.filtered j) T (timeEmbed T ℱ (timeIndicator T a b)) := by
    rw [wienerIsometry_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · simp
  rw [h1, timeEmbed_timeIndicator hab hbT, itoIntegralCLMT_simpleAssembly]
  refine (MemLp.coeFn_toLp _).trans (.of_eq ?_)
  rw [FilteredIto.CommonL2.itoSimple_iocSPT, Set.indicator_univ]

/-- The value `Bʲ_t` is the Wiener integral of the indicator of `(0, t]`. -/
theorem wienerIsometry_single_timeIndicator_zero [DecidableEq J] (h : IsBrownianFamily B ℱ μ)
    (j : J) {t : ℝ≥0} (ht : t ≤ T) :
    wienerIsometry h T (PiLp.single 2 j (timeIndicator T 0 t)) =ᵐ[μ] B j t := by
  filter_upwards [wienerIsometry_single_timeIndicator h j (zero_le (a := t)) ht,
    (h.law j).eval_zero_ae_eq_zero] with ω h1 h2
  rw [h1, h2, sub_zero]

/-- The Wiener integral of a family of independent Brownian motions is an isonormal process. -/
theorem isIsonormal_wienerIsometry (h : IsBrownianFamily B ℱ μ) (T : ℝ≥0) :
    IsIsonormal (wienerIsometry h T) := by
  classical
  refine IsIsonormal.of_isGaussianProcess (S := J × Set.Iic T) (X := fun p ↦ B p.1 p.2)
    (k := fun p ↦ PiLp.single 2 p.1 (timeIndicator T 0 p.2))
    (h.isGaussianProcess.comp_right fun p : J × Set.Iic T ↦ (p.1, (p.2 : ℝ≥0)))
    (fun p ↦ (h.law p.1).integral_eval _) ?_ fun p ↦ ?_
  · refine Submodule.dense_iff_topologicalClosure_eq_top.2
      (Submodule.topologicalClosure_eq_top_iff.2 ((Submodule.eq_bot_iff _).2 fun f hf ↦ ?_))
    ext1 j
    refine eq_zero_of_forall_setIntegral_Ioc_eq_zero (f j) fun t ht ↦ ?_
    have h1 := hf _ (Submodule.subset_span ⟨(j, ⟨t, ht⟩), rfl⟩)
    rw [PiLp.inner_apply, Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)] at h1
    rw [← h1]
    simp [timeIndicator, L2.inner_indicatorConstLp_one]
  · exact wienerIsometry_single_timeIndicator_zero h p.1 p.2.2

omit [Fintype J] in
/-- The embedding of the functions of time does not depend on the filtration. -/
theorem lpLift_timeEmbed {ℱ' : Filtration ℝ≥0 mΩ} (hle : ∀ t, ℱ' t ≤ ℱ t)
    (g : Lp ℝ 2 (timeMeasureT T)) :
    FilteredIto.CommonLift.lpLift hle T (timeEmbed (μ := μ) T ℱ' g) = timeEmbed T ℱ g := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ'.predictable
  refine Lp.ext (EventuallyEq.trans ?_ (coeFn_timeEmbed g).symm)
  refine (FilteredIto.CommonLift.coeFn_lpLift hle T _).trans ?_
  exact FilteredIto.CommonLift.ae_lift hle T (Lp.stronglyMeasurable _)
    ((Lp.stronglyMeasurable g).comp_measurable
      (WienerIntegralIto.measurable_fst_predictable _)) (coeFn_timeEmbed g)

/-- The coercion `ℝ≥0 → ℝ` has the inverse `Real.toNNReal` on the interval `(0, T]`. -/
theorem measurePreserving_toNNReal_timeMeasureT (T : ℝ≥0) :
    MeasurePreserving Real.toNNReal (volume.restrict (Set.Ioc (0 : ℝ) T)) (timeMeasureT T) := by
  refine ⟨measurable_real_toNNReal, ?_⟩
  rw [← (WienerIntegralIto.measurePreserving_coe_timeMeasureHorizon T).map_eq,
    Measure.map_map measurable_real_toNNReal measurable_coe_nnreal_real]
  simp [Function.comp_def]

/-- **`wienerIsometry` is the sum of the Wiener integrals** `∫₀ᵀ fⱼ(t) dBʲ_t` of `wienerIntegralLp`,
which takes its integrand as a function on `(0, T] ⊆ ℝ`. -/
theorem wienerIsometry_eq_sum_wienerIntegralLp (h : IsBrownianFamily B ℱ μ)
    (f : PiLp 2 fun _ : J ↦ Lp ℝ 2 (timeMeasureT T)) :
    wienerIsometry h T f = ∑ j, WienerIntegralL2.wienerIntegralLp (B j) (h.law j) T
      (Lp.compMeasurePreserving Real.toNNReal (measurePreserving_toNNReal_timeMeasureT T)
        (f j)) := by
  rw [wienerIsometry_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hBm := (h.filtered j).measurable_eval
  have hcoe := WienerIntegralIto.measurePreserving_coe_timeMeasureHorizon T
  have h1 : Lp.compMeasurePreserving ((↑) : ℝ≥0 → ℝ) hcoe (Lp.compMeasurePreserving Real.toNNReal
      (measurePreserving_toNNReal_timeMeasureT T) (f j)) = f j := by
    refine Lp.ext ((Lp.coeFn_compMeasurePreserving _ hcoe).trans
      ((hcoe.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving _ _)).trans
        (.of_eq ?_)))
    ext t
    simp
  rw [WienerIntegralIto.wienerIntegralLp_eq_itoIntegralCLM (h.law j) T hBm,
    ContinuousLinearMap.comp_apply]
  change _ = itoIntegralCLMT ((h.law j).isFilteredPreBrownian hBm) T (timeEmbed T
    (natFiltration hBm) (Lp.compMeasurePreserving ((↑) : ℝ≥0 → ℝ) hcoe _))
  rw [h1, ← lpLift_timeEmbed (FilteredIto.CommonLift.natural_le (h.filtered j))]
  exact FilteredIto.CommonLift.integral_commutes _ ((h.law j).isFilteredPreBrownian hBm)
    (h.filtered j) T _

/-- The Wiener integral is measurable for the filtration of the paths. -/
theorem aestronglyMeasurable_wienerIsometry (h : IsBrownianFamily B ℱ μ)
    (hBmeas : ∀ j t, Measurable (B j t)) (f : PiLp 2 fun _ : J ↦ Lp ℝ 2 (timeMeasureT T)) :
    AEStronglyMeasurable[jointNatFiltration hBmeas T] (wienerIsometry h T f) μ := by
  have h' := h.jointNatFiltration hBmeas
  have h1 : wienerIsometry h T f = wienerIsometry h' T f := by
    rw [wienerIsometry_apply, wienerIsometry_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← lpLift_timeEmbed (h.jointNatFiltration_le hBmeas),
      FilteredIto.CommonLift.integral_commutes _ (h'.filtered j) (h.filtered j)]
  rw [h1]
  exact mem_lpMeas_iff_aestronglyMeasurable.1 (vectorItoIsometry_mem_lpMeas h' T _)

/-- **`𝔻^{1,2}` is dense in the square-integrable functionals of the paths**: the closure of the
domain of the Malliavin derivative is the space of the variables in `L²(μ)` that are measurable for
`σ(Bʲ_t : j ∈ J, t ≤ T)` up to null sets. -/
theorem topologicalClosure_domain_malliavinDeriv_wienerIsometry (h : IsBrownianFamily B ℱ μ)
    (hBmeas : ∀ j t, Measurable (B j t)) (T : ℝ≥0) :
    (malliavinDeriv (wienerIsometry h T)).domain.topologicalClosure
      = lpMeas ℝ ℝ (jointNatFiltration hBmeas T) 2 μ := by
  classical
  have hW := isIsonormal_wienerIsometry h T
  have hle := (jointNatFiltration hBmeas).le T
  refine le_antisymm (Submodule.topologicalClosure_minimal _ (fun F hF ↦ ?_)
    (isClosed_aestronglyMeasurable hle)) fun F hF ↦ ?_
  · obtain ⟨G, hG⟩ := mem_domain_malliavinDeriv_iff.1 hF
    exact mem_lpMeas_iff_aestronglyMeasurable.2 (hG.aestronglyMeasurable_of_forall hW hle
      (aestronglyMeasurable_wienerIsometry h hBmeas)).1
  · -- up to null sets the σ-algebra of the paths lies in the one of the Wiener integral
    rw [topologicalClosure_domain_malliavinDeriv hW, mem_lpMeas_iff_aestronglyMeasurable]
    have hσ := isonormalSigma_le (wienerIsometry h T)
    have h1 : jointNatFiltration hBmeas T
        ≤ isonormalSigma (wienerIsometry h T) ⊔ ItoLocalMartingale.nullsAlg mΩ μ := by
      rw [jointNatFiltration_apply]
      refine iSup_le fun j ↦ iSup₂_le fun t ht ↦ ?_
      rintro _ ⟨A, hA, rfl⟩
      refine measurableSet_sup_nullsAlg_of_ae_eq hσ (hBmeas j t hA)
        (measurable_isonormalSigma _ (PiLp.single 2 j (timeIndicator T 0 t)) hA) ?_
      refine eventuallyEqSet_iff.2 ?_
      filter_upwards [wienerIsometry_single_timeIndicator_zero h j ht] with ω hω
      rw [Set.mem_preimage, Set.mem_preimage, hω]
    have hFi : Integrable F μ := (Lp.memLp F).integrable one_le_two
    refine stronglyMeasurable_condExp.aestronglyMeasurable.congr
      ((ItoLocalMartingale.condExp_sup_nulls hσ hFi).symm.trans
        (condExp_of_aestronglyMeasurable' (sup_le hσ ItoLocalMartingale.nullsAlg_le)
          ((mem_lpMeas_iff_aestronglyMeasurable.1 hF).mono h1) hFi))

/-! ### The derivative as a process -/

/-- `HasMalliavinDerivProcess h T F D`: the variable `F` lies in `𝔻^{1,2}` for the Brownian motions
`Bʲ` on `(0, T]`, and its derivative is the process `(t, ω) ↦ Dʲ(t, ω) = Dʲ_t F(ω)`, jointly
measurable and square-integrable. -/
structure HasMalliavinDerivProcess (h : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (F : Ω → ℝ)
    (D : J → ℝ≥0 × Ω → ℝ) : Prop where
  memLp (j : J) : MemLp (D j) 2 ((timeMeasureT T).prod μ)
  exists_hasMalliavinDeriv : ∃ G, HasMalliavinDeriv (wienerIsometry h T) F G ∧
    ∀ᵐ ω ∂μ, ∀ j, G ω j =ᵐ[timeMeasureT T] fun t ↦ D j (t, ω)

/-- A jointly measurable version of the derivative is square-integrable, so it is the derivative
process. -/
theorem HasMalliavinDeriv.hasMalliavinDerivProcess {h : IsBrownianFamily B ℱ μ} {F : Ω → ℝ}
    {G : Ω → PiLp 2 fun _ : J ↦ Lp ℝ 2 (timeMeasureT T)}
    (hG : HasMalliavinDeriv (wienerIsometry h T) F G) {D : J → ℝ≥0 × Ω → ℝ}
    (hDm : ∀ j, AEStronglyMeasurable (D j) ((timeMeasureT T).prod μ))
    (hD : ∀ᵐ ω ∂μ, ∀ j, G ω j =ᵐ[timeMeasureT T] fun t ↦ D j (t, ω)) :
    HasMalliavinDerivProcess h T F D := by
  refine ⟨fun j ↦ ?_, G, hG, hD⟩
  have hGj : MemLp (fun ω ↦ G ω j) 2 μ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : J ↦ Lp ℝ 2 (timeMeasureT T)) j).comp_memLp' hG.memLp_deriv
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine (ENNReal.rpow_lt_top_iff_of_pos h2).1 ?_
  rw [eLpNorm_prod_rpow two_ne_zero ENNReal.ofNat_ne_top (hDm j)]
  refine lt_of_eq_of_lt ?_ ((ENNReal.rpow_lt_top_iff_of_pos h2).2 hGj)
  rw [eLpNorm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hGj.aestronglyMeasurable]
  refine lintegral_congr_ae (hD.mono fun ω hω ↦ ?_)
  dsimp only
  rw [Lp.eNorm_def, eLpNorm_congr_ae (hω j)]

/-- Every element of `𝔻^{1,2}` has a derivative process: the derivative, a random element of
`L²((0, T]; ℝᴶ)`, has a jointly measurable version. -/
theorem HasMalliavinDeriv.exists_process {h : IsBrownianFamily B ℱ μ} {F : Ω → ℝ}
    {G : Ω → PiLp 2 fun _ : J ↦ Lp ℝ 2 (timeMeasureT T)}
    (hG : HasMalliavinDeriv (wienerIsometry h T) F G) :
    ∃ D : J → ℝ≥0 × Ω → ℝ, HasMalliavinDerivProcess h T F D ∧
      ∀ᵐ ω ∂μ, ∀ j, G ω j =ᵐ[timeMeasureT T] fun t ↦ D j (t, ω) := by
  have hGj (j : J) : MemLp (fun ω ↦ G ω j) 2 μ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : J ↦ Lp ℝ 2 (timeMeasureT T)) j).comp_memLp' hG.memLp_deriv
  choose U hU using fun j ↦ Lp.exists_prod_sections ENNReal.ofNat_ne_top ((hGj j).toLp _)
  have h1 : ∀ᵐ ω ∂μ, ∀ j, G ω j =ᵐ[timeMeasureT T] fun t ↦ U j (t, ω) := by
    refine ae_all_iff.2 fun j ↦ ?_
    filter_upwards [hU j, (hGj j).coeFn_toLp] with ω e1 e2
    rwa [e2] at e1
  exact ⟨fun j ↦ U j, ⟨fun j ↦ Lp.memLp (U j), G, hG, h1⟩, h1⟩

namespace HasMalliavinDerivProcess

variable {h : IsBrownianFamily B ℱ μ} {F F' : Ω → ℝ} {D D' : J → ℝ≥0 × Ω → ℝ}

theorem memLp_fst (hD : HasMalliavinDerivProcess h T F D) : MemLp F 2 μ :=
  let ⟨_, hG, _⟩ := hD.exists_hasMalliavinDeriv
  hG.memLp

/-- The derivative process is unique almost everywhere. -/
theorem unique (hD : HasMalliavinDerivProcess h T F D) (hD' : HasMalliavinDerivProcess h T F D')
    (j : J) : D j =ᵐ[(timeMeasureT T).prod μ] D' j := by
  obtain ⟨G, hG, h1⟩ := hD.exists_hasMalliavinDeriv
  obtain ⟨G', hG', h1'⟩ := hD'.exists_hasMalliavinDeriv
  have hm := ((hD.memLp j).sub (hD'.memLp j)).aestronglyMeasurable
  have h2 : eLpNorm (D j - D' j) 2 ((timeMeasureT T).prod μ) = 0 := by
    refine (ENNReal.rpow_eq_zero_iff_of_pos (y := (2 : ℝ≥0∞).toReal) (by norm_num)).1 ?_
    rw [eLpNorm_prod_rpow two_ne_zero ENNReal.ofNat_ne_top hm]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h1, h1', hG.unique hG'] with ω e1 e2 e3
    have h3 : (fun t ↦ (D j - D' j) (t, ω)) =ᵐ[timeMeasureT T] 0 := by
      filter_upwards [e1 j, e2 j] with t f1 f2
      rw [Pi.sub_apply, ← f1, ← f2, e3, sub_self, Pi.zero_apply]
    rw [eLpNorm_congr_ae h3, eLpNorm_zero]
    simp
  exact ((eLpNorm_eq_zero_iff two_ne_zero).1 h2).mono fun z hz ↦ sub_eq_zero.1 hz

/-- If `D F' = c DF` for a random factor `c`, then `D_t F' = c D_t F`. -/
theorem of_smul (hD : HasMalliavinDerivProcess h T F D) {c : Ω → ℝ} (hc : AEStronglyMeasurable c μ)
    (hF : ∀ G, HasMalliavinDeriv (wienerIsometry h T) F G →
      HasMalliavinDeriv (wienerIsometry h T) F' fun ω ↦ c ω • G ω) :
    HasMalliavinDerivProcess h T F' fun j z ↦ c z.2 * D j z := by
  obtain ⟨G, hG, h1⟩ := hD.exists_hasMalliavinDeriv
  refine (hF G hG).hasMalliavinDerivProcess (fun j ↦ hc.comp_snd.mul
    (hD.memLp j).aestronglyMeasurable) (h1.mono fun ω hω j ↦ ?_)
  filter_upwards [hω j, Lp.coeFn_smul (c ω) (G ω j)] with t e1 e2
  rw [PiLp.smul_apply, e2, Pi.smul_apply, e1, smul_eq_mul]

/-- **Chain rule for Lipschitz functions of one variable**: `D_t φ(F) = φ'(F) D_t F`. -/
theorem comp_lipschitz (hD : HasMalliavinDerivProcess h T F D) {φ : ℝ → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) :
    HasMalliavinDerivProcess h T (fun ω ↦ φ (F ω)) fun j z ↦ deriv φ (F z.2) * D j z :=
  hD.of_smul ((measurable_deriv φ).comp_aemeasurable
    hD.memLp_fst.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      fun _ hG ↦ hG.comp_lipschitz (isIsonormal_wienerIsometry h T) hφ

/-- **The payoff of a call**: `D_t (F - a)⁺ = 1_{F > a} D_t F`. -/
theorem posPart_sub (hD : HasMalliavinDerivProcess h T F D) (a : ℝ) :
    HasMalliavinDerivProcess h T (fun ω ↦ max (F ω - a) 0)
      fun j z ↦ (if a < F z.2 then 1 else 0) * D j z := by
  refine hD.of_smul (c := fun ω ↦ if a < F ω then 1 else 0) ?_ fun G hG ↦
    (hG.posPart_sub (isIsonormal_wienerIsometry h T) a).congr .rfl (.of_eq (funext fun ω ↦ ?_))
  · exact (Measurable.ite measurableSet_Ioi measurable_const measurable_const).comp_aemeasurable
      hD.memLp_fst.aestronglyMeasurable.aemeasurable |>.aestronglyMeasurable
  · by_cases hω : a < F ω <;> simp [hω]

/-- The Wiener integral of `f` has the derivative `f`, for every outcome. -/
theorem of_wienerIsometry (h : IsBrownianFamily B ℱ μ)
    (f : PiLp 2 fun _ : J ↦ Lp ℝ 2 (timeMeasureT T)) :
    HasMalliavinDerivProcess h T (wienerIsometry h T f) fun j z ↦ f j z.1 :=
  (hasMalliavinDeriv_apply (isIsonormal_wienerIsometry h T) f).hasMalliavinDerivProcess
    (fun j ↦ (Lp.aestronglyMeasurable (f j)).comp_fst) (ae_of_all _ fun _ _ ↦ .rfl)

/-- The exponential of a Wiener integral: `D_t exp(∫ f dB) = exp(∫ f dB) f(t)`. -/
theorem exp_wienerIsometry (h : IsBrownianFamily B ℱ μ)
    (f : PiLp 2 fun _ : J ↦ Lp ℝ 2 (timeMeasureT T)) :
    HasMalliavinDerivProcess h T (fun ω ↦ Real.exp (wienerIsometry h T f ω))
      fun j z ↦ Real.exp (wienerIsometry h T f z.2) * f j z.1 := by
  refine (of_wienerIsometry h f).of_smul (c := fun ω ↦ Real.exp (wienerIsometry h T f ω))
    (Real.continuous_exp.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) fun G hG ↦ ?_
  have hW := isIsonormal_wienerIsometry h T
  refine (hasMalliavinDeriv_exp hW f).congr .rfl ?_
  filter_upwards [hG.unique (hasMalliavinDeriv_apply hW f)] with ω hω
  rw [hω]

/-- The Brownian motion itself: `Dʲ_s Bⁱ_t = 1` for `j = i` and `s ≤ t`, and `0` otherwise. -/
theorem eval [DecidableEq J] (h : IsBrownianFamily B ℱ μ) (i : J) {t : ℝ≥0} (ht : t ≤ T) :
    HasMalliavinDerivProcess h T (B i t) fun j z ↦ if j = i ∧ z.1 ≤ t then 1 else 0 := by
  have hW := isIsonormal_wienerIsometry h T
  have h1 := wienerIsometry_single_timeIndicator_zero h i ht
  refine ((hasMalliavinDeriv_apply hW _).congr h1 .rfl).hasMalliavinDerivProcess (fun j ↦ ?_)
    (ae_of_all _ fun ω j ↦ ?_)
  · refine (Measurable.ite ?_ measurable_const measurable_const).aestronglyMeasurable
    exact (MeasurableSet.const _).inter (measurable_fst measurableSet_Iic)
  · rcases eq_or_ne j i with rfl | hj
    · have h2 : timeIndicator T 0 t =ᵐ[timeMeasureT T] (Set.Ioc 0 t).indicator fun _ ↦ 1 :=
        indicatorConstLp_coeFn
      filter_upwards [h2, ae_restrict_mem measurableSet_Ioc] with s h3 h4
      have h5 : (s ∈ Set.Ioc 0 t) = (s ≤ t) := propext ⟨fun h ↦ h.2, fun h ↦ ⟨h4.1, h⟩⟩
      simp only [PiLp.single_apply, ite_true, h3, true_and, Set.indicator, h5]
    · filter_upwards [Lp.coeFn_zero ℝ 2 (timeMeasureT T)] with s h3
      simp only [PiLp.single_apply, hj, ite_false, h3, false_and, Pi.zero_apply]

/-- The pairing of the derivative with the indicator of `(a, b]` in the direction `j` is the
integral of the derivative process over `(a, b]`. -/
theorem _root_.MathFinLib.inner_single_timeIndicator [DecidableEq J]
    (g : PiLp 2 fun _ : J ↦ Lp ℝ 2 (timeMeasureT T)) (j : J) (a b : ℝ≥0) :
    ⟪g, PiLp.single 2 j (timeIndicator T a b)⟫_ℝ = ∫ t in Set.Ioc a b, g j t ∂timeMeasureT T := by
  rw [real_inner_comm, PiLp.inner_apply,
    Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]
  simp [timeIndicator, L2.inner_indicatorConstLp_one]

/-- The indicator of `(0, t]` in one direction has the squared norm `t`. -/
theorem _root_.MathFinLib.inner_single_timeIndicator_self [DecidableEq J] (j : J) {t : ℝ≥0}
    (ht : t ≤ T) :
    ⟪(PiLp.single 2 j (timeIndicator T 0 t) : PiLp 2 fun _ : J ↦ Lp ℝ 2 (timeMeasureT T)),
      PiLp.single 2 j (timeIndicator T 0 t)⟫_ℝ = t := by
  have h1 : Set.Ioc 0 t ∩ Set.Ioc 0 T = Set.Ioc 0 t :=
    Set.inter_eq_left.2 (Set.Ioc_subset_Ioc_right ht)
  rw [real_inner_self_eq_norm_sq, PiLp.norm_single, ← real_inner_self_eq_norm_sq, timeIndicator,
    L2.inner_indicatorConstLp_indicatorConstLp]
  simp [timeMeasureT, Measure.real, Measure.restrict_apply, h1, ItoIntegralL2.timeMeasure_Ioc]

/-- **Duality on a rectangle.** For `a ≤ b ≤ T` and an event `A` known at time `a`,
`E[∫ₐᵇ Dʲ_t F dt; A] = E[F (Bʲ_b - Bʲ_a); A]`. -/
theorem setIntegral_Ioc (hD : HasMalliavinDerivProcess h T F D) (j : J) {a b : ℝ≥0} (hab : a ≤ b)
    (hbT : b ≤ T) {A : Set Ω} (hA : MeasurableSet[ℱ a] A) :
    ∫ ω in A, (∫ t in Set.Ioc a b, D j (t, ω) ∂timeMeasureT T) ∂μ
      = ∫ ω in A, F ω * (B j b ω - B j a ω) ∂μ := by
  classical
  obtain ⟨G, hG, hGD⟩ := hD.exists_hasMalliavinDeriv
  have hW := isIsonormal_wienerIsometry h T
  have hBmeas (j : J) (t : ℝ≥0) : Measurable (B j t) := (h.filtered j).measurable_eval t
  have h𝒢 := h.jointNatFiltration_le hBmeas
  let g : PiLp 2 fun _ : J ↦ Lp ℝ 2 (timeMeasureT T) := PiLp.single 2 j (timeIndicator T a b)
  have hWg : wienerIsometry h T g =ᵐ[μ] fun ω ↦ B j b ω - B j a ω :=
    wienerIsometry_single_timeIndicator h j hab hbT
  have hm := hG.aestronglyMeasurable_of_forall hW ((jointNatFiltration hBmeas).le T)
    (aestronglyMeasurable_wienerIsometry h hBmeas)
  have i1 : Integrable (fun ω ↦ ⟪G ω, g⟫_ℝ) μ :=
    (hG.memLp_deriv.inner_const (𝕜 := ℝ) g).integrable one_le_two
  have i2 : Integrable (fun ω ↦ F ω * wienerIsometry h T g ω) μ :=
    hG.memLp.integrable_mul (Lp.memLp _)
  -- the claim for the events of the paths
  have hpast (A : Set Ω) (hA : MeasurableSet[jointNatFiltration hBmeas a] A) :
      ∫ ω in A, (⟪G ω, g⟫_ℝ - F ω * wienerIsometry h T g ω) ∂μ = 0 := by
    rw [integral_sub i1.integrableOn i2.integrableOn, sub_eq_zero]
    refine hG.setIntegral_inner_eq hW (X := fun p : J × Set.Iic a ↦ B p.1 p.2)
      (k := fun p ↦ PiLp.single 2 p.1 (timeIndicator T 0 p.2)) (fun p ↦ hBmeas _ _) (fun p ↦
        (wienerIsometry_single_timeIndicator_zero h p.1 ((p.2.2.trans hab).trans hbT)).symm)
      (fun p ↦ ?_) ?_
    · rw [inner_single_timeIndicator]
      refine integral_eq_zero_of_ae ?_
      rcases eq_or_ne j p.1 with hj | hj
      · have h1 : timeIndicator T 0 p.2 =ᵐ[timeMeasureT T]
            (Set.Ioc 0 (p.2 : ℝ≥0)).indicator fun _ ↦ 1 := indicatorConstLp_coeFn
        filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Ioc] with t h2 h3
        subst hj
        simp only [PiLp.single_apply, ite_true, h2]
        exact Set.indicator_of_notMem (fun h4 ↦ (h4.2.trans p.2.2).not_gt h3.1) _
      · simp only [PiLp.single_apply, hj, ite_false]
        exact ae_restrict_of_ae (Lp.coeFn_zero _ _ _)
    · refine (?_ : jointNatFiltration hBmeas a ≤ _) _ hA
      rw [jointNatFiltration_apply]
      exact iSup_le fun i ↦ iSup₂_le fun s hs ↦
        le_iSup (fun p : J × Set.Iic a ↦ MeasurableSpace.comap (B p.1 p.2) inferInstance)
          (i, ⟨s, hs⟩)
  -- the claim for the events of the larger filtration
  have hzero : μ[fun ω ↦ ⟪G ω, g⟫_ℝ - F ω * wienerIsometry h T g ω|ℱ a] =ᵐ[μ] 0 := by
    refine (h.condExp_eq hBmeas (T := T) ((hm.2.inner aestronglyMeasurable_const).sub
      (hm.1.mul (aestronglyMeasurable_wienerIsometry h hBmeas g))) (i1.sub i2) a).trans ?_
    refine (ae_eq_condExp_of_forall_setIntegral_eq ((jointNatFiltration hBmeas).le a) (i1.sub i2)
      (fun _ _ _ ↦ (integrable_zero _ _ _).integrableOn) (fun A hA _ ↦ ?_)
      aestronglyMeasurable_zero).symm
    rw [Pi.zero_def, integral_zero]
    exact (hpast A hA).symm
  have i3 : Integrable (fun ω ↦ ⟪G ω, g⟫_ℝ - F ω * wienerIsometry h T g ω) μ := i1.sub i2
  have h1 : ∫ ω in A, (⟪G ω, g⟫_ℝ - F ω * wienerIsometry h T g ω) ∂μ = 0 := by
    rw [← setIntegral_condExp (ℱ.le a) i3 hA, integral_eq_zero_of_ae (ae_restrict_of_ae hzero)]
  rw [integral_sub i1.integrableOn i2.integrableOn, sub_eq_zero] at h1
  refine (integral_congr_ae (ae_restrict_of_ae ?_)).trans
    (h1.trans (integral_congr_ae (ae_restrict_of_ae ?_)))
  · filter_upwards [hGD] with ω hω
    rw [inner_single_timeIndicator]
    exact (integral_congr_ae (ae_restrict_of_ae (hω j))).symm
  · filter_upwards [hWg] with ω hω
    rw [hω]

/-- **Duality of the Malliavin derivative and the Itô integral**, one driver:
`E[F ∫₀ᵀ φ_t dBʲ_t] = E[∫₀ᵀ Dʲ_t F φ_t dt]` for `F` in `𝔻^{1,2}` and every predictable
square-integrable integrand `φ`. -/
theorem integral_mul_itoIntegral (hD : HasMalliavinDerivProcess h T F D) (j : J)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ∫ ω, F ω * itoIntegralCLMT (h.filtered j) T φ ω ∂μ
      = ∫ z, D j z * φ z ∂(timeMeasureT T).prod μ := by
  classical
  let ν := (timeMeasureT T).prod μ
  let L₁ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) →L[ℝ] ℝ :=
    (innerSL ℝ (hD.memLp_fst.toLp F)).comp (itoIntegralCLMT (h.filtered j) T)
  let E : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) →L[ℝ] Lp ℝ 2 ν :=
    ((lpMeas ℝ ℝ ℱ.predictable 2 ν).subtypeL.comp (lpMeasToLpTrimLie ℝ ℝ 2 ν
      ℱ.predictable_le_prod).symm.toLinearIsometry.toContinuousLinearMap :
        Lp ℝ 2 (ν.trim ℱ.predictable_le_prod) →L[ℝ] Lp ℝ 2 ν)
  have hE (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) : E φ =ᵐ[ν] φ :=
    lpTrimToLpMeas_ae_eq (𝕜 := ℝ) ℱ.predictable_le_prod φ
  let L₂ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) →L[ℝ] ℝ :=
    (innerSL ℝ ((hD.memLp j).toLp (D j))).comp E
  have h1 (φ) : L₁ φ = ∫ ω, F ω * itoIntegralCLMT (h.filtered j) T φ ω ∂μ := by
    change ⟪hD.memLp_fst.toLp F, itoIntegralCLMT (h.filtered j) T φ⟫_ℝ = _
    rw [L2.inner_def]
    refine integral_congr_ae (hD.memLp_fst.coeFn_toLp.mono fun ω hω ↦ ?_)
    simp only [hω, RCLike.inner_apply, conj_trivial, mul_comm]
  have h2 (φ) : L₂ φ = ∫ z, D j z * φ z ∂ν := by
    change ⟪(hD.memLp j).toLp (D j), E φ⟫_ℝ = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hD.memLp j).coeFn_toLp, hE φ] with z e1 e2
    simp only [e1, e2, RCLike.inner_apply, conj_trivial, mul_comm]
  suffices L₁ = L₂ by rw [← h1, this, h2]
  refine ext_rectangleIndicators ?_
  rintro _ ⟨a, b, hab, hbT, A, hA, rfl⟩
  have hA' := ℱ.le a A hA
  rw [h1, h2, itoIntegralCLMT_simpleAssembly]
  have e1 : ∫ ω, F ω * FilteredIto.CommonL2.itoSimpleLp (h.filtered j)
      (h.filtered j).measurable_eval (iocSPT ℱ hab hbT hA).val ω ∂μ
        = ∫ ω in A, F ω * (B j b ω - B j a ω) ∂μ := by
    rw [← integral_indicator hA']
    have hs := (FilteredIto.CommonL2.memLp_itoSimple (h.filtered j) (h.filtered j).measurable_eval
      (iocSPT ℱ hab hbT hA).val).coeFn_toLp
    refine integral_congr_ae (hs.mono fun ω hω ↦ ?_)
    dsimp only
    refine (congr_arg (F ω * ·) hω).trans ?_
    rw [FilteredIto.CommonL2.itoSimple_iocSPT]
    by_cases hω' : ω ∈ A <;> simp [hω']
  have hR : MeasurableSet (Set.Ioc a b ×ˢ A) := measurableSet_Ioc.prod hA'
  have hDi : Integrable (D j) ν := (hD.memLp j).integrable one_le_two
  rw [e1, ← hD.setIntegral_Ioc j hab hbT hA]
  have e2 : ∫ z, D j z * simpleAssemblyT (μ := μ) T ℱ (iocSPT ℱ hab hbT hA) z ∂ν
      = ∫ z, (Set.Ioc a b ×ˢ A).indicator (D j) z ∂ν := by
    have hs := ae_of_ae_trim ℱ.predictable_le_prod
      (ae_simpleAssemblyT_iocSPT (μ := μ) ℱ hab hbT hA)
    refine integral_congr_ae (hs.mono fun z hz ↦ ?_)
    dsimp only
    rw [hz]
    by_cases hz' : z ∈ Set.Ioc a b ×ˢ A <;> simp [hz']
  rw [e2, integral_prod_symm _ (hDi.indicator hR), ← integral_indicator hA']
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ioc a b <;> simp [Set.indicator, hω, ht]
  · simp [Set.indicator, hω]

/-- **Duality of the Malliavin derivative and the Itô integral**:
`E[F ∑ⱼ ∫₀ᵀ φʲ_t dBʲ_t] = ∑ⱼ E[∫₀ᵀ Dʲ_t F φʲ_t dt]` for `F` in `𝔻^{1,2}` and all predictable
square-integrable integrands `φʲ`. This is the identity that defines the adjoint of the derivative;
the adjoint itself is not defined here. -/
theorem integral_mul_vectorItoIsometry (hD : HasMalliavinDerivProcess h T F D)
    (φ : PiLp 2 fun _ : J ↦ Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ∫ ω, F ω * vectorItoIsometry h T φ ω ∂μ
      = ∑ j, ∫ z, D j z * φ j z ∂(timeMeasureT T).prod μ := by
  have h1 : ∀ᵐ ω ∂μ, F ω * vectorItoIsometry h T φ ω
      = ∑ j, F ω * itoIntegralCLMT (h.filtered j) T (φ j) ω := by
    rw [vectorItoIsometry_apply]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun j ↦
      itoIntegralCLMT (h.filtered j) T (φ j)] with ω hω
    rw [hω, Finset.sum_apply, Finset.mul_sum]
  have hi (j : J) : Integrable (fun ω ↦ F ω * itoIntegralCLMT (h.filtered j) T (φ j) ω) μ :=
    hD.memLp_fst.integrable_mul (Lp.memLp _)
  rw [integral_congr_ae h1, integral_finsetSum _ fun j _ ↦ hi j]
  exact Finset.sum_congr rfl fun j _ ↦ hD.integral_mul_itoIntegral j (φ j)

end HasMalliavinDerivProcess

end MathFinLib
