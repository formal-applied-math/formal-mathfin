/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.TimeClamp
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaTime
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoLinear
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonLift
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonPathCLM
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoUntilExit
public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableModification
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralIto
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Itô's formula for predictable coefficients, on an open set

Let `X` be a vector process with `dX^i = a^i dt + ∑ⱼ b^{ij} dBʲ`, where the drift is predictable and
integrable in time on almost every path and the noise coefficients are predictable with a finite
energy on each path. Let `f` be of class `C^{1,2}` on an open set `U` of times and states. As long
as `(t, X_t)` is in `U`, almost surely

`f(t, X_t) = f(0, X_0) + ∫₀ᵗ (∂ₜf + ∑ᵢ ∂ᵢf a^i + ½ ∑ᵢₖ ∂ᵢ∂ₖf ∑ⱼ b^{ij} b^{kj}) ds
  + ∑ᵢⱼ ∫₀ᵗ ∂ᵢf b^{ij} dBʲ`.

`ito_formula_localState_c12` is this for continuous coefficients, on the whole space and in a
filtration that contains the null sets. A control is in general only predictable, and a value
function is smooth only inside of the domain, so stochastic control needs the form given here. No
condition is put on the filtration beyond that `B` is a Brownian motion in it.

The proof approximates bounded predictable coefficients by averages over the past, which are
continuous and adapted (Lebesgue's differentiation theorem), then truncates, and at last stops the
process before it leaves a compact subset of `U` or spends too much energy. The null sets are added
to the filtration and removed again, since the integral does not depend on the filtration
(`localItoMod_eq_of_le_filtration`).

The first half of the module has the facts on the local integral `localItoMod` that this and the
verification theorem use: dominated convergence, the martingale case, stopping, a later start.

## Main definitions

* `itoDriftND`: the drift in Itô's formula for a vector process.
* `IsItoProcessUntil`: a vector Itô process with predictable coefficients up to a stopping time.

## Main results

* `HasC12On.of_contDiffOn`: a `C²` function of the state on an open set satisfies `HasC12On`.
* `ito_formula_predictable`: Itô's formula for predictable coefficients on an open set.
* `exists_localized_ito_formula`: the same up to stopping times for which the stochastic terms are
  square integrable martingales.
* `exists_continuous_adapted_approx`: a bounded predictable process is, at almost all times, the
  limit of continuous adapted processes with the same bound.
* `exists_subseq_tendstoUniformlyOn_localItoMod`: dominated convergence for the local integral.
* `integrable_localItoMod`, `integral_localItoMod_eq_zero`: for an integrand in `L²(dt ⊗ P)` the
  local integral is integrable with mean zero. `integrable_sum_localItoMod` and
  `integral_sum_localItoMod_eq_zero` are the same for all noise terms of a system together.
* `localItoMod_mul_indicator_Ioi`: a factor that is known when the integrand is switched on can be
  taken out of the integral.
* `localItoMod_stop`, `localItoMod_indicator_Ioi`: the integral stopped at a stopping time, and
  started at a later time.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.2 and §3.3

## Tags

Itô formula, predictable process, localisation, stopping time, stochastic integral, MSC 60H05
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto.LocalIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc timeMeasure_singleton
  measurableEmbedding_nnrealCoe)
open MathFinLib.FilteredIto.CommonPredictable MathFinLib.FilteredIto.CommonStopping
  MathFinLib.FilteredIto.CommonContinuous
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B σ ψ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {C : ℝ}

/-! ### Integrands -/

/-- A predictable process that is dominated by an integrand of the local Itô integral is one. -/
theorem PathwiseSquareIntegrable.of_abs_le (hσ : PathwiseSquareIntegrable ℱ T σ)
    (hψ : IsStronglyPredictable ℱ ψ) (h : ∀ t ω, |ψ t ω| ≤ |σ t ω|) :
    PathwiseSquareIntegrable ℱ T ψ where
  predictable := hψ
  integrable_sq ω := by
    refine (hσ.integrable_sq ω).mono' (((hψ.mono ℱ.predictable_le_prod).comp_measurable
      measurable_prodMk_right).pow 2).aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.2 (h s ω)

/-- An integrand that is cut off at a stopping time is an integrand. -/
theorem PathwiseSquareIntegrable.stopFactor_mul (hσ : PathwiseSquareIntegrable ℱ T σ)
    {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ) :
    PathwiseSquareIntegrable ℱ T fun s ω ↦ stopFactor τ (s, ω) * σ s ω :=
  hσ.of_abs_le ((measurable_stopFactor hτ).stronglyMeasurable.mul hσ.predictable) fun t ω ↦ by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_stopFactor_le _ _)

/-- For almost every path and time, a predictable property holds; so it holds almost everywhere for
the predictable measure. -/
theorem ae_trimMeasureT_of_ae_ae [IsProbabilityMeasure μ] {S : Set (ℝ≥0 × Ω)}
    (hS : MeasurableSet[ℱ.predictable] S)
    (h : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, (s, ω) ∈ S) :
    ∀ᵐ p ∂trimMeasureT (μ := μ) T ℱ, p ∈ S := by
  have hS' := ℱ.predictable_le_prod _ hS
  exact ae_trimMeasureT_of_ae_prod T ℱ hS ((Measure.ae_prod_iff_ae_ae hS').2
    ((Measure.ae_ae_comm hS').2 h))

/-- Finitely many integrands are dominated by one, the sum of their absolute values. -/
theorem PathwiseSquareIntegrable.sum_abs {κ : Type*} [Fintype κ] {σ : κ → ℝ≥0 → Ω → ℝ}
    (hσ : ∀ k, PathwiseSquareIntegrable ℱ T (σ k)) :
    PathwiseSquareIntegrable ℱ T fun t ω ↦ ∑ k, |σ k t ω| where
  predictable := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (Finset.measurable_fun_sum _ fun k _ ↦
      continuous_abs.measurable.comp (hσ k).predictable.measurable).stronglyMeasurable
  integrable_sq ω := (memLp_finsetSum _ fun k _ ↦ ((hσ k).memLp ω).abs).integrable_sq

/-! ### Averages over the past -/

/-- A property of almost every real number holds at almost every time. -/
theorem ae_timeMeasure_of_ae_volume {p : ℝ → Prop} (h : ∀ᵐ x, p x) :
    ∀ᵐ t : ℝ≥0 ∂timeMeasure, p t := by
  refine ae_of_ae_map measurableEmbedding_nnrealCoe.measurable.aemeasurable ?_
  rw [timeMeasure, measurableEmbedding_nnrealCoe.map_comap]
  exact ae_restrict_of_ae h

/-- **Lebesgue's differentiation theorem for averages over the past.** For a bounded measurable
function `g` of time, `(n + 1) ∫ g` over `(t - 1/(n + 1), t]` tends to `g t` for almost every
`t`. -/
theorem ae_tendsto_average_past {g : ℝ≥0 → ℝ} (hg : Measurable g) (hC : ∀ t, |g t| ≤ C) :
    ∀ᵐ t ∂timeMeasure, Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) *
      (∫ r in Ioc 0 t, g r ∂timeMeasure - ∫ r in Ioc 0 (t - 1 / ((n : ℝ≥0) + 1)), g r ∂timeMeasure))
      atTop (𝓝 (g t)) := by
  let G : ℝ → ℝ := fun x ↦ g x.toNNReal
  have hG : LocallyIntegrable G := by
    refine (locallyIntegrable_const C).mono (hg.comp measurable_real_toNNReal).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    exact (hC _).trans (le_abs_self C)
  have hP (t : ℝ≥0) : ∫ r in Ioc 0 t, g r ∂timeMeasure = ∫ x in (0 : ℝ)..t, G x :=
    ItoIntegralProcessGeneral.timeMeasure_Ioc_eq_interval t
  have h0 : ∀ᵐ t ∂timeMeasure, t ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, ofPred_eq_eq_singleton] using timeMeasure_singleton 0
  filter_upwards [ae_timeMeasure_of_ae_volume
    (LocallyIntegrable.ae_hasDerivAt_integral hG), h0] with t ht ht0
  have h1 := (ht 0).tendsto_slope
  have h2 : Tendsto (fun n : ℕ ↦ (t : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] (t : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · simpa using (tendsto_const_nhds (x := (t : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ne_of_lt (by linarith)
  have h3 := h1.comp h2
  simp only [G, Real.toNNReal_coe] at h3
  refine h3.congr' ?_
  have h4 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < t :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (NNReal.coe_pos.2 (pos_of_ne_zero
      ht0))
  filter_upwards [h4] with n hn
  have h5 : ((t - 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) = t - 1 / ((n : ℝ) + 1) := by
    rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; exact hn.le)]
    push_cast
    rfl
  have h6 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [hP, hP, h5, Function.comp_apply, slope_def_field]
  field_simp
  ring

/-- **Continuous adapted approximation** of a bounded predictable process `ξ`: the averages of
`ξ` over the past `(t - 1/(n + 1), t]`, with the bound of `ξ`. On each path they converge to `ξ` at
almost every time. -/
theorem exists_continuous_adapted_approx {ξ : ℝ≥0 → Ω → ℝ} (hξ : IsStronglyPredictable ℱ ξ)
    (hC : ∀ t ω, |ξ t ω| ≤ C) :
    ∃ η : ℕ → ℝ≥0 → Ω → ℝ, (∀ n, StronglyAdapted ℱ (η n)) ∧
      (∀ n ω, Continuous fun t ↦ η n t ω) ∧ (∀ n t ω, |η n t ω| ≤ C) ∧
      ∀ ω, ∀ᵐ t ∂timeMeasure, Tendsto (fun n ↦ η n t ω) atTop (𝓝 (ξ t ω)) := by
  have hm := IsStronglyPredictable.measurable_path hξ
  have hi (ω : Ω) (t : ℝ≥0) : IntegrableOn (fun r ↦ ξ r ω) (Ioc 0 t) timeMeasure :=
    Measure.integrableOn_of_bounded (M := C) (by rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
      (hm ω).aestronglyMeasurable (ae_of_all _ fun r ↦ hC r ω)
  let P : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∫ r in Ioc 0 t, ξ r ω ∂timeMeasure
  have hdiff (ω : Ω) {s t : ℝ≥0} (hst : s ≤ t) : |P t ω - P s ω| ≤ C * (t - s) := by
    have h1 : P t ω - P s ω = ∫ r in Ioc s t, ξ r ω ∂timeMeasure := by
      rw [sub_eq_iff_eq_add', ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc ((hi ω t).mono_set (Ioc_subset_Ioc_right hst))
        ((hi ω t).mono_set (Ioc_subset_Ioc_left zero_le)), Ioc_union_Ioc_eq_Ioc zero_le hst]
    have h2 : timeMeasure (Ioc s t) < ∞ := by
      rw [timeMeasure_Ioc]
      exact ENNReal.ofReal_lt_top
    rw [h1]
    refine (norm_setIntegral_le_of_norm_le_const (f := fun r ↦ ξ r ω) (C := C) h2
      fun r _ ↦ hC r ω).trans_eq ?_
    rw [Measure.real, timeMeasure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))]
  have hPc (ω : Ω) : Continuous fun t ↦ P t ω :=
    AdaptedDrift.continuous_driftPath_of_integrableOn (b := ξ) (hi ω)
  refine ⟨fun n t ω ↦ ((n : ℝ) + 1) * (P t ω - P (t - 1 / ((n : ℝ≥0) + 1)) ω), fun n t ↦ ?_,
    fun n ω ↦ ?_, fun n t ω ↦ ?_, fun ω ↦ ae_tendsto_average_past (hm ω) fun t ↦ hC t ω⟩
  · have hP : StronglyAdapted ℱ P :=
      AdaptedDrift.stronglyAdapted_driftPath_of_isStronglyProgressive hξ.isStronglyProgressive
    exact ((hP t).sub ((hP _).mono (ℱ.mono tsub_le_self))).const_mul _
  · exact continuous_const.mul ((hPc ω).sub ((hPc ω).comp (continuous_id.sub continuous_const)))
  · have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 ω)
    have h2 : (t : ℝ) - ((t - 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
      have h3 : t ≤ (t - 1 / ((n : ℝ≥0) + 1)) + 1 / ((n : ℝ≥0) + 1) := le_tsub_add
      rw [← NNReal.coe_le_coe] at h3
      push_cast at h3 ⊢
      linarith
    have h4 := (hdiff ω (tsub_le_self (a := t) (b := 1 / ((n : ℝ≥0) + 1)))).trans
      (mul_le_mul_of_nonneg_left h2 hC0)
    have h6 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [abs_mul, abs_of_pos h6]
    refine (mul_le_mul_of_nonneg_left h4 h6.le).trans_eq ?_
    field_simp

variable [IsProbabilityMeasure μ]

/-! ### Limits of integrands -/

/-- Predictable processes that are dominated by one element of the predictable `L²` space and
converge at almost every time on almost every path converge in that space. -/
theorem exists_memLp_tendsto_toLp {σ : ℕ → ℝ≥0 → Ω → ℝ} {σ₀ G : ℝ≥0 → Ω → ℝ}
    (hσ : ∀ n, IsStronglyPredictable ℱ (σ n)) (hσ₀ : IsStronglyPredictable ℱ σ₀)
    (hG : MemLp (Function.uncurry G) 2 (trimMeasureT (μ := μ) T ℱ))
    (hσG : ∀ n, ∀ᵐ p ∂trimMeasureT (μ := μ) T ℱ, |σ n p.1 p.2| ≤ G p.1 p.2)
    (hlim : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, Tendsto (fun n ↦ σ n t ω) atTop (𝓝 (σ₀ t ω))) :
    ∃ (h : ∀ n, MemLp (Function.uncurry (σ n)) 2 (trimMeasureT (μ := μ) T ℱ))
      (h₀ : MemLp (Function.uncurry σ₀) 2 (trimMeasureT (μ := μ) T ℱ)),
      Tendsto (fun n ↦ (h n).toLp _) atTop (𝓝 (h₀.toLp _)) := by
  have hl : ∀ᵐ p ∂trimMeasureT (μ := μ) T ℱ,
      Tendsto (fun n ↦ Function.uncurry (σ n) p) atTop (𝓝 (Function.uncurry σ₀ p)) := by
    refine ae_trimMeasureT_of_ae_ae (S := {p | Tendsto (fun n ↦ Function.uncurry (σ n) p) atTop
      (𝓝 (Function.uncurry σ₀ p))}) ?_ hlim
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact measurableSet_tendsto_fun (fun n ↦ (hσ n).measurable) hσ₀.measurable
  have h (n : ℕ) : MemLp (Function.uncurry (σ n)) 2 (trimMeasureT (μ := μ) T ℱ) :=
    hG.mono' (hσ n).aestronglyMeasurable (hσG n)
  have h₀ : MemLp (Function.uncurry σ₀) 2 (trimMeasureT (μ := μ) T ℱ) :=
    hG.mono' hσ₀.aestronglyMeasurable (by
      filter_upwards [hl, ae_all_iff.2 hσG] with p hp h1
      exact le_of_tendsto hp.norm (Eventually.of_forall h1))
  refine ⟨h, h₀, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ h _ h₀).2 ?_⟩
  exact tendsto_eLpNorm_sub_of_dominated_convergence ENNReal.ofNat_ne_top _
    (fun n ↦ (h n).aestronglyMeasurable) hG
    hσG hl

/-- **Dominated convergence under the local Itô integral.** Let finitely many sequences of
integrands, each with its own driver, be dominated by one element of `L²(dt ⊗ P)` and converge for
almost every path and time. Then there is one subsequence along which, almost surely, all the
integrals converge uniformly on `[0, T]`. This is Doob's inequality for the path of the
integral. -/
theorem exists_subseq_tendstoUniformlyOn_localItoMod {κ : Type*} [Finite κ]
    {W : κ → ℝ≥0 → Ω → ℝ} (hW : ∀ k, IsFilteredPreBrownian (W k) ℱ μ)
    (hWc : ∀ k ω, Continuous fun t ↦ W k t ω) {σ : κ → ℕ → ℝ≥0 → Ω → ℝ}
    {σ₀ : κ → ℝ≥0 → Ω → ℝ} {G : ℝ≥0 → Ω → ℝ}
    (hσ : ∀ k n, PathwiseSquareIntegrable ℱ T (σ k n))
    (hσ₀ : ∀ k, PathwiseSquareIntegrable ℱ T (σ₀ k))
    (hG : MemLp (Function.uncurry G) 2 (trimMeasureT (μ := μ) T ℱ))
    (hσG : ∀ k n t ω, |σ k n t ω| ≤ G t ω)
    (hlim : ∀ k, ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T,
      Tendsto (fun n ↦ σ k n t ω) atTop (𝓝 (σ₀ k t ω))) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂μ, ∀ k,
      TendstoUniformlyOn (fun n t ↦ localItoMod (hW k) (hσ k (ns n)) t ω)
        (fun t ↦ localItoMod (hW k) (hσ₀ k) t ω) atTop (Icc 0 T) := by
  have := Fintype.ofFinite κ
  choose h h₀ hL using fun k ↦ exists_memLp_tendsto_toLp (fun n ↦ (hσ k n).predictable)
    (hσ₀ k).predictable hG (fun n ↦ ae_of_all _ fun p ↦ hσG k n p.1 p.2) (hlim k)
  let Φ (k : κ) := CommonPathCLM.itoPathCLM (hW k) T (hW k).measurable_eval (hWc k)
  let F (k : κ) (n : ℕ) (ω : Ω) : ℝ := ‖(Φ k ((h k n).toLp _) - Φ k ((h₀ k).toLp _)) ω‖
  have hF (k : κ) : Tendsto (fun n ↦ ∫ ω, |F k n ω| ∂μ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ‖Φ k ((h k n).toLp _) - Φ k ((h₀ k).toLp _)‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 (((Φ k).continuous.tendsto _).comp (hL k))
    refine squeeze_zero (fun n ↦ integral_nonneg fun ω ↦ abs_nonneg _) (fun n ↦ ?_) h1
    simp only [F, abs_norm]
    exact CommonPathCLM.integral_norm_le_norm_lp_two _
  obtain ⟨ns, hns, hae⟩ := CommonIto.exists_subseq_ae_of_integral_abs_fintype
    (fun k n ↦ ((Lp.memLp _).integrable one_le_two).norm) hF
  have hrep (k : κ) {u : ℝ≥0 → Ω → ℝ} (hu : PathwiseSquareIntegrable ℱ T u)
      (hm : MemLp (Function.uncurry u) 2 (trimMeasureT (μ := μ) T ℱ)) :
      ∀ᵐ ω ∂μ, ∀ s : Icc (0 : ℝ≥0) T, Φ k (hm.toLp _) ω s = localItoMod (hW k) hu s ω := by
    filter_upwards [CommonPathCLM.itoPathCLM_apply_ae (hW k) T (hW k).measurable_eval (hWc k)
      (hm.toLp _), localItoMod_eq_continuousMod (hW k) (hWc k) hu _ hm.coeFn_toLp] with ω h1 h2 s
    rw [h1 s, h2 s s.2.2]
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hae, ae_all_iff.2 fun k ↦ ae_all_iff.2 fun n ↦ hrep k (hσ k n) (h k n),
    ae_all_iff.2 fun k ↦ hrep k (hσ₀ k) (h₀ k), ae_all_iff.2 fun k ↦ ae_all_iff.2 fun n ↦
      Lp.coeFn_sub (Φ k ((h k n).toLp _)) (Φ k ((h₀ k).toLp _))] with ω h1 h2 h3 h4 k
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [(h1 k).eventually_lt_const hε] with n hn t ht
  refine lt_of_le_of_lt ?_ hn
  have h5 := ContinuousMap.norm_coe_le_norm
    ((Φ k ((h k (ns n)).toLp _) - Φ k ((h₀ k).toLp _)) ω) ⟨t, ht⟩
  refine le_trans (le_of_eq ?_) h5
  rw [h4 k (ns n), Pi.sub_apply, ContinuousMap.sub_apply, h2 k (ns n), h3 k, dist_comm,
    Real.dist_eq, Real.norm_eq_abs]

/-! ### Square integrable integrands -/

/-- For an integrand in `L²(dt ⊗ P)` the local integral at the horizon is the `L²` integral. -/
theorem localItoMod_ae_eq_itoProcessCLM (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : PathwiseSquareIntegrable ℱ T σ)
    (h : MemLp (Function.uncurry σ) 2 (trimMeasureT (μ := μ) T ℱ)) :
    localItoMod hB hσ T =ᵐ[μ] CommonProcessGeneral.itoProcessCLM hB T T (h.toLp _) := by
  filter_upwards [localItoMod_eq_continuousMod hB hBc hσ _ h.coeFn_toLp,
    itoContinuousMod_modification hB T hB.measurable_eval hBc (h.toLp _) le_rfl] with ω h1 h2
  rw [h1 T le_rfl, h2]

/-- For an integrand in `L²(dt ⊗ P)` the local integral at the horizon is integrable. -/
theorem integrable_localItoMod (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : PathwiseSquareIntegrable ℱ T σ)
    (h : MemLp (Function.uncurry σ) 2 (trimMeasureT (μ := μ) T ℱ)) :
    Integrable (localItoMod hB hσ T) μ :=
  ((Lp.memLp _).integrable one_le_two).congr (localItoMod_ae_eq_itoProcessCLM hB hBc hσ h).symm

/-- For an integrand in `L²(dt ⊗ P)` the local integral at the horizon has mean zero. -/
theorem integral_localItoMod_eq_zero (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : PathwiseSquareIntegrable ℱ T σ)
    (h : MemLp (Function.uncurry σ) 2 (trimMeasureT (μ := μ) T ℱ)) :
    ∫ ω, localItoMod hB hσ T ω ∂μ = 0 :=
  (integral_congr_ae (localItoMod_ae_eq_itoProcessCLM hB hBc hσ h)).trans
    (CommonProcessGeneral.integral_itoProcessCLM hB T T _)

section Sum

variable {ι J : Type*} [Fintype ι] [Fintype J] {W : J → ℝ≥0 → Ω → ℝ}
  (hW : ∀ j, IsFilteredPreBrownian (W j) ℱ μ) (hWc : ∀ j ω, Continuous fun t ↦ W j t ω)
  {σ : ι → J → ℝ≥0 → Ω → ℝ} (hσ : ∀ i j, PathwiseSquareIntegrable ℱ T (σ i j))
  (h : ∀ i j, MemLp (Function.uncurry (σ i j)) 2 (trimMeasureT (μ := μ) T ℱ))
include hWc h

/-- The noise terms of a system with integrands in `L²(dt ⊗ P)` have an integrable sum. -/
theorem integrable_sum_localItoMod :
    Integrable (fun ω ↦ ∑ i, ∑ j, localItoMod (hW j) (hσ i j) T ω) μ :=
  integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_localItoMod (hW j) (hWc j) (hσ i j) (h i j)

/-- The noise terms of a system with integrands in `L²(dt ⊗ P)` have a sum of mean zero. -/
theorem integral_sum_localItoMod_eq_zero :
    ∫ ω, ∑ i, ∑ j, localItoMod (hW j) (hσ i j) T ω ∂μ = 0 := by
  have hi (i : ι) (j : J) := integrable_localItoMod (hW j) (hWc j) (hσ i j) (h i j)
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hi i j]
  exact Finset.sum_eq_zero fun j _ ↦
    integral_localItoMod_eq_zero (hW j) (hWc j) (hσ i j) (h i j)

end Sum

/-- Let finitely many sequences of integrands, each with its own driver, be dominated by elements of
`L²(dt ⊗ P)` and converge for almost every path and time. Then the sums of their integrals converge
almost surely, along a subsequence, to an integrable random variable of mean zero. The limits of the
integrands need not have finite energy on every path. -/
theorem exists_subseq_tendsto_sum_localItoMod {κ : Type*} [Fintype κ]
    {W : κ → ℝ≥0 → Ω → ℝ} (hW : ∀ k, IsFilteredPreBrownian (W k) ℱ μ)
    (hWc : ∀ k ω, Continuous fun t ↦ W k t ω) {σ : κ → ℕ → ℝ≥0 → Ω → ℝ}
    {σ₀ G : κ → ℝ≥0 → Ω → ℝ} (hσ : ∀ k n, PathwiseSquareIntegrable ℱ T (σ k n))
    (hσ₀ : ∀ k, IsStronglyPredictable ℱ (σ₀ k))
    (hG : ∀ k, MemLp (Function.uncurry (G k)) 2 (trimMeasureT (μ := μ) T ℱ))
    (hσG : ∀ k n, ∀ᵐ p ∂trimMeasureT (μ := μ) T ℱ, |σ k n p.1 p.2| ≤ G k p.1 p.2)
    (hlim : ∀ k, ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T,
      Tendsto (fun n ↦ σ k n t ω) atTop (𝓝 (σ₀ k t ω))) :
    ∃ I : Ω → ℝ, Integrable I μ ∧ ∫ ω, I ω ∂μ = 0 ∧ ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ∑ k, localItoMod (hW k) (hσ k (ns n)) T ω) atTop (𝓝 (I ω)) := by
  choose h h₀ hL using fun k ↦ exists_memLp_tendsto_toLp (fun n ↦ (hσ k n).predictable)
    (hσ₀ k) (hG k) (hσG k) (hlim k)
  let Φ (k : κ) := CommonProcessGeneral.itoProcessCLM (hW k) T T
  have hS : Tendsto (fun n ↦ ∑ k, Φ k ((h k n).toLp _)) atTop (𝓝 (∑ k, Φ k ((h₀ k).toLp _))) :=
    tendsto_finsetSum _ fun k _ ↦ ((Φ k).continuous.tendsto _).comp (hL k)
  have hsum (φ : κ → Lp ℝ 2 μ) : ⇑(∑ k, φ k) =ᵐ[μ] fun ω ↦ ∑ k, φ k ω := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ φ] with ω hω
    rw [hω, Finset.sum_apply]
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hS).exists_seq_tendsto_ae
  refine ⟨⇑(∑ k, Φ k ((h₀ k).toLp _)), (Lp.memLp _).integrable one_le_two, ?_, ns, hns, ?_⟩
  · rw [integral_congr_ae (hsum _),
      integral_finsetSum _ fun k _ ↦ (Lp.memLp _).integrable one_le_two]
    exact Finset.sum_eq_zero fun k _ ↦ CommonProcessGeneral.integral_itoProcessCLM (hW k) T T _
  · filter_upwards [hae, ae_all_iff.2 fun n ↦ hsum fun k ↦ Φ k ((h k n).toLp _),
      ae_all_iff.2 fun k ↦ ae_all_iff.2 fun n ↦
        localItoMod_ae_eq_itoProcessCLM (hW k) (hWc k) (hσ k n) (h k n)] with ω h1 h2 h3
    refine h1.congr fun n ↦ ?_
    rw [h2]
    exact Finset.sum_congr rfl fun k _ ↦ (h3 k _).symm

/-! ### Stopping, and a larger filtration -/

/-- **The local integral of an integrand cut off at a stopping time is the stopped integral.** The
cut-off integrand is prescribed for almost every path and time only. No moment is assumed. -/
theorem localItoMod_stop (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : PathwiseSquareIntegrable ℱ T σ)
    (hψ : PathwiseSquareIntegrable ℱ T ψ) {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ)
    (h : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ψ s ω = stopFactor τ (s, ω) * σ s ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod hB hψ t ω = localItoMod hB hσ (min t (τ ω)) ω := by
  have hae : ∀ᵐ p ∂trimMeasureT (μ := μ) T ℱ, ψ p.1 p.2 = stopFactor τ p * σ p.1 p.2 := by
    refine ae_trimMeasureT_of_ae_ae (S := {p | ψ p.1 p.2 = stopFactor τ p * σ p.1 p.2}) ?_ h
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact measurableSet_eq_fun hψ.predictable.measurable
      ((measurable_stopFactor hτ).mul hσ.predictable.measurable)
  have hAgree (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ T, t ≤ energyStop T ψ n ω → t ≤ energyStop T σ n ω →
      itoContinuousMod T hB.measurable_eval (energyKernel (μ := μ) hψ n) t ω
        = itoContinuousMod T hB.measurable_eval (energyKernel (μ := μ) hσ n) (min t (τ ω)) ω := by
    have hρ := (isStop_energyStop hψ n).min_of_isStop (isStop_energyStop hσ n)
    have hKer : ∀ᵐ p ∂trimMeasureT (μ := μ) T ℱ,
        p.1 ≤ min (energyStop T ψ n p.2) (energyStop T σ n p.2) →
        energyKernel (μ := μ) hψ n p = stopKernel T hτ (energyKernel (μ := μ) hσ n) p := by
      filter_upwards [hae, coe_energyKernel (μ := μ) hψ n, coe_energyKernel (μ := μ) hσ n,
        coeFn_stopKernel T hτ (energyKernel (μ := μ) hσ n)] with p h₀ h₁ h₂ h₃ hle
      rw [le_min_iff] at hle
      rw [h₁, h₃, h₂]
      simpa [energyTrunc_apply, hle.1, hle.2, Function.uncurry] using h₀
    filter_upwards [continuousMod_eq_until hB hBc hρ hKer, itoContinuousMod_stopKernel hB T
      hB.measurable_eval hBc hτ (energyKernel (μ := μ) hσ n)] with ω h₁ h₂ t ht hp hs
    rw [h₁ t ht (le_min hp hs), h₂ t ht]
  filter_upwards [localItoMod_eq_energyMod hB hBc hψ, localItoMod_eq_energyMod hB hBc hσ,
    ae_all_iff.2 hAgree] with ω h₁ h₂ h₃ t ht
  obtain ⟨n, hn⟩ := exists_nat_ge (max (energy T ψ t ω) (energy T σ t ω))
  rw [max_le_iff] at hn
  have hp := le_energyStop_of_lt hψ n ht (hn.1.trans_lt (lt_add_one _))
  have hs := le_energyStop_of_lt hσ n ht (hn.2.trans_lt (lt_add_one _))
  rw [h₁ n t ht hp, h₃ n t ht hp hs,
    h₂ n _ ((min_le_left _ _).trans ht) ((min_le_left _ _).trans hs)]

omit [IsProbabilityMeasure μ] in
/-- A predictable process switched on after the time `a` and multiplied by a factor that is known at
time `a` is predictable. -/
theorem isStronglyPredictable_mul_indicator_Ioi (hσ : IsStronglyPredictable ℱ σ) {a : ℝ≥0}
    {Z : Ω → ℝ} (hZ : Measurable[ℱ a] Z) :
    IsStronglyPredictable ℱ fun s ω ↦ (Ioi a).indicator (fun r ↦ Z ω * σ r ω) s := by
  refine (congrArg StronglyMeasurable[ℱ.predictable] (funext fun p ↦ ?_)).mp
    ((CommonLocality.measurable_afterFactor (B := fun _ _ ↦ (0 : ℝ)) (fun _ ↦ measurable_const)
      hZ).stronglyMeasurable.mul hσ)
  by_cases h : a < p.1 <;> simp [afterFactor, h, Function.uncurry]

omit [IsProbabilityMeasure μ] in
/-- An integrand switched on after the time `a` and multiplied by a factor that is known at time `a`
is an integrand. The factor need not be bounded. -/
theorem PathwiseSquareIntegrable.mul_indicator_Ioi (hσ : PathwiseSquareIntegrable ℱ T σ) {a : ℝ≥0}
    {Z : Ω → ℝ} (hZ : Measurable[ℱ a] Z) :
    PathwiseSquareIntegrable ℱ T fun s ω ↦ (Ioi a).indicator (fun r ↦ Z ω * σ r ω) s where
  predictable := isStronglyPredictable_mul_indicator_Ioi hσ.predictable hZ
  integrable_sq ω := by
    have h : Integrable (fun s ↦ σ s ω ^ 2) (timeMeasure.restrict (Ioc 0 T)) := hσ.integrable_sq ω
    refine ((h.const_mul (Z ω ^ 2)).indicator (measurableSet_Ioi (a := a))).congr
      (ae_of_all _ fun s ↦ ?_)
    by_cases hs : s ∈ Ioi a <;> simp [hs, mul_pow]

/-- The continuous `L²` integral of a kernel times a bounded factor that is known at time `a`. -/
private theorem itoContinuousMod_smulAdapted (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {a : ℝ≥0} (ha : a ≤ T) {Z : Ω → ℝ}
    (hZ : Measurable[ℱ a] Z) {K : ℝ} (hK : ∀ ω, |Z ω| ≤ K)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, itoContinuousMod T hB.measurable_eval
      (CommonLocality.smulAdapted T a hB.measurable_eval Z hZ K hK φ) t ω
        = Z ω * (itoContinuousMod T hB.measurable_eval φ t ω
          - itoContinuousMod T hB.measurable_eval φ (min t a) ω) := by
  have hc := itoContinuousMod_continuousOn hB T hB.measurable_eval hBc (μ := μ)
  have hm := fun κ {t} (ht : t ≤ T) ↦
    itoContinuousMod_modification hB T hB.measurable_eval hBc κ ht
  have hT : ∀ᵐ p ∂trimMeasureT (μ := μ) T ℱ, p.1 ≤ T :=
    ae_trimMeasureT_of_ae_ae (S := {p | p.1 ≤ T})
      (WienerIntegralIto.measurable_fst_predictable ℱ measurableSet_Iic)
      (ae_of_all _ fun _ ↦ (ae_restrict_mem measurableSet_Ioc).mono fun _ h ↦ h.2)
  -- the factor already cuts the kernel to the band `(a, T]`
  have hφ : CommonLocality.smulAdapted T a hB.measurable_eval Z hZ K hK
      (band T a T hB.measurable_eval φ)
        = CommonLocality.smulAdapted T a hB.measurable_eval Z hZ K hK φ := by
    refine Lp.ext ?_
    filter_upwards [CommonLocality.coeFn_smulAdapted_afterFactor T a hB.measurable_eval Z hZ K hK
        (band T a T hB.measurable_eval φ),
      CommonLocality.coeFn_smulAdapted_afterFactor T a hB.measurable_eval Z hZ K hK φ,
      coeFn_band T a T hB.measurable_eval φ, hT] with p h1 h2 h3 h4
    rw [h1, h2, h3, ite_eq_right (not_lt.2 h4), sub_zero]
    by_cases h : a < p.1 <;> simp [afterFactor, h]
  refine FilteredIto.ae_forall_eq_of_continuousOn T (hc _) ?_ fun t ht ↦ ?_
  · filter_upwards [hc φ] with ω h
    exact continuousOn_const.mul (h.sub (h.comp
      (continuous_id.min continuous_const).continuousOn
      fun t ht ↦ ⟨zero_le, (min_le_left t a).trans ht.2⟩))
  · filter_upwards [itoProcessCLM_smulAdapted_band hB T a T t ha le_rfl ht hB.measurable_eval Z hZ K
        hK φ, hm (CommonLocality.smulAdapted T a hB.measurable_eval Z hZ K hK φ) ht, hm φ ht,
      hm φ ((min_le_right a t).trans ht)] with ω h1 h2 h3 h4
    simp only [hφ, min_eq_right ht] at h1
    rw [h2, h3, min_comm t a, h4, h1]

/-- **A factor that is known when the integrand is switched on can be taken out of the integral.**
For `Z` known at time `a`, the local integral of `Z 1_{s > a} σ_s` is `Z` times the increment of the
integral of `σ` since `a`. The factor need not be bounded and no moment is assumed. -/
theorem localItoMod_mul_indicator_Ioi (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : PathwiseSquareIntegrable ℱ T σ) {a : ℝ≥0}
    {Z : Ω → ℝ} (hZ : Measurable[ℱ a] Z)
    (hψ : PathwiseSquareIntegrable ℱ T fun s ω ↦ (Ioi a).indicator (fun r ↦ Z ω * σ r ω) s) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod hB hψ t ω
      = Z ω * (localItoMod hB hσ t ω - localItoMod hB hσ (min t a) ω) := by
  rcases lt_or_ge T a with ha | ha
  · -- nothing is switched on before the horizon
    have h0 : PathwiseSquareIntegrable ℱ T fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) :=
      .ofContinuous (fun _ ↦ stronglyMeasurable_const) fun _ ↦ continuous_const
    filter_upwards [localItoMod_congr hB hBc h0 hψ (ae_of_all _ fun ω ↦
        (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
          indicator_of_notMem (notMem_Ioi.2 (hs.2.trans ha.le)) _),
      CommonIto.localItoMod_eq_zero hB hBc h0] with ω h1 h2 t ht
    rw [h1 t ht, h2 t ht, min_eq_left (ht.trans ha.le), sub_self, mul_zero]
  -- a bounded factor, at a level of the energies
  have key {Z : Ω → ℝ} (hZ : Measurable[ℱ a] Z) {K : ℝ} (hK : ∀ ω, |Z ω| ≤ K) {ψ : ℝ≥0 → Ω → ℝ}
      (hψ : PathwiseSquareIntegrable ℱ T ψ)
      (hψσ : ∀ s ω, ψ s ω = afterFactor a Z (s, ω) * σ s ω) :
      ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod hB hψ t ω
        = Z ω * (localItoMod hB hσ t ω - localItoMod hB hσ (min t a) ω) := by
    have hAgree (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ T, t ≤ energyStop T σ n ω → t ≤ energyStop T ψ n ω →
        itoContinuousMod T hB.measurable_eval (energyKernel (μ := μ) hψ n) t ω
          = Z ω * (itoContinuousMod T hB.measurable_eval (energyKernel (μ := μ) hσ n) t ω
            - itoContinuousMod T hB.measurable_eval (energyKernel (μ := μ) hσ n) (min t a) ω) := by
      have hρ := (isStop_energyStop hσ n).min_of_isStop (isStop_energyStop hψ n)
      have hKer : ∀ᵐ p ∂trimMeasureT (μ := μ) T ℱ,
          p.1 ≤ min (energyStop T σ n p.2) (energyStop T ψ n p.2) →
          energyKernel (μ := μ) hψ n p = CommonLocality.smulAdapted T a hB.measurable_eval Z hZ K hK
            (energyKernel (μ := μ) hσ n) p := by
        filter_upwards [coe_energyKernel (μ := μ) hσ n, coe_energyKernel (μ := μ) hψ n,
          CommonLocality.coeFn_smulAdapted_afterFactor T a hB.measurable_eval Z hZ K hK
            (energyKernel (μ := μ) hσ n)] with p h1 h2 h3 hle
        rw [le_min_iff] at hle
        rw [h2, h3, h1, energyTrunc_apply, energyTrunc_apply, ite_eq_left hle.1, ite_eq_left hle.2]
        exact hψσ _ _
      filter_upwards [continuousMod_eq_until hB hBc hρ hKer,
        itoContinuousMod_smulAdapted hB hBc ha hZ hK (energyKernel (μ := μ) hσ n)]
        with ω h1 h2 t ht hs hp
      rw [h1 t ht (le_min hs hp), h2 t ht]
    filter_upwards [localItoMod_eq_energyMod hB hBc hσ, localItoMod_eq_energyMod hB hBc hψ,
      ae_all_iff.2 hAgree] with ω h1 h2 h3 t ht
    obtain ⟨n, hn⟩ := exists_nat_ge (max (energy T σ t ω) (energy T ψ t ω))
    rw [max_le_iff] at hn
    have hs := le_energyStop_of_lt hσ n ht (hn.1.trans_lt (lt_add_one _))
    have hp := le_energyStop_of_lt hψ n ht (hn.2.trans_lt (lt_add_one _))
    rw [h2 n t ht hp, h3 n t ht hs hp, h1 n t ht hs,
      h1 n _ ((min_le_left _ _).trans ht) ((min_le_left _ _).trans hs)]
  -- the event `|Z| ≤ n` is known at time `a`: off it, stop at `a`
  have hZn (n : ℕ) : Measurable[ℱ a] fun ω ↦ clampM n (Z ω) := (measurable_clampM n).comp hZ
  have hψn (n : ℕ) := hσ.mul_indicator_Ioi (hZn n)
  have hτ (n : ℕ) : IsStop ℱ fun ω ↦ if |Z ω| ≤ n then T else a := fun r ↦ by
    have hm : Measurable[ℱ a] fun ω ↦ if |Z ω| ≤ n then T else a :=
      Measurable.ite (hZ (measurableSet_le continuous_abs.measurable measurable_const))
        measurable_const measurable_const
    by_cases hr : a ≤ r
    · exact ℱ.mono hr _ (hm measurableSet_Iic)
    · have h : {ω | (if |Z ω| ≤ n then T else a) ≤ r} = ∅ :=
        eq_empty_of_forall_notMem fun ω h ↦ hr <| by
          simp only [mem_setOf_eq] at h
          split_ifs at h
          exacts [ha.trans h, h]
      exact h ▸ @MeasurableSet.empty _ (ℱ r)
  have hEq (n : ℕ) := localItoMod_eq_until hB hBc hψ (hψn n) (hτ n) <| ae_of_all _ fun ω s _ hs ↦ by
    by_cases h : |Z ω| ≤ n
    · rw [clampM_eq_self h]
    · rw [ite_eq_right h] at hs
      rw [indicator_of_notMem (notMem_Ioi.2 hs), indicator_of_notMem (notMem_Ioi.2 hs)]
  filter_upwards [ae_all_iff.2 hEq, ae_all_iff.2 fun n : ℕ ↦
    key (hZn n) (fun ω ↦ clampM_abs_le n.cast_nonneg (Z ω)) (hψn n) fun s ω ↦ by
      by_cases h : a < s <;> simp [afterFactor, h]] with ω h1 h2 t ht
  obtain ⟨n, hn⟩ := exists_nat_ge |Z ω|
  rw [h1 n t ht (by rwa [ite_eq_left hn]), h2 n t ht, clampM_eq_self hn]

omit [IsProbabilityMeasure μ] in
/-- An integrand that is switched on after the time `t₀` is an integrand. -/
theorem PathwiseSquareIntegrable.indicator_Ioi (hσ : PathwiseSquareIntegrable ℱ T σ) (t₀ : ℝ≥0) :
    PathwiseSquareIntegrable ℱ T fun s ω ↦ (Ioi t₀).indicator (fun r ↦ σ r ω) s := by
  simpa only [one_mul] using hσ.mul_indicator_Ioi (a := t₀) (Z := fun _ ↦ 1) measurable_const

/-- The local integral of an integrand that is switched on after the time `t₀` is the increment of
the integral since `t₀`. -/
theorem localItoMod_indicator_Ioi (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : PathwiseSquareIntegrable ℱ T σ) (t₀ : ℝ≥0)
    (hψ : PathwiseSquareIntegrable ℱ T fun s ω ↦ (Ioi t₀).indicator (fun r ↦ σ r ω) s) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod hB hψ t ω
      = localItoMod hB hσ t ω - localItoMod hB hσ (min t t₀) ω := by
  simpa only [one_mul] using localItoMod_mul_indicator_Ioi hB hBc hσ (a := t₀) (Z := fun _ ↦ 1)
    measurable_const (by simpa only [one_mul] using hψ)

/-- **The local integral does not see the filtration.** If the driver is a Brownian motion of a
smaller and of a larger filtration, an integrand of the smaller one has the same local integral for
both, almost surely at all times. -/
theorem localItoMod_eq_of_le_filtration {𝒢 : Filtration ℝ≥0 mΩ} (hle : ∀ t, ℱ t ≤ 𝒢 t)
    (hB : IsFilteredPreBrownian B ℱ μ) (hB' : IsFilteredPreBrownian B 𝒢 μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : PathwiseSquareIntegrable ℱ T σ)
    (hσ' : PathwiseSquareIntegrable 𝒢 T σ) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod hB' hσ' t ω = localItoMod hB hσ t ω := by
  have hK (n : ℕ) : energyKernel (μ := μ) hσ' n
      = CommonLift.lpLift hle T (energyKernel (μ := μ) hσ n) := by
    refine Lp.ext ?_
    have h1 : ⇑(energyKernel (μ := μ) hσ n) =ᵐ[trimMeasureT (μ := μ) T 𝒢] energyTrunc T σ n :=
      CommonLift.ae_lift hle T (Lp.stronglyMeasurable _)
        (stronglyMeasurable_energyTrunc hσ n) (coe_energyKernel hσ n)
    exact (coe_energyKernel hσ' n).trans (h1.symm.trans (CommonLift.coeFn_lpLift hle T _).symm)
  filter_upwards [ae_all_iff.2 fun n ↦ CommonLift.continuousMod_commutes hle hB hB' hBc T
    (energyKernel (μ := μ) hσ n)] with ω h t ht
  rw [localItoMod, hK, h _ t ht, localItoMod]

omit [IsProbabilityMeasure μ] in
/-- An integrand stays one in a larger filtration. -/
theorem PathwiseSquareIntegrable.mono_filtration
    {𝒢 : Filtration ℝ≥0 mΩ} (hle : ∀ t, ℱ t ≤ 𝒢 t)
    (hσ : PathwiseSquareIntegrable ℱ T σ) : PathwiseSquareIntegrable 𝒢 T σ :=
  ⟨CommonLift.predictable_mono hle hσ.predictable, hσ.integrable_sq⟩

end MathFinLib.FilteredIto.LocalIto

namespace MathFinLib.FilteredIto.CommonIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable
  MathFinLib.FilteredIto.CommonStopping MathFinLib.FilteredIto.LocalIto
  MathFinLib.FilteredIto.CommonCovariation MathFinLib.FilteredIto.CommonContinuous
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation)
open scoped NNReal ENNReal

/-! ### The drift in Itô's formula -/

section Data

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι]

/-- A function of the state that is `C²` on an open set, as a function of time and state. -/
theorem HasC12On.of_contDiffOn {f : (ι → ℝ) → ℝ} {V : Set (ι → ℝ)} (hV : IsOpen V)
    (hf : ContDiffOn ℝ 2 f V) :
    HasC12On (fun p : ℝ × (ι → ℝ) ↦ f p.2) (fun _ ↦ 0) (fun i p ↦ pd f i p.2)
      (fun i k p ↦ pd2 f k i p.2) (Prod.snd ⁻¹' V) := by
  have hf' : ContDiffOn ℝ 1 (fderiv ℝ f) V := hf.fderiv_of_isOpen hV one_add_one_eq_two.le
  have h1 (i : ι) : ContinuousOn (pd f i) V := hf'.continuousOn.clm_apply continuousOn_const
  have h2 (i k : ι) : ContinuousOn (pd2 f i k) V :=
    ((hf'.continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const).clm_apply
      continuousOn_const
  have hs : ContinuousOn (Prod.snd : ℝ × (ι → ℝ) → ι → ℝ) (Prod.snd ⁻¹' V) :=
    continuous_snd.continuousOn
  refine ⟨fun p _ ↦ ?_, fun i p hp ↦ ?_, fun i k p hp ↦ ?_, hf.continuousOn.comp hs fun _ h ↦ h,
    continuousOn_const, fun i ↦ (h1 i).comp hs fun _ h ↦ h, fun i k ↦ (h2 k i).comp hs fun _ h ↦ h⟩
  · simpa [HasLineDerivAt] using hasDerivAt_const (0 : ℝ) (f p.2)
  · exact (((hf.contDiffAt (hV.mem_nhds hp)).differentiableAt two_ne_zero).hasFDerivAt.comp p
      hasFDerivAt_snd).hasLineDerivAt _
  · exact (((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).hasFDerivAt.comp p.2
      ((hf'.contDiffAt (hV.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt).comp p
        hasFDerivAt_snd).hasLineDerivAt (0, Pi.single k 1)

/-- The drift that Itô's formula gives to `f(t, X_t)` when `X` has the drift `a` and the noise
coefficients `b`: `∂ₜf + ∑ᵢ ∂ᵢf aᵢ + ½ ∑ᵢₖ ∂ᵢ∂ₖf ∑ₘ bᵢₘ bₖₘ`, in terms of given derivatives. For
one state and one Brownian motion this is `itoDrift2D`. -/
def itoDriftND (f_t : ℝ × (ι → ℝ) → ℝ) (f_x : ι → ℝ × (ι → ℝ) → ℝ)
    (f_xx : ι → ι → ℝ × (ι → ℝ) → ℝ) (p : ℝ × (ι → ℝ)) (a : ι → ℝ) (b : ι → J → ℝ) : ℝ :=
  f_t p + ∑ i, f_x i p * a i + (1 / 2) * ∑ i, ∑ k, f_xx i k p * ∑ m, b i m * b k m

end Data

section Bounded

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
variable {ι J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
  {y : ι → Ω → ℝ} {a : ι → ℝ≥0 → Ω → ℝ} {b : ι → J → ℝ≥0 → Ω → ℝ} {X : ι → ℝ≥0 → Ω → ℝ}

/-! ### Itô processes with predictable coefficients -/

/-- `X` is an Itô process on `[0, T]` with start `y`, predictable drift `a` and predictable noise
coefficients `b`: almost surely `X^i_t = y^i + ∫₀ᵗ a^i ds + ∑ⱼ ∫₀ᵗ b^{ij} dBʲ` for all `t ≤ T`. The
drift is integrable on almost every path; no moment is assumed. -/
private structure IsItoSystem (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (y : ι → Ω → ℝ)
    (a : ι → ℝ≥0 → Ω → ℝ) (b : ι → J → ℝ≥0 → Ω → ℝ) (X : ι → ℝ≥0 → Ω → ℝ) : Prop where
  predictable : ∀ i, IsStronglyPredictable ℱ (X i)
  drift : ∀ i, IsStronglyPredictable ℱ (a i)
  integrableOn_drift : ∀ᵐ ω ∂μ, ∀ i, IntegrableOn (fun s ↦ a i s ω) (Ioc 0 T) timeMeasure
  noise : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j)
  eq_integral : ∀ᵐ ω ∂μ, ∀ t ≤ T, ∀ i, X i t ω = y i ω + ∫ s in Ioc 0 t, a i s ω ∂timeMeasure
    + ∑ j, localItoMod (hB.filtered j) (noise i j) t ω

/-- The process with given bounded predictable coefficients is an Itô process. -/
private theorem isItoSystem_localState (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : ∀ i, Measurable[ℱ 0] (y i)) {M : ℝ}
    (ha : ∀ i, IsStronglyPredictable ℱ (a i)) (haM : ∀ i t ω, |a i t ω| ≤ M)
    (hb : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j)) :
    IsItoSystem hB T y a b (localState hB y a hb) := by
  have hi (i : ι) (ω : Ω) (t : ℝ≥0) : IntegrableOn (fun r ↦ a i r ω) (Ioc 0 t) timeMeasure :=
    Measure.integrableOn_of_bounded (M := M) (by rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
      (((ha i).mono ℱ.predictable_le_prod).comp_measurable
        measurable_prodMk_right).aestronglyMeasurable (ae_of_all _ fun r ↦ haM i r ω)
  refine ⟨fun i ↦ ?_, ha, ae_of_all _ fun ω i ↦ hi i ω T, hb, ae_of_all _ fun ω t _ i ↦ rfl⟩
  have hc (ω : Ω) : Continuous fun t ↦ driftPath (a i) t ω :=
    AdaptedDrift.continuous_driftPath_of_integrableOn (hi i ω)
  have h1 : IsStronglyPredictable ℱ (driftPath (a i)) :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous
      (AdaptedDrift.stronglyAdapted_driftPath_of_isStronglyProgressive (ha i).isStronglyProgressive)
      fun ω _ ↦ (hc ω).continuousWithinAt
  have h2 : IsStronglyPredictable ℱ fun _ ↦ y i :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous
      (fun t ↦ (hy i).stronglyMeasurable.mono (ℱ.mono (zero_le (a := t))))
      fun _ _ ↦ continuousWithinAt_const
  have h3 : IsStronglyPredictable ℱ
      fun t ω ↦ ∑ j, localItoMod (hB.filtered j) (hb i j) t ω :=
    Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      localItoMod_isStronglyPredictable (hB.filtered j) (hBc j) (hb i j)
  exact (h2.add h1).add h3

omit [IsProbabilityMeasure μ] in
/-- The integrands `∂ᵢf(s, X_s) bᵢⱼ` of Itô's formula, for a bounded derivative. -/
private theorem pathwiseSquareIntegrable_gradient [Finite ι] {C : ℝ}
    (hX : ∀ i, IsStronglyPredictable ℱ (X i))
    {u : ℝ × (ι → ℝ) → ℝ} (hu : Continuous u) (huC : ∀ p, |u p| ≤ C) {σ : ℝ≥0 → Ω → ℝ}
    (hσ : PathwiseSquareIntegrable ℱ T σ) :
    PathwiseSquareIntegrable ℱ T fun s ω ↦ u ((s : ℝ), fun k ↦ X k s ω) * σ s ω := by
  refine (hσ.const_mul C).of_abs_le ?_ fun t ω ↦ ?_
  · refine StronglyMeasurable.mul ?_ hσ.predictable
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (hu.measurable.comp
      ((measurable_coe_nnreal_real.comp (WienerIntegralIto.measurable_fst_predictable ℱ)).prodMk
      (Measurable.of_eval fun k ↦ (hX k).measurable))).stronglyMeasurable
  · rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right ((huC _).trans (le_abs_self C)) (abs_nonneg _)

variable [Fintype ι] [DecidableEq ι] {f f_t : ℝ × (ι → ℝ) → ℝ} {f_x : ι → ℝ × (ι → ℝ) → ℝ}
  {f_xx : ι → ι → ℝ × (ι → ℝ) → ℝ} {C : ℝ}

/-- Itô's formula for `f(t, X_t)`, as a property of an Itô process. -/
private def Formula (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (y : ι → Ω → ℝ)
    (a : ι → ℝ≥0 → Ω → ℝ) (b : ι → J → ℝ≥0 → Ω → ℝ) (X : ι → ℝ≥0 → Ω → ℝ)
    (f f_t : ℝ × (ι → ℝ) → ℝ) (f_x : ι → ℝ × (ι → ℝ) → ℝ) (f_xx : ι → ι → ℝ × (ι → ℝ) → ℝ)
    (hg : ∀ i j, PathwiseSquareIntegrable ℱ T
      fun s ω ↦ f_x i ((s : ℝ), fun k ↦ X k s ω) * b i j s ω) : Prop :=
  ∀ᵐ ω ∂μ, ∀ t ≤ T, f ((t : ℝ), fun k ↦ X k t ω) = f (0, fun k ↦ y k ω)
    + ∫ s in Ioc 0 t, itoDriftND f_t f_x f_xx ((s : ℝ), fun k ↦ X k s ω) (fun i ↦ a i s ω)
        (fun i j ↦ b i j s ω) ∂timeMeasure
    + ∑ i, ∑ j, localItoMod (hB.filtered j) (hg i j) t ω

omit [DecidableEq ι] in
/-- The bound of the drift in Itô's formula by the bounds of its parts. -/
private theorem abs_itoDriftND_le {p : ℝ × (ι → ℝ)} {α : ι → ℝ} {β : ι → J → ℝ} {A G : ℝ}
    (hC : |f_t p| ≤ C ∧ (∀ i, |f_x i p| ≤ C) ∧ ∀ i k, |f_xx i k p| ≤ C) (hα : ∀ i, |α i| ≤ A)
    (hβ : ∀ i j, |β i j| ≤ G) :
    |itoDriftND f_t f_x f_xx p α β| ≤ C + ∑ _i : ι, C * A
      + (1 / 2) * ∑ _i : ι, ∑ _k : ι, C * ∑ _m : J, G ^ 2 := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC.1
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hC.1
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)))) ?_)
  · rw [abs_mul]
    exact mul_le_mul (hC.2.1 i) (hα i) (abs_nonneg _) hC0
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k _ ↦ ?_))) (by norm_num)
    rw [abs_mul]
    refine mul_le_mul (hC.2.2 i k) ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun m _ ↦ ?_)) (abs_nonneg _) hC0
    rw [abs_mul, sq]
    exact mul_le_mul (hβ i m) (hβ k m) (abs_nonneg _) ((abs_nonneg _).trans (hβ i m))

omit [DecidableEq ι] in
private theorem measurable_itoDriftND {S : Type*} [MeasurableSpace S] {p : S → ℝ × (ι → ℝ)}
    {α : ι → S → ℝ} {β : ι → J → S → ℝ} (ht : Measurable f_t) (hx : ∀ i, Measurable (f_x i))
    (hxx : ∀ i k, Measurable (f_xx i k)) (hp : Measurable p) (hα : ∀ i, Measurable (α i))
    (hβ : ∀ i j, Measurable (β i j)) :
    Measurable fun s ↦ itoDriftND f_t f_x f_xx (p s) (fun i ↦ α i s) (fun i j ↦ β i j s) :=
  ((ht.comp hp).add (Finset.measurable_fun_sum _ fun i _ ↦ ((hx i).comp hp).mul (hα i))).add
    (measurable_const.mul (Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _
      fun k _ ↦ ((hxx i k).comp hp).mul (Finset.measurable_fun_sum _ fun m _ ↦
        (hβ i m).mul (hβ k m))))

/-- **Passage to the limit in Itô's formula.** Let the coefficients of Itô processes converge at
almost every time on almost every path, the drifts dominated by a pathwise integrable process and
the noise coefficients by an element of `L²(dt ⊗ P)`. If Itô's formula with bounded continuous
derivatives holds for each of them, it holds for the process with the limit coefficients. -/
private theorem formula_of_tendsto (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hf : HasC12On f f_t f_x f_xx univ)
    (hC : ∀ p, |f_t p| ≤ C ∧ (∀ i, |f_x i p| ≤ C) ∧ ∀ i k, |f_xx i k p| ≤ C)
    {a' : ℕ → ι → ℝ≥0 → Ω → ℝ} {b' : ℕ → ι → J → ℝ≥0 → Ω → ℝ} {X' : ℕ → ι → ℝ≥0 → Ω → ℝ}
    (h' : ∀ n, IsItoSystem hB T y (a' n) (b' n) (X' n)) (h : IsItoSystem hB T y a b X)
    {A G : ℝ≥0 → Ω → ℝ} (hA : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ A s ω) (Ioc 0 T) timeMeasure)
    (haA : ∀ n i t ω, |a' n i t ω| ≤ A t ω) (hGp : PathwiseSquareIntegrable ℱ T G)
    (hG : MemLp (Function.uncurry G) 2 (trimMeasureT (μ := μ) T ℱ))
    (hbG : ∀ n i j t ω, |b' n i j t ω| ≤ G t ω)
    (hla : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ∀ i, Tendsto (fun n ↦ a' n i s ω) atTop (𝓝 (a i s ω)))
    (hlb : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ∀ i j,
      Tendsto (fun n ↦ b' n i j s ω) atTop (𝓝 (b i j s ω)))
    (hF : ∀ n, Formula hB T y (a' n) (b' n) (X' n) f f_t f_x f_xx fun i j ↦
      pathwiseSquareIntegrable_gradient (h' n).predictable
        (continuousOn_univ.1 (hf.continuousOn_space i)) (fun p ↦ (hC p).2.1 i)
        ((h' n).noise i j)) :
    Formula hB T y a b X f f_t f_x f_xx fun i j ↦
      pathwiseSquareIntegrable_gradient h.predictable
        (continuousOn_univ.1 (hf.continuousOn_space i)) (fun p ↦ (hC p).2.1 i) (h.noise i j) := by
  have hfc := continuousOn_univ.1 hf.continuousOn
  have hftc := continuousOn_univ.1 hf.continuousOn_time
  have hfxc (i : ι) := continuousOn_univ.1 (hf.continuousOn_space i)
  have hfxxc (i k : ι) := continuousOn_univ.1 (hf.continuousOn_space_space i k)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (0, 0)).1
  have hle {t : ℝ≥0} (ht : t ≤ T) :
      timeMeasure.restrict (Ioc 0 t) ≤ timeMeasureT T :=
    Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl
  -- the processes converge at all times, along a subsequence
  obtain ⟨ns, hns, hN⟩ := exists_subseq_tendstoUniformlyOn_localItoMod (κ := ι × J)
    (W := fun p ↦ B p.2) (fun p ↦ hB.filtered p.2) (fun p ↦ hBc p.2)
    (σ := fun p n ↦ b' n p.1 p.2) (σ₀ := fun p ↦ b p.1 p.2)
    (fun p n ↦ (h' n).noise p.1 p.2) (fun p ↦ h.noise p.1 p.2) hG
    (fun p n ↦ hbG n p.1 p.2) fun p ↦ hlb.mono fun ω hω ↦ hω.mono fun s hs ↦ hs p.1 p.2
  have hXlim : ∀ᵐ ω ∂μ, ∀ t ≤ T, Tendsto (fun n ↦ ((t : ℝ), fun k ↦ X' (ns n) k t ω)) atTop
      (𝓝 ((t : ℝ), fun k ↦ X k t ω)) := by
    filter_upwards [hN, hla, hA, h.eq_integral, ae_all_iff.2 fun n ↦ (h' n).eq_integral]
      with ω h1 h2 h3 h4 h5 t ht
    refine tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.2 fun i ↦ ?_)
    simp only [h4 t ht i, fun n ↦ h5 (ns n) t ht i]
    refine (tendsto_const_nhds.add ?_).add (tendsto_finsetSum _ fun j _ ↦
      (h1 (i, j)).tendsto_at ⟨zero_le, ht⟩)
    refine (tendsto_integral_of_dominated_convergence (fun s ↦ A s ω)
      (fun n ↦ (IsStronglyPredictable.measurable_path ((h' n).drift i) ω).aestronglyMeasurable)
      (h3.mono_set (Ioc_subset_Ioc_right ht)) (fun n ↦ ae_of_all _ fun s ↦ haA n i s ω)
      (by filter_upwards [ae_mono (hle ht) h2] with s hs using hs i)).comp hns.tendsto_atTop
  -- the gradient terms converge, along a further subsequence
  obtain ⟨ms, hms, hM⟩ := exists_subseq_tendstoUniformlyOn_localItoMod (κ := ι × J)
    (W := fun p ↦ B p.2) (fun p ↦ hB.filtered p.2) (fun p ↦ hBc p.2)
    (G := fun t ω ↦ C * G t ω)
    (fun p n ↦ pathwiseSquareIntegrable_gradient (h' (ns n)).predictable (hfxc p.1)
      (fun q ↦ (hC q).2.1 p.1) ((h' (ns n)).noise p.1 p.2))
    (fun p ↦ pathwiseSquareIntegrable_gradient h.predictable (hfxc p.1)
      (fun q ↦ (hC q).2.1 p.1) (h.noise p.1 p.2)) (hG.const_mul C)
    (fun p n t ω ↦ by
      rw [abs_mul]
      exact mul_le_mul ((hC _).2.1 _) (hbG _ _ _ _ _) (abs_nonneg _) hC0)
    fun p ↦ by
      filter_upwards [hXlim, hlb] with ω h1 h2
      filter_upwards [h2, ae_restrict_mem measurableSet_Ioc] with s h3 hs
      exact (((hfxc p.1).tendsto _).comp (h1 s hs.2)).mul ((h3 p.1 p.2).comp hns.tendsto_atTop)
  filter_upwards [hXlim, hM, hla, hlb, hA, ae_all_iff.2 hF] with ω h1 h2 h3 h4 h5 h6 t ht
  have hsub : Tendsto (fun n ↦ ns (ms n)) atTop atTop := hns.tendsto_atTop.comp hms.tendsto_atTop
  have hD : Tendsto (fun n ↦ ∫ s in Ioc 0 t, itoDriftND f_t f_x f_xx
      ((s : ℝ), fun k ↦ X' (ns (ms n)) k s ω) (fun i ↦ a' (ns (ms n)) i s ω)
      (fun i j ↦ b' (ns (ms n)) i j s ω) ∂timeMeasure) atTop
      (𝓝 (∫ s in Ioc 0 t, itoDriftND f_t f_x f_xx ((s : ℝ), fun k ↦ X k s ω) (fun i ↦ a i s ω)
        (fun i j ↦ b i j s ω) ∂timeMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun s ↦ C + ∑ _i : ι, C * A s ω
      + (1 / 2) * ∑ _i : ι, ∑ _k : ι, C * ∑ _m : J, G s ω ^ 2) (fun n ↦ ?_) ?_
      (fun n ↦ ae_of_all _ fun s ↦ ?_) ?_
    · exact (measurable_itoDriftND hftc.measurable (fun i ↦ (hfxc i).measurable)
        (fun i k ↦ (hfxxc i k).measurable) (measurable_coe_nnreal_real.prodMk
          (Measurable.of_eval fun k ↦
            IsStronglyPredictable.measurable_path ((h' (ns (ms n))).predictable k) ω))
        (fun i ↦ IsStronglyPredictable.measurable_path ((h' (ns (ms n))).drift i) ω) fun i j ↦
          IsStronglyPredictable.measurable_path
            ((h' (ns (ms n))).noise i j).predictable ω).aestronglyMeasurable
    · have hG2 : IntegrableOn (fun s ↦ G s ω ^ 2) (Ioc 0 t) timeMeasure :=
        (hGp.integrable_sq ω).mono_measure (hle ht)
      have hA' := h5.mono_set (Ioc_subset_Ioc_right ht)
      have hc : IntegrableOn (fun _ ↦ C) (Ioc 0 t) timeMeasure :=
        integrableOn_const (by rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
      exact (hc.add (integrable_finsetSum _ fun _ _ ↦ hA'.const_mul C)).add
        ((integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
          (integrable_finsetSum _ fun _ _ ↦ hG2).const_mul C).const_mul _)
    · exact abs_itoDriftND_le (hC _) (fun i ↦ haA _ i s ω) fun i j ↦ hbG _ i j s ω
    · filter_upwards [ae_mono (hle ht) h3, ae_mono (hle ht) h4, ae_restrict_mem measurableSet_Ioc]
        with s hs1 hs2 hs
      have hz := (h1 s (hs.2.trans ht)).comp hms.tendsto_atTop
      exact (((hftc.tendsto _).comp hz).add (tendsto_finsetSum _ fun i _ ↦
        (((hfxc i).tendsto _).comp hz).mul ((hs1 i).comp hsub))).add
          (tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun k _ ↦
            (((hfxxc i k).tendsto _).comp hz).mul (tendsto_finsetSum _ fun m _ ↦
              ((hs2 i m).comp hsub).mul ((hs2 k m).comp hsub))))
  refine tendsto_nhds_unique
    ((hfc.tendsto _).comp ((h1 t ht).comp hms.tendsto_atTop)) ?_
  refine (((tendsto_const_nhds.add hD).add (tendsto_finsetSum _ fun i _ ↦
    tendsto_finsetSum _ fun j _ ↦ (h2 (i, j)).tendsto_at ⟨zero_le, ht⟩))).congr fun n ↦ ?_
  exact (h6 _ t ht).symm

/-- Itô's formula for bounded predictable coefficients. -/
private theorem formula_of_bounded (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hf : HasC12On f f_t f_x f_xx univ)
    (hC : ∀ p, |f_t p| ≤ C ∧ (∀ i, |f_x i p| ≤ C) ∧ ∀ i k, |f_xx i k p| ≤ C)
    (hy : ∀ i, Measurable[ℱ 0] (y i)) (h : IsItoSystem hB T y a b X) {M : ℝ}
    (haM : ∀ i t ω, |a i t ω| ≤ M) (hbM : ∀ i j t ω, |b i j t ω| ≤ M) :
    Formula hB T y a b X f f_t f_x f_xx fun i j ↦
      pathwiseSquareIntegrable_gradient h.predictable
        (continuousOn_univ.1 (hf.continuousOn_space i)) (fun p ↦ (hC p).2.1 i) (h.noise i j) := by
  choose a' ha'a ha'c ha'M ha'l using fun i ↦ exists_continuous_adapted_approx (h.drift i) (haM i)
  choose b' hb'a hb'c hb'M hb'l using fun i j ↦
    exists_continuous_adapted_approx (h.noise i j).predictable (hbM i j)
  have hL (n : ℕ) (i : ι) (j : J) : PathwiseSquareIntegrable ℱ T (b' i j n) :=
    PathwiseSquareIntegrable.ofContinuous (hb'a i j n) (hb'c i j n)
  have hap (n : ℕ) (i : ι) : IsStronglyPredictable ℱ (a' i n) :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous (ha'a i n)
      fun ω _ ↦ (ha'c i n ω).continuousWithinAt
  have hX' (n : ℕ) := isItoSystem_localState hB hBc hy (hap n) (fun i ↦ ha'M i n) (hL n)
  have hM : PathwiseSquareIntegrable ℱ T fun _ _ ↦ M :=
    PathwiseSquareIntegrable.ofContinuous (fun _ ↦ stronglyMeasurable_const)
      fun _ ↦ continuous_const
  refine formula_of_tendsto hB hBc hf hC (a' := fun n i ↦ a' i n) (b' := fun n i j ↦ b' i j n)
    hX' h (A := fun _ _ ↦ M) (G := fun _ _ ↦ M)
    (ae_of_all _ fun ω ↦ integrableOn_const (by rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top))
    (fun n i ↦ ha'M i n) hM (memLp_const M) (fun n i j ↦ hb'M i j n)
    (ae_of_all _ fun ω ↦ ae_restrict_of_ae (ae_all_iff.2 fun i ↦ ha'l i ω))
    (ae_of_all _ fun ω ↦ ae_restrict_of_ae (ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      hb'l i j ω)) fun n ↦ ?_
  exact ito_formula_localState_c12 h0 hB hBc hy (fun i ↦ ha'a i n) (fun i ↦ ha'c i n)
    (fun i j ↦ hb'a i j n) (fun i j ↦ hb'c i j n) hf _ (ae_of_all _ fun ω i j s _ ↦ rfl)

/-- Itô's formula for a test function with bounded derivatives, an integrable predictable drift and
noise coefficients in `L²(dt ⊗ P)`, on a filtration that knows the null sets. -/
private theorem formula_of_memLp_aux (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hf : HasC12On f f_t f_x f_xx univ)
    (hC : ∀ p, |f_t p| ≤ C ∧ (∀ i, |f_x i p| ≤ C) ∧ ∀ i k, |f_xx i k p| ≤ C)
    (hy : ∀ i, Measurable[ℱ 0] (y i)) (h : IsItoSystem hB T y a b X)
    (hb : ∀ i j, MemLp (Function.uncurry (b i j)) 2 (trimMeasureT (μ := μ) T ℱ)) :
    Formula hB T y a b X f f_t f_x f_xx fun i j ↦
      pathwiseSquareIntegrable_gradient h.predictable
        (continuousOn_univ.1 (hf.continuousOn_space i)) (fun p ↦ (hC p).2.1 i) (h.noise i j) := by
  have hcl {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyPredictable ℱ u) (n : ℕ) :
      IsStronglyPredictable ℱ fun t ω ↦ clampAt n (u t ω) :=
    (continuous_clampAt n).comp_stronglyMeasurable hu
  have hlim (x : ℝ) : Tendsto (fun n : ℕ ↦ clampAt n x) atTop (𝓝 x) := by
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (clampAt_eq (hN.trans (Nat.cast_le.2 hn))).symm
  have hL (n : ℕ) (i : ι) (j : J) : PathwiseSquareIntegrable ℱ T fun t ω ↦ clampAt n (b i j t ω) :=
    (h.noise i j).of_abs_le (hcl (h.noise i j).predictable n)
      fun t ω ↦ abs_clampAt_le_abs n.cast_nonneg _
  have hX' (n : ℕ) := isItoSystem_localState hB hBc hy (a := fun i t ω ↦ clampAt n (a i t ω))
    (fun i ↦ hcl (h.drift i) n) (fun i t ω ↦ abs_clampAt_le n.cast_nonneg _) (hL n)
  have hG := PathwiseSquareIntegrable.sum_abs (fun p : ι × J ↦ h.noise p.1 p.2)
  refine formula_of_tendsto hB hBc hf hC hX' h (A := fun t ω ↦ ∑ i, |a i t ω|)
    (G := fun t ω ↦ ∑ p : ι × J, |b p.1 p.2 t ω|) ?_ (fun n i t ω ↦ ?_) hG
    (memLp_finsetSum _ fun p _ ↦ (hb p.1 p.2).abs) (fun n i j t ω ↦ ?_)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s i ↦ hlim _)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s i j ↦ hlim _) fun n ↦
      formula_of_bounded h0 hB hBc hf hC hy (hX' n) (M := n)
        (fun i t ω ↦ abs_clampAt_le n.cast_nonneg _)
        fun i j t ω ↦ abs_clampAt_le n.cast_nonneg _
  · filter_upwards [h.integrableOn_drift] with ω hω
    exact integrable_finsetSum _ fun i _ ↦ (hω i).abs
  · exact (abs_clampAt_le_abs n.cast_nonneg _).trans
      (Finset.single_le_sum (f := fun i ↦ |a i t ω|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  · exact (abs_clampAt_le_abs n.cast_nonneg _).trans (Finset.single_le_sum
      (f := fun p : ι × J ↦ |b p.1 p.2 t ω|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (i, j)))

omit [Fintype ι] [DecidableEq ι] in
/-- An Itô process stays one in a larger filtration for which the noise is still Brownian. -/
private theorem IsItoSystem.mono_filtration {𝒢 : Filtration ℝ≥0 mΩ} (hle : ∀ t, ℱ t ≤ 𝒢 t)
    {hB : IsBrownianFamily B ℱ μ} (hB' : IsBrownianFamily B 𝒢 μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h : IsItoSystem hB T y a b X) [Countable ι] :
    IsItoSystem hB' T y a b X where
  predictable i := CommonLift.predictable_mono hle (h.predictable i)
  drift i := CommonLift.predictable_mono hle (h.drift i)
  integrableOn_drift := h.integrableOn_drift
  noise i j := (h.noise i j).mono_filtration hle
  eq_integral := by
    filter_upwards [h.eq_integral, ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      localItoMod_eq_of_le_filtration hle (hB.filtered j) (hB'.filtered j) (hBc j) (h.noise i j)
        ((h.noise i j).mono_filtration hle)] with ω h1 h2 t ht i
    simp only [h1 t ht i, h2 _ _ t ht]

/-- **Itô's formula for predictable coefficients in `L²`.** The drift is predictable and integrable
on almost every path, the noise coefficients are in `L²(dt ⊗ P)`, the derivatives of the test
function are bounded. No condition on the filtration. -/
private theorem formula_of_memLp (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hf : HasC12On f f_t f_x f_xx univ)
    (hC : ∀ p, |f_t p| ≤ C ∧ (∀ i, |f_x i p| ≤ C) ∧ ∀ i k, |f_xx i k p| ≤ C)
    (hy : ∀ i, Measurable[ℱ 0] (y i)) (h : IsItoSystem hB T y a b X)
    (hb : ∀ i j, MemLp (Function.uncurry (b i j)) 2 (trimMeasureT (μ := μ) T ℱ)) :
    Formula hB T y a b X f f_t f_x f_xx fun i j ↦
      pathwiseSquareIntegrable_gradient h.predictable
        (continuousOn_univ.1 (hf.continuousOn_space i)) (fun p ↦ (hC p).2.1 i) (h.noise i j) := by
  have hle (t : ℝ≥0) : ℱ t ≤ nullAugmentation ℱ μ t := le_sup_left
  have h' := h.mono_filtration hle hB.nullAugmentation hBc
  have hb' (i : ι) (j : J) : MemLp (Function.uncurry (b i j)) 2
      (trimMeasureT (μ := μ) T (nullAugmentation ℱ μ)) :=
    by
    have hp := (h.noise i j).predictable
    have hp' := CommonLift.predictable_mono hle hp
    have := memLp_iff.1 (hb i j)
    rw [trimMeasureT, eLpNorm_trim _ hp] at this
    rwa [memLp_iff, trimMeasureT, eLpNorm_trim _ hp']
  filter_upwards [formula_of_memLp_aux (le_sup_right : nullsAlg mΩ μ ≤ nullAugmentation ℱ μ 0)
    hB.nullAugmentation hBc hf hC (fun i ↦ (hy i).mono (hle 0) le_rfl) h' hb',
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ localItoMod_eq_of_le_filtration hle (hB.filtered j)
      (hB.nullAugmentation.filtered j) (hBc j)
      (pathwiseSquareIntegrable_gradient h.predictable
        (continuousOn_univ.1 (hf.continuousOn_space i)) (fun p ↦ (hC p).2.1 i) (h.noise i j))
      (pathwiseSquareIntegrable_gradient h'.predictable
        (continuousOn_univ.1 (hf.continuousOn_space i)) (fun p ↦ (hC p).2.1 i) (h'.noise i j))]
    with ω h1 h2 t ht
  simp only [h1 t ht, h2 _ _ t ht]

/-- A function of class `C^{1,2}` on an open set agrees near each point of a compact subset with one
that is of this class everywhere and has bounded derivatives. -/
private theorem exists_bounded_extension {ι : Type*} [Finite ι] [DecidableEq ι]
    {f f_t : ℝ × (ι → ℝ) → ℝ} {f_x : ι → ℝ × (ι → ℝ) → ℝ} {f_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}
    {U K : Set (ℝ × (ι → ℝ))} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hf : HasC12On f f_t f_x f_xx U) :
    ∃ (F F_t : ℝ × (ι → ℝ) → ℝ) (F_x : ι → ℝ × (ι → ℝ) → ℝ) (F_xx : ι → ι → ℝ × (ι → ℝ) → ℝ)
      (C : ℝ), HasC12On F F_t F_x F_xx univ ∧
      (∀ p, |F_t p| ≤ C ∧ (∀ i, |F_x i p| ≤ C) ∧ ∀ i k, |F_xx i k p| ≤ C) ∧
      ∀ p ∈ K, F p = f p ∧ F_t p = f_t p ∧ (∀ i, F_x i p = f_x i p) ∧
        ∀ i k, F_xx i k p = f_xx i k p := by
  have := Fintype.ofFinite ι
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := (2 : ℕ∞)) (modelWithCornersSelf ℝ (ℝ × (ι → ℝ))) hK.isClosed hKL
  have hχ : ContDiff ℝ 2 χ := χ.contMDiff.contDiff
  -- derivatives of the cutoff
  let e (i : ι) : ℝ × (ι → ℝ) := (0, Pi.single i 1)
  let D (v : ℝ × (ι → ℝ)) (p : ℝ × (ι → ℝ)) : ℝ := fderiv ℝ χ p v
  have hDC (v : ℝ × (ι → ℝ)) : ContDiff ℝ 1 (D v) :=
    (hχ.fderiv_right one_add_one_eq_two.le).clm_apply contDiff_const
  have hχd (v p) : HasLineDerivAt ℝ χ (D v p) p v :=
    ((hχ.differentiable two_ne_zero) p).hasFDerivAt.hasLineDerivAt v
  have hDd (v w p) : HasLineDerivAt ℝ (D v) (fderiv ℝ (D v) p w) p w :=
    (((hDC v).differentiable one_ne_zero) p).hasFDerivAt.hasLineDerivAt w
  have hO : IsOpen Lᶜ := hL.isClosed.isOpen_compl
  have hχ0 {p : ℝ × (ι → ℝ)} (hp : p ∉ L) : (χ : ℝ × (ι → ℝ) → ℝ) =ᶠ[𝓝 p] fun _ ↦ 0 := by
    filter_upwards [hO.mem_nhds hp] with z hz using h0 z hz
  have hD0 (v) {p : ℝ × (ι → ℝ)} (hp : p ∉ L) : D v =ᶠ[𝓝 p] fun _ ↦ 0 := by
    filter_upwards [hO.mem_nhds hp] with z hz
    simp [D, (hχ0 hz).fderiv_eq]
  have hDD0 (v w) {p : ℝ × (ι → ℝ)} (hp : p ∉ L) : fderiv ℝ (D v) p w = 0 := by
    simp [(hD0 v hp).fderiv_eq]
  -- a product of a function supported in `L` with one that is good on `U`
  have hcont {u v : ℝ × (ι → ℝ) → ℝ} (hu : Continuous u) (hu0 : ∀ p ∉ L, u p = 0)
      (hv : ContinuousOn v U) : Continuous fun p ↦ u p * v p := by
    refine continuous_iff_continuousAt.2 fun p ↦ ?_
    by_cases hp : p ∈ U
    · exact hu.continuousAt.mul (hv.continuousAt (hU.mem_nhds hp))
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hO.mem_nhds fun h ↦ hp (hLU h)] with z hz
      rw [hu0 z hz, zero_mul]
  have hbdd {u v : ℝ × (ι → ℝ) → ℝ} (hu : Continuous u) (hu0 : ∀ p ∉ L, u p = 0)
      (hv : ContinuousOn v U) : ∃ C, ∀ p, |u p * v p| ≤ C := by
    obtain ⟨C, hC⟩ := (hcont hu hu0 hv).bounded_above_of_compact_support
      (HasCompactSupport.intro hL fun p hp ↦ by rw [hu0 p hp, zero_mul])
    exact ⟨C, hC⟩
  have hconst (p w : ℝ × (ι → ℝ)) : HasLineDerivAt ℝ (fun _ ↦ (0 : ℝ)) 0 p w :=
    hasDerivAt_const _ _
  have hline {u v u' v' : ℝ × (ι → ℝ) → ℝ} {w : ℝ × (ι → ℝ)}
      (hu : ∀ p, HasLineDerivAt ℝ u (u' p) p w) (hu0 : ∀ p ∉ L, u =ᶠ[𝓝 p] fun _ ↦ 0)
      (hv : ∀ p ∈ U, HasLineDerivAt ℝ v (v' p) p w) (p : ℝ × (ι → ℝ)) :
      HasLineDerivAt ℝ (fun p ↦ u p * v p) (u' p * v p + u p * v' p) p w := by
    by_cases hp : p ∈ U
    · have := HasDerivAt.fun_mul (hu p) (hv p hp)
      simp only [zero_smul, add_zero] at this
      exact this
    · have hpL : p ∉ L := fun h ↦ hp (hLU h)
      have hz : (fun p ↦ u p * v p) =ᶠ[𝓝 p] fun _ ↦ 0 := by
        filter_upwards [hu0 p hpL] with z hz
        rw [hz, zero_mul]
      have h1 : u' p = 0 := (hu p).unique
        ((hconst p w).congr_of_eventuallyEq (hu0 p hpL))
      rw [h1, (hu0 p hpL).eq_of_nhds, zero_mul, zero_mul, add_zero]
      exact (hconst p w).congr_of_eventuallyEq hz
  have cχ := hχ.continuous
  have cD (v) := (hDC v).continuous
  have cDD (v w) : Continuous fun p ↦ fderiv ℝ (D v) p w :=
    ((hDC v).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have zχ (p) (hp : p ∉ L) := (hχ0 hp).eq_of_nhds
  have zD (v p) (hp : p ∉ L) := (hD0 v hp).eq_of_nhds
  have cf := hf.continuousOn
  let F : ℝ × (ι → ℝ) → ℝ := fun p ↦ χ p * f p
  let F_t : ℝ × (ι → ℝ) → ℝ := fun p ↦ D (1, 0) p * f p + χ p * f_t p
  let F_x : ι → ℝ × (ι → ℝ) → ℝ := fun i p ↦ D (e i) p * f p + χ p * f_x i p
  let F_xx : ι → ι → ℝ × (ι → ℝ) → ℝ := fun i k p ↦
    (fderiv ℝ (D (e i)) p (e k) * f p + D (e i) p * f_x k p)
      + (D (e k) p * f_x i p + χ p * f_xx i k p)
  have hFd : HasC12On F F_t F_x F_xx univ :=
    { time := fun p _ ↦ hline (hχd _) (fun p ↦ hχ0)
        (fun p hp ↦ hf.time p (by rwa [hU.interior_eq])) p
      space := fun i p _ ↦ hline (hχd _) (fun p ↦ hχ0) (hf.space i) p
      space_space := fun i k p _ ↦ HasDerivAt.add
        (hline (hDd (e i) (e k)) (fun p ↦ hD0 (e i)) (hf.space k) p)
        (hline (hχd (e k)) (fun p ↦ hχ0) (hf.space_space i k) p)
      continuousOn := (hcont cχ zχ cf).continuousOn
      continuousOn_time :=
        ((hcont (cD _) (zD _) cf).add (hcont cχ zχ hf.continuousOn_time)).continuousOn
      continuousOn_space := fun i ↦
        ((hcont (cD _) (zD _) cf).add (hcont cχ zχ (hf.continuousOn_space i))).continuousOn
      continuousOn_space_space := fun i k ↦
        (((hcont (cDD _ _) (fun p ↦ hDD0 _ _) cf).add
          (hcont (cD _) (zD _) (hf.continuousOn_space k))).add
          ((hcont (cD _) (zD _) (hf.continuousOn_space i)).add
            (hcont cχ zχ (hf.continuousOn_space_space i k)))).continuousOn }
  obtain ⟨c1, h1'⟩ := hbdd (cD (1, 0)) (zD _) cf
  obtain ⟨c2, h2'⟩ := hbdd cχ zχ hf.continuousOn_time
  choose c3 h3' using fun i ↦ hbdd (cD (e i)) (zD _) cf
  choose c4 h4' using fun i ↦ hbdd cχ zχ (hf.continuousOn_space i)
  choose c5 h5' using fun i k ↦ hbdd (cDD (e i) (e k)) (fun p ↦ hDD0 _ _) cf
  choose c6 h6' using fun i k ↦ hbdd (cD (e i)) (zD _) (hf.continuousOn_space k)
  choose c7 h7' using fun i k ↦ hbdd cχ zχ (hf.continuousOn_space_space i k)
  obtain ⟨M, hM⟩ : ∃ M, c1 + c2 ≤ M ∧ (∀ i, c3 i + c4 i ≤ M) ∧
      ∀ i k, (c5 i k + c6 i k) + (c6 k i + c7 i k) ≤ M := by
    obtain ⟨m1, hm1⟩ := (Set.finite_range fun i ↦ c3 i + c4 i).bddAbove
    obtain ⟨m2, hm2⟩ := (Set.finite_range fun p : ι × ι ↦
      (c5 p.1 p.2 + c6 p.1 p.2) + (c6 p.2 p.1 + c7 p.1 p.2)).bddAbove
    exact ⟨max (c1 + c2) (max m1 m2), le_max_left _ _,
      fun i ↦ (hm1 ⟨i, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
      fun i k ↦ (hm2 ⟨(i, k), rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  refine ⟨F, F_t, F_x, F_xx, M, hFd, fun p ↦ ⟨?_, fun i ↦ ?_, fun i k ↦ ?_⟩, fun p hp ↦ ?_⟩
  · exact (abs_add_le _ _).trans ((add_le_add (h1' p) (h2' p)).trans hM.1)
  · exact (abs_add_le _ _).trans ((add_le_add (h3' i p) (h4' i p)).trans (hM.2.1 i))
  · exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (h5' i k p)
      (h6' i k p))) ((abs_add_le _ _).trans (add_le_add (h6' k i p) (h7' i k p)))).trans
        (hM.2.2 i k))
  · have hp1 : (χ : ℝ × (ι → ℝ) → ℝ) =ᶠ[𝓝 p] fun _ ↦ 1 := h1.filter_mono (nhds_le_nhdsSet hp)
    have hDz (v) : D v =ᶠ[𝓝 p] fun _ ↦ 0 := by
      filter_upwards [hp1.eventuallyEq_nhds] with z hz
      simp [D, hz.fderiv_eq]
    have e1 := hp1.eq_of_nhds
    have e2 (v) := (hDz v).eq_of_nhds
    have e3 (v w) : fderiv ℝ (D v) p w = 0 := by simp [(hDz v).fderiv_eq]
    simp [F, F_t, F_x, F_xx, e1, e2, e3]

end Bounded

/-! ### Up to a stopping time, on an open set -/

section Until

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
variable {ι J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
  {y : ι → Ω → ℝ} {a : ι → ℝ≥0 → Ω → ℝ} {b : ι → J → ℝ≥0 → Ω → ℝ} {X : ι → ℝ≥0 → Ω → ℝ}

omit mΩ in
/-- The time integral of a rate that is cut off at `τ` is the stopped time integral. -/
private theorem setIntegral_stopFactor_mul (τ : Ω → ℝ≥0) (u : ℝ≥0 → ℝ) (t : ℝ≥0) (ω : Ω) :
    ∫ s in Ioc 0 t, stopFactor τ (s, ω) * u s ∂timeMeasure
      = ∫ s in Ioc 0 (min t (τ ω)), u s ∂timeMeasure := by
  have h (s : ℝ≥0) : stopFactor τ (s, ω) * u s = (Iic (τ ω)).indicator u s := by
    by_cases hs : s ≤ τ ω <;> simp [stopFactor_apply, hs]
  simp only [h]
  rw [setIntegral_indicator measurableSet_Iic]
  congr 2
  ext s
  simp only [mem_inter_iff, mem_Ioc, mem_Iic, le_min_iff, and_assoc]

/-- `X` solves `dX^i = a^i dt + ∑ⱼ b^{ij} dBʲ`, `X₀ = y`, up to the random time `τ`; the
coefficients are predictable. Each path of `X` is continuous, the drift is integrable up to `τ` on
almost every path, and the equation holds almost surely at all times `t ≤ τ`. After `τ` nothing but
continuity is asked of `X`. -/
structure IsItoProcessUntil (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (τ : Ω → ℝ≥0)
    (y : ι → Ω → ℝ) (a : ι → ℝ≥0 → Ω → ℝ) (b : ι → J → ℝ≥0 → Ω → ℝ)
    (X : ι → ℝ≥0 → Ω → ℝ) : Prop where
  adapted : ∀ i, StronglyAdapted ℱ (X i)
  continuous : ∀ i ω, Continuous fun t ↦ X i t ω
  drift : ∀ i, IsStronglyPredictable ℱ (a i)
  integrableOn_drift : ∀ᵐ ω ∂μ, ∀ i, IntegrableOn (fun s ↦ a i s ω) (Ioc 0 (τ ω)) timeMeasure
  noise : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j)
  eq_integral : ∀ᵐ ω ∂μ, ∀ t ≤ τ ω, ∀ i, X i t ω = y i ω + ∫ s in Ioc 0 t, a i s ω ∂timeMeasure
    + ∑ j, localItoMod (hB.filtered j) (noise i j) t ω

/-- An Itô process, stopped before `τ`, is an Itô process on the whole horizon. -/
private theorem IsItoProcessUntil.stopped {hB : IsBrownianFamily B ℱ μ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {τ ρ : Ω → ℝ≥0}
    (h : IsItoProcessUntil hB T τ y a b X) (hρ : IsStop ℱ ρ) (hle : ∀ ω, ρ ω ≤ τ ω)
    [Countable ι] :
    IsItoSystem hB T y (fun i s ω ↦ stopFactor ρ (s, ω) * a i s ω)
      (fun i j s ω ↦ stopFactor ρ (s, ω) * b i j s ω) fun i t ω ↦ X i (min t (ρ ω)) ω where
  predictable i := by
    refine StronglyAdapted.isStronglyPredictable_of_leftContinuous (fun t ↦ ?_) fun ω _ ↦
      ((h.continuous i ω).comp (continuous_id.min continuous_const)).continuousWithinAt
    have hp : IsStronglyPredictable ℱ (X i) :=
      StronglyAdapted.isStronglyPredictable_of_leftContinuous (h.adapted i)
        fun ω _ ↦ (h.continuous i ω).continuousWithinAt
    have := (IsStronglyProgressive.stronglyAdapted_stoppedProcess hp.isStronglyProgressive
      hρ.isStoppingTime) t
    refine (congrArg (StronglyMeasurable[ℱ t]) (funext fun ω ↦ ?_)).mp this
    rw [stoppedProcess, ← WithTop.coe_min, coe_untopA]
  drift i := (measurable_stopFactor hρ).stronglyMeasurable.mul (h.drift i)
  integrableOn_drift := by
    filter_upwards [h.integrableOn_drift] with ω hω i
    have h1 : (fun s ↦ stopFactor ρ (s, ω) * a i s ω) = (Iic (ρ ω)).indicator fun s ↦ a i s ω := by
      ext s
      by_cases hs : s ≤ ρ ω <;> simp [stopFactor_apply, hs]
    rw [h1, IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic]
    exact (hω i).mono_set fun s hs ↦ ⟨hs.2.1, le_trans hs.1 (hle ω)⟩
  noise i j := (h.noise i j).stopFactor_mul hρ
  eq_integral := by
    filter_upwards [h.eq_integral, ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      localItoMod_stop (hB.filtered j) (hBc j) (h.noise i j)
        ((h.noise i j).stopFactor_mul hρ) hρ
        (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ rfl)] with ω h1 h2 t ht i
    rw [h1 _ ((min_le_right _ _).trans (hle ω)) i, setIntegral_stopFactor_mul]
    simp only [h2 _ _ t ht]

variable [Fintype ι] [DecidableEq ι] {f f_t : ℝ × (ι → ℝ) → ℝ} {f_x : ι → ℝ × (ι → ℝ) → ℝ}
  {f_xx : ι → ι → ℝ × (ι → ℝ) → ℝ} {C : ℝ}

/-- **Itô's formula in an open set of times and states, localised.** Let `f` be of class `C^{1,2}`
on the open set `U`, and let `X` solve `dX = a dt + b dB` with predictable coefficients up to the
stopping time `τ ≤ T`. Then there are stopping times `ρ n ≤ τ`, before the exit of `(t, X_t)` from
`U`, that eventually pass each time `t ≤ τ` up to which the path is in `U`. Up to `ρ n` Itô's
formula holds with integrands in `L²(dt ⊗ P)`: these are `∂ᵢf(s, X_s) bᵢⱼ`, cut off at `ρ n`. So the
stochastic terms are square integrable martingales. Nothing is asked of `f` at the boundary of `U`,
no moment of `X`, and nothing of the null sets. -/
theorem exists_localized_ito_formula (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {U : Set (ℝ × (ι → ℝ))} (hU : IsOpen U)
    (hf : HasC12On f f_t f_x f_xx U) (hy : ∀ i, Measurable[ℱ 0] (y i)) {τ : Ω → ℝ≥0}
    (hτ : IsStop ℱ τ) (hτT : ∀ ω, τ ω ≤ T) (h : IsItoProcessUntil hB T τ y a b X) :
    ∃ (ρ : ℕ → Ω → ℝ≥0) (G : ℕ → ι → J → ℝ≥0 → Ω → ℝ)
      (hG : ∀ n i j, PathwiseSquareIntegrable ℱ T (G n i j)),
      (∀ n, IsStop ℱ (ρ n)) ∧ (∀ n ω, ρ n ω ≤ τ ω) ∧
      (∀ n ω, 0 < ρ n ω → ∀ s ≤ ρ n ω, ((s : ℝ), fun k ↦ X k s ω) ∈ U) ∧
      (∀ ω, ∀ t ≤ τ ω, (∀ s ≤ t, ((s : ℝ), fun k ↦ X k s ω) ∈ U) → ∀ᶠ n in atTop, t ≤ ρ n ω) ∧
      (∀ n i j, MemLp (Function.uncurry (G n i j)) 2 (trimMeasureT (μ := μ) T ℱ)) ∧
      (∀ n ω, ∀ s ∈ Ioc 0 T, ∀ i j, G n i j s ω
        = stopFactor (ρ n) (s, ω) * (f_x i ((s : ℝ), fun k ↦ X k s ω) * b i j s ω)) ∧
      ∀ n, ∀ᵐ ω ∂μ, IntegrableOn (fun s : ℝ≥0 ↦ itoDriftND f_t f_x f_xx ((s : ℝ), fun k ↦ X k s ω)
          (fun i ↦ a i s ω) (fun i j ↦ b i j s ω)) (Ioc 0 (ρ n ω)) timeMeasure ∧
        ∀ t ≤ ρ n ω, f ((t : ℝ), fun k ↦ X k t ω) = f (0, fun k ↦ y k ω)
          + ∫ s in Ioc 0 t, itoDriftND f_t f_x f_xx ((s : ℝ), fun k ↦ X k s ω) (fun i ↦ a i s ω)
              (fun i j ↦ b i j s ω) ∂timeMeasure
          + ∑ i, ∑ j, localItoMod (hB.filtered j) (hG n i j) t ω := by
  -- an exhaustion of `U` by open sets with compact closure
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let E : CompactExhaustion U := default
  let V : ℕ → Set (ℝ × (ι → ℝ)) := fun n ↦ Subtype.val '' interior (E n)
  let K : ℕ → Set (ℝ × (ι → ℝ)) := fun n ↦ Subtype.val '' (E n : Set U)
  have hV (n : ℕ) : IsOpen (V n) := hU.isOpenMap_subtype_val _ isOpen_interior
  have hK (n : ℕ) : IsCompact (K n) := (E.isCompact n).image continuous_subtype_val
  have hVK (n : ℕ) : V n ⊆ K n := Set.image_mono interior_subset
  have hKU (n : ℕ) : K n ⊆ U := by rintro _ ⟨z, -, rfl⟩; exact z.2
  let Z (s : ℝ≥0) (ω : Ω) : ℝ × (ι → ℝ) := ((s : ℝ), fun k ↦ X k s ω)
  have hZc (ω : Ω) : Continuous fun s ↦ Z s ω :=
    NNReal.continuous_coe.prodMk (continuous_pi fun k ↦ h.continuous k ω)
  have hZa (t : ℝ≥0) : StronglyMeasurable[ℱ t] (Z t) := by
    have h1 (k : ι) : Measurable[ℱ t] (X k t) := (h.adapted k t).measurable
    let : MeasurableSpace Ω := ℱ t
    have h2 : Measurable fun ω ↦ fun k ↦ X k t ω := Measurable.of_eval h1
    exact (measurable_const.prodMk h2).stronglyMeasurable
  -- the energy of all the noise coefficients together
  let β : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ p : ι × J, |b p.1 p.2 t ω|
  have hβ : PathwiseSquareIntegrable ℱ T β :=
    PathwiseSquareIntegrable.sum_abs fun p : ι × J ↦ h.noise p.1 p.2
  let ρ (n : ℕ) (ω : Ω) : ℝ≥0 := min (τ ω) (min (exitCap T Z (V n) ω) (energyStop T β n ω))
  have hρ (n : ℕ) : IsStop ℱ (ρ n) :=
    hτ.min_of_isStop ((isStop_exitCap (hV n) hZa hZc).min_of_isStop (isStop_energyStop hβ n))
  have hρτ (n : ℕ) (ω : Ω) : ρ n ω ≤ τ ω := min_le_left _ _
  have hρV (n : ℕ) (ω : Ω) : ρ n ω ≤ exitCap T Z (V n) ω :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hρE (n : ℕ) (ω : Ω) : ρ n ω ≤ energyStop T β n ω :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hmem (n : ℕ) (ω : Ω) (h0 : 0 < ρ n ω) {s : ℝ≥0} (hs : s ≤ ρ n ω) : Z s ω ∈ K n :=
    mem_of_le_exitCap (hZc ω) (hK n).isClosed (hVK n)
      (hVK n (mem_of_lt_exitCap (h0.trans_le (hρV n ω)))) (hs.trans (hρV n ω))
  choose F F_t F_x F_xx C hF hFC hFf using fun n ↦
    exists_bounded_extension hU (hK n) (hKU n) hf
  have hY (n : ℕ) := h.stopped hBc (hρ n) (hρτ n)
  let G (n : ℕ) (i : ι) (j : J) (s : ℝ≥0) (ω : Ω) : ℝ :=
    F_x n i ((s : ℝ), fun k ↦ X k (min s (ρ n ω)) ω) * (stopFactor (ρ n) (s, ω) * b i j s ω)
  have hG (n : ℕ) (i : ι) (j : J) : PathwiseSquareIntegrable ℱ T (G n i j) :=
    pathwiseSquareIntegrable_gradient (hY n).predictable
      (continuousOn_univ.1 ((hF n).continuousOn_space i)) (fun p ↦ (hFC n p).2.1 i)
      ((hY n).noise i j)
  have hbL (n : ℕ) (i : ι) (j : J) :
      MemLp (Function.uncurry fun s ω ↦ stopFactor (ρ n) (s, ω) * b i j s ω) 2
        (trimMeasureT (μ := μ) T ℱ) := by
    refine (memLp_energyTrunc (μ := μ) hβ n).mono
      ((hY n).noise i j).predictable.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Function.uncurry, stopFactor_apply, energyTrunc_apply]
    by_cases hp : p.1 ≤ ρ n p.2
    · rw [ite_eq_left hp, one_mul, ite_eq_left (le_trans hp (hρE n p.2))]
      exact (Finset.single_le_sum (f := fun q : ι × J ↦ |b q.1 q.2 p.1 p.2|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (i, j))).trans (le_abs_self _)
    · rw [ite_eq_right hp, zero_mul, norm_zero]
      exact norm_nonneg _
  refine ⟨ρ, G, hG, hρ, hρτ, fun n ω h0 s hs ↦ hKU n (hmem n ω h0 hs), fun ω t ht hω ↦ ?_,
    fun n i j ↦ ?_, fun n ω s hs i j ↦ ?_, fun n ↦ ?_⟩
  · -- the localising times pass each time up to which the path is in `U`
    let p : Icc (0 : ℝ≥0) t → U := fun s ↦ ⟨Z s ω, hω s s.2.2⟩
    have hp : Continuous p := ((hZc ω).comp continuous_subtype_val).subtype_mk _
    obtain ⟨N, hN⟩ := E.exists_superset_of_isCompact (isCompact_range hp)
    obtain ⟨M, hM⟩ := exists_nat_ge (energy T β t ω)
    have htT : t ≤ T := ht.trans (hτT ω)
    filter_upwards [eventually_ge_atTop (N + 1), eventually_ge_atTop M] with n hn hm
    refine le_min ht (le_min (le_exitCap (hV n) (hZc ω) htT fun s hs ↦ ?_)
      (le_energyStop_of_lt hβ n htT ?_))
    · have h1 : p ⟨s, zero_le, hs⟩ ∈ interior (E (N + 1)) :=
        E.subset_interior_succ N (hN ⟨_, rfl⟩)
      exact ⟨_, interior_mono (E.subset hn) h1, rfl⟩
    · exact (hM.trans (Nat.cast_le.2 hm)).trans_lt (lt_add_one _)
  · refine ((hbL n i j).const_mul (C n)).mono (hG n i j).predictable.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    change ‖F_x n i _ * (stopFactor (ρ n) p * b i j p.1 p.2)‖
      ≤ ‖C n * (stopFactor (ρ n) p * b i j p.1 p.2)‖
    rw [norm_mul, norm_mul (C n)]
    exact mul_le_mul_of_nonneg_right (((hFC n _).2.1 i).trans (le_abs_self _)) (norm_nonneg _)
  · change F_x n i ((s : ℝ), fun k ↦ X k (min s (ρ n ω)) ω) * (stopFactor (ρ n) (s, ω) * b i j s ω)
      = _
    by_cases hp : s ≤ ρ n ω
    · rw [min_eq_left hp, ((hFf n _ (hmem n ω (hs.1.trans_le hp) hp)).2.2.1 i)]
      ring
    · rw [stopFactor_apply, ite_eq_right hp]
      ring
  · filter_upwards [formula_of_memLp hB hBc (hF n) (hFC n) hy (hY n) (hbL n),
      (hY n).integrableOn_drift, h.eq_integral, ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
        localItoMod_zero_ae (hB.filtered j) (hBc j) (h.noise i j),
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
        localItoMod_zero_ae (hB.filtered j) (hBc j) (hG n i j)] with ω h1 h2 h3 h4 h5
    -- on `(0, ρ n]` the two drifts agree
    have hD : ∀ s ∈ Ioc 0 (ρ n ω), itoDriftND (F_t n) (F_x n) (F_xx n)
        ((s : ℝ), fun k ↦ X k (min s (ρ n ω)) ω) (fun i ↦ stopFactor (ρ n) (s, ω) * a i s ω)
        (fun i j ↦ stopFactor (ρ n) (s, ω) * b i j s ω)
        = itoDriftND f_t f_x f_xx ((s : ℝ), fun k ↦ X k s ω) (fun i ↦ a i s ω)
          (fun i j ↦ b i j s ω) := by
      intro s hs
      obtain ⟨-, e1, e2, e3⟩ := hFf n _ (hmem n ω (hs.1.trans_le hs.2) hs.2)
      simp only [Z] at e1 e2 e3
      simp only [itoDriftND, min_eq_left hs.2, stopFactor_apply, ite_eq_left hs.2, one_mul, e1, e2,
        e3]
    have hρT : ρ n ω ≤ T := (hρτ n ω).trans (hτT ω)
    refine ⟨?_, fun t ht ↦ ?_⟩
    · refine IntegrableOn.congr_fun ?_ hD measurableSet_Ioc
      refine IntegrableOn.mono_set (t := Ioc 0 T) ?_ (Ioc_subset_Ioc_right hρT)
      have hb2 : IntegrableOn (fun s ↦ β s ω ^ 2) (Ioc 0 T) timeMeasure := hβ.integrable_sq ω
      have hc : IntegrableOn (fun _ ↦ C n) (Ioc 0 T) timeMeasure :=
        integrableOn_const (by rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
      refine Integrable.mono' ((hc.add (integrable_finsetSum _ fun _ _ ↦ (integrable_finsetSum
        Finset.univ fun i _ ↦ (h2 i).abs).const_mul (C n))).add
        ((integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
          (integrable_finsetSum _ fun _ _ ↦ hb2).const_mul (C n)).const_mul (1 / 2)))
        (measurable_itoDriftND (continuousOn_univ.1 (hF n).continuousOn_time).measurable
          (fun i ↦ (continuousOn_univ.1 ((hF n).continuousOn_space i)).measurable)
          (fun i k ↦ (continuousOn_univ.1 ((hF n).continuousOn_space_space i k)).measurable)
          (measurable_coe_nnreal_real.prodMk (Measurable.of_eval fun k ↦
            IsStronglyPredictable.measurable_path ((hY n).predictable k) ω))
          (fun i ↦ IsStronglyPredictable.measurable_path ((hY n).drift i) ω)
          fun i j ↦ IsStronglyPredictable.measurable_path
            ((hY n).noise i j).predictable ω).aestronglyMeasurable
        (ae_of_all _ fun s ↦ abs_itoDriftND_le (hFC n _) (fun i ↦ Finset.single_le_sum
          (f := fun i ↦ |stopFactor (ρ n) (s, ω) * a i s ω|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ i)) fun i j ↦ ?_)
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_stopFactor_le _ _)).trans
        (Finset.single_le_sum (f := fun q : ι × J ↦ |b q.1 q.2 s ω|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (i, j)))
    · rcases (zero_le (a := ρ n ω)).eq_or_lt with h0 | h0
      · have ht0 : t = 0 := le_antisymm (ht.trans h0.symm.le) zero_le
        subst ht0
        have hX0 : (fun k ↦ X k 0 ω) = fun k ↦ y k ω := funext fun k ↦ by
          rw [h3 0 zero_le k, Ioc_self, setIntegral_empty,
            Finset.sum_eq_zero fun j _ ↦ show localItoMod _ (h.noise k j) 0 ω = 0 from h4 k j]
          ring
        rw [hX0, Ioc_self, setIntegral_empty, Finset.sum_eq_zero fun i _ ↦
          Finset.sum_eq_zero fun j _ ↦ show localItoMod _ (hG n i j) 0 ω = 0 from h5 i j]
        simp
      · have hX0 : (fun k ↦ X k 0 ω) = fun k ↦ y k ω := funext fun k ↦ by
          rw [h3 0 zero_le k, Ioc_self, setIntegral_empty,
            Finset.sum_eq_zero fun j _ ↦ show localItoMod _ (h.noise k j) 0 ω = 0 from h4 k j]
          ring
        have hk := h1 t (ht.trans hρT)
        have e0 := (hFf n _ (hmem n ω h0 (zero_le (a := ρ n ω)))).1
        have e1 := (hFf n _ (hmem n ω h0 ht)).1
        simp only [Z, NNReal.coe_zero, hX0] at e0 e1
        rw [setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hD s ⟨hs.1, hs.2.trans ht⟩] at hk
        simp only [min_eq_left ht] at hk
        rw [e0, e1] at hk
        exact hk

/-- **Itô's formula for predictable coefficients, on an open set.** Let `f` be of class `C^{1,2}` on
the open set `U` of times and states and let `X` solve `dX = a dt + b dB` with predictable
coefficients up to the stopping time `τ ≤ T`. Almost surely the formula holds at each `t ≤ τ` up to
which `(s, X_s)` is in `U`. The stochastic term is the local integral of any integrands `g i j` of
finite pathwise energy that are `∂ᵢf(s, X_s) bᵢⱼ` at almost all these times. Such `g i j` are a
hypothesis: near the boundary of `U` the energy can be infinite, and `exists_localized_ito_formula`
gives the formula up to stopping times without them. With `U = univ` and `τ = T` this is the formula
on `[0, T]`; the coefficients need not be continuous and the filtration
need not know the null sets, which `ito_formula_localState_c12` asks for. At these `t` the drift
`itoDriftND` is integrable on `Ioc 0 t`, by `exists_localized_ito_formula`, so its integral is not
the default value `0`. -/
theorem ito_formula_predictable (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {U : Set (ℝ × (ι → ℝ))} (hU : IsOpen U)
    (hf : HasC12On f f_t f_x f_xx U) (hy : ∀ i, Measurable[ℱ 0] (y i)) {τ : Ω → ℝ≥0}
    (hτ : IsStop ℱ τ) (hτT : ∀ ω, τ ω ≤ T) (h : IsItoProcessUntil hB T τ y a b X)
    {g : ι → J → ℝ≥0 → Ω → ℝ} (hg : ∀ i j, PathwiseSquareIntegrable ℱ T (g i j))
    (hgEq : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, s ≤ τ ω →
      (∀ r ≤ s, ((r : ℝ), fun k ↦ X k r ω) ∈ U) →
        ∀ i j, g i j s ω = f_x i ((s : ℝ), fun k ↦ X k s ω) * b i j s ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ τ ω, (∀ s ≤ t, ((s : ℝ), fun k ↦ X k s ω) ∈ U) →
      f ((t : ℝ), fun k ↦ X k t ω) = f (0, fun k ↦ y k ω)
        + ∫ s in Ioc 0 t, itoDriftND f_t f_x f_xx ((s : ℝ), fun k ↦ X k s ω) (fun i ↦ a i s ω)
            (fun i j ↦ b i j s ω) ∂timeMeasure
        + ∑ i, ∑ j, localItoMod (hB.filtered j) (hg i j) t ω := by
  obtain ⟨ρ, G, hG, hρ, hρτ, hρU, hρt, -, hGe, hF⟩ :=
    exists_localized_ito_formula hB hBc hU hf hy hτ hτT h
  have hI (n : ℕ) (i : ι) (j : J) := localItoMod_stop (hB.filtered j) (hBc j) (hg i j) (hG n i j)
    (hρ n) (by
      filter_upwards [hgEq] with ω hω
      filter_upwards [hω, ae_restrict_mem measurableSet_Ioc] with s hs hsT
      rw [hGe n ω s hsT i j]
      by_cases hsρ : s ≤ ρ n ω
      · rw [hs (hsρ.trans (hρτ n ω)) (fun r hr ↦ hρU n ω (hsT.1.trans_le hsρ) r (hr.trans hsρ))]
      · rw [stopFactor_apply, ite_eq_right hsρ, zero_mul, zero_mul])
  filter_upwards [ae_all_iff.2 hF, ae_all_iff.2 fun n ↦ ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
    hI n i j] with ω h1 h2 t ht htU
  obtain ⟨n, hn⟩ := (hρt ω t ht htU).exists
  rw [(h1 n).2 t hn]
  simp only [h2 n _ _ t (ht.trans (hτT ω)), min_eq_left hn]

end Until

end MathFinLib.FilteredIto.CommonIto
