/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.DominatedConvergence
public import MathFinLib.Probability.Analysis.FiniteMeasureCauchySchwarz
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoGradient
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoLinear
public import MathFinLib.Probability.Brownian.SDE.VolterraPicard
public import MathFinLib.Probability.Brownian.SDE.WeakSolution

/-!
# Lipschitz stochastic differential equations: the estimate and pathwise uniqueness

Let `D t = d + ∫₀ᵗ β ds + ∫₀ᵗ γ dB` for a vector state and a finite Brownian family, let `β` and `γ`
be bounded by `K G`, and let `τ` be a stopping time. The basic estimate is

`E sup_{s ≤ t ∧ τ} ‖D s‖² ≤ 3 E ‖d‖² + c E ∫₀^{t ∧ τ} G² ds`

with an explicit constant `c`. It gives the stability of a Lipschitz equation in its start: for two
solutions `X`, `Y` on `[0, T]` with the starts `x`, `y`, for one Brownian family on one filtration,

`E sup_{t ≤ T} ‖X t - Y t‖² ≤ C E ‖x - y‖²`,

and so the solution is unique up to a null set. Of the coefficients this needs the Lipschitz bounds
in the state, uniform on `[0, T]`, and nothing more. The filtration is arbitrary: it need not
contain the null sets or be right continuous. No moment of the starts is assumed, because the
inequality is in `ℝ≥0∞` and says nothing when its right side is infinite. For two starts that agree
almost surely the right side is zero.

## Main definitions

* `LipschitzCoeff b σ T K`: the coefficients are jointly measurable, and on `[0, T]` they are
  `K`-Lipschitz in the state and bounded by `K` at the origin.
* `IsLipschitzCoeff b σ`: this holds on each `[0, T]`, with a constant that may depend on `T`.
* `runningSup`: the maximum of the norm of a path up to a time, in `ℝ≥0∞`.

## Main results

* `lintegral_runningSup_sq_le`: the basic estimate.
* `IsSDESolution.lintegral_iSup_sub_sq_le`: stability in the start.
* `IsSDESolution.lintegral_iSup_sq_le`: the second moment of the maximum of a solution.
* `memLp_two_toReal_runningSup`: with that moment the maximum is a square-integrable bound.
* `IsSDESolution.indistinguishable`: two solutions on `[0, T]` with one start agree.
* `SolvesSDE.ae_eq_of_lipschitzWith`, `sdePathwiseUnique_of_lipschitzWith`: pathwise uniqueness from
  the Lipschitz bounds alone.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 5.2.5 and Theorem 5.2.9

## Tags

stochastic differential equation, pathwise uniqueness, stability, maximal inequality,
Gronwall lemma, MSC 60H10
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
  MathFinLib.FilteredIto.CommonPredictable MathFinLib.FilteredIto.CommonStopping
open scoped NNReal ENNReal

universe u v

/-! ### The running maximum -/

section RunningSup

variable {E : Type*} [NormedAddCommGroup E]

/-- The maximum of the norm of a path up to time `t`, in `ℝ≥0∞`. -/
def runningSup (f : ℝ≥0 → E) (t : ℝ≥0) : ℝ≥0∞ := ⨆ s ≤ t, ‖f s‖ₑ

theorem enorm_le_runningSup (f : ℝ≥0 → E) {s t : ℝ≥0} (h : s ≤ t) : ‖f s‖ₑ ≤ runningSup f t :=
  le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖f s‖ₑ) s h

theorem runningSup_le {f : ℝ≥0 → E} {t : ℝ≥0} {c : ℝ≥0∞} (h : ∀ s ≤ t, ‖f s‖ₑ ≤ c) :
    runningSup f t ≤ c := iSup₂_le h

theorem runningSup_mono (f : ℝ≥0 → E) : Monotone (runningSup f) := fun _ _ h ↦
  runningSup_le fun _ hs ↦ enorm_le_runningSup f (hs.trans h)

/-- An affine bound by the value of a path is one by its running maximum. -/
theorem mul_enorm_add_le_mul_runningSup_add (K : ℝ≥0∞) (f : ℝ≥0 → E) (s : ℝ≥0) (g : ℝ≥0∞) :
    K * (‖f s‖ₑ + g) ≤ K * (runningSup f s + g) :=
  mul_le_mul_right (add_le_add (enorm_le_runningSup f le_rfl) le_rfl) _

/-- Paths converge in the space of paths when on each `[0, N]` the maximum of the distance tends to
zero. -/
theorem tendsto_of_runningSup_sub {κ : Type*} {l : Filter κ} {f : κ → C(ℝ≥0, E)} {x : C(ℝ≥0, E)}
    (h : ∀ N : ℕ, Tendsto (fun n ↦ runningSup (fun t ↦ f n t - x t) N) l (𝓝 0)) :
    Tendsto f l (𝓝 x) := by
  refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2 fun S hS ↦ ?_
  obtain ⟨M, hM⟩ := hS.bddAbove
  obtain ⟨N, hN⟩ := exists_nat_ge M
  refine EMetric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [(h N).eventually_lt_const hε] with n hn s hs
  rw [edist_comm, eDist_eq_eNorm_sub]
  exact (enorm_le_runningSup (fun t ↦ f n t - x t) ((hM hs).trans hN)).trans_lt hn

/-- For a continuous path a dense sequence of times is enough. -/
theorem runningSup_eq_iSup_denseSeq {f : ℝ≥0 → E} {t : ℝ≥0} (hf : ContinuousOn f (Icc 0 t)) :
    runningSup f t = ⨆ n, ‖f (min (TopologicalSpace.denseSeq ℝ≥0 n) t)‖ₑ := by
  refine le_antisymm (runningSup_le fun s hs ↦ ?_)
    (iSup_le fun n ↦ enorm_le_runningSup f (min_le_right _ _))
  set c := ⨆ n, ‖f (min (TopologicalSpace.denseSeq ℝ≥0 n) t)‖ₑ
  have h1 : Continuous fun q : ℝ≥0 ↦ ‖f (min q t)‖ₑ :=
    (hf.comp_continuous (continuous_id.min continuous_const)
      fun q ↦ ⟨zero_le, min_le_right _ _⟩).eNorm
  have h2 : IsClosed {q : ℝ≥0 | ‖f (min q t)‖ₑ ≤ c} := isClosed_le h1 continuous_const
  have h3 : s ∈ {q : ℝ≥0 | ‖f (min q t)‖ₑ ≤ c} := by
    refine h2.closure_subset_iff.2 ?_ ((TopologicalSpace.denseRange_denseSeq ℝ≥0) s)
    rintro _ ⟨n, rfl⟩
    exact le_iSup (fun n ↦ ‖f (min (TopologicalSpace.denseSeq ℝ≥0 n) t)‖ₑ) n
  simpa only [mem_ofPred_eq, min_eq_left hs] using h3

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- The running maximum of a process with almost surely continuous paths. -/
theorem aemeasurable_runningSup {X : ℝ≥0 → Ω → E} {t : ℝ≥0}
    (hX : ∀ s, AEStronglyMeasurable (X s) μ)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ X s ω) (Icc 0 t)) :
    AEMeasurable (fun ω ↦ runningSup (fun s ↦ X s ω) t) μ := by
  refine (AEMeasurable.iSup fun n ↦
    (hX (min (TopologicalSpace.denseSeq ℝ≥0 n) t)).eNorm).congr ?_
  filter_upwards [hc] with ω hω
  rw [runningSup_eq_iSup_denseSeq hω]

/-- The running maximum of a continuous process up to a random time that depends measurably on a
parameter. -/
theorem measurable_runningSup {α : Type*} [MeasurableSpace α] {X : ℝ≥0 → Ω → E}
    (hX : ∀ s, StronglyMeasurable (X s)) (hc : ∀ ω, Continuous fun s ↦ X s ω) {θ : α → ℝ≥0}
    (hθ : Measurable θ) {g : α → Ω} (hg : Measurable g) :
    Measurable fun a ↦ runningSup (fun s ↦ X s (g a)) (θ a) := by
  have h1 : StronglyMeasurable (Function.uncurry X) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hc hX
  have h2 : (fun a ↦ runningSup (fun s ↦ X s (g a)) (θ a))
      = fun a ↦ ⨆ n, ‖Function.uncurry X (min (TopologicalSpace.denseSeq ℝ≥0 n) (θ a), g a)‖ₑ := by
    funext a
    exact runningSup_eq_iSup_denseSeq (hc (g a)).continuousOn
  rw [h2]
  exact Measurable.iSup fun n ↦
    (h1.comp_measurable ((measurable_const.min hθ).prodMk hg)).eNorm

/-- Two continuous processes agree up to `T` if the second moment of the maximum of their distance
is zero. -/
theorem ae_forall_eq_of_lintegral_runningSup_sub_sq_eq_zero {X Y : ℝ≥0 → Ω → E} {T : ℝ≥0}
    (hX : ∀ s, AEStronglyMeasurable (X s) μ) (hY : ∀ s, AEStronglyMeasurable (Y s) μ)
    (hXc : ∀ ω, Continuous fun s ↦ X s ω) (hYc : ∀ ω, Continuous fun s ↦ Y s ω)
    (h : ∫⁻ ω, runningSup (fun s ↦ X s ω - Y s ω) T ^ 2 ∂μ = 0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Y t ω := by
  have hm : AEMeasurable (fun ω ↦ runningSup (fun t ↦ X t ω - Y t ω) T) μ :=
    aemeasurable_runningSup (fun s ↦ (hX s).sub (hY s))
      (ae_of_all _ fun ω ↦ ((hXc ω).sub (hYc ω)).continuousOn)
  filter_upwards [(lintegral_eq_zero_iff' (hm.pow_const 2)).1 h] with ω h1 t ht
  have h2 := (enorm_le_runningSup (fun t ↦ X t ω - Y t ω) ht).trans_eq
    ((pow_eq_zero_iff two_ne_zero).1 h1)
  exact sub_eq_zero.1 (eNorm_eq_zero.1 (nonpos_iff_eq_zero.1 h2))

/-- **A square-integrable bound for a whole path.** If the maximum of the norm on `[0, T]` has a
finite second moment, it is a square-integrable random variable, and it bounds the norm at every
time of `[0, T]`, almost surely. -/
theorem memLp_two_toReal_runningSup {X : ℝ≥0 → Ω → E} {T : ℝ≥0}
    (hX : ∀ s, AEStronglyMeasurable (X s) μ) (hXc : ∀ ω, Continuous fun s ↦ X s ω)
    (h : ∫⁻ ω, runningSup (fun s ↦ X s ω) T ^ 2 ∂μ ≠ ∞) :
    MemLp (fun ω ↦ (runningSup (fun s ↦ X s ω) T).toReal) 2 μ ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ T, ‖X t ω‖ ≤ (runningSup (fun s ↦ X s ω) T).toReal := by
  have hm : AEMeasurable (fun ω ↦ runningSup (fun s ↦ X s ω) T) μ :=
    aemeasurable_runningSup hX (ae_of_all _ fun ω ↦ (hXc ω).continuousOn)
  refine ⟨(memLp_two_iff_integrable_sq hm.ennreal_toReal.aestronglyMeasurable).2 ?_, ?_⟩
  · simp_rw [← ENNReal.toReal_pow]
    exact integrable_toReal_of_lintegral_ne_top (hm.pow_const 2) h
  · filter_upwards [ae_lt_top' (hm.pow_const 2) h] with ω h1 t ht
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono (fun h2 ↦ h1.ne (by simp [h2]))
      (enorm_le_runningSup (fun s ↦ X s ω) ht)

end RunningSup

/-! ### The estimate -/

section Estimate

variable {Ω ι J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype ι] [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {T K : ℝ≥0}

/-- The constant in front of the time integral in the basic estimate. -/
def stepConst (ι J : Type*) [Fintype ι] [Fintype J] (T K : ℝ≥0) : ℝ≥0 :=
  3 * K ^ 2 * (T + 4 * (Fintype.card (ι × J)) ^ 2)

/-- **The basic estimate.** Let `D` solve the integral equation with the start `d`, the drift `β`
and the integrands `γ` on `[0, T]`, and let `‖β‖, ‖γ‖ ≤ K G` almost surely. Then the second moment
of the maximum of `D` up to `t ∧ τ` is at most `3 E‖d‖² + stepConst · E ∫₀^{t ∧ τ} G²`. -/
theorem lintegral_runningSup_sq_le (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {D : ℝ≥0 → Ω → ι → ℝ} {d : Ω → ι → ℝ}
    {β : ℝ≥0 → Ω → ι → ℝ} {γ : ℝ≥0 → Ω → ι → J → ℝ} {G : ℝ≥0 → Ω → ℝ≥0∞}
    (hd : AEMeasurable (fun ω ↦ ‖d ω‖ₑ) μ)
    (hγ : ∀ i j, PathwiseSquareIntegrable ℱ T fun s ω ↦ γ s ω i j)
    (heq : ∀ᵐ ω ∂μ, ∀ t ≤ T, ∀ i, D t ω i = d ω i + ∫ s in Ioc 0 t, β s ω i ∂timeMeasure
      + ∑ j, localItoMod (hB.filtered j) (hγ i j) t ω)
    (hG : ∀ ω, Measurable fun s ↦ G s ω)
    (hβG : ∀ᵐ ω ∂μ, ∀ s ≤ T, ‖β s ω‖ₑ ≤ K * G s ω)
    (hγG : ∀ᵐ ω ∂μ, ∀ s ≤ T, ‖γ s ω‖ₑ ≤ K * G s ω)
    {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ) {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, runningSup (fun s ↦ D s ω) (min t (τ ω)) ^ 2 ∂μ
      ≤ 3 * ∫⁻ ω, ‖d ω‖ₑ ^ 2 ∂μ + stepConst ι J T K *
        ∫⁻ ω, ∫⁻ s in Ioc 0 (min t (τ ω)), G s ω ^ 2 ∂timeMeasure ∂μ := by
  -- the integrands, switched off after `τ`
  have hγτ (p : ι × J) : PathwiseSquareIntegrable ℱ T
      fun s ω ↦ stopFactor τ (s, ω) * γ s ω p.1 p.2 :=
    (hγ p.1 p.2).bdd_mul (w := fun s ω ↦ stopFactor τ (s, ω))
      (measurable_stopFactor hτ).stronglyMeasurable (C := 1) fun s ω ↦ abs_stopFactor_le τ (s, ω)
  let N (p : ι × J) : ℝ≥0 → Ω → ℝ := localItoMod (hB.filtered p.2) (hγτ p)
  let M (p : ι × J) (ω : Ω) : ℝ≥0∞ := runningSup (fun s ↦ N p s ω) t
  let A (ω : Ω) : ℝ≥0∞ := ∫⁻ s in Ioc 0 (min t (τ ω)), G s ω ^ 2 ∂timeMeasure
  have hMm (p : ι × J) : AEMeasurable (M p) μ := by
    refine aemeasurable_runningSup (fun s ↦ ?_) ?_
    · exact (((localItoMod_isStronglyPredictable (hB.filtered p.2) (hBc p.2)
        (hγτ p)).stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable
    · filter_upwards [localItoMod_continuousOn (hB.filtered p.2) (hBc p.2) (hγτ p)] with ω h
      exact h.mono (Icc_subset_Icc_right ht)
  have hM (p : ι × J) : ∫⁻ ω, M p ω ^ 2 ∂μ ≤ 4 * K ^ 2 * ∫⁻ ω, A ω ∂μ := by
    refine (lintegral_iSup_localItoMod_sq_le (hB.filtered p.2) (hBc p.2) (hγτ p) ht).trans ?_
    rw [mul_assoc, ← lintegral_const_mul' (K ^ 2 : ℝ≥0∞) _ (by finiteness)]
    refine mul_le_mul_right (lintegral_mono_ae ?_) _
    filter_upwards [hγG] with ω hω
    have h1 (s : ℝ≥0) : ‖stopFactor τ (s, ω) * γ s ω p.1 p.2‖ₑ ^ 2
        = (Iic (τ ω)).indicator (fun s ↦ ‖γ s ω p.1 p.2‖ₑ ^ 2) s := by
      by_cases hs : s ≤ τ ω <;> simp [stopFactor_apply, hs]
    simp only [h1]
    rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, Ioc_inter_Iic, ← lintegral_const_mul _ ((hG ω).pow_const 2)]
    refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ zero_le ((eNorm_le_iff_norm_le.2 ((norm_le_pi_norm _ p.2).trans
      (norm_le_pi_norm _ p.1))).trans (hω s (hs.2.trans ((min_le_left _ _).trans ht)))) 2
  -- the bound on each path
  have hpath : ∀ᵐ ω ∂μ, runningSup (fun s ↦ D s ω) (min t (τ ω)) ^ 2
      ≤ 3 * ‖d ω‖ₑ ^ 2 + 3 * (K ^ 2 * T * A ω)
        + 3 * (Fintype.card (ι × J) * ∑ p, M p ω ^ 2) := by
    have hstop (p : ι × J) := localItoMod_eq_until (hB.filtered p.2) (hBc p.2) (hγ p.1 p.2) (hγτ p)
      hτ (ae_of_all _ fun ω s _ hs ↦ by rw [stopFactor_apply, ite_eq_left hs, one_mul])
    filter_upwards [heq, ae_all_iff.2 hstop, hβG] with ω h1 h2 hω
    have h3 : runningSup (fun s ↦ D s ω) (min t (τ ω))
        ≤ ‖d ω‖ₑ + K * ∫⁻ s in Ioc 0 (min t (τ ω)), G s ω ∂timeMeasure + ∑ p, M p ω := by
      refine runningSup_le fun s hs ↦ ?_
      rw [← edist_zero_right]
      refine edist_pi_le_iff.2 fun i ↦ ?_
      rw [Pi.zero_apply, edist_zero_right]
      have hst : s ≤ t := hs.trans (min_le_left _ _)
      rw [h1 s (hst.trans ht) i]
      refine (eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans
        (add_le_add (eNorm_le_iff_norm_le.2 (norm_le_pi_norm _ i)) ?_)) ?_)
      · refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        rw [← lintegral_const_mul _ (hG ω)]
        refine (setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_).trans
          (lintegral_mono_set (Ioc_subset_Ioc_right hs))
        exact (eNorm_le_iff_norm_le.2 (norm_le_pi_norm _ i)).trans
          (hω r (hr.2.trans (hst.trans ht)))
      · refine (eNorm_sum_le _ _).trans ?_
        rw [Fintype.sum_prod_type]
        refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_)
          (Finset.single_le_sum (f := fun i ↦ ∑ j, M (i, j) ω) (fun _ _ ↦ zero_le)
            (Finset.mem_univ i))
        rw [h2 (i, j) s (hst.trans ht) (hs.trans (min_le_right _ _))]
        exact enorm_le_runningSup (fun s ↦ N (i, j) s ω) hst
    refine ((pow_le_pow_left₀ zero_le h3 2).trans (sq_add_three_le _ _ _)).trans ?_
    refine add_le_add (add_le_add le_rfl (mul_le_mul_right ?_ _))
      (mul_le_mul_right (sq_sum_le_card_mul _ _) _)
    rw [mul_pow, mul_assoc]
    refine mul_le_mul_right ((sq_lintegral_le_measure_univ_mul (hG ω).aemeasurable).trans ?_) _
    refine mul_le_mul_left ?_ _
    rw [Measure.restrict_apply_univ, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
      ENNReal.ofReal_coe_nnreal]
    exact ENNReal.coe_le_coe.2 ((min_le_left _ _).trans ht)
  -- integration
  calc ∫⁻ ω, runningSup (fun s ↦ D s ω) (min t (τ ω)) ^ 2 ∂μ
    _ ≤ ∫⁻ ω, (3 * ‖d ω‖ₑ ^ 2 + 3 * (K ^ 2 * T * A ω)
        + 3 * (Fintype.card (ι × J) * ∑ p, M p ω ^ 2)) ∂μ := lintegral_mono_ae hpath
    _ = 3 * ∫⁻ ω, ‖d ω‖ₑ ^ 2 ∂μ + 3 * (K ^ 2 * T * ∫⁻ ω, A ω ∂μ)
        + 3 * (Fintype.card (ι × J) * ∑ p, ∫⁻ ω, M p ω ^ 2 ∂μ) := by
      rw [lintegral_add_right', lintegral_add_left' ((hd.pow_const 2).const_mul 3),
        lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness),
        lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness),
        lintegral_const_mul' _ _ (by finiteness), lintegral_finsetSum' _ fun p _ ↦
          (hMm p).pow_const 2]
      exact ((Finset.aemeasurable_fun_sum _ fun p _ ↦ (hMm p).pow_const 2).const_mul _).const_mul _
    _ ≤ 3 * ∫⁻ ω, ‖d ω‖ₑ ^ 2 ∂μ + 3 * (K ^ 2 * T * ∫⁻ ω, A ω ∂μ)
        + 3 * (Fintype.card (ι × J) *
          (Fintype.card (ι × J) * (4 * K ^ 2 * ∫⁻ ω, A ω ∂μ))) := by
      refine add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right ?_ _) _)
      refine (Finset.sum_le_sum fun p _ ↦ hM p).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = _ := by
      rw [stepConst]
      push_cast
      ring

end Estimate

/-! ### Gronwall's inequality -/

/-- **Gronwall's inequality** for a bounded function with values in `ℝ≥0∞`, from the real one
(`Volterra.gronwall_timeMeasure`). -/
theorem le_mul_exp_of_le_add_lintegral {u : ℝ≥0 → ℝ≥0∞} (hu : Measurable u) {a M : ℝ≥0∞}
    (hM : M ≠ ∞) {c T : ℝ≥0} (huM : ∀ t ≤ T, u t ≤ M)
    (h : ∀ t ≤ T, u t ≤ a + c * ∫⁻ r in Ioc 0 t, u r ∂timeMeasure)
    {t : ℝ≥0} (ht : t ≤ T) : u t ≤ a * ENNReal.ofReal (Real.exp (c * t)) := by
  rcases eq_or_ne a ∞ with rfl | ha
  · rw [ENNReal.top_mul (by simp [Real.exp_pos])]
    exact le_top
  have hfin (t : ℝ≥0) (ht : t ≤ T) : u t ≠ ∞ := ne_top_of_le_ne_top hM (huM t ht)
  have hint (t : ℝ≥0) (ht : t ≤ T) : ∫⁻ r in Ioc 0 t, u r ∂timeMeasure ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := M * ENNReal.ofReal t) (by finiteness) ?_
    refine (setLIntegral_mono' measurableSet_Ioc fun r hr ↦ huM r (hr.2.trans ht)).trans_eq ?_
    rw [setLIntegral_const, timeMeasure_Ioc, NNReal.coe_zero, sub_zero]
  have h1 := Volterra.gronwall_timeMeasure (u := fun t ↦ (u t).toReal) (A := a.toReal) (C := c)
    (T := T) (M := M.toReal) ENNReal.toReal_nonneg c.coe_nonneg
    (integrable_toReal_of_lintegral_ne_top hu.aemeasurable (hint T le_rfl))
    (fun t ht ↦ ENNReal.toReal_mono hM (huM t ht)) (fun t ht ↦ by
      rw [integral_toReal hu.aemeasurable (ae_restrict_of_forall_mem measurableSet_Ioc
        fun r hr ↦ (hfin r (hr.2.trans ht)).lt_top)]
      refine (ENNReal.toReal_mono (by finiteness [hint t ht]) (h t ht)).trans_eq ?_
      rw [ENNReal.toReal_add ha (by finiteness [hint t ht]), ENNReal.toReal_mul,
        ENNReal.coe_toReal])
    t ht
  rw [← ENNReal.ofReal_toReal (hfin t ht)]
  refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha]

/-! ### Lipschitz coefficients -/

section Lipschitz

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- A Lipschitz bound in `ℝ≥0∞`. -/
theorem enorm_sub_le_of_lipschitzWith {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : E → F} {K : ℝ≥0} (h : LipschitzWith K f) (u v : E) :
    ‖f u - f v‖ₑ ≤ K * ‖u - v‖ₑ := by
  simpa only [eDist_eq_eNorm_sub] using h u v

/-- **Lipschitz coefficients on `[0, T]`**: jointly measurable, Lipschitz in space uniformly in
`t ≤ T`, and bounded at the origin. One constant `K` serves for all four bounds. The matrix
`σ t x : ι → J → ℝ` carries the sup norm. -/
structure LipschitzCoeff (b : ℝ≥0 → (ι → ℝ) → ι → ℝ) (σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ)
    (T K : ℝ≥0) : Prop where
  measurable_drift : Measurable (Function.uncurry b)
  measurable_diffusion : Measurable (Function.uncurry σ)
  lipschitz_drift : ∀ t ≤ T, LipschitzWith K (b t)
  lipschitz_diffusion : ∀ t ≤ T, LipschitzWith K (σ t)
  norm_drift_zero_le : ∀ t ≤ T, ‖b t 0‖ ≤ K
  norm_diffusion_zero_le : ∀ t ≤ T, ‖σ t 0‖ ≤ K

/-- **Lipschitz coefficients**: on each `[0, T]`, with a constant that may depend on `T`. -/
def IsLipschitzCoeff (b : ℝ≥0 → (ι → ℝ) → ι → ℝ) (σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ) : Prop :=
  ∀ T, ∃ K, LipschitzCoeff b σ T K

/-- The two Lipschitz bounds alone. Uniqueness needs nothing else of the coefficients. -/
theorem IsLipschitzCoeff.exists_lipschitzWith {b : ℝ≥0 → (ι → ℝ) → ι → ℝ}
    {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} (hc : IsLipschitzCoeff b σ) (T : ℝ≥0) :
    ∃ K, ∀ t ≤ T, LipschitzWith K (b t) ∧ LipschitzWith K (σ t) :=
  (hc T).imp fun _ h t ht ↦ ⟨h.lipschitz_drift t ht, h.lipschitz_diffusion t ht⟩

variable {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} {T K : ℝ≥0}

/-- Lipschitz coefficients moved by a time are Lipschitz. -/
theorem IsLipschitzCoeff.shift (hc : IsLipschitzCoeff b σ) (r : ℝ≥0) :
    IsLipschitzCoeff (fun t ↦ b (r + t)) fun t ↦ σ (r + t) := fun T ↦ by
  obtain ⟨K, h⟩ := hc (r + T)
  have hm : Measurable fun p : ℝ≥0 × (ι → ℝ) ↦ (r + p.1, p.2) := by fun_prop
  have ht {t : ℝ≥0} (ht : t ≤ T) : r + t ≤ r + T := add_le_add_right ht r
  exact ⟨K, h.measurable_drift.comp hm, h.measurable_diffusion.comp hm,
    fun t h' ↦ h.lipschitz_drift _ (ht h'), fun t h' ↦ h.lipschitz_diffusion _ (ht h'),
    fun t h' ↦ h.norm_drift_zero_le _ (ht h'), fun t h' ↦ h.norm_diffusion_zero_le _ (ht h')⟩

/-- The drift grows at most linearly. -/
theorem LipschitzCoeff.enorm_drift_le (hc : LipschitzCoeff b σ T K) {t : ℝ≥0} (ht : t ≤ T)
    (u : ι → ℝ) : ‖b t u‖ₑ ≤ K * (‖u‖ₑ + (1 : ℝ≥0)) := by
  have h1 : ‖b t 0‖ₑ ≤ K := eNorm_le_coe.2 (hc.norm_drift_zero_le t ht)
  have h2 := enorm_sub_le_of_lipschitzWith (hc.lipschitz_drift t ht) u 0
  rw [sub_zero] at h2
  calc ‖b t u‖ₑ = ‖b t u - b t 0 + b t 0‖ₑ := by rw [sub_add_cancel]
    _ ≤ K * ‖u‖ₑ + K := (eNorm_add_le _ _).trans (add_le_add h2 h1)
    _ = _ := by rw [ENNReal.coe_one, mul_add, mul_one]

/-- The diffusion coefficient grows at most linearly. -/
theorem LipschitzCoeff.enorm_diffusion_le (hc : LipschitzCoeff b σ T K) {t : ℝ≥0} (ht : t ≤ T)
    (u : ι → ℝ) : ‖σ t u‖ₑ ≤ K * (‖u‖ₑ + (1 : ℝ≥0)) := by
  have h1 : ‖σ t 0‖ₑ ≤ K := eNorm_le_coe.2 (hc.norm_diffusion_zero_le t ht)
  have h2 := enorm_sub_le_of_lipschitzWith (hc.lipschitz_diffusion t ht) u 0
  rw [sub_zero] at h2
  calc ‖σ t u‖ₑ = ‖σ t u - σ t 0 + σ t 0‖ₑ := by rw [sub_add_cancel]
    _ ≤ K * ‖u‖ₑ + K := (eNorm_add_le _ _).trans (add_le_add h2 h1)
    _ = _ := by rw [ENNReal.coe_one, mul_add, mul_one]

/-- The bounds of `LipschitzCoeff` on a shorter interval. -/
theorem LipschitzCoeff.mono (hc : LipschitzCoeff b σ T K) {t : ℝ≥0} (ht : t ≤ T) :
    LipschitzCoeff b σ t K where
  measurable_drift := hc.measurable_drift
  measurable_diffusion := hc.measurable_diffusion
  lipschitz_drift s hs := hc.lipschitz_drift s (hs.trans ht)
  lipschitz_diffusion s hs := hc.lipschitz_diffusion s (hs.trans ht)
  norm_drift_zero_le s hs := hc.norm_drift_zero_le s (hs.trans ht)
  norm_diffusion_zero_le s hs := hc.norm_diffusion_zero_le s (hs.trans ht)

end Lipschitz

/-! ### The a priori bound -/

section Solution

variable {Ω ι J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype ι] [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
  {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} {T K : ℝ≥0}
  {x y : Ω → ι → ℝ} {X Y : ℝ≥0 → Ω → ι → ℝ}

section Affine

variable {D : ℝ≥0 → Ω → ι → ℝ} {d : Ω → ι → ℝ} {β : ℝ≥0 → Ω → ι → ℝ} {γ : ℝ≥0 → Ω → ι → J → ℝ}
  {g : ℝ≥0}

/-- The second moment of the running maximum before the stop `τ`, as a function of time, satisfies
an integral inequality. -/
private lemma lintegral_stopped_step (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hd : AEMeasurable (fun ω ↦ ‖d ω‖ₑ) μ)
    (hγ : ∀ i j, PathwiseSquareIntegrable ℱ T fun s ω ↦ γ s ω i j)
    (heq : ∀ᵐ ω ∂μ, ∀ t ≤ T, ∀ i, D t ω i = d ω i + ∫ s in Ioc 0 t, β s ω i ∂timeMeasure
      + ∑ j, localItoMod (hB.filtered j) (hγ i j) t ω)
    (hβD : ∀ᵐ ω ∂μ, ∀ s ≤ T, ‖β s ω‖ₑ ≤ K * (runningSup (fun r ↦ D r ω) s + g))
    (hγD : ∀ᵐ ω ∂μ, ∀ s ≤ T, ‖γ s ω‖ₑ ≤ K * (runningSup (fun r ↦ D r ω) s + g))
    {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ)
    (hSm : Measurable fun p : Ω × ℝ≥0 ↦ runningSup (fun s ↦ D s p.1) (min p.2 (τ p.1)) ^ 2)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, runningSup (fun s ↦ D s ω) (min t (τ ω)) ^ 2 ∂μ
      ≤ (3 * ∫⁻ ω, ‖d ω‖ₑ ^ 2 ∂μ + 2 * stepConst ι J T K * T * g ^ 2)
        + (2 * stepConst ι J T K : ℝ≥0) * ∫⁻ r in Ioc 0 t,
          ∫⁻ ω, runningSup (fun s ↦ D s ω) (min r (τ ω)) ^ 2 ∂μ ∂timeMeasure := by
  refine (lintegral_runningSup_sq_le hB hBc (G := fun s ω ↦ runningSup (fun r ↦ D r ω) s + g) hd hγ
    heq (fun ω ↦ (runningSup_mono fun r ↦ D r ω).measurable.add_const _) hβD hγD hτ ht).trans ?_
  have h1 : ∫⁻ ω, ∫⁻ s in Ioc 0 (min t (τ ω)), (runningSup (fun r ↦ D r ω) s + g) ^ 2
        ∂timeMeasure ∂μ
      ≤ 2 * ∫⁻ r in Ioc 0 t, ∫⁻ ω, runningSup (fun s ↦ D s ω) (min r (τ ω)) ^ 2 ∂μ ∂timeMeasure
        + 2 * T * g ^ 2 := by
    calc ∫⁻ ω, ∫⁻ s in Ioc 0 (min t (τ ω)), (runningSup (fun r ↦ D r ω) s + g) ^ 2
          ∂timeMeasure ∂μ
      _ ≤ ∫⁻ ω, ∫⁻ s in Ioc 0 t, (2 * runningSup (fun s ↦ D s ω) (min s (τ ω)) ^ 2
          + 2 * (g : ℝ≥0∞) ^ 2) ∂timeMeasure ∂μ := by
        refine lintegral_mono fun ω ↦ (setLIntegral_mono' measurableSet_Ioc
          fun s hs ↦ ?_).trans (lintegral_mono_set (Ioc_subset_Ioc_right (min_le_left _ _)))
        refine (sq_add_two_le _ _).trans (add_le_add (mul_le_mul_right
          (pow_le_pow_left₀ zero_le ?_ 2) _) le_rfl)
        exact runningSup_mono _ (le_min le_rfl (hs.2.trans (min_le_right _ _)))
      _ = 2 * ∫⁻ ω, ∫⁻ s in Ioc 0 t, runningSup (fun s ↦ D s ω) (min s (τ ω)) ^ 2 ∂timeMeasure ∂μ
          + 2 * t * g ^ 2 := by
        simp_rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _
          ENNReal.ofNat_ne_top, lintegral_const, Measure.restrict_apply_univ, timeMeasure_Ioc,
          measure_univ, NNReal.coe_zero, sub_zero, ENNReal.ofReal_coe_nnreal]
        ring
      _ ≤ _ := by
        rw [lintegral_lintegral_swap hSm.aemeasurable]
        exact add_le_add le_rfl (mul_le_mul_left (mul_le_mul_right
          (ENNReal.coe_le_coe.2 ht) _) _)
  refine (add_le_add le_rfl (mul_le_mul_right h1 _)).trans_eq ?_
  push_cast
  ring

/-- The running maximum before a stop up to which the process is bounded. -/
private lemma lintegral_stopped_bound (h0 : D 0 =ᵐ[μ] d) {τ : Ω → ℝ≥0} {N : ℕ}
    (hN : ∀ ω s, 0 < s → s ≤ τ ω → ‖D s ω‖ ≤ N) (t : ℝ≥0) :
    ∫⁻ ω, runningSup (fun s ↦ D s ω) (min t (τ ω)) ^ 2 ∂μ
      ≤ 2 * ∫⁻ ω, ‖d ω‖ₑ ^ 2 ∂μ + 2 * (N : ℝ≥0∞) ^ 2 := by
  calc ∫⁻ ω, runningSup (fun s ↦ D s ω) (min t (τ ω)) ^ 2 ∂μ
    _ ≤ ∫⁻ ω, (2 * ‖d ω‖ₑ ^ 2 + 2 * (N : ℝ≥0∞) ^ 2) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [h0] with ω hω
      refine (pow_le_pow_left₀ zero_le (runningSup_le fun s hs ↦ ?_) 2).trans (sq_add_two_le _ _)
      rcases (zero_le (a := s)).eq_or_lt with rfl | hs0
      · rw [hω]
        exact le_self_add
      · refine le_trans ?_ le_add_self
        rw [← ofReal_norm, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (hN ω s hs0 (hs.trans (min_le_right _ _)))
    _ = _ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by finiteness),
        lintegral_const, measure_univ, mul_one]

/-- **The a priori bound.** A continuous adapted process that solves the integral equation with
coefficients bounded by `K (M + g)`, where `M` is the running maximum of `‖D‖`, has a running
maximum whose second moment is controlled by the second moment of the start and by `g`. The bound of
the coefficients may see the whole past of the path, as it does for a reflected equation. -/
theorem lintegral_runningSup_sq_le_of_affine (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hD : StronglyAdapted ℱ D)
    (hDc : ∀ ω, Continuous fun t ↦ D t ω)
    (hγ : ∀ i j, PathwiseSquareIntegrable ℱ T fun s ω ↦ γ s ω i j)
    (heq : ∀ᵐ ω ∂μ, ∀ t ≤ T, ∀ i, D t ω i = d ω i + ∫ s in Ioc 0 t, β s ω i ∂timeMeasure
      + ∑ j, localItoMod (hB.filtered j) (hγ i j) t ω)
    (hβD : ∀ᵐ ω ∂μ, ∀ s ≤ T, ‖β s ω‖ₑ ≤ K * (runningSup (fun r ↦ D r ω) s + g))
    (hγD : ∀ᵐ ω ∂μ, ∀ s ≤ T, ‖γ s ω‖ₑ ≤ K * (runningSup (fun r ↦ D r ω) s + g)) :
    ∫⁻ ω, runningSup (fun s ↦ D s ω) T ^ 2 ∂μ
      ≤ (3 * ∫⁻ ω, ‖d ω‖ₑ ^ 2 ∂μ + 2 * stepConst ι J T K * T * g ^ 2)
        * ENNReal.ofReal (Real.exp (2 * stepConst ι J T K * T)) := by
  have hDm (s : ℝ≥0) : StronglyMeasurable (D s) := (hD s).mono (ℱ.le s)
  have h0 : D 0 =ᵐ[μ] d := ae_eq_start_of_equation hB hBc hγ heq
  have hd : AEMeasurable (fun ω ↦ ‖d ω‖ₑ) μ :=
    (hDm 0).eNorm.aemeasurable.congr (h0.mono fun ω h ↦ congrArg (‖·‖ₑ) h)
  rcases eq_or_ne (∫⁻ ω, ‖d ω‖ₑ ^ 2 ∂μ) ∞ with hinf | hfin
  · rw [hinf, ENNReal.mul_top three_ne_zero, top_add,
      ENNReal.top_mul (by simp [Real.exp_pos])]
    exact le_top
  obtain ⟨τ, hτ, -, hτb, hτT⟩ := exists_isStop_norm_le hD hDc T
  have hSm (N : ℕ) : Measurable fun p : Ω × ℝ≥0 ↦
      runningSup (fun s ↦ D s p.1) (min p.2 (τ N p.1)) ^ 2 :=
    (measurable_runningSup hDm hDc (measurable_snd.min
      ((measurable_of_Iic fun r ↦ ℱ.le r _ (hτ N r)).comp measurable_fst))
      measurable_fst).pow_const 2
  have hN (N : ℕ) : ∫⁻ ω, runningSup (fun s ↦ D s ω) (min T (τ N ω)) ^ 2 ∂μ
      ≤ (3 * ∫⁻ ω, ‖d ω‖ₑ ^ 2 ∂μ + 2 * stepConst ι J T K * T * g ^ 2)
        * ENNReal.ofReal (Real.exp (2 * stepConst ι J T K * T)) := by
    have h1 (t : ℝ≥0) : ∫⁻ ω, runningSup (fun s ↦ D s ω) (min t (τ N ω)) ^ 2 ∂μ
        ≤ 2 * ∫⁻ ω, ‖d ω‖ₑ ^ 2 ∂μ + 2 * (N : ℝ≥0∞) ^ 2 :=
      lintegral_stopped_bound (D := D) (τ := τ N) (N := N) h0 (hτb N) t
    have hM : 2 * ∫⁻ ω, ‖d ω‖ₑ ^ 2 ∂μ + 2 * (N : ℝ≥0∞) ^ 2 ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin, by finiteness⟩
    have hu : Monotone fun t ↦ ∫⁻ ω, runningSup (fun s ↦ D s ω) (min t (τ N ω)) ^ 2 ∂μ :=
      fun s t hst ↦ lintegral_mono fun ω ↦
        pow_le_pow_left₀ zero_le (runningSup_mono _ (min_le_min_right _ hst)) 2
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using
      le_mul_exp_of_le_add_lintegral hu.measurable hM (fun t _ ↦ h1 t)
        (fun t ht ↦ lintegral_stopped_step hB hBc hd hγ heq hβD hγD (hτ N) (hSm N) ht) le_rfl
  refine lintegral_le_of_ae_eventually_le
    (fun N ↦ ((hSm N).comp measurable_prodMk_right).aemeasurable) (ae_of_all _ fun ω ↦ ?_) hN
  filter_upwards [hτT ω] with N h
  rw [Function.comp_apply, h, min_self]

end Affine

/-! ### Stability and uniqueness -/

/-- The constant of the stability estimate. It depends on the dimensions, the horizon and the
Lipschitz constant only. -/
def sdeConst (ι J : Type*) [Fintype ι] [Fintype J] (T K : ℝ≥0) : ℝ≥0 :=
  (3 + 2 * stepConst ι J T K * T) * (Real.exp (2 * stepConst ι J T K * T)).toNNReal

/-- **Stability in the start.** The coefficients are `K`-Lipschitz in the state at the times of
`[0, T]`, and nothing else is asked of them. Nothing is assumed of the starts; if the right side is
infinite the bound is empty. The two solutions live on the same filtration, which need not contain
null sets. -/
theorem IsSDESolution.lintegral_iSup_sub_sq_le {hB : IsBrownianFamily B ℱ μ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hb : ∀ t ≤ T, LipschitzWith K (b t))
    (hσ : ∀ t ≤ T, LipschitzWith K (σ t))
    (hX : IsSDESolution hB b σ T x X) (hY : IsSDESolution hB b σ T y Y) :
    ∫⁻ ω, (⨆ t ≤ T, ‖X t ω - Y t ω‖ₑ) ^ 2 ∂μ
      ≤ sdeConst ι J T K * ∫⁻ ω, ‖x ω - y ω‖ₑ ^ 2 ∂μ := by
  have h := lintegral_runningSup_sq_le_of_affine (T := T) (K := K) (g := 0) hB hBc
    (D := fun t ω ↦ X t ω - Y t ω) (d := fun ω ↦ x ω - y ω)
    (β := fun s ω ↦ b s (X s ω) - b s (Y s ω)) (γ := fun s ω ↦ σ s (X s ω) - σ s (Y s ω))
    (fun t ↦ (hX.adapted t).sub (hY.adapted t)) (fun ω ↦ (hX.continuous ω).sub (hY.continuous ω))
    (fun i j ↦ (hX.diffusion i j).sub (hY.diffusion i j)) ?_
    (ae_of_all _ fun ω s hs ↦ (enorm_sub_le_of_lipschitzWith (hb s hs) _ _).trans
      (mul_le_mul_right ((enorm_le_runningSup (fun r ↦ X r ω - Y r ω) le_rfl).trans le_self_add) _))
    (ae_of_all _ fun ω s hs ↦ (enorm_sub_le_of_lipschitzWith (hσ s hs) _ _).trans
      (mul_le_mul_right ((enorm_le_runningSup (fun r ↦ X r ω - Y r ω) le_rfl).trans le_self_add) _))
  · refine h.trans ?_
    rw [sdeConst]
    simp only [ENNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]
    push_cast
    rw [mul_right_comm]
    exact mul_le_mul_left (mul_le_mul_left le_self_add _) _
  · filter_upwards [hX.equation, hY.equation, ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      localItoMod_sub (hB.filtered j) (hBc j) (hX.diffusion i j) (hY.diffusion i j)
        ((hX.diffusion i j).sub (hY.diffusion i j))]
      with ω h1 h2 h3 t ht i
    have hs : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht
    simp only [Pi.sub_apply]
    rw [h1 t ht i, h2 t ht i, integral_sub ((hX.drift i ω).mono_set hs)
      ((hY.drift i ω).mono_set hs), Finset.sum_congr rfl fun j _ ↦ h3 i j t ht,
      Finset.sum_sub_distrib]
    ring

/-- **The second moment of the running maximum** of a solution. -/
theorem IsSDESolution.lintegral_iSup_sq_le {hB : IsBrownianFamily B ℱ μ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hc : LipschitzCoeff b σ T K)
    (hX : IsSDESolution hB b σ T x X) :
    ∫⁻ ω, (⨆ t ≤ T, ‖X t ω‖ₑ) ^ 2 ∂μ ≤ sdeConst ι J T K * (∫⁻ ω, ‖x ω‖ₑ ^ 2 ∂μ + 1) := by
  refine (lintegral_runningSup_sq_le_of_affine (T := T) (K := K) (g := 1) hB hBc hX.adapted
    hX.continuous hX.diffusion hX.equation
    (ae_of_all _ fun ω s hs ↦ (hc.enorm_drift_le hs _).trans
      (mul_enorm_add_le_mul_runningSup_add _ (fun r ↦ X r ω) s _))
    (ae_of_all _ fun ω s hs ↦ (hc.enorm_diffusion_le hs _).trans
      (mul_enorm_add_le_mul_runningSup_add _ (fun r ↦ X r ω) s _))).trans ?_
  rw [sdeConst]
  push_cast
  rw [one_pow, mul_one, mul_right_comm _ _ (∫⁻ ω, ‖x ω‖ₑ ^ 2 ∂μ + 1)]
  refine mul_le_mul_left ?_ (ENNReal.ofReal _)
  rw [add_mul, mul_add, mul_add, mul_one, mul_one]
  exact add_le_add le_self_add le_add_self

/-- **Pathwise uniqueness.** Two solutions on one filtration from starts that agree almost surely
agree almost surely at all times of `[0, T]`. -/
theorem IsSDESolution.indistinguishable {hB : IsBrownianFamily B ℱ μ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hb : ∀ t ≤ T, LipschitzWith K (b t))
    (hσ : ∀ t ≤ T, LipschitzWith K (σ t))
    (hX : IsSDESolution hB b σ T x X) (hY : IsSDESolution hB b σ T y Y) (hxy : x =ᵐ[μ] y) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Y t ω := by
  have h1 := hX.lintegral_iSup_sub_sq_le hBc hb hσ hY
  have h2 : ∫⁻ ω, ‖x ω - y ω‖ₑ ^ 2 ∂μ = 0 := by
    rw [lintegral_congr_ae (g := fun _ ↦ 0) (hxy.mono fun ω h ↦ by simp [h]), lintegral_zero]
  rw [h2, mul_zero, nonpos_iff_eq_zero] at h1
  exact ae_forall_eq_of_lintegral_runningSup_sub_sq_eq_zero
    (fun s ↦ ((hX.adapted s).mono (ℱ.le s)).aestronglyMeasurable)
    (fun s ↦ ((hY.adapted s).mono (ℱ.le s)).aestronglyMeasurable) hX.continuous hY.continuous h1

/-- **Two solutions with one start agree**: on one filtration, for one Brownian family with
continuous paths, almost surely and at all times. The coefficients are Lipschitz in the state on
each `[0, T]`, with a constant that may depend on `T`. No moment of the start is assumed, and
nothing of the filtration. -/
theorem SolvesSDE.ae_eq_of_lipschitzWith {hB : IsBrownianFamily B ℱ μ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hc : ∀ T, ∃ K, ∀ t ≤ T, LipschitzWith K (b t) ∧ LipschitzWith K (σ t))
    {X X' : Ω → C(ℝ≥0, ι → ℝ)} (hX : SolvesSDE hB b σ X) (hX' : SolvesSDE hB b σ X')
    (h0 : ∀ᵐ ω ∂μ, X ω 0 = X' ω 0) : ∀ᵐ ω ∂μ, X ω = X' ω := by
  have h1 : ∀ᵐ ω ∂μ, ∀ n : ℕ, ∀ t ≤ (n : ℝ≥0), X ω t = X' ω t := ae_all_iff.2 fun n ↦ by
    obtain ⟨K, hK⟩ := hc n
    exact (hX n).indistinguishable hBc (fun t ht ↦ (hK t ht).1) (fun t ht ↦ (hK t ht).2) (hX' n) h0
  filter_upwards [h1] with ω h2
  ext1 t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact h2 n t hn

/-- **Pathwise uniqueness holds for Lipschitz coefficients**, among all solutions. This is
`SolvesSDE.ae_eq_of_lipschitzWith`, which has the spaces of any universe, as an instance of the
definition. The coefficients need not be measurable or bounded at the origin; without that there may
be no solution. -/
theorem sdePathwiseUnique_of_lipschitzWith {ι : Type u} {J : Type v} [Fintype ι] [Fintype J]
    {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ}
    (hc : ∀ T, ∃ K, ∀ t ≤ T, LipschitzWith K (b t) ∧ LipschitzWith K (σ t)) :
    SDEPathwiseUnique b σ :=
  fun _ _ _ _ _ _ _ hBc _ _ hX hX' _ _ h0 ↦ hX.ae_eq_of_lipschitzWith hBc hc hX' h0

/-- Two solutions of a Lipschitz equation with one start agree. -/
theorem IsLipschitzCoeff.solvesSDE_ae_eq (hc : IsLipschitzCoeff b σ) {hB : IsBrownianFamily B ℱ μ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {X X' : Ω → C(ℝ≥0, ι → ℝ)}
    (hX : SolvesSDE hB b σ X) (hX' : SolvesSDE hB b σ X') (h0 : ∀ᵐ ω ∂μ, X ω 0 = X' ω 0) :
    ∀ᵐ ω ∂μ, X ω = X' ω :=
  hX.ae_eq_of_lipschitzWith hBc hc.exists_lipschitzWith hX' h0

/-- Pathwise uniqueness holds for a Lipschitz equation. -/
theorem IsLipschitzCoeff.sdePathwiseUnique {ι : Type u} {J : Type v} [Fintype ι] [Fintype J]
    {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} (hc : IsLipschitzCoeff b σ) :
    SDEPathwiseUnique b σ := sdePathwiseUnique_of_lipschitzWith hc.exists_lipschitzWith

end Solution

end MathFinLib.FilteredIto
