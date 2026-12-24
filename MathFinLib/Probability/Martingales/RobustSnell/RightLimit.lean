/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.CondExpConvergence
public import MathFinLib.Probability.Martingales.RobustSnell.Restart
import BrownianMotion.StochasticIntegral.Quasimartingale.CadlagModification

/-!
# The right limit of the conditional value

`Y_t` is the conditional value of an American payoff `ξ` under a family of laws, and `W` its right
limit through the dyadic times (`ConditionalLaws.rightValue`), set to `0` on the paths without
one-sided limits and to `ξ_T` from `T` on. Every path of `W` is càdlàg by construction, whatever the
paths of `Y` do between the dyadic times. This file shows that `W` is a good process under every
law: it is known to the right-continuous filtration, its value `W_τ` at a stopping time is the limit
of `Y` in `L¹` along the dyadic times after `τ`, and it bounds what can still be earned after `τ`.

The proof has three steps. First, `Y` is a supermartingale, so it has one-sided limits through the
dyadic times. Second, along the dyadic times that decrease to `τ` it is a supermartingale whose time
runs backwards, with expectations below the value of the problem. So it is uniformly integrable, and
almost sure convergence becomes convergence in `L¹`. Third, one passes to the limit in the
inequalities for discrete stopping times.

## Main definitions

* `ConditionalLaws.rightValue`: the process `W`.

## Main results

* `ConditionalLaws.isCadlag_rightValue`: each path of `W` is càdlàg.
* `ConditionalLaws.ae_tendsto_rightValue`: under each law of the family `W` is the right limit of
  `Y` through the dyadic times.
* `ConditionalLaws.adapted_rightValue`: `W` is adapted to the right limits of the completed
  filtration.
* `ConditionalLaws.tendsto_eLpNorm_realValue_dyadicAfter`: `Y` converges to `W_τ` in `L¹` along the
  dyadic times after `τ`.
* `ConditionalLaws.setIntegral_le_setIntegral_rightValue`: before `τ`, the better of `ξ_τ` and `W_τ`
  is worth at most `W`.
* `ConditionalLaws.integral_rightValue_le_value`: the better of `ξ_τ` and `W_τ` is worth at most the
  value of the problem.
* `ConditionalLaws.exists_tendsto_condExp_rightValue`: conditional rewards after `τ` come
  arbitrarily close to `W_τ`.

## References

* [M. Rodrigues, *arXiv:2506.14553*][Rodrigues2025]
* [C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*][DellacherieMeyer1982],
  Chapters V and VI

## Tags

American option, optimal stopping, nondominated model, supermartingale, right limit, MSC 60G40,
MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal MeasureTheory.Filtration

namespace MathFinLib

/-! ### Limits through a dense set of times, and in `L¹` -/

/-- Let `r s` be the right limit of `y` at `s` through the points of `D`, for `s` near `t` in the
open set `I`. If `y` has the limit `l` at `t` through `D ∩ I`, then so has `r` through `I`. -/
theorem tendsto_of_forall_tendsto_nhdsGT {y r : ℝ≥0 → ℝ} {D I : Set ℝ≥0} (hI : IsOpen I) {t : ℝ≥0}
    {l : ℝ} (hD : ∀ s, (𝓝[D ∩ Ioi s] s).NeBot)
    (hr : ∀ᶠ s in 𝓝[I] t, Tendsto y (𝓝[D ∩ Ioi s] s) (𝓝 (r s)))
    (h : Tendsto y (𝓝[D ∩ I] t) (𝓝 l)) : Tendsto r (𝓝[I] t) (𝓝 l) := by
  refine (Metric.nhds_basis_closedBall.tendsto_right_iff).2 fun ε hε ↦ ?_
  obtain ⟨U, hU, htU, hUy⟩ := mem_nhdsWithin.1 (h (Metric.closedBall_mem_nhds l hε))
  filter_upwards [hr, self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds htU)] with s hs hsI hsU
  have := hD s
  refine Metric.isClosed_closedBall.mem_of_tendsto hs ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hU.inter hI).mem_nhds ⟨hsU, hsI⟩)]
    with u hu hu'
  exact hUy ⟨hu'.1, hu.1, hu'.2⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}

/-- Integrals over a set differ by at most the distance in `L¹`. -/
theorem abs_setIntegral_sub_le {P : Measure Ω} {F f : Ω → ℝ} (hF : Integrable F P)
    (hf : Integrable f P) (E : Set Ω) :
    |∫ ω in E, F ω ∂P - ∫ ω in E, f ω ∂P| ≤ ∫ ω, ‖F ω - f ω‖ ∂P := by
  rw [← integral_sub hF.integrableOn hf.integrableOn]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral (hF.sub hf).norm (ae_of_all _ fun ω ↦ norm_nonneg _))

/-- Convergence in `L¹`, written with an integral. -/
theorem tendsto_integral_norm_sub {P : Measure Ω} {F : ℕ → Ω → ℝ} {f : Ω → ℝ}
    (hF : ∀ n, Integrable (F n) P) (hf : Integrable f P)
    (h : Tendsto (fun n ↦ eLpNorm (F n - f) 1 P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, ‖F n ω - f ω‖ ∂P) atTop (𝓝 0) := by
  refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).congr fun n ↦ ?_
  have hi : Integrable (F n - f) P := (hF n).sub hf
  rw [Function.comp_apply, eLpNorm_one_eq_lintegral_eNorm hi.1,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi,
    ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ norm_nonneg _)]
  rfl

/-- If `F n` converges to `f` in `L¹` and the events `S n` increase, then the integrals of `F n`
over `S n` converge. -/
theorem tendsto_setIntegral_of_monotone_of_L1 {P : Measure Ω} {F : ℕ → Ω → ℝ} {f : Ω → ℝ}
    (hF : ∀ n, Integrable (F n) P) (hf : Integrable f P)
    (h : Tendsto (fun n ↦ eLpNorm (F n - f) 1 P) atTop (𝓝 0)) {S : ℕ → Set Ω}
    (hS : ∀ n, MeasurableSet (S n)) (hmono : Monotone S) :
    Tendsto (fun n ↦ ∫ ω in S n, F n ω ∂P) atTop (𝓝 (∫ ω in ⋃ n, S n, f ω ∂P)) := by
  have h1 : Tendsto (fun n ↦ ∫ ω in S n, F n ω ∂P - ∫ ω in S n, f ω ∂P) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ abs_setIntegral_sub_le (hF n) hf (S n))
      (tendsto_integral_norm_sub hF hf h)
  simpa using h1.add (tendsto_setIntegral_of_monotone hS hmono hf.integrableOn)

namespace ConditionalLaws

variable [StandardBorelSpace Ω] (M : ConditionalLaws 𝓕) {T : ℝ≥0} {ξ : ℝ≥0 → Ω → ℝ}

/-! ### The process `W` and its paths -/

section Paths

variable (T ξ) in
/-- The paths along which `Y` has finite one-sided limits through the dyadic times, at each
time. -/
def regularPaths : Set Ω :=
  {ω | ∀ t : ℝ≥0,
    (∃ l, Tendsto (M.realValue T ξ · ω) (𝓝[dyadicTimes ∩ Ioi t] t) (𝓝 l)) ∧
    ∃ l, Tendsto (M.realValue T ξ · ω) (𝓝[dyadicTimes ∩ Iio t] t) (𝓝 l)}

variable (T ξ) in
open scoped Classical in
/-- The process `W`: the right limit of `Y` through the dyadic times before `T`, and `ξ_T` from
`T` on. -/
noncomputable def rightValue (t : ℝ≥0) (ω : Ω) : ℝ :=
  if T ≤ t then ξ T ω
  else if ω ∈ M.regularPaths T ξ then
    limUnder (𝓝[dyadicTimes ∩ Ioi t] t) (M.realValue T ξ · ω)
  else 0

theorem rightValue_of_le {t : ℝ≥0} (ht : T ≤ t) (ω : Ω) : M.rightValue T ξ t ω = ξ T ω :=
  ite_eq_left ht

theorem rightValue_horizon : M.rightValue T ξ T = ξ T :=
  funext (M.rightValue_of_le le_rfl)

theorem rightValue_of_notMem {t : ℝ≥0} (ht : t < T) {ω : Ω} (hω : ω ∉ M.regularPaths T ξ) :
    M.rightValue T ξ t ω = 0 := by
  rw [rightValue, ite_eq_right ht.not_ge, ite_eq_right hω]

/-- On a regular path `W_t` is the right limit of `Y` at `t`, through the dyadic times. -/
theorem tendsto_rightValue {t : ℝ≥0} (ht : t < T) {ω : Ω} (hω : ω ∈ M.regularPaths T ξ) :
    Tendsto (M.realValue T ξ · ω) (𝓝[dyadicTimes ∩ Ioi t] t) (𝓝 (M.rightValue T ξ t ω)) := by
  rw [rightValue, ite_eq_right ht.not_ge, ite_eq_left hω]
  exact tendsto_nhds_limUnder (hω t).1

/-- Every path of `W` is càdlàg. -/
theorem isCadlag_rightValue (ω : Ω) : IsCadlag (M.rightValue T ξ · ω) := by
  -- the limits before `T`, along `I = (t, ∞)` and along `I = [0, t)`
  have key {I : Set ℝ≥0} (hI : IsOpen I) {t : ℝ≥0} (hT : ∀ᶠ s in 𝓝[I] t, s < T) :
      (ω ∉ M.regularPaths T ξ → Tendsto (M.rightValue T ξ · ω) (𝓝[I] t) (𝓝 0)) ∧
      ∀ l, ω ∈ M.regularPaths T ξ →
        Tendsto (M.realValue T ξ · ω) (𝓝[dyadicTimes ∩ I] t) (𝓝 l) →
        Tendsto (M.rightValue T ξ · ω) (𝓝[I] t) (𝓝 l) := by
    refine ⟨fun hω ↦ tendsto_const_nhds.congr' ?_, fun l hω hl ↦
      tendsto_of_forall_tendsto_nhdsGT hI (fun s ↦ inferInstance) ?_ hl⟩
    · filter_upwards [hT] with s hs using (M.rightValue_of_notMem hs hω).symm
    · filter_upwards [hT] with s hs using M.tendsto_rightValue hs hω
  constructor
  · intro t
    rcases lt_or_ge t T with ht | ht
    · have hT : ∀ᶠ s in 𝓝[>] t, s < T := nhdsWithin_le_nhds (Iio_mem_nhds ht)
      by_cases hω : ω ∈ M.regularPaths T ξ
      · exact (key isOpen_Ioi hT).2 _ hω (M.tendsto_rightValue ht hω)
      · rw [ContinuousWithinAt, M.rightValue_of_notMem ht hω]
        exact (key isOpen_Ioi hT).1 hω
    · rw [ContinuousWithinAt, M.rightValue_of_le ht]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
      exact (M.rightValue_of_le (ht.trans hs.le) ω).symm
  · intro t
    rcases le_or_gt t T with ht | ht
    · have hT : ∀ᶠ s in 𝓝[<] t, s < T := by
        filter_upwards [self_mem_nhdsWithin] with s hs using lt_of_lt_of_le hs ht
      by_cases hω : ω ∈ M.regularPaths T ξ
      · obtain ⟨l, hl⟩ := (hω t).2
        exact ⟨l, (key isOpen_Iio hT).2 l hω hl⟩
      · exact ⟨0, (key isOpen_Iio hT).1 hω⟩
    · refine ⟨ξ T ω, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with s (hs : T < s)
      exact (M.rightValue_of_le hs.le ω).symm

end Paths

variable (h𝓕 : ∀ t, @MeasurableSpace.CountablyGenerated Ω (𝓕 t)) (hξ : M.IsReward T ξ)

/-! ### One-sided limits along the dyadic times -/

include h𝓕 hξ

/-- Almost surely under every law `Y` has one-sided limits through the dyadic times. -/
theorem ae_mem_regularPaths {P : Measure Ω} (hP : P ∈ M.laws) :
    ∀ᵐ ω ∂P, ω ∈ M.regularPaths T ξ := by
  have := M.isProbabilityMeasure hP
  choose g hg hYg using M.exists_stronglyMeasurable_ae_eq_realValue h𝓕 hξ hP
  have hYg' (t : ℝ≥0) : M.realValue T ξ t =ᵐ[P] g t := ae_of_ae_trim (𝓕.le t) (hYg t)
  have hgi (t : ℝ≥0) : Integrable (g t) P :=
    (M.integrable_realValue h𝓕 hξ hP t).congr (hYg' t)
  -- the negative of `Y` is a submartingale
  have hsub : Submartingale (fun t ω ↦ -g t ω) 𝓕 P := by
    refine submartingale_of_setIntegral_le (fun t ↦ (hg t).neg) (fun t ↦ (hgi t).neg)
      fun s t hst E hE ↦ ?_
    rw [integral_neg, integral_neg, neg_le_neg_iff,
      ← integral_congr_ae (ae_restrict_of_ae (hYg' t)),
      ← integral_congr_ae (ae_restrict_of_ae (hYg' s))]
    exact M.setIntegral_realValue_le h𝓕 hξ hP hst hE
  have hcof (x : ℝ≥0) : ∃ d ∈ dyadicTimes, x < d :=
    ⟨_, dyadicAfter_mem_dyadicTimes 0 x, lt_dyadicAfter 0 x⟩
  have hD : ∀ᵐ ω ∂P, ∀ s ∈ dyadicTimes, M.realValue T ξ s ω = g s ω :=
    (ae_ball_iff countable_dyadicTimes).2 fun s _ ↦ hYg' s
  filter_upwards [hD, ae_right_limit hsub.isRealQuasimartingale
      countable_dyadicTimes fun x _ ↦ hcof x,
    ae_left_limit hsub.isRealQuasimartingale countable_dyadicTimes
      fun x _ ↦ (hcof x).imp fun _ h ↦ ⟨h.1, h.2.le⟩] with ω h h₁ h₂ t
  have key {I : Set ℝ≥0} (hI : ∃ l, Tendsto (fun s ↦ -g s ω) (𝓝[dyadicTimes ∩ I] t) (𝓝 l)) :
      ∃ l, Tendsto (M.realValue T ξ · ω) (𝓝[dyadicTimes ∩ I] t) (𝓝 l) := by
    obtain ⟨l, hl⟩ := hI
    refine ⟨-l, hl.neg.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [neg_neg, h s hs.1]
  exact ⟨key (h₁ t), key (h₂ t)⟩

/-- `W` is adapted to the right limits of the completed filtration. -/
theorem adapted_rightValue : Adapted M.completedFiltration₊ (M.rightValue T ξ) := by
  classical
  intro t
  rcases le_or_gt T t with ht | ht
  · rw [show M.rightValue T ξ t = ξ T from funext (M.rightValue_of_le ht)]
    have h := (hξ.isOptional.isStronglyProgressive.stronglyAdapted T).measurable
    exact h.mono ((𝓕₊.mono ht).trans (M.rightCont_le_completedFiltration t)) le_rfl
  have hN : MeasurableSet[M.completedFiltration 0] (M.regularPaths T ξ) := by
    rw [← compl_compl (M.regularPaths T ξ)]
    refine MeasurableSet.compl ?_
    refine (le_sup_right : _ ≤ M.completedFiltration 0) _ ?_
    exact MeasurableSpace.measurableSet_generateFrom fun P hP ↦
      ae_iff.1 (ae_mem_regularPaths M h𝓕 hξ hP)
  have hY (s : ℝ≥0) : Measurable[M.completedFiltration s] (M.realValue T ξ s) :=
    measurable_ereal_toReal.comp ((M.measurable_condValue h𝓕 hξ s).mono le_sup_left le_rfl)
  intro A hA
  rw [Filtration.rightCont_eq, MeasurableSpace.measurableSet_iInf]
  intro r
  rw [MeasurableSpace.measurableSet_iInf]
  intro hr
  -- before `r` the limit is a limit of variables that are known at `r`
  obtain ⟨n₀, hn₀⟩ := lt_iff_exists_dyadicAfter_le.1 (show t < r from hr)
  let g (n : ℕ) : Ω → ℝ :=
    (M.regularPaths T ξ).indicator (M.realValue T ξ (dyadicAfter (n + n₀) t))
  have hg (n : ℕ) : Measurable[M.completedFiltration r] (g n) := by
    refine Measurable.indicator ?_ (M.completedFiltration.mono zero_le _ hN)
    exact (hY _).mono (M.completedFiltration.mono
      ((dyadicAfter_antitone t (Nat.le_add_left _ _)).trans hn₀)) le_rfl
  have hlim : Measurable[M.completedFiltration r] (M.rightValue T ξ t) := by
    refine @measurable_of_tendsto_metrizable Ω ℝ (M.completedFiltration r) _ _ _ _ g _ hg
      (tendsto_pi_nhds.2 fun ω ↦ ?_)
    by_cases hω : ω ∈ M.regularPaths T ξ
    · simp only [g, indicator_of_mem hω]
      exact ((M.tendsto_rightValue ht hω).comp
        (tendsto_dyadicAfter_dyadicTimes t)).comp (tendsto_add_atTop_nat n₀)
    · simp only [g, indicator_of_notMem hω, M.rightValue_of_notMem ht hω]
      exact tendsto_const_nhds
  exact hlim hA

variable {P : Measure Ω} (hP : P ∈ M.laws)

include hP

omit h𝓕 in
/-- After `T` the conditional value is `ξ_T`, because `ξ_T` is known then. -/
theorem realValue_ae_eq_of_lt {s : ℝ≥0} (hs : T < s) : M.realValue T ξ s =ᵐ[P] ξ T := by
  have := M.isProbabilityMeasure hP
  have hm : Measurable[𝓕 s] (ξ T) := by
    refine (hξ.isOptional.isStronglyProgressive.stronglyAdapted T).measurable.mono ?_ le_rfl
    rw [Filtration.rightCont_eq]
    exact iInf₂_le s hs
  filter_upwards [M.condExpKernel_mem s hP] with ω hω
  have hQ {Q : Measure Ω} (hQ : Q ∈ M.condLaws s ω) : ξ T =ᵐ[Q] fun _ ↦ ξ T ω := by
    have := M.isProbabilityMeasure_of_mem_condLaws hQ
    have h1 := M.apply_eq_one hQ (hm (measurableSet_singleton (ξ T ω))) rfl
    exact (prob_compl_eq_zero_iff ((hm.mono (𝓕.le s) le_rfl) (measurableSet_singleton _))).2 h1
  have hint {Q : Measure Ω} (h : Q ∈ M.condLaws s ω) : ∫ ω', ξ T ω' ∂Q = ξ T ω := by
    have := M.isProbabilityMeasure_of_mem_condLaws h
    rw [integral_congr_ae (hQ h)]
    simp
  have : M.condValue T ξ s ω = (ξ T ω : EReal) := by
    refine le_antisymm (iSup₂_le fun Q h ↦ iSup₂_le fun τ hτ ↦ iSup_le fun _ ↦ ?_) ?_
    · have hτ' (ω' : Ω) : τ ω' = T :=
        le_antisymm (hτ.2 ω').2 ((min_eq_right hs.le).symm.trans_le (hτ.2 ω').1)
      simp only [hτ', hint h, le_rfl]
    · have := M.isProbabilityMeasure_of_mem_condLaws hω
      refine le_iSup₂_of_le _ hω (le_iSup₂_of_le _ 
        (const_mem_stoppingTimes 𝓕₊ (min_le_right s T) le_rfl)
        (le_iSup_of_le ((integrable_const (ξ T ω)).congr (hQ hω).symm) ?_))
      rw [hint hω]
  rw [ConditionalLaws.realValue, this, EReal.toReal_coe]

/-- `W` is the right limit of `Y` through the dyadic times. From `T` on this uses that `ξ_T` is
known to `𝓕 s` for each `s > T`. -/
theorem ae_tendsto_rightValue :
    ∀ᵐ ω ∂P, ∀ t, Tendsto (M.realValue T ξ · ω) (𝓝[dyadicTimes ∩ Ioi t] t)
      (𝓝 (M.rightValue T ξ t ω)) := by
  have hD : ∀ᵐ ω ∂P, ∀ s ∈ dyadicTimes, T < s → M.realValue T ξ s ω = ξ T ω := by
    refine (ae_ball_iff countable_dyadicTimes).2 fun s _ ↦ ?_
    by_cases hs : T < s
    · filter_upwards [realValue_ae_eq_of_lt M hξ hP hs] with ω hω _ using hω
    · exact ae_of_all _ fun ω h ↦ absurd h hs
  filter_upwards [hD, ae_mem_regularPaths M h𝓕 hξ hP] with ω h hω t
  rcases lt_or_ge t T with ht | ht
  · exact M.tendsto_rightValue ht hω
  · rw [M.rightValue_of_le ht]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (h s hs.1 (ht.trans_lt hs.2)).symm

/-! ### Convergence along the dyadic times after a stopping time -/

/-- `Y` at a discrete stopping time has a version that is known then. -/
theorem aestronglyMeasurable_realValue_comp {η : Ω → ℝ≥0}
    (hη : IsStoppingTime 𝓕 fun ω ↦ (η ω : WithTop ℝ≥0)) (hfin : (range η).Finite) :
    AEStronglyMeasurable[hη.measurableSpace] (fun ω ↦ M.realValue T ξ (η ω) ω) P := by
  choose g hg hYg using M.exists_stronglyMeasurable_ae_eq_realValue h𝓕 hξ hP
  refine ⟨fun ω ↦ g (η ω) ω, ?_, ?_⟩
  · refine (Measurable.stronglyMeasurable fun U hU ↦ ?_)
    have : (fun ω ↦ g (η ω) ω) ⁻¹' U =
        ⋃ s ∈ range η, g s ⁻¹' U ∩ {ω | (η ω : WithTop ℝ≥0) = s} := by
      ext ω
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, WithTop.coe_inj,
        exists_prop]
      exact ⟨fun h ↦ ⟨η ω, mem_range_self ω, h, rfl⟩, fun ⟨s, _, h, hs⟩ ↦ hs ▸ h⟩
    rw [this]
    refine MeasurableSet.biUnion hfin.countable fun s _ ↦ ?_
    exact (hη.measurableSet_inter_eq_iff _ s).2
      (((hg s).measurable hU).inter (hη.measurableSet_eq s))
  · have : ∀ᵐ ω ∂P, ∀ s ∈ range η, M.realValue T ξ s ω = g s ω :=
      (ae_ball_iff hfin.countable).2 fun s _ ↦ ae_of_ae_trim (𝓕.le s) (hYg s)
    filter_upwards [this] with ω hω using hω _ (mem_range_self ω)

/-- Almost surely `Y` converges to `W_τ` along the dyadic times after `τ`. -/
theorem ae_tendsto_realValue_dyadicAfter (τ : Ω → ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ M.realValue T ξ (dyadicAfter n (τ ω)) ω) atTop
      (𝓝 (M.rightValue T ξ (τ ω) ω)) := by
  filter_upwards [ae_tendsto_rightValue M h𝓕 hξ hP] with ω hω
  exact (hω (τ ω)).comp (tendsto_dyadicAfter_dyadicTimes (τ ω))

section StoppingTime

variable {τ : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes 𝓕₊ 0 T)

include hτ

/-- `Y` is integrable at each dyadic time after `τ`. -/
theorem integrable_realValue_dyadicAfter (n : ℕ) :
    Integrable (fun ω ↦ M.realValue T ξ (dyadicAfter n (τ ω)) ω) P :=
  M.integrable_realValue_comp h𝓕 hξ hP (isStoppingTime_dyadicAfter hτ n)
    (finite_range_dyadicAfter (fun ω ↦ (hτ.2 ω).2) n)

/-- Along the dyadic times after `τ` the conditional value is a reverse supermartingale with bounded
expectations. -/
theorem uniformIntegrable_realValue_dyadicAfter :
    UniformIntegrable (fun n ω ↦ M.realValue T ξ (dyadicAfter n (τ ω)) ω) 1 P := by
  have := M.isProbabilityMeasure hP
  have hη := isStoppingTime_dyadicAfter hτ
  have hfin := finite_range_dyadicAfter fun ω ↦ (hτ.2 ω).2
  have hYi := integrable_realValue_dyadicAfter M h𝓕 hξ hP hτ
  have hYm (n : ℕ) := aestronglyMeasurable_realValue_comp M h𝓕 hξ hP (hη n) (hfin n)
  refine uniformIntegrable_of_reverse_supermartingale
    (fun n ↦ (hη n).measurableSpace_le) hYi (fun n k hnk ↦ ?_) ⟨M.value T ξ, ?_⟩
  · exact condExp_le_of_setIntegral_le (hη k).measurableSpace_le (hYi n) (hYi k) (hYm k)
      fun E hE ↦ M.setIntegral_realValue_comp_le h𝓕 hξ hP (hη k) (hfin k) (hη n) (hfin n)
        (fun ω ↦ dyadicAfter_antitone (τ ω) hnk) hE
  · rintro _ ⟨n, rfl⟩
    have h := M.integral_dyadicAfter_le_value h𝓕 hξ hP hτ (A := ∅)
      (@MeasurableSet.empty _ hτ.1.measurableSpace) n
    simpa using h

/-- `W_τ` is integrable. -/
theorem integrable_rightValue_comp : Integrable (fun ω ↦ M.rightValue T ξ (τ ω) ω) P :=
  memLp_one_iff_integrable.1 ((uniformIntegrable_realValue_dyadicAfter M h𝓕 hξ hP
    hτ).memLp_of_ae_tendsto (ae_tendsto_realValue_dyadicAfter M h𝓕 hξ hP τ))

/-- `W_τ` has a version that is known to `𝓕₊` at time `τ`. -/
theorem aestronglyMeasurable_rightValue_comp :
    AEStronglyMeasurable[hτ.1.measurableSpace] (fun ω ↦ M.rightValue T ξ (τ ω) ω) P := by
  have hη := isStoppingTime_dyadicAfter hτ
  have hfin := finite_range_dyadicAfter fun ω ↦ (hτ.2 ω).2
  choose g hg hYg using fun n ↦ aestronglyMeasurable_realValue_comp M h𝓕 hξ hP (hη n) (hfin n)
  refine ⟨fun ω ↦ limsup (fun n ↦ g n ω) atTop, ?_, ?_⟩
  · -- the upper limit does not change if one starts later, so it is known at each dyadic time
    refine (Measurable.mono ?_ (iInf_measurableSpace_dyadicAfter_le hτ) le_rfl).stronglyMeasurable
    intro U hU
    rw [MeasurableSpace.measurableSet_iInf]
    intro m
    have h : (fun ω ↦ limsup (fun n ↦ g n ω) atTop) = fun ω ↦ limsup (fun n ↦ g (n + m) ω) atTop :=
      funext fun ω ↦ (limsup_nat_add (fun n ↦ g n ω) m).symm
    rw [h]
    exact Measurable.limsup (mδ := (hη m).measurableSpace) (fun n ↦ (hg (n + m)).measurable.mono
      (antitone_measurableSpace_dyadicAfter hτ (Nat.le_add_left m n)) le_rfl) hU
  · filter_upwards [ae_tendsto_realValue_dyadicAfter M h𝓕 hξ hP τ, ae_all_iff.2 hYg] with ω h h'
    simp only [h'] at h
    exact h.limsup_eq.symm

/-- Along the dyadic times after `τ` the conditional value converges to `W_τ` in `L¹`. -/
theorem tendsto_eLpNorm_realValue_dyadicAfter :
    Tendsto (fun n ↦ eLpNorm ((fun ω ↦ M.realValue T ξ (dyadicAfter n (τ ω)) ω) -
      fun ω ↦ M.rightValue T ξ (τ ω) ω) 1 P) atTop (𝓝 0) := by
  have := M.isProbabilityMeasure hP
  exact tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n ↦ (integrable_realValue_dyadicAfter M h𝓕 hξ hP hτ n).1)
    (memLp_one_iff_integrable.2 (integrable_rightValue_comp M h𝓕 hξ hP hτ))
    (uniformIntegrable_realValue_dyadicAfter M h𝓕 hξ hP hτ).unifIntegrable
    (ae_tendsto_realValue_dyadicAfter M h𝓕 hξ hP τ)

/-- So the integrals over each event converge. -/
theorem tendsto_setIntegral_realValue_dyadicAfter (E : Set Ω) :
    Tendsto (fun n ↦ ∫ ω in E, M.realValue T ξ (dyadicAfter n (τ ω)) ω ∂P) atTop
      (𝓝 (∫ ω in E, M.rightValue T ξ (τ ω) ω ∂P)) :=
  tendsto_setIntegral_of_L1' _
    (.of_forall fun n ↦ integrable_realValue_dyadicAfter M h𝓕 hξ hP hτ n)
    (tendsto_eLpNorm_realValue_dyadicAfter M h𝓕 hξ hP hτ) E

/-- The better of `ξ_τ` and `W_τ` is worth at most the value of the problem. -/
theorem integral_rightValue_le_value {A : Set Ω} (hA : MeasurableSet[hτ.1.measurableSpace] A) :
    ∫ ω in A, ξ (τ ω) ω ∂P + ∫ ω in Aᶜ, M.rightValue T ξ (τ ω) ω ∂P ≤ M.value T ξ :=
  le_of_tendsto' (tendsto_const_nhds.add
    (tendsto_setIntegral_realValue_dyadicAfter M h𝓕 hξ hP hτ Aᶜ)) fun k ↦
      M.integral_dyadicAfter_le_value h𝓕 hξ hP hτ hA k

end StoppingTime

/-- Before `τ`, whichever of `ξ_τ` and `W_τ` one takes is worth at most `W`. -/
theorem setIntegral_le_setIntegral_rightValue {σ τ : Ω → ℝ≥0} (hσ : σ ∈ stoppingTimes 𝓕₊ 0 T)
    (hτ : τ ∈ stoppingTimes 𝓕₊ 0 T) {A E : Set Ω} (hA : MeasurableSet[hτ.1.measurableSpace] A)
    (hE : MeasurableSet[hσ.1.measurableSpace] E) :
    ∫ ω in E ∩ {ω | σ ω < τ ω} ∩ A, ξ (τ ω) ω ∂P +
      ∫ ω in (E ∩ {ω | σ ω < τ ω}) \ A, M.rightValue T ξ (τ ω) ω ∂P ≤
    ∫ ω in E ∩ {ω | σ ω < τ ω}, M.rightValue T ξ (σ ω) ω ∂P := by
  have hA' : MeasurableSet A := hτ.1.measurableSpace_le _ hA
  have hE' : MeasurableSet E := hσ.1.measurableSpace_le _ hE
  -- the events `{σ_n ≤ τ}` increase to `{σ < τ}`
  let S (n : ℕ) : Set Ω := E ∩ {ω | dyadicAfter n (σ ω) ≤ τ ω}
  have hS (n : ℕ) : MeasurableSet (S n) := hE'.inter (measurableSet_le
    (measurable_of_isStoppingTime (isStoppingTime_dyadicAfter hσ n))
    (measurable_of_isStoppingTime hτ.1))
  have hmono : Monotone S := fun n k hnk ω hω ↦
    ⟨hω.1, (dyadicAfter_antitone (σ ω) hnk).trans hω.2⟩
  have hU : ⋃ n, S n = E ∩ {ω | σ ω < τ ω} := by
    ext ω
    simp only [S, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_and_left,
      lt_iff_exists_dyadicAfter_le (t := σ ω)]
  have hUA : ⋃ n, S n ∩ A = E ∩ {ω | σ ω < τ ω} ∩ A := by rw [← iUnion_inter, hU]
  have hUA' : ⋃ n, S n \ A = (E ∩ {ω | σ ω < τ ω}) \ A := by rw [← iUnion_sdiff, hU]
  have hξi := hξ.integrable P hP τ hτ
  have hWi := integrable_rightValue_comp M h𝓕 hξ hP hτ
  have hn (n : ℕ) : ∫ ω in S n ∩ A, ξ (τ ω) ω ∂P + ∫ ω in S n \ A, M.rightValue T ξ (τ ω) ω ∂P ≤
      ∫ ω in S n, M.realValue T ξ (dyadicAfter n (σ ω)) ω ∂P :=
    le_of_tendsto' (tendsto_const_nhds.add
      (tendsto_setIntegral_realValue_dyadicAfter M h𝓕 hξ hP hτ _)) fun k ↦
        M.setIntegral_dyadicAfter_le h𝓕 hξ hP hσ hτ hA hE n k
  have h1 := tendsto_setIntegral_of_monotone (fun n ↦ (hS n).inter hA')
    (fun n k hnk ↦ inter_subset_inter_left A (hmono hnk)) hξi.integrableOn
  have h2 := tendsto_setIntegral_of_monotone (fun n ↦ (hS n).diff hA')
    (fun n k hnk ↦ sdiff_subset_sdiff_left (hmono hnk)) hWi.integrableOn
  have h3 := tendsto_setIntegral_of_monotone_of_L1
    (integrable_realValue_dyadicAfter M h𝓕 hξ hP hσ) (integrable_rightValue_comp M h𝓕 hξ hP hσ)
    (tendsto_eLpNorm_realValue_dyadicAfter M h𝓕 hξ hP hσ) hS hmono
  rw [hUA] at h1
  rw [hUA'] at h2
  rw [hU] at h3
  exact le_of_tendsto_of_tendsto' (h1.add h2) h3 hn

/-- `W_τ` is at least what holding on to the horizon is worth: the bound from below that Fatou's
lemma needs. -/
theorem condExp_le_rightValue {τ : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes 𝓕₊ 0 T) :
    P[ξ T | hτ.1.measurableSpace] ≤ᵐ[P] fun ω ↦ M.rightValue T ξ (τ ω) ω := by
  have := M.isProbabilityMeasure hP
  have hT := const_mem_stoppingTimes 𝓕₊ (zero_le (a := T)) le_rfl
  have hξi : Integrable (ξ T) P := hξ.integrable P hP _ hT
  have hWi := integrable_rightValue_comp M h𝓕 hξ hP hτ
  refine condExp_le_of_setIntegral_le hτ.1.measurableSpace_le hξi hWi
    (aestronglyMeasurable_rightValue_comp M h𝓕 hξ hP hτ) fun E hE ↦ ?_
  have hlt : MeasurableSet {ω | τ ω < T} :=
    measurableSet_lt (measurable_of_isStoppingTime hτ.1) measurable_const
  have hE' : MeasurableSet E := hτ.1.measurableSpace_le _ hE
  -- before `T` this is the last inequality, and at `T` there is equality
  have h1 := setIntegral_le_setIntegral_rightValue M h𝓕 hξ hP hτ hT
    (@MeasurableSet.univ _ hT.1.measurableSpace) hE
  have h2 : ∫ ω in E \ {ω | τ ω < T}, ξ T ω ∂P =
      ∫ ω in E \ {ω | τ ω < T}, M.rightValue T ξ (τ ω) ω ∂P :=
    setIntegral_congr_fun (hE'.diff hlt) fun ω hω ↦ (M.rightValue_of_le (not_lt.1 hω.2) ω).symm
  rw [inter_univ, sdiff_univ, setIntegral_empty, add_zero] at h1
  rw [← integral_inter_add_sdiff hlt hξi.integrableOn,
    ← integral_inter_add_sdiff hlt hWi.integrableOn, h2]
  gcongr

/-- The right limit is reached: there are laws that agree with `P` up to `τ`, and stopping
times after `τ`, whose conditional rewards converge to `W_τ`. -/
theorem exists_tendsto_condExp_rightValue {τ : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes 𝓕₊ 0 T) :
    ∃ X : ℕ → Ω → ℝ, (∀ n, X n ∈ conditionalRewards 𝓕₊ M.laws T ξ P hτ) ∧
      ∀ᵐ ω ∂P, M.rightValue T ξ (τ ω) ω ≤ limsup (fun n ↦ (X n ω : EReal)) atTop := by
  have := M.isProbabilityMeasure hP
  have hm := hτ.1.measurableSpace_le
  -- restart at the `n`-th dyadic time after `τ`
  have hC (n : ℕ) := M.exists_restart h𝓕 hξ hP hτ (isStoppingTime_dyadicAfter hτ n)
    (finite_range_dyadicAfter (fun ω ↦ (hτ.2 ω).2) n)
    (@MeasurableSet.univ _ (isStoppingTime_dyadicAfter hτ n).measurableSpace)
    (fun r ↦ by rw [compl_univ, empty_inter]; exact @MeasurableSet.empty _ (𝓕 r))
    (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  choose P' hP' hagree' _ ρ hρ _ hηρ hle using hC
  have hagree (n : ℕ) (A : Set Ω) (hA : MeasurableSet[hτ.1.measurableSpace] A) : P' n A = P A :=
    hagree' n A (measurableSpace_le_dyadicAfter hτ n _ hA)
  have hτρ (n : ℕ) : τ ≤ ρ n := fun ω ↦
    (le_min (lt_dyadicAfter n (τ ω)).le (hτ.2 ω).2).trans (hηρ n ω (mem_univ ω))
  let X (n : ℕ) : Ω → ℝ := (P' n)[fun ω ↦ ξ (ρ n ω) ω | hτ.1.measurableSpace]
  have hXm (n : ℕ) : StronglyMeasurable[hτ.1.measurableSpace] (X n) := stronglyMeasurable_condExp
  have hXi (n : ℕ) : Integrable (X n) P :=
    integrable_of_forall_measurableSet hm (hagree n) (hXm n) integrable_condExp
  have hYi := integrable_realValue_dyadicAfter M h𝓕 hξ hP hτ
  have hWi := integrable_rightValue_comp M h𝓕 hξ hP hτ
  obtain ⟨g, hg, hWg⟩ := aestronglyMeasurable_rightValue_comp M h𝓕 hξ hP hτ
  have hgi : Integrable g P := hWi.congr hWg
  -- the part of `W_τ` above the `n`-th conditional reward tends to `0` in `L¹`
  let E (n : ℕ) : Set Ω := {ω | X n ω < g ω}
  have hE (n : ℕ) : MeasurableSet[hτ.1.measurableSpace] (E n) :=
    @measurableSet_lt _ _ _ _ _ hτ.1.measurableSpace _ _ _ _ _ (hXm n).measurable hg.measurable
  let V (n : ℕ) : Ω → ℝ := (E n).indicator (g - X n)
  have hV0 (n : ℕ) (ω : Ω) : 0 ≤ V n ω :=
    indicator_nonneg (fun ω (hω : X n ω < g ω) ↦ sub_nonneg.2 hω.le) ω
  have hVi (n : ℕ) : Integrable (V n) P := (hgi.sub (hXi n)).indicator (hm _ (hE n))
  have hVle (n : ℕ) : ∫ ω, V n ω ∂P ≤
      ∫ ω, ‖M.realValue T ξ (dyadicAfter n (τ ω)) ω - M.rightValue T ξ (τ ω) ω‖ ∂P +
        1 / ((n : ℝ) + 1) := by
    have h1 : ∫ ω, V n ω ∂P = ∫ ω in E n, M.rightValue T ξ (τ ω) ω ∂P -
        ∫ ω in E n, ξ (ρ n ω) ω ∂(P' n) := by
      have := M.isProbabilityMeasure (hP' n)
      rw [integral_indicator (hm _ (hE n))]
      simp only [Pi.sub_apply]
      rw [integral_sub hgi.integrableOn (hXi n).integrableOn,
        ← integral_congr_ae (ae_restrict_of_ae hWg),
        ← setIntegral_eq_of_forall_measurableSet hm (hagree n) (hXm n) (hE n),
        setIntegral_condExp hm (hξ.integrable _ (hP' n) _ (hρ n)) (hE n)]
    have h2 := hle n (E n) (measurableSpace_le_dyadicAfter hτ n _ (hE n)) (subset_univ _)
    have h3 := (abs_le.1 (abs_setIntegral_sub_le (hYi n) hWi (E n))).1
    linarith
  have hVlim : Tendsto (fun n ↦ ∫ ω, V n ω ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ integral_nonneg (hV0 n)) hVle ?_
    simpa using (tendsto_integral_norm_sub hYi hWi
      (tendsto_eLpNorm_realValue_dyadicAfter M h𝓕 hξ hP hτ)).add
        tendsto_one_div_add_atTop_nhds_zero_nat
  have hVn : Tendsto (fun n ↦ eLpNorm (V n - 0) 1 P) atTop (𝓝 0) := by
    refine (by simpa using ENNReal.tendsto_ofReal hVlim : Tendsto (fun n ↦
      ENNReal.ofReal (∫ ω, V n ω ∂P)) atTop (𝓝 0)).congr fun n ↦ ?_
    rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm (hVi n).1,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hVi n)]
    simp only [Real.norm_of_nonneg (hV0 n _)]
  obtain ⟨ns, -, hns⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hVn).exists_seq_tendsto_ae
  refine ⟨fun i ↦ X (ns i), fun i ↦ ⟨P' (ns i), hP' _, hagree _, ρ (ns i), hρ _, hτρ _, rfl⟩, ?_⟩
  filter_upwards [hns, hWg] with ω h hω
  have hlim : Tendsto (fun i ↦ ((g ω - V (ns i) ω : ℝ) : EReal)) atTop (𝓝 (g ω : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    simpa using h.const_sub (g ω)
  rw [hω, ← hlim.limsup_eq]
  refine limsup_le_limsup (.of_forall fun i ↦ EReal.coe_le_coe_iff.2 ?_)
  by_cases hi : ω ∈ E (ns i)
  · simp only [V, indicator_of_mem hi, Pi.sub_apply, sub_sub_cancel, le_rfl]
  · simp only [V, indicator_of_notMem hi, sub_zero]
    exact not_lt.1 hi

end ConditionalLaws

end MathFinLib
