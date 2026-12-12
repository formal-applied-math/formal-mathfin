/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFin.Probability.Brownian.BrownianMarkov
public import BrownianMotion.StochasticIntegral.ApproxSeq

/-!
# The strong Markov property of Brownian motion

The simple Markov property (`Probability/Brownian/BrownianMarkov.lean`) restarts a Brownian
motion at a fixed time `t`: the path `s ↦ X (t + s) − X t` is again a Brownian motion,
independent of the past. The strong Markov property restarts it at a stopping time `τ`: the path
`s ↦ X (τ + s) − X τ` is a Brownian motion independent of the stopping-time σ-algebra `𝓕_τ`.

The proof is the classical one (Karatzas–Shreve, Theorem 2.6.15). For a stopping time with
countably many values, on each event `{τ = t}` the restarted path is the path restarted at the
fixed time `t`, and the simple Markov property applies there. A general stopping time is
the decreasing limit of the dyadic stopping times `nnrealApproxSeq τ n` (BrownianMotion), which
take countably many values; on continuous paths the restarted paths converge, and dominated
convergence carries the identity to every finite-dimensional marginal, and the marginals
determine a finite measure on the path space.

## Main definitions

* `randomShift X σ`: the path of `X` restarted at the random time `σ`,
  `ω ↦ (s ↦ X (σ ω + s) ω − X (σ ω) ω)`, as a map into the path space `ℝ≥0 → ℝ`.

## Main results

* `measurable_randomShift`: for a stopping time and a process with measurable sections and
  continuous paths, the restarted path is measurable. Reading a path at a random time is not
  measurable on the product σ-algebra in general; here it is the limit of the restarts at the
  dyadic approximations `nnrealApproxSeq τ n` of `τ`, which take countably many values.
* `measure_inter_randomShift_preimage_of_countable`, `map_restrict_randomShift_of_countable`: the
  strong Markov property for an almost surely finite stopping time with countably many values, for
  an event `A ∈ 𝓕_τ` and a measurable set of paths `C`: `P(A ∩ {W ∈ C}) = P(A) · gaussianLimit(C)`.
* `map_restrict_randomShift`: the same identity of measures, `(P|_A).map W = P(A) • gaussianLimit`,
  for every almost surely finite stopping time, when the paths are continuous.
* `strong_markov_of_indep`: the strong Markov property for a filtration given by the hypothesis
  that each fixed-time restart is independent of `𝓕 t`: the process restarted at an almost surely
  finite stopping time is a Brownian motion, independent of `𝓕_τ`.
* `IsFilteredPreBrownian.indep_randomShift`: the simple Markov property of a filtered pre-Brownian
  motion (BrownianMotion's `IsFilteredPreBrownian`): the path restarted at a fixed time `t` is
  independent of `𝓕 t`. This supplies the hypothesis of `strong_markov_of_indep`.
* `IsFilteredPreBrownian.strong_markov`: **the strong Markov property**: for a filtered
  pre-Brownian motion with paths continuous almost surely, the process restarted at an almost
  surely finite stopping time is a Brownian motion, independent of `𝓕_τ`.
* `IsBrownianReal.strong_markov`: the same for the natural filtration of a Brownian motion.

## Scope

The stopping time is finite almost surely; on the null event `{τ = ⊤}` the path is restarted at
time `0`. The σ-algebra is `𝓕_τ` of a stopping time, not `𝓕_{τ+}` of an optional time, and the
filtration is any one for which `X` is a filtered pre-Brownian motion (for instance its natural
filtration, or, for continuous paths, the augmented right-continuous one by
`IsFilteredPreBrownian.nullAugmentation_rightCont`).

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §2.6

## Tags

strong Markov property, stopping time, Brownian motion, restart, Wiener measure, MSC 60J65,
MSC 60G40
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- The path of `X` restarted at the random time `σ`: `ω ↦ (s ↦ X (σ ω + s) ω − X (σ ω) ω)`.
At a constant time `t` it is the shifted increment path of the simple Markov property. -/
noncomputable def randomShift (X : ℝ≥0 → Ω → ℝ) (σ : Ω → ℝ≥0) (ω : Ω) : ℝ≥0 → ℝ :=
  fun s ↦ X (σ ω + s) ω - X (σ ω) ω

/-- A process read at a measurable random time with countably many values is measurable: the
preimage of a measurable set is the countable union, over the values `t`, of `{σ = t}`
intersected with the preimage under `F t`. -/
lemma measurable_apply_of_countable_range {β : Type*} [MeasurableSpace β] {F : ℝ≥0 → Ω → β}
    (hF : ∀ t, Measurable (F t)) {σ : Ω → ℝ≥0} (hσ : Measurable σ)
    (hc : (Set.range σ).Countable) : Measurable fun ω ↦ F (σ ω) ω := by
  intro B hB
  have hset : (fun ω ↦ F (σ ω) ω) ⁻¹' B = ⋃ t ∈ Set.range σ, σ ⁻¹' {t} ∩ F t ⁻¹' B := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff,
      Set.mem_range, exists_prop]
    exact ⟨fun h ↦ ⟨σ ω, ⟨ω, rfl⟩, rfl, h⟩, fun ⟨_, _, hω, h⟩ ↦ hω ▸ h⟩
  rw [hset]
  exact .biUnion hc fun t _ ↦ (hσ (measurableSet_singleton t)).inter (hF t hB)

/-- The path restarted at a measurable random time with countably many values is measurable,
as a map into the path space with the product σ-algebra. -/
lemma measurable_randomShift_of_countable (hX : ∀ t, Measurable (X t)) {σ : Ω → ℝ≥0}
    (hσ : Measurable σ) (hc : (Set.range σ).Countable) : Measurable (randomShift X σ) :=
  .of_eval fun s ↦ measurable_apply_of_countable_range
    (F := fun t ω ↦ X (t + s) ω - X t ω) (fun _ ↦ (hX _).sub (hX _)) hσ hc

/-- A stopping time read as an `ℝ≥0`-valued random time, `ω ↦ (τ ω).untopD 0`, takes
countably many values when `τ` does. -/
lemma countable_range_untopD {τ : Ω → WithTop ℝ≥0} (hc : (Set.range τ).Countable) :
    (Set.range fun ω ↦ (τ ω).untopD 0).Countable := by
  rw [show (fun ω ↦ (τ ω).untopD 0) = WithTop.untopD 0 ∘ τ from rfl, Set.range_comp]
  exact hc.image _

/-- **The strong Markov property for a stopping time with countably many values.** Let `X` be a
pre-Brownian motion with measurable sections and `𝓕` a filtration such that the path restarted
at each fixed time `t` is independent of `𝓕 t`. For an almost surely finite `𝓕`-stopping time `τ`
with countably many values, an event `A ∈ 𝓕_τ` and a measurable set of paths `C`,

  `P(A ∩ {W ∈ C}) = P(A) · gaussianLimit(C)`,

where `W` is the path restarted at `τ`. On `{τ = t}` the restarted path is the one restarted at
the fixed time `t`, and `A ∩ {τ = t} ∈ 𝓕 t`; independence and the law `gaussianLimit` of the
fixed-time restart give each piece, and the pieces add up because `τ` is finite almost surely
(on `{τ = ⊤}` the path is restarted at `0`, a null event). -/
theorem measure_inter_randomShift_preimage_of_countable {𝓕 : Filtration ℝ≥0 mΩ}
    (h : IsPreBrownianReal X P) (hX : ∀ t, Measurable (X t))
    (hind : ∀ t : ℝ≥0, Indep (MeasurableSpace.comap (randomShift X fun _ ↦ t) inferInstance)
      (𝓕 t) P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hc : (Set.range τ).Countable) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    {C : Set (ℝ≥0 → ℝ)} (hC : MeasurableSet C) :
    P (A ∩ randomShift X (fun ω ↦ (τ ω).untopD 0) ⁻¹' C) = P A * gaussianLimit C := by
  set σ : Ω → ℝ≥0 := fun ω ↦ (τ ω).untopD 0
  have hστ (ω : Ω) (hω : τ ω ≠ ⊤) : τ ω = σ ω := by
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hω
    simp only [σ, ← ht, WithTop.untopD_coe]
  have hσc : (Set.range σ).Countable := countable_range_untopD hc
  -- the event `A ∩ {τ = t}` lies in `𝓕 t`
  have hE (t : ℝ≥0) : MeasurableSet[𝓕 t] (A ∩ {ω | τ ω = t}) :=
    (hτ.measurableSet_inter_eq_iff A t).1
      (hA.inter (hτ.measurableSet_eq_of_countable_range' hc t))
  have hEm (t : ℝ≥0) : MeasurableSet (A ∩ {ω | τ ω = t}) := 𝓕.le t _ (hE t)
  -- the fixed-time restart has law `gaussianLimit`
  have hshift (t : ℝ≥0) : Measurable (randomShift X fun _ ↦ t) :=
    .of_eval fun _ ↦ (hX _).sub (hX _)
  have hlaw (t : ℝ≥0) : P (randomShift X (fun _ ↦ t) ⁻¹' C) = gaussianLimit C := by
    have hmap : P.map (randomShift X fun _ ↦ t) = gaussianLimit :=
      ((h.shift t).hasLaw_gaussianLimit (hshift t).aemeasurable).map_eq
    rw [← hmap, Measure.map_apply (hshift t) hC]
  -- split both events along the values of `τ`
  have hsplit (D : Set (ℝ≥0 → ℝ)) : (A ∩ randomShift X σ ⁻¹' D : Set Ω)
      =ᵐ[P] ⋃ t ∈ Set.range σ, A ∩ {ω | τ ω = t} ∩ randomShift X (fun _ ↦ t) ⁻¹' D := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hfin] with ω hωfin
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq,
      Set.mem_preimage, exists_prop]
    constructor
    · rintro ⟨hωA, hωD⟩
      exact ⟨σ ω, ⟨ω, rfl⟩, ⟨hωA, hστ ω hωfin⟩, hωD⟩
    · rintro ⟨t, -, ⟨hωA, hωt⟩, hωD⟩
      have hσt : σ ω = t := WithTop.coe_injective ((hστ ω hωfin).symm.trans hωt)
      refine ⟨hωA, ?_⟩
      change randomShift X (fun _ ↦ σ ω) ω ∈ D
      rwa [hσt]
  have hdisj (D : ℝ≥0 → Set Ω) :
      (Set.range σ).PairwiseDisjoint fun t ↦ A ∩ {ω | τ ω = t} ∩ D t := by
    intro t _ u _ htu
    refine Set.disjoint_left.2 fun ω h1 h2 ↦ htu ?_
    exact WithTop.coe_injective (h1.1.2.symm.trans h2.1.2)
  have hAeq : A = A ∩ randomShift X σ ⁻¹' Set.univ := by
    rw [Set.preimage_univ, Set.inter_univ]
  rw [measure_congr (hsplit C), measure_biUnion hσc (hdisj _) fun t _ ↦
    (hEm t).inter (hshift t hC)]
  conv_rhs => rw [hAeq, measure_congr (hsplit _), measure_biUnion hσc (hdisj _) fun t _ ↦
    (hEm t).inter (hshift t MeasurableSet.univ)]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun t ↦ ?_
  rw [Set.preimage_univ, Set.inter_univ, Set.inter_comm,
    (Indep_iff _ _ _).1 (hind t) _ _ ⟨C, hC, rfl⟩ (hE t), hlaw, mul_comm]

/-- **Restarting is continuous in the restart time** on continuous paths: if `σ_n ω → σ ω`, the
path restarted at `σ_n` converges, at each time `s`, to the path restarted at `σ`. -/
lemma tendsto_randomShift (hcont : ∀ ω, Continuous fun t ↦ X t ω) {σ : ℕ → Ω → ℝ≥0}
    {σ' : Ω → ℝ≥0} {ω : Ω} (h : Tendsto (σ · ω) atTop (𝓝 (σ' ω))) (s : ℝ≥0) :
    Tendsto (fun n ↦ randomShift X (σ n) ω s) atTop (𝓝 (randomShift X σ' ω s)) :=
  (((hcont ω).tendsto _).comp (h.add_const s)).sub (((hcont ω).tendsto _).comp h)

/-- The dyadic approximations of a random time converge to it as `ℝ≥0`-valued times, at every
`ω`: where `τ ω = ⊤` every approximation is `⊤` too, and all read `0`. -/
lemma tendsto_untopD_nnrealApproxSeq (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    Tendsto (fun n ↦ (nnrealApproxSeq τ n ω).untopD 0) atTop (𝓝 ((τ ω).untopD 0)) := by
  by_cases hω : τ ω = ⊤
  · have (n : ℕ) : nnrealApproxSeq τ n ω = ⊤ := by rw [nnrealApproxSeq, hω]; rfl
    simp only [this, hω]
    exact tendsto_const_nhds
  · exact (WithTop.tendsto_untopD 0 hω).comp (nnrealApproxSeq_tendsto τ ω)

/-- **The path restarted at a stopping time is measurable**, for a process with measurable
sections and continuous paths: it is the pointwise limit of the paths restarted at the dyadic
approximations `nnrealApproxSeq τ n`, stopping times with countably many values
(`measurable_randomShift_of_countable`) decreasing to `τ`. Where `τ = ⊤` the path is restarted at
`0`. -/
theorem measurable_randomShift {𝓕 : Filtration ℝ≥0 mΩ} (hX : ∀ t, Measurable (X t))
    (hcont : ∀ ω, Continuous fun t ↦ X t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    Measurable (randomShift X fun ω ↦ (τ ω).untopD 0) := by
  have hmeas (n : ℕ) : Measurable (randomShift X fun ω ↦ (nnrealApproxSeq τ n ω).untopD 0) := by
    refine measurable_randomShift_of_countable hX
      ((WithTop.measurable_untopD 0).comp (nnrealApproxSeq_isStoppingTime 𝓕 hτ n).measurable') ?_
    exact countable_range_untopD (nnrealApproxSeq_countable τ n)
  refine .of_eval fun s ↦ measurable_of_tendsto_metrizable
    (f := fun n ω ↦ randomShift X (fun ω ↦ (nnrealApproxSeq τ n ω).untopD 0) ω s)
    (fun n ↦ (measurable_pi_apply s).comp (hmeas n)) (tendsto_pi_nhds.2 fun ω ↦ ?_)
  exact tendsto_randomShift hcont (tendsto_untopD_nnrealApproxSeq τ ω) s

/-- **The strong Markov property for a stopping time with countably many values, as an identity
of measures**: under the hypotheses of `measure_inter_randomShift_preimage_of_countable`, the law
of the restarted path on an event `A ∈ 𝓕_τ` is `P(A)` times the Wiener measure `gaussianLimit`. -/
theorem map_restrict_randomShift_of_countable {𝓕 : Filtration ℝ≥0 mΩ}
    (h : IsPreBrownianReal X P) (hX : ∀ t, Measurable (X t))
    (hind : ∀ t : ℝ≥0, Indep (MeasurableSpace.comap (randomShift X fun _ ↦ t) inferInstance)
      (𝓕 t) P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hc : (Set.range τ).Countable) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (P.restrict A).map (randomShift X fun ω ↦ (τ ω).untopD 0) = P A • gaussianLimit := by
  have hW : Measurable (randomShift X fun ω ↦ (τ ω).untopD 0) :=
    measurable_randomShift_of_countable hX ((WithTop.measurable_untopD 0).comp hτ.measurable')
      (countable_range_untopD hc)
  ext C hC
  rw [Measure.map_apply hW hC, Measure.restrict_apply (hW hC), Set.inter_comm,
    smul_apply, smul_eq_mul,
    measure_inter_randomShift_preimage_of_countable h hX hind hτ hfin hc hA hC]

/-- **The strong Markov property of Brownian motion.** Let `X` be a pre-Brownian motion with
measurable sections and continuous paths, and `𝓕` a filtration such that the path restarted at
each fixed time `t` is independent of `𝓕 t`. For an almost surely finite `𝓕`-stopping time `τ`
and an event `A ∈ 𝓕_τ`, the law of the path restarted at `τ`, `W = (X_{τ+s} − X_τ)_s`, on `A` is
`P(A)` times the Wiener measure:

  `(P|_A).map W = P(A) • gaussianLimit`.

Proof: the dyadic approximations `τ_n = nnrealApproxSeq τ n` are stopping times with countably many
values, `τ ≤ τ_n` so `A ∈ 𝓕_{τ_n}`, and the identity holds at each `τ_n`
(`map_restrict_randomShift_of_countable`). Two finite measures on the path space agree when their
finite-dimensional marginals do (`IsProjectiveLimit.unique`), and two finite measures on `ℝ^I`
agree when they integrate every bounded continuous function alike
(`ext_of_forall_integral_eq_of_IsFiniteMeasure`). For such a function of finitely many coordinates
the integrals along `τ_n` are constant in `n` and converge to the one along `τ` by dominated
convergence, since the restarted paths converge pointwise (`tendsto_randomShift`). -/
theorem map_restrict_randomShift {𝓕 : Filtration ℝ≥0 mΩ}
    (h : IsPreBrownianReal X P) (hX : ∀ t, Measurable (X t))
    (hcont : ∀ ω, Continuous fun t ↦ X t ω)
    (hind : ∀ t : ℝ≥0, Indep (MeasurableSpace.comap (randomShift X fun _ ↦ t) inferInstance)
      (𝓕 t) P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (P.restrict A).map (randomShift X fun ω ↦ (τ ω).untopD 0) = P A • gaussianLimit := by
  have : IsProbabilityMeasure P := h.isGaussianProcess.isProbabilityMeasure
  have : IsFiniteMeasure (P A • gaussianLimit) := ⟨by simp⟩
  set W := randomShift X fun ω ↦ (τ ω).untopD 0
  set Wn : ℕ → Ω → ℝ≥0 → ℝ := fun n ↦ randomShift X fun ω ↦ (nnrealApproxSeq τ n ω).untopD 0
  have hτn (n : ℕ) := nnrealApproxSeq_isStoppingTime 𝓕 hτ n
  have hfinn (n : ℕ) : ∀ᵐ ω ∂P, nnrealApproxSeq τ n ω ≠ ⊤ := by
    filter_upwards [hfin] with ω hω
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hω
    rw [nnrealApproxSeq, ← ht]
    exact WithTop.coe_ne_top
  have hn (n : ℕ) : (P.restrict A).map (Wn n) = P A • gaussianLimit :=
    map_restrict_randomShift_of_countable h hX hind (hτn n) (hfinn n)
      (nnrealApproxSeq_countable τ n)
      (hτ.measurableSpace_mono (hτn n) (nnrealApproxSeq_le τ n) _ hA)
  have hWm : Measurable W := measurable_randomShift hX hcont hτ
  have hWnm (n : ℕ) : Measurable (Wn n) := measurable_randomShift hX hcont (hτn n)
  have hlim (ω : Ω) : Tendsto (fun n ↦ Wn n ω) atTop (𝓝 (W ω)) :=
    tendsto_pi_nhds.2 fun s ↦ tendsto_randomShift hcont (tendsto_untopD_nnrealApproxSeq τ ω) s
  refine IsProjectiveLimit.unique (P := fun I ↦ (P A • gaussianLimit).map I.restrict)
    (fun I ↦ ?_) (fun _ ↦ rfl)
  have hr : Measurable (I.restrict (π := fun _ : ℝ≥0 ↦ ℝ)) := Finset.measurable_restrict I
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have hint (V : Ω → ℝ≥0 → ℝ) (hV : Measurable V) :
      ∫ x, f x ∂((P.restrict A).map V).map I.restrict
        = ∫ ω, f (I.restrict (V ω)) ∂P.restrict A := by
    rw [Measure.map_map hr hV, integral_map (hr.comp hV).aemeasurable
      f.continuous.aestronglyMeasurable]
    rfl
  have hconst (n : ℕ) : ∫ x, f x ∂(P A • gaussianLimit).map I.restrict
      = ∫ ω, f (I.restrict (Wn n ω)) ∂P.restrict A := by
    rw [← hn n, hint _ (hWnm n)]
  change _ = ∫ x, f x ∂(P A • gaussianLimit).map I.restrict
  rw [hint W hWm]
  refine tendsto_nhds_unique (l := (atTop : Filter ℕ)) ?_ (tendsto_const_nhds.congr hconst)
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ (f.continuous.measurable.comp (hr.comp (hWnm n))).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ f.norm_coe_le_norm _) (ae_of_all _ ?_)
  intro ω
  exact (f.continuous.tendsto _).comp
    (tendsto_pi_nhds.2 fun i ↦ (continuous_apply _).continuousAt.tendsto.comp (hlim ω))

/-- **The strong Markov property, for a filtration given by an independence hypothesis.** Let `X`
be a pre-Brownian motion with measurable sections and continuous paths, and `𝓕` a filtration such
that the path restarted at each fixed time `t` is independent of `𝓕 t` (for a filtered
pre-Brownian motion this is `IsFilteredPreBrownian.indep_randomShift`). For an almost surely
finite `𝓕`-stopping time `τ`, the process restarted at `τ`, `s ↦ X_{τ+s} − X_τ`, is a Brownian
motion, and it is independent of the stopping-time σ-algebra `𝓕_τ`. -/
theorem strong_markov_of_indep {𝓕 : Filtration ℝ≥0 mΩ}
    (h : IsPreBrownianReal X P) (hX : ∀ t, Measurable (X t))
    (hcont : ∀ ω, Continuous fun t ↦ X t ω)
    (hind : ∀ t : ℝ≥0, Indep (MeasurableSpace.comap (randomShift X fun _ ↦ t) inferInstance)
      (𝓕 t) P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    IsBrownianReal (fun s ω ↦ randomShift X (fun ω ↦ (τ ω).untopD 0) ω s) P ∧
      Indep (MeasurableSpace.comap (randomShift X fun ω ↦ (τ ω).untopD 0) inferInstance)
        hτ.measurableSpace P := by
  have : IsProbabilityMeasure P := h.isGaussianProcess.isProbabilityMeasure
  have hW := measurable_randomShift hX hcont hτ
  have hlaw : P.map (randomShift X fun ω ↦ (τ ω).untopD 0) = gaussianLimit := by
    simpa using map_restrict_randomShift h hX hcont hind hτ hfin (A := Set.univ) .univ
  refine ⟨⟨HasLaw.IsPreBrownianReal ⟨hW.aemeasurable, hlaw⟩, ae_of_all _ fun ω ↦
    ((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const⟩,
    (Indep_iff _ _ _).2 ?_⟩
  rintro _ A ⟨C, hC, rfl⟩ hA
  have hmap := congrArg (· C) (map_restrict_randomShift h hX hcont hind hτ hfin hA)
  simp only [Measure.map_apply hW hC, Measure.restrict_apply (hW hC), smul_apply,
    smul_eq_mul] at hmap
  rw [hmap, mul_comm, ← hlaw, Measure.map_apply hW hC]

/-- Independence of a σ-algebra from the σ-algebra generated by a map is unchanged when the map is
changed on a null set: the events involved change only by null sets. -/
lemma indep_comap_of_ae_eq {β : Type*} [MeasurableSpace β] {f g : Ω → β}
    {m : MeasurableSpace Ω} (hfg : f =ᵐ[P] g)
    (h : Indep (MeasurableSpace.comap f inferInstance) m P) :
    Indep (MeasurableSpace.comap g inferInstance) m P := by
  rw [Indep_iff] at h ⊢
  rintro _ A ⟨C, hC, rfl⟩ hA
  have hpre (B : Set Ω) : (g ⁻¹' C ∩ B : Set Ω) =ᵐ[P] f ⁻¹' C ∩ B := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hfg] with ω hω
    simp [hω]
  rw [measure_congr (hpre A), ← Set.inter_univ (g ⁻¹' C), measure_congr (hpre _),
    Set.inter_univ]
  exact h _ _ ⟨C, hC, rfl⟩ hA

/-! ### Filtered Brownian motion -/

/-- Independence from `m₃` survives enlarging `m₁` by a σ-algebra `m₂` independent of `m₁ ⊔ m₃`:
on the π-system of intersections `a ∩ c`, `P(a ∩ c ∩ b) = P(c) P(a ∩ b) = P(c) P(a) P(b)`. -/
lemma indep_sup_of_indep_sup [IsProbabilityMeasure P] {m₁ m₂ m₃ : MeasurableSpace Ω}
    (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ) (h₃ : m₃ ≤ mΩ) (h13 : Indep m₁ m₃ P)
    (h2 : Indep m₂ (m₁ ⊔ m₃) P) : Indep (m₁ ⊔ m₂) m₃ P := by
  set p : Set (Set Ω) := {s | ∃ a c, MeasurableSet[m₁] a ∧ MeasurableSet[m₂] c ∧ s = a ∩ c}
  have hp : IsPiSystem p := by
    rintro _ ⟨a, c, ha, hc, rfl⟩ _ ⟨a', c', ha', hc', rfl⟩ -
    exact ⟨a ∩ a', c ∩ c', ha.inter ha', hc.inter hc', by ext; simp only [Set.mem_inter_iff]; tauto⟩
  have hgen : m₁ ⊔ m₂ = MeasurableSpace.generateFrom p := by
    refine le_antisymm (sup_le (fun a ha ↦ ?_) (fun c hc ↦ ?_)) (MeasurableSpace.generateFrom_le ?_)
    · exact MeasurableSpace.measurableSet_generateFrom ⟨a, Set.univ, ha, .univ, by simp⟩
    · exact MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, c, .univ, hc, by simp⟩
    · rintro _ ⟨a, c, ha, hc, rfl⟩
      exact (le_sup_left (b := m₂) _ ha).inter (le_sup_right (a := m₁) _ hc)
  refine IndepSets.indep (sup_le h₁ h₂) h₃ hp (@MeasurableSpace.isPiSystem_measurableSet Ω m₃)
    hgen MeasurableSpace.generateFrom_measurableSet.symm ((IndepSets_iff _ _ _).2 ?_)
  rintro _ b ⟨a, c, ha, hc, rfl⟩ hb
  have hI := (Indep_iff _ _ _).1 h2
  rw [show a ∩ c ∩ b = c ∩ (a ∩ b) by ext; simp only [Set.mem_inter_iff]; tauto,
    hI _ _ hc ((le_sup_left (b := m₃) _ ha).inter (le_sup_right (a := m₁) _ hb)),
    (Indep_iff _ _ _).1 h13 _ _ ha hb, Set.inter_comm a c, hI _ _ hc (le_sup_left (b := m₃) _ ha),
    mul_assoc]

/-- **The simple Markov property of a filtered pre-Brownian motion.** For a pre-Brownian motion
`X` adapted to `𝓕` whose increments `X_v − X_u` are independent of `𝓕 u`
(`IsFilteredPreBrownian`), the path restarted at a fixed time `t` is independent of `𝓕 t`.
The increments after `t` over finitely many times are built one at a time: the increment over
`[t + w, t + v]` is independent of `𝓕 (t + w)`, which holds `𝓕 t` and the earlier increments
(`indep_sup_of_indep_sup`); the finite families are directed and generate the path's
σ-algebra (`indep_iSup_of_monotone`). -/
theorem _root_.ProbabilityTheory.IsFilteredPreBrownian.indep_randomShift
    {𝓕 : Filtration ℝ≥0 mΩ} (h : IsFilteredPreBrownian X 𝓕 P) (t : ℝ≥0) :
    Indep (MeasurableSpace.comap (randomShift X fun _ ↦ t) inferInstance) (𝓕 t) P := by
  have : IsProbabilityMeasure P := h.isGaussianProcess.isProbabilityMeasure
  have hXF (u : ℝ≥0) : Measurable[𝓕 u] (X u) := (h.stronglyAdapted u).measurable
  have hX (u : ℝ≥0) : Measurable (X u) := (hXF u).mono (𝓕.le u) le_rfl
  -- the σ-algebra of the increments after `t` at the times of a finite set `J`
  set G : Finset ℝ≥0 → MeasurableSpace Ω := fun J ↦
    ⨆ u ∈ J, MeasurableSpace.comap (fun ω ↦ X (t + u) ω - X t ω) inferInstance
  have hGle (J : Finset ℝ≥0) : G J ≤ mΩ :=
    iSup₂_le fun _ _ ↦ ((hX _).sub (hX _)).comap_le
  have hGF (J : Finset ℝ≥0) : G J ≤ 𝓕 (t + J.sup id) :=
    iSup₂_le fun u hu ↦ (((hXF _).mono (𝓕.mono (by gcongr; exact Finset.le_sup (f := id) hu))
      le_rfl).sub ((hXF t).mono (𝓕.mono le_self_add) le_rfl)).comap_le
  have hG (J : Finset ℝ≥0) : Indep (G J) (𝓕 t) P := by
    induction J using Finset.induction_on_max with
    | empty => simpa [G] using indep_bot_left (𝓕 t)
    | insert v J hlt ih =>
      set w := J.sup id
      have hwv : w ≤ v := Finset.sup_le fun u hu ↦ (hlt u hu).le
      set D := MeasurableSpace.comap (X (t + v) - X (t + w)) inferInstance
      have hDm : Measurable[D] (fun ω ↦ X (t + v) ω - X (t + w) ω) := comap_measurable _
      have hw : Measurable[G J] fun ω ↦ X (t + w) ω - X t ω := by
        rcases J.eq_empty_or_nonempty with rfl | hne
        · simp [w]
        · obtain ⟨u, hu, hwu⟩ := Finset.exists_mem_eq_sup J hne id
          rw [show w = u from hwu]
          exact (comap_measurable _).mono
            (le_iSup₂ (f := fun u (_ : u ∈ J) ↦
              MeasurableSpace.comap (fun ω ↦ X (t + u) ω - X t ω) inferInstance) u hu) le_rfl
      have hle : G (insert v J) ≤ G J ⊔ D := by
        refine iSup₂_le fun u hu ↦ ?_
        rcases Finset.mem_insert.1 hu with rfl | hu
        · have : (fun ω ↦ X (t + u) ω - X t ω)
              = fun ω ↦ (X (t + u) ω - X (t + w) ω) + (X (t + w) ω - X t ω) := by
            funext ω; ring
          rw [this]
          exact ((hDm.mono le_sup_right le_rfl).add (hw.mono le_sup_left le_rfl)).comap_le
        · exact (le_iSup₂ (f := fun u (_ : u ∈ J) ↦
            MeasurableSpace.comap (fun ω ↦ X (t + u) ω - X t ω) inferInstance) u hu).trans
            le_sup_left
      refine indep_of_indep_of_le_left ?_ hle
      exact indep_sup_of_indep_sup (hGle J) (((hX _).sub (hX _)).comap_le) (𝓕.le t) ih
        (indep_of_indep_of_le_right (h.indep _ _ (by gcongr))
          (sup_le (hGF J) (𝓕.mono le_self_add)))
  -- the restarted path generates the directed union of the `G J`
  have hsup : MeasurableSpace.comap (randomShift X fun _ ↦ t) inferInstance = ⨆ J, G J := by
    rw [show (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) = MeasurableSpace.pi from rfl,
      MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp_rw [MeasurableSpace.comap_comp]
    exact iSup_eq_iSup_finset _
  rw [hsup]
  exact indep_iSup_of_monotone hG hGle (𝓕.le t) fun _ _ hJ ↦
    biSup_mono fun _ hu ↦ Finset.mem_of_subset hJ hu

/-- **The strong Markov property of Brownian motion** (after Karatzas–Shreve, Theorem 2.6.15). Let
`X` be a pre-Brownian motion for a filtration `𝓕` (`IsFilteredPreBrownian`: adapted, with
increments `X_v − X_u` independent of `𝓕 u`) whose paths are continuous almost surely. For an
almost surely finite `𝓕`-stopping time `τ`, the process restarted at `τ`, `s ↦ X_{τ+s} − X_τ`, is
a Brownian motion, and it is independent of the stopping-time σ-algebra `𝓕_τ`: after a stopping
time, Brownian motion starts afresh, independently of its past.

The continuous modification `mk` of `X` agrees with `X` at all times outside a null set
(`IsBrownianReal.mk_ae_forall_eq`), so `strong_markov_of_indep` applies to it, with the
independence of the fixed-time restarts (`IsFilteredPreBrownian.indep_randomShift`) passed to it
along that almost sure equality. -/
theorem _root_.ProbabilityTheory.IsFilteredPreBrownian.strong_markov {𝓕 : Filtration ℝ≥0 mΩ}
    (h : IsFilteredPreBrownian X 𝓕 P) (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    IsBrownianReal (fun s ω ↦ randomShift X (fun ω ↦ (τ ω).untopD 0) ω s) P ∧
      Indep (MeasurableSpace.comap (randomShift X fun ω ↦ (τ ω).untopD 0) inferInstance)
        hτ.measurableSpace P := by
  have hB : IsBrownianReal X P := ⟨h.toIsPreBrownianReal, hcont⟩
  have h' := h.toIsPreBrownianReal
  have hshift (σ : Ω → ℝ≥0) : randomShift (h'.mk X) σ =ᵐ[P] randomShift X σ := by
    filter_upwards [hB.mk_ae_forall_eq] with ω hω
    funext s
    simp only [randomShift, hω]
  obtain ⟨h1, h2⟩ := strong_markov_of_indep h'.isBrownianReal_mk.toIsPreBrownianReal
    h'.measurable_mk h'.continuous_mk
    (fun t ↦ indep_comap_of_ae_eq (hshift _).symm (h.indep_randomShift t)) hτ hfin
  refine ⟨⟨h1.toIsPreBrownianReal.congr fun s ↦ ?_, ?_⟩, indep_comap_of_ae_eq (hshift _) h2⟩
  · filter_upwards [hshift fun ω ↦ (τ ω).untopD 0] with ω hω
    exact congrFun hω s
  · filter_upwards [hcont] with ω hω
    exact (hω.comp (continuous_const.add continuous_id)).sub continuous_const

/-- **The strong Markov property for the natural filtration.** For a Brownian motion `X`
(`IsBrownianReal`) with measurable sections and an almost surely finite stopping time `τ` of its
natural filtration `σ(X_u : u ≤ t)`, the process restarted at `τ` is a Brownian motion independent
of `𝓕_τ`. A pre-Brownian motion is a filtered one for its natural filtration
(`IsPreBrownianReal.isFilteredPreBrownian`). -/
theorem _root_.ProbabilityTheory.IsBrownianReal.strong_markov (hB : IsBrownianReal X P)
    (hX : ∀ t, Measurable (X t)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.natural X fun t ↦ (hX t).stronglyMeasurable) τ)
    (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    IsBrownianReal (fun s ω ↦ randomShift X (fun ω ↦ (τ ω).untopD 0) ω s) P ∧
      Indep (MeasurableSpace.comap (randomShift X fun ω ↦ (τ ω).untopD 0) inferInstance)
        hτ.measurableSpace P :=
  (hB.toIsPreBrownianReal.isFilteredPreBrownian hX).strong_markov hB.cont hτ hfin

end MathFin
