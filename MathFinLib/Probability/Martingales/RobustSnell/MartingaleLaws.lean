/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.RobustSnell.Envelope
public import Mathlib.MeasureTheory.SetAlgebra
import BrownianMotion.StochasticIntegral.OptionalSampling
import BrownianMotion.StochasticIntegral.Quasimartingale.CadlagModification
import MathFinLib.Probability.Analysis.SemianalyticIntegral
import MathFinLib.Probability.Martingales.MartingaleSetIntegral

/-!
# All martingale laws of a price

Let `S i`, for countably many `i`, be the prices of assets on a standard Borel space with a
filtration `𝓕` of countably generated σ-algebras. This file shows that the set `𝒫` of *all* laws
under which every `S i` is a martingale is a family with conditional laws
(`ConditionalLaws.ofMartingale`). A law in `𝒫(t, ω)` gives probability one to the past of `ω`, and
after `t` the prices are martingales under it. So the aggregation theorem applies to `𝒫`, although
no law need dominate it.

## What is assumed of the prices

* `S i` is adapted to `𝓕`.
* `S i t ω ≥ 0` for all `t` and `ω`, not only almost surely. For a price of both signs a mixture of
  martingale laws need not keep the price integrable, and then pasting fails. Prices bounded below
  by a constant are covered by adding the constant.
* *Every* path of `S i` is right-continuous. No left limits are assumed.

The value `S i 0` is not fixed: it may be random and differ from law to law. If it is constant on
`Ω`, all laws have the same price today. The integrability of each `S i t` is part of the word
martingale. These are true martingales for `𝓕`, not local martingales. The space `Ω`, the filtration
and the marginals are free, unlike in `ProcessLaw.martingaleLaws`, where the marginals are given and
`Ω` is a product space.

## The idea

By right-continuity the martingale property after `t` is a countable list of equations between
integrals (`exists_countable_isMartingaleAfter`). So the martingale laws form a measurable set, and
the property passes to almost every conditional law.

## Main definitions

* `IsMartingaleAfter S 𝓕 t Q`: from `t` on, the prices are integrable under `Q` and their integrals
  over events of the past do not change.
* `ConditionalLaws.ofMartingale`: the family of all martingale laws.

## Main results

* `measurableSet_isMartingaleAfter`: the laws under which the prices are martingales after `t` form
  a measurable set. With it the graph of the conditional laws is analytic.
* `IsMartingaleAfter.ae_condExpKernel`: stability under conditioning.
* `IsMartingaleAfter.bind`: stability under pasting.
* `MeasureTheory.Martingale.isStrongSupermartingale`: a right-continuous martingale is a strong
  supermartingale for `𝓕₊`.

## References

* [A. Neufeld and M. Nutz, *Superreplication under volatility uncertainty for measurable
  claims*][NeufeldNutz2013] (martingale laws with a constraint on the volatility)
* [M. Rodrigues, *arXiv:2506.14553*][Rodrigues2025], Assumption 2.2
* [Z. Liu, *Robust hedging of American options with irregular payoffs*][Liu2026IrregularAmerican],
  Theorem 1.1 (the aggregation theorem that is applied to this family)

## Tags

martingale measure, nondominated model, family of priors, regular conditional probability, pasting,
optional sampling, MSC 60G44, MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal MeasureTheory.Filtration

namespace MathFinLib

variable {ι Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The processes `S i` are martingales *after* `t` under `Q`: from `t` on they are integrable, and
their integrals over the events of the past do not change. -/
structure IsMartingaleAfter (S : ι → ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (t : ℝ≥0)
    (Q : Measure Ω) : Prop where
  integrable (i : ι) {r : ℝ≥0} : t ≤ r → Integrable (S i r) Q
  setIntegral_eq (i : ι) {r s : ℝ≥0} : t ≤ r → r ≤ s → ∀ A, MeasurableSet[𝓕 r] A →
    ∫ ω in A, S i s ω ∂Q = ∫ ω in A, S i r ω ∂Q

variable {S : ι → ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {t : ℝ≥0} {Q : Measure Ω}

/-- The martingale property is needed only on a dense sequence of times and on generators of the
past. It then holds at all times, and for the events of `𝓕₊` too. -/
theorem IsMartingaleAfter.of_dense [IsFiniteMeasure Q] (hS : ∀ i, StronglyAdapted 𝓕 (S i))
    (hc : ∀ i ω, IsRightContinuous (S i · ω)) {b : ℝ≥0 → Set (Set Ω)}
    (hb : ∀ r, 𝓕 r = MeasurableSpace.generateFrom (b r)) (hπ : ∀ r, IsPiSystem (b r))
    (huniv : ∀ r, univ ∈ b r) {u : ℕ → ℝ≥0} (hu : DenseRange u)
    (hi : ∀ i j, t < u j → Integrable (S i (u j)) Q)
    (h : ∀ i j k, t < u j → u j ≤ u k → ∀ A ∈ b (u j),
      ∫ ω in A, S i (u k) ω ∂Q = ∫ ω in A, S i (u j) ω ∂Q) : IsMartingaleAfter S 𝓕₊ t Q := by
  have key (i : ι) {r : ℝ≥0} (hr : t ≤ r) {k : ℕ} (hk : r < u k) : Integrable (S i r) Q ∧
      ∀ A, MeasurableSet[𝓕₊ r] A → ∫ ω in A, S i (u k) ω ∂Q = ∫ ω in A, S i r ω ∂Q := by
    -- times of the sequence that decrease to `r`
    have hex (n : ℕ) : ∃ j, r < u j ∧ u j < min (u k) (r + 1 / ((n : ℝ≥0) + 1)) :=
      hu.exists_mem_open isOpen_Ioo
        (nonempty_Ioo.2 (lt_min hk (lt_add_of_pos_right _ (by positivity))))
    choose j hrj hj using hex
    have hik := hi i k (hr.trans_lt hk)
    have hij (n : ℕ) := hi i _ (hr.trans_lt (hrj n))
    have hset (n : ℕ) {A : Set Ω} (hA : MeasurableSet[𝓕 (u (j n))] A) :
        ∫ ω in A, S i (u k) ω ∂Q = ∫ ω in A, S i (u (j n)) ω ∂Q := by
      have h' := h i (j n) k (hr.trans_lt (hrj n)) ((hj n).trans_le (min_le_left _ _)).le
      exact setIntegral_eq_of_isPiSystem (𝓕.le _) (hb _) (hπ _) hik (hij n)
        (by simpa only [setIntegral_univ] using h' univ (huniv _)) h' hA
    have hui : UniformIntegrable (fun n ↦ S i (u (j n))) 1 Q :=
      (hik.uniformIntegrable_condExp fun n ↦ 𝓕.le (u (j n))).ae_eq fun n ↦
        (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le _) hik (fun _ _ _ ↦ (hij n).integrableOn)
          (fun A hA _ ↦ (hset n hA).symm) (hS i _).aestronglyMeasurable).symm
    have hlim (ω : Ω) : Tendsto (fun n ↦ S i (u (j n)) ω) atTop (𝓝 (S i r ω)) := by
      refine (hc i ω r).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hrj⟩)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h := fun n : ℕ ↦ r + 1 / ((n : ℝ≥0) + 1)) ?_ (fun n ↦ (hrj n).le)
        fun n ↦ ((hj n).trans_le (min_le_right _ _)).le
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_add r
    refine ⟨hui.integrable_of_ae_tendsto (.of_forall hlim), fun A hA ↦ ?_⟩
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ ?_)
      (hui.tendsto_setIntegral (.of_forall hlim) A)
    exact hset n (rightCont_le_of_lt 𝓕 (hrj n) _ hA)
  have hgt (r : ℝ≥0) : ∃ k, r < u k := by simpa using hu.exists_gt r
  refine ⟨fun i r hr ↦ ?_, fun i r s hr hrs A hA ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hgt r
    exact (key i hr hk).1
  · obtain ⟨k, hk⟩ := hgt s
    rw [← (key i (hr.trans hrs) hk).2 A (𝓕₊.mono hrs _ hA), (key i hr (hrs.trans_lt hk)).2 A hA]

/-- For right-continuous paths a martingale after `t` for `𝓕` is one for `𝓕₊`. -/
theorem IsMartingaleAfter.rightCont [IsFiniteMeasure Q] (hS : ∀ i, StronglyAdapted 𝓕 (S i))
    (hc : ∀ i ω, IsRightContinuous (S i · ω)) (h : IsMartingaleAfter S 𝓕 t Q) :
    IsMartingaleAfter S 𝓕₊ t Q :=
  .of_dense hS hc (b := fun r ↦ {A | MeasurableSet[𝓕 r] A})
    (fun r ↦ (@MeasurableSpace.generateFrom_measurableSet Ω (𝓕 r)).symm)
    (fun r ↦ @MeasurableSpace.isPiSystem_measurableSet Ω (𝓕 r))
    (fun r ↦ @MeasurableSet.univ Ω (𝓕 r)) (TopologicalSpace.denseRange_denseSeq ℝ≥0)
    (fun i _ hj ↦ h.integrable i hj.le) fun i _ _ hj hjk ↦ h.setIntegral_eq i hj.le hjk

/-- **The martingale property after `t` is a countable list of equations**:
`E[1_A S_s] = E[1_A S_r]` for countably many `(i, r, s, A)` with `t ≤ r ≤ s` and `A` an event of
`𝓕 r`. -/
theorem exists_countable_isMartingaleAfter [Countable ι] (hS : ∀ i, StronglyAdapted 𝓕 (S i))
    (hc : ∀ i ω, IsRightContinuous (S i · ω))
    (h𝓕 : ∀ t, @MeasurableSpace.CountablyGenerated Ω (𝓕 t)) (t : ℝ≥0) :
    ∃ E : Set (ι × ℝ≥0 × ℝ≥0 × Set Ω), E.Countable ∧
      (∀ e ∈ E, t ≤ e.2.1 ∧ e.2.1 ≤ e.2.2.1 ∧ MeasurableSet[𝓕 e.2.1] e.2.2.2) ∧
      ∀ Q : Measure Ω, IsFiniteMeasure Q → (∀ e ∈ E, Integrable (S e.1 e.2.1) Q ∧
        ∫ ω in e.2.2.2, S e.1 e.2.2.1 ω ∂Q = ∫ ω in e.2.2.2, S e.1 e.2.1 ω ∂Q) →
        IsMartingaleAfter S 𝓕 t Q := by
  choose b hbc hb using fun r ↦ (h𝓕 r).isCountablyGenerated
  let u := TopologicalSpace.denseSeq ℝ≥0
  have hgen (r : ℝ≥0) : 𝓕 r = MeasurableSpace.generateFrom (generateSetAlgebra (b r)) :=
    (hb r).trans generateFrom_generateSetAlgebra_eq.symm
  have halg (r : ℝ≥0) : IsSetAlgebra (generateSetAlgebra (b r)) := isSetAlgebra_generateSetAlgebra
  refine ⟨⋃ (i) (j) (k) (_ : t < u j ∧ u j ≤ u k),
    (fun A ↦ (i, u j, u k, A)) '' generateSetAlgebra (b (u j)), ?_, ?_, fun Q _ h ↦ ?_⟩
  · exact countable_iUnion fun _ ↦ countable_iUnion fun _ ↦ countable_iUnion fun _ ↦
      countable_iUnion fun _ ↦ (countable_generateSetAlgebra (hbc _)).image _
  · simp only [mem_iUnion]
    rintro _ ⟨i, j, k, ⟨hj, hjk⟩, A, hA, rfl⟩
    exact ⟨hj.le, hjk, hgen (u j) ▸ MeasurableSpace.measurableSet_generateFrom hA⟩
  · simp only [mem_iUnion] at h
    have h' := IsMartingaleAfter.of_dense (Q := Q) (t := t) hS hc hgen
      (fun r ↦ (halg r).isSetRing.isSetSemiring.isPiSystem) (fun r ↦ (halg r).univ_mem)
      (TopologicalSpace.denseRange_denseSeq ℝ≥0)
      (fun i j hj ↦ (h _ ⟨i, j, j, ⟨hj, le_rfl⟩, _, (halg _).univ_mem, rfl⟩).1)
      fun i j k hj hjk A hA ↦ (h _ ⟨i, j, k, ⟨hj, hjk⟩, A, hA, rfl⟩).2
    exact ⟨h'.integrable, fun i r s hr hrs A hA ↦
      h'.setIntegral_eq i hr hrs A (Filtration.le_rightCont 𝓕 _ _ hA)⟩

/-- The laws under which the `S i` are martingales after `t` form a measurable set. -/
theorem measurableSet_isMartingaleAfter [Countable ι] (hS : ∀ i, StronglyAdapted 𝓕 (S i))
    (hc : ∀ i ω, IsRightContinuous (S i · ω))
    (h𝓕 : ∀ t, @MeasurableSpace.CountablyGenerated Ω (𝓕 t)) (t : ℝ≥0) :
    MeasurableSet {Q : ProbabilityMeasure Ω | IsMartingaleAfter S 𝓕 t (Q : Measure Ω)} := by
  obtain ⟨E, hE, hE', h⟩ := exists_countable_isMartingaleAfter hS hc h𝓕 t
  have hm (i : ι) (r : ℝ≥0) : StronglyMeasurable (S i r) := (hS i r).mono (𝓕.le r)
  have hint {f : Ω → ℝ} (hf : StronglyMeasurable f) :
      Measurable fun Q : ProbabilityMeasure Ω ↦ ∫ ω, f ω ∂(Q : Measure Ω) :=
    ((hf.comp_measurable (measurable_snd (α := Unit))).integral_probabilityMeasure).measurable.comp
      (measurable_prodMk_left (x := ()))
  have hset : {Q : ProbabilityMeasure Ω | IsMartingaleAfter S 𝓕 t (Q : Measure Ω)} =
      ⋂ e ∈ E, {Q : ProbabilityMeasure Ω | ∫⁻ ω, ‖S e.1 e.2.1 ω‖ₑ ∂(Q : Measure Ω) < ⊤} ∩
        {Q : ProbabilityMeasure Ω | ∫ ω, e.2.2.2.indicator (S e.1 e.2.2.1) ω ∂(Q : Measure Ω) =
          ∫ ω, e.2.2.2.indicator (S e.1 e.2.1) ω ∂(Q : Measure Ω)} := by
    refine Subset.antisymm (fun Q hQ ↦ mem_iInter₂.2 fun e he ↦ ?_) fun Q hQ ↦
      h Q inferInstance fun e he ↦ ?_
    all_goals obtain ⟨h1, h2, h3⟩ := hE' e he
    · refine ⟨(hQ.integrable _ h1).2, ?_⟩
      simpa only [mem_ofPred_eq, integral_indicator (𝓕.le _ _ h3)] using
        hQ.setIntegral_eq _ h1 h2 _ h3
    · have h4 := mem_iInter₂.1 hQ e he
      simp only [mem_inter_iff, mem_ofPred_eq, integral_indicator (𝓕.le _ _ h3)] at h4
      exact ⟨⟨(hm _ _).aestronglyMeasurable, h4.1⟩, h4.2⟩
  rw [hset]
  refine .biInter hE fun e he ↦ .inter (measurableSet_lt ?_ measurable_const)
    (measurableSet_eq_fun (hint ((hm _ _).indicator (𝓕.le _ _ (hE' e he).2.2)))
      (hint ((hm _ _).indicator (𝓕.le _ _ (hE' e he).2.2))))
  exact (Measure.measurable_lintegral (hm _ _).measurable.eNorm).comp measurable_subtype_coe

/-- A martingale after time `0` is a martingale. -/
theorem isMartingaleAfter_zero_iff [IsFiniteMeasure Q] (hS : ∀ i, StronglyAdapted 𝓕 (S i)) :
    IsMartingaleAfter S 𝓕 0 Q ↔ ∀ i, Martingale (S i) 𝓕 Q := by
  exact ⟨fun h i ↦ martingale_iff_setIntegral_eq.2 ⟨hS i, fun _ ↦ h.integrable i zero_le,
    fun _ _ hrs A hA ↦ (h.setIntegral_eq i zero_le hrs A hA).symm⟩,
    fun h ↦ ⟨fun i r _ ↦ (h i).integrable r, fun i _ _ _ hrs _ hA ↦
      ((h i).setIntegral_eq hrs hA).symm⟩⟩

/-- For nonnegative processes the martingale property can be read off integrals of `[0, ∞]`-valued
functions. -/
theorem IsMartingaleAfter.setLIntegral_eq (h : IsMartingaleAfter S 𝓕 t Q)
    (h0 : ∀ i r ω, 0 ≤ S i r ω) (i : ι) {r s : ℝ≥0} (hr : t ≤ r) (hrs : r ≤ s) {A : Set Ω}
    (hA : MeasurableSet[𝓕 r] A) :
    ∫⁻ ω in A, ENNReal.ofReal (S i s ω) ∂Q = ∫⁻ ω in A, ENNReal.ofReal (S i r ω) ∂Q := by
  rw [← ofReal_integral_eq_lintegral_ofReal (h.integrable i (hr.trans hrs)).integrableOn
    (.of_forall (h0 i s)), ← ofReal_integral_eq_lintegral_ofReal (h.integrable i hr).integrableOn
    (.of_forall (h0 i r)), h.setIntegral_eq i hr hrs A hA]

section Family

variable [StandardBorelSpace Ω] [Countable ι] (hS : ∀ i, StronglyAdapted 𝓕 (S i))
  (hc : ∀ i ω, IsRightContinuous (S i · ω)) (h0 : ∀ i r ω, 0 ≤ S i r ω)
  (h𝓕 : ∀ t, @MeasurableSpace.CountablyGenerated Ω (𝓕 t))

include hS hc h𝓕 in
/-- **Conditioning.** Under almost every conditional law given `𝓕 t` the price is a martingale
after `t`. -/
theorem IsMartingaleAfter.ae_condExpKernel {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsMartingaleAfter S 𝓕 0 P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, IsMartingaleAfter S 𝓕 t (condExpKernel P (𝓕 t) ω) := by
  obtain ⟨E, hE, hE', hcrit⟩ := exists_countable_isMartingaleAfter hS hc h𝓕 t
  have hi (i : ι) (r : ℝ≥0) : Integrable (S i r) P := h.integrable i zero_le
  refine ((ae_ball_iff hE).2 fun e he ↦ ?_).mono fun ω ↦ hcrit _ inferInstance
  obtain ⟨h1, h2, h3⟩ := hE' e he
  have hA := 𝓕.le _ _ h3
  have h4 : P[e.2.2.2.indicator (S e.1 e.2.2.1) | 𝓕 e.2.1] =ᵐ[P] e.2.2.2.indicator (S e.1 e.2.1) :=
    (condExp_indicator (hi _ _) h3).trans
      ((((isMartingaleAfter_zero_iff hS).1 h e.1).condExp_ae_eq h2).indicator)
  filter_upwards [(hi e.1 e.2.1).condExpKernel_ae (m := 𝓕 t),
    condExp_ae_eq_integral_condExpKernel (𝓕.le t) ((hi e.1 e.2.2.1).indicator hA),
    condExp_ae_eq_integral_condExpKernel (𝓕.le t) ((hi e.1 e.2.1).indicator hA),
    (condExp_condExp_of_le (𝓕.mono h1) (𝓕.le e.2.1)).symm.trans
      (condExp_congr_ae (m := 𝓕 t) h4)] with ω h5 h6 h7 h8
  exact ⟨h5, by rw [← integral_indicator hA, ← integral_indicator hA, ← h6, ← h7, h8]⟩

omit [StandardBorelSpace Ω] [Countable ι] in
include hS h0 in
/-- **Pasting.** If the price is a martingale under `P`, and after `t` a martingale under laws `κ ω`
that are carried by the atom of `ω`, then it is a martingale under the mixture. Because the price is
nonnegative, the mixture keeps it integrable. -/
theorem IsMartingaleAfter.bind {P : Measure Ω} {κ : Ω → Measure Ω}
    (h : IsMartingaleAfter S 𝓕 0 P) (hκ : Measurable[𝓕 t] κ)
    (h1 : ∀ᵐ ω ∂P, ∀ A, MeasurableSet[𝓕 t] A → ω ∈ A → κ ω A = 1)
    (h2 : ∀ᵐ ω ∂P, IsMartingaleAfter S 𝓕 t (κ ω)) : IsMartingaleAfter S 𝓕 0 (P.bind κ) := by
  have hm (i : ι) (r : ℝ≥0) : Measurable[𝓕 r] fun ω ↦ ENNReal.ofReal (S i r ω) :=
    (hS i r).measurable.ennreal_ofReal
  have hm' (i : ι) (r : ℝ≥0) : Measurable fun ω ↦ ENNReal.ofReal (S i r ω) :=
    (hm i r).mono (𝓕.le r) le_rfl
  -- up to `t` the mixture is `P`
  have hpast (i : ι) {r : ℝ≥0} (hr : r ≤ t) {A : Set Ω} (hA : MeasurableSet[𝓕 t] A) :
      ∫⁻ ω in A, ENNReal.ofReal (S i r ω) ∂P.bind κ = ∫⁻ ω in A, ENNReal.ofReal (S i r ω) ∂P :=
    setLIntegral_eq_of_forall_subset (𝓕.le t) hA
      (fun B hB _ ↦ bind_apply_of_measurableSet (𝓕.le t) hκ h1 hB)
      ((hm i r).mono (𝓕.mono hr) le_rfl)
  -- after `t` the equation holds under each `κ ω`
  have hafter (i : ι) {r s : ℝ≥0} (hr : t ≤ r) (hrs : r ≤ s) {A : Set Ω}
      (hA : MeasurableSet[𝓕 r] A) : ∫⁻ ω in A, ENNReal.ofReal (S i s ω) ∂P.bind κ =
        ∫⁻ ω in A, ENNReal.ofReal (S i r ω) ∂P.bind κ := by
    have hA' := 𝓕.le _ _ hA
    have hκ' := (hκ.mono (𝓕.le t) le_rfl).aemeasurable (μ := P)
    rw [← lintegral_indicator hA', ← lintegral_indicator hA',
      Measure.lintegral_bind hκ' ((hm' i s).indicator hA').aemeasurable,
      Measure.lintegral_bind hκ' ((hm' i r).indicator hA').aemeasurable]
    refine lintegral_congr_ae (h2.mono fun ω hω ↦ ?_)
    simp only [lintegral_indicator hA']
    exact hω.setLIntegral_eq h0 i hr hrs hA
  have hall (i : ι) {r s : ℝ≥0} (hrs : r ≤ s) {A : Set Ω} (hA : MeasurableSet[𝓕 r] A) :
      ∫⁻ ω in A, ENNReal.ofReal (S i s ω) ∂P.bind κ =
        ∫⁻ ω in A, ENNReal.ofReal (S i r ω) ∂P.bind κ := by
    rcases le_total t r with htr | hrt
    · exact hafter i htr hrs hA
    have hAt := 𝓕.mono hrt _ hA
    rcases le_total s t with hst | hts
    · rw [hpast i hst hAt, hpast i hrt hAt, h.setLIntegral_eq h0 i zero_le hrs hA]
    · rw [hafter i le_rfl hts hAt, hpast i le_rfl hAt, hpast i hrt hAt,
        h.setLIntegral_eq h0 i zero_le hrt hA]
  have hi (i : ι) (r : ℝ≥0) : Integrable (S i r) (P.bind κ) := by
    refine ⟨((hS i r).mono (𝓕.le r)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall (h0 i r))).2 ?_⟩
    have h3 := (hall i (zero_le (a := r)) (@MeasurableSet.univ _ (𝓕 0))).trans
      (hpast i zero_le (@MeasurableSet.univ _ (𝓕 t)))
    rw [setLIntegral_univ, setLIntegral_univ] at h3
    rw [h3]
    exact (hasFiniteIntegral_iff_ofReal (.of_forall (h0 i 0))).1 (h.integrable i zero_le).2
  refine ⟨fun i r _ ↦ hi i r, fun i r s _ hrs A hA ↦ ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (h0 i s)) (hi i s).1.restrict,
    integral_eq_lintegral_of_nonneg_ae (.of_forall (h0 i r)) (hi i r).1.restrict,
    hall i hrs hA]

/-- **All martingale laws of nonnegative prices.** The laws in `𝒫` are the probability laws under
which each `S i` is a martingale for `𝓕` (a true one, not a local one). A law in `𝒫(t, ω)` gives
probability one to each event of `𝓕 t` that contains `ω`, and after `t` the prices are martingales
under it. The prices are countably many adapted processes with nonnegative values and
right-continuous paths, for every outcome. Their initial values are not fixed. The space is standard
Borel and each `𝓕 t` is countably generated. -/
def ConditionalLaws.ofMartingale : ConditionalLaws 𝓕 where
  laws := {P | IsProbabilityMeasure P ∧ ∀ i, Martingale (S i) 𝓕 P}
  condLaws t ω := {Q | (∀ A, MeasurableSet[𝓕 t] A → ω ∈ A → Q A = 1) ∧ IsMartingaleAfter S 𝓕 t Q}
  isProbabilityMeasure := And.left
  apply_eq_one hQ hA hω := hQ.1 _ hA hω
  condLaws_congr {t ω ω'} h := by
    ext Q
    exact and_congr_left fun _ ↦ forall₂_congr fun A hA ↦ by
      rw [mem_iff_of_mem_measurableAtom (m := 𝓕 t) h hA]
  isMeasurableAnalytic t :=
    isMeasurableAnalytic_of_probabilityMeasure (fun p hp ↦ ⟨hp.1 univ .univ (mem_univ _)⟩)
      (((isMeasurableAnalytic_setOf_forall_apply_eq_one (𝓕.le t) (h𝓕 t)).preimage
        (f := fun p : Ω × ProbabilityMeasure Ω ↦ (p.1, (p.2 : Measure Ω)))
        (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))).inter
      ((measurableSet_isMartingaleAfter hS hc h𝓕 t).preimage measurable_snd).isMeasurableAnalytic)
  condExpKernel_mem t P _ := by
    rintro ⟨_, hP⟩
    filter_upwards [ae_condExpKernel_mem_measurableAtom (𝓕.le t) (h𝓕 t) P,
      ((isMartingaleAfter_zero_iff hS).2 hP).ae_condExpKernel hS hc h𝓕 t] with ω h1 h2
    exact ⟨(forall_apply_eq_one_iff (𝓕.le t) (h𝓕 t)).2 h1, h2⟩
  bind_mem t P κ := by
    rintro ⟨_, hP⟩ hκ h
    have h1 := h.mono fun ω hω ↦ hω.1
    have hR : IsProbabilityMeasure (P.bind κ) :=
      ⟨by rw [bind_apply_of_measurableSet (𝓕.le t) hκ h1 .univ, measure_univ]⟩
    exact ⟨hR, (isMartingaleAfter_zero_iff hS).1
      (((isMartingaleAfter_zero_iff hS).2 hP).bind hS h0 hκ h1 (h.mono fun ω hω ↦ hω.2))⟩

end Family

/-! ### Martingales and supermartingales at stopping times -/

/-- **A right-continuous martingale is a strong supermartingale** for the stopping times of `𝓕₊`,
although `𝓕` need not be right-continuous. This is optional sampling. -/
theorem _root_.MeasureTheory.Martingale.isStrongSupermartingale {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X 𝓕 P)
    (hc : ∀ ω, IsRightContinuous (X · ω)) (T : ℝ≥0) : IsStrongSupermartingale 𝓕₊ T X P := by
  have hX' : Martingale X 𝓕₊ P :=
    (isMartingaleAfter_zero_iff (S := fun _ : Unit ↦ X) fun _ r ↦
      (hX.stronglyAdapted r).mono (Filtration.le_rightCont 𝓕 r)).1
      (((isMartingaleAfter_zero_iff fun _ ↦ hX.stronglyAdapted).2 fun _ ↦ hX).rightCont
        (fun _ ↦ hX.stronglyAdapted) fun _ ↦ hc) ()
  intro τ hτ
  have hτT (ω : Ω) : (τ ω : WithTop ℝ≥0) ≤ T := WithTop.coe_le_coe.2 (hτ.2 ω).2
  refine ⟨integrable_condExp.congr (hX'.stoppedValue_ae_eq_condExp_of_le_const' hc hτ.1 hτT).symm,
    fun σ hσ hστ ↦ ?_⟩
  refine (hX'.stoppedValue_min_ae_eq_condExp' hc hτ.1 hσ.1 hτT).symm.le.trans
    (.of_forall fun ω ↦ le_of_eq ?_)
  simp only [stoppedValue]
  rw [min_eq_right (WithTop.coe_le_coe.2 (hστ ω)), WithTop.untopA_eq_untop WithTop.coe_ne_top,
    WithTop.untop_coe]

end MathFinLib
