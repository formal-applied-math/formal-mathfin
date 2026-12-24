/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.ElementaryIntegral
public import BrownianMotion.StochasticIntegral.UniformIntegrable
public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent

/-!
# The Doléans measure of a submartingale

Let `N` be a nonnegative submartingale and `T` a horizon. A *Doléans measure* of `N` is a finite
measure `ν` on the predictable σ-algebra with `∫ V dν = E[∫₀ᵀ V dN]` for each simple process `V`. It
exists if and only if the mean of `N` is right-continuous on `[0, T)`. No condition is put on the
filtration, and no Doob-Meyer decomposition is used.

The measure is built as the extension of a content. The sets whose indicator is a simple process
form a ring that generates the predictable σ-algebra, and `E[∫₀ᵀ 1_S dN]` is additive on it. The
extension theorem asks that the content of `S_n` tends to `0` when the sets decrease to `∅`.

* If `V` has values in `[0, 1]`, then `E[∫₀ᵀ V dN]` is at most the mean of `N_T` on the event that
  `V` is not `0` throughout `[0, T]`.
* Each `S_n` contains a set of nearly the same content whose sections have their closure in the
  sections of `S_n`. Here the right-continuity of the mean is used.
* So by compactness, for each `ω`, the sections up to `T` are eventually empty, and dominated
  convergence gives the claim.

Applied to `N = √(1 + M²)` for a martingale `M`, this is a control measure of `M`
(`isControlMeasure_of_martingale`). Applied to `M²` for a square integrable `M`, it is the measure
of the Itô isometry. `IsCadlagIncreasing.doleans` is the Doléans measure of an increasing process.

## Main results

* `integral_simpleInt_nonneg`: the elementary integral of a nonnegative simple process against a
  submartingale has a nonnegative mean.
* `isRightContinuous_integral`: the mean of a nonnegative submartingale with right-continuous paths
  is right-continuous.
* `integral_predictable_band_eq`: a measure known on the sets `(a, b] × F` is known on the products
  of `(a, b]` with a bounded weight known at `a`.
* `exists_doleans_measure_iff`, `exists_doleans_measure`: the Doléans measure.
* `integral_sq_simpleInt`: `E[(∫₀ᵀ V dM)²] = E[∫₀ᵀ V² dM²]` for a square integrable martingale.
* `exists_isometry_measure`: a measure `ν` with `E[(∫₀ᵀ V dM)²] = ∫ V² dν`.

## References

* [C. Doléans, *Existence du processus croissant naturel associé à un potentiel de la classe
  (D)*][Doleans1968]
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005]

## Tags

Doléans measure, submartingale, predictable σ-algebra, additive content, elementary integral, Itô
isometry, MSC 60G44, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X M N : ℝ≥0 → Ω → ℝ}

/-! ### Elementary integrals against a submartingale -/

/-- The elementary integral at a fixed time is integrable if the integrator is. -/
theorem integrable_simpleInt (hX : ∀ t, Integrable (X t) P) (V : SimpleProcess ℝ 𝓕) (t : ℝ≥0) :
    Integrable (simpleInt V X t) P :=
  memLp_one_iff_integrable.1 (memLp_simpleInt (fun t ↦ memLp_one_iff_integrable.2 (hX t)) V t)

/-- A nonnegative bounded weight known at `i` times a later increment of a submartingale has
nonnegative mean. -/
theorem integral_mul_increment_nonneg {ι : Type*} [Preorder ι] {𝓖 : Filtration ι mΩ}
    [IsFiniteMeasure P] {f : ι → Ω → ℝ} (hf : Submartingale f 𝓖 P) {i j : ι} (hij : i ≤ j)
    {W : Ω → ℝ} (hW : StronglyMeasurable[𝓖 i] W) (hW0 : ∀ ω, 0 ≤ W ω) {C : ℝ}
    (hC : ∀ ω, W ω ≤ C) : 0 ≤ ∫ ω, W ω * (f j ω - f i ω) ∂P := by
  have hΔ : Integrable (f j - f i) P := (hf.integrable j).sub (hf.integrable i)
  have hint : Integrable (W * (f j - f i)) P :=
    hΔ.bdd_mul (hW.mono (𝓖.le i)).aestronglyMeasurable
      (.of_forall fun ω ↦ (Real.norm_of_nonneg (hW0 ω)).trans_le (hC ω))
  change 0 ≤ ∫ ω, (W * (f j - f i)) ω ∂P
  rw [← integral_condExp (𝓖.le i)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hW hint hΔ,
    hf.condExp_sub_nonneg hij] with ω h1 h2
  rw [h1]
  exact mul_nonneg (hW0 ω) h2

/-- The elementary integral of a nonnegative simple process against a submartingale has nonnegative
mean. -/
theorem integral_simpleInt_nonneg [IsFiniteMeasure P] (hN : Submartingale N 𝓕 P)
    (V : SimpleProcess ℝ 𝓕) (hV : ∀ t ω, 0 ≤ V t ω) (T : ℝ≥0) :
    0 ≤ ∫ ω, simpleInt V N T ω ∂P := by
  obtain ⟨t, n, h⟩ := exists_isGrid (endpoints V) T
  obtain ⟨C, hC⟩ := V.coe_bounded
  have hm (k : ℕ) := h.stronglyMeasurable (V := V) subset_rfl k
  rw [← h.eq_of_le n le_rfl]
  simp only [h.simpleInt_eq (V := V) subset_rfl]
  have hi (k : ℕ) : Integrable
      (fun ω ↦ V (t (k + 1)) ω * (N (t (k + 1)) ω - N (t k) ω)) P :=
    ((hN.integrable _).sub (hN.integrable _)).bdd_mul
      ((hm k).mono (𝓕.le _)).aestronglyMeasurable (.of_forall (hC _))
  rw [integral_finsetSum _ fun k _ ↦ hi k]
  exact Finset.sum_nonneg fun k _ ↦ integral_mul_increment_nonneg hN (h.mono k.le_succ) (hm k)
    (hV _) fun ω ↦ (le_abs_self _).trans (hC _ ω)

/-- For a nonnegative submartingale `N` and a simple process with values in `[0, 1]`, the mean of
the elementary integral up to `T` is at most the mean of `N_T` on the event that the simple process
does not vanish on `[0, T]`. The event is given by a measurable subset. -/
theorem exists_integral_simpleInt_le_setIntegral [IsFiniteMeasure P] (hN : Submartingale N 𝓕 P)
    (hN0 : ∀ t ω, 0 ≤ N t ω) (V : SimpleProcess ℝ 𝓕) (hV0 : ∀ t ω, 0 ≤ V t ω)
    (hV1 : ∀ t ω, V t ω ≤ 1) (T : ℝ≥0) :
    ∃ A, MeasurableSet A ∧ (∀ ω ∈ A, ∃ t ≤ T, V t ω ≠ 0) ∧
      ∫ ω, simpleInt V N T ω ∂P ≤ ∫ ω in A, N T ω ∂P := by
  obtain ⟨t, n, h⟩ := exists_isGrid (endpoints V) T
  have hm (k : ℕ) := h.stronglyMeasurable (V := V) subset_rfl k
  set B : ℕ → Set Ω := fun k ↦ {ω | V (t (k + 1)) ω ≠ 0} with hB
  have hBm (k : ℕ) : MeasurableSet[𝓕 (t k)] (B k) :=
    (hm k).measurable (measurableSet_singleton 0).compl
  set A : ℕ → Set Ω := fun n ↦ ⋃ k ∈ Finset.range n, B k with hA
  have hAm (n : ℕ) : MeasurableSet[𝓕 (t n)] (A (n + 1)) :=
    Finset.measurableSet_biUnion _ fun k hk ↦
      𝓕.mono (h.mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) _ (hBm k)
  have hAm' (n : ℕ) : MeasurableSet (A n) :=
    Finset.measurableSet_biUnion _ fun k _ ↦ 𝓕.le _ _ (hBm k)
  have key (n : ℕ) : ∫ ω, simpleInt V N (t n) ω ∂P ≤ ∫ ω in A n, N (t n) ω ∂P := by
    induction n with
    | zero =>
      rw [h.simpleInt_eq (V := V) subset_rfl N 0 |> funext]
      simp [hA]
    | succ n ih =>
      have hsub : A n ⊆ A (n + 1) :=
        biUnion_subset_biUnion_left fun k hk ↦
          Finset.mem_coe.2 (Finset.range_mono n.le_succ (Finset.mem_coe.1 hk))
      have hVA (ω : Ω) (hω : ω ∉ A (n + 1)) : V (t (n + 1)) ω = 0 := by
        by_contra hne
        exact hω (mem_biUnion (Finset.mem_coe.2 (Finset.self_mem_range_succ n)) hne)
      set Δ : Ω → ℝ := fun ω ↦ N (t (n + 1)) ω - N (t n) ω with hΔ
      have hΔi : Integrable Δ P := (hN.integrable _).sub (hN.integrable _)
      -- the weight `1_A - V` is nonnegative
      have hW := integral_mul_increment_nonneg hN (h.mono n.le_succ)
        (W := fun ω ↦ (A (n + 1)).indicator (fun _ ↦ (1 : ℝ)) ω - V (t (n + 1)) ω)
        ((stronglyMeasurable_const.indicator (hAm n)).sub (hm n)) (fun ω ↦ by
          by_cases hω : ω ∈ A (n + 1)
          · rw [indicator_of_mem hω]
            exact sub_nonneg.2 (hV1 _ _)
          · rw [indicator_of_notMem hω, hVA ω hω, sub_zero]) (C := 1) (fun ω ↦ by
          have := indicator_le_self' (s := A (n + 1)) (f := fun _ : Ω ↦ (1 : ℝ))
            (fun _ _ ↦ zero_le_one) ω
          linarith [hV0 (t (n + 1)) ω])
      have hVi : Integrable (fun ω ↦ V (t (n + 1)) ω * Δ ω) P :=
        hΔi.bdd_mul ((hm n).mono (𝓕.le _)).aestronglyMeasurable (c := 1)
          (.of_forall fun ω ↦ (Real.norm_of_nonneg (hV0 _ ω)).trans_le (hV1 _ ω))
      have hAi : Integrable ((A (n + 1)).indicator Δ) P := hΔi.indicator (hAm' _)
      have e1 : (fun ω ↦ ((A (n + 1)).indicator (fun _ ↦ (1 : ℝ)) ω - V (t (n + 1)) ω) * Δ ω)
          = fun ω ↦ (A (n + 1)).indicator Δ ω - V (t (n + 1)) ω * Δ ω := by
        funext ω
        by_cases hω : ω ∈ A (n + 1)
        · rw [indicator_of_mem hω, indicator_of_mem hω, sub_mul, one_mul]
        · rw [indicator_of_notMem hω, indicator_of_notMem hω, sub_mul, zero_mul]
      change 0 ≤ ∫ ω, ((A (n + 1)).indicator (fun _ ↦ (1 : ℝ)) ω - V (t (n + 1)) ω) * Δ ω ∂P at hW
      rw [e1, integral_sub hAi hVi, integral_indicator (hAm' _), hΔ,
        integral_sub (hN.integrable _).integrableOn (hN.integrable _).integrableOn] at hW
      have e2 : ∫ ω, simpleInt V N (t (n + 1)) ω ∂P
          = ∫ ω, simpleInt V N (t n) ω ∂P + ∫ ω, V (t (n + 1)) ω * Δ ω ∂P := by
        rw [← integral_add (integrable_simpleInt hN.integrable V _) hVi]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        have := simpleInt_sub_of_forall_endpoints V N (h.mono n.le_succ)
          (fun u hu ↦ h.le_or_le u hu n) ω
        simp only [hΔ]
        linarith
      have h3 : ∫ ω in A n, N (t n) ω ∂P ≤ ∫ ω in A (n + 1), N (t n) ω ∂P :=
        setIntegral_mono_set (hN.integrable _).integrableOn
          (.of_forall fun ω ↦ hN0 _ ω) (.of_forall hsub)
      linarith
  refine ⟨A n, hAm' n, fun ω hω ↦ ?_, ?_⟩
  · obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 hω
    exact ⟨t (k + 1), h.le _, hk⟩
  · have := key n
    rwa [h.eq_of_le n le_rfl] at this

/-- For a finite measure the mean of a nonnegative submartingale with right-continuous paths is
right-continuous. -/
theorem isRightContinuous_integral [IsFiniteMeasure P] (hN : Submartingale N 𝓕 P)
    (hN0 : ∀ t ω, 0 ≤ N t ω) (hc : ∀ ω, IsRightContinuous (N · ω)) :
    IsRightContinuous fun t ↦ ∫ ω, N t ω ∂P := by
  refine fun t ↦ tendsto_of_seq_tendsto fun u hu ↦ ?_
  have hu' := tendsto_nhdsWithin_iff.1 hu
  have hm (s : ℝ≥0) : AEStronglyMeasurable (N s) P := (hN.integrable s).aestronglyMeasurable
  -- the sequence stays below `t + 1`, so the terms are uniformly integrable
  set w : ℕ → ℝ≥0 := fun n ↦ min (u n) (t + 1) with hw
  have hwu : ∀ᶠ n in atTop, w n = u n := by
    filter_upwards [hu'.1.eventually (gt_mem_nhds (lt_add_one t))] with n hn
    exact min_eq_left hn.le
  have hUI : UniformIntegrable (fun n ↦ N (w n)) 1 P := by
    refine uniformIntegrable_of_dominated
      ((hN.integrable (t + 1)).uniformIntegrable_condExp (fun n ↦ 𝓕.le (w n))) (fun n ↦ hm _)
      fun n ↦ ⟨n, ?_⟩
    filter_upwards [hN.2.1 (w n) (t + 1) (min_le_right _ _)] with ω hω
    rw [Real.norm_of_nonneg (hN0 _ _)]
    exact hω.trans (le_abs_self _)
  have hL := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top (fun n ↦ hm _)
    (memLp_one_iff_integrable.2 (hN.integrable t)) hUI.unifIntegrable (.of_forall fun ω ↦
      ((hc ω t).tendsto.comp hu).congr'
        (hwu.mono fun n hn ↦ by simp only [hn, Function.comp_apply]))
  exact (tendsto_integral_of_L1' (N t) (.of_forall fun n ↦ hN.integrable _) hL).congr'
    (hwu.mono fun n hn ↦ by rw [hn]; rfl)

/-! ### The ring of elementary predictable sets -/

section Doleans

/-- `V` is the indicator process of `S`. -/
private def IsIndicatorOf (V : SimpleProcess ℝ 𝓕) (S : Set (ℝ≥0 × Ω)) : Prop :=
  ∀ t ω, V t ω = S.indicator (fun _ ↦ (1 : ℝ)) (t, ω)

/-- The sets whose indicator is a simple process. -/
private def elementarySets (𝓕 : Filtration ℝ≥0 mΩ) : Set (Set (ℝ≥0 × Ω)) :=
  {S | ∃ V : SimpleProcess ℝ 𝓕, IsIndicatorOf V S}

private lemma isIndicatorOf_indicator (S : ElementaryPredictableSet 𝓕) :
    IsIndicatorOf (S.indicator (1 : ℝ)) (S : Set (ℝ≥0 × Ω)) := by
  intro t ω
  rw [ElementaryPredictableSet.coe_indicator]
  rfl

private lemma IsIndicatorOf.nonneg {V : SimpleProcess ℝ 𝓕} {S : Set (ℝ≥0 × Ω)}
    (h : IsIndicatorOf V S) (t : ℝ≥0) (ω : Ω) : 0 ≤ V t ω := by
  rw [h]
  exact indicator_nonneg (fun _ _ ↦ zero_le_one) _

private lemma IsIndicatorOf.le_one {V : SimpleProcess ℝ 𝓕} {S : Set (ℝ≥0 × Ω)}
    (h : IsIndicatorOf V S) (t : ℝ≥0) (ω : Ω) : V t ω ≤ 1 := by
  rw [h]
  exact indicator_le_self' (fun _ _ ↦ zero_le_one) _

private lemma IsIndicatorOf.ne_zero_iff {V : SimpleProcess ℝ 𝓕} {S : Set (ℝ≥0 × Ω)}
    (h : IsIndicatorOf V S) (t : ℝ≥0) (ω : Ω) : V t ω ≠ 0 ↔ (t, ω) ∈ S := by
  rw [h, indicator_apply_ne_zero]
  simp

private lemma isSetRing_elementarySets : IsSetRing (elementarySets 𝓕) where
  empty_mem := ⟨0, fun t ω ↦ by simp⟩
  union_mem := by
    rintro S S' ⟨V, hV⟩ ⟨W, hW⟩
    refine ⟨V + W - SimpleProcess.map₂ (ContinuousLinearMap.mul ℝ ℝ) V W, fun t ω ↦ ?_⟩
    rw [SimpleProcess.coe_sub, SimpleProcess.coe_add, SimpleProcess.coe_map₂]
    simp only [Pi.sub_apply, Pi.add_apply, ContinuousLinearMap.mul_apply', hV t ω, hW t ω]
    by_cases h1 : (t, ω) ∈ S <;> by_cases h2 : (t, ω) ∈ S' <;> simp [h1, h2]
  sdiff_mem := by
    rintro S S' ⟨V, hV⟩ ⟨W, hW⟩
    refine ⟨V - SimpleProcess.map₂ (ContinuousLinearMap.mul ℝ ℝ) V W, fun t ω ↦ ?_⟩
    rw [SimpleProcess.coe_sub, SimpleProcess.coe_map₂]
    simp only [Pi.sub_apply, ContinuousLinearMap.mul_apply', hV t ω, hW t ω]
    by_cases h1 : (t, ω) ∈ S <;> by_cases h2 : (t, ω) ∈ S' <;> simp [h1, h2]

private lemma generateFrom_elementarySets :
    𝓕.predictable = MeasurableSpace.generateFrom (elementarySets 𝓕) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · rw [← ElementaryPredictableSet.generateFrom_eq_predictable]
    refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨S, rfl⟩
    exact ⟨_, isIndicatorOf_indicator S⟩
  · rintro S ⟨V, hV⟩
    have h := V.isStronglyPredictable.measurable (measurableSet_singleton (0 : ℝ)).compl
    have e : S = Function.uncurry ⇑V ⁻¹' {0}ᶜ := by
      ext ⟨t, ω⟩
      exact (hV.ne_zero_iff t ω).symm
    rw [e]
    exact h

/-- The strip `(a, b] × Ω` as an elementary predictable set. -/
private noncomputable def strip (𝓕 : Filtration ℝ≥0 mΩ) (a b : ℝ≥0) : ElementaryPredictableSet 𝓕 :=
  ElementaryPredictableSet.IocProd a b (MeasurableSet.univ (α := Ω))

private lemma coe_strip (a b : ℝ≥0) : (strip 𝓕 a b : Set (ℝ≥0 × Ω)) = Ioc a b ×ˢ univ :=
  ElementaryPredictableSet.coe_IocProd a b _

/-- The elementary integral of the indicator of `(a, b] × F`. -/
private lemma simpleInt_indicator_IocProd {a b : ℝ≥0} (hab : a ≤ b) {F : Set Ω}
    (hF : MeasurableSet[𝓕 a] F) (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    simpleInt ((ElementaryPredictableSet.IocProd a b hF).indicator (1 : ℝ)) X T ω
      = F.indicator (fun ω ↦ X (min b T) ω - X (min a T) ω) ω := by
  rw [simpleInt, ElementaryPredictableSet.integral_indicator_apply]
  simp only [ElementaryPredictableSet.IocProd, ite_eq_left hab, Finset.sum_singleton,
    ContinuousLinearMap.mul_apply', one_mul, stoppedProcess, ← WithTop.coe_min, coe_untopA]

/-! ### The content of a submartingale -/

/-- The mean of the elementary integral of the indicator of `S` up to `T`. -/
private noncomputable def contentFun (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (N : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (S : Set (ℝ≥0 × Ω)) : ℝ≥0∞ :=
  open Classical in
  if h : S ∈ elementarySets 𝓕 then ENNReal.ofReal (∫ ω, simpleInt h.choose N T ω ∂P) else 0

private lemma contentFun_eq {V : SimpleProcess ℝ 𝓕} {S : Set (ℝ≥0 × Ω)} (hV : IsIndicatorOf V S)
    (T : ℝ≥0) : contentFun 𝓕 P N T S = ENNReal.ofReal (∫ ω, simpleInt V N T ω ∂P) := by
  have h : S ∈ elementarySets 𝓕 := ⟨V, hV⟩
  rw [contentFun, dite_eq_left h]
  congr 2
  funext ω
  exact simpleInt_congr N (fun t _ ↦ (h.choose_spec t ω).trans (hV t ω).symm) T

variable [IsFiniteMeasure P] (hN : Submartingale N 𝓕 P) (T : ℝ≥0)

/-- The mean of the elementary integral, as a finitely additive content. -/
private noncomputable def content : AddContent ℝ≥0∞ (elementarySets 𝓕) :=
  isSetRing_elementarySets.addContent_of_union (contentFun 𝓕 P N T) (by
      rw [contentFun_eq (V := 0) (fun t ω ↦ by simp)]
      simp) fun {S S'} hS hS' hd ↦ by
    obtain ⟨V, hV⟩ := hS
    obtain ⟨W, hW⟩ := hS'
    have hVW : IsIndicatorOf (V + W) (S ∪ S') := fun t ω ↦ by
      rw [SimpleProcess.coe_add, Pi.add_apply, Pi.add_apply, hV, hW,
        indicator_union_of_disjoint hd]
    rw [contentFun_eq hVW, contentFun_eq hV, contentFun_eq hW,
      ← ENNReal.ofReal_add (integral_simpleInt_nonneg hN V hV.nonneg T)
        (integral_simpleInt_nonneg hN W hW.nonneg T),
      ← integral_add (integrable_simpleInt hN.integrable V T)
        (integrable_simpleInt hN.integrable W T)]
    simp only [simpleInt, SimpleProcess.integral_add_left, Pi.add_apply]

private lemma content_eq {V : SimpleProcess ℝ 𝓕} {S : Set (ℝ≥0 × Ω)} (hV : IsIndicatorOf V S) :
    content hN T S = ENNReal.ofReal (∫ ω, simpleInt V N T ω ∂P) := contentFun_eq hV T

variable (hN0 : ∀ t ω, 0 ≤ N t ω)
  (hc : ∀ t < T, ContinuousWithinAt (fun s ↦ ∫ ω, N s ω ∂P) (Ioi t) t)

include hc in
/-- Thin strips have small content. -/
private lemma exists_content_strip_le (e : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ content hN T (strip 𝓕 e (e + δ)) ≤ ε := by
  have e1 (δ : ℝ≥0) : content hN T (strip 𝓕 e (e + δ))
      = ENNReal.ofReal (∫ ω, N (min (e + δ) T) ω ∂P - ∫ ω, N (min e T) ω ∂P) := by
    rw [content_eq hN T (isIndicatorOf_indicator _),
      ← integral_sub (hN.integrable _) (hN.integrable _)]
    congr 2
    funext ω
    rw [strip, simpleInt_indicator_IocProd le_self_add, indicator_univ]
  rcases le_or_gt T e with hT | hT
  · refine ⟨1, one_pos, ?_⟩
    rw [e1, min_eq_right hT, min_eq_right (hT.trans le_self_add), sub_self, ENNReal.ofReal_zero]
    exact zero_le
  have h1 : ∀ᶠ s in 𝓝[>] e, ENNReal.ofReal (∫ ω, N s ω ∂P - ∫ ω, N e ω ∂P) < ε := by
    have h2 := ENNReal.tendsto_ofReal ((hc e hT).tendsto.sub_const (∫ ω, N e ω ∂P))
    rw [sub_self, ENNReal.ofReal_zero] at h2
    exact h2.eventually (gt_mem_nhds hε)
  obtain ⟨s, hs, hes, hsT⟩ := (h1.and (Ioc_mem_nhdsGT hT)).exists
  refine ⟨s - e, tsub_pos_of_lt hes, ?_⟩
  rw [e1, add_tsub_cancel_of_le hes.le, min_eq_left hsT, min_eq_left hT.le]
  exact hs.le

include hc in
/-- Each elementary set contains one of nearly the same content, the sections of which have their
closure in the sections of the first. -/
private lemma exists_inner_elementarySet {S : Set (ℝ≥0 × Ω)} (hS : S ∈ elementarySets 𝓕) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ B ∈ elementarySets 𝓕, content hN T (S \ B) ≤ ε ∧
      ∀ ω, closure {t | (t, ω) ∈ B} ⊆ {t | (t, ω) ∈ S} := by
  classical
  obtain ⟨V, hV⟩ := hS
  set E : Finset ℝ≥0 := insert 0 (endpoints V) with hE
  have hcard : E.card ≠ 0 := Finset.card_ne_zero.2 ⟨0, Finset.mem_insert_self _ _⟩
  have hε' : 0 < ε / E.card := ENNReal.div_pos hε.ne' (ENNReal.natCast_ne_top _)
  choose δ hδ0 hδ using fun e ↦ exists_content_strip_le hN T hc e hε'
  set U : Set (ℝ≥0 × Ω) := ⋃ e ∈ E, (strip 𝓕 e (e + δ e) : Set (ℝ≥0 × Ω)) with hU
  have hstrip (e : ℝ≥0) : (strip 𝓕 e (e + δ e) : Set (ℝ≥0 × Ω)) ∈ elementarySets 𝓕 :=
    ⟨_, isIndicatorOf_indicator _⟩
  have hR := isSetRing_elementarySets (𝓕 := 𝓕)
  have hUm : U ∈ elementarySets 𝓕 := hR.biUnion_mem _ fun e _ ↦ hstrip e
  have hSm : S ∈ elementarySets 𝓕 := ⟨V, hV⟩
  have hBm : S \ U ∈ elementarySets 𝓕 := hR.sdiff_mem hSm hUm
  refine ⟨S \ U, hBm, ?_, fun ω t ht ↦ ?_⟩
  · calc content hN T (S \ (S \ U)) ≤ content hN T U :=
          addContent_mono hR.isSetSemiring (hR.sdiff_mem hSm hBm) hUm fun z hz ↦ by
            by_contra h
            exact hz.2 ⟨hz.1, h⟩
      _ ≤ ∑ e ∈ E, content hN T (strip 𝓕 e (e + δ e)) := addContent_biUnion_le hR fun e _ ↦ hstrip e
      _ ≤ ∑ _e ∈ E, ε / E.card := Finset.sum_le_sum fun e _ ↦ hδ e
      _ = ε := by
          rw [Finset.sum_const, nsmul_eq_mul,
            ENNReal.mul_div_cancel (by exact_mod_cast hcard) (ENNReal.natCast_ne_top _)]
  · -- near `t` the points of `S \ U` have the value of `V` at `t`
    have hnear : ∀ᶠ s in 𝓝 t, (s, ω) ∈ S \ U → V s ω = V t ω := by
      have h1 : ∀ᶠ s in 𝓝 t, ∀ e ∈ E, (e < t → e < s) ∧ (t < e → s < e) := by
        refine (Finset.eventually_all E).2 fun e _ ↦ ?_
        refine Filter.Eventually.and ?_ ?_
        · by_cases h : e < t
          · exact (lt_mem_nhds h).mono fun _ hs _ ↦ hs
          · exact .of_forall fun _ h' ↦ absurd h' h
        · by_cases h : t < e
          · exact (gt_mem_nhds h).mono fun _ hs _ ↦ hs
          · exact .of_forall fun _ h' ↦ absurd h' h
      have h2 : ∀ᶠ s in 𝓝 t, s < t + δ t := gt_mem_nhds (lt_add_of_pos_right t (hδ0 t))
      filter_upwards [h1, h2] with s hs hs2 hsB
      have hsub (u : ℝ≥0) (hu : u ∈ endpoints V) : u ∈ E := Finset.mem_insert_of_mem hu
      rcases lt_trichotomy s t with hst | rfl | hts
      · refine simple_eq_of_forall_endpoints V ?_ hst.le (fun u hu ↦ ?_) ω
        · exact (hs 0 (Finset.mem_insert_self _ _)).1 (zero_le.trans_lt hst)
        · rcases lt_or_ge u t with h | h
          · exact .inl ((hs u (hsub u hu)).1 h)
          · exact .inr h
      · rfl
      · have htE : t ∉ E := fun htE ↦ hsB.2 (mem_biUnion (Finset.mem_coe.2 htE) (by
          rw [coe_strip]
          exact ⟨⟨hts, hs2.le⟩, mem_univ _⟩))
        have ht0 : 0 < t := pos_iff_ne_zero.2 fun h ↦ htE (h ▸ Finset.mem_insert_self _ _)
        refine (simple_eq_of_forall_endpoints V ht0 hts.le (fun u hu ↦ ?_) ω).symm
        rcases lt_trichotomy u t with h | rfl | h
        · exact .inl h
        · exact absurd (hsub _ hu) htE
        · exact .inr ((hs u (hsub u hu)).2 h).le
    obtain ⟨s, hs, hsB⟩ := (hnear.and_frequently (mem_closure_iff_frequently.1 ht)).exists
    rw [mem_ofPred_eq, ← hV.ne_zero_iff, ← hs hsB, hV.ne_zero_iff]
    exact hsB.1

include hN0 hc in
/-- **The content is continuous at the empty set.** Each set is replaced by a slightly smaller one
with closed sections, so for each `ω` the sections up to `T` are eventually empty by compactness;
and the content of a set is at most the mean of `N_T` where its section up to `T` is nonempty. -/
private lemma tendsto_content_zero {S : ℕ → Set (ℝ≥0 × Ω)} (hS : ∀ n, S n ∈ elementarySets 𝓕)
    (hanti : Antitone S) (hempty : ⋂ n, S n = ∅) :
    Tendsto (fun n ↦ content hN T (S n)) atTop (𝓝 0) := by
  classical
  have hR := isSetRing_elementarySets (𝓕 := 𝓕)
  refine ENNReal.tendsto_atTop_zero.2 fun ε hε ↦ ?_
  obtain ⟨ε', hε'0, hε'⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.half_pos hε.ne').ne' ℕ
  choose B hBm hBε hBc using fun n ↦ exists_inner_elementarySet hN T hc (hS n) (hε'0 n)
  set D : ℕ → Set (ℝ≥0 × Ω) := fun n ↦ ⋂ i ∈ Finset.range (n + 1), B i with hD
  have hDm (n : ℕ) : D n ∈ elementarySets 𝓕 :=
    hR.biInter_mem _ Finset.nonempty_range_add_one fun i _ ↦ hBm i
  have hDanti : Antitone D := fun m n hmn ↦ biInter_subset_biInter_left fun i hi ↦
    Finset.mem_coe.2 (Finset.range_mono (Nat.succ_le_succ hmn) (Finset.mem_coe.1 hi))
  have hDB (n : ℕ) : D n ⊆ B n :=
    biInter_subset_of_mem (Finset.mem_coe.2 (Finset.self_mem_range_succ n))
  have hSD (n : ℕ) : content hN T (S n) ≤ content hN T (D n) + ε / 2 := by
    have h1 : content hN T (S n \ D n) ≤ ε / 2 := by
      calc content hN T (S n \ D n)
          ≤ content hN T (⋃ i ∈ Finset.range (n + 1), S i \ B i) := by
            refine addContent_mono hR.isSetSemiring (hR.sdiff_mem (hS n) (hDm n))
              (hR.biUnion_mem _ fun i _ ↦ hR.sdiff_mem (hS i) (hBm i)) fun z hz ↦ ?_
            have h2 := hz.2
            simp only [hD, mem_iInter, not_forall] at h2
            obtain ⟨i, hi, hzi⟩ := h2
            exact mem_biUnion (Finset.mem_coe.2 hi)
              ⟨hanti (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hz.1, hzi⟩
        _ ≤ ∑ i ∈ Finset.range (n + 1), content hN T (S i \ B i) :=
            addContent_biUnion_le hR fun i _ ↦ hR.sdiff_mem (hS i) (hBm i)
        _ ≤ ∑ i ∈ Finset.range (n + 1), ε' i := Finset.sum_le_sum fun i _ ↦ hBε i
        _ ≤ ε / 2 := (sum_le_tsum _).trans hε'.le
    calc content hN T (S n) ≤ content hN T (D n ∪ S n \ D n) :=
          addContent_mono hR.isSetSemiring (hS n)
            (hR.union_mem (hDm n) (hR.sdiff_mem (hS n) (hDm n))) fun z hz ↦ by
              by_cases h : z ∈ D n
              · exact .inl h
              · exact .inr ⟨hz, h⟩
      _ ≤ content hN T (D n) + content hN T (S n \ D n) :=
          addContent_union_le hR (hDm n) (hR.sdiff_mem (hS n) (hDm n))
      _ ≤ content hN T (D n) + ε / 2 := by gcongr
  -- for each `ω` the sections of `D n` up to `T` are eventually empty
  have hev (ω : Ω) : ∃ n, ∀ t ≤ T, (t, ω) ∉ D n := by
    by_contra! hne
    set K : ℕ → Set ℝ≥0 := fun n ↦ closure {t | (t, ω) ∈ D n} ∩ Icc 0 T with hK
    have hKne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
      (fun n ↦ inter_subset_inter_left _ (closure_mono fun t ht ↦ hDanti n.le_succ ht))
      (fun n ↦ by
        obtain ⟨t, htT, ht⟩ := hne n
        exact ⟨t, subset_closure ht, zero_le, htT⟩)
      (isCompact_Icc.inter_left isClosed_closure) fun n ↦ isClosed_closure.inter isClosed_Icc
    obtain ⟨t, ht⟩ := hKne
    have h1 : (t, ω) ∈ ⋂ n, S n := mem_iInter.2 fun n ↦
      hBc n ω (closure_mono
        (show {t | (t, ω) ∈ D n} ⊆ {t | (t, ω) ∈ B n} from fun s hs ↦ hDB n hs)
        (mem_iInter.1 ht n).1)
    rw [hempty] at h1
    exact h1
  choose V hV using hDm
  choose A hAm hAV hAle using fun n ↦ exists_integral_simpleInt_le_setIntegral hN hN0 (V n)
    (hV n).nonneg (hV n).le_one T
  have hlim : Tendsto (fun n ↦ ∫ ω in A n, N T ω ∂P) atTop (𝓝 0) := by
    simp only [← integral_indicator (hAm _)]
    rw [← integral_zero Ω ℝ (μ := P)]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖N T ω‖)
      (fun n ↦ ((hN.integrable T).indicator (hAm n)).aestronglyMeasurable) (hN.integrable T).norm
      (fun n ↦ .of_forall fun ω ↦ norm_indicator_le_norm_self _ _) (.of_forall fun ω ↦ ?_)
    obtain ⟨m, hm⟩ := hev ω
    refine tendsto_atTop_of_eventually_const (i₀ := m) fun n hn ↦ indicator_of_notMem ?_ _
    intro hω
    obtain ⟨t, htT, ht⟩ := hAV n ω hω
    exact hm t htT (hDanti hn (((hV n).ne_zero_iff t ω).1 ht))
  have hDlim : Tendsto (fun n ↦ content hN T (D n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal hlim) (fun _ ↦ zero_le) fun n ↦ ?_
    change content hN T (D n) ≤ _
    rw [content_eq hN T (hV n)]
    exact ENNReal.ofReal_le_ofReal (hAle n)
  obtain ⟨n₀, hn₀⟩ := ENNReal.tendsto_atTop_zero.1 hDlim (ε / 2) (ENNReal.half_pos hε.ne')
  exact ⟨n₀, fun n hn ↦ (hSD n).trans
    ((add_le_add_left (hn₀ n hn) _).trans_eq (ENNReal.add_halves ε))⟩

include hN hN0 hc in
/-- The content extends to a measure on the predictable sets. -/
private lemma exists_measure_elementarySets :
    ∃ ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable, @IsFiniteMeasure _ 𝓕.predictable ν ∧
      ∀ (V : SimpleProcess ℝ 𝓕) (S : Set (ℝ≥0 × Ω)), IsIndicatorOf V S →
        ν S = ENNReal.ofReal (∫ ω, simpleInt V N T ω ∂P) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  have hR := isSetRing_elementarySets (𝓕 := 𝓕)
  have hσ : (content hN T).IsSigmaSubadditive :=
    isSigmaSubadditive_of_addContent_iUnion_eq_tsum hR fun f hf hU hd ↦
      addContent_iUnion_eq_sum_of_tendsto_zero hR (content hN T) (fun S hS ↦ by
        obtain ⟨V, hV⟩ := hS
        rw [content_eq hN T hV]
        exact ENNReal.ofReal_ne_top)
      (fun S hS ha he ↦ tendsto_content_zero hN T hN0 hc hS ha he) hf hU hd
  set ν := (content hN T).measure hR.isSetSemiring generateFrom_elementarySets.le hσ with hν
  have hνS (V : SimpleProcess ℝ 𝓕) (S : Set (ℝ≥0 × Ω)) (hV : IsIndicatorOf V S) :
      ν S = ENNReal.ofReal (∫ ω, simpleInt V N T ω ∂P) := by
    rw [hν, AddContent.measure_eq _ hR.isSetSemiring generateFrom_elementarySets hσ ⟨V, hV⟩,
      content_eq hN T hV]
  refine ⟨ν, ⟨?_⟩, hνS⟩
  -- the bands `[0, n] × Ω` have mass at most `E[N_T]`
  set S : ℕ → Set (ℝ≥0 × Ω) := fun n ↦ Iic (n : ℝ≥0) ×ˢ univ with hS
  have hmono : Monotone S := fun m n hmn ↦
    prod_mono (Iic_subset_Iic.2 (Nat.cast_le.2 hmn)) subset_rfl
  have hU : ⋃ n, S n = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge z.1
    exact mem_iUnion.2 ⟨n, hn, mem_univ _⟩
  rw [← hU, hmono.measure_iUnion]
  refine (iSup_le fun n ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := ∫ ω, N T ω ∂P))
  have hV : IsIndicatorOf ((ElementaryPredictableSet.singletonBotProd (𝓕 := 𝓕)
      MeasurableSet.univ).indicator (1 : ℝ) + (strip 𝓕 0 n).indicator (1 : ℝ)) (S n) := by
    intro t ω
    rw [SimpleProcess.coe_add, Pi.add_apply, Pi.add_apply, isIndicatorOf_indicator,
      isIndicatorOf_indicator, ElementaryPredictableSet.coe_singletonBotProd, coe_strip]
    rcases (zero_le (a := t)).eq_or_lt with h | h
    · simp [hS, ← h]
    · by_cases h1 : t ≤ n <;> simp [hS, h, h.ne', h1]
  rw [hνS _ _ hV]
  obtain ⟨A, hAm, -, hA⟩ :=
    exists_integral_simpleInt_le_setIntegral hN hN0 _ hV.nonneg hV.le_one T
  exact ENNReal.ofReal_le_ofReal (hA.trans
    (setIntegral_le_integral (hN.integrable T) (.of_forall fun ω ↦ hN0 T ω)))

/-! ### The Doléans measure -/

omit [IsFiniteMeasure P] in
/-- A finite measure on the predictable sets that has the mean of `1_F Δ` as its value on each
`(a, b] × F` integrates each bounded weight known at `a` like `Δ` does. -/
theorem integral_predictable_band_eq {ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable}
    (hν : @IsFiniteMeasure _ 𝓕.predictable ν) {Δ : Ω → ℝ} (hΔ : Integrable Δ P) {a b : ℝ≥0}
    (h : ∀ F, MeasurableSet[𝓕 a] F → (ν (Ioc a b ×ˢ F)).toReal = ∫ ω in F, Δ ω ∂P)
    {W : Ω → ℝ} (hW : StronglyMeasurable[𝓕 a] W) {C : ℝ} (hC : ∀ ω, ‖W ω‖ ≤ C) :
    ∫ z, (Ioc a b).indicator (fun _ ↦ W z.2) z.1 ∂ν = ∫ ω, W ω * Δ ω ∂P := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  have hband {Z : Ω → ℝ} (hZ : StronglyMeasurable[𝓕 a] Z) {D : ℝ} (hD : ∀ ω, ‖Z ω‖ ≤ D) :
      Integrable (fun z : ℝ≥0 × Ω ↦ (Ioc a b).indicator (fun _ ↦ Z z.2) z.1) ν :=
    .of_bound (stronglyMeasurable_predictable_band a b hZ).aestronglyMeasurable D
      (.of_forall fun z ↦ (norm_indicator_le_norm_self (fun _ ↦ Z z.2) z.1).trans (hD z.2))
  have hmul {Z : Ω → ℝ} (hZ : StronglyMeasurable[𝓕 a] Z) {D : ℝ} (hD : ∀ ω, ‖Z ω‖ ≤ D) :
      Integrable (fun ω ↦ Z ω * Δ ω) P :=
    hΔ.bdd_mul (hZ.mono (𝓕.le a)).aestronglyMeasurable (.of_forall hD)
  -- simple functions
  have hsimple (f : @SimpleFunc Ω (𝓕 a) ℝ) :
      ∫ z, (Ioc a b).indicator (fun _ ↦ f z.2) z.1 ∂ν = ∫ ω, f ω * Δ ω ∂P := by
    refine @SimpleFunc.induction _ _ (𝓕 a) _ (fun f ↦
      ∫ z, (Ioc a b).indicator (fun _ ↦ f z.2) z.1 ∂ν = ∫ ω, f ω * Δ ω ∂P)
      (fun c F hF ↦ ?_) (fun f g _ hf hg ↦ ?_) f
    · have e1 : (fun z : ℝ≥0 × Ω ↦ (Ioc a b).indicator
          (fun _ ↦ (@SimpleFunc.piecewise _ _ (𝓕 a) F hF (@SimpleFunc.const _ _ (𝓕 a) c)
            (@SimpleFunc.const _ _ (𝓕 a) 0)) z.2) z.1) = (Ioc a b ×ˢ F).indicator fun _ ↦ c := by
        funext z
        by_cases h1 : z.1 ∈ Ioc a b <;> by_cases h2 : z.2 ∈ F <;>
          simp [-mem_Ioc, h1, h2, indicator, mem_prod]
      have e2 : (fun ω ↦ (@SimpleFunc.piecewise _ _ (𝓕 a) F hF (@SimpleFunc.const _ _ (𝓕 a) c)
          (@SimpleFunc.const _ _ (𝓕 a) 0)) ω * Δ ω) = F.indicator fun ω ↦ c * Δ ω := by
        funext ω
        by_cases h2 : ω ∈ F <;> simp [h2]
      rw [e1, e2, integral_indicator_const c (measurableSet_predictable_Ioc_prod a b hF),
        integral_indicator (𝓕.le a _ hF), integral_const_mul, measureReal_def, h F hF, smul_eq_mul,
        mul_comm]
    · obtain ⟨D, hD⟩ := @SimpleFunc.exists_forall_norm_le _ _ (𝓕 a) _ f
      obtain ⟨D', hD'⟩ := @SimpleFunc.exists_forall_norm_le _ _ (𝓕 a) _ g
      have hfm := @SimpleFunc.stronglyMeasurable _ _ (𝓕 a) _ f
      have hgm := @SimpleFunc.stronglyMeasurable _ _ (𝓕 a) _ g
      have e1 : (fun z : ℝ≥0 × Ω ↦ (Ioc a b).indicator (fun _ ↦ (f + g) z.2) z.1)
          = fun z ↦ (Ioc a b).indicator (fun _ ↦ f z.2) z.1
            + (Ioc a b).indicator (fun _ ↦ g z.2) z.1 := by
        funext z
        by_cases h1 : z.1 ∈ Ioc a b
        · simp only [indicator_of_mem h1]
          rfl
        · simp only [indicator_of_notMem h1, add_zero]
      have e2 : (fun ω ↦ (f + g) ω * Δ ω) = fun ω ↦ f ω * Δ ω + g ω * Δ ω :=
        funext fun ω ↦ add_mul (f ω) (g ω) (Δ ω)
      rw [e1, e2, integral_add (hband hfm hD) (hband hgm hD'),
        integral_add (hmul hfm hD) (hmul hgm hD'), hf, hg]
  -- bounded weights are bounded limits of simple functions
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · simp [Measure.eq_zero_of_isEmpty]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ω₀)
  set f : ℕ → @SimpleFunc Ω (𝓕 a) ℝ := hW.approxBounded C with hf
  have hfm (n : ℕ) : StronglyMeasurable[𝓕 a] (f n) :=
    @SimpleFunc.stronglyMeasurable _ _ (𝓕 a) _ (f n)
  have hfC (n : ℕ) (ω : Ω) : ‖f n ω‖ ≤ C := hW.norm_approxBounded_le hC0 n ω
  have hflim (ω : Ω) : Tendsto (fun n ↦ f n ω) atTop (𝓝 (W ω)) :=
    hW.tendsto_approxBounded_of_norm_le (hC ω)
  have h1 : Tendsto (fun n ↦ ∫ z, (Ioc a b).indicator (fun _ ↦ f n z.2) z.1 ∂ν) atTop
      (𝓝 (∫ z, (Ioc a b).indicator (fun _ ↦ W z.2) z.1 ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun n ↦ (hband (hfm n) (hfC n)).aestronglyMeasurable) (integrable_const C)
      (fun n ↦ .of_forall fun z ↦
        (norm_indicator_le_norm_self (fun _ ↦ f n z.2) z.1).trans (hfC n z.2))
      (.of_forall fun z ↦ ?_)
    by_cases hz : z.1 ∈ Ioc a b
    · simp only [indicator_of_mem hz]
      exact hflim z.2
    · simp only [indicator_of_notMem hz]
      exact tendsto_const_nhds
  have h2 : Tendsto (fun n ↦ ∫ ω, f n ω * Δ ω ∂P) atTop (𝓝 (∫ ω, W ω * Δ ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ C * ‖Δ ω‖)
      (fun n ↦ (hmul (hfm n) (hfC n)).aestronglyMeasurable) (hΔ.norm.const_mul C)
      (fun n ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ (hflim ω).mul_const _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hfC n ω) (norm_nonneg _)
  exact tendsto_nhds_unique h1 (h2.congr fun n ↦ (hsimple (f n)).symm)

/-- The part of `exists_doleans_measure_iff` that builds the measure. -/
private lemma exists_doleans_measure_aux (hN : Submartingale N 𝓕 P) (hN0 : ∀ t ω, 0 ≤ N t ω)
    (T : ℝ≥0) (hc : ∀ t < T, ContinuousWithinAt (fun s ↦ ∫ ω, N s ω ∂P) (Ioi t) t) :
    ∃ ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable, @IsFiniteMeasure _ 𝓕.predictable ν ∧
      ∀ V : SimpleProcess ℝ 𝓕, ∫ z, V z.1 z.2 ∂ν = ∫ ω, simpleInt V N T ω ∂P := by
  obtain ⟨ν, hν, hS⟩ := exists_measure_elementarySets hN T hN0 hc
  refine ⟨ν, hν, fun V ↦ ?_⟩
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  have hband (p : ℝ≥0 × ℝ≥0) (hp : p.1 ≤ p.2) :
      ∫ z, (Ioc p.1 p.2).indicator (fun _ ↦ V.value p z.2) z.1 ∂ν
        = ∫ ω, V.value p ω * (N (min p.2 T) ω - N (min p.1 T) ω) ∂P := by
    refine integral_predictable_band_eq hν ((hN.integrable _).sub (hN.integrable _)) (fun F hF ↦ ?_)
      (V.measurable_value p).stronglyMeasurable (V.value_le_valueBound p)
    have h1 := hS _ _ (isIndicatorOf_indicator (ElementaryPredictableSet.IocProd p.1 p.2 hF))
    have h2 := integral_simpleInt_nonneg hN _
      (isIndicatorOf_indicator (ElementaryPredictableSet.IocProd p.1 p.2 hF)).nonneg T
    rw [ElementaryPredictableSet.coe_IocProd] at h1
    rw [h1, ENNReal.toReal_ofReal h2, ← integral_indicator (𝓕.le _ _ hF)]
    exact integral_congr_ae (.of_forall fun ω ↦ simpleInt_indicator_IocProd hp hF N T ω)
  have hbot : ∀ᵐ z ∂ν, z.1 ≠ 0 := by
    have h1 := hS _ _ (isIndicatorOf_indicator (ElementaryPredictableSet.singletonBotProd
      (𝓕 := 𝓕) MeasurableSet.univ))
    rw [ElementaryPredictableSet.coe_singletonBotProd] at h1
    have h2 : ∫ ω, simpleInt ((ElementaryPredictableSet.singletonBotProd
        (𝓕 := 𝓕) MeasurableSet.univ).indicator (1 : ℝ)) N T ω ∂P = 0 := by
      simp [simpleInt, ElementaryPredictableSet.integral_indicator_apply,
        ElementaryPredictableSet.singletonBotProd]
    rw [h2, ENNReal.ofReal_zero] at h1
    refine measure_mono_null (fun z hz ↦ ?_) h1
    exact ⟨not_not.1 hz, mem_univ _⟩
  have hbandi (p : ℝ≥0 × ℝ≥0) : Integrable
      (fun z : ℝ≥0 × Ω ↦ (Ioc p.1 p.2).indicator (fun _ ↦ V.value p z.2) z.1) ν :=
    .of_bound (stronglyMeasurable_predictable_band p.1 p.2
      (V.measurable_value p).stronglyMeasurable).aestronglyMeasurable V.valueBound
      (.of_forall fun z ↦ (norm_indicator_le_norm_self (fun _ ↦ V.value p z.2) z.1).trans
        (V.value_le_valueBound p z.2))
  calc ∫ z, V z.1 z.2 ∂ν
      = ∫ z, ∑ p ∈ V.value.support,
          (Ioc p.1 p.2).indicator (fun _ ↦ V.value p z.2) z.1 ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hbot] with z hz
        have hz' : z.1 ∉ ({⊥} : Set ℝ≥0) := hz
        rw [SimpleProcess.apply_eq, indicator_of_notMem hz', zero_add, Finsupp.sum]
    _ = ∑ p ∈ V.value.support, ∫ ω, V.value p ω * (N (min p.2 T) ω - N (min p.1 T) ω) ∂P := by
        rw [integral_finsetSum _ fun p _ ↦ hbandi p]
        exact Finset.sum_congr rfl fun p hp ↦ hband p (V.le_of_mem_support_value p hp)
    _ = ∫ ω, simpleInt V N T ω ∂P := by
        have hi (p : ℝ≥0 × ℝ≥0) : Integrable
            (fun ω ↦ V.value p ω * (N (min p.2 T) ω - N (min p.1 T) ω)) P :=
          ((hN.integrable _).sub (hN.integrable _)).bdd_mul
            ((V.measurable_value p).mono (𝓕.le _) le_rfl).aestronglyMeasurable
            (.of_forall fun ω ↦ V.value_le_valueBound p ω)
        rw [← integral_finsetSum _ fun p _ ↦ hi p]
        exact integral_congr_ae (.of_forall fun ω ↦ (simpleIntegral_apply V N T ω).symm)

/-- **The Doléans measure of a submartingale.** Let `N` be a nonnegative submartingale for a finite
measure and any filtration, and `T` a horizon. There is a finite measure `ν` on the predictable
σ-algebra with `∫ V dν = E[∫₀ᵀ V dN]` for all simple `V` if and only if the mean of `N` is
right-continuous on `[0, T)`. -/
theorem exists_doleans_measure_iff (hN : Submartingale N 𝓕 P) (hN0 : ∀ t ω, 0 ≤ N t ω) (T : ℝ≥0) :
    (∃ ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable, @IsFiniteMeasure _ 𝓕.predictable ν ∧
      ∀ V : SimpleProcess ℝ 𝓕, ∫ z, V z.1 z.2 ∂ν = ∫ ω, simpleInt V N T ω ∂P)
      ↔ ∀ t < T, ContinuousWithinAt (fun s ↦ ∫ ω, N s ω ∂P) (Ioi t) t := by
  refine ⟨fun ⟨ν, hν, h⟩ t htT ↦ ?_, exists_doleans_measure_aux hN hN0 T⟩
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  set S : ℝ≥0 → Set (ℝ≥0 × Ω) := fun s ↦ Ioc t s ×ˢ univ with hS
  have hSm (s : ℝ≥0) : MeasurableSet (S s) := measurableSet_predictable_Ioc_prod t s .univ
  -- the mean grows by the mass of the strip
  have hmass : ∀ᶠ s in 𝓝[>] t, ∫ ω, N t ω ∂P + (ν (S s)).toReal = ∫ ω, N s ω ∂P := by
    filter_upwards [Ioc_mem_nhdsGT htT] with s hs
    have h1 := h ((strip 𝓕 t s).indicator (1 : ℝ))
    have e1 : (fun z : ℝ≥0 × Ω ↦ (strip 𝓕 t s).indicator (1 : ℝ) z.1 z.2)
        = (S s).indicator fun _ ↦ (1 : ℝ) := by
      funext z
      rw [isIndicatorOf_indicator, coe_strip]
    have e2 (ω : Ω) : simpleInt ((strip 𝓕 t s).indicator (1 : ℝ)) N T ω = N s ω - N t ω := by
      rw [strip, simpleInt_indicator_IocProd hs.1.le, indicator_univ, min_eq_left hs.2,
        min_eq_left htT.le]
    simp only [e2] at h1
    rw [e1, integral_indicator_const _ (hSm s), smul_eq_mul, mul_one,
      integral_sub (hN.integrable _) (hN.integrable _), measureReal_def] at h1
    linarith
  have hlim : Tendsto (ν ∘ S) (𝓝[>] t) (𝓝 0) := by
    have h1 := tendsto_measure_biInter_gt (μ := ν) (s := S) (a := t)
      (fun s _ ↦ (hSm s).nullMeasurableSet)
      (fun i j _ hij ↦ prod_mono (Ioc_subset_Ioc_right hij) subset_rfl)
      ⟨T, htT, measure_ne_top _ _⟩
    have e : ⋂ s > t, S s = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz ↦ ?_
      have h2 := mem_iInter₂.1 hz
      obtain ⟨s, hs, hsz⟩ := exists_between (h2 T htT).1.1
      exact hsz.not_ge (h2 s hs).1.2
    rwa [e, measure_empty] at h1
  have h2 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).const_add (∫ ω, N t ω ∂P)
  rw [ENNReal.toReal_zero, add_zero] at h2
  exact h2.congr' hmass

/-- A nonnegative submartingale with right-continuous paths has a Doléans measure on `[0, T]`, for a
finite measure and any filtration. -/
theorem exists_doleans_measure (hN : Submartingale N 𝓕 P) (hN0 : ∀ t ω, 0 ≤ N t ω)
    (hc : ∀ ω, IsRightContinuous (N · ω)) (T : ℝ≥0) :
    ∃ ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable, @IsFiniteMeasure _ 𝓕.predictable ν ∧
      ∀ V : SimpleProcess ℝ 𝓕, ∫ z, V z.1 z.2 ∂ν = ∫ ω, simpleInt V N T ω ∂P :=
  (exists_doleans_measure_iff hN hN0 T).2 fun t _ ↦ isRightContinuous_integral hN hN0 hc t

end Doleans

/-! ### The isometry measure of a square integrable martingale -/

/-- The elementary integral up to `T` does not see the integrator after `T`. -/
theorem simpleInt_min (V : SimpleProcess ℝ 𝓕) (X : ℝ≥0 → Ω → ℝ) {t T : ℝ≥0} (ht : t ≤ T) :
    simpleInt V (fun s ↦ X (min s T)) t = simpleInt V X t := by
  funext ω
  simp only [simpleInt, simpleIntegral_apply, min_assoc, min_eq_left ht]

/-- **The isometry for simple integrands.** For a square integrable martingale `M` the mean of
`(∫₀ᵀ V dM)²` is the mean of the elementary integral of `V²` against the submartingale `M²`. -/
theorem integral_sq_simpleInt [IsFiniteMeasure P] (hM : Martingale M 𝓕 P)
    (hL2 : ∀ t, MemLp (M t) 2 P) (V : SimpleProcess ℝ 𝓕) (T : ℝ≥0) :
    ∫ ω, simpleInt V M T ω ^ 2 ∂P
      = ∫ ω, simpleInt (V.map₂ (ContinuousLinearMap.mul ℝ ℝ) V) (fun t ω ↦ M t ω ^ 2) T ω ∂P := by
  classical
  set W := V.map₂ (ContinuousLinearMap.mul ℝ ℝ) V with hW
  have hWV (t : ℝ≥0) (ω : Ω) : W t ω = V t ω * V t ω := by
    simp [hW]
  obtain ⟨t, n, h⟩ := exists_isGrid (endpoints V ∪ endpoints W) T
  obtain ⟨C, hC⟩ := V.coe_bounded
  have hsq (t : ℝ≥0) : Integrable (fun ω ↦ M t ω ^ 2) P := (hL2 t).integrable_sq
  have hI (t : ℝ≥0) := memLp_simpleInt hL2 V t
  have hJ (t : ℝ≥0) := integrable_simpleInt hsq W t
  have key (n : ℕ) : ∫ ω, simpleInt V M (t n) ω ^ 2 ∂P
      = ∫ ω, simpleInt W (fun t ω ↦ M t ω ^ 2) (t n) ω ∂P := by
    induction n with
    | zero =>
      simp only [h.simpleInt_eq Finset.subset_union_left, h.simpleInt_eq Finset.subset_union_right]
      simp
    | succ n ih =>
      have hm := h.stronglyMeasurable (V := V) Finset.subset_union_left n
      set Z : Ω → ℝ := fun ω ↦ 2 * V (t (n + 1)) ω
        * (simpleInt V M (t n) ω - V (t (n + 1)) ω * M (t n) ω) with hZ
      have hVL {Y : Ω → ℝ} (hY : MemLp Y 2 P) : MemLp (fun ω ↦ V (t (n + 1)) ω * Y ω) 2 P :=
        MemLp.mul (r := 2) (memLp_top_of_bound (hm.mono (𝓕.le _)).aestronglyMeasurable C
          (.of_forall (hC _))) hY
      have hZm : StronglyMeasurable[𝓕 (t n)] Z :=
        (hm.const_mul 2).mul (((martingale_simpleIntegral hM V).stronglyAdapted _).sub
          (hm.mul (hM.stronglyAdapted _)))
      have hZL : MemLp Z 2 P := by
        have := ((hVL ((hI (t n)).sub (hVL (hL2 (t n))))).const_mul 2)
        refine this.congr_norm (hZm.mono (𝓕.le _)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
        simp only [hZ, Pi.sub_apply, mul_assoc]
      have hint : Integrable (fun ω ↦ Z ω * (M (t (n + 1)) ω - M (t n) ω)) P :=
        hZL.integrable_mul ((hL2 _).sub (hL2 _))
      have h0 := integral_mul_increment_min_eq_zero hM (h.mono n.le_succ) (t := t (n + 1)) hZm
        (by simpa only [min_self, min_eq_left (h.mono n.le_succ)] using hint)
      simp only [min_self, min_eq_left (h.mono n.le_succ)] at h0
      have e (ω : Ω) : simpleInt V M (t (n + 1)) ω ^ 2
          - simpleInt W (fun t ω ↦ M t ω ^ 2) (t (n + 1)) ω
          = (simpleInt V M (t n) ω ^ 2 - simpleInt W (fun t ω ↦ M t ω ^ 2) (t n) ω)
            + Z ω * (M (t (n + 1)) ω - M (t n) ω) := by
        have h1 := simpleInt_sub_of_forall_endpoints V M (h.mono n.le_succ)
          (fun u hu ↦ h.le_or_le u (Finset.mem_union_left _ hu) n) ω
        have h2 := simpleInt_sub_of_forall_endpoints W (fun t ω ↦ M t ω ^ 2) (h.mono n.le_succ)
          (fun u hu ↦ h.le_or_le u (Finset.mem_union_right _ hu) n) ω
        rw [hWV] at h2
        rw [sub_eq_iff_eq_add'.1 h1, sub_eq_iff_eq_add'.1 h2, hZ]
        ring
      have h3 : ∫ ω, (simpleInt V M (t (n + 1)) ω ^ 2
          - simpleInt W (fun t ω ↦ M t ω ^ 2) (t (n + 1)) ω) ∂P = 0 := by
        have hd : Integrable (fun ω ↦ simpleInt V M (t n) ω ^ 2
            - simpleInt W (fun t ω ↦ M t ω ^ 2) (t n) ω) P := (hI _).integrable_sq.sub (hJ _)
        simp only [e]
        rw [integral_add hd hint, h0,
          integral_sub (hI _).integrable_sq (hJ _), ih, sub_self, add_zero]
      rwa [integral_sub (hI _).integrable_sq (hJ _), sub_eq_zero] at h3
  have := key n
  rwa [h.eq_of_le n le_rfl] at this

/-- **The isometry measure.** Let `M` be a martingale for any filtration, with right-continuous
paths and `M_T` in `L²`. There is a finite measure `ν` on the predictable sets with
`E[(∫₀ᵀ V dM)²] = ∫ V² dν` for each simple process `V`. It is the Doléans measure of `M²`. The
equation is stated for the `L²` norms. -/
theorem exists_isometry_measure [IsFiniteMeasure P] (hM : Martingale M 𝓕 P)
    (hc : ∀ ω, IsRightContinuous (M · ω)) {T : ℝ≥0} (hL2 : MemLp (M T) 2 P) :
    ∃ ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable, @IsFiniteMeasure _ 𝓕.predictable ν ∧
      ∀ V : SimpleProcess ℝ 𝓕,
        eLpNorm (simpleInt V M T) 2 P = eLpNorm (Function.uncurry ⇑V) 2 ν := by
  -- the martingale stopped at `T`
  set M' : ℝ≥0 → Ω → ℝ := fun t ↦ M (min t T) with hM'
  have hMm : Martingale M' 𝓕 P := by
    refine ⟨fun t ↦ (hM.stronglyAdapted _).mono (𝓕.mono (min_le_left _ _)), fun s t hst ↦ ?_⟩
    simp only [hM', min_comm _ T]
    exact condExp_apply_min hM T hst
  have hL2' (t : ℝ≥0) : MemLp (M' t) 2 P :=
    (hL2.condExp (m := 𝓕 (min t T)) one_le_two).ae_eq (hM.condExp_ae_eq (min_le_right t T))
  have hc' (ω : Ω) : IsRightContinuous (M' · ω) := by
    intro t
    rcases lt_or_ge t T with htT | htT
    · refine ((hc ω t).congr_of_eventuallyEq ?_ (by simp [hM', min_eq_left htT.le]))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htT)] with s hs
      simp only [hM', min_eq_left (le_of_lt (mem_Iio.1 hs))]
    · refine (continuousWithinAt_const (b := M T ω)).congr (fun s hs ↦ ?_) ?_
      · simp only [hM', min_eq_right (htT.trans (le_of_lt (mem_Ioi.1 hs)))]
      · simp [hM', min_eq_right htT]
  have hsub : Submartingale (fun t ω ↦ M' t ω ^ 2) 𝓕 P :=
    hMm.submartingale_convex_comp (φ := fun x : ℝ ↦ x ^ 2) (Even.convexOn_pow even_two)
      (by fun_prop) fun t ↦ (hL2' t).integrable_sq
  obtain ⟨ν, hν, h⟩ := exists_doleans_measure hsub (fun t ω ↦ sq_nonneg _)
    (fun ω t ↦ (hc' ω t).pow 2) T
  refine ⟨ν, hν, fun V ↦ ?_⟩
  set W := V.map₂ (ContinuousLinearMap.mul ℝ ℝ) V with hW
  have hWV (z : ℝ≥0 × Ω) : V z.1 z.2 ^ 2 = W z.1 z.2 := by
    simp [hW, sq]
  have hV : MemLp (Function.uncurry ⇑V) 2 ν := by
    obtain ⟨C, hC⟩ := V.coe_bounded
    exact .of_bound V.isStronglyPredictable.aestronglyMeasurable C (.of_forall fun z ↦ hC z.1 z.2)
  rw [← simpleInt_min V M le_rfl,
    (memLp_simpleInt hL2' V T).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    hV.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs]
  rw [integral_sq_simpleInt hMm hL2', ← h, integral_congr_ae (.of_forall fun z ↦ (hWV z).symm)]
  rfl

end MathFinLib
