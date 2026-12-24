/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.RightContinuousStopping
public import MathFinLib.Probability.Martingales.Semimartingale.BichtelerDellacherie
public import MathFinLib.Probability.Martingales.Semimartingale.CommonSupermartingale
public import MathFinLib.Probability.Martingales.Semimartingale.SigmaMartingale
public import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegralRules
import MathFinLib.Probability.Martingales.RobustSnell.MartingaleLaws

/-!
# Stochastic integrals for the right-continuous filtration

A complete filtration `𝓕` need not be right-continuous. The filtration `𝓕₊` is complete and
right-continuous, and theorems which need both properties hold for it. The results here bring such
theorems back to `𝓕`: for prices which are adapted to `𝓕` the two filtrations have the same
integrals and the same σ-martingale laws.

The reason is a delay. A trade which looks into `𝓕₊ s` at the time `s` uses what is known in `𝓕` at
each later time, so the same trade made a time `u > 0` later is allowed for `𝓕`. For
right-continuous prices its gain tends to the gain of the first trade as `u → 0`. So the suprema
which define the semimartingale topology of Émery for `𝓕₊` are controlled by those for `𝓕`, and
limits of integrals are the same. The predictable processes agree as well, apart from their values
at the time `0`, which no integral sees.

## Main results

* `emerySup_rightCont_le`, `tendstoEmery_rightCont_iff`: the semimartingale topologies of `𝓕` and
  `𝓕₊` agree on processes with right-continuous paths.
* `measurableSet_predictable_inter_of_rightCont`,
  `stronglyMeasurable_predictable_indicator_of_rightCont`: after the time `0` the predictable sets
  and processes of `𝓕₊` are predictable for `𝓕`.
* `IsIntegrator.rightCont`: an integrator for `𝓕` is one for `𝓕₊`.
* `IsVectorIntegral.rightCont`, `IsVectorIntegral.of_rightCont`,
  `exists_isVectorIntegral_rightCont_iff`: the same vector integrals.
* `isSigmaMartingale_rightCont_iff`: the same σ-martingales.
* `MeasureTheory.Supermartingale.rightCont`: a right-continuous supermartingale which is bounded
  below is one for `𝓕₊`.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapters II and IV
* [J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003],
  chapter I

## Tags

stochastic integral, right-continuous filtration, usual conditions, semimartingale topology,
predictable process, σ-martingale, supermartingale, MSC 60H05, MSC 60G44
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology MeasureTheory.Filtration

variable {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X Y : ℝ≥0 → Ω → ℝ} {Yn : κ → ℝ≥0 → Ω → ℝ} {l : Filter κ}

/-! ### Elementary integrals -/

/-- A simple process for `𝓕₊` which holds its amounts a time `u > 0` later is one for `𝓕`. -/
private lemma exists_simpleInt_shift (V : SimpleProcess ℝ 𝓕₊) (hV : ∀ t ω, |V t ω| ≤ 1) {u : ℝ≥0}
    (hu : 0 < u) : ∃ W : SimpleProcess ℝ 𝓕, (∀ t ω, |W t ω| ≤ 1) ∧
      ∀ (Z : ℝ≥0 → Ω → ℝ) t ω, simpleInt W Z (t + u) ω = simpleInt V (fun s ↦ Z (s + u)) t ω := by
  classical
  let e : ℝ≥0 × ℝ≥0 ↪ ℝ≥0 × ℝ≥0 := ⟨fun p ↦ (p.1 + u, p.2 + u), fun p q h ↦
    Prod.ext (add_right_cancel (Prod.ext_iff.1 h).1) (add_right_cancel (Prod.ext_iff.1 h).2)⟩
  have hs {q : ℝ≥0 × ℝ≥0} (hq : q ∈ (V.value.embDomain e).support) :
      ∃ p ∈ V.value.support, e p = q := by
    rwa [Finsupp.support_embDomain, Finset.mem_map] at hq
  let W : SimpleProcess ℝ 𝓕 :=
    { valueBot := 0
      value := V.value.embDomain e
      le_of_mem_support_value := fun q hq ↦ by
        obtain ⟨p, hp, rfl⟩ := hs hq
        exact add_le_add_left (V.le_of_mem_support_value p hp) u
      measurable_valueBot := measurable_const
      measurable_value' := fun q hq ↦ by
        obtain ⟨p, -, rfl⟩ := hs hq
        rw [Finsupp.embDomain_apply_self]
        exact (V.measurable_value p).mono
          (rightCont_le_of_lt 𝓕 (lt_add_of_pos_right p.1 hu)) le_rfl
      bounded_valueBot := ⟨0, by simp⟩
      bounded_value := ⟨V.valueBound, fun q hq ω ↦ by
        obtain ⟨p, -, rfl⟩ := hs hq
        rw [Finsupp.embDomain_apply_self]
        exact V.value_le_valueBound p ω⟩ }
  refine ⟨W, fun t ω ↦ ?_, fun Z t ω ↦ ?_⟩
  · rcases le_or_gt t u with h | h
    · have e1 : W t ω = 0 := by
        rw [SimpleProcess.apply_eq, Finsupp.sum_embDomain]
        have h2 : ({⊥} : Set ℝ≥0).indicator (fun _ ↦ W.valueBot ω) t = 0 :=
          indicator_apply_eq_zero.2 fun _ ↦ rfl
        rw [h2, zero_add]
        refine Finset.sum_eq_zero fun p _ ↦ indicator_of_notMem (fun hp ↦ ?_) _
        exact absurd (hp.1.trans_le h) (not_lt.2 le_add_self)
      rw [e1, abs_zero]
      exact zero_le_one
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + u := ⟨t - u, (tsub_add_cancel_of_le h.le).symm⟩
      have hs0 : 0 < s := pos_of_lt_add_left h
      have e1 : W (s + u) ω = V s ω := by
        rw [SimpleProcess.apply_eq, SimpleProcess.apply_eq, Finsupp.sum_embDomain,
          indicator_of_notMem (show s + u ∉ ({⊥} : Set ℝ≥0) from (hs0.trans_le le_self_add).ne'),
          indicator_of_notMem (show s ∉ ({⊥} : Set ℝ≥0) from hs0.ne')]
        refine congrArg _ (Finset.sum_congr rfl fun p _ ↦ ?_)
        change (Ioc (p.1 + u) (p.2 + u)).indicator _ (s + u) = _
        simp only [indicator_apply, mem_Ioc, add_lt_add_iff_right, add_le_add_iff_right]
      rw [e1]
      exact hV s ω
  · simp only [simpleInt, simpleIntegral_apply]
    change ∑ q ∈ (V.value.embDomain e).support, _ = _
    rw [Finsupp.support_embDomain, Finset.sum_map]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change V.value.embDomain e (e p) ω *
      (Z (min (p.2 + u) (t + u)) ω - Z (min (p.1 + u) (t + u)) ω) = _
    rw [Finsupp.embDomain_apply_self, min_add_add_right, min_add_add_right]

/-- **Émery's suprema for `𝓕₊` and for `𝓕`.** Let the paths of `Y` be right-continuous and `δ < ε`.
The supremum over the simple processes of `𝓕₊`, up to the time `T` and at the level `ε`, is at most
the supremum over those of `𝓕`, up to the time `T + 1` and at the level `δ`. -/
theorem emerySup_rightCont_le (hY : ∀ ω, IsRightContinuous (Y · ω)) (T : ℝ≥0) {δ ε : ℝ≥0∞}
    (hδ : δ < ε) : emerySup 𝓕₊ P T ε Y ≤ emerySup 𝓕 P (T + 1) δ Y := by
  refine emerySup_le_iff.2 fun V hV ↦ ?_
  let u (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)
  have hu0 (n : ℕ) : 0 < u n := by positivity
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu1 (n : ℕ) : u n ≤ 1 := div_le_one_of_le₀ (le_add_of_nonneg_left n.cast_nonneg) zero_le
  choose W hW hWi using fun n ↦ exists_simpleInt_shift V hV (hu0 n)
  let A (n : ℕ) : Set Ω := {ω | δ ≤ supUpTo (T + 1) (simpleInt (W n) Y) ω}
  have h1 : {ω | ε ≤ supUpTo T (simpleInt V Y) ω} ⊆ ⋃ n, ⋂ m ≥ n, A m := by
    intro ω hω
    obtain ⟨⟨t, ht⟩, h2⟩ := lt_iSup_iff.1 (hδ.trans_le hω)
    have hr (s : ℝ≥0) : Tendsto (fun n ↦ Y (s + u n) ω) atTop (𝓝 (Y s ω)) :=
      (hY ω s).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨by simpa only [add_zero] using hu.const_add s,
          .of_forall fun n ↦ lt_add_of_pos_right s (hu0 n)⟩)
    have h3 : Tendsto (fun n ↦ simpleInt (W n) Y (t + u n) ω) atTop (𝓝 (simpleInt V Y t ω)) := by
      simp only [hWi, simpleIntegral_apply]
      exact tendsto_finsetSum _ fun p _ ↦ ((hr _).sub (hr _)).const_mul _
    obtain ⟨n, hn⟩ := eventually_atTop.1 (h3.eNorm.eventually (lt_mem_nhds h2))
    exact mem_iUnion.2 ⟨n, mem_iInter₂.2 fun m hm ↦
      (hn m hm).le.trans (enorm_le_supUpTo _ (add_le_add ht (hu1 m)) ω)⟩
  have h2 : Monotone fun n ↦ ⋂ m ≥ n, A m := fun m n hmn ω hω ↦
    mem_iInter₂.2 fun k hk ↦ mem_iInter₂.1 hω k (hmn.trans hk)
  refine (measure_mono h1).trans ?_
  rw [h2.measure_iUnion]
  exact iSup_le fun n ↦ (measure_mono fun ω hω ↦ mem_iInter₂.1 hω n le_rfl).trans
    (emerySup_le_iff.1 le_rfl (W n) (hW n))

/-- **Convergence in the semimartingale topology is the same for `𝓕₊` and for `𝓕`**, if the
differences `Yn i - Y` have right-continuous paths. -/
theorem tendstoEmery_rightCont_iff (h : ∀ i ω, IsRightContinuous ((Yn i - Y) · ω)) :
    TendstoEmery 𝓕₊ P Yn l Y ↔ TendstoEmery 𝓕 P Yn l Y := by
  refine ⟨fun h' ↦ h'.of_le 𝓕.le_rightCont, fun h' T ε hε ↦ ⟨?_, (h' T ε hε).2⟩⟩
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h' (T + 1) δ hδ).1
    (fun _ ↦ zero_le) fun i ↦ emerySup_rightCont_le (h i) T hδε

/-! ### Predictable processes -/

/-- After the time `0` the predictable sets of `𝓕₊` are predictable for `𝓕`. -/
theorem measurableSet_predictable_inter_of_rightCont {s : Set (ℝ≥0 × Ω)}
    (hs : MeasurableSet[𝓕₊.predictable] s) :
    MeasurableSet[𝓕.predictable] (s ∩ Ioi 0 ×ˢ univ) := by
  have h0 : MeasurableSet[𝓕.predictable] (Ioi (0 : ℝ≥0) ×ˢ (univ : Set Ω)) :=
    measurableSet_predictable_Ioi_prod .univ
  induction s, hs using MeasurableSpace.generateFrom_induction with
  | hC s hs _ =>
    obtain ⟨A, -, rfl⟩ | ⟨i, A, hA, rfl⟩ := hs
    · convert! @MeasurableSet.empty _ 𝓕.predictable
      ext ⟨t, ω⟩
      simp only [mem_inter_iff, mem_prod, mem_singleton_iff, mem_Ioi, mem_univ, and_true,
        mem_empty_iff_false, iff_false, not_and]
      rintro ⟨rfl, -⟩
      exact lt_irrefl _
    · let u (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)
      have hu : Tendsto (fun n ↦ i + u n) atTop (𝓝 i) := by
        simpa only [add_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_add i
      have e : Ioi i ×ˢ A ∩ Ioi 0 ×ˢ univ = ⋃ n, Ioi (i + u n) ×ˢ A := by
        ext ⟨t, ω⟩
        simp only [mem_inter_iff, mem_prod, mem_Ioi, mem_univ, and_true, mem_iUnion]
        refine ⟨fun ⟨⟨ht, hω⟩, _⟩ ↦ ?_, fun ⟨n, hn, hω⟩ ↦ ?_⟩
        · obtain ⟨n, hn⟩ := (hu.eventually (gt_mem_nhds ht)).exists
          exact ⟨n, hn, hω⟩
        · have : i < t := le_self_add.trans_lt hn
          exact ⟨⟨this, hω⟩, zero_le.trans_lt this⟩
      rw [e]
      exact .iUnion fun n ↦ measurableSet_predictable_Ioi_prod
        (rightCont_le_of_lt 𝓕 (lt_add_of_pos_right i (by positivity)) _ hA)
  | empty => simp
  | compl s _ h =>
    have e : sᶜ ∩ Ioi 0 ×ˢ univ = Ioi 0 ×ˢ univ \ (s ∩ Ioi 0 ×ˢ univ) := by
      ext z
      simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
      tauto
    rw [e]
    exact h0.diff h
  | iUnion s _ h =>
    rw [iUnion_inter]
    exact .iUnion h

/-- A predictable process for `𝓕₊`, set to `0` at the time `0`, is predictable for `𝓕`. -/
theorem stronglyMeasurable_predictable_indicator_of_rightCont {H : ℝ≥0 × Ω → ℝ}
    (hH : StronglyMeasurable[𝓕₊.predictable] H) :
    StronglyMeasurable[𝓕.predictable] ((Ioi (0 : ℝ≥0) ×ˢ (univ : Set Ω)).indicator H) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  refine Measurable.stronglyMeasurable fun s hs ↦ ?_
  have h0 : MeasurableSet[𝓕.predictable] (Ioi (0 : ℝ≥0) ×ˢ (univ : Set Ω)) :=
    measurableSet_predictable_Ioi_prod .univ
  rw [indicator_preimage, Set.ite]
  exact (measurableSet_predictable_inter_of_rightCont (hH.measurable hs)).union
    ((measurable_const (a := (0 : ℝ)) hs).diff h0)

/-! ### Complete filtrations -/

/-- The right-continuous filtration of a complete one is complete. -/
theorem isComplete_rightCont [𝓕.IsComplete P] : 𝓕₊.IsComplete P :=
  ⟨fun _ hs t ↦ 𝓕.le_rightCont t _ (Filtration.IsComplete.measurableSet_of_null hs t)⟩

/-- For a complete filtration, a real variable is known at the time `t` if an almost surely equal
one is. -/
theorem stronglyMeasurable_congr_of_isComplete [𝓕.IsComplete P] {f g : Ω → ℝ} {t : ℝ≥0}
    (hf : StronglyMeasurable[𝓕 t] f) (h : f =ᵐ[P] g) : StronglyMeasurable[𝓕 t] g := by
  have h1 := Filtration.IsComplete.measurableSet_of_null (𝓕 := 𝓕) (ae_iff.1 h) t
  have h2 : f =ᵐ[P.trim (𝓕.le t)] g :=
    ae_iff.2 ((trim_measurableSet_eq (𝓕.le t) h1).trans (ae_iff.1 h))
  exact (@Measurable.congr_ae _ _ (𝓕 t) _ _ _ _ _ hf.measurable h2).stronglyMeasurable

/-! ### Vector integrals -/

/-- An integrator for a complete filtration `𝓕` is one for `𝓕₊`. The measure is finite. -/
theorem IsIntegrator.rightCont [IsFiniteMeasure P] [𝓕.IsComplete P] (hX : IsIntegrator 𝓕 P X) :
    IsIntegrator 𝓕₊ P X :=
  have : 𝓕₊.IsComplete P := isComplete_rightCont
  (isIntegrator_iff_isSemimartingale_rightCont.1 hX).2.isIntegrator

section Integral

variable [Fintype ι] [IsFiniteMeasure P] [𝓕.IsComplete P] {S : ι → ℝ≥0 → Ω → ℝ}
  {H : ι → ℝ≥0 × Ω → ℝ}

/-- **An integral for `𝓕` is an integral for `𝓕₊`**, with the same integrand. The measure is finite
and `𝓕` is complete. -/
theorem IsVectorIntegral.rightCont (hY : IsVectorIntegral 𝓕 P S H Y) :
    IsVectorIntegral 𝓕₊ P S H Y := by
  have : 𝓕₊.IsComplete P := isComplete_rightCont
  have hS (i : ι) := (hY.integrator i).rightCont
  have hH (i : ι) : StronglyMeasurable[𝓕₊.predictable] (H i) :=
    (hY.predictable i).mono (FilteredIto.CommonLift.predictable_le 𝓕.le_rightCont)
  refine ⟨hS, hH, fun t ↦ (hY.adapted t).mono (𝓕.le_rightCont t), hY.cadlag, ?_⟩
  refine ((tendstoEmery_rightCont_iff fun n ω t ↦ ?_).2 hY.tendstoEmery).congr (fun n ↦ ?_)
    (.of_forall fun _ _ ↦ rfl)
  · exact (((isIntegrator_sumInt hY.integrator (predictable_truncate n hY.predictable)
      (isLocallyBounded_truncate n H)).cadlag ω).isRightContinuous t).sub
        ((hY.cadlag ω).isRightContinuous t)
  · filter_upwards [ae_all_iff.2 fun i ↦ (hS i).isIntegralOperator_stochInt.ae_eq_of_le
        (hY.integrator i).isIntegralOperator_stochInt 𝓕.le_rightCont
        (predictable_truncate n hY.predictable i) (isLocallyBounded_truncate n H i)] with ω h t
    simp only [sumInt, Finset.sum_apply, h]

/-- An integral for `𝓕₊` against integrators adapted to `𝓕` is an integral for `𝓕`, after the
integrand is set to `0` at the time `0`. The measure is finite and `𝓕` is complete. -/
theorem IsVectorIntegral.of_rightCont (hSa : ∀ i, StronglyAdapted 𝓕 (S i))
    (hY : IsVectorIntegral 𝓕₊ P S H Y) :
    IsVectorIntegral 𝓕 P S (fun i ↦ (Ioi (0 : ℝ≥0) ×ˢ (univ : Set Ω)).indicator (H i)) Y := by
  have : 𝓕₊.IsComplete P := isComplete_rightCont
  have hG (i : ι) := stronglyMeasurable_predictable_indicator_of_rightCont (hY.predictable i)
  exact (hY.congr_integrand (fun i ↦ (hG i).mono
    (FilteredIto.CommonLift.predictable_le 𝓕.le_rightCont)) (.of_forall fun ω t ht i ↦
      (indicator_of_mem (mk_mem_prod ht (mem_univ ω)) (H i)).symm)).of_le_of_absolutelyContinuous
        𝓕.le_rightCont .rfl hSa hG

/-- **`𝓕₊` and `𝓕` have the same integrals** against processes `S i` which are adapted to `𝓕`. The
measure is finite and `𝓕` is complete. -/
theorem exists_isVectorIntegral_rightCont_iff (hSa : ∀ i, StronglyAdapted 𝓕 (S i)) :
    (∃ H, IsVectorIntegral 𝓕₊ P S H Y) ↔ ∃ H, IsVectorIntegral 𝓕 P S H Y :=
  ⟨fun ⟨_, h⟩ ↦ ⟨_, h.of_rightCont hSa⟩, fun ⟨H, h⟩ ↦ ⟨H, h.rightCont⟩⟩

end Integral

/-! ### σ-martingales -/

/-- **`𝓕₊` and `𝓕` have the same σ-martingales** among the processes `X` which are adapted to `𝓕`.
The measure is finite and `𝓕` is complete. -/
theorem isSigmaMartingale_rightCont_iff [IsFiniteMeasure P] [𝓕.IsComplete P]
    (ha : StronglyAdapted 𝓕 X) : IsSigmaMartingale 𝓕₊ P X ↔ IsSigmaMartingale 𝓕 P X := by
  have : 𝓕₊.IsComplete P := isComplete_rightCont
  have hle := FilteredIto.CommonLift.predictable_le 𝓕.le_rightCont
  have hb {φ : ℝ≥0 × Ω → ℝ} {𝓖 : Filtration ℝ≥0 mΩ} (h0 : ∀ z, 0 < φ z) (hc : ∃ c, ∀ z, φ z ≤ c) :
      IsLocallyBounded 𝓖 P φ :=
    have ⟨_, hc⟩ := hc
    isLocallyBounded_of_bounded fun z ↦ (abs_of_pos (h0 z)).trans_le (hc z)
  constructor
  · intro hX
    have hI : IsIntegrator 𝓕 P X := hX.isIntegrator.of_le 𝓕.le_rightCont ha
    obtain ⟨hI', φ, hφ, h0, ⟨c, hc⟩, hM, -⟩ := isSigmaMartingale_iff_exists_martingale.1 hX
    -- the scale is `1` at the time `0`
    have hD : MeasurableSet[𝓕.predictable] (Ioi (0 : ℝ≥0) ×ˢ (univ : Set Ω)) :=
      measurableSet_predictable_Ioi_prod .univ
    let K : ℝ≥0 × Ω → ℝ := (Ioi (0 : ℝ≥0) ×ˢ (univ : Set Ω)).indicator φ +
      (Ioi (0 : ℝ≥0) ×ˢ (univ : Set Ω))ᶜ.indicator 1
    have hK : StronglyMeasurable[𝓕.predictable] K :=
      (stronglyMeasurable_predictable_indicator_of_rightCont hφ).add
        ((@stronglyMeasurable_const _ _ 𝓕.predictable _ (1 : ℝ)).indicator hD.compl)
    have hKφ {z : ℝ≥0 × Ω} (hz : z ∈ Ioi (0 : ℝ≥0) ×ˢ (univ : Set Ω)) : K z = φ z := by
      simp [K, hz]
    have hK1 {z : ℝ≥0 × Ω} (hz : z ∉ Ioi (0 : ℝ≥0) ×ˢ (univ : Set Ω)) : K z = 1 := by
      simp [K, hz]
    have hK0 (z : ℝ≥0 × Ω) : 0 < K z := by
      by_cases hz : z ∈ Ioi (0 : ℝ≥0) ×ˢ (univ : Set Ω)
      · exact (h0 z).trans_eq (hKφ hz).symm
      · exact one_pos.trans_eq (hK1 hz).symm
    have hKc : ∃ c, ∀ z, K z ≤ c := by
      refine ⟨max c 1, fun z ↦ ?_⟩
      by_cases hz : z ∈ Ioi (0 : ℝ≥0) ×ˢ (univ : Set Ω)
      · exact (hKφ hz).trans_le ((hc z).trans (le_max_left _ _))
      · exact (hK1 hz).trans_le (le_max_right _ _)
    have hJ := hI.isIntegralOperator_stochInt
    have hJ' := hI'.isIntegralOperator_stochInt
    have hN : ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P X K t ω = stochInt 𝓕₊ P X φ t ω := by
      filter_upwards [hJ'.ae_eq_of_le hJ 𝓕.le_rightCont hK (hb hK0 hKc),
        hJ'.ae_eq_of_indistinguishable (hK.mono hle) (hb hK0 hKc) hφ (hb h0 ⟨c, hc⟩)
          (.of_forall fun ω t ht ↦ hKφ (mk_mem_prod ht (mem_univ ω)))] with ω h1 h2 t
      rw [h1, h2]
    have hNa := hJ.adapted K hK (hb hK0 hKc)
    refine ⟨hI, K, hK, hK0, hKc, Martingale.IsLocalMartingale ⟨hNa, fun s t hst ↦ ?_⟩
      (hJ.cadlag K hK (hb hK0 hKc))⟩
    have h1 (r : ℝ≥0) : stochInt 𝓕 P X K r =ᵐ[P] stochInt 𝓕₊ P X φ r := hN.mono fun _ h ↦ h r
    calc P[stochInt 𝓕 P X K t | 𝓕 s]
        =ᵐ[P] P[P[stochInt 𝓕 P X K t | 𝓕₊ s] | 𝓕 s] :=
          (condExp_condExp_of_le (𝓕.le_rightCont s) (𝓕₊.le s)).symm
      _ =ᵐ[P] P[stochInt 𝓕 P X K s | 𝓕 s] := condExp_congr_ae
          ((condExp_congr_ae (h1 t)).trans ((hM.condExp_ae_eq hst).trans (h1 s).symm))
      _ = stochInt 𝓕 P X K s := condExp_of_stronglyMeasurable (𝓕.le s) (hNa s)
          ((hM.integrable s).congr (h1 s).symm)
  · intro hX
    obtain ⟨hI, φ, hφ, h0, hc, hM, -⟩ := isSigmaMartingale_iff_exists_martingale.1 hX
    have hI' := hI.rightCont
    have hJ := hI.isIntegralOperator_stochInt
    have hJ' := hI'.isIntegralOperator_stochInt
    have hNc := hJ.cadlag φ hφ (hb h0 hc)
    have hM' : Martingale (stochInt 𝓕 P X φ) 𝓕₊ P :=
      (isMartingaleAfter_zero_iff (S := fun _ : Unit ↦ stochInt 𝓕 P X φ) fun _ r ↦
        (hM.stronglyAdapted r).mono (𝓕.le_rightCont r)).1
        (((isMartingaleAfter_zero_iff fun _ ↦ hM.stronglyAdapted).2 fun _ ↦ hM).rightCont
          (fun _ ↦ hM.stronglyAdapted) fun _ ω ↦ (hNc ω).isRightContinuous) ()
    exact ⟨hI', φ, hφ.mono hle, h0, hc, isLocalMartingale_congr_ae
      (Martingale.IsLocalMartingale hM' hNc) (hJ'.adapted φ (hφ.mono hle) (hb h0 hc))
      (hJ'.cadlag φ (hφ.mono hle) (hb h0 hc))
      ((hJ'.ae_eq_of_le hJ 𝓕.le_rightCont hφ (hb h0 hc)).mono fun _ h t ↦ h t)⟩

/-! ### Supermartingales -/

/-- **A right-continuous supermartingale which is bounded below is a supermartingale for `𝓕₊`.** The
measure is finite, and the bound holds almost surely at each time. -/
theorem _root_.MeasureTheory.Supermartingale.rightCont [IsFiniteMeasure P]
    (hX : Supermartingale X 𝓕 P) (hr : ∀ ω, IsRightContinuous (X · ω)) {b : ℝ}
    (hb : ∀ t, ∀ᵐ ω ∂P, b ≤ X t ω) : Supermartingale X 𝓕₊ P := by
  refine supermartingale_of_setIntegral_le
    (fun t ↦ (hX.stronglyAdapted t).mono (𝓕.le_rightCont t)) hX.integrable fun s t hst A hA ↦ ?_
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  have hAm : MeasurableSet A := 𝓕₊.le s _ hA
  let u (n : ℕ) : ℝ≥0 := s + (t - s) / ((n : ℝ≥0) + 1)
  have hd : 0 < t - s := tsub_pos_of_lt hst
  have hsu (n : ℕ) : s < u n := lt_add_of_pos_right s (by positivity)
  have hut (n : ℕ) : u n ≤ t := by
    refine (add_le_add_right (div_le_self hd.le (le_add_of_nonneg_left n.cast_nonneg)) s).trans_eq
      (add_tsub_cancel_of_le hst.le)
  have hu : Tendsto u atTop (𝓝 s) := by
    simpa only [mul_one_div, mul_zero, add_zero] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_mul (t - s)).const_add s
  have hAu (n : ℕ) : MeasurableSet[𝓕 (u n)] A := rightCont_le_of_lt 𝓕 (hsu n) _ hA
  have hi (r : ℝ≥0) : Integrable (fun ω ↦ X r ω - b) P := (hX.integrable r).sub (integrable_const b)
  have hd' (r : ℝ≥0) : ∫ ω in A, (X r ω - b) ∂P = ∫ ω in A, X r ω ∂P - ∫ _ in A, b ∂P :=
    integral_sub (hX.integrable r).integrableOn (integrable_const b).integrableOn
  have hd'' (r : ℝ≥0) : ∫ ω, (X r ω - b) ∂P = ∫ ω, X r ω ∂P - ∫ _, b ∂P :=
    integral_sub (hX.integrable r) (integrable_const b)
  -- Fatou's lemma on the complement of `A`
  have h1 : ∫ ω in Aᶜ, (X s ω - b) ∂P ≤ ∫ ω, (X s ω - b) ∂P - ∫ ω in A, (X t ω - b) ∂P := by
    have h2 (n : ℕ) : ∫ ω in Aᶜ, (X (u n) ω - b) ∂P
        ≤ ∫ ω, (X s ω - b) ∂P - ∫ ω in A, (X t ω - b) ∂P := by
      have h3 := hX.setIntegral_le (hut n) (hAu n)
      have h4 := hX.setIntegral_le (hsu n).le MeasurableSet.univ
      rw [setIntegral_univ, setIntegral_univ] at h4
      have h5 := integral_add_compl hAm (hi (u n))
      rw [hd' (u n), hd'' (u n)] at h5
      rw [hd' t, hd'' s]
      linarith
    have h0 (r : ℝ≥0) : 0 ≤ᵐ[P.restrict Aᶜ] fun ω ↦ X r ω - b :=
      ae_restrict_of_ae ((hb r).mono fun ω h ↦ sub_nonneg.2 h)
    have hc0 : 0 ≤ ∫ ω, (X s ω - b) ∂P - ∫ ω in A, (X t ω - b) ∂P :=
      (integral_nonneg_of_ae (h0 (u 0))).trans (h2 0)
    rw [← ENNReal.ofReal_le_ofReal_iff hc0,
      ofReal_integral_eq_lintegral_ofReal (hi s).integrableOn (h0 s)]
    have hlim (ω : Ω) : Tendsto (fun n ↦ ENNReal.ofReal (X (u n) ω - b)) atTop
        (𝓝 (ENNReal.ofReal (X s ω - b))) :=
      ENNReal.tendsto_ofReal (((hr ω s).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hu, .of_forall hsu⟩)).sub_const b)
    calc ∫⁻ ω in Aᶜ, ENNReal.ofReal (X s ω - b) ∂P
        = ∫⁻ ω in Aᶜ, liminf (fun n ↦ ENNReal.ofReal (X (u n) ω - b)) atTop ∂P :=
          lintegral_congr fun ω ↦ (hlim ω).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ ω in Aᶜ, ENNReal.ofReal (X (u n) ω - b) ∂P) atTop :=
          lintegral_liminf_le' fun n ↦
            (hi (u n)).aestronglyMeasurable.aemeasurable.restrict.ennreal_ofReal
      _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun c hc ↦ by
          obtain ⟨n, hn⟩ := hc.exists
          refine hn.trans ?_
          rw [← ofReal_integral_eq_lintegral_ofReal (hi (u n)).integrableOn (h0 (u n))]
          exact ENNReal.ofReal_le_ofReal (h2 n)
  have h5 := integral_add_compl hAm (hi s)
  have h6 : ∫ ω in A, (X t ω - b) ∂P ≤ ∫ ω in A, (X s ω - b) ∂P := by linarith
  rw [hd' t, hd' s] at h6
  linarith

end MathFinLib
