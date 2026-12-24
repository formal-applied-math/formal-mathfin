/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.AdmissibleLimit

import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Recovering a common bound on losses from a terminal bound

A limiting wealth process cannot be well below a guaranteed terminal value
before maturity. Otherwise one can start trading on just that event and cover
a positive payment. Test at a countable dense set of dates and then use
continuity. Stopping at a lower level now gives elementary approximations with
the same bound on losses, independently of the original hedge.

## Main definitions

* `NoCoveredEvent` excludes a zero-cost cover of a non-null event.

## Main results

* `IsStableProcessSpace.no_low_tail` bounds the risk of falling below a terminal floor.
* `IsStableProcessSpace.candidate_of_covered` transfers that floor to approximating gains
  with arbitrarily small slack.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]
* [C. Cuchiero and J. Teichmann, *A convergence result for the Emery topology and a variant of
  the proof of the fundamental theorem of asset pricing*][CuchieroTeichmann2015], Sections 2–3

## Tags

admissibility, stopping time, superhedging, JEL G13, MSC 60G44
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ENNReal

namespace ProbabilityTheory

variable {Ω I : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- A sequence of measurable events which almost surely occur only finitely
often has arbitrarily small probabilities eventually. -/
lemma eventually_small_probability {E : ℕ → Set Ω} (hme : ∀ n, MeasurableSet (E n))
    (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E n) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, P.real (E n) ≤ δ := by
  let U (n : ℕ) := ⋃ k, ⋃ (_ : n ≤ k), E k
  have hu : Antitone U := by
    intro i j hij ω hω
    obtain ⟨k, hk⟩ := mem_iUnion.mp hω
    obtain ⟨h, hw⟩ := mem_iUnion.mp hk
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hij.trans h, hw⟩⟩
  have hz : P (⋂ n, U n) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [he] with ω hw
    intro h
    obtain ⟨n, hn⟩ := eventually_atTop.mp hw
    obtain ⟨k, hk⟩ := mem_iUnion.mp (mem_iInter.mp h n)
    obtain ⟨hl, he'⟩ := mem_iUnion.mp hk
    exact hn k hl he'
  have hm (n) : MeasurableSet (U n) :=
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ hme _
  have ht := tendsto_measure_iInter_atTop (fun n ↦ (hm n).nullMeasurableSet) hu
    ⟨0, measure_ne_top P _⟩
  have ht' := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp ht
  rw [hz, ENNReal.toReal_zero] at ht'
  filter_upwards [ht'.eventually (ge_mem_nhds hδ)] with n hn
  exact (measureReal_mono fun ω hw ↦ mem_iUnion.mpr
    ⟨n, mem_iUnion.mpr ⟨le_rfl, hw⟩⟩).trans hn

variable [ConditionallyCompleteLinearOrderBot I] [OrderTop I]
    {𝓕 : Filtration I m} {G : Submodule ℝ (I → Ω → ℝ)}
    {X : I → Ω → ℝ} {Z : ℕ → I → Ω → ℝ} {b : ℝ}

/-- A unit payment on a non-null event cannot be covered at zero. -/
def NoCoveredEvent (𝓕 : Filtration I m) (P : Measure Ω)
    (G : Submodule ℝ (I → Ω → ℝ)) : Prop :=
  ∀ A : Set Ω, MeasurableSet A →
    Covered 𝓕 P G (A.indicator fun _ ↦ (1 : ℝ)) → P A = 0

omit [OrderTop I] [IsProbabilityMeasure P] in
lemma cauchy_after (hc : CauchyUniformInProbability P Z)
    (A : Set Ω) (s : I) (N : ℕ) :
    CauchyUniformInProbability P (fun n ↦ incrementsAfter (Z (n + N)) s
      (A.indicator fun _ ↦ (1 : ℝ))) := by
  intro ε hε δ hδ
  obtain ⟨M, hM⟩ := hc (ε / 2) (half_pos hε) δ hδ
  refine ⟨M, fun i hi j hj ↦ lt_of_le_of_lt (measure_mono ?_)
    (hM (i + N) (by omega) (j + N) (by omega))⟩
  rintro ω ⟨t, ht⟩
  by_contra h
  have hsmall (u) : |Z (i + N) u ω - Z (j + N) u ω| < ε / 2 :=
    lt_of_not_ge fun hbad ↦ h ⟨u, hbad⟩
  simp only [incrementsAfter] at ht
  by_cases ha : ω ∈ A
  · rw [indicator_of_mem ha, one_mul, one_mul, Real.norm_eq_abs] at ht
    have ht' := abs_lt.mp (hsmall t)
    have hs' := abs_lt.mp (hsmall (min t s))
    exact ht.not_gt (abs_lt.mpr ⟨by linarith, by linarith⟩)
  · rw [indicator_of_notMem ha, zero_mul, zero_mul, sub_zero, norm_zero] at ht
    exact hε.not_ge ht

variable [TopologicalSpace I] [OrderTopology I] [SecondCountableTopology I] [DenselyOrdered I]

namespace IsStableProcessSpace

lemma no_low_tail (hg : IsStableProcessSpace 𝓕 G)
    (ht : Payoff.NoSmallLoss P (G.map (LinearMap.proj ⊤)))
    (hna : NoCoveredEvent 𝓕 P G) (hz : ∀ n, Z n ∈ G) {c : ℝ}
    (hlo : ∀ n, ∀ᵐ ω ∂P, ∀ t, c ≤ Z n t ω) (hc : CauchyUniformInProbability P Z)
    (he : ∀ᵐ ω ∂P, ∃ y, Tendsto (fun n ↦ Z n ⊤ ω) atTop (𝓝 y) ∧ b ≤ y)
    (s : I) (N : ℕ) :
    P {ω | ∀ n ≥ N, Z n s ω ≤ b - 1} = 0 := by
  let A := {ω | ∀ n ≥ N, Z n s ω ≤ b - 1}
  have hm : MeasurableSet[𝓕 s] A := by
    rw [show A = ⋂ n, ⋂ (_ : N ≤ n), {ω | Z n s ω ≤ b - 1} by ext; simp [A]]
    let : MeasurableSpace Ω := 𝓕 s
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (hg.adapted _ (hz n) s).measurable measurable_const
  let Y (n : ℕ) := incrementsAfter (Z (n + N)) s (A.indicator fun _ ↦ (1 : ℝ))
  have hY (n) : Y n ∈ G := by
    apply hg.after _ (hz _) s _ (measurable_const.indicator hm)
    refine ⟨1, fun ω ↦ ?_⟩
    by_cases h : ω ∈ A <;> simp [h]
  have hcy := cauchy_after hc A s N
  refine hna A (𝓕.le s A hm) ⟨Y, min 0 (c - (b - 1)), hY, ?_, hcy,
    hg.cauchyInTransforms ht hY hcy, ?_⟩
  · intro n
    filter_upwards [hlo (n + N)] with ω hω
    intro t
    by_cases ha : ω ∈ A
    · simp only [Y, incrementsAfter, indicator_of_mem ha, one_mul]
      rcases le_total t s with h | h
      · rw [min_eq_left h, sub_self]
        exact min_le_left _ _
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans (sub_le_sub (hω t) (ha _ (Nat.le_add_left _ _)))
    · simp only [Y, incrementsAfter, indicator_of_notMem ha, zero_mul, min_le_left]
  · filter_upwards [he] with ω ⟨y, hy, hby⟩
    intro ε hε
    have hy' : Tendsto (fun n ↦ Z (n + N) ⊤ ω) atTop (𝓝 y) :=
      (tendsto_add_atTop_iff_nat N).mpr hy
    filter_upwards [hy'.eventually (le_mem_nhds (show b - ε < y by linarith))] with n hn
    by_cases ha : ω ∈ A
    · simp only [Y, incrementsAfter, indicator_of_mem ha, one_mul, min_eq_right le_top]
      linarith only [hn, ha (n + N) (Nat.le_add_left _ _)]
    · simp only [Y, incrementsAfter, indicator_of_notMem ha, zero_mul]
      linarith

omit [OrderTop I] in
/-- Stop at the first time the process has lost `a`. A path staying strictly
above `-a` is unchanged, with no restriction on its positive excursions. -/
lemma stopLoss (hg : IsStableProcessSpace 𝓕 G) (hx : X ∈ G) {a : ℝ} (ha : 0 < a) :
    ∃ Y ∈ G, (∀ t ω, -a ≤ Y t ω) ∧ (∀ t ω, Y t ω = X t ω ∨ Y t ω ≤ -a) ∧
      ∀ ω, (∀ t, -a < X t ω) → ∀ t, Y t ω = X t ω := by
  let D (t : I) (ω : Ω) := max (-X t ω) 0
  have hD : StronglyAdapted 𝓕 D := by
    intro t
    let : MeasurableSpace Ω := 𝓕 t
    exact (hg.adapted _ hx t).neg.sup stronglyMeasurable_const
  have hc (ω) : Continuous (fun t ↦ D t ω) :=
    (hg.continuous _ hx ω).neg.max continuous_const
  let τ := hittingAfter D {x | a ≤ ‖x‖} ⊥
  have ht := hD.isStoppingTime_hittingAfter_norm hc a ⊥
  have hcl : IsClosed {x : ℝ | a ≤ ‖x‖} := isClosed_le continuous_const continuous_norm
  have hh (ω t) := MathFinLib.hittingAfter_le_iff_of_isClosed hcl (hc ω) ⊥ t
  refine ⟨_, hg.stop _ hx _ ht, fun t ω ↦ ?_, fun t ω ↦ ?_, fun ω hw t ↦ ?_⟩
  · have hτ : (⊥ : I) < τ ω := by
      apply lt_of_not_ge
      intro hle
      obtain ⟨u, hu, hh'⟩ := (hh ω ⊥).mp hle
      change a ≤ ‖D u ω‖ at hh'
      simp only [D, le_bot_iff.mp hu.2, hg.start _ hx, neg_zero, max_self, norm_zero] at hh'
      exact ha.not_ge hh'
    have hu := norm_stoppedIndicator_hittingAfter_le hc ha.le t ω
    change ‖stoppedProcess (fun s ↦ {ω | ⊥ < τ ω}.indicator (D s)) τ t ω‖ ≤ a at hu
    rw [stoppedProcess_indicator_comm, indicator_of_mem hτ, Real.norm_eq_abs] at hu
    exact neg_le.mp (((le_max_left _ _).trans (le_abs_self _)).trans hu)
  · rcases le_total (t : WithTop I) (τ ω) with h | h
    · exact Or.inl (stoppedProcess_eq_of_le h)
    right
    have hu : a ≤ ‖D (τ ω).untopA ω‖ := by
      have hne : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top h
      rw [WithTop.untopA_eq_untop hne]
      exact MathFinLib.hittingAfter_mem_of_isClosed hcl (hc ω) (WithTop.coe_untop _ hne).symm
    dsimp only [D] at hu
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)] at hu
    rw [stoppedProcess, min_eq_right h]
    exact le_neg.mpr ((le_max_iff.mp hu).resolve_right ha.not_ge)
  · apply stoppedProcess_eq_of_le
    apply le_of_not_ge
    intro hu
    obtain ⟨u, _, hu'⟩ := (hh ω t).mp hu
    change a ≤ ‖D u ω‖ at hu'
    unfold D at hu'
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)] at hu'
    exact (max_lt (neg_lt.mp (hw u)) ha).not_ge hu'

/-- The terminal lower bound of a covered claim controls the loss bound
needed for its elementary approximations. -/
theorem candidate_of_covered (hg : IsStableProcessSpace 𝓕 G)
    (ht : Payoff.NoSmallLoss P (G.map (LinearMap.proj ⊤)))
    (hna : NoCoveredEvent 𝓕 P G) {f : Ω → ℝ} (hf : Measurable f)
    (hl : ∀ᵐ ω ∂P, b ≤ f ω) (h : Covered 𝓕 P G f) {a : ℝ} (ha : 0 < a)
    (hab : -a < b - 1) {r : ℝ} (hr : 0 < r) :
    ∃ X, Switching.Candidate P G a f r X := by
  obtain ⟨Y, c, hy, hlow, hc, _, he⟩ := h.uniform_limit
  have hb : ∀ᵐ ω ∂P, ∃ y, Tendsto (fun n ↦ Y n ⊤ ω) atTop (𝓝 y) ∧ b ≤ y := by
    filter_upwards [hl, he] with ω hw ⟨y, ht', hf'⟩
    exact ⟨_, ht'.tendsto_at ⊤, hw.trans hf'⟩
  let d := denseSeq I
  have hd : DenseRange d := denseRange_denseSeq _
  have hgood : ∀ᵐ ω ∂P, ∀ k N : ℕ, ¬∀ n ≥ N, Y n (d k) ω ≤ b - 1 :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun N ↦ measure_eq_zero_iff_ae_notMem.mp
      (hg.no_low_tail ht hna hy hlow hc hb (d k) N)
  choose X hx hx' _ hx'' using fun n ↦ hg.stopLoss (hy n) ha
  have hshort : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ {ω | X n ⊤ ω < f ω - r} := by
    filter_upwards [hgood, he] with ω hw ⟨y, hu, hf'⟩
    have hyy := hu.continuous (Eventually.of_forall fun n ↦
      hg.continuous _ (hy n) ω).frequently
    have hy' (t) : b - 1 ≤ y t := by
      apply hd.induction_on (p := fun t ↦ b - 1 ≤ y t) t (isClosed_le continuous_const hyy)
      intro k
      apply le_of_not_gt
      intro hyk
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((hu.tendsto_at (d k)).eventually (ge_mem_nhds hyk))
      exact hw k N hN
    have hh := Metric.tendstoUniformly_iff.mp hu (b - 1 + a) (by linarith)
    filter_upwards [hh, (hu.tendsto_at ⊤).eventually
      (le_mem_nhds (show f ω - r < y ⊤ by linarith))] with n hn hn'
    have hab' (t) : -a < Y n t ω := by
      have hdist := hn t
      rw [Real.dist_eq] at hdist
      linarith only [hy' t, (abs_lt.mp hdist).2]
    exact not_lt.mpr ((hx'' n ω hab' ⊤).symm ▸ hn' : f ω - r ≤ X n ⊤ ω)
  obtain ⟨n, hn⟩ := (eventually_small_probability (fun n ↦
    measurableSet_lt (hg.measurable (hx n) ⊤) (hf.sub measurable_const)) hshort hr).exists
  exact ⟨_, hx n, ae_of_all P (fun ω t ↦ hx' n t ω), hn⟩

end IsStableProcessSpace

end ProbabilityTheory
