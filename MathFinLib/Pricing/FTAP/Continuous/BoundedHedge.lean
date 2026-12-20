/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.NoFreeLunch
public import MathFinLib.Probability.Analysis.ShortfallBound
import Mathlib.Tactic.Linarith

/-!
# A bounded hedge at an attained upper price

For a bounded target with zero mean under a separating law, a one-sided
hedge can be upgraded to exact replication. First switch to cash when a
portfolio reaches a level above the target. Equal integrals make terminal
shortfalls small in both directions. On a subsequence this switch eventually
never occurs, so a fixed two-sided cutoff preserves the entire limiting path.

## Main definitions

* `BoundedReplication` requires a common absolute bound on the approximating gains.

## Main results

* `IsStableProcessSpace.avoiding_level` shows that the level is eventually avoided.
* `IsStableProcessSpace.boundedReplication_of_covered` upgrades a cover with no
  valuation slack to an exact bounded hedge.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]
* [C. Cuchiero and J. Teichmann, *A convergence result for the Emery topology and a variant of
  the proof of the fundamental theorem of asset pricing*][CuchieroTeichmann2015], Sections 2–3

## Tags

replication, superhedging, stopping, JEL G13, MSC 60G44
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ProbabilityTheory

variable {Ω I : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω}
  [IsProbabilityMeasure P] {G : Submodule ℝ (I → Ω → ℝ)}
  {Y Z : ℕ → I → Ω → ℝ}

/-- Preserve uniform Cauchy convergence when the paths agree off events
that eventually cease to occur almost surely. -/
lemma CauchyUniformInProbability.of_eventually_eq
    (hy : CauchyUniformInProbability P Y) {E : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (E n))
    (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E n)
    (hz : ∀ n, ∀ᵐ ω ∂P, ω ∉ E n → ∀ t, Z n t ω = Y n t ω) :
    CauchyUniformInProbability P Z := by
  intro ε hε δ hδ
  obtain ⟨N, hN⟩ := hy ε hε (δ / 2) (half_pos hδ)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_small_probability hm he
    (show 0 < δ / 4 by linarith))
  refine ⟨max N M, fun i hi j hj ↦ ?_⟩
  obtain ⟨hi, hi'⟩ := max_le_iff.mp hi
  obtain ⟨hj, hj'⟩ := max_le_iff.mp hj
  let D := {ω | ∃ t, ε ≤ ‖Y i t ω - Y j t ω‖}
  have hd : P.real (D ∪ (E i ∪ E j)) < δ := by
    refine lt_of_le_of_lt (measureReal_union_le _ _) ?_
    have hD : P.real D < δ / 2 :=
      (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top P _)).mp (hN i hi j hj)
    linarith only [hD, measureReal_union_le (μ := P) (E i) (E j), hM i hi', hM j hj']
  refine lt_of_le_of_lt (measure_mono_ae ?_)
    ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top P _)).mpr hd)
  filter_upwards [hz i, hz j] with ω hzi hzj
  rintro ⟨t, ht⟩
  by_cases h : ω ∈ E i ∪ E j
  · exact Or.inr h
  rw [hzi (fun hi ↦ h (Or.inl hi)) t, hzj (fun hj ↦ h (Or.inr hj)) t] at ht
  exact Or.inl ⟨t, ht⟩

variable [ConditionallyCompleteLinearOrderBot I] [OrderTop I] {𝓕 : Filtration I m}

/-- Exact terminal delivery by a single sequence of elementary gains with a
common absolute wealth bound. A continuous limit path is obtained almost surely
when the underlying space consists of continuous processes. -/
def BoundedReplication (𝓕 : Filtration I m) (P : Measure Ω)
    (G : Submodule ℝ (I → Ω → ℝ)) (f : Ω → ℝ) : Prop :=
  ∃ (Z : ℕ → I → Ω → ℝ) (a : ℝ), (∀ n, Z n ∈ G) ∧
    (∀ n t ω, ‖Z n t ω‖ ≤ a) ∧ CauchyUniformInProbability P Z ∧
    CauchyInTransforms 𝓕 P Z ∧
    ∀ᵐ ω ∂P, ∃ y, TendstoUniformly (fun n t ↦ Z n t ω) y atTop ∧ y ⊤ = f ω

omit [IsProbabilityMeasure P] in
/-- An exact hedge is unchanged by an almost sure modification of the claim. -/
lemma BoundedReplication.congr {G : Submodule ℝ (I → Ω → ℝ)} {f g : Ω → ℝ}
    (h : BoundedReplication 𝓕 P G f) (he : f =ᵐ[P] g) : BoundedReplication 𝓕 P G g := by
  obtain ⟨Z, b, hz, hb, hu, ht, hlim⟩ := h
  refine ⟨Z, b, hz, hb, hu, ht, ?_⟩
  filter_upwards [hlim, he] with ω ⟨y, hy, hω⟩ hw
  exact ⟨y, hy, hω.trans hw⟩

variable [TopologicalSpace I]

namespace IsStableProcessSpace

omit [IsProbabilityMeasure P] in
lemma integrable_terminal [IsProbabilityMeasure Q]
    (hg : IsStableProcessSpace 𝓕 G) {X : I → Ω → ℝ} (hX : X ∈ G) :
    Integrable (X ⊤) Q := by
  obtain ⟨C, hC⟩ := hg.bound _ hX
  exact Integrable.of_bound (hg.measurable hX ⊤).aestronglyMeasurable C (ae_of_all _ (hC _))

variable [OrderTopology I] [SecondCountableTopology I] [DenselyOrdered I]

omit [IsProbabilityMeasure P] [DenselyOrdered I] in
/-- An attained mean eliminates terminal surplus and prevents visits to a
fixed high level along a subsequence. -/
lemma avoiding_level [IsProbabilityMeasure Q] (hg : IsStableProcessSpace 𝓕 G)
    (hqp : Q ≪ P) (hpq : P ≪ Q) (hQ : ∀ g ∈ terminalSpace P G, ∫ ω, g ω ∂Q = 0)
    {g : Ω → ℝ} (hgi : Integrable g Q) (hge : ∫ ω, g ω ∂Q = 0)
    {a b : ℝ} (ha : 0 < a) (hga : ∀ᵐ ω ∂P, g ω < a)
    (hy : ∀ n, Y n ∈ G) (hb : ∀ n, ∀ᵐ ω ∂P, ∀ t, b ≤ Y n t ω)
    (hl : ∀ᵐ ω ∂P, ∃ y, TendstoUniformly (fun n t ↦ Y n t ω) y atTop ∧ g ω ≤ y ⊤) :
    ∃ (φ : ℕ → ℕ) (E : ℕ → Set Ω), StrictMono φ ∧ (∀ n, MeasurableSet (E n)) ∧
      (∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E n) ∧
      (∀ n ω, ω ∉ E n → ∀ t, Y (φ n) t ω < a) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y (φ n) ⊤ ω) atTop (𝓝 (g ω)) := by
  choose W hw hs using fun n ↦ hg.switch (hy n) G.zero_mem ha
  have hc (n) (ω) : (W n ⊤ ω = Y n ⊤ ω ∧ ∀ t, Y n t ω < a) ∨ a ≤ W n ⊤ ω := by
    simpa using hs n ⊤ ω
  have hm : TendstoInMeasure Q (fun n ↦ W n ⊤) atTop g := by
    refine tendstoInMeasure_of_integral_eq_of_shortfall (fun n ↦ hg.integrable_terminal (hw n))
      hgi (fun n ↦ (hg.integral_terminal_eq_zero hqp hQ (hw n)).trans hge.symm)
      (integrable_const (a - min b a)) (fun n ↦ hqp.ae_le ?_) (hqp.ae_le ?_)
    · filter_upwards [hga, hb n] with ω hω h
      rcases hc n ω with ⟨he, _⟩ | he
      · exact sub_le_sub hω.le (he.symm ▸ (min_le_left b a).trans (h _))
      · exact sub_le_sub hω.le ((min_le_right b a).trans he)
    · filter_upwards [hl, hga] with ω ⟨y, hy', h⟩ hω
      intro ε hε
      filter_upwards [(hy'.tendsto_at ⊤).eventually
        (le_mem_nhds (show g ω - ε < y ⊤ by linarith))] with n hn
      rcases hc n ω with ⟨he, _⟩ | he
      · exact he.symm ▸ hn
      · exact (sub_le_self (g ω) hε.le).trans (hω.le.trans he)
  obtain ⟨φ, hφ, he⟩ := hm.exists_seq_tendsto_ae
  have hl' := hpq.ae_le he
  let E (n : ℕ) := {ω | a ≤ W (φ n) ⊤ ω}
  have hE : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E n := by
    filter_upwards [hl', hga] with ω h hω
    exact (h.eventually (gt_mem_nhds hω)).mono fun _ hn ↦ hn.not_ge
  refine ⟨φ, E, hφ, fun n ↦ measurableSet_le measurable_const (hg.measurable (hw _) _),
    hE, fun n ω hn ↦ ((hc _ ω).resolve_right hn).2, ?_⟩
  filter_upwards [hl', hE] with ω h hω
  exact h.congr' (hω.mono fun n hn ↦ ((hc (φ n) ω).resolve_right hn).1)

/-- If a dominated claim has zero mean under a separating probability, a
sequence with one common absolute wealth bound replicates it exactly. -/
theorem boundedReplication_of_covered [IsProbabilityMeasure Q]
    (hg : IsStableProcessSpace 𝓕 G)
    (hqp : Q ≪ P) (hpq : P ≪ Q) (hQ : ∀ x ∈ terminalSpace P G, ∫ ω, x ω ∂Q = 0)
    {g : Ω → ℝ} (hgi : Integrable g Q) (hge : ∫ ω, g ω ∂Q = 0)
    {a : ℝ} (ha : 0 < a) (hga : ∀ᵐ ω ∂P, g ω < a) (h : Covered 𝓕 P G g) :
    BoundedReplication 𝓕 P G g := by
  have hn := hg.exists_equivalent_probability_iff_noFreeLunchVanishingRisk.mp
    ⟨Q, inferInstance, hqp, hpq, hQ⟩
  obtain ⟨Y, b, hy, hb, hc, _, hl⟩ := h.uniform_limit
  obtain ⟨φ, E, hφ, hm, he, hlt, ht⟩ :=
    hg.avoiding_level hqp hpq hQ hgi hge ha hga hy hb hl
  let R := max a (1 - b)
  have hR : 0 < R := ha.trans_le (le_max_left _ _)
  choose Z hz hbound hsame using fun n ↦ hg.cutoff (hy (φ n)) hR
  have hi (n) (ω) (hw : ∀ t, b ≤ Y (φ n) t ω) (hn : ω ∉ E n) :
      ∀ t, Z n t ω = Y (φ n) t ω := by
    apply hsame
    intro t
    rw [Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith only [show 1 - b ≤ R from le_max_right _ _, hw t],
      (hlt n ω hn t).trans_le (le_max_left _ _)⟩
  have hc' : CauchyUniformInProbability P (Y ∘ φ) := by
    intro ε hε δ hδ
    obtain ⟨N, hN⟩ := hc ε hε δ hδ
    exact ⟨N, fun i hi j hj ↦ hN _ (hi.trans (hφ.id_le i)) _ (hj.trans (hφ.id_le j))⟩
  have hz' : CauchyUniformInProbability P Z := hc'.of_eventually_eq hm he
    (fun n ↦ (hb (φ n)).mono fun ω hω ↦ hi n ω hω)
  refine ⟨Z, R, hz, hbound, hz', hg.cauchyInTransforms (hn.noSmallLoss hg) hz hz', ?_⟩
  filter_upwards [hl, ht, he, ae_all_iff.mpr hb] with ω ⟨y, hy', _⟩ h ht' hw
  refine ⟨y, Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_,
    tendsto_nhds_unique ((hy'.tendsto_at ⊤).comp hφ.tendsto_atTop) h⟩
  filter_upwards [ht', hφ.tendsto_atTop.eventually (Metric.tendstoUniformly_iff.mp hy' ε hε)]
    with n hn hw'
  intro t
  rw [hi n ω (hw _) hn t]
  exact hw' t

end IsStableProcessSpace

end ProbabilityTheory
