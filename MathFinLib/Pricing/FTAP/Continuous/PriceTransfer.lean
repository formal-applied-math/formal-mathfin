/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.BoundedHedge
public import MathFinLib.Probability.Analysis.MomentDensity
import MathFinLib.Probability.Martingales.LocalisationInMeasure

/-!
# From approximation in one law to admissible hedges

Under an equivalent separating probability, cash and terminal trading gains
approximating a claim bounded below in `L¹` give a hedge at its expectation. Stop
each approximating gain at a common floor below the centered payoff.
Stopping cannot increase the positive part of its terminal error. The
errors have mean zero, so their `L¹` norms cannot increase either. This
gives a sequence with a common loss bound. Passing to a subsequence and
using closedness gives coverage. For a bounded payoff the hedge can be bounded too.

## Main results

* `IsStableProcessSpace.stopLoss_integral_le` contracts the mean absolute error.
* `IsStableProcessSpace.covered_of_mem_closure_momentSpan` covers claims bounded below.
* `IsStableProcessSpace.boundedReplication_of_mem_closure_momentSpan` upgrades
  approximation in one law to a uniformly bounded hedge.

## References

* [F. Delbaen and W. Schachermayer, *The Mathematics of Arbitrage*][DelbaenSchachermayer]
* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]
* [J. Jacod and M. Yor, *Étude des solutions extrémales et représentation intégrale des
  solutions pour certains problèmes de martingales*][JacodYor1977]

## Tags

martingale representation, bounded replication, stopping time, JEL G13, MSC 60G44
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory.IsStableProcessSpace

variable {Ω I J : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrderBot I]
    [OrderTop I] [TopologicalSpace I] {𝓕 : Filtration I m}
    {G : Submodule ℝ (I → Ω → ℝ)} {P Q : Measure Ω} [IsProbabilityMeasure Q]
    {Y : J → Ω → ℝ} {f : Ω → ℝ}

omit [TopologicalSpace I] in
/-- A finite combination of cash and test payoffs can be written as
cash plus the terminal value of one trading process. -/
lemma exists_gain_of_mem_momentSpan (hy : ∀ j, ∃ X ∈ G, X ⊤ = Y j)
    {u : Lp ℝ 1 Q} (hu : u ∈ momentSpan Q Y) :
    ∃ (a : ℝ) (X : I → Ω → ℝ), X ∈ G ∧ u =ᵐ[Q] fun ω ↦ a + X ⊤ ω := by
  unfold momentSpan at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    rcases hu with rfl | ⟨j, hj⟩
    · exact ⟨1, 0, G.zero_mem, by simpa using! Lp.coeFn_const 1 Q (1 : ℝ)⟩
    · obtain ⟨X, hx, he⟩ := hy j
      exact ⟨0, X, hx, by simpa only [zero_add, he] using hj⟩
  | zero => exact ⟨0, 0, G.zero_mem, by simpa using! Lp.coeFn_zero ℝ 1 Q⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨a, X, hx, he⟩ := ihx
    obtain ⟨b, Z, hz, he'⟩ := ihy
    refine ⟨a + b, X + Z, G.add_mem hx hz, ?_⟩
    filter_upwards [Lp.coeFn_add x y, he, he'] with ω h h₁ h₂
    simp only [h, Pi.add_apply, h₁, h₂, add_add_add_comm]
  | smul a x _ ih =>
    obtain ⟨b, X, hx, he⟩ := ih
    refine ⟨a * b, a • X, G.smul_mem a hx, ?_⟩
    filter_upwards [Lp.coeFn_smul a x, he] with ω h h'
    simp only [h, Pi.smul_apply, h', smul_eq_mul, mul_add]

omit [TopologicalSpace I] in
/-- Replacing the initial cash by the claim's mean costs at most
a factor two in the mean absolute error. -/
lemma integral_centered_error_le (hfi : Integrable f Q) {X : I → Ω → ℝ}
    (hi : Integrable (X ⊤) Q) (hz : ∫ ω, X ⊤ ω ∂Q = 0)
    {v u : Lp ℝ 1 Q} {a : ℝ} (hv : v =ᵐ[Q] f)
    (hu : u =ᵐ[Q] fun ω ↦ a + X ⊤ ω) :
    (∫ ω, ‖X ⊤ ω - (f ω - ∫ ω, f ω ∂Q)‖ ∂Q) ≤ 2 * ‖u - v‖ := by
  let c := ∫ ω, f ω ∂Q
  let e (ω) := a + X ⊤ ω - f ω
  have he : Integrable e Q := ((integrable_const a).add hi).sub hfi
  have hnorm : ‖u - v‖ = ∫ ω, ‖e ω‖ ∂Q := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u v, hu, hv] with ω h h₁ h₂
    rw [h, Pi.sub_apply, h₁, h₂]
  have hmean : ‖a - c‖ ≤ ∫ ω, ‖e ω‖ ∂Q := by
    refine le_trans (le_of_eq ?_) (norm_integral_le_integral_norm e)
    unfold e c
    have hi' : Integrable (fun ω ↦ a + X ⊤ ω) Q := (integrable_const a).add hi
    rw [integral_sub hi' hfi,
      integral_add (integrable_const a) hi, hz, integral_const, probReal_univ, one_smul, add_zero]
  rw [hnorm, two_mul]
  refine le_trans ?_ (add_le_add le_rfl hmean)
  rw [← show (∫ _ : Ω, ‖a - c‖ ∂Q) = ‖a - c‖ by simp, ← integral_add he.norm (integrable_const _)]
  refine integral_mono (hi.sub (hfi.sub (integrable_const c))).norm
    (he.norm.add (integrable_const _)) fun ω ↦ ?_
  change ‖X ⊤ ω - (f ω - c)‖ ≤ ‖e ω‖ + ‖a - c‖
  rw [show X ⊤ ω - (f ω - c) = e ω - (a - c) by unfold e; abel]
  exact norm_sub_le _ _

variable [OrderTopology I] [SecondCountableTopology I] [DenselyOrdered I]

/-- **Stopping at a lower bound contracts the error.** When both terminal
gains are fair and the claim stays above the floor, stopping at that floor
can only remove positive surplus. -/
lemma stopLoss_integral_le (hg : IsStableProcessSpace 𝓕 G) {X : I → Ω → ℝ}
    (hx : X ∈ G) (hz : ∀ Z ∈ G, ∫ ω, Z ⊤ ω ∂Q = 0)
    (hfi : Integrable f Q) (hfz : ∫ ω, f ω ∂Q = 0)
    {a : ℝ} (ha : 0 < a) (hf : ∀ᵐ ω ∂Q, -a ≤ f ω) :
    ∃ Z ∈ G, (∀ t ω, -a ≤ Z t ω) ∧
      (∫ ω, ‖Z ⊤ ω - f ω‖ ∂Q) ≤ ∫ ω, ‖X ⊤ ω - f ω‖ ∂Q := by
  obtain ⟨Z, hZ, hl, he, _⟩ := hg.stopLoss hx ha
  have hi (Y) (hy : Y ∈ G) : Integrable (fun ω ↦ Y ⊤ ω - f ω) Q :=
    (hg.integrable_terminal hy).sub hfi
  have heq (Y) (hy : Y ∈ G) :
      (∫ ω, ‖Y ⊤ ω - f ω‖ + (Y ⊤ ω - f ω) ∂Q) = ∫ ω, ‖Y ⊤ ω - f ω‖ ∂Q := by
    rw [integral_add (hi Y hy).norm (hi Y hy), integral_sub (hg.integrable_terminal hy) hfi,
      hz _ hy, hfz, sub_zero, add_zero]
  refine ⟨Z, hZ, hl, ?_⟩
  rw [← heq _ hZ, ← heq _ hx]
  refine integral_mono_ae ((hi Z hZ).norm.add (hi Z hZ)) ((hi X hx).norm.add (hi X hx)) ?_
  filter_upwards [hf] with ω hω
  rcases he ⊤ ω with h | h
  · exact le_of_eq (by rw [h])
  · rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (h.trans hω)), neg_add_cancel]
    rw [Real.norm_eq_abs]
    linarith only [neg_le_abs (X ⊤ ω - f ω)]

/-- Approximate the centered claim with a common lower bound on all the paths.
The error estimate is under the separating law, so no moments of the change of
measure are needed. -/
lemma exists_lower_bounded_approximation (hg : IsStableProcessSpace 𝓕 G)
    (hz : ∀ Z ∈ G, ∫ ω, Z ⊤ ω ∂Q = 0) (hy : ∀ j, ∃ X ∈ G, X ⊤ = Y j)
    (hfi : Integrable f Q) {v : Lp ℝ 1 Q} (hv : v =ᵐ[Q] f)
    (hd : v ∈ closure (momentSpan Q Y : Set (Lp ℝ 1 Q)))
    {a : ℝ} (ha : 0 < a) (hf : ∀ᵐ ω ∂Q, -a ≤ f ω - ∫ ω, f ω ∂Q) :
    ∃ Z : ℕ → I → Ω → ℝ, (∀ n, Z n ∈ G) ∧ (∀ n t ω, -a ≤ Z n t ω) ∧
      ∀ᵐ ω ∂Q, Tendsto (fun n ↦ Z n ⊤ ω) atTop (𝓝 (f ω - ∫ ω, f ω ∂Q)) := by
  let c := ∫ ω, f ω ∂Q
  let g (ω) := f ω - c
  have hi : Integrable g Q := hfi.sub (integrable_const _)
  have he : ∫ ω, g ω ∂Q = 0 := by
    unfold g
    rw [integral_sub hfi (integrable_const c), integral_const, probReal_univ, one_smul]
    exact sub_self _
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hd
  have happrox (n : ℕ) : ∃ Z ∈ G, (∀ t ω, -a ≤ Z t ω) ∧
      (∫ ω, ‖Z ⊤ ω - g ω‖ ∂Q) ≤ 2 * ‖u n - v‖ := by
    obtain ⟨b, X, hx, he'⟩ := exists_gain_of_mem_momentSpan hy (hu n)
    obtain ⟨Z, hz', hl, hle⟩ := hg.stopLoss_integral_le hx hz hi he ha hf
    exact ⟨Z, hz', hl, hle.trans (integral_centered_error_le hfi (hg.integrable_terminal hx)
      (hz _ hx) hv he')⟩
  choose Z hZ hl he' using happrox
  have ht : TendstoInMeasure Q (fun n ↦ Z n ⊤) atTop g := by
    apply MathFinLib.LocalisationInMeasure.tendstoInMeasure_of_tendsto_integral_norm
      (fun n ↦ (hg.integrable_terminal (hZ n)).sub hi)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) he'
    simpa using (hlim.sub (tendsto_const_nhds (x := v))).norm.const_mul 2
  obtain ⟨φ, _, hφ⟩ := ht.exists_seq_tendsto_ae
  exact ⟨Z ∘ φ, fun n ↦ hZ _, fun _ ↦ hl _, hφ⟩

variable [IsProbabilityMeasure P]

/-- Under an equivalent separating law, approximation in `L¹` of a claim
bounded below gives coverage at that law's expectation. -/
theorem covered_of_mem_closure_momentSpan (hg : IsStableProcessSpace 𝓕 G)
    (hqp : Q ≪ P) (hpq : P ≪ Q) (hQ : ∀ g ∈ terminalSpace P G, ∫ ω, g ω ∂Q = 0)
    (hy : ∀ j, ∃ X ∈ G, X ⊤ = Y j) {b : ℝ} (hb : ∀ᵐ ω ∂P, b ≤ f ω)
    {v : Lp ℝ 1 Q} (hv : v =ᵐ[Q] f) (hd : v ∈ closure (momentSpan Q Y : Set (Lp ℝ 1 Q))) :
    Covered 𝓕 P G (fun ω ↦ f ω - ∫ ω, f ω ∂Q) := by
  have hn := hg.exists_equivalent_probability_iff_noFreeLunchVanishingRisk.mp
    ⟨Q, inferInstance, hqp, hpq, hQ⟩
  let c := ∫ ω, f ω ∂Q
  let a := |b - c| + 1
  have ha : 0 < a := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  have hl : ∀ᵐ ω ∂Q, -a ≤ f ω - c := by
    filter_upwards [hqp.ae_le hb] with ω hω
    unfold a
    linarith only [hω, neg_abs_le (b - c)]
  obtain ⟨Z, hz, hbound, he⟩ := hg.exists_lower_bounded_approximation
    (fun _ hx ↦ hg.integral_terminal_eq_zero hqp hQ hx) hy
    ((L1.integrable_coeFn v).congr hv) hv hd ha hl
  have he' : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ⊤ ω) atTop (𝓝 (v ω - c)) := by
    filter_upwards [hpq.ae_le he, hpq.ae_eq hv] with ω hω hw
    rw [hw]
    exact hω
  have hh := hg.covered_of_tendsto (hn.noSmallLoss hg) hn.noCoveredEvent
    (u := fun n ↦ Z n ⊤) (f := fun ω ↦ v ω - c) (b := -a)
    (fun n ↦ hg.measurable (hz n) ⊤)
    ((Lp.stronglyMeasurable v).measurable.sub measurable_const)
    (fun n ↦ hg.covered_of_le (hz n) (ae_of_all _ fun _ ↦ le_rfl))
    (fun n ↦ ae_of_all _ (hbound n ⊤)) he'
  exact hh.mono ((hpq.ae_eq hv).mono fun _ hω ↦ (congrArg (· - c) hω.symm).le)

/-- **From approximation under one law to exact replication.** If cash and
elementary gains approximate a bounded claim under one equivalent separating law,
a uniformly bounded hedge delivers it at that law's valuation. -/
theorem boundedReplication_of_mem_closure_momentSpan (hg : IsStableProcessSpace 𝓕 G)
    (hqp : Q ≪ P) (hpq : P ≪ Q) (hQ : ∀ g ∈ terminalSpace P G, ∫ ω, g ω ∂Q = 0)
    (hy : ∀ j, ∃ X ∈ G, X ⊤ = Y j) (hf : MemLp f ∞ P)
    {v : Lp ℝ 1 Q} (hv : v =ᵐ[Q] f) (hd : v ∈ closure (momentSpan Q Y : Set (Lp ℝ 1 Q))) :
    BoundedReplication 𝓕 P G (fun ω ↦ f ω - ∫ ω, f ω ∂Q) := by
  let c := ∫ ω, f ω ∂Q
  have hi := hf.integrable_of_ac_top hqp
  have hb := ae_le_lpNorm_exponent_top hf
  refine hg.boundedReplication_of_covered hqp hpq hQ (hi.sub (integrable_const c))
    ((hf.integral_sub_const_of_ac hqp c).trans (sub_self _))
    (show 0 < lpNorm f ∞ P + |c| + 1 from
      add_pos_of_nonneg_of_pos (add_nonneg lpNorm_nonneg (abs_nonneg c)) one_pos) ?_ ?_
  · filter_upwards [hb] with ω hω
    change f ω - c < _
    linarith only [neg_le_abs c, (le_abs_self (f ω)).trans hω]
  · exact hg.covered_of_mem_closure_momentSpan hqp hpq hQ hy
      (hb.mono fun _ hω ↦ (abs_le.mp hω).1) hv hd

end ProbabilityTheory.IsStableProcessSpace
