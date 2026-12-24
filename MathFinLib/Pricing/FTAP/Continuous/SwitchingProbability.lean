/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.SwitchingCost
public import MathFinLib.Pricing.FTAP.Continuous.TradingTransform

import Mathlib.Tactic.Ring

/-!
# Selecting a uniformly Cauchy sequence by switching

Suppose simple processes with a common lower bound can approximate a claim
from below with arbitrarily small probability of shortfall. For each tolerance
choose an approximate minimizer of the expected reciprocal loss. Replacing two
candidates by their midpoint or switching between them doubles the tolerance
at worst. Near optimality then makes a large discrepancy unlikely at *any*
time. This argument needs neither a change of law nor a decomposition of the
processes.

## Main definitions

* `Switching.Candidate` bounds losses at all times and the probability of terminal shortfall.

## Main results

* `Switching.probability_gap_lt_of_switch` controls the chance of a path discrepancy.
* `Switching.exists_cauchy_candidates` selects gains Cauchy uniformly in probability.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]
* [Y. M. Kabanov, *On the FTAP of Kreps–Delbaen–Schachermayer*][Kabanov1997],
  Theorem 1.2 and Lemma 3.2 for the admissible-process setting and the switching argument.
* [C. Cuchiero and J. Teichmann, *A convergence result for the Emery topology and a variant of
  the proof of the fundamental theorem of asset pricing*][CuchieroTeichmann2015], Sections 2–3

## Tags

switching, bounded risk, shortfall, JEL G13, MSC 60G44
-/

@[expose] public section

open MeasureTheory Set Filter

namespace ProbabilityTheory.Switching

variable {Ω I : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrderBot I]
    [OrderTop I] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Submodule ℝ (I → Ω → ℝ)} {X Y Z : I → Ω → ℝ}
    {f : Ω → ℝ} {a r s ε δ η ρ L : ℝ}

/-- A candidate for covering `f`. The bound on losses is common across all
dates. The tolerance measures both the size and probability of a shortfall. -/
structure Candidate (P : Measure Ω) (G : Submodule ℝ (I → Ω → ℝ))
    (a : ℝ) (f : Ω → ℝ) (r : ℝ) (X : I → Ω → ℝ) : Prop where
  /-- Membership in the given process space. -/
  mem : X ∈ G
  /-- Common lower bound. -/
  lower : ∀ᵐ ω ∂P, ∀ t, -a ≤ X t ω
  /-- Small terminal shortfall with high probability. -/
  shortfall : P.real {ω | X ⊤ ω < f ω - r} ≤ r

lemma Candidate.mono (hx : Candidate P G a f r X) (hrs : r ≤ s) :
    Candidate P G a f s X :=
  ⟨hx.mem, hx.lower, le_trans (measureReal_mono fun _ hw ↦
    lt_of_lt_of_le hw (sub_le_sub_left hrs _)) (hx.shortfall.trans hrs)⟩

lemma Candidate.combine (hx : Candidate P G a f r X)
    (hy : Candidate P G a f r Y) (hz : Z ∈ G) (h : ∀ t ω, min (X t ω) (Y t ω) ≤ Z t ω) :
    Candidate P G a f (2 * r) Z := by
  have hr : 0 ≤ r := measureReal_nonneg.trans hx.shortfall
  refine ⟨hz, ?_, ?_⟩
  · filter_upwards [hx.lower, hy.lower] with ω hω hω'
    exact fun t ↦ (le_min (hω t) (hω' t)).trans (h t ω)
  · rw [two_mul]
    refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
      (add_le_add hx.shortfall hy.shortfall))
    intro ω hω
    change Z ⊤ ω < f ω - (r + r) at hω
    change X ⊤ ω < f ω - r ∨ Y ⊤ ω < f ω - r
    apply min_lt_iff.mp
    exact (h _ _).trans_lt (lt_of_lt_of_le hω (sub_le_sub_left (le_add_of_nonneg_right hr) _))

lemma cost_to_probability {p c : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hρ : 2 * (η + 1) * ρ = η ^ 2) (he : 4 * η = c * δ)
    {u v w z : ℝ} (hu : u ≤ L + ρ) (hv : v ≤ L + ρ) (hw : L - ρ ≤ w)
    (hz : L - ρ ≤ z) (h : η * (z + p * c) + w ≤ η * u + η ^ 2 + (u + v) / 2) :
    p ≤ δ / 2 := by
  have hp : η * (p * c) ≤ 2 * η ^ 2 := by
    linarith only [h, hu, hv, hw, hρ, mul_le_mul_of_nonneg_left hu hη.le,
      mul_le_mul_of_nonneg_left hz hη.le]
  apply le_of_mul_le_mul_left _ (mul_pos hη hc)
  linarith only [hp, congrArg (η * ·) he]

variable [TopologicalSpace I] {𝓕 : Filtration I m}

lemma probability_gap_lt_of_switch (hg : IsStableProcessSpace 𝓕 G)
    (hx : Candidate P G a f r X) (hy : Candidate P G a f r Y) (hz : Z ∈ G)
    (hs : ∀ t ω, (Z t ω = X t ω ∧ ∀ u ≤ t, X u ω - Y u ω < ε) ∨
      Y t ω + ε ≤ Z t ω)
    (hε : 0 < ε) {R : ℝ} (hc : 0 < reduction a R ε) (hη : 0 < η)
    (hρ : 2 * (η + 1) * ρ = η ^ 2) (he : 4 * η = reduction a R ε * δ)
    (hu : cost P a (X ⊤) ≤ L + ρ) (hv : cost P a (Y ⊤) ≤ L + ρ)
    (hl : ∀ V, Candidate P G a f (2 * r) V → L - ρ ≤ cost P a (V ⊤))
    (ht : P.real {ω | R ≤ Y ⊤ ω} < δ / 2) :
    P.real {ω | ∃ t, ε ≤ X t ω - Y t ω} < δ := by
  have hw := hl ((2 : ℝ)⁻¹ • (X + Y)) (hx.combine hy
    (G.smul_mem _ (G.add_mem hx.mem hy.mem)) (by
      intro t ω
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, ← div_eq_inv_mul]
      linarith only [min_le_left (X t ω) (Y t ω), min_le_right (X t ω) (Y t ω)]))
  have hm := hl Z (hx.combine hy hz (by
    intro t ω
    rcases hs t ω with h | h
    · exact (min_le_left _ _).trans h.1.ge
    · exact (min_le_right _ _).trans ((le_add_of_nonneg_right hε.le).trans h)))
  have hcmp := cost_comparison (hg.measurable hx.mem ⊤) (hg.measurable hy.mem ⊤)
    (hg.measurable hz ⊤) (hx.lower.mono fun _ h ↦ h ⊤)
    (hy.lower.mono fun _ h ↦ h ⊤) hε hη (fun ω ↦ (hs ⊤ ω).imp_left And.left) R
  have hw' : L - ρ ≤ cost P a (fun ω ↦ (X ⊤ ω + Y ⊤ ω) / 2) := by
    have heq : ((2 : ℝ)⁻¹ • (X + Y)) ⊤ = (fun ω ↦ (X ⊤ ω + Y ⊤ ω) / 2) := by
      ext
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, div_eq_inv_mul]
    rwa [heq] at hw
  have hbound := cost_to_probability hc hη hρ he hu hv hw' hm hcmp
  refine lt_of_le_of_lt (measureReal_mono ?_) ((measureReal_union_le _ _).trans_lt
    ((add_lt_add_of_le_of_lt hbound ht).trans_eq (add_halves δ)))
  rintro ω ⟨t, ht'⟩
  rcases hs ⊤ ω with h | h
  · exact ((h.2 t le_top).not_ge ht').elim
  · exact (le_total (Y ⊤ ω) R).imp_left (fun hy' ↦ ⟨h, hy'⟩)

variable [OrderTopology I] [SecondCountableTopology I]

lemma exists_tolerance_probability_gap_lt (hg : IsStableProcessSpace 𝓕 G)
    (ht : Payoff.NoSmallLoss P (PointedCone.ofSubmodule (G.map (LinearMap.proj ⊤))))
    (ha : 0 < a) (hε : 0 < ε) (hδ : 0 < δ)
    (hl : ∀ ρ : ℝ, 0 < ρ → ∃ r : ℝ, 0 < r ∧
      ∀ V, Candidate P G a f r V → L - ρ ≤ cost P a (V ⊤)) :
    ∃ r : ℝ, 0 < r ∧ ∀ X Y, Candidate P G a f r X → Candidate P G a f r Y →
      cost P a (X ⊤) ≤ L + r → cost P a (Y ⊤) ≤ L + r →
      P.real {ω | ∃ t, ε ≤ X t ω - Y t ω} < δ := by
  obtain ⟨R, hR, htail⟩ := ht.bounded_in_probability
    (fun x hx ↦ (hg.measurable_proj ⊤ x hx).aestronglyMeasurable) a (half_pos hδ)
  have hc : 0 < reduction a R ε := by unfold reduction; positivity
  let η := reduction a R ε * δ / 4
  have hη : 0 < η := by unfold η; positivity
  let ρ := η ^ 2 / (2 * (η + 1))
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨s, hs, hlow⟩ := hl ρ hρ
  let r := min ρ (s / 2)
  have hr : r ≤ ρ := min_le_left _ _
  have hrs : 2 * r ≤ s := by linarith only [show r ≤ s / 2 from min_le_right _ _]
  refine ⟨r, lt_min hρ (half_pos hs), fun X Y hx hy hx' hy' ↦ ?_⟩
  obtain ⟨Z, hz, hsw⟩ := hg.switch hx.mem hy.mem hε
  exact probability_gap_lt_of_switch hg hx hy hz hsw hε hc hη
    (by unfold ρ; exact mul_div_cancel₀ _ (by positivity))
    (by unfold η; ring) (hx'.trans (by gcongr)) (hy'.trans (by gcongr))
    (fun V hv ↦ hlow V (hv.mono hrs))
    (htail _ ⟨Y, hy.mem, rfl⟩ (hy.lower.mono fun _ h ↦ h ⊤))

/-- Choose candidates with geometrically decreasing shortfall probabilities
that are uniformly Cauchy in probability over the whole time interval. -/
theorem exists_cauchy_candidates (hg : IsStableProcessSpace 𝓕 G)
    (ht : Payoff.NoSmallLoss P (PointedCone.ofSubmodule (G.map (LinearMap.proj ⊤))))
    (ha : 0 < a) (hf : ∀ r : ℝ, 0 < r → ∃ X, Candidate P G a f r X) :
    ∃ Z : ℕ → I → Ω → ℝ, (∀ n, Candidate P G a f ((1 / 2) ^ n) (Z n)) ∧
      CauchyUniformInProbability P Z := by
  let B := {b : ℝ | ∃ r : ℝ, 0 < r ∧ ∀ X, Candidate P G a f r X → b ≤ cost P a (X ⊤)}
  have hcost (r : ℝ) (X) (hx : Candidate P G a f r X) : cost P a (X ⊤) ∈ Icc 0 1 :=
    cost_mem (hg.measurable hx.mem ⊤) (hx.lower.mono fun _ h ↦ h ⊤)
  have hB : B.Nonempty := ⟨0, 1, zero_lt_one, fun X hx ↦ (hcost 1 X hx).1⟩
  have hbd : BddAbove B := by
    refine ⟨1, ?_⟩
    rintro b ⟨r, hr, he⟩
    obtain ⟨X, hx⟩ := hf r hr
    exact (he X hx).trans (hcost _ X hx).2
  have hlow (ρ : ℝ) (hρ : 0 < ρ) : ∃ r : ℝ, 0 < r ∧
      ∀ V, Candidate P G a f r V → sSup B - ρ ≤ cost P a (V ⊤) := by
    obtain ⟨b, ⟨r, hr, he⟩, hb⟩ := exists_lt_of_lt_csSup hB (sub_lt_self (sSup B) hρ)
    exact ⟨r, hr, fun V hV ↦ hb.le.trans (he V hV)⟩
  have hex (n : ℕ) : ∃ X, Candidate P G a f ((1 / 2) ^ n) X ∧
      cost P a (X ⊤) ≤ sSup B + (1 / 2) ^ n := by
    by_contra! h
    have hm : sSup B + (1 / 2) ^ n ∈ B :=
      ⟨_, by positivity, fun X hx ↦ (h X hx).le⟩
    exact (lt_add_of_pos_right (sSup B) (by positivity)).not_ge (le_csSup hbd hm)
  choose Z hz hz' using hex
  refine ⟨Z, hz, fun ε hε δ hδ ↦ ?_⟩
  obtain ⟨r, hr, he⟩ := exists_tolerance_probability_gap_lt hg ht ha hε (half_pos hδ) hlow
  have hr' : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ^ n ≤ r :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).eventually
      (ge_mem_nhds hr)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hr'
  have hh (i j : ℕ) (hi : N ≤ i) (hj : N ≤ j) :=
    he _ _ ((hz i).mono (hN i hi)) ((hz j).mono (hN j hj))
      ((hz' i).trans (add_le_add le_rfl (hN i hi))) ((hz' j).trans (add_le_add le_rfl (hN j hj)))
  refine ⟨N, fun i hi j hj ↦ (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top P _)).mpr
    (lt_of_le_of_lt (measureReal_mono ?_)
    ((measureReal_union_le _ _).trans_lt
      ((add_lt_add (hh i j hi hj) (hh j i hj hi)).trans_eq (add_halves δ))))⟩
  rintro ω ⟨t, h⟩
  rw [Real.norm_eq_abs, le_abs] at h
  exact h.imp (fun he ↦ ⟨t, he⟩) (fun he ↦ ⟨t, by linarith⟩)

end ProbabilityTheory.Switching
