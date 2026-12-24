/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.StableGains
public import MathFinLib.Probability.Discrete.MartingaleTransform
import Mathlib.Tactic.Linarith

/-!
# Elementary predictable transforms of continuous processes

The grid and the positions may change at every test. For a process `D` and its
transform `Z` by positions `H` of absolute value at most one, use positions
`2 (Z H - D)` evaluated at the left endpoints. The gain dominates `Z² - D²` at
the last grid point. There is no probability law in this calculation.

Stop `D` at a small absolute level. Continuity bounds the terminal loss in the
square comparison by the square of that level. Uniform control of probabilities
of unit gains at small loss then controls *all* the transforms.

## Main definitions

* `gridTransform` accumulates gains at grid points.
* `CauchyUniformInProbability` controls discrepancies over all times.
* `CauchyInTransforms` controls terminal discrepancies uniformly over the grid tests.

## Main results

* `IsStableProcessSpace.square_comparison` constructs a gain dominating a difference of squares.
* `IsStableProcessSpace.cauchyInTransforms` transfers uniform control to the trading tests.

## References

* [C. Cuchiero and J. Teichmann, *A convergence result for the Emery topology and a variant of
  the proof of the fundamental theorem of asset pricing*][CuchieroTeichmann2015], Sections 2–3

## Tags

predictable transforms, uniform convergence in probability, JEL G13, MSC 60G44
-/

@[expose] public section

open MeasureTheory Filter Set

namespace ProbabilityTheory

variable {Ω I : Type*} {m : MeasurableSpace Ω}

/-- The discrete martingale transform on the grid `u`. A holding chosen at
`u i` pays on the next increment, so it occupies slot `i + 1`. -/
noncomputable def gridTransform (u : ℕ → I) (H : ℕ → Ω → ℝ) (n : ℕ)
    (X : I → Ω → ℝ) : Ω → ℝ :=
  MathFinLib.martingaleTransform (fun k ↦ H (k - 1)) (X ∘ u) n

lemma gridTransform_eq_sum (u : ℕ → I) (H : ℕ → Ω → ℝ) (n : ℕ)
    (X : I → Ω → ℝ) (ω : Ω) :
    gridTransform u H n X ω =
      ∑ i ∈ Finset.range n, H i ω * (X (u (i + 1)) ω - X (u i) ω) :=
  MathFinLib.martingaleTransform_real (fun k ↦ H (k - 1)) (X ∘ u) n ω

variable [ConditionallyCompleteLinearOrderBot I] {𝓕 : Filtration I m}
    {P : Measure Ω} {Z : ℕ → I → Ω → ℝ}

/-- Cauchy in probability uniformly over time. -/
def CauchyUniformInProbability (P : Measure Ω) (Z : ℕ → I → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
    P {ω | ∃ t, ε ≤ ‖Z i t ω - Z j t ω‖} < ENNReal.ofReal δ

/-- Cauchy in probability uniformly over finite deterministic grids and all
predictable positions of absolute value at most one. -/
def CauchyInTransforms (𝓕 : Filtration I m) (P : Measure Ω)
    (Z : ℕ → I → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
    ∀ u : ℕ → I, Monotone u → ∀ H : ℕ → Ω → ℝ, (∀ k, Measurable[𝓕 (u k)] (H k)) →
      (∀ k ω, ‖H k ω‖ ≤ 1) → ∀ n, P {ω | ε ≤ ‖gridTransform u H n (Z i - Z j) ω‖} < ENNReal.ofReal δ

namespace IsStableProcessSpace

variable [TopologicalSpace I] {G : Submodule ℝ (I → Ω → ℝ)}
    {X : I → Ω → ℝ} {u : ℕ → I} {H : ℕ → Ω → ℝ}

lemma represent_grid (hg : IsStableProcessSpace 𝓕 G)
    (hx : X ∈ G) (hu : Monotone u) (hm : ∀ k, Measurable[𝓕 (u k)] (H k))
    (hb : ∀ k ω, ‖H k ω‖ ≤ 1) (n : ℕ) :
    ∃ Y ∈ G, ∀ t ≥ u n, ∀ ω, Y t ω = gridTransform u H n X ω := by
  induction n with
  | zero => exact ⟨0, G.zero_mem, fun _ _ _ ↦ by simp [gridTransform_eq_sum]⟩
  | succ n ih =>
    obtain ⟨Y, hY, he⟩ := ih
    have hs := hu (Nat.le_succ n)
    refine ⟨_, G.add_mem hY (hg.step hx hs (hm n) ⟨1, hb n⟩), fun t ht ω ↦ ?_⟩
    simp only [Pi.add_apply, min_eq_right ht, min_eq_right (hs.trans ht), he _ (hs.trans ht),
      gridTransform_eq_sum, Finset.sum_range_succ]

lemma square_step (x y z h : ℝ) (hh : ‖h‖ ≤ 1) :
    (z + h * (y - x)) ^ 2 - y ^ 2 ≤ z ^ 2 - x ^ 2 + 2 * (z * h - x) * (y - x) := by
  have hs := pow_le_pow_left₀ (show 0 ≤ |h| from abs_nonneg _) (show |h| ≤ 1 from hh) 2
  rw [sq_abs, one_pow] at hs
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sq_nonneg (y - x))]

/-- For each grid and predictable position bounded by one, another process in
the space dominates the difference of the two squared final values. -/
lemma square_comparison [OrderTop I] (hg : IsStableProcessSpace 𝓕 G)
    (hx : X ∈ G) (hu : Monotone u) (hm : ∀ k, Measurable[𝓕 (u k)] (H k))
    (hb : ∀ k ω, ‖H k ω‖ ≤ 1) (n : ℕ) :
    ∃ V ∈ G, ∀ ω, gridTransform u H n X ω ^ 2 - X (u n) ω ^ 2 ≤ V ⊤ ω := by
  induction n with
  | zero =>
    refine ⟨0, G.zero_mem, fun ω ↦ ?_⟩
    simpa [gridTransform_eq_sum] using sq_nonneg (X (u 0) ω)
  | succ n ih =>
    obtain ⟨V, hv, hv'⟩ := ih
    obtain ⟨Y, hy, he⟩ := represent_grid hg hx hu hm hb n
    let d (ω : Ω) := 2 * (Y (u n) ω * H n ω - X (u n) ω)
    have hd : Measurable[𝓕 (u n)] d := by
      let : MeasurableSpace Ω := 𝓕 (u n)
      exact measurable_const.mul ((((hg.adapted _ hy) _).measurable.mul (hm n)).sub
        ((hg.adapted _ hx) _).measurable)
    have hbd : ∃ C : ℝ, ∀ ω, ‖d ω‖ ≤ C := by
      obtain ⟨A, hA⟩ := hg.bound _ hx
      obtain ⟨B, hB⟩ := hg.bound _ hy
      refine ⟨‖(2 : ℝ)‖ * (B * 1 + A), fun ω ↦ ?_⟩
      unfold d
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hA _ _))
      exact (norm_mul_le _ _).trans (mul_le_mul (hB _ _) (hb _ _) (norm_nonneg _)
        ((norm_nonneg _).trans (hB (u n) ω)))
    refine ⟨_, G.add_mem hv (hg.step hx (hu (Nat.le_succ n)) hd hbd), fun ω ↦ ?_⟩
    have hs := square_step (X (u n) ω) (X (u (n + 1)) ω) (gridTransform u H n X ω)
      (H n ω) (hb n ω)
    simp only [Pi.add_apply, min_eq_right le_top, d, he _ le_rfl]
    apply le_trans _ (add_le_add (hv' ω) le_rfl)
    simpa only [gridTransform_eq_sum, Finset.sum_range_succ] using hs

variable [OrderTop I] [OrderTopology I] [SecondCountableTopology I] [DenselyOrdered I]
    [IsProbabilityMeasure P]

/-- The square comparison turns a bound on the probability of profits at small
risk into a simultaneous bound over all elementary predictable tests. -/
theorem cauchyInTransforms (hg : IsStableProcessSpace 𝓕 G)
    (ht : Payoff.NoSmallLoss P (PointedCone.ofSubmodule (G.map (LinearMap.proj ⊤))))
    (hz : ∀ n, Z n ∈ G) (hc : CauchyUniformInProbability P Z) :
    CauchyInTransforms 𝓕 P Z := by
  intro ε hε δ hδ
  have hd := half_pos hδ
  obtain ⟨b, hb, he⟩ := ht.probability_unit
    (fun x hx ↦ (hg.measurable_proj ⊤ x hx).aestronglyMeasurable) hd
  let c := ε ^ 2 / 2
  have hcp : 0 < c := by unfold c; positivity
  let a := min 1 (min c (b * c))
  have ha : 0 < a := by unfold a; positivity
  have ha2 : a ^ 2 ≤ a := by
    rw [sq]
    exact mul_le_of_le_one_left ha.le (min_le_left _ _)
  have hab : a ^ 2 ≤ b * c := ha2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hac : a ^ 2 ≤ c := ha2.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨N, hN⟩ := hc a ha _ hd
  refine ⟨N, fun i hi j hj u hu H hm hH n ↦ ?_⟩
  obtain ⟨D, hD, hbound, hs⟩ := hg.cutoff (G.sub_mem (hz i) (hz j)) ha
  obtain ⟨V, hV, hv⟩ := hg.square_comparison hD hu hm hH n
  have hl (ω) : D (u n) ω ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbound _ _) _
  have hg' : (c⁻¹ • V ⊤) ∈ G.map (LinearMap.proj ⊤) :=
    ⟨_, G.smul_mem c⁻¹ hV, rfl⟩
  have hv' := he _ hg' (ae_of_all P fun ω ↦ by
    rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hcp, neg_mul]
    exact le_trans (by linarith only [hab, hl ω, sq_nonneg (gridTransform u H n D ω)]) (hv ω))
  have hsmallProb := (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top P _)).mp (hN i hi j hj)
  apply (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top P _)).mpr
  refine lt_of_le_of_lt (measureReal_mono ?_) ((measureReal_union_le _ _).trans_lt
    ((add_lt_add hsmallProb hv').trans_eq (add_halves δ)))
  intro ω hω
  apply or_iff_not_imp_left.mpr
  intro hn
  have hsmall (t) : ‖(Z i - Z j) t ω‖ < a := lt_of_not_ge fun h ↦ hn ⟨t, h⟩
  have hsame : gridTransform u H n (Z i - Z j) ω = gridTransform u H n D ω := by
    simp only [gridTransform_eq_sum, hs ω hsmall]
  change ε ≤ ‖gridTransform u H n (Z i - Z j) ω‖ at hω
  rw [hsame, Real.norm_eq_abs] at hω
  have hp := pow_le_pow_left₀ hε.le hω 2
  rw [sq_abs] at hp
  change 1 ≤ (c⁻¹ • V ⊤) ω
  rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hcp, one_mul]
  have hcc : c + c = ε ^ 2 := add_halves _
  linarith only [hcc, hp, hl ω, hv ω, hac]

end IsStableProcessSpace

end ProbabilityTheory
