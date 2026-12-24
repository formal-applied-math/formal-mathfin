/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Choice.Utility.UtilityDuality
public import MathFinLib.Pricing.FTAP.SuperhedgingPolar
import MathFinLib.Probability.Analysis.ConvexCombinationLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Robust utility maximisation: the dual problem

An investor does not trust one model, but considers a set `𝒬` of priors possible, that is of
probability measures `Q ≪ P`, and judges a wealth by its worst expected utility over the set. With
`C` the wealths which can be reached from the capital one, the robust value is

`u(x) = sup_{g ∈ C} inf_{Q ∈ 𝒬} E_Q[U(x g)]`.

Under a single prior `Q` the utility problem has the dual value `v_Q(y) = inf_h E_Q[V(y h)]`, where
`V` is the conjugate of `U` and `h` runs through the polar of `C` for the measure `Q`
(`dualUtilityValue Q U (polarL0 Q C)`). The robust dual value is `v(y) = inf_{Q ∈ 𝒬} v_Q(y)`. This
module proves that `u` and `v` are conjugate to each other, and that one prior and one `h` attain
`v(y)`. This holds for every Inada utility `U`, without any finiteness and without a condition on
the asymptotic elasticity. The set `C` and its polar `D` for `P` are a dual pair as in
`Choice/Utility/UtilityDuality`.

An investor who believes in one model has the set `{P}` of priors (`isPriorSet_singleton`). Then `u`
and `v` are the primal and the dual value of Kramkov and Schachermayer, and
`Choice/Utility/UtilityDualityOptimisers` states the results for them.

**The assumptions on the priors** (`IsPriorSet`). The set is convex, the densities with respect to
`P` are closed under almost sure limits, and some prior is equivalent to `P`. Other priors may give
mass zero to events of positive probability.

**The proof** uses no minimax theorem. In terms of the density `Z` of `Q` and of `h ∈ D` the dual
functional is `E[Z V(y h / Z)]`, and this is jointly convex in `(Z, h)`.

* With wealth bounded by `a`, the functional has a minimiser over the pairs `(Z, h)`: a minimising
  sequence has convergent convex combinations (Komlós), and Fatou's lemma applies.
* The set of densities is first replaced by the densities `(1 - ε) Z + ε Z₀` with a fixed `Z₀ > 0`.
  So the optimal density is positive, and the wealth `X` with `U'(X) = y h / Z`, cut off at `a`, is
  defined. The first-order condition in `h` says that `X` can be reached from the capital
  `x = E[X h]`. The one in `Z` says that the optimal prior is the worst one for `X`. So `(X, Z, h)`
  is a saddle point.
* Then `ε → 0` and `a → ∞` together. This gives `v(y) = sup_{x > 0} (u(x) - x y)`.
* The function `u` is concave. At a slope `p` of `u` at `x` the supremum for `v(p)` is attained at
  `x`, so `u(x) = v(p) + x p`.

## Main definitions

* `IsPriorSet`: the sets of priors.
* `robustUtilityValue`, `robustDualValue`: the values `u` and `v`.

## Main results

* `IsPriorSet.robustDualValue_eq_iSup`: `v(y) = sup_{x > 0} (u(x) - x y)`.
* `IsPriorSet.robustUtilityValue_eq_iInf`: `u(x) = inf_{y > 0} (v(y) + x y)`.
* `IsPriorSet.exists_robustDualValue_eq`: some prior and some element of its polar attain `v(y)`.
* `IsPriorSet.robustUtilityValue_lt_top`, `IsPriorSet.concaveOn_robustUtilityValue`: if `u` is
  finite at one positive wealth, it is so at all, and concave.
* `isPriorSet_singleton`, `robustUtilityValue_singleton`, `robustDualValue_singleton`: one prior.
* `IsUtilityDualPair.of_absolutelyContinuous`, `IsUtilityDualPair.of_equivalent`: a dual pair for
  `P` gives a dual pair for each finite `Q ≪ P`; if `Q` is equivalent to `P`, with the same `C`.
* `exists_convexHull_prodMk_tendsto_ae_of_integral_le`: convex combinations of the tails of two
  sequences, with the same weights, that converge almost everywhere.

## References

* [A. Schied and C.-T. Wu, *Duality theory for optimal investments under model
  uncertainty*][SchiedWu2005]
* [D. Kramkov and W. Schachermayer, *The asymptotic elasticity of utility functions and optimal
  investment in incomplete markets*][KramkovSchachermayer1999]

## Tags

robust utility maximisation, model uncertainty, ambiguity, multiple priors, convex duality, dual
problem, Komlós lemma, MSC 91G10, MSC 91B16, MSC 91B06, MSC 90C25, JEL G11, JEL D81
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {C D : Set (Ω → ℝ)}
  {𝒬 : Set (Measure Ω)} {U : ℝ → ℝ} {x y : ℝ}

/-- A **set of priors** for the reference measure `P`: a convex set of probability measures, all
absolutely continuous with respect to `P`, with densities closed under almost sure limits of
sequences, and with at least one element equivalent to `P`. -/
structure IsPriorSet (P : Measure Ω) (𝒬 : Set (Measure Ω)) : Prop where
  isProbabilityMeasure : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q
  absolutelyContinuous : ∀ Q ∈ 𝒬, Q ≪ P
  convex : Convex ℝ≥0∞ 𝒬
  closed : ∀ (Z : ℕ → Ω → ℝ) (f : Ω → ℝ), (∀ n, Z n ∈ lawDensities P 𝒬) →
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (f ω))) → f ∈ lawDensities P 𝒬
  exists_absolutelyContinuous : ∃ Q ∈ 𝒬, P ≪ Q

/-- The **robust primal value** `u(x) = sup_{g ∈ C} inf_{Q ∈ 𝒬} E_Q[U(x g)]`, with values in
`[-∞, ∞]`. As in `primalUtilityValue`, the utility of zero wealth is `U(0+)`, and an expectation of
the form `∞ - ∞` counts as `-∞`. -/
noncomputable def robustUtilityValue (𝒬 : Set (Measure Ω)) (U : ℝ → ℝ) (C : Set (Ω → ℝ)) (x : ℝ) :
    EReal :=
  ⨆ g ∈ C, ⨅ Q ∈ 𝒬, erealIntegral Q (fun ω ↦ extendedUtility U (x * g ω))

/-- The **robust dual value** `v(y) = inf_{Q ∈ 𝒬} v_Q(y)`, where `v_Q` is the dual value under `Q`
over the polar of `C` for the measure `Q`. Schied and Wu take the infimum over the priors equivalent
to `P` only. The two infima agree where theirs is finite
(`IsPriorSet.robustDualValue_eq_iInf_equivalent` in `Choice/Utility/RobustUtilityMinimax`). -/
noncomputable def robustDualValue (𝒬 : Set (Measure Ω)) (U : ℝ → ℝ) (C : Set (Ω → ℝ)) (y : ℝ) :
    EReal :=
  ⨅ Q ∈ 𝒬, dualUtilityValue Q U (polarL0 Q C) y

/-! ### Change of the measure in a dual pair -/

private theorem exists_density [SigmaFinite P] [IsFiniteMeasure Q] (hQP : Q ≪ P) :
    ∃ Z ∈ nonnegL0 P, P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω)) = Q := by
  obtain ⟨Z, hZ, h⟩ := exists_mem_lawDensities (mem_singleton Q) hQP
  exact ⟨Z, hZ.1, h⟩

/-- If `h` is in the polar of `C` for `P`, then `h / Z` is in the polar of `C` for the measure with
the density `Z`. -/
theorem div_mem_polarL0_withDensity {Z h : Ω → ℝ} (hC : C ⊆ nonnegL0 P) (hZ : Z ∈ nonnegL0 P)
    (hh : h ∈ polarL0 P C) :
    (fun ω ↦ h ω / Z ω) ∈ polarL0 (P.withDensity fun ω ↦ ENNReal.ofReal (Z ω)) C := by
  have hd : (fun ω ↦ h ω / Z ω) ∈ nonnegL0 P := ⟨hh.1.1.div hZ.1, by
    filter_upwards [hh.1.2, hZ.2] with ω h1 h2 using div_nonneg h1 h2⟩
  refine ⟨nonnegL0_mono_ac (withDensity_absolutelyContinuous _ _) hd, fun g hg ↦ ?_⟩
  rw [lintegral_ofReal_withDensity (f := fun ω ↦ g ω * (h ω / Z ω)) ⟨(hC hg).1.mul hd.1, by
    filter_upwards [(hC hg).2, hd.2] with ω h1 h2 using mul_nonneg h1 h2⟩ hZ]
  refine (lintegral_mono_ae ?_).trans (hh.2 g hg)
  filter_upwards [hh.1.2, (hC hg).2] with ω h1 h2
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h2
  rcases eq_or_ne (Z ω) 0 with h0 | h0
  · simpa [h0] using h1
  · rw [div_mul_cancel₀ _ h0]

namespace IsUtilityDualPair

variable [SigmaFinite P] [IsFiniteMeasure Q] (hCD : IsUtilityDualPair P C D)
include hCD

/-- For a finite measure `Q ≪ P`, each element of the bipolar of `C` under `Q` agrees `Q`-almost
everywhere with an element of `C`. -/
theorem exists_mem_ae_eq (hQP : Q ≪ P) {g : Ω → ℝ} (hg : g ∈ polarL0 Q (polarL0 Q C)) :
    ∃ g' ∈ C, g' =ᵐ[Q] g := by
  obtain ⟨Z, hZ, rfl⟩ := exists_density hQP
  have hZm := hZ.1.ennreal_ofReal
  set m := hg.1.1.mk g with hm
  have hgm : g =ᵐ[_] m := hg.1.1.ae_eq_mk
  have hmm : Measurable m := hg.1.1.measurable_mk
  have hs : NullMeasurableSet {ω | 0 < Z ω} P := nullMeasurableSet_lt aemeasurable_const hZ.1
  set g' : Ω → ℝ := {ω | 0 < Z ω}.indicator m with hg'
  have hg'm : AEMeasurable g' P := hmm.aemeasurable.indicator₀ hs
  have h0 : ∀ᵐ ω ∂P, 0 < Z ω → 0 ≤ m ω := by
    have h1 : ∀ᵐ ω ∂(P.withDensity fun ω ↦ ENNReal.ofReal (Z ω)), 0 ≤ m ω := by
      filter_upwards [hg.1.2, hgm] with ω h1 h2 using h2 ▸ h1
    filter_upwards [(ae_withDensity_iff' hZm).1 h1] with ω h2 h3
    exact h2 (ENNReal.ofReal_pos.2 h3).ne'
  have hg'0 : 0 ≤ᵐ[P] g' := by
    filter_upwards [h0] with ω h1
    by_cases h2 : 0 < Z ω
    · simpa [g', indicator, h2] using h1 h2
    · simp [g', h2]
  have heq : g' =ᵐ[P.withDensity fun ω ↦ ENNReal.ofReal (Z ω)] g := by
    have h1 : ∀ᵐ ω ∂(P.withDensity fun ω ↦ ENNReal.ofReal (Z ω)), 0 < Z ω :=
      (ae_withDensity_iff' hZm).2 (ae_of_all _ fun ω h ↦ ENNReal.ofReal_pos.1
        (pos_iff_ne_zero.2 h))
    filter_upwards [h1, hgm] with ω h2 h3
    simp [g', h2, h3]
  refine ⟨g', ?_, heq⟩
  rw [hCD.left]
  refine ⟨⟨hg'm, hg'0⟩, fun h hh ↦ ?_⟩
  rw [hCD.right] at hh
  have h1 := hg.2 _ (div_mem_polarL0_withDensity hCD.left_subset hZ hh)
  have h2 : (fun ω ↦ h ω / Z ω * g' ω) ∈ nonnegL0 P := ⟨(hh.1.1.div hZ.1).mul hg'm, by
    filter_upwards [hh.1.2, hZ.2, hg'0] with ω h1 h2 h3
    exact mul_nonneg (div_nonneg h1 h2) h3⟩
  refine le_trans (le_of_eq ?_) h1
  calc ∫⁻ ω, ENNReal.ofReal (h ω * g' ω) ∂P
      = ∫⁻ ω, ENNReal.ofReal (h ω / Z ω * g' ω * Z ω) ∂P := by
        congr with ω
        congr 1
        by_cases h3 : 0 < Z ω
        · field_simp
        · simp [g', h3]
    _ = _ := (lintegral_ofReal_withDensity h2 hZ).symm
    _ = _ := lintegral_congr_ae (heq.mono fun ω h3 ↦ by simp only [h3])

/-- For a finite measure `Q ≪ P` the bipolar and the polar of `C` under `Q` are a dual pair for
`Q`. -/
theorem of_absolutelyContinuous (hQP : Q ≪ P) :
    IsUtilityDualPair Q (polarL0 Q (polarL0 Q C)) (polarL0 Q C) where
  left := rfl
  right := (polarL0_polarL0_polarL0 (hCD.left_subset.trans (nonnegL0_mono_ac hQP))).symm
  one_mem := subset_polarL0_polarL0 (hCD.left_subset.trans (nonnegL0_mono_ac hQP)) hCD.one_mem
  exists_pos := by
    obtain ⟨Z, hZ, rfl⟩ := exists_density hQP
    obtain ⟨h, hh, hpos⟩ := hCD.exists_pos
    refine ⟨_, div_mem_polarL0_withDensity hCD.left_subset hZ (hCD.right ▸ hh), ?_⟩
    refine (ae_withDensity_iff' hZ.1.ennreal_ofReal).2 ?_
    filter_upwards [hpos] with ω h1 h2
    exact div_pos h1 (ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 h2))

/-- For a finite measure `Q ≪ P` the primal value under `Q` is the same over `C` and over the
bipolar of `C` under `Q`. -/
theorem primalUtilityValue_polarL0_polarL0 (hQP : Q ≪ P) (U : ℝ → ℝ) (x : ℝ) :
    primalUtilityValue Q U (polarL0 Q (polarL0 Q C)) x = primalUtilityValue Q U C x := by
  refine le_antisymm (iSup₂_le fun g hg ↦ ?_) (biSup_mono fun g hg ↦
    subset_polarL0_polarL0 (hCD.left_subset.trans (nonnegL0_mono_ac hQP)) hg)
  obtain ⟨g', hg', h⟩ := hCD.exists_mem_ae_eq hQP hg
  refine le_trans (le_of_eq (erealIntegral_congr ?_)) (le_primalUtilityValue hg' x)
  filter_upwards [h] with ω hω
  rw [hω]

/-- Under a finite measure `Q` with the null sets of `P`, the set `C` and its polar for `Q` are a
dual pair. -/
theorem of_equivalent (hQP : Q ≪ P) (hPQ : P ≪ Q) : IsUtilityDualPair Q C (polarL0 Q C) := by
  have h : polarL0 Q (polarL0 Q C) = C := by
    rw [← polarL0_polarL0_congr_measure hPQ hQP hCD.left_subset, ← hCD.right, ← hCD.left]
  simpa only [h] using hCD.of_absolutelyContinuous hQP

end IsUtilityDualPair

/-! ### The perspective of the conjugate over bounded wealth -/

section Perspective

variable {a z w : ℝ} (hU : IsInadaUtility U)
include hU

private theorem le_mul_cappedConjugate (hz : 0 ≤ z) (hw : 0 ≤ w) (hx : 0 < x) (hxa : x ≤ a) :
    z * U x - x * w ≤ z * cappedConjugate U a (w / z) := by
  rcases hz.eq_or_lt with rfl | hz
  · have := mul_nonneg hx.le hw
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (hU.le_cappedConjugate hx hxa (w / z)) hz.le
    have h2 : z * (U x - x * (w / z)) = z * U x - x * w := by field_simp
    linarith

omit hU in
private theorem mul_cappedConjugate_eq (hz : 0 < z) (a w : ℝ) :
    z * cappedConjugate U a (w / z) =
      z * U (cappedMaximiser U a (w / z)) - cappedMaximiser U a (w / z) * w := by
  unfold cappedConjugate
  field_simp

private theorem mul_cappedConjugate_le (ha : 0 < a) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    z * cappedConjugate U a (w / z) ≤ z * U a :=
  mul_le_mul_of_nonneg_left (hU.cappedConjugate_le ha (div_nonneg hw hz)) hz

private theorem abs_mul_cappedMaximiser_le (ha : 1 ≤ a) (hz : 0 < z) (hw : 0 ≤ w) :
    |z * U (cappedMaximiser U a (w / z))| ≤ z * (|U 1| + |U a|) + w := by
  have ha0 := one_pos.trans_le ha
  have hX := hU.cappedMaximiser_pos ha0 (w / z)
  have h1 := le_mul_cappedConjugate hU hz.le hw one_pos ha
  rw [mul_cappedConjugate_eq hz] at h1
  have h2 := mul_le_mul_of_nonneg_left (hU.strictMonoOn.monotoneOn hX ha0
    (hU.cappedMaximiser_le ha0 (w / z))) hz.le
  have h3 := mul_nonneg hX.le hw
  have h4 := mul_le_mul_of_nonneg_left (neg_abs_le (U 1)) hz.le
  have h5 := mul_le_mul_of_nonneg_left (le_abs_self (U a)) hz.le
  have h6 := mul_nonneg hz.le (abs_nonneg (U 1))
  have h7 := mul_nonneg hz.le (abs_nonneg (U a))
  rw [abs_le]
  constructor <;> linarith

private theorem tendsto_mul_cappedConjugate (ha : 0 < a) {z w : ℕ → ℝ} {z₀ w₀ : ℝ}
    (hz : ∀ n, 0 ≤ z n) (hw : ∀ n, 0 ≤ w n) (hzl : Tendsto z atTop (𝓝 z₀))
    (hwl : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun n ↦ z n * cappedConjugate U a (w n / z n)) atTop
      (𝓝 (z₀ * cappedConjugate U a (w₀ / z₀))) := by
  rcases (ge_of_tendsto' hzl hz).eq_or_lt with rfl | h0
  · have hw0 := ge_of_tendsto' hwl hw
    rw [zero_mul]
    refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨x, hx, hxa, hxb⟩ : ∃ x, 0 < x ∧ x ≤ a ∧ b < 0 * U x - x * w₀ := by
        have h1 : 0 < w₀ + 1 := by linarith
        have h2 : 0 < -b / (w₀ + 1) := div_pos (neg_pos.2 hb) h1
        refine ⟨min a (-b / (w₀ + 1)), lt_min ha h2, min_le_left _ _, ?_⟩
        have h3 : min a (-b / (w₀ + 1)) * w₀ ≤ -b / (w₀ + 1) * w₀ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hw0
        have h4 : -b / (w₀ + 1) * (w₀ + 1) = -b := div_mul_cancel₀ _ h1.ne'
        linarith
      have h1 := (hzl.mul_const (U x)).sub (hwl.const_mul x)
      filter_upwards [h1.eventually_const_lt hxb] with n hn
      exact hn.trans_le (le_mul_cappedConjugate hU (hz n) (hw n) hx hxa)
    · have h1 := hzl.mul_const (U a)
      rw [zero_mul] at h1
      filter_upwards [h1.eventually_lt_const hb] with n hn
      exact (mul_cappedConjugate_le hU ha (hz n) (hw n)).trans_lt hn
  · exact hzl.mul (((hU.continuous_cappedConjugate ha).tendsto _).comp (hwl.div hzl h0.ne'))

/-- The perspective is jointly convex. It is homogeneous, so the weights need not add to one. -/
private theorem mul_cappedConjugate_add_le (ha : 0 < a) {z₁ z₂ w₁ w₂ s t : ℝ} (hz₁ : 0 ≤ z₁)
    (hz₂ : 0 ≤ z₂) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s * z₁ + t * z₂) * cappedConjugate U a ((s * w₁ + t * w₂) / (s * z₁ + t * z₂)) ≤
      s * (z₁ * cappedConjugate U a (w₁ / z₁)) + t * (z₂ * cappedConjugate U a (w₂ / z₂)) := by
  have h1 := mul_nonneg hs hz₁
  have h2 := mul_nonneg ht hz₂
  rcases (add_nonneg h1 h2).eq_or_lt with h0 | h0
  · have h3 : s * z₁ = 0 := by linarith
    have h4 : t * z₂ = 0 := by linarith
    rw [← mul_assoc, ← mul_assoc, h3, h4]
    simp
  · rw [mul_cappedConjugate_eq h0]
    set X := cappedMaximiser U a ((s * w₁ + t * w₂) / (s * z₁ + t * z₂))
    have hX : 0 < X := hU.cappedMaximiser_pos ha _
    have hXa : X ≤ a := hU.cappedMaximiser_le ha _
    have h3 := mul_le_mul_of_nonneg_left (le_mul_cappedConjugate hU hz₁ hw₁ hX hXa) hs
    have h4 := mul_le_mul_of_nonneg_left (le_mul_cappedConjugate hU hz₂ hw₂ hX hXa) ht
    linarith

end Perspective

/-! ### Convex and closed sets of densities -/

/-- Convex sets of probability densities which are closed under almost sure limits. -/
private structure IsDensitySet (P : Measure Ω) (𝒵 : Set (Ω → ℝ)) : Prop where
  subset : 𝒵 ⊆ nonnegL0 P
  integrable : ∀ Z ∈ 𝒵, Integrable Z P
  integral_eq_one : ∀ Z ∈ 𝒵, ∫ ω, Z ω ∂P = 1
  convex : Convex ℝ 𝒵
  closed : ∀ (Z : ℕ → Ω → ℝ) (f : Ω → ℝ), (∀ n, Z n ∈ 𝒵) →
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (f ω))) → f ∈ 𝒵

private theorem IsPriorSet.isDensitySet (h𝒬 : IsPriorSet P 𝒬) :
    IsDensitySet P (lawDensities P 𝒬) := by
  have h (Z : Ω → ℝ) (hZ : Z ∈ lawDensities P 𝒬) : Integrable Z P ∧ ∫ ω, Z ω ∂P = 1 := by
    have h1 := lintegral_eq_one_of_mem_lawDensities h𝒬.isProbabilityMeasure hZ
    have hi := ((lintegral_ofReal_le_iff hZ.1.1 hZ.1.2 zero_le_one).1
      (by rw [h1, ENNReal.ofReal_one])).1
    exact ⟨hi, by rw [integral_eq_lintegral_of_nonneg_ae hZ.1.2 hi.1, h1, ENNReal.toReal_one]⟩
  exact ⟨lawDensities_subset, fun Z hZ ↦ (h Z hZ).1, fun Z hZ ↦ (h Z hZ).2,
    convex_lawDensities h𝒬.convex, h𝒬.closed⟩

/-- The densities `(1 - ε) Z + ε Z₀` for a fixed `Z₀`. -/
private theorem IsDensitySet.mix {𝒵 : Set (Ω → ℝ)} (h𝒵 : IsDensitySet P 𝒵) {Z₀ : Ω → ℝ}
    (hZ₀ : Z₀ ∈ 𝒵) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    (fun Z : Ω → ℝ ↦ (1 - ε) • Z + ε • Z₀) '' 𝒵 ⊆ 𝒵 ∧
      IsDensitySet P ((fun Z : Ω → ℝ ↦ (1 - ε) • Z + ε • Z₀) '' 𝒵) := by
  have h1 : 0 < 1 - ε := sub_pos.2 hε.2
  have hsub : (fun Z : Ω → ℝ ↦ (1 - ε) • Z + ε • Z₀) '' 𝒵 ⊆ 𝒵 := by
    rintro _ ⟨Z, hZ, rfl⟩
    exact h𝒵.convex hZ hZ₀ h1.le hε.1.le (by ring)
  refine ⟨hsub, hsub.trans h𝒵.subset, fun Z hZ ↦ h𝒵.integrable Z (hsub hZ),
    fun Z hZ ↦ h𝒵.integral_eq_one Z (hsub hZ), ?_, fun Z f hZ hlim ↦ ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩ _ ⟨Z, hZ, rfl⟩ s t hs ht hst
    refine ⟨s • Y + t • Z, h𝒵.convex hY hZ hs ht hst, ?_⟩
    ext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(ε * Z₀ ω)) * hst
  · choose Y hY hYZ using hZ
    refine ⟨fun ω ↦ (f ω - ε * Z₀ ω) / (1 - ε), h𝒵.closed Y _ hY ?_, ?_⟩
    · filter_upwards [hlim] with ω hω
      refine ((hω.sub_const (ε * Z₀ ω)).div_const (1 - ε)).congr fun n ↦ ?_
      rw [← hYZ n]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    · ext ω
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring

/-- **Convergent convex combinations of two sequences at once.** Let `f n` and `g n` be nonnegative
random variables with bounded integrals, for a finite measure. Then there are convex combinations of
the pairs `(f n, g n), (f (n + 1), g (n + 1)), …`, with the same weights for `f` and `g`, both parts
of which converge almost everywhere. This is the case of one sequence, on the sum of two copies of
the space. -/
theorem exists_convexHull_prodMk_tendsto_ae_of_integral_le [IsFiniteMeasure P] {f g : ℕ → Ω → ℝ}
    {b c : ℝ} (hf0 : ∀ n, 0 ≤ᵐ[P] f n) (hg0 : ∀ n, 0 ≤ᵐ[P] g n) (hf : ∀ n, Integrable (f n) P)
    (hg : ∀ n, Integrable (g n) P) (hfb : ∀ n, ∫ ω, f n ω ∂P ≤ b) (hgc : ∀ n, ∫ ω, g n ω ∂P ≤ c) :
    ∃ (F G : ℕ → Ω → ℝ) (V W : Ω → ℝ),
      (∀ n, (F n, G n) ∈ convexHull ℝ (range fun m ↦ (f (n + m), g (n + m)))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ F n ω) atTop (𝓝 (V ω))) ∧
        ∀ᵐ ω ∂P, Tendsto (fun n ↦ G n ω) atTop (𝓝 (W ω)) := by
  have hl : MeasurableEmbedding (Sum.inl : Ω → Ω ⊕ Ω) :=
    ⟨Sum.inl_injective, measurable_inl, fun _ hs ↦ hs.inl_image⟩
  have hr : MeasurableEmbedding (Sum.inr : Ω → Ω ⊕ Ω) :=
    ⟨Sum.inr_injective, measurable_inr, fun _ hs ↦ hs.inr_image⟩
  have hi (n) : Integrable (Sum.elim (f n) (g n)) (P.map Sum.inl) ∧
      Integrable (Sum.elim (f n) (g n)) (P.map Sum.inr) :=
    ⟨hl.integrable_map_iff.2 (hf n), hr.integrable_map_iff.2 (hg n)⟩
  obtain ⟨k, W, hk, -, -, hlim⟩ := exists_convexHull_tendsto_ae_of_integral_le
    (μ := P.map Sum.inl + P.map Sum.inr) (f := fun n ↦ Sum.elim (f n) (g n)) (C := b + c)
    (fun n ↦ ae_add_measure_iff.2 ⟨hl.ae_map_iff.2 (hf0 n), hr.ae_map_iff.2 (hg0 n)⟩)
    (fun n ↦ (hi n).1.add_measure (hi n).2)
    (fun n ↦ by
      rw [integral_add_measure (hi n).1 (hi n).2, hl.integral_map, hr.integral_map]
      exact add_le_add (hfb n) (hgc n))
  have hlim' := ae_add_measure_iff.1 hlim
  refine ⟨fun n ↦ k n ∘ Sum.inl, fun n ↦ k n ∘ Sum.inr, W ∘ Sum.inl, W ∘ Sum.inr, fun n ↦ ?_,
    hl.ae_map_iff.1 hlim'.1, hr.ae_map_iff.1 hlim'.2⟩
  have hc : Convex ℝ {k : Ω ⊕ Ω → ℝ | (k ∘ Sum.inl, k ∘ Sum.inr) ∈
      convexHull ℝ (range fun m ↦ (f (n + m), g (n + m)))} :=
    fun _ hk _ hl _ _ hs ht hst ↦ convex_convexHull ℝ _ hk hl hs ht hst
  refine convexHull_min ?_ hc (hk n)
  rintro _ ⟨m, rfl⟩
  exact subset_convexHull ℝ _ ⟨m, rfl⟩

/-! ### The bounded robust dual problem -/

/-- `E[Z V_a(y h / Z)]`, where `V_a` is the conjugate over wealth in `(0, a]`: the dual functional
at the density `Z` and the dual element `h`. -/
private noncomputable def cappedDual (P : Measure Ω) (U : ℝ → ℝ) (a y : ℝ) (Z h : Ω → ℝ) : ℝ :=
  ∫ ω, Z ω * cappedConjugate U a (y * h ω / Z ω) ∂P

section Capped

variable [IsProbabilityMeasure P] {𝒵 : Set (Ω → ℝ)} (hCD : IsUtilityDualPair P C D)
  (hU : IsInadaUtility U) {a : ℝ} {Z h : Ω → ℝ}
include hCD hU

omit [IsProbabilityMeasure P] in
private theorem integrable_mul_cappedConjugate (h𝒵 : IsDensitySet P 𝒵) (hy : 0 < y)
    (ha : 1 ≤ a) (hZ : Z ∈ 𝒵) (hh : h ∈ D) :
    Integrable (fun ω ↦ Z ω * cappedConjugate U a (y * h ω / Z ω)) P := by
  have ha0 := one_pos.trans_le ha
  have hZ0 := h𝒵.subset hZ
  refine (((h𝒵.integrable Z hZ).mul_const (|U 1| + |U a|)).add
    ((hCD.integrable_right hh).const_mul y)).mono' (hZ0.1.mul
      ((hU.continuous_cappedConjugate ha0).measurable.comp_aemeasurable
        (((hCD.right_subset hh).1.const_mul y).div hZ0.1))).aestronglyMeasurable ?_
  filter_upwards [hZ0.2, (hCD.right_subset hh).2] with ω h1 h2
  have h3 := mul_nonneg hy.le h2
  have h4 := le_mul_cappedConjugate hU h1 h3 one_pos ha
  have h5 := mul_cappedConjugate_le hU ha0 h1 h3
  have h6 := mul_le_mul_of_nonneg_left (neg_abs_le (U 1)) h1
  have h7 := mul_le_mul_of_nonneg_left (le_abs_self (U a)) h1
  have h8 := mul_nonneg h1 (abs_nonneg (U 1))
  have h9 := mul_nonneg h1 (abs_nonneg (U a))
  simp only [Pi.zero_apply] at *
  rw [Real.norm_eq_abs, abs_le, Pi.add_apply]
  constructor <;> linarith

omit [IsProbabilityMeasure P] in
private theorem convex_setOf_cappedDual_le (h𝒵 : IsDensitySet P 𝒵) (hy : 0 < y) (ha : 1 ≤ a)
    (l : ℝ) :
    Convex ℝ {p : (Ω → ℝ) × (Ω → ℝ) | p.1 ∈ 𝒵 ∧ p.2 ∈ D ∧ cappedDual P U a y p.1 p.2 ≤ l} := by
  rintro ⟨Y, h⟩ ⟨hY, hh, h1⟩ ⟨Z, k⟩ ⟨hZ, hk, h2⟩ s t hs ht hst
  have hYZ := h𝒵.convex hY hZ hs ht hst
  have hhk := hCD.isConvexSolidClosed_right.convex hh hk hs ht hst
  refine ⟨hYZ, hhk, ?_⟩
  have hi1 := integrable_mul_cappedConjugate hCD hU h𝒵 hy ha hY hh
  have hi2 := integrable_mul_cappedConjugate hCD hU h𝒵 hy ha hZ hk
  calc cappedDual P U a y (s • Y + t • Z) (s • h + t • k)
      ≤ ∫ ω, (s * (Y ω * cappedConjugate U a (y * h ω / Y ω)) +
          t * (Z ω * cappedConjugate U a (y * k ω / Z ω))) ∂P := by
        refine integral_mono_ae (integrable_mul_cappedConjugate hCD hU h𝒵 hy ha hYZ hhk)
          ((hi1.const_mul s).add (hi2.const_mul t)) ?_
        filter_upwards [(h𝒵.subset hY).2, (h𝒵.subset hZ).2, (hCD.right_subset hh).2,
          (hCD.right_subset hk).2] with ω h1 h2 h3 h4
        have h5 := mul_cappedConjugate_add_le hU (one_pos.trans_le ha) h1 h2
          (mul_nonneg hy.le h3) (mul_nonneg hy.le h4) hs ht
        refine le_trans (le_of_eq ?_) h5
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        congr 3
        ring
    _ = s * cappedDual P U a y Y h + t * cappedDual P U a y Z k := by
        rw [integral_add (hi1.const_mul s) (hi2.const_mul t), integral_const_mul,
          integral_const_mul, cappedDual, cappedDual]
    _ ≤ s * l + t * l :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hs) (mul_le_mul_of_nonneg_left h2 ht)
    _ = l := by rw [← add_mul, hst, one_mul]

omit [IsProbabilityMeasure P] in
/-- The mean of the dual functional with a compensator that makes it nonnegative. -/
private theorem integral_cappedDual_add (h𝒵 : IsDensitySet P 𝒵) (hy : 0 < y) (ha : 1 ≤ a)
    (hZ : Z ∈ 𝒵) (hh : h ∈ D) (δ : ℝ) :
    Integrable (fun ω ↦ Z ω * cappedConjugate U a (y * h ω / Z ω) +
      (δ * (y * h ω) - Z ω * U δ)) P ∧
    ∫ ω, (Z ω * cappedConjugate U a (y * h ω / Z ω) + (δ * (y * h ω) - Z ω * U δ)) ∂P =
      cappedDual P U a y Z h + (δ * y * ∫ ω, h ω ∂P - U δ) := by
  have h1 := integrable_mul_cappedConjugate hCD hU h𝒵 hy ha hZ hh
  have h2 := ((hCD.integrable_right hh).const_mul y).const_mul δ
  have h3 := (h𝒵.integrable Z hZ).mul_const (U δ)
  have h4 : Integrable (fun ω ↦ δ * (y * h ω) - Z ω * U δ) P := h2.sub h3
  refine ⟨h1.add h4, ?_⟩
  rw [integral_add h1 h4, integral_sub h2 h3, integral_const_mul, integral_const_mul,
    integral_mul_const, h𝒵.integral_eq_one Z hZ, one_mul, mul_assoc, cappedDual]

/-- A sequence of pairs with bounds `L n` on the bounded dual functionals gives one pair with the
limit bound for all of them. -/
private theorem exists_forall_cappedDual_le (h𝒵 : IsDensitySet P 𝒵) (hy : 0 < y) {a : ℕ → ℝ}
    (ha : ∀ n, 1 ≤ a n) (ham : Monotone a) {Z h : ℕ → Ω → ℝ} (hZ : ∀ n, Z n ∈ 𝒵)
    (hh : ∀ n, h n ∈ D) {L : ℕ → ℝ} {l : ℝ} (hL : Antitone L) (hl : Tendsto L atTop (𝓝 l))
    (hle : ∀ n, cappedDual P U (a n) y (Z n) (h n) ≤ L n) :
    ∃ Y ∈ 𝒵, ∃ k ∈ D, ∀ n, cappedDual P U (a n) y Y k ≤ l := by
  have ha0 (n) : 0 < a n := one_pos.trans_le (ha n)
  have hmono {m n : ℕ} (hmn : m ≤ n) {Z h : Ω → ℝ} (hZ : Z ∈ 𝒵) (hh : h ∈ D) :
      cappedDual P U (a m) y Z h ≤ cappedDual P U (a n) y Z h := by
    refine integral_mono_ae (integrable_mul_cappedConjugate hCD hU h𝒵 hy (ha m) hZ hh)
      (integrable_mul_cappedConjugate hCD hU h𝒵 hy (ha n) hZ hh) ?_
    filter_upwards [(h𝒵.subset hZ).2] with ω h1
    exact mul_le_mul_of_nonneg_left (hU.cappedConjugate_mono (ha0 m) (ham hmn) _) h1
  obtain ⟨F, G, Y, k, hS, hY, hk⟩ := exists_convexHull_prodMk_tendsto_ae_of_integral_le
    (fun n ↦ (h𝒵.subset (hZ n)).2) (fun n ↦ (hCD.right_subset (hh n)).2)
    (fun n ↦ h𝒵.integrable _ (hZ n)) (fun n ↦ hCD.integrable_right (hh n))
    (fun n ↦ (h𝒵.integral_eq_one _ (hZ n)).le) (fun n ↦ hCD.integral_right_le_one (hh n))
  replace hS (n : ℕ) : F n ∈ 𝒵 ∧ G n ∈ D ∧ cappedDual P U (a n) y (F n) (G n) ≤ L n :=
    convexHull_min (t := {p | p.1 ∈ 𝒵 ∧ p.2 ∈ D ∧ cappedDual P U (a n) y p.1 p.2 ≤ L n})
      (range_subset_iff.2 fun m ↦ ⟨hZ _, hh _, (hmono (Nat.le_add_right n m) (hZ _) (hh _)).trans
        ((hle (n + m)).trans (hL (Nat.le_add_right n m)))⟩)
      (convex_setOf_cappedDual_le hCD hU h𝒵 hy (ha n) (L n)) (hS n)
  have hY𝒵 : Y ∈ 𝒵 := h𝒵.closed F Y (fun n ↦ (hS n).1) hY
  have hkD : k ∈ D := hCD.isConvexSolidClosed_right.closed G k (fun n ↦ (hS n).2.1) hk
  refine ⟨Y, hY𝒵, k, hkD, fun m ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  -- the functional is at least the mean of `Z U δ - δ y h`, with `δ y ≤ ε`
  set δ := min 1 (ε / y) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε hy)
  have hδy : δ * y ≤ ε := by
    calc δ * y ≤ ε / y * y := mul_le_mul_of_nonneg_right (min_le_right _ _) hy.le
      _ = ε := div_mul_cancel₀ _ hy.ne'
  have hδ1 : 0 ≤ δ * y := (mul_pos hδ0 hy).le
  have hcomp (n) := integral_cappedDual_add hCD hU h𝒵 hy (ha m) (hS n).1 (hS n).2.1 δ
  have h1 := (integrable_and_integral_le_of_tendsto (μ := P) (B := 0)
    (u := fun n ω ↦ F n ω * cappedConjugate U (a m) (y * G n ω / F n ω) +
      (δ * (y * G n ω) - F n ω * U δ))
    (f := fun ω ↦ Y ω * cappedConjugate U (a m) (y * k ω / Y ω) + (δ * (y * k ω) - Y ω * U δ))
    (b := fun n ↦ L n + (δ * y - U δ)) (c := l + (δ * y - U δ))
    (fun n ↦ (hcomp n).1) (integrable_zero _ _ _) (fun n ↦ by
      filter_upwards [(h𝒵.subset (hS n).1).2, (hCD.right_subset (hS n).2.1).2] with ω h1 h2
      have := le_mul_cappedConjugate hU h1 (mul_nonneg hy.le h2) hδ0
        ((min_le_left _ _).trans (ha m))
      simp only [Pi.zero_apply]
      linarith) (by
      filter_upwards [eventually_ge_atTop m] with n hn
      rw [(hcomp n).2]
      have h1 := (hmono hn (hS n).1 (hS n).2.1).trans (hS n).2.2
      have h2 := mul_le_mul_of_nonneg_left (hCD.integral_right_le_one (hS n).2.1) hδ1
      linarith) (hl.add_const _) (by
      filter_upwards [hY, hk, ae_all_iff.2 fun n ↦ (h𝒵.subset (hS n).1).2,
        ae_all_iff.2 fun n ↦ (hCD.right_subset (hS n).2.1).2] with ω h1 h2 h3 h4
      have h5 := h2.const_mul y
      exact (tendsto_mul_cappedConjugate hU (ha0 m) h3 (fun n ↦ mul_nonneg hy.le (h4 n)) h1
        h5).add ((h5.const_mul δ).sub (h1.mul_const _)))).2
  rw [(integral_cappedDual_add hCD hU h𝒵 hy (ha m) hY𝒵 hkD δ).2] at h1
  have h3 : 0 ≤ δ * y * ∫ ω, k ω ∂P :=
    mul_nonneg hδ1 (integral_nonneg_of_ae (hCD.right_subset hkD).2)
  linarith

/-- The bounded robust dual problem has an optimiser. -/
private theorem exists_cappedDual_optimiser (h𝒵 : IsDensitySet P 𝒵) (hne : 𝒵.Nonempty)
    (hy : 0 < y) (ha : 1 ≤ a) :
    ∃ Y ∈ 𝒵, ∃ h ∈ D, ∀ Z ∈ 𝒵, ∀ k ∈ D, cappedDual P U a y Y h ≤ cappedDual P U a y Z k := by
  set S : Set ℝ := {r | ∃ Z ∈ 𝒵, ∃ k ∈ D, cappedDual P U a y Z k = r} with hS
  obtain ⟨Z₀, hZ₀⟩ := hne
  obtain ⟨h₀, hh₀, -⟩ := hCD.exists_pos
  have hSne : S.Nonempty := ⟨_, Z₀, hZ₀, h₀, hh₀, rfl⟩
  have hb : BddBelow S := by
    refine ⟨U 1 - y, ?_⟩
    rintro _ ⟨Z, hZ, k, hk, rfl⟩
    obtain ⟨h1, h2⟩ := integral_cappedDual_add hCD hU h𝒵 hy ha hZ hk 1
    have h3 := mul_le_mul_of_nonneg_left (hCD.integral_right_le_one hk) hy.le
    have h4 := integral_nonneg_of_ae (μ := P) (f := fun ω ↦
      Z ω * cappedConjugate U a (y * k ω / Z ω) + (1 * (y * k ω) - Z ω * U 1)) (by
        filter_upwards [(h𝒵.subset hZ).2, (hCD.right_subset hk).2] with ω h1 h2
        have := le_mul_cappedConjugate hU h1 (mul_nonneg hy.le h2) one_pos ha
        simp only [Pi.zero_apply]
        linarith)
    rw [h2] at h4
    linarith
  have hex (n : ℕ) : ∃ Z ∈ 𝒵, ∃ k ∈ D, cappedDual P U a y Z k ≤ sInf S + 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨Z, hZ, k, hk, rfl⟩, h1⟩ := exists_lt_of_csInf_lt hSne
      (lt_add_of_pos_right (sInf S) (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))
    exact ⟨Z, hZ, k, hk, h1.le⟩
  choose Z hZ h hh hle using hex
  obtain ⟨Y, hY, k, hk, h1⟩ := exists_forall_cappedDual_le hCD hU h𝒵 hy (a := fun _ ↦ a)
    (fun _ ↦ ha) monotone_const hZ hh (L := fun n ↦ sInf S + 1 / ((n : ℝ) + 1)) (l := sInf S)
    (fun m n hmn ↦ add_le_add_right (Nat.one_div_le_one_div hmn) _) (by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (sInf S)) hle
  exact ⟨Y, hY, k, hk, fun Z hZ f hf ↦ (h1 0).trans (csInf_le hb ⟨Z, hZ, f, hf, rfl⟩)⟩

end Capped

section Saddle

variable [IsProbabilityMeasure P] {𝒵 : Set (Ω → ℝ)} (hCD : IsUtilityDualPair P C D)
  (hU : IsInadaUtility U) {a : ℝ} {Y Z h k : Ω → ℝ}
include hCD hU

omit [IsProbabilityMeasure P] in
/-- The capped maximisers `X` for the price `y h / Z`. -/
private theorem cappedMaximiser_props (y : ℝ) (ha : 1 ≤ a) (hZ : AEMeasurable Z P)
    (hh : h ∈ D) : (∀ ω, 0 < cappedMaximiser U a (y * h ω / Z ω) ∧
      cappedMaximiser U a (y * h ω / Z ω) ≤ a) ∧
      AEMeasurable (fun ω ↦ cappedMaximiser U a (y * h ω / Z ω)) P ∧
      AEMeasurable (fun ω ↦ U (cappedMaximiser U a (y * h ω / Z ω))) P := by
  have ha0 := one_pos.trans_le ha
  have hm := ((hCD.right_subset hh).1.const_mul y).div hZ
  refine ⟨fun ω ↦ ⟨hU.cappedMaximiser_pos ha0 _, hU.cappedMaximiser_le ha0 _⟩,
    (hU.continuous_cappedMaximiser ha0).measurable.comp_aemeasurable hm, ?_⟩
  exact (hU.continuousOn.comp_continuous (hU.continuous_cappedMaximiser ha0)
    fun z ↦ hU.cappedMaximiser_pos ha0 z).measurable.comp_aemeasurable hm

omit [IsProbabilityMeasure P] in
/-- For a density `Z > 0` and the capped maximiser `X` for `y h / Z`, the utility `U(X)` is
integrable under each density bounded by a multiple of `Z`. -/
private theorem integrable_mul_apply_cappedMaximiser (h𝒵 : IsDensitySet P 𝒵) (hy : 0 < y)
    (ha : 1 ≤ a) (hZ : Z ∈ 𝒵) (hpos : ∀ᵐ ω ∂P, 0 < Z ω) (hh : h ∈ D) (hY : Y ∈ nonnegL0 P) {c : ℝ}
    (hle : ∀ᵐ ω ∂P, Y ω ≤ c * Z ω) :
    Integrable (fun ω ↦ Y ω * U (cappedMaximiser U a (y * h ω / Z ω))) P := by
  have hm := (cappedMaximiser_props hCD hU y ha (h𝒵.subset hZ).1 hh).2.2
  refine ((((h𝒵.integrable Z hZ).mul_const (|U 1| + |U a|)).add
    ((hCD.integrable_right hh).const_mul y)).const_mul c).mono'
      (hY.1.mul hm).aestronglyMeasurable ?_
  filter_upwards [hpos, hle, hY.2, (hCD.right_subset hh).2] with ω h1 h2 h3 h4
  have h5 := abs_mul_cappedMaximiser_le hU ha h1 (mul_nonneg hy.le h4)
  have h3 : 0 ≤ Y ω := h3
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_left (h3.trans h2) h1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h3, Pi.add_apply]
  rw [abs_mul, abs_of_pos h1] at h5
  calc Y ω * |U (cappedMaximiser U a (y * h ω / Z ω))|
      ≤ c * Z ω * |U (cappedMaximiser U a (y * h ω / Z ω))| :=
        mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    _ = c * (Z ω * |U (cappedMaximiser U a (y * h ω / Z ω))|) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 hc

omit [IsProbabilityMeasure P] in
/-- First-order condition in the dual element: the wealth `X` at an optimal pair costs at most as
much under any element of `D` as under the optimal one. -/
private theorem integral_cappedMaximiser_mul_le (h𝒵 : IsDensitySet P 𝒵) (hy : 0 < y) (ha : 1 ≤ a)
    (hY : Y ∈ 𝒵) (hpos : ∀ᵐ ω ∂P, 0 < Y ω) (hh : h ∈ D)
    (hopt : ∀ k ∈ D, cappedDual P U a y Y h ≤ cappedDual P U a y Y k) (hk : k ∈ D) :
    ∫ ω, cappedMaximiser U a (y * h ω / Y ω) * k ω ∂P ≤
      ∫ ω, cappedMaximiser U a (y * h ω / Y ω) * h ω ∂P := by
  have ha0 := one_pos.trans_le ha
  have hX {f : Ω → ℝ} (hf : f ∈ D) := cappedMaximiser_props hCD hU y ha (h𝒵.subset hY).1 hf
  have hbd {f : Ω → ℝ} (hf : f ∈ D) (ω) : ‖cappedMaximiser U a (y * f ω / Y ω)‖ ≤ a := by
    rw [Real.norm_eq_abs, abs_of_pos ((hX hf).1 ω).1]
    exact ((hX hf).1 ω).2
  have hi {f f' : Ω → ℝ} (hf : f ∈ D) (hf' : f' ∈ D) :
      Integrable (fun ω ↦ cappedMaximiser U a (y * f ω / Y ω) * f' ω) P :=
    (hCD.integrable_right hf').bdd_mul (hX hf).2.1.aestronglyMeasurable (ae_of_all _ (hbd hf))
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ht0 (n) : 0 < t n := Nat.one_div_pos_of_nat
  have ht1 (n) : t n ≤ 1 := by
    simpa [t] using Nat.one_div_le_one_div (α := ℝ) (Nat.zero_le n)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let m : ℕ → Ω → ℝ := fun n ↦ (1 - t n) • h + t n • k
  have hmD (n) : m n ∈ D := hCD.isConvexSolidClosed_right.convex hh hk (by linarith [ht1 n])
    (ht0 n).le (by ring)
  have hsub (n) : 0 ≤ ∫ ω, cappedMaximiser U a (y * m n ω / Y ω) * (h ω - k ω) ∂P := by
    have hi1 := integrable_mul_cappedConjugate hCD hU h𝒵 hy ha hY hh
    have hi2 := integrable_mul_cappedConjugate hCD hU h𝒵 hy ha hY (hmD n)
    have hi3 : Integrable (fun ω ↦ cappedMaximiser U a (y * m n ω / Y ω) * (h ω - k ω)) P := by
      simpa only [mul_sub, Pi.sub_def] using (hi (hmD n) hh).sub (hi (hmD n) hk)
    have h1 : cappedDual P U a y Y (m n) - cappedDual P U a y Y h ≤
        y * t n * ∫ ω, cappedMaximiser U a (y * m n ω / Y ω) * (h ω - k ω) ∂P := by
      rw [cappedDual, cappedDual, ← integral_sub hi2 hi1, ← integral_const_mul]
      refine integral_mono_ae (hi2.sub hi1) (hi3.const_mul _) ?_
      filter_upwards [hpos, (hCD.right_subset hh).2] with ω h1 h2
      have h3 := le_mul_cappedConjugate hU h1.le (mul_nonneg hy.le h2) ((hX (hmD n)).1 ω).1
        ((hX (hmD n)).1 ω).2
      rw [mul_cappedConjugate_eq h1 a (y * m n ω)]
      have h4 : m n ω = h ω - t n * (h ω - k ω) := by
        simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have h5 : cappedMaximiser U a (y * m n ω / Y ω) * (y * m n ω) =
          cappedMaximiser U a (y * m n ω / Y ω) * (y * h ω) -
            y * t n * (cappedMaximiser U a (y * m n ω / Y ω) * (h ω - k ω)) := by
        nth_rw 2 [h4]
        ring
      linarith
    exact nonneg_of_mul_nonneg_right ((sub_nonneg.2 (hopt _ (hmD n))).trans h1)
      (mul_pos hy (ht0 n))
  have hlim : Tendsto (fun n ↦ ∫ ω, cappedMaximiser U a (y * m n ω / Y ω) * (h ω - k ω) ∂P) atTop
      (𝓝 (∫ ω, cappedMaximiser U a (y * h ω / Y ω) * (h ω - k ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ a * ‖h ω - k ω‖)
      (fun n ↦ ((hX (hmD n)).2.1.mul ((hCD.right_subset hh).1.sub
        (hCD.right_subset hk).1)).aestronglyMeasurable)
      ((((hCD.integrable_right hh).sub (hCD.integrable_right hk)).norm).const_mul a)
      (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbd (hmD n) ω) (norm_nonneg _)
    · have h1 : Tendsto (fun n ↦ y * m n ω / Y ω) atTop (𝓝 (y * h ω / Y ω)) := by
        have h2 : Tendsto (fun n ↦ y * ((1 - t n) * h ω + t n * k ω) / Y ω) atTop
            (𝓝 (y * ((1 - 0) * h ω + 0 * k ω) / Y ω)) :=
          ((((ht.const_sub 1).mul_const _).add (ht.mul_const _)).const_mul y).div_const _
        simpa [m] using h2
      exact (((hU.continuous_cappedMaximiser ha0).tendsto _).comp h1).mul_const _
  have h1 := ge_of_tendsto' hlim hsub
  simp only [mul_sub] at h1
  rw [integral_sub (hi hh hh) (hi hh hk)] at h1
  linarith

omit [IsProbabilityMeasure P] in
/-- First-order condition in the density: the wealth `X` at an optimal pair has the least expected
utility under the optimal density. -/
private theorem integral_mul_apply_cappedMaximiser_le (h𝒵 : IsDensitySet P 𝒵)
    (hall : ∀ Z ∈ 𝒵, ∀ᵐ ω ∂P, 0 < Z ω) (hy : 0 < y) (ha : 1 ≤ a) (hY : Y ∈ 𝒵) (hh : h ∈ D)
    (hopt : ∀ Z ∈ 𝒵, cappedDual P U a y Y h ≤ cappedDual P U a y Z h) (hZ : Z ∈ 𝒵) :
    Integrable (fun ω ↦ Z ω * U (cappedMaximiser U a (y * h ω / Y ω))) P ∧
      ∫ ω, Y ω * U (cappedMaximiser U a (y * h ω / Y ω)) ∂P ≤
        ∫ ω, Z ω * U (cappedMaximiser U a (y * h ω / Y ω)) ∂P := by
  have ha0 := one_pos.trans_le ha
  have hX {W : Ω → ℝ} (hW : W ∈ 𝒵) := cappedMaximiser_props hCD hU y ha (h𝒵.subset hW).1 hh
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1 + 1)
  have ht0 (n) : 0 < t n := by positivity
  have ht2 (n) : t n ≤ 1 / 2 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact one_div_le_one_div_of_le two_pos (by linarith)
  have ht : Tendsto t atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [t, Function.comp_def] using this
  let m : ℕ → Ω → ℝ := fun n ↦ (1 - t n) • Y + t n • Z
  have hm𝒵 (n) : m n ∈ 𝒵 := h𝒵.convex hY hZ (by linarith [ht2 n]) (ht0 n).le (by ring)
  have hmω (n ω) : m n ω = (1 - t n) * Y ω + t n * Z ω := rfl
  have hiY (n) := integrable_mul_apply_cappedMaximiser hCD hU h𝒵 hy ha (hm𝒵 n) (hall _ (hm𝒵 n))
    hh (h𝒵.subset hY) (c := 2) (by
      filter_upwards [hall Y hY, hall Z hZ] with ω h1 h2
      have h3 := mul_nonneg (sub_nonneg.2 (ht2 n)) h1.le
      have h4 := mul_pos (ht0 n) h2
      rw [hmω]
      linarith)
  have hiZ (n) := integrable_mul_apply_cappedMaximiser hCD hU h𝒵 hy ha (hm𝒵 n) (hall _ (hm𝒵 n))
    hh (h𝒵.subset hZ) (c := (t n)⁻¹) (by
      filter_upwards [hall Y hY] with ω h1
      have h3 : 0 ≤ (1 - t n) * Y ω := mul_nonneg (by linarith [ht2 n]) h1.le
      rw [hmω, mul_add, inv_mul_cancel_left₀ (ht0 n).ne']
      exact le_add_of_nonneg_left (mul_nonneg (inv_pos.2 (ht0 n)).le h3))
  have hsub (n) : ∫ ω, (Y ω * U (cappedMaximiser U a (y * h ω / m n ω)) -
      Z ω * U (cappedMaximiser U a (y * h ω / m n ω))) ∂P ≤ 0 := by
    have hi1 := integrable_mul_cappedConjugate hCD hU h𝒵 hy ha hY hh
    have hi2 := integrable_mul_cappedConjugate hCD hU h𝒵 hy ha (hm𝒵 n) hh
    have h1 : t n * ∫ ω, (Y ω * U (cappedMaximiser U a (y * h ω / m n ω)) -
        Z ω * U (cappedMaximiser U a (y * h ω / m n ω))) ∂P ≤
        cappedDual P U a y Y h - cappedDual P U a y (m n) h := by
      rw [cappedDual, cappedDual, ← integral_sub hi1 hi2, ← integral_const_mul]
      refine integral_mono_ae (((hiY n).sub (hiZ n)).const_mul _) (hi1.sub hi2) ?_
      filter_upwards [hall Y hY, hall _ (hm𝒵 n), (hCD.right_subset hh).2] with ω h1 h2 h3
      have h4 := le_mul_cappedConjugate hU h1.le (mul_nonneg hy.le h3) ((hX (hm𝒵 n)).1 ω).1
        ((hX (hm𝒵 n)).1 ω).2
      rw [mul_cappedConjugate_eq h2 a (y * h ω)]
      have h5 : m n ω * U (cappedMaximiser U a (y * h ω / m n ω)) =
          Y ω * U (cappedMaximiser U a (y * h ω / m n ω)) -
            t n * (Y ω * U (cappedMaximiser U a (y * h ω / m n ω)) -
              Z ω * U (cappedMaximiser U a (y * h ω / m n ω))) := by
        nth_rw 1 [hmω]
        ring
      linarith
    exact nonpos_of_mul_nonpos_right (h1.trans (sub_nonpos.2 (hopt _ (hm𝒵 n)))) (ht0 n)
  set c := |U 1| + |U a| with hc
  have hc0 : 0 ≤ c := by positivity
  have hiB : Integrable (fun ω ↦ -(2 * ((Y ω + Z ω) * c + y * h ω) + Z ω * c)) P :=
    (((((h𝒵.integrable Y hY).add (h𝒵.integrable Z hZ)).mul_const c).add
      ((hCD.integrable_right hh).const_mul y)).const_mul 2 |>.add
        ((h𝒵.integrable Z hZ).mul_const c)).neg
  obtain ⟨hi, hle⟩ := integrable_and_integral_le_of_tendsto (fun n ↦ (hiY n).sub (hiZ n)) hiB
    (fun n ↦ by
      filter_upwards [hall Y hY, hall Z hZ, hall _ (hm𝒵 n), (hCD.right_subset hh).2]
        with ω h1 h2 h3 h4
      have h5 := abs_mul_cappedMaximiser_le hU ha h3 (mul_nonneg hy.le h4)
      have h6 := hU.strictMonoOn.monotoneOn ((hX (hm𝒵 n)).1 ω).1 ha0 ((hX (hm𝒵 n)).1 ω).2
      set v := U (cappedMaximiser U a (y * h ω / m n ω))
      rw [abs_mul, abs_of_pos h3] at h5
      have h7 : Y ω ≤ 2 * m n ω := by
        have h3 := mul_nonneg (sub_nonneg.2 (ht2 n)) h1.le
        have h4 := mul_pos (ht0 n) h2
        rw [hmω]
        linarith
      have h8 : m n ω ≤ Y ω + Z ω := by
        have h3 := mul_nonneg (ht0 n).le h1.le
        have h4 := mul_nonneg (show 0 ≤ 1 - t n by linarith [ht2 n]) h2.le
        rw [hmω]
        linarith
      have h9 : -(Y ω * |v|) ≤ Y ω * v := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_abs_le v) h1.le
      have h10 := mul_le_mul_of_nonneg_right h7 (abs_nonneg v)
      have h11 := mul_le_mul_of_nonneg_right h8 hc0
      have h12 : Z ω * v ≤ Z ω * c := mul_le_mul_of_nonneg_left
        (h6.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))) h2.le
      simp only [Pi.sub_apply]
      linarith)
    (.of_forall hsub) (tendsto_const_nhds (x := (0 : ℝ)))
    (f := fun ω ↦ Y ω * U (cappedMaximiser U a (y * h ω / Y ω)) -
      Z ω * U (cappedMaximiser U a (y * h ω / Y ω))) (by
      filter_upwards [hall Y hY] with ω h1
      have h2 : Tendsto (fun n ↦ m n ω) atTop (𝓝 (Y ω)) := by
        have h3 : Tendsto (fun n ↦ (1 - t n) * Y ω + t n * Z ω) atTop
            (𝓝 ((1 - 0) * Y ω + 0 * Z ω)) :=
          ((ht.const_sub 1).mul_const _).add (ht.mul_const _)
        simpa [m] using h3
      have h4 : Tendsto (fun n ↦ U (cappedMaximiser U a (y * h ω / m n ω))) atTop
          (𝓝 (U (cappedMaximiser U a (y * h ω / Y ω)))) :=
        ((hU.continuousOn.comp_continuous (hU.continuous_cappedMaximiser ha0)
          fun z ↦ hU.cappedMaximiser_pos ha0 z).tendsto _).comp
          (tendsto_const_nhds.div h2 h1.ne')
      exact (h4.const_mul _).sub (h4.const_mul _))
  have hiYY := integrable_mul_apply_cappedMaximiser hCD hU h𝒵 hy ha hY (hall Y hY) hh
    (h𝒵.subset hY) (c := 1) (ae_of_all _ fun ω ↦ (one_mul _).ge)
  have hiZY : Integrable (fun ω ↦ Z ω * U (cappedMaximiser U a (y * h ω / Y ω))) P := by
    refine (hiYY.sub hi).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.sub_apply, sub_sub_cancel]
  refine ⟨hiZY, ?_⟩
  rw [integral_sub hiYY hiZY] at hle
  linarith

/-- **The saddle point of the bounded problem**, for a set of positive densities: a wealth
`X ∈ x C` whose expected utility under every density of the set is at least the bounded dual value
at a pair of the set and `D`, plus `x y`. -/
private theorem exists_saddle (h𝒵 : IsDensitySet P 𝒵) (hne : 𝒵.Nonempty)
    (hall : ∀ Z ∈ 𝒵, ∀ᵐ ω ∂P, 0 < Z ω) (hy : 0 < y) (ha : 1 ≤ a) :
    ∃ Y ∈ 𝒵, ∃ h ∈ D, ∃ X : Ω → ℝ, ∃ x, 0 < x ∧ (∀ ω, 0 < X ω ∧ X ω ≤ a) ∧
      (fun ω ↦ X ω / x) ∈ C ∧ ∀ Z ∈ 𝒵, Integrable (fun ω ↦ Z ω * U (X ω)) P ∧
        cappedDual P U a y Y h + x * y ≤ ∫ ω, Z ω * U (X ω) ∂P := by
  obtain ⟨Y, hY, h, hh, hopt⟩ := exists_cappedDual_optimiser hCD hU h𝒵 hne hy ha
  obtain ⟨hX, hXm, -⟩ := cappedMaximiser_props hCD hU y ha (h𝒵.subset hY).1 hh
  obtain ⟨h₀, hh₀, hpos⟩ := hCD.exists_pos
  set X : Ω → ℝ := fun ω ↦ cappedMaximiser U a (y * h ω / Y ω) with hXdef
  have hi {k : Ω → ℝ} (hk : k ∈ D) : Integrable (fun ω ↦ X ω * k ω) P :=
    (hCD.integrable_right hk).bdd_mul hXm.aestronglyMeasurable (c := a) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hX ω).1]
      exact (hX ω).2)
  have hle {k : Ω → ℝ} (hk : k ∈ D) : ∫ ω, X ω * k ω ∂P ≤ ∫ ω, X ω * h ω ∂P :=
    integral_cappedMaximiser_mul_le hCD hU h𝒵 hy ha hY (hall Y hY) hh
      (fun k hk ↦ hopt Y hY k hk) hk
  have hx0 : 0 < ∫ ω, X ω * h ω ∂P := by
    refine lt_of_lt_of_le ?_ (hle hh₀)
    refine (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun ω hω ↦
      (mul_pos (hX ω).1 hω).le) (hi hh₀)).2 ?_
    have h1 : Function.support (fun ω ↦ X ω * h₀ ω) =ᵐ[P] univ :=
      eventuallyEqSet_univ.2 (hpos.mono fun ω hω ↦ (mul_pos (hX ω).1 hω).ne')
    rw [measure_congr h1]
    simp
  refine ⟨Y, hY, h, hh, X, _, hx0, hX, hCD.div_mem_left hx0
    ⟨hXm, ae_of_all _ fun ω ↦ (hX ω).1.le⟩ fun k hk ↦ ⟨hi hk, hle hk⟩, fun Z hZ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := integral_mul_apply_cappedMaximiser_le hCD hU h𝒵 hall hy ha hY hh
    (fun Z hZ ↦ hopt Z hZ h hh) hZ
  refine ⟨h1, le_trans (le_of_eq ?_) h2⟩
  rw [cappedDual, mul_comm, ← integral_const_mul, ← integral_add
    (integrable_mul_cappedConjugate hCD hU h𝒵 hy ha hY hh) ((hi hh).const_mul y)]
  refine integral_congr_ae ?_
  filter_upwards [hall Y hY] with ω h3
  rw [mul_cappedConjugate_eq h3]
  simp only [hXdef]
  ring

end Saddle

/-! ### The dual functional at one prior -/

section Limit

variable [IsProbabilityMeasure P] {𝒵 : Set (Ω → ℝ)} (hCD : IsUtilityDualPair P C D)
  (hU : IsInadaUtility U) {a : ℝ} {Z Z₀ h : Ω → ℝ}
include hCD hU

/-- One bounded problem, for the densities `(1 - ε) Z + ε Z₀` with `Z₀ > 0`: a bound `S + x y` of
the robust utility of bounded wealth bounds the bounded dual functional at one pair. -/
private theorem exists_cappedDual_le (h𝒵 : IsDensitySet P 𝒵) (hZ₀ : Z₀ ∈ 𝒵)
    (hpos : ∀ᵐ ω ∂P, 0 < Z₀ ω) (hy : 0 < y) (ha : 1 ≤ a) {ε S : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hS : ∀ x, 0 < x → ∀ X : Ω → ℝ, (∀ ω, 0 < X ω) → (fun ω ↦ X ω / x) ∈ C → ∀ c : ℝ,
      (∀ Z ∈ 𝒵, Integrable (fun ω ↦ Z ω * U (X ω)) P ∧ c ≤ ∫ ω, Z ω * U (X ω) ∂P) →
        c ≤ S + x * y) :
    ∃ Z ∈ 𝒵, ∃ h ∈ D, cappedDual P U a y Z h ≤ (1 - ε) * S + ε * U a := by
  obtain ⟨hsub, hmix⟩ := h𝒵.mix hZ₀ hε
  have h1ε : 0 < 1 - ε := sub_pos.2 hε.2
  obtain ⟨Y, hY, h, hh, X, x, hx, hX, hXC, hsad⟩ := exists_saddle hCD hU hmix ⟨_, Z₀, hZ₀, rfl⟩ (by
    rintro _ ⟨Z, hZ, rfl⟩
    filter_upwards [hpos, (h𝒵.subset hZ).2] with ω h1 h2
    exact add_pos_of_nonneg_of_pos (mul_nonneg h1ε.le h2) (mul_pos hε.1 h1)) hy ha
  refine ⟨Y, hsub hY, h, hh, ?_⟩
  have h0 : Integrable (fun ω ↦ Z₀ ω * U (X ω)) P := by
    refine (hsad _ ⟨Z₀, hZ₀, rfl⟩).1.congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h0a : ∫ ω, Z₀ ω * U (X ω) ∂P ≤ U a := by
    calc ∫ ω, Z₀ ω * U (X ω) ∂P ≤ ∫ ω, Z₀ ω * U a ∂P := by
          refine integral_mono_ae h0 ((h𝒵.integrable Z₀ hZ₀).mul_const _) ?_
          filter_upwards [hpos] with ω h1
          exact mul_le_mul_of_nonneg_left (hU.strictMonoOn.monotoneOn (hX ω).1
            (one_pos.trans_le ha) (hX ω).2) h1.le
      _ = U a := by rw [integral_mul_const, h𝒵.integral_eq_one Z₀ hZ₀, one_mul]
  have hc := hS x hx X (fun ω ↦ (hX ω).1) hXC
    ((cappedDual P U a y Y h + x * y - ε * U a) / (1 - ε)) fun Z hZ ↦ by
      obtain ⟨h1, h2⟩ := hsad _ ⟨Z, hZ, rfl⟩
      have h3 : (fun ω ↦ Z ω * U (X ω)) = fun ω ↦ (1 - ε)⁻¹ *
          (((1 - ε) • Z + ε • Z₀) ω * U (X ω) - ε * (Z₀ ω * U (X ω))) := by
        ext ω
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
        ring
      have h4 := h1.sub (h0.const_mul ε)
      rw [h3]
      refine ⟨h4.const_mul _, ?_⟩
      rw [integral_const_mul, integral_sub h1 (h0.const_mul ε), integral_const_mul, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 h1ε).le
      have := mul_le_mul_of_nonneg_left h0a hε.1.le
      linarith
  rw [div_le_iff₀ h1ε] at hc
  have := mul_pos hε.1 (mul_pos hx hy)
  linarith

/-- The limit of the bounded problems: one density and one dual element serve all caps. -/
private theorem exists_forall_cappedDual_le_of_bound (h𝒵 : IsDensitySet P 𝒵) (hZ₀ : Z₀ ∈ 𝒵)
    (hpos : ∀ᵐ ω ∂P, 0 < Z₀ ω) (hy : 0 < y) {S : ℝ}
    (hS : ∀ x, 0 < x → ∀ X : Ω → ℝ, (∀ ω, 0 < X ω) → (fun ω ↦ X ω / x) ∈ C → ∀ c : ℝ,
      (∀ Z ∈ 𝒵, Integrable (fun ω ↦ Z ω * U (X ω)) P ∧ c ≤ ∫ ω, Z ω * U (X ω) ∂P) →
        c ≤ S + x * y) :
    ∃ Z ∈ 𝒵, ∃ h ∈ D, ∀ n : ℕ, cappedDual P U ((n : ℝ) + 1) y Z h ≤ S := by
  have hn (n : ℕ) : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ha (n : ℕ) : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [hn n]
  have hu (n : ℕ) : 0 < 1 + |U ((n : ℝ) + 1)| := by positivity
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹ * (1 + |U ((n : ℝ) + 1)|)⁻¹
  have hn2 (n : ℕ) : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.2 (by linarith [hn n])
  have hε0 (n) : 0 < ε n := mul_pos (hn2 n) (inv_pos.2 (hu n))
  have hεle (n) : ε n ≤ ((n : ℝ) + 2)⁻¹ :=
    mul_le_of_le_one_right (hn2 n).le (inv_le_one_of_one_le₀
      (le_add_of_nonneg_right (abs_nonneg _)))
  have hε1 (n) : ε n < 1 := (hεle n).trans_lt (inv_lt_one_of_one_lt₀ (by linarith [hn n]))
  have hεU (n) : ε n * U ((n : ℝ) + 1) ≤ ((n : ℝ) + 2)⁻¹ := by
    have h1 : ε n * (1 + |U ((n : ℝ) + 1)|) = ((n : ℝ) + 2)⁻¹ := by
      simp only [ε]
      rw [mul_assoc, inv_mul_cancel₀ (hu n).ne', mul_one]
    rw [← h1]
    exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (U ((n : ℝ) + 1))]) (hε0 n).le
  choose Z hZ h hh hle using fun n ↦
    exists_cappedDual_le hCD hU h𝒵 hZ₀ hpos hy (ha n) ⟨hε0 n, hε1 n⟩ hS
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine exists_forall_cappedDual_le hCD hU h𝒵 hy ha
    (fun m n hmn ↦ add_le_add_left (Nat.cast_le.2 hmn) 1) hZ hh
    (L := fun n ↦ S + (|S| + 1) * ((n : ℝ) + 2)⁻¹) (fun m n hmn ↦ ?_) ?_ fun n ↦ (hle n).trans ?_
  · refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
    exact inv_anti₀ (by linarith [hn m]) (add_le_add_left (Nat.cast_le.2 hmn) 2)
  · simpa using (hlim.const_mul (|S| + 1)).const_add S
  · have h1 := mul_le_mul_of_nonneg_left (neg_le_abs S) (hε0 n).le
    have h2 := mul_le_mul_of_nonneg_right (hεle n) (abs_nonneg S)
    linarith [hεU n]

end Limit

/-! ### Weak duality and elementary bounds -/

/-- The robust value is at most the value under each prior. -/
theorem robustUtilityValue_le (hQ : Q ∈ 𝒬) (U : ℝ → ℝ) (C : Set (Ω → ℝ)) (x : ℝ) :
    robustUtilityValue 𝒬 U C x ≤ primalUtilityValue Q U C x :=
  iSup₂_mono fun _ _ ↦ iInf₂_le Q hQ

/-- The robust dual value is at most the dual value under each prior. -/
theorem robustDualValue_le (hQ : Q ∈ 𝒬) (U : ℝ → ℝ) (C : Set (Ω → ℝ)) (y : ℝ) :
    robustDualValue 𝒬 U C y ≤ dualUtilityValue Q U (polarL0 Q C) y :=
  iInf₂_le Q hQ

namespace IsUtilityDualPair

variable [SigmaFinite P] (hCD : IsUtilityDualPair P C D)
include hCD

/-- **Weak duality under another measure**: `u_Q(x) ≤ v_Q(y) + x y` for a probability measure
`Q ≪ P`, where `v_Q` is taken over the polar of `C` for `Q`. -/
theorem primalUtilityValue_le_add_of_absolutelyContinuous [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (hx : 0 < x) (hy : 0 < y) : primalUtilityValue Q U C x ≤
      dualUtilityValue Q U (polarL0 Q C) y + ((x * y : ℝ) : EReal) := by
  rw [← hCD.primalUtilityValue_polarL0_polarL0 hQP]
  exact (hCD.of_absolutelyContinuous hQP).primalUtilityValue_le_add hx hy

end IsUtilityDualPair

namespace IsPriorSet

section Elementary

variable (h𝒬 : IsPriorSet P 𝒬)
include h𝒬

/-- A set of priors is not empty. -/
theorem exists_mem : ∃ Q, Q ∈ 𝒬 :=
  let ⟨Q, hQ, _⟩ := h𝒬.exists_absolutelyContinuous
  ⟨Q, hQ⟩

/-- Constant wealth gives `U(x) ≤ u(x)`, because `1 ∈ C`. -/
theorem coe_le_robustUtilityValue (h1 : (fun _ ↦ 1) ∈ C) (hx : 0 < x) :
    (U x : EReal) ≤ robustUtilityValue 𝒬 U C x := by
  refine le_iSup₂_of_le _ h1 (le_iInf₂ fun Q hQ ↦ ?_)
  have := h𝒬.isProbabilityMeasure Q hQ
  simp [extendedUtility_of_pos U hx]

/-- The robust value is increasing in the wealth. -/
theorem monotone_robustUtilityValue (hC : C ⊆ nonnegL0 P) (hU : IsInadaUtility U) :
    Monotone (robustUtilityValue 𝒬 U C) := fun x z hxz ↦
  iSup₂_mono fun g hg ↦ iInf₂_mono fun Q hQ ↦ erealIntegral_mono (by
    filter_upwards [(h𝒬.absolutelyContinuous Q hQ).ae_le (hC hg).2] with ω hω
    exact monotone_extendedUtility hU.strictMonoOn.monotoneOn (mul_le_mul_of_nonneg_right hxz hω))

variable [SigmaFinite P] (hCD : IsUtilityDualPair P C D)
include hCD

/-- **Weak duality**: `u(x) ≤ v(y) + x y`. -/
theorem robustUtilityValue_le_add (hx : 0 < x) (hy : 0 < y) :
    robustUtilityValue 𝒬 U C x ≤ robustDualValue 𝒬 U C y + ((x * y : ℝ) : EReal) := by
  rw [← EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
  refine le_iInf₂ fun Q hQ ↦ ?_
  rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
  have := h𝒬.isProbabilityMeasure Q hQ
  exact (robustUtilityValue_le hQ U C x).trans
    (hCD.primalUtilityValue_le_add_of_absolutelyContinuous (h𝒬.absolutelyContinuous Q hQ) hx hy)

/-- The robust dual value at `y > 0` is above `-∞`. -/
theorem bot_lt_robustDualValue (hy : 0 < y) : ⊥ < robustDualValue 𝒬 U C y := by
  refine bot_lt_iff_ne_bot.2 fun h ↦ ?_
  have h1 := (h𝒬.coe_le_robustUtilityValue (U := U) hCD.one_mem one_pos).trans
    (h𝒬.robustUtilityValue_le_add hCD one_pos hy)
  rw [h, EReal.bot_add] at h1
  exact (EReal.bot_lt_coe _).not_ge h1

end Elementary

section Duality

variable [IsProbabilityMeasure P] (h𝒬 : IsPriorSet P 𝒬) (hCD : IsUtilityDualPair P C D)
  (hU : IsInadaUtility U)
include h𝒬 hCD hU

/-- If `u(x) ≤ S + x y` for all `x > 0`, some prior and some element of the polar of `C` for it have
a dual functional of at most `S`. -/
private theorem exists_erealIntegral_le (hy : 0 < y) {S : ℝ} (hS : ∀ x, 0 < x →
    robustUtilityValue 𝒬 U C x ≤ ((S + x * y : ℝ) : EReal)) : ∃ Q ∈ 𝒬, ∃ h ∈ polarL0 Q C,
      erealIntegral Q (fun ω ↦ utilityConjugate U (y * h ω)) ≤ S := by
  obtain ⟨Q₀, hQ₀, hPQ₀⟩ := h𝒬.exists_absolutelyContinuous
  obtain ⟨Z₀, hZ₀, hpos⟩ := exists_mem_lawDensities_pos hQ₀
    ⟨h𝒬.isProbabilityMeasure Q₀ hQ₀, h𝒬.absolutelyContinuous Q₀ hQ₀, hPQ₀⟩
  have hden {Z : Ω → ℝ} (hZ : Z ∈ nonnegL0 P) {f : Ω → ℝ}
      (hf : Integrable (fun ω ↦ Z ω * f ω) P) :
      Integrable f (P.withDensity fun ω ↦ ENNReal.ofReal (Z ω)) ∧
        ∫ ω, f ω ∂(P.withDensity fun ω ↦ ENNReal.ofReal (Z ω)) = ∫ ω, Z ω * f ω ∂P := by
    have h1 : (fun ω ↦ (ENNReal.ofReal (Z ω)).toReal • f ω) =ᵐ[P] fun ω ↦ Z ω * f ω := by
      filter_upwards [hZ.2] with ω hω
      rw [ENNReal.toReal_ofReal hω, smul_eq_mul]
    have h2 : ∀ᵐ ω ∂P, ENNReal.ofReal (Z ω) < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    exact ⟨(integrable_withDensity_iff_integrable_smul₀' hZ.1.ennreal_ofReal h2).2
      (hf.congr h1.symm), (integral_withDensity_eq_integral_toReal_smul₀ hZ.1.ennreal_ofReal h2
        f).trans (integral_congr_ae h1)⟩
  obtain ⟨Z, hZ, h, hh, hle⟩ := exists_forall_cappedDual_le_of_bound hCD hU h𝒬.isDensitySet hZ₀
    hpos hy (S := S) fun x hx X hX hXC c hc ↦ by
      refine EReal.coe_le_coe_iff.1 (le_trans ?_ (hS x hx))
      refine le_iSup₂_of_le _ hXC (le_iInf₂ fun Q hQ ↦ ?_)
      have := h𝒬.isProbabilityMeasure Q hQ
      obtain ⟨Z, hZ, rfl⟩ := exists_mem_lawDensities hQ (h𝒬.absolutelyContinuous Q hQ)
      obtain ⟨h1, h2⟩ := hden hZ.1 (hc Z hZ).1
      simp only [mul_div_cancel₀ _ hx.ne', extendedUtility_of_pos U (hX _)]
      rw [erealIntegral_coe h1, h2]
      exact EReal.coe_le_coe_iff.2 (hc Z hZ).2
  refine ⟨_, hZ.2, _, div_mem_polarL0_withDensity hCD.left_subset hZ.1 (hCD.right ▸ hh), ?_⟩
  have ha0 (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  have hi (n : ℕ) := hden hZ.1 (integrable_mul_cappedConjugate hCD hU h𝒬.isDensitySet hy
    (le_add_of_nonneg_left n.cast_nonneg) hZ hh)
  simp only [← mul_div_assoc]
  refine erealIntegral_le_of_monotone (fun n : ℕ ↦ (hi n).1) (ae_of_all _ fun ω m n hmn ↦
    hU.cappedConjugate_mono (ha0 m) (add_le_add_left (Nat.cast_le.2 hmn) 1) _)
    (fun n ↦ (hi n).2.trans_le (hle n)) (ae_of_all _ fun ω c hc ↦ ?_)
  exact hU.utilityConjugate_le_of_cappedConjugate_le
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    fun n ↦ EReal.coe_le_coe_iff.2 (hc n)

/-- If the conjugate of the robust value is finite at `y`, it bounds the dual functional at one
prior and one element of the polar of `C` for it. -/
private theorem exists_erealIntegral_le_iSup (hy : 0 < y)
    (hS : (⨆ x ∈ Ioi (0 : ℝ), (robustUtilityValue 𝒬 U C x - ((x * y : ℝ) : EReal))) < ⊤) :
    ∃ Q ∈ 𝒬, ∃ h ∈ polarL0 Q C, erealIntegral Q (fun ω ↦ utilityConjugate U (y * h ω)) ≤
      ⨆ x ∈ Ioi (0 : ℝ), (robustUtilityValue 𝒬 U C x - ((x * y : ℝ) : EReal)) := by
  have hle (x : ℝ) (hx : 0 < x) : robustUtilityValue 𝒬 U C x - ((x * y : ℝ) : EReal) ≤
      ⨆ x ∈ Ioi (0 : ℝ), (robustUtilityValue 𝒬 U C x - ((x * y : ℝ) : EReal)) :=
    le_iSup₂ (f := fun x (_ : x ∈ Ioi (0 : ℝ)) ↦
      robustUtilityValue 𝒬 U C x - ((x * y : ℝ) : EReal)) x hx
  generalize (⨆ x ∈ Ioi (0 : ℝ), (robustUtilityValue 𝒬 U C x - ((x * y : ℝ) : EReal))) = S at *
  have hbot : S ≠ ⊥ := by
    refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (U 1 - 1 * y)) (le_trans ?_ (hle 1 one_pos))
    rw [EReal.coe_sub]
    exact EReal.sub_le_sub (h𝒬.coe_le_robustUtilityValue hCD.one_mem one_pos) le_rfl
  lift S to ℝ using ⟨hS.ne, hbot⟩
  refine h𝒬.exists_erealIntegral_le hCD hU hy fun x hx ↦ ?_
  have := hle x hx
  rwa [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)),
    ← EReal.coe_add] at this

/-- **The robust dual value is the conjugate of the robust value.** No finiteness is assumed. -/
theorem robustDualValue_eq_iSup (hy : 0 < y) : robustDualValue 𝒬 U C y =
    ⨆ x ∈ Ioi (0 : ℝ), (robustUtilityValue 𝒬 U C x - ((x * y : ℝ) : EReal)) := by
  refine le_antisymm ?_ (iSup₂_le fun x hx ↦ ?_)
  · rcases eq_top_or_lt_top (⨆ x ∈ Ioi (0 : ℝ),
      (robustUtilityValue 𝒬 U C x - ((x * y : ℝ) : EReal))) with h | h
    · rw [h]
      exact le_top
    · obtain ⟨Q, hQ, k, hk, hle⟩ := h𝒬.exists_erealIntegral_le_iSup hCD hU hy h
      exact (robustDualValue_le hQ U C y).trans ((dualUtilityValue_le hk y).trans hle)
  · rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
    exact h𝒬.robustUtilityValue_le_add hCD hx hy

/-- **The robust dual problem has a solution**: some prior `Q` and some element of the polar of `C`
for `Q` attain the robust dual value. No finiteness is assumed. -/
theorem exists_robustDualValue_eq (hy : 0 < y) : ∃ Q ∈ 𝒬, ∃ h ∈ polarL0 Q C,
    erealIntegral Q (fun ω ↦ utilityConjugate U (y * h ω)) = robustDualValue 𝒬 U C y := by
  have hge {Q : Measure Ω} (hQ : Q ∈ 𝒬) {h : Ω → ℝ} (hh : h ∈ polarL0 Q C) :
      robustDualValue 𝒬 U C y ≤ erealIntegral Q (fun ω ↦ utilityConjugate U (y * h ω)) :=
    (robustDualValue_le hQ U C y).trans (dualUtilityValue_le hh y)
  rcases eq_top_or_lt_top (robustDualValue 𝒬 U C y) with h | h
  · obtain ⟨Q, hQ⟩ := h𝒬.exists_mem
    have := h𝒬.isProbabilityMeasure Q hQ
    obtain ⟨k, hk, -⟩ := (hCD.of_absolutelyContinuous (h𝒬.absolutelyContinuous Q hQ)).exists_pos
    exact ⟨Q, hQ, k, hk, (h ▸ le_top).antisymm (hge hQ hk)⟩
  · have h1 := h
    rw [h𝒬.robustDualValue_eq_iSup hCD hU hy] at h1
    obtain ⟨Q, hQ, k, hk, hle⟩ := h𝒬.exists_erealIntegral_le_iSup hCD hU hy h1
    rw [← h𝒬.robustDualValue_eq_iSup hCD hU hy] at hle
    exact ⟨Q, hQ, k, hk, hle.antisymm (hge hQ hk)⟩

/-- Some prior attains the robust dual value: `v(y) = v_Q(y)` for one `Q` in the set. -/
theorem exists_robustDualValue_eq_dualUtilityValue (hy : 0 < y) :
    ∃ Q ∈ 𝒬, robustDualValue 𝒬 U C y = dualUtilityValue Q U (polarL0 Q C) y := by
  obtain ⟨Q, hQ, h, hh, heq⟩ := h𝒬.exists_robustDualValue_eq hCD hU hy
  exact ⟨Q, hQ, (robustDualValue_le hQ U C y).antisymm ((dualUtilityValue_le hh y).trans heq.le)⟩

end Duality

/-! ### The robust value as a function of wealth -/

section Concave

/-- The extended utility is concave, as an inequality in `EReal`. -/
private theorem add_mul_le_extendedUtility (hU : IsInadaUtility U) {a b s t : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) :
    s * extendedUtility U a + t * extendedUtility U b ≤ extendedUtility U (s * a + t * b) := by
  induction hp : extendedUtility U a with
  | bot => simp [EReal.coe_mul_bot_of_pos hs]
  | top => exact absurd hp (extendedUtility_ne_top U a)
  | coe p => induction hq : extendedUtility U b with
    | bot => simp [EReal.coe_mul_bot_of_pos ht]
    | top => exact absurd hq (extendedUtility_ne_top U b)
    | coe q => exact_mod_cast hU.le_extendedUtility_add ha hb hs ht hst hp.ge hq.ge

variable (h𝒬 : IsPriorSet P 𝒬) (hCD : IsUtilityDualPair P C D) (hU : IsInadaUtility U)
include h𝒬 hCD hU

/-- The robust value is concave on `(0, ∞)`, also where it is infinite. -/
theorem le_robustUtilityValue_add {z s t : ℝ} (hx : 0 < x) (hz : 0 < z) (hs : 0 < s) (ht : 0 < t)
    (hst : s + t = 1) : s * robustUtilityValue 𝒬 U C x + t * robustUtilityValue 𝒬 U C z ≤
      robustUtilityValue 𝒬 U C (s * x + t * z) := by
  have hs' : (0 : EReal) ≤ s := EReal.coe_nonneg.2 hs.le
  have ht' : (0 : EReal) ≤ t := EReal.coe_nonneg.2 ht.le
  refine EReal.add_le_of_forall_lt fun p hp q hq ↦ ?_
  rw [EReal.mul_comm, ← EReal.div_lt_iff (EReal.coe_pos.2 hs) (EReal.coe_ne_top s)] at hp
  rw [EReal.mul_comm, ← EReal.div_lt_iff (EReal.coe_pos.2 ht) (EReal.coe_ne_top t)] at hq
  simp only [robustUtilityValue, lt_iSup_iff] at hp hq
  obtain ⟨g, hg, hp⟩ := hp
  obtain ⟨k, hk, hq⟩ := hq
  rw [EReal.div_lt_iff (EReal.coe_pos.2 hs) (EReal.coe_ne_top s), EReal.mul_comm] at hp
  rw [EReal.div_lt_iff (EReal.coe_pos.2 ht) (EReal.coe_ne_top t), EReal.mul_comm] at hq
  have hw : 0 < s * x + t * z := by positivity
  refine le_iSup₂_of_le _ (hCD.isConvexSolidClosed_left.convex.add_div_mem hg hk (mul_pos hs hx).le
    (mul_pos ht hz).le hw) (le_iInf₂ fun Q hQ ↦ ?_)
  have hQP := h𝒬.absolutelyContinuous Q hQ
  have hm {g : Ω → ℝ} (hg : g ∈ C) (x : ℝ) :
      AEMeasurable (fun ω ↦ extendedUtility U (x * g ω)) Q :=
    hU.measurable_extendedUtility.comp_aemeasurable
      (((hCD.left_subset hg).1.mono_ac hQP).const_mul x)
  calc p + q ≤ s * erealIntegral Q (fun ω ↦ extendedUtility U (x * g ω)) +
        t * erealIntegral Q (fun ω ↦ extendedUtility U (z * k ω)) :=
        add_le_add (hp.le.trans (mul_le_mul_of_nonneg_left (iInf₂_le Q hQ) hs'))
          (hq.le.trans (mul_le_mul_of_nonneg_left (iInf₂_le Q hQ) ht'))
    _ ≤ erealIntegral Q (fun ω ↦ s * extendedUtility U (x * g ω) +
          t * extendedUtility U (z * k ω)) := by
        rw [← erealIntegral_const_mul Q _ hs.le, ← erealIntegral_const_mul Q _ ht.le]
        exact le_erealIntegral_add ((hm hg x).const_mul _) ((hm hk z).const_mul _)
    _ ≤ _ := by
        refine erealIntegral_mono ?_
        filter_upwards [hQP.ae_le (hCD.left_subset hg).2, hQP.ae_le (hCD.left_subset hk).2]
          with ω h1 h2
        rw [mul_div_cancel₀ _ hw.ne', mul_assoc, mul_assoc]
        exact add_mul_le_extendedUtility hU (mul_nonneg hx.le h1) (mul_nonneg hz.le h2) hs ht hst

/-- The robust value is finite at every positive wealth if it is so at one. -/
theorem robustUtilityValue_lt_top (hfin : ∃ x, 0 < x ∧ robustUtilityValue 𝒬 U C x < ⊤)
    (hx : 0 < x) : robustUtilityValue 𝒬 U C x < ⊤ := by
  obtain ⟨z, hz, hfz⟩ := hfin
  rcases le_total x z with hxz | hxz
  · exact (h𝒬.monotone_robustUtilityValue hCD.left_subset hU hxz).trans_lt hfz
  by_contra htop
  -- `z` lies strictly between `z / 2` and `x`, or equals `x`
  have htop := not_lt_top_iff.1 htop
  have hzx : z < x := hxz.lt_of_ne fun h ↦ hfz.ne (h ▸ htop)
  have hd : 0 < x - z / 2 := by linarith
  have hs : 0 < z / 2 / (x - z / 2) := by positivity
  have hs1 : 0 < 1 - z / 2 / (x - z / 2) := sub_pos.2 ((div_lt_one hd).2 (by linarith))
  have h1 := h𝒬.le_robustUtilityValue_add hCD hU hx (half_pos hz) hs hs1 (by ring)
  have h2 : z / 2 / (x - z / 2) * x + (1 - z / 2 / (x - z / 2)) * (z / 2) = z := by
    linear_combination div_mul_cancel₀ (z / 2) hd.ne'
  rw [h2, htop, EReal.coe_mul_top_of_pos hs, EReal.top_add_of_ne_bot] at h1
  · exact hfz.not_ge h1
  · refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot ((1 - z / 2 / (x - z / 2)) * U (z / 2))) ?_
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (h𝒬.coe_le_robustUtilityValue hCD.one_mem (half_pos hz))
      (EReal.coe_nonneg.2 hs1.le)

/-- A finite robust value is a real number. -/
theorem coe_toReal_robustUtilityValue (hfin : ∃ x, 0 < x ∧ robustUtilityValue 𝒬 U C x < ⊤)
    (hx : 0 < x) : ((robustUtilityValue 𝒬 U C x).toReal : EReal) = robustUtilityValue 𝒬 U C x :=
  EReal.coe_toReal (h𝒬.robustUtilityValue_lt_top hCD hU hfin hx).ne
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (h𝒬.coe_le_robustUtilityValue hCD.one_mem hx))

/-- If the robust value is finite somewhere, it is concave on `(0, ∞)`. -/
theorem concaveOn_robustUtilityValue (hfin : ∃ x, 0 < x ∧ robustUtilityValue 𝒬 U C x < ⊤) :
    ConcaveOn ℝ (Ioi 0) fun x ↦ (robustUtilityValue 𝒬 U C x).toReal := by
  refine concaveOn_iff_forall_pos.2 ⟨convex_Ioi 0, fun x hx z hz s t hs ht hst ↦ ?_⟩
  have h1 := h𝒬.le_robustUtilityValue_add hCD hU hx hz hs ht hst
  rwa [← h𝒬.coe_toReal_robustUtilityValue hCD hU hfin hx,
    ← h𝒬.coe_toReal_robustUtilityValue hCD hU hfin hz,
    ← h𝒬.coe_toReal_robustUtilityValue hCD hU hfin (add_pos (mul_pos hs hx) (mul_pos ht hz)),
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1

end Concave

section Supergradient

variable [IsProbabilityMeasure P] (h𝒬 : IsPriorSet P 𝒬) (hCD : IsUtilityDualPair P C D)
  (hU : IsInadaUtility U) (hfin : ∃ x, 0 < x ∧ robustUtilityValue 𝒬 U C x < ⊤) (hx : 0 < x)
include h𝒬 hCD hU hfin hx

/-- The supergradients of the robust value are positive: otherwise `u(x)` would bound `U`, but the
value under a prior is strictly below such a bound. -/
theorem pos_of_isSupergradient {p : ℝ}
    (hp : IsSupergradient (fun x ↦ (robustUtilityValue 𝒬 U C x).toReal) x p) : 0 < p := by
  by_contra! hp0
  have hUb (z : ℝ) (hz : 0 < z) : U z ≤ (robustUtilityValue 𝒬 U C x).toReal := by
    rw [← EReal.coe_le_coe_iff]
    refine (h𝒬.coe_le_robustUtilityValue hCD.one_mem hz).trans ?_
    rcases le_total z x with h | h
    · rw [h𝒬.coe_toReal_robustUtilityValue hCD hU hfin hx]
      exact h𝒬.monotone_robustUtilityValue hCD.left_subset hU h
    · rw [← h𝒬.coe_toReal_robustUtilityValue hCD hU hfin hz, EReal.coe_le_coe_iff]
      exact (hp z hz).trans (add_le_of_nonpos_right
        (mul_nonpos_of_nonpos_of_nonneg hp0 (sub_nonneg.2 h)))
  obtain ⟨Q, hQ⟩ := h𝒬.exists_mem
  have := h𝒬.isProbabilityMeasure Q hQ
  have hQP := h𝒬.absolutelyContinuous Q hQ
  have h1 := (hCD.of_absolutelyContinuous hQP).primalUtilityValue_lt_of_forall_le hU hUb hx
  rw [hCD.primalUtilityValue_polarL0_polarL0 hQP,
    h𝒬.coe_toReal_robustUtilityValue hCD hU hfin hx] at h1
  exact (robustUtilityValue_le hQ U C x).not_gt h1

/-- At a supergradient `p` of the robust value at `x`, `v(p) = u(x) - x p`. -/
theorem robustDualValue_eq_of_isSupergradient {p : ℝ}
    (hp : IsSupergradient (fun x ↦ (robustUtilityValue 𝒬 U C x).toReal) x p) :
    robustDualValue 𝒬 U C p = (((robustUtilityValue 𝒬 U C x).toReal - x * p : ℝ) : EReal) := by
  rw [h𝒬.robustDualValue_eq_iSup hCD hU (h𝒬.pos_of_isSupergradient hCD hU hfin hx hp)]
  refine le_antisymm (iSup₂_le fun z hz ↦ ?_) (le_iSup₂_of_le x hx ?_)
  · rw [← h𝒬.coe_toReal_robustUtilityValue hCD hU hfin hz, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have := hp z hz
    dsimp only at this
    linarith
  · rw [EReal.coe_sub, h𝒬.coe_toReal_robustUtilityValue hCD hU hfin hx]

/-- A finite robust value `u(x)` equals `v(p) + x p` for some `p > 0`. -/
theorem exists_robustUtilityValue_eq_add : ∃ p, 0 < p ∧
    robustUtilityValue 𝒬 U C x = robustDualValue 𝒬 U C p + ((x * p : ℝ) : EReal) := by
  obtain ⟨p, hp⟩ := exists_isSupergradient (h𝒬.concaveOn_robustUtilityValue hCD hU hfin) hx
  refine ⟨p, h𝒬.pos_of_isSupergradient hCD hU hfin hx hp, ?_⟩
  rw [h𝒬.robustDualValue_eq_of_isSupergradient hCD hU hfin hx hp, ← EReal.coe_add, sub_add_cancel,
    h𝒬.coe_toReal_robustUtilityValue hCD hU hfin hx]

omit hfin in
/-- **The robust value is the conjugate of the robust dual value.** No finiteness is assumed. -/
theorem robustUtilityValue_eq_iInf : robustUtilityValue 𝒬 U C x =
    ⨅ y ∈ Ioi (0 : ℝ), (robustDualValue 𝒬 U C y + ((x * y : ℝ) : EReal)) := by
  refine le_antisymm (le_iInf₂ fun y hy ↦ h𝒬.robustUtilityValue_le_add hCD hx hy) ?_
  rcases eq_top_or_lt_top (robustUtilityValue 𝒬 U C x) with h | h
  · exact h ▸ le_top
  · obtain ⟨p, hp, heq⟩ := h𝒬.exists_robustUtilityValue_eq_add hCD hU ⟨x, hx, h⟩ hx
    exact iInf₂_le_of_le p hp heq.ge

end Supergradient

end IsPriorSet

/-! ### One prior -/

/-- One probability measure is a set of priors. -/
theorem isPriorSet_singleton (P : Measure Ω) [IsProbabilityMeasure P] : IsPriorSet P {P} := by
  have key (Z : Ω → ℝ) : Z ∈ lawDensities P {P} ↔ Z =ᵐ[P] fun _ ↦ 1 := by
    refine ⟨fun ⟨hZ, h⟩ ↦ ?_, fun h ↦ ⟨⟨aemeasurable_const.congr h.symm, ?_⟩, ?_⟩⟩
    · filter_upwards [(withDensity_eq_iff_of_sigmaFinite hZ.1.ennreal_ofReal aemeasurable_one).1
        (h.trans withDensity_one.symm)] with ω h1 using ENNReal.ofReal_eq_one.1 h1
    · filter_upwards [h] with ω h1 using h1 ▸ zero_le_one
    · exact (withDensity_congr_ae (h.mono fun ω h1 ↦ by simp [h1])).trans withDensity_one
  refine ⟨?_, ?_, convex_singleton P, fun Z f hZ hf ↦ (key f).2 ?_, P, rfl, .rfl⟩
  · rintro _ rfl
    infer_instance
  · rintro _ rfl
    exact .rfl
  · filter_upwards [hf, ae_all_iff.2 fun n ↦ (key _).1 (hZ n)] with ω h1 h2
    simp only [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- For one prior the robust value is the primal value. -/
@[simp]
theorem robustUtilityValue_singleton (Q : Measure Ω) (U : ℝ → ℝ) (C : Set (Ω → ℝ)) (x : ℝ) :
    robustUtilityValue {Q} U C x = primalUtilityValue Q U C x := by
  simp [robustUtilityValue, primalUtilityValue]

/-- For one prior the robust dual value is the dual value over the polar set. -/
@[simp]
theorem robustDualValue_singleton (Q : Measure Ω) (U : ℝ → ℝ) (C : Set (Ω → ℝ)) (y : ℝ) :
    robustDualValue {Q} U C y = dualUtilityValue Q U (polarL0 Q C) y := by
  simp [robustDualValue]

end MathFinLib
