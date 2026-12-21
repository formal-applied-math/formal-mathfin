/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.FiniteGainUtility
public import MathFinLib.Pricing.FTAP.FTAPDiscrete
public import MathFinLib.Risk.ExponentialHedging

/-!
# Exponential utility in finite gains markets

For a positive physical law and a positive pricing probability, an exponential-moment
sublevel bounds the loss in each state. The pricing constraint then bounds the gain in
each state. Compactness gives a minimum and strict concavity gives uniqueness. The
optimum's normalized marginal utility is the Esscher tilt of the residual liability.

## Main results

* `existsUnique_entropicHedge_of_finite`: existence and uniqueness of the optimal gain,
  hence of terminal wealth at a fixed initial capital.
* `real_singleton_tilted_mem_pricingProbVectorsForGains`: normalized marginal utility
  at an optimal hedge gives a pricing probability.
* `exponentialHedge_duality_of_finite`: the entropy-penalized pricing-law dual attains
  the same value as the hedge.
* `existsUnique_max_caraUtility_wealth_of_finite`: the terminal wealth that maximizes
  expected exponential utility is unique after paying the liability.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §3.1, §3.3 and §7.4.

## Tags

exponential utility, terminal wealth, marginal utility, minimum entropy, incomplete market,
MSC 91G20, MSC 91B16, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory InformationTheory Real
open scoped ENNReal

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {P Q : Measure Ω} {G : Submodule ℝ (Ω → ℝ)} {H g : Ω → ℝ} {γ : ℝ}

omit [Fintype Ω] in
@[simp]
theorem entropicHedgeDomain_eq_of_finite [Finite Ω] [IsFiniteMeasure P] :
    entropicHedgeDomain P G H γ = (G : Set (Ω → ℝ)) :=
  Set.Subset.antisymm (fun _ h ↦ h.1) (fun _ h ↦ ⟨h, Integrable.of_finite⟩)

/-- On a finite space, singleton masses price the gains exactly when their integrals vanish. -/
theorem real_singleton_mem_pricingProbVectorsForGains_iff [IsProbabilityMeasure Q] :
    (fun ω ↦ Q.real {ω}) ∈ pricingProbVectorsForGains G ↔
      ∀ k ∈ G, (∫ ω, k ω ∂Q) = 0 := by
  constructor
  · intro h k hk
    simpa only [integral_fintype (μ := Q) (f := k) Integrable.of_finite, smul_eq_mul]
      using h.2.2 k hk
  · intro h
    refine ⟨fun _ ↦ ENNReal.toReal_nonneg, (sum_measureReal_singleton Finset.univ).trans (by simp),
      fun k hk ↦ ?_⟩
    simpa only [integral_fintype (μ := Q) (f := k) Integrable.of_finite, smul_eq_mul] using h k hk

omit [Fintype Ω] in
/-- Every probability has finite entropy against a law charging every point of a finite space. -/
theorem klDiv_ne_top_of_finite_fullSupport [Finite Ω] [IsProbabilityMeasure Q]
    (hP : ∀ ω, 0 < P {ω}) : klDiv Q P ≠ ∞ := by
  exact klDiv_ne_top (fun s hs ↦ by rw [eq_empty_of_pos_singleton hP hs, measure_empty])
    Integrable.of_finite

omit [Fintype Ω] [MeasurableSingletonClass Ω] in
private theorem real_singleton_pos [IsFiniteMeasure P] (hP : ∀ ω, 0 < P {ω}) (ω : Ω) :
    0 < P.real {ω} :=
  ENNReal.toReal_pos (hP ω).ne' (measure_ne_top _ _)

private theorem strictConcaveOn_caraUtility (hγ : 0 < γ) :
    StrictConcaveOn ℝ Set.univ (caraUtility γ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  have hne : -γ * x ≠ -γ * y :=
    (mul_right_injective₀ (neg_ne_zero.mpr hγ.ne')).ne hxy
  have ht := strictConvexOn_exp.2 (Set.mem_univ (-γ * x)) (Set.mem_univ (-γ * y)) hne ha hb hab
  have he : -γ * (a • x + b • y) = a • (-γ * x) + b • (-γ * y) := by
    simp only [smul_eq_mul]
    ring
  simpa only [caraUtility, he, smul_neg, ← neg_add] using neg_lt_neg ht

omit [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
private theorem mem_wealthsFromGains_zero_iff {k : Ω → ℝ} :
    k ∈ wealthsFromGains G 0 ↔ k ∈ G := by
  change k - (0 : Ω → ℝ) ∈ G ↔ _
  rw [sub_zero]

private theorem expectedUtility_cara_tilt_weights [IsFiniteMeasure P] (k : Ω → ℝ) :
    expectedUtility Finset.univ (caraUtility γ ∘ k)
      (fun ω ↦ P.real {ω} * exp (γ * H ω)) =
      -(∫ ω, exp (γ * (H - k) ω) ∂P) := by
  rw [expectedUtility, integral_fintype Integrable.of_finite, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have he : γ * (H - k) ω = γ * H ω + -γ * k ω := by
    simp only [Pi.sub_apply]
    ring
  simp only [Function.comp_apply, caraUtility, he, exp_add, smul_eq_mul, mul_neg, mul_assoc]

private theorem isMaxOn_cara_from_min_entropicRisk [IsProbabilityMeasure P] (hγ : 0 < γ)
    (hmin : IsMinOn (fun k ↦ entropicRisk (H - k) P γ) G g) :
    IsMaxOn (fun k ↦ expectedUtility Finset.univ (caraUtility γ ∘ k)
        (fun ω ↦ P.real {ω} * exp (γ * H ω)))
      (wealthsFromGains G 0 ∩ {k | ∀ ω, k ω ∈ Set.univ}) g := by
  intro k hk
  have hkG : k ∈ G := mem_wealthsFromGains_zero_iff.1 hk.1
  have h := hmin hkG
  change entropicRisk (H - g) P γ ≤ entropicRisk (H - k) P γ at h
  simp only [entropicRisk] at h
  change expectedUtility Finset.univ (caraUtility γ ∘ k) _ ≤
    expectedUtility Finset.univ (caraUtility γ ∘ g) _
  rw [expectedUtility_cara_tilt_weights, expectedUtility_cara_tilt_weights, neg_le_neg_iff]
  exact (log_le_log_iff (integral_exp_mul_pos γ (H - g)) (integral_exp_mul_pos γ (H - k))).1
    (le_of_mul_le_mul_left h (inv_pos.2 hγ))

/-- A positive pricing probability bounds each coordinate of the gain on an
exponential-moment sublevel. The sublevel through zero is compact and nonempty. -/
private theorem exists_isMinOn_caraMoment [IsProbabilityMeasure P]
    (hP : ∀ ω, 0 < P {ω}) {q : Ω → ℝ} (hq : q ∈ pricingProbVectorsForGains G)
    (hpos : ∀ ω, 0 < q ω) (hγ : 0 < γ) :
    ∃ g ∈ G, IsMinOn (fun k ↦ ∫ ω, exp (γ * (H - k) ω) ∂P) G g := by
  classical
  let F (k : Ω → ℝ) := ∫ ω, exp (γ * (H - k) ω) ∂P
  let L (ω : Ω) := H ω - (log (F 0 / P.real {ω})) / γ
  let B := ∑ ω, q ω * L ω
  let K : Set (Ω → ℝ) := (G : Set (Ω → ℝ)) ∩ F ⁻¹' Set.Iic (F 0)
  have hF (k : Ω → ℝ) : F k = ∑ ω, P.real {ω} * exp (γ * (H ω - k ω)) := by
    change (∫ ω, exp (γ * (H - k) ω) ∂P) = _
    rw [integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul, Pi.sub_apply]
  have hcont : Continuous F := by
    rw [show F = fun k ↦ ∑ ω, P.real {ω} * exp (γ * (H ω - k ω)) from funext hF]
    fun_prop
  have hne : K.Nonempty := ⟨0, G.zero_mem, le_rfl⟩
  have hclosed : IsClosed K :=
    G.isClosed_of_finiteDimensional.inter (isClosed_Iic.preimage hcont)
  have hbounded : K ⊆ Set.Icc L (fun ω ↦ L ω - B / q ω) := by
    intro k hk
    have hkL (ω : Ω) : L ω ≤ k ω := by
      have hp := real_singleton_pos hP ω
      have hterm : P.real {ω} * exp (γ * (H ω - k ω)) ≤ F 0 := by
        have hb : F k ≤ F 0 := hk.2
        rw [hF k] at hb
        exact (Finset.single_le_sum (f := fun i ↦ P.real {i} * exp (γ * (H i - k i)))
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (exp_pos _).le)
          (Finset.mem_univ ω)).trans hb
      have hlow := (le_log_iff_exp_le (div_pos (integral_exp_mul_pos γ (H - 0)) hp)).2
        ((le_div_iff₀ hp).2 (by simpa only [mul_comm] using hterm))
      exact sub_le_comm.1 ((le_div_iff₀ hγ).2 (by rwa [mul_comm]))
    refine ⟨hkL, fun ω ↦ ?_⟩
    have hsum : ∑ i, q i * (k i - L i) = -B := by
      simp only [mul_sub, Finset.sum_sub_distrib, hq.2.2 k hk.1, zero_sub, B]
    have hupper : q ω * (k ω - L ω) ≤ -B :=
      (Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) ↦
        mul_nonneg (hq.1 i) (sub_nonneg.2 (hkL i))) (Finset.mem_univ ω)).trans_eq hsum
    have hquot : k ω - L ω ≤ -B / q ω :=
      (le_div_iff₀ (hpos ω)).2 (by rwa [mul_comm])
    rw [neg_div] at hquot
    linarith
  obtain ⟨g, hg, hmin⟩ := (isCompact_Icc.of_isClosed_subset hclosed hbounded).exists_isMinOn
    hne hcont.continuousOn
  refine ⟨g, hg.1, fun k hk ↦ ?_⟩
  by_cases hk0 : F k ≤ F 0
  · exact hmin (show k ∈ K from ⟨hk, hk0⟩)
  · exact hg.2.trans (le_of_not_ge hk0)

/-- A full-support physical law and a strictly positive pricing vector give a unique
optimal hedge for every liability and positive risk aversion. -/
theorem existsUnique_entropicHedge_of_finite [IsProbabilityMeasure P]
    (hP : ∀ ω, 0 < P {ω}) {q : Ω → ℝ} (hq : q ∈ pricingProbVectorsForGains G)
    (hpos : ∀ ω, 0 < q ω) (hγ : 0 < γ) (H : Ω → ℝ) :
    ∃! g, g ∈ G ∧ IsMinOn (fun k ↦ entropicRisk (H - k) P γ) G g := by
  obtain ⟨g, hg, hm⟩ := exists_isMinOn_caraMoment (H := H) hP hq hpos hγ
  have hmin : IsMinOn (fun k ↦ entropicRisk (H - k) P γ) G g := by
    intro k hk
    exact mul_le_mul_of_nonneg_left
      (log_le_log (integral_exp_mul_pos γ (H - g)) (hm hk)) (inv_nonneg.2 hγ.le)
  refine ⟨g, ⟨hg, hmin⟩, fun k ⟨hk, hkmin⟩ ↦ ?_⟩
  exact eq_of_isMaxOn_expectedUtility (D := Set.univ) (strictConcaveOn_caraUtility hγ)
    (fun ω ↦ mul_pos (real_singleton_pos hP ω) (exp_pos _))
    ⟨mem_wealthsFromGains_zero_iff.2 hk, fun _ ↦ Set.mem_univ _⟩
    ⟨mem_wealthsFromGains_zero_iff.2 hg, fun _ ↦ Set.mem_univ _⟩
    (isMaxOn_cara_from_min_entropicRisk hγ hkmin) (isMaxOn_cara_from_min_entropicRisk hγ hmin)

omit [Fintype Ω] in
/-- The tilted law's mass at a measurable singleton is its original mass multiplied by
the normalized exponential weight. -/
theorem real_singleton_tilted (f : Ω → ℝ) (ω : Ω) [IsProbabilityMeasure P] :
    (P.tilted f).real {ω} = P.real {ω} * exp (f ω) / (∫ ν, exp (f ν) ∂P) := by
  rw [measureReal_def, tilted_apply_eq_ofReal_integral, integral_singleton,
    ENNReal.toReal_ofReal]
  · rw [smul_eq_mul, mul_div_assoc]
  · rw [smul_eq_mul]
    positivity

/-- At an optimal hedge the Esscher tilt of the residual is exactly the pricing vector
from normalized terminal marginal utility. -/
theorem real_singleton_tilted_mem_pricingProbVectorsForGains
    [Nonempty Ω] [IsProbabilityMeasure P] (hP : ∀ ω, 0 < P {ω}) (hγ : 0 < γ)
    (hg : g ∈ G) (hmin : IsMinOn (fun k ↦ entropicRisk (H - k) P γ) G g) :
    (fun ω ↦ (P.tilted fun ν ↦ γ * (H - g) ν).real {ω}) ∈ pricingProbVectorsForGains G := by
  let w (ω : Ω) := P.real {ω} * exp (γ * H ω)
  have hw (ω : Ω) : 0 < w ω := mul_pos (real_singleton_pos hP ω) (exp_pos _)
  have hd (ω : Ω) : 0 < deriv (caraUtility γ) (g ω) := by
    rw [(hasDerivAt_caraUtility γ (g ω)).deriv]
    exact mul_pos hγ (exp_pos _)
  have hg' : g ∈ wealthsFromGains G 0 ∩ {k | ∀ ω, k ω ∈ Set.univ} :=
    ⟨mem_wealthsFromGains_zero_iff.2 hg, fun _ ↦ Set.mem_univ _⟩
  have hq := (isMaxOn_expectedUtility_iff_mem_pricingProbVectorsForGains
    (p := w) isOpen_univ (strictConcaveOn_caraUtility hγ).concaveOn hw hd hg').1
    (isMaxOn_cara_from_min_entropicRisk hγ hmin)
  have hterm (ω : Ω) :
      w ω * deriv (caraUtility γ) (g ω) = γ * (P.real {ω} * exp (γ * (H - g) ω)) := by
    change P.real {ω} * exp (γ * H ω) * deriv (caraUtility γ) (g ω) = _
    rw [(hasDerivAt_caraUtility γ (g ω)).deriv, Pi.sub_apply, mul_sub, sub_eq_add_neg,
      ← neg_mul, exp_add]
    ring
  convert hq using 1
  funext ω
  rw [real_singleton_tilted, marginalUtilityPricingVector]
  simp_rw [hterm]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hγ.ne', integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]

/-- Compactness supplies the hedge and normalized marginal utility supplies the dual
optimizer. The finite-entropy penalty is Mathlib's Kullback–Leibler divergence. -/
theorem exponentialHedge_duality_of_finite
    [Nonempty Ω] [IsProbabilityMeasure P] (hP : ∀ ω, 0 < P {ω})
    {q : Ω → ℝ} (hq : q ∈ pricingProbVectorsForGains G) (hpos : ∀ ω, 0 < q ω)
    (hγ : 0 < γ) (H : Ω → ℝ) :
    ∃ g ∈ G, let R := P.tilted fun ω ↦ γ * (H - g) ω
      R ∈ finiteEntropyPricingMeasuresForGains P G ∧
      (∫ ω, H ω ∂R) - γ⁻¹ * (klDiv R P).toReal = hedgedEntropicRisk P G H γ ∧
      IsLeast ((fun k ↦ entropicRisk (H - k) P γ) '' (G : Set (Ω → ℝ)))
        (hedgedEntropicRisk P G H γ) ∧
      IsGreatest ((fun Q ↦ (∫ ω, H ω ∂Q) - γ⁻¹ * (klDiv Q P).toReal) ''
        finiteEntropyPricingMeasuresForGains P G) (hedgedEntropicRisk P G H γ) := by
  obtain ⟨g, ⟨hg, hmin⟩, _⟩ := existsUnique_entropicHedge_of_finite hP hq hpos hγ H
  have hR := isProbabilityMeasure_tilted (μ := P) (f := fun ω ↦ γ * (H - g) ω) .of_finite
  have hmean := real_singleton_mem_pricingProbVectorsForGains_iff.1
    (real_singleton_tilted_mem_pricingProbVectorsForGains hP hγ hg hmin)
  obtain ⟨hK, hval, hleast, hdual⟩ := exponentialHedge_duality_of_tilt hγ
    (H := H) (g := g) (G := G) (P := P) ⟨hg, Integrable.of_finite⟩ Integrable.of_finite
    (fun k hk ↦ ⟨Integrable.of_finite, hmean k hk⟩)
  refine ⟨g, hg, hK, hval, ?_, ?_⟩
  · rw [entropicHedgeDomain_eq_of_finite] at hleast
    rwa [hedgedEntropicRisk, entropicHedgeDomain_eq_of_finite, hleast.csInf_eq]
  · have hset : {Q ∈ finiteEntropyPricingMeasuresForGains P G | Integrable H Q} =
        finiteEntropyPricingMeasuresForGains P G := by
      ext Q
      refine ⟨fun h ↦ h.1, fun h ↦ ?_⟩
      have := h.1
      exact ⟨h, Integrable.of_finite⟩
    rwa [hset] at hdual

/-- At fixed cash and liability the actual terminal wealth, after settling the claim,
is the unique expected-utility maximizer. -/
theorem existsUnique_max_caraUtility_wealth_of_finite
    [IsProbabilityMeasure P] (hP : ∀ ω, 0 < P {ω})
    {q : Ω → ℝ} (hq : q ∈ pricingProbVectorsForGains G) (hpos : ∀ ω, 0 < q ω)
    (hγ : 0 < γ) (x : ℝ) (H : Ω → ℝ) :
    ∃! W, W + H ∈ wealthsFromGains G x ∧
      IsMaxOn (fun W ↦ ∫ ω, caraUtility γ (W ω) ∂P)
        {W | W + H ∈ wealthsFromGains G x} W := by
  let X (k : Ω → ℝ) := (fun _ ↦ x) + k - H
  have hX (k : Ω → ℝ) (hk : k ∈ G) : X k + H ∈ wealthsFromGains G x := by
    change X k + H - (fun _ ↦ x) ∈ G
    convert hk using 1
    dsimp only [X]
    abel
  have hrepr (W : Ω → ℝ) (hW : W + H ∈ wealthsFromGains G x) : ∃ k ∈ G, W = X k := by
    obtain ⟨k, hk, he⟩ := mem_wealthsFromGains_iff.1 hW
    exact ⟨k, hk, eq_sub_of_add_eq he⟩
  have heval (k : Ω → ℝ) :
      (∫ ω, caraUtility γ (X k ω) ∂P) =
        - (exp (-γ * x) * ∫ ω, exp (γ * (H - k) ω) ∂P) := by
    have he (ω : Ω) : -γ * X k ω = -γ * x + γ * (H - k) ω := by
      simp only [X, Pi.add_apply, Pi.sub_apply]
      ring
    simp only [caraUtility, he, exp_add, integral_neg, integral_const_mul]
  have hiff (k : Ω → ℝ) : IsMaxOn (fun W ↦ ∫ ω, caraUtility γ (W ω) ∂P)
      {W | W + H ∈ wealthsFromGains G x} (X k) ↔
        IsMinOn (fun g ↦ entropicRisk (H - g) P γ) G k := by
    have hcmp (g : Ω → ℝ) :
        (∫ ω, caraUtility γ (X g ω) ∂P) ≤ (∫ ω, caraUtility γ (X k ω) ∂P) ↔
          entropicRisk (H - k) P γ ≤ entropicRisk (H - g) P γ := by
      rw [heval, heval, neg_le_neg_iff, mul_le_mul_iff_right₀ (exp_pos _)]
      simp only [entropicRisk, mul_le_mul_iff_right₀ (inv_pos.2 hγ)]
      exact (log_le_log_iff (integral_exp_mul_pos γ (H - k))
        (integral_exp_mul_pos γ (H - g))).symm
    constructor
    · exact fun h g hg ↦ (hcmp g).1 (h (hX g hg))
    · intro h W hW
      obtain ⟨g, hg, rfl⟩ := hrepr W hW
      exact (hcmp g).2 (h hg)
  obtain ⟨g, ⟨hg, hmin⟩, huniq⟩ := existsUnique_entropicHedge_of_finite hP hq hpos hγ H
  refine ⟨X g, ⟨hX g hg, (hiff g).2 hmin⟩, fun W ⟨hW, hWmax⟩ ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ := hrepr W hW
  rw [huniq k ⟨hk, (hiff k).1 hWmax⟩]

end MathFinLib
