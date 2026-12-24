/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.MartingaleMeasureUniqueness
public import MathFinLib.Probability.Martingales.TradingSpan
public import MathFinLib.Probability.Analysis.CountableSpanning
import MathFinLib.Probability.Brownian.Ito.Filtered.CommonOptional
import MathFinLib.Probability.Martingales.MartingaleFrozen

/-!
# Brownian risks that none of the martingales carry

Suppose the terminal increments of a family of traded martingales are
Brownian integrals. If no countable subfamily of the volatilities covers
almost everywhere, a bounded terminal Brownian integral distinguishes two
equivalent laws under which each traded price stopped at `T` is a martingale.
Their average is the original probability.

A kernel on the missed region might have an unbounded integral. Stopping
its integral gives a bounded payoff and preserves orthogonality to every
traded increment. The stochastic interval belongs to the original
predictable space up to a null set, even before augmentation.

## Main results

* `integral_mul_eventIncrement_eq_zero` computes the effect of an orthogonal exposure.
* `exists_martingale_laws_of_not_covered` gives a bounded nonzero payoff
  and two equivalent martingale laws with opposite valuations.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]
* [J. Jacod and M. Yor, *Étude des solutions extrémales et représentation intégrale des
  solutions pour certains problèmes de martingales*][JacodYor1977]

## Tags

Brownian motion, orthogonality, uniqueness, optional stopping, MSC 60H05, MSC 60G44
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set ItoIntegralCLM ItoIntegralProcessGeneral
open ItoIntegralCovariation
open scoped NNReal ENNReal InnerProductSpace

variable {Ω J : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) {T : ℝ≥0} {X : J → ℝ≥0 → Ω → ℝ}
    (hx : ∀ j, Martingale (X j) (natFiltration hBmeas) μ)
    (σ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hs : ∀ j, (fun ω ↦ X j T ω - X j 0 ω) =ᵐ[μ] itoIntegralCLM hB T hBmeas (σ j))

/-- **Detecting a missing exposure with a bounded gain.** Stop a nonzero
Brownian integral whose kernel has zero product with each volatility.
The stopped integral can retain a norm above any prescribed nonnegative
threshold below the original norm. Its pairing with the original integral
is exactly its own squared norm. -/
theorem exists_bounded_orthogonal_integral (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    {φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))}
    (ho : ∀ j, (fun z ↦ φ z * σ j z) =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] 0)
    {r : ℝ} (hr : 0 ≤ r) (hne : r < ‖φ‖) :
    ∃ (ψ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) (c : ℝ),
      (∀ j, (fun z ↦ ψ z * σ j z) =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] 0) ∧
      (∀ᵐ ω ∂μ, ‖itoIntegralCLM hB T hBmeas ψ ω‖ ≤ c) ∧
      r < ‖itoIntegralCLM hB T hBmeas ψ‖ ∧
      ⟪itoIntegralCLM hB T hBmeas ψ, itoIntegralCLM hB T hBmeas φ⟫_ℝ =
        ‖itoIntegralCLM hB T hBmeas ψ‖ ^ 2 := by
  obtain ⟨ψ, c, hp, hb, hn⟩ := FilteredIto.CommonOptional.exists_bounded_integral
    (ℱ := natFiltration hBmeas) (hB.isFilteredPreBrownian hBmeas) hBc hr hne
  have he (j) : (fun z ↦ ψ z * σ j z) =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] 0 := by
    filter_upwards [hp, ho j] with z hz h
    rcases hz with hz | hz
    · rw [hz, zero_mul]
      rfl
    · rw [hz]
      exact h
  refine ⟨ψ, c, he, hb, hn, ?_⟩
  rw [← real_inner_self_eq_norm_sq]
  rw [inner_itoIntegralCLM, inner_itoIntegralCLM, inner_eq_integral_mul, inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [hp] with z hz
  rcases hz with hz | hz <;> simp [hz]

include hx hs

/-- A Brownian integral with zero product of kernels against every martingale
is orthogonal to the gains on every observable event. Dates after maturity
contribute no additional increments. -/
theorem integral_mul_eventIncrement_eq_zero
    {φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))}
    (hφ : ∀ j, (fun z ↦ φ z * σ j z) =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] 0)
    (g : Ω → ℝ) (hg : g ∈ (natFiltration hBmeas).eventIncrements
      (fun j t ↦ X j (min t T))) :
    (∫ ω, itoIntegralCLM hB T hBmeas φ ω * g ω ∂μ) = 0 := by
  obtain ⟨j, s, u, hsu, A, hA, rfl⟩ := hg
  rcases le_total T s with h | h
  · simp [min_eq_right h, min_eq_right (h.trans hsu)]
  simp only [min_eq_left h]
  have hr := integral_rectangle_eq_setIntegral_itoIntegral_mul_increment hB hBmeas T
    (hx j) (σ j) φ (hs j) (le_min hsu h) (min_le_right u T) hA
  rw [← integral_indicator ((natFiltration hBmeas).le s _ hA)] at hr
  refine Eq.trans (integral_congr_ae ?_) (hr.symm.trans
    (integral_eq_zero_of_ae (ae_restrict_of_ae (hφ j))))
  exact Eventually.of_forall fun ω ↦ by by_cases hw : ω ∈ A <;> simp [indicator, hw]

/-- **Opposite valuations of a bounded claim.** If no countable family
of the volatilities covers the predictable space almost everywhere,
two equivalent martingale probabilities averaging to `μ` give a bounded
terminal Brownian integral strictly positive and strictly negative means.
Its integrand has zero product with each volatility separately. -/
theorem exists_martingale_laws_of_not_covered (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hmiss : ¬ ∃ C : Set J, C.Countable ∧
      ∀ᵐ z ∂trimMeasureT (μ := μ) T (natFiltration hBmeas), ∃ j ∈ C, σ j z ≠ 0) :
    ∃ ψ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)),
      let Z := itoIntegralCLM hB T hBmeas ψ
      (∀ j, (fun z ↦ ψ z * σ j z) =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] 0) ∧
      (∃ c : ℝ, ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ c) ∧
      ∃ R S : Measure Ω, IsEquivProbMeasure μ R ∧ IsEquivProbMeasure μ S ∧
        R + S = (2 : ℝ≥0∞) • μ ∧
        (∀ j, Martingale (fun t ↦ X j (min t T)) (natFiltration hBmeas) R) ∧
        (∀ j, Martingale (fun t ↦ X j (min t T)) (natFiltration hBmeas) S) ∧
        (∫ ω, Z ω ∂S) < 0 ∧ 0 < ∫ ω, Z ω ∂R := by
  rw [LpMulIsometry.countable_cover_iff] at hmiss
  push Not at hmiss
  obtain ⟨φ, ho, hne⟩ := hmiss
  obtain ⟨ψ, c, he, hb, hn, -⟩ :=
    exists_bounded_orthogonal_integral hB hBmeas σ hBc ho le_rfl (norm_pos_iff.mpr hne)
  let Z := itoIntegralCLM hB T hBmeas ψ
  have hz : (∫ ω, Z ω ∂μ) = 0 := integral_itoIntegralCLM hB T hBmeas ψ
  have hpos : 0 < ∫ ω, Z ω * Z ω ∂μ := by
    rw [← inner_eq_integral_mul]
    exact real_inner_self_pos.mpr (norm_pos_iff.mp hn)
  obtain ⟨_, _, _, hR, hS, ha, hr, hs', hlo, hhi⟩ := exists_martingales_of_orthogonal
    (fun j ↦ martingale_min_of_martingale (hx j) T) (Lp.stronglyMeasurable Z).measurable
    hb hz (integral_mul_eventIncrement_eq_zero hB hBmeas hx σ hs he)
    ((Lp.memLp Z).integrable one_le_two) hpos
  exact ⟨ψ, he, ⟨c, hb⟩, _, _, hR, hS, ha, hr, hs', hlo.trans_eq hz, hz ▸ hhi⟩

end MathFinLib
