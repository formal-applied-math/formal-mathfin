import MathFin.Choice.Utility.RiskAversion
import MathFin.Choice.Utility.StochasticDominance
import MathFin.Risk.ComponentVaR
import MathFin.Risk.EntropicRisk
import MathFin.Risk.Expectile
import MathFin.Risk.UtilityDerivation

namespace Snip_mf_arrow_pratt_risk_aversion

open MathFin

/-- CARA: the utility `−exp (−a x)` has constant absolute risk aversion `a`. -/
theorem cara_absolute_risk_aversion_thm {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    absoluteRiskAversion (fun y ↦ -Real.exp (-a * y)) x = a :=
  absoluteRiskAversion_caraUtility ha x

/-- CRRA: the utility `x^(1−γ) / (1−γ)` has constant relative risk aversion `γ` on positive
wealth. -/
theorem crra_relative_risk_aversion_thm {γ : ℝ} (hγ : γ ≠ 1) {x : ℝ} (hx : 0 < x) :
    relativeRiskAversion (fun y ↦ y ^ (1 - γ) / (1 - γ)) x = γ :=
  relativeRiskAversion_crraUtility hγ hx

/-- Log utility has relative risk aversion `1`. -/
theorem log_relative_risk_aversion_thm {x : ℝ} (hx : x ≠ 0) :
    relativeRiskAversion Real.log x = 1 :=
  relativeRiskAversion_log hx

/-- The Arrow–Pratt coefficient is unchanged by an affine rescaling of the utility. -/
theorem absolute_risk_aversion_affine_thm (u : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (b x : ℝ) :
    absoluteRiskAversion (fun y ↦ c * u y + b) x = absoluteRiskAversion u x :=
  absoluteRiskAversion_affine u hc b x

end Snip_mf_arrow_pratt_risk_aversion

namespace Snip_mf_stochastic_dominance_expected_utility

open Finset
open MathFin

/-- First-order dominance on a common grid gives the expected-utility ordering for every
nondecreasing utility. -/
theorem first_order_dominance_expected_utility_thm {n : ℕ} {x p q : ℕ → ℝ} {u : ℝ → ℝ}
    (hmass : ∑ i ∈ range (n + 1), p i = ∑ i ∈ range (n + 1), q i)
    (hd : ∀ k ≤ n, ∑ i ∈ range (k + 1), p i ≤ ∑ i ∈ range (k + 1), q i)
    (hx : Monotone x) (hu : Monotone u) :
    ∑ i ∈ range (n + 1), q i * u (x i) ≤ ∑ i ∈ range (n + 1), p i * u (x i) :=
  expectedUtility_le_of_firstOrderDominates hmass hd hx hu

/-- Second-order dominance on a common strictly increasing grid gives the expected-utility
ordering for every nondecreasing concave utility. -/
theorem second_order_dominance_expected_utility_thm {n : ℕ} {x p q : ℕ → ℝ} {u : ℝ → ℝ}
    (hmass : ∑ i ∈ range (n + 1), p i = ∑ i ∈ range (n + 1), q i)
    (hd : ∀ k ≤ n, ∑ j ∈ range k, (x (j + 1) - x j) * ∑ i ∈ range (j + 1), p i ≤
      ∑ j ∈ range k, (x (j + 1) - x j) * ∑ i ∈ range (j + 1), q i)
    (hx : StrictMono x) (hu : Monotone u) (hc : ConcaveOn ℝ Set.univ u) :
    ∑ i ∈ range (n + 1), q i * u (x i) ≤ ∑ i ∈ range (n + 1), p i * u (x i) :=
  expectedUtility_le_of_secondOrderDominates hmass hd hx hu hc

end Snip_mf_stochastic_dominance_expected_utility

namespace Snip_mf_expectile_coherent

open MeasureTheory Set
open MathFin

/-- For `α ∈ [1/2, 1)` the `α`-expectile is a coherent risk measure of losses on a probability
space: monotone, cash invariant, positively homogeneous and subadditive. -/
theorem expectile_coherent_thm {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Ioo 0 1) (hα2 : 1 / 2 ≤ α) :
    IsCoherentRiskMeasure P fun Y ↦ expectile α Y P :=
  isCoherentRiskMeasure_expectile hα hα2

/-- The expectile is the root of the first-order condition
`α E[(Y − e)⁺] = (1 − α) E[(e − Y)⁺]`, and the root is unique. -/
theorem expectile_first_order_condition_thm {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {α : ℝ} (hY : Integrable Y P) (hα : α ∈ Ioo 0 1) :
    α * ∫ ω, max (Y ω - expectile α Y P) 0 ∂P =
        (1 - α) * ∫ ω, max (expectile α Y P - Y ω) 0 ∂P ∧
      ∀ e, α * ∫ ω, max (Y ω - e) 0 ∂P = (1 - α) * ∫ ω, max (e - Y ω) 0 ∂P →
        e = expectile α Y P := by
  refine ⟨sub_eq_zero.1 (expectileGap_expectile hY hα), fun e he ↦ ?_⟩
  exact ExistsUnique.unique (existsUnique_expectileGap_eq_zero hY hα) (sub_eq_zero.2 he)
    (expectileGap_expectile hY hα)

/-- Cash invariance of the expectile: `e_α(Y + c) = e_α(Y) + c`. -/
theorem expectile_add_const_thm {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {α : ℝ} (hY : Integrable Y P) (hα : α ∈ Ioo 0 1)
    (c : ℝ) : expectile α (fun ω ↦ Y ω + c) P = expectile α Y P + c :=
  expectile_add_const hY hα c

/-- Positive homogeneity of the expectile: `e_α(c Y) = c e_α(Y)` for `c ≥ 0`. -/
theorem expectile_const_mul_thm {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {α : ℝ} (hY : Integrable Y P) (hα : α ∈ Ioo 0 1)
    {c : ℝ} (hc : 0 ≤ c) : expectile α (fun ω ↦ c * Y ω) P = c * expectile α Y P :=
  expectile_const_mul hY hα hc

end Snip_mf_expectile_coherent

namespace Snip_mf_utility_acceptance_not_cone

open MathFin

/-- A utility concave on a set `S` of wealth levels makes the acceptance set convex, for
positions that keep wealth in `S`. -/
theorem utility_acceptance_convex_thm {ι : Type*} (s : Finset ι) (p : ι → ℝ) {S : Set ℝ}
    {u : ℝ → ℝ} (hu : ConcaveOn ℝ S u) (W : ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    {X Y : ι → ℝ} (hXS : ∀ i ∈ s, W + X i ∈ S) (hYS : ∀ i ∈ s, W + Y i ∈ S)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hX : acceptableUnderUtility s p u W X) (hY : acceptableUnderUtility s p u W Y) :
    acceptableUnderUtility s p u W (fun i ↦ α * X i + (1 - α) * Y i) :=
  acceptableUnderUtility_convex s p hu W hp hXS hYS hα hα1 hX hY

/-- Log utility, concave on positive wealth, gives a convex acceptance set there. -/
theorem log_utility_acceptance_convex_thm {ι : Type*} (s : Finset ι) (p : ι → ℝ) (W : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) {X Y : ι → ℝ} (hXS : ∀ i ∈ s, 0 < W + X i)
    (hYS : ∀ i ∈ s, 0 < W + Y i) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hX : acceptableUnderUtility s p Real.log W X) (hY : acceptableUnderUtility s p Real.log W Y) :
    acceptableUnderUtility s p Real.log W (fun i ↦ α * X i + (1 - α) * Y i) :=
  acceptableUnderUtility_log_convex s p W hp hXS hYS hα hα1 hX hY

/-- A Kelly bet is acceptable under log utility at unit wealth iff its expected log-growth is
nonnegative. -/
theorem kelly_log_acceptance_thm (p b f : ℝ) :
    acceptableUnderUtility Finset.univ ![p, 1 - p] Real.log 1 ![f * b, -f] ↔
      0 ≤ kellyGrowth p b f :=
  acceptableUnderUtility_log_iff_kellyGrowth p b f

/-- The log-utility acceptance set of a fair coin, on the losses that keep wealth positive, is
the acceptance set of no coherent risk measure of losses: it is not a cone. -/
theorem log_acceptance_not_coherent_thm :
    ¬∃ (P : MeasureTheory.Measure (Fin 2)) (_ : MeasureTheory.IsFiniteMeasure P)
      (ρ : (Fin 2 → ℝ) → ℝ), IsCoherentRiskMeasure P ρ ∧
      ∀ L, (∀ i, 0 < 1 + (-L) i) →
        (ρ L ≤ 0 ↔ acceptableUnderUtility Finset.univ ![1 / 2, 1 / 2] Real.log 1 (-L)) :=
  not_exists_isCoherentRiskMeasure_log_acceptance

end Snip_mf_utility_acceptance_not_cone

namespace Snip_mf_component_var_gradient

open MathFin

/-- For a symmetric kernel and positive portfolio variance, the parametric VaR `α √(x'Σx)` is
Fréchet differentiable with the marginal VaRs as its gradient. -/
theorem portfolio_var_gradient_thm {ι : Type*} [Fintype ι] (x : ι → ℝ) (σ : ι → ι → ℝ) (α : ℝ)
    (hσ : ∀ i j, σ i j = σ j i) (hvar : 0 < portfolioVarN Finset.univ x σ) :
    HasFDerivAt (fun y : ι → ℝ ↦ portfolioVaRN Finset.univ y σ α)
      (∑ i, marginalVaR Finset.univ x σ α i •
        (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) x :=
  hasFDerivAt_portfolioVaRN x σ α hσ hvar

end Snip_mf_component_var_gradient

namespace Snip_mf_entropic_risk_gaussian_dual

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
open MathFin InformationTheory

/-- The entropic risk of a Gaussian loss `X ~ N(m, v)` is `m + γ v / 2`. -/
theorem entropic_risk_gaussian_thm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) P) {γ : ℝ} (hγ : γ ≠ 0) :
    γ⁻¹ * log (∫ ω, exp (γ * X ω) ∂P) = m + γ * v / 2 :=
  entropicRisk_gaussianReal hX hγ

/-- The entropic risk of a Gaussian position `X ~ N(m, v)`, whose loss is `−X`, is
`−m + γ v / 2`. -/
theorem entropic_risk_gaussian_position_thm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) P) {γ : ℝ} (hγ : γ ≠ 0) :
    γ⁻¹ * log (∫ ω, exp (γ * -X ω) ∂P) = -m + γ * v / 2 :=
  entropicRisk_neg_gaussianReal hX hγ

/-- The entropic risk measure is a convex risk measure on a finite probability space. -/
theorem entropic_risk_convex_risk_measure_thm {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {P : Measure ι} [IsProbabilityMeasure P] {γ : ℝ} (hγ : 0 < γ) :
    IsConvexRiskMeasure P fun X ↦ γ⁻¹ * log (∫ ω, exp (γ * X ω) ∂P) :=
  isConvexRiskMeasure_entropicRisk hγ

/-- **The dual representation**: the entropic risk is the largest value of
`E_Q[X] − γ⁻¹ H(Q | P)` over probability measures `Q` with finite relative entropy, attained at
the Esscher tilt. -/
theorem entropic_risk_dual_thm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hX : Integrable (fun ω ↦ exp (γ * X ω)) P)
    (hXt : Integrable X (P.tilted fun ω ↦ γ * X ω)) :
    IsGreatest {r | ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ klDiv Q P ≠ ⊤ ∧ Integrable X Q ∧
        r = ∫ ω, X ω ∂Q - γ⁻¹ * (klDiv Q P).toReal}
      (γ⁻¹ * log (∫ ω, exp (γ * X ω) ∂P)) :=
  isGreatest_entropicRisk_dual hγ hX hXt

end Snip_mf_entropic_risk_gaussian_dual

namespace Snip_mf_certainty_equivalent_cara_gaussian

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
open MathFin

/-- For CARA utility `−exp (−a x)` and Gaussian wealth `X ~ N(m, v)`, the certainty equivalent is
`m − a v / 2`. -/
theorem certainty_equivalent_cara_gaussian_thm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} {a : ℝ} (ha : 0 < a)
    (hX : HasLaw X (gaussianReal m v) P) :
    certaintyEquivalent (fun x ↦ -exp (-a * x)) X P = m - a * v / 2 :=
  certaintyEquivalent_caraUtility_gaussianReal ha hX

/-- The risk premium `m − CE = a v / 2` is nonnegative. -/
theorem cara_risk_premium_thm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} {a : ℝ} (ha : 0 < a)
    (hX : HasLaw X (gaussianReal m v) P) :
    m - certaintyEquivalent (fun x ↦ -exp (-a * x)) X P = a * v / 2 ∧
      0 ≤ m - certaintyEquivalent (fun x ↦ -exp (-a * x)) X P :=
  sub_certaintyEquivalent_caraUtility_gaussianReal ha hX

/-- The CARA certainty equivalent is minus the entropic risk of the loss `−X`. -/
theorem certainty_equivalent_cara_entropic_thm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {a : ℝ} (ha : 0 < a)
    (hX : Integrable (fun ω ↦ exp (-a * X ω)) P) :
    certaintyEquivalent (fun x ↦ -exp (-a * x)) X P =
      -(a⁻¹ * log (∫ ω, exp (a * -X ω) ∂P)) :=
  certaintyEquivalent_caraUtility_eq_neg_entropicRisk ha hX

end Snip_mf_certainty_equivalent_cara_gaussian
