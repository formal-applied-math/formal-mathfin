/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.MarketCompletenessInPrice
public import MathFinLib.Probability.Analysis.CountableSpanning
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralCovariation

/-!
# Portfolios of prices driven by the same Brownian motion

A holding in the `j`th price belongs to `L²` for that price's bracket
measure. Its terminal gain is the existing integral against a martingale.
For an infinite family we ask that the finite sums of terminal gains
converge in `L²`, independently of the order.

One countable cover by the volatilities suffices for every square-integrable
terminal claim.
Holdings may be chosen zero outside that cover. If the product of a kernel
with each volatility vanishes almost everywhere, the associated Brownian
integral can be hedged only if it is zero, even at a different initial price.

## Main definitions

* `brownianPortfolioGains` collects the terminal gains as a subspace of functions.

## Main results

* `exists_portfolio_of_ae_cover` hedges a covered kernel even in an incomplete market.
* `exists_replicating_portfolio` produces holdings using one countable cover.
* `not_hasSum_of_ae_mul_eq_zero` rules out any initial capital and portfolio for
  a nonzero integral whose kernel has zero product with each volatility almost everywhere.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]

## Tags

martingale representation, portfolio, bracket measure, JEL G13, MSC 60H05, MSC 91G20
-/

@[expose] public section

open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLMT)
open MathFinLib.FilteredIto.CommonProcessGeneral (integral_itoIntegralCLMT)

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
  ItoIntegralAgainstMartingale ItoIntegralCovariation LpMulIsometry
open scoped NNReal ENNReal InnerProductSpace

variable {Ω J : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) {T : ℝ≥0}
    (σ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))

/-- Terminal gains of price portfolios, including all representatives equal
almost surely. Convergence of the integrals is unconditional in `L²`. -/
def brownianPortfolioGains : Submodule ℝ (Ω → ℝ) where
  carrier := {g | ∃ G : Lp ℝ 2 μ, ⇑G =ᵐ[μ] g ∧
    ∃ θ : (j : J) → Lp ℝ 2 (bracketMeasure (μ := μ) T (σ j)),
      HasSum (fun j ↦ itoIntegralAgainstCLM (hB.isFilteredPreBrownian hBmeas) T (σ j) (θ j)) G}
  zero_mem' := by
    refine ⟨0, Lp.coeFn_zero ℝ 2 μ, 0, ?_⟩
    simpa only [Pi.zero_apply, map_zero] using (hasSum_zero (α := Lp ℝ 2 μ) (β := J))
  add_mem' := by
    rintro g f ⟨G, hg, θ, hθ⟩ ⟨F, hf, η, hη⟩
    refine ⟨G + F, (Lp.coeFn_add G F).trans (hg.add hf), θ + η, ?_⟩
    exact (hθ.add hη).congr_fun fun j ↦ by rw [Pi.add_apply, map_add]
  smul_mem' := by
    rintro c g ⟨G, hg, θ, hθ⟩
    refine ⟨c • G, ?_, fun j ↦ c • θ j, (hθ.const_smul c).congr_fun fun j ↦ ?_⟩
    · filter_upwards [Lp.coeFn_smul c G, hg] with ω hw he
      rw [hw, Pi.smul_apply, Pi.smul_apply, he]
    · rw [map_smul]

/-- For an `L²` gain, membership gives a portfolio with that sum in `L²`. -/
theorem mem_brownianPortfolioGains_iff {G : Lp ℝ 2 μ} :
    ⇑G ∈ brownianPortfolioGains hB hBmeas σ ↔
      ∃ θ : (j : J) → Lp ℝ 2 (bracketMeasure (μ := μ) T (σ j)),
        HasSum (fun j ↦ itoIntegralAgainstCLM (hB.isFilteredPreBrownian hBmeas) T (σ j)
          (θ j)) G := by
  constructor
  · rintro ⟨F, he, h⟩
    exact Lp.ext he ▸ h
  · exact fun h ↦ ⟨G, EventuallyEq.rfl, h⟩

/-- A variable orthogonal to every single-asset gain is orthogonal to
every portfolio. Pairing against it is continuous on `L²`. -/
theorem inner_portfolio_eq_zero {Z G : Lp ℝ 2 μ}
    (hG : ⇑G ∈ brownianPortfolioGains hB hBmeas σ)
    (ho : ∀ j θ, ⟪Z, itoIntegralAgainstCLM (hB.isFilteredPreBrownian hBmeas) T (σ j) θ⟫_ℝ = 0) :
    ⟪Z, G⟫_ℝ = 0 := by
  obtain ⟨θ, hθ⟩ := (mem_brownianPortfolioGains_iff hB hBmeas σ).mp hG
  exact ((innerSL ℝ Z).hasSum hθ).unique (hasSum_zero.congr_fun fun j ↦ ho j (θ j))

/-- A price portfolio has zero mean gain, also for an infinite family. -/
theorem integral_portfolio_eq_zero {G : Lp ℝ 2 μ}
    (h : ⇑G ∈ brownianPortfolioGains hB hBmeas σ) :
    (∫ ω, G ω ∂μ) = 0 := by
  rw [← inner_lpConst_one_left]
  refine inner_portfolio_eq_zero hB hBmeas σ h fun j θ ↦ ?_
  rw [inner_lpConst_one_left, itoIntegralAgainstCLM_apply, integral_itoIntegralCLMT]

/-- Hold only assets in `C` to replicate the Brownian integral of a kernel
whose support lies in their combined supports up to a null set. -/
theorem exists_portfolio_of_ae_cover
    {C : Set J} (hC : C.Countable)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hc : ∀ᵐ z ∂trimMeasureT (μ := μ) T (natFiltration hBmeas),
      φ z ≠ 0 → ∃ j ∈ C, σ j z ≠ 0) :
    ∃ θ : (j : J) → Lp ℝ 2 (bracketMeasure (μ := μ) T (σ j)),
      (∀ j ∉ C, θ j = 0) ∧ HasSum (fun j ↦ itoIntegralAgainstCLM
        (hB.isFilteredPreBrownian hBmeas) T (σ j) (θ j))
        (itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ) := by
  classical
  have : Countable C := hC.to_subtype
  have hc' : ∀ᵐ z ∂trimMeasureT (μ := μ) T (natFiltration hBmeas),
      φ z ≠ 0 → ∃ j : C, σ j z ≠ 0 := by
    filter_upwards [hc] with z hz he
    obtain ⟨j, hj, hn⟩ := hz he
    exact ⟨⟨j, hj⟩, hn⟩
  obtain ⟨v, hv⟩ := exists_hasSum_mulLI (fun j : C ↦ σ j) φ hc'
  let θ : (j : J) → Lp ℝ 2 (bracketMeasure (μ := μ) T (σ j)) :=
    fun j ↦ if hj : j ∈ C then v ⟨j, hj⟩ else 0
  have hθ (j) (hj : j ∉ C) : θ j = 0 := dite_eq_right hj
  refine ⟨θ, hθ, ?_⟩
  have hsub : Function.support (fun j ↦ itoIntegralAgainstCLM
      (hB.isFilteredPreBrownian hBmeas) T (σ j) (θ j)) ⊆ C := by
    intro j hj
    by_contra hn
    exact hj (by simp only [hθ j hn, map_zero])
  rw [← hasSum_subtype_iff_of_support_subset hsub]
  refine ((itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T).hasSum hv).congr_fun fun j ↦ ?_
  have he : θ j.val = v j := dite_eq_left j.property
  rw [Function.comp_apply, he]
  exact itoIntegralAgainstCLM_apply T (σ j) (v j)

/-- **Replication using the prices in a countable cover.** The terminal
gain is an unconditional `L²` sum of integrals against the price processes.
The same set `C` works for all claims. -/
theorem exists_replicating_portfolio (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    {C : Set J} (hC : C.Countable)
    (hc : ∀ᵐ z ∂trimMeasureT (μ := μ) T (natFiltration hBmeas), ∃ j ∈ C, σ j z ≠ 0)
    {H : Lp ℝ 2 μ} (hm : AEStronglyMeasurable[natFiltration hBmeas T] (⇑H) μ) :
    ∃ θ : (j : J) → Lp ℝ 2 (bracketMeasure (μ := μ) T (σ j)),
      (∀ j ∉ C, θ j = 0) ∧ HasSum (fun j ↦ itoIntegralAgainstCLM
        (hB.isFilteredPreBrownian hBmeas) T (σ j) (θ j))
        (H - Lp.const 2 μ (∫ ω, H ω ∂μ)) := by
  obtain ⟨φ, hφ⟩ := exists_itoIntegralCLM_eq_sub_mean hB hBmeas hBc T H hm
  rw [← hφ]
  exact exists_portfolio_of_ae_cover hB hBmeas σ hC φ (hc.mono fun _ h _ ↦ h)

/-- Every portfolio gain is orthogonal to a Brownian integral whose kernel
has zero product with each volatility. -/
theorem inner_portfolio_eq_zero_of_ae_mul_eq_zero
    {φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))}
    (ho : ∀ j, (fun z ↦ φ z * σ j z) =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] 0)
    {G : Lp ℝ 2 μ} (hG : ⇑G ∈ brownianPortfolioGains hB hBmeas σ) :
    ⟪itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ, G⟫_ℝ = 0 := by
  refine inner_portfolio_eq_zero hB hBmeas σ hG fun j θ ↦ ?_
  rw [itoIntegralAgainstCLM_apply, inner_itoIntegralCLM, inner_eq_integral_mul]
  apply integral_eq_zero_of_ae
  filter_upwards [coeFn_mulLI _ (Lp.stronglyMeasurable (σ j)).measurable θ, ho j]
    with z hz hφ
  change φ z * σ j z = 0 at hφ
  rw [hz, ← mul_assoc, hφ, zero_mul]
  rfl

/-- If the kernel of a nonzero Brownian integral has zero product almost
everywhere with each volatility, no initial price and portfolio can replicate it. -/
theorem not_hasSum_of_ae_mul_eq_zero
    {φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))}
    (ho : ∀ j, (fun z ↦ φ z * σ j z) =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] 0)
    (hne : itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ ≠ 0) (a : ℝ)
    (θ : (j : J) → Lp ℝ 2 (bracketMeasure (μ := μ) T (σ j))) :
    ¬ HasSum (fun j ↦ itoIntegralAgainstCLM (hB.isFilteredPreBrownian hBmeas) T (σ j) (θ j))
      (itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ - Lp.const 2 μ a) := by
  intro h
  let Z := itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ
  have h0 : ⟪Z, Lp.const 2 μ a⟫_ℝ = 0 := by
    rw [inner_lpConst_right, show (∫ ω, Z ω ∂μ) = 0 from
      integral_itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ, zero_mul]
  have he := inner_portfolio_eq_zero_of_ae_mul_eq_zero hB hBmeas σ ho
    ((mem_brownianPortfolioGains_iff hB hBmeas σ).mpr ⟨θ, h⟩)
  rw [inner_sub_right, h0, sub_zero] at he
  exact (real_inner_self_pos.mpr hne).ne' he

end MathFinLib
