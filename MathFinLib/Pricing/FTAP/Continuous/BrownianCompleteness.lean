/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.BrownianPricing
public import MathFinLib.Pricing.FTAP.Continuous.BrownianPortfolio
public import MathFinLib.Probability.Brownian.OrthogonalIncrements

/-!
# Second fundamental theorem for prices driven by one Brownian motion

Consider a family of martingales in the natural Brownian filtration. Give
the Itô representation of each terminal increment. The equivalent common
martingale law is unique on the information at maturity exactly when a
countable subfamily of volatilities covers the predictable space almost
everywhere. Neither the family nor the ambient sample space need be countable.

This is also equivalent to replication of every `L²` terminal claim by
holdings in the prices. A portfolio is evaluated by unconditional `L²`
summation of the terminal stochastic integrals. For infinitely many prices,
this need not be a finite sum or identify an admissible wealth process.
The choice of the countable subfamily can be made before the claim is known.

Failure has a bounded witness. It admits no portfolio at any initial price,
and two equivalent common martingale laws with average equal to the Brownian
law give it opposite signs.

## Main results

* `exists_unhedgeable_claim_of_not_covered` exhibits the obstruction to replication.
* `existsUnique_trim_martingaleLaw_iff_countable_cover` identifies uniqueness
  with coverage by the supports of a countable subfamily.
* `existsUnique_trim_martingaleLaw_iff_replicating_portfolios` gives the second FTAP.
* `existsUnique_trim_martingaleLaw_iff_nonzero_volatility` gives the one-stock test.
* `MarketCompletenessInPrice.exists_replicating_strategy_in_price_iff` proves
  necessity of the nonvanishing hypothesis in the holding theorem.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [J. Jacod and M. Yor, *Étude des solutions extrémales et représentation intégrale des
  solutions pour certains problèmes de martingales*][JacodYor1977]

## Tags

second fundamental theorem, martingale representation, market completeness, JEL G13, MSC 91G20
-/

@[expose] public section

open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLM)
open MathFinLib.FilteredIto.CommonProcessGeneral
  (integral_itoIntegralCLM itoProcessCLM_aeStronglyMeasurable itoProcessCLM_terminal_eq)

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open ItoIntegralAgainstMartingale
open scoped NNReal ENNReal InnerProductSpace

variable {Ω J : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    {T : ℝ≥0} {X : J → ℝ≥0 → Ω → ℝ}
    (hx : ∀ j, Martingale (X j) (natFiltration hBmeas) μ)
    (σ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hs : ∀ j, (fun ω ↦ X j T ω - X j 0 ω) =ᵐ[μ] itoIntegralCLM (hB.isFilteredPreBrownian hBmeas) T
    (σ j))

include hBc hx hs

/-- **Joint failure of uniqueness and replication.** One bounded claim
has opposite valuations under two equivalent common martingale laws and
cannot be hedged even by an unconditional `L²` sum at arbitrary initial cost. -/
theorem exists_unhedgeable_claim_of_not_covered
    (hmiss : ¬ (∃ C : Set J, C.Countable ∧
      ∀ᵐ z ∂trimMeasureT (μ := μ) T (natFiltration hBmeas), ∃ j ∈ C, σ j z ≠ 0)) :
    ∃ H : Lp ℝ 2 μ, AEStronglyMeasurable[natFiltration hBmeas T] (⇑H) μ ∧
      (∃ c : ℝ, ∀ᵐ ω ∂μ, ‖H ω‖ ≤ c) ∧ (∫ ω, H ω ∂μ) = 0 ∧
      (∀ a : ℝ, ∀ θ : (j : J) → Lp ℝ 2 (bracketMeasure (μ := μ) T (σ j)),
        ¬ HasSum (fun j ↦ itoIntegralAgainstCLM (hB.isFilteredPreBrownian hBmeas) T (σ j) (θ j))
          (H - Lp.const 2 μ a)) ∧
      ∃ R S : Measure Ω, IsEquivProbMeasure μ R ∧ IsEquivProbMeasure μ S ∧
        R + S = (2 : ℝ≥0∞) • μ ∧
        (∀ j, Martingale (fun t ↦ X j (min t T)) (natFiltration hBmeas) R) ∧
        (∀ j, Martingale (fun t ↦ X j (min t T)) (natFiltration hBmeas) S) ∧
        (∫ ω, H ω ∂S) < 0 ∧ 0 < ∫ ω, H ω ∂R := by
  obtain ⟨ψ, ho, hb, R, S, hR, hS, ha, hr, ht, hlo, hhi⟩ :=
    exists_martingale_laws_of_not_covered (hB.isFilteredPreBrownian hBmeas) hx σ hs hBc hmiss
  have hne : itoIntegralCLM (hB.isFilteredPreBrownian hBmeas) T ψ ≠ 0 := by
    intro he
    have hz := hR.ac.ae_eq (Lp.eq_zero_iff_ae_eq_zero.mp he)
    exact hhi.ne' (integral_eq_zero_of_ae hz)
  refine ⟨itoIntegralCLM (hB.isFilteredPreBrownian hBmeas) T ψ, ?_, hb, integral_itoIntegralCLM
      (hB.isFilteredPreBrownian hBmeas) T ψ,
    not_hasSum_of_ae_mul_eq_zero hB hBmeas σ ho hne, R, S, hR, hS, ha, hr, ht, hlo, hhi⟩
  rw [← itoProcessCLM_terminal_eq]
  exact itoProcessCLM_aeStronglyMeasurable (hB.isFilteredPreBrownian hBmeas) T T ψ

/-- **Volatility coverage criterion.** Uniqueness of the equivalent
martingale law on `𝓕 T` is equivalent to coverage, up to a null set, by
the volatilities of a countable subfamily. -/
theorem existsUnique_trim_martingaleLaw_iff_countable_cover :
    (∃! ν, ∃ Q : Measure Ω, IsEquivProbMeasure μ Q ∧
      (∀ j, Martingale (fun t ↦ X j (min t T)) (natFiltration hBmeas) Q) ∧
      Q.trim ((natFiltration hBmeas).le T) = ν) ↔
    (∃ C : Set J, C.Countable ∧
      ∀ᵐ z ∂trimMeasureT (μ := μ) T (natFiltration hBmeas), ∃ j ∈ C, σ j z ≠ 0) := by
  have hμ : IsEquivProbMeasure μ μ := ⟨inferInstance, .rfl, .rfl⟩
  have ht (j) := martingale_min_of_martingale (hx j) T
  constructor
  · intro hu
    by_contra hmiss
    obtain ⟨ψ, _, _, R, _, hR, _, _, hr, _, _, hhi⟩ :=
      exists_martingale_laws_of_not_covered (hB.isFilteredPreBrownian hBmeas) hx σ hs hBc hmiss
    have := hR.isProb
    have he : R.trim ((natFiltration hBmeas).le T) = μ.trim ((natFiltration hBmeas).le T) :=
      hu.unique ⟨R, hR, hr, rfl⟩ ⟨μ, hμ, ht, rfl⟩
    exact hhi.ne' (pricesGainsAtZero_of_trim_eq hB T hBmeas hR.ac he ψ).2
  · intro hc
    refine ⟨_, ⟨μ, hμ, ht, rfl⟩, ?_⟩
    rintro _ ⟨Q, hQ, hm, rfl⟩
    have := hQ.isProb
    exact trim_eq_of_martingales_of_orthogonal_eq_zero hB hBmeas hBc hx σ hs
      ((LpMulIsometry.countable_cover_iff σ).mp hc) hQ.ac hm

/-- **Second FTAP in the Brownian prices.** The left side is uniqueness
of the terminal law. On the right, the terminal gains of the price holdings
sum in `L²` to the centered claim. The claim can be unbounded. -/
theorem existsUnique_trim_martingaleLaw_iff_replicating_portfolios :
    (∃! ν, ∃ Q : Measure Ω, IsEquivProbMeasure μ Q ∧
      (∀ j, Martingale (fun t ↦ X j (min t T)) (natFiltration hBmeas) Q) ∧
      Q.trim ((natFiltration hBmeas).le T) = ν) ↔
    ∀ H : Lp ℝ 2 μ, AEStronglyMeasurable[natFiltration hBmeas T] (⇑H) μ →
      ∃ θ : (j : J) → Lp ℝ 2 (bracketMeasure (μ := μ) T (σ j)),
        HasSum (fun j ↦ itoIntegralAgainstCLM (hB.isFilteredPreBrownian hBmeas) T (σ j) (θ j))
          (H - Lp.const 2 μ (∫ ω, H ω ∂μ)) := by
  rw [existsUnique_trim_martingaleLaw_iff_countable_cover hB hBmeas hBc hx σ hs]
  constructor
  · rintro ⟨C, hC, hc⟩ H hH
    obtain ⟨θ, _, he⟩ := exists_replicating_portfolio hB hBmeas σ hBc hC hc hH
    exact ⟨θ, he⟩
  · intro h
    by_contra hmiss
    obtain ⟨H, hm, _, _, hh, _⟩ :=
      exists_unhedgeable_claim_of_not_covered hB hBmeas hBc hx σ hs hmiss
    obtain ⟨θ, he⟩ := h H hm
    exact hh _ θ he

section SinglePrice

omit hx hs

variable (v : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))

/-- **One price.** The stopped price determines the terminal law exactly
when its volatility is nonzero almost everywhere in the predictable space. -/
theorem existsUnique_trim_martingaleLaw_iff_nonzero_volatility
    {S : ℝ≥0 → Ω → ℝ} (hS : Martingale S (natFiltration hBmeas) μ)
    (hv : (fun ω ↦ S T ω - S 0 ω) =ᵐ[μ] itoIntegralCLM (hB.isFilteredPreBrownian hBmeas) T v) :
    (∃! ν, ∃ Q : Measure Ω, IsEquivProbMeasure μ Q ∧
      Martingale (fun t ↦ S (min t T)) (natFiltration hBmeas) Q ∧
      Q.trim ((natFiltration hBmeas).le T) = ν) ↔
    ∀ᵐ z ∂trimMeasureT (μ := μ) T (natFiltration hBmeas), v z ≠ 0 := by
  have hu := existsUnique_trim_martingaleLaw_iff_countable_cover hB hBmeas hBc
    (X := fun _ : Unit ↦ S) (fun _ ↦ hS) (fun _ ↦ v) (fun _ ↦ hv)
  simp only [forall_const] at hu
  rw [hu]
  constructor
  · rintro ⟨_, _, h⟩
    filter_upwards [h] with _ hx
    obtain ⟨_, _, hn⟩ := hx
    exact hn
  · intro h
    exact ⟨univ, countable_univ, h.mono fun _ hz ↦ ⟨(), mem_univ _, hz⟩⟩

open MarketCompletenessInPrice

/-- **Sharpness of the holding theorem.** Every square-integrable terminal
claim is replicated by a unique bracket-square-integrable holding exactly
when the price's volatility is almost everywhere nonzero. -/
theorem MarketCompletenessInPrice.exists_replicating_strategy_in_price_iff :
    (∀ H : Lp ℝ 2 μ, AEStronglyMeasurable[natFiltration hBmeas T] (⇑H) μ →
      ∃! θ : Lp ℝ 2 (bracketMeasure (μ := μ) T v),
        (⇑H) =ᵐ[μ] fun ω ↦ (∫ ω, H ω ∂μ) + itoIntegralAgainstCLM
          (hB.isFilteredPreBrownian hBmeas) T v θ ω) ↔
    ∀ᵐ z ∂trimMeasureT (μ := μ) T (natFiltration hBmeas), v z ≠ 0 := by
  refine ⟨?_, fun hv ↦ exists_replicating_strategy_in_price (hB := hB) hBmeas hBc T v hv⟩
  intro h
  have hx := pricePathCondExp_isMartingale (hB.isFilteredPreBrownian hBmeas) T 0 v
  have hs := pricePath_increment hB hBmeas v (S := pricePathCondExp
      (hB.isFilteredPreBrownian hBmeas) T 0 v)
    (S₀ := 0) (fun t _ ↦ pricePathCondExp_ae_eq (hB.isFilteredPreBrownian hBmeas) T 0 v t)
  apply (existsUnique_trim_martingaleLaw_iff_nonzero_volatility hB hBmeas hBc v hx hs).mp
  have hu := existsUnique_trim_martingaleLaw_iff_replicating_portfolios hB hBmeas hBc
    (X := fun _ : Unit ↦ pricePathCondExp (hB.isFilteredPreBrownian hBmeas) T 0 v)
    (fun _ ↦ hx) (fun _ ↦ v) (fun _ ↦ hs)
  simp only [forall_const] at hu
  refine hu.mpr fun H hm ↦ ?_
  obtain ⟨θ, he, _⟩ := h H hm
  refine ⟨fun _ ↦ θ, ?_⟩
  have hrep : H - Lp.const 2 μ (∫ ω, H ω ∂μ) = itoIntegralAgainstCLM
      (hB.isFilteredPreBrownian hBmeas) T v θ := by
    refine Lp.ext ((coeFn_sub_lpConst_integral H).trans ?_)
    filter_upwards [he] with ω hω
    exact sub_eq_of_eq_add' hω
  simp [hrep]

end SinglePrice

end MathFinLib
