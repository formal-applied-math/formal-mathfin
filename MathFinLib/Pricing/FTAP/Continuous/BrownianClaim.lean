/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.BrownianHedge
public import MathFinLib.Probability.Brownian.OrthogonalIncrements
import MathFinLib.Pricing.PricingMeasureL2Density
import MathFinLib.Probability.Martingales.BoundedChange
import MathFinLib.Probability.Martingales.MartingaleFrozen

/-!
# Replication and the price of an individual Brownian claim

Each traded martingale has a terminal increment represented by a Brownian
integral. A portfolio is a family of integrands against those martingales
whose terminal gains sum in `L²`. Price agreement can be tested on a single
claim without assuming either completeness or a bound on its payoff.

If a claim is not spanned, stop a Brownian integral of the residual kernel
and use it to tilt the reference probability in opposite directions. The
two laws still price the assets and give strictly different values to the
original claim. The same construction gives the sharp bound for price
changes in terms of the `L²` distance of the density from one.

## Main results

* `integral_eq_of_brownian_replication` prices a hedge under a square-integrable density.
* `exists_martingale_laws_of_not_replicated` constructs two laws straddling the mean.
* `exists_brownian_replication_iff_bounded_changes` tests one claim using only
  equivalent martingale laws dominated by twice the reference probability.
* `exists_varianceOptimal_isLeast_brownian_price_bound` identifies the sharp constant
  with the minimum root-mean-square hedging error.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [J. Jacod and M. Yor, *Étude des solutions extrémales et représentation intégrale des
  solutions pour certains problèmes de martingales*][JacodYor1977]

## Tags

price agreement, incomplete markets, martingale representation, JEL G13, MSC 91G20
-/

@[expose] public section

open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLM itoIntegralCLM_norm)
open MathFinLib.FilteredIto.CommonProcessGeneral (integral_itoIntegralCLM)

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open ItoIntegralAgainstMartingale MarketCompletenessInPrice PricingMeasureL2Density
open scoped NNReal ENNReal InnerProductSpace

variable {Ω J : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) {T : ℝ≥0} {X : J → ℝ≥0 → Ω → ℝ}
    (hx : ∀ j, Martingale (X j) (natFiltration hBmeas) μ)
    (σ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hs : ∀ j, (fun ω ↦ X j T ω - X j 0 ω) =ᵐ[μ] itoIntegralCLM (hB.isFilteredPreBrownian hBmeas) T
    (σ j))
    {H : Lp ℝ 2 μ}

include hx hs

/-- **Pricing a replicating portfolio.** Every common martingale law
with a square-integrable density values the claim at its initial capital.
This direction needs neither equivalence nor continuity of Brownian paths. -/
theorem integral_eq_of_brownian_replication {a : ℝ}
    (h : ⇑(H - Lp.const 2 μ a) ∈ brownianPortfolioGains hB hBmeas σ)
    {D : Lp ℝ 2 μ} (hD : ∀ᵐ ω ∂μ, 0 ≤ D ω) {R : Measure Ω} [IsProbabilityMeasure R]
    (hr : R = μ.withDensity fun ω ↦ ENNReal.ofReal (D ω))
    (hm : ∀ j, Martingale (fun t ↦ X j (min t T)) (natFiltration hBmeas) R) :
    (∫ ω, H ω ∂R) = a := by
  have he : ⟪D, H - Lp.const 2 μ a⟫_ℝ = 0 := by
    refine inner_portfolio_eq_zero hB hBmeas σ h fun j θ ↦ ?_
    have hp := (hm j).sub (martingale_const_fun _ _ ((hm j).1 0) ((hm j).integrable 0))
    have he (t) (ht : t ≤ T) :
        X j (min t T) - X j (min 0 T) =ᵐ[μ] pricePath
          (hB.isFilteredPreBrownian hBmeas) T 0 (σ j) t := by
      filter_upwards [itoProcessCLM_ae_eq_of_martingale (hB.isFilteredPreBrownian hBmeas) T (hx j)
        (σ j) (hs j) ht] with ω hw
      simp only [Pi.sub_apply, min_eq_left ht, min_eq_left (show 0 ≤ T from zero_le),
        pricePath, zero_add, hw]
    rw [← gainsFunctional_apply (hB := hB),
      gainsFunctional_eq_zero (hB := hB) T hBmeas (σ j) hD hr he hp]
    rfl
  rw [inner_sub_right, sub_eq_zero, ← integral_eq_inner_density hD hr,
    ← integral_eq_inner_density hD hr] at he
  have hac : R ≪ μ := hr.symm ▸ withDensity_absolutelyContinuous _ _
  rw [he, integral_congr_ae (hac.ae_eq (Lp.coeFn_const 2 μ a))]
  simp

/-- **A strict lower bound on price sensitivity.** Every nonnegative
threshold below the residual norm is exceeded by the price increase per
unit of `L²` change of density. A second law gives a lower price and
the two laws have midpoint `μ`. -/
theorem exists_brownian_price_shift (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    {G : Lp ℝ 2 μ} {ρ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))}
    (hG : ⇑G ∈ brownianPortfolioGains hB hBmeas σ)
    (ho : ∀ j, (fun z ↦ ρ z * σ j z) =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] 0)
    (hd : H - Lp.const 2 μ (∫ ω, H ω ∂μ) = G + itoIntegralCLM
    (hB.isFilteredPreBrownian hBmeas) T ρ)
    {r : ℝ} (hr : 0 ≤ r) (hrρ : r < ‖ρ‖) :
    ∃ R S : Measure Ω, IsEquivProbMeasure μ R ∧ IsEquivProbMeasure μ S ∧
      R + S = (2 : ℝ≥0∞) • μ ∧
      (∀ j, Martingale (fun t ↦ X j (min t T)) (natFiltration hBmeas) R) ∧
      (∀ j, Martingale (fun t ↦ X j (min t T)) (natFiltration hBmeas) S) ∧
      (∫ ω, H ω ∂S) < (∫ ω, H ω ∂μ) ∧
      ∃ D : Lp ℝ 2 μ, (∀ᵐ ω ∂μ, 0 ≤ D ω) ∧
        R = μ.withDensity (fun ω ↦ ENNReal.ofReal (D ω)) ∧
        r * ‖D - Lp.const 2 μ (1 : ℝ)‖ < (∫ ω, H ω ∂R) - (∫ ω, H ω ∂μ) := by
  obtain ⟨ψ, C, he, hb, hψ, hp⟩ :=
    exists_bounded_orthogonal_integral (hB.isFilteredPreBrownian hBmeas) σ hBc ho hr hrρ
  let Z := itoIntegralCLM (hB.isFilteredPreBrownian hBmeas) T ψ
  have hz : (∫ ω, Z ω ∂μ) = 0 := integral_itoIntegralCLM (hB.isFilteredPreBrownian hBmeas) T ψ
  have hpair : ⟪Z, G⟫_ℝ = 0 :=
    inner_portfolio_eq_zero_of_ae_mul_eq_zero hB hBmeas σ he hG
  have hcov : (∫ ω, Z ω * H ω ∂μ) = ‖Z‖ ^ 2 := by
    have hh := congrArg (fun U ↦ ⟪Z, U⟫_ℝ) hd
    rw [inner_sub_right, inner_lpConst_right, hz, zero_mul, sub_zero, inner_add_right,
      hpair, zero_add] at hh
    rw [← inner_eq_integral_mul, hh]
    exact hp
  have hn : 0 < ‖Z‖ := hr.trans_lt hψ
  have hpos := (sq_pos_of_pos hn).trans_eq hcov.symm
  have hm := (Lp.stronglyMeasurable Z).measurable
  have hi := (Lp.memLp H).integrable one_le_two
  obtain ⟨c, hc, hC, hR, hS, ha, ht, hu, hlo, -⟩ := exists_martingales_of_orthogonal
    (fun j ↦ martingale_min_of_martingale (hx j) T) hm
    hb hz (integral_mul_eventIncrement_eq_zero (hB.isFilteredPreBrownian hBmeas) hx σ hs he) hi hpos
  let D := Lp.const 2 μ (1 : ℝ) + c • Z
  have hD : ⇑D =ᵐ[μ] fun ω ↦ 1 + c * Z ω := by
    filter_upwards [Lp.coeFn_add (Lp.const 2 μ (1 : ℝ)) (c • Z),
      Lp.coeFn_const 2 μ (1 : ℝ), Lp.coeFn_smul c Z] with ω h1 h2 h3
    rw [show D ω = _ from h1, Pi.add_apply, h2, h3, Pi.smul_apply, Function.const_apply,
      smul_eq_mul]
  refine ⟨_, _, hR, hS, ha, ht, hu, hlo, D, ?_, ?_, ?_⟩
  · filter_upwards [hD, ae_pos_affineDensity hb hC] with ω hw hp
    exact hw.symm ▸ hp.le
  · exact withDensity_congr_ae (hD.symm.mono fun _ hw ↦ congrArg ENNReal.ofReal hw)
  · have hv := (integrable_and_integral_affineTilt hm hb hC _ hi).2
    simp only [smul_eq_mul] at hv
    unfold D
    rw [hv, hcov, add_sub_cancel_left, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc]
    calc
      _ < ‖Z‖ * (c * ‖Z‖) := mul_lt_mul_of_pos_right hψ (mul_pos hc hn)
      _ = c * ‖Z‖ ^ 2 := by ring

/-- **A price disagreement for the specified claim.** If portfolios cannot
deliver its centered payoff, two equivalent martingale probabilities with
midpoint `μ` put the claim strictly on opposite sides of its mean. -/
theorem exists_martingale_laws_of_not_replicated (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hm : AEStronglyMeasurable[natFiltration hBmeas T] (⇑H) μ)
    (hn : ⇑(H - Lp.const 2 μ (∫ ω, H ω ∂μ)) ∉ brownianPortfolioGains hB hBmeas σ) :
    ∃ R S : Measure Ω, IsEquivProbMeasure μ R ∧ IsEquivProbMeasure μ S ∧
      R + S = (2 : ℝ≥0∞) • μ ∧
      (∀ j, Martingale (fun t ↦ X j (min t T)) (natFiltration hBmeas) R) ∧
      (∀ j, Martingale (fun t ↦ X j (min t T)) (natFiltration hBmeas) S) ∧
      (∫ ω, H ω ∂S) < (∫ ω, H ω ∂μ) ∧ (∫ ω, H ω ∂μ) < (∫ ω, H ω ∂R) := by
  obtain ⟨G, ρ, ho, hd, -, hopt⟩ := exists_brownian_variance_optimal hB hBmeas σ hBc hm
  have hG := ((hopt _ _).mpr ⟨rfl, rfl⟩).1
  have hne : ρ ≠ 0 := by
    intro he
    rw [he, map_zero, add_zero] at hd
    exact hn (hd.symm ▸ hG)
  obtain ⟨R, S, hR, hS, ha, ht, hu, hlo, _, _, _, hhi⟩ :=
    exists_brownian_price_shift hB hBmeas hx σ hs hBc hG ho hd le_rfl (norm_pos_iff.mpr hne)
  rw [zero_mul, sub_pos] at hhi
  exact ⟨R, S, hR, hS, ha, ht, hu, hlo, hhi⟩

/-- **Replication at a given price is valuation agreement.** For one square-integrable
terminal claim it suffices to test equivalent common martingale laws dominated
by twice the original probability. The replicating holdings are integrated
against the traded martingales and summed unconditionally in `L²`. -/
theorem exists_brownian_replication_iff_bounded_changes (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hm : AEStronglyMeasurable[natFiltration hBmeas T] (⇑H) μ) (a : ℝ) :
    (∃ θ : (j : J) → Lp ℝ 2 (bracketMeasure (μ := μ) T (σ j)),
      HasSum (fun j ↦ itoIntegralAgainstCLM (hB.isFilteredPreBrownian hBmeas) T (σ j) (θ j))
        (H - Lp.const 2 μ a)) ↔
    ∀ R : Measure Ω, IsEquivProbMeasure μ R → R ≤ (2 : ℝ≥0∞) • μ →
      (∀ j, Martingale (fun t ↦ X j (min t T)) (natFiltration hBmeas) R) →
      (∫ ω, H ω ∂R) = a := by
  rw [← mem_brownianPortfolioGains_iff hB hBmeas σ]
  constructor
  · intro h R hr hb hxR
    have := hr.isProb
    obtain ⟨D, hd, hR⟩ := exists_memLp_withDensity_of_le_smul 2 (by norm_num) hb
    exact integral_eq_of_brownian_replication hB hBmeas hx σ hs h hd hR hxR
  intro h
  have hu : μ ≤ (2 : ℝ≥0∞) • μ := by
    rw [two_smul]
    exact Measure.le_add_right le_rfl
  have ha := h μ ⟨inferInstance, .rfl, .rfl⟩ hu
    (fun j ↦ martingale_min_of_martingale (hx j) T)
  rw [← ha]
  by_contra hn
  obtain ⟨R, S, hR, -, he, hr, -, -, hhi⟩ :=
    exists_martingale_laws_of_not_replicated hB hBmeas hx σ hs hBc hm hn
  exact hhi.ne (ha.trans (h R hR (he ▸ Measure.le_add_right le_rfl) hr).symm)

/-- **The price spread cannot exceed residual risk times density distance.**
The gain and cash parts cancel under both laws. No uniform density bound
or equivalence is required for this direction. -/
theorem brownian_price_error_le
    {G : Lp ℝ 2 μ} {ρ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))}
    (hG : ⇑G ∈ brownianPortfolioGains hB hBmeas σ)
    (hd : H - Lp.const 2 μ (∫ ω, H ω ∂μ) = G + itoIntegralCLM
    (hB.isFilteredPreBrownian hBmeas) T ρ)
    {D : Lp ℝ 2 μ} (hD : ∀ᵐ ω ∂μ, 0 ≤ D ω) {R : Measure Ω} [IsProbabilityMeasure R]
    (hr : R = μ.withDensity fun ω ↦ ENNReal.ofReal (D ω))
    (hm : ∀ j, Martingale (fun t ↦ X j (min t T)) (natFiltration hBmeas) R) :
    |(∫ ω, H ω ∂R) - (∫ ω, H ω ∂μ)| ≤ ‖ρ‖ * ‖D - Lp.const 2 μ (1 : ℝ)‖ := by
  let Z := itoIntegralCLM (hB.isFilteredPreBrownian hBmeas) T ρ
  have hg : H - Z - Lp.const 2 μ (∫ ω, H ω ∂μ) = G := by
    rw [sub_right_comm, hd, add_sub_cancel_right]
  have h := integral_eq_of_brownian_replication hB hBmeas hx σ hs
    (H := H - Z) (a := ∫ ω, H ω ∂μ) (by rw [hg]; exact hG) hD hr hm
  have he : (∫ ω, H ω ∂R) - (∫ ω, H ω ∂μ) = ⟪Z, D - Lp.const 2 μ (1 : ℝ)⟫_ℝ := by
    rw [← h, integral_eq_inner_density hD hr, integral_eq_inner_density hD hr,
      inner_sub_right, inner_sub_right, inner_lpConst_right,
      integral_itoIntegralCLM (hB.isFilteredPreBrownian hBmeas) T ρ, zero_mul,
        sub_zero, sub_sub_cancel,
      real_inner_comm]
  rw [he, ← itoIntegralCLM_norm (hB.isFilteredPreBrownian hBmeas) T ρ]
  exact abs_real_inner_le_norm _ _

/-- **Sharp price sensitivity.** The minimum root-mean-square hedging error
is the least nonnegative constant bounding absolute price differences by
the `L²` distance of the density from one. Already the equivalent common
martingale laws dominated by twice the reference probability require
this constant. No claim is made that one law attains a nonzero ratio. -/
theorem exists_varianceOptimal_isLeast_brownian_price_bound
    (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hm : AEStronglyMeasurable[natFiltration hBmeas T] (⇑H) μ) :
    ∃ G : Lp ℝ 2 μ,
      IsVarianceOptimal μ (brownianPortfolioGains hB hBmeas σ) (⇑H) (∫ ω, H ω ∂μ) (⇑G) ∧
      IsLeast {c : ℝ | 0 ≤ c ∧ ∀ (R : Measure Ω) (D : Lp ℝ 2 μ),
        IsEquivProbMeasure μ R → R ≤ (2 : ℝ≥0∞) • μ → (∀ᵐ ω ∂μ, 0 ≤ D ω) →
        R = μ.withDensity (fun ω ↦ ENNReal.ofReal (D ω)) →
        (∀ j, Martingale (fun t ↦ X j (min t T)) (natFiltration hBmeas) R) →
        |(∫ ω, H ω ∂R) - (∫ ω, H ω ∂μ)| ≤ c * ‖D - Lp.const 2 μ (1 : ℝ)‖}
        (Real.sqrt (∫ ω, (H ω - ((∫ u, H u ∂μ) + G ω)) ^ 2 ∂μ)) := by
  obtain ⟨G, ρ, ho, hd, hen, hopt⟩ := exists_brownian_variance_optimal hB hBmeas σ hBc hm
  have hG := (hopt _ _).mpr ⟨rfl, rfl⟩
  refine ⟨G, hG, ?_⟩
  rw [hen, Real.sqrt_sq (norm_nonneg ρ)]
  refine ⟨⟨norm_nonneg _, ?_⟩, ?_⟩
  · intro R D hr _ hD he ht
    have := hr.isProb
    exact brownian_price_error_le hB hBmeas hx σ hs hG.1 hd hD he ht
  · rintro c ⟨hc, h⟩
    by_contra! hl
    obtain ⟨R, S, hR, -, ha, ht, -, -, D, hD, he, hhi⟩ :=
      exists_brownian_price_shift hB hBmeas hx σ hs hBc hG.1 ho hd hc hl
    exact hhi.not_ge ((le_abs_self _).trans
      (h R D hR (ha ▸ Measure.le_add_right le_rfl) hD he ht))

end MathFinLib
