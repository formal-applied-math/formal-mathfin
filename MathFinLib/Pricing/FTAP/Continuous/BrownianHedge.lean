/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.BrownianPortfolio
public import MathFinLib.Pricing.VarianceOptimalHedge

/-!
# Minimum mean-square error for Brownian price portfolios

Represent a terminal claim by a constant and a Brownian integral. Project
its kernel onto the region covered by the traded volatilities. The
complement contributes precisely the unavoidable squared error. This
construction works with any family of prices, including an empty family.

The optimality criterion is the same `IsVarianceOptimal` used for finite
markets. A gain is unique up to almost sure equality. Several portfolios
can produce that gain. `QuadraticHedge` treats finitely many prices which are
local martingales for a general filtration and may jump.

## Main results

* `exists_brownian_decomposition` splits an integral into an attainable gain and
  an integral whose kernel has zero product with each volatility.
* `brownian_hedge_error` separates residual risk, capital error and gain error.
* `exists_countable_hedge_error` integrates the squared claim kernel on the uncovered region.
* `exists_brownian_variance_optimal` gives the optimal capital and gain.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]

## Tags

incomplete market, variance-optimal hedging, Itô integral, JEL G13, MSC 91G20
-/

@[expose] public section

open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLMT itoIntegralCLMT_norm)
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

/-- **Orthogonal decomposition of a Brownian integral.** One countable
subfamily describes the residual energy of every kernel. -/
theorem exists_brownian_decomposition :
    ∃ C : Set J, C.Countable ∧
    ∀ φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)),
    ∃ (G : Lp ℝ 2 μ) (ρ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))),
      ⇑G ∈ brownianPortfolioGains hB hBmeas σ ∧
      (∀ j, (fun z ↦ ρ z * σ j z) =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] 0) ∧
      itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ = G + itoIntegralCLMT
        (hB.isFilteredPreBrownian hBmeas) T ρ ∧
      ‖ρ‖ ^ 2 = ∫ z in {z | ∀ j ∈ C, σ j z = 0}, (φ z) ^ 2
        ∂trimMeasureT (μ := μ) T (natFiltration hBmeas) := by
  obtain ⟨C, hC, hp⟩ := exists_countable_projection σ
  refine ⟨C, hC, fun φ ↦ ?_⟩
  obtain ⟨ρ, ho, hc, hen⟩ := hp φ
  obtain ⟨θ, -, hθ⟩ := exists_portfolio_of_ae_cover hB hBmeas σ hC (φ - ρ) hc
  refine ⟨_, ρ, (mem_brownianPortfolioGains_iff hB hBmeas σ).mpr ⟨θ, hθ⟩, ho, ?_, hen⟩
  rw [map_sub, sub_add_cancel]

/-- The error of a gain plus cash, written as a squared `L²` norm. -/
lemma integral_sq_hedge_error (H F : Lp ℝ 2 μ) (d : ℝ) :
    (∫ ω, (H ω - (d + F ω)) ^ 2 ∂μ) = ‖H - (Lp.const 2 μ d + F)‖ ^ 2 := by
  rw [lp_two_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub H (Lp.const 2 μ d + F),
    Lp.coeFn_add (Lp.const 2 μ d) F, Lp.coeFn_const 2 μ d] with ω hs ha hd
  rw [hs, Pi.sub_apply, ha, Pi.add_apply, hd, Function.const_apply]

variable {H G : Lp ℝ 2 μ} {ρ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))}

/-- **Pythagorean identity.** The squared norm of the uncovered kernel is
the residual risk. Capital and gain errors add separately. -/
theorem brownian_hedge_error (hG : ⇑G ∈ brownianPortfolioGains hB hBmeas σ)
    (ho : ∀ j, (fun z ↦ ρ z * σ j z) =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] 0)
    (hd : H - Lp.const 2 μ (∫ ω, H ω ∂μ) = G + itoIntegralCLMT
    (hB.isFilteredPreBrownian hBmeas) T ρ)
    (d : ℝ) {F : Lp ℝ 2 μ} (hF : ⇑F ∈ brownianPortfolioGains hB hBmeas σ) :
    (∫ ω, (H ω - (d + F ω)) ^ 2 ∂μ) =
      ‖ρ‖ ^ 2 + ((∫ ω, H ω ∂μ) - d) ^ 2 + ‖G - F‖ ^ 2 := by
  let c := (∫ ω, H ω ∂μ) - d
  let Z := itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T ρ
  have hZ {U : Lp ℝ 2 μ} (hU : ⇑U ∈ brownianPortfolioGains hB hBmeas σ) :
      ⟪Z, U⟫_ℝ = 0 := by
    exact inner_portfolio_eq_zero_of_ae_mul_eq_zero hB hBmeas σ ho hU
  have he : H - (Lp.const 2 μ d + F) = Z + Lp.const 2 μ c + (G - F) := by
    unfold c Z
    rw [map_sub]
    calc
      _ = (H - Lp.const 2 μ (∫ ω, H ω ∂μ)) +
          (Lp.const 2 μ (∫ ω, H ω ∂μ) - Lp.const 2 μ d) - F := by abel
      _ = _ := by rw [hd]; abel
  have hconst {U : Lp ℝ 2 μ} (hU : ⇑U ∈ brownianPortfolioGains hB hBmeas σ) :
      ⟪Lp.const 2 μ c, U⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_lpConst_right, integral_portfolio_eq_zero hB hBmeas σ hU,
      zero_mul]
  have hz : ⟪Z, Lp.const 2 μ c⟫_ℝ = 0 := by
    rw [inner_lpConst_right, integral_itoIntegralCLMT
        (hB.isFilteredPreBrownian hBmeas) T ρ, zero_mul]
  have hen : ‖Lp.const 2 μ c‖ ^ 2 = c ^ 2 := by
    rw [Lp.norm_const 2 μ c (by norm_num)]
    simp [Real.norm_eq_abs]
  rw [integral_sq_hedge_error, he, norm_add_sq_real, inner_add_left, inner_sub_right,
    inner_sub_right, hZ hG, hZ hF, hconst hG, hconst hF, norm_add_sq_real, hz, hen,
    show ‖Z‖ = ‖ρ‖ from itoIntegralCLMT_norm (hB.isFilteredPreBrownian hBmeas) T ρ]
  simp [c]

/-- Attainment and uniqueness, with gains identified up to almost sure equality. -/
theorem isVarianceOptimal_brownian_iff (hG : ⇑G ∈ brownianPortfolioGains hB hBmeas σ)
    (ho : ∀ j, (fun z ↦ ρ z * σ j z) =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] 0)
    (hd : H - Lp.const 2 μ (∫ ω, H ω ∂μ) = G + itoIntegralCLMT
    (hB.isFilteredPreBrownian hBmeas) T ρ)
    (d : ℝ) (F : Lp ℝ 2 μ) :
    IsVarianceOptimal μ (brownianPortfolioGains hB hBmeas σ) (⇑H) d (⇑F) ↔
      d = (∫ ω, H ω ∂μ) ∧ F = G := by
  have he := brownian_hedge_error hB hBmeas σ hG ho hd
  constructor
  · rintro ⟨hF, hmin⟩
    have h := hmin (∫ ω, H ω ∂μ) G hG
    rw [he d hF, he _ hG, sub_self, sub_self, norm_zero] at h
    have hc := sq_nonneg ((∫ ω, H ω ∂μ) - d)
    have hg := sq_nonneg ‖G - F‖
    constructor
    · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [h, hc, hg]))).symm
    · apply Eq.symm
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      linarith only [h, hc, hg]
  · rintro ⟨rfl, rfl⟩
    refine ⟨hG, ?_⟩
    rintro d f ⟨U, hu, hU⟩
    have hm := (mem_brownianPortfolioGains_iff hB hBmeas σ).mpr hU
    have heq : (∫ ω, (H ω - (d + f ω)) ^ 2 ∂μ) = ∫ ω, (H ω - (d + U ω)) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hu] with ω hw
      rw [hw]
    rw [heq, he _ hG, he _ hm, sub_self, sub_self, norm_zero]
    linarith only [sq_nonneg ‖F - U‖, sq_nonneg ((∫ ω, H ω ∂μ) - d)]

/-- **The error on the uncovered region.** A countable family of assets
suffices to compute the minimum error for every claim. With the claim
represented by a kernel `φ`, integrate its square only where all the
selected volatilities vanish. -/
theorem exists_countable_hedge_error :
    ∃ C : Set J, C.Countable ∧ ∀ (U : Lp ℝ 2 μ)
      (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))),
      itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ = U - Lp.const 2 μ (∫ ω, U ω ∂μ) →
      ∀ (d : ℝ) (F : Lp ℝ 2 μ),
        IsVarianceOptimal μ (brownianPortfolioGains hB hBmeas σ) (⇑U) d (⇑F) →
        (∫ ω, (U ω - (d + F ω)) ^ 2 ∂μ) =
          ∫ z in {z | ∀ j ∈ C, σ j z = 0}, (φ z) ^ 2
            ∂trimMeasureT (μ := μ) T (natFiltration hBmeas) := by
  obtain ⟨C, hC, hp⟩ := exists_brownian_decomposition hB hBmeas σ
  refine ⟨C, hC, ?_⟩
  intro U φ hφ d F h
  obtain ⟨G, ρ, hG, ho, hd, hen⟩ := hp φ
  rw [hφ] at hd
  obtain ⟨rfl, rfl⟩ := (isVarianceOptimal_brownian_iff hB hBmeas σ hG ho hd d F).mp h
  rw [brownian_hedge_error hB hBmeas σ hG ho hd _ hG, hen]
  simp

/-- **Variance-optimal hedge of one claim.** No spanning condition is needed.
The optimal capital is the mean and the optimal gain is unique in `L²`. The
squared norm of the residual kernel is the minimum squared error. -/
theorem exists_brownian_variance_optimal (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hm : AEStronglyMeasurable[natFiltration hBmeas T] (⇑H) μ) :
    ∃ (G : Lp ℝ 2 μ) (ρ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))),
      (∀ j, (fun z ↦ ρ z * σ j z) =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] 0) ∧
      H - Lp.const 2 μ (∫ ω, H ω ∂μ) = G + itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T ρ ∧
      (∫ ω, (H ω - ((∫ u, H u ∂μ) + G ω)) ^ 2 ∂μ) = ‖ρ‖ ^ 2 ∧
      ∀ d (F : Lp ℝ 2 μ),
        IsVarianceOptimal μ (brownianPortfolioGains hB hBmeas σ) (⇑H) d (⇑F) ↔
          d = (∫ ω, H ω ∂μ) ∧ F = G := by
  obtain ⟨φ, hφ⟩ := exists_itoIntegralCLM_eq_sub_mean hB hBmeas hBc T H hm
  obtain ⟨_, _, hp⟩ := exists_brownian_decomposition hB hBmeas σ
  obtain ⟨G, ρ, hG, ho, hd, -⟩ := hp φ
  rw [hφ] at hd
  refine ⟨G, ρ, ho, hd, ?_, isVarianceOptimal_brownian_iff hB hBmeas σ hG ho hd⟩
  rw [brownian_hedge_error hB hBmeas σ hG ho hd _ hG]
  simp

end MathFinLib
