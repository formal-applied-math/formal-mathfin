/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.ContinuousSelfFinancing

/-!
# Self-financing trading does not depend on the numéraire

Holdings are self-financing in the prices `Sⁱ` if and only if they are self-financing in the prices
`Sⁱ / N`, for an Itô process `N` that almost surely has no zero on `[0, T]`. The market has finitely
many assets and a finite Brownian family; `N` may be a bank account, a bond, a stock, or a process
that is not traded.

The reason is the product rule. If `dV = ∑ᵢ φⁱ dSⁱ` and `V = ∑ᵢ φⁱ Sⁱ`, then for every Itô process
`M` the rule for `d(VM)` is the sum of `φⁱ` times the rule for `d(SⁱM)`, with the covariation terms
included. The quotient is the case `M = 1/N`, and the converse is the case `M = N`.

## Which gains have to be integrable

`IsSelfFinancingPortfolio` asks that the gain of the whole portfolio be integrable along almost
every path: `∑ᵢ φⁱ bⁱ` in `L¹(0, T]` and `∑ᵢ φⁱ σⁱʲ` in `L²(0, T]`. In this form nothing has to be
assumed on the other side: the integrability is carried over by the product rule, in both
directions.

## Main results

* `isSelfFinancingPortfolio_div_iff`: invariance under a change of numéraire.
* `isSelfFinancingPortfolio_option_iff`: with holdings in the numéraire, the deflated wealth moves
  only through the other deflated assets.
* `isSelfFinancingPortfolio_bank_iff`: the bank account as numéraire.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII],
  §4.5 (the discounted portfolio value) and §9.2 (numéraires)
* [H. Geman, N. El Karoui and J.-C. Rochet, *Changes of Numéraire, Changes of Probability Measure
  and Option Pricing*][GemanElKarouiRochet1995]
* [J. M. Harrison and S. R. Pliska, *Martingales and Stochastic Integrals in the Theory of
  Continuous Trading*][HarrisonPliska1981]

## Tags

numéraire, self-financing strategy, discounting, bank account, Itô product rule, MSC 91G10,
MSC 60H05, JEL G11
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal

namespace MathFinLib.ContinuousMarket

section Portfolio

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {J ι : Type*} [Fintype J] [Fintype ι] {B : J → ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {S φ : ι → ℝ≥0 → Ω → ℝ}

variable (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
include hBc

/-! The results below ask that the Brownian paths be continuous and that the null events be known at
time zero. -/

variable (h0 : nullsAlg mΩ μ ≤ ℱ 0)
include h0

/-- **A change of the unit of account keeps the holdings self-financing.** If all prices are
multiplied by one process `M` with an Itô differential, self-financing holdings stay
self-financing (continuous Brownian paths, null events known at time zero). `M` may be an exchange
rate or the reciprocal of a numéraire, and may be zero or negative. -/
theorem IsSelfFinancingPortfolio.mul {M m : ℝ≥0 → Ω → ℝ} {κ : J → ℝ≥0 → Ω → ℝ}
    (h : IsSelfFinancingPortfolio hB T S φ) (hM : HasItoDifferential hB T M m κ) :
    IsSelfFinancingPortfolio hB T (fun i t ω ↦ S i t ω * M t ω) φ := by
  obtain ⟨hφ, b, σ, hS, hV⟩ := h
  refine ⟨hφ, _, _, fun i ↦ (hS i).mul hBc h0 hM, (hV.mul hBc h0 hM).congr
    (ae_of_all _ fun ω t _ ↦ ?_) (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
    fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_⟩
  · simp only [Finset.sum_mul, mul_assoc]
  · simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (γ := J)]
    congr 1
    · congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Self-financing does not depend on the numéraire.** Let `N` have an Itô differential
`dN = ν dt + ∑ⱼ ηⱼ dBʲ` and, almost surely, no zero on `[0, T]`; a positive price is the case of
interest. Holdings are self-financing in the prices `Sⁱ` if and only if they are self-financing in
the prices `Sⁱ / N`. `N` may be one of the `Sⁱ`, and need not be.

Nothing is assumed about integrability on either side: that the prices `Sⁱ / N` have Itô
differentials when the `Sⁱ` have, that the gain of the portfolio is integrable in one unit when it
is in the other, and the converses, are part of the statement. The Brownian paths are continuous
and the null events are known at time zero, as for every result of this section. -/
theorem isSelfFinancingPortfolio_div_iff {N ν : ℝ≥0 → Ω → ℝ} {η : J → ℝ≥0 → Ω → ℝ}
    (hN : HasItoDifferential hB T N ν η) (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, N t ω ≠ 0) :
    IsSelfFinancingPortfolio hB T (fun i t ω ↦ S i t ω / N t ω) φ ↔
      IsSelfFinancingPortfolio hB T S φ := by
  refine ⟨fun h ↦ (h.mul hBc h0 hN).congr ?_, fun h ↦ ?_⟩
  · filter_upwards [hN0] with ω h t ht i
    exact div_mul_cancel₀ _ (h t ht)
  · simpa only [div_eq_mul_inv] using h.mul hBc h0 (hN.inv hBc h0 hN0)

/-- **Holdings of the assets and of the numéraire.** With `φⁱ` units of the assets `Sⁱ` and `ψ`
units of the numéraire `N`, which almost surely has no zero on `[0, T]`, the wealth
`V = ∑ᵢ φⁱ Sⁱ + ψ N` is self-financing if and only if the holdings are predictable and the
wealth in units of `N` moves only through the deflated assets: `d(V/N) = ∑ᵢ φⁱ d(Sⁱ/N)`. The
numéraire holdings have dropped out of the gain. The differentials
`d(Sⁱ/N) = bⁱ dt + ∑ⱼ σⁱʲ dBʲ` are given; `HasItoDifferential.div` computes them (continuous
Brownian paths, null events known at time zero). -/
theorem isSelfFinancingPortfolio_option_iff {N ν ψ : ℝ≥0 → Ω → ℝ} {η : J → ℝ≥0 → Ω → ℝ}
    {b : ι → ℝ≥0 → Ω → ℝ} {σ : ι → J → ℝ≥0 → Ω → ℝ}
    (hN : HasItoDifferential hB T N ν η) (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, N t ω ≠ 0)
    (hS : ∀ i, HasItoDifferential hB T (fun t ω ↦ S i t ω / N t ω) (b i) (σ i)) :
    IsSelfFinancingPortfolio hB T (fun k : Option ι ↦ k.elim N S) (fun k ↦ k.elim ψ φ) ↔
      ((∀ i, IsStronglyPredictable ℱ (φ i)) ∧ IsStronglyPredictable ℱ ψ) ∧
      HasItoDifferential hB T (fun t ω ↦ (∑ i, φ i t ω * S i t ω + ψ t ω * N t ω) / N t ω)
        (fun s ω ↦ ∑ i, φ i s ω * b i s ω) fun j s ω ↦ ∑ i, φ i s ω * σ i j s ω := by
  have hprice (k : Option ι) : HasItoDifferential hB T
      (fun t ω ↦ (k.elim N S : ℝ≥0 → Ω → ℝ) t ω / N t ω) (k.elim (fun _ _ ↦ 0) b)
      (k.elim (fun _ _ _ ↦ 0) σ) := by
    cases k with
    | none =>
      refine (HasItoDifferential.const hB hBc T 1).congr ?_
        (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
        fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
      filter_upwards [hN0] with ω h t ht
      exact (div_self (h t ht)).symm
    | some i => exact hS i
  rw [← isSelfFinancingPortfolio_div_iff hBc h0 hN hN0, isSelfFinancingPortfolio_iff hBc hprice]
  refine and_congr ⟨fun h ↦ ⟨fun i ↦ h (some i), h none⟩, fun h k ↦ ?_⟩ ?_
  · cases k with
    | none => exact h.2
    | some i => exact h.1 i
  · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, mul_zero, zero_add,
      add_div, Finset.sum_div, mul_div_assoc]
    simp only [add_comm]

/-- **The bank account as numéraire.** Let `dN = r N dt` be a bank account that almost surely has no
zero on `[0, T]`, with a short rate `r`, and `dSⁱ = bⁱ dt + ∑ⱼ σⁱʲ dBʲ`. Only the product `r N` is
used of the rate: it has a predictable version integrable in time. Predictable holdings `φ` of the
assets and `ψ` of the account are self-financing if and only if the discounted wealth satisfies
`d(V/N) = ∑ᵢ φⁱ (bⁱ - r Sⁱ)/N dt + ∑ⱼ (∑ᵢ φⁱ σⁱʲ/N) dBʲ`, which is `∑ᵢ φⁱ d(Sⁱ/N)` (continuous
Brownian paths, null events known at time zero). -/
theorem isSelfFinancingPortfolio_bank_iff {N r ψ : ℝ≥0 → Ω → ℝ} {b : ι → ℝ≥0 → Ω → ℝ}
    {σ : ι → J → ℝ≥0 → Ω → ℝ}
    (hN : HasItoDifferential hB T N (fun s ω ↦ r s ω * N s ω) fun _ _ _ ↦ 0)
    (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, N t ω ≠ 0)
    (hS : ∀ i, HasItoDifferential hB T (S i) (b i) (σ i)) :
    IsSelfFinancingPortfolio hB T (fun k : Option ι ↦ k.elim N S) (fun k ↦ k.elim ψ φ) ↔
      ((∀ i, IsStronglyPredictable ℱ (φ i)) ∧ IsStronglyPredictable ℱ ψ) ∧
      HasItoDifferential hB T (fun t ω ↦ (∑ i, φ i t ω * S i t ω + ψ t ω * N t ω) / N t ω)
        (fun s ω ↦ ∑ i, φ i s ω * ((b i s ω - r s ω * S i s ω) / N s ω))
        fun j s ω ↦ ∑ i, φ i s ω * (σ i j s ω / N s ω) := by
  refine isSelfFinancingPortfolio_option_iff hBc h0 hN hN0 fun i ↦
    ((hS i).div hBc h0 hN hN0).congr (ae_of_all _ fun _ _ _ ↦ rfl) ?_
      fun j ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by simp
  filter_upwards [hN0] with ω h
  refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
  have := h s hs.2
  simp only [mul_zero, Finset.sum_const_zero, zero_div, add_zero]
  field_simp

end Portfolio

end MathFinLib.ContinuousMarket
