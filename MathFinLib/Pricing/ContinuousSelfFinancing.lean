/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Pricing.Market
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoDifferential

/-!
# Self-financing trading in continuous time

Holdings are self-financing when the value of the portfolio changes only through the prices. For
prices with Itô differentials `dSⁱ = bⁱ dt + ∑ⱼ σⁱʲ dBʲ` this is `dV = ∑ᵢ φⁱ dSⁱ`, where
`V = ∑ᵢ φⁱ Sⁱ`. What has to be integrable is the gain of the whole portfolio, not the gain of each
position. This is the one notion of the library for a market driven by Brownian motions: a position
in a market (`IsSelfFinancing`) is the case in which the prices are those of the assets and of the
numéraire.

`MathFinLib.Pricing.SelfFinancingNumeraire` proves that the notion does not depend on the numéraire,
and `MathFinLib.Pricing.DeltaHedging` that the delta hedge of a pricing function is self-financing.

## Main definitions

* `IsSelfFinancingPortfolio`: self-financing holdings in finitely many Itô prices.
* `portfolioValue`, `Admissible`: the value of holdings in the assets and in the numéraire of a
  market, and a lower bound for it in units of the numéraire.
* `IsSelfFinancing`: self-financing holdings in the assets and in the numéraire of a market.

## Main results

* `isSelfFinancingPortfolio_iff`: the equation with any Itô differentials of the prices.
* `IsSelfFinancingPortfolio.reindex`: the prices may be listed in any order.
* `isSelfFinancing_exchangeNumeraire_iff`: a traded asset of positive price may be taken as the
  numéraire of the market.
* `isSelfFinancingPortfolio_const`, `isSelfFinancingPortfolio_elim_const`: constant holdings.
* `isSelfFinancingPortfolio_elim_iff`, `isSelfFinancingPortfolio_pair_iff`: the equation for
  holdings in assets and in a numéraire, and for one asset and a numéraire.
* `isSelfFinancingPortfolio_residual_iff`, `isSelfFinancingPortfolio_pair_residual_iff`: holdings in
  assets, with the rest of the value in the bank account.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], §4.5
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]
* [J. M. Harrison and S. R. Pliska, *Martingales and Stochastic Integrals in the Theory of
  Continuous Trading*][HarrisonPliska1981]

## Tags

self-financing strategy, market, stochastic integral, admissible trading, MSC 91G20, MSC 60H05,
JEL G13
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto.CommonNoise
open scoped NNReal

namespace MathFinLib.ContinuousMarket

section Portfolio

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {J ι : Type*} [Fintype J] [Fintype ι] {B : J → ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {S S' φ : ι → ℝ≥0 → Ω → ℝ}

/-- **Self-financing holdings in finitely many Itô prices.** The holdings `φⁱ` are predictable, the
prices have Itô differentials `dSⁱ = bⁱ dt + ∑ⱼ σⁱʲ dBʲ`, and the value `V = ∑ᵢ φⁱ Sⁱ` moves only
through the prices: `dV = ∑ᵢ φⁱ dSⁱ = (∑ᵢ φⁱ bⁱ) dt + ∑ⱼ (∑ᵢ φⁱ σⁱʲ) dBʲ` on `[0, T]`.

What has to be integrable is the gain of the whole portfolio, along almost every path:
`∑ᵢ φⁱ bⁱ` in `L¹(0, T]` and `∑ᵢ φⁱ σⁱʲ` in `L²(0, T]` for each `j`. The products `φⁱ bⁱ` and
`φⁱ σⁱʲ` of one asset need not be integrable, and no moment is asked. -/
structure IsSelfFinancingPortfolio (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0)
    (S φ : ι → ℝ≥0 → Ω → ℝ) : Prop where
  predictable : ∀ i, IsStronglyPredictable ℱ (φ i)
  exists_gain : ∃ (b : ι → ℝ≥0 → Ω → ℝ) (σ : ι → J → ℝ≥0 → Ω → ℝ),
    (∀ i, HasItoDifferential hB T (S i) (b i) (σ i)) ∧
    HasItoDifferential hB T (fun t ω ↦ ∑ i, φ i t ω * S i t ω)
      (fun s ω ↦ ∑ i, φ i s ω * b i s ω) fun j s ω ↦ ∑ i, φ i s ω * σ i j s ω

/-- Prices that agree on `[0, T]` along almost every path have the same self-financing
holdings. -/
theorem IsSelfFinancingPortfolio.congr (h : IsSelfFinancingPortfolio hB T S φ)
    (hS : ∀ᵐ ω ∂μ, ∀ t ≤ T, ∀ i, S i t ω = S' i t ω) : IsSelfFinancingPortfolio hB T S' φ := by
  obtain ⟨hφ, b, σ, hb, hV⟩ := h
  refine ⟨hφ, b, σ, fun i ↦ (hb i).congr (hS.mono fun ω h t ht ↦ h t ht i)
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl, hV.congr (hS.mono fun ω h t ht ↦ ?_)
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl⟩
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h t ht i]

/-- Self-financing holdings stay self-financing when the prices are listed in another order. -/
theorem IsSelfFinancingPortfolio.reindex {κ : Type*} [Fintype κ]
    (h : IsSelfFinancingPortfolio hB T S φ) (e : κ ≃ ι) :
    IsSelfFinancingPortfolio hB T (fun k ↦ S (e k)) fun k ↦ φ (e k) := by
  obtain ⟨hφ, b, σ, hS, hV⟩ := h
  refine ⟨fun k ↦ hφ (e k), fun k ↦ b (e k), fun k ↦ σ (e k), fun k ↦ hS (e k),
    hV.congr (ae_of_all _ fun ω t _ ↦ ?_) (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
    fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_⟩
  · exact (e.sum_comp fun i ↦ φ i t ω * S i t ω).symm
  · exact (e.sum_comp fun i ↦ φ i s ω * b i s ω).symm
  · exact (e.sum_comp fun i ↦ φ i s ω * σ i j s ω).symm

variable (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {b : ι → ℝ≥0 → Ω → ℝ}
  {σ : ι → J → ℝ≥0 → Ω → ℝ}
include hBc

/-- The self-financing equation may be tested with any Itô differentials of the prices, if the
Brownian paths are continuous: the coefficients are unique up to a null set
(`HasItoDifferential.unique`). -/
theorem isSelfFinancingPortfolio_iff
    (hS : ∀ i, HasItoDifferential hB T (S i) (b i) (σ i)) :
    IsSelfFinancingPortfolio hB T S φ ↔ (∀ i, IsStronglyPredictable ℱ (φ i)) ∧
      HasItoDifferential hB T (fun t ω ↦ ∑ i, φ i t ω * S i t ω)
        (fun s ω ↦ ∑ i, φ i s ω * b i s ω) fun j s ω ↦ ∑ i, φ i s ω * σ i j s ω := by
  refine ⟨fun ⟨hφ, b', σ', hS', hV⟩ ↦ ⟨hφ, ?_⟩, fun ⟨hφ, hV⟩ ↦ ⟨hφ, b, σ, hS, hV⟩⟩
  have hu := fun i ↦ (hS' i).unique hBc (hS i)
  refine hV.congr (ae_of_all _ fun ω t _ ↦ rfl) ?_ fun j ↦ ?_
  · filter_upwards [ae_all_iff.mpr fun i ↦ (hu i).1] with ω h
    filter_upwards [ae_all_iff.mpr h] with s hs
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hs i]
  · filter_upwards [ae_all_iff.mpr fun i ↦ (hu i).2 j] with ω h
    filter_upwards [ae_all_iff.mpr h] with s hs
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hs i]

/-- **Constant holdings are self-financing**, whatever the prices. -/
theorem isSelfFinancingPortfolio_const (hS : ∀ i, HasItoDifferential hB T (S i) (b i) (σ i))
    (c : ι → ℝ) : IsSelfFinancingPortfolio hB T S fun i _ _ ↦ c i :=
  ⟨fun _ ↦ stronglyMeasurable_const, b, σ, hS,
    HasItoDifferential.sum hBc Finset.univ fun i _ ↦ (hS i).const_mul hBc (c i)⟩

/-- **Holdings in assets and in a numéraire.** The self-financing equation of `ψ` units of the
numéraire `N` and `φⁱ` units of the assets `Sⁱ`: the value `ψ N + ∑ᵢ φⁱ Sⁱ` changes by
`ψ dN + ∑ᵢ φⁱ dSⁱ`. -/
theorem isSelfFinancingPortfolio_elim_iff {N ν ψ : ℝ≥0 → Ω → ℝ} {η : J → ℝ≥0 → Ω → ℝ}
    (hN : HasItoDifferential hB T N ν η) (hS : ∀ i, HasItoDifferential hB T (S i) (b i) (σ i)) :
    IsSelfFinancingPortfolio hB T (fun k : Option ι ↦ k.elim N S) (fun k ↦ k.elim ψ φ) ↔
      (IsStronglyPredictable ℱ ψ ∧ ∀ i, IsStronglyPredictable ℱ (φ i)) ∧
        HasItoDifferential hB T (fun t ω ↦ ψ t ω * N t ω + ∑ i, φ i t ω * S i t ω)
          (fun s ω ↦ ψ s ω * ν s ω + ∑ i, φ i s ω * b i s ω)
          fun j s ω ↦ ψ s ω * η j s ω + ∑ i, φ i s ω * σ i j s ω := by
  rw [isSelfFinancingPortfolio_iff hBc (HasItoDifferential.optionElim hN hS), Option.forall]
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some]

/-- **Constant holdings of assets and of a numéraire are self-financing.** -/
theorem isSelfFinancingPortfolio_elim_const {N ν : ℝ≥0 → Ω → ℝ} {η : J → ℝ≥0 → Ω → ℝ}
    (hN : HasItoDifferential hB T N ν η) (hS : ∀ i, HasItoDifferential hB T (S i) (b i) (σ i))
    (c₀ : ℝ) (c : ι → ℝ) :
    IsSelfFinancingPortfolio hB T (fun k : Option ι ↦ k.elim N S)
      fun k ↦ k.elim (fun _ _ ↦ c₀) fun i _ _ ↦ c i := by
  have h : (fun (k : Option ι) (_ : ℝ≥0) (_ : Ω) ↦ k.elim c₀ c)
      = fun k ↦ k.elim (fun _ _ ↦ c₀) fun i _ _ ↦ c i := funext fun k ↦ by cases k <;> rfl
  rw [← h]
  exact isSelfFinancingPortfolio_const hBc (HasItoDifferential.optionElim hN hS) fun k ↦ k.elim c₀ c

/-- **Holdings in assets, with the rest of the value in the bank account.** Let `dN = ρ N dt` be a
bank account without zeros and `dSⁱ = bⁱ dt + ∑ⱼ σⁱʲ dBʲ`. Hold `φⁱ` units of the assets and put
what is left of `X`, which is `X - ∑ᵢ φⁱ Sⁱ`, in the account. These holdings are worth `X`. They are
self-financing if and only if they are predictable and `X` moves by the gains of the assets and the
interest on the rest:
`dX = (∑ᵢ φⁱ bⁱ + ρ (X - ∑ᵢ φⁱ Sⁱ)) dt + ∑ⱼ (∑ᵢ φⁱ σⁱʲ) dBʲ`. -/
theorem isSelfFinancingPortfolio_residual_iff {N ρ X : ℝ≥0 → Ω → ℝ}
    (hN : HasItoDifferential hB T N (fun s ω ↦ ρ s ω * N s ω) fun _ _ _ ↦ 0)
    (hN0 : ∀ t ω, N t ω ≠ 0) (hS : ∀ i, HasItoDifferential hB T (S i) (b i) (σ i)) :
    IsSelfFinancingPortfolio hB T (fun k : Option ι ↦ k.elim N S)
        (fun k ↦ k.elim (fun t ω ↦ (X t ω - ∑ i, φ i t ω * S i t ω) / N t ω) φ) ↔
      (IsStronglyPredictable ℱ (fun t ω ↦ (X t ω - ∑ i, φ i t ω * S i t ω) / N t ω) ∧
          ∀ i, IsStronglyPredictable ℱ (φ i)) ∧
        HasItoDifferential hB T X
          (fun s ω ↦ ∑ i, φ i s ω * b i s ω + ρ s ω * (X s ω - ∑ i, φ i s ω * S i s ω))
          fun j s ω ↦ ∑ i, φ i s ω * σ i j s ω := by
  have hvalue (t : ℝ≥0) (ω : Ω) : (X t ω - ∑ i, φ i t ω * S i t ω) / N t ω * N t ω
      + ∑ i, φ i t ω * S i t ω = X t ω := by
    rw [div_mul_cancel₀ _ (hN0 t ω), sub_add_cancel]
  have hgain (s : ℝ≥0) (ω : Ω) : (X s ω - ∑ i, φ i s ω * S i s ω) / N s ω * (ρ s ω * N s ω)
      + ∑ i, φ i s ω * b i s ω
      = ∑ i, φ i s ω * b i s ω + ρ s ω * (X s ω - ∑ i, φ i s ω * S i s ω) := by
    rw [mul_left_comm, div_mul_cancel₀ _ (hN0 s ω), add_comm]
  rw [isSelfFinancingPortfolio_elim_iff hBc hN hS]
  simp only [hvalue, hgain, mul_zero, zero_add]

end Portfolio

/-! ### One asset and a numéraire -/

section Pair

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {S φ b N : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}
  (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
include hBc

/-- **Holdings in one asset and a numéraire**: the value `ψ N + φ S` changes by `ψ dN + φ dS`. -/
theorem isSelfFinancingPortfolio_pair_iff {ν ψ : ℝ≥0 → Ω → ℝ} {η : J → ℝ≥0 → Ω → ℝ}
    (hN : HasItoDifferential hB T N ν η) (hS : HasItoDifferential hB T S b σ) :
    IsSelfFinancingPortfolio hB T (fun k : Option Unit ↦ k.elim N fun _ ↦ S)
        (fun k ↦ k.elim ψ fun _ ↦ φ) ↔
      (IsStronglyPredictable ℱ ψ ∧ IsStronglyPredictable ℱ φ) ∧
        HasItoDifferential hB T (fun t ω ↦ ψ t ω * N t ω + φ t ω * S t ω)
          (fun s ω ↦ ψ s ω * ν s ω + φ s ω * b s ω)
          fun j s ω ↦ ψ s ω * η j s ω + φ s ω * σ j s ω := by
  simpa only [Fintype.sum_unique, forall_const] using
    isSelfFinancingPortfolio_elim_iff (φ := fun _ : Unit ↦ φ) hBc hN fun _ : Unit ↦ hS

/-- **Holdings in one asset, with the rest of the value in the bank account**: the case of one asset
of `isSelfFinancingPortfolio_residual_iff`. -/
theorem isSelfFinancingPortfolio_pair_residual_iff {ρ X : ℝ≥0 → Ω → ℝ}
    (hN : HasItoDifferential hB T N (fun s ω ↦ ρ s ω * N s ω) fun _ _ _ ↦ 0)
    (hN0 : ∀ t ω, N t ω ≠ 0) (hS : HasItoDifferential hB T S b σ) :
    IsSelfFinancingPortfolio hB T (fun k : Option Unit ↦ k.elim N fun _ ↦ S)
        (fun k ↦ k.elim (fun t ω ↦ (X t ω - φ t ω * S t ω) / N t ω) fun _ ↦ φ) ↔
      (IsStronglyPredictable ℱ (fun t ω ↦ (X t ω - φ t ω * S t ω) / N t ω) ∧
          IsStronglyPredictable ℱ φ) ∧
        HasItoDifferential hB T X (fun s ω ↦ φ s ω * b s ω + ρ s ω * (X s ω - φ s ω * S s ω))
          fun j s ω ↦ φ s ω * σ j s ω := by
  simpa only [Fintype.sum_unique, forall_const] using
    isSelfFinancingPortfolio_residual_iff (X := X) (φ := fun _ : Unit ↦ φ) hBc hN hN0
      fun _ : Unit ↦ hS

end Pair

/-! ### The assets and the numéraire of a market -/

section Market

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι]

/-- The value of `φⁱ` units of the assets and `ψ` units of the numéraire. -/
def portfolioValue (M : Market ι Ω) (φ : ι → ℝ≥0 → Ω → ℝ) (ψ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ψ t ω * M.numeraire t ω + ∑ i, φ i t ω * M.asset i t ω

/-- The value of the portfolio has a deterministic lower bound in units of the numéraire, on one
full-measure set of scenarios for the whole horizon. -/
def Admissible (M : Market ι Ω) (T : ℝ≥0) (φ : ι → ℝ≥0 → Ω → ℝ) (ψ : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ a : ℝ, ∀ᵐ ω ∂M.P, ∀ t ≤ T, a ≤ portfolioValue M φ ψ t ω / M.numeraire t ω

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J]
  {B : J → ℝ≥0 → Ω → ℝ}

/-- **Self-financing holdings in a market**: `φⁱ` units of the assets and `ψ` units of the
numéraire, as holdings in finitely many Itô prices, read with a noise of the market. The Brownian
family has its own measure `μ` and its own filtration `ℱ`, so that the null events may be added to
the information of the market, and so that the prices may be read under a pricing measure. The two
are tied to the market up to the horizon: among the events known to the market at `T`, `μ` and
`M.P` have the same null events, as a pricing measure does (`Market.IsPricingMeasure`), and `ℱ`
contains the information of the market. -/
structure IsSelfFinancing (M : Market ι Ω) (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0)
    (φ : ι → ℝ≥0 → Ω → ℝ) (ψ : ℝ≥0 → Ω → ℝ) : Prop
    extends IsSelfFinancingPortfolio hB T (fun k : Option ι ↦ k.elim M.numeraire M.asset)
      (fun k ↦ k.elim ψ φ) where
  ac : μ.trim (M.𝓕.le T) ≪ M.P.trim (M.𝓕.le T)
  ac' : M.P.trim (M.𝓕.le T) ≪ μ.trim (M.𝓕.le T)
  le_filtration : M.𝓕 ≤ ℱ

omit [Fintype ι] in
/-- Exchanging the value at `none` with the value at `some i₀` is the same as relabelling by the
transposition of `none` and `some i₀`. -/
lemma optionElim_update_eq_elim_swap [DecidableEq ι] {α : Type*} (a : α) (f : ι → α) (i₀ : ι) :
    (fun k : Option ι ↦ k.elim (f i₀) (Function.update f i₀ a))
      = fun k ↦ (Equiv.swap none (some i₀) k).elim a f := by
  funext k
  rcases k with _ | i
  · rw [Equiv.swap_apply_left]
    rfl
  · rcases eq_or_ne i i₀ with h | h
    · subst h
      rw [Equiv.swap_apply_right]
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none i)
        (fun e ↦ h (Option.some.inj e))]
      simp [Function.update_of_ne h]

/-- **A traded asset as the numéraire of a market.** Exchange the numéraire with the asset `i₀`,
of positive price, and the holdings in the two with them: the holdings are self-financing in the
new market if and only if they are in the old one. -/
theorem isSelfFinancing_exchangeNumeraire_iff [DecidableEq ι] {M : Market ι Ω}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {φ : ι → ℝ≥0 → Ω → ℝ} {ψ : ℝ≥0 → Ω → ℝ} {i₀ : ι}
    (h₀ : ∀ t ω, 0 < M.asset i₀ t ω) :
    IsSelfFinancing (M.exchangeNumeraire i₀ h₀) hB T (Function.update φ i₀ ψ) (φ i₀) ↔
      IsSelfFinancing M hB T φ ψ := by
  have key : IsSelfFinancingPortfolio hB T
      (fun k : Option ι ↦ k.elim (M.asset i₀) (Function.update M.asset i₀ M.numeraire))
      (fun k ↦ k.elim (φ i₀) (Function.update φ i₀ ψ)) ↔
      IsSelfFinancingPortfolio hB T (fun k : Option ι ↦ k.elim M.numeraire M.asset)
        (fun k ↦ k.elim ψ φ) := by
    rw [optionElim_update_eq_elim_swap M.numeraire M.asset i₀,
      optionElim_update_eq_elim_swap ψ φ i₀]
    refine ⟨fun h ↦ ?_, fun h ↦ h.reindex _⟩
    simpa only [Equiv.swap_apply_self] using h.reindex (Equiv.swap none (some i₀))
  exact ⟨fun h ↦
      { toIsSelfFinancingPortfolio := key.mp h.toIsSelfFinancingPortfolio
        ac := h.ac
        ac' := h.ac'
        le_filtration := h.le_filtration },
    fun h ↦
      { toIsSelfFinancingPortfolio := key.mpr h.toIsSelfFinancingPortfolio
        ac := h.ac
        ac' := h.ac'
        le_filtration := h.le_filtration }⟩

end Market

end MathFinLib.ContinuousMarket
