/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Choice.Portfolio.Equicorrelation
public import MathFinLib.Choice.Portfolio.MarkowitzNAsset
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul

/-!
# Implied correlation and dispersion

An index replicates its components: with weights `w`, component volatilities `σ` and a common
pairwise correlation `ρ`, the replicated index's variance is the equicorrelation quadratic form
`(1 − ρ)·∑ wᵢ²σᵢ² + ρ·(∑ wᵢσᵢ)²` (`indexVar_equicorrelation`). The fit is subject to
positive semidefiniteness. A general unit-diagonal quadratic form also gives a weighted sum
over distinct pairs.

* The **implied correlation** `impliedCorrelation` is the common correlation that reproduces an
  observed index variance: the equicorrelation identity is affine in `ρ`, so for a squared
  weighted-volatility sum different from the weighted variance sum the observation determines `ρ`
  uniquely (`indexVar_impliedCorrelation`, `impliedCorrelation_unique`). Where the two agree,
  every common correlation reproduces the same variance and the observation identifies none
  (`exists_correlation_of_sq_sum_eq`). With nonzero exposure,
  `exists_admissible_impliedCorrelation_iff` characterizes observations that fit a
  positive-semidefinite equicorrelation matrix.
* The **Bossu proxy** `bossuProxy` (after Bossu 2006, as printed by Jacquier–Slaoui) divides the
  observed variance by the squared weighted sum of volatilities. It is not the implied
  correlation: for the equicorrelated index at a nonzero squared weighted-volatility sum it is
  the common correlation plus
  `(1 − ρ)·∑ wᵢ²σᵢ² / (∑ wᵢσᵢ)²` (`bossuProxy_eq_add_gap`), the idiosyncratic share, and at
  nonnegative weights and volatilities with `ρ ≤ 1` it sits between the correlation and one
  (`bossuProxy_between`). The
  variance-denominated variant of the proxy that the source prints for the realised correlation
  is a lower bound for it at nonnegative weights summing to one, nonnegative volatilities and a
  nonnegative observed variance, by Jensen's inequality (`jensenProxy_le_bossuProxy`).
* A **correlation swap** pays the pairwise correlations averaged over the pairwise weight
  products `wᵢwⱼ`. The source's §3.2 payoff normalises over the unordered pairs, half the
  off-diagonal weight mass `(∑ wᵢ)² − ∑ wᵢ²`; the factor cancels in the ratio. For any
  unit-diagonal matrix of observed correlations,
  `realisedCorrelation_eq_pairAverage` identifies the variance ratio with the weighted mean
  over distinct ordered pairs. Under equicorrelation it gives the common correlation when
  the weight mass is nonzero (`realisedCorrelation_equicorrelation`).
* The **dispersion P&L** of holding the components' variance at weight `wᵢ²` against the index
  variance is `ρ·(∑ wᵢ²σᵢ² − (∑ wᵢσᵢ)²)` (`dispersionPnL_eq`): its sign is that of the common
  correlation times the negative of the off-diagonal share. At the flat weights `wᵢ = 1/d` the index
  variance is the diversification form `((1 − ρ)·∑ σᵢ² + ρ·(∑ σᵢ)²)/d²`
  (`indexVar_equicorrelation_flat_weights`), the heterogeneous-volatility generalisation of
  `dotProduct_mulVec_equicorrelation_equal_weights`.

## Main definitions

* `impliedCorrelation`: the common correlation that reproduces an observed index variance.
* `bossuProxy`: the observed index variance over the squared weighted sum of volatilities.

## Main results

* `indexVar_equicorrelation`: the index variance under equicorrelation, the quadratic form
  `(1 − ρ)·∑ wᵢ²σᵢ² + ρ·(∑ wᵢσᵢ)²`.
* `indexVar_impliedCorrelation` / `impliedCorrelation_unique`: the observed variance determines
  the implied correlation, and it reproduces the observation.
* `indexVar_const_of_sq_sum_eq`: at the boundary the observation identifies no correlation.
* `bossuProxy_eq_add_gap` / `bossuProxy_between`: the proxy and its exact gap.
* `jensenProxy_le_bossuProxy`: the variance-denominated proxy understates the Bossu proxy.
* `realisedCorrelation_equicorrelation`: the correlation swap's floating leg under equicorrelation.
* `dispersionPnL_eq`: the dispersion P&L identity.
* `indexVar_equicorrelation_flat_weights`: the flat-weight form.

## References

* [S. Bossu, *A new approach for modelling and pricing correlation swaps in equity
  derivatives*][Bossu2006], the origin of the proxy (cited through Jacquier–Slaoui, reference [1])
* [A. Jacquier and S. Slaoui, *Variance Dispersion and Correlation Swaps*][JacquierSlaoui],
  §3.1, §3.2 (the static identities; the dynamic P&L and weighting schemes of §5.1–§5.4 and
  Appendix D are out of scope)

## Tags

implied correlation, dispersion trading, correlation swap, Bossu proxy, equicorrelation,
index variance, MSC 91G10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open Finset Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **implied correlation** of an index with weights `w` and component volatilities `σ` at
observed index variance `V`: the common correlation that reproduces `V` in the equicorrelation
identity (`indexVar_impliedCorrelation`). It is junk when the squared weighted sum
`∑ wᵢσᵢ` squared equals the weighted variance sum `∑ wᵢ²σᵢ²`: there the observation identifies no
correlation (`indexVar_const_of_sq_sum_eq`). For an arbitrary observation the solution is real.
Admissibility as a correlation matrix requires the bounds in `posSemidef_equicorrelationMatrix_iff`.
The denominator
`(∑ wᵢσᵢ)² − ∑ wᵢ²σᵢ²` is the source's `∑_{i≠j} wᵢwⱼσᵢσⱼ` rearranged (Jacquier–Slaoui §3.1). -/
noncomputable def impliedCorrelation (w σ : n → ℝ) (V : ℝ) : ℝ :=
  (V - ∑ i, w i ^ 2 * σ i ^ 2) / ((∑ i, w i * σ i) ^ 2 - ∑ i, w i ^ 2 * σ i ^ 2)

/-- The **Bossu proxy** for the implied correlation: the observed index variance `V` divided by
the squared weighted sum of volatilities. For the equicorrelated index at a nonzero squared
weighted-volatility sum it is the common correlation plus the idiosyncratic share
(`bossuProxy_eq_add_gap`). It is junk when the squared
weighted sum `∑ wᵢσᵢ` vanishes: there the division returns `0`, which is not a correlation
(`bossuProxy_junk_at_zero`). -/
noncomputable def bossuProxy (w σ : n → ℝ) (V : ℝ) : ℝ :=
  V / (∑ i, w i * σ i) ^ 2

omit [DecidableEq n] in
/-- The Bossu proxy's junk corner: at a vanishing weighted-volatility sum the total division
returns `0`, which is not a correlation. -/
private theorem bossuProxy_junk_at_zero (w σ : n → ℝ) (V : ℝ) (h : ∑ i, w i * σ i = 0) :
    bossuProxy w σ V = 0 := by
  rw [bossuProxy, h, zero_pow two_ne_zero, div_zero]

/-- The equicorrelation index variance in the affine form: the weighted variance sum plus the
common correlation times the off-diagonal share. -/
private theorem indexVar_eq_add_mul_sub (w σ : n → ℝ) (ρ : ℝ) :
    w ⬝ᵥ (Matrix.of (fun i j ↦ σ i * σ j * equicorrelationMatrix n ρ i j) *ᵥ w)
      = ∑ i, w i ^ 2 * σ i ^ 2 + ρ * ((∑ i, w i * σ i) ^ 2 - ∑ i, w i ^ 2 * σ i ^ 2) := by
  have h : w ⬝ᵥ (Matrix.of (fun i j ↦ σ i * σ j * equicorrelationMatrix n ρ i j) *ᵥ w)
      = (fun i ↦ w i * σ i) ⬝ᵥ ((equicorrelationMatrix n ρ) *ᵥ (fun i ↦ w i * σ i)) := by
    simp only [dotProduct_mulVec_eq_sum, of_apply]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  rw [h, dotProduct_mulVec_equicorrelation]
  have hsq : ∑ i, (w i * σ i) ^ 2 = ∑ i, w i ^ 2 * σ i ^ 2 :=
    sum_congr rfl fun i _ ↦ by ring
  rw [hsq]
  ring

/-- **Index variance under equicorrelation**: with weights `w`, component volatilities `σ` and a
common pairwise correlation `ρ`, the replicated index's variance is the equicorrelation quadratic
form `(1 − ρ)·∑ wᵢ²σᵢ² + ρ·(∑ wᵢσᵢ)²`. -/
theorem indexVar_equicorrelation (w σ : n → ℝ) (ρ : ℝ) :
    w ⬝ᵥ (Matrix.of (fun i j ↦ σ i * σ j * equicorrelationMatrix n ρ i j) *ᵥ w)
      = (1 - ρ) * ∑ i, w i ^ 2 * σ i ^ 2 + ρ * (∑ i, w i * σ i) ^ 2 := by
  rw [indexVar_eq_add_mul_sub]
  ring

/-- **The implied correlation reproduces the observation**: for a squared weighted-volatility
sum different from the weighted variance sum, the equicorrelated index variance at
`impliedCorrelation w σ V` is the observed variance `V`. -/
theorem indexVar_impliedCorrelation (w σ : n → ℝ) (V : ℝ)
    (hSW : (∑ i, w i * σ i) ^ 2 ≠ ∑ i, w i ^ 2 * σ i ^ 2) :
    w ⬝ᵥ (Matrix.of (fun i j ↦
      σ i * σ j * equicorrelationMatrix n (impliedCorrelation w σ V) i j) *ᵥ w) = V := by
  rw [indexVar_eq_add_mul_sub, impliedCorrelation]
  field_simp
  ring

/-- **The observation determines the implied correlation**: two common correlations reproducing
the same index variance coincide whenever the squared weighted-volatility sum differs from the
weighted variance sum. -/
theorem impliedCorrelation_unique (w σ : n → ℝ) {ρ ρ' : ℝ}
    (h : w ⬝ᵥ (Matrix.of (fun i j ↦ σ i * σ j * equicorrelationMatrix n ρ i j) *ᵥ w)
      = w ⬝ᵥ (Matrix.of (fun i j ↦ σ i * σ j * equicorrelationMatrix n ρ' i j) *ᵥ w))
    (hSW : (∑ i, w i * σ i) ^ 2 ≠ ∑ i, w i ^ 2 * σ i ^ 2) : ρ = ρ' := by
  rw [indexVar_eq_add_mul_sub, indexVar_eq_add_mul_sub] at h
  exact mul_right_cancel₀ (sub_ne_zero.mpr hSW) (add_left_cancel h)

/-- **The boundary**: when the squared weighted-volatility sum equals the weighted variance sum,
every common correlation reproduces the same index variance, and the observation identifies no
correlation. There `impliedCorrelation` carries no meaning. -/
theorem indexVar_const_of_sq_sum_eq (w σ : n → ℝ) (ρ : ℝ)
    (h : (∑ i, w i * σ i) ^ 2 = ∑ i, w i ^ 2 * σ i ^ 2) :
    w ⬝ᵥ (Matrix.of (fun i j ↦ σ i * σ j * equicorrelationMatrix n ρ i j) *ᵥ w)
      = ∑ i, w i ^ 2 * σ i ^ 2 := by
  rw [indexVar_eq_add_mul_sub, h]
  ring

/-- At zero slope a common correlation fits the observation exactly when the observation is
the weighted variance sum. In that case every real correlation fits it. -/
theorem exists_correlation_of_sq_sum_eq (w σ : n → ℝ) (V : ℝ)
    (h : (∑ i, w i * σ i) ^ 2 = ∑ i, w i ^ 2 * σ i ^ 2) :
    (∃ ρ : ℝ, w ⬝ᵥ (Matrix.of (fun i j ↦ σ i * σ j * equicorrelationMatrix n ρ i j) *ᵥ w) = V)
      ↔ V = ∑ i, w i ^ 2 * σ i ^ 2 := by
  simp only [indexVar_const_of_sq_sum_eq w σ _ h, exists_const, eq_comm]

/-- **The Bossu proxy and its exact gap**: for the equicorrelated index at a nonzero squared
weighted-volatility sum, the proxy equals the common correlation plus
`(1 − ρ)·∑ wᵢ²σᵢ² / (∑ wᵢσᵢ)²` — the idiosyncratic share. -/
theorem bossuProxy_eq_add_gap (w σ : n → ℝ) (ρ : ℝ) (hS : (∑ i, w i * σ i) ^ 2 ≠ 0) :
    bossuProxy w σ (w ⬝ᵥ (Matrix.of (fun i j ↦ σ i * σ j * equicorrelationMatrix n ρ i j) *ᵥ w))
      = ρ + (1 - ρ) * (∑ i, w i ^ 2 * σ i ^ 2) / (∑ i, w i * σ i) ^ 2 := by
  rw [bossuProxy, indexVar_eq_add_mul_sub]
  have hne : ∑ i, w i * σ i ≠ 0 := fun h => hS (by rw [h]; norm_num)
  field_simp [hne]
  ring

/-- **The proxy sits between the correlation and one**: at nonnegative weights and volatilities,
a nonzero weighted-volatility sum, and a common correlation `ρ ≤ 1`, the Bossu proxy of the
equicorrelated index variance is at least the common correlation and at most one. -/
theorem bossuProxy_between (w σ : n → ℝ) (ρ : ℝ) (hS : (∑ i, w i * σ i) ^ 2 ≠ 0)
    (hρ : ρ ≤ 1) (hw : ∀ i, 0 ≤ w i) (hσ : ∀ i, 0 ≤ σ i) :
    ρ ≤ bossuProxy w σ (w ⬝ᵥ (Matrix.of (fun i j ↦ σ i * σ j * equicorrelationMatrix n ρ i j) *ᵥ w))
      ∧ bossuProxy w σ (w ⬝ᵥ (Matrix.of (fun i j ↦ σ i * σ j * equicorrelationMatrix n ρ i j) *ᵥ w))
        ≤ 1 := by
  have hWpos : 0 ≤ ∑ i, w i ^ 2 * σ i ^ 2 :=
    sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hSpos : 0 < (∑ i, w i * σ i) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hS)
  rw [bossuProxy_eq_add_gap w σ ρ hS]
  refine ⟨le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (by linarith) hWpos) hSpos.le), ?_⟩
  have hWS : ∑ i, w i ^ 2 * σ i ^ 2 ≤ (∑ i, w i * σ i) ^ 2 := by
    simpa only [mul_pow] using Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun i ↦ w i * σ i) (fun i _ ↦ mul_nonneg (hw i) (hσ i))
  have hgap : 0 ≤ (1 - ρ) * ((∑ i, w i * σ i) ^ 2 - ∑ i, w i ^ 2 * σ i ^ 2) :=
    mul_nonneg (by linarith) (sub_nonneg.2 hWS)
  have key : ρ * (∑ i, w i * σ i) ^ 2 + (1 - ρ) * ∑ i, w i ^ 2 * σ i ^ 2
      ≤ (∑ i, w i * σ i) ^ 2 := by
    nlinarith [hρ, hgap]
  have hne : ∑ i, w i * σ i ≠ 0 := fun h => hS (by rw [h]; norm_num)
  have hrw : ρ + ((1 - ρ) * ∑ i, w i ^ 2 * σ i ^ 2) / (∑ i, w i * σ i) ^ 2
      = (ρ * (∑ i, w i * σ i) ^ 2 + (1 - ρ) * ∑ i, w i ^ 2 * σ i ^ 2)
        / (∑ i, w i * σ i) ^ 2 := by
    field_simp [hne]
  rw [hrw, div_le_one hSpos]
  exact key

/-- **The variance-denominated proxy is a lower bound**: at nonnegative weights summing to
one (the hypothesis `hsum` is the sum-to-one condition `∑ wᵢ = 1`; it does not make the weights
equal), nonnegative volatilities and a nonnegative observed variance, the observed variance
divided by the weighted variance sum `∑ wᵢσᵢ²` understates the Bossu proxy, which divides by
the squared weighted-volatility sum instead. The source prints this
variant for the realised correlation and notes the bound is Jensen's. When every `wᵢσᵢ`
vanishes both denominators are zero and both sides are the junk `0`; no correlation is at
issue there. -/
theorem jensenProxy_le_bossuProxy (w σ : n → ℝ) (ρ : ℝ) (hsum : ∑ i, w i = 1)
    (hw : ∀ i, 0 ≤ w i) (hσ : ∀ i, 0 ≤ σ i)
    (hV : 0 ≤ w ⬝ᵥ (Matrix.of (fun i j ↦ σ i * σ j * equicorrelationMatrix n ρ i j) *ᵥ w)) :
    w ⬝ᵥ (Matrix.of (fun i j ↦ σ i * σ j * equicorrelationMatrix n ρ i j) *ᵥ w)
        / (∑ i, w i * σ i ^ 2)
      ≤ bossuProxy w σ
        (w ⬝ᵥ (Matrix.of (fun i j ↦ σ i * σ j * equicorrelationMatrix n ρ i j) *ᵥ w)) := by
  have hJ : (∑ i, w i * σ i) ^ 2 ≤ ∑ i, w i * σ i ^ 2 := by
    have h := ConvexOn.map_sum_le (p := σ) (convexOn_pow (𝕜 := ℝ) 2)
      (fun i _ ↦ hw i) hsum (fun i _ ↦ Set.mem_Ici.2 (hσ i))
    simpa using h
  by_cases hS : (∑ i, w i * σ i) ^ 2 = 0
  · have hzero : ∑ j, w j * σ j = 0 := sq_eq_zero_iff.1 hS
    have h0 : ∀ i, w i * σ i = 0 := fun i ↦ le_antisymm (by
      have := Finset.single_le_sum (f := fun j ↦ w j * σ j)
        (fun j _ ↦ mul_nonneg (hw j) (hσ j)) (Finset.mem_univ i)
      rw [hzero] at this
      linarith)
      (mul_nonneg (hw i) (hσ i))
    have hQ : ∑ i, w i * σ i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [show w i * σ i ^ 2 = σ i * (w i * σ i) from by ring, h0 i, mul_zero]
    simp only [bossuProxy]
    rw [hQ, hS]
  · refine div_le_div_of_nonneg_left hV
      (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hS)) ?_
    exact hJ

/-- **The dispersion P&L**: holding the components' variance at weights `wᵢ²` against the index
variance realises `ρ·(∑ wᵢ²σᵢ² − (∑ wᵢσᵢ)²)` — the common correlation times the weighted
variance sum less the squared weighted-volatility sum. -/
theorem dispersionPnL_eq (w σ : n → ℝ) (ρ : ℝ) :
    ∑ i, w i ^ 2 * σ i ^ 2
        - w ⬝ᵥ (Matrix.of (fun i j ↦ σ i * σ j * equicorrelationMatrix n ρ i j) *ᵥ w)
      = ρ * (∑ i, w i ^ 2 * σ i ^ 2 - (∑ i, w i * σ i) ^ 2) := by
  rw [indexVar_eq_add_mul_sub]
  ring

/-- **The flat-weight index variance**: at the equal weights `wᵢ = 1/d` the equicorrelated index
variance is `((1 − ρ)·∑ σᵢ² + ρ·(∑ σᵢ)²)/d²`, the heterogeneous-volatility generalisation of the
equal-weight diversification floor `dotProduct_mulVec_equicorrelation_equal_weights`. At an empty
index both sides are `0`, the right side as the junk `0/0`; the weights' reading `wᵢ = 1/d` is
for a nonempty index, the domain the cited floor gates with `[Nonempty n]`. -/
theorem indexVar_equicorrelation_flat_weights (σ : n → ℝ) (ρ : ℝ) :
    (fun _ ↦ (Fintype.card n : ℝ)⁻¹) ⬝ᵥ
        (Matrix.of (fun i j ↦ σ i * σ j * equicorrelationMatrix n ρ i j) *ᵥ
          (fun _ ↦ (Fintype.card n : ℝ)⁻¹))
      = ((1 - ρ) * ∑ i, σ i ^ 2 + ρ * (∑ i, σ i) ^ 2) / (Fintype.card n : ℝ) ^ 2 := by
  have hscale : (fun _ ↦ (Fintype.card n : ℝ)⁻¹) ⬝ᵥ
        (Matrix.of (fun i j ↦ σ i * σ j * equicorrelationMatrix n ρ i j) *ᵥ
          (fun _ ↦ (Fintype.card n : ℝ)⁻¹))
      = ((Fintype.card n : ℝ)⁻¹) ^ 2 * σ ⬝ᵥ ((equicorrelationMatrix n ρ) *ᵥ σ) := by
    have h1 := smul_dotProduct_mulVec_smul (equicorrelationMatrix n ρ) σ (Fintype.card n : ℝ)⁻¹
    have h2 : ((Fintype.card n : ℝ)⁻¹ • σ) ⬝ᵥ
          (equicorrelationMatrix n ρ *ᵥ ((Fintype.card n : ℝ)⁻¹ • σ))
        = (fun _ ↦ (Fintype.card n : ℝ)⁻¹) ⬝ᵥ
          (Matrix.of (fun i j ↦ σ i * σ j * equicorrelationMatrix n ρ i j) *ᵥ
            (fun _ ↦ (Fintype.card n : ℝ)⁻¹)) := by
      simp only [dotProduct_mulVec_eq_sum, of_apply, Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
    rw [← h2, h1]
  rw [hscale, dotProduct_mulVec_equicorrelation]
  have hinv : ((Fintype.card n : ℝ)⁻¹) ^ 2 = 1 / (Fintype.card n : ℝ) ^ 2 := by
    rw [inv_pow, inv_eq_one_div]
  rw [hinv, div_mul_eq_mul_div, one_mul]

/-- A fitted parameter represents a positive-semidefinite equicorrelation matrix exactly
when it lies in the admissible interval for the number of assets. -/
theorem exists_admissible_impliedCorrelation_iff (w σ : n → ℝ) (V : ℝ)
    (hn : 2 ≤ Fintype.card n) (hSW : (∑ i, w i * σ i) ^ 2 ≠ ∑ i, w i ^ 2 * σ i ^ 2) :
    (∃ ρ : ℝ, (equicorrelationMatrix n ρ).PosSemidef ∧
      w ⬝ᵥ (Matrix.of (fun i j ↦ σ i * σ j * equicorrelationMatrix n ρ i j) *ᵥ w) = V) ↔
      -1 / ((Fintype.card n : ℝ) - 1) ≤ impliedCorrelation w σ V ∧
        impliedCorrelation w σ V ≤ 1 := by
  have fit := indexVar_impliedCorrelation w σ V hSW
  constructor
  · rintro ⟨ρ, hp, hfit⟩
    rw [← impliedCorrelation_unique w σ (hfit.trans fit.symm) hSW]
    exact (posSemidef_equicorrelationMatrix_iff hn).mp hp
  · exact fun h ↦ ⟨_, (posSemidef_equicorrelationMatrix_iff hn).mpr h, fit⟩

/-- Removing the unit diagonal from a correlation quadratic form leaves the weighted pair
correlations. Each unordered pair occurs twice in the symmetric case. -/
theorem dotProduct_mulVec_sub_diag_eq_pairSum (w : n → ℝ) (R : Matrix n n ℝ)
    (hd : ∀ i, R i i = 1) :
    w ⬝ᵥ (R *ᵥ w) - ∑ i, w i ^ 2 =
      ∑ i, ∑ j ∈ univ.erase i, w i * w j * R i j := by
  rw [dotProduct_mulVec_eq_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have h := sum_erase_add (s := univ) (fun j ↦ w i * w j * R i j) (mem_univ i)
  rw [hd, mul_one, ← sq] at h
  linarith

/-- Removing the unit diagonal gives an identity between two ratios for arbitrary real weights.
Nonzero pair mass gives a normalized pair sum. Nonnegative normalized weights make it a convex
average when the entries of the matrix are observed correlations. -/
theorem realisedCorrelation_eq_pairAverage (w : n → ℝ) (R : Matrix n n ℝ) (hd : ∀ i, R i i = 1) :
    (w ⬝ᵥ (R *ᵥ w) - ∑ i, w i ^ 2) / ((∑ i, w i) ^ 2 - ∑ i, w i ^ 2) =
      (∑ i, ∑ j ∈ univ.erase i, w i * w j * R i j) /
        (∑ i, ∑ j ∈ univ.erase i, w i * w j) := by
  rw [dotProduct_mulVec_sub_diag_eq_pairSum w R hd]
  congr 1
  have h := dotProduct_mulVec_sub_diag_eq_pairSum w (Matrix.of fun _ _ ↦ 1) (fun _ ↦ rfl)
  simp only [dotProduct_mulVec_eq_sum, of_apply, mul_one] at h
  rw [← h, sq, sum_mul]
  simp only [mul_sum]

/-- **The correlation swap's floating leg under equicorrelation**: the ratio of the
off-diagonal share of the equicorrelated portfolio variance to the off-diagonal weight mass
`(∑ wᵢ)² − ∑ wᵢ²` (the gate excludes the zero case) equals the common correlation; this is the
ratio only, a rearrangement of `dotProduct_mulVec_equicorrelation`. The source's printed payoff
normalises over the unordered pairs, half this mass; the factor cancels in the average. A
swap struck at the common correlation therefore pays nothing. -/
theorem realisedCorrelation_equicorrelation (w : n → ℝ) (ρ : ℝ)
    (hW : (∑ i, w i) ^ 2 ≠ ∑ i, w i ^ 2) :
    (w ⬝ᵥ ((equicorrelationMatrix n ρ) *ᵥ w) - ∑ i, w i ^ 2)
        / ((∑ i, w i) ^ 2 - ∑ i, w i ^ 2) = ρ := by
  rw [dotProduct_mulVec_equicorrelation]
  field_simp
  ring

end MathFinLib
