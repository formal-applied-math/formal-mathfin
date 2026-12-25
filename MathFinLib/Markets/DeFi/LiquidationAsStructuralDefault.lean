/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Markets.DeFi.Aave
public import MathFinLib.Markets.DeFi.Dai
public import MathFinLib.Models.BlackScholes.Forward
public import MathFinLib.Models.Credit.KMVMerton

/-!
# Lending-protocol liquidation as Merton structural default

A collateralised loan in a lending protocol is liquidatable once the collateral value falls
below a multiple of the debt: a Dai vault once `collateral / debt < LR` (`Dai.isLiquidatable`),
an Aave position once its health factor `collateral · LT / debt` drops below `1`. With the
collateral value lognormal and the debt fixed, "liquidatable at the horizon `T`" is exactly
Merton's (1974) default event `V_T < F` with default barrier `F = LR · debt`, respectively
`F = debt / LT`. Its probability is the library's KMV default probability
`kmvPD = Φ(−d₂)` (`Models/Credit/KMVMerton.lean`).

The lognormal hypothesis is the library's `LognormalHyp Q C₀ μ σ T Z`: `Z` is standard normal
under `Q` and the collateral value at `T` is `bsTerminal C₀ μ σ T (Z ·)`. The slot `μ` is the
collateral's drift, so `Q` may be the physical measure (drift `μ`) or the risk-neutral one
(`μ = r`). The barrier is a separate positive level.

## Main results

* `prob_bsTerminal_lt_eq_kmvPD`: `Q(S_T < K) = kmvPD S₀ K μ σ T = Φ(−d₂)`.
* `prob_isLiquidatable_eq_kmvPD`: the probability that a Dai vault is liquidatable at `T`.
* `prob_healthFactorV1_lt_one_eq_kmvPD`: the probability that an Aave single-asset health factor
  is below `1` at `T`.
* `prob_healthFactorV2_lt_one_le_kmvPD`, `one_sub_div_le_prob_healthFactorV2_lt_one`: the
  multi-asset health factor, whose numerator is a sum of lognormals, so the probability of
  `Hf < 1` has no closed form. It is bounded above by the single-asset Merton–KMV probability of
  any one collateral asset, and below by the Markov bound `1 − E[∑ LTᵢ Cᵢ] / D` from first
  moments alone (no joint law of the assets is assumed). Both at the horizon `T`.
* `one_sub_integral_div_le_prob_lt`: the Markov bound `Q(f < D) ≥ 1 − E[f] / D`.

## Scope

The event is checked at the single date `T`. Protocols liquidate at the first time the threshold
is crossed, a first-passage event before `T`; its probability is
`Markets/DeFi/LiquidationFirstPassage.lean`'s. The
debt is a fixed number at `T` (accrue it first, e.g. with
`Dai.debt_mul_zcbPrice_log_eq`); only one collateral asset is risky.

## References

* [Aave, *Aave Protocol V2 whitepaper*][Aave2020], §5
* [R. C. Merton, *On the pricing of corporate debt: the risk structure of interest
  rates*][Merton1974]

## Tags

Merton structural model, default probability, DeFi lending, liquidation, health factor, KMV,
MSC 91G40, MSC 91G80, JEL G33
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory

/-- **The lognormal shortfall probability is the Merton–KMV default probability**: under
`LognormalHyp`, `Q(S_T < K) = kmvPD S₀ K μ σ T = Φ(−d₂)`. The strict and non-strict events have the
same probability because the standard normal law has no atoms. -/
theorem prob_bsTerminal_lt_eq_kmvPD {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {S_0 K μ σ T : ℝ} {Z : Ω → ℝ} (h : LognormalHyp Q S_0 μ σ T Z)
    (hK : 0 < K) :
    (Q {ω | bsTerminal S_0 μ σ T (Z ω) < K}).toReal = kmvPD S_0 K μ σ T := by
  obtain ⟨hS_0, hσ, hT, hZ⟩ := h
  have hset : {ω | bsTerminal S_0 μ σ T (Z ω) < K} = Z ⁻¹' Set.Iio (-bsd2 S_0 K μ σ T) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
    exact bsTerminal_lt_iff hS_0 hK hσ hT (Z ω)
  have : NullSingletonClass (gaussianReal (0 : ℝ) 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [hset, ← Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Iio, hZ.map_eq,
    measure_congr (Iio_ae_eq_Iic (μ := gaussianReal 0 1)), ← Phi_def, kmvPD,
    kmvDistanceToDefault_eq_bsd2 _ _ _ _ _ hS_0 hK]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]

/-- **Probability that a Dai vault is liquidatable at the horizon.** With collateral value
`bsTerminal C₀ μ σ T (Z ·)` (lognormal, `LognormalHyp`), debt `D > 0` at `T` and liquidation ratio
`LR`, the probability that `collateral / debt < LR` at `T` is the Merton–KMV default probability
with barrier `LR · D`: `Φ(−d₂(C₀, LR·D, μ, σ, T))`. A check at `T` only, not the first passage
before `T`. -/
theorem prob_isLiquidatable_eq_kmvPD {C_0 D LR μ σ T : ℝ} {Z : Ω → ℝ} (hD : 0 < D)
    (h : LognormalHyp Q C_0 μ σ T Z) (hLR : 0 < LR) :
    (Q {ω | DeFi.Dai.isLiquidatable (bsTerminal C_0 μ σ T (Z ω)) D LR}).toReal
      = kmvPD C_0 (LR * D) μ σ T := by
  simp_rw [DeFi.Dai.isLiquidatable_iff_mul hD]
  exact prob_bsTerminal_lt_eq_kmvPD h (mul_pos hLR hD)

/-- **Probability that an Aave health factor is below `1` at the horizon.** With collateral value
`bsTerminal C₀ μ σ T (Z ·)` (lognormal, `LognormalHyp`), liquidation threshold `LT > 0` and total
debt `B + F > 0` at `T`, the probability that `healthFactorV1 < 1` (the whitepaper's liquidation
criterion) is the Merton–KMV default probability with barrier `(B + F) / LT`. A check at `T` only,
not the first passage before `T`. -/
theorem prob_healthFactorV1_lt_one_eq_kmvPD {C_0 LT B F μ σ T : ℝ} {Z : Ω → ℝ}
    (hdebt : 0 < B + F) (hLT : 0 < LT) (h : LognormalHyp Q C_0 μ σ T Z) :
    (Q {ω | DeFi.Aave.healthFactorV1 (bsTerminal C_0 μ σ T (Z ω)) LT B F < 1}).toReal
      = kmvPD C_0 ((B + F) / LT) μ σ T := by
  simp_rw [DeFi.Aave.healthFactorV1_lt_one_iff hdebt, ← lt_div_iff₀ hLT]
  exact prob_bsTerminal_lt_eq_kmvPD h (div_pos hdebt hLT)


/-- **Markov lower bound for a shortfall probability.** For a nonnegative integrable `f` and a
level `D > 0`, `Q(f < D) ≥ 1 − E[f] / D`: the events `{f < D}` and `{D ≤ f}` cover the space and
`D · Q(D ≤ f) ≤ E[f]` (Markov). -/
theorem one_sub_integral_div_le_prob_lt {f : Ω → ℝ} {D : ℝ} (hD : 0 < D) (hf : ∀ ω, 0 ≤ f ω)
    (hfi : Integrable f Q) : 1 - (∫ ω, f ω ∂Q) / D ≤ (Q {ω | f ω < D}).toReal := by
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hf) hfi D
  have hcompl : {ω | f ω < D}ᶜ = {ω | D ≤ f ω} := by ext ω; simp
  have hunion : (1 : ℝ) ≤ Q.real {ω | f ω < D} + Q.real {ω | D ≤ f ω} := by
    rw [← hcompl]
    calc (1 : ℝ) = Q.real Set.univ := probReal_univ.symm
      _ = Q.real ({ω | f ω < D} ∪ {ω | f ω < D}ᶜ) := by rw [Set.union_compl_self]
      _ ≤ _ := measureReal_union_le _ _
  have h2 : Q.real {ω | D ≤ f ω} ≤ (∫ ω, f ω ∂Q) / D := by
    rw [le_div_iff₀ hD]; linarith
  change 1 - _ ≤ Q.real _
  linarith

section HealthFactor

variable {ι : Type*} {s : Finset ι} {C_0 LT B μ σ : ι → ℝ} {T : ℝ} {Z : ι → Ω → ℝ}

/-- **Upper bound on the multi-asset liquidation probability by a single asset.** The collateral
values `bsTerminal (C₀ i) (μ i) (σ i) T (Z i ·)` are lognormal (each `Z i` standard normal under
`Q`; no joint law is assumed), the thresholds `LTᵢ` are positive and the total debt `D = ∑ Bᵢ` is
positive. Since every term of `healthFactorV2`'s numerator is nonnegative, `Hf < 1` forces
`LTᵢ · Cᵢ < D` for each single asset `i ∈ s`, so the probability that the health factor is
below `1` at `T` is at most the Merton–KMV default probability of asset `i` alone with barrier
`D / LTᵢ`. The ratio of a sum of lognormals has no closed form; this is a bound, not the
probability. A check at `T` only. -/
theorem prob_healthFactorV2_lt_one_le_kmvPD (hB : 0 < ∑ i ∈ s, B i) (hLT : ∀ i ∈ s, 0 < LT i)
    (h : ∀ i ∈ s, LognormalHyp Q (C_0 i) (μ i) (σ i) T (Z i)) {i : ι} (hi : i ∈ s) :
    (Q {ω | DeFi.Aave.healthFactorV2 s (fun j ↦ bsTerminal (C_0 j) (μ j) (σ j) T (Z j ω))
        LT B < 1}).toReal ≤
      kmvPD (C_0 i) ((∑ j ∈ s, B j) / LT i) (μ i) (σ i) T := by
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω ↦ ?_)).trans
    (prob_bsTerminal_lt_eq_kmvPD (h i hi) (div_pos hB (hLT i hi))).le
  have hnum : bsTerminal (C_0 i) (μ i) (σ i) T (Z i ω) * LT i ≤
      ∑ j ∈ s, bsTerminal (C_0 j) (μ j) (σ j) T (Z j ω) * LT j :=
    Finset.single_le_sum (f := fun j ↦ bsTerminal (C_0 j) (μ j) (σ j) T (Z j ω) * LT j)
      (fun j hj ↦ mul_nonneg (by have := (h j hj).S_0_pos; unfold bsTerminal; positivity)
        (hLT j hj).le) hi
  have hω' : ∑ j ∈ s, bsTerminal (C_0 j) (μ j) (σ j) T (Z j ω) * LT j < ∑ j ∈ s, B j := by
    simpa only [Set.mem_ofPred_eq, DeFi.Aave.healthFactorV2, div_lt_one hB] using hω
  exact (lt_div_iff₀ (hLT i hi)).2 (hnum.trans_lt hω')

/-- **Moment (Markov) lower bound on the multi-asset liquidation probability.** Under the
hypotheses of `prob_healthFactorV2_lt_one_le_kmvPD`, with nonnegative thresholds, the probability
that `healthFactorV2 < 1` at `T` is at least `1 − E[∑ LTᵢ Cᵢ] / D`, where
`E[Cᵢ] = C₀ᵢ e^{μᵢ T}` (`expected_terminal_eq_forward`): only the first moments of the assets
enter, not their joint law. A check at `T` only. -/
theorem one_sub_div_le_prob_healthFactorV2_lt_one (hB : 0 < ∑ i ∈ s, B i)
    (hLT : ∀ i ∈ s, 0 ≤ LT i) (h : ∀ i ∈ s, LognormalHyp Q (C_0 i) (μ i) (σ i) T (Z i)) :
    1 - (∑ i ∈ s, C_0 i * Real.exp (μ i * T) * LT i) / ∑ i ∈ s, B i ≤
      (Q {ω | DeFi.Aave.healthFactorV2 s (fun j ↦ bsTerminal (C_0 j) (μ j) (σ j) T (Z j ω))
        LT B < 1}).toReal := by
  have hint (i : ι) (hi : i ∈ s) :
      Integrable (fun ω ↦ bsTerminal (C_0 i) (μ i) (σ i) T (Z i ω) * LT i) Q :=
    (integrable_bsTerminal (h i hi).Z_law _ _ _ _).mul_const _
  have hE : ∫ ω, ∑ i ∈ s, bsTerminal (C_0 i) (μ i) (σ i) T (Z i ω) * LT i ∂Q =
      ∑ i ∈ s, C_0 i * Real.exp (μ i * T) * LT i := by
    rw [integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_mul_const, expected_terminal_eq_forward (h i hi)]
  have hset : {ω | DeFi.Aave.healthFactorV2 s
        (fun j ↦ bsTerminal (C_0 j) (μ j) (σ j) T (Z j ω)) LT B < 1} =
      {ω | ∑ i ∈ s, bsTerminal (C_0 i) (μ i) (σ i) T (Z i ω) * LT i < ∑ j ∈ s, B j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, DeFi.Aave.healthFactorV2, div_lt_one hB]
  rw [hset, ← hE]
  exact one_sub_integral_div_le_prob_lt hB
    (fun ω ↦ Finset.sum_nonneg fun i hi ↦ mul_nonneg
      (by have := (h i hi).S_0_pos; unfold bsTerminal; positivity) (hLT i hi))
    (integrable_finsetSum _ hint)

end HealthFactor

end MathFinLib
