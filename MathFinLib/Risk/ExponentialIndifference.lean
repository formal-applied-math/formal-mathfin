/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.FTAPMultiState
public import MathFinLib.Risk.FiniteExponentialHedging
public import MathFinLib.Risk.SuperhedgingForGains

/-!
# Exponential utility indifference prices on finite states

The baseline tilted law minimizes relative entropy over pricing probabilities. Its
expectation lies between the buyer's and seller's prices. The corresponding subhedging
and superhedging capitals give outer bounds. Cash and traded gains pass through the
indifference price at their replication cost, and position size rescales risk aversion.

## Main results

* `existsUnique_minimumEntropyPricingMeasure_of_finite`: uniqueness of the
  minimum-entropy pricing probability.
* `exponentialBuyerPrice_le_price_le_exponentialSellerPrice`: the baseline law's
  expectation lies inside the bid and ask.
* `exponentialSellerPrice_le_superhedgingPriceForGains` and
  `neg_superhedgingPriceForGains_neg_le_exponentialBuyerPrice`: hedge-capital bounds.
* `exponentialIndifferencePrices_of_mem_wealthsFromGains`: both sides equal the
  replication capital for an attainable payoff.
* `exponentialSellerPrice_smul`: scaling the claim scales the risk aversion.
* `exists_tendsto_exponentialIndifferencePrices_zero`: both sides tend to the minimal-entropy
  law's expectation as risk aversion tends to zero.
* `tendsto_exponentialSellerPrice_atTop`, `tendsto_exponentialBuyerPrice_atTop`: high risk
  aversion gives the superhedging and subhedging capitals.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §4.9 and §7.4.
* [M. Nutz, J. Wiesel and L. Zhao, *Martingale Schrödinger Bridges and Optimal Semistatic
  Portfolios*][NutzWieselZhao2023], Propositions 1.1 and 1.2, for the connection between
  exponential utility and entropy minimization in the semistatic setting.

## Tags

utility indifference price, minimal entropy, replication, superhedging, incomplete market,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory InformationTheory ProbabilityTheory Real Filter
open scoped Topology

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {P Q : Measure Ω} [IsProbabilityMeasure P] {G : Submodule ℝ (Ω → ℝ)}
  {q H : Ω → ℝ} {γ : ℝ}

private theorem isLeast_hedgedEntropicRisk_of_finite
    (hP : ∀ ω, 0 < P {ω}) (hq : q ∈ pricingProbVectorsForGains G)
    (hpos : ∀ ω, 0 < q ω) (hγ : 0 < γ) (H : Ω → ℝ) :
    IsLeast ((fun k ↦ entropicRisk (H - k) P γ) '' (G : Set (Ω → ℝ)))
      (hedgedEntropicRisk P G H γ) := by
  have := nonempty_of_isProbabilityMeasure P
  obtain ⟨_, _, _, _, hmin, _⟩ := exponentialHedge_duality_of_finite hP hq hpos hγ H
  exact hmin

/-- At zero liability, a tilt of the optimal gain is the unique minimizer of the
Kullback–Leibler divergence over the pricing laws. -/
theorem existsUnique_minimumEntropyPricingMeasure_of_finite
    (hP : ∀ ω, 0 < P {ω}) (hq : q ∈ pricingProbVectorsForGains G)
    (hpos : ∀ ω, 0 < q ω) :
    ∃! R, R ∈ finiteEntropyPricingMeasuresForGains P G ∧
      IsMinOn (fun Q ↦ (klDiv Q P).toReal) (finiteEntropyPricingMeasuresForGains P G) R := by
  have := nonempty_of_isProbabilityMeasure P
  obtain ⟨g, hg, hR, hval, _, hdual⟩ :=
    exponentialHedge_duality_of_finite hP hq hpos one_pos (0 : Ω → ℝ)
  let R := P.tilted fun ω ↦ (1 : ℝ) * (0 - g) ω
  have hRprob : IsProbabilityMeasure R := hR.1
  have hRval : -(klDiv R P).toReal = hedgedEntropicRisk P G 0 1 := by
    change (∫ ω, (0 : ℝ) ∂R) - 1⁻¹ * (klDiv R P).toReal = _ at hval
    simpa only [integral_const, smul_zero, inv_one, one_mul, zero_sub] using hval
  have hRrisk : entropicRisk (-g) P 1 = -(klDiv R P).toReal := by
    have he := (klDiv_tilted_ne_top_and_eq_entropicRisk one_pos (P := P)
      (X := (0 : Ω → ℝ) - g) Integrable.of_finite Integrable.of_finite).2
    change (∫ ω, ((0 : Ω → ℝ) - g) ω ∂R) - 1⁻¹ * (klDiv R P).toReal =
      entropicRisk (0 - g) P 1 at he
    rw [zero_sub, integral_neg', (hR.2.2 g hg).2] at he
    simpa using he.symm
  have hmin : IsMinOn (fun Q ↦ (klDiv Q P).toReal)
      (finiteEntropyPricingMeasuresForGains P G) R := by
    intro Q hQ
    have he := hdual.2 ⟨Q, hQ, rfl⟩
    rw [← hRval] at he
    have hQprob := hQ.1
    exact neg_le_neg_iff.1 (by simpa using he)
  refine ⟨R, ⟨hR, hmin⟩, fun Q ⟨hQ, hQmin⟩ ↦ ?_⟩
  have hQprob := hQ.1
  have hsame := le_antisymm (hQmin hR) (hmin hQ)
  obtain ⟨hK, hgap⟩ := entropicRisk_sub_dual_eq_klDiv_tilted one_pos (P := P)
    (X := (0 : Ω → ℝ) - g) Integrable.of_finite hQ.2.1 Integrable.of_finite
  change klDiv Q R ≠ ⊤ at hK
  change entropicRisk ((0 : Ω → ℝ) - g) P 1 -
    ((∫ ω, ((0 : Ω → ℝ) - g) ω ∂Q) - 1⁻¹ * (klDiv Q P).toReal) =
      1⁻¹ * (klDiv Q R).toReal at hgap
  have hzero := (hQ.2.2 g hg).2
  simp only [zero_sub, integral_neg', hzero, neg_zero, inv_one, one_mul, hRrisk] at hgap
  have hz : (klDiv Q R).toReal = 0 := by
    change (klDiv Q P).toReal = (klDiv R P).toReal at hsame
    rw [← hgap, hsame, sub_self]
  exact klDiv_eq_zero_iff.1 (((ENNReal.toReal_eq_zero_iff _).1 hz).resolve_right hK)

omit [Fintype Ω] in
private theorem expectation_le_exponentialSellerPrice_of_zero_tilt [Finite Ω]
    (hγ : 0 < γ) (hR : Q ∈ finiteEntropyPricingMeasuresForGains P G)
    (h0 : -(γ⁻¹ * (klDiv Q P).toReal) = hedgedEntropicRisk P G 0 γ) :
    (∫ ω, H ω ∂Q) ≤ exponentialSellerPrice P G H γ := by
  have := hR.1
  have hlo := exponentialDual_le_hedgedEntropicRisk hγ (H := H)
    ⟨0, G.zero_mem, Integrable.of_finite⟩ hR Integrable.of_finite
  rw [exponentialSellerPrice, ← h0]
  linarith

/-- The marginal-utility law without the claim gives a price inside the indifference
interval for every liability. -/
theorem exponentialBuyerPrice_le_price_le_exponentialSellerPrice
    (hP : ∀ ω, 0 < P {ω}) (hq : q ∈ pricingProbVectorsForGains G)
    (hpos : ∀ ω, 0 < q ω) (hγ : 0 < γ) :
    ∃ R ∈ finiteEntropyPricingMeasuresForGains P G, ∀ H : Ω → ℝ,
      exponentialBuyerPrice P G H γ ≤ (∫ ω, H ω ∂R) ∧
        (∫ ω, H ω ∂R) ≤ exponentialSellerPrice P G H γ := by
  have := nonempty_of_isProbabilityMeasure P
  obtain ⟨g, _, hR, hval, _, _⟩ := exponentialHedge_duality_of_finite hP hq hpos hγ (0 : Ω → ℝ)
  let R := P.tilted fun ω ↦ γ * ((0 : Ω → ℝ) - g) ω
  have h0 : -(γ⁻¹ * (klDiv R P).toReal) = hedgedEntropicRisk P G 0 γ := by
    change (∫ ω, (0 : ℝ) ∂R) - γ⁻¹ * (klDiv R P).toReal = _ at hval
    simpa only [integral_const, smul_zero, zero_sub] using hval
  refine ⟨R, hR, fun H ↦ ⟨?_, expectation_le_exponentialSellerPrice_of_zero_tilt hγ hR h0⟩⟩
  have he := expectation_le_exponentialSellerPrice_of_zero_tilt (H := -H) hγ hR h0
  rw [integral_neg'] at he
  simpa only [exponentialBuyerPrice, neg_neg] using neg_le_neg he

private theorem hedgedEntropicRisk_le_entropicRisk
    (hP : ∀ ω, 0 < P {ω}) (hq : q ∈ pricingProbVectorsForGains G)
    (hpos : ∀ ω, 0 < q ω) (hγ : 0 < γ) {k : Ω → ℝ} (hk : k ∈ G) :
    hedgedEntropicRisk P G H γ ≤ entropicRisk (H - k) P γ :=
  (isLeast_hedgedEntropicRisk_of_finite hP hq hpos hγ H).2 ⟨k, hk, rfl⟩

/-- Superhedging a liability gives an upper bound on the cash a seller needs to be
indifferent about taking that liability. -/
theorem exponentialSellerPrice_le_superhedgingPriceForGains
    (hP : ∀ ω, 0 < P {ω}) (hq : q ∈ pricingProbVectorsForGains G)
    (hpos : ∀ ω, 0 < q ω) (hγ : 0 < γ) :
    exponentialSellerPrice P G H γ ≤ superhedgingPriceForGains G H := by
  obtain ⟨k, hk, hdom⟩ := exists_gain_at_superhedgingPriceForGains hq hpos H
  let c := superhedgingPriceForGains G H
  obtain ⟨g, hg, heq⟩ := (isLeast_hedgedEntropicRisk_of_finite hP hq hpos hγ 0).1
  change entropicRisk ((0 : Ω → ℝ) - g) P γ = hedgedEntropicRisk P G 0 γ at heq
  have hmono : entropicRisk (H - (k + g)) P γ ≤
      entropicRisk (fun ω ↦ ((0 : Ω → ℝ) - g) ω + c) P γ := by
    apply entropicRisk_mono hγ
    refine ae_of_all _ fun ω ↦ ?_
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, zero_sub]
    have hω : H ω ≤ c + k ω := hdom ω
    linarith
  rw [entropicRisk_add_const hγ, heq] at hmono
  exact sub_le_iff_le_add'.2
    ((hedgedEntropicRisk_le_entropicRisk hP hq hpos hγ (G.add_mem hk hg)).trans hmono)

/-- The subhedging capital obtained from the negative claim is a lower bound on the bid. -/
theorem neg_superhedgingPriceForGains_neg_le_exponentialBuyerPrice
    (hP : ∀ ω, 0 < P {ω}) (hq : q ∈ pricingProbVectorsForGains G)
    (hpos : ∀ ω, 0 < q ω) (hγ : 0 < γ) :
    -superhedgingPriceForGains G (-H) ≤ exponentialBuyerPrice P G H γ :=
  neg_le_neg (exponentialSellerPrice_le_superhedgingPriceForGains hP hq hpos hγ)

omit [Fintype Ω] in
private theorem entropicRisk_cash_gain [Finite Ω] (hγ : 0 < γ) (x : ℝ) (k g : Ω → ℝ) :
    entropicRisk (H + ((fun _ ↦ x) + k) - g) P γ =
      entropicRisk (H - (g - k)) P γ + x := by
  rw [← entropicRisk_add_const hγ]
  congr 1
  funext ω
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

private theorem hedgedEntropicRisk_add_gain_le
    (hP : ∀ ω, 0 < P {ω}) (hq : q ∈ pricingProbVectorsForGains G)
    (hpos : ∀ ω, 0 < q ω) (hγ : 0 < γ) (H : Ω → ℝ) (x : ℝ)
    {k : Ω → ℝ} (hk : k ∈ G) :
    hedgedEntropicRisk P G (H + ((fun _ ↦ x) + k)) γ ≤ hedgedEntropicRisk P G H γ + x := by
  obtain ⟨g, hg, heq⟩ := (isLeast_hedgedEntropicRisk_of_finite hP hq hpos hγ H).1
  change entropicRisk (H - g) P γ = hedgedEntropicRisk P G H γ at heq
  calc
    _ ≤ entropicRisk ((H + ((fun _ ↦ x) + k)) - (g + k)) P γ :=
      hedgedEntropicRisk_le_entropicRisk hP hq hpos hγ (G.add_mem hg hk)
    _ = _ := by rw [entropicRisk_cash_gain hγ x k (g + k), add_sub_cancel_right, heq]

/-- Adding an attainable terminal wealth changes the seller's price by its capital. -/
theorem exponentialSellerPrice_add_wealth
    (hP : ∀ ω, 0 < P {ω}) (hq : q ∈ pricingProbVectorsForGains G)
    (hpos : ∀ ω, 0 < q ω) (hγ : 0 < γ)
    {K : Ω → ℝ} {x : ℝ} (hK : K ∈ wealthsFromGains G x) :
    exponentialSellerPrice P G (H + K) γ = exponentialSellerPrice P G H γ + x := by
  obtain ⟨k, hk, hK⟩ := mem_wealthsFromGains_iff.1 hK
  have hK' : K = (fun _ ↦ x) + k := hK
  have hup : hedgedEntropicRisk P G (H + K) γ ≤ hedgedEntropicRisk P G H γ + x := by
    rw [hK']
    exact hedgedEntropicRisk_add_gain_le hP hq hpos hγ H x hk
  have hlo := hedgedEntropicRisk_add_gain_le hP hq hpos hγ (H + K) (-x) (G.neg_mem hk)
  have he : H + K + ((fun _ ↦ -x) + (-k)) = H := by
    rw [hK']
    funext ω
    simp only [Pi.add_apply, Pi.neg_apply]
    ring
  rw [he] at hlo
  unfold exponentialSellerPrice
  linarith

/-- Replication gives the same capital for the bid, the ask and every pricing expectation. -/
theorem exponentialIndifferencePrices_of_mem_wealthsFromGains
    (hP : ∀ ω, 0 < P {ω}) (hq : q ∈ pricingProbVectorsForGains G)
    (hpos : ∀ ω, 0 < q ω) (hγ : 0 < γ)
    {x : ℝ} (hH : H ∈ wealthsFromGains G x) :
    exponentialBuyerPrice P G H γ = x ∧ exponentialSellerPrice P G H γ = x := by
  have hs (K : Ω → ℝ) (y : ℝ) (h : K ∈ wealthsFromGains G y) :
      exponentialSellerPrice P G K γ = y := by
    simpa only [zero_add, exponentialSellerPrice, sub_self, zero_add] using
      exponentialSellerPrice_add_wealth (H := 0) hP hq hpos hγ h
  have hn : -H ∈ wealthsFromGains G (-x) := by
    obtain ⟨k, hk, rfl⟩ := mem_wealthsFromGains_iff.1 hH
    refine mem_wealthsFromGains_iff.2 ⟨-k, G.neg_mem hk, ?_⟩
    funext ω
    simp only [Pi.neg_apply, neg_add_rev, add_comm]
  exact ⟨by rw [exponentialBuyerPrice, hs (-H) (-x) hn, neg_neg], hs H x hH⟩

omit [Fintype Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure P] in
private theorem entropicRisk_smul (hγ : 0 < γ) {a : ℝ} (ha : 0 < a) (X : Ω → ℝ) :
    entropicRisk (a • X) P γ = a * entropicRisk X P (a * γ) := by
  have he (ω : Ω) : γ * (a • X) ω = a * γ * X ω := by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [entropicRisk, he]
  field_simp

/-- When the liability is scaled by a positive number, rescale trading positions by the
same number and multiply risk aversion by that number. -/
theorem hedgedEntropicRisk_smul
    (hP : ∀ ω, 0 < P {ω}) (hq : q ∈ pricingProbVectorsForGains G)
    (hpos : ∀ ω, 0 < q ω) (hγ : 0 < γ) {a : ℝ} (ha : 0 < a) :
    hedgedEntropicRisk P G (a • H) γ = a * hedgedEntropicRisk P G H (a * γ) := by
  have hL := isLeast_hedgedEntropicRisk_of_finite hP hq hpos (mul_pos ha hγ) H
  obtain ⟨g, hg, heq⟩ := hL.1
  have hscaled (k : Ω → ℝ) : entropicRisk (a • H - a • k) P γ =
      a * entropicRisk (H - k) P (a * γ) := by
    rw [← smul_sub, entropicRisk_smul hγ ha]
  have hl : IsLeast ((fun k ↦ entropicRisk (a • H - k) P γ) '' (G : Set (Ω → ℝ)))
      (a * hedgedEntropicRisk P G H (a * γ)) := by
    refine ⟨⟨a • g, G.smul_mem a hg, (hscaled g).trans (congrArg (a * ·) heq)⟩, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    change a * hedgedEntropicRisk P G H (a * γ) ≤ entropicRisk (a • H - k) P γ
    have hmul : a • (a⁻¹ • k) = k := by rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    calc
      _ ≤ a * entropicRisk (H - (a⁻¹ • k)) P (a * γ) :=
        mul_le_mul_of_nonneg_left (hL.2 ⟨a⁻¹ • k, G.smul_mem _ hk, rfl⟩) ha.le
      _ = _ := by rw [← hscaled, hmul]
  exact (isLeast_hedgedEntropicRisk_of_finite hP hq hpos hγ (a • H)).unique hl

/-- The seller's price for selling `a` units is `a` times the unit price with risk aversion
`a * γ`. -/
theorem exponentialSellerPrice_smul
    (hP : ∀ ω, 0 < P {ω}) (hq : q ∈ pricingProbVectorsForGains G)
    (hpos : ∀ ω, 0 < q ω) (hγ : 0 < γ) {a : ℝ} (ha : 0 < a) :
    exponentialSellerPrice P G (a • H) γ = a * exponentialSellerPrice P G H (a * γ) := by
  have h0 := hedgedEntropicRisk_smul (H := 0) hP hq hpos hγ ha
  rw [smul_zero] at h0
  rw [exponentialSellerPrice, hedgedEntropicRisk_smul hP hq hpos hγ ha, h0,
    exponentialSellerPrice, mul_sub]

omit [Fintype Ω] in
private theorem tendsto_entropicRisk_zero_of_finite [Finite Ω] [IsProbabilityMeasure Q] :
    Tendsto (fun γ ↦ entropicRisk H Q γ) (𝓝[>] 0) (𝓝 (∫ ω, H ω ∂Q)) := by
  have hd : integrableExpSet H Q = Set.univ := Set.eq_univ_of_forall fun _ ↦ Integrable.of_finite
  have hi : 0 ∈ interior (integrableExpSet H Q) := by simp [hd]
  have h := (analyticAt_cgf hi).differentiableAt.hasDerivAt
  rw [deriv_cgf_zero hi, probReal_univ, div_one] at h
  have hzero : cgf H Q 0 = 0 := by simp
  have ht := h.tendsto_slope_zero_right
  simp only [zero_add, smul_eq_mul, hzero, sub_zero] at ht
  simpa only [cgf, mgf, entropicRisk] using ht

/-- All positive risk aversions share the no-claim tilt: changing risk aversion scales the
baseline hedge inversely. Relative to that law's expectation the ask is nonnegative, and
its excess is bounded by the unhedged entropic risk premium under the same law. -/
theorem exists_exponentialSellerPrice_between_expectation_entropicRisk
    (hP : ∀ ω, 0 < P {ω}) (hq : q ∈ pricingProbVectorsForGains G) (hpos : ∀ ω, 0 < q ω) :
    ∃ R ∈ finiteEntropyPricingMeasuresForGains P G,
      IsMinOn (fun Q ↦ (klDiv Q P).toReal) (finiteEntropyPricingMeasuresForGains P G) R ∧
      ∀ (H : Ω → ℝ) (γ : ℝ), 0 < γ →
        (∫ ω, H ω ∂R) ≤ exponentialSellerPrice P G H γ ∧
          exponentialSellerPrice P G H γ ≤ entropicRisk H R γ := by
  have := nonempty_of_isProbabilityMeasure P
  obtain ⟨g, hg, hR, hval, _, hdual⟩ :=
    exponentialHedge_duality_of_finite hP hq hpos one_pos (0 : Ω → ℝ)
  let R := P.tilted fun ω ↦ (1 : ℝ) * ((0 : Ω → ℝ) - g) ω
  have hprob : IsProbabilityMeasure R := hR.1
  have hval₀ : -(klDiv R P).toReal = hedgedEntropicRisk P G 0 1 := by
    change (∫ ω, (0 : ℝ) ∂R) - 1⁻¹ * (klDiv R P).toReal = _ at hval
    simpa only [integral_const, smul_zero, inv_one, one_mul, zero_sub] using hval
  refine ⟨R, hR, ?_, fun H γ hγ ↦ ?_⟩
  · intro Q hQ
    have hQprob := hQ.1
    have he := hdual.2 ⟨Q, hQ, rfl⟩
    rw [← hval₀] at he
    exact neg_le_neg_iff.1 (by simpa using he)
  · let b : Ω → ℝ := γ⁻¹ • g
    have hb : b ∈ G := G.smul_mem _ hg
    have he : (fun ω ↦ γ * ((0 : Ω → ℝ) - b) ω) =
        fun ω ↦ (1 : ℝ) * ((0 : Ω → ℝ) - g) ω := by
      funext ω
      simp only [zero_sub, Pi.neg_apply, one_mul, b, Pi.smul_apply, smul_eq_mul, mul_neg,
        ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul]
    have hFair : ∀ k ∈ G, Integrable k (P.tilted fun ω ↦ γ * ((0 : Ω → ℝ) - b) ω) ∧
        (∫ ω, k ω ∂(P.tilted fun ν ↦ γ * ((0 : Ω → ℝ) - b) ν)) = 0 := by
      rw [he]
      exact hR.2.2
    obtain ⟨_, hbase, hbaseMin, _⟩ := exponentialHedge_duality_of_tilt hγ (P := P)
      (G := G) (H := 0) (g := b) ⟨hb, Integrable.of_finite⟩ (integrable_const 0) hFair
    have h0 : -(γ⁻¹ * (klDiv R P).toReal) = hedgedEntropicRisk P G 0 γ := by
      change (∫ ω, (0 : ℝ) ∂(P.tilted fun ν ↦ γ * ((0 : Ω → ℝ) - b) ν)) -
        γ⁻¹ * (klDiv (P.tilted fun ν ↦ γ * ((0 : Ω → ℝ) - b) ν) P).toReal = _ at hbase
      rw [he] at hbase
      change (∫ ω, (0 : ℝ) ∂R) - γ⁻¹ * (klDiv R P).toReal = _ at hbase
      simpa only [integral_const, smul_zero, zero_sub] using hbase
    refine ⟨expectation_le_exponentialSellerPrice_of_zero_tilt hγ hR h0, ?_⟩
    have hr0 : entropicRisk (-b) P γ = hedgedEntropicRisk P G 0 γ := by
      simpa only [zero_sub, hedgedEntropicRisk] using hbaseMin.csInf_eq.symm
    have htilt : (P.tilted fun ω ↦ γ * (-b) ω) = R := by
      rw [← zero_sub b, he]
    have hs : entropicRisk (H - b) P γ = entropicRisk (-b) P γ + entropicRisk H R γ := by
      rw [show H - b = (-b) + H by abel,
        entropicRisk_add_eq_tilted (P := P) (X := -b) (Y := H)
          Integrable.of_finite Integrable.of_finite, htilt]
    have hup := hedgedEntropicRisk_le_entropicRisk (H := H) hP hq hpos hγ hb
    rw [hs, hr0] at hup
    exact sub_le_iff_le_add'.2 hup

/-- As risk aversion decreases to zero, both indifference prices approach the
expectation under the unique minimum-entropy pricing law. -/
theorem exists_tendsto_exponentialIndifferencePrices_zero
    (hP : ∀ ω, 0 < P {ω}) (hq : q ∈ pricingProbVectorsForGains G) (hpos : ∀ ω, 0 < q ω) :
    ∃ R ∈ finiteEntropyPricingMeasuresForGains P G,
      IsMinOn (fun Q ↦ (klDiv Q P).toReal) (finiteEntropyPricingMeasuresForGains P G) R ∧
      ∀ H : Ω → ℝ,
        Tendsto (fun γ ↦ exponentialBuyerPrice P G H γ) (𝓝[>] 0) (𝓝 (∫ ω, H ω ∂R)) ∧
          Tendsto (fun γ ↦ exponentialSellerPrice P G H γ) (𝓝[>] 0) (𝓝 (∫ ω, H ω ∂R)) := by
  obtain ⟨R, hR, hmin, hb⟩ :=
    exists_exponentialSellerPrice_between_expectation_entropicRisk hP hq hpos
  have hprob := hR.1
  have hs (H : Ω → ℝ) :
      Tendsto (fun γ ↦ exponentialSellerPrice P G H γ) (𝓝[>] 0) (𝓝 (∫ ω, H ω ∂R)) := by
    refine tendsto_const_nhds.squeeze' (tendsto_entropicRisk_zero_of_finite (H := H) (Q := R)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with γ hγ using (hb H γ hγ).1
    · filter_upwards [self_mem_nhdsWithin] with γ hγ using (hb H γ hγ).2
  exact ⟨R, hR, hmin, fun H ↦ ⟨by simpa only [exponentialBuyerPrice, integral_neg', neg_neg]
    using (hs (-H)).neg, hs H⟩⟩

/-- At infinite risk aversion the ask approaches the least superhedging capital. For
each pricing law the entropy penalty vanishes, including laws arbitrarily close to the
superhedging supremum. -/
theorem tendsto_exponentialSellerPrice_atTop
    (hP : ∀ ω, 0 < P {ω}) (hq : q ∈ pricingProbVectorsForGains G) (hpos : ∀ ω, 0 < q ω) :
    Tendsto (fun γ ↦ exponentialSellerPrice P G H γ) atTop
      (𝓝 (superhedgingPriceForGains G H)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨_, ⟨p, ⟨hp, hpp⟩, rfl⟩, ha⟩ :=
        (lt_isLUB_iff (superhedgingPriceForGains_isLUB_positive hq hpos H)).1 ha
    obtain ⟨R, hR, hmass⟩ := exists_isProbabilityMeasure_real_singleton hpp hp.2.1
    have hK := klDiv_ne_top_of_finite_fullSupport (Q := R) hP
    have hqReal : (fun ω ↦ R.real {ω}) ∈ pricingProbVectorsForGains G := by
      convert hp using 1
      exact funext hmass
    have hFair := real_singleton_mem_pricingProbVectorsForGains_iff.1 hqReal
    have hR' : R ∈ finiteEntropyPricingMeasuresForGains P G :=
      ⟨hR, hK, fun k hk ↦ ⟨Integrable.of_finite, hFair k hk⟩⟩
    have hi : (∫ ω, H ω ∂R) = ∑ ω, p ω * H ω := by
      simp only [integral_fintype (μ := R) (f := H) Integrable.of_finite, smul_eq_mul, hmass]
    have hlim : Tendsto (fun γ : ℝ ↦ (∫ ω, H ω ∂R) - γ⁻¹ * (klDiv R P).toReal) atTop
        (𝓝 (∫ ω, H ω ∂R)) := by
      simpa only [zero_mul, sub_zero] using
        (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.mul_const (klDiv R P).toReal))
    have ha' : a < ∫ ω, H ω ∂R := hi.symm ▸ ha
    filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.1 hlim).1 a ha'] with γ hγ hlo
    refine hlo.trans_le ?_
    have hup := exponentialDual_le_hedgedEntropicRisk hγ (P := P) (G := G) (H := H)
      ⟨0, G.zero_mem, Integrable.of_finite⟩ hR' Integrable.of_finite
    have hb := hedgedEntropicRisk_le_entropicRisk (H := 0) hP hq hpos hγ G.zero_mem
    have hb₀ : hedgedEntropicRisk P G 0 γ ≤ 0 := by simpa [entropicRisk] using hb
    unfold exponentialSellerPrice
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    exact (exponentialSellerPrice_le_superhedgingPriceForGains hP hq hpos hγ).trans_lt hb

/-- At infinite risk aversion the bid approaches the negative superhedging capital
of the reversed liability. -/
theorem tendsto_exponentialBuyerPrice_atTop
    (hP : ∀ ω, 0 < P {ω}) (hq : q ∈ pricingProbVectorsForGains G) (hpos : ∀ ω, 0 < q ω) :
    Tendsto (fun γ ↦ exponentialBuyerPrice P G H γ) atTop
      (𝓝 (-superhedgingPriceForGains G (-H))) :=
  (tendsto_exponentialSellerPrice_atTop (H := -H) hP hq hpos).neg

end MathFinLib
