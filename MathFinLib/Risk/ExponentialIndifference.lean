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

A tilt of the physical law by a gain minimizes relative entropy over pricing probabilities. Its
expectation lies between the buyer's and seller's prices. The corresponding subhedging
and superhedging capitals give outer bounds. Cash and traded gains pass through the
indifference price at their replication cost.

## Main results

* `exists_pricingMeasure_klDiv_pythagorean`: the Pythagorean identity for relative entropy at
  the minimal-entropy pricing law.
* `existsUnique_minimumEntropyPricingMeasure_of_finite`: existence and uniqueness of the
  minimum-entropy pricing probability.
* `exponentialBuyerPrice_le_price_le_exponentialSellerPrice`: one minimum-entropy law's
  expectation lies inside every claim's bid and ask at every risk aversion.
* `exponentialSellerPrice_le_superhedgingPriceForGains` and
  `neg_superhedgingPriceForGains_neg_le_exponentialBuyerPrice`: hedge-capital bounds.
* `exponentialIndifferencePrices_of_mem_wealthsFromGains`: both sides equal the
  replication capital for an attainable payoff.
* `exists_tendsto_exponentialIndifferencePrices_zero`: both sides tend to the minimal-entropy
  law's expectation as risk aversion tends to zero.
* `exists_isGreatest_exponentialSellerPrice_of_finite`: the seller's price is an attained maximum
  over pricing laws, penalised by the entropy.
* `tendsto_exponentialSellerPrice_atTop`, `tendsto_exponentialBuyerPrice_atTop`: high risk
  aversion gives the superhedging and subhedging capitals.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §3.2 and §4.9.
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

/-- **Pythagorean identity for the minimal-entropy pricing law.** Some tilt `R` of the physical
law by a gain is a pricing law, and the relative entropy of every pricing law `Q` against the
physical law is its entropy against `R` plus the entropy of `R` against the physical law. -/
theorem exists_pricingMeasure_klDiv_pythagorean
    (hP : ∀ ω, 0 < P {ω}) (hq : q ∈ pricingProbVectorsForGains G) (hpos : ∀ ω, 0 < q ω) :
    ∃ g ∈ G, P.tilted (-g) ∈ finiteEntropyPricingMeasuresForGains P G ∧
      ∀ Q ∈ finiteEntropyPricingMeasuresForGains P G,
        (klDiv Q P).toReal =
          (klDiv Q (P.tilted (-g))).toReal + (klDiv (P.tilted (-g)) P).toReal := by
  have := nonempty_of_isProbabilityMeasure P
  obtain ⟨g, hg, hR, _⟩ := exponentialHedge_duality_of_finite hP hq hpos one_pos (0 : Ω → ℝ)
  have he : (fun ω ↦ 1 * ((0 : Ω → ℝ) - g) ω) = -g := by
    funext ω
    rw [one_mul, zero_sub]
  rw [he] at hR
  refine ⟨g, hg, hR, fun Q hQ ↦ ?_⟩
  have hgap (Q : Measure Ω) (hQ : Q ∈ finiteEntropyPricingMeasuresForGains P G) :
      entropicRisk (-g) P 1 + (klDiv Q P).toReal = (klDiv Q (P.tilted (-g))).toReal := by
    have := hQ.1
    have h := (entropicRisk_sub_dual_eq_klDiv_tilted one_pos (P := P) (X := -g)
      Integrable.of_finite hQ.2.1 Integrable.of_finite).2
    simpa only [integral_neg', (hQ.2.2 g hg).2, neg_zero, inv_one, one_mul,
      zero_sub, sub_neg_eq_add] using h
  have := hR.1
  have h0 := hgap _ hR
  rw [klDiv_self, ENNReal.toReal_zero] at h0
  linarith [hgap Q hQ]

/-- The Kullback–Leibler divergence from the physical law has a unique minimizer over the
finite-entropy pricing laws. -/
theorem existsUnique_minimumEntropyPricingMeasure_of_finite
    (hP : ∀ ω, 0 < P {ω}) (hq : q ∈ pricingProbVectorsForGains G)
    (hpos : ∀ ω, 0 < q ω) :
    ∃! R, R ∈ finiteEntropyPricingMeasuresForGains P G ∧
      IsMinOn (fun Q ↦ (klDiv Q P).toReal) (finiteEntropyPricingMeasuresForGains P G) R := by
  obtain ⟨g, _, hR, hpyth⟩ := exists_pricingMeasure_klDiv_pythagorean hP hq hpos
  have hmin : IsMinOn (fun Q ↦ (klDiv Q P).toReal) (finiteEntropyPricingMeasuresForGains P G)
      (P.tilted (-g)) := fun Q hQ ↦
    (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans_eq (hpyth Q hQ).symm
  refine ⟨_, ⟨hR, hmin⟩, fun Q ⟨hQ, hQmin⟩ ↦ ?_⟩
  have := hQ.1
  have := hR.1
  have hfin : klDiv Q (P.tilted (-g)) ≠ ⊤ :=
    klDiv_ne_top ((klDiv_ne_top_iff.1 hQ.2.1).1.trans
      (absolutelyContinuous_tilted Integrable.of_finite)) Integrable.of_finite
  have hz : (klDiv Q (P.tilted (-g))).toReal = 0 := by
    have h : (klDiv Q P).toReal ≤ (klDiv (P.tilted (-g)) P).toReal := hQmin hR
    exact le_antisymm (by linarith [hpyth Q hQ]) ENNReal.toReal_nonneg
  exact klDiv_eq_zero_iff.1 (((ENNReal.toReal_eq_zero_iff _).1 hz).resolve_right hfin)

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
  obtain ⟨g, hg, hR, hpyth⟩ := exists_pricingMeasure_klDiv_pythagorean hP hq hpos
  refine ⟨_, hR, fun Q hQ ↦
    (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans_eq (hpyth Q hQ).symm, fun H γ hγ ↦ ?_⟩
  have := hR.1
  let b : Ω → ℝ := γ⁻¹ • g
  have hb : b ∈ G := G.smul_mem _ hg
  have he : (fun ω ↦ γ * ((0 : Ω → ℝ) - b) ω) = -g := by
    funext ω
    simp only [b, zero_sub, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_neg,
      mul_inv_cancel_left₀ hγ.ne']
  obtain ⟨_, hbase, hbaseMin, _⟩ := exponentialHedge_duality_of_tilt hγ (P := P)
    (G := G) (H := 0) (g := b) ⟨hb, Integrable.of_finite⟩ (integrable_const 0)
    (by rw [he]; exact hR.2.2)
  rw [he] at hbase
  have h0 : -(γ⁻¹ * (klDiv (P.tilted (-g)) P).toReal) = hedgedEntropicRisk P G 0 γ := by
    simpa only [Pi.zero_apply, integral_zero, zero_sub] using hbase
  constructor
  · have hlo := exponentialDual_le_hedgedEntropicRisk hγ (H := H)
      ⟨0, G.zero_mem, Integrable.of_finite⟩ hR Integrable.of_finite
    rw [exponentialSellerPrice, ← h0]
    linarith
  · have hr0 : entropicRisk (-b) P γ = hedgedEntropicRisk P G 0 γ := by
      simpa only [zero_sub, hedgedEntropicRisk] using hbaseMin.csInf_eq.symm
    have htilt : (P.tilted fun ω ↦ γ * (-b) ω) = P.tilted (-g) := by rw [← zero_sub b, he]
    have hs : entropicRisk (H - b) P γ =
        entropicRisk (-b) P γ + entropicRisk H (P.tilted (-g)) γ := by
      rw [show H - b = (-b) + H by abel,
        entropicRisk_add_eq_tilted (P := P) (X := -b) (Y := H)
          Integrable.of_finite Integrable.of_finite, htilt]
    have hup := hedgedEntropicRisk_le_entropicRisk (H := H) hP hq hpos hγ hb
    rw [hs, hr0] at hup
    exact sub_le_iff_le_add'.2 hup

/-- One minimum-entropy pricing law values every claim between its bid and ask at every
positive risk aversion. -/
theorem exponentialBuyerPrice_le_price_le_exponentialSellerPrice
    (hP : ∀ ω, 0 < P {ω}) (hq : q ∈ pricingProbVectorsForGains G) (hpos : ∀ ω, 0 < q ω) :
    ∃ R ∈ finiteEntropyPricingMeasuresForGains P G,
      IsMinOn (fun Q ↦ (klDiv Q P).toReal) (finiteEntropyPricingMeasuresForGains P G) R ∧
      ∀ (H : Ω → ℝ) (γ : ℝ), 0 < γ →
        exponentialBuyerPrice P G H γ ≤ (∫ ω, H ω ∂R) ∧
          (∫ ω, H ω ∂R) ≤ exponentialSellerPrice P G H γ := by
  obtain ⟨R, hR, hmin, hb⟩ :=
    exists_exponentialSellerPrice_between_expectation_entropicRisk hP hq hpos
  refine ⟨R, hR, hmin, fun H γ hγ ↦ ⟨?_, (hb H γ hγ).1⟩⟩
  have he := (hb (-H) γ hγ).1
  rw [integral_neg'] at he
  simpa only [exponentialBuyerPrice, neg_neg] using neg_le_neg he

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
    refine tendsto_const_nhds.squeeze' (tendsto_entropicRisk_zero_of_finite (Q := R) H) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with γ hγ using (hb H γ hγ).1
    · filter_upwards [self_mem_nhdsWithin] with γ hγ using (hb H γ hγ).2
  exact ⟨R, hR, hmin, fun H ↦ ⟨by simpa only [exponentialBuyerPrice, integral_neg', neg_neg]
    using (hs (-H)).neg, hs H⟩⟩

/-- **The seller's price is an attained maximum over pricing laws.** One pricing law `R` of least
entropy serves every claim and risk aversion: the price is the greatest value of
`E_Q[H] - (H(Q|P) - H(R|P)) / γ` over the pricing laws `Q` of finite entropy. -/
theorem exists_isGreatest_exponentialSellerPrice_of_finite
    (hP : ∀ ω, 0 < P {ω}) (hq : q ∈ pricingProbVectorsForGains G) (hpos : ∀ ω, 0 < q ω) :
    ∃ R ∈ finiteEntropyPricingMeasuresForGains P G,
      (∀ Q ∈ finiteEntropyPricingMeasuresForGains P G,
        (klDiv R P).toReal ≤ (klDiv Q P).toReal) ∧
      ∀ (H : Ω → ℝ) (γ : ℝ), 0 < γ → IsGreatest ((fun Q : Measure Ω ↦
          ∫ ω, H ω ∂Q - γ⁻¹ * ((klDiv Q P).toReal - (klDiv R P).toReal)) ''
        finiteEntropyPricingMeasuresForGains P G) (exponentialSellerPrice P G H γ) := by
  have := nonempty_of_isProbabilityMeasure P
  obtain ⟨g, _, hR, hpyth⟩ := exists_pricingMeasure_klDiv_pythagorean hP hq hpos
  have hmin : ∀ Q ∈ finiteEntropyPricingMeasuresForGains P G,
      (klDiv (P.tilted (-g)) P).toReal ≤ (klDiv Q P).toReal := fun Q hQ ↦
    (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans_eq (hpyth Q hQ).symm
  refine ⟨_, hR, hmin, fun H γ hγ ↦ ?_⟩
  have h0 : hedgedEntropicRisk P G 0 γ = -(γ⁻¹ * (klDiv (P.tilted (-g)) P).toReal) := by
    obtain ⟨_, _, _, _, _, hd⟩ := exponentialHedge_duality_of_finite hP hq hpos hγ (0 : Ω → ℝ)
    obtain ⟨Q, hQ, h1⟩ := hd.1
    have h2 := hd.2 ⟨_, hR, rfl⟩
    simp only [Pi.zero_apply, integral_zero, zero_sub] at h1 h2
    refine le_antisymm ?_ h2
    rw [← h1]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (hmin Q hQ) (inv_nonneg.2 hγ.le))
  obtain ⟨_, _, _, _, _, hH⟩ := exponentialHedge_duality_of_finite hP hq hpos hγ H
  have e (Q : Measure Ω) :
      ∫ ω, H ω ∂Q - γ⁻¹ * ((klDiv Q P).toReal - (klDiv (P.tilted (-g)) P).toReal)
        = ∫ ω, H ω ∂Q - γ⁻¹ * (klDiv Q P).toReal
          + γ⁻¹ * (klDiv (P.tilted (-g)) P).toReal := by ring
  simp only [e]
  rw [exponentialSellerPrice, h0, sub_neg_eq_add]
  constructor
  · obtain ⟨Q, hQ, h1⟩ := hH.1
    exact ⟨Q, hQ, by simp only [h1]⟩
  · rintro _ ⟨Q, hQ, rfl⟩
    exact add_le_add (hH.2 ⟨Q, hQ, rfl⟩) le_rfl

/-- At infinite risk aversion the ask approaches the least superhedging capital. For
each pricing law the entropy penalty vanishes, including laws arbitrarily close to the
superhedging supremum. -/
theorem tendsto_exponentialSellerPrice_atTop
    (hP : ∀ ω, 0 < P {ω}) (hq : q ∈ pricingProbVectorsForGains G) (hpos : ∀ ω, 0 < q ω) :
    Tendsto (fun γ ↦ exponentialSellerPrice P G H γ) atTop
      (𝓝 (superhedgingPriceForGains G H)) := by
  obtain ⟨R₀, _, hmin, h⟩ := exists_isGreatest_exponentialSellerPrice_of_finite hP hq hpos
  refine tendsto_atTop_of_isGreatest_sub_inv_mul (fun γ hγ ↦ h H γ hγ)
    (fun Q hQ ↦ sub_nonneg.2 (hmin Q hQ)) ⟨?_, fun b hb ↦ ?_⟩
  -- no pricing law has a mean above the superhedging capital
  · rintro _ ⟨Q, hQ, rfl⟩
    have hlim : Tendsto (fun γ : ℝ ↦
        (∫ ω, H ω ∂Q) - γ⁻¹ * ((klDiv Q P).toReal - (klDiv R₀ P).toReal)) atTop
        (𝓝 (∫ ω, H ω ∂Q)) := by
      simpa using (tendsto_inv_atTop_zero.mul_const _).const_sub (∫ ω, H ω ∂Q)
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    exact ((h H γ hγ).2 ⟨Q, hQ, rfl⟩).trans
      (exponentialSellerPrice_le_superhedgingPriceForGains hP hq hpos hγ)
  -- and positive pricing laws come arbitrarily close to it
  · refine le_of_forall_lt fun a ha ↦ ?_
    obtain ⟨_, ⟨p, ⟨hp, hpp⟩, rfl⟩, ha⟩ :=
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
    exact (hi.symm ▸ ha : a < ∫ ω, H ω ∂R).trans_le (hb ⟨R, hR', rfl⟩)

/-- At infinite risk aversion the bid approaches the negative superhedging capital
of the reversed liability. -/
theorem tendsto_exponentialBuyerPrice_atTop
    (hP : ∀ ω, 0 < P {ω}) (hq : q ∈ pricingProbVectorsForGains G) (hpos : ∀ ω, 0 < q ω) :
    Tendsto (fun γ ↦ exponentialBuyerPrice P G H γ) atTop
      (𝓝 (-superhedgingPriceForGains G (-H))) :=
  (tendsto_exponentialSellerPrice_atTop (H := -H) hP hq hpos).neg

end MathFinLib
