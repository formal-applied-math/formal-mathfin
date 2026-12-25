/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.JumpSuperhedging
public import MathFinLib.Pricing.FTAP.Continuous.MinimalEntropyMeasure
public import MathFinLib.Risk.ExponentialHedging

/-!
# Exponential hedging and relative entropy

An agent who has to pay the claim `H` at the time `T` trades up to then and measures the loss by
`E[exp (γ (H - k))]`, where `k` is the gain from trade and `γ > 0` the risk aversion. The module
proves that the least loss is

`inf_k E[exp (γ (H - k))] = exp (sup_Q (γ E_Q[H] - H(Q|P)))`

where `Q` runs through the local martingale laws of finite relative entropy `H(Q|P)`, and `k`
through the gains which are martingales on `[0, T]` under all these laws. Both sides are attained,
and the optimal law has a density proportional to `exp (γ (H - g))`, where `g` is an optimal gain.

**Hypotheses.** There are finitely many prices, which are integrators for `P` and a complete
filtration and have locally bounded increments. The paths may jump. Some local martingale law on
`[0, T]` is equivalent to `P` and has finite entropy. For some `β > γ` and `δ > 0` the variables
`exp (β H)` and `exp (-δ H)` are integrable. Bounded measurable claims satisfy this for every `γ`.

**The proof.** The probability with density proportional to `exp (γ H)` has the same local
martingale laws of finite entropy and the same gains as `P`. The law of least entropy relative to it
has a density proportional to `exp (γ (H - g))` relative to `P` for some gain `g`
(`isMinEntropy_finiteEntropyMartingaleLaws_iff`). This law and this gain satisfy the conditions
under which the duality of `MathFinLib.Risk.ExponentialHedging` holds.

**Other strategies.** The infimum is the same over the bounded gains and over the admissible gains,
which have a lower bound on `[0, T]`. In these classes it need not be attained.

**The indifference price.** With `Q₀` the local martingale law of least entropy, the seller's
exponential indifference price of the claim is the greatest value of
`E_Q[H] - (H(Q|P) - H(Q₀|P)) / γ`, and the difference of the entropies is `H(Q|Q₀)`. The price is at
least `E_{Q₀}[H]` and grows with `γ`. If the claim has exponential moments of both signs under `P`
and under `Q₀`, the price tends to `E_{Q₀}[H]` as `γ → 0`. If it has all exponential moments under
`P`, and its means under the local martingale laws of finite entropy have an upper bound, the price
tends to their supremum as `γ → ∞`. For bounded claims and continuous prices this supremum is the
superhedging price, the least capital from which an admissible strategy covers the claim. The reason
is a stop order. For large `γ` some bounded gain covers the claim up to a small shortfall in the
mean of one law of finite entropy. Continuous trading can be stopped when the loss reaches a fixed
level, and then the shortfalls are bounded and tend to zero in the mean of every equivalent law. A
gain which jumps can pass the level. For prices with jumps and a trivial initial σ-algebra the two
suprema agree by a theorem of Kabanov and Stricker on the density of the laws of finite entropy,
which is not proved here.

## Main definitions

* `Market.finiteEntropyPricingLaws`: the local pricing laws of a market with finite entropy.
* `Market.entropyMartingaleGains`: the gains which are martingales under all these laws.

## Main results

* `exists_isLeast_isGreatest_exponentialHedge`: the duality, with both optimizers.
* `lintegral_exp_le_lintegral_exp`, `sub_klDiv_le_log_integral_exp`: a gain and a law related by the
  exponential density are optimal, and they are the only optimizers.
* `isGLB_lintegral_exp_boundedGains_admissibleGains`: bounded and admissible gains.
* `isGreatest_exponentialSellerPrice`, `isGreatest_exponentialSellerPrice_klDiv`: the dual formula
  for the indifference price.
* `integral_le_exponentialSellerPrice_le_entropicRisk`, `exponentialSellerPrice_le_of_le`: bounds
  and monotonicity.
* `tendsto_exponentialSellerPrice_zero`, `tendsto_exponentialSellerPrice_atTop_of_isLUB`: small and
  large risk aversion.
* `exists_isLeast_superhedge_tendsto_exponentialSellerPrice_atTop`: for continuous prices the limit
  for large risk aversion is the superhedging price.
* `Market.exists_isLeast_isGreatest_exponentialHedge`,
  `Market.exists_isLeast_isGreatest_exponentialHedge_of_continuousOn`: the duality for a market, and
  for bounded claims in a market with continuous prices.

## References

* [F. Delbaen, P. Grandits, T. Rheinländer, D. Samperi, M. Schweizer and C. Stricker, *Exponential
  hedging and entropic penalties*][DelbaenGranditsRheinlanderSamperiSchweizerStricker2002]
* [Y. Kabanov and C. Stricker, *On the optimal portfolio for the exponential utility maximization:
  remarks to the six-author paper*][KabanovStricker2002]
* [Y. Kabanov and C. Stricker, *On equivalent martingale measures with bounded
  densities*][KabanovStricker2001], Corollaries 1.3 and 1.4, for the density with jumps
* [M. Musiela and T. Zariphopoulou, *A valuation algorithm for indifference prices in incomplete
  markets*][MusielaZariphopoulou2004], Propositions 2 and 7, for one period with a listed and an
  unlisted asset (the example `UnlistedClaim`)

## Tags

exponential utility, exponential hedging, relative entropy, minimal entropy martingale measure,
indifference price, duality, incomplete market, JEL D81, JEL G13, MSC 60G44, MSC 60H05, MSC 91B16,
MSC 91G20, MSC 94A17
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Topology
open scoped NNReal ENNReal

namespace MathFinLib

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P Q Q₀ : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {S : ι → ℝ≥0 → Ω → ℝ} {H g : Ω → ℝ} {T : ℝ≥0} {γ β δ : ℝ}

/-! ### Tilting by the claim -/

section Claim

variable [IsProbabilityMeasure P] (hγ : 0 < γ) (hβ : γ < β) (hδ : 0 < δ)
  (hHβ : Integrable (fun ω ↦ Real.exp (β * H ω)) P)
  (hHδ : Integrable (fun ω ↦ Real.exp (-δ * H ω)) P)

include hγ hβ hδ hHβ hHδ

omit [Fintype ι] in
/-- The claim is integrable under every local martingale law of finite entropy. -/
theorem integrable_of_mem_finiteEntropyMartingaleLaws
    (hQ : Q ∈ finiteEntropyMartingaleLaws 𝓕 P S T) : Integrable H Q :=
  have := hQ.1
  integrable_of_klDiv_ne_top_of_exp_mul hQ.2.1 (hγ.trans hβ) hδ hHβ hHδ

omit [Fintype ι] in
/-- Tilting the reference law by the claim does not change the local martingale laws of finite
entropy. -/
theorem finiteEntropyMartingaleLaws_tilted :
    finiteEntropyMartingaleLaws 𝓕 (P.tilted fun ω ↦ γ * H ω) S T
      = finiteEntropyMartingaleLaws 𝓕 P S T := by
  have he := integrable_exp_mul_of_le_of_le hHδ hHβ (by linarith : -δ ≤ γ) hβ.le
  have hprob := isProbabilityMeasure_tilted he
  ext Q
  refine and_congr_right fun hQ ↦ and_congr_left fun _ ↦ not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  all_goals by_contra hne
  · refine klDiv_tilted_right_ne_top hne ?_ he h
    exact (integrable_of_klDiv_ne_top_of_exp_mul hne (hγ.trans hβ) hδ hHβ hHδ).const_mul γ
  · have h1 (t : ℝ) (ht : Integrable (fun ω ↦ Real.exp ((γ + t) * H ω)) P) :
        Integrable (fun ω ↦ Real.exp (t * H ω)) (P.tilted fun ω ↦ γ * H ω) := by
      refine (integrable_tilted_iff he _).2 (ht.congr (.of_forall fun ω ↦ ?_))
      simp only [smul_eq_mul, ← Real.exp_add]
      ring_nf
    have hH := integrable_of_klDiv_ne_top_of_exp_mul hne (sub_pos.2 hβ) (add_pos hγ hδ)
      (h1 _ (by simpa only [add_sub_cancel] using hHβ))
      (h1 _ (by simpa only [neg_add, add_neg_cancel_left] using hHδ))
    have h2 := klDiv_tilted_right_ne_top hne (hH.const_mul (-γ)) (h1 (-γ) (by simp))
    rw [show (fun ω ↦ -γ * H ω) = -fun ω ↦ γ * H ω from funext fun ω ↦ neg_mul _ _,
      tilted_neg_same he] at h2
    exact h2 h

/-- Tilting the reference law by the claim does not change the martingale gains. -/
theorem entropyMartingaleGains_tilted [𝓕.IsComplete P] :
    entropyMartingaleGains 𝓕 (P.tilted fun ω ↦ γ * H ω) S T = entropyMartingaleGains 𝓕 P S T := by
  have he := integrable_exp_mul_of_le_of_le hHδ hHβ (by linarith : -δ ≤ γ) hβ.le
  have hprob := isProbabilityMeasure_tilted he
  ext g
  simp only [entropyMartingaleGains, finiteEntropyMartingaleLaws_tilted hγ hβ hδ hHβ hHδ,
    isVectorIntegral_iff_of_absolutelyContinuous (tilted_absolutelyContinuous P _)
      (absolutelyContinuous_tilted he)]

variable [𝓕.IsComplete P] (hS : ∀ i, IsIntegrator 𝓕 P (S i))
  (hb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω))
  (hne : ∃ Q ∈ localMartingaleLaws 𝓕 P (fun i t ω ↦ S i (min t T) ω - S i 0 ω), klDiv Q P ≠ ∞)

include hS hb hne

omit [Fintype ι] in
/-- The hypotheses on the prices pass to the reference law tilted by the claim. -/
private lemma tilted_market :
    𝓕.IsComplete (P.tilted fun ω ↦ γ * H ω) ∧
      (∀ i, IsIntegrator 𝓕 (P.tilted fun ω ↦ γ * H ω) (S i)) ∧
      (∀ i, IsLocallyBounded 𝓕 (P.tilted fun ω ↦ γ * H ω)
        (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω)) ∧
      ∃ Q ∈ localMartingaleLaws 𝓕 (P.tilted fun ω ↦ γ * H ω)
        (fun i t ω ↦ S i (min t T) ω - S i 0 ω), klDiv Q (P.tilted fun ω ↦ γ * H ω) ≠ ∞ := by
  have he := integrable_exp_mul_of_le_of_le hHδ hHβ (by linarith : -δ ≤ γ) hβ.le
  have hprob := isProbabilityMeasure_tilted he
  have hac := tilted_absolutelyContinuous P fun ω ↦ γ * H ω
  have hac' := absolutelyContinuous_tilted he
  refine ⟨.of_absolutelyContinuous hac',
    fun i ↦ (hS i).of_absolutelyContinuous hac, fun i ↦ (hb i).of_absolutelyContinuous hac, ?_⟩
  obtain ⟨Q, hQ, hfin⟩ := hne
  have h1 : Q ∈ finiteEntropyMartingaleLaws 𝓕 P S T :=
    mem_finiteEntropyMartingaleLaws_of_mem hQ hfin
  rw [← finiteEntropyMartingaleLaws_tilted hγ hβ hδ hHβ hHδ] at h1
  exact ⟨Q, ⟨⟨hQ.1.isProb, hQ.1.ac.trans hac', hac.trans hQ.1.ac'⟩, hQ.2⟩, h1.2.1⟩

/-- **The tilt by an optimal residual loss is a local martingale law.** Let finitely many prices be
integrators for the probability `P` and a complete filtration, with locally bounded increments, and
suppose that some local martingale law on `[0, T]` is equivalent to `P` and has finite entropy. Let
`0 < γ < β` and `0 < δ`, and let `exp (β H)` and `exp (-δ H)` be integrable. Then there is a
martingale gain `g` for which the density proportional to `exp (γ (H - g))` belongs to a local
martingale law of finite entropy. The claim `H` need not be known at the time `T`. -/
theorem exists_tilted_mem_finiteEntropyMartingaleLaws :
    ∃ g ∈ entropyMartingaleGains 𝓕 P S T,
      Integrable (fun ω ↦ Real.exp (γ * (H ω - g ω))) P ∧
        P.tilted (fun ω ↦ γ * (H ω - g ω)) ∈ finiteEntropyMartingaleLaws 𝓕 P S T := by
  have he := integrable_exp_mul_of_le_of_le hHδ hHβ (by linarith : -δ ≤ γ) hβ.le
  have hprob := isProbabilityMeasure_tilted he
  obtain ⟨hcomp, hS', hb', hne'⟩ := tilted_market hγ hβ hδ hHβ hHδ hS hb hne
  obtain ⟨Q, hQ, -⟩ := existsUnique_isMinEntropy_finiteEntropyMartingaleLaws hS' hb' hne'
  obtain ⟨hmem, k, hk, rfl⟩ := (isMinEntropy_finiteEntropyMartingaleLaws_iff hS' hb' hne').1 hQ
  rw [entropyMartingaleGains_tilted hγ hβ hδ hHβ hHδ] at hk
  rw [finiteEntropyMartingaleLaws_tilted hγ hβ hδ hHβ hHδ, tilted_tilted he] at hmem
  have e : (fun ω ↦ γ * (H ω - (-γ⁻¹ • k) ω)) = (fun ω ↦ γ * H ω) + k := by
    funext ω
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp
    ring
  refine ⟨-γ⁻¹ • k, (entropyMartingaleGainsSubmodule hS T).smul_mem _ hk, ?_, e ▸ hmem⟩
  have := hmem.1
  exact integrable_exp_of_tilted_ne_zero (e ▸ IsProbabilityMeasure.ne_zero (P.tilted _))

end Claim

/-! ### The duality -/

section Dual

variable [IsProbabilityMeasure P] [𝓕.IsComplete P]

/-- **The laws which price the martingale gains are the local martingale laws.** Let the prices be
integrators for the probability `P` and a complete filtration, with locally bounded increments, and
let some local martingale law be equivalent to `P`. A probability of finite entropy integrates all
martingale gains to zero if and only if it is a local martingale law. -/
theorem finiteEntropyPricingMeasuresForGains_entropyMartingaleGainsSubmodule
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω))
    (hQ₀ : Q₀ ∈ localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω) :
    finiteEntropyPricingMeasuresForGains P (entropyMartingaleGainsSubmodule hS T)
      = finiteEntropyMartingaleLaws 𝓕 P S T := by
  ext Q
  refine ⟨fun ⟨hQ, hfin, h⟩ ↦ (mem_finiteEntropyMartingaleLaws_iff hS hb hQ₀).2 ⟨⟨hQ, fun g hg ↦
    h g (boundedGains_subset_entropyMartingaleGains hb hQ₀ hg)⟩, hfin⟩, fun hQ ↦
    ⟨hQ.1, hQ.2.1, fun g hg ↦ integrable_and_integral_eq_zero_of_mem_entropyMartingaleGains hg hQ⟩⟩

omit [𝓕.IsComplete P] in
/-- **Weak duality.** Let `Q` be a probability of finite entropy, and let the claim `H` and the gain
`k` be almost everywhere strongly measurable under `P` and integrable under `Q`, the gain with a
mean of at most zero. Then
`exp (γ E_Q[H] - H(Q|P)) ≤ E[exp (γ (H - k))]`, also if the right side is infinite. -/
theorem ofReal_exp_le_lintegral_exp {k : Ω → ℝ} [IsProbabilityMeasure Q] (hγ : 0 ≤ γ)
    (hfin : klDiv Q P ≠ ∞) (hHm : AEStronglyMeasurable H P) (hkm : AEStronglyMeasurable k P)
    (hH : Integrable H Q) (hk : Integrable k Q) (hk0 : ∫ ω, k ω ∂Q ≤ 0) :
    ENNReal.ofReal (Real.exp (γ * ∫ ω, H ω ∂Q - (klDiv Q P).toReal))
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (H ω - k ω))) ∂P := by
  rcases eq_or_ne (∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (H ω - k ω))) ∂P) ∞ with h | h
  · exact h ▸ le_top
  have hi : Integrable (fun ω ↦ Real.exp (γ * (H ω - k ω))) P :=
    ⟨Real.continuous_exp.comp_aestronglyMeasurable ((hHm.sub hkm).const_mul γ),
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)).2 h.lt_top⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ((Real.le_log_iff_exp_le (integral_exp_pos hi)).1 ?_)
  have h1 := integral_le_toReal_klDiv_add_log (Φ := fun ω ↦ γ * (H ω - k ω)) hfin
    ((hH.sub hk).const_mul γ) hi
  rw [integral_const_mul, integral_sub hH hk] at h1
  nlinarith [mul_nonneg hγ (neg_nonneg.2 hk0)]

omit [IsProbabilityMeasure P] [𝓕.IsComplete P] in
theorem stronglyMeasurable_of_mem_entropyMartingaleGains
    (hg : g ∈ entropyMartingaleGains 𝓕 P S T) : StronglyMeasurable[𝓕 T] g := by
  obtain ⟨_, Y, hY, -, rfl⟩ := hg
  exact hY.adapted T

section Verification

variable (hγ : 0 < γ) (hHm : AEStronglyMeasurable H P)
  (hH : ∀ Q ∈ finiteEntropyMartingaleLaws 𝓕 P S T, Integrable H Q)
  (hg : g ∈ entropyMartingaleGains 𝓕 P S T)
  (hexp : Integrable (fun ω ↦ Real.exp (γ * (H ω - g ω))) P)
  (hR : P.tilted (fun ω ↦ γ * (H ω - g ω)) ∈ finiteEntropyMartingaleLaws 𝓕 P S T)

include hH hg hexp

/-- **An upper bound for the dual value, with its equality case.** Let `g` be a martingale gain with
`exp (γ (H - g))` integrable, and let `H` be integrable under every local martingale law of finite
entropy. For each such law `Q` the value `γ E_Q[H] - H(Q|P)` is at most `log E[exp (γ (H - g))]`,
with equality if and only if the density of `Q` is proportional to `exp (γ (H - g))`. So if the law
with this density is itself a local martingale law of finite entropy, it alone attains the greatest
value. -/
theorem sub_klDiv_le_log_integral_exp (hQ : Q ∈ finiteEntropyMartingaleLaws 𝓕 P S T) :
    γ * ∫ ω, H ω ∂Q - (klDiv Q P).toReal ≤ Real.log (∫ ω, Real.exp (γ * (H ω - g ω)) ∂P) ∧
      (γ * ∫ ω, H ω ∂Q - (klDiv Q P).toReal = Real.log (∫ ω, Real.exp (γ * (H ω - g ω)) ∂P) ↔
        Q = P.tilted fun ω ↦ γ * (H ω - g ω)) := by
  have := hQ.1
  obtain ⟨hgi, hg0⟩ := integrable_and_integral_eq_zero_of_mem_entropyMartingaleGains hg hQ
  have hi : Integrable (fun ω ↦ γ * (H ω - g ω)) Q := ((hH Q hQ).sub hgi).const_mul γ
  have e : ∫ ω, γ * (H ω - g ω) ∂Q = γ * ∫ ω, H ω ∂Q := by
    rw [integral_const_mul, integral_sub (hH Q hQ) hgi, hg0, sub_zero]
  have h1 := integral_le_toReal_klDiv_add_log hQ.2.1 hi hexp
  rw [← integral_eq_toReal_klDiv_add_log_iff hQ.2.1 hi hexp, e, sub_eq_iff_eq_add']
  rw [e] at h1
  exact ⟨by linarith, .rfl⟩

include hγ hHm hR

/-- **Verification of an optimal hedge.** If the density proportional to `exp (γ (H - g))` belongs
to a local martingale law of finite entropy, for a martingale gain `g`, then no martingale gain `k`
has a smaller `E[exp (γ (H - k))]`, and `g` alone attains the minimum, up to null sets. The claim
`H` has to be integrable under all local martingale laws of finite entropy. -/
theorem lintegral_exp_le_lintegral_exp {k : Ω → ℝ} (hk : k ∈ entropyMartingaleGains 𝓕 P S T) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (H ω - g ω))) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (H ω - k ω))) ∂P ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (H ω - g ω))) ∂P
        = ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (H ω - k ω))) ∂P ↔ k =ᵐ[P] g) := by
  set R := P.tilted fun ω ↦ γ * (H ω - g ω) with hRdef
  have := hR.1
  have hv := (sub_klDiv_le_log_integral_exp hH hg hexp hR).2.2 rfl
  have hmeas {k : Ω → ℝ} (hk : k ∈ entropyMartingaleGains 𝓕 P S T) : AEStronglyMeasurable k P :=
    ((stronglyMeasurable_of_mem_entropyMartingaleGains hk).mono (𝓕.le T)).aestronglyMeasurable
  obtain ⟨hki, hk0⟩ := integrable_and_integral_eq_zero_of_mem_entropyMartingaleGains hk hR
  have hpos := integral_exp_pos hexp
  have e : ENNReal.ofReal (Real.exp (γ * ∫ ω, H ω ∂R - (klDiv R P).toReal))
      = ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (H ω - g ω))) ∂P := by
    rw [hv, Real.exp_log hpos,
      ofReal_integral_eq_lintegral_ofReal hexp (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  refine ⟨e ▸ ofReal_exp_le_lintegral_exp hγ.le hR.2.1 hHm (hmeas hk) (hH R hR) hki hk0.le,
    fun h ↦ ?_, fun h ↦ lintegral_congr_ae (h.mono fun ω hω ↦ by simp only [hω])⟩
  -- equality forces both gains to give the density of `R`
  have hik : Integrable (fun ω ↦ Real.exp (γ * (H ω - k ω))) P := by
    refine ⟨Real.continuous_exp.comp_aestronglyMeasurable ((hHm.sub (hmeas hk)).const_mul γ),
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)).2 ?_⟩
    rw [← h, ← e]
    exact ENNReal.ofReal_lt_top
  have hZ : ∫ ω, Real.exp (γ * (H ω - g ω)) ∂P = ∫ ω, Real.exp (γ * (H ω - k ω)) ∂P := by
    rw [← ofReal_integral_eq_lintegral_ofReal hexp (.of_forall fun _ ↦ (Real.exp_pos _).le),
      ← ofReal_integral_eq_lintegral_ofReal hik (.of_forall fun _ ↦ (Real.exp_pos _).le)] at h
    exact (ENNReal.ofReal_eq_ofReal_iff hpos.le (integral_exp_pos hik).le).1 h
  have h1 := (sub_klDiv_le_log_integral_exp hH hk hik hR).2.1 (hZ ▸ hv)
  have h2 := rnDeriv_tilted_left_self (μ := P) (f := fun ω ↦ γ * (H ω - g ω))
    ((hHm.sub (hmeas hg)).const_mul γ).aemeasurable
  have h3 := rnDeriv_tilted_left_self (μ := P) (f := fun ω ↦ γ * (H ω - k ω))
    ((hHm.sub (hmeas hk)).const_mul γ).aemeasurable
  rw [← h1] at h3
  filter_upwards [h2, h3] with ω h2 h3
  rw [h2, ← hZ, ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity),
    div_left_inj₀ hpos.ne', Real.exp_eq_exp, mul_right_inj' hγ.ne'] at h3
  linarith

end Verification

end Dual

section Existence

variable [IsProbabilityMeasure P] [𝓕.IsComplete P] (hγ : 0 < γ) (hβ : γ < β) (hδ : 0 < δ)
  (hHβ : Integrable (fun ω ↦ Real.exp (β * H ω)) P)
  (hHδ : Integrable (fun ω ↦ Real.exp (-δ * H ω)) P)
  (hS : ∀ i, IsIntegrator 𝓕 P (S i))
  (hb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω))
  (hne : ∃ Q ∈ localMartingaleLaws 𝓕 P (fun i t ω ↦ S i (min t T) ω - S i 0 ω), klDiv Q P ≠ ∞)

include hγ hβ hδ hHβ hHδ hS hb hne

/-- **The duality between exponential hedging and relative entropy.** Let finitely many prices be
integrators for the probability `P` and a complete filtration, with locally bounded increments, and
suppose that some local martingale law on `[0, T]` is equivalent to `P` and has finite entropy. Let
`0 < γ < β` and `0 < δ`, and let `exp (β H)` and `exp (-δ H)` be integrable for the claim `H`.

There are a martingale gain `g` and a number `v` such that `E[exp (γ (H - k))]`, over all martingale
gains `k`, has the least value `exp v`, attained by `g`, and `γ E_Q[H] - H(Q|P)`, over all local
martingale laws `Q` of finite entropy, has the greatest value `v`, attained by the law whose density
is proportional to `exp (γ (H - g))`. The first expectation may be infinite for some `k`. -/
theorem exists_isLeast_isGreatest_exponentialHedge :
    ∃ g ∈ entropyMartingaleGains 𝓕 P S T, ∃ v : ℝ,
      P.tilted (fun ω ↦ γ * (H ω - g ω)) ∈ finiteEntropyMartingaleLaws 𝓕 P S T ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (H ω - g ω))) ∂P = ENNReal.ofReal (Real.exp v) ∧
      IsLeast ((fun k : Ω → ℝ ↦ ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (H ω - k ω))) ∂P) ''
        entropyMartingaleGains 𝓕 P S T) (ENNReal.ofReal (Real.exp v)) ∧
      γ * ∫ ω, H ω ∂(P.tilted fun ω ↦ γ * (H ω - g ω))
        - (klDiv (P.tilted fun ω ↦ γ * (H ω - g ω)) P).toReal = v ∧
      IsGreatest ((fun Q : Measure Ω ↦ γ * ∫ ω, H ω ∂Q - (klDiv Q P).toReal) ''
        finiteEntropyMartingaleLaws 𝓕 P S T) v := by
  obtain ⟨g, hg, hexp, hR⟩ :=
    exists_tilted_mem_finiteEntropyMartingaleLaws hγ hβ hδ hHβ hHδ hS hb hne
  have hH (Q) (hQ : Q ∈ finiteEntropyMartingaleLaws 𝓕 P S T) : Integrable H Q :=
    integrable_of_mem_finiteEntropyMartingaleLaws hγ hβ hδ hHβ hHδ hQ
  have hHm := aestronglyMeasurable_of_exp_mul (hγ.trans hβ).ne' hHβ
  have hv := (sub_klDiv_le_log_integral_exp hH hg hexp hR).2.2 rfl
  have e : ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (H ω - g ω))) ∂P = ENNReal.ofReal
      (Real.exp (Real.log (∫ ω, Real.exp (γ * (H ω - g ω)) ∂P))) := by
    rw [Real.exp_log (integral_exp_pos hexp),
      ofReal_integral_eq_lintegral_ofReal hexp (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  refine ⟨g, hg, _, hR, e, ⟨⟨g, hg, e⟩, ?_⟩, hv, ⟨_, hR, hv⟩, ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact e ▸ (lintegral_exp_le_lintegral_exp hγ hHm hH hg hexp hR hk).1
  · rintro _ ⟨Q, hQ, rfl⟩
    exact (sub_klDiv_le_log_integral_exp hH hg hexp hQ).1

/-- **Smaller classes of strategies have the same infimum.** The hypotheses are those of
`exists_isLeast_isGreatest_exponentialHedge`, and `v` is the greatest value of
`γ E_Q[H] - H(Q|P)`. Let `𝒦` contain all bounded gains, and let each of its members be integrable
with a mean of at most zero under every equivalent local martingale law of finite entropy. The
members of `𝒦` are almost everywhere strongly measurable. Then `exp v` is the infimum of
`E[exp (γ (H - k))]` over `k ∈ 𝒦`. It need not be attained in `𝒦`. -/
theorem isGLB_lintegral_exp_of_boundedGains_subset {v : ℝ}
    (hv : IsGreatest ((fun Q : Measure Ω ↦ γ * ∫ ω, H ω ∂Q - (klDiv Q P).toReal) ''
      finiteEntropyMartingaleLaws 𝓕 P S T) v) {𝒦 : Set (Ω → ℝ)}
    (hsub : boundedGains 𝓕 P S T ⊆ 𝒦) (hm : ∀ k ∈ 𝒦, AEStronglyMeasurable k P)
    (hmean : ∀ k ∈ 𝒦, ∀ Q ∈ localMartingaleLaws 𝓕 P (fun i t ω ↦ S i (min t T) ω - S i 0 ω),
      klDiv Q P ≠ ∞ → Integrable k Q ∧ ∫ ω, k ω ∂Q ≤ 0) :
    IsGLB ((fun k : Ω → ℝ ↦ ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (H ω - k ω))) ∂P) '' 𝒦)
      (ENNReal.ofReal (Real.exp v)) := by
  have he := integrable_exp_mul_of_le_of_le hHδ hHβ (by linarith : -δ ≤ γ) hβ.le
  have hprob := isProbabilityMeasure_tilted he
  have hHm := aestronglyMeasurable_of_exp_mul (hγ.trans hβ).ne' hHβ
  have hac := tilted_absolutelyContinuous P fun ω ↦ γ * H ω
  have hac' := absolutelyContinuous_tilted he
  have hL := finiteEntropyMartingaleLaws_tilted (𝓕 := 𝓕) (S := S) (T := T) hγ hβ hδ hHβ hHδ
  obtain ⟨hcomp, hS', hb', hne'⟩ := tilted_market hγ hβ hδ hHβ hHδ hS hb hne
  obtain ⟨R, hR, -⟩ := existsUnique_isMinEntropy_finiteEntropyMartingaleLaws hS' hb' hne'
  have hRL : R ∈ finiteEntropyMartingaleLaws 𝓕 P S T := hL ▸ hR.mem
  have hRe := hR.isEquivProbMeasure_of_finiteEntropyMartingaleLaws hS' hb' hne'
  have := hRL.1
  set Z := ∫ ω, Real.exp (γ * H ω) ∂P with hZ
  have hZ0 : 0 < Z := integral_exp_pos he
  -- the law of least entropy with respect to the tilted law attains `v`
  have hval {Q : Measure Ω} (hQ : Q ∈ finiteEntropyMartingaleLaws 𝓕 P S T) :
      γ * ∫ ω, H ω ∂Q - (klDiv Q P).toReal
        = Real.log Z - (klDiv Q (P.tilted fun ω ↦ γ * H ω)).toReal := by
    have := hQ.1
    rw [toReal_klDiv_tilted_right hQ.2.1 ((integrable_of_mem_finiteEntropyMartingaleLaws
      hγ hβ hδ hHβ hHδ hQ).const_mul γ) he, integral_const_mul]
    ring
  have hRv : γ * ∫ ω, H ω ∂R - (klDiv R P).toReal = v := by
    refine le_antisymm (hv.2 ⟨R, hRL, rfl⟩) ?_
    obtain ⟨Q, hQ, rfl⟩ := hv.1
    simp only [hval hQ, hval hRL]
    exact sub_le_sub_left (ENNReal.toReal_mono (hL ▸ hQ : Q ∈ finiteEntropyMartingaleLaws 𝓕
      (P.tilted fun ω ↦ γ * H ω) S T).2.1 (hR.klDiv_le Q (hL ▸ hQ))) _
  constructor
  · rintro _ ⟨k, hk, rfl⟩
    obtain ⟨hki, hk0⟩ := hmean k hk R
      ⟨⟨hRL.1, (klDiv_ne_top_iff.1 hRL.2.1).1, hac'.trans hRe.ac'⟩, hRL.2.2⟩ hRL.2.1
    rw [← hRv]
    exact ofReal_exp_le_lintegral_exp hγ.le hRL.2.1 hHm (hm k hk)
      (integrable_of_mem_finiteEntropyMartingaleLaws hγ hβ hδ hHβ hHδ hRL) hki hk0
  · intro b hbd
    have hglb := hR.isGLB_integral_exp_boundedGains hS' hb' hne'
    -- a lower bound for the bounded gains, in units of the tilted law
    have key {k : Ω → ℝ} (hk : k ∈ boundedGains 𝓕 (P.tilted fun ω ↦ γ * H ω) S T) :
        b ≤ ENNReal.ofReal (Z * ∫ ω, Real.exp (k ω) ∂(P.tilted fun ω ↦ γ * H ω)) := by
      have hk' : k ∈ boundedGains 𝓕 P S T := by
        obtain ⟨G, Y, c, hY, hc, rfl⟩ := hk
        exact ⟨G, Y, c, (isVectorIntegral_iff_of_absolutelyContinuous hac hac').1 hY,
          hac'.ae_le hc, rfl⟩
      refine (hbd ⟨_, hsub (boundedGains_smul_mem (-γ⁻¹) hk'), rfl⟩).trans ?_
      have e (ω : Ω) : γ * (H ω - (-γ⁻¹ • k) ω) = ((fun ω ↦ γ * H ω) + k) ω := by
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        field_simp
        ring
      simp only [e]
      rw [integral_exp_tilted, mul_div_cancel₀ _ hZ0.ne']
      refine (ofReal_integral_eq_lintegral_ofReal ?_
        (.of_forall fun _ ↦ (Real.exp_pos _).le)).ge
      refine ((integrable_tilted_iff he _).1 (by
        simpa only [one_mul] using integrable_exp_mul_of_mem_boundedGains hk 1)).congr
          (.of_forall fun ω ↦ ?_)
      simp only [smul_eq_mul, Pi.add_apply, Real.exp_add]
    have hbt : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (key (boundedGainsSubmodule hS' T).zero_mem)
    have h1 : b.toReal / Z ≤ Real.exp (-(klDiv R (P.tilted fun ω ↦ γ * H ω)).toReal) := by
      refine hglb.2 ?_
      rintro _ ⟨k, hk, rfl⟩
      rw [div_le_iff₀ hZ0, mul_comm]
      exact ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg hZ0.le (integral_nonneg fun _ ↦ (Real.exp_pos _).le)) (key hk)
    rw [ENNReal.le_ofReal_iff_toReal_le hbt (Real.exp_pos _).le, ← hRv, hval hRL, sub_eq_add_neg,
      Real.exp_add, Real.exp_log hZ0]
    rwa [div_le_iff₀ hZ0, mul_comm] at h1

/-- **Bounded gains and admissible gains give the same infimum.** The hypotheses are those of
`exists_isLeast_isGreatest_exponentialHedge`, and `v` is the greatest value of
`γ E_Q[H] - H(Q|P)` over the local martingale laws of finite entropy. The infimum of
`E[exp (γ (H - k))]` is `exp v` both over the bounded gains and over the admissible gains, whose
gain process has a lower bound on `[0, T]`. -/
theorem isGLB_lintegral_exp_boundedGains_admissibleGains {v : ℝ}
    (hv : IsGreatest ((fun Q : Measure Ω ↦ γ * ∫ ω, H ω ∂Q - (klDiv Q P).toReal) ''
      finiteEntropyMartingaleLaws 𝓕 P S T) v) :
    IsGLB ((fun k : Ω → ℝ ↦ ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (H ω - k ω))) ∂P) ''
        boundedGains 𝓕 P S T) (ENNReal.ofReal (Real.exp v)) ∧
      IsGLB ((fun k : Ω → ℝ ↦ ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (H ω - k ω))) ∂P) ''
        admissibleGains 𝓕 P S T) (ENNReal.ofReal (Real.exp v)) := by
  have hsub : boundedGains 𝓕 P S T ⊆ admissibleGains 𝓕 P S T :=
    boundedGains_subset_admissibleGains
  have hm (k : Ω → ℝ) (hk : k ∈ admissibleGains 𝓕 P S T) : AEStronglyMeasurable k P :=
    ((stronglyMeasurable_of_mem_admissibleGains hk).mono (𝓕.le T)).aestronglyMeasurable
  have hmean (k : Ω → ℝ) (hk : k ∈ admissibleGains 𝓕 P S T) (Q : Measure Ω)
      (hQ : Q ∈ localMartingaleLaws 𝓕 P (fun i t ω ↦ S i (min t T) ω - S i 0 ω)) :
      Integrable k Q ∧ ∫ ω, k ω ∂Q ≤ 0 := by
    rw [← separatingLaws_admissibleGains hS hb] at hQ
    exact hQ.2 k hk
  exact ⟨isGLB_lintegral_exp_of_boundedGains_subset hγ hβ hδ hHβ hHδ hS hb hne hv subset_rfl
      (fun k hk ↦ hm k (hsub hk)) fun k hk Q hQ _ ↦ hmean k (hsub hk) Q hQ,
    isGLB_lintegral_exp_of_boundedGains_subset hγ hβ hδ hHβ hHδ hS hb hne hv hsub hm
      fun k hk Q hQ _ ↦ hmean k hk Q hQ⟩

end Existence

/-! ### The indifference price

Throughout this section the prices satisfy the hypotheses of
`exists_isLeast_isGreatest_exponentialHedge`: they are finitely many integrators for the probability
`P` and a complete filtration, their increments are locally bounded, and some local martingale law
on `[0, T]` is equivalent to `P` and has finite entropy. The law `Q₀` has the least entropy among
the local martingale laws of finite entropy. The hypotheses on the claim are given in each
theorem. -/

section Price

variable [IsProbabilityMeasure P] [𝓕.IsComplete P] (hS : ∀ i, IsIntegrator 𝓕 P (S i))
  (hb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω))
  (hne : ∃ Q ∈ localMartingaleLaws 𝓕 P (fun i t ω ↦ S i (min t T) ω - S i 0 ω), klDiv Q P ≠ ∞)

include hb hne

/-- **The hedged entropic risk and its dual.** Under the hypotheses of
`exists_isLeast_isGreatest_exponentialHedge` the least entropic risk of `H - k` over the martingale
gains `k` is attained. It is the greatest value of `E_Q[H] - H(Q|P) / γ` over the local martingale
laws of finite entropy, which is attained too. -/
theorem isLeast_isGreatest_hedgedEntropicRisk (hγ : 0 < γ) (hβ : γ < β) (hδ : 0 < δ)
    (hHβ : Integrable (fun ω ↦ Real.exp (β * H ω)) P)
    (hHδ : Integrable (fun ω ↦ Real.exp (-δ * H ω)) P) :
    IsLeast ((fun k ↦ entropicRisk (H - k) P γ) ''
        entropicHedgeDomain P (entropyMartingaleGainsSubmodule hS T) H γ)
        (hedgedEntropicRisk P (entropyMartingaleGainsSubmodule hS T) H γ) ∧
      IsGreatest ((fun Q : Measure Ω ↦ ∫ ω, H ω ∂Q - γ⁻¹ * (klDiv Q P).toReal) ''
        finiteEntropyMartingaleLaws 𝓕 P S T)
        (hedgedEntropicRisk P (entropyMartingaleGainsSubmodule hS T) H γ) := by
  obtain ⟨g, hg, hexp, hR⟩ :=
    exists_tilted_mem_finiteEntropyMartingaleLaws hγ hβ hδ hHβ hHδ hS hb hne
  have hH (Q) (hQ : Q ∈ finiteEntropyMartingaleLaws 𝓕 P S T) : Integrable H Q :=
    integrable_of_mem_finiteEntropyMartingaleLaws hγ hβ hδ hHβ hHδ hQ
  obtain ⟨-, -, h1, h2⟩ := exponentialHedge_duality_of_tilt
    (G := entropyMartingaleGainsSubmodule hS T) hγ ⟨hg, hexp⟩ (hH _ hR)
    fun k hk ↦ integrable_and_integral_eq_zero_of_mem_entropyMartingaleGains hk hR
  refine ⟨by rw [hedgedEntropicRisk, h1.csInf_eq]; exact h1, ?_⟩
  obtain ⟨Q₀, hQ₀, -⟩ := hne
  rw [finiteEntropyPricingMeasuresForGains_entropyMartingaleGainsSubmodule hS hb hQ₀,
    sep_eq_self_iff_mem_true.2 hH] at h2
  exact h2

variable (hQ₀ : IsMinEntropy (finiteEntropyMartingaleLaws 𝓕 P S T) P Q₀)

include hQ₀

/-- **Without a claim the hedged entropic risk is minus the least entropy**, divided by the risk
aversion. -/
theorem hedgedEntropicRisk_zero_eq (hγ : 0 < γ) :
    hedgedEntropicRisk P (entropyMartingaleGainsSubmodule hS T) 0 γ
      = -(γ⁻¹ * (klDiv Q₀ P).toReal) := by
  have h := (isLeast_isGreatest_hedgedEntropicRisk (H := 0) hS hb hne hγ (lt_add_one γ) one_pos
    (by simp) (by simp)).2
  refine h.unique ⟨⟨Q₀, hQ₀.mem, by simp⟩, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  simp only [Pi.zero_apply, integral_zero, zero_sub, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hQ.2.1 (hQ₀.klDiv_le Q hQ))
    (inv_nonneg.2 hγ.le)

/-- **The seller's exponential indifference price** is the greatest value of

`E_Q[H] - (H(Q|P) - H(Q₀|P)) / γ`

over the local martingale laws `Q` of finite entropy, and it is attained. Here `Q₀` has the least
entropy among these laws, and the other hypotheses are those of
`exists_isLeast_isGreatest_exponentialHedge`. -/
theorem isGreatest_exponentialSellerPrice (hγ : 0 < γ) (hβ : γ < β) (hδ : 0 < δ)
    (hHβ : Integrable (fun ω ↦ Real.exp (β * H ω)) P)
    (hHδ : Integrable (fun ω ↦ Real.exp (-δ * H ω)) P) :
    IsGreatest ((fun Q : Measure Ω ↦
        ∫ ω, H ω ∂Q - γ⁻¹ * ((klDiv Q P).toReal - (klDiv Q₀ P).toReal)) ''
      finiteEntropyMartingaleLaws 𝓕 P S T)
      (exponentialSellerPrice P (entropyMartingaleGainsSubmodule hS T) H γ) := by
  have h := (isLeast_isGreatest_hedgedEntropicRisk hS hb hne hγ hβ hδ hHβ hHδ).2
  have e (Q : Measure Ω) : ∫ ω, H ω ∂Q - γ⁻¹ * ((klDiv Q P).toReal - (klDiv Q₀ P).toReal)
      = ∫ ω, H ω ∂Q - γ⁻¹ * (klDiv Q P).toReal + γ⁻¹ * (klDiv Q₀ P).toReal := by ring
  simp only [e]
  rw [exponentialSellerPrice, hedgedEntropicRisk_zero_eq hS hb hne hQ₀ hγ, sub_neg_eq_add]
  constructor
  · obtain ⟨Q, hQ, h1⟩ := h.1
    exact ⟨Q, hQ, by simp only [h1]⟩
  · rintro _ ⟨Q, hQ, rfl⟩
    exact add_le_add_left (h.2 ⟨Q, hQ, rfl⟩) _

/-- **The seller's price is a penalised mean around the law of least entropy**: the greatest value
of `E_Q[H] - H(Q|Q₀) / γ` over the local martingale laws `Q` of finite entropy, under the hypotheses
of `isGreatest_exponentialSellerPrice`. -/
theorem isGreatest_exponentialSellerPrice_klDiv (hγ : 0 < γ) (hβ : γ < β) (hδ : 0 < δ)
    (hHβ : Integrable (fun ω ↦ Real.exp (β * H ω)) P)
    (hHδ : Integrable (fun ω ↦ Real.exp (-δ * H ω)) P) :
    IsGreatest ((fun Q : Measure Ω ↦ ∫ ω, H ω ∂Q - γ⁻¹ * (klDiv Q Q₀).toReal) ''
      finiteEntropyMartingaleLaws 𝓕 P S T)
      (exponentialSellerPrice P (entropyMartingaleGainsSubmodule hS T) H γ) := by
  refine (image_congr fun Q hQ ↦ ?_) ▸
    isGreatest_exponentialSellerPrice hS hb hne hQ₀ hγ hβ hδ hHβ hHδ
  have h := hQ₀.klDiv_add_klDiv_of_finiteEntropyMartingaleLaws hS hb hne hQ
  have hfin : klDiv Q Q₀ ≠ ∞ := ne_top_of_le_ne_top hQ.2.1 (h ▸ le_self_add)
  rw [← h, ENNReal.toReal_add hfin hQ₀.klDiv_ne_top, add_sub_cancel_right]

omit hQ₀ in
/-- **The seller's price makes the seller indifferent.** Under the hypotheses of
`exists_isLeast_isGreatest_exponentialHedge` the seller's price is the only amount of cash `m` with
this property: with the initial wealth `x + m` and the claim `H` to pay, the greatest expected
exponential utility over the martingale gains is the same as with the initial wealth `x` and no
claim, and both greatest values exist. -/
theorem eq_exponentialSellerPrice_iff_isGreatest_caraUtility (hγ : 0 < γ) (hβ : γ < β) (hδ : 0 < δ)
    (hHβ : Integrable (fun ω ↦ Real.exp (β * H ω)) P)
    (hHδ : Integrable (fun ω ↦ Real.exp (-δ * H ω)) P) {x m : ℝ} :
    m = exponentialSellerPrice P (entropyMartingaleGainsSubmodule hS T) H γ ↔ ∃ u,
      IsGreatest ((fun g ↦ ∫ ω, caraUtility γ (x + m + g ω - H ω) ∂P) ''
        entropicHedgeDomain P (entropyMartingaleGainsSubmodule hS T) H γ) u ∧
      IsGreatest ((fun g ↦ ∫ ω, caraUtility γ (x + g ω) ∂P) ''
        entropicHedgeDomain P (entropyMartingaleGainsSubmodule hS T) 0 γ) u :=
  eq_exponentialSellerPrice_iff hγ
    (isLeast_isGreatest_hedgedEntropicRisk hS hb hne hγ hβ hδ hHβ hHδ).1
    (by simpa only [zero_sub] using (isLeast_isGreatest_hedgedEntropicRisk (H := 0) hS hb hne hγ
      (lt_add_one γ) one_pos (by simp) (by simp)).1)

/-- **A claim with one price under all laws has this price.** Let `0 < γ < β` and `0 < δ`, and let
`exp (β H)` and `exp (-δ H)` be integrable. If `E_Q[H] = x` for all local martingale laws of finite
entropy, the seller's price is `x`. This holds for `H = x + k` with a martingale gain `k`. -/
theorem exponentialSellerPrice_eq_of_forall_integral_eq (hγ : 0 < γ) (hβ : γ < β) (hδ : 0 < δ)
    (hHβ : Integrable (fun ω ↦ Real.exp (β * H ω)) P)
    (hHδ : Integrable (fun ω ↦ Real.exp (-δ * H ω)) P) {x : ℝ}
    (hx : ∀ Q ∈ finiteEntropyMartingaleLaws 𝓕 P S T, ∫ ω, H ω ∂Q = x) :
    exponentialSellerPrice P (entropyMartingaleGainsSubmodule hS T) H γ = x := by
  refine (isGreatest_exponentialSellerPrice hS hb hne hQ₀ hγ hβ hδ hHβ hHδ).unique
    ⟨⟨Q₀, hQ₀.mem, by simp only [hx Q₀ hQ₀.mem, sub_self, mul_zero, sub_zero]⟩, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  simp only [hx Q hQ, sub_le_self_iff]
  exact mul_nonneg (inv_nonneg.2 hγ.le)
    (sub_nonneg.2 (ENNReal.toReal_mono hQ.2.1 (hQ₀.klDiv_le Q hQ)))

/-- **Bounds for the seller's price.** Let `0 < γ < β` and `0 < δ`, and let `exp (β H)` and
`exp (-δ H)` be integrable. The price is at least the mean of the claim under the local
martingale law `Q₀` of least entropy. It is at most the entropic risk of the claim under `Q₀`, if
`exp (γ H)` is integrable under `Q₀`. -/
theorem integral_le_exponentialSellerPrice_le_entropicRisk (hγ : 0 < γ) (hβ : γ < β) (hδ : 0 < δ)
    (hHβ : Integrable (fun ω ↦ Real.exp (β * H ω)) P)
    (hHδ : Integrable (fun ω ↦ Real.exp (-δ * H ω)) P) :
    ∫ ω, H ω ∂Q₀ ≤ exponentialSellerPrice P (entropyMartingaleGainsSubmodule hS T) H γ ∧
      (Integrable (fun ω ↦ Real.exp (γ * H ω)) Q₀ →
        exponentialSellerPrice P (entropyMartingaleGainsSubmodule hS T) H γ
          ≤ entropicRisk H Q₀ γ) := by
  have h := isGreatest_exponentialSellerPrice_klDiv hS hb hne hQ₀ hγ hβ hδ hHβ hHδ
  have := hQ₀.mem.1
  refine ⟨h.2 ⟨Q₀, hQ₀.mem, by simp⟩, fun hexp ↦ ?_⟩
  obtain ⟨Q, hQ, h1⟩ := h.1
  have := hQ.1
  have := hQ₀.mem.1
  have hle := hQ₀.klDiv_add_klDiv_of_finiteEntropyMartingaleLaws hS hb hne hQ
  rw [← h1]
  exact integral_sub_inv_mul_klDiv_le_entropicRisk hγ hexp
    (ne_top_of_le_ne_top hQ.2.1 (hle ▸ le_self_add))
    (integrable_of_mem_finiteEntropyMartingaleLaws hγ hβ hδ hHβ hHδ hQ)

/-- **The seller's price grows with the risk aversion.** For `0 < γ ≤ γ' < β` the price at the risk
aversion `γ` is at most the price at `γ'`, if `exp (β H)` and, for some `δ > 0`, `exp (-δ H)` are
integrable. -/
theorem exponentialSellerPrice_le_of_le (hγ : 0 < γ) {γ' : ℝ} (hγ' : γ ≤ γ') (hβ : γ' < β)
    (hδ : 0 < δ) (hHβ : Integrable (fun ω ↦ Real.exp (β * H ω)) P)
    (hHδ : Integrable (fun ω ↦ Real.exp (-δ * H ω)) P) :
    exponentialSellerPrice P (entropyMartingaleGainsSubmodule hS T) H γ
      ≤ exponentialSellerPrice P (entropyMartingaleGainsSubmodule hS T) H γ' := by
  obtain ⟨Q, hQ, h1⟩ :=
    (isGreatest_exponentialSellerPrice hS hb hne hQ₀ hγ (hγ'.trans_lt hβ) hδ hHβ hHδ).1
  have h2 := (isGreatest_exponentialSellerPrice hS hb hne hQ₀ (hγ.trans_le hγ') hβ hδ hHβ hHδ).2
    ⟨Q, hQ, rfl⟩
  rw [← h1]
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hγ hγ')
    (sub_nonneg.2 (ENNReal.toReal_mono hQ.2.1 (hQ₀.klDiv_le Q hQ)))) _) h2

/-- **The price for small risk aversion.** Let the claim have exponential moments of both signs
under `P` and under the local martingale law `Q₀` of least entropy. As the risk aversion tends to
`0`, the seller's price tends to the mean of the claim under `Q₀`. -/
theorem tendsto_exponentialSellerPrice_zero (hP : 0 ∈ interior (integrableExpSet H P))
    (hQ : 0 ∈ interior (integrableExpSet H Q₀)) :
    Tendsto (fun γ ↦ exponentialSellerPrice P (entropyMartingaleGainsSubmodule hS T) H γ) (𝓝[>] 0)
      (𝓝 (∫ ω, H ω ∂Q₀)) := by
  have := hQ₀.mem.1
  obtain ⟨ε, hε, hεP⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hP)
  have hexp (t : ℝ) (ht : |t| < ε) : Integrable (fun ω ↦ Real.exp (t * H ω)) P :=
    hεP (by simpa [Real.dist_eq] using ht)
  have hb1 := hexp (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith)
  have hb2 := hexp (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
  have hev : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < γ ∧ γ < ε / 2 ∧
      Integrable (fun ω ↦ Real.exp (γ * H ω)) Q₀ :=
    (eventually_mem_nhdsWithin).and ((eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (by positivity))).and
        (eventually_nhdsWithin_of_eventually_nhds (mem_interior_iff_mem_nhds.1 hQ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_entropicRisk_zero hQ) (hev.mono fun γ h ↦ ?_) (hev.mono fun γ h ↦ ?_)
  · exact (integral_le_exponentialSellerPrice_le_entropicRisk hS hb hne hQ₀ h.1 h.2.1
      (half_pos hε) hb1 hb2).1
  · exact (integral_le_exponentialSellerPrice_le_entropicRisk hS hb hne hQ₀ h.1 h.2.1
      (half_pos hε) hb1 hb2).2 h.2.2

/-- **The price for large risk aversion.** Let the claim have all exponential moments, and let `s`
be the supremum of its means under the local martingale laws of finite entropy. As the risk aversion
tends to infinity, the seller's price tends to `s`. For bounded claims and continuous prices `s` is
the superhedging price (`exists_isLeast_superhedge_tendsto_exponentialSellerPrice_atTop`). -/
theorem tendsto_exponentialSellerPrice_atTop_of_isLUB
    (hP : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * H ω)) P) {s : ℝ}
    (hs : IsLUB ((fun Q : Measure Ω ↦ ∫ ω, H ω ∂Q) '' finiteEntropyMartingaleLaws 𝓕 P S T) s) :
    Tendsto (fun γ ↦ exponentialSellerPrice P (entropyMartingaleGainsSubmodule hS T) H γ) atTop
      (𝓝 s) := by
  have h {γ : ℝ} (hγ : 0 < γ) := isGreatest_exponentialSellerPrice hS hb hne hQ₀ hγ
    (lt_add_one γ) one_pos (hP _) (hP _)
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨_, ⟨Q, hQ, rfl⟩, haQ, -⟩ := hs.exists_between ha
    have hlim : Tendsto (fun γ : ℝ ↦
        ∫ ω, H ω ∂Q - γ⁻¹ * ((klDiv Q P).toReal - (klDiv Q₀ P).toReal)) atTop
        (𝓝 (∫ ω, H ω ∂Q)) := by
      simpa using (tendsto_inv_atTop_zero.mul_const _).const_sub (∫ ω, H ω ∂Q)
    filter_upwards [hlim.eventually (lt_mem_nhds haQ), eventually_gt_atTop 0] with γ h1 hγ
    exact h1.trans_le ((h hγ).2 ⟨Q, hQ, rfl⟩)
  · filter_upwards [eventually_gt_atTop 0] with γ hγ
    obtain ⟨Q, hQ, h1⟩ := (h hγ).1
    rw [← h1]
    refine lt_of_le_of_lt (sub_le_self _ (mul_nonneg (inv_nonneg.2 hγ.le) (sub_nonneg.2
      (ENNReal.toReal_mono hQ.2.1 (hQ₀.klDiv_le Q hQ))))) ((hs.1 ⟨Q, hQ, rfl⟩).trans_lt hb)

end Price

/-! ### Large risk aversion and superhedging -/

section Superhedging

variable [IsProbabilityMeasure P] [𝓕.IsComplete P] (hcont : ∀ i ω, Continuous (S i · ω))
  (hS : ∀ i, IsIntegrator 𝓕 P (S i))
  (hne : ∃ Q ∈ localMartingaleLaws 𝓕 P (fun i t ω ↦ S i (min t T) ω - S i 0 ω), klDiv Q P ≠ ∞)

include hcont hS hne

/-- A bounded claim whose mean is not positive under the local martingale laws of finite entropy is
nearly covered by bounded gains: the mean of the shortfall under a law `R` of finite entropy is as
small as we like, and the gains have the lower bound `-(C + 1)`. -/
private lemma exists_boundedGains_shortfall_le
    (hHm : AEStronglyMeasurable H P) {C : ℝ} (hC : ∀ᵐ ω ∂P, |H ω| ≤ C)
    (h0 : ∀ Q ∈ finiteEntropyMartingaleLaws 𝓕 P S T, ∫ ω, H ω ∂Q ≤ 0) {R : Measure Ω}
    (hR : R ∈ localMartingaleLaws 𝓕 P (fun i t ω ↦ S i (min t T) ω - S i 0 ω))
    (hfin : klDiv R P ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ boundedGains 𝓕 P S T, (∀ᵐ ω ∂P, -(C + 1) ≤ z ω) ∧
      ∫ ω, max (H ω - z ω) 0 ∂R ≤ ε := by
  have hb := isLocallyBounded_sub_zero_of_continuous hcont hS
  have := hR.1.isProb
  have hC0 : 0 ≤ C := let ⟨_, h⟩ := hC.exists; (abs_nonneg _).trans h
  -- the risk aversion
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((1 + (2 * C + 1)) * ((klDiv R P).toReal + Real.log 3) / ε)
  have hL : 0 ≤ (klDiv R P).toReal + Real.log 3 :=
    add_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by norm_num))
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hexp (t : ℝ) : Integrable (fun ω ↦ Real.exp (t * H ω)) P :=
    integrable_exp_mul_of_mem_Icc hHm.aemeasurable (hC.mono fun _ ↦ abs_le.1)
  -- a bounded gain with a small expected loss
  obtain ⟨-, -, v, -, -, -, -, hv⟩ := exists_isLeast_isGreatest_exponentialHedge hn0
    (lt_add_one (n : ℝ)) one_pos (hexp _) (hexp _) hS hb hne
  have hv0 : v ≤ 0 := by
    obtain ⟨Q', hQ', rfl⟩ := hv.1
    exact sub_nonpos.2 ((mul_nonpos_of_nonneg_of_nonpos hn0.le (h0 Q' hQ')).trans
      ENNReal.toReal_nonneg)
  have hglb := (isGLB_lintegral_exp_boundedGains_admissibleGains hn0
    (lt_add_one (n : ℝ)) one_pos (hexp _) (hexp _) hS hb hne hv).1
  obtain ⟨_, ⟨k, hk, rfl⟩, hk2⟩ := (isGLB_lt_iff hglb).1
    (show ENNReal.ofReal (Real.exp v) < 2 from (ENNReal.ofReal_le_one.2
      (Real.exp_le_one_iff.2 hv0)).trans_lt ENNReal.one_lt_two)
  have hkm : AEStronglyMeasurable k P := by
    obtain ⟨G, Y, b, hY, -, rfl⟩ := hk
    exact ((hY.adapted T).mono (𝓕.le T)).aestronglyMeasurable
  have hki : Integrable (fun ω ↦ Real.exp (n * (H ω - k ω))) P :=
    ⟨Real.continuous_exp.comp_aestronglyMeasurable ((hHm.sub hkm).const_mul _),
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)).2
        (hk2.trans ENNReal.ofNat_lt_top)⟩
  have hk3 : ∫ ω, Real.exp (n * (H ω - k ω)) ∂P ≤ 2 := by
    simp only [← ofReal_integral_eq_lintegral_ofReal hki
      (.of_forall fun _ ↦ (Real.exp_pos _).le)] at hk2
    have := (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.ofReal_ne_top (b := 2)).1 (by simpa using hk2)
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)] at this
    exact this.le
  have hx : n * ∫ ω, max (H ω - k ω) 0 ∂R ≤ (klDiv R P).toReal + Real.log 3 := by
    rw [← integral_const_mul]
    calc ∫ ω, n * max (H ω - k ω) 0 ∂R = ∫ ω, max (n * (H ω - k ω)) 0 ∂R := by
          simp only [mul_max_of_nonneg _ _ hn0.le, mul_zero]
      _ ≤ _ := integral_max_zero_le_toReal_klDiv_add_log hfin hki
      _ ≤ _ := by
          have h1 : 0 ≤ ∫ ω, Real.exp (n * (H ω - k ω)) ∂P :=
            integral_nonneg fun _ ↦ (Real.exp_pos _).le
          gcongr
          linarith
  -- stop the gain at the loss `C + 1`
  obtain ⟨z, hz, hzk⟩ := exists_boundedGains_neg_le hcont hk (c := C + 1) (by linarith)
  refine ⟨z, hz, hzk.mono fun _ h ↦ h.1, ?_⟩
  have hRL : R ∈ finiteEntropyMartingaleLaws 𝓕 P S T :=
    mem_finiteEntropyMartingaleLaws_of_mem hR hfin
  have hsub := boundedGains_subset_entropyMartingaleGains (T := T) hb hR
  obtain ⟨hkR, hk0⟩ := integrable_and_integral_eq_zero_of_mem_entropyMartingaleGains (hsub hk) hRL
  obtain ⟨hzR, hz0⟩ := integrable_and_integral_eq_zero_of_mem_entropyMartingaleGains (hsub hz) hRL
  have hHR : Integrable H R := .of_bound (hHm.mono_ac hR.1.ac) C (hR.1.ac.ae_le hC)
  have hxi : Integrable (fun ω ↦ max (H ω - k ω) 0) R := (hHR.sub hkR).pos_part
  have hle : ∫ ω, max (H ω - z ω) 0 ∂R
      ≤ (1 + (2 * C + 1)) * ∫ ω, max (H ω - k ω) 0 ∂R := by
    have e : ∫ ω, (max (H ω - k ω) 0 + (2 * C + 1) * (k ω - z ω + max (H ω - k ω) 0)) ∂R
        = (1 + (2 * C + 1)) * ∫ ω, max (H ω - k ω) 0 ∂R := by
      have h1 : Integrable (fun ω ↦ k ω - z ω) R := hkR.sub hzR
      have h2 : Integrable (fun ω ↦ k ω - z ω + max (H ω - k ω) 0) R := h1.add hxi
      rw [integral_add hxi (h2.const_mul _), integral_const_mul, integral_add h1 hxi,
        integral_sub hkR hzR, hk0, hz0]
      ring
    rw [← e]
    refine integral_mono_ae (hHR.sub hzR).pos_part
      (hxi.add (((hkR.sub hzR).add hxi).const_mul _)) ?_
    filter_upwards [hR.1.ac.ae_le hC, hR.1.ac.ae_le hzk] with ω h1 ⟨h2, h3⟩
    have h4 := le_max_left (H ω - k ω) 0
    have h5 := le_max_right (H ω - k ω) 0
    have h6 := abs_le.1 h1
    rcases h3 with h3 | h3
    · rw [h3, sub_self, zero_add]
      exact le_add_of_nonneg_right (by positivity)
    · have h7 : 1 ≤ k ω - z ω + max (H ω - k ω) 0 := by linarith
      have h8 : 2 * C + 1 ≤ (2 * C + 1) * (k ω - z ω + max (H ω - k ω) 0) :=
        le_mul_of_one_le_right (by positivity) h7
      exact max_le (by linarith) (by linarith)
  refine hle.trans ?_
  rw [div_lt_iff₀ hε] at hn
  refine le_of_mul_le_mul_left ?_ hn0
  calc (n : ℝ) * ((1 + (2 * C + 1)) * ∫ ω, max (H ω - k ω) 0 ∂R)
      = (1 + (2 * C + 1)) * (n * ∫ ω, max (H ω - k ω) 0 ∂R) := by ring
    _ ≤ (1 + (2 * C + 1)) * ((klDiv R P).toReal + Real.log 3) := by gcongr
    _ ≤ n * ε := hn.le

omit [Fintype ι] in
/-- A bounded claim whose mean is not positive under the local martingale laws of finite entropy
has no positive mean under any equivalent local martingale law. -/
private lemma integral_nonpos_of_forall_finiteEntropyMartingaleLaws [Finite ι]
    (hHm : AEStronglyMeasurable H P) {C : ℝ} (hC : ∀ᵐ ω ∂P, |H ω| ≤ C)
    (h0 : ∀ Q ∈ finiteEntropyMartingaleLaws 𝓕 P S T, ∫ ω, H ω ∂Q ≤ 0)
    (hQ : Q ∈ localMartingaleLaws 𝓕 P (fun i t ω ↦ S i (min t T) ω - S i 0 ω)) :
    ∫ ω, H ω ∂Q ≤ 0 := by
  have := Fintype.ofFinite ι
  have hb := isLocallyBounded_sub_zero_of_continuous hcont hS
  have hne' := hne
  obtain ⟨R, hR, hfin⟩ := hne'
  have := hR.1.isProb
  have := hQ.1.isProb
  choose z hz hzC hzε using fun n : ℕ ↦ exists_boundedGains_shortfall_le hcont hS hne hHm hC h0 hR
    hfin (one_div_pos.2 (Nat.cast_add_one_pos (α := ℝ) n))
  have hzm (n : ℕ) : AEStronglyMeasurable (z n) P := by
    obtain ⟨G, Y, b, hY, -, h⟩ := hz n
    exact h ▸ ((hY.adapted T).mono (𝓕.le T)).aestronglyMeasurable
  have hwm (n : ℕ) : AEStronglyMeasurable (fun ω ↦ max (H ω - z n ω) 0) P :=
    (hHm.sub (hzm n)).sup aestronglyMeasurable_const
  have hwb (n : ℕ) : ∀ᵐ ω ∂P, ‖max (H ω - z n ω) 0‖ ≤ 2 * C + 1 := by
    filter_upwards [hC, hzC n] with ω h1 h2
    have := abs_le.1 h1
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) (by linarith)
  -- the shortfalls tend to zero in the mean of `R`, so a subsequence tends to zero almost surely
  have hlim : Tendsto (fun n ↦ eLpNorm ((fun ω ↦ max (H ω - z n ω) 0) - fun _ ↦ 0) 1 R) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
      fun n ↦ ?_
    have hi : Integrable (fun ω ↦ max (H ω - z n ω) 0) R :=
      .of_bound ((hwm n).mono_ac hR.1.ac) _ (hR.1.ac.ae_le (hwb n))
    rw [show ((fun ω ↦ max (H ω - z n ω) 0) - fun _ ↦ 0) = fun ω ↦ max (H ω - z n ω) 0 from
        funext fun _ ↦ sub_zero _, eLpNorm_one_eq_lintegral_eNorm hi.1,
      ← ofReal_integral_norm_eq_lintegral_eNorm hi]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa only [Real.norm_of_nonneg (le_max_right _ _)] using hzε n
  obtain ⟨ns, -, hns⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hlim).exists_seq_tendsto_ae
  have hQlim : Tendsto (fun n ↦ ∫ ω, max (H ω - z (ns n) ω) 0 ∂Q) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := Q) (fun _ ↦ 2 * C + 1)
      (fun n ↦ (hwm (ns n)).mono_ac hQ.1.ac) (integrable_const _)
      (fun n ↦ hQ.1.ac.ae_le (hwb (ns n))) (hQ.1.ac.ae_le (hR.1.ac'.ae_le hns))
    simpa only [integral_zero] using h
  refine ge_of_tendsto' hQlim fun n ↦ ?_
  have hHQ : Integrable H Q := .of_bound (hHm.mono_ac hQ.1.ac) C (hQ.1.ac.ae_le hC)
  have hzQ : Integrable (z (ns n)) Q := by
    obtain ⟨G, Y, b, hY, hb, h⟩ := hz (ns n)
    exact .of_bound ((hzm (ns n)).mono_ac hQ.1.ac) b
      (hQ.1.ac.ae_le (hb.mono fun ω h1 ↦ h ▸ h1 T le_rfl))
  have hz0 := (isLocalMartingale_iff_boundedGains hS hb hQ hQ.1.ac).1 hQ.2 _ (hz (ns n))
  calc ∫ ω, H ω ∂Q = ∫ ω, (H ω - z (ns n) ω) ∂Q := by rw [integral_sub hHQ hzQ, hz0, sub_zero]
    _ ≤ _ := integral_mono (hHQ.sub hzQ) (hHQ.sub hzQ).pos_part fun ω ↦ le_max_left _ _

omit [Fintype ι] in
/-- **The laws of finite entropy give the same upper bound for bounded claims** as all local
martingale laws. Let finitely many prices with continuous paths be integrators for the probability
`P` and a complete filtration, and let some equivalent local martingale law on `[0, T]` have finite
entropy. Let `H` be a claim with `|H| ≤ C` almost surely. Then a number is an upper bound of
`E_Q[H]` over the local martingale laws `Q` of finite entropy if and only if it is one over all
equivalent local martingale laws. -/
theorem upperBounds_integral_finiteEntropyMartingaleLaws [Finite ι]
    (hHm : AEStronglyMeasurable H P) {C : ℝ} (hC : ∀ᵐ ω ∂P, |H ω| ≤ C) :
    upperBounds ((fun Q : Measure Ω ↦ ∫ ω, H ω ∂Q) '' finiteEntropyMartingaleLaws 𝓕 P S T)
      = upperBounds ((fun Q : Measure Ω ↦ ∫ ω, H ω ∂Q) ''
        localMartingaleLaws 𝓕 P (fun i t ω ↦ S i (min t T) ω - S i 0 ω)) := by
  have hint {Q : Measure Ω} [IsProbabilityMeasure Q] (hQ : Q ≪ P) : Integrable H Q :=
    .of_bound (hHm.mono_ac hQ) C (hQ.ae_le hC)
  ext s
  simp only [mem_upperBounds, forall_mem_image]
  refine ⟨fun h Q hQ ↦ ?_, fun h Q hQ ↦ ?_⟩
  · have := hQ.1.isProb
    have h1 := integral_nonpos_of_forall_finiteEntropyMartingaleLaws (H := fun ω ↦ H ω - s) hcont hS
      hne (hHm.sub aestronglyMeasurable_const) (C := C + |s|)
      (hC.mono fun ω h1 ↦ (abs_sub _ _).trans (add_le_add_left h1 _)) (fun Q' hQ' ↦ ?_) hQ
    · rwa [integral_sub (hint hQ.1.ac) (integrable_const _), integral_const, probReal_univ,
        one_smul, sub_nonpos] at h1
    · have := hQ'.1
      rw [integral_sub (hint (klDiv_ne_top_iff.1 hQ'.2.1).1) (integrable_const _), integral_const,
        probReal_univ, one_smul, sub_nonpos]
      exact h hQ'
  · obtain ⟨R, hR, -⟩ := hne
    have := hQ.1
    have := hR.1.isProb
    have hQP := (klDiv_ne_top_iff.1 hQ.2.1).1
    -- the mixtures with an equivalent law are equivalent
    have hle : ∀ᶠ a in 𝓝[>] (0 : ℝ), (1 - a) * ∫ ω, H ω ∂Q + a * ∫ ω, H ω ∂R ≤ s := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with a ⟨ha, ha1⟩
      have hprob : IsProbabilityMeasure (ENNReal.ofReal (1 - a) • Q + ENNReal.ofReal a • R) :=
        ⟨by simp [← ENNReal.ofReal_add (sub_nonneg.2 ha1.le) ha.le]⟩
      have h1 := h (x := ENNReal.ofReal (1 - a) • Q + ENNReal.ofReal a • R)
        ⟨⟨hprob, .add_left (hQP.smul_left _) (hR.1.ac.smul_left _),
          (hR.1.ac'.trans (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.2 ha).ne')).trans
            (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))⟩, fun i ↦
          isLocalMartingale_smul_add_measure hS i
            (isLocallyBounded_sub_zero_of_continuous hcont hS i) hQP hR.1.ac ENNReal.ofReal_ne_top
            ENNReal.ofReal_ne_top (hQ.2.2 i) (hR.2 i)⟩
      rwa [integral_add_measure ((hint hQP).smul_measure ENNReal.ofReal_ne_top)
        ((hint hR.1.ac).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
        integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.2 ha1.le),
        ENNReal.toReal_ofReal ha.le] at h1
    refine le_of_tendsto ?_ hle
    have h1 : Continuous fun a : ℝ ↦ (1 - a) * ∫ ω, H ω ∂Q + a * ∫ ω, H ω ∂R := by fun_prop
    simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **For large risk aversion the seller asks for the superhedging price.** Let finitely many prices
with continuous paths be integrators for the probability `P` and a complete filtration, let some
equivalent local martingale law on `[0, T]` have finite entropy, and let `H` be a claim with
`|H| ≤ C` almost surely. There is a least capital `p` from which an admissible strategy covers the
claim, and the seller's exponential indifference price tends to `p` as the risk aversion tends to
infinity. -/
theorem exists_isLeast_superhedge_tendsto_exponentialSellerPrice_atTop
    (hHm : AEStronglyMeasurable H P) {C : ℝ} (hC : ∀ᵐ ω ∂P, |H ω| ≤ C) :
    ∃ p, IsLeast {a : ℝ | ∃ g ∈ admissibleGains 𝓕 P S T, H ≤ᵐ[P] fun ω ↦ a + g ω} p ∧
      Tendsto (fun γ ↦ exponentialSellerPrice P (entropyMartingaleGainsSubmodule hS T) H γ) atTop
        (𝓝 p) := by
  have hb := isLocallyBounded_sub_zero_of_continuous hcont hS
  obtain ⟨Q₀, hQ₀, -⟩ := existsUnique_isMinEntropy_finiteEntropyMartingaleLaws hS hb hne
  have hne' : (localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω).Nonempty :=
    let ⟨R, hR, _⟩ := hne
    ⟨R, hR⟩
  have hint {Q : Measure Ω}
      (hQ : Q ∈ localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω) : Integrable H Q :=
    have := hQ.1.isProb
    .of_bound (hHm.mono_ac hQ.1.ac) C (hQ.1.ac.ae_le hC)
  have hbdd : BddAbove (localMartingaleValues 𝓕 P (fun i t ω ↦ S i (min t T) ω - S i 0 ω) H) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    have := hQ.1.isProb
    simpa using integral_mono_ae (hint hQ) (integrable_const C)
      (hQ.1.ac.ae_le (hC.mono fun _ h ↦ (abs_le.1 h).2))
  refine ⟨_, isLeast_superhedge_admissibleGains hS hb hne' hHm (hC.mono fun _ h ↦ (abs_le.1 h).1)
    (fun _ ↦ hint) hbdd, tendsto_exponentialSellerPrice_atTop_of_isLUB hS hb hne hQ₀
      (fun t ↦ integrable_exp_mul_of_mem_Icc hHm.aemeasurable (hC.mono fun _ ↦ abs_le.1)) ?_⟩
  rw [IsLUB, upperBounds_integral_finiteEntropyMartingaleLaws hcont hS hne hHm hC]
  exact isLUB_csSup (hne'.image _) hbdd

end Superhedging

/-! ### Markets -/

namespace Market

variable {M : Market ι Ω} {C : ℝ}

/-- **The local pricing laws of finite entropy**: the probabilities with a finite entropy relative
to the law of the market under which the gain of each asset, in units of the numéraire and stopped
at `T`, is a local martingale. They need not be equivalent to the law of the market. -/
noncomputable def finiteEntropyPricingLaws (M : Market ι Ω) (T : ℝ≥0) : Set (Measure Ω) :=
  finiteEntropyMartingaleLaws M.𝓕 M.P (M.priceGain T) T

/-- The final gains of the strategies whose gain, in units of the numéraire, is a martingale on
`[0, T]` under every local pricing law of finite entropy. -/
noncomputable def entropyMartingaleGains (M : Market ι Ω) (T : ℝ≥0) : Set (Ω → ℝ) :=
  MathFinLib.entropyMartingaleGains M.𝓕 M.P (M.priceGain T) T

omit [Fintype ι] in
private lemma priceGain_min_sub_zero (T : ℝ≥0) :
    (fun i t ω ↦ M.priceGain T i (min t T) ω - M.priceGain T i 0 ω) = M.priceGain T := by
  funext i t ω
  simp [priceGain]

omit [Fintype ι] in
theorem mem_finiteEntropyPricingLaws_iff :
    Q ∈ M.finiteEntropyPricingLaws T ↔ IsProbabilityMeasure Q ∧ klDiv Q M.P ≠ ∞ ∧
      ∀ i, IsLocalMartingale (M.priceGain T i) M.𝓕 Q := by
  have h := congrFun (priceGain_min_sub_zero (M := M) T)
  simp only [finiteEntropyPricingLaws, finiteEntropyMartingaleLaws, mem_ofPred_eq, h]

variable [IsProbabilityMeasure M.P]

omit [Fintype ι] in
/-- The hypotheses on the prices of a market in the form of the theorems on integrators. -/
theorem isIntegrator_isLocallyBounded_priceGain
    (hc : ∀ i ω, IsCadlag fun t ↦ M.deflated i (min t T) ω)
    (hb : ∀ i, IsLocallyBounded M.𝓕 M.P (Function.uncurry (M.priceGain T i)))
    (hne : ∃ Q ∈ M.localPricingLaws T, klDiv Q M.P ≠ ∞) :
    (∀ i, IsIntegrator M.𝓕 M.P (M.priceGain T i)) ∧
      (∀ i, IsLocallyBounded M.𝓕 M.P
        (Function.uncurry fun t ω ↦ M.priceGain T i t ω - M.priceGain T i 0 ω)) ∧
      ∃ Q ∈ localMartingaleLaws M.𝓕 M.P
        (fun i t ω ↦ M.priceGain T i (min t T) ω - M.priceGain T i 0 ω), klDiv Q M.P ≠ ∞ := by
  obtain ⟨Q, hQ, hfin⟩ := hne
  refine ⟨fun i ↦ isIntegrator_priceGain hQ i (hc i), fun i ↦ ?_, Q, ?_, hfin⟩
  · simpa only [priceGain_zero, sub_zero] using hb i
  · rw [priceGain_min_sub_zero]
    exact (mem_localPricingLaws_iff hc).1 hQ

variable [M.𝓕.IsComplete M.P]

/-- **Exponential hedging in a market whose prices may jump.** Let the filtration be complete for
the law `P` of the market, a probability. Let the price of each of the finitely many assets, in
units of the numéraire, be càdlàg on `[0, T]` with a locally bounded gain, and let some local
pricing law have finite entropy relative to `P`. Let `0 < γ < β` and `0 < δ`, and let `exp (β H)`
and `exp (-δ H)` be integrable for the claim `H`, in units of the numéraire.

Then the conclusion of `MathFinLib.exists_isLeast_isGreatest_exponentialHedge` holds: the infimum of
`E[exp (γ (H - k))]` over the martingale gains is `exp v`, where `v` is the supremum of
`γ E_Q[H] - H(Q|P)` over the local pricing laws of finite entropy. Both are attained, and the
optimal law has a density proportional to `exp (γ (H - g))` for an optimal gain `g`. -/
theorem exists_isLeast_isGreatest_exponentialHedge (hγ : 0 < γ) (hβ : γ < β) (hδ : 0 < δ)
    (hHβ : Integrable (fun ω ↦ Real.exp (β * H ω)) M.P)
    (hHδ : Integrable (fun ω ↦ Real.exp (-δ * H ω)) M.P)
    (hc : ∀ i ω, IsCadlag fun t ↦ M.deflated i (min t T) ω)
    (hb : ∀ i, IsLocallyBounded M.𝓕 M.P (Function.uncurry (M.priceGain T i)))
    (hne : ∃ Q ∈ M.localPricingLaws T, klDiv Q M.P ≠ ∞) :
    ∃ g ∈ M.entropyMartingaleGains T, ∃ v : ℝ,
      M.P.tilted (fun ω ↦ γ * (H ω - g ω)) ∈ M.finiteEntropyPricingLaws T ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (H ω - g ω))) ∂M.P = ENNReal.ofReal (Real.exp v) ∧
      IsLeast ((fun k : Ω → ℝ ↦ ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (H ω - k ω))) ∂M.P) ''
        M.entropyMartingaleGains T) (ENNReal.ofReal (Real.exp v)) ∧
      γ * ∫ ω, H ω ∂(M.P.tilted fun ω ↦ γ * (H ω - g ω))
        - (klDiv (M.P.tilted fun ω ↦ γ * (H ω - g ω)) M.P).toReal = v ∧
      IsGreatest ((fun Q : Measure Ω ↦ γ * ∫ ω, H ω ∂Q - (klDiv Q M.P).toReal) ''
        M.finiteEntropyPricingLaws T) v :=
  have ⟨hS, hb', hne'⟩ := isIntegrator_isLocallyBounded_priceGain hc hb hne
  MathFinLib.exists_isLeast_isGreatest_exponentialHedge hγ hβ hδ hHβ hHδ hS hb' hne'

/-- **Exponential hedging of a bounded claim against continuous prices.** Let the filtration be
complete for the law `P` of the market, a probability, let the price of each of the finitely many
assets, in units of the numéraire, be continuous on `[0, T]`, and let some local pricing law have
finite entropy relative to `P`. Let `H` be a claim, in units of the numéraire, with `|H| ≤ C` almost
surely, and let `γ > 0`.

The infimum of `E[exp (γ (H - k))]` over the gains `k` of the strategies whose gain is a martingale
under every local pricing law of finite entropy is `exp v`, where `v` is the supremum of
`γ E_Q[H] - H(Q|P)` over these laws. Both are attained, and the optimal law has a density
proportional to `exp (γ (H - g))` for an optimal gain `g`. -/
theorem exists_isLeast_isGreatest_exponentialHedge_of_continuousOn (hγ : 0 < γ)
    (hH : AEStronglyMeasurable H M.P) (hC : ∀ᵐ ω ∂M.P, |H ω| ≤ C)
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))
    (hne : ∃ Q ∈ M.localPricingLaws T, klDiv Q M.P ≠ ∞) :
    ∃ g ∈ M.entropyMartingaleGains T, ∃ v : ℝ,
      M.P.tilted (fun ω ↦ γ * (H ω - g ω)) ∈ M.finiteEntropyPricingLaws T ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (H ω - g ω))) ∂M.P = ENNReal.ofReal (Real.exp v) ∧
      IsLeast ((fun k : Ω → ℝ ↦ ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (H ω - k ω))) ∂M.P) ''
        M.entropyMartingaleGains T) (ENNReal.ofReal (Real.exp v)) ∧
      γ * ∫ ω, H ω ∂(M.P.tilted fun ω ↦ γ * (H ω - g ω))
        - (klDiv (M.P.tilted fun ω ↦ γ * (H ω - g ω)) M.P).toReal = v ∧
      IsGreatest ((fun Q : Measure Ω ↦ γ * ∫ ω, H ω ∂Q - (klDiv Q M.P).toReal) ''
        M.finiteEntropyPricingLaws T) v := by
  have h (i : ι) (ω : Ω) := continuous_priceGain (continuous_deflated_min hc i ω)
  have hexp (t : ℝ) : Integrable (fun ω ↦ Real.exp (t * H ω)) M.P :=
    integrable_exp_mul_of_mem_Icc hH.aemeasurable (hC.mono fun _ ↦ abs_le.1)
  exact exists_isLeast_isGreatest_exponentialHedge hγ (lt_add_one γ) one_pos (hexp _) (hexp _)
    (fun i ω ↦ (continuous_deflated_min hc i ω).isCadlag)
    (fun i ↦ isLocallyBounded_of_continuous (M.stronglyAdapted_priceGain T i) (h i)) hne

end Market

end MathFinLib
