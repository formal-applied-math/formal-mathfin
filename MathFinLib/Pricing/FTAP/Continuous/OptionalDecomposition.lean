/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.IntegralCompleteness
public import MathFinLib.Pricing.FTAP.Continuous.OptionalDecompositionJumps
public import MathFinLib.Probability.Martingales.FiniteVariationLocalMartingale

import MathFinLib.Probability.Martingales.Semimartingale.LeftPointSums

/-!
# The optional decomposition for continuous prices

Let continuous prices have an equivalent local martingale law. A process `V` which is a
supermartingale under every such law is financed by trading: `V = V 0 + ∫ H dS - C`, with one
predictable `H` and one increasing process `C` of cumulative consumption, the same for all laws.
Conversely every such process, bounded below and integrable at `0`, is a supermartingale under all
the laws. This is a case of the theorem for prices with jumps
(`Market.forall_supermartingale_localPricingLaws_iff_exists_optionalDecomposition`), since the gains
of continuous prices are locally bounded.

For continuous prices the decomposition also determines `∫ H dS` and `C`, because a continuous local
martingale of finite variation is constant. With jumps this is false in general. The process `C` is
adapted and in general not predictable, unlike the compensator of the Doob–Meyer decomposition. For
example `V` can fall from `1` to `0` at an exponential time independent of the prices, and then `C`
jumps at that time (not proved here).

The law of the market is a probability, and the filtration is complete for it. The filtration need
not be right-continuous. The market has finitely many assets. The prices themselves need not be
bounded.

## Main results

* `MathFinLib.Market.forall_supermartingale_iff_exists_optionalDecomposition`: the decomposition for
  continuous prices, in both directions.
* `MathFinLib.Market.optionalDecomposition_unique`: the decomposition is unique.

## References

* [D. O. Kramkov, *Optional decomposition of supermartingales and hedging contingent claims in
  incomplete security markets*][Kramkov1996], Theorem 2.1, and Lemma 2.1 for the uniqueness
* [H. Föllmer and Yu. M. Kabanov, *Optional decomposition and Lagrange
  multipliers*][FollmerKabanov1998]
* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §7.2, for the theorem in discrete time

## Tags

optional decomposition, supermartingale, superhedging, consumption, equivalent local martingale
measure, vector stochastic integral, JEL G13, MSC 60G44, MSC 60H05, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MathFinLib.Market

variable {ι Ω : Type*} [Fintype ι] {m : MeasurableSpace Ω} {M : Market ι Ω} {T : ℝ≥0}
  [IsProbabilityMeasure M.P] [M.𝓕.IsComplete M.P] {V : ℝ≥0 → Ω → ℝ}

/-- **The optional decomposition theorem for continuous prices.** Let the deflated prices be
continuous on `[0, T]` and have a local pricing law, and let `V` be adapted and right-continuous,
and bounded below on `[0, T]`, for instance nonnegative. Then `V` is a supermartingale up to `T`
under every local pricing law if and only if `V 0` is integrable under each of them and almost
surely `V t = V 0 + Y t - C t` for all `t ≤ T`, where `Y = ∫ H dS` for a predictable `H`, and `C`
is adapted, increasing, right-continuous and `0` at the time `0`. The same `H` and `C` serve for
all the laws, and `H` need not be locally bounded. -/
theorem forall_supermartingale_iff_exists_optionalDecomposition
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))
    (hQ : (M.localPricingLaws T).Nonempty) (ha : StronglyAdapted M.𝓕 V)
    (hr : ∀ ω, IsRightContinuous (V · ω)) {b : ℝ} (hb : ∀ t ≤ T, ∀ᵐ ω ∂M.P, b ≤ V t ω) :
    (∀ Q ∈ M.localPricingLaws T, Supermartingale (fun t ↦ V (min t T)) M.𝓕 Q) ↔
      (∀ Q ∈ M.localPricingLaws T, Integrable (V 0) Q) ∧
      ∃ (H : ι → ℝ≥0 × Ω → ℝ) (Y C : ℝ≥0 → Ω → ℝ),
        IsVectorIntegral M.𝓕 M.P (M.priceGain T) H Y ∧ IsCadlagIncreasing M.𝓕 C ∧
        ∀ᵐ ω ∂M.P, ∀ t ≤ T, V t ω = V 0 ω + Y t ω - C t ω :=
  forall_supermartingale_localPricingLaws_iff_exists_optionalDecomposition
    (fun i ω ↦ (continuous_deflated_min hc i ω).isCadlag)
    (fun i ↦ isLocallyBounded_of_continuous (M.stronglyAdapted_priceGain T i)
      fun ω ↦ continuous_priceGain (continuous_deflated_min hc i ω)) hQ ha hr hb

/-- Up to `T`, an integral against continuous prices is almost surely equal to an adapted local
martingale with continuous paths from `0`. -/
private theorem exists_continuous_version_of_isVectorIntegral
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))
    {Q : Measure Ω} (hQ : Q ∈ M.localPricingLaws T) {H : ι → ℝ≥0 × Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsVectorIntegral M.𝓕 M.P (M.priceGain T) H Y) :
    ∃ Z : ℝ≥0 → Ω → ℝ, IsLocalMartingale Z M.𝓕 Q ∧ StronglyAdapted M.𝓕 Z ∧
      (∀ ω, Continuous (Z · ω)) ∧ (∀ ω, Z 0 ω = 0) ∧ ∀ᵐ ω ∂Q, ∀ t, Z t ω = Y (min t T) ω := by
  have := hQ.1.isProb
  have := isComplete_of_mem_localPricingLaws hQ
  have hYT := hY.stoppedProcess (isStoppingTime_const M.𝓕 T)
  rw [stoppedProcess_coe_const] at hYT
  obtain ⟨Z, hZa, hZ, hYZ⟩ := exists_stronglyAdapted_forall_of_ae (P := Q) hYT.adapted
    (p := fun g ↦ Continuous g ∧ g 0 = 0) (c := fun _ ↦ 0) ⟨continuous_const, rfl⟩ (by
      filter_upwards [hQ.1.ac.ae_le hYT.zero_ae_eq, hQ.1.ac.ae_le (hYT.ae_continuous
        fun i ↦ .of_forall fun ω ↦ continuous_priceGain (continuous_deflated_min hc i ω))]
        with ω h1 h2 using ⟨h2, h1⟩)
  exact ⟨Z, isLocalMartingale_congr_ae (isLocalMartingale_of_isVectorIntegral hc hQ hYT) hZa
    (fun ω ↦ (hZ ω).1.isCadlag) (hYZ.mono fun _ h ↦ h), hZa, fun ω ↦ (hZ ω).1,
    fun ω ↦ (hZ ω).2, hYZ.mono fun ω h t ↦ (h t).symm⟩

/-- **The optional decomposition is unique**: for continuous prices with a local pricing law, a
process determines the gain `Y` and the consumption `C` up to `T`. The strategies `H` need not
agree, since assets may be redundant. -/
theorem optionalDecomposition_unique
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))
    (hQ : (M.localPricingLaws T).Nonempty) {H H' : ι → ℝ≥0 × Ω → ℝ} {Y Y' C C' : ℝ≥0 → Ω → ℝ}
    (hY : IsVectorIntegral M.𝓕 M.P (M.priceGain T) H Y)
    (hY' : IsVectorIntegral M.𝓕 M.P (M.priceGain T) H' Y')
    (hC : IsCadlagIncreasing M.𝓕 C) (hC' : IsCadlagIncreasing M.𝓕 C')
    (h : ∀ᵐ ω ∂M.P, ∀ t ≤ T, Y t ω - C t ω = Y' t ω - C' t ω) :
    ∀ᵐ ω ∂M.P, ∀ t ≤ T, Y t ω = Y' t ω ∧ C t ω = C' t ω := by
  obtain ⟨Q, hQ⟩ := hQ
  have := hQ.1.isProb
  have := isComplete_of_mem_localPricingLaws hQ
  obtain ⟨Z, hZ, hZa, hZc, hZ0, hZY⟩ := exists_continuous_version_of_isVectorIntegral hc hQ hY
  obtain ⟨Z', hZ', hZa', hZc', hZ0', hZY'⟩ :=
    exists_continuous_version_of_isVectorIntegral hc hQ hY'
  have hv {C : ℝ≥0 → Ω → ℝ} (hC : IsCadlagIncreasing M.𝓕 C) (ω : Ω) :
      LocallyBoundedVariationOn (fun t ↦ C (min t T) ω) univ :=
    (((hC.mono ω).comp fun _ _ h ↦ min_le_min_right T h).monotoneOn univ).locallyBoundedVariationOn
  refine hQ.1.ac'.ae_le ?_
  filter_upwards [hZY, hZY', ae_forall_eq_of_decomposition hZ hZ' hZa hZa' hZc hZc' hZ0 hZ0'
    (A := fun t ↦ C' (min t T)) (A' := fun t ↦ C (min t T)) (.of_forall (hv hC'))
    (.of_forall (hv hC)) (by
      filter_upwards [hZY, hZY', hQ.1.ac.ae_le h] with ω h1 h2 h3 t
      linarith [h1 t, h2 t, h3 _ (min_le_right t T)])] with ω h1 h2 h3 t ht
  obtain ⟨h4, h5⟩ := h3 t
  rw [h1, h2, min_eq_left ht] at h4
  rw [min_eq_left ht] at h5
  exact ⟨h4, h5.symm⟩

end MathFinLib.Market
