/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Choice.Utility.MarketUtilityDuality
public import MathFinLib.Choice.Utility.RobustUtilityMinimax

/-!
# Robust utility maximisation in incomplete markets

An investor with the wealth `x > 0` chooses a strategy with the terminal gain `k`. The investor
does not trust one model but considers a set `𝒬` of priors `Q ≪ P` possible, and wants to make the
worst expected utility `inf_{Q ∈ 𝒬} E_Q[U(x + k)]` as large as possible, over all gains with
`x + k ≥ 0`. This is the problem of Schied and Wu.

* **From the market to a dual pair.** As in `Choice/Utility/MarketUtilityDuality`, only superhedging
  duality is used (`IsSuperhedgingPair`). The robust problem of the market is then the robust
  problem of the dual pair (`IsSuperhedgingPair.robustGainUtilityValue_eq`), and the results of
  `Choice/Utility/RobustUtilityMinimax` apply.
* **The value under one prior.** `u_Q(x) = sup E_Q[U(x + k)]` is the value `robustGainUtilityValue`
  for the one-element set `{Q}`. The condition `x + k ≥ 0` is meant `P`-almost surely also here: a
  prior with more null sets than `P` may allow more gains than `P` (Schied and Wu, Example 2.5, use
  such a prior). If `Q` is equivalent to `P`, then `u_Q` is the utility value `gainUtilityValue Q U
  K` of the market under `Q`.
* **The dual value** at `y` is `v(y) = inf_Q v_Q(y)` over the priors `Q` equivalent to `P`. Here
  `v_Q` is the dual value of Kramkov and Schachermayer in the market under `Q`: the infimum of
  `E_Q[V(y Y)]` over the smallest convex, solid and closed set which contains the densities of the
  pricing laws with respect to `Q`.

The theorems for continuous prices and for prices with jumps say: some prior is least favourable,
that is, `u(x) = u_Q(x)` for a `Q ∈ 𝒬`. The value `u(x)` is the infimum of the values `u_Q(x)` over
all priors, and also over the equivalent ones. It is finite and concave, `u(x) = inf (v(y) + x y)`,
and `v(y) = sup (u(x) - x y)` where `v(y)` is finite. The condition `AE(U) < 1` on the asymptotic
elasticity is used only to show that `v` is finite everywhere.

**Differences from the paper.** Schied and Wu treat semimartingale prices, and write the dual value
with processes `Y` for which `X Y` is a supermartingale for all wealth processes `X`. Here the dual
sets are bipolars, and processes do not occur. Their Theorem 2.2 states `v(y) = sup (u(x) - x y)`
for all `y > 0`, also without a condition on the asymptotic elasticity. Here this is proved for the
`y` with `v(y) < ∞`, and for all `y` if `v` is replaced by the infimum over all priors
(`IsSuperhedgingPair.robustDualValue_eq_iSup`). The least favourable prior is in their Theorem 2.6,
where the dual values are assumed finite.

These parts of the paper are not treated: that some wealth attains the robust value and its
description by the dual optimiser (Theorem 2.6), the uniqueness of the dual optimiser (Corollary
2.4), the derivatives of `u` and `v` and their limits, and Corollary 2.7.

## Main results

* `IsSuperhedgingPair.exists_robustGainUtilityValue_eq`,
  `IsSuperhedgingPair.robustGainUtilityValue_eq_iInf`: the least favourable prior and minimax.
* `IsSuperhedgingPair.exists_robustGainUtilityValue_range_eq`: for finitely many models, one mixture
  is least favourable.
* `IsSuperhedgingPair.robustDualValue_eq_iSup`: the dual value over all priors is the conjugate of
  the robust value.
* `erealIntegral_eq_robustGainUtilityValue_singleton`: a gain which attains the robust value is
  optimal under every least favourable prior.
* `IsSuperhedgingPair.robust_duality`: all results for one market.
* `robust_duality_localizedGains`: the theorem for continuous prices.
* `robust_duality_admissibleGains`: the theorem for locally bounded prices with jumps.

## References

* [A. Schied and C.-T. Wu, *Duality theory for optimal investments under model
  uncertainty*][SchiedWu2005], Theorems 2.2 and 2.6, Example 2.5
* [D. Kramkov and W. Schachermayer, *The asymptotic elasticity of utility functions and optimal
  investment in incomplete markets*][KramkovSchachermayer1999]

## Tags

robust utility maximisation, model uncertainty, ambiguity, multiple priors, least favourable
measure, incomplete market, equivalent local martingale measure, superhedging, duality,
MSC 91G10, MSC 91B16, MSC 91B06, MSC 60G44, JEL G11, JEL D81
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {K : Set (Ω → ℝ)}
  {𝒬 𝓜 : Set (Measure Ω)} {U : ℝ → ℝ} {x y : ℝ}

/-- For one prior equivalent to `P` the robust utility value is the utility value under this
prior. -/
theorem robustGainUtilityValue_singleton (hQP : Q ≪ P) (hPQ : P ≪ Q) (U : ℝ → ℝ)
    (K : Set (Ω → ℝ)) (x : ℝ) : robustGainUtilityValue P {Q} U K x = gainUtilityValue Q U K x := by
  have h (k : Ω → ℝ) : (∀ᵐ ω ∂P, 0 ≤ x + k ω) ↔ ∀ᵐ ω ∂Q, 0 ≤ x + k ω :=
    ⟨fun h ↦ hQP.ae_le h, fun h ↦ hPQ.ae_le h⟩
  simp only [robustGainUtilityValue, gainUtilityValue, iInf_singleton, h]

/-- **A gain which attains the robust value is optimal under every least favourable prior.** If `Q`
is a prior under which the largest expected utility equals the robust value, and the gain `k`
attains the robust value, then `k` attains the largest expected utility under `Q`. -/
theorem erealIntegral_eq_robustGainUtilityValue_singleton {k : Ω → ℝ} (hQ : Q ∈ 𝒬) (hk : k ∈ K)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ x + k ω)
    (hQx : robustGainUtilityValue P 𝒬 U K x = robustGainUtilityValue P {Q} U K x)
    (hopt : ⨅ R ∈ 𝒬, erealIntegral R (fun ω ↦ extendedUtility U (x + k ω)) =
      robustGainUtilityValue P 𝒬 U K x) :
    erealIntegral Q (fun ω ↦ extendedUtility U (x + k ω)) =
      robustGainUtilityValue P {Q} U K x := by
  refine le_antisymm ?_ (hQx ▸ hopt ▸ iInf₂_le Q hQ)
  exact le_iSup₂_of_le k ⟨hk, h0⟩ (by rw [iInf_singleton])

/-- The polar of the densities of a set of finite measures `R ≪ P` depends on `P` only through its
null sets. -/
theorem polarL0_lawDensities_congr_measure [SigmaFinite P] [SigmaFinite Q] (hQP : Q ≪ P)
    (hPQ : P ≪ Q) (h𝓜 : ∀ R ∈ 𝓜, IsFiniteMeasure R ∧ R ≪ P) :
    polarL0 Q (lawDensities Q 𝓜) = polarL0 P (lawDensities P 𝓜) := by
  ext X
  rw [mem_polarL0_lawDensities_iff h𝓜,
    mem_polarL0_lawDensities_iff fun R hR ↦ ⟨(h𝓜 R hR).1, (h𝓜 R hR).2.trans hPQ⟩,
    (nonnegL0_mono_ac hPQ).antisymm (nonnegL0_mono_ac hQP)]

namespace IsSuperhedgingPair

section Value

variable [SigmaFinite P] (h : IsSuperhedgingPair P K 𝓜)
include h

/-- The utility value of the market under an equivalent prior is the primal value for this
prior. -/
theorem gainUtilityValue_eq_of_equivalent (hQP : Q ≪ P) (hPQ : P ≪ Q) (hU : IsInadaUtility U)
    (hx : 0 < x) :
    gainUtilityValue Q U K x = primalUtilityValue Q U (polarL0 P (lawDensities P 𝓜)) x := by
  rw [← robustGainUtilityValue_singleton hQP hPQ, h.robustGainUtilityValue_singleton_eq hQP hU hx]

/-- The polar of the densities of the pricing laws depends on the reference measure only through its
null sets. -/
theorem polarL0_lawDensities_eq [SigmaFinite Q] (hQP : Q ≪ P) (hPQ : P ≪ Q) :
    polarL0 Q (lawDensities Q 𝓜) = polarL0 P (lawDensities P 𝓜) :=
  polarL0_lawDensities_congr_measure hQP hPQ fun R hR ↦
    ⟨have := (h.isEquivProbMeasure R hR).isProb; inferInstance, (h.isEquivProbMeasure R hR).ac⟩

end Value

section Duality

variable [IsProbabilityMeasure P] (h : IsSuperhedgingPair P K 𝓜) (h𝒬 : IsPriorSet P 𝒬)
  (hU : IsInadaUtility U)
include h h𝒬 hU

/-- **A least favourable prior exists in the market**: for some `Q ∈ 𝒬`, the robust utility value at
`x` is the value under `Q`. No finiteness and no condition on the asymptotic elasticity is
assumed. -/
theorem exists_robustGainUtilityValue_eq (hx : 0 < x) :
    ∃ Q ∈ 𝒬, robustGainUtilityValue P 𝒬 U K x = robustGainUtilityValue P {Q} U K x := by
  obtain ⟨Q, hQ, heq⟩ := h𝒬.exists_robustUtilityValue_eq h.isUtilityDualPair hU hx
  refine ⟨Q, hQ, ?_⟩
  rw [h.robustGainUtilityValue_eq h𝒬.absolutelyContinuous hU hx, heq,
    h.robustGainUtilityValue_singleton_eq (h𝒬.absolutelyContinuous Q hQ) hU hx]

/-- **Minimax in the market**: the robust utility value is the infimum of the values under the
priors. -/
theorem robustGainUtilityValue_eq_iInf (hx : 0 < x) :
    robustGainUtilityValue P 𝒬 U K x = ⨅ Q ∈ 𝒬, robustGainUtilityValue P {Q} U K x := by
  rw [h.robustGainUtilityValue_eq h𝒬.absolutelyContinuous hU hx,
    h𝒬.robustUtilityValue_eq_iInf_primalUtilityValue h.isUtilityDualPair hU hx]
  exact biInf_congr fun Q hQ ↦
    (h.robustGainUtilityValue_singleton_eq (h𝒬.absolutelyContinuous Q hQ) hU hx).symm

/-- **The dual value over all priors is the conjugate of the robust utility value**, at every
`y > 0`. No finiteness and no condition on the asymptotic elasticity is assumed. -/
theorem robustDualValue_eq_iSup (hy : 0 < y) :
    robustDualValue 𝒬 U (polarL0 P (lawDensities P 𝓜)) y =
      ⨆ x ∈ Ioi (0 : ℝ), (robustGainUtilityValue P 𝒬 U K x - ((x * y : ℝ) : EReal)) := by
  rw [h𝒬.robustDualValue_eq_iSup h.isUtilityDualPair hU hy]
  exact biSup_congr fun x hx ↦ by
    rw [h.robustGainUtilityValue_eq h𝒬.absolutelyContinuous hU hx]

/-- If the utility value of the market is finite under some prior equivalent to `P` and for some
initial wealth, then the robust utility value is the infimum of the utility values under the priors
equivalent to `P`. -/
theorem robustGainUtilityValue_eq_iInf_equivalent
    (hfin : ∃ Q ∈ 𝒬, P ≪ Q ∧ ∃ x, 0 < x ∧ gainUtilityValue Q U K x < ⊤) (hx : 0 < x) :
    robustGainUtilityValue P 𝒬 U K x =
      ⨅ Q ∈ {Q | Q ∈ 𝒬 ∧ P ≪ Q}, gainUtilityValue Q U K x := by
  obtain ⟨Q₀, hQ₀, hPQ₀, z, hz, hlt⟩ := hfin
  rw [h.gainUtilityValue_eq_of_equivalent (h𝒬.absolutelyContinuous Q₀ hQ₀) hPQ₀ hU hz] at hlt
  rw [h.robustGainUtilityValue_eq h𝒬.absolutelyContinuous hU hx,
    h𝒬.robustUtilityValue_eq_iInf_equivalent h.isUtilityDualPair hU
      ⟨Q₀, hQ₀, hPQ₀, z, hz, hlt⟩ hx]
  exact biInf_congr fun Q hQ ↦
    (h.gainUtilityValue_eq_of_equivalent (h𝒬.absolutelyContinuous Q hQ.1) hQ.2 hU hx).symm

/-- **Robust utility maximisation under superhedging duality.** Let superhedging duality hold for
the gains `K` and the pricing laws `𝓜`, let `𝒬` be a set of priors for `P`, and let `U` be an Inada
utility. Let the utility value of the market be finite under some prior equivalent to `P` for some
initial wealth. Let `u` be the robust utility value. Let `v(y)` be the infimum, over the priors `Q`
equivalent to `P`, of the dual values under `Q`; the dual set under `Q` is the smallest convex,
solid and closed set of random variables which contains the densities of the pricing laws with
respect to `Q`. Then

* for each `x > 0` some prior is least favourable: `u(x)` is the value under this prior,
* `u(x)` is finite and at least `U(x)`. It is the infimum of the values under the priors, and also
  under those equivalent to `P`,
* `u` is concave,
* `u(x) = inf_{y > 0} (v(y) + x y)` for `x > 0`, and `v(y) = sup_{x > 0} (u(x) - x y)` for all
  `y > 0` with `v(y) < ∞`. The value `v(y)` is never `-∞`, and it is finite for all `y > 0` if the
  asymptotic elasticity of `U` is below one.

With the infimum over all priors in place of `v` the second formula holds for all `y > 0`
(`robustDualValue_eq_iSup`). -/
theorem robust_duality (hfin : ∃ Q ∈ 𝒬, P ≪ Q ∧ ∃ x, 0 < x ∧ gainUtilityValue Q U K x < ⊤)
    {u v : ℝ → EReal} (hu : u = robustGainUtilityValue P 𝒬 U K)
    (hv : v = fun y ↦ ⨅ Q ∈ {Q | Q ∈ 𝒬 ∧ P ≪ Q},
      dualUtilityValue Q U (polarL0 Q (polarL0 Q (lawDensities Q 𝓜))) y) :
    (∀ x, 0 < x → (∃ Q ∈ 𝒬, u x = robustGainUtilityValue P {Q} U K x) ∧
      u x = ⨅ Q ∈ 𝒬, robustGainUtilityValue P {Q} U K x ∧
      u x = ⨅ Q ∈ {Q | Q ∈ 𝒬 ∧ P ≪ Q}, gainUtilityValue Q U K x ∧
      U x ≤ u x ∧ u x < ⊤ ∧ u x = ⨅ y ∈ Ioi (0 : ℝ), (v y + ((x * y : ℝ) : EReal))) ∧
    ConcaveOn ℝ (Ioi 0) (fun x ↦ (u x).toReal) ∧
    ∀ y, 0 < y → ⊥ < v y ∧ (asymptoticElasticity U < 1 → v y < ⊤) ∧
      (v y < ⊤ → v y = ⨆ x ∈ Ioi (0 : ℝ), (u x - ((x * y : ℝ) : EReal))) := by
  have hCD := h.isUtilityDualPair
  obtain ⟨Q₀, hQ₀, hPQ₀, z, hz, hlt⟩ := id hfin
  have hQ₀P := h𝒬.absolutelyContinuous Q₀ hQ₀
  have := h𝒬.isProbabilityMeasure Q₀ hQ₀
  rw [h.gainUtilityValue_eq_of_equivalent hQ₀P hPQ₀ hU hz] at hlt
  have hv' (y : ℝ) : v y = ⨅ Q ∈ {Q | Q ∈ 𝒬 ∧ P ≪ Q},
      dualUtilityValue Q U (polarL0 Q (polarL0 P (lawDensities P 𝓜))) y := by
    rw [hv]
    refine biInf_congr fun Q hQ ↦ ?_
    have := h𝒬.isProbabilityMeasure Q hQ.1
    rw [h.polarL0_lawDensities_eq (h𝒬.absolutelyContinuous Q hQ.1) hQ.2]
  have hu' (x : ℝ) (hx : 0 < x) :
      u x = robustUtilityValue 𝒬 U (polarL0 P (lawDensities P 𝓜)) x := by
    rw [hu, h.robustGainUtilityValue_eq h𝒬.absolutelyContinuous hU hx]
  have htop (x : ℝ) (hx : 0 < x) :
      robustUtilityValue 𝒬 U (polarL0 P (lawDensities P 𝓜)) x < ⊤ :=
    (robustUtilityValue_le hQ₀ U _ x).trans_lt
      ((hCD.of_equivalent hQ₀P hPQ₀).primalUtilityValue_lt_top hU ⟨z, hz, hlt⟩ hx)
  refine ⟨fun x hx ↦ ⟨hu ▸ h.exists_robustGainUtilityValue_eq h𝒬 hU hx,
    hu ▸ h.robustGainUtilityValue_eq_iInf h𝒬 hU hx,
    hu ▸ h.robustGainUtilityValue_eq_iInf_equivalent h𝒬 hU hfin hx, ?_, ?_, ?_⟩,
    (h𝒬.concaveOn_robustUtilityValue hCD hU ⟨z, hz, htop z hz⟩).congr fun x hx ↦
      congrArg EReal.toReal (hu' x hx).symm, fun y hy ↦ ⟨?_, fun hAE ↦ ?_, fun hvy ↦ ?_⟩⟩
  · rw [hu' x hx]
    exact h𝒬.coe_le_robustUtilityValue hCD.one_mem hx
  · rw [hu' x hx]
    exact htop x hx
  · simp only [hv']
    rw [hu' x hx]
    exact h𝒬.robustUtilityValue_eq_iInf_dualUtilityValue_equivalent hCD hU
      ⟨Q₀, hQ₀, hPQ₀, z, hz, hlt⟩ hx
  · rw [hv']
    exact (h𝒬.bot_lt_robustDualValue hCD hy).trans_le
      (le_iInf₂ fun Q hQ ↦ robustDualValue_le hQ.1 U _ y)
  · rw [hv']
    exact (iInf₂_le Q₀ ⟨hQ₀, hPQ₀⟩).trans_lt
      ((hCD.of_equivalent hQ₀P hPQ₀).dualUtilityValue_lt_top hU hAE ⟨z, hz, hlt⟩ hy)
  · rw [hv'] at hvy ⊢
    obtain ⟨Q, hQ, hQy⟩ := by simpa only [iInf_lt_iff] using hvy
    rw [← h𝒬.robustDualValue_eq_iInf_equivalent hCD hU ⟨Q, hQ.1, hQ.2, hQy⟩ hy,
      h𝒬.robustDualValue_eq_iSup hCD hU hy]
    exact biSup_congr fun x hx ↦ by rw [hu' x hx]

omit h𝒬 in
/-- **Finitely many models in the market.** Let `R i` be finitely many probability measures
`R i ≪ P` such that an event which is null under all of them is null under `P`. The robust utility
value for these models is the value under one of their mixtures. -/
theorem exists_robustGainUtilityValue_range_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {R : ι → Measure Ω} (hR : ∀ i, IsProbabilityMeasure (R i)) (hRP : ∀ i, R i ≪ P)
    (hnull : ∀ A, MeasurableSet A → (∀ i, R i A = 0) → P A = 0) (hx : 0 < x) :
    ∃ Q ∈ mixtureSet R,
      robustGainUtilityValue P (range R) U K x = robustGainUtilityValue P {Q} U K x := by
  obtain ⟨Q, hQ, heq⟩ :=
    h.exists_robustGainUtilityValue_eq (isPriorSet_mixtureSet hR hRP hnull) hU hx
  refine ⟨Q, hQ, heq ▸ ?_⟩
  simp only [robustGainUtilityValue, iInf_erealIntegral_mixtureSet]

end Duality

end IsSuperhedgingPair

/-! ### Markets in continuous time -/

section Continuous

variable {I J : Type*} [ConditionallyCompleteLinearOrderBot I] [OrderTop I] [TopologicalSpace I]
  [OrderTopology I] [SecondCountableTopology I] [DenselyOrdered I] {𝓕 : Filtration I mΩ}
  {S : J → I → Ω → ℝ} [IsProbabilityMeasure P]

/-- **Robust utility maximisation for continuous prices** (Schied and Wu). Let `S` be any family of
continuous adapted prices with at least one equivalent local martingale law. Let the investor's
doubt be a set `𝒬` of priors for `P`: a convex set of probability measures `Q ≪ P` with densities
closed under almost sure limits, one of them equivalent to `P`. Let `U` be an Inada utility. Let the
largest expected utility of terminal wealth be finite under some prior equivalent to `P` for some
initial wealth. The gains `K` are the final values of the admissible gains, that is, of the limits
of localized simple gains that are bounded below. Let `u(x) = sup_k inf_{Q ∈ 𝒬} E_Q[U(x + k)]` over
the `k ∈ K` with `x + k ≥ 0`. Let `v(y)` be the infimum, over the priors `Q` equivalent to `P`, of
the dual values under `Q`; the dual set under `Q` is the smallest convex, solid and closed set of
random variables which contains the densities of the equivalent local martingale laws with respect
to `Q`. Then

* for each `x > 0` some prior is least favourable: `u(x)` is the value under this prior,
* `u(x)` is finite and at least `U(x)`. It is the infimum of the values under the priors, and also
  under those equivalent to `P`,
* `u` is concave, and `u(x) = inf_{y > 0} (v(y) + x y)`,
* `v(y) = sup_{x > 0} (u(x) - x y)` for all `y > 0` with `v(y) < ∞`. This is so for all `y > 0` if
  the asymptotic elasticity of `U` is below one. -/
theorem robust_duality_localizedGains (ha : ∀ j, StronglyAdapted 𝓕 (S j))
    (hc : ∀ j ω, Continuous fun t ↦ S j t ω) (hne : (localMartingaleLaws 𝓕 P S).Nonempty)
    (h𝒬 : IsPriorSet P 𝒬) (hU : IsInadaUtility U) {K : Set (Ω → ℝ)}
    (hK : K = {k | ∃ G, ProbabilityTheory.IsAdmissibleGain 𝓕 P (localizedGains 𝓕 S) G ∧ k = G ⊤})
    (hfin : ∃ Q ∈ 𝒬, P ≪ Q ∧ ∃ x, 0 < x ∧ gainUtilityValue Q U K x < ⊤) {u v : ℝ → EReal}
    (hu : u = robustGainUtilityValue P 𝒬 U K)
    (hv : v = fun y ↦ ⨅ Q ∈ {Q | Q ∈ 𝒬 ∧ P ≪ Q}, dualUtilityValue Q U
      (polarL0 Q (polarL0 Q (lawDensities Q (localMartingaleLaws 𝓕 P S)))) y) :
    (∀ x, 0 < x → (∃ Q ∈ 𝒬, u x = robustGainUtilityValue P {Q} U K x) ∧
      u x = ⨅ Q ∈ 𝒬, robustGainUtilityValue P {Q} U K x ∧
      u x = ⨅ Q ∈ {Q | Q ∈ 𝒬 ∧ P ≪ Q}, gainUtilityValue Q U K x ∧
      U x ≤ u x ∧ u x < ⊤ ∧ u x = ⨅ y ∈ Ioi (0 : ℝ), (v y + ((x * y : ℝ) : EReal))) ∧
    ConcaveOn ℝ (Ioi 0) (fun x ↦ (u x).toReal) ∧
    ∀ y, 0 < y → ⊥ < v y ∧ (asymptoticElasticity U < 1 → v y < ⊤) ∧
      (v y < ⊤ → v y = ⨆ x ∈ Ioi (0 : ℝ), (u x - ((x * y : ℝ) : EReal))) := by
  subst hK
  have h := isSuperhedgingPair_localizedGains ha hc hne
  exact h.robust_duality h𝒬 hU hfin hu hv

end Continuous

section Jumps

variable {ι : Type*} [Fintype ι] {𝓕 : Filtration ℝ≥0 mΩ} {S : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  [IsProbabilityMeasure P] [𝓕.IsComplete P]

/-- **Robust utility maximisation for prices with jumps.** Let the prices `S i` of finitely many
assets be integrators, locally bounded and possibly with jumps, on a probability space with a
complete filtration. Let the increments of the prices on `[0, T]` have at least one equivalent local
martingale law. Let `𝒬`, `U` and the finiteness condition be as in `robust_duality_localizedGains`,
and let the gains be the admissible final gains on `[0, T]`. Then the conclusions of that theorem
hold. -/
theorem robust_duality_admissibleGains (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω))
    (hne : (localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω).Nonempty)
    (h𝒬 : IsPriorSet P 𝒬) (hU : IsInadaUtility U) {K : Set (Ω → ℝ)}
    (hK : K = admissibleGains 𝓕 P S T)
    (hfin : ∃ Q ∈ 𝒬, P ≪ Q ∧ ∃ x, 0 < x ∧ gainUtilityValue Q U K x < ⊤) {u v : ℝ → EReal}
    (hu : u = robustGainUtilityValue P 𝒬 U K)
    (hv : v = fun y ↦ ⨅ Q ∈ {Q | Q ∈ 𝒬 ∧ P ≪ Q}, dualUtilityValue Q U
      (polarL0 Q (polarL0 Q (lawDensities Q
        (localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω)))) y) :
    (∀ x, 0 < x → (∃ Q ∈ 𝒬, u x = robustGainUtilityValue P {Q} U K x) ∧
      u x = ⨅ Q ∈ 𝒬, robustGainUtilityValue P {Q} U K x ∧
      u x = ⨅ Q ∈ {Q | Q ∈ 𝒬 ∧ P ≪ Q}, gainUtilityValue Q U K x ∧
      U x ≤ u x ∧ u x < ⊤ ∧ u x = ⨅ y ∈ Ioi (0 : ℝ), (v y + ((x * y : ℝ) : EReal))) ∧
    ConcaveOn ℝ (Ioi 0) (fun x ↦ (u x).toReal) ∧
    ∀ y, 0 < y → ⊥ < v y ∧ (asymptoticElasticity U < 1 → v y < ⊤) ∧
      (v y < ⊤ → v y = ⨆ x ∈ Ioi (0 : ℝ), (u x - ((x * y : ℝ) : EReal))) := by
  subst hK
  have h := isSuperhedgingPair_admissibleGains hS hb hne
  exact h.robust_duality h𝒬 hU hfin hu hv

end Jumps

end MathFinLib
