/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Choice.Utility.UtilityDualityOptimisers
public import MathFinLib.Pricing.FTAP.SuperhedgingPolar

/-!
# Utility maximisation in incomplete markets

An investor with the wealth `x > 0` and an Inada utility `U` chooses a strategy with the terminal
gain `k` and wants to make `E[U(x + k)]` as large as possible, over all `k` with `x + k ≥ 0`. The
theorem of Kramkov and Schachermayer solves this problem in an incomplete market by duality with
the equivalent local martingale laws.

* **From the market to a dual pair.** The only fact about the market which is used is superhedging
  duality: a nonnegative claim is dominated by the capital `x` and a gain if and only if its mean is
  at most `x` under each pricing law (`IsSuperhedgingPair`). Then the claims which the capital `1`
  can dominate are the polar of the densities of the pricing laws, and the utility problem of the
  market is the primal problem of `Choice/Utility/UtilityDuality`. The dual set `D` is the bipolar
  of the densities, that is the smallest convex, solid and closed set which contains them. It also
  contains random variables with a mean below one.
* **The result.** If `AE(U) < 1` and the largest expected utility `u` is finite somewhere, then for
  each `x > 0` the optimal wealth exists and is unique. It is `I(y Y)`, where `y = u'(x)`, `Y` is
  the unique minimiser of `E[V(y Y)]` over `D`, `V` is the conjugate of `U`, and `I` is the inverse
  of `U'`. The expected product of the optimal wealth and `y Y` is `x y`. In place of `AE(U) < 1` it
  is enough that the dual value is finite everywhere.
* **Markets.** The superhedging pairs of the library are in `Pricing/FTAP/SuperhedgingPolar`:
  finitely many assets and dates on any probability space, any family of continuous prices, and
  finitely many prices with jumps which are integrators. The theorem is written out for the last
  two.

The dual optimiser `Y` need not be the density of a law. The strategy itself need not be unique, for
example if an asset is redundant; only its terminal gain is.

**Differences from the paper.** Kramkov and Schachermayer define `D` by the final values of
supermartingale deflators and prove that it is the bipolar of the densities. Here `D` is the
bipolar, and deflators do not occur. So the dual optimiser is a random variable and not a process,
and the martingale property of its product with the optimal wealth is not stated. Two further parts
of the paper are not proved: the dual value as an infimum over the densities themselves, and the
bound for the asymptotic elasticity of the primal value.

## Main definitions

* `gainUtilityValue`: the largest expected utility of terminal wealth.
* `robustGainUtilityValue`: the largest worst-case expected utility over a set of measures.

## Main results

* `IsSuperhedgingPair.robustGainUtilityValue_eq`, `IsSuperhedgingPair.gainUtilityValue_eq`: the
  utility problem of the market is that of a dual pair, for a set of measures and for one.
* `IsSuperhedgingPair.exists_optimal_gain`: the optimal wealth and the dual optimiser.
* `exists_optimal_localizedGain`: the theorem of Kramkov and Schachermayer for continuous prices.
* `exists_optimal_admissibleGain`: the theorem for locally bounded prices with jumps.

## References

* [D. Kramkov and W. Schachermayer, *The asymptotic elasticity of utility functions and optimal
  investment in incomplete markets*][KramkovSchachermayer1999], Theorems 2.1 and 2.2
* [D. Kramkov and W. Schachermayer, *Necessary and sufficient conditions in the problem of optimal
  investment in incomplete markets*][KramkovSchachermayer2003]

## Tags

utility maximisation, incomplete market, optimal terminal wealth, asymptotic elasticity, duality,
equivalent local martingale measure, superhedging, MSC 91G10, MSC 91B16, MSC 60G44, JEL G11,
JEL D81
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {K : Set (Ω → ℝ)}
  {𝒬 𝒮 : Set (Measure Ω)} {Q : Measure Ω} {U : ℝ → ℝ} {X : Ω → ℝ} {x y : ℝ}

/-- The largest expected utility of terminal wealth from the initial wealth `x`, if `K` is the set
of terminal gains: `sup E[U(x + k)]` over the gains `k ∈ K` with `x + k ≥ 0` almost surely. -/
noncomputable def gainUtilityValue (P : Measure Ω) (U : ℝ → ℝ) (K : Set (Ω → ℝ)) (x : ℝ) : EReal :=
  ⨆ k ∈ {k | k ∈ K ∧ ∀ᵐ ω ∂P, 0 ≤ x + k ω},
    erealIntegral P (fun ω ↦ extendedUtility U (x + k ω))

/-- The **robust utility value** of the market from the initial wealth `x`, if `K` is the set of
terminal gains: `sup_k inf_{Q ∈ 𝒬} E_Q[U(x + k)]` over the gains `k ∈ K` with `x + k ≥ 0`
`P`-almost surely. -/
noncomputable def robustGainUtilityValue (P : Measure Ω) (𝒬 : Set (Measure Ω)) (U : ℝ → ℝ)
    (K : Set (Ω → ℝ)) (x : ℝ) : EReal :=
  ⨆ k ∈ {k | k ∈ K ∧ ∀ᵐ ω ∂P, 0 ≤ x + k ω},
    ⨅ Q ∈ 𝒬, erealIntegral Q (fun ω ↦ extendedUtility U (x + k ω))

/-- For a nonempty set `𝒬` of probability measures equivalent to `P`, the polar and the bipolar of
the densities are a dual pair for utility maximisation. -/
theorem isUtilityDualPair_lawDensities [SigmaFinite P] (h𝒬 : ∀ Q ∈ 𝒬, IsEquivProbMeasure P Q)
    (hne : 𝒬.Nonempty) : IsUtilityDualPair P (polarL0 P (lawDensities P 𝒬))
      (polarL0 P (polarL0 P (lawDensities P 𝒬))) where
  left := (polarL0_polarL0_polarL0 lawDensities_subset).symm
  right := rfl
  one_mem := one_mem_polarL0_lawDensities fun Q hQ ↦ (h𝒬 Q hQ).isProb
  exists_pos := by
    obtain ⟨Q, hQ⟩ := hne
    obtain ⟨Z, hZ, hpos⟩ := exists_mem_lawDensities_pos hQ (h𝒬 Q hQ)
    exact ⟨Z, subset_polarL0_polarL0 lawDensities_subset hZ, hpos⟩

namespace IsSuperhedgingPair

section Value

variable [SigmaFinite P] (h : IsSuperhedgingPair P K 𝒬)
include h

/-- **The robust utility problem of the market is the robust problem of the dual pair.** -/
theorem robustGainUtilityValue_eq (h𝒮 : ∀ Q ∈ 𝒮, Q ≪ P) (hU : IsInadaUtility U) (hx : 0 < x) :
    robustGainUtilityValue P 𝒮 U K x =
      robustUtilityValue 𝒮 U (polarL0 P (lawDensities P 𝒬)) x := by
  refine le_antisymm (iSup₂_le fun k hk ↦ ?_) (iSup₂_le fun g hg ↦ ?_)
  · refine le_iSup₂_of_le _ (h.add_div_mem_polarL0 hx hk.1 hk.2) (le_of_eq ?_)
    simp_rw [mul_div_cancel₀ _ hx.ne']
  · obtain ⟨k, hk, hle⟩ := (h.div_mem_polarL0_iff hx (X := fun ω ↦ x * g ω)
      ⟨hg.1.1.const_mul x, hg.1.2.mono fun ω hω ↦ mul_nonneg hx.le hω⟩).1 (by
        simpa only [mul_div_cancel_left₀ _ hx.ne'] using hg)
    have h0 : ∀ᵐ ω ∂P, 0 ≤ x + k ω := by
      filter_upwards [hle, hg.1.2] with ω h1 h2 using (mul_nonneg hx.le h2).trans h1
    refine le_iSup₂_of_le k ⟨hk, h0⟩ (iInf₂_mono fun Q hQ ↦ erealIntegral_mono ?_)
    filter_upwards [(h𝒮 Q hQ).ae_le hle] with ω hω
    exact monotone_extendedUtility hU.strictMonoOn.monotoneOn hω

/-- The value of the market under one prior is the primal value for this prior. -/
theorem robustGainUtilityValue_singleton_eq (hQP : Q ≪ P) (hU : IsInadaUtility U) (hx : 0 < x) :
    robustGainUtilityValue P {Q} U K x =
      primalUtilityValue Q U (polarL0 P (lawDensities P 𝒬)) x := by
  rw [h.robustGainUtilityValue_eq (by simpa using hQP) hU hx]
  simp only [robustUtilityValue, primalUtilityValue, iInf_singleton]

/-- **The utility problem of the market is the primal problem of the dual pair.** -/
theorem gainUtilityValue_eq (hU : IsInadaUtility U) (hx : 0 < x) :
    gainUtilityValue P U K x = primalUtilityValue P U (polarL0 P (lawDensities P 𝒬)) x := by
  rw [← h.robustGainUtilityValue_singleton_eq .rfl hU hx]
  simp only [robustGainUtilityValue, gainUtilityValue, iInf_singleton]

end Value

variable [IsProbabilityMeasure P] (h : IsSuperhedgingPair P K 𝒬)
include h

/-- The two sets of the utility problem of the market are a dual pair. -/
theorem isUtilityDualPair : IsUtilityDualPair P (polarL0 P (lawDensities P 𝒬))
    (polarL0 P (polarL0 P (lawDensities P 𝒬))) :=
  isUtilityDualPair_lawDensities h.isEquivProbMeasure h.nonempty

/-- The marginal values of wealth agree. -/
theorem deriv_gainUtilityValue_eq (hU : IsInadaUtility U) (hx : 0 < x) :
    deriv (fun x ↦ (gainUtilityValue P U K x).toReal) x =
      deriv (fun x ↦ (primalUtilityValue P U (polarL0 P (lawDensities P 𝒬)) x).toReal) x := by
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [Ioi_mem_nhds hx] with z hz
  rw [h.gainUtilityValue_eq hU hz]

/-- If the dual value is finite everywhere, the utility value of the market is an Inada utility of
the initial wealth. -/
theorem isInadaUtility_gainUtilityValue (hU : IsInadaUtility U)
    (hv : ∀ y, 0 < y → dualUtilityValue P U (polarL0 P (polarL0 P (lawDensities P 𝒬))) y < ⊤) :
    IsInadaUtility fun x ↦ (gainUtilityValue P U K x).toReal :=
  (h.isUtilityDualPair.isInadaUtility_primalUtilityValue hU hv).congr fun x hx ↦ by
    simp only [h.gainUtilityValue_eq hU hx]

/-- The dual value is finite everywhere if `AE(U) < 1` and the utility value of the market is finite
for some initial wealth. -/
theorem dualUtilityValue_lt_top (hU : IsInadaUtility U) (hAE : asymptoticElasticity U < 1)
    (hfin : ∃ x, 0 < x ∧ gainUtilityValue P U K x < ⊤) (hy : 0 < y) :
    dualUtilityValue P U (polarL0 P (polarL0 P (lawDensities P 𝒬))) y < ⊤ :=
  h.isUtilityDualPair.dualUtilityValue_lt_top hU hAE
    (hfin.imp fun x ⟨hx, hf⟩ ↦ ⟨hx, by rwa [← h.gainUtilityValue_eq hU hx]⟩) hy

/-- **Utility maximisation under superhedging duality.** Let superhedging duality hold for the gains
`K` and the laws `𝒬`, let `U` be an Inada utility, let `D` be the smallest convex, solid and closed
set of random variables which contains the densities of `𝒬`, and let the dual value over `D` be
finite everywhere. Closed means closed in probability. For an initial wealth `x > 0` let `y` be the
marginal value of wealth. Then the dual problem at `y` has an optimiser `Y ∈ D`, which is positive
and unique. Some gain `k ∈ K` has the terminal wealth `x + k = I(y Y)`. This wealth has the largest
expected utility, `E[(x + k) y Y] = x y`, and every optimal gain is almost surely equal to `k`. -/
theorem exists_optimal_gain (hU : IsInadaUtility U) (hx : 0 < x)
    (hv : ∀ y, 0 < y → dualUtilityValue P U (polarL0 P (polarL0 P (lawDensities P 𝒬))) y < ⊤)
    (hy : y = deriv (fun x ↦ (gainUtilityValue P U K x).toReal) x) :
    ∃ Y ∈ polarL0 P (polarL0 P (lawDensities P 𝒬)), (∀ᵐ ω ∂P, 0 < Y ω) ∧
      erealIntegral P (fun ω ↦ utilityConjugate U (y * Y ω)) =
        dualUtilityValue P U (polarL0 P (polarL0 P (lawDensities P 𝒬))) y ∧
      (∀ Y' ∈ polarL0 P (polarL0 P (lawDensities P 𝒬)),
        erealIntegral P (fun ω ↦ utilityConjugate U (y * Y' ω)) =
          dualUtilityValue P U (polarL0 P (polarL0 P (lawDensities P 𝒬))) y → Y' =ᵐ[P] Y) ∧
      ∃ k ∈ K, (∀ᵐ ω ∂P, x + k ω = inverseMarginal U (y * Y ω)) ∧
        erealIntegral P (fun ω ↦ extendedUtility U (x + k ω)) = gainUtilityValue P U K x ∧
        Integrable (fun ω ↦ (x + k ω) * (y * Y ω)) P ∧
        ∫ ω, (x + k ω) * (y * Y ω) ∂P = x * y ∧
        ∀ k' ∈ K, (∀ᵐ ω ∂P, 0 ≤ x + k' ω) →
          erealIntegral P (fun ω ↦ extendedUtility U (x + k' ω)) = gainUtilityValue P U K x →
          k' =ᵐ[P] k := by
  have hCD := h.isUtilityDualPair
  rw [h.deriv_gainUtilityValue_eq hU hx] at hy
  have hfin := (hCD.exists_primalUtilityValue_lt_top_iff hU).2 ⟨1, one_pos, hv 1 one_pos⟩
  have hy0 : 0 < y := hy ▸ hCD.deriv_primalUtilityValue_pos hU hfin hx
  obtain ⟨Y, hY, hpos, hYv, g, hg, hgY, hgu, hgi, hgm, huniq⟩ := hCD.exists_optimisers hU hv hx hy
  obtain ⟨Y₀, -, -, hY₀⟩ := hCD.exists_dual_optimiser hU hy0 (hv y hy0)
  obtain ⟨k, hk, hle⟩ := (h.div_mem_polarL0_iff hx (X := fun ω ↦ x * g ω)
    ⟨hg.1.1.const_mul x, hg.1.2.mono fun ω hω ↦ mul_nonneg hx.le hω⟩).1 (by
      simpa only [mul_div_cancel_left₀ _ hx.ne'] using hg)
  have h0 : ∀ᵐ ω ∂P, 0 ≤ x + k ω := by
    filter_upwards [hle, hg.1.2] with ω h1 h2 using (mul_nonneg hx.le h2).trans h1
  -- an optimal gain `k'` has the wealth `x g`
  have key {k' : Ω → ℝ} (hk' : k' ∈ K) (h0' : ∀ᵐ ω ∂P, 0 ≤ x + k' ω)
      (hu : gainUtilityValue P U K x ≤
        erealIntegral P (fun ω ↦ extendedUtility U (x + k' ω))) :
      ∀ᵐ ω ∂P, x + k' ω = x * g ω := by
    have hmem := h.add_div_mem_polarL0 hx hk' h0'
    have h1 := huniq _ hmem ((le_primalUtilityValue hmem x).antisymm (by
      simp_rw [mul_div_cancel₀ _ hx.ne']
      rwa [← h.gainUtilityValue_eq hU hx]))
    filter_upwards [h1] with ω hω
    rw [← hω, mul_div_cancel₀ _ hx.ne']
  have hku : gainUtilityValue P U K x ≤
      erealIntegral P (fun ω ↦ extendedUtility U (x + k ω)) := by
    rw [h.gainUtilityValue_eq hU hx, ← hgu]
    exact erealIntegral_mono (hle.mono fun ω hω ↦
      monotone_extendedUtility hU.strictMonoOn.monotoneOn hω)
  have hkg := key hk h0 hku
  refine ⟨Y, hY, hpos, hYv, fun Y' hY' hv' ↦ (hY₀ Y' hY' hv').trans (hY₀ Y hY hYv).symm, k, hk,
    ?_, ?_, ?_, ?_, fun k' hk' h0' hu' ↦ ?_⟩
  · filter_upwards [hkg, hgY] with ω h1 h2 using h1.trans h2
  · rw [h.gainUtilityValue_eq hU hx, ← hgu]
    exact erealIntegral_congr (hkg.mono fun ω hω ↦ by simp only [hω])
  · exact hgi.congr (hkg.mono fun ω hω ↦ by simp only [hω])
  · rw [← hgm]
    exact integral_congr_ae (hkg.mono fun ω hω ↦ by simp only [hω])
  · filter_upwards [hkg, key hk' h0' hu'.ge] with ω h1 h2
    linarith

end IsSuperhedgingPair

/-! ### Markets in continuous time -/

section Continuous

variable {I J : Type*} [ConditionallyCompleteLinearOrderBot I] [OrderTop I] [TopologicalSpace I]
  [OrderTopology I] [SecondCountableTopology I] [DenselyOrdered I] {𝓕 : Filtration I mΩ}
  {S : J → I → Ω → ℝ} [IsProbabilityMeasure P]

/-- **The theorem of Kramkov and Schachermayer for continuous prices.** Let `S` be any family of
continuous adapted prices with at least one equivalent local martingale law. Let `U` be an Inada
utility with asymptotic elasticity below one, and let the largest expected utility
`u(x) = sup E[U(x + G_T)]` over the admissible gains `G` with `x + G_T ≥ 0` be finite for some
`x > 0`. For an initial wealth `x > 0` let `y = u'(x)`, and let `D` be the smallest convex, solid
and closed set of random variables which contains the densities of the equivalent local martingale
laws. Then

* `E[V(y Y)]` has a minimiser `Y` over `D`, which is positive and unique,
* some admissible gain `G` attains `u(x)`, and its terminal value is unique,
* `x + G_T = I(y Y)` almost surely, and `E[(x + G_T) y Y] = x y`.

The admissible gains are the limits of localized simple gains that are bounded below. -/
theorem exists_optimal_localizedGain (ha : ∀ j, StronglyAdapted 𝓕 (S j))
    (hc : ∀ j ω, Continuous fun t ↦ S j t ω) (hne : (localMartingaleLaws 𝓕 P S).Nonempty)
    (hU : IsInadaUtility U) (hAE : asymptoticElasticity U < 1) {u : ℝ → EReal}
    (hu : u = gainUtilityValue P U
      {k | ∃ G, ProbabilityTheory.IsAdmissibleGain 𝓕 P (localizedGains 𝓕 S) G ∧ k = G ⊤})
    (hfin : ∃ x, 0 < x ∧ u x < ⊤) (hx : 0 < x) (hy : y = deriv (fun x ↦ (u x).toReal) x)
    {D : Set (Ω → ℝ)}
    (hD : D = polarL0 P (polarL0 P (lawDensities P (localMartingaleLaws 𝓕 P S)))) :
    ∃ Y ∈ D, (∀ᵐ ω ∂P, 0 < Y ω) ∧
      erealIntegral P (fun ω ↦ utilityConjugate U (y * Y ω)) = dualUtilityValue P U D y ∧
      (∀ Y' ∈ D, erealIntegral P (fun ω ↦ utilityConjugate U (y * Y' ω)) =
        dualUtilityValue P U D y → Y' =ᵐ[P] Y) ∧
      ∃ G, ProbabilityTheory.IsAdmissibleGain 𝓕 P (localizedGains 𝓕 S) G ∧
        (∀ᵐ ω ∂P, x + G ⊤ ω = inverseMarginal U (y * Y ω)) ∧
        erealIntegral P (fun ω ↦ extendedUtility U (x + G ⊤ ω)) = u x ∧
        Integrable (fun ω ↦ (x + G ⊤ ω) * (y * Y ω)) P ∧
        ∫ ω, (x + G ⊤ ω) * (y * Y ω) ∂P = x * y ∧
        ∀ G', ProbabilityTheory.IsAdmissibleGain 𝓕 P (localizedGains 𝓕 S) G' →
          (∀ᵐ ω ∂P, 0 ≤ x + G' ⊤ ω) →
          erealIntegral P (fun ω ↦ extendedUtility U (x + G' ⊤ ω)) = u x → G' ⊤ =ᵐ[P] G ⊤ := by
  have h := isSuperhedgingPair_localizedGains ha hc hne
  subst hD hu
  obtain ⟨Y, hY, hpos, hYv, hYu, _, ⟨G, hG, rfl⟩, h1, h2, h3, h4, h5⟩ := h.exists_optimal_gain hU hx
    (fun _ hz ↦ h.dualUtilityValue_lt_top hU hAE hfin hz) hy
  exact ⟨Y, hY, hpos, hYv, hYu, G, hG, h1, h2, h3, h4, fun G' hG' ↦ h5 _ ⟨G', hG', rfl⟩⟩

end Continuous

section Jumps

variable {ι : Type*} [Fintype ι] {𝓕 : Filtration ℝ≥0 mΩ} {S : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  [IsProbabilityMeasure P] [𝓕.IsComplete P]

/-- **The theorem of Kramkov and Schachermayer for prices with jumps.** Let the prices `S i` of
finitely many assets be integrators, locally bounded and possibly with jumps, on a probability space
with a complete filtration, with at least one equivalent local martingale law for the increments of
the prices on `[0, T]`. Let `U` be an Inada utility with asymptotic elasticity below one. Let the
largest expected utility of terminal wealth be finite for some positive initial wealth. For an
initial wealth `x > 0` let `y` be the marginal value of wealth, and let `D` be the smallest convex,
solid and closed set of random variables which contains the densities of the equivalent local
martingale laws. Then

* `E[V(y Y)]` has a minimiser `Y` over `D`, which is positive and unique,
* some admissible final gain `k` attains the largest expected utility of `x + k`, and it is almost
  surely unique,
* `x + k = I(y Y)` almost surely, and `E[(x + k) y Y] = x y`. -/
theorem exists_optimal_admissibleGain (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω))
    (hne : (localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω).Nonempty)
    (hU : IsInadaUtility U) (hAE : asymptoticElasticity U < 1)
    (hfin : ∃ x, 0 < x ∧ gainUtilityValue P U (admissibleGains 𝓕 P S T) x < ⊤) (hx : 0 < x)
    (hy : y = deriv (fun x ↦ (gainUtilityValue P U (admissibleGains 𝓕 P S T) x).toReal) x)
    {D : Set (Ω → ℝ)} (hD : D = polarL0 P (polarL0 P (lawDensities P
      (localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω)))) :
    ∃ Y ∈ D, (∀ᵐ ω ∂P, 0 < Y ω) ∧
      erealIntegral P (fun ω ↦ utilityConjugate U (y * Y ω)) = dualUtilityValue P U D y ∧
      (∀ Y' ∈ D, erealIntegral P (fun ω ↦ utilityConjugate U (y * Y' ω)) =
        dualUtilityValue P U D y → Y' =ᵐ[P] Y) ∧
      ∃ k ∈ admissibleGains 𝓕 P S T, (∀ᵐ ω ∂P, x + k ω = inverseMarginal U (y * Y ω)) ∧
        erealIntegral P (fun ω ↦ extendedUtility U (x + k ω)) =
          gainUtilityValue P U (admissibleGains 𝓕 P S T) x ∧
        Integrable (fun ω ↦ (x + k ω) * (y * Y ω)) P ∧
        ∫ ω, (x + k ω) * (y * Y ω) ∂P = x * y ∧
        ∀ k' ∈ admissibleGains 𝓕 P S T, (∀ᵐ ω ∂P, 0 ≤ x + k' ω) →
          erealIntegral P (fun ω ↦ extendedUtility U (x + k' ω)) =
            gainUtilityValue P U (admissibleGains 𝓕 P S T) x → k' =ᵐ[P] k := by
  have h := isSuperhedgingPair_admissibleGains hS hb hne
  subst hD
  exact h.exists_optimal_gain hU hx (fun _ hz ↦ h.dualUtilityValue_lt_top hU hAE hfin hz) hy

end Jumps

end MathFinLib
