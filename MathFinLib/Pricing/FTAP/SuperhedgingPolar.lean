/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.IntegrableClaims
public import MathFinLib.Pricing.FTAP.Continuous.JumpSuperhedging
public import MathFinLib.Pricing.FTAP.GeneralSuperhedging
public import MathFinLib.Probability.Analysis.BipolarL0
public import MathFinLib.Probability.Analysis.FatouLowerBound

import MathFinLib.Pricing.FTAP.Continuous.ExtremePricingLaw
import MathFinLib.Pricing.FTAP.AttainabilityPrices

/-!
# Superhedgeable claims and pricing densities are polar to each other

Let `C` be the set of nonnegative claims which can be superhedged from capital one, and let `𝒵` be
the set of densities of the pricing laws. Superhedging duality says that a nonnegative claim `X`
lies in `C` if and only if `E[Z X] ≤ 1` for all `Z ∈ 𝒵`. So `C` is the polar of `𝒵`, and the bipolar
theorem describes the polar of `C`: it is the smallest convex, solid and closed set of nonnegative
random variables which contains `𝒵`. Its elements are the nonnegative `h` with `min h Zₙ → h` almost
surely for some `Zₙ ∈ 𝒵`. The mean of `h` may be less than one. The elements of mean one are the
limits in `L¹` of densities `Zₙ ∈ 𝒵`. So the claims which can be superhedged from capital one
determine the pricing laws up to limits in total variation, and two markets on one probability space
can be compared by their laws. The set `C` and its polar are the two sets of the duality theory of
utility maximisation (Kramkov and Schachermayer).

The polarity needs only the duality (`IsSuperhedgingPair`). The two descriptions by limits also need
the laws to form a convex set. Both hold in the markets of the library.

* **Finitely many dates.** Finitely many assets on any probability space without arbitrage. The
  positions are predictable, and the laws are the equivalent martingale measures.
* **Continuous prices.** Any family of assets with continuous adapted prices and an equivalent local
  martingale law. The time set is a dense conditionally complete linear order with a first and a
  last date, for example `[0, T]`. The gains are the terminal values of admissible gains.
* **Prices with jumps.** Finitely many integrators and a complete filtration. The laws are the
  equivalent local martingale laws if the prices are locally bounded, and the separating laws in
  general.

In each market the set `C` contains the constant one, and it is bounded in probability.

## Main definitions

* `lawDensities`: the densities of the laws in a set.
* `IsSuperhedgingPair`: superhedging duality between a set of gains and a set of pricing laws.

## Main results

* `mem_polarL0_lawDensities_iff`, `mem_polarL0_polarL0_lawDensities_iff`: the polar and the bipolar
  of the densities of a set of laws.
* `one_mem_polarL0_lawDensities`, `boundedInMeasure_polarL0_lawDensities`: the polar contains the
  constant one, and it is bounded in probability if the set contains an equivalent law.
* `mem_polarL0_polarL0_lawDensities_iff_of_lintegral_eq_one`: the elements of mean one of the
  bipolar are the limits in `L¹` of densities.
* `polarL0_lawDensities_subset_iff`: the polar for one set of laws lies in the polar for another
  exactly when the densities of the second set are limits in `L¹` of densities of the first.
* `IsSuperhedgingPair.setOf_eq_polarL0`, `IsSuperhedgingPair.mem_polarL0_setOf_iff`: the claims
  superhedged from capital one and their polar.
* `isSuperhedgingPair_isEMM`, `isSuperhedgingPair_localizedGains`,
  `isSuperhedgingPair_admissibleGains`, `isSuperhedgingPair_separatingLaws`: the markets.

## References

* [D. Kramkov and W. Schachermayer, *The asymptotic elasticity of utility functions and optimal
  investment in incomplete markets*][KramkovSchachermayer1999], Proposition 3.1
* [W. Brannath and W. Schachermayer, *A bipolar theorem for `L⁰₊(Ω, 𝓕, P)`*
  ][BrannathSchachermayer1999], Theorem 1.3
* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §7.3

## Tags

superhedging, duality, polar, bipolar theorem, equivalent martingale measure, state price density,
utility maximisation, incomplete market, MSC 91G20, MSC 46E30, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MathFinLib

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {𝒬 : Set (Measure Ω)}
  {K : Set (Ω → ℝ)} {X h : Ω → ℝ} {x : ℝ}

/-! ### The densities of a set of laws -/

/-- The nonnegative random variables which are the density of a law in `𝒬` with respect to `P`. -/
def lawDensities (P : Measure Ω) (𝒬 : Set (Measure Ω)) : Set (Ω → ℝ) :=
  {Z | Z ∈ nonnegL0 P ∧ P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω)) ∈ 𝒬}

theorem lawDensities_subset : lawDensities P 𝒬 ⊆ nonnegL0 P := fun _ h ↦ h.1

/-- A finite law `Q ≪ P` in `𝒬` has a density. -/
theorem exists_mem_lawDensities [SigmaFinite P] [IsFiniteMeasure Q] (hQ : Q ∈ 𝒬) (hQP : Q ≪ P) :
    ∃ Z ∈ lawDensities P 𝒬, P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω)) = Q := by
  have h : P.withDensity (fun ω ↦ ENNReal.ofReal (Q.rnDeriv P ω).toReal) = Q :=
    (withDensity_congr_ae ((Measure.rnDeriv_lt_top Q P).mono fun ω hω ↦
      ENNReal.ofReal_toReal hω.ne)).trans (Measure.withDensity_rnDeriv_eq Q P hQP)
  exact ⟨_, ⟨⟨(Measure.measurable_rnDeriv Q P).ennreal_toReal.aemeasurable,
    ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg⟩, by rwa [h]⟩, h⟩

/-- An equivalent probability measure in `𝒬` has a strictly positive density. -/
theorem exists_mem_lawDensities_pos [SigmaFinite P] (hQ : Q ∈ 𝒬) (hQP : IsEquivProbMeasure P Q) :
    ∃ Z ∈ lawDensities P 𝒬, ∀ᵐ ω ∂P, 0 < Z ω := by
  have := hQP.isProb
  obtain ⟨Z, hZ, h⟩ := exists_mem_lawDensities hQ hQP.ac
  have h0 : ∀ᵐ ω ∂Q, ENNReal.ofReal (Z ω) ≠ 0 := h ▸
    (ae_withDensity_iff' hZ.1.1.ennreal_ofReal).2 (ae_of_all _ fun _ h ↦ h)
  refine ⟨Z, hZ, ?_⟩
  filter_upwards [hQP.ac'.ae_le h0] with ω hω using ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hω)

/-- Densities of a convex set of laws form a convex set. -/
theorem convex_lawDensities (h𝒬 : Convex ℝ≥0∞ 𝒬) : Convex ℝ (lawDensities P 𝒬) := by
  rintro Y ⟨hY, hY'⟩ Z ⟨hZ, hZ'⟩ a b ha hb hab
  refine ⟨convex_nonnegL0 hY hZ ha hb hab, ?_⟩
  have h : P.withDensity (fun ω ↦ ENNReal.ofReal ((a • Y + b • Z) ω)) =
      ENNReal.ofReal a • P.withDensity (fun ω ↦ ENNReal.ofReal (Y ω)) +
        ENNReal.ofReal b • P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω)) := by
    ext s hs
    rw [add_apply, smul_apply, smul_apply, withDensity_apply _ hs,
      withDensity_apply _ hs, withDensity_apply _ hs, smul_eq_mul, smul_eq_mul,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left' (hY.1.ennreal_ofReal.const_mul _).restrict]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hY.2, hZ.2] with ω h₁ h₂
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.ofReal_add (mul_nonneg ha h₁) (mul_nonneg hb h₂), ENNReal.ofReal_mul ha,
      ENNReal.ofReal_mul hb]
  rw [h]
  exact h𝒬 hY' hZ' (by positivity) (by positivity)
    (by rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one])

/-- **The polar of the densities** consists of the nonnegative random variables with mean at most
one under each of the laws. -/
theorem mem_polarL0_lawDensities_iff [SigmaFinite P]
    (h𝒬 : ∀ Q ∈ 𝒬, IsFiniteMeasure Q ∧ Q ≪ P) :
    X ∈ polarL0 P (lawDensities P 𝒬) ↔
      X ∈ nonnegL0 P ∧ ∀ Q ∈ 𝒬, ∫⁻ ω, ENNReal.ofReal (X ω) ∂Q ≤ 1 := by
  refine and_congr_right fun hX ↦ ⟨fun h Q hQ ↦ ?_, fun h Z hZ ↦ ?_⟩
  · have := (h𝒬 Q hQ).1
    obtain ⟨Z, hZ, rfl⟩ := exists_mem_lawDensities hQ (h𝒬 Q hQ).2
    rw [lintegral_ofReal_withDensity hX hZ.1]
    simpa only [mul_comm] using h Z hZ
  · simpa only [lintegral_ofReal_withDensity hX hZ.1, mul_comm] using h _ hZ.2

/-- The constant one lies in the polar of the densities of probability measures. -/
theorem one_mem_polarL0_lawDensities (h𝒬 : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q) :
    (fun _ ↦ 1) ∈ polarL0 P (lawDensities P 𝒬) := by
  refine ⟨⟨aemeasurable_const, ae_of_all _ fun _ ↦ zero_le_one⟩, fun Z hZ ↦ ?_⟩
  have := h𝒬 _ hZ.2
  simpa [withDensity_apply _ MeasurableSet.univ] using
    (prob_le_one : P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω)) univ ≤ 1)

/-- The polar of the densities of a set of laws which contains an equivalent probability measure is
bounded in probability. -/
theorem boundedInMeasure_polarL0_lawDensities [IsFiniteMeasure P] (hQ : Q ∈ 𝒬)
    (hQP : IsEquivProbMeasure P Q) : BoundedInMeasure P (polarL0 P (lawDensities P 𝒬)) := by
  obtain ⟨Z, hZ, h0⟩ := exists_mem_lawDensities_pos hQ hQP
  exact boundedInMeasure_of_pos_mem_polarL0 polarL0_subset
    (subset_polarL0_polarL0 lawDensities_subset hZ) h0

/-- **The bipolar of the densities of a convex set of laws**: the nonnegative `h` such that
`min h Zₙ → h` almost everywhere for some densities `Zₙ` of laws in the set. -/
theorem mem_polarL0_polarL0_lawDensities_iff [SigmaFinite P] (h𝒬 : Convex ℝ≥0∞ 𝒬)
    (hne : (lawDensities P 𝒬).Nonempty) :
    h ∈ polarL0 P (polarL0 P (lawDensities P 𝒬)) ↔ h ∈ nonnegL0 P ∧ ∃ Z : ℕ → Ω → ℝ,
      (∀ n, Z n ∈ lawDensities P 𝒬) ∧
        ∀ᵐ ω ∂P, Tendsto (fun n ↦ min (h ω) (Z n ω)) atTop (𝓝 (h ω)) := by
  rw [mem_polarL0_polarL0_iff_exists_tendsto lawDensities_subset hne,
    (convex_lawDensities h𝒬).convexHull_eq]

private lemma integrable_and_integral_eq_one (hh : h ∈ nonnegL0 P)
    (h1 : ∫⁻ ω, ENNReal.ofReal (h ω) ∂P = 1) : Integrable h P ∧ ∫ ω, h ω ∂P = 1 := by
  have hi : Integrable h P := ⟨hh.1.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hh.2).2 (h1 ▸ ENNReal.one_lt_top)⟩
  exact ⟨hi, by rw [integral_eq_lintegral_of_nonneg_ae hh.2 hi.1, h1, ENNReal.toReal_one]⟩

/-- The density of a probability measure in a set of laws has mean one. -/
theorem lintegral_eq_one_of_mem_lawDensities (h𝒬 : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q)
    (hX : X ∈ lawDensities P 𝒬) : ∫⁻ ω, ENNReal.ofReal (X ω) ∂P = 1 := by
  have := h𝒬 _ hX.2
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, measure_univ]

/-- **The elements of mean one of the bipolar of the densities** of a convex set of probability
measures are the limits in `L¹` of densities of these measures. -/
theorem mem_polarL0_polarL0_lawDensities_iff_of_lintegral_eq_one [SigmaFinite P]
    (h𝒬 : Convex ℝ≥0∞ 𝒬) (hprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q) (hh : h ∈ nonnegL0 P)
    (h1 : ∫⁻ ω, ENNReal.ofReal (h ω) ∂P = 1) :
    h ∈ polarL0 P (polarL0 P (lawDensities P 𝒬)) ↔ ∃ Z : ℕ → Ω → ℝ,
      (∀ n, Z n ∈ lawDensities P 𝒬) ∧
        Tendsto (fun n ↦ eLpNorm (Z n - h) 1 P) atTop (𝓝 0) := by
  obtain ⟨hi, h1'⟩ := integrable_and_integral_eq_one hh h1
  constructor
  · intro hpol
    have hne : (lawDensities P 𝒬).Nonempty := by
      by_contra hemp
      have h2 := hpol.2 (fun _ ↦ 2) ⟨⟨aemeasurable_const, ae_of_all _ fun _ ↦ zero_le_two⟩,
        by simp [not_nonempty_iff_eq_empty.1 hemp]⟩
      simp_rw [ENNReal.ofReal_mul zero_le_two] at h2
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, mul_one] at h2
      norm_num at h2
    obtain ⟨-, Z, hZ, hlim⟩ := (mem_polarL0_polarL0_lawDensities_iff h𝒬 hne).1 hpol
    have hZi n := integrable_and_integral_eq_one (hZ n).1
      (lintegral_eq_one_of_mem_lawDensities hprob (hZ n))
    refine ⟨Z, hZ, ?_⟩
    have hmin : Tendsto (fun n ↦ ∫ ω, min (h ω) (Z n ω) ∂P) atTop (𝓝 1) := by
      rw [← h1']
      refine tendsto_integral_of_dominated_convergence h
        (fun n ↦ (hh.1.min (hZ n).1.1).aestronglyMeasurable) hi (fun n ↦ ?_) hlim
      filter_upwards [hh.2, (hZ n).1.2] with ω h₁ h₂
      rw [Real.norm_of_nonneg (le_min h₁ h₂)]
      exact min_le_left _ _
    have hnorm n : eLpNorm (Z n - h) 1 P =
        ENNReal.ofReal (2 - 2 * ∫ ω, min (h ω) (Z n ω) ∂P) := by
      have hm : Integrable (fun ω ↦ min (h ω) (Z n ω)) P := hi.inf (hZi n).1
      have ha : Integrable (fun ω ↦ Z n ω + h ω) P := (hZi n).1.add hi
      have hd : Integrable (Z n - h) P := (hZi n).1.sub hi
      rw [eLpNorm_one_eq_lintegral_eNorm hd.1, ← ofReal_integral_norm_eq_lintegral_eNorm hd]
      congr 1
      have hpt ω : ‖(Z n - h) ω‖ = Z n ω + h ω - 2 * min (h ω) (Z n ω) := by
        rw [Pi.sub_apply, Real.norm_eq_abs]
        rcases le_total (h ω) (Z n ω) with hle | hle
        · rw [min_eq_left hle, abs_of_nonneg (sub_nonneg.2 hle)]; ring
        · rw [min_eq_right hle, abs_of_nonpos (sub_nonpos.2 hle)]; ring
      simp_rw [hpt]
      rw [integral_sub ha (hm.const_mul 2), integral_add (hZi n).1 hi, (hZi n).2, h1',
        integral_const_mul]
      norm_num
    simp_rw [hnorm]
    simpa [Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto _).comp ((hmin.const_mul 2).const_sub 2)
  · rintro ⟨Z, hZ, hlim⟩
    obtain ⟨φ, -, hφ⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hlim).exists_seq_tendsto_ae
    refine (mem_polarL0_polarL0_lawDensities_iff h𝒬 ⟨_, hZ 0⟩).2 ⟨hh, fun n ↦ Z (φ n),
      fun n ↦ hZ _, ?_⟩
    filter_upwards [hφ] with ω hω
    simpa using (tendsto_const_nhds (x := h ω)).min hω

/-- **Comparison of two sets of laws by the claims they allow.** Let `𝒬` be a convex set of
probability measures and `ℛ` any set of probability measures. Every nonnegative random variable with
mean at most one under all laws of `𝒬` with a density has this property for `ℛ` if and only if the
density of each law of `ℛ` is a limit in `L¹` of densities of laws of `𝒬`. -/
theorem polarL0_lawDensities_subset_iff [SigmaFinite P] {ℛ : Set (Measure Ω)}
    (h𝒬 : Convex ℝ≥0∞ 𝒬) (hprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q)
    (hℛ : ∀ R ∈ ℛ, IsProbabilityMeasure R) :
    polarL0 P (lawDensities P 𝒬) ⊆ polarL0 P (lawDensities P ℛ) ↔
      ∀ Y ∈ lawDensities P ℛ, ∃ Z : ℕ → Ω → ℝ, (∀ n, Z n ∈ lawDensities P 𝒬) ∧
        Tendsto (fun n ↦ eLpNorm (Z n - Y) 1 P) atTop (𝓝 0) := by
  have hiff Y (hY : Y ∈ lawDensities P ℛ) :=
    mem_polarL0_polarL0_lawDensities_iff_of_lintegral_eq_one h𝒬 hprob hY.1
      (lintegral_eq_one_of_mem_lawDensities hℛ hY)
  refine Iff.trans ⟨fun hsub Y hY ↦ ?_, fun hsub ↦ ?_⟩ (forall₂_congr hiff)
  · exact polarL0_anti hsub (subset_polarL0_polarL0 lawDensities_subset hY)
  · exact (subset_polarL0_polarL0 polarL0_subset).trans (polarL0_anti hsub)

/-! ### Superhedging duality as polarity -/

/-- **Superhedging duality** between a set `K` of terminal gains and a nonempty set `𝒬` of
probability measures equivalent to `P`: a nonnegative claim is dominated by a capital `x > 0` and a
gain in `K` exactly if its mean is at most `x` under each law in `𝒬`. -/
structure IsSuperhedgingPair (P : Measure Ω) (K : Set (Ω → ℝ)) (𝒬 : Set (Measure Ω)) : Prop where
  /-- The gains are random variables. -/
  aemeasurable : ∀ k ∈ K, AEMeasurable k P
  /-- The laws are probability measures with the null sets of `P`. -/
  isEquivProbMeasure : ∀ Q ∈ 𝒬, IsEquivProbMeasure P Q
  nonempty : 𝒬.Nonempty
  /-- The duality for nonnegative claims at every positive capital. -/
  superhedge_iff : ∀ x, 0 < x → ∀ X ∈ nonnegL0 P, (∃ k ∈ K, X ≤ᵐ[P] fun ω ↦ x + k ω) ↔
    ∀ Q ∈ 𝒬, ∫⁻ ω, ENNReal.ofReal (X ω) ∂Q ≤ ENNReal.ofReal x

namespace IsSuperhedgingPair

variable [SigmaFinite P] (hd : IsSuperhedgingPair P K 𝒬)
include hd

/-- The claims dominated by the capital `x` and a gain are the multiples `x g` of the elements `g`
of the polar of the densities. -/
theorem div_mem_polarL0_iff (hx : 0 < x) (hX : X ∈ nonnegL0 P) :
    (fun ω ↦ X ω / x) ∈ polarL0 P (lawDensities P 𝒬) ↔ ∃ k ∈ K, X ≤ᵐ[P] fun ω ↦ x + k ω := by
  have h1 : (fun ω ↦ X ω / x) ∈ nonnegL0 P :=
    ⟨hX.1.div_const x, hX.2.mono fun ω hω ↦ div_nonneg hω hx.le⟩
  rw [hd.superhedge_iff x hx X hX, mem_polarL0_lawDensities_iff fun Q hQ ↦
    ⟨have := (hd.isEquivProbMeasure Q hQ).isProb; inferInstance, (hd.isEquivProbMeasure Q hQ).ac⟩,
    and_iff_right h1]
  refine forall₂_congr fun Q _ ↦ ?_
  simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul' (inv_nonneg.2 hx.le)]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_inv_of_pos hx,
    ← div_eq_mul_inv, ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hx).ne' ENNReal.ofReal_ne_top,
    one_mul]

/-- A gain `k` with `x + k ≥ 0` gives an element `(x + k) / x` of the polar of the densities. -/
theorem add_div_mem_polarL0 (hx : 0 < x) {k : Ω → ℝ} (hk : k ∈ K)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ x + k ω) :
    (fun ω ↦ (x + k ω) / x) ∈ polarL0 P (lawDensities P 𝒬) :=
  (hd.div_mem_polarL0_iff hx ⟨(hd.aemeasurable k hk).const_add x, h0⟩).2 ⟨k, hk, ae_of_all _
    fun _ ↦ le_rfl⟩

/-- **The claims superhedged from capital one** are the polar of the densities of the pricing
laws. -/
theorem setOf_eq_polarL0 :
    {X | X ∈ nonnegL0 P ∧ ∃ k ∈ K, X ≤ᵐ[P] fun ω ↦ 1 + k ω} = polarL0 P (lawDensities P 𝒬) := by
  ext X
  refine ⟨fun hX ↦ ?_, fun hX ↦
    ⟨hX.1, (hd.div_mem_polarL0_iff one_pos hX.1).1 (by simpa using hX)⟩⟩
  simpa using (hd.div_mem_polarL0_iff one_pos hX.1).2 hX.2

/-- **The polar of the claims superhedged from capital one.** If the pricing laws form a convex set,
a nonnegative random variable `f` satisfies `E[f X] ≤ 1` for all nonnegative claims `X` superhedged
from capital one exactly when `min f Zₙ → f` almost surely for some densities `Zₙ` of pricing
laws. -/
theorem mem_polarL0_setOf_iff (h𝒬 : Convex ℝ≥0∞ 𝒬) {f : Ω → ℝ} :
    f ∈ polarL0 P {X | X ∈ nonnegL0 P ∧ ∃ k ∈ K, X ≤ᵐ[P] fun ω ↦ 1 + k ω} ↔
      f ∈ nonnegL0 P ∧ ∃ Z : ℕ → Ω → ℝ, (∀ n, Z n ∈ lawDensities P 𝒬) ∧
        ∀ᵐ ω ∂P, Tendsto (fun n ↦ min (f ω) (Z n ω)) atTop (𝓝 (f ω)) := by
  obtain ⟨Q, hQ⟩ := hd.nonempty
  obtain ⟨Z, hZ, -⟩ := exists_mem_lawDensities_pos hQ (hd.isEquivProbMeasure Q hQ)
  rw [hd.setOf_eq_polarL0, mem_polarL0_polarL0_lawDensities_iff h𝒬 ⟨Z, hZ⟩]

end IsSuperhedgingPair

/-- For a superhedging pair it is enough to know the duality for Borel measurable nonnegative
claims, with Bochner integrals. -/
theorem IsSuperhedgingPair.of_measurable (hK : ∀ k ∈ K, AEMeasurable k P)
    (h𝒬 : ∀ Q ∈ 𝒬, IsEquivProbMeasure P Q) (hne : 𝒬.Nonempty)
    (h : ∀ x, 0 < x → ∀ X, Measurable X → 0 ≤ᵐ[P] X → ((∃ k ∈ K, X ≤ᵐ[P] fun ω ↦ x + k ω) ↔
      ∀ Q ∈ 𝒬, Integrable X Q ∧ ∫ ω, X ω ∂Q ≤ x)) : IsSuperhedgingPair P K 𝒬 := by
  refine ⟨hK, h𝒬, hne, fun x hx X hX ↦ ?_⟩
  have hae := hX.1.ae_eq_mk
  have h0 : 0 ≤ᵐ[P] hX.1.mk X := hX.2.trans hae.le
  have h1 : (∃ k ∈ K, X ≤ᵐ[P] fun ω ↦ x + k ω) ↔ ∃ k ∈ K, hX.1.mk X ≤ᵐ[P] fun ω ↦ x + k ω :=
    exists_congr fun k ↦ and_congr_right fun _ ↦
      ⟨fun h ↦ hae.symm.le.trans h, fun h ↦ hae.le.trans h⟩
  rw [h1, h x hx _ hX.1.measurable_mk h0]
  refine forall₂_congr fun Q hQ ↦ ?_
  have h2 : ∫⁻ ω, ENNReal.ofReal (X ω) ∂Q = ∫⁻ ω, ENNReal.ofReal (hX.1.mk X ω) ∂Q := by
    refine lintegral_congr_ae ?_
    filter_upwards [(h𝒬 Q hQ).ac.ae_le hae] with ω hω
    rw [hω]
  rw [h2, lintegral_ofReal_le_iff hX.1.measurable_mk.aemeasurable ((h𝒬 Q hQ).ac.ae_le h0) hx.le]

/-! ### The markets -/

section FiniteDates

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {𝓕 : Filtration ℕ mΩ} {S : ℕ → Ω → F} {T : ℕ}
  [IsProbabilityMeasure P]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [IsProbabilityMeasure P] in
/-- The equivalent martingale measures up to a horizon form a convex set. -/
theorem convex_setOf_isEMM [CompleteSpace F] : Convex ℝ≥0∞ {Q | IsEMM 𝓕 P S T Q} :=
  fun _ hQ _ hR _ _ _ _ hab ↦ IsEMM.smul_add hQ hR hab

/-- **Finitely many dates.** In an arbitrage-free market with finitely many assets and dates on any
probability space, the terminal gains of predictable strategies and the equivalent martingale
measures are a superhedging pair. -/
theorem isSuperhedgingPair_isEMM (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t))
    (hNA : NoArbitrage 𝓕 P S T) :
    IsSuperhedgingPair P {k | ∃ φ : ℕ → Ω → F, (∀ t < T, StronglyMeasurable[𝓕 t] (φ (t + 1))) ∧
      k = martingaleTransform φ S T} {Q | IsEMM 𝓕 P S T Q} := by
  refine .of_measurable ?_ (fun Q hQ ↦ hQ.toIsEquivProbMeasure)
    ((noArbitrage_iff_exists_isEMM hS).1 hNA) fun x hx X hX h0 ↦ ?_
  · rintro _ ⟨φ, hφ, rfl⟩
    exact ((stronglyMeasurable_martingaleTransform hS hφ T le_rfl).mono
      (𝓕.le T)).measurable.aemeasurable
  · have h1 : (∃ k ∈ {k | ∃ φ : ℕ → Ω → F, (∀ t < T, StronglyMeasurable[𝓕 t] (φ (t + 1))) ∧
        k = martingaleTransform φ S T}, X ≤ᵐ[P] fun ω ↦ x + k ω) ↔
        PredictablySuperhedges 𝓕 P S T X fun _ ↦ x :=
      ⟨fun ⟨_, ⟨φ, hφ, rfl⟩, h⟩ ↦ ⟨φ, hφ, h⟩, fun ⟨φ, hφ, h⟩ ↦ ⟨_, ⟨φ, hφ, rfl⟩, h⟩⟩
    rw [h1, predictablySuperhedges_const_iff_iSup_lintegral_le hS hNA hX h0 hx.le, iSup₂_le_iff]
    exact forall₂_congr fun Q hQ ↦
      lintegral_ofReal_le_iff hX.aemeasurable (hQ.ac.ae_le h0) hx.le

end FiniteDates

section Continuous

variable {I J : Type*} [ConditionallyCompleteLinearOrderBot I] [OrderTop I] [TopologicalSpace I]
  [OrderTopology I] [SecondCountableTopology I] [DenselyOrdered I] {𝓕 : Filtration I mΩ}
  {S : J → I → Ω → ℝ} [IsProbabilityMeasure P]

/-- **Continuous prices.** For any family of continuous adapted prices with an equivalent local
martingale law, the terminal values of the admissible gains and the equivalent local martingale laws
are a superhedging pair. -/
theorem isSuperhedgingPair_localizedGains (ha : ∀ j, StronglyAdapted 𝓕 (S j))
    (hc : ∀ j ω, Continuous fun t ↦ S j t ω) (hne : (localMartingaleLaws 𝓕 P S).Nonempty) :
    IsSuperhedgingPair P {k | ∃ G, ProbabilityTheory.IsAdmissibleGain 𝓕 P (localizedGains 𝓕 S) G ∧
      k = G ⊤} (localMartingaleLaws 𝓕 P S) := by
  refine .of_measurable ?_ (fun Q hQ ↦ hQ.1) hne fun x hx X hX h0 ↦ ?_
  · rintro _ ⟨G, hG, rfl⟩
    exact ((hG.adapted ⊤).mono (𝓕.le ⊤)).measurable.aemeasurable
  · rw [← covered_sub_const_iff_of_bddBelow ha hc hX h0
      ((exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk ha hc).1 hne) x,
      covered_iff_exists_admissibleGain (isStableProcessSpace_localizedGains ha hc)]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨G, hG, rfl⟩, h⟩
      exact ⟨G, hG, h.mono fun ω hω ↦ sub_le_iff_le_add'.2 hω⟩
    · rintro ⟨G, hG, h⟩
      exact ⟨_, ⟨G, hG, rfl⟩, h.mono fun ω hω ↦ sub_le_iff_le_add'.1 hω⟩

end Continuous

section Jumps

variable {ι : Type*} [Fintype ι] {𝓕 : Filtration ℝ≥0 mΩ} {S : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  [IsProbabilityMeasure P] [𝓕.IsComplete P]

/-- **Prices with jumps.** For finitely many prices which are integrators, for a complete filtration
and with at least one separating law, the admissible gains on `[0, T]` and the separating laws are a
superhedging pair. The prices need not be locally bounded. -/
theorem isSuperhedgingPair_separatingLaws (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty) :
    IsSuperhedgingPair P (admissibleGains 𝓕 P S T)
      (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) :=
  .of_measurable (fun _ hk ↦ ((stronglyMeasurable_of_mem_admissibleGains hk).mono
    (𝓕.le T)).measurable.aemeasurable) (fun _ hQ ↦ hQ.1) hne fun x _ _ hX h0 ↦
      exists_le_add_admissibleGain_iff_separatingLaws hS hne hX.aestronglyMeasurable h0 x

/-- **Locally bounded prices with jumps.** For finitely many prices which are locally bounded
integrators, for a complete filtration and with at least one equivalent local martingale law, the
admissible gains on `[0, T]` and these laws are a superhedging pair. -/
theorem isSuperhedgingPair_admissibleGains (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω))
    (hne : (localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω).Nonempty) :
    IsSuperhedgingPair P (admissibleGains 𝓕 P S T)
      (localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω) := by
  rw [← separatingLaws_admissibleGains hS hb] at hne ⊢
  exact isSuperhedgingPair_separatingLaws hS hne

end Jumps

end MathFinLib
