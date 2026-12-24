/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.WealthClosed
public import MathFinLib.Probability.Martingales.Semimartingale.SigmaMartingale

/-!
# The first fundamental theorem of asset pricing for prices with jumps

The theorem of Delbaen and Schachermayer in continuous time. The prices `S i` of finitely many
assets are integrators, possibly with jumps, on a probability space with a filtration which is
complete; the filtration need not be right-continuous. A strategy is a predictable vector which is
integrable against `S`, neither bounded nor simple, and it is admissible if its gains on `[0, T]`
stay above a constant.

**Separating laws.** There is no free lunch with vanishing risk for the final gains of admissible
strategies if and only if there is a *separating law*: an equivalent probability under which each of
these gains has a mean, and the mean is not positive. This holds for all integrators, also for
prices with unbounded jumps. The proof combines the closedness of the set of superhedgeable claims
with the theorems of Krein and Šmulian and of Kreps and Yan.

**Local martingale laws.** If the prices are locally bounded, which includes prices whose jumps
are bounded, then the separating laws are precisely the equivalent local martingale laws. In one
direction the investor holds one unit of an asset, or shorts it, between two dates on an event known
at the first, until the price leaves a bounded region. The other direction is the theorem of Ansel
and Stricker: a stochastic integral against a local martingale which is bounded below is a
supermartingale. It holds for σ-martingales and needs no local boundedness.

**Markets.** For the prices of a market in units of its numéraire the equivalent local martingale
laws are the local pricing laws on `[0, T]`. For prices with continuous paths the absence of free
lunches in the sense of `ProbabilityTheory.NoFreeLunchVanishingRisk`, which is stated with simple
strategies and their admissible limits, holds exactly when the prices are integrators and there is
no free lunch for general strategies.

## Main results

* `integral_admissibleGains_nonpos`: admissible gains have means, not positive, under an equivalent
  σ-martingale law.
* `separatingLaws_admissibleGains`: for locally bounded prices the separating laws are the
  equivalent local martingale laws.
* `separatingLaws_nonempty_iff_noFreeLunchVanishingRisk`: the theorem with separating laws, for all
  integrators (Theorem 4.1 of the 1998 paper; σ-martingale laws are in `SigmaMartingaleLaw`).
* `localMartingaleLaws_nonempty_iff_noFreeLunchVanishingRisk`: the theorem of Delbaen and
  Schachermayer for locally bounded prices.
* `Market.localPricingLaws_nonempty_iff_noFreeLunchVanishingRisk`: the theorem for a market.
* `Market.noFreeLunchVanishingRisk_admissibleGains_iff_continuousGains`: for continuous prices
  which are integrators, general and simple strategies give the same notion.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994], Theorem 1.1 and Corollary 1.2
* [F. Delbaen and W. Schachermayer, *The fundamental theorem of asset pricing for unbounded
  stochastic processes*][DelbaenSchachermayer1998], Theorem 4.1 (separating laws without a bound on
  the prices)
* [J.-P. Ansel and C. Stricker, *Couverture des actifs contingents et prix
  maximum*][AnselStricker1994], Section 3
* [F. Delbaen and W. Schachermayer, *The Mathematics of Arbitrage*][DelbaenSchachermayer],
  Chapters 8 and 9
* [C. Cuchiero and J. Teichmann, *A convergence result for the Emery topology and a variant of the
  proof of the fundamental theorem of asset pricing*][CuchieroTeichmann2015]
* [Yu. M. Kabanov, *On the FTAP of Kreps–Delbaen–Schachermayer*][Kabanov1997]

## Tags

fundamental theorem of asset pricing, no free lunch with vanishing risk, separating measure,
equivalent local martingale measure, semimartingale, admissible strategy, JEL G13, MSC 60G44,
MSC 60H05, MSC 91G20
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {P Q : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m} {S : ι → ℝ≥0 → Ω → ℝ} {H : ι → ℝ≥0 × Ω → ℝ} {X Y Z : ℝ≥0 → Ω → ℝ}
  {T s : ℝ≥0} {a b : ℝ}

/-! ### From a pricing law to the absence of free lunches -/

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

/-- **Admissible gains have no positive mean** under an equivalent probability `Q` which makes all
prices `S i` σ-martingales. The prices need not be locally bounded. -/
theorem integral_admissibleGains_nonpos (hQ : IsEquivProbMeasure P Q)
    (hS : ∀ i, IsSigmaMartingale 𝓕 Q (S i)) {g : Ω → ℝ} (hg : g ∈ admissibleGains 𝓕 P S T) :
    Integrable g Q ∧ ∫ ω, g ω ∂Q ≤ 0 := by
  have := hQ.isProb
  have : 𝓕.IsComplete Q := .of_absolutelyContinuous hQ.ac'
  obtain ⟨a, Y, ⟨⟨H, hY⟩, hle⟩, rfl⟩ := hg
  exact ((isVectorIntegral_iff_of_absolutelyContinuous hQ.ac hQ.ac').2
    hY).integrable_and_integral_nonpos hS (integrable_const (-a)) (hQ.ac.ae_le hle)

/-- **An equivalent σ-martingale law excludes free lunches with vanishing risk**: if all prices
`S i` are σ-martingales under a probability equivalent to `P`, there is no free lunch with vanishing
risk for the admissible gains on `[0, T]`. The prices need not be locally bounded. -/
theorem noFreeLunchVanishingRisk_of_isSigmaMartingale (hQ : IsEquivProbMeasure P Q)
    (hS : ∀ i, IsSigmaMartingale 𝓕 Q (S i)) :
    Payoff.NoFreeLunchVanishingRisk P (admissibleGains 𝓕 P S T) :=
  .of_mem_separatingLaws ⟨hQ, fun _ ↦ integral_admissibleGains_nonpos hQ hS⟩

/-! ### From a separating law to a local martingale law -/

/-- A bounded vector integral satisfies the martingale identity up to `T` under a separating law. -/
private lemma setIntegral_eq_of_separating
    (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T))
    (hY : IsVectorIntegral 𝓕 P S H Y) {c : ℝ} (hc : ∀ t ω, |Y t ω| ≤ c) {s u : ℝ≥0} (hsu : s ≤ u)
    (hu : u ≤ T) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    ∫ ω in A, Y s ω ∂Q = ∫ ω in A, Y u ω ∂Q := by
  have := hQ.1.isProb
  obtain ⟨G, Z, hG, hZ⟩ := hY.exists_between hsu hA
  have hZb : ∀ᵐ ω ∂P, ∀ t, |Z t ω| ≤ 2 * c := by
    filter_upwards [hZ] with ω hω t
    rw [hω t, two_mul]
    have h := norm_indicator_le_norm_self (s := A) (fun ω ↦ Y (min t u) ω - Y (min t s) ω) ω
    simp only [Real.norm_eq_abs] at h
    exact h.trans ((abs_sub _ _).trans (add_le_add (hc _ _) (hc _ _)))
  have hle {c' : ℝ} (hc' : |c'| = 1) : ∫ ω, c' * Z T ω ∂Q ≤ 0 := by
    have h : IsAdmissibleIntegral 𝓕 P S T (2 * c) (c' • Z) := by
      refine ⟨hG.exists_smul c', hZb.mono fun ω hω t _ ↦ (abs_le.1 ?_).1⟩
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, hc', one_mul]
      exact hω t
    exact (hQ.2 _ h.mem_admissibleGains).2
  have h0 : ∫ ω, Z T ω ∂Q = 0 := by
    have h1 := hle (c' := 1) (by simp)
    have h2 := hle (c' := -1) (by simp)
    rw [integral_const_mul] at h1 h2
    linarith
  have hi (t : ℝ≥0) : Integrable (Y t) Q :=
    .of_bound ((hY.adapted t).mono (𝓕.le t)).aestronglyMeasurable c (.of_forall (hc t))
  have e : ∫ ω, Z T ω ∂Q = ∫ ω in A, (Y u ω - Y s ω) ∂Q := by
    rw [← integral_indicator (𝓕.le s _ hA)]
    refine integral_congr_ae (hQ.1.ac.ae_le ?_)
    filter_upwards [hZ] with ω hω
    rw [hω T, min_eq_right hu, min_eq_right (hsu.trans hu)]
  rw [e, integral_sub (hi u).integrableOn (hi s).integrableOn] at h0
  linarith

/-- **A separating law is a local martingale law** for a locally bounded price: under a separating
law for the admissible gains, the increments of the price `S i` from the time `0`, stopped at `T`,
are a local martingale. The other prices need not be locally bounded. -/
theorem isLocalMartingale_of_mem_separatingLaws (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) (i : ι)
    (hb : IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω)) :
    IsLocalMartingale (fun t ω ↦ S i (min t T) ω - S i 0 ω) 𝓕 Q := by
  classical
  have := hQ.1.isProb
  obtain ⟨ρ, c, hρ, hc⟩ := hb
  refine ⟨ρ, ⟨⟨hρ.isStoppingTime, hQ.1.ac.ae_le hρ.tendsto_top⟩, hQ.1.ac.ae_le hρ.mono⟩, fun n ↦ ?_⟩
  rw [stoppedProcess_indicator_of_zero fun ω ↦ by simp]
  have hW := (isVectorIntegral_single hS i).stoppedProcess (hρ.isStoppingTime n)
  set W : ℝ≥0 → Ω → ℝ := stoppedProcess (fun t ω ↦ S i t ω - S i 0 ω) (ρ n)
  have hWc (t : ℝ≥0) (ω : Ω) : |W t ω| ≤ |c n| := by
    set u := (min (t : WithTop ℝ≥0) (ρ n ω)).untopA
    change |S i u ω - S i 0 ω| ≤ _
    rcases eq_zero_or_pos u with h0 | h0
    · rw [h0, sub_self, abs_zero]
      exact abs_nonneg _
    · exact (hc n ω u h0 ((coe_untopA_min _ _).trans_le (min_le_right _ _))).trans (le_abs_self _)
  have e : stoppedProcess (fun t ω ↦ S i (min t T) ω - S i 0 ω) (ρ n) = fun t ↦ W (min t T) := by
    funext t ω
    change S i (min (min (t : WithTop ℝ≥0) (ρ n ω)).untopA T) ω - S i 0 ω
      = S i (min ((min t T : ℝ≥0) : WithTop ℝ≥0) (ρ n ω)).untopA ω - S i 0 ω
    congr 2
    rw [← WithTop.coe_inj, WithTop.coe_min, coe_untopA_min, coe_untopA_min, WithTop.coe_min,
      min_right_comm]
  rw [e]
  refine ⟨martingale_iff_setIntegral_eq.2 ⟨fun t ↦ (hW.adapted _).mono (𝓕.mono (min_le_left t T)),
    fun t ↦ .of_bound ((hW.adapted _).mono (𝓕.le _)).aestronglyMeasurable |c n|
      (.of_forall (hWc _)), fun s t hst A hA ↦ ?_⟩, fun ω ↦
    (hW.cadlag ω).comp_of_monotone_of_continuous (ψ := (min · T))
      (fun _ _ h ↦ min_le_min_right T h) (by fun_prop)⟩
  rcases le_total s T with hs | hs
  · rw [min_eq_left hs]
    exact setIntegral_eq_of_separating hQ hW hWc (le_min hst hs) (min_le_right _ _) hA
  · rw [min_eq_right hs, min_eq_right (hs.trans hst)]

/-- **Separating laws are local martingale laws.** For locally bounded prices the equivalent
probabilities under which every admissible gain has a mean, and the mean is not positive, are
precisely those which make the increments of each price from the time `0`, stopped at `T`, a local
martingale. -/
theorem separatingLaws_admissibleGains (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω)) :
    Payoff.separatingLaws P (admissibleGains 𝓕 P S T)
      = localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω := by
  refine Subset.antisymm
    (fun Q hQ ↦ ⟨hQ.1, fun i ↦ isLocalMartingale_of_mem_separatingLaws hS hQ i (hb i)⟩)
    fun Q ⟨hQ, hM⟩ ↦ ⟨hQ, ?_⟩
  have := hQ.isProb
  have : 𝓕.IsComplete Q := .of_absolutelyContinuous hQ.ac'
  rw [← admissibleGains_stoppedProcess hS]
  refine fun _ ↦ integral_admissibleGains_nonpos hQ fun i ↦ ?_
  have hT := (hS i).stoppedProcess (isStoppingTime_const 𝓕 T)
  have e (t : ℝ≥0) (ω : Ω) :
      stoppedProcess (S i) (fun _ ↦ (T : WithTop ℝ≥0)) t ω = S i (min t T) ω := by
    simp only [stoppedProcess, ← WithTop.coe_min, coe_untopA]
  refine (isSigmaMartingale_of_isLocalMartingale (hM i) (fun t ↦ ?_) fun ω ↦ ?_).congr_ae
    hT.adapted hT.cadlag (.of_forall fun ω t ↦ ?_)
  · exact (((hS i).adapted _).mono (𝓕.mono (min_le_left t T))).sub
      (((hS i).adapted 0).mono (𝓕.mono zero_le))
  · refine IsCadlag.sub ?_ .const
    simpa only [e] using hT.cadlag ω
  · change S i (min t T) ω - S i 0 ω - (S i (min 0 T) ω - S i 0 ω) = _
    rw [e, e, min_eq_left (zero_le (a := T)), sub_self, sub_zero]

/-! ### The theorem of Delbaen and Schachermayer -/

section FTAP

variable {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsComplete P]

/-- **The first fundamental theorem with separating laws.** Let the prices `S i` of finitely many
assets be integrators, possibly with unbounded jumps, on a probability space with a complete
filtration. An equivalent probability under which every admissible gain on `[0, T]` has a mean, and
the mean is not positive, exists if and only if there is no free lunch with vanishing risk for these
gains. -/
theorem separatingLaws_nonempty_iff_noFreeLunchVanishingRisk
    (hS : ∀ i, IsIntegrator 𝓕 P (S i)) :
    (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty ↔
      Payoff.NoFreeLunchVanishingRisk P (admissibleGains 𝓕 P S T) := by
  refine ⟨fun ⟨Q, hQ⟩ ↦ .of_mem_separatingLaws hQ, fun h ↦ ?_⟩
  have hm : ∀ g ∈ admissibleGainsCone hS T, AEStronglyMeasurable g P := fun g hg ↦
    ((stronglyMeasurable_of_mem_admissibleGains hg).mono (𝓕.le T)).aestronglyMeasurable
  obtain ⟨Q, hQ, hsep⟩ := (Payoff.IsFatouClosed.exists_separating_iff_noArbitrage
    (K := admissibleGainsCone hS T) (isFatouClosed_admissibleGains hS h) hm).2 (h.noArbitrage hm)
  refine ⟨Q, (Payoff.mem_separatingLaws_iff hQ hm ?_).2 hsep⟩
  rintro _ ⟨a, Y, hY, rfl⟩
  exact ⟨a, hY.le.mono fun ω hω ↦ hω T le_rfl⟩

/-- **The first fundamental theorem of asset pricing** (Delbaen–Schachermayer). Let the prices `S i`
of finitely many assets be integrators, locally bounded and possibly with jumps, on a probability
space with a complete filtration. Some equivalent probability makes the increments of each price
from the time `0`, stopped at `T`, a local martingale if and only if there is no free lunch with
vanishing risk for the admissible gains of general predictable strategies on `[0, T]`.

Only the increments `S i t - S i 0` have to be locally bounded, so the initial prices may be neither
bounded nor integrable. The filtration need not be right-continuous. Then local boundedness and the
local martingale property both use stopping times of `𝓕` itself: the hypothesis asks more, and the
conclusion gives more, than the same words with the right-continuous filtration. -/
theorem localMartingaleLaws_nonempty_iff_noFreeLunchVanishingRisk
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω)) :
    (localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω).Nonempty ↔
      Payoff.NoFreeLunchVanishingRisk P (admissibleGains 𝓕 P S T) := by
  rw [← separatingLaws_admissibleGains hS hb,
    separatingLaws_nonempty_iff_noFreeLunchVanishingRisk hS]

end FTAP

namespace Market

variable {M : Market ι Ω}

omit [Fintype ι] in
/-- For prices which are càdlàg on `[0, T]`, a local pricing law is an equivalent probability under
which the gain of each asset is a local martingale of the market filtration. -/
theorem mem_localPricingLaws_iff (hc : ∀ i ω, IsCadlag fun t ↦ M.deflated i (min t T) ω) :
    Q ∈ M.localPricingLaws T ↔
      IsEquivProbMeasure M.P Q ∧ ∀ i, IsLocalMartingale (M.priceGain T i) M.𝓕 Q := by
  refine ⟨fun hQ ↦ ⟨hQ.1, fun i ↦ isLocalMartingale_gain_of_mem_localPricingLaws hQ i (hc i)⟩,
    fun ⟨hQ, h⟩ ↦ ⟨hQ, fun i ↦ ?_⟩⟩
  have := hQ.isProb
  refine isLocalMartingale_interval ?_
  have e : (fun t ω ↦ M.deflated i (min t T) ω)
      = M.priceGain T i + fun _ ↦ M.deflated i 0 := by
    funext t ω
    simp [priceGain]
  rw [e]
  exact isLocalMartingale_add (h i) (isLocalMartingale_const (M.stronglyAdapted_deflated i 0))

omit [Fintype ι] in
/-- The gains of the prices are the increments of the gains. -/
private lemma priceGain_min_sub (i : ι) :
    (fun t ω ↦ M.priceGain T i (min t T) ω - M.priceGain T i 0 ω) = M.priceGain T i := by
  funext t ω
  simp [priceGain]

omit [Fintype ι] in
private lemma priceGain_sub (i : ι) :
    (fun t ω ↦ M.priceGain T i t ω - M.priceGain T i 0 ω) = M.priceGain T i := by
  funext t ω
  simp [priceGain]

/-- **The local pricing laws of a market are its separating laws**, for prices which are, in units
of the numéraire, càdlàg on `[0, T]`, integrators and locally bounded, and a filtration which is
complete for the law of the market, a finite measure. -/
theorem separatingLaws_admissibleGains [IsFiniteMeasure M.P] [M.𝓕.IsComplete M.P]
    (hc : ∀ i ω, IsCadlag fun t ↦ M.deflated i (min t T) ω)
    (hS : ∀ i, IsIntegrator M.𝓕 M.P (M.priceGain T i))
    (hb : ∀ i, IsLocallyBounded M.𝓕 M.P (Function.uncurry (M.priceGain T i))) :
    Payoff.separatingLaws M.P (M.admissibleGains T) = M.localPricingLaws T := by
  refine (MathFinLib.separatingLaws_admissibleGains hS fun i ↦ ?_).trans (Set.ext fun Q ↦ ?_)
  · rw [priceGain_sub]
    exact hb i
  · rw [show (fun i t ω ↦ M.priceGain T i (min t T) ω - M.priceGain T i 0 ω) = M.priceGain T from
      funext priceGain_min_sub]
    exact (mem_localPricingLaws_iff hc).symm

variable [IsProbabilityMeasure M.P] [M.𝓕.IsComplete M.P]

/-- **The first fundamental theorem for a market whose prices may jump.** Let the filtration be
complete for the law of the market, a probability, and let the price of each of the finitely many
assets, in units of the numéraire, be càdlàg on `[0, T]`, an integrator and locally bounded. There
is an equivalent local martingale law on `[0, T]` if and only if there is no free lunch with
vanishing risk for the admissible gains of general predictable strategies. -/
theorem localPricingLaws_nonempty_iff_noFreeLunchVanishingRisk
    (hc : ∀ i ω, IsCadlag fun t ↦ M.deflated i (min t T) ω)
    (hS : ∀ i, IsIntegrator M.𝓕 M.P (M.priceGain T i))
    (hb : ∀ i, IsLocallyBounded M.𝓕 M.P (Function.uncurry (M.priceGain T i))) :
    (M.localPricingLaws T).Nonempty ↔
      Payoff.NoFreeLunchVanishingRisk M.P (M.admissibleGains T) := by
  rw [← separatingLaws_admissibleGains hc hS hb]
  exact separatingLaws_nonempty_iff_noFreeLunchVanishingRisk hS

/-- **General and simple strategies in a market with continuous prices.** Let the prices, in units
of the numéraire, be continuous on `[0, T]`. Then there is no free lunch with vanishing risk in the
sense of `ProbabilityTheory.NoFreeLunchVanishingRisk`, which is stated with simple strategies,
stopped prices and their admissible limits, if and only if the prices are integrators and there is
no free lunch with vanishing risk for the admissible gains of general predictable strategies. So for
prices which are integrators the two conditions are the same.

The second condition does not contain the first: if some price is not an integrator, there are no
integrals against the vector of the prices, the set of admissible gains is empty, and the condition
on it says nothing. -/
theorem noFreeLunchVanishingRisk_admissibleGains_iff_continuousGains
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T)) :
    ProbabilityTheory.NoFreeLunchVanishingRisk (M.intervalFiltration T) M.P (M.continuousGains T) ↔
      (∀ i, IsIntegrator M.𝓕 M.P (M.priceGain T i)) ∧
        Payoff.NoFreeLunchVanishingRisk M.P (M.admissibleGains T) := by
  rw [← localPricingLaws_nonempty_iff hc]
  have h (i : ι) (ω : Ω) := continuous_priceGain (continuous_deflated_min hc i ω)
  have key (hS : ∀ i, IsIntegrator M.𝓕 M.P (M.priceGain T i)) :=
    localPricingLaws_nonempty_iff_noFreeLunchVanishingRisk
      (fun i ω ↦ (continuous_deflated_min hc i ω).isCadlag) hS fun i ↦
      isLocallyBounded_of_continuous (M.stronglyAdapted_priceGain T i) (h i)
  exact ⟨fun hQ ↦ have hS := isIntegrator_priceGain_of_continuousOn hc hQ
    ⟨hS, (key hS).1 hQ⟩, fun ⟨hS, hn⟩ ↦ (key hS).2 hn⟩

end Market

end MathFinLib
