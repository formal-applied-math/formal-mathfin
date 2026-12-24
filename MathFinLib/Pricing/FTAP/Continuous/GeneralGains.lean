/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.FatouClosed
public import MathFinLib.Pricing.FTAP.Continuous.IntegralGains
public import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegralRules

/-!
# Admissible gains from general trading strategies

Let the prices `S i` of finitely many assets be integrators, possibly with jumps. A strategy is a
vector `H` of predictable processes which is integrable against `S`, neither bounded nor locally
bounded, and its gains are the vector integral `∫ H dS`. The gains are **admissible** on `[0, T]` if
they stay above a constant `-a` there: the losses of the investor are limited. The final gains of
the admissible strategies form a convex cone, and in it the definitions of no arbitrage and of no
free lunch with vanishing risk are those of Delbaen and Schachermayer.

**Losses before the end.** Without arbitrage an admissible gain which ends above `-b` never falls
below `-b`: otherwise buy the strategy at a time when its gain is below `-b`, and hold it to the
end. So the final gain alone decides how much a strategy may lose.

**Vanishing risk.** There is no free lunch with vanishing risk if and only if there is no arbitrage
and the final gains of the strategies whose losses are at most `1` are bounded in probability.

## Main definitions

* `IsAdmissibleIntegral`: a vector integral which is at least `-a` on `[0, T]`.
* `admissibleGains`: the final gains of admissible strategies.
* `Market.admissibleGains`: the same for the deflated prices of a market.

## Main results

* `admissibleGainsCone`: the final gains form a convex cone.
* `noFreeLunchVanishingRisk_simple`: no free lunch with vanishing risk for general strategies
  implies the same for simple ones.
* `admissibleGains_stoppedProcess`: the gains on `[0, T]` see the prices up to `T` only.
* `admissibleGains_eq_of_isEquivProbMeasure`: equivalent laws have the same admissible gains.
* `IsAdmissibleIntegral.of_noArbitrage`: without arbitrage the final gain bounds the losses.
* `noFreeLunchVanishingRisk_admissibleGains_iff`: no arbitrage and boundedness in probability.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994], Sections 2 and 3

## Tags

admissible strategy, stochastic integral, no arbitrage, no free lunch with vanishing risk,
boundedness in probability, JEL G13, MSC 60H05, MSC 91G20
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m} {S : ι → ℝ≥0 → Ω → ℝ} {H : ι → ℝ≥0 × Ω → ℝ} {Y Z : ℝ≥0 → Ω → ℝ}
  {T s : ℝ≥0} {a b : ℝ}

/-! ### Admissible gains -/

/-- `Y` is the gain of an **admissible strategy** on `[0, T]` whose losses are at most `a`: the
vector integral `∫ H dS` of some integrable predictable `H`, with `Y t ≥ -a` for all `t ≤ T`. All
`S i` are integrators then, since this is part of `IsVectorIntegral`. -/
structure IsAdmissibleIntegral (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (S : ι → ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (a : ℝ) (Y : ℝ≥0 → Ω → ℝ) : Prop where
  exists_integrand : ∃ H, IsVectorIntegral 𝓕 P S H Y
  le : ∀ᵐ ω ∂P, ∀ t ≤ T, -a ≤ Y t ω

/-- The gains at the time `T` of all admissible strategies on `[0, T]`, each with its own bound on
the losses. Delbaen and Schachermayer write `K₀`. The set is empty if some `S i` is not an
integrator: then nothing is integrable, not even `H = 0`. The theorems on this set ask that all
`S i` are integrators, or have a hypothesis which gives it (`isIntegrator_of_mem_admissibleGains`).
-/
def admissibleGains (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (S : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    Set (Ω → ℝ) :=
  {g | ∃ a Y, IsAdmissibleIntegral 𝓕 P S T a Y ∧ g = Y T}

/-- The final gains of admissible strategies in a market whose prices, in units of the numéraire,
are stopped at `T`. -/
noncomputable def Market.admissibleGains (M : Market ι Ω) (T : ℝ≥0) : Set (Ω → ℝ) :=
  MathFinLib.admissibleGains M.𝓕 M.P (M.priceGain T) T

theorem IsAdmissibleIntegral.mem_admissibleGains (h : IsAdmissibleIntegral 𝓕 P S T a Y) :
    Y T ∈ admissibleGains 𝓕 P S T := ⟨a, Y, h, rfl⟩

/-- If there is an admissible gain at all, then all prices are integrators. -/
theorem isIntegrator_of_mem_admissibleGains {g : Ω → ℝ} (hg : g ∈ admissibleGains 𝓕 P S T)
    (i : ι) : IsIntegrator 𝓕 P (S i) := by
  obtain ⟨_, _, hY, -⟩ := hg
  obtain ⟨_, hH⟩ := hY.exists_integrand
  exact hH.integrator i

theorem IsAdmissibleIntegral.mono (h : IsAdmissibleIntegral 𝓕 P S T a Y) (hab : a ≤ b) :
    IsAdmissibleIntegral 𝓕 P S T b Y :=
  ⟨h.exists_integrand, h.le.mono fun _ hω t ht ↦ (neg_le_neg hab).trans (hω t ht)⟩

theorem IsAdmissibleIntegral.stronglyMeasurable (h : IsAdmissibleIntegral 𝓕 P S T a Y) (t : ℝ≥0) :
    StronglyMeasurable[𝓕 t] (Y t) :=
  let ⟨_, hY⟩ := h.exists_integrand
  hY.adapted t

theorem stronglyMeasurable_of_mem_admissibleGains {g : Ω → ℝ} (hg : g ∈ admissibleGains 𝓕 P S T) :
    StronglyMeasurable[𝓕 T] g := by
  obtain ⟨a, Y, hY, rfl⟩ := hg
  exact hY.stronglyMeasurable T

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

theorem IsAdmissibleIntegral.add (hY : IsAdmissibleIntegral 𝓕 P S T a Y)
    (hZ : IsAdmissibleIntegral 𝓕 P S T b Z) : IsAdmissibleIntegral 𝓕 P S T (a + b) (Y + Z) := by
  obtain ⟨H, hH⟩ := hY.exists_integrand
  obtain ⟨G, hG⟩ := hZ.exists_integrand
  refine ⟨⟨_, by simpa only [one_smul] using hH.add_smul hG 1⟩, ?_⟩
  filter_upwards [hY.le, hZ.le] with ω h1 h2 t ht
  rw [neg_add]
  exact add_le_add (h1 t ht) (h2 t ht)

/-- The strategy which does nothing. -/
theorem isAdmissibleIntegral_zero (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (T : ℝ≥0) :
    IsAdmissibleIntegral 𝓕 P S T 0 (0 : ℝ≥0 → Ω → ℝ) := by
  have h0 : IsVectorIntegral 𝓕 P S (0 : ι → ℝ≥0 × Ω → ℝ) (sumInt 𝓕 P S 0) :=
    isVectorIntegral_sumInt hS (fun _ ↦ stronglyMeasurable_const)
      fun _ ↦ isLocallyBounded_of_bounded (c := 0) (by simp)
  exact ⟨by simpa only [zero_smul] using h0.exists_smul 0, .of_forall fun ω t _ ↦ by simp⟩

theorem IsAdmissibleIntegral.smul (hY : IsAdmissibleIntegral 𝓕 P S T a Y) {c : ℝ} (hc : 0 ≤ c) :
    IsAdmissibleIntegral 𝓕 P S T (c * a) (c • Y) := by
  obtain ⟨H, hH⟩ := hY.exists_integrand
  refine ⟨hH.exists_smul c, ?_⟩
  filter_upwards [hY.le] with ω h1 t ht
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (h1 t ht) hc

/-- **The final gains of admissible strategies form a convex cone.** -/
def admissibleGainsCone (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (T : ℝ≥0) :
    PointedCone ℝ (Ω → ℝ) where
  carrier := admissibleGains 𝓕 P S T
  zero_mem' := (isAdmissibleIntegral_zero hS T).mem_admissibleGains
  add_mem' := by
    rintro _ _ ⟨a, Y, hY, rfl⟩ ⟨b, Z, hZ, rfl⟩
    exact (hY.add hZ).mem_admissibleGains
  smul_mem' := by
    rintro c _ ⟨a, Y, hY, rfl⟩
    exact (hY.smul c.2).mem_admissibleGains

@[simp]
theorem coe_admissibleGainsCone (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (T : ℝ≥0) :
    (admissibleGainsCone hS T : Set (Ω → ℝ)) = admissibleGains 𝓕 P S T := rfl

/-- **General strategies include the simple ones**: no free lunch with vanishing risk for the
admissible gains of general strategies implies the same for the admissible gains of simple
strategies, which hold bounded amounts between finitely many fixed dates. The converse is not
claimed. -/
theorem noFreeLunchVanishingRisk_simple (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (h : Payoff.NoFreeLunchVanishingRisk P (admissibleGains 𝓕 P S T)) :
    Payoff.NoFreeLunchVanishingRisk P {g | ∃ (a : ℝ) (V : ι → SimpleProcess ℝ 𝓕),
      (∀ᵐ ω ∂P, ∀ t ≤ T, -a ≤ ∑ i, simpleInt (V i) (S i) t ω) ∧
        g = fun ω ↦ ∑ i, simpleInt (V i) (S i) T ω} := by
  refine h.anti ?_
  rintro _ ⟨a, V, ha, rfl⟩
  refine ⟨a, ∑ i, simpleInt (V i) (S i), ⟨⟨_, isVectorIntegral_simple hS V⟩, ?_⟩, ?_⟩
  · simpa only [Finset.sum_apply] using ha
  · ext ω
    simp only [Finset.sum_apply]

/-- **The gains on `[0, T]` see the prices up to `T` only**: stopping the prices at `T` does not
change the final gains of admissible strategies. -/
theorem admissibleGains_stoppedProcess (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (T : ℝ≥0) :
    admissibleGains 𝓕 P (fun i ↦ stoppedProcess (S i) fun _ ↦ (T : WithTop ℝ≥0)) T
      = admissibleGains 𝓕 P S T := by
  have hT := isStoppingTime_const 𝓕 T
  ext g
  constructor
  · rintro ⟨a, Y, ⟨⟨H, hY⟩, hle⟩, rfl⟩
    exact ⟨a, Y, ⟨⟨_, (isVectorIntegral_stoppedProcess_iff hS hY.predictable hT).1 hY⟩, hle⟩, rfl⟩
  · rintro ⟨a, Y, ⟨⟨H, hY⟩, hle⟩, rfl⟩
    have e {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
        stoppedProcess Y (fun _ ↦ (T : WithTop ℝ≥0)) t ω = Y t ω :=
      stoppedProcess_eq_of_le (WithTop.coe_le_coe.2 ht)
    refine ⟨a, _, ⟨⟨H, (isVectorIntegral_stoppedProcess_iff hS hY.predictable hT).2
      (hY.stoppedProcess hT)⟩, hle.mono fun ω hω t ht ↦ (hω t ht).trans_eq (e ht ω).symm⟩, ?_⟩
    funext ω
    exact (e le_rfl ω).symm

/-- **Without arbitrage the final gain bounds the losses.** If an admissible strategy ends with at
least `-b`, its losses are at most `b` on all of `[0, T]`. -/
theorem IsAdmissibleIntegral.of_noArbitrage (hY : IsAdmissibleIntegral 𝓕 P S T a Y)
    (h : Payoff.NoArbitrage P (admissibleGains 𝓕 P S T))
    (hb : ∀ᵐ ω ∂P, -b ≤ Y T ω) : IsAdmissibleIntegral 𝓕 P S T b Y := by
  obtain ⟨H, hH⟩ := hY.exists_integrand
  -- at each fixed time the losses are at most `b`
  have key (s : ℝ≥0) (hs : s ≤ T) : ∀ᵐ ω ∂P, -b ≤ Y s ω := by
    let A : Set Ω := {ω | Y s ω < -b}
    have hA : MeasurableSet[𝓕 s] A := measurableSet_lt (hH.adapted s).measurable measurable_const
    obtain ⟨G, Z, hG, hZ⟩ := hH.exists_between hs hA
    have hZa : IsAdmissibleIntegral 𝓕 P S T (max (a - b) 0) Z := by
      refine ⟨⟨G, hG⟩, ?_⟩
      filter_upwards [hZ, hY.le] with ω h1 h2 t ht
      rw [h1 t, neg_le]
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω, min_eq_left ht]
        rcases le_total t s with hts | hts
        · rw [min_eq_left hts, sub_self, neg_zero]
          exact le_max_right _ _
        · rw [min_eq_right hts]
          have h3 : Y s ω < -b := hω
          exact le_max_of_le_left (by linarith [h2 t ht])
      · rw [indicator_of_notMem hω, neg_zero]
        exact le_max_right _ _
    have h0 := h _ hZa.mem_admissibleGains (by
      filter_upwards [hZ, hb] with ω h1 h2
      rw [h1 T, min_self, min_eq_right hs]
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω]
        have h3 : Y s ω < -b := hω
        exact sub_nonneg.2 (h3.le.trans h2)
      · rw [indicator_of_notMem hω, Pi.zero_apply])
    filter_upwards [h0, hZ, hb] with ω h1 h2 h3
    refine not_lt.1 fun hω ↦ ?_
    rw [h2 T, min_self, min_eq_right hs, indicator_of_mem (show ω ∈ A from hω)] at h1
    have h4 : Y T ω - Y s ω = 0 := h1
    linarith
  -- hence at all times, by right continuity
  refine ⟨⟨H, hH⟩, ?_⟩
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have h1 : ∀ᵐ ω ∂P, ∀ s ∈ D, s ≤ T → -b ≤ Y s ω :=
    (ae_ball_iff hD).2 fun s _ ↦ by
      by_cases hs : s ≤ T
      · exact (key s hs).mono fun _ h _ ↦ h
      · exact .of_forall fun _ h ↦ absurd h hs
  filter_upwards [h1, hb] with ω h1 h2 t ht
  rcases ht.eq_or_lt with rfl | ht
  · exact h2
  refine ge_of_tendsto_of_frequently ((hH.cadlag ω).isRightContinuous t) ?_
  refine frequently_iff.2 fun {U} hU ↦ ?_
  obtain ⟨u, hu, hU⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' ht).1 hU
  obtain ⟨s, hs, hts, hsu⟩ := hDd.exists_between (lt_min hu ht)
  exact ⟨s, hU ⟨hts, hsu.trans_le (min_le_left _ _)⟩, h1 s hs (hsu.trans_le (min_le_right _ _)).le⟩

/-- Equivalent laws have the same admissible gains, if `P` is finite and the filtration complete. -/
theorem admissibleGains_eq_of_isEquivProbMeasure {Q : Measure Ω} (hQ : IsEquivProbMeasure P Q) :
    admissibleGains 𝓕 Q S T = admissibleGains 𝓕 P S T := by
  have := hQ.isProb
  ext g
  refine exists₂_congr fun a Y ↦ and_congr_left fun _ ↦ ⟨fun h ↦ ⟨?_, hQ.ac'.ae_le h.le⟩,
    fun h ↦ ⟨?_, hQ.ac.ae_le h.le⟩⟩
  · exact h.exists_integrand.imp fun H hY ↦
      (isVectorIntegral_iff_of_absolutelyContinuous hQ.ac hQ.ac').1 hY
  · exact h.exists_integrand.imp fun H hY ↦
      (isVectorIntegral_iff_of_absolutelyContinuous hQ.ac hQ.ac').2 hY

/-- **No free lunch with vanishing risk** means: there is no arbitrage, and the final gains of the
strategies whose losses are at most `1` are bounded in probability. -/
theorem noFreeLunchVanishingRisk_admissibleGains_iff (hS : ∀ i, IsIntegrator 𝓕 P (S i)) :
    Payoff.NoFreeLunchVanishingRisk P (admissibleGains 𝓕 P S T) ↔
      Payoff.NoArbitrage P (admissibleGains 𝓕 P S T) ∧ ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 < R ∧
        ∀ Y, IsAdmissibleIntegral 𝓕 P S T 1 Y → P.real {ω | R ≤ Y T ω} < δ := by
  have hm : ∀ g ∈ admissibleGainsCone hS T, AEStronglyMeasurable g P := fun g hg ↦
    ((stronglyMeasurable_of_mem_admissibleGains hg).mono (𝓕.le T)).aestronglyMeasurable
  constructor
  · intro h
    refine ⟨h.noArbitrage hm, fun δ hδ ↦ ?_⟩
    obtain ⟨R, hR, h1⟩ := Payoff.NoFreeLunchVanishingRisk.bounded_in_probability
      (K := admissibleGainsCone hS T) h hm 1 hδ
    exact ⟨R, hR, fun Y hY ↦ h1 _ hY.mem_admissibleGains (hY.le.mono fun ω hω ↦ hω T le_rfl)⟩
  · rintro ⟨hna, hb⟩
    refine (Payoff.noFreeLunchVanishingRisk_iff (K := admissibleGainsCone hS T)).2
      fun A hA hc ↦ ?_
    by_contra hA0
    obtain ⟨R, hR, h1⟩ := hb (P.real A) (ENNReal.toReal_pos hA0 (measure_ne_top P A))
    -- cover `A` up to a loss of `ε = 1 / (R + 1)`, and take `1 / ε` times that strategy
    obtain ⟨x, ⟨a, Y, hY, rfl⟩, hx⟩ := hc (R + 1)⁻¹ (by positivity)
    have hY1 : IsAdmissibleIntegral 𝓕 P S T (R + 1)⁻¹ Y := hY.of_noArbitrage hna (by
      filter_upwards [hx] with ω hω
      refine le_trans ?_ hω
      rw [neg_eq_zero_sub]
      gcongr
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    have h2 := hY1.smul (c := R + 1) (by positivity)
    rw [mul_inv_cancel₀ (by positivity : R + 1 ≠ 0)] at h2
    refine (h1 _ h2).not_ge (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_))
    filter_upwards [hx] with ω hω hωA
    rw [indicator_of_mem hωA] at hω
    change R ≤ (R + 1) * Y T ω
    calc R = (R + 1) * (1 - (R + 1)⁻¹) := by field_simp; ring
      _ ≤ (R + 1) * Y T ω := by gcongr

end MathFinLib
