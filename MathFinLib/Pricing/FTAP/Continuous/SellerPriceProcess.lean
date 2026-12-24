/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.OptionalDecompositionJumps
public import MathFinLib.Probability.Martingales.LowerBoundedLimit
public import MathFinLib.Probability.Martingales.RobustSnell.Envelope

/-!
# The seller's price process and the dynamic superhedge

Let a claim `B`, due at `T`, be bounded below, and let its means under all separating laws of the
prices have a common finite bound. At a date `t ≤ T` the seller's price of `B` is the essential
supremum of the conditional means `Q[B | 𝓕 t]` over the separating laws `Q`. The definition gives a
random variable for each `t` separately, up to null sets which depend on `t`. This file shows that
these values are those of one càdlàg process `V`, that `V t` is the least capital from which trading
after `t` covers `B`, and that `V` decomposes into the gain of one strategy and withdrawals.

* A strategy which starts at `s` with the seller's price at `s` and covers `B` at `T` has at each
  later date a wealth of at least the seller's price (`condExp_le_of_isVectorIntegral`). So the
  essential suprema form a supermartingale under every separating law.
* The càdlàg version of this supermartingale has the same values: it is at least each càdlàg
  martingale `Q[B | 𝓕 t]`, and at most the right limit at `t` of the wealth of the strategy which
  starts at `t`.
* The optional decomposition theorem, applied to `V`, gives the strategy.
* The equivalent σ-martingale laws, if there are any, give the same process as the separating laws
  (`isSellerPriceProcess_sigmaMartingaleLaws_iff`). For the proof the claim `B - Z`, on an event
  where the capital `Z` known at `t` is bounded, is priced by superhedging duality for both sets.

The prices are finitely many integrators and may jump. They need not be locally bounded. The
filtration is complete for the probability `P`, and for the existence of `V` it is right-continuous.

## Main definitions

* `MathFinLib.IsSellerPriceProcess`: an adapted càdlàg process whose value at each date up to `T` is
  the essential supremum of the conditional means of the claim over a set of laws.

## Main results

* `MathFinLib.exists_isSellerPriceProcess`: the seller's price process exists.
* `MathFinLib.IsSellerPriceProcess.ae_eq`: it is unique.
* `MathFinLib.IsSellerPriceProcess.le_iff_exists_hedge`: its value is the least capital that hedges.
* `MathFinLib.IsSellerPriceProcess.supermartingale`: it is a supermartingale under every separating
  law.
* `MathFinLib.IsSellerPriceProcess.exists_optionalDecomposition`: the dynamic superhedge.
* `MathFinLib.isSellerPriceProcess_sigmaMartingaleLaws_iff`: the σ-martingale laws give the same
  process.
* `MathFinLib.exists_isSellerPriceProcess_sigmaMartingaleLaws`: the seller's price process and the
  dynamic superhedge for these laws.

## References

* [D. O. Kramkov, *Optional decomposition of supermartingales and hedging contingent claims in
  incomplete security markets*][Kramkov1996], Theorem 3.2, for locally bounded prices and
  nonnegative claims
* [H. Föllmer and Yu. M. Kabanov, *Optional decomposition and Lagrange
  multipliers*][FollmerKabanov1998]
* [F. Delbaen and W. Schachermayer, *The fundamental theorem of asset pricing for unbounded
  stochastic processes*][DelbaenSchachermayer1998], for separating laws and σ-martingale laws

## Tags

superhedging, seller's price, essential supremum, optional decomposition, incomplete market, jumps,
JEL G11, JEL G13, MSC 60G44, MSC 60H05, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology MeasureTheory.Filtration

namespace MathFinLib

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsComplete P] {S : ι → ℝ≥0 → Ω → ℝ} {s t T : ℝ≥0}
  {V X Y : ℝ≥0 → Ω → ℝ} {ξ η : Ω → ℝ} {H : ι → ℝ≥0 × Ω → ℝ} {Q R : Measure Ω}

/-! ### The seller's price process -/

/-- The **seller's price process** of a claim `B` due at `T`, for a set `𝒬` of laws: an adapted
càdlàg process whose value at each `t ≤ T` is the essential supremum of the conditional means
`Q[B | 𝓕 t]` over the laws `Q ∈ 𝒬`. It is meant for laws under which `B` has a mean; for another law
Lean's conditional mean is `0`. -/
structure IsSellerPriceProcess (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (𝒬 : Set (Measure Ω))
    (T : ℝ≥0) (B : Ω → ℝ) (V : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : StronglyAdapted 𝓕 V
  cadlag : ∀ ω, IsCadlag (V · ω)
  isEssSup : ∀ t ≤ T, IsEssSup P ((fun Q ↦ Q[B | 𝓕 t]) '' 𝒬) (V t)

section SellerPrice

variable {B : Ω → ℝ} {b a : ℝ}

/-- Let `Z`, known at `s`, bound the conditional means of `B`. Then one integral, which is `0` up to
`s`, makes `Z` a bound for the essential suprema at all later dates. -/
private lemma exists_essSup_le (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty) (hs : s ≤ T)
    (hB : StronglyMeasurable[𝓕 T] B) (hBb : ∀ᵐ ω ∂P, b ≤ B ω)
    (hBi : ∀ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T), Integrable B Q)
    {Z : Ω → ℝ} (hZ : StronglyMeasurable[𝓕 s] Z)
    (h : ∀ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T), Q[B | 𝓕 s] ≤ᵐ[P] Z) :
    ∃ (H : ι → ℝ≥0 × Ω → ℝ) (N : ℝ≥0 → Ω → ℝ), IsVectorIntegral 𝓕 P S H N ∧
      (∀ᵐ ω ∂P, ∀ u ≤ s, N u ω = 0) ∧ (∃ c, ∀ᵐ ω ∂P, ∀ u ≤ T, c ≤ Z ω + N u ω) ∧
        ∀ u, s ≤ u → u ≤ T → ∀ Z', IsEssSup P ((fun Q ↦ Q[B | 𝓕 u]) ''
          Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) Z' → Z' ≤ᵐ[P] fun ω ↦ Z ω + N u ω := by
  obtain ⟨H, N, hN, hN0, ⟨c, hc⟩, hNB⟩ :=
    (forall_condExp_le_iff_exists_hedge hS hne hs hB hBb hBi hZ).1 h
  refine ⟨H, N, hN, hN0, ⟨c, hc⟩, fun u hsu hu Z' hZ' ↦ hZ'.least _ ?_ ?_⟩
  · exact ((hZ.mono (𝓕.le _)).measurable.add ((hN.adapted u).mono (𝓕.le _)).measurable).aemeasurable
  · rintro _ ⟨Q, hQ, rfl⟩
    exact condExp_le_of_isVectorIntegral hQ hN hN0 hZ hc (hBi _ hQ) hsu hu le_rfl hNB

/-- A strategy which superhedges `B` from the date `0` bounds the conditional means of `B`. -/
private lemma exists_forall_condExp_le (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty)
    (hB : StronglyMeasurable[𝓕 T] B) (hBb : ∀ᵐ ω ∂P, b ≤ B ω)
    (hBa : ∀ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T),
      Integrable B Q ∧ ∫ ω, B ω ∂Q ≤ a) :
    ∃ c Y, IsAdmissibleIntegral 𝓕 P S T c Y ∧ ∀ t ≤ T,
      ∀ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T),
        Q[B | 𝓕 t] ≤ᵐ[P] fun ω ↦ a + Y t ω := by
  obtain ⟨_, ⟨c, Y, hY, rfl⟩, hYB⟩ :=
    (exists_le_add_admissibleGain_iff_separatingLaws hS hne (hB.mono (𝓕.le T)).aestronglyMeasurable
      hBb a).2 hBa
  obtain ⟨H, hH⟩ := hY.exists_integrand
  refine ⟨c, Y, hY, fun t ht Q hQ ↦ condExp_le_of_isVectorIntegral hQ hH (s := 0) (ξ := fun _ ↦ a)
    (c := a - c) ?_ stronglyMeasurable_const ?_ (hBa _ hQ).1 zero_le ht le_rfl hYB⟩
  · filter_upwards [hH.zero_ae_eq] with ω h u hu
    rw [nonpos_iff_eq_zero.1 hu, h]
  · filter_upwards [hY.le] with ω h u hu
    linarith [h u hu]

/-- The essential suprema of the conditional means of `B` form a supermartingale under every
separating law, whatever versions are taken. -/
private lemma supermartingale_essSup (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hB : StronglyMeasurable[𝓕 T] B) (hBb : ∀ᵐ ω ∂P, b ≤ B ω)
    (hBa : ∀ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T),
      Integrable B Q ∧ ∫ ω, B ω ∂Q ≤ a) {v : ℝ≥0 → Ω → ℝ}
    (hvm : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (v t))
    (hv : ∀ t ≤ T, IsEssSup P ((fun Q ↦ Q[B | 𝓕 t]) ''
      Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) (v t))
    (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) :
    Supermartingale (fun t ↦ v (min t T)) 𝓕 Q := by
  have := hQ.1.isProb
  have hvQ (t : ℝ≥0) (ht : t ≤ T) : ∀ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T),
      Q[B | 𝓕 t] ≤ᵐ[P] v t := fun Q hQ ↦ (hv t ht).le _ ⟨Q, hQ, rfl⟩
  obtain ⟨c, Y, hY, hup⟩ := exists_forall_condExp_le hS ⟨Q, hQ⟩ hB hBb hBa
  have hvb (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂Q, b ≤ v t ω := by
    have h1 := condExp_mono (m := 𝓕 t) (integrable_const b) (hBa Q hQ).1 (hQ.1.ac.ae_le hBb)
    rw [condExp_const (𝓕.le _)] at h1
    exact EventuallyLE.trans h1 (hQ.1.ac.ae_le (hvQ t ht Q hQ))
  have hvi (t : ℝ≥0) (ht : t ≤ T) : Integrable (v t) Q := by
    refine integrable_of_le_of_le ((hvm t ht).mono (𝓕.le _)).aestronglyMeasurable (hvb t ht)
      (hQ.1.ac.ae_le ((hv t ht).least _ ?_ ?_)) (integrable_const b)
      ((integrable_const a).add (by
        simpa only [min_eq_left ht] using (hY.supermartingale hQ).integrable t))
    · exact (((hY.stronglyMeasurable t).mono (𝓕.le t)).measurable.const_add a).aemeasurable
    · rintro _ ⟨Q, hQ, rfl⟩
      exact hup t ht Q hQ
  refine ⟨fun t ↦ (hvm _ (min_le_right _ _)).mono (𝓕.mono (min_le_left _ _)), fun s u hsu ↦ ?_,
    fun t ↦ hvi _ (min_le_right _ _)⟩
  rcases le_total T s with hTs | hsT
  · simp only [min_eq_right hTs, min_eq_right (hTs.trans hsu)]
    rw [condExp_of_stronglyMeasurable (𝓕.le s) ((hvm T le_rfl).mono (𝓕.mono hTs)) (hvi T le_rfl)]
  · have hsu' := le_min hsu hsT
    obtain ⟨H, N, hN, hN0, ⟨c, hc⟩, hvN⟩ := exists_essSup_le hS ⟨Q, hQ⟩ hsT hB hBb
      (fun Q hQ ↦ (hBa Q hQ).1) (hvm s hsT) (hvQ s hsT)
    have h1 := condExp_le_of_isVectorIntegral hQ hN hN0 (hvm s hsT) hc (hvi _ (min_le_right u T))
      le_rfl hsu' (min_le_right u T) (hvN _ hsu' (min_le_right u T) _ (hv _ (min_le_right u T)))
    simp only [min_eq_left hsT]
    refine hQ.1.ac.ae_le ?_
    filter_upwards [h1, hN0] with ω h1 h2
    simpa only [h2 s le_rfl, add_zero] using h1

/-- **The seller's price process exists**, under a right-continuous complete filtration and for
finitely many integrators with a separating law, if the claim `B` is known at `T`, bounded below,
and has a mean of at most `a` under every separating law. Right-continuity of the filtration cannot
be dropped: if nothing is known up to the time `1` and everything afterwards, and the price is
constant, then the essential supremum is a constant at each `t ≤ 1` and `B` at each `t > 1`, and no
càdlàg process has these values unless `B` is almost surely constant (not proved here). -/
theorem exists_isSellerPriceProcess [𝓕.IsRightContinuous] (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty)
    (hB : StronglyMeasurable[𝓕 T] B) (hBb : ∀ᵐ ω ∂P, b ≤ B ω)
    (hBa : ∀ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T),
      Integrable B Q ∧ ∫ ω, B ω ∂Q ≤ a) :
    ∃ V, IsSellerPriceProcess 𝓕 P (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) T B V := by
  set 𝒬 := Payoff.separatingLaws P (admissibleGains 𝓕 P S T) with h𝒬
  obtain ⟨Q₀, hQ₀⟩ := id hne
  have := hQ₀.1.isProb
  have hcQ {Q} (hQ : Q ∈ 𝒬) : 𝓕.IsComplete Q := .of_absolutelyContinuous hQ.1.ac'
  have := hcQ hQ₀
  have : Nonempty 𝒬 := ⟨⟨Q₀, hQ₀⟩⟩
  obtain ⟨c, Y, hY, hup⟩ := exists_forall_condExp_le hS hne hB hBb hBa
  have hex (t : ℝ≥0) (ht : t ≤ T) : ∃ Z, StronglyMeasurable[𝓕 t] Z ∧
      IsEssSup P ((fun Q ↦ Q[B | 𝓕 t]) '' 𝒬) Z := by
    rw [image_eq_range]
    exact exists_isEssSup (𝓕.le t) _ (fun Q ↦ stronglyMeasurable_condExp) fun Q ↦ hup t ht Q Q.2
  choose! v hvm hv using hex
  let X : ℝ≥0 → Ω → ℝ := fun t ↦ v (min t T)
  have hquasi := (supermartingale_essSup hS hB hBb hBa hvm hv hQ₀).neg.isRealQuasimartingale
  have hVc (ω : Ω) : IsCadlag (cadlagModifReal (-X) · ω) := isCadlag_cadlagModifReal ω
  -- the regular version is a limit of later values
  have hlim (t : ℝ≥0) : ∃ w : ℕ → ℝ≥0, (∀ n, t < w n) ∧ Tendsto w atTop (𝓝[>] t) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ X (w n) ω) atTop (𝓝 (-cadlagModifReal (-X) t ω)) := by
    obtain ⟨w, hw, -, hwt, h⟩ := exists_seq_tendsto_rightContModifReal hquasi (lt_add_one t)
    refine ⟨w, hw, hwt, hQ₀.1.ac'.ae_le ?_⟩
    filter_upwards [h, cadlagModifReal_ae_eq_rightContModifReal hquasi] with ω h1 h2
    rw [show cadlagModifReal (-X) t ω = _ from h2 t]
    simpa only [Pi.neg_apply, neg_neg] using h1.neg
  have hright {g : ℝ≥0 → ℝ} (hg : IsCadlag g) {t : ℝ≥0} (ht : t ≤ T) {w : ℕ → ℝ≥0}
      (hw : ∀ n, t < w n) (hwt : Tendsto w atTop (𝓝[>] t)) :
      Tendsto (fun n ↦ g (min (w n) T)) atTop (𝓝 (g t)) := by
    refine (continuousWithinAt_Ioi_iff_Ici.1 (hg.isRightContinuous _)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ le_min (hw n).le ht⟩)
    simpa only [min_eq_left ht] using (tendsto_nhdsWithin_iff.1 hwt).1.min
      (tendsto_const_nhds (x := T))
  refine ⟨-cadlagModifReal (-X), fun t ↦ (stronglyAdapted_cadlagModifReal hquasi t).neg,
    fun ω ↦ (hVc ω).neg, fun t ht ↦ ⟨?_, ?_, fun Z hZ hZle ↦ ?_⟩⟩
  · exact (((stronglyAdapted_cadlagModifReal hquasi t).mono (𝓕.le t)).measurable.neg).aemeasurable
  · rintro _ ⟨Q, hQ, rfl⟩
    have := hQ.1.isProb
    have := hcQ hQ
    obtain ⟨w, hw, hwt, h1⟩ := hlim t
    have hM := martingale_condExp B 𝓕 Q
    filter_upwards [h1, ae_all_iff.2 fun n ↦ (hv _ (min_le_right (w n) T)).le _ ⟨Q, hQ, rfl⟩,
      hQ.1.ac'.ae_le (ae_all_iff.2 fun n ↦ hM.cadlagModifReal_ae_eq (min (w n) T)),
      hQ.1.ac'.ae_le (hM.cadlagModifReal_ae_eq t)] with ω h2 h3 h4 h5
    have h6 := hright (isCadlag_cadlagModifReal (X := fun t ↦ Q[B | 𝓕 t]) ω) ht hw hwt
    rw [h5] at h6
    exact le_of_tendsto_of_tendsto' h6 h2 fun n ↦ (h4 n).trans_le (h3 n)
  · obtain ⟨w, hw, hwt, h1⟩ := hlim t
    obtain ⟨H, N, hN, hN0, -, hvN⟩ := exists_essSup_le hS hne ht hB hBb
      (fun Q hQ ↦ (hBa Q hQ).1) (hvm t ht) fun Q hQ ↦ (hv t ht).le _ ⟨Q, hQ, rfl⟩
    filter_upwards [h1, ae_all_iff.2 fun n ↦ hvN _ (le_min (hw n).le ht) (min_le_right _ _) _
      (hv _ (min_le_right (w n) T)), hN0, (hv t ht).least Z hZ hZle] with ω h3 h4 h5 h6
    have h7 := (hright (hN.cadlag ω) ht hw hwt).const_add (v t ω)
    rw [h5 _ le_rfl, add_zero] at h7
    exact (le_of_tendsto_of_tendsto' h3 h7 h4).trans h6

namespace IsSellerPriceProcess

variable (hV : IsSellerPriceProcess 𝓕 P (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) T B V)

omit [Fintype ι] [IsProbabilityMeasure P] [𝓕.IsComplete P] in
/-- Two price processes of one claim are indistinguishable on `[0, T]`. -/
theorem ae_eq {𝒬 : Set (Measure Ω)} {V' : ℝ≥0 → Ω → ℝ} (hV : IsSellerPriceProcess 𝓕 P 𝒬 T B V)
    (hV' : IsSellerPriceProcess 𝓕 P 𝒬 T B V') : ∀ᵐ ω ∂P, ∀ t ≤ T, V t ω = V' t ω :=
  ae_forall_mem_eq_of_isRightContinuousOn (s := Iic T)
    (.of_forall fun ω ↦ (hV.cadlag ω).isRightContinuous.isRightContinuousOn)
    (.of_forall fun ω ↦ (hV'.cadlag ω).isRightContinuous.isRightContinuousOn)
    fun t ht ↦ (hV.isEssSup t ht).ae_eq (hV'.isEssSup t ht)

include hV

/-- **The seller's price is the least capital that hedges.** At each date `t ≤ T`, a capital `Z`
known at `t` is at least the seller's price if and only if trading after `t` turns it into at least
`B` at `T`, with a wealth that is bounded below on `[0, T]`. -/
theorem le_iff_exists_hedge (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty)
    (hB : StronglyMeasurable[𝓕 T] B) (hBb : ∀ᵐ ω ∂P, b ≤ B ω)
    (hBi : ∀ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T), Integrable B Q)
    (ht : t ≤ T) {Z : Ω → ℝ} (hZ : StronglyMeasurable[𝓕 t] Z) :
    V t ≤ᵐ[P] Z ↔
      ∃ (H : ι → ℝ≥0 × Ω → ℝ) (Y : ℝ≥0 → Ω → ℝ), IsVectorIntegral 𝓕 P S H Y ∧
        (∀ᵐ ω ∂P, ∀ u ≤ t, Y u ω = 0) ∧ (∃ c, ∀ᵐ ω ∂P, ∀ u ≤ T, c ≤ Z ω + Y u ω) ∧
          ∀ᵐ ω ∂P, B ω ≤ Z ω + Y T ω := by
  rw [← forall_condExp_le_iff_exists_hedge hS hne ht hB hBb hBi hZ]
  refine ⟨fun h Q hQ ↦ ((hV.isEssSup t ht).le _ ⟨Q, hQ, rfl⟩).trans h, fun h ↦
    (hV.isEssSup t ht).least Z (hZ.mono (𝓕.le t)).measurable.aemeasurable ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact h Q hQ

/-- The seller's price process is a supermartingale up to `T` under every separating law. -/
theorem supermartingale (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (hB : StronglyMeasurable[𝓕 T] B)
    (hBb : ∀ᵐ ω ∂P, b ≤ B ω)
    (hBa : ∀ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T),
      Integrable B Q ∧ ∫ ω, B ω ∂Q ≤ a)
    (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) :
    Supermartingale (fun t ↦ V (min t T)) 𝓕 Q :=
  supermartingale_essSup hS hB hBb hBa (fun t _ ↦ hV.adapted t) hV.isEssSup hQ

omit [IsProbabilityMeasure P] [𝓕.IsComplete P] in
/-- The seller's price at `T` is the claim. -/
theorem ae_eq_terminal (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty)
    (hB : StronglyMeasurable[𝓕 T] B)
    (hBi : ∀ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T), Integrable B Q) :
    V T =ᵐ[P] B := by
  have h (Q) (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) : Q[B | 𝓕 T] = B :=
    have := hQ.1.isProb
    condExp_of_stronglyMeasurable (𝓕.le T) hB (hBi Q hQ)
  obtain ⟨Q, hQ⟩ := hne
  refine EventuallyLE.antisymm ((hV.isEssSup T le_rfl).least B
    (hB.mono (𝓕.le T)).measurable.aemeasurable ?_) ?_
  · rintro _ ⟨R, hR, rfl⟩
    exact (h R hR).le.eventuallyLE
  · have := (hV.isEssSup T le_rfl).le _ ⟨Q, hQ, rfl⟩
    rwa [show (fun Q ↦ Q[B | 𝓕 T]) Q = B from h Q hQ] at this

/-- **The dynamic superhedge.** The seller's price process is its initial value, plus the gain of
one strategy, less an increasing process of withdrawals. The seller who starts with `V 0`, trades
by `H` and withdraws `C` holds `V t` at each date `t ≤ T`, and at `T` exactly the claim. -/
theorem exists_optionalDecomposition (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty)
    (hB : StronglyMeasurable[𝓕 T] B) (hBb : ∀ᵐ ω ∂P, b ≤ B ω)
    (hBa : ∀ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T),
      Integrable B Q ∧ ∫ ω, B ω ∂Q ≤ a) :
    ∃ (H : ι → ℝ≥0 × Ω → ℝ) (Y C : ℝ≥0 → Ω → ℝ), IsVectorIntegral 𝓕 P S H Y ∧
      IsCadlagIncreasing 𝓕 C ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, V t ω = V 0 ω + Y t ω - C t ω) ∧
        ∀ᵐ ω ∂P, B ω = V 0 ω + Y T ω - C T ω := by
  have hb (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂P, b ≤ V t ω := by
    obtain ⟨Q, hQ⟩ := id hne
    have := hQ.1.isProb
    have h1 := condExp_mono (m := 𝓕 t) (integrable_const b) (hBa Q hQ).1 (hQ.1.ac.ae_le hBb)
    rw [condExp_const (𝓕.le _)] at h1
    exact EventuallyLE.trans (hQ.1.ac'.ae_le h1) ((hV.isEssSup t ht).le _ ⟨Q, hQ, rfl⟩)
  obtain ⟨-, H, Y, C, hY, hC, h⟩ :=
    (forall_supermartingale_separatingLaws_iff_exists_optionalDecomposition hS hne hV.adapted
      (fun ω ↦ (hV.cadlag ω).isRightContinuous) hb).1 fun Q hQ ↦ hV.supermartingale hS hB hBb hBa hQ
  refine ⟨H, Y, C, hY, hC, h, ?_⟩
  filter_upwards [h, hV.ae_eq_terminal hne hB fun Q hQ ↦ (hBa Q hQ).1] with ω h1 h2
  rw [← h2, h1 T le_rfl]

end IsSellerPriceProcess

end SellerPrice

/-! ### Prices from the σ-martingale laws -/

section SigmaMartingaleLaws

variable {B Z : Ω → ℝ} {a b : ℝ}

/-- Let some equivalent law make the prices stopped at `T` σ-martingales. A claim which is bounded
below has means of at most `a` under all separating laws if and only if it has them under all
equivalent σ-martingale laws. -/
theorem forall_integral_le_separatingLaws_iff_sigmaMartingaleLaws
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T)).Nonempty)
    (hB : AEStronglyMeasurable B P) (hBb : ∀ᵐ ω ∂P, b ≤ B ω) :
    (∀ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T),
      Integrable B Q ∧ ∫ ω, B ω ∂Q ≤ a) ↔
      ∀ Q ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T), Integrable B Q ∧ ∫ ω, B ω ∂Q ≤ a := by
  rw [← exists_le_add_admissibleGain_iff_separatingLaws hS
    (hne.mono (sigmaMartingaleLaws_subset_separatingLaws hS)) hB hBb]
  exact exists_le_add_admissibleGain_iff_sigmaMartingaleLaws hS hne hB hBb a

/-- A capital `Z` known at `t` which is at least the conditional mean of a claim under every
equivalent σ-martingale law is at least its conditional mean under every separating law. -/
private lemma condExp_le_of_forall_sigmaMartingaleLaws (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T)).Nonempty)
    (hB : StronglyMeasurable[𝓕 T] B) (hBb : ∀ᵐ ω ∂P, b ≤ B ω)
    (hBi : ∀ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T), Integrable B Q)
    (hZ : StronglyMeasurable[𝓕 t] Z)
    (h : ∀ Q ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T), Q[B | 𝓕 t] ≤ᵐ[P] Z)
    (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) : Q[B | 𝓕 t] ≤ᵐ[P] Z := by
  have hsub := sigmaMartingaleLaws_subset_separatingLaws (T := T) hS
  have hZb : ∀ᵐ ω ∂P, b ≤ Z ω := by
    obtain ⟨R, hR⟩ := id hne
    have := hR.1.isProb
    have h1 := condExp_mono (m := 𝓕 t) (integrable_const b) (hBi R (hsub hR)) (hR.1.ac.ae_le hBb)
    rw [condExp_const (𝓕.le t)] at h1
    exact EventuallyLE.trans (hR.1.ac'.ae_le h1) (h R hR)
  have := hQ.1.isProb
  suffices key : ∀ k : ℕ, ∀ᵐ ω ∂Q, Z ω ≤ k → (Q[B | 𝓕 t]) ω ≤ Z ω by
    refine hQ.1.ac'.ae_le ?_
    filter_upwards [ae_all_iff.2 key] with ω h1
    obtain ⟨k, hk⟩ := exists_nat_ge (Z ω)
    exact h1 k hk
  intro k
  -- the claim `B - Z` on the event that `Z` is at most `k` and is less than the conditional mean
  let A : Set Ω := {ω | Z ω < (Q[B | 𝓕 t]) ω} ∩ {ω | Z ω ≤ k}
  have hA : MeasurableSet[𝓕 t] A :=
    (measurableSet_lt hZ.measurable stronglyMeasurable_condExp.measurable).inter
      (measurableSet_le hZ.measurable measurable_const)
  have hZi (R : Measure Ω) (hR : IsEquivProbMeasure P R) : IntegrableOn Z A R := by
    have := hR.isProb
    refine Measure.integrableOn_of_bounded (M := |b| + k) (measure_ne_top _ _)
      (hZ.mono (𝓕.le t)).aestronglyMeasurable
      ((ae_restrict_iff' (𝓕.le t _ hA)).2 (hR.ac.ae_le (hZb.mono fun ω h1 h2 ↦ ?_)))
    have h3 : Z ω ≤ k := h2.2
    exact abs_le.2 ⟨by linarith [neg_abs_le b, k.cast_nonneg (α := ℝ)],
      by linarith [abs_nonneg b]⟩
  have hI (R) (hR : R ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) :
      Integrable (A.indicator fun ω ↦ B ω - Z ω) R ∧
        ∫ ω, A.indicator (fun ω ↦ B ω - Z ω) ω ∂R = ∫ ω in A, ((R[B | 𝓕 t]) ω - Z ω) ∂R := by
    have := hR.1.isProb
    refine ⟨((hBi R hR).integrableOn.sub (hZi R hR.1)).integrable_indicator (𝓕.le t _ hA), ?_⟩
    rw [integral_indicator (𝓕.le t _ hA), integral_sub (hBi R hR).integrableOn (hZi R hR.1),
      integral_sub integrable_condExp.integrableOn (hZi R hR.1),
      setIntegral_condExp (𝓕.le t) (hBi R hR) hA]
  have h1 := (forall_integral_le_separatingLaws_iff_sigmaMartingaleLaws
    (B := A.indicator fun ω ↦ B ω - Z ω) (a := 0) (b := -(|b| + k)) hS hne
    (((hB.mono (𝓕.le T)).sub (hZ.mono (𝓕.le t))).indicator (𝓕.le t _ hA)).aestronglyMeasurable
    (hBb.mono fun ω h1 ↦ ?_)).2 (fun R hR ↦ ⟨(hI R (hsub hR)).1, ?_⟩) Q hQ
  · rw [(hI Q hQ).2] at h1
    have h2 : 0 ≤ᵐ[Q.restrict A] fun ω ↦ (Q[B | 𝓕 t]) ω - Z ω :=
      (ae_restrict_iff' (𝓕.le t _ hA)).2 (.of_forall fun ω h3 ↦ sub_nonneg.2 h3.1.le)
    have h3 := (setIntegral_eq_zero_iff_of_nonneg_ae h2
      (integrable_condExp.integrableOn.sub (hZi Q hQ.1))).1
        (h1.2.antisymm (integral_nonneg_of_ae h2))
    filter_upwards [(ae_restrict_iff' (𝓕.le t _ hA)).1 h3] with ω h4 h5
    by_contra! h6
    exact (sub_pos.2 h6).ne' (h4 ⟨h6, h5⟩)
  · by_cases hω : ω ∈ A
    · have h3 : Z ω ≤ k := hω.2
      rw [indicator_of_mem hω]
      linarith [neg_abs_le b]
    · rw [indicator_of_notMem hω]
      exact neg_nonpos.2 (by positivity)
  · rw [(hI R (hsub hR)).2]
    exact integral_nonpos_of_ae (ae_restrict_of_ae (hR.1.ac.ae_le ((h R hR).mono fun ω h3 ↦
      sub_nonpos.2 h3)))

/-- **The σ-martingale laws give the same prices as the separating laws.** Let some equivalent law
make the prices stopped at `T` σ-martingales. Let the claim `B`, due at `T`, be bounded below, and
let its means under such laws have a finite upper bound. A process is the seller's price process for
these laws if and only if it is the one for the separating laws. -/
theorem isSellerPriceProcess_sigmaMartingaleLaws_iff (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T)).Nonempty)
    (hB : StronglyMeasurable[𝓕 T] B) (hBb : ∀ᵐ ω ∂P, b ≤ B ω)
    (hBa : ∀ Q ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T),
      Integrable B Q ∧ ∫ ω, B ω ∂Q ≤ a) :
    IsSellerPriceProcess 𝓕 P (sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T)) T B V ↔
      IsSellerPriceProcess 𝓕 P (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) T B V := by
  have hsub := sigmaMartingaleLaws_subset_separatingLaws (T := T) hS
  have hBi := (forall_integral_le_separatingLaws_iff_sigmaMartingaleLaws hS hne
    (hB.mono (𝓕.le T)).aestronglyMeasurable hBb).2 hBa
  refine ⟨fun h ↦ ⟨h.adapted, h.cadlag, fun t ht ↦ ⟨(h.isEssSup t ht).aemeasurable, ?_,
    fun Z hZ hZle ↦ (h.isEssSup t ht).least Z hZ fun X hX ↦ hZle X (image_mono hsub hX)⟩⟩,
    fun h ↦ ⟨h.adapted, h.cadlag, fun t ht ↦ ⟨(h.isEssSup t ht).aemeasurable,
      fun X hX ↦ (h.isEssSup t ht).le X (image_mono hsub hX), fun Z hZ hZle ↦ ?_⟩⟩⟩
  · rintro _ ⟨Q, hQ, rfl⟩
    exact condExp_le_of_forall_sigmaMartingaleLaws hS hne hB hBb (fun Q hQ ↦ (hBi Q hQ).1)
      (h.adapted t) (fun R hR ↦ (h.isEssSup t ht).le _ ⟨R, hR, rfl⟩) hQ
  · have := hne.to_subtype
    obtain ⟨W, hW, hWs⟩ := exists_isEssSup (P := P) (𝓕.le t)
      (fun Q : sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T) ↦ (Q : Measure Ω)[B | 𝓕 t])
      (fun _ ↦ stronglyMeasurable_condExp)
      fun Q ↦ (h.isEssSup t ht).le _ ⟨Q, hsub Q.2, rfl⟩
    refine EventuallyLE.trans ((h.isEssSup t ht).least W hWs.aemeasurable ?_)
      (hWs.least Z hZ ?_)
    · rintro _ ⟨Q, hQ, rfl⟩
      exact condExp_le_of_forall_sigmaMartingaleLaws hS hne hB hBb (fun Q hQ ↦ (hBi Q hQ).1) hW
        (fun R hR ↦ hWs.le _ ⟨⟨R, hR⟩, rfl⟩) hQ
    · rintro _ ⟨Q, rfl⟩
      exact hZle _ ⟨Q, Q.2, rfl⟩

/-- **The dynamic superhedge for the σ-martingale laws.** Let some equivalent law make the prices
stopped at `T` σ-martingales, let the claim `B`, due at `T`, be bounded below, and let its means
under such laws have a finite upper bound. Let the filtration be complete and right-continuous. Then
the essential suprema of its conditional means under these laws are the values of a càdlàg process
`V`, and `V` is its initial value, plus the gain of one strategy, less an increasing process, with
the value `B` at `T`. -/
theorem exists_isSellerPriceProcess_sigmaMartingaleLaws [𝓕.IsRightContinuous]
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T)).Nonempty)
    (hB : StronglyMeasurable[𝓕 T] B) (hBb : ∀ᵐ ω ∂P, b ≤ B ω)
    (hBa : ∀ Q ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T),
      Integrable B Q ∧ ∫ ω, B ω ∂Q ≤ a) :
    ∃ V, IsSellerPriceProcess 𝓕 P (sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T)) T B V ∧
      ∃ (H : ι → ℝ≥0 × Ω → ℝ) (Y C : ℝ≥0 → Ω → ℝ), IsVectorIntegral 𝓕 P S H Y ∧
        IsCadlagIncreasing 𝓕 C ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, V t ω = V 0 ω + Y t ω - C t ω) ∧
          ∀ᵐ ω ∂P, B ω = V 0 ω + Y T ω - C T ω := by
  have hne' := hne.mono (sigmaMartingaleLaws_subset_separatingLaws (T := T) hS)
  have hBa' := (forall_integral_le_separatingLaws_iff_sigmaMartingaleLaws hS hne
    (hB.mono (𝓕.le T)).aestronglyMeasurable hBb).2 hBa
  obtain ⟨V, hV⟩ := exists_isSellerPriceProcess hS hne' hB hBb hBa'
  exact ⟨V, (isSellerPriceProcess_sigmaMartingaleLaws_iff hS hne hB hBb hBa).2 hV,
    hV.exists_optionalDecomposition hS hne' hB hBb hBa'⟩

end SigmaMartingaleLaws

end MathFinLib
