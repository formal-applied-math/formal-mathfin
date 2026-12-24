/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.IntegralGains
public import MathFinLib.Pricing.RevealedMarket

/-!
# Trading gains when the price jumps at a random time

The market of a value revealed at a random time (`Market.revealed`) has a discounted price which is
the quote `s₀` before the time `θ` and `D` from `θ` on. It moves once, by the jump `D − s₀` at `θ`.
This module computes the gain of every predictable, locally bounded holding `H`: up to the horizon
it is `0` before the revelation and `H_θ (D − s₀)` from then on, almost surely
(`Market.holdingGain_revealed`). No pricing law is used.

The integral exists because this explicit gain is an integral operator
(`Market.isIntegralOperator_priceGain_revealed`). The filtration need not be complete, so the time
of the revelation may have any law. That matters here: in a complete filtration every null event is
known at the time `0`, and for the information of a revelation this excludes every `θ > 0` with a
continuous distribution.

What a holding can earn from the jump is limited by predictability. Before the revelation, and at
the time `θ` itself, a predictable holding takes the same value in all scenarios which are still
open (`Market.eq_of_predictable_revealed`). So it cannot be chosen by looking at the jump. If the
value is drawn independently of the time and quoted at its mean, and the number of units held at the
revelation is integrable, then the gain is integrable and has mean `0`
(`Market.mean_holdingGain_revealed_prod`). A bounded predictable holding meets this condition.

## Main results

* `MathFinLib.Market.isIntegralOperator_priceGain_revealed`: the explicit gain is the integral
  operator of the price, without completeness.
* `MathFinLib.Market.holdingGain_revealed`: the gain of a holding is its value at the jump times the
  jump.
* `MathFinLib.Market.eq_of_predictable_revealed`: predictable holdings cannot tell open scenarios
  apart, up to and including the time of the jump.
* `MathFinLib.Market.mean_holdingGain_revealed_prod`,
  `MathFinLib.Market.mean_holdingGain_revealed_prod_of_bounded`: the gain is integrable with mean
  `0` for a value drawn independently of the time and quoted at its mean, if the units held at the
  revelation are integrable, for example for a bounded holding.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter II
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]

## Tags

trading gains, jump, predictable holding, revealed value, stochastic integral, JEL G13, MSC 60H05,
MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace MathFinLib.Market

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {D θ : Ω → ℝ} {hD : Measurable D}
  {hθ : Measurable θ} {s₀ r : ℝ} {T : ℝ≥0} {H : ℝ≥0 × Ω → ℝ}

/-- **A predictable holding cannot tell open scenarios apart.** At a time `t > 0` at which the value
is not revealed before `t` in the scenarios `ω` and `ω'`, a process which is predictable for the
information of the revelation takes the same value in both. The revelation may take place at `t`
itself. -/
theorem eq_of_predictable_revealed (hH : StronglyMeasurable[(revealedFiltration θ).predictable] H)
    {t : ℝ≥0} (ht : 0 < t) {ω ω' : Ω} (h : t ≤ θ ω) (h' : t ≤ θ ω') : H (t, ω) = H (t, ω') := by
  have key (S : Set (ℝ≥0 × Ω)) (hS : MeasurableSet[(revealedFiltration θ).predictable] S) :
      (t, ω) ∈ S ↔ (t, ω') ∈ S := by
    refine MeasurableSpace.generateFrom_induction _
      (fun S _ ↦ ((t, ω) ∈ S ↔ (t, ω') ∈ S)) ?_ (by simp) (fun S _ hS ↦ not_congr hS)
      (fun S _ hS ↦ by simp only [mem_iUnion, hS]) S hS
    rintro _ (⟨A, -, rfl⟩ | ⟨i, A, hA, rfl⟩) -
    · exact iff_of_false (fun h ↦ ht.ne' h.1) fun h ↦ ht.ne' h.1
    · simp only [mem_prod, mem_Ioi]
      refine and_congr_right fun hit ↦ ?_
      have hi : (i : ℝ) < t := NNReal.coe_lt_coe.2 hit
      rcases hA.2 with hA | hA
      · exact iff_of_true (hA (hi.trans_le h)) (hA (hi.trans_le h'))
      · exact iff_of_false (fun hω ↦ disjoint_left.1 hA hω (hi.trans_le h))
          fun hω ↦ disjoint_left.1 hA hω (hi.trans_le h')
  exact ((key _ (hH.measurable (measurableSet_singleton (H (t, ω))))).1 rfl).symm

/-- The gain of one unit of the revealed asset, stopped at `T`, is the jump `D − s₀` from the
revelation on, if this is after the time `0` and not after `T`. -/
theorem priceGain_revealed (t : ℝ≥0) (ω : Ω) : (revealed P hD hθ s₀ r).priceGain T () t ω
    = if 0 < θ ω ∧ θ ω ≤ (min t T : ℝ≥0) then D ω - s₀ else 0 := by
  simp only [priceGain, deflated_revealed]
  by_cases h0 : θ ω ≤ (0 : ℝ≥0)
  · have h1 : θ ω ≤ (min t T : ℝ≥0) := h0.trans (NNReal.coe_le_coe.2 zero_le)
    rw [ite_eq_left h0, ite_eq_left h1, sub_self, ite_eq_right fun h ↦
      h.1.not_ge h0]
  · rw [ite_eq_right h0]
    by_cases h1 : θ ω ≤ (min t T : ℝ≥0)
    · rw [ite_eq_left h1, ite_eq_left ⟨not_le.1 h0, h1⟩]
    · rw [ite_eq_right h1, ite_eq_right fun h ↦ h1 h.2, sub_self]

/-- The path of the price gain is that of a single jump at a time `a > 0`. -/
private theorem exists_priceGain_revealed_eq (ω : Ω) : ∃ a : ℝ≥0, 0 < a ∧ ∃ c : ℝ,
    (∀ t, (revealed P hD hθ s₀ r).priceGain T () t ω = if a ≤ t then c else 0) ∧
      ∀ t, (if a ≤ t then H (a, ω) * c else 0)
        = if 0 < θ ω ∧ θ ω ≤ (min t T : ℝ≥0) then H ((θ ω).toNNReal, ω) * (D ω - s₀) else 0 := by
  by_cases h : 0 < θ ω ∧ θ ω ≤ T
  · have hc (t : ℝ≥0) : (0 < θ ω ∧ θ ω ≤ (min t T : ℝ≥0)) ↔ (θ ω).toNNReal ≤ t := by
      rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_min, le_min_iff]
      exact ⟨fun h ↦ h.2.1, fun h' ↦ ⟨h.1, h', h.2⟩⟩
    exact ⟨_, Real.toNNReal_pos.2 h.1, D ω - s₀, fun t ↦ by simp only [priceGain_revealed, hc],
      fun t ↦ by simp only [hc]⟩
  · have hc (t : ℝ≥0) : ¬(0 < θ ω ∧ θ ω ≤ (min t T : ℝ≥0)) := fun h' ↦
      h ⟨h'.1, h'.2.trans (NNReal.coe_le_coe.2 (min_le_right t T))⟩
    exact ⟨1, one_pos, 0, fun t ↦ by rw [priceGain_revealed, ite_eq_right (hc t), ite_self],
      fun t ↦ by rw [ite_eq_right (hc t), mul_zero, ite_self]⟩

/-- The price gain of the revealed market has finite variation: its path moves once. -/
theorem isCadlagFiniteVariation_priceGain_revealed :
    IsCadlagFiniteVariation (revealedFiltration θ) ((revealed P hD hθ s₀ r).priceGain T ()) := by
  choose a ha c hc _ using exists_priceGain_revealed_eq (P := P) (hD := hD) (hθ := hθ) (s₀ := s₀)
    (r := r) (T := T) (H := 0)
  exact isCadlagFiniteVariation_of_single_jump
    ((revealed P hD hθ s₀ r).stronglyAdapted_priceGain T ()) ha fun t ω ↦ hc ω t

/-- **The gain operator of the revealed market**: a holding `H` earns `H_θ (D − s₀)` from the
revelation `θ` on, if `0 < θ ≤ T`, and nothing otherwise. For a finite law `P` this is the integral
operator of the price stopped at `T`. The filtration need not be complete: `{t < θ}` is the only
event which may be undecided at the time `t`, and there the gain is still `0`. So the time of the
revelation may have any law, for example one without atoms. -/
theorem isIntegralOperator_priceGain_revealed [IsFiniteMeasure P] :
    IsIntegralOperator (revealedFiltration θ) P ((revealed P hD hθ s₀ r).priceGain T ())
      fun H t ω ↦ if 0 < θ ω ∧ θ ω ≤ (min t T : ℝ≥0) then H ((θ ω).toNNReal, ω) * (D ω - s₀)
        else 0 := by
  have hA := isCadlagFiniteVariation_priceGain_revealed (P := P) (hD := hD) (hθ := hθ) (s₀ := s₀)
    (r := r) (T := T)
  -- on every path on which `H` is bounded this is the Stieltjes integral
  have key {H : ℝ≥0 × Ω → ℝ} (hH : StronglyMeasurable[(revealedFiltration θ).predictable] H) {ω : Ω}
      (hω : IsPathBounded H ω) (t : ℝ≥0) : hA.integral H t ω = if 0 < θ ω ∧
        θ ω ≤ (min t T : ℝ≥0) then H ((θ ω).toNNReal, ω) * (D ω - s₀) else 0 := by
    obtain ⟨a, ha, c, hc, he⟩ := exists_priceGain_revealed_eq (P := P) (hD := hD) (hθ := hθ)
      (s₀ := s₀) (r := r) (T := T) (H := H) ω
    exact (hA.integral_of_single_jump ha hc hH hω t).trans (he t)
  refine ⟨fun H hH _ t ↦ ?_, fun H _ _ ω ↦ ?_, fun V ↦ ?_, fun a H G _ _ _ _ ↦ ?_,
    fun Hn H K hHn hH hK hle hlim ↦ ?_⟩
  · refine (measurable_revealedSpace_of_const_on (c := 0) (.ite ?_ ?_ measurable_const) fun ω hω ↦
      ite_eq_right fun h ↦ ?_).stronglyMeasurable
    · exact (measurableSet_lt measurable_const hθ).inter (measurableSet_le hθ measurable_const)
    · exact ((hH.mono (revealedFiltration θ).predictable_le_prod).measurable.comp
        (hθ.real_toNNReal.prodMk measurable_id)).mul (hD.sub_const s₀)
    · exact (hω.trans_le (h.2.trans (NNReal.coe_le_coe.2 (min_le_left t T)))).false
  · have h := (hA.cadlag ω).const_smul (H ((θ ω).toNNReal, ω))
    simp only [Pi.smul_def, smul_eq_mul, priceGain_revealed, mul_ite, mul_zero] at h
    exact h
  · filter_upwards [(isLocallyBounded_simpleProcess V).ae_isPathBounded] with ω hω t
    rw [← key V.isStronglyPredictable hω, hA.integral_simple]
  · refine .of_forall fun ω t ↦ ?_
    split_ifs
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp
  · have hKb := hK.ae_isPathBounded
    have hHK (z : ℝ≥0 × Ω) : |H z| ≤ K z := le_of_tendsto' (hlim z).abs fun n ↦ hle n z
    refine (hA.tendstoUcp_integral hHn hH ?_ (.of_forall fun ω s _ ↦ hlim (s, ω))).congr
      (fun n ↦ ?_) ?_
    · filter_upwards [hKb] with ω hω S
      obtain ⟨c, hc⟩ := hω S
      exact ⟨c, fun n s hs ↦ (hle n _).trans ((le_abs_self _).trans (hc s hs))⟩
    · filter_upwards [hKb] with ω hω t
      exact key (hHn n) (fun S ↦ (hω S).imp fun c hc s hs ↦
        (hle n _).trans ((le_abs_self _).trans (hc s hs))) t
    · filter_upwards [hKb] with ω hω t
      exact key hH (fun S ↦ (hω S).imp fun c hc s hs ↦
        (hHK _).trans ((le_abs_self _).trans (hc s hs))) t

/-- **The gain of a holding is its value at the jump times the jump.** Let `H` be predictable and
locally bounded, and let the law `P` of the market be finite. Then almost surely the gain of holding
`H`, stopped at `T`, is `H_θ (D − s₀)` from the revelation `θ` on, if `0 < θ ≤ T`, and `0`
otherwise. The filtration need not be complete. -/
theorem holdingGain_revealed [IsFiniteMeasure P]
    (hH : StronglyMeasurable[(revealedFiltration θ).predictable] H)
    (hb : IsLocallyBounded (revealedFiltration θ) P H) :
    ∀ᵐ ω ∂P, ∀ t, (revealed P hD hθ s₀ r).holdingGain T () H t ω
      = if 0 < θ ω ∧ θ ω ≤ (min t T : ℝ≥0) then H ((θ ω).toNNReal, ω) * (D ω - s₀) else 0 :=
  have h := isIntegralOperator_priceGain_revealed (P := P) (hD := hD) (hθ := hθ) (s₀ := s₀)
    (r := r) (T := T)
  (isIntegralOperator_stochInt ⟨_, h⟩).ae_eq h hH hb

/-- **Predictable holdings do not profit from a fairly quoted jump.** Draw the value `X` from `μ`
and the time `g` of the revelation independently from `ν`, and quote the value at its mean before.
Let `H` be predictable and locally bounded, and let the number of units held at the revelation be
integrable. Then the gain at each time is integrable and has mean `0`. -/
theorem mean_holdingGain_revealed_prod {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsProbabilityMeasure ν] {X : Ω → ℝ}
    {hX : Measurable fun ω : Ω × Ω' ↦ X ω.1} (hint : Integrable X μ) {g : Ω' → ℝ}
    {hg : Measurable fun ω : Ω × Ω' ↦ g ω.2} {H : ℝ≥0 × Ω × Ω' → ℝ}
    (hH : StronglyMeasurable[(revealedFiltration fun ω : Ω × Ω' ↦ g ω.2).predictable] H)
    (hb : IsLocallyBounded (revealedFiltration fun ω : Ω × Ω' ↦ g ω.2) (μ.prod ν) H) {t : ℝ≥0}
    (hi : Integrable (fun ω : Ω × Ω' ↦ if 0 < g ω.2 ∧ g ω.2 ≤ (min t T : ℝ≥0)
      then H ((g ω.2).toNNReal, ω) else 0) (μ.prod ν)) :
    Integrable ((revealed (μ.prod ν) hX hg (∫ x, X x ∂μ) r).holdingGain T () H t) (μ.prod ν) ∧
      ∫ ω, (revealed (μ.prod ν) hX hg (∫ x, X x ∂μ) r).holdingGain T () H t ω ∂μ.prod ν = 0 := by
  -- at the revelation the holding is a function of the time alone
  obtain ⟨x₀, hx₀⟩ := hi.prod_right_ae.exists
  have e : (revealed (μ.prod ν) hX hg (∫ x, X x ∂μ) r).holdingGain T () H t
      =ᵐ[μ.prod ν] fun ω ↦ (X ω.1 - ∫ x, X x ∂μ)
        * if 0 < g ω.2 ∧ g ω.2 ≤ (min t T : ℝ≥0) then H ((g ω.2).toNNReal, x₀, ω.2) else 0 := by
    filter_upwards [holdingGain_revealed (hD := hX) (hθ := hg) (s₀ := ∫ x, X x ∂μ) (r := r)
      (T := T) hH hb] with ω h
    rw [h t]
    split_ifs with h0
    · have hle : (((g ω.2).toNNReal : ℝ≥0) : ℝ) ≤ g ω.2 := (Real.coe_toNNReal _ h0.1.le).le
      rw [eq_of_predictable_revealed hH (Real.toNNReal_pos.2 h0.1) (ω := ω) (ω' := (x₀, ω.2)) hle
        hle, mul_comm]
    · rw [mul_zero]
  refine ⟨((hint.sub (integrable_const _)).mul_prod hx₀).congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_prod_mul (fun x ↦ X x - ∫ x, X x ∂μ)
    fun u ↦ if 0 < g u ∧ g u ≤ (min t T : ℝ≥0) then H ((g u).toNNReal, x₀, u) else 0,
    integral_sub hint (integrable_const _)]
  simp

/-- **Bounded predictable holdings do not profit from a fairly quoted jump**: with the value drawn
independently of the time of the revelation and quoted at its mean before, the gain of a bounded
predictable holding is integrable and has mean `0`. -/
theorem mean_holdingGain_revealed_prod_of_bounded {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsProbabilityMeasure ν] {X : Ω → ℝ}
    {hX : Measurable fun ω : Ω × Ω' ↦ X ω.1} (hint : Integrable X μ) {g : Ω' → ℝ}
    {hg : Measurable fun ω : Ω × Ω' ↦ g ω.2} {H : ℝ≥0 × Ω × Ω' → ℝ}
    (hH : StronglyMeasurable[(revealedFiltration fun ω : Ω × Ω' ↦ g ω.2).predictable] H) {c : ℝ}
    (hc : ∀ z, |H z| ≤ c) (t : ℝ≥0) :
    Integrable ((revealed (μ.prod ν) hX hg (∫ x, X x ∂μ) r).holdingGain T () H t) (μ.prod ν) ∧
      ∫ ω, (revealed (μ.prod ν) hX hg (∫ x, X x ∂μ) r).holdingGain T () H t ω ∂μ.prod ν = 0 := by
  refine mean_holdingGain_revealed_prod hint hH (isLocallyBounded_of_bounded hc)
    (.of_bound (Measurable.ite ?_ ?_ measurable_const).aestronglyMeasurable |c|
      (.of_forall fun ω ↦ ?_))
  · exact (measurableSet_lt measurable_const hg).inter (measurableSet_le hg measurable_const)
  · exact (hH.mono (Filtration.predictable_le_prod _)).measurable.comp
      (hg.real_toNNReal.prodMk measurable_id)
  · split_ifs
    · exact (hc _).trans (le_abs_self c)
    · simp

end MathFinLib.Market
