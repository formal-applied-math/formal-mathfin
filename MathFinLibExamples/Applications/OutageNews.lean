/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# A power price before the news of an outage

Power for delivery next month costs `100`. At the time `1` a report says how many plants are out.
The price moves once, by a normally distributed amount `ξ` with mean `2` and standard deviation `8`,
and does not move otherwise. Power prices can be negative, so neither the price nor its fall has a
bound. A trader can hold any predictable amount up to the time `2`, but has to name in advance a
bound for the losses.

* **No trade at all.** Every gain of an admissible strategy is `0` (`admissibleGain_ae_eq_zero`):
  whoever holds a position at the time of the report, long or short, can lose more than any bound.
* **The expected rise is no arbitrage.** The mean of the move is `2`, so the price is not a
  σ-martingale under the real law `P` (`notMem_pricingLaws`). But `P` is a separating law, as is
  every law equivalent to it (`mem_separatingLaws`). So for prices with unbounded jumps a separating
  law need not be a pricing law, and the theorem of Delbaen and Schachermayer has something to do.
* **A pricing law next to the real one.** For each `ε > 0` there is a pricing law whose density
  with respect to `P` differs from `1` by at most `ε` in mean (`exists_pricingLaw_near`). The trader
  who believes in `P` and the one who prices without drift can hardly be told apart by data. Moving
  the mean of the normal law to `0` would be a change of a fixed size.
* **Digital options have no price but the trivial bounds.** A payment of `1` if the price at the
  time `2` is at least `K` has under the pricing laws values as near to `0` and to `1` as we like,
  for every `K` (`digital_value`). The cheapest superhedge is the full payment (`superhedge_iff`),
  and the superhedging duality turns this into a statement on the pricing laws.

**Illustrative.** The numbers `100`, `2`, `8` and the times `1` and `2`. What matters is that the
move can be larger than any bound in both directions, whatever was known before.

**Assumed.** The report comes at a known time, zero rates, no costs, and what is known before the
report is independent of the move. The filtration satisfies the usual conditions. Such a model
exists (`exists_isOutageModel`).

**Limits.** That nobody trades is a statement about strategies with a bound for the losses named in
advance. A trader who accepts losses without a bound can buy at `100` and has the expected gain `2`.

## Main results

* `exists_isOutageModel`: the model exists.
* `admissibleGain_ae_eq_zero`: every admissible gain is `0`.
* `mem_separatingLaws`, `notMem_pricingLaws`: the real law is separating and not a pricing law.
* `exists_pricingLaw_near`: a pricing law as near to the real law as we like.
* `superhedge_iff`: the cheapest superhedge of a payment on an event.
* `digital_value`: the values of a digital option.

## References

* [F. Delbaen and W. Schachermayer, *The fundamental theorem of asset pricing for unbounded
  stochastic processes*][DelbaenSchachermayer1998], Section 5 (the remark on a price with one
  normally distributed jump)

## Tags

power price, unbounded jump, σ-martingale, separating measure, superhedging, digital option,
JEL G13, JEL Q41, MSC 60G44, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.Examples.OutageNews

open MeasureTheory ProbabilityTheory Filter Set Function MathFinLib
open scoped NNReal ENNReal Topology MeasureTheory.Filtration

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {ξ : Ω → ℝ}

/-- The price of power for delivery next month: `100` until the news at the time `1`, and
`100 + ξ` from then on. -/
noncomputable def price (ξ : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := 100 + if 1 ≤ t then ξ ω else 0

/-- The model: the filtration satisfies the usual conditions, the move `ξ` is known at the time `1`,
it is independent of what is known before, and it is normally distributed with mean `2` and standard
deviation `8`. -/
structure IsOutageModel (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (ξ : Ω → ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  isComplete : 𝓕.IsComplete P
  isRightContinuous : 𝓕.IsRightContinuous
  measurable : Measurable[𝓕 1] ξ
  indep : Indep (⨆ t : Iio (1 : ℝ≥0), 𝓕 t) (MeasurableSpace.comap ξ inferInstance) P
  hasLaw : HasLaw ξ (gaussianReal 2 64) P

/-- **The model exists**: nothing but null events is known before the time `1`, and everything from
then on. -/
theorem exists_isOutageModel : ∃ (Ω : Type) (m : MeasurableSpace Ω) (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) (ξ : Ω → ℝ), IsOutageModel 𝓕 P ξ := by
  set R : Measure ℝ := gaussianReal 2 64
  let 𝓖 : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ) :=
    { seq := fun t ↦ if 1 ≤ t then inferInstance else ⊥
      mono' := fun s t hst ↦ by
        beta_reduce
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (h1.trans hst) h2
        · exact bot_le
        · exact le_rfl
      le' := fun t ↦ by
        split_ifs
        · exact le_rfl
        · exact bot_le }
  have h1 : (inferInstance : MeasurableSpace ℝ) ≤ 𝓖 1 := by simp [𝓖]
  have hR := completedMeasure_apply R
  -- the null sets are added on the completed space
  let 𝓗 := ItoLocalMartingale.nullAugmentation (completedAmbientFiltration R 𝓖) (completedMeasure R)
  have h𝓗 (t : ℝ≥0) : 𝓗 t = eventuallyMeasurableSpace (𝓖 t) (ae R) :=
    nullAugmentation_completedAmbientFiltration_apply R 𝓖 t
  have : 𝓗.IsComplete (completedMeasure R) := ItoLocalMartingale.isComplete_nullAugmentation _
  refine ⟨ℝ, _, 𝓗₊, completedMeasure R, id, inferInstance, isComplete_rightCont, inferInstance,
    fun B hB ↦ 𝓗.le_rightCont 1 _ (h𝓗 1 ▸ ⟨B, h1 _ hB, .rfl⟩), ?_, ?_⟩
  · have h2 : ⨆ t : Iio (1 : ℝ≥0), 𝓗₊ t ≤ eventuallyMeasurableSpace ⊥ (ae R) := by
      refine iSup_le fun ⟨t, ht⟩ ↦ ?_
      obtain ⟨s, hts, hs⟩ := exists_between (mem_Iio.1 ht)
      rw [Filtration.rightCont_eq]
      have h3 : 𝓖 s = ⊥ := ite_eq_right (not_le.2 hs)
      exact (iInf₂_le s hts).trans (h3 ▸ h𝓗 s).le
    rw [Indep_iff]
    intro A B hA _
    obtain ⟨C, hC, h⟩ := h2 _ hA
    rcases MeasurableSpace.measurableSet_bot_iff.1 hC with rfl | rfl
    · have h3 : R A = 0 := ae_eq_empty.1 h
      rw [hR, hR, h3, zero_mul]
      exact measure_mono_null inter_subset_left h3
    · have h3 : A ∩ B =ᵐ[R] B := by
        filter_upwards [h] with x hx
        exact ⟨And.right, fun h4 ↦ ⟨hx.mpr trivial, h4⟩⟩
      rw [hR, hR, hR, measure_congr h, measure_congr h3, measure_univ, one_mul]
  · have hid : @Measurable _ _ (eventuallyMeasurableSpace inferInstance (ae R)) _ (id : ℝ → ℝ) :=
      fun B hB ↦ ⟨B, hB, .rfl⟩
    refine ⟨hid.aemeasurable, Measure.ext fun B hB ↦ ?_⟩
    rw [Measure.map_apply hid hB, hR]
    rfl

/-! ### The price -/

/-- A step at the time `1` of a height which is known then and not negative. -/
private lemma isCadlagIncreasing_step {η : Ω → ℝ} (hη : Measurable[𝓕 1] η) (h0 : ∀ ω, 0 ≤ η ω) :
    IsCadlagIncreasing 𝓕 fun t ω ↦ if 1 ≤ t then η ω else 0 where
  adapted t := by
    by_cases h : 1 ≤ t
    · simpa only [h, ite_true] using (hη.mono (𝓕.mono h) le_rfl).stronglyMeasurable
    · simpa only [h, ite_false] using stronglyMeasurable_const
  rightContinuous ω t := by
    refine (continuousWithinAt_const (b := if 1 ≤ t then η ω else 0)).congr_of_eventuallyEq ?_ rfl
    by_cases h : 1 ≤ t
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [h, h.trans (le_of_lt hs), ite_true]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (not_le.1 h))] with s hs
      simp only [h, not_le.2 (mem_Iio.1 hs), ite_false]
  zero ω := by simp
  mono ω s t hst := by
    beta_reduce
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hst) h2
    · exact h0 ω
    · exact le_rfl

private lemma isCadlagFiniteVariation_price (hξ : Measurable[𝓕 1] ξ) :
    IsCadlagFiniteVariation 𝓕 fun t ω ↦ price ξ t ω - 100 := by
  have h := (isCadlagIncreasing_step (hξ.max measurable_const)
    fun ω ↦ le_max_right (ξ ω) 0).isCadlagFiniteVariation.sub
      (isCadlagIncreasing_step (hξ.neg.max measurable_const)
        fun ω ↦ le_max_right (-ξ ω) 0).isCadlagFiniteVariation
  convert h using 1
  funext t ω
  simp only [price, Pi.sub_apply]
  split_ifs
  · rw [Pi.neg_apply, max_zero_sub_max_neg_zero_eq_self]
    ring
  · ring

private lemma isIntegrator_price [IsFiniteMeasure P] (hξ : Measurable[𝓕 1] ξ) :
    IsIntegrator 𝓕 P (price ξ) := by
  have h := (isCadlagFiniteVariation_price hξ).isIntegrator (P := P) |>.add
    (isIntegrator_const (P := P) (stronglyMeasurable_const (β := ℝ) (b := 100)))
  convert h using 1
  funext t ω
  simp

private lemma hasSum_price (ω : Ω) (t : ℝ≥0) :
    HasSum (fun s : Ioc 0 t ↦ if (s : ℝ≥0) = 1 then ξ ω else 0) (price ξ t ω - price ξ 0 ω) := by
  by_cases h : 1 ≤ t
  · have h1 := hasSum_ite_eq (⟨1, zero_lt_one, h⟩ : Ioc 0 t) (ξ ω)
    simp only [Subtype.ext_iff] at h1
    simpa [price, h] using h1
  · have h1 (s : Ioc 0 t) : (s : ℝ≥0) ≠ 1 := fun h2 ↦ h (h2 ▸ s.2.2)
    simp [price, h, h1]

private lemma jump_price (ω : Ω) : price ξ 1 ω - leftLim (price ξ · ω) 1 = ξ ω := by
  have := neBot_nhdsLT_of_pos (zero_lt_one (α := ℝ≥0))
  have h : leftLim (price ξ · ω) 1 = 100 := by
    refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp [price, not_le.2 (mem_Iio.1 hs)]
  rw [h]
  simp [price]

/-! ### No strategy with bounded losses -/

/-- The move charges every set of positive length. -/
private lemma measure_preimage_ne_zero (h : IsOutageModel 𝓕 P ξ) {B : Set ℝ} (hB : MeasurableSet B)
    (h0 : volume B ≠ 0) : P (ξ ⁻¹' B) ≠ 0 := by
  rw [← Measure.map_apply_of_aemeasurable h.hasLaw.aemeasurable hB, h.hasLaw.map_eq]
  exact fun h1 ↦ h0 (gaussianReal_absolutelyContinuous' 2 (by norm_num) h1)

/-- A position which is known before the news and whose loss at the news is bounded by an amount
which is known before is `0`. -/
private lemma ae_eq_zero_of_bounded_loss (h : IsOutageModel 𝓕 P ξ) {L θ : Ω → ℝ}
    (hL : Measurable[⨆ t : Iio (1 : ℝ≥0), 𝓕 t] L) (hθ : Measurable[⨆ t : Iio (1 : ℝ≥0), 𝓕 t] θ)
    (hle : ∀ᵐ ω ∂P, 0 ≤ L ω + θ ω * ξ ω) : ∀ᵐ ω ∂P, θ ω = 0 := by
  have := h.isProbabilityMeasure
  have key {A : Set Ω} (hA : MeasurableSet[⨆ t : Iio (1 : ℝ≥0), 𝓕 t] A) {B : Set ℝ}
      (hB : MeasurableSet B) (h0 : volume B ≠ 0)
      (hAB : ∀ ω ∈ A, ξ ω ∈ B → L ω + θ ω * ξ ω < 0) : P A = 0 := by
    have h1 := (Indep_iff _ _ _).1 h.indep _ _ hA ⟨B, hB, rfl⟩
    have h2 : P (A ∩ ξ ⁻¹' B) = 0 := measure_mono_null
      (fun ω hω ↦ not_le.2 (hAB ω hω.1 hω.2)) (ae_iff.1 hle)
    exact (mul_eq_zero.1 (h1.symm.trans h2)).resolve_right (measure_preimage_ne_zero h hB h0)
  have hlt {u v : Ω → ℝ} (hu : Measurable[⨆ t : Iio (1 : ℝ≥0), 𝓕 t] u)
      (hv : Measurable[⨆ t : Iio (1 : ℝ≥0), 𝓕 t] v) :
      MeasurableSet[⨆ t : Iio (1 : ℝ≥0), 𝓕 t] {ω | u ω < v ω} := by
    let : MeasurableSpace Ω := ⨆ t : Iio (1 : ℝ≥0), 𝓕 t
    exact measurableSet_lt hu hv
  have hA (n : ℕ) : P ({ω | L ω < n + 1} ∩ {ω | ((n : ℝ) + 1)⁻¹ < θ ω}) = 0 ∧
      P ({ω | L ω < n + 1} ∩ {ω | θ ω < -((n : ℝ) + 1)⁻¹}) = 0 := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    have e : ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) ^ 2 = n + 1 := by field_simp
    refine ⟨key ((hlt hL measurable_const).inter (hlt measurable_const hθ))
      (measurableSet_Iio (a := -((n : ℝ) + 1) ^ 2)) (by simp) fun ω ⟨h1, h2⟩ h3 ↦ ?_,
      key ((hlt hL measurable_const).inter (hlt hθ measurable_const))
      (measurableSet_Ioi (a := ((n : ℝ) + 1) ^ 2)) (by simp) fun ω ⟨h1, h2⟩ h3 ↦ ?_⟩
    all_goals
      simp only [mem_ofPred_eq, mem_Iio, mem_Ioi] at h1 h2 h3
      nlinarith [inv_pos.2 hn, sq_nonneg ((n : ℝ) + 1)]
  filter_upwards [ae_all_iff.2 fun n ↦ measure_eq_zero_iff_ae_notMem.1 (hA n).1,
    ae_all_iff.2 fun n ↦ measure_eq_zero_iff_ae_notMem.1 (hA n).2] with ω h1 h2
  by_contra h0
  obtain ⟨k, hk⟩ := exists_nat_gt (L ω)
  obtain ⟨l, hl⟩ := exists_nat_one_div_lt (abs_pos.2 h0)
  set n := max k l
  have hkn : (k : ℝ) ≤ n := mod_cast le_max_left k l
  have hln : (l : ℝ) ≤ n := mod_cast le_max_right k l
  have h3 : L ω < n + 1 := by linarith
  have h4 : ((n : ℝ) + 1)⁻¹ < |θ ω| := by
    refine lt_of_le_of_lt ?_ hl
    rw [one_div]
    gcongr
  rcases lt_abs.1 h4 with h5 | h5
  · exact h1 n ⟨h3, h5⟩
  · exact h2 n ⟨h3, by simpa using neg_lt_neg h5⟩

/-- **Nothing can be done with bounded losses**: every admissible gain up to the time `2` is `0`,
almost surely. -/
theorem admissibleGain_ae_eq_zero (h : IsOutageModel 𝓕 P ξ) {g : Ω → ℝ}
    (hg : g ∈ admissibleGains 𝓕 P (fun _ : Unit ↦ price ξ) 2) : g =ᵐ[P] 0 := by
  have := h.isProbabilityMeasure
  have := h.isComplete
  obtain ⟨a, Y, ⟨⟨H, hY⟩, hle⟩, rfl⟩ := hg
  have hS (_ : Unit) := isIntegrator_price (P := P) h.measurable
  -- the holding at the time of the news is zero
  have h0 : ∀ᵐ ω ∂P, H () (1, ω) = 0 := by
    refine ae_eq_zero_of_bounded_loss h (L := fun ω ↦ leftProcess Y (1, ω) + a)
      (@Measurable.add_const _ _ _ _ _ (_) _
        ((stronglyMeasurable_leftProcess hY.adapted hY.cadlag).measurable.comp
          (measurable_prodMk_predictable one_pos)) a)
      ((hY.predictable ()).measurable.comp (measurable_prodMk_predictable one_pos)) ?_
    filter_upwards [hY.jump_ae_eq, hle] with ω h1 h2
    have h3 := h1 1
    have h4 := h2 1 one_le_two
    rw [Finset.univ_unique, Finset.sum_singleton, jump_price] at h3
    change 0 ≤ leftLim (Y · ω) 1 + a + _
    change _ = H () (1, ω) * ξ ω at h3
    linarith
  -- so the gains do not move
  have hφ := stronglyMeasurable_normalizer hY.predictable
  have hφb : IsLocallyBounded 𝓕 P (normalizer H) :=
    isLocallyBounded_of_bounded (abs_normalizer_le H)
  have hφH (i : Unit) : IsLocallyBounded 𝓕 P (normalizer H * H i) :=
    isLocallyBounded_of_bounded (abs_normalizer_mul_le H i)
  have hZ := isVectorIntegral_sumInt hS (H := fun _ ↦ (0 : ℝ≥0 × Ω → ℝ))
    (fun _ ↦ @stronglyMeasurable_zero _ _ 𝓕.predictable _ _)
    fun _ ↦ isLocallyBounded_of_bounded (c := 0) (by simp)
  have hY0 : IsVectorIntegral 𝓕 P (fun _ : Unit ↦ price ξ) (fun _ ↦ 0) Y := by
    refine (isVectorIntegral_iff_of_ne_zero hS
      (fun _ ↦ @stronglyMeasurable_zero _ _ 𝓕.predictable _ _) hφ
      (fun z ↦ (normalizer_pos H z).ne') hφb fun _ ↦
        isLocallyBounded_of_bounded (c := 0) (by simp)).2 ⟨hY.isIntegrator, hY.zero_ae_eq, ?_⟩
    filter_upwards [hY.stochInt_ae_eq hφ hφb hφH, h0,
      (hS ()).isIntegralOperator_stochInt.ae_hasSum_of_hasSum (a := fun s ω ↦
        if s = 1 then ξ ω else 0) (.of_forall hasSum_price)
        (hφ.mul (hY.predictable ())) (hφH ()),
      (hS ()).isIntegralOperator_stochInt.zero_integrand_ae_eq] with ω h1 h2 h3 h4 t
    rw [h1 t]
    simp only [sumInt, Finset.univ_unique, Finset.sum_singleton, mul_zero]
    refine Eq.trans ?_ (h4 t).symm
    refine (h3 t).unique (hasSum_zero.congr_fun fun s ↦ ?_)
    by_cases hs : (s : ℝ≥0) = 1
    · rw [hs]
      change normalizer H (1, ω) * H () (1, ω) * _ = 0
      rw [h2, mul_zero, zero_mul]
    · simp [hs]
  filter_upwards [hY0.ae_eq hZ, (hS ()).isIntegralOperator_stochInt.zero_integrand_ae_eq]
    with ω h1 h2
  rw [h1, Pi.zero_apply]
  simpa only [sumInt, Finset.univ_unique, Finset.sum_singleton] using h2 2

/-- Every law equivalent to `P` is separating: the gains of the admissible strategies have the
mean `0` under it. -/
theorem mem_separatingLaws (h : IsOutageModel 𝓕 P ξ) (hQ : IsEquivProbMeasure P Q) :
    Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P (fun _ : Unit ↦ price ξ) 2) := by
  refine ⟨hQ, fun g hg ↦ ?_⟩
  have h0 : g =ᵐ[Q] 0 := hQ.ac.ae_eq (admissibleGain_ae_eq_zero h hg)
  exact ⟨(integrable_zero Ω ℝ Q).congr h0.symm, (integral_eq_zero_of_ae h0).le⟩

/-! ### The pricing laws -/

/-- The pricing laws: the probabilities equivalent to `P` under which the price up to the time `2`
is a σ-martingale. -/
noncomputable def pricingLaws (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (ξ : Ω → ℝ) :
    Set (Measure Ω) :=
  sigmaMartingaleLaws 𝓕 P fun (_ : Unit) t ↦ price ξ (min t 2)

/-- Under a pricing law for which the move is integrable its mean is `0`. -/
theorem integral_move_eq_zero (h : IsOutageModel 𝓕 P ξ) (hQ : Q ∈ pricingLaws 𝓕 P ξ)
    (hi : Integrable ξ Q) : ∫ ω, ξ ω ∂Q = 0 := by
  have := h.isComplete
  have := hQ.1.isProb
  have : 𝓕.IsComplete Q := .of_absolutelyContinuous hQ.1.ac'
  set X : ℝ≥0 → Ω → ℝ := fun t ↦ price ξ (min t 2)
  have hX : IsSigmaMartingale 𝓕 Q X := hQ.2 ()
  have h0 : X 0 = fun _ ↦ 100 := by
    funext ω
    simp [X, price]
  have h2 : X 2 = fun ω ↦ 100 + ξ ω := by
    funext ω
    simp [X, price]
  have hB : Integrable (fun ω ↦ -(100 + |ξ ω|)) Q := ((integrable_const 100).add hi.abs).neg
  have hle (t : ℝ≥0) (ω : Ω) : |X t ω| ≤ 100 + |ξ ω| := by
    refine (abs_add_le _ _).trans (add_le_add (by norm_num) ?_)
    split_ifs
    · exact le_rfl
    · simp
  have key {Y : ℝ≥0 → Ω → ℝ} (hY : IsSigmaMartingale 𝓕 Q Y) (hY1 : ∀ t ω, |Y t ω| ≤ 100 + |ξ ω|)
      (hY0 : Integrable (Y 0) Q) : ∫ ω, Y 2 ω ∂Q ≤ ∫ ω, Y 0 ω ∂Q := by
    have h1 := (hY.supermartingale_of_le hY0 fun _ ↦ ⟨_, hB, .of_forall fun ω t _ ↦
      neg_le_of_abs_le (hY1 t ω)⟩).setIntegral_le (zero_le : (0 : ℝ≥0) ≤ 2) MeasurableSet.univ
    rwa [setIntegral_univ, setIntegral_univ] at h1
  have hX0 : Integrable (X 0) Q := by
    rw [h0]
    exact integrable_const _
  have h3 := key hX hle hX0
  have h4 := key (hX.const_smul (-1)) (fun t ω ↦ by simpa using hle t ω) (hX0.smul (-1 : ℝ))
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul] at h4
  simp only [h0, h2] at h3 h4
  rw [integral_add (integrable_const _) hi] at h3 h4
  simp only [integral_const, probReal_univ, one_smul] at h3 h4
  linarith

/-- The real law is separating, but it is not a pricing law: the mean of the move is `2`. -/
theorem notMem_pricingLaws (h : IsOutageModel 𝓕 P ξ) : P ∉ pricingLaws 𝓕 P ξ := fun hP ↦ by
  have hi : Integrable ξ P := h.hasLaw.integrable ((memLp_id_gaussianReal 1).integrable le_rfl)
  have h1 := integral_move_eq_zero h hP hi
  rw [h.hasLaw.integral_eq, integral_id_gaussianReal] at h1
  norm_num at h1

/-- **A pricing law as near to the real one as we like.** -/
theorem exists_pricingLaw_near (h : IsOutageModel 𝓕 P ξ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : Ω → ℝ, StronglyMeasurable[𝓕 2] ζ ∧ (∀ ω, 0 < ζ ω) ∧ ∫ ω, |ζ ω - 1| ∂P ≤ ε ∧
      P.withDensity (fun ω ↦ ENNReal.ofReal (ζ ω)) ∈ pricingLaws 𝓕 P ξ := by
  have := h.isProbabilityMeasure
  have := h.isComplete
  have := h.isRightContinuous
  exact exists_mem_sigmaMartingaleLaws_near (fun _ ↦ isIntegrator_price h.measurable)
    (mem_separatingLaws h ⟨h.isProbabilityMeasure, .rfl, .rfl⟩) hε

/-- **The cheapest superhedge is the full payment.** Let `A` be an event which is not null. A
capital `a` superhedges the payment of `1` on `A` if and only if `a ≥ 1`. -/
theorem superhedge_iff (h : IsOutageModel 𝓕 P ξ) {A : Set Ω} (hA0 : P A ≠ 0) (a : ℝ) :
    (∃ g ∈ admissibleGains 𝓕 P (fun _ : Unit ↦ price ξ) 2,
      A.indicator 1 ≤ᵐ[P] fun ω ↦ a + g ω) ↔ 1 ≤ a := by
  have := h.isProbabilityMeasure
  have := h.isComplete
  constructor
  · rintro ⟨g, hg, hAg⟩
    by_contra! ha
    refine hA0 (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [hAg, admissibleGain_ae_eq_zero h hg] with ω h1 h2 hω
    rw [h2, indicator_of_mem hω, Pi.one_apply, Pi.zero_apply] at h1
    linarith
  · intro ha
    have hS (_ : Unit) := isIntegrator_price (P := P) h.measurable
    refine ⟨0, (isAdmissibleIntegral_zero hS 2).mem_admissibleGains, .of_forall fun ω ↦ ?_⟩
    simp only [Pi.zero_apply, add_zero]
    exact (indicator_le_self' (fun _ _ ↦ zero_le_one) ω).trans ha

/-- **The price says nothing about an event.** Let `A` be an event which is not null. Its
probability under a pricing law can be as near to `1` as we like. -/
theorem exists_pricingLaw_lt_measureReal (h : IsOutageModel 𝓕 P ξ) {A : Set Ω}
    (hA : MeasurableSet A) (hA0 : P A ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q ∈ pricingLaws 𝓕 P ξ, 1 - δ < Q.real A := by
  have := h.isProbabilityMeasure
  have := h.isComplete
  by_contra! hle
  obtain ⟨ζ, -, -, -, hζ⟩ := exists_pricingLaw_near h one_pos
  have h1 := (superhedge_iff h hA0 (1 - δ)).1
    ((exists_le_add_admissibleGain_iff_sigmaMartingaleLaws
      (fun _ ↦ isIntegrator_price h.measurable) ⟨_, hζ⟩ (f := A.indicator 1) (b := 0)
      (stronglyMeasurable_one.indicator hA).aestronglyMeasurable
      (.of_forall fun ω ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) ω) (1 - δ)).2 fun Q hQ ↦ by
        have := hQ.1.isProb
        exact ⟨(integrable_const 1).indicator hA, by
          rw [integral_indicator_one hA]
          exact hle Q hQ⟩)
  linarith

/-- **A digital option on the price.** It pays `1` at the time `2` if the price is at least `K`. For
every strike `K` its value under the pricing laws comes as near to `1` and as near to `0` as we
like. -/
theorem digital_value (h : IsOutageModel 𝓕 P ξ) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∃ Q ∈ pricingLaws 𝓕 P ξ, 1 - δ < Q.real {ω | K ≤ price ξ 2 ω}) ∧
      ∃ Q ∈ pricingLaws 𝓕 P ξ, Q.real {ω | K ≤ price ξ 2 ω} < δ := by
  have := h.isProbabilityMeasure
  have hm : Measurable (price ξ 2) := by
    have := h.measurable.mono (𝓕.le 1) le_rfl
    unfold price
    fun_prop
  have hA : MeasurableSet {ω | K ≤ price ξ 2 ω} := measurableSet_le measurable_const hm
  refine ⟨exists_pricingLaw_lt_measureReal h hA ?_ hδ, ?_⟩
  · convert measure_preimage_ne_zero h (measurableSet_Ici (a := K - 100)) (by simp) using 2
    ext ω
    simp [price, add_comm]
  · obtain ⟨Q, hQ, h1⟩ := exists_pricingLaw_lt_measureReal h hA.compl (by
      convert measure_preimage_ne_zero h (measurableSet_Iio (a := K - 100)) (by simp) using 2
      ext ω
      simp [price, lt_sub_iff_add_lt, add_comm]) hδ
    have := hQ.1.isProb
    rw [probReal_compl_eq_one_sub hA] at h1
    exact ⟨Q, hQ, by linarith⟩

end MathFinLib.Examples.OutageNews
