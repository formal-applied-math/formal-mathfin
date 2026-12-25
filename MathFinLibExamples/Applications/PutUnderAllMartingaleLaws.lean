/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Using the library: a put with three exercise dates when only the price today is known

A stock stands at `100` and there is no interest. It moves at the dates `1, 2, 3, …`, and its price
never leaves `[0, 200]`. A desk sells a put with strike `105` that the holder may exercise today, at
date `1` or at date `2`, and at no other time. The desk has no model. It accepts every law under
which the price is a martingale.

The answer is a static hedge. Hold `105` in cash and sell `0.525` shares short. This is worth
`105 - 0.525 s` when the stock stands at `s`, and it covers the payoff at every date because the
price is bounded: `105 - 0.525 s ≥ max (105 - s) 0` for `s` in `[0, 200]` (`put_le_hedge`). It costs
`105 - 52.5 = 52.5` today. Nothing cheaper is safe: if the last move goes to `0` or to `200`, the
put is worth exactly this much.

So before date `2` the Snell envelope for all martingale laws is `105 - 0.525 S_t`, under every law,
and the largest American price is `52.5` (`exists_envelope`). Three features keep simpler theorems
away.

* No single law dominates the martingale laws (`not_dominated`), so the essential supremum over the
  laws cannot be taken under one of them.
* At date `1` the envelope depends on what has happened (`exists_not_ae_const`). It is the value of
  the claim over all laws that agree with the past, not a number.
* The payoff is zero between the dates, so its paths are not right-continuous.

## What the library supplies

* `ConditionalLaws.ofMartingale`: all martingale laws of a nonnegative right-continuous price are a
  family with the rules of dynamic programming.
* `Market.exists_isSnellEnvelope_exerciseValue`: one Snell envelope for all the laws, and the
  smallest strong supermartingale above the payoff.
* `MeasureTheory.Martingale.isStrongSupermartingale`: the hedge is a strong supermartingale.

## Limits

The bound `200` is an input, and the price depends on it: with a higher bound the put costs more.
Moves happen at whole dates only. So this is a problem in discrete time, written in continuous time:
it uses the family, the pasting and the conditioning on the past, not the treatment of irregular
paths between dates. In this example the hedge can be written down. That the value of the stopping
problem buys a hedge for every claim and every family is not shown in the library.
-/

@[expose] public section

open MeasureTheory Set Filter Topology MathFinLib MathFinLib.Contracts
open scoped NNReal ENNReal MeasureTheory.Filtration

namespace MathFinLib.Examples.PutUnderAllMartingaleLaws

/-! ### The market -/

instance : PolishSpace (Icc (0 : ℝ) 200) := isClosed_Icc.polishSpace

/-- A path of closing prices from date `1` on. -/
abbrev Path := ℕ → Icc (0 : ℝ) 200

/-- The price at date `n`. -/
def close : ℕ → Path → ℝ
  | 0, _ => 100
  | n + 1, ω => ω n

theorem measurable_close (n : ℕ) : Measurable (close n) := by
  cases n with
  | zero => exact measurable_const
  | succ n => exact measurable_subtype_coe.comp (measurable_pi_apply n)

theorem close_mem (n : ℕ) (ω : Path) : close n ω ∈ Icc (0 : ℝ) 200 := by
  cases n with
  | zero => norm_num [close]
  | succ n => exact (ω n).2

/-- The information at date `n`: the prices up to `n`. -/
noncomputable def info : Filtration ℕ (inferInstance : MeasurableSpace Path) :=
  .natural close fun n ↦ (measurable_close n).stronglyMeasurable

theorem stronglyAdapted_close : StronglyAdapted info close := Filtration.stronglyAdapted_natural _

theorem exists_gt_floor_eq (t : ℝ≥0) : ∃ s > t, ⌊s⌋₊ = ⌊t⌋₊ := by
  obtain ⟨s, hts, hs⟩ := exists_between (Nat.lt_floor_add_one t)
  exact ⟨s, hts, (Nat.floor_eq_iff zero_le).2 ⟨(Nat.floor_le zero_le).trans hts.le, hs⟩⟩

/-- The market: one stock with price `close ⌊t⌋₊` at time `t`, and no interest. The reference
measure of a `Market` plays no part here; it is the law under which the price stays at `100`. -/
noncomputable def market : Market Unit Path :=
  DiscreteMarket.ofTimeChange (.dirac fun _ ↦ ⟨100, by norm_num⟩) info (Nat.floor_mono (R := ℝ≥0))
    (fun _ ↦ close) (fun _ ↦ 1) (fun _ ↦ one_pos) fun _ ↦ stronglyAdapted_close

/-- The information is constant between the dates, so it is right-continuous. -/
theorem rightCont_market : market.𝓕₊ = market.𝓕 :=
  rightCont_indexComap info Nat.floor_mono exists_gt_floor_eq

/-! ### One more move -/

/-- The path that follows `ω` up to date `n` and stays at `x` afterwards. -/
def follow (n : ℕ) (x : Icc (0 : ℝ) 200) (ω : Path) : Path := fun k ↦ if k < n then ω k else x

theorem close_follow (n m : ℕ) (x : Icc (0 : ℝ) 200) (ω : Path) :
    close m (follow n x ω) = if m ≤ n then close m ω else (x : ℝ) := by
  cases m with
  | zero => simp [close]
  | succ m => simp only [close, follow, Nat.succ_le_iff]; split_ifs <;> rfl

theorem measurable_follow (n : ℕ) (x : Icc (0 : ℝ) 200) : Measurable[info n] (follow n x) := by
  refine @measurable_pi_iff _ _ _ (info n) _ _ |>.2 fun k ↦ ?_
  by_cases h : k < n
  · have h1 : Measurable[info n] fun ω : Path ↦ (⟨close (k + 1) ω, (ω k).2⟩ : Icc (0 : ℝ) 200) :=
      ((stronglyAdapted_close (k + 1)).mono (info.mono h)).measurable.subtype_mk
    convert h1 using 2 with ω
    exact ite_eq_left h
  · simp [follow, h]

/-- What is known at date `n` is what can be read off the path that stops moving at `n`. -/
theorem info_eq_comap (n : ℕ) (x : Icc (0 : ℝ) 200) :
    info n = MeasurableSpace.comap (follow n x) inferInstance := by
  refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (measurable_follow n x).comap_le
  have : close j = close j ∘ follow n x := by
    funext ω
    simp [close_follow, hj]
  rw [this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_close j).comap_le

/-- An event of date `n` does not see what comes after `n`. -/
theorem follow_mem_iff {n : ℕ} {A : Set Path} (hA : MeasurableSet[info n] A)
    (x : Icc (0 : ℝ) 200) (ω : Path) : follow n x ω ∈ A ↔ ω ∈ A := by
  rw [info_eq_comap n x] at hA
  obtain ⟨B, -, rfl⟩ := hA
  have : follow n x (follow n x ω) = follow n x ω := by
    funext k
    simp only [follow]
    split_ifs <;> rfl
  rw [mem_preimage, mem_preimage, this]

/-! ### All martingale laws -/

theorem countablyGenerated_market (t : ℝ≥0) :
    @MeasurableSpace.CountablyGenerated Path (market.𝓕 t) := by
  change @MeasurableSpace.CountablyGenerated Path (info ⌊t⌋₊)
  rw [info_eq_comap _ ⟨100, by norm_num⟩]
  exact .comap _

/-- The desk's family: all laws under which the price is a martingale. -/
noncomputable def family : ConditionalLaws market.𝓕 :=
  .ofMartingale market.asset_adapted
    (fun _ ω ↦ (isCadlag_comp_of_monotone Nat.floor_mono exists_gt_floor_eq (close · ω)).1)
    (fun _ r ω ↦ (close_mem ⌊r⌋₊ ω).1) countablyGenerated_market

/-- One more move after date `n`, to `l` or to `h`, with the probabilities that keep the mean. After
that the price stays where it is. -/
noncomputable def jump (n : ℕ) (l h : Icc (0 : ℝ) 200) (ω : Path) : Measure Path :=
  ENNReal.ofReal ((h - close n ω) / (h - l)) • .dirac (follow n l ω) +
    ENNReal.ofReal ((close n ω - l) / (h - l)) • .dirac (follow n h ω)

section Jump

variable {n : ℕ} {l h : Icc (0 : ℝ) 200} {ω : Path} (hlh : (l : ℝ) < h) (hl : l ≤ close n ω)
  (hh : close n ω ≤ h)

theorem integrable_jump (f : Path → ℝ) : Integrable f (jump n l h ω) :=
  ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

include hlh hl hh in
theorem integral_jump (f : Path → ℝ) : ∫ ω', f ω' ∂jump n l h ω =
    ((h - close n ω) * f (follow n l ω) + (close n ω - l) * f (follow n h ω)) / (h - l) := by
  have h1 := sub_pos.2 hlh
  rw [jump, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp))]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.2 hh) h1.le),
    ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.2 hl) h1.le)]
  ring

include hlh hl hh in
/-- One more move knows the past up to `n`. -/
theorem jump_apply_eq_one {A : Set Path} (hA : MeasurableSet[info n] A) (hω : ω ∈ A) :
    jump n l h ω A = 1 := by
  have h1 := sub_pos.2 hlh
  simp only [jump, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem ((follow_mem_iff hA _ ω).2 hω), mul_one]
  rw [← ENNReal.ofReal_add (div_nonneg (sub_nonneg.2 hh) h1.le)
    (div_nonneg (sub_nonneg.2 hl) h1.le), ← ENNReal.ofReal_one]
  congr 1
  field_simp
  ring

include hlh hl hh in
/-- After date `n` the price is a martingale under one more move. -/
theorem isMartingaleAfter_jump {t : ℝ≥0} (ht : ⌊t⌋₊ = n) :
    IsMartingaleAfter market.asset market.𝓕 t (jump n l h ω) where
  integrable _ _ _ := integrable_jump _
  setIntegral_eq _ r s htr hrs A hA := by
    have hA' : MeasurableSet A := market.𝓕.le r A hA
    have h1 := sub_pos.2 hlh
    have hnr : n ≤ ⌊r⌋₊ := ht ▸ Nat.floor_mono htr
    have hrs' : ⌊r⌋₊ ≤ ⌊s⌋₊ := Nat.floor_mono hrs
    change ∫ ω' in A, close ⌊s⌋₊ ω' ∂_ = ∫ ω' in A, close ⌊r⌋₊ ω' ∂_
    rw [← integral_indicator hA', ← integral_indicator hA', integral_jump hlh hl hh,
      integral_jump hlh hl hh]
    rcases hnr.lt_or_eq with hr | hr
    · simp only [indicator, close_follow, hr.not_ge, (hr.trans_le hrs').not_ge, ite_false]
    rcases hrs'.lt_or_eq with hs | hs
    · have hAn : MeasurableSet[info n] A := hr ▸ hA
      by_cases hω : ω ∈ A
      · simp only [indicator, follow_mem_iff hAn, hω, ite_true, close_follow, ← hr, le_refl,
          (hr.trans_lt hs).not_ge, ite_false]
        field_simp
        ring
      · simp only [indicator, follow_mem_iff hAn, hω, ite_false]
    · rw [hs]

end Jump

theorem measurable_jump (n : ℕ) (l h : Icc (0 : ℝ) 200) : Measurable[info n] (jump n l h) := by
  refine @Measure.measurable_of_measurable_coe _ _ _ (info n) _ fun A hA ↦ ?_
  have h1 : Measurable[info n] (close n) := (stronglyAdapted_close n).measurable
  have h2 (x : Icc (0 : ℝ) 200) : Measurable[info n] fun ω ↦ Measure.dirac (follow n x ω) A :=
    (Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp (measurable_follow n x))
  simp only [jump, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ((((measurable_const.sub h1).div_const _).ennreal_ofReal).mul (h2 l)).add
    ((((h1.sub measurable_const).div_const _).ennreal_ofReal).mul (h2 h))

/-- A price that moves once, at date `1`, is a martingale. -/
theorem jump_mem {l h : Icc (0 : ℝ) 200} (hl : (l : ℝ) < 100) (hh : 100 < (h : ℝ)) (ω : Path) :
    jump 0 l h ω ∈ family.laws := by
  have hl' : (l : ℝ) ≤ close 0 ω := hl.le
  have hh' : close 0 ω ≤ (h : ℝ) := hh.le
  have h1 : IsProbabilityMeasure (jump 0 l h ω) :=
    ⟨jump_apply_eq_one (hl.trans hh) hl' hh' MeasurableSet.univ (mem_univ ω)⟩
  exact ⟨h1, (isMartingaleAfter_zero_iff market.asset_adapted).1
    (isMartingaleAfter_jump (hl.trans hh) hl' hh' Nat.floor_zero)⟩

/-! ### The claim -/

/-- The put with strike `105`, payable today and at the dates `1` and `2`. -/
noncomputable def claim (t : ℝ≥0) : Payoff Unit :=
  if t ∈ ({0, 1, 2} : Set ℝ≥0) then .put (.obs () t) 105 else .const 0

theorem exerciseValue_claim (t : ℝ≥0) (ω : Path) : market.exerciseValue claim t ω =
    ({0, 1, 2} : Set ℝ≥0).indicator (fun _ ↦ max (105 - close ⌊t⌋₊ ω) 0) t := by
  have hD : market.deflator t ω = 1 := by
    simp [market, DiscreteMarket.ofTimeChange, Market.deflator]
  rw [Market.exerciseValue, hD, one_mul]
  by_cases h : t ∈ ({0, 1, 2} : Set ℝ≥0)
  · rw [claim, ite_eq_left h, indicator_of_mem h]
    rfl
  · rw [claim, ite_eq_right h, indicator_of_notMem h]
    rfl

/-- **The hedge covers the payoff.** For a price `s` in `[0, 200]`, cash of `105` and a short
position of `0.525` shares are worth at least the put. -/
theorem put_le_hedge {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 200) : max (105 - s) 0 ≤ 105 - 0.525 * s :=
  max_le (by linarith [hs.1]) (by linarith [hs.2])

/-- The exercise value lies between zero and the hedge. -/
theorem exerciseValue_mem (t : ℝ≥0) (ω : Path) :
    market.exerciseValue claim t ω ∈ Icc 0 (105 - 0.525 * close ⌊t⌋₊ ω) := by
  have h := close_mem ⌊t⌋₊ ω
  rw [exerciseValue_claim, indicator_apply]
  split_ifs
  · exact ⟨le_max_right _ _, put_le_hedge h⟩
  · exact ⟨le_rfl, by linarith [h.2]⟩

theorem isOptional_close : IsOptionalProcess market.𝓕 fun t ω ↦ close ⌊t⌋₊ ω :=
  isOptionalProcess_of_isCadlag (fun t ↦ (stronglyAdapted_close ⌊t⌋₊).measurable)
    fun ω ↦ isCadlag_comp_of_monotone Nat.floor_mono exists_gt_floor_eq (close · ω)

/-- The claim satisfies the hypotheses of the aggregation theorem. -/
theorem isReward_claim : family.IsReward 2 (market.exerciseValue claim) := by
  have hopt : IsOptionalProcess market.𝓕 (market.exerciseValue claim) := by
    have h1 := isOptionalProcess_of_measurable_time (Ω := Path) market.𝓕
      (f := ({0, 1, 2} : Set ℝ≥0).indicator 1)
      (measurable_one.indicator (Set.toFinite _).measurableSet)
    have h2 : Measurable fun x : ℝ ↦ max (105 - x) 0 := by fun_prop
    have h3 : market.exerciseValue claim = fun t ω ↦
        ({0, 1, 2} : Set ℝ≥0).indicator 1 t * max (105 - close ⌊t⌋₊ ω) 0 := by
      funext t ω
      simp only [exerciseValue_claim, indicator_apply, Pi.one_apply, ite_mul, one_mul, zero_mul]
    rw [h3]
    exact Measurable.mul h1 (h2.comp isOptional_close)
  have hb (t : ℝ≥0) (ω : Path) : market.exerciseValue claim t ω ≤ 105 :=
    (exerciseValue_mem t ω).2.trans (by linarith [(close_mem ⌊t⌋₊ ω).1])
  have hi {Q : Measure Path} (hQ : Q ∈ family.laws) {τ : Path → ℝ≥0}
      (hτ : τ ∈ stoppingTimes market.𝓕₊ 0 2) :
      Integrable (fun ω ↦ market.exerciseValue claim (τ ω) ω) Q := by
    have := family.isProbabilityMeasure hQ
    rw [rightCont_market] at hτ
    have h1 := (hopt.measurable_comp hτ).mono hτ.1.measurableSpace_le le_rfl
    refine .of_bound h1.aestronglyMeasurable 105 (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (exerciseValue_mem _ ω).1]
    exact hb _ _
  refine ⟨by rwa [rightCont_market], fun Q hQ τ hτ ↦ hi hQ hτ, 105, ?_⟩
  rintro _ ⟨Q, hQ, τ, hτ, rfl⟩
  have := family.isProbabilityMeasure hQ
  simpa using integral_mono (hi hQ hτ) (integrable_const 105) fun ω ↦ hb (τ ω) ω

/-! ### The envelope -/

/-- The value of the hedge is a strong supermartingale under every martingale law. -/
theorem isStrongSupermartingale_hedge {Q : Measure Path} (hQ : Q ∈ family.laws) :
    IsStrongSupermartingale market.𝓕 2 (fun t ω ↦ 105 - 0.525 * close ⌊t⌋₊ ω) Q := by
  have := family.isProbabilityMeasure hQ
  have h1 := ((martingale_const market.𝓕 Q (105 : ℝ)).sub
    ((hQ.2 ()).smul (0.525 : ℝ))).isStrongSupermartingale
    (fun ω ↦ (isCadlag_comp_of_monotone Nat.floor_mono exists_gt_floor_eq
      fun n ↦ 105 - 0.525 * close n ω).1) 2
  rwa [rightCont_market] at h1

/-- The lowest price. -/
def low : Icc (0 : ℝ) 200 := ⟨0, by norm_num⟩

/-- The highest price. -/
def high : Icc (0 : ℝ) 200 := ⟨200, by norm_num⟩

/-- If the last move goes to `0` or to `200`, waiting for date `2` is worth as much as the hedge. -/
theorem integral_exerciseValue_jump {n : ℕ} (hn : n < 2) (ω : Path) :
    ∫ ω', market.exerciseValue claim 2 ω' ∂jump n low high ω = 105 - 0.525 * close n ω := by
  rw [integral_jump (by norm_num [low, high]) (close_mem n ω).1 (close_mem n ω).2]
  simp only [exerciseValue_claim, Nat.floor_ofNat, close_follow, hn.not_ge, ite_false]
  norm_num [low, high]
  ring

/-- Before date `2` the envelope is at least the hedge, under every law `Q`: the law that follows
`Q` up to `t` and then moves once more, to `0` or to `200`, is a martingale law too. -/
theorem hedge_le {Q : Measure Path} (hQ : Q ∈ family.laws) {V : ℝ≥0 → Path → ℝ}
    (hV : IsSnellEnvelope market.𝓕 family.laws 2 (market.exerciseValue claim) V) {t : ℝ≥0}
    (ht : t < 2) : (fun ω ↦ 105 - 0.525 * close ⌊t⌋₊ ω) ≤ᵐ[Q] V t := by
  have := family.isProbabilityMeasure hQ
  have hmem := const_mem_stoppingTimes market.𝓕 (zero_le : 0 ≤ t) ht.le
  have hmem' := const_mem_stoppingTimes market.𝓕 (zero_le : 0 ≤ (2 : ℝ≥0)) le_rfl
  have hσ : hmem.1.measurableSpace = market.𝓕 t := IsStoppingTime.measurableSpace_const _ t
  have hlh : (low : ℝ) < high := by norm_num [low, high]
  have hκ : Measurable[market.𝓕 t] (jump ⌊t⌋₊ low high) := measurable_jump _ _ _
  have hκ1 (ω : Path) (A : Set Path) (hA : MeasurableSet[market.𝓕 t] A) (hω : ω ∈ A) :
      jump ⌊t⌋₊ low high ω A = 1 :=
    jump_apply_eq_one hlh (close_mem _ ω).1 (close_mem _ ω).2 hA hω
  have hR : Q.bind (jump ⌊t⌋₊ low high) ∈ family.laws :=
    family.bind_mem t hQ hκ (.of_forall fun ω ↦
      ⟨hκ1 ω, isMartingaleAfter_jump hlh (close_mem _ ω).1 (close_mem _ ω).2 rfl⟩)
  have hagree {A : Set Path} (hA : MeasurableSet[market.𝓕 t] A) :
      Q.bind (jump ⌊t⌋₊ low high) A = Q A :=
    bind_apply_of_measurableSet (market.𝓕.le t) hκ (.of_forall hκ1) hA
  have hcond := condExp_bind (market.𝓕.le t) hκ (.of_forall hκ1)
    (isReward_claim.integrable _ hR _ (by rwa [rightCont_market]))
  have hcond' : (Q.bind (jump ⌊t⌋₊ low high))[market.exerciseValue claim 2 | market.𝓕 t] =ᵐ[Q]
      fun ω ↦ 105 - 0.525 * close ⌊t⌋₊ ω := by
    have hn : ⌊t⌋₊ < 2 := (Nat.floor_lt zero_le).2 ht
    simp only [integral_exerciseValue_jump hn] at hcond
    refine (hagree (MeasurableSet.compl ?_)).symm.trans hcond
    exact measurableSet_eq_fun (m := market.𝓕 t) stronglyMeasurable_condExp.measurable
      (((stronglyAdapted_close ⌊t⌋₊).measurable.const_mul 0.525).const_sub 105)
  refine hcond'.symm.le.trans ((hV Q hQ _ hmem).le _ ⟨_, hR, fun A hA ↦ ?_, _, hmem', ?_, ?_⟩)
  · exact hagree (hσ ▸ hA)
  · exact fun _ ↦ ht.le
  · rw [hσ]

/-- **The envelope under all martingale laws.** There is one process `V` above the exercise values
that is their Snell envelope for the family and a strong supermartingale under every law. Before
date `2` it is `105 - 0.525 S_t` almost surely under every law. The largest American price is
`52.5`, and it is attained. -/
theorem exists_envelope :
    ∃ V : ℝ≥0 → Path → ℝ, (∀ t ω, market.exerciseValue claim t ω ≤ V t ω) ∧
      IsSnellEnvelope market.𝓕 family.laws 2 (market.exerciseValue claim) V ∧
      (∀ Q ∈ family.laws, IsStrongSupermartingale market.𝓕 2 V Q) ∧
      (∀ Q ∈ family.laws, ∀ t < 2, V t =ᵐ[Q] fun ω ↦ 105 - 0.525 * close ⌊t⌋₊ ω) ∧
      IsGreatest ((fun Q ↦ market.americanPrice Q claim 2) '' family.laws) 52.5 := by
  have hQ₀ : jump 0 low high (fun _ ↦ low) ∈ family.laws :=
    jump_mem (by norm_num [low]) (by norm_num [high]) _
  obtain ⟨V, hle, hV, -, hS, hmin, hprice, hval⟩ := market.exists_isSnellEnvelope_exerciseValue
    rightCont_market.symm countablyGenerated_market family ⟨_, hQ₀⟩ isReward_claim
  have hform {Q : Measure Path} (hQ : Q ∈ family.laws) {t : ℝ≥0} (ht : t < 2) :
      V t =ᵐ[Q] fun ω ↦ 105 - 0.525 * close ⌊t⌋₊ ω := by
    refine (Filter.EventuallyLE.antisymm ?_ (hedge_le hQ hV ht))
    exact (hmin (fun t ω ↦ 105 - 0.525 * close ⌊t⌋₊ ω)
      ((isOptional_close.const_mul 0.525).const_sub 105) (fun Q hQ ↦
        ⟨isStrongSupermartingale_hedge hQ, .of_forall fun ω t _ ↦ (exerciseValue_mem t ω).2⟩)
      Q hQ).mono fun ω h ↦ h t ht.le
  have hvalue : family.value 2 (market.exerciseValue claim) = 52.5 := by
    refine hval.unique ?_
    have h1 : (fun Q : Measure Path ↦ ∫ ω, V 0 ω ∂Q) '' family.laws = {52.5} := by
      refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨⟨_, _, hQ₀, rfl⟩, ?_⟩
      rintro _ ⟨Q, hQ, rfl⟩
      have := family.isProbabilityMeasure hQ
      change ∫ ω, V 0 ω ∂Q = _
      rw [integral_congr_ae (hform hQ zero_lt_two)]
      norm_num [close]
    rw [h1]
    exact isLUB_singleton
  rw [hvalue] at hprice
  refine ⟨V, hle, hV, hS, fun Q hQ t ht ↦ hform hQ ht, ⟨_, hQ₀, ?_⟩, hprice.1⟩
  refine (hprice.1 ⟨_, hQ₀, rfl⟩).antisymm ?_
  have := family.isProbabilityMeasure hQ₀
  have h1 (θ : StoppingRule market.𝓕 2) : ∫ ω, market.exerciseValue claim (θ.time ω) ω
      ∂jump 0 low high (fun _ ↦ low) ≤ 52.5 := by
    rw [← hvalue]
    refine isReward_claim.integral_le_value hQ₀ ?_
    rw [rightCont_market, stoppingTimes_zero_eq_range]
    exact mem_range_self θ
  refine le_trans (le_of_eq ?_) (Market.integral_le_americanPrice h1 (.constant _ 2 2 le_rfl))
  exact (integral_exerciseValue_jump zero_lt_two _).trans (by norm_num [close]) |>.symm

/-! ### What the family looks like -/

/-- What is almost sure under one more move holds after both moves. -/
theorem forall_of_ae_jump {n : ℕ} {l h : Icc (0 : ℝ) 200} {ω : Path} (hl : l < close n ω)
    (hh : close n ω < h) {p : Path → Prop} (hp : ∀ᵐ ω' ∂jump n l h ω, p ω') :
    p (follow n l ω) ∧ p (follow n h ω) := by
  have h1 := sub_pos.2 (hl.trans hh)
  have h2 : ENNReal.ofReal ((h - close n ω) / (h - l)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (div_pos (sub_pos.2 hh) h1)).ne'
  have h3 : ENNReal.ofReal ((close n ω - l) / (h - l)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (div_pos (sub_pos.2 hl) h1)).ne'
  rw [jump, ae_add_measure_iff, Measure.ae_ennreal_smul_measure_iff h2,
    Measure.ae_ennreal_smul_measure_iff h3, ae_dirac_eq, ae_dirac_eq] at hp
  exact hp

/-- **No law dominates the martingale laws.** The first move may go to any price below `100`, and a
`σ`-finite measure has only countably many atoms. -/
theorem not_dominated (R : Measure Path) [SigmaFinite R] : ¬ ∀ Q ∈ family.laws, Q ≪ R := by
  intro h
  have hcount : {p : Path | 0 < R {p}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun p ↦ measurableSet_singleton p)
      fun p q hpq ↦ disjoint_singleton.2 hpq
  have hsub : Icc (0 : ℝ) 50 ⊆ close 1 '' {p : Path | 0 < R {p}} := by
    intro x hx
    let l : Icc (0 : ℝ) 200 := ⟨x, hx.1, hx.2.trans (by norm_num)⟩
    have hl : (l : ℝ) < 100 := hx.2.trans_lt (by norm_num)
    have hh : (100 : ℝ) < high := by norm_num [high]
    refine ⟨follow 0 l fun _ ↦ low, ?_, by simp [close_follow, l]⟩
    change 0 < R _
    refine pos_iff_ne_zero.2 fun h0 ↦ ?_
    have h1 := h _ (jump_mem hl hh fun _ ↦ low) h0
    exact (forall_of_ae_jump (n := 0) hl hh (measure_eq_zero_iff_ae_notMem.1 h1)).1 rfl
  exact (Cardinal.Real.Icc_countable_iff.1 ((hcount.image _).mono hsub)).not_gt (by norm_num)

/-- **At date `1` the value `105 - 0.525 S_1` is not a number.** By `exists_envelope` it is the
envelope at date `1`. Under some martingale law the price has moved up or down by then, and the
envelope with it. -/
theorem exists_not_ae_const : ∃ Q ∈ family.laws, ∀ v : ℝ,
    ¬ (fun ω ↦ 105 - 0.525 * close 1 ω) =ᵐ[Q] fun _ ↦ v := by
  have hl : (low : ℝ) < 100 := by norm_num [low]
  have hh : (100 : ℝ) < high := by norm_num [high]
  refine ⟨_, jump_mem hl hh fun _ ↦ low, fun v hv ↦ ?_⟩
  obtain ⟨h1, h2⟩ := forall_of_ae_jump (n := 0) hl hh hv
  have h3 := h1.trans h2.symm
  norm_num [close_follow, low, high] at h3

end MathFinLib.Examples.PutUnderAllMartingaleLaws
