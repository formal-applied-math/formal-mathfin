/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Insurance.OptimalDividends.FirstClaim

/-!
# What the insurers gain from holding their surplus until the next claim

Paying out the surplus `x` and all premiums until the next claim is worth `a · x + C`, with
`C = a · p / (c + λ)` (`premiumWorth`). This file measures every other strategy against that one.

The gain from holding the surplus `X` until the clock of rate `c + λ` rings, when the surplus `y`
after a survived claim is worth `a · y + C + b`, is

`holdGain b X = λ / (c + λ) ∫_{α ≤ X} (a · (X - α) + C + b) dF(α) - a · X`.

Let `X_u` be the surplus of a strategy as long as no claim has arrived. If `b` bounds what the value
after the next claim has above `a · y + C`, then the value of the strategy is at most
`a · x + C + 𝔼[holdGain b X_τ]`, with `τ ∼ Exp(c + λ)` (`Strategy.value_le_of_holdGain`). So a
problem over strategies becomes a problem for deterministic paths.

The bound is attained by explicit strategies. `follow` keeps the surplus on a given continuous path
until the first claim, then pays out everything, and all premiums until the second claim. Its value
is `a · x + C + 𝔼[holdGain 0 X_τ]` (`follow_value`).

## Main definitions

* `DividendModel.holdGain`: the gain from holding a surplus until the next claim.
* `DividendModel.IsTarget`: the continuous paths to which payments alone can hold the surplus.
* `DividendModel.follow`: the strategy that holds the surplus on such a path until the first claim.

## Main results

* `DividendModel.Strategy.value_le_of_holdGain`: the upper bound for every strategy.
* `DividendModel.follow_value`: the value of the explicit strategies.

## References

* [P. Azcue and N. Muler, *A multidimensional problem of optimal dividends with irreversible
  switching: a convergent numerical scheme*][AzcueMuler2018], Section 2

## Tags

optimal dividends, dynamic programming, singular control, MSC 91G05, MSC 93E20, JEL G22
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped ENNReal

namespace MathFinLib

namespace DividendModel

variable {ι : Type*} {M : DividendModel ι} {x : ι → ℝ} {X : ℝ → ι → ℝ}

/-! ### Strategies that hold the surplus on a path -/

/-- `X` is a continuous path to which payments alone can hold the surplus that starts at `x`: a lump
at time `0` leads from `x` to `X 0`, and `X` grows at most at the rates of the premiums. -/
structure IsTarget (M : DividendModel ι) (x : ι → ℝ) (X : ℝ → ι → ℝ) : Prop where
  continuous : Continuous X
  monotone : Monotone fun u ↦ u • M.premium - X u
  le_start : X 0 ≤ x
  nonneg : ∀ u ≥ 0, 0 ≤ X u

lemma IsTarget.monotone_pay (hX : M.IsTarget x X) (i : ι) :
    Monotone fun u ↦ x i + u * M.premium i - X u i := fun u v huv ↦ by
  have := hX.monotone huv i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
  linarith

lemma IsTarget.continuous_apply (hX : M.IsTarget x X) (i : ι) : Continuous fun u ↦ X u i :=
  (_root_.continuous_apply i).comp hX.continuous

/-- The payments that hold the surplus on the path `X`, as long as no claim arrives. -/
noncomputable def holdPath (hX : M.IsTarget x X) (i : ι) : StieltjesFunction ℝ :=
  splice 0 (fun _ ↦ 0) (fun u ↦ x i + u * M.premium i - X u i) monotone_const (hX.monotone_pay i)
    (fun _ ↦ continuousWithinAt_const)
    (fun _ ↦ (by have := hX.continuous_apply i; fun_prop : Continuous _).continuousWithinAt)
    fun _ _ ↦ by simpa using hX.le_start i

/-- The payments of `follow` from the first claim on: at once what is left, then the premiums until
the second claim. If the first claim is ruin, nothing is paid. -/
noncomputable def closePath (hX : M.IsTarget x X) (ω : Scenario ι) (i : ι) (u : ℝ) : ℝ :=
  open scoped Classical in
  if (ω 0).2 ≤ X (max (claimTime ω 1) 0) then
    x i + max (max (claimTime ω 1) 0) (min u (claimTime ω 2)) * M.premium i - (ω 0).2 i
  else holdPath hX i (max (claimTime ω 1) 0)

lemma monotone_closePath (hX : M.IsTarget x X) (ω : Scenario ι) (i : ι) :
    Monotone (closePath hX ω i) := fun u v huv ↦ by
  have := (M.premium_pos i).le
  unfold closePath
  split_ifs
  · gcongr
  · exact le_rfl

lemma continuous_closePath (hX : M.IsTarget x X) (ω : Scenario ι) (i : ι) :
    Continuous (closePath hX ω i) := by
  unfold closePath
  split_ifs <;> fun_prop

lemma holdPath_le_closePath (hX : M.IsTarget x X) (ω : Scenario ι) (i : ι) :
    ∀ u < max (claimTime ω 1) 0,
      holdPath hX i u ≤ closePath hX ω i (max (claimTime ω 1) 0) := fun u hu ↦ by
  refine ((holdPath hX i).mono hu.le).trans ?_
  unfold closePath
  split_ifs with h
  · have h1 := h i
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (max (claimTime ω 1) 0)
      (min (max (claimTime ω 1) 0) (claimTime ω 2))) (M.premium_pos i).le
    rw [holdPath, splice_of_le (le_max_right _ _)]
    linarith
  · exact le_rfl

/-- The payments of `follow`. -/
noncomputable def followPath (hX : M.IsTarget x X) (ω : Scenario ι) (i : ι) :
    StieltjesFunction ℝ :=
  splice (max (claimTime ω 1) 0) (holdPath hX i) (closePath hX ω i) (holdPath hX i).mono
    (monotone_closePath hX ω i) (holdPath hX i).right_continuous
    (fun _ ↦ (continuous_closePath hX ω i).continuousWithinAt) (holdPath_le_closePath hX ω i)

private lemma holdPath_of_nonneg (hX : M.IsTarget x X) (i : ι) {u : ℝ} (hu : 0 ≤ u) :
    holdPath hX i u = x i + u * M.premium i - X u i := splice_of_le hu

private lemma leftLim_holdPath (hX : M.IsTarget x X) (i : ι) {s : ℝ} (hs : 0 < s) :
    leftLim (holdPath hX i) s = x i + s * M.premium i - X s i :=
  leftLim_eq_of_eqOn (g := fun s ↦ x i + s * M.premium i - X s i)
    (Continuous.continuousWithinAt (by have := hX.continuous_apply i; fun_prop)).tendsto hs
    fun _ hu ↦ holdPath_of_nonneg hX i hu.1.le

section Regular

variable {ω : Scenario ι}

private lemma followPath_of_lt (hX : M.IsTarget x X) (i : ι) {u : ℝ} (hu : u < claimTime ω 1) :
    followPath hX ω i u = holdPath hX i u := splice_of_lt (lt_max_of_lt_left hu)

private lemma followPath_of_le (hX : M.IsTarget x X) (hω : IsRegularScenario ω)
    (h : (ω 0).2 ≤ X (claimTime ω 1)) (i : ι) {u : ℝ} (hu : claimTime ω 1 ≤ u) :
    followPath hX ω i u = x i + min u (claimTime ω 2) * M.premium i - (ω 0).2 i := by
  have h1 : max (claimTime ω 1) 0 = claimTime ω 1 := max_eq_left (hω.claimTime_nonneg 1)
  rw [followPath, splice_of_le (h1.trans_le hu), closePath, h1, ite_eq_left h,
    max_eq_right (le_min hu (hω.claimTime_one_le 1))]

private lemma followPath_of_ruin (hX : M.IsTarget x X) (hω : IsRegularScenario ω)
    (h : ¬ (ω 0).2 ≤ X (claimTime ω 1)) (i : ι) {u : ℝ} (hu : claimTime ω 1 ≤ u) :
    followPath hX ω i u = x i + claimTime ω 1 * M.premium i - X (claimTime ω 1) i := by
  have h1 : max (claimTime ω 1) 0 = claimTime ω 1 := max_eq_left (hω.claimTime_nonneg 1)
  rw [followPath, splice_of_le (h1.trans_le hu), closePath, h1, ite_eq_right h,
    holdPath_of_nonneg hX i (hω.claimTime_nonneg 1)]

private lemma leftLim_followPath_one (hX : M.IsTarget x X) (hω : IsRegularScenario ω) (i : ι) :
    leftLim (followPath hX ω i) (claimTime ω 1)
      = x i + claimTime ω 1 * M.premium i - X (claimTime ω 1) i := by
  rw [← leftLim_holdPath hX i (hω.claimTime_pos 0)]
  exact leftLim_eq_of_eqOn ((holdPath hX i).mono.tendsto_leftLim _) (hω.claimTime_pos 0) fun u hu ↦
    followPath_of_lt hX i hu.2

private lemma leftLim_followPath (hX : M.IsTarget x X) (hω : IsRegularScenario ω) (i : ι) {v : ℝ}
    (hv : claimTime ω 1 < v) : leftLim (followPath hX ω i) v = followPath hX ω i v := by
  by_cases h : (ω 0).2 ≤ X (claimTime ω 1)
  · rw [followPath_of_le hX hω h i hv.le]
    exact leftLim_eq_of_eqOn
      (g := fun v ↦ x i + min v (claimTime ω 2) * M.premium i - (ω 0).2 i)
      (Continuous.continuousWithinAt (by fun_prop)).tendsto hv
      fun u hu ↦ followPath_of_le hX hω h i hu.1.le
  · rw [followPath_of_ruin hX hω h i hv.le]
    exact leftLim_eq_of_eqOn (g := fun _ ↦ _) tendsto_const_nhds hv
      fun u hu ↦ followPath_of_ruin hX hω h i hu.1.le

private lemma followPath_const (hX : M.IsTarget x X) (hω : IsRegularScenario ω) (i : ι) {u v : ℝ}
    (hu : claimTime ω 2 ≤ u) (hv : claimTime ω 2 ≤ v) :
    followPath hX ω i u = followPath hX ω i v := by
  have h1 : claimTime ω 1 ≤ claimTime ω 2 := hω.claimTime_one_le 1
  by_cases h : (ω 0).2 ≤ X (claimTime ω 1)
  · rw [followPath_of_le hX hω h i (h1.trans hu), followPath_of_le hX hω h i (h1.trans hv),
      min_eq_right hu, min_eq_right hv]
  · rw [followPath_of_ruin hX hω h i (h1.trans hu), followPath_of_ruin hX hω h i (h1.trans hv)]

private lemma ruinAt_zero_followPath (hX : M.IsTarget x X) (hω : IsRegularScenario ω) :
    M.RuinAt x (fun i ↦ followPath hX ω i) ω 0 ↔ ¬ (ω 0).2 ≤ X (claimTime ω 1) := by
  simp only [RuinAt, zero_add, leftLim_followPath_one hX hω, Pi.le_def, not_forall, not_le,
    reserve_apply, Finset.sum_range_one]
  exact exists_congr fun i ↦ by constructor <;> intro h <;> linarith

end Regular

/-- What happens at a claim up to time `u` is known at time `u`. -/
private lemma measurable_ite_claimTime {β : Type*} [MeasurableSpace β] {φ : ℝ × (ι → ℝ) → β}
    (hφ : Measurable φ) (b : β) (n : ℕ) (u : ℝ) :
    Measurable[claimFiltration ι u] fun ω : Scenario ι ↦
      if claimTime ω (n + 1) ≤ u then φ (claimTime ω (n + 1), (ω n).2) else b := by
  intro B hB
  have h1 (C : Set (ℝ × (ι → ℝ))) (hC : MeasurableSet C) : MeasurableSet[claimFiltration ι u]
      {ω : Scenario ι | claimTime ω (n + 1) ≤ u ∧ (claimTime ω (n + 1), (ω n).2) ∈ C} :=
    MeasurableSpace.measurableSet_generateFrom ⟨n, C, hC, rfl⟩
  by_cases hb : b ∈ B
  · convert (h1 _ (hφ hB)).union (h1 univ .univ).compl using 1
    ext ω
    by_cases h : claimTime ω (n + 1) ≤ u <;> simp [h, hb]
  · convert h1 _ (hφ hB) using 1
    ext ω
    by_cases h : claimTime ω (n + 1) ≤ u <;> simp [h, hb]

lemma adapted_followPath [Countable ι] (hX : M.IsTarget x X) (i : ι) (u : ℝ) :
    Measurable[claimFiltration ι u] fun ω ↦ followPath hX ω i u := by
  classical
  rcases lt_or_ge u 0 with hu | hu
  · have h (ω : Scenario ι) : followPath hX ω i u = 0 :=
      (splice_of_lt (hu.trans_le (le_max_right _ _))).trans (splice_of_lt hu)
    simp_rw [h]
    exact measurable_const
  -- the payments up to `u`, given the first claim `q.1` and the time `q.2` of the second, seen
  -- from `u`
  set Ψ : (ℝ × (ι → ℝ)) × ℝ → ℝ := fun q ↦ if q.1.2 ≤ X (max q.1.1 0) then
    x i + max (max q.1.1 0) q.2 * M.premium i - q.1.2 i else holdPath hX i (max q.1.1 0)
  have hm : Measurable Ψ := by
    have h1 : Measurable fun q : (ℝ × (ι → ℝ)) × ℝ ↦ max q.1.1 0 := by fun_prop
    refine Measurable.ite (measurableSet_le measurable_fst.snd (hX.continuous.measurable.comp h1))
      ?_ ((holdPath hX i).mono.measurable.comp h1)
    fun_prop
  have h1 := measurable_ite_claimTime (ι := ι) measurable_id (0, 0) 0 u
  have h2 : Measurable[claimFiltration ι u] fun ω : Scenario ι ↦ min u (claimTime ω 2) := by
    convert measurable_ite_claimTime (ι := ι) (φ := Prod.fst) measurable_fst u 1 u using 2 with ω
    split_ifs with h
    · exact min_eq_right h
    · exact min_eq_left (not_le.1 h).le
  have h3 : MeasurableSet[claimFiltration ι u] {ω : Scenario ι | claimTime ω 1 ≤ u} :=
    MeasurableSpace.measurableSet_generateFrom ⟨0, univ, .univ, by simp⟩
  have h4 : Measurable[claimFiltration ι u] fun ω : Scenario ι ↦ if claimTime ω 1 ≤ u then
      Ψ (if claimTime ω 1 ≤ u then (claimTime ω 1, (ω 0).2) else (0, 0), min u (claimTime ω 2))
      else holdPath hX i u := Measurable.ite h3 (hm.comp (h1.prodMk h2)) measurable_const
  convert h4 using 2 with ω
  split_ifs with h
  · rw [followPath, splice_of_le (max_le h hu), closePath]
  · exact splice_of_lt (lt_max_of_lt_left (not_le.1 h))

/-- **Hold the surplus on the path `X` until the first claim.** If that claim is survived, then
pay out at once what is left, and all premiums until the second claim. -/
noncomputable def follow [Countable ι] (hX : M.IsTarget x X) : M.Strategy x where
  pay ω i := followPath hX ω i
  pay_of_neg ω i u hu := (splice_of_lt (hu.trans_le (le_max_right _ _))).trans (splice_of_lt hu)
  adapted i u := adapted_followPath hX i u
  covered ω hω n u hn hn' hr i := by
    rcases n with _ | n
    · have hu : 0 ≤ u := by simpa using hn
      rw [followPath_of_lt hX i hn', holdPath_of_nonneg hX i hu, reserve_apply,
        Finset.sum_range_zero]
      linarith [show 0 ≤ X u i from hX.nonneg u hu i]
    have h0 : (ω 0).2 ≤ X (claimTime ω 1) :=
      not_not.1 ((ruinAt_zero_followPath hX hω).not.1 (hr 0 (Nat.succ_pos n)))
    rcases n with _ | n
    · rw [followPath_of_le hX hω h0 i hn, min_eq_left hn'.le, reserve_apply,
        Finset.sum_range_one]
    · -- from the second claim on nothing is paid, and that claim was survived
      have h2 : claimTime ω 2 ≤ claimTime ω (n + 2) := hω.strictMono_claimTime.monotone (by omega)
      have h3 := not_lt.1 (not_exists.1 (hr (n + 1) (Nat.lt_succ_self _)) i)
      rw [leftLim_followPath hX hω i (hω.strictMono_claimTime (by omega)),
        followPath_const hX hω i h2 (h2.trans hn), reserve_apply] at h3
      rw [reserve_apply]
      linarith [mul_le_mul_of_nonneg_right hn (M.premium_pos i).le]
  frozen ω hω n hn u hu i := by
    rcases n with _ | n
    · rw [leftLim_followPath_one hX hω,
        followPath_of_ruin hX hω ((ruinAt_zero_followPath hX hω).1 hn) i hu]
    · have h2 : claimTime ω 2 ≤ claimTime ω (n + 2) := hω.strictMono_claimTime.monotone (by omega)
      rw [leftLim_followPath hX hω i (hω.strictMono_claimTime (by omega)),
        followPath_const hX hω i h2 (h2.trans hu)]

lemma follow_pre [Countable ι] (hX : M.IsTarget x X) (i : ι) {u : ℝ} (hu : 0 ≤ u) :
    (follow hX).pre i u = x i + u * M.premium i - X u i := by
  have h : u < claimTime (fun _ ↦ (|u| + 1, 0) : Scenario ι) 1 := by
    rw [claimTime_one]
    linarith [le_abs_self u]
  exact (followPath_of_lt hX i h).trans (holdPath_of_nonneg hX i hu)

lemma follow_surplus [Countable ι] (hX : M.IsTarget x X) {u : ℝ} (hu : 0 ≤ u) :
    (follow hX).surplus u = X u := by
  ext i
  rw [Strategy.surplus, follow_pre hX i hu, sub_sub_cancel]

/-! ### The gain from holding a surplus -/

variable [Fintype ι]

/-- The worth `a · p / (c + λ)` of paying out all premiums until the next claim. -/
noncomputable def premiumWorth (M : DividendModel ι) : ℝ :=
  M.weight ⬝ᵥ M.premium / (M.discount + M.intensity)

/-- The gain from holding the surplus `X` until the next claim, against paying it out at once, if a
surplus `y` left by this claim is worth `a · y + C + b`, with `C` the `premiumWorth`. -/
noncomputable def holdGain (M : DividendModel ι) (b : ℝ) (X : ι → ℝ) : ℝ :=
  M.intensity / (M.discount + M.intensity) *
    ∫ α in Iic X, (M.weight ⬝ᵥ (X - α) + M.premiumWorth + b) ∂M.claimLaw - M.weight ⬝ᵥ X

lemma premiumWorth_nonneg (M : DividendModel ι) : 0 ≤ M.premiumWorth :=
  div_nonneg (M.dotProduct_weight_nonneg fun i ↦ (M.premium_pos i).le) M.clock_rate_pos.le

lemma measurable_dotProduct_weight (M : DividendModel ι) :
    Measurable fun d : ι → ℝ ↦ M.weight ⬝ᵥ d :=
  Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).const_mul _

/-- What is left after a survived claim is bounded, so it is integrable. -/
lemma integrableOn_left (M : DividendModel ι) (b : ℝ) (X : ι → ℝ) :
    IntegrableOn (fun α ↦ M.weight ⬝ᵥ (X - α) + M.premiumWorth + b) (Iic X) M.claimLaw := by
  refine Integrable.of_mem_Icc (M.premiumWorth + b) (M.weight ⬝ᵥ X + M.premiumWorth + b)
    (((M.measurable_dotProduct_weight.comp (measurable_const.sub measurable_id)).add_const
      _).add_const _).aemeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic, ae_restrict_of_ae M.claim_nonneg]
    with α hα h0
  have h1 := M.dotProduct_weight_nonneg (sub_nonneg.2 hα.out)
  have h2 := M.dotProduct_weight_nonneg h0
  rw [dotProduct_sub] at h1 ⊢
  constructor <;> linarith

/-- The mean of what is left after the next claim, if it is survived. -/
lemma lintegral_left (M : DividendModel ι) {b : ℝ} (hb : 0 ≤ b) (X : ι → ℝ) :
    ENNReal.ofReal (M.intensity / (M.discount + M.intensity)) *
        ∫⁻ α in Iic X, ENNReal.ofReal (M.weight ⬝ᵥ (X - α) + M.premiumWorth + b) ∂M.claimLaw
      = ENNReal.ofReal (M.holdGain b X + M.weight ⬝ᵥ X) ∧ 0 ≤ M.holdGain b X + M.weight ⬝ᵥ X := by
  have hq : 0 ≤ M.intensity / (M.discount + M.intensity) :=
    div_nonneg M.intensity_pos.le M.clock_rate_pos.le
  have h0 : 0 ≤ᵐ[M.claimLaw.restrict (Iic X)]
      fun α ↦ M.weight ⬝ᵥ (X - α) + M.premiumWorth + b := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with α hα
    have h1 := M.dotProduct_weight_nonneg (sub_nonneg.2 hα.out)
    have h2 := M.premiumWorth_nonneg
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (M.integrableOn_left b X) h0, ← ENNReal.ofReal_mul hq,
    holdGain, sub_add_cancel]
  exact ⟨rfl, mul_nonneg hq (integral_nonneg_of_ae h0)⟩

/-- What is left after the next claim grows with the surplus that is held. -/
lemma monotone_holdGain_add (M : DividendModel ι) {b : ℝ} (hb : 0 ≤ b) :
    Monotone fun X : ι → ℝ ↦ M.holdGain b X + M.weight ⬝ᵥ X := by
  intro X Y hXY
  obtain ⟨h1, -⟩ := M.lintegral_left hb X
  obtain ⟨h2, h3⟩ := M.lintegral_left hb Y
  refine (ENNReal.ofReal_le_ofReal_iff h3).1 ?_
  rw [← h1, ← h2]
  gcongr
  exact dotProduct_le_dotProduct_of_nonneg_left (sub_le_sub_right hXY _)
    fun i ↦ (M.weight_pos i).le

/-- The discounted integral of a running gain `h`, with the initial surplus and the premiums. -/
private lemma lintegral_running (M : DividendModel ι) (x : ι → ℝ) {h : ℝ → ℝ}
    (hh : Integrable h M.clock)
    (h0 : ∀ u > 0, 0 ≤ M.weight ⬝ᵥ x + M.weight ⬝ᵥ M.premium * u + h u) :
    ∫⁻ u, ENNReal.ofReal (M.weight ⬝ᵥ x + M.weight ⬝ᵥ M.premium * u + h u) ∂M.clock
      = ENNReal.ofReal (M.weight ⬝ᵥ x + M.premiumWorth + ∫ u, h u ∂M.clock) := by
  obtain ⟨hi, he⟩ := integral_affine_expMeasure M.clock_rate_pos (M.weight ⬝ᵥ x)
    (M.weight ⬝ᵥ M.premium)
  rw [premiumWorth, ← he, ← integral_add hi hh]
  refine (ofReal_integral_eq_lintegral_ofReal (hi.add hh) ?_).symm
  filter_upwards [ae_expMeasure_pos M.clock_rate_pos] with u hu using h0 u hu

namespace Strategy

/-- The payments up to time `u` and the gain from then on, as a sum of real numbers. -/
private lemma running_eq (L : M.Strategy x) {b : ℝ} (hb : 0 ≤ b) (u : ℝ) :
    ENNReal.ofReal (M.weight ⬝ᵥ fun i ↦ L.pre i u)
        + ENNReal.ofReal (M.intensity / (M.discount + M.intensity)) *
          ∫⁻ α in Iic (L.surplus u), ENNReal.ofReal
            (M.weight ⬝ᵥ (L.surplus u - α) + M.premiumWorth + b) ∂M.claimLaw
      = ENNReal.ofReal (M.weight ⬝ᵥ x + M.weight ⬝ᵥ M.premium * u + M.holdGain b (L.surplus u))
      ∧ 0 ≤ M.weight ⬝ᵥ x + M.weight ⬝ᵥ M.premium * u + M.holdGain b (L.surplus u) := by
  have h1 := M.dotProduct_weight_nonneg fun i ↦ L.pre_nonneg i u
  obtain ⟨h2, h3⟩ := M.lintegral_left hb (L.surplus u)
  have h4 : M.weight ⬝ᵥ L.surplus u
      = M.weight ⬝ᵥ x + M.weight ⬝ᵥ M.premium * u - M.weight ⬝ᵥ fun i ↦ L.pre i u := by
    rw [show L.surplus u = x + u • M.premium - fun i ↦ L.pre i u from rfl, dotProduct_sub,
      dotProduct_add, dotProduct_smul, smul_eq_mul, mul_comm u]
  have h5 : M.weight ⬝ᵥ x + M.weight ⬝ᵥ M.premium * u + M.holdGain b (L.surplus u)
      = (M.weight ⬝ᵥ fun i ↦ L.pre i u) + (M.holdGain b (L.surplus u) + M.weight ⬝ᵥ L.surplus u) :=
    by linarith
  rw [h2, h5, ENNReal.ofReal_add h1 h3]
  exact ⟨rfl, add_nonneg h1 h3⟩

private lemma measurable_ofReal_pre (L : M.Strategy x) :
    Measurable fun u ↦ ENNReal.ofReal (M.weight ⬝ᵥ fun i ↦ L.pre i u) :=
  (Finset.measurable_sum _ fun i _ ↦ (L.pre i).mono.measurable.const_mul _).ennreal_ofReal

/-- **The bound for every strategy.** Suppose that at each time `u` before the first claim the value
after a survived claim is at most `a · y + C + b`, and that the gain from holding the surplus with
this `b` is at most `h u`. Then the value is at most `a · x + C + 𝔼[h(τ)]`, with `τ ∼ Exp(c + λ)`.
The number `b` may depend on `u`. -/
theorem value_le_of_holdGain (L : M.Strategy x) {h : ℝ → ℝ} (hh : Integrable h M.clock)
    (H : ∀ u > 0, ∃ b ≥ 0, (∀ᵐ α ∂M.claimLaw, α ≤ L.surplus u → M.value (L.surplus u - α)
      ≤ ENNReal.ofReal (M.weight ⬝ᵥ (L.surplus u - α) + M.premiumWorth + b)) ∧
      M.holdGain b (L.surplus u) ≤ h u) :
    L.value ≤ ENNReal.ofReal (M.weight ⬝ᵥ x + M.premiumWorth + ∫ u, h u ∂M.clock) := by
  refine L.value_le_total.trans ?_
  rw [total, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left L.measurable_ofReal_pre, ← M.lintegral_running x hh fun u hu ↦ ?_]
  · refine lintegral_mono_ae ?_
    filter_upwards [ae_expMeasure_pos M.clock_rate_pos] with u hu
    obtain ⟨b, hb, hv, hle⟩ := H u hu
    calc _ ≤ ENNReal.ofReal (M.weight ⬝ᵥ fun i ↦ L.pre i u)
          + ENNReal.ofReal (M.intensity / (M.discount + M.intensity)) *
            ∫⁻ α in Iic (L.surplus u), ENNReal.ofReal
              (M.weight ⬝ᵥ (L.surplus u - α) + M.premiumWorth + b) ∂M.claimLaw := by
          refine add_le_add_right (mul_le_mul_right ?_ _) _
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Iic, ae_restrict_of_ae hv] with α hα h1
            using h1 hα
      _ ≤ _ := (L.running_eq hb u).1.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  · obtain ⟨b, hb, -, hle⟩ := H u hu
    linarith [(L.running_eq hb u).2]

end Strategy

/-! ### The value of holding the surplus on a path -/

/-- After a first claim that is survived, the strategy is worth what is left and the premiums until
the next claim. -/
private lemma follow_afterClaim_value (hX : M.IsTarget x X) (z : ℝ × (ι → ℝ))
    (hz : 0 < z.1 ∧ 0 ≤ z.2) (h0 : 0 ≤ (follow hX).left z) :
    ((follow hX).afterClaim z hz h0).value
      = ENNReal.ofReal (M.weight ⬝ᵥ (follow hX).left z + M.premiumWorth + 0) := by
  have hleft : (follow hX).left z = X z.1 - z.2 := by
    ext i
    have : leftLim ((follow hX).pre i) z.1 = x i + z.1 * M.premium i - X z.1 i :=
      leftLim_eq_of_eqOn (g := fun s ↦ x i + s * M.premium i - X s i)
        (Continuous.continuousWithinAt (by have := hX.continuous_apply i; fun_prop)).tendsto hz.1
        fun _ hu ↦ follow_pre hX i hu.1.le
    simp only [Strategy.left, this, Pi.sub_apply]
    ring
  have hP : MeasurePreserving (fun ω : Scenario ι ↦ (ω 0).1) M.law (expMeasure M.intensity) :=
    measurePreserving_fst.comp (measurePreserving_eval_infinitePi _ 0)
  have := isProbabilityMeasure_expMeasure M.discount_pos
  rw [add_zero, premiumWorth, ← lintegral_affine_min_expMeasure M.discount_pos M.intensity_pos
    (M.dotProduct_weight_nonneg h0) (M.dotProduct_weight_nonneg fun i ↦ (M.premium_pos i).le),
    ← hP.lintegral_comp (Measurable.lintegral_prod_right' (f := fun q : ℝ × ℝ ↦ ENNReal.ofReal
      (M.weight ⬝ᵥ (follow hX).left z + M.weight ⬝ᵥ M.premium * min q.2 q.1)) (by fun_prop)),
    Strategy.value]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_isRegularScenario M] with ω hω
  have hreg : IsRegularScenario (cons z ω) := isRegularScenario_cons.2 ⟨hz, hω⟩
  rw [M.payoff_eq (((follow hX).afterClaim z hz h0).pay_of_neg ω)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_expMeasure_pos M.discount_pos] with u hu
  have h1 : claimTime (cons z ω) 1 = z.1 := claimTime_cons_one z ω
  have h2 : claimTime (cons z ω) 2 = z.1 + (ω 0).1 := by rw [claimTime_cons_succ, claimTime_one]
  have h (i : ι) : ((follow hX).afterClaim z hz h0).pay ω i u
      = (follow hX).left z i + min u (ω 0).1 * M.premium i := by
    change shiftPath (followPath hX (cons z ω) i) z.1 u = _
    have h3 := leftLim_followPath_one hX hreg i
    have h4 := followPath_of_le hX hreg (by
      rw [h1, cons_zero]; exact sub_nonneg.1 (hleft ▸ h0)) i (u := z.1 + u) (by rw [h1]; linarith)
    rw [h1] at h3
    rw [h2, min_add_add_left, cons_zero] at h4
    rw [shiftPath_of_nonneg _ _ hu.le, h3, h4, hleft, Pi.sub_apply]
    ring
  simp_rw [h]
  rw [mul_comm, ← smul_eq_mul, ← dotProduct_smul, ← dotProduct_add]
  rfl

/-- **The value of holding the surplus on a path until the first claim.** It is
`a · x + C + 𝔼[holdGain 0 X_τ]`, with `τ ∼ Exp(c + λ)`. -/
theorem follow_value (hX : M.IsTarget x X) {h : ℝ → ℝ} (hh : Integrable h M.clock)
    (H : ∀ u > 0, M.holdGain 0 (X u) = h u) :
    (follow hX).value
      = ENNReal.ofReal (M.weight ⬝ᵥ x + M.premiumWorth + ∫ u, h u ∂M.clock) := by
  have hrun (u : ℝ) := (follow hX).running_eq le_rfl u
  rw [Strategy.value_eq _ (v := fun y ↦ ENNReal.ofReal (M.weight ⬝ᵥ y + M.premiumWorth + 0))
    (follow_afterClaim_value hX), Strategy.total, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (follow hX).measurable_ofReal_pre,
    ← M.lintegral_running x hh fun u hu ↦ ?_]
  · refine lintegral_congr_ae ?_
    filter_upwards [ae_expMeasure_pos M.clock_rate_pos] with u hu
    rw [(hrun u).1, follow_surplus hX hu.le, H u hu]
  · have := (hrun u).2
    rwa [follow_surplus hX hu.le, H u hu] at this

end DividendModel

end MathFinLib
