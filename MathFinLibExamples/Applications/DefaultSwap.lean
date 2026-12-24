/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# What a credit default swap says about the time of default

A company may default, at a random time `τ`, and then the holder of one unit of its debt loses the
random amount `ξ`. Protection can be bought and sold in continuous time: the buyer pays a premium at
the rate `c` until the default and receives `ξ` at the default. All amounts are in units of the
money market. Nothing is assumed on the law of `τ` and `ξ`, and the market may contain any other
information. What does the premium `c` say about the default, and which other payments can be hedged
with the swap?

A **pricing law** is here a separating law of the swap: a probability equivalent to `P` under which
each gain at `T` from trading the swap, with a wealth bounded below on `[0, T]`, has a mean, and the
mean is at most `0`.

* **Bounds for the probability of a default** (`survivalProbability_mem_Icc`). Let the loss be
  between `ℓ > 0` and `L`. Then under every pricing law the company survives until `t` with a
  probability between `exp (-c t / ℓ)` and `exp (-c t / L)`. These are the numbers for the constant
  default intensities `c / ℓ` and `c / L`, although there need not be an intensity.
* **The seller of default cover** (`exists_sellerPrice_cover`). Cover pays `1`, and not `ξ`, if
  there is a default up to `T`. It has a seller's price process `V`, which before the default stays
  between `1 - exp (-c (T - t) / L)` and `1 - exp (-c (T - t) / ℓ)`. A seller who starts with `V 0`
  and trades the swap by one strategy can withdraw the increasing process `C` on the way, holds
  `V t` at each date `t`, and has exactly the payment at `T`.
* **A known loss** (`exists_hedge_of_known_loss`). If `ξ = ℓ` is known in advance, the two bounds
  agree. Then every bounded payment which depends on the date of the default up to `T` is a constant
  plus the gain of a strategy in the swap. The constant is the mean of the payment for the default
  intensity `c / ℓ`.

**How the theorems are used.** An account which grows at the rate `c / x` until the default, and is
worthless afterwards, is `1`, plus the gain of an explicit position in the swap, less the surplus
`exp (c τ / x) (1 - ξ / x)` at the default. This is an optional decomposition: the surplus comes at
a time which need not be foreseeable. For `x = L` the surplus is not negative, so the account is a
supermartingale under every pricing law (`supermartingale_account`), and for `x = ℓ` the same holds
for the account sold short. This gives the bounds. The strategy and the withdrawals of the seller
come from the optional decomposition of the price process, and the hedge for a known loss from the
theorem that a claim with one price can be replicated.

**Limits.** It is assumed that the market has no free lunch with vanishing risk. That there are
markets of this kind with an uncertain loss is not proved here, and neither is that the bounds are
sharp. The case of interest is `c > 0`. For `c < 0` and `T > 0` the swap has no pricing law, and for
`c = 0` there is one only if almost surely no default comes up to `T`. The premium is constant and
the swap can be traded at any time without costs. The company
defaults at some finite time, which may be long after `T`. The strategy of the seller is not
computed. For the known loss the hedge exists, and it is not computed either.

## Main results

* `supermartingale_account`: the account is a supermartingale, or its negative is.
* `survivalProbability_mem_Icc`: bounds for the probability of survival.
* `exists_sellerPrice_cover`: the price, the hedge and the withdrawals of a seller of cover.
* `exists_hedge_of_known_loss`: with a known loss every payment on the default is hedged.

## References

* [D. O. Kramkov, *Optional decomposition of supermartingales and hedging contingent claims in
  incomplete security markets*][Kramkov1996]
* [H. Föllmer and Yu. M. Kabanov, *Optional decomposition and Lagrange
  multipliers*][FollmerKabanov1998]
* [D. Lando, *Credit Risk Modeling: Theory and Applications*][Lando2004], for default intensities
  and the premium of a credit default swap

## Tags

credit default swap, default intensity, loss given default, superhedging, optional decomposition,
incomplete market, completeness, JEL G12, JEL G13, MSC 60G44, MSC 91G20, MSC 91G40
-/

@[expose] public section

namespace MathFinLib.Examples.DefaultSwap

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {τ : Ω → ℝ≥0} {ξ : Ω → ℝ} {c x ℓ L σ : ℝ} {t T : ℝ≥0}

/-- A default at the time `τ > 0` with the loss `ξ`: the market sees the default when it happens,
and knows the loss from then on. -/
structure IsDefault (𝓕 : Filtration ℝ≥0 mΩ) (τ : Ω → ℝ≥0) (ξ : Ω → ℝ) : Prop where
  pos : ∀ ω, 0 < τ ω
  isStoppingTime : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0)
  loss : ∀ t, StronglyMeasurable[𝓕 t] fun ω ↦ if τ ω ≤ t then ξ ω else 0

/-- The gain up to `t` of a buyer of protection: the loss `ξ` at the default, less the premium,
which is paid at the rate `c` until the default. -/
noncomputable def swapGain (τ : Ω → ℝ≥0) (ξ : Ω → ℝ) (c : ℝ) (_ : Unit) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (if τ ω ≤ t then ξ ω else 0) - c * (min t (τ ω) : ℝ≥0)

/-- An account which grows at the rate `c / x` until the default and is worthless afterwards. -/
noncomputable def account (τ : Ω → ℝ≥0) (c x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if τ ω ≤ t then 0 else Real.exp (c * t / x)

/-- **Default cover**: a payment of `1` if there is a default up to `T`. -/
noncomputable def cover (τ : Ω → ℝ≥0) (T : ℝ≥0) (ω : Ω) : ℝ := if τ ω ≤ T then 1 else 0

/-- The value at `t` of default cover until `T` if the default had the intensity `c / x`. -/
noncomputable def coverValue (τ : Ω → ℝ≥0) (c x : ℝ) (T t : ℝ≥0) (ω : Ω) : ℝ :=
  if τ ω ≤ t then 1 else 1 - Real.exp (-(c * (T - t) / x))

private lemma loss_bounds [IsProbabilityMeasure P] (hℓ : 0 < ℓ) (hξ : ∀ ω, ξ ω ∈ Icc ℓ L) :
    0 < L ∧ (∀ ω, 0 ≤ (-1 : ℝ) * (1 - ξ ω / ℓ)) ∧ ∀ ω, 0 ≤ (1 : ℝ) * (1 - ξ ω / L) := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hL : 0 < L := hℓ.trans_le ((hξ ω₀).1.trans (hξ ω₀).2)
  refine ⟨hL, fun ω ↦ ?_, fun ω ↦ ?_⟩
  · linarith [(one_le_div hℓ).2 (hξ ω).1]
  · linarith [(div_le_one hL).2 (hξ ω).2]

section

variable (h : IsDefault 𝓕 τ ξ)

include h

private lemma IsDefault.measurableSet_le (t : ℝ≥0) : MeasurableSet[𝓕 t] {ω | τ ω ≤ t} := by
  simpa only [WithTop.coe_le_coe] using h.isStoppingTime t

private lemma stronglyAdapted_account : StronglyAdapted 𝓕 (account τ c x) := fun t ↦
  StronglyMeasurable.ite (h.measurableSet_le t) stronglyMeasurable_const stronglyMeasurable_const

/-- The surplus at the default, paid out at once. -/
private lemma isCadlagIncreasing_surplus (hσ : ∀ ω, 0 ≤ σ * (1 - ξ ω / x)) :
    IsCadlagIncreasing 𝓕 fun t ω ↦
      if τ ω ≤ t then Real.exp (c * τ ω / x) * (σ * (1 - ξ ω / x)) else 0 := by
  have hp (ω : Ω) := isCadlagIncreasing_single_jump 𝓕 (h.pos ω)
    (mul_nonneg (Real.exp_pos (c * τ ω / x)).le (hσ ω))
  refine ⟨fun t ↦ ?_, fun ω ↦ (hp ω).rightContinuous ω, fun ω ↦ (hp ω).zero ω,
    fun ω ↦ (hp ω).mono ω⟩
  have h1 : Measurable[𝓕 t] fun ω ↦ min t (τ ω) := by
    let : MeasurableSpace Ω := 𝓕 t
    refine measurable_of_Iic fun a ↦ ?_
    rcases le_or_gt t a with hta | hta
    · rw [show (fun ω ↦ min t (τ ω)) ⁻¹' Iic a = univ from
        eq_univ_of_forall fun ω ↦ (min_le_left _ _).trans hta]
      exact MeasurableSet.univ
    · rw [show (fun ω ↦ min t (τ ω)) ⁻¹' Iic a = {ω | τ ω ≤ a} by
        ext ω
        simp [hta.not_ge]]
      exact 𝓕.mono hta.le _ (h.measurableSet_le a)
  have h2 : StronglyMeasurable[𝓕 t] fun ω ↦ Real.exp (c * (min t (τ ω) : ℝ≥0) / x) *
      (σ * (1 - (if τ ω ≤ t then ξ ω else 0) / x)) :=
    (((h1.coe_nnreal_real.const_mul c).div_const x).exp.stronglyMeasurable).mul
      ((stronglyMeasurable_const.sub ((h.loss t).mul stronglyMeasurable_const)).const_mul σ)
  have h3 : StronglyMeasurable[𝓕 t] fun ω ↦ if τ ω ≤ t then
      Real.exp (c * (min t (τ ω) : ℝ≥0) / x) * (σ * (1 - (if τ ω ≤ t then ξ ω else 0) / x))
        else 0 :=
    StronglyMeasurable.ite (h.measurableSet_le t) h2 stronglyMeasurable_const
  convert h3 using 2 with ω
  split_ifs with hω
  · rw [min_eq_right hω]
  · rfl

/-- The gains of `exp (c s / x)` units of protection at each time `s`. -/
private lemma exists_isVectorIntegral_swapGain [IsFiniteMeasure P] [𝓕.IsComplete P] (hx : 0 < x) :
    ∃ H Z, IsVectorIntegral 𝓕 P (swapGain τ ξ c) H Z ∧ ∀ᵐ ω ∂P, ∀ t,
      Z t ω = (if τ ω ≤ t then Real.exp (c * τ ω / x) * ξ ω else 0) -
        x * (Real.exp (c * (min t (τ ω) : ℝ≥0) / x) - 1) := by
  let X : ℝ≥0 → Ω → ℝ := fun s _ ↦ Real.exp (c * s / x)
  have hXc (ω : Ω) : Continuous (X · ω) := by fun_prop
  have hXa : StronglyAdapted 𝓕 X := fun _ ↦ stronglyMeasurable_const
  have hXl (s : ℝ≥0) (ω : Ω) : leftProcess X (s, ω) = Real.exp (c * s / x) :=
    (hXc ω).continuousWithinAt.leftLim_eq
  have hK := stronglyMeasurable_leftProcess hXa fun ω ↦ (hXc ω).isCadlag
  have hKb : IsLocallyBounded 𝓕 P (leftProcess X) :=
    isLocallyBounded_leftProcess hXa fun ω ↦ (hXc ω).isCadlag
  let J : ℝ≥0 → Ω → ℝ := fun t ω ↦ if τ ω ≤ t then ξ ω else 0
  have hJ : IsCadlagFiniteVariation 𝓕 J :=
    isCadlagFiniteVariation_of_single_jump h.loss h.pos fun _ _ ↦ rfl
  have hJi : IsIntegrator 𝓕 P J := hJ.isIntegrator
  have hY := (isVectorIntegral_stochInt hJi hK hKb).add_integrator
    ((isVectorIntegral_stochInt isIntegrator_time hK hKb).const_smul_integrator (-c))
  have hS : swapGain τ ξ c = fun i ↦ stoppedProcess
      (((fun _ : Unit ↦ J) + (-c) • fun (_ : Unit) (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) i)
      fun ω ↦ (τ ω : WithTop ℝ≥0) := by
    funext i t ω
    rw [stoppedProcess_coe]
    simp only [swapGain, Pi.add_apply, Pi.smul_apply, smul_eq_mul, J, le_min_iff, le_refl, and_true]
    ring
  refine ⟨_, _, hS ▸ (isVectorIntegral_stoppedProcess_iff hY.integrator hY.predictable
    h.isStoppingTime).2 (hY.stoppedProcess h.isStoppingTime), ?_⟩
  filter_upwards [hJi.isIntegralOperator_stochInt.ae_eq_stieltjes hJ hK hKb,
    stochInt_time_leftProcess_ae_eq (P := P) hXa fun ω ↦ (hXc ω).isCadlag] with ω h1 h2 t
  have h3 (T : ℝ≥0) : ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |leftProcess X (s, ω)| ≤ C :=
    ⟨Real.exp (|c| * T / x), fun s hs ↦ by
      rw [hXl, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      gcongr
      · exact le_abs_self c
      · exact hs.2⟩
  have h4 (r : ℝ≥0) : c * ∫ s in Ioc 0 r, X s ω ∂ItoIntegralL2.timeMeasure =
      x * (Real.exp (c * r / x) - 1) := by
    rw [ItoIntegralL2.setIntegral_timeMeasure_Ioc_eq_intervalIntegral zero_le
        fun s ↦ Real.exp (c * s / x),
      ← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ x * Real.exp (c * s / x))
      (fun s _ ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · simp
      ring
    · exact ((((hasDerivAt_id' s).const_mul c).div_const x).exp.const_mul x).congr_deriv
        (by field_simp)
  rw [stoppedProcess_coe]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h1, h2, hJ.integral_of_single_jump (h.pos ω) (fun _ ↦ rfl) hK h3, hXl, neg_mul, h4,
    ← sub_eq_add_neg]
  simp only [le_min_iff, le_refl, and_true]

variable [IsProbabilityMeasure P] [𝓕.IsComplete P]

private lemma isIntegrator_swapGain (i : Unit) : IsIntegrator 𝓕 P (swapGain τ ξ c i) :=
  have ⟨_, _, hZ, _⟩ := exists_isVectorIntegral_swapGain (P := P) (c := c) h one_pos
  hZ.integrator i

/-- **The account as a trading position.** Let `σ (1 - ξ / x)` be nonnegative. Then `σ` units of the
account which grows at the rate `c / x` until the default are a supermartingale up to `T` under
every pricing law of the swap, for a default in the sense of `IsDefault`, a probability `P` and a
filtration complete for it. -/
theorem supermartingale_account (hx : 0 < x) (hσ : ∀ ω, 0 ≤ σ * (1 - ξ ω / x))
    (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P (swapGain τ ξ c) T)) :
    Supermartingale (fun t ω ↦ σ * account τ c x (min t T) ω) 𝓕 Q := by
  have := hQ.1.isProb
  obtain ⟨H, Z, hZ, hZe⟩ := exists_isVectorIntegral_swapGain (P := P) (c := c) h hx
  obtain ⟨G, hG⟩ := hZ.exists_smul (-(σ / x))
  have h0 : (fun ω ↦ σ * account τ c x 0 ω) = fun _ ↦ σ := funext fun ω ↦ by
    simp [account, (h.pos ω).ne']
  refine supermartingale_of_optionalDecomposition (V := fun t ω ↦ σ * account τ c x t ω) hQ
    (fun t ↦ (stronglyAdapted_account h t).const_mul σ) (b := -(|σ| * Real.exp (|c| * T / x)))
    (.of_forall fun ω t ht ↦ ?_) (h0 ▸ integrable_const σ) hG
    (isCadlagIncreasing_surplus (c := c) h hσ) ?_
  · refine (abs_le.1 ?_).1
    rw [abs_mul]
    gcongr
    rw [account]
    split_ifs
    · simpa using (Real.exp_pos _).le
    · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      gcongr
      exact le_abs_self c
  · filter_upwards [hZe] with ω h1 t _
    rw [congrFun h0 ω]
    simp only [Pi.smul_apply, smul_eq_mul, h1, account]
    split_ifs with hω
    · rw [min_eq_right hω]
      field_simp
      ring
    · rw [min_eq_left (not_le.1 hω).le]
      field_simp
      ring

/-- **Bounds for the probability of survival.** If the loss is between `ℓ > 0` and `L`, the
probability that there is no default up to `t ≤ T` is between `exp (-c t / ℓ)` and `exp (-c t / L)`
under every pricing law of the swap, for a default in the sense of `IsDefault`, a probability `P`
and a filtration complete for it. -/
theorem survivalProbability_mem_Icc (hℓ : 0 < ℓ) (hξ : ∀ ω, ξ ω ∈ Icc ℓ L)
    (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P (swapGain τ ξ c) T)) (ht : t ≤ T) :
    Q.real {ω | t < τ ω} ∈ Icc (Real.exp (-(c * t / ℓ))) (Real.exp (-(c * t / L))) := by
  have := hQ.1.isProb
  have key {x σ : ℝ} (hx : 0 < x) (hσ : ∀ ω, 0 ≤ σ * (1 - ξ ω / x)) :
      σ * (Real.exp (c * t / x) * Q.real {ω | t < τ ω}) ≤ σ := by
    have h1 := (supermartingale_account h hx hσ hQ).setIntegral_le (zero_le (a := t))
      MeasurableSet.univ
    have e1 : (fun ω ↦ account τ c x t ω) = {ω | t < τ ω}.indicator
        fun _ ↦ Real.exp (c * t / x) := by
      funext ω
      by_cases hω : τ ω ≤ t <;> simp [account, indicator, hω]
    have hm : MeasurableSet {ω | t < τ ω} := by
      simpa only [compl_ofPred, not_le] using (𝓕.le t _ (h.measurableSet_le t)).compl
    simp only [setIntegral_univ, min_eq_left ht, min_eq_left (zero_le (a := T)),
      integral_const_mul, e1, integral_indicator_const _ hm, smul_eq_mul] at h1
    simpa [account, (h.pos _).ne', mul_comm] using h1
  obtain ⟨hL, hσℓ, hσL⟩ := loss_bounds (P := P) hℓ hξ
  have h1 := key hℓ hσℓ
  have h2 := key hL hσL
  rw [Real.exp_neg, Real.exp_neg]
  constructor
  · rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith
  · rw [← one_div, le_div_iff₀ (Real.exp_pos _)]
    linarith

private lemma integrable_cover [IsFiniteMeasure Q] : Integrable (cover τ T) Q := by
  refine .of_bound (StronglyMeasurable.ite (𝓕.le T _ (h.measurableSet_le T))
    stronglyMeasurable_const stronglyMeasurable_const).aestronglyMeasurable 1
      (.of_forall fun ω ↦ ?_)
  rw [cover]
  split_ifs <;> simp

private lemma mul_le_condExp_cover (hx : 0 < x) (hσ : ∀ ω, 0 ≤ σ * (1 - ξ ω / x))
    (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P (swapGain τ ξ c) T)) (ht : t ≤ T) :
    ∀ᵐ ω ∂P, σ * coverValue τ c x T t ω ≤ σ * (Q[cover τ T | 𝓕 t]) ω := by
  have := hQ.1.isProb
  have h1 := (supermartingale_account h hx hσ hQ).condExp_ae_le ht
  have e : (fun ω ↦ σ * account τ c x (min T T) ω) =
      (σ * Real.exp (c * T / x)) • ((fun _ ↦ (1 : ℝ)) - cover τ T) := by
    funext ω
    by_cases hω : τ ω ≤ T <;> simp [account, cover, hω]
  rw [e] at h1
  refine hQ.1.ac'.ae_le ?_
  filter_upwards [h1, condExp_smul (μ := Q) (σ * Real.exp (c * T / x))
    ((fun _ ↦ (1 : ℝ)) - cover τ T) (𝓕 t),
    condExp_sub (integrable_const (μ := Q) (1 : ℝ)) (integrable_cover h) (𝓕 t)] with ω h2 h3 h4
  rw [h3, Pi.smul_apply, h4, Pi.sub_apply, condExp_const (𝓕.le t), min_eq_left ht, smul_eq_mul]
    at h2
  have h5 : coverValue τ c x T t ω = 1 - Real.exp (-(c * T / x)) * account τ c x t ω := by
    rw [coverValue, account]
    split_ifs
    · simp
    · rw [← Real.exp_add]
      congr 2
      ring
  beta_reduce at h2
  have h6 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(c * T / x))).le
  have h7 : Real.exp (-(c * T / x)) * Real.exp (c * T / x) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h5]
  linear_combination h6 - σ * (1 - (Q[cover τ T | 𝓕 t]) ω) * h7

omit [IsProbabilityMeasure P] [𝓕.IsComplete P] in
private lemma isRightContinuous_coverValue (ω : Ω) :
    IsRightContinuous (coverValue τ c x T · ω) := by
  intro t
  have h1 := (isCadlagIncreasing_single_jump 𝓕 (h.pos ω) zero_le_one).rightContinuous ω t
  have h2 : Continuous fun t : ℝ≥0 ↦ Real.exp (-(c * (T - t) / x)) := by fun_prop
  refine (continuousWithinAt_const (b := (1 : ℝ)).sub (h2.continuousWithinAt.mul
    (continuousWithinAt_const (b := (1 : ℝ)).sub h1))).congr (fun s _ ↦ ?_) ?_
  · by_cases hs : τ ω ≤ s <;> simp [coverValue, hs]
  · by_cases ht : τ ω ≤ t <;> simp [coverValue, ht]

/-- **The seller of default cover.** Let the default be one in the sense of `IsDefault`, for a
probability `P` and a filtration which is complete for it and right-continuous. Let the loss be
between `ℓ > 0` and `L`, and let the swap have no free lunch with vanishing risk on `[0, T]`. The
payment of `1` at a default up to `T` has a seller's price process `V` for the pricing laws of the
swap. Almost surely, at all times `t ≤ T` together, `V t` is `1` from the default on, and before it
`V t` is between `1 - exp (-c (T - t) / L)` and `1 - exp (-c (T - t) / ℓ)`. With the gain `Y` of one
strategy in the swap and an increasing process `C` of withdrawals, `V = V 0 + Y - C` on `[0, T]`,
and at `T` this is the payment. -/
theorem exists_sellerPrice_cover [𝓕.IsRightContinuous] (hℓ : 0 < ℓ) (hξ : ∀ ω, ξ ω ∈ Icc ℓ L)
    (hF : Payoff.NoFreeLunchVanishingRisk P (admissibleGains 𝓕 P (swapGain τ ξ c) T)) :
    ∃ (V : ℝ≥0 → Ω → ℝ) (H : Unit → ℝ≥0 × Ω → ℝ) (Y C : ℝ≥0 → Ω → ℝ),
      IsSellerPriceProcess 𝓕 P (Payoff.separatingLaws P (admissibleGains 𝓕 P (swapGain τ ξ c) T))
        T (cover τ T) V ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, V t ω ∈ Icc (coverValue τ c L T t ω) (coverValue τ c ℓ T t ω)) ∧
      IsVectorIntegral 𝓕 P (swapGain τ ξ c) H Y ∧ IsCadlagIncreasing 𝓕 C ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, V t ω = V 0 ω + Y t ω - C t ω) ∧
      ∀ᵐ ω ∂P, cover τ T ω = V 0 ω + Y T ω - C T ω := by
  have hS := isIntegrator_swapGain (P := P) (c := c) h
  have hne := (separatingLaws_nonempty_iff_noFreeLunchVanishingRisk hS).2 hF
  have hB : StronglyMeasurable[𝓕 T] (cover τ T) := StronglyMeasurable.ite (h.measurableSet_le T)
    stronglyMeasurable_const stronglyMeasurable_const
  have hB0 (ω : Ω) : 0 ≤ cover τ T ω := by
    rw [cover]
    split_ifs <;> simp
  have hB1 (ω : Ω) : cover τ T ω ≤ 1 := by
    rw [cover]
    split_ifs <;> simp
  have hBa (Q) (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P (swapGain τ ξ c) T)) :
      Integrable (cover τ T) Q ∧ ∫ ω, cover τ T ω ∂Q ≤ 1 := by
    have := hQ.1.isProb
    refine ⟨integrable_cover h, (integral_mono (integrable_cover h) (integrable_const 1) hB1).trans
      ?_⟩
    simp
  obtain ⟨V, hV⟩ := exists_isSellerPriceProcess hS hne hB (.of_forall hB0) hBa
  obtain ⟨H, Y, C, hY, hC, h1, h2⟩ :=
    hV.exists_optionalDecomposition hS hne hB (.of_forall hB0) hBa
  obtain ⟨hL, hσℓ, hσL⟩ := loss_bounds (P := P) hℓ hξ
  have hVr : ∀ᵐ ω ∂P, IsRightContinuousOn (V · ω) (Iic T) :=
    .of_forall fun ω ↦ (hV.cadlag ω).isRightContinuous.isRightContinuousOn
  have hcr (x : ℝ) : ∀ᵐ ω ∂P, IsRightContinuousOn (coverValue τ c x T · ω) (Iic T) :=
    .of_forall fun ω ↦ (isRightContinuous_coverValue h ω).isRightContinuousOn
  -- bounds at each time are bounds at all times, since the paths are right-continuous
  have h3 := ae_forall_mem_le_of_isRightContinuousOn hVr (hcr ℓ) fun t (ht : t ≤ T) ↦ by
    refine (hV.isEssSup t ht).least _ ?_ ?_
    · exact (StronglyMeasurable.ite (𝓕.le t _ (h.measurableSet_le t))
        stronglyMeasurable_const stronglyMeasurable_const).measurable.aemeasurable
    · rintro _ ⟨Q, hQ, rfl⟩
      filter_upwards [mul_le_condExp_cover h hℓ hσℓ hQ ht] with ω h4
      linarith
  obtain ⟨Q, hQ⟩ := hne
  have h4 := ae_forall_mem_le_of_isRightContinuousOn (hcr L) hVr fun t (ht : t ≤ T) ↦ by
    filter_upwards [(hV.isEssSup t ht).le _ ⟨Q, hQ, rfl⟩, mul_le_condExp_cover h hL hσL hQ ht]
      with ω h5 h6
    linarith
  refine ⟨V, H, Y, C, hV, ?_, hY, hC, h1, h2⟩
  filter_upwards [h3, h4] with ω h5 h6 t ht using ⟨h6 t ht, h5 t ht⟩

omit [IsProbabilityMeasure P] [𝓕.IsComplete P] in
private lemma measurable_defaultTime : Measurable τ := by
  refine measurable_of_Iic fun a ↦ ?_
  exact 𝓕.le a _ (h.measurableSet_le a)

/-- If the loss is known, the pricing laws of the swap agree on the date of a default up to `T`. -/
private lemma map_defaultDate_eq (hc : 0 < c) (hℓ : 0 < ℓ) (hξ : ∀ ω, ξ ω = ℓ)
    (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P (swapGain τ ξ c) T)) :
    Q.map (fun ω ↦ if (τ ω : ℝ) ≤ T then (τ ω : ℝ) else (T : ℝ) + 1) =
      (expMeasure (c / ℓ)).map fun s : ℝ ↦ if s ≤ T then s else (T : ℝ) + 1 := by
  have := hQ.1.isProb
  have hr : 0 < c / ℓ := div_pos hc hℓ
  have := isProbabilityMeasure_expMeasure hr
  have hτ := (measurable_defaultTime h).coe_nnreal_real
  have hD : Measurable fun s : ℝ ↦ if s ≤ T then s else (T : ℝ) + 1 :=
    Measurable.ite measurableSet_Iic measurable_id measurable_const
  have hu (u : ℝ) (huT : u ≤ T) :
      Q.real {ω | (τ ω : ℝ) ≤ u} = (expMeasure (c / ℓ)).real (Iic u) := by
    rw [← cdf_eq_real, cdf_expMeasure_eq hr]
    split_ifs with hu0
    · lift u to ℝ≥0 using hu0
      have h1 := survivalProbability_mem_Icc h hℓ (L := ℓ) (fun ω ↦ ⟨(hξ ω).ge, (hξ ω).le⟩) hQ
        (NNReal.coe_le_coe.1 huT)
      have h2 := probReal_compl_eq_one_sub (μ := Q) (𝓕.le u _ (h.measurableSet_le u))
      rw [show {ω | τ ω ≤ u}ᶜ = {ω | u < τ ω} by ext ω; simp, h1.2.antisymm h1.1] at h2
      simp only [NNReal.coe_le_coe]
      rw [show c / ℓ * (u : ℝ) = c * u / ℓ by ring]
      linarith
    · rw [show {ω | (τ ω : ℝ) ≤ u} = ∅ from eq_empty_of_forall_notMem fun ω hω ↦
        hu0 ((τ ω).coe_nonneg.trans hω), measureReal_empty]
  have hDτ : Measurable fun ω ↦ if (τ ω : ℝ) ≤ T then (τ ω : ℝ) else (T : ℝ) + 1 := hD.comp hτ
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  rw [Measure.map_apply hDτ measurableSet_Iic, Measure.map_apply hD measurableSet_Iic]
  rcases le_or_gt ((T : ℝ) + 1) a with ha | ha
  · have h1 (s : ℝ) : (if s ≤ T then s else (T : ℝ) + 1) ≤ a := by split_ifs <;> linarith
    simp only [preimage, mem_Iic, h1, ofPred_true, measure_univ]
  · have h1 (s : ℝ) : (if s ≤ T then s else (T : ℝ) + 1) ≤ a ↔ s ≤ min a T := by
      split_ifs with hs
      · simp [hs]
      · simp [hs, ha]
    simp only [preimage, mem_Iic, h1]
    rw [← ofReal_measureReal (μ := Q), hu _ (min_le_right a T), ofReal_measureReal]
    rfl

/-- **With a known loss every payment on the default is hedged by the swap.** Let the default be one
in the sense of `IsDefault`, for a probability `P` and a filtration complete for it. Let the loss be
the constant `ℓ > 0` and the premium `c > 0`, and let the swap have no free lunch with vanishing
risk on `[0, T]`. The payment of `g τ` for a default up to `T` and of `b` otherwise, for a bounded
measurable `g`, is a constant plus the gain at `T` of a strategy in the swap whose gains are bounded
uniformly in time. The constant is the mean of the payment if `τ` is exponential with the rate
`c / ℓ`. -/
theorem exists_hedge_of_known_loss (hc : 0 < c) (hℓ : 0 < ℓ) (hξ : ∀ ω, ξ ω = ℓ)
    (hF : Payoff.NoFreeLunchVanishingRisk P (admissibleGains 𝓕 P (swapGain τ ξ c) T))
    {g : ℝ≥0 → ℝ} (hg : Measurable g) {K : ℝ} (hK : ∀ s, |g s| ≤ K) (b : ℝ) :
    ∃ (H : Unit → ℝ≥0 × Ω → ℝ) (Y : ℝ≥0 → Ω → ℝ), IsVectorIntegral 𝓕 P (swapGain τ ξ c) H Y ∧
      (∃ k, ∀ᵐ ω ∂P, ∀ t, |Y t ω| ≤ k) ∧
      ∀ᵐ ω ∂P, (if τ ω ≤ T then g (τ ω) else b) =
        ∫ s, (if s ≤ T then g s.toNNReal else b) ∂expMeasure (c / ℓ) + Y T ω := by
  have hS := isIntegrator_swapGain (P := P) (c := c) h
  have hne := (separatingLaws_nonempty_iff_noFreeLunchVanishingRisk hS).2 hF
  have hτ := measurable_defaultTime h
  have hm : Measurable fun ω ↦ if τ ω ≤ T then g (τ ω) else b :=
    Measurable.ite (hτ measurableSet_Iic) (hg.comp hτ) measurable_const
  refine (forall_integral_eq_iff_exists_isVectorIntegral hS hne (memLp_top_of_bound
    hm.aestronglyMeasurable (max K |b|) (.of_forall fun ω ↦ ?_))).1 fun Q hQ ↦ ?_
  · split_ifs
    · exact (hK _).trans (le_max_left _ _)
    · exact le_max_right _ _
  have hD : Measurable fun s : ℝ ↦ if s ≤ T then s else (T : ℝ) + 1 :=
    Measurable.ite measurableSet_Iic measurable_id measurable_const
  have hG : Measurable fun s : ℝ ↦ if s ≤ T then g s.toNNReal else b :=
    Measurable.ite measurableSet_Iic (hg.comp measurable_real_toNNReal) measurable_const
  have e (s : ℝ) : (if (if s ≤ T then s else (T : ℝ) + 1) ≤ T then
      g (if s ≤ T then s else (T : ℝ) + 1).toNNReal else b) =
        if s ≤ T then g s.toNNReal else b := by
    by_cases hs : s ≤ T <;> simp [hs]
  have h1 := congrArg (fun μ : Measure ℝ ↦ ∫ s : ℝ, (if s ≤ T then g s.toNNReal else b) ∂μ)
    (map_defaultDate_eq h hc hℓ hξ hQ)
  have hDτ : Measurable fun ω ↦ if (τ ω : ℝ) ≤ T then (τ ω : ℝ) else (T : ℝ) + 1 :=
    hD.comp hτ.coe_nnreal_real
  rw [integral_map hDτ.aemeasurable hG.aestronglyMeasurable,
    integral_map hD.aemeasurable hG.aestronglyMeasurable] at h1
  simp only [e] at h1
  simpa only [NNReal.coe_le_coe, Real.toNNReal_coe] using h1

end

end MathFinLib.Examples.DefaultSwap
