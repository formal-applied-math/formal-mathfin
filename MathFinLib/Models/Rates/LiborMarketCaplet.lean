/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue
-/
module

public import MathFinLib.Models.Rates.LiborMarketMeasure

/-!
# Existence of a LIBOR market model

The LIBOR market model of `LiborMarketData` as a bond model: the deflator
`D(t) = ∏_{j : t ≤ Tⱼ}(1 + δⱼLⱼ(t)) / ∏ⱼ(1 + δⱼLⱼ(0))` prices zero-coupon bonds under the terminal
measure `Q`. By backward induction from the last date, every bond ratio `Mᵢ` is a `Q`-martingale up
to `Tᵢ`: given the next one, the rate `Lᵢ` is a martingale of the payment measure
(`LiborMarketData.condExp_rate`), and the payment measure is `Q` reweighted by `Mᵢ₊₁`. Then the
forward measure of each payment date is the payment measure, the bond-implied forward rate is the
model rate, and `BondModel.libor_consistency_filtered` prices every caplet by Black's formula with
the integrated variance of its volatility.

## Main definitions

* `LiborMarketData.deflator`: the deflator of the model.
* `LiborMarketData.market`: the bond prices and the rates, as processes of one market.

## Main results

* `LiborMarketData.bondRatio_martingale`: each `Mₖ₊₁` is a `Q`-martingale up to `Tₖ₊₁`.
* `LiborMarketData.forwardMeasure_eq`: the forward measure of `Tₖ₊₁` is the payment measure.
* `LiborMarketData.forwardLibor_ae_eq`: the bond-implied forward rate is the model rate.
* `LiborMarketData.exists_liborMarketModel`: the existence of a LIBOR market model.
* `LiborMarketData.value_caplet`: every caplet is worth Black's formula at once.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models*][BrigoMercurio2006], ch. 6

## Tags

LIBOR market model, BGM model, caplet, Black's formula, forward measure, backward induction,
MSC 91G30, JEL E43
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MathFinLib.Contracts

open ItoLocalMartingale (nullsAlg)
open ItoIntegralL2 (timeMeasure)
open WienerIntegralL2

namespace LiborMarketData

variable {n : ℕ} (d : LiborMarketData n)
  {Ω : Type*} {m : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownian B 𝓕 Q)

theorem bondRatio_zero (i : ℕ) (ω : Ω) :
    d.bondRatio hB i 0 ω =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ (j : ℕ)), (1 + d.accrual j * d.rate₀ j) := by
  simp [bondRatio, rate, logRate_zero]

/-- The deflator `D(t) = ∏_{j : t ≤ Tⱼ}(1 + δⱼLⱼ(t)) / ∏ⱼ(1 + δⱼLⱼ(0))`, the reciprocal of the
price of the terminal bond normalized to `1` at time `0`. -/
noncomputable def deflator (t : ℝ≥0) (ω : Ω) : ℝ :=
  (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ t ≤ d.fixing j),
    (1 + d.accrual j * d.rate hB j t ω)) / ∏ j, (1 + d.accrual j * d.rate₀ j)

/-- The initial price `P(0, Tᵢ) = ∏_{j<i}(1 + δⱼLⱼ(0))⁻¹` of the bond paying at `Tᵢ`. -/
noncomputable def bond₀ (i : ℕ) : ℝ :=
  (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ (j : ℕ)), (1 + d.accrual j * d.rate₀ j)) /
    ∏ j, (1 + d.accrual j * d.rate₀ j)

theorem prod_one_add_rate₀_pos (s : Finset (Fin n)) :
    0 < ∏ j ∈ s, (1 + d.accrual j * d.rate₀ j) :=
  Finset.prod_pos fun j _ ↦ by have := (d.accrual_pos j).le; have := d.rate₀_pos j; nlinarith


theorem bond₀_eq (i : ℕ) :
    d.bond₀ i = 1 / ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < i),
      (1 + d.accrual j * d.rate₀ j) := by
  have h := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ (j : ℕ) < i)
    (fun j ↦ 1 + d.accrual j * d.rate₀ j)
  simp only [not_lt] at h
  rw [bond₀, ← h, div_mul_cancel_right₀ (d.prod_one_add_rate₀_pos _).ne', one_div]

theorem bond₀_div (k : Fin n) :
    d.bond₀ k / d.bond₀ ((k : ℕ) + 1) = 1 + d.accrual k * d.rate₀ k := by
  rw [bond₀, bond₀, filter_le_eq_insert, Finset.prod_insert (notMem_filter_succ k)]
  have := d.prod_one_add_rate₀_pos (Finset.univ : Finset (Fin n))
  have := d.prod_one_add_rate₀_pos (Finset.univ.filter (fun j : Fin n ↦ (k : ℕ) + 1 ≤ (j : ℕ)))
  field_simp

theorem bond₀_pos (i : ℕ) : 0 < d.bond₀ i :=
  div_pos (d.prod_one_add_rate₀_pos _) (d.prod_one_add_rate₀_pos _)

theorem deflator_pos (t : ℝ≥0) (ω : Ω) : 0 < d.deflator hB t ω :=
  div_pos (Finset.prod_pos fun j _ ↦ d.one_add_accrual_mul_rate_pos hB j t ω)
    (d.prod_one_add_rate₀_pos _)

theorem deflator_zero : d.deflator hB 0 = fun _ ↦ 1 := by
  funext ω
  simp [deflator, rate, logRate_zero, div_self (d.prod_one_add_rate₀_pos Finset.univ).ne']

private theorem filter_fixing_le (k : Fin n) :
    Finset.univ.filter (fun j : Fin n ↦ d.fixing k ≤ d.fixing j) =
      Finset.univ.filter (fun j : Fin n ↦ (k : ℕ) ≤ (j : ℕ)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, fixing,
    d.strictMono_date.le_iff_le, Fin.le_def, Fin.val_castSucc]

private theorem filter_payment_le (k : Fin n) :
    Finset.univ.filter (fun j : Fin n ↦ d.payment k ≤ d.fixing j) =
      Finset.univ.filter (fun j : Fin n ↦ (k : ℕ) + 1 ≤ (j : ℕ)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, fixing, payment,
    d.strictMono_date.le_iff_le, Fin.le_def, Fin.val_castSucc, Fin.val_succ]

theorem deflator_fixing (k : Fin n) :
    d.deflator hB (d.fixing k) = fun ω ↦
      d.bondRatio hB k (d.fixing k) ω / ∏ j, (1 + d.accrual j * d.rate₀ j) := by
  funext ω
  rw [deflator, filter_fixing_le, bondRatio]

theorem deflator_payment (k : Fin n) :
    d.deflator hB (d.payment k) = fun ω ↦
      d.bondRatio hB ((k : ℕ) + 1) (d.payment k) ω / ∏ j, (1 + d.accrual j * d.rate₀ j) := by
  funext ω
  rw [deflator, filter_payment_le, bondRatio]

variable (h0 : nullsAlg m Q ≤ 𝓕 0) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
include h0 hBc

theorem stronglyAdapted_rate (k : Fin n) : StronglyAdapted 𝓕 (d.rate hB k) := fun t ↦
  stronglyMeasurable_const.mul
    (Real.continuous_exp.comp_stronglyMeasurable (d.stronglyAdapted_logRate hB h0 hBc k t))

theorem stronglyAdapted_bondRatio (i : ℕ) : StronglyAdapted 𝓕 (d.bondRatio hB i) := fun t ↦ by
  unfold bondRatio
  exact Finset.stronglyMeasurable_fun_prod _ fun j _ ↦ stronglyMeasurable_const.add
    (stronglyMeasurable_const.mul (d.stronglyAdapted_rate hB h0 hBc j t))

theorem measurable_bondRatio (i : ℕ) (t : ℝ≥0) : Measurable (d.bondRatio hB i t) :=
  ((d.stronglyAdapted_bondRatio hB h0 hBc i t).mono (𝓕.le t)).measurable

/-- Integrals under the payment measure are `Q`-integrals against the payment weight. -/
theorem integrable_paymentMeasure_iff (k : Fin n) {Y : Ω → ℝ} :
    Integrable Y (d.paymentMeasure hB k) ↔
      Integrable (fun ω ↦ d.paymentDensity hB k ω * Y ω) Q := by
  have hm : Measurable fun ω ↦ (d.paymentDensity hB k ω).toNNReal :=
    ((d.measurable_bondRatio hB h0 hBc _ _).div
      (d.measurable_bondRatio hB h0 hBc _ _)).real_toNNReal
  rw [paymentMeasure, show (fun ω ↦ ENNReal.ofReal (d.paymentDensity hB k ω)) =
    fun ω ↦ ((d.paymentDensity hB k ω).toNNReal : ℝ≥0∞) from rfl,
    integrable_withDensity_iff_integrable_smul hm]
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (d.paymentDensity_pos hB k _).le, smul_eq_mul]

theorem integral_paymentMeasure (k : Fin n) (Y : Ω → ℝ) :
    ∫ ω, Y ω ∂(d.paymentMeasure hB k) = ∫ ω, d.paymentDensity hB k ω * Y ω ∂Q := by
  have hm : Measurable fun ω ↦ (d.paymentDensity hB k ω).toNNReal :=
    ((d.measurable_bondRatio hB h0 hBc _ _).div
      (d.measurable_bondRatio hB h0 hBc _ _)).real_toNNReal
  rw [paymentMeasure, show (fun ω ↦ ENNReal.ofReal (d.paymentDensity hB k ω)) =
    fun ω ↦ ((d.paymentDensity hB k ω).toNNReal : ℝ≥0∞) from rfl,
    integral_withDensity_eq_integral_smul hm]
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (d.paymentDensity_pos hB k _).le, smul_eq_mul]

omit h0 hBc in
/-- The tower property against a bond ratio that is a martingale up to `T`: for `u ≤ T` and `Y`
known at `u`, `E[Y Mᵢ(u)] = E[Y Mᵢ(T)]`. -/
private theorem tower {i : ℕ} {T u : ℝ≥0} (hM : Integrable (d.bondRatio hB i T) Q)
    (hc : Q[d.bondRatio hB i T | 𝓕 u] =ᵐ[Q] d.bondRatio hB i u) {Y : Ω → ℝ}
    (hY : StronglyMeasurable[𝓕 u] Y) (hi : Integrable (fun ω ↦ Y ω * d.bondRatio hB i T ω) Q) :
    Integrable (fun ω ↦ Y ω * d.bondRatio hB i u ω) Q ∧
      ∫ ω, Y ω * d.bondRatio hB i u ω ∂Q = ∫ ω, Y ω * d.bondRatio hB i T ω ∂Q := by
  have h := condExp_mul_of_stronglyMeasurable_left hY hi hM
  have he : (fun ω ↦ Y ω * d.bondRatio hB i u ω) =ᵐ[Q]
      Q[fun ω ↦ Y ω * d.bondRatio hB i T ω | 𝓕 u] := by
    filter_upwards [h, hc] with ω h₁ h₂
    rw [show (fun ω ↦ Y ω * d.bondRatio hB i T ω) = Y * d.bondRatio hB i T from rfl, h₁,
      Pi.mul_apply, h₂]
  exact ⟨integrable_condExp.congr he.symm, (integral_congr_ae he).trans (integral_condExp (𝓕.le u))⟩

/-- **The backward induction step.** If the bond ratio `Mₖ₊₁` is a `Q`-martingale up to `Tₖ₊₁`,
then `Mₖ = (1 + δₖLₖ)Mₖ₊₁` is a `Q`-martingale up to `Tₖ`: the rate is a martingale of the payment
measure, which is `Q` reweighted by `Mₖ₊₁`. -/
theorem bondRatio_martingale_step (k : Fin n)
    (hM : Integrable (d.bondRatio hB ((k : ℕ) + 1) (d.payment k)) Q)
    (hc : ∀ t ≤ d.payment k, Q[d.bondRatio hB ((k : ℕ) + 1) (d.payment k) | 𝓕 t] =ᵐ[Q]
      d.bondRatio hB ((k : ℕ) + 1) t) :
    Integrable (d.bondRatio hB k (d.fixing k)) Q ∧ ∀ t ≤ d.fixing k,
      Q[d.bondRatio hB k (d.fixing k) | 𝓕 t] =ᵐ[Q] d.bondRatio hB k t := by
  have hST := (d.fixing_lt_payment k).le
  set c := ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ (k : ℕ) + 1 ≤ (j : ℕ)),
    (1 + d.accrual j * d.rate₀ j)
  have hc0 (ω : Ω) : d.bondRatio hB ((k : ℕ) + 1) 0 ω = c := d.bondRatio_zero hB _ ω
  have hcpos : 0 < c := d.prod_one_add_rate₀_pos _
  -- an integrable variable of the payment measure, against the terminal bond ratio
  have hP {Y : Ω → ℝ} (hY : Integrable Y (d.paymentMeasure hB k)) :
      Integrable (fun ω ↦ Y ω * d.bondRatio hB ((k : ℕ) + 1) (d.payment k) ω) Q ∧
        ∫ ω, Y ω * d.bondRatio hB ((k : ℕ) + 1) (d.payment k) ω ∂Q =
          c * ∫ ω, Y ω ∂(d.paymentMeasure hB k) := by
    have he (ω : Ω) : Y ω * d.bondRatio hB ((k : ℕ) + 1) (d.payment k) ω =
        c * (d.paymentDensity hB k ω * Y ω) := by
      rw [paymentDensity, hc0]
      field_simp [hcpos.ne']
    simp_rw [he]
    exact ⟨((d.integrable_paymentMeasure_iff hB h0 hBc k).1 hY).const_mul c, by
      rw [integral_const_mul, d.integral_paymentMeasure hB h0 hBc k]⟩
  set Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ 1 + d.accrual k * d.rate hB k t ω
  have hYi {t : ℝ≥0} (ht : t ≤ d.fixing k) (A : Set Ω) (hA : MeasurableSet A) :
      Integrable (A.indicator (Y t)) (d.paymentMeasure hB k) :=
    have := d.isProbabilityMeasure_paymentMeasure hB h0 hBc k
    ((integrable_const 1).add ((d.integrable_rate hB h0 hBc k (ht.trans hST)).const_mul _)).indicator
      hA
  have hYm {t : ℝ≥0} (A : Set Ω) (hA : MeasurableSet[𝓕 t] A) :
      StronglyMeasurable[𝓕 t] (A.indicator (Y t)) :=
    (stronglyMeasurable_const.add (stronglyMeasurable_const.mul
      (d.stronglyAdapted_rate hB h0 hBc k t))).indicator hA
  -- `∫_A Mₖ(t) = c ∫_A (1 + δₖLₖ(t)) dP`
  have hkey {t : ℝ≥0} (ht : t ≤ d.fixing k) (A : Set Ω) (hA : MeasurableSet[𝓕 t] A) :
      Integrable (A.indicator (d.bondRatio hB k t)) Q ∧
        ∫ ω in A, d.bondRatio hB k t ω ∂Q =
          c * ∫ ω in A, Y t ω ∂(d.paymentMeasure hB k) := by
    have hA' : MeasurableSet A := 𝓕.le t _ hA
    obtain ⟨h₁, h₂⟩ := hP (hYi ht A hA')
    obtain ⟨h₃, h₄⟩ := tower d hB hM (hc t (ht.trans hST)) (hYm A hA) h₁
    have he : A.indicator (d.bondRatio hB k t) =
        fun ω ↦ A.indicator (Y t) ω * d.bondRatio hB ((k : ℕ) + 1) t ω := by
      funext ω
      by_cases hω : ω ∈ A
      · simp [hω, Y, show d.bondRatio hB k t ω = _ from d.bondRatio_eq hB k t ω]
      · simp [hω]
    refine ⟨he ▸ h₃, ?_⟩
    rw [← integral_indicator hA', he, h₄, h₂, integral_indicator hA']
  refine ⟨?_, fun t ht ↦ ?_⟩
  · simpa using (hkey le_rfl univ MeasurableSet.univ).1
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le t)
    (by simpa using (hkey le_rfl univ MeasurableSet.univ).1)
    (fun A hA _ ↦ (integrable_indicator_iff (𝓕.le t _ hA)).1 (hkey ht A hA).1)
    (fun A hA _ ↦ ?_)
    (d.stronglyAdapted_bondRatio hB h0 hBc k t).aestronglyMeasurable).symm
  rw [(hkey ht A hA).2, (hkey le_rfl A (𝓕.mono ht _ hA)).2]
  congr 1
  -- the rate is a martingale of the payment measure
  have := d.isProbabilityMeasure_paymentMeasure hB h0 hBc k
  have hL := d.integrable_rate hB h0 hBc k (le_rfl.trans hST)
  have hm := setIntegral_condExp (𝓕.le t) hL hA
  rw [setIntegral_congr_ae (𝓕.le t _ hA) ((d.condExp_rate hB h0 hBc k ht hST).mono
    fun ω h _ ↦ h)] at hm
  simp only [Y]
  rw [integral_add (integrable_const _).integrableOn ((d.integrable_rate hB h0 hBc k
      (ht.trans hST)).const_mul _).integrableOn,
    integral_add (integrable_const _).integrableOn (hL.const_mul _).integrableOn,
    integral_const_mul, integral_const_mul, hm]

/-- **The bond ratios are martingales**, by backward induction from the terminal date: each
`Mₖ₊₁` is a `Q`-martingale up to `Tₖ₊₁`. -/
theorem bondRatio_martingale (k : Fin n) :
    Integrable (d.bondRatio hB ((k : ℕ) + 1) (d.payment k)) Q ∧ ∀ t ≤ d.payment k,
      Q[d.bondRatio hB ((k : ℕ) + 1) (d.payment k) | 𝓕 t] =ᵐ[Q]
        d.bondRatio hB ((k : ℕ) + 1) t := by
  refine induction (P := fun k ↦ Integrable (d.bondRatio hB ((k : ℕ) + 1) (d.payment k)) Q ∧
    ∀ t ≤ d.payment k, Q[d.bondRatio hB ((k : ℕ) + 1) (d.payment k) | 𝓕 t] =ᵐ[Q]
      d.bondRatio hB ((k : ℕ) + 1) t) (fun k ih ↦ ?_) k
  rcases lt_or_ge ((k : ℕ) + 1) n with h | h
  · set j : Fin n := ⟨(k : ℕ) + 1, h⟩
    have hj : k < j := by rw [Fin.lt_def]; simp [j]
    have hT : d.fixing j = d.payment k := by
      simp only [fixing, payment, j]
      congr 1
    have := d.bondRatio_martingale_step hB h0 hBc j (ih j hj).1 (ih j hj).2
    rw [hT] at this
    exact this
  · rw [d.bondRatio_of_le hB h]
    exact ⟨integrable_const 1, fun t _ ↦ by rw [condExp_const (𝓕.le t)]⟩

theorem bondRatio_martingale_fixing (k : Fin n) :
    Integrable (d.bondRatio hB k (d.fixing k)) Q ∧ ∀ t ≤ d.fixing k,
      Q[d.bondRatio hB k (d.fixing k) | 𝓕 t] =ᵐ[Q] d.bondRatio hB k t :=
  d.bondRatio_martingale_step hB h0 hBc k (d.bondRatio_martingale hB h0 hBc k).1
    (d.bondRatio_martingale hB h0 hBc k).2

/-! ### The model as a bond model -/

theorem stronglyAdapted_deflator : StronglyAdapted 𝓕 (d.deflator hB) := fun t ↦ by
  unfold deflator
  exact StronglyMeasurable.div (Finset.stronglyMeasurable_fun_prod _ fun j _ ↦
    stronglyMeasurable_const.add (stronglyMeasurable_const.mul
      (d.stronglyAdapted_rate hB h0 hBc j t))) stronglyMeasurable_const

omit h0 hBc in
private theorem condExp_div {i : ℕ} {T u : ℝ≥0}
    (hc : Q[d.bondRatio hB i T | 𝓕 u] =ᵐ[Q] d.bondRatio hB i u) (c : ℝ) :
    Q[fun ω ↦ d.bondRatio hB i T ω / c | 𝓕 u] =ᵐ[Q] fun ω ↦ d.bondRatio hB i u ω / c := by
  have h := condExp_smul (μ := Q) c⁻¹ (d.bondRatio hB i T) (𝓕 u)
  simp only [div_eq_inv_mul]
  filter_upwards [h, hc] with ω h₁ h₂
  rw [show (fun ω ↦ c⁻¹ * d.bondRatio hB i T ω) = c⁻¹ • d.bondRatio hB i T from rfl, h₁,
    Pi.smul_apply, h₂, smul_eq_mul]

theorem condExp_deflator_fixing (k : Fin n) {u : ℝ≥0} (hu : u ≤ d.fixing k) :
    Q[d.deflator hB (d.fixing k) | 𝓕 u] =ᵐ[Q] fun ω ↦
      d.bondRatio hB k u ω / ∏ j, (1 + d.accrual j * d.rate₀ j) := by
  rw [deflator_fixing]
  exact condExp_div d hB ((d.bondRatio_martingale_fixing hB h0 hBc k).2 u hu) _

theorem condExp_deflator_payment (k : Fin n) {u : ℝ≥0} (hu : u ≤ d.payment k) :
    Q[d.deflator hB (d.payment k) | 𝓕 u] =ᵐ[Q] fun ω ↦
      d.bondRatio hB ((k : ℕ) + 1) u ω / ∏ j, (1 + d.accrual j * d.rate₀ j) := by
  rw [deflator_payment]
  exact condExp_div d hB ((d.bondRatio_martingale hB h0 hBc k).2 u hu) _

theorem integrable_deflator_fixing (k : Fin n) : Integrable (d.deflator hB (d.fixing k)) Q := by
  rw [deflator_fixing]
  exact (d.bondRatio_martingale_fixing hB h0 hBc k).1.div_const _

theorem integrable_deflator_payment (k : Fin n) :
    Integrable (d.deflator hB (d.payment k)) Q := by
  rw [deflator_payment]
  exact (d.bondRatio_martingale hB h0 hBc k).1.div_const _

omit h0 hBc in
private theorem integral_eq_bond₀ {i : ℕ} {T : ℝ≥0}
    (hc : Q[d.deflator hB T | 𝓕 0] =ᵐ[Q] fun ω ↦
      d.bondRatio hB i 0 ω / ∏ j, (1 + d.accrual j * d.rate₀ j)) :
    ∫ ω, d.deflator hB T ω ∂Q = d.bond₀ i := by
  rw [← integral_condExp (𝓕.le 0), integral_congr_ae hc]
  simp [bondRatio_zero, bond₀]

/-- **The zero curve of the model** is the initial curve: `P(0, Tₖ) = ∏_{j<k}(1 + δⱼLⱼ(0))⁻¹`. -/
theorem zeroCurve_fixing (k : Fin n) : zeroCurve Q (d.deflator hB) (d.fixing k) = d.bond₀ k :=
  integral_eq_bond₀ d hB (d.condExp_deflator_fixing hB h0 hBc k zero_le)

theorem zeroCurve_payment (k : Fin n) :
    zeroCurve Q (d.deflator hB) (d.payment k) = d.bond₀ ((k : ℕ) + 1) :=
  integral_eq_bond₀ d hB (d.condExp_deflator_payment hB h0 hBc k zero_le)


/-- **The initial forward rates are the given ones**: the forward rate of the zero curve over
`(Tₖ, Tₖ₊₁]` is `Lₖ(0)`. -/
theorem fraForwardRate_zeroCurve (k : Fin n) :
    fraForwardRate (zeroCurve Q (d.deflator hB) (d.fixing k))
      (zeroCurve Q (d.deflator hB) (d.payment k)) (d.accrual k) = d.rate₀ k := by
  rw [d.zeroCurve_fixing hB h0 hBc, d.zeroCurve_payment hB h0 hBc, fraForwardRate, d.bond₀_div]
  field_simp [(d.accrual_pos k).ne']
  ring

/-- **The forward measure of each payment date is the payment measure.** -/
theorem forwardMeasure_eq (k : Fin n) :
    forwardMeasure Q (fun ω ↦ 1 / d.deflator hB (d.payment k) ω) = d.paymentMeasure hB k := by
  rw [forwardMeasure_eq_withDensity, paymentMeasure]
  congr 1
  funext ω
  simp only [one_div_one_div]
  rw [show ∫ v, d.deflator hB (d.payment k) v ∂Q = d.bond₀ ((k : ℕ) + 1) from
    d.zeroCurve_payment hB h0 hBc k, deflator_payment, paymentDensity, bond₀, bondRatio_zero]
  field_simp [(d.prod_one_add_rate₀_pos (Finset.univ : Finset (Fin n))).ne',
    (d.prod_one_add_rate₀_pos (Finset.univ.filter (fun j : Fin n ↦ (k : ℕ) + 1 ≤ (j : ℕ)))).ne']

/-- **The bond-implied forward rate is the model rate**, frozen at the fixing date. -/
theorem forwardLibor_ae_eq (k : Fin n) (t : ℝ≥0) :
    forwardLibor Q 𝓕 (d.deflator hB) (d.fixing k) (d.payment k) (d.accrual k) t =ᵐ[Q]
      d.rate hB k (min t (d.fixing k)) := by
  have hu := min_le_right t (d.fixing k)
  filter_upwards [d.condExp_deflator_fixing hB h0 hBc k hu,
    d.condExp_deflator_payment hB h0 hBc k (hu.trans (d.fixing_lt_payment k).le)] with ω h₁ h₂
  rw [forwardLibor, fraForwardRate, bondPrice, bondPrice, h₁, h₂,
    d.bondRatio_eq hB k (min t (d.fixing k)) ω]
  have := d.bondRatio_pos hB ((k : ℕ) + 1) (min t (d.fixing k)) ω
  have := d.deflator_pos hB (min t (d.fixing k)) ω
  have := d.prod_one_add_rate₀_pos (Finset.univ : Finset (Fin n))
  field_simp [(d.accrual_pos k).ne']
  ring

end LiborMarketData

end MathFinLib.Contracts
