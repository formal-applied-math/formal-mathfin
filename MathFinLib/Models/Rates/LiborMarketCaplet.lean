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
model rate, and `BondModel.libor_consistency_filtered` prices every caplet with positive
strike by Black's formula with the integrated variance of its volatility, if that is positive.

## Main definitions

* `LiborMarketData.deflator`: the deflator of the model.
* `LiborMarketData.market`: the bond prices and the rates, as processes of one market.

## Main results

* `LiborMarketData.bondRatio_martingale`: each `Mₖ₊₁` is a `Q`-martingale up to `Tₖ₊₁`.
* `LiborMarketData.forwardMeasure_eq`: the forward measure of `Tₖ₊₁` is the payment measure.
* `LiborMarketData.forwardLibor_ae_eq`: the bond-implied forward rate is the model rate.
* `LiborMarketData.exists_liborMarketModel`: the existence of a LIBOR market model.
* `LiborMarketData.libor_consistency`: for each rate, the martingale, the lognormal path and, for
  positive variance and strike, Black's caplet price.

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

/-- The market of the model: the price `P(t, Tₖ₊₁)` of the bond paying with rate `k`
(`Sum.inl k`) and the rate `Lₖ` itself (`Sum.inr k`). -/
noncomputable def market : Fin n ⊕ Fin n → ℝ≥0 → Ω → ℝ
  | .inl k => fun t ↦ bondPrice Q 𝓕 (d.deflator hB) t (d.payment k)
  | .inr k => d.rate hB k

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
    ((integrable_const 1).add
      ((d.integrable_rate hB h0 hBc k (ht.trans hST)).const_mul _)).indicator hA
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

omit h0 hBc in
theorem deflator_payment_eq (k : Fin n) (ω : Ω) :
    d.deflator hB (d.payment k) ω = d.bond₀ ((k : ℕ) + 1) * d.paymentDensity hB k ω := by
  rw [deflator_payment, paymentDensity, bond₀, bondRatio_zero]
  have := d.prod_one_add_rate₀_pos (Finset.univ : Finset (Fin n))
  have := d.prod_one_add_rate₀_pos (Finset.univ.filter (fun j : Fin n ↦ (k : ℕ) + 1 ≤ (j : ℕ)))
  field_simp

/-- **Each rate is a bond model**: the bond paying at `Tₖ₊₁` and the rate `Lₖ` fixed at `Tₖ`. -/
theorem bondModel (k : Fin n) :
    BondModel Q 𝓕 (d.deflator hB) (d.market hB) (.inl k) (.inr k) (d.fixing k) (d.payment k)
      (d.accrual k) where
  D_pos := d.deflator_pos hB _
  integrable_D := d.integrable_deflator_payment hB h0 hBc k
  bond_eq := Filter.EventuallyEq.rfl
  δ_pos := d.accrual_pos k
  bond_pos := by
    filter_upwards [d.condExp_deflator_payment hB h0 hBc k (d.fixing_lt_payment k).le] with ω h
    simp only [market, bondPrice, h]
    exact div_pos (div_pos (d.bondRatio_pos hB _ _ ω) (d.prod_one_add_rate₀_pos _))
      (d.deflator_pos hB _ ω)
  libor_eq := by
    filter_upwards [d.condExp_deflator_payment hB h0 hBc k (d.fixing_lt_payment k).le] with ω h
    simp only [market, bondPrice, fraForwardRate, h, deflator_fixing,
      d.bondRatio_eq hB k (d.fixing k) ω]
    have := d.bondRatio_pos hB ((k : ℕ) + 1) (d.fixing k) ω
    have := d.one_add_accrual_mul_rate_pos hB k (d.fixing k) ω
    have := d.prod_one_add_rate₀_pos (Finset.univ : Finset (Fin n))
    field_simp [(d.accrual_pos k).ne']
    ring
  libor_meas := d.stronglyAdapted_rate hB h0 hBc k _

theorem condExp_deflator_payment_pos (k : Fin n) {t : ℝ≥0} (ht : t ≤ d.fixing k) :
    ∀ᵐ ω ∂Q, 0 < (Q[d.deflator hB (d.payment k) | 𝓕 t]) ω := by
  filter_upwards [d.condExp_deflator_payment hB h0 hBc k (ht.trans (d.fixing_lt_payment k).le)]
    with ω h
  rw [h]
  exact div_pos (d.bondRatio_pos hB _ _ ω) (d.prod_one_add_rate₀_pos _)

theorem integrable_deflator_mul_forwardLibor (k : Fin n) (t : ℝ≥0) :
    Integrable (fun ω ↦ d.deflator hB (d.payment k) ω *
      forwardLibor Q 𝓕 (d.deflator hB) (d.fixing k) (d.payment k) (d.accrual k) t ω) Q := by
  refine ((((d.integrable_paymentMeasure_iff hB h0 hBc k).1 (d.integrable_rate hB h0 hBc k
    ((min_le_right t _).trans (d.fixing_lt_payment k).le))).const_mul
      (d.bond₀ ((k : ℕ) + 1)))).congr ?_
  filter_upwards [d.forwardLibor_ae_eq hB h0 hBc k t] with ω h
  rw [h, d.deflator_payment_eq hB k ω]
  ring

/-- **Each bond-implied forward rate is a martingale of its payment measure**
(`martingale_forwardLibor`, for the model). -/
theorem martingale_forwardLibor_paymentMeasure (k : Fin n) :
    Martingale (forwardLibor Q 𝓕 (d.deflator hB) (d.fixing k) (d.payment k) (d.accrual k)) 𝓕
      (d.paymentMeasure hB k) := by
  rw [← d.forwardMeasure_eq hB h0 hBc k]
  exact martingale_forwardLibor (fun t _ ω ↦ d.deflator_pos hB t ω) (d.deflator_pos hB _)
    ((d.stronglyAdapted_deflator hB h0 hBc _).mono (𝓕.le _)).measurable
    (d.integrable_deflator_payment hB h0 hBc k) (d.integrable_deflator_fixing hB h0 hBc k)
    (fun t ht ↦ d.condExp_deflator_payment_pos hB h0 hBc k ht)
    (d.integrable_deflator_mul_forwardLibor hB h0 hBc k)

/-- **Each bond-implied forward rate is lognormal under its payment measure**: before fixing,
`Lₖ(t) = Lₖ(0) exp(∫₀ᵗ σₖ dWₖ - ½∫₀ᵗ σₖ² ds)` (`forwardLibor_wiener_filtered`, for the model). -/
theorem forwardLibor_ae_eq_wiener (k : Fin n) {t : ℝ≥0} (ht : t ≤ d.fixing k) :
    forwardLibor Q 𝓕 (d.deflator hB) (d.fixing k) (d.payment k) (d.accrual k) t
      =ᵐ[d.paymentMeasure hB k] fun ω ↦ d.rate₀ k * Real.exp
        (wienerIntegralLp (d.paymentBrownian hB k)
          (d.isFilteredPreBrownian_paymentBrownian hB h0 hBc k).toIsPreBrownianReal t
          (d.volKernel k t) ω - ‖d.volKernel k t‖ ^ 2 / 2) := by
  have := d.isProbabilityMeasure_paymentMeasure hB h0 hBc k
  have hP : d.paymentMeasure hB k ≪ Q := withDensity_absolutelyContinuous _ _
  have h₁ : forwardLibor Q 𝓕 (d.deflator hB) (d.fixing k) (d.payment k) (d.accrual k)
      (d.fixing k) =ᵐ[d.paymentMeasure hB k] d.rate hB k (d.fixing k) := by
    filter_upwards [hP.ae_le (d.forwardLibor_ae_eq hB h0 hBc k (d.fixing k))] with ω h
    rwa [min_self] at h
  have hl := h₁.trans (d.rate_ae_eq hB h0 hBc k (d.fixing_lt_payment k).le)
  simpa only [d.kernelRestrict_volKernel k ht] using forwardLibor_wiener_filtered
    (d.isFilteredPreBrownian_paymentBrownian hB h0 hBc k)
    (d.martingale_forwardLibor_paymentMeasure hB h0 hBc k) (d.volKernel k (d.fixing k))
    (d.rate₀ k) hl ht

omit [IsProbabilityMeasure Q] h0 hBc in
theorem norm_volKernel_fixing (k : Fin n) :
    ‖d.volKernel k (d.fixing k)‖ =
      Real.sqrt (∫ s in Ioc 0 (d.fixing k), d.vol k s ^ 2 ∂timeMeasure) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_volKernel_sq]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
    rw [d.volClip_of_le (hs.2.trans (d.fixing_le_horizon k))]

/-- **`libor_consistency` for every rate of the model.** Under the forward measure of `Tₖ₊₁`, the
bond-implied forward rate is a martingale, equal before fixing to
`Lₖ(0) exp(∫₀ᵗ σₖ dWₖ - ½∫₀ᵗ σₖ² ds)`, and the caplet on `Lₖ` is worth Black's formula with total
volatility `√(∫₀^{Tₖ} σₖ² ds)`. -/
theorem libor_consistency (k : Fin n) {K : ℝ} (hK : 0 < K)
    (hσ : 0 < ∫ s in Ioc 0 (d.fixing k), d.vol k s ^ 2 ∂timeMeasure) :
    Martingale (forwardLibor Q 𝓕 (d.deflator hB) (d.fixing k) (d.payment k) (d.accrual k)) 𝓕
      (d.paymentMeasure hB k) ∧
    (∀ t (_ : t ≤ d.fixing k),
      forwardLibor Q 𝓕 (d.deflator hB) (d.fixing k) (d.payment k) (d.accrual k) t
        =ᵐ[d.paymentMeasure hB k] fun ω ↦ d.rate₀ k * Real.exp
          (wienerIntegralLp (d.paymentBrownian hB k)
            (d.isFilteredPreBrownian_paymentBrownian hB h0 hBc k).toIsPreBrownianReal t
            (d.volKernel k t) ω - ‖d.volKernel k t‖ ^ 2 / 2)) ∧
    (caplet (Sum.inr k) (d.fixing k) (d.payment k) (d.accrual k) K).value Q (d.deflator hB)
      (d.market hB) = d.bond₀ ((k : ℕ) + 1) * blackCaplet (d.rate₀ k) K
        (Real.sqrt (∫ s in Ioc 0 (d.fixing k), d.vol k s ^ 2 ∂timeMeasure)) 1 (d.accrual k) := by
  have := d.isProbabilityMeasure_paymentMeasure hB h0 hBc k
  have hST := (d.fixing_lt_payment k).le
  have h := (d.bondModel hB h0 hBc k).libor_consistency_filtered (P := d.paymentMeasure hB k)
    (d.forwardMeasure_eq hB h0 hBc k).symm (fun t _ ω ↦ d.deflator_pos hB t ω)
    (d.deflator_pos hB _) ((d.stronglyAdapted_deflator hB h0 hBc _).mono (𝓕.le _)).measurable
    (d.integrable_deflator_fixing hB h0 hBc k) (d.stronglyAdapted_deflator hB h0 hBc _)
    (fun t ht ↦ d.condExp_deflator_payment_pos hB h0 hBc k ht)
    (d.integrable_deflator_mul_forwardLibor hB h0 hBc k)
    (d.isFilteredPreBrownian_paymentBrownian hB h0 hBc k) (d.volKernel k (d.fixing k))
    (by rw [d.norm_volKernel_fixing]; exact Real.sqrt_pos.2 hσ) (d.rate₀_pos k) hK
    (d.rate_ae_eq hB h0 hBc k hST)
  refine ⟨h.1, fun t ht ↦ ?_, ?_⟩
  · simpa only [d.kernelRestrict_volKernel k ht] using h.2.1 t ht
  · rw [h.2.2, d.fraForwardRate_zeroCurve hB h0 hBc, d.zeroCurve_payment hB h0 hBc,
      d.norm_volKernel_fixing]

include hB in
/-- **Existence of a LIBOR market model.** On a filtration whose time-zero σ-algebra contains the
null sets, for a Brownian motion of the filtration with continuous paths, and given tenor dates,
accruals, positive initial rates and continuous deterministic volatilities: there are a positive
adapted deflator `D` with `D(0) = 1` (bond prices `P(t, T) = E[D(T) | 𝓕 t]/D(t)`), a market `X` of
bonds and rates, and for each rate `k` a measure `Pₖ`, the forward measure of the payment date
`Tₖ₊₁`, with a Brownian motion `Wₖ` of the same filtration, such that each rate is a bond model
(`BondModel`), the initial forward rates are the given ones, and the bond-implied forward rate is a
martingale of `Pₖ`, lognormal with the given volatility,
`Lₖ(t) = Lₖ(0) exp(∫₀ᵗ σₖ dWₖ - ½∫₀ᵗ σₖ² ds)` for `t ≤ Tₖ`; and, when `∫₀^{Tₖ} σₖ² > 0`, the caplet
on `Lₖ` with any positive strike is worth `P(0, Tₖ₊₁)` times Black's formula with total volatility
`√(∫₀^{Tₖ} σₖ² ds)`, for every `k` at once. All rates are driven by the one Brownian motion. -/
theorem exists_liborMarketModel :
    ∃ (D : ℝ≥0 → Ω → ℝ) (X : Fin n ⊕ Fin n → ℝ≥0 → Ω → ℝ) (P : Fin n → Measure Ω)
      (W : Fin n → ℝ≥0 → Ω → ℝ) (hW : ∀ k, IsFilteredPreBrownian (W k) 𝓕 (P k)),
      (∀ t ω, 0 < D t ω) ∧ StronglyAdapted 𝓕 D ∧ D 0 = (fun _ ↦ 1) ∧ ∀ k : Fin n,
        P k = forwardMeasure Q (fun ω ↦ 1 / D (d.payment k) ω) ∧
        BondModel Q 𝓕 D X (.inl k) (.inr k) (d.fixing k) (d.payment k) (d.accrual k) ∧
        fraForwardRate (zeroCurve Q D (d.fixing k)) (zeroCurve Q D (d.payment k)) (d.accrual k) =
          d.rate₀ k ∧
        Martingale (forwardLibor Q 𝓕 D (d.fixing k) (d.payment k) (d.accrual k)) 𝓕 (P k) ∧
        (∀ t (_ : t ≤ d.fixing k), forwardLibor Q 𝓕 D (d.fixing k) (d.payment k) (d.accrual k) t
          =ᵐ[P k] fun ω ↦ d.rate₀ k * Real.exp (wienerIntegralLp (W k) (hW k).toIsPreBrownianReal
            t (d.volKernel k t) ω - ‖d.volKernel k t‖ ^ 2 / 2)) ∧
        (0 < ∫ s in Ioc 0 (d.fixing k), d.vol k s ^ 2 ∂timeMeasure → ∀ K, 0 < K →
          (caplet (Sum.inr k) (d.fixing k) (d.payment k) (d.accrual k) K).value Q D X =
            zeroCurve Q D (d.payment k) * blackCaplet (d.rate₀ k) K
              (Real.sqrt (∫ s in Ioc 0 (d.fixing k), d.vol k s ^ 2 ∂timeMeasure)) 1
              (d.accrual k)) := by
  refine ⟨d.deflator hB, d.market hB, d.paymentMeasure hB, d.paymentBrownian hB,
    d.isFilteredPreBrownian_paymentBrownian hB h0 hBc, d.deflator_pos hB,
    d.stronglyAdapted_deflator hB h0 hBc, d.deflator_zero hB, fun k ↦ ⟨
      (d.forwardMeasure_eq hB h0 hBc k).symm, d.bondModel hB h0 hBc k,
      d.fraForwardRate_zeroCurve hB h0 hBc k, d.martingale_forwardLibor_paymentMeasure hB h0 hBc k,
      fun t ht ↦ d.forwardLibor_ae_eq_wiener hB h0 hBc k ht, fun hσ K hK ↦ ?_⟩⟩
  rw [(d.libor_consistency hB h0 hBc k hK hσ).2.2, d.zeroCurve_payment hB h0 hBc]

end LiborMarketData

end MathFinLib.Contracts
