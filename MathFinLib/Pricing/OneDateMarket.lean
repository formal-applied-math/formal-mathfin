/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Pavel Gusev, Yang Ye
-/
module

public import MathFinLib.Pricing.RevealedMarket

/-!
# The one-date market

The smallest market with a pricing measure, and the one a closed-form family reads in when it
prices at a single date: one traded asset that is quoted at its initial price `s₀` (growing at the
rate `r` of the money market, so that the deflated price is the constant `s₀`) until a date `τ`,
and at a random value `X` from `τ` on, with the money market `e^{rt}` as numéraire and no
information before `τ` (`Market.oneDate`).

Up to the horizon `τ > 0`, the deflated asset is a martingale for a probability measure `Q`
exactly when `X` is `Q`-integrable with `𝔼_Q[X] = s₀ e^{rτ}`. With `Q` equivalent to the reference
measure `P`, it is a pricing measure (`Market.isPricingMeasure_oneDate`, and
`Market.integral_eq_of_isPricingMeasure_oneDate` for the converse).

The one-date market is the market of a value revealed at a random time
(`Pricing/RevealedMarket.lean`) when the time is the deterministic date `τ` and the value is
`e^{−rτ} X`. Its information is that of a revelation at `τ` by definition
(`Market.dateFiltration`): nothing before `τ`, everything from `τ` on. Up to `τ` its asset is the
asset of that market (`Market.asset_revealed_eq_asset_oneDate`). A pricing measure up to `τ` reads
nothing else of a market (`Market.IsPricingMeasure.congr`), so the pricing measures of the
one-date market are those of that revealed market, whose discounted price is the Doob martingale
of the value. After `τ` the two markets differ when `r ≠ 0`: the revealed asset goes on accruing
interest and the one-date asset stays at `X`.

The price of a contract that reads the asset at `τ` only is the integral against `Q` of its payoff,
discounted by `e^{−rτ}` (`Market.price_pay_obs_oneDate`, `Market.price_europeanCall_oneDate`).

The model is as small as can be: the initial price is a parameter, with no dynamics before `τ`,
so that a measure prices the market says only that it is equivalent to `P` and calibrated to the
quote `s₀`. A family's socket here certifies that its law prices a market, and the work is in the
family's own moment identity (the Esscher or Merton compensator, the tilted mean).
The families that instantiate it (`Models/Jumps/Market.lean`, `Insurance/EsscherPremium.lean`) say
which law of `X` and which `Q` they read in it.

## Main definitions

* `Market.oneDate`: the market of a terminal value `X`, an initial price `s₀`, a rate `r` and a
  date `τ`.
* `Market.dateFiltration`: the information of the market, nothing before `τ` and everything from
  `τ` on: the information of a revelation at the deterministic date `τ`.

## Main results

* `Market.isMoneyMarket_oneDate`: the market is the money market at the rate `r`.
* `Market.dateFiltration_of_lt`, `Market.dateFiltration_of_not_lt`: the information is trivial
  before `τ` and complete from `τ` on.
* `Market.asset_revealed_eq_asset_oneDate`: up to `τ`, the market that reveals `e^{−rτ} X` at the
  deterministic date `τ` has the asset of the one-date market.
* `Market.isPricingMeasure_oneDate`: a probability measure equivalent to `P`, with `X` integrable
  and `𝔼_Q[X] = s₀ e^{rτ}`, is a pricing measure up to `τ`.
* `Market.integral_eq_of_isPricingMeasure_oneDate`: the converse for `τ > 0`: a pricing measure
  makes `X` integrable with mean `s₀ e^{rτ}`.
* `Market.price_pay_oneDate`: the value of a payment determined by the terminal asset is its
  discounted expectation.
* `Market.price_pay_obs_oneDate`: the claim paying the asset at `τ` is worth `𝔼_Q[e^{−rτ} X]`.
* `Market.price_europeanCall_oneDate`: the call struck at `K` is worth `𝔼_Q[e^{−rτ} (X − K)⁺]`;
  `Market.price_europeanPut_oneDate`: the put is worth `𝔼_Q[e^{−rτ} (K − X)⁺]`.

## References

* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §5.2

## Tags

one-period market, pricing measure, equivalent martingale measure, risk-neutral pricing,
MSC 91G20, MSC 60G44, JEL G13
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.Market

/-- **The information of the one-date market**: nothing is known before `τ`, everything from `τ`
on. It is the information of a value revealed at the deterministic date `τ`
(`revealedFiltration`). -/
def dateFiltration (Ω : Type*) [mΩ : MeasurableSpace Ω] (τ : ℝ≥0) : Filtration ℝ≥0 mΩ :=
  revealedFiltration fun _ : Ω ↦ (τ : ℝ)

section DateFiltration

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {τ t : ℝ≥0}

/-- Before the date `τ` nothing is known. -/
theorem dateFiltration_of_lt (h : t < τ) : dateFiltration Ω τ t = ⊥ := by
  ext A
  rw [dateFiltration, revealedFiltration_apply, measurableSet_revealedSpace_iff]
  simp only [NNReal.coe_lt_coe, h, Set.ofPred_true, Set.univ_subset_iff, Set.disjoint_univ,
    MeasurableSpace.measurableSet_bot_iff]
  exact ⟨fun hA ↦ hA.2.symm, fun hA ↦ ⟨by rcases hA with rfl | rfl <;> simp, hA.symm⟩⟩

/-- From the date `τ` on everything is known. -/
theorem dateFiltration_of_not_lt (h : ¬ t < τ) : dateFiltration Ω τ t = mΩ := by
  ext A
  rw [dateFiltration, revealedFiltration_apply, measurableSet_revealedSpace_iff]
  simp only [NNReal.coe_lt_coe, h, Set.ofPred_false, Set.empty_subset, true_or, and_true]

end DateFiltration

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- **The one-date market**: one asset, quoted at `s₀ e^{rt}` before the date `τ` and at the
random value `X` from `τ` on, with the money market `e^{rt}` as numéraire, no information before
`τ` (`dateFiltration`) and the reference measure `P`. The deflated asset is `s₀` before `τ` and
`X e^{−rτ}` at `τ`. -/
noncomputable def oneDate (P : Measure Ω) {X : Ω → ℝ} (hX : Measurable X) (s₀ r : ℝ) (τ : ℝ≥0) :
    Market Unit Ω where
  P := P
  𝓕 := dateFiltration Ω τ
  asset _ t ω := if t < τ then s₀ * Real.exp (r * t) else X ω
  numeraire t _ := Real.exp (r * t)
  numeraire_pos _ _ := Real.exp_pos _
  asset_adapted _ t := by
    by_cases h : t < τ
    · simp only [h, ↓reduceIte]
      have hc : StronglyMeasurable[(⊥ : MeasurableSpace Ω)]
          (fun _ : Ω ↦ s₀ * Real.exp (r * t)) := stronglyMeasurable_const
      exact hc.mono (dateFiltration_of_lt h).ge
    · simp only [h, ↓reduceIte]
      exact hX.stronglyMeasurable.mono (dateFiltration_of_not_lt h).ge
  numeraire_adapted _ := stronglyMeasurable_const

variable (P : Measure Ω) {X : Ω → ℝ} (hX : Measurable X) (s₀ r : ℝ) (τ : ℝ≥0)

/-- The asset of the one-date market at the date `τ` is `X`. -/
theorem asset_oneDate_self (ω : Ω) : (oneDate P hX s₀ r τ).asset () τ ω = X ω := by
  simp [oneDate]

/-- The one-date market is the money market at the rate `r`: the numéraire is the bank account
`e^{rt}`. -/
theorem isMoneyMarket_oneDate : (oneDate P hX s₀ r τ).IsMoneyMarket r :=
  ⟨fun _ _ ↦ rfl⟩

/-- The deflator of the one-date market at `τ` is the discount `e^{−rτ}`. -/
theorem deflator_oneDate (ω : Ω) : (oneDate P hX s₀ r τ).deflator τ ω = Real.exp (-r * τ) :=
  Market.deflator_of_numeraire_exp (isMoneyMarket_oneDate P hX s₀ r τ) τ ω

/-- The deflated asset of the one-date market before the date `τ` is the quote `s₀`. -/
theorem deflated_oneDate_of_lt (i : Unit) {t : ℝ≥0} (h : t < τ) (ω : Ω) :
    (oneDate P hX s₀ r τ).deflated i t ω = s₀ := by
  simp [Market.deflated, oneDate, h]

/-- The deflated asset of the one-date market at the date `τ` is `X e^{−rτ}`. -/
theorem deflated_oneDate_self (i : Unit) (ω : Ω) :
    (oneDate P hX s₀ r τ).deflated i τ ω = X ω / Real.exp (r * τ) := by
  simp [Market.deflated, oneDate]

/-! ### The one-date market is a revelation at a deterministic date -/

/-- **Up to a deterministic date of revelation, the revealed market quotes the asset of the
one-date market**: with the discounted value `e^{−rτ} X` revealed at `τ`, the asset is
`s₀ e^{rt}` before `τ` and `X` at `τ`. After `τ` the two markets differ when `r ≠ 0`: the
revealed asset accrues interest, which keeps its discounted price a martingale, and the one-date
asset stays at `X`. -/
theorem asset_revealed_eq_asset_oneDate {t : ℝ≥0} (ht : t ≤ τ) (ω : Ω) :
    (revealed P (hX.const_mul (Real.exp (-(r * τ)))) (measurable_const (a := (τ : ℝ)))
      s₀ r).asset () t ω = (oneDate P hX s₀ r τ).asset () t ω := by
  rcases ht.lt_or_eq with h | rfl
  · rw [asset_revealed_of_lt (θ := fun _ ↦ (τ : ℝ)) (ω := ω) (NNReal.coe_lt_coe.2 h), mul_comm]
    exact (ite_eq_left h).symm
  · rw [asset_revealed_of_le (θ := fun _ ↦ (t : ℝ)) (ω := ω) le_rfl, asset_oneDate_self,
      ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

variable {P hX s₀ r τ}

/-- **A pricing measure of the one-date market.** A probability measure `Q` equivalent to `P`
under which `X` is integrable with mean `s₀ e^{rτ}` prices the one-date market up to `τ`. Up to
`τ` the one-date market is the market that reveals the discounted value `e^{−rτ} X` at the date
`τ` (`dateFiltration`, `asset_revealed_eq_asset_oneDate`), which `Q` prices
(`isPricingMeasure_revealed`): before `τ` nothing is revealed and the quote `s₀` is the `Q`-mean of
the discounted value, and from `τ` on everything is. -/
theorem isPricingMeasure_oneDate {Q : Measure Ω} [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (hPQ : P ≪ Q) (hint : Integrable X Q) (hmean : ∫ ω, X ω ∂Q = s₀ * Real.exp (r * τ)) :
    (oneDate P hX s₀ r τ).IsPricingMeasure τ Q := by
  refine (isPricingMeasure_revealed (hD := hX.const_mul (Real.exp (-(r * τ))))
    (hθ := measurable_const (a := (τ : ℝ))) (s₀ := s₀) (r := r) hQP hPQ (hint.const_mul _)
    (fun t ↦ ?_) τ).congr rfl rfl fun i t ht ↦ funext fun ω ↦ ?_
  · -- the condition on the quote: the whole space before `τ`, the empty set from `τ` on
    by_cases h : t < τ
    · rw [show {_ω : Ω | (t : ℝ) < τ} = Set.univ from
        Set.eq_univ_of_forall fun _ ↦ NNReal.coe_lt_coe.2 h, setIntegral_univ,
        integral_const_mul, hmean, probReal_univ, mul_one, mul_left_comm, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, mul_one]
    · rw [show {_ω : Ω | (t : ℝ) < τ} = ∅ from
        Set.eq_empty_of_forall_notMem fun _ h' ↦ h (NNReal.coe_lt_coe.1 h')]
      simp
  · -- the deflated assets agree up to `τ`: the assets do, and the numéraires are the same
    exact congrArg (· / Real.exp (r * t)) (asset_revealed_eq_asset_oneDate P hX s₀ r τ ht ω).symm

/-- A payment at `τ` determined by the terminal asset has its discounted expectation under
the selected measure. -/
theorem price_pay_oneDate (Q : Measure Ω) {a : Payoff Unit} {g : ℝ → ℝ}
    (ha : ∀ s : Scenario Unit, a.eval s = g (s () τ)) :
    (oneDate P hX s₀ r τ).price Q (.pay τ a) =
      ∫ ω, Real.exp (-r * τ) * g (X ω) ∂Q := by
  rw [price_pay_of_numeraire_exp (isMoneyMarket_oneDate P hX s₀ r τ), integral_const_mul]
  simp only [ha, scenarioAt, asset_oneDate_self]

/-- **The claim paying the asset at `τ`** is worth the discounted expectation `𝔼_Q[e^{−rτ} X]`,
under any measure `Q`: the market's price is the contract value (`price`), and the asset at `τ` is
`X`. -/
theorem price_pay_obs_oneDate (Q : Measure Ω) :
    (oneDate P hX s₀ r τ).price Q (.pay τ (.obs () τ)) = ∫ ω, Real.exp (-r * τ) * X ω ∂Q :=
  price_pay_oneDate Q (g := id) fun _ ↦ rfl

/-- **The European call in the one-date market** is worth `𝔼_Q[e^{−rτ} (X − K)⁺]` under any
measure `Q`. -/
theorem price_europeanCall_oneDate (Q : Measure Ω) (K : ℝ) :
    (oneDate P hX s₀ r τ).price Q (europeanCall K τ)
      = ∫ ω, Real.exp (-r * τ) * max (X ω - K) 0 ∂Q :=
  price_pay_oneDate Q (a := europeanCallPayoff K τ) (g := fun x ↦ max (x - K) 0) fun _ ↦ rfl

/-- **The European put in the one-date market** is worth `𝔼_Q[e^{−rτ} (K − X)⁺]` under any
measure `Q`. -/
theorem price_europeanPut_oneDate (Q : Measure Ω) (K : ℝ) :
    (oneDate P hX s₀ r τ).price Q (europeanPut K τ)
      = ∫ ω, Real.exp (-r * τ) * max (K - X ω) 0 ∂Q :=
  price_pay_oneDate Q (a := europeanPutPayoff K τ) (g := fun x ↦ max (K - x) 0) fun _ ↦ rfl

/-- **A pricing measure of the one-date market has the quoted mean.** For a date `τ > 0`, a
pricing measure `Q` of the one-date market makes `X` integrable with mean `s₀ e^{rτ}`: the deflated
asset is `X e^{−rτ}` at `τ`, a term of a martingale, and the asset delivered at `τ` is priced at
its initial price `s₀` (`IsPricingMeasure.price_pay_obs_of_ae_eq`). This is the converse of
`isPricingMeasure_oneDate`. For `τ = 0` the quote `s₀` is never read, so no such constraint
holds. -/
theorem integral_eq_of_isPricingMeasure_oneDate {Q : Measure Ω} (hτ : 0 < τ)
    (hQ : (oneDate P hX s₀ r τ).IsPricingMeasure τ Q) :
    Integrable X Q ∧ ∫ ω, X ω ∂Q = s₀ * Real.exp (r * τ) := by
  have hτ' (ω : Ω) :
      (oneDate P hX s₀ r τ).deflated () (min τ τ) ω = X ω / Real.exp (r * τ) := by
    rw [min_self, deflated_oneDate_self]
  have hi : Integrable (fun ω ↦ X ω / Real.exp (r * τ)) Q :=
    ((hQ.martingale ()).integrable τ).congr (.of_forall hτ')
  refine ⟨(hi.mul_const (Real.exp (r * τ))).congr (.of_forall fun ω ↦ ?_), ?_⟩
  · field_simp
  · have h := hQ.price_pay_obs_of_ae_eq (n₀ := 1) (fun _ ↦ by simp [oneDate]) () (x₀ := s₀)
      (.of_forall fun _ ↦ by simp [oneDate, hτ]) le_rfl
    rw [price_pay_obs_oneDate, integral_const_mul] at h
    rw [← h, mul_right_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]

end MathFinLib.Market
