/-
Copyright (c) 2026 Pavel Gusev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pavel Gusev, Yang Ye
-/
module

public import MathFinLib.Pricing.Market
public import MathFinLib.Pricing.StockPriceModel
public import MathFinLib.Probability.Laws.CallTransform
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.ConditionalProbability

/-!
# The market of a value revealed at a random time

One asset whose value is revealed at a random time. Its discounted price is a quote `s₀` until a
time `θ` and the discounted value `D` from `θ` on,

  `M_t = D` on `{θ ≤ t}`,  `M_t = s₀` on `{t < θ}`,

the asset is `S_t = e^{rt} M_t` and the numéraire is the money market `e^{rt}`
(`Market.revealed`). The information at `t` is the σ-algebra of the measurable events that contain
the whole event `{t < θ}` or miss it entirely (`Market.revealedSpace`,
`Market.revealedFiltration`): everything is known where the value has been revealed, and nothing
is distinguished where it has not.

Let `Q` be a probability measure for which `D` is integrable and the quote is the mean of `D`
over each event on which nothing is revealed yet: `∫_{t<θ} D dQ = s₀ Q{t < θ}` for every `t ≥ 0`.
Then the discounted price is the Doob martingale of `D`, that is, `M_t = 𝔼_Q[D | 𝓕_t]` almost
surely (`Market.ae_eq_condExp_revealedSpace`). An event `A` known at `t` splits into its part in
`{θ ≤ t}`, where `M_t` is `D`, and its part in `{t < θ}`, which is empty or the whole of
`{t < θ}`, where `M_t` is `s₀` and the condition reads `∫ D dQ = s₀ Q`. So `M` is a `Q`-martingale
(`Market.martingale_deflated_revealed`), and with `Q` equivalent to the reference measure it is a
pricing measure up to every horizon (`Market.isPricingMeasure_revealed`). The condition on the
quote holds when the value is independent of the time of revelation and quoted at its mean: on a
product space, with the value read on the first coordinate and the time on the second, it is
Fubini's theorem (`Market.isPricingMeasure_revealed_prod`).

The condition on the quote is also necessary. If `Q` prices the market up to every horizon and `D`
is `Q`-integrable, then `∫_{t<θ} D dQ = s₀ Q{t < θ}` for every `t ≥ 0`
(`Market.integral_eq_of_isPricingMeasure_revealed`): the event `{t < θ}` is known at `t`, so the
martingale property gives the identity for the price at every later date `n`, and the price at
`n` tends to `D`, dominated by `|D| + |s₀|`. The equivalence is necessary too: a measure that
prices the market up to every horizon has the same null events as the reference measure among
the events known at each date, and every measurable event is a countable union of such events
(`Market.isEquivProbMeasure_of_forall_isPricingMeasure_revealed`). So a measure `Q` for which
`D` is integrable prices the market up to every horizon exactly when it is a probability measure
equivalent to the reference measure that satisfies the condition on the quote
(`Market.forall_isPricingMeasure_revealed_iff`).

At a single horizon `T` the criterion asks neither the integrability of `D` nor the equivalence
on the whole σ-algebra. A measure `Q` prices the market up to `T` exactly when it is a
probability measure with the same null events as the reference measure among the events known at
`T`, `D` is `Q`-integrable on `{θ ≤ T}`, and `D` has the quoted mean on every event on which it is
revealed between a date and the horizon, `∫_{t<θ≤T} D dQ = s₀ Q{t < θ ≤ T}` for `0 ≤ t ≤ T`
(`Market.isPricingMeasure_revealed_iff`). The condition on the null events is the one in the
definition of a pricing measure; here it says that `Q` and the reference measure have the same
null events inside `{θ ≤ T}`, and that `{T < θ}` is null for both or for neither
(`Market.absolutelyContinuous_trim_revealedSpace_iff`). Up to `T` the market is that of the value
frozen at `T`, and a pricing measure up to `T` reads nothing else
(`Market.IsPricingMeasure.congr`).

Under a measure that prices the market at every horizon, the value is integrable as soon as its
negative part is, in particular when it is nonnegative
(`Market.integrable_of_isPricingMeasure_revealed_of_negPart`,
`Market.integrable_of_isPricingMeasure_revealed_of_nonneg`). Pricing at every horizon does not by
itself make the value integrable: with a time `θ` of infinite mean and the value `s₀ ± θ` by an
independent fair coin, the reference measure prices the market at every horizon and the value is
not integrable (`Market.exists_isPricingMeasure_revealed_not_integrable`,
`Pricing/RevealedMarketNotIntegrable.lean`).

The one-date market (`Market.oneDate`, `Pricing/OneDateMarket.lean`) is the case of a
deterministic date: its information is defined as that of a revelation at the date `τ`, its asset
is, up to `τ`, the asset of this market, and its pricing-measure theorem is the one of this
module, carried over by `Market.IsPricingMeasure.congr`. After `τ` the two differ when `r ≠ 0`:
the revealed asset goes on accruing interest, which keeps its discounted price a martingale at
every horizon, and the one-date asset stays at its value, so that its pricing measures are stated
up to `τ`.

A value that may be revealed at any time gives calls that are worth something at every positive
maturity, which the one-date market does not. Gulisashvili's standing assumptions on a stock price
are: a nonnegative process that starts at a constant `x₀ > 0`, almost surely, whose discounted
price is a martingale under the pricing measure, at a rate `r ≥ 0`; his class `PF_∞` asks in
addition for calls with a positive price at every positive maturity and every large strike
(`Market.IsStockPriceModel`, `Pricing/StockPriceModel.lean`, without the sign of the rate).
Every law `ρ` on the nonnegative reals with a finite mean and unbounded support is, for every
`T > 0`, the law at `T` of the asset of such a market, at every real rate
(`Market.exists_isStockPriceModel_map_asset_eq`). The market, `Market.ofLaw`
(`Market.map_asset_ofLaw`), is on the plane under `ρ ⊗ ν`, with `ν` the uniform law on `(0, T]`:
the positive part of the first coordinate is the value at `T`, the time at which it is revealed is
the second coordinate where that lies in `(0, T]` and `T` elsewhere, and the quote is the
discounted mean of `ρ`'s positive part. So the asset starts at the quote and is nonnegative in
every scenario, not only almost surely. The call of maturity `t` struck at `K` pays a positive
amount where the value is revealed by `t` and exceeds `K e^{r(T−t)}`, an event of probability at
least `ρ (K e^{r(T−t)}, ∞) · ν (0, t] > 0`.

## Main definitions

* `Market.revealedSpace`: the events known at `t`, those that contain `{t < θ}` or miss it.
* `Market.revealedFiltration`: the information of a revelation at the time `θ`.
* `Market.revealed`: the market of a discounted value `D` revealed at `θ` and quoted at `s₀`
  before, with the money-market numéraire at the rate `r`.
* `Market.ofLaw`: the market of a law — the revealed market on the plane of a value and an
  independent clock, its value the discounted positive part of the first coordinate revealed at
  the time read on the second, quoted at the discounted mean of the law's positive part
  before.

## Main results

* `Market.isMoneyMarket_revealed`: the market is the money market at the rate `r`.
* `Market.measurableSet_revealedSpace_iff`, `Market.revealedSpace_le`,
  `Market.revealedSpace_mono`: the events known at `t`, a sub-σ-algebra that grows with `t`.
* `Market.measurable_revealedSpace_of_const_on`, `Market.measurable_revealedSpace_ite`: a
  measurable function that is constant on `{t < θ}` is known at `t`; so is the discounted price.
* `Market.ae_eq_condExp_revealedSpace`: the discounted price at `t` is, almost surely, the
  conditional expectation of an integrable `D` given the events known at `t`, when
  `∫_{t<θ} D dQ = s₀ Q{t < θ}`.
* `Market.setIntegral_ite_of_le`, `Market.setIntegral_ite_of_ge`,
  `Market.measureReal_setOf_lt_eq_add`: the integral over `{s < θ}` of the value frozen at a date
  `t`, for `t ≤ s` and for `s ≤ t`, and the split `Q{s < θ} = Q{s < θ ≤ t} + Q{t < θ}`.
* `Market.absolutelyContinuous_trim_revealedSpace_iff`,
  `Market.absolutelyContinuous_of_forall_trim_revealedSpace`: a measure has the null events of
  another among the events known at `t` exactly when it does inside `{θ ≤ t}` and `{t < θ}` is
  null for it whenever it is for the other; having them at every date gives absolute continuity.
* `Market.asset_revealed_of_le`, `Market.asset_revealed_of_lt`, `Market.asset_revealed_zero_of_pos`,
  `Market.asset_revealed_nonneg`, `Market.deflated_revealed`: the asset from the revelation on
  and before it, at time `0`, its sign, and the deflated asset.
* `Market.martingale_deflated_revealed`: the deflated asset is a `Q`-martingale.
* `Market.isPricingMeasure_revealed`: a probability measure equivalent to `P`, with `D` integrable
  and `∫_{t<θ} D dQ = s₀ Q{t < θ}` for every `t ≥ 0`, is a pricing measure up to every horizon.
* `Market.integral_eq_of_isPricingMeasure_revealed`,
  `Market.isEquivProbMeasure_of_forall_isPricingMeasure_revealed`,
  `Market.forall_isPricingMeasure_revealed_iff`: the converse, for the quote when `D` is
  integrable and for the equivalence always, and the resulting equivalence of conditions.
* `Market.isPricingMeasure_revealed_of_integrableOn`,
  `Market.integrable_ite_of_isPricingMeasure_revealed`,
  `Market.integrableOn_of_isPricingMeasure_revealed`,
  `Market.setIntegral_Ioc_eq_of_isPricingMeasure_revealed`, `Market.isPricingMeasure_revealed_iff`:
  the measures that price the market up to a horizon `T`, characterised with no hypothesis on
  the measure and no integrability of `D` on the whole space
  (`Market.isPricingMeasure_revealed_iff`): a probability measure with the same null events as
  `P` among the events known at `T`, integrability on `{θ ≤ T}` and the quoted mean on the events
  `{t < θ ≤ T}`, `0 ≤ t ≤ T`.
* `Market.integrable_of_isPricingMeasure_revealed_of_negPart`,
  `Market.integrable_of_isPricingMeasure_revealed_of_nonneg`,
  `Market.forall_isPricingMeasure_revealed_iff_of_nonneg`: under a measure that prices the market
  at every horizon, a value with an integrable negative part is integrable; so is a nonnegative
  one, whose pricing measures are then those of `Market.forall_isPricingMeasure_revealed_iff`.
* `Market.isPricingMeasure_revealed_prod`: on a product space, a value of the first coordinate
  revealed at a time that is a measurable function of the second, and quoted at its mean, is
  priced up to every horizon by the product `μ ⊗ ν` of the measure under which the value is drawn
  and the measure of the second coordinate.
* `Market.map_asset_revealed_prod`, `Market.price_europeanCall_revealed_prod_pos`: in that
  market the asset has the law of `e^{rT} X` at a date `T` by which the value is revealed, and a
  call is worth something when the value is revealed by its maturity and the asset, once revealed,
  exceeds the strike, each with positive probability.
* `Market.isStockPriceModel_ofLaw`, `Market.asset_ofLaw_zero`, `Market.map_asset_ofLaw`: for a
  law with a finite mean and unbounded support the market of the law is a stock-price model; its
  asset starts at the quote in every scenario; and a law on the nonnegative reals is the law of
  its asset at `T`.
* `Market.exists_isStockPriceModel_map_asset_eq`: for every `T > 0`, a law on the nonnegative
  reals with a finite mean and unbounded support is the law at `T` of the asset of a stock-price
  model (`Market.IsStockPriceModel`) whose asset starts at its initial price in every scenario.

## References

* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [Gulisashvili, *Asymptotic equivalence in Lee's moment formulas for the implied volatility and
  Piterbarg's conjecture*][Gulisashvili2010], Section 1 (the standing assumptions and the class
  `PF_∞`)

## Tags

revealed value, random time of revelation, single jump, Doob martingale, pricing measure,
equivalent martingale measure, calls at every maturity, MSC 91G20, MSC 60G44, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.Market

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-! ### The events known at a date -/

/-- **The events known at `t`** when a value is revealed at the time `θ`: the measurable events
that contain the whole event `{t < θ}` or miss it entirely. Every measurable event inside
`{θ ≤ t}` is known at `t`, and no event known at `t` splits `{t < θ}`. -/
@[instance_reducible]
def revealedSpace (θ : Ω → ℝ) (t : ℝ) : MeasurableSpace Ω where
  MeasurableSet' A := MeasurableSet A ∧ ({ω | t < θ ω} ⊆ A ∨ Disjoint A {ω | t < θ ω})
  measurableSet_empty := ⟨.empty, .inr (Set.empty_disjoint _)⟩
  measurableSet_compl _ hA := ⟨hA.1.compl, hA.2.symm.imp Set.subset_compl_iff_disjoint_left.2
    Set.disjoint_compl_left_iff_subset.2⟩
  measurableSet_iUnion f hf := ⟨.iUnion fun i ↦ (hf i).1, (em (∃ i, {ω | t < θ ω} ⊆ f i)).imp
    (fun ⟨i, hi⟩ ↦ Set.subset_iUnion_of_subset i hi) fun h ↦ Set.disjoint_iUnion_left.2 fun i ↦
      (hf i).2.resolve_left fun hi ↦ h ⟨i, hi⟩⟩

/-- **An event is known at `t`** if and only if it is measurable and contains the whole event
`{t < θ}` or is disjoint from it. -/
theorem measurableSet_revealedSpace_iff {θ : Ω → ℝ} {t : ℝ} {A : Set Ω} :
    MeasurableSet[revealedSpace θ t] A
      ↔ MeasurableSet A ∧ ({ω | t < θ ω} ⊆ A ∨ Disjoint A {ω | t < θ ω}) :=
  Iff.rfl

/-- **An event known at `t` is measurable.** -/
theorem revealedSpace_le (θ : Ω → ℝ) (t : ℝ) : revealedSpace θ t ≤ mΩ := fun _ hA ↦ hA.1

/-- **More is known later**: an event known at `s` is known at every `t ≥ s`, because
`{t < θ} ⊆ {s < θ}`. -/
theorem revealedSpace_mono (θ : Ω → ℝ) : Monotone (revealedSpace θ) := fun s t hst _ hA ↦
  have hsub : {ω | t < θ ω} ⊆ {ω | s < θ ω} := fun _ hω ↦ hst.trans_lt hω
  ⟨hA.1, hA.2.imp hsub.trans fun h ↦ h.mono_right hsub⟩

/-- **A function that is constant before the revelation is known**: a measurable function that
takes a single value on `{t < θ}` is measurable for the events known at `t`. -/
theorem measurable_revealedSpace_of_const_on {β : Type*} [MeasurableSpace β] {θ : Ω → ℝ} {t : ℝ}
    {f : Ω → β} (hf : Measurable f) {c : β} (hc : ∀ ω, t < θ ω → f ω = c) :
    Measurable[revealedSpace θ t] f := by
  refine fun B hB ↦ ⟨hf hB, (em (c ∈ B)).imp (fun h ω hω ↦ ?_) fun h ↦
    Set.disjoint_left.2 fun ω hωB hω ↦ h ?_⟩
  · rwa [Set.mem_preimage, hc ω hω]
  · rwa [← hc ω hω]

/-- **A value from its revelation on, and a constant before, is known at `t`**: for measurable
`D` and `θ`, the function equal to `D` on `{θ ≤ t}` and to `s₀` on `{t < θ}` is measurable for the
events known at `t`. -/
theorem measurable_revealedSpace_ite {D θ : Ω → ℝ} (hD : Measurable D) (hθ : Measurable θ)
    (s₀ t : ℝ) : Measurable[revealedSpace θ t] fun ω ↦ if θ ω ≤ t then D ω else s₀ :=
  measurable_revealedSpace_of_const_on
    (.ite (measurableSet_le hθ measurable_const) hD measurable_const) fun _ hω ↦
      ite_eq_right (not_le.2 hω)

/-- **The information of a revelation at the time `θ`**: at each date `t ≥ 0`, the events known
at `t` (`revealedSpace`). -/
def revealedFiltration (θ : Ω → ℝ) : Filtration ℝ≥0 mΩ where
  seq t := revealedSpace θ t
  mono' _ _ hst := revealedSpace_mono θ (NNReal.coe_le_coe.2 hst)
  le' t := revealedSpace_le θ t

@[simp]
theorem revealedFiltration_apply (θ : Ω → ℝ) (t : ℝ≥0) :
    revealedFiltration θ t = revealedSpace θ t :=
  rfl

/-- **The null events among the events known at `t`.** For two measures `μ` and `ν`, every event
known at `t` that is `ν`-null is `μ`-null if and only if this holds for the events inside
`{θ ≤ t}`, where everything is known, and `{t < θ}` is `μ`-null when it is `ν`-null: an event
known at `t` is its part in `{θ ≤ t}` together with `{t < θ}` or with nothing. -/
theorem absolutelyContinuous_trim_revealedSpace_iff {μ ν : Measure Ω} {θ : Ω → ℝ}
    (hθ : Measurable θ) {t : ℝ} :
    μ.trim (revealedSpace_le θ t) ≪ ν.trim (revealedSpace_le θ t) ↔
      μ.restrict {ω | θ ω ≤ t} ≪ ν.restrict {ω | θ ω ≤ t} ∧
        (ν {ω | t < θ ω} = 0 → μ {ω | t < θ ω} = 0) := by
  have hU : MeasurableSet {ω | t < θ ω} := measurableSet_lt measurable_const hθ
  have hV : MeasurableSet {ω | θ ω ≤ t} := measurableSet_le hθ measurable_const
  have hknown {A : Set Ω} (hA : MeasurableSet A) :
      MeasurableSet[revealedSpace θ t] (A ∩ {ω | θ ω ≤ t}) :=
    have hdisj : Disjoint (A ∩ {ω | θ ω ≤ t}) {ω | t < θ ω} :=
      Set.disjoint_left.2 fun ω (h : ω ∈ A ∧ θ ω ≤ t) (h' : t < θ ω) ↦ h.2.not_gt h'
    measurableSet_revealedSpace_iff.2 ⟨hA.inter hV, .inr hdisj⟩
  have hknownU : MeasurableSet[revealedSpace θ t] {ω | t < θ ω} :=
    measurableSet_revealedSpace_iff.2 ⟨hU, .inl subset_rfl⟩
  refine ⟨fun h ↦ ⟨.mk fun A hA hνA ↦ ?_, fun hν ↦ ?_⟩, fun ⟨hV', hU'⟩ ↦ .mk fun A hA hνA ↦ ?_⟩
  · rw [Measure.restrict_apply hA,
      ← trim_measurableSet_eq (revealedSpace_le θ t) (hknown hA)] at hνA ⊢
    exact h hνA
  · rw [← trim_measurableSet_eq (revealedSpace_le θ t) hknownU] at hν ⊢
    exact h hν
  · rw [trim_measurableSet_eq _ hA] at hνA ⊢
    have h1 : μ (A ∩ {ω | θ ω ≤ t}) = 0 := by
      have h := hV' (s := A) (by
        rw [Measure.restrict_apply hA.1]
        exact measure_mono_null Set.inter_subset_left hνA)
      rwa [Measure.restrict_apply hA.1] at h
    have h2 : μ (A ∩ {ω | t < θ ω}) = 0 := by
      rcases hA.2 with h | h
      · exact measure_mono_null Set.inter_subset_right (hU' (measure_mono_null h hνA))
      · rw [h.inter_eq, measure_empty]
    refine measure_mono_null (fun ω hω ↦ ?_) (measure_union_null h1 h2)
    rcases le_or_gt (θ ω) t with h | h
    exacts [.inl ⟨hω, h⟩, .inr ⟨hω, h⟩]

/-- **Null events at every date are null events.** If, at every date `T ≥ 0`, every event known
at `T` that is `ν`-null is `μ`-null, then `μ ≪ ν`: a measurable event `A` is the union of its
parts in `{θ ≤ n}`, each known at the date `n`. -/
theorem absolutelyContinuous_of_forall_trim_revealedSpace {μ ν : Measure Ω} {θ : Ω → ℝ}
    (hθ : Measurable θ)
    (h : ∀ T : ℝ≥0, μ.trim (revealedSpace_le θ T) ≪ ν.trim (revealedSpace_le θ T)) : μ ≪ ν := by
  refine .mk fun A hA hνA ↦ ?_
  have hcover : A ⊆ ⋃ n : ℕ, A ∩ {ω | θ ω ≤ ((n : ℝ≥0) : ℝ)} := fun ω hω ↦
    Set.mem_iUnion.2 ⟨⌈θ ω⌉₊, hω, (Nat.le_ceil _).trans_eq (NNReal.coe_natCast _).symm⟩
  refine measure_mono_null hcover (measure_iUnion_null fun n ↦ ?_)
  have hdisj : Disjoint (A ∩ {ω | θ ω ≤ ((n : ℝ≥0) : ℝ)}) {ω | ((n : ℝ≥0) : ℝ) < θ ω} :=
    Set.disjoint_left.2 fun ω (h : ω ∈ A ∧ θ ω ≤ ((n : ℝ≥0) : ℝ)) (h' : ((n : ℝ≥0) : ℝ) < θ ω) ↦
      h.2.not_gt h'
  have hk : MeasurableSet[revealedSpace θ ((n : ℝ≥0) : ℝ)]
      (A ∩ {ω | θ ω ≤ ((n : ℝ≥0) : ℝ)}) :=
    measurableSet_revealedSpace_iff.2
      ⟨hA.inter (measurableSet_le hθ measurable_const), .inr hdisj⟩
  rw [← trim_measurableSet_eq (revealedSpace_le θ _) hk]
  exact h n (by
    rw [trim_measurableSet_eq _ hk]
    exact measure_mono_null Set.inter_subset_left hνA)

/-! ### The value frozen at a date -/

/-- **The conditional expectation of a value given the events known at `t`.** Let `D` be
integrable for a finite measure `Q`, with `∫_{t<θ} D dQ = s₀ Q{t < θ}`. Then the function equal to
`D` on `{θ ≤ t}` and to `s₀` on `{t < θ}` is a version of `𝔼_Q[D | revealedSpace θ t]`. An event
`A` known at `t` contains the whole of `{t < θ}` or misses it, so that `∫ D dQ = s₀ Q` on
`A ∩ {t < θ}` too, and on `A ∖ {t < θ}` the function is `D`. -/
theorem ae_eq_condExp_revealedSpace {Q : Measure Ω} [IsFiniteMeasure Q] {D θ : Ω → ℝ} {s₀ t : ℝ}
    (hD : Measurable D) (hθ : Measurable θ) (hint : Integrable D Q)
    (hmean : ∫ ω in {ω | t < θ ω}, D ω ∂Q = s₀ * Q.real {ω | t < θ ω}) :
    (fun ω ↦ if θ ω ≤ t then D ω else s₀) =ᵐ[Q] Q[D | revealedSpace θ t] := by
  have hU : MeasurableSet {ω | t < θ ω} := measurableSet_lt measurable_const hθ
  have hM : Integrable (fun ω ↦ if θ ω ≤ t then D ω else s₀) Q :=
    .piecewise (measurableSet_le hθ measurable_const).nullMeasurableSet hint.integrableOn
      (integrable_const s₀).integrableOn
  refine ae_eq_condExp_of_forall_setIntegral_eq (revealedSpace_le θ t) hint
    (fun _ _ _ ↦ hM.integrableOn) (fun A hA _ ↦ ?_)
    (measurable_revealedSpace_ite hD hθ s₀ t).stronglyMeasurable.aestronglyMeasurable
  -- the part of `A` in `{t < θ}` is all of `{t < θ}` or empty: there `D` has the mean `s₀`
  have hAU : ∫ ω in A ∩ {ω | t < θ ω}, D ω ∂Q = ∫ _ in A ∩ {ω | t < θ ω}, s₀ ∂Q := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    rcases hA.2 with h | h
    · rwa [Set.inter_eq_right.2 h]
    · simp [h.inter_eq]
  calc ∫ ω in A, (if θ ω ≤ t then D ω else s₀) ∂Q
      = ∫ ω in A ∩ {ω | t < θ ω}, (if θ ω ≤ t then D ω else s₀) ∂Q
        + ∫ ω in A \ {ω | t < θ ω}, (if θ ω ≤ t then D ω else s₀) ∂Q :=
        (integral_inter_add_sdiff hU hM.integrableOn).symm
    _ = ∫ ω in A ∩ {ω | t < θ ω}, D ω ∂Q + ∫ ω in A \ {ω | t < θ ω}, D ω ∂Q := by
        rw [hAU, setIntegral_congr_fun (hA.1.inter hU) fun ω hω ↦ ite_eq_right (not_le.2 hω.2),
          setIntegral_congr_fun (hA.1.diff hU) fun ω hω ↦ ite_eq_left (not_lt.1 hω.2)]
    _ = ∫ ω in A, D ω ∂Q := integral_inter_add_sdiff hU hint.integrableOn

/-- **Before its revelation the frozen value is the quote.** For `t ≤ s`, the function equal to
`D` on `{θ ≤ t}` and to `s₀` on `{t < θ}` integrates to `s₀ Q{s < θ}` over the event `{s < θ}`. -/
theorem setIntegral_ite_of_le {Q : Measure Ω} {D θ : Ω → ℝ} (hθ : Measurable θ) {s₀ s t : ℝ}
    (hts : t ≤ s) :
    ∫ ω in {ω | s < θ ω}, (if θ ω ≤ t then D ω else s₀) ∂Q = s₀ * Q.real {ω | s < θ ω} := by
  rw [setIntegral_congr_fun (measurableSet_lt measurable_const hθ) fun ω (hω : s < θ ω) ↦
      ite_eq_right (not_le.2 (hts.trans_lt hω)), setIntegral_const, smul_eq_mul, mul_comm]

/-- The event `{s < θ}` is the union of `{s < θ ≤ t}` and `{t < θ}`, for `s ≤ t`: their masses
add. -/
theorem measureReal_setOf_lt_eq_add {Q : Measure Ω} [IsFiniteMeasure Q] {θ : Ω → ℝ}
    (hθ : Measurable θ) {s t : ℝ} (hst : s ≤ t) :
    Q.real {ω | s < θ ω} = Q.real {ω | s < θ ω ∧ θ ω ≤ t} + Q.real {ω | t < θ ω} := by
  have hdisj : Disjoint {ω | s < θ ω ∧ θ ω ≤ t} {ω | t < θ ω} :=
    Set.disjoint_left.2 fun ω h1 h2 ↦ h1.2.not_gt h2
  rw [← measureReal_union hdisj (measurableSet_lt measurable_const hθ)]
  exact congrArg Q.real (congrArg (θ ⁻¹' ·) (Set.Ioc_union_Ioi_eq_Ioi hst)).symm

/-- **The frozen value over an event of late revelation.** For `s ≤ t` and a measure `Q` for
which the function equal to `D` on `{θ ≤ t}` and to `s₀` on `{t < θ}` is integrable, its integral
over `{s < θ}` is the integral of `D` over `{s < θ ≤ t}` plus `s₀ Q{t < θ}`. -/
theorem setIntegral_ite_of_ge {Q : Measure Ω} {D θ : Ω → ℝ} (hθ : Measurable θ) {s₀ s t : ℝ}
    (hst : s ≤ t) (hint : Integrable (fun ω ↦ if θ ω ≤ t then D ω else s₀) Q) :
    ∫ ω in {ω | s < θ ω}, (if θ ω ≤ t then D ω else s₀) ∂Q
      = ∫ ω in {ω | s < θ ω ∧ θ ω ≤ t}, D ω ∂Q + s₀ * Q.real {ω | t < θ ω} := by
  have hL : MeasurableSet {ω | s < θ ω ∧ θ ω ≤ t} :=
    (measurableSet_lt measurable_const hθ).inter (measurableSet_le hθ measurable_const)
  have hdisj : Disjoint {ω | s < θ ω ∧ θ ω ≤ t} {ω | t < θ ω} :=
    Set.disjoint_left.2 fun ω h1 h2 ↦ h1.2.not_gt h2
  have hsplit : {ω | s < θ ω} = {ω | s < θ ω ∧ θ ω ≤ t} ∪ {ω | t < θ ω} :=
    (congrArg (θ ⁻¹' ·) (Set.Ioc_union_Ioi_eq_Ioi hst)).symm
  rw [hsplit, setIntegral_union hdisj (measurableSet_lt measurable_const hθ) hint.integrableOn
      hint.integrableOn, setIntegral_ite_of_le hθ (le_refl t)]
  exact congrArg (· + _) (setIntegral_congr_fun hL fun ω (hω : s < θ ω ∧ θ ω ≤ t) ↦
    ite_eq_left hω.2)

/-! ### The market -/

/-- **The market of a value revealed at a random time**: one asset, whose discounted price is the
quote `s₀` before the time `θ` and the discounted value `D` from `θ` on, so that the asset is
`e^{rt} s₀` on `{t < θ}` and `e^{rt} D` on `{θ ≤ t}`; the money market `e^{rt}` as numéraire, the
information of the revelation (`revealedFiltration`) and the reference measure `P`. -/
noncomputable def revealed (P : Measure Ω) {D θ : Ω → ℝ} (hD : Measurable D) (hθ : Measurable θ)
    (s₀ r : ℝ) : Market Unit Ω where
  P := P
  𝓕 := revealedFiltration θ
  asset _ t ω := Real.exp (r * t) * (if θ ω ≤ t then D ω else s₀)
  numeraire t _ := Real.exp (r * t)
  numeraire_pos _ _ := Real.exp_pos _
  asset_adapted _ t := ((measurable_revealedSpace_ite hD hθ s₀ t).const_mul _).stronglyMeasurable
  numeraire_adapted _ := stronglyMeasurable_const

section Revealed

variable {P : Measure Ω} {D θ : Ω → ℝ} {hD : Measurable D} {hθ : Measurable θ} {s₀ r : ℝ}

/-- The revealed market is the money market at the rate `r`: the numéraire is the bank account
`e^{rt}`. -/
theorem isMoneyMarket_revealed : (revealed P hD hθ s₀ r).IsMoneyMarket r :=
  ⟨fun _ _ ↦ rfl⟩

/-- The asset of the revealed market from the revelation on is `e^{rt} D`. -/
theorem asset_revealed_of_le {ω : Ω} {t : ℝ≥0} (h : θ ω ≤ t) :
    (revealed P hD hθ s₀ r).asset () t ω = Real.exp (r * t) * D ω :=
  congrArg (Real.exp (r * t) * ·) (ite_eq_left h)

/-- The asset of the revealed market before the revelation is the quote `e^{rt} s₀`. -/
theorem asset_revealed_of_lt {ω : Ω} {t : ℝ≥0} (h : t < θ ω) :
    (revealed P hD hθ s₀ r).asset () t ω = Real.exp (r * t) * s₀ :=
  congrArg (Real.exp (r * t) * ·) (ite_eq_right (not_le.2 h))

/-- **The revealed asset starts at the quote** where the value is revealed after time `0`. -/
theorem asset_revealed_zero_of_pos {ω : Ω} (h : 0 < θ ω) :
    (revealed P hD hθ s₀ r).asset () 0 ω = s₀ := by
  rw [asset_revealed_of_lt (t := 0) (by simpa using h), NNReal.coe_zero, mul_zero,
    Real.exp_zero, one_mul]

/-- **The revealed asset is nonnegative** in a scenario where the value is, for a nonnegative
quote. -/
theorem asset_revealed_nonneg {t : ℝ≥0} {ω : Ω} (hDω : 0 ≤ D ω) (hs₀ : 0 ≤ s₀) :
    0 ≤ (revealed P hD hθ s₀ r).asset () t ω :=
  mul_nonneg (Real.exp_pos _).le (ite_nonneg hDω hs₀)

/-- The deflated asset of the revealed market is `D` from the revelation on and `s₀` before. -/
theorem deflated_revealed (i : Unit) (t : ℝ≥0) :
    (revealed P hD hθ s₀ r).deflated i t = fun ω ↦ if θ ω ≤ t then D ω else s₀ :=
  funext fun _ ↦ mul_div_cancel_left₀ _ (Real.exp_pos _).ne'

/-- **The deflated asset of the revealed market is a martingale.** If `D` is integrable for a
finite measure `Q` and `∫_{t<θ} D dQ = s₀ Q{t < θ}` for every `t ≥ 0`, the deflated asset is a
`Q`-martingale for the information of the revelation: at each date it is almost surely the
conditional expectation of `D` (`ae_eq_condExp_revealedSpace`), and the conditional expectations
of `D` form a martingale (`martingale_condExp`). -/
theorem martingale_deflated_revealed {Q : Measure Ω} [IsFiniteMeasure Q] (hint : Integrable D Q)
    (hmean : ∀ t : ℝ≥0, ∫ ω in {ω | (t : ℝ) < θ ω}, D ω ∂Q = s₀ * Q.real {ω | (t : ℝ) < θ ω})
    (i : Unit) : Martingale ((revealed P hD hθ s₀ r).deflated i) (revealedFiltration θ) Q :=
  (martingale_condExp D (revealedFiltration θ) Q).congr_ae
    ((revealed P hD hθ s₀ r).stronglyAdapted_deflated i) fun t ↦
      (ae_eq_condExp_revealedSpace hD hθ hint (hmean t)).symm.trans
        (.of_eq (deflated_revealed i t).symm)

/-- **A pricing measure of the revealed market.** A probability measure `Q` equivalent to `P`,
for which `D` is integrable and `∫_{t<θ} D dQ = s₀ Q{t < θ}` for every `t ≥ 0`, prices the
revealed market up to every horizon `T`: the deflated asset is a `Q`-martingale
(`martingale_deflated_revealed`), and a martingale frozen at `T` is one. -/
theorem isPricingMeasure_revealed {Q : Measure Ω} [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (hPQ : P ≪ Q) (hint : Integrable D Q)
    (hmean : ∀ t : ℝ≥0, ∫ ω in {ω | (t : ℝ) < θ ω}, D ω ∂Q = s₀ * Q.real {ω | (t : ℝ) < θ ω})
    (T : ℝ≥0) : (revealed P hD hθ s₀ r).IsPricingMeasure T Q :=
  .of_isEquivProbMeasure ⟨inferInstance, hQP, hPQ⟩ fun i ↦
    martingale_min_of_martingale (martingale_deflated_revealed hint hmean i) T

/-- **A pricing measure of the revealed market has the quoted mean.** If `Q` prices the revealed
market up to every horizon and `D` is `Q`-integrable, then `∫_{t<θ} D dQ = s₀ Q{t < θ}` for every
`t ≥ 0`. The event `{t < θ}` is known at `t` and the deflated asset frozen at a date `n ≥ t` is a
martingale, so its integral over `{t < θ}` at the date `n` is `s₀ Q{t < θ}`; and it tends to `D`
as `n → ∞`, dominated by `|D| + |s₀|`. This is the converse of `isPricingMeasure_revealed`.
Without the integrability of `D` the martingale property gives the identity on the events
`{s < θ ≤ t}` (`setIntegral_Ioc_eq_of_isPricingMeasure_revealed`). The integrability is a
consequence when the negative part of `D` is integrable, for instance for a nonnegative value
(`integrable_of_isPricingMeasure_revealed_of_negPart`); in general it is not
(`exists_isPricingMeasure_revealed_not_integrable`, `Pricing/RevealedMarketNotIntegrable.lean`). -/
theorem integral_eq_of_isPricingMeasure_revealed {Q : Measure Ω}
    (hQ : ∀ T, (revealed P hD hθ s₀ r).IsPricingMeasure T Q) (hint : Integrable D Q) (t : ℝ≥0) :
    ∫ ω in {ω | (t : ℝ) < θ ω}, D ω ∂Q = s₀ * Q.real {ω | (t : ℝ) < θ ω} := by
  have := (hQ 0).isProb
  have hU : MeasurableSet {ω | (t : ℝ) < θ ω} := measurableSet_lt measurable_const hθ
  -- at every date `n ≥ t`, the deflated asset has the integral of the quote over `{t < θ}`
  have hconst : ∀ᶠ n : ℕ in Filter.atTop,
      ∫ ω in {ω | (t : ℝ) < θ ω}, (if θ ω ≤ (n : ℝ) then D ω else s₀) ∂Q
        = s₀ * Q.real {ω | (t : ℝ) < θ ω} := by
    filter_upwards [Filter.eventually_ge_atTop ⌈t⌉₊] with n hn
    have htn : t ≤ (n : ℝ≥0) := (Nat.le_ceil t).trans (Nat.cast_le.2 hn)
    have h := ((hQ n).martingale ()).setIntegral_eq htn (s := {ω | (t : ℝ) < θ ω})
      (measurableSet_revealedSpace_iff.2 ⟨hU, .inl subset_rfl⟩)
    simp only [min_eq_left htn, min_self, deflated_revealed, NNReal.coe_natCast] at h
    rw [← h, setIntegral_ite_of_le hθ le_rfl]
  -- and it tends to the integral of `D`
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_integral_of_dominated_convergence (fun ω ↦ |D ω| + |s₀|) (fun n ↦ ?_)
      (hint.abs.add (integrable_const _)).integrableOn (fun n ↦ .of_forall fun ω ↦ ?_)
      (.of_forall fun ω ↦ tendsto_atTop_of_eventually_const (i₀ := ⌈θ ω⌉₊) fun n hn ↦
        ite_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))))
    tendsto_const_nhds hconst
  · exact (Measurable.ite (measurableSet_le hθ measurable_const) hD
      measurable_const).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    split_ifs
    exacts [le_add_of_nonneg_right (abs_nonneg s₀), le_add_of_nonneg_left (abs_nonneg (D ω))]

/-- **A measure that prices the revealed market at every horizon is equivalent to the reference
measure**, on the whole σ-algebra: it has the same null events as `P` among the events known at
each date, and every measurable event is a countable union of such events
(`absolutelyContinuous_of_forall_trim_revealedSpace`). So the equivalence asked by
`isPricingMeasure_revealed` is necessary. -/
theorem isEquivProbMeasure_of_forall_isPricingMeasure_revealed {Q : Measure Ω}
    (hQ : ∀ T, (revealed P hD hθ s₀ r).IsPricingMeasure T Q) : IsEquivProbMeasure P Q :=
  ⟨(hQ 0).isProb, absolutelyContinuous_of_forall_trim_revealedSpace hθ fun T ↦ (hQ T).ac,
    absolutelyContinuous_of_forall_trim_revealedSpace hθ fun T ↦ (hQ T).ac'⟩

/-- **The pricing measures of the revealed market.** For a measure `Q` for which `D` is
integrable, `Q` prices the revealed market up to every horizon if and only if it is a probability
measure equivalent to `P` and the quote is the mean of `D` over each event on which nothing is
revealed yet: `∫_{t<θ} D dQ = s₀ Q{t < θ}` for every `t ≥ 0`. -/
theorem forall_isPricingMeasure_revealed_iff {Q : Measure Ω} (hint : Integrable D Q) :
    (∀ T, (revealed P hD hθ s₀ r).IsPricingMeasure T Q) ↔
      IsEquivProbMeasure P Q ∧
        ∀ t : ℝ≥0, ∫ ω in {ω | (t : ℝ) < θ ω}, D ω ∂Q = s₀ * Q.real {ω | (t : ℝ) < θ ω} :=
  ⟨fun hQ ↦ ⟨isEquivProbMeasure_of_forall_isPricingMeasure_revealed hQ,
      integral_eq_of_isPricingMeasure_revealed hQ hint⟩,
    fun ⟨hQP, hmean⟩ ↦ haveI := hQP.isProb
      isPricingMeasure_revealed hQP.ac hQP.ac' hint hmean⟩

/-! ### Without the integrability of the value -/

/-- **A pricing measure of the revealed market up to a horizon, read on the events
`{t < θ ≤ T}`.** Let `Q` be a probability measure with the same null events as `P` among the
events known at `T`: `Q` and `P`, restricted to those events, are mutually absolutely continuous
(`absolutelyContinuous_trim_revealedSpace_iff` says what that asks). If `D` is `Q`-integrable on
the event `{θ ≤ T}` and has the quoted mean on every event on which it is revealed between a date
and the horizon, `∫_{t<θ≤T} D dQ = s₀ Q{t < θ ≤ T}` for `0 ≤ t ≤ T`, then `Q` prices the revealed
market up to `T`. Nothing is asked of `D` on `{T < θ}`, nor of `Q` on the events not known at
`T`. Up to `T` the market is that of the value frozen at `T`, equal to `D` where it is revealed by
`T` and to the quote elsewhere, which is integrable and has the quoted mean over every `{t < θ}`,
so that its deflated asset is a martingale (`martingale_deflated_revealed`); a pricing measure up
to `T` reads nothing else (`IsPricingMeasure.congr`). -/
theorem isPricingMeasure_revealed_of_integrableOn {Q : Measure Ω} [IsProbabilityMeasure Q]
    {T : ℝ≥0} (hQP : Q.trim (revealedSpace_le θ T) ≪ P.trim (revealedSpace_le θ T))
    (hPQ : P.trim (revealedSpace_le θ T) ≪ Q.trim (revealedSpace_le θ T))
    (hint : IntegrableOn D {ω | θ ω ≤ T} Q)
    (hmean : ∀ t ≤ T, ∫ ω in {ω | (t : ℝ) < θ ω ∧ θ ω ≤ T}, D ω ∂Q
      = s₀ * Q.real {ω | (t : ℝ) < θ ω ∧ θ ω ≤ T}) :
    (revealed P hD hθ s₀ r).IsPricingMeasure T Q := by
  have hD' : Measurable fun ω ↦ if θ ω ≤ T then D ω else s₀ :=
    .ite (measurableSet_le hθ measurable_const) hD measurable_const
  have hint' : Integrable (fun ω ↦ if θ ω ≤ T then D ω else s₀) Q :=
    .piecewise (measurableSet_le hθ measurable_const).nullMeasurableSet hint
      (integrable_const s₀).integrableOn
  refine (show (revealed P hD' hθ s₀ r).IsPricingMeasure T Q from
      ⟨inferInstance, hQP, hPQ, fun i ↦ martingale_min_of_martingale
        (martingale_deflated_revealed hint' (fun t ↦ ?_) i) T⟩).congr rfl rfl
    fun i t ht ↦ funext fun ω ↦ ?_
  · -- the frozen value has the quoted mean over `{t < θ}`
    rcases le_or_gt t T with htT | htT
    · rw [setIntegral_ite_of_ge hθ (NNReal.coe_le_coe.2 htT) hint', hmean t htT, ← mul_add,
        ← measureReal_setOf_lt_eq_add hθ (NNReal.coe_le_coe.2 htT)]
    · exact setIntegral_ite_of_le hθ (NNReal.coe_le_coe.2 htT.le)
  · -- up to `T` the two deflated assets agree
    simp only [deflated_revealed]
    by_cases h : θ ω ≤ t
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (h.trans (NNReal.coe_le_coe.2 ht))]
    · rw [ite_eq_right h, ite_eq_right h]

/-- Under a pricing measure up to `T`, the deflated asset at a date `t ≤ T`, equal to `D` on
`{θ ≤ t}` and to the quote on `{t < θ}`, is integrable. -/
theorem integrable_ite_of_isPricingMeasure_revealed {Q : Measure Ω} {T : ℝ≥0}
    (hQ : (revealed P hD hθ s₀ r).IsPricingMeasure T Q) {t : ℝ≥0} (ht : t ≤ T) :
    Integrable (fun ω ↦ if θ ω ≤ t then D ω else s₀) Q := by
  simpa only [min_eq_left ht, deflated_revealed] using (hQ.martingale ()).integrable t

/-- **Under a pricing measure up to `T` the value is integrable where it is revealed by a date
`t ≤ T`**: the deflated asset at `t` is integrable, and it is `D` on `{θ ≤ t}`. -/
theorem integrableOn_of_isPricingMeasure_revealed {Q : Measure Ω} {T : ℝ≥0}
    (hQ : (revealed P hD hθ s₀ r).IsPricingMeasure T Q) {t : ℝ≥0} (ht : t ≤ T) :
    IntegrableOn D {ω | θ ω ≤ t} Q :=
  (integrable_ite_of_isPricingMeasure_revealed hQ ht).integrableOn.congr_fun
    (fun _ hω ↦ ite_eq_left hω) (measurableSet_le hθ measurable_const)

/-- **Under a pricing measure up to `T` the value has the quoted mean where it is revealed between
two dates**: `∫_{s<θ≤t} D dQ = s₀ Q{s < θ ≤ t}` for `0 ≤ s ≤ t ≤ T`. The event `{s < θ}` is known
at `s`, and over it the deflated asset has the same integral at `s`, where it is the quote, and at
`t`, where it is `D` on `{s < θ ≤ t}` and the quote on `{t < θ}`. No integrability of `D` is
assumed. -/
theorem setIntegral_Ioc_eq_of_isPricingMeasure_revealed {Q : Measure Ω} {T : ℝ≥0}
    (hQ : (revealed P hD hθ s₀ r).IsPricingMeasure T Q) {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) :
    ∫ ω in {ω | (s : ℝ) < θ ω ∧ θ ω ≤ t}, D ω ∂Q
      = s₀ * Q.real {ω | (s : ℝ) < θ ω ∧ θ ω ≤ t} := by
  have := hQ.isProb
  have h := (hQ.martingale ()).setIntegral_eq hst (s := {ω | (s : ℝ) < θ ω})
    (measurableSet_revealedSpace_iff.2 ⟨measurableSet_lt measurable_const hθ, .inl subset_rfl⟩)
  simp only [min_eq_left (hst.trans ht), min_eq_left ht, deflated_revealed] at h
  rw [setIntegral_ite_of_le hθ le_rfl, setIntegral_ite_of_ge hθ (NNReal.coe_le_coe.2 hst)
    (integrable_ite_of_isPricingMeasure_revealed hQ ht),
    measureReal_setOf_lt_eq_add hθ (NNReal.coe_le_coe.2 hst)] at h
  linarith

/-- **The pricing measures of the revealed market up to a horizon.** A measure `Q` prices the
revealed market up to `T` if and only if it is a probability measure with the same null events
as `P` among the events known at `T` (`Q` and `P`, restricted to those events, are mutually
absolutely continuous), `D` is `Q`-integrable on `{θ ≤ T}`, and `D` has the quoted mean on every
event on which it is revealed between a date and the horizon:
`∫_{t<θ≤T} D dQ = s₀ Q{t < θ ≤ T}` for `0 ≤ t ≤ T`. Nothing is assumed of `Q`, and no
integrability of `D`. The condition on the null events is that of `Market.IsPricingMeasure`;
`absolutelyContinuous_trim_revealedSpace_iff` reads it on `{θ ≤ T}` and on `{T < θ}`. When `D` is
integrable, the conditions at every horizon amount to those of
`forall_isPricingMeasure_revealed_iff`, by the two equivalences. -/
theorem isPricingMeasure_revealed_iff {Q : Measure Ω} {T : ℝ≥0} :
    (revealed P hD hθ s₀ r).IsPricingMeasure T Q ↔
      IsProbabilityMeasure Q ∧
        Q.trim (revealedSpace_le θ T) ≪ P.trim (revealedSpace_le θ T) ∧
        P.trim (revealedSpace_le θ T) ≪ Q.trim (revealedSpace_le θ T) ∧
        IntegrableOn D {ω | θ ω ≤ T} Q ∧
        ∀ t ≤ T, ∫ ω in {ω | (t : ℝ) < θ ω ∧ θ ω ≤ T}, D ω ∂Q
          = s₀ * Q.real {ω | (t : ℝ) < θ ω ∧ θ ω ≤ T} :=
  ⟨fun hQ ↦ ⟨hQ.isProb, hQ.ac, hQ.ac', integrableOn_of_isPricingMeasure_revealed hQ le_rfl,
      fun _ ht ↦ setIntegral_Ioc_eq_of_isPricingMeasure_revealed hQ ht le_rfl⟩,
    fun ⟨hQ, hQP, hPQ, hint, hmean⟩ ↦ haveI := hQ
      isPricingMeasure_revealed_of_integrableOn hQP hPQ hint hmean⟩

/-- **Under a measure that prices the market at every horizon, the value is integrable as soon as
its negative part is.** If `Q` prices the revealed market up to every horizon and `max (−D) 0` is
`Q`-integrable, then `D` is `Q`-integrable. The integral of `D` over `{θ ≤ n}` is its integral
over `{θ ≤ 0}` plus `s₀ Q{0 < θ ≤ n}` (`setIntegral_Ioc_eq_of_isPricingMeasure_revealed`), bounded
in `n`; so the integrals of the positive part over these events are bounded, and the events
exhaust the space. The hypothesis on the negative part cannot be dropped: a measure can price the
market at every horizon with a value that is not integrable
(`exists_isPricingMeasure_revealed_not_integrable`, `Pricing/RevealedMarketNotIntegrable.lean`). -/
theorem integrable_of_isPricingMeasure_revealed_of_negPart {Q : Measure Ω}
    (hQ : ∀ T, (revealed P hD hθ s₀ r).IsPricingMeasure T Q)
    (hneg : Integrable (fun ω ↦ max (-D ω) 0) Q) : Integrable D Q := by
  have := (hQ 0).isProb
  have hfi (n : ℕ) : IntegrableOn D {ω | θ ω ≤ (n : ℝ)} Q := by
    simpa only [NNReal.coe_natCast] using integrableOn_of_isPricingMeasure_revealed (hQ n) le_rfl
  -- the integral of `D` over `{θ ≤ n}` is bounded in `n`
  have hbound (n : ℕ) :
      ∫ ω in {ω | θ ω ≤ (n : ℝ)}, D ω ∂Q ≤ ∫ ω in {ω | θ ω ≤ 0}, D ω ∂Q + |s₀| := by
    have hsplit : {ω | θ ω ≤ (n : ℝ)} = {ω | θ ω ≤ 0} ∪ {ω | (0 : ℝ) < θ ω ∧ θ ω ≤ n} :=
      (congrArg (θ ⁻¹' ·) (Set.Iic_union_Ioc_eq_Iic (Nat.cast_nonneg n))).symm
    have hdisj : Disjoint {ω | θ ω ≤ 0} {ω | (0 : ℝ) < θ ω ∧ θ ω ≤ n} :=
      Set.disjoint_left.2 fun ω h h' ↦ h.not_gt h'.1
    obtain ⟨h0, h1⟩ := integrableOn_union.1 (hsplit ▸ hfi n)
    have hmean := setIntegral_Ioc_eq_of_isPricingMeasure_revealed (hQ n)
      (zero_le (a := (n : ℝ≥0))) le_rfl
    simp only [NNReal.coe_zero, NNReal.coe_natCast] at hmean
    rw [hsplit, setIntegral_union hdisj
      ((measurableSet_lt measurable_const hθ).inter (measurableSet_le hθ measurable_const)) h0 h1,
      hmean]
    gcongr
    exact (mul_le_mul_of_nonneg_right (le_abs_self s₀) measureReal_nonneg).trans
      (mul_le_of_le_one_right (abs_nonneg s₀) measureReal_le_one)
  -- so the positive part is integrable: its integrals over the exhausting events are bounded
  have hcov : AECover Q Filter.atTop fun n : ℕ ↦ {ω | θ ω ≤ (n : ℝ)} :=
    ⟨.of_forall fun ω ↦ (Filter.eventually_ge_atTop ⌈θ ω⌉₊).mono fun n hn ↦
      (Nat.le_ceil _).trans (Nat.cast_le.2 hn), fun n ↦ measurableSet_le hθ measurable_const⟩
  have hpos : Integrable (fun ω ↦ max (D ω) 0) Q := by
    refine hcov.integrable_of_integral_bounded_of_nonneg_ae
      (∫ ω in {ω | θ ω ≤ 0}, D ω ∂Q + |s₀| + ∫ ω, max (-D ω) 0 ∂Q) (fun n ↦ (hfi n).pos_part)
      (.of_forall fun ω ↦ le_max_right _ _) (.of_forall fun n ↦ ?_)
    have e (ω : Ω) : max (D ω) 0 = D ω + max (-D ω) 0 := by
      linarith [max_zero_sub_max_neg_zero_eq_self (D ω)]
    simp only [e]
    rw [integral_add (hfi n) hneg.integrableOn]
    exact add_le_add (hbound n)
      (setIntegral_le_integral hneg (.of_forall fun ω ↦ le_max_right _ _))
  exact (hpos.sub hneg).congr (.of_forall fun ω ↦ max_zero_sub_max_neg_zero_eq_self (D ω))

/-- **A nonnegative value is integrable under a measure that prices the market at every
horizon**: its negative part vanishes (`integrable_of_isPricingMeasure_revealed_of_negPart`). -/
theorem integrable_of_isPricingMeasure_revealed_of_nonneg {Q : Measure Ω}
    (hQ : ∀ T, (revealed P hD hθ s₀ r).IsPricingMeasure T Q) (hnn : 0 ≤ᵐ[Q] D) :
    Integrable D Q :=
  integrable_of_isPricingMeasure_revealed_of_negPart hQ <|
    (integrable_zero Ω ℝ Q).congr (hnn.mono fun _ h ↦ (max_eq_right (neg_nonpos.2 h)).symm)

/-- **The pricing measures of a nonnegative revealed value.** For a measure `Q` with `D ≥ 0`
`Q`-almost surely, `Q` prices the revealed market up to every horizon if and only if it is a
probability measure equivalent to `P`, `D` is `Q`-integrable and `∫_{t<θ} D dQ = s₀ Q{t < θ}` for
every `t ≥ 0`: for such a value the integrability is part of the conclusion
(`integrable_of_isPricingMeasure_revealed_of_nonneg`). -/
theorem forall_isPricingMeasure_revealed_iff_of_nonneg {Q : Measure Ω} (hnn : 0 ≤ᵐ[Q] D) :
    (∀ T, (revealed P hD hθ s₀ r).IsPricingMeasure T Q) ↔
      IsEquivProbMeasure P Q ∧ Integrable D Q ∧
        ∀ t : ℝ≥0, ∫ ω in {ω | (t : ℝ) < θ ω}, D ω ∂Q = s₀ * Q.real {ω | (t : ℝ) < θ ω} :=
  ⟨fun hQ ↦
    have h := integrable_of_isPricingMeasure_revealed_of_nonneg hQ hnn
    ⟨isEquivProbMeasure_of_forall_isPricingMeasure_revealed hQ, h,
      integral_eq_of_isPricingMeasure_revealed hQ h⟩,
    fun ⟨hQP, h, hmean⟩ ↦ haveI := hQP.isProb
      isPricingMeasure_revealed hQP.ac hQP.ac' h hmean⟩

end Revealed

/-! ### A value revealed at an independent time -/

/-- **A value revealed at an independent time.** On a product space take a value `X` of the first
coordinate, integrable for the probability measure `μ`, reveal it at a time `g` of the second
coordinate, which has the probability measure `ν`, and quote it at its mean `𝔼_μ[X]` before. The
product measure `μ ⊗ ν` prices this market up to every horizon: by Fubini, the integral of `X` of
the first coordinate over the event `{t < g}` of the second is `𝔼_μ[X] · ν {u | t < g u}`. Here
`μ` is the measure under which the value is drawn, not the law of `X`. -/
theorem isPricingMeasure_revealed_prod {Ω' : Type*} [MeasurableSpace Ω'] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ν : Measure Ω') [IsProbabilityMeasure ν] {X : Ω → ℝ}
    (hX : Measurable X) (hint : Integrable X μ) {g : Ω' → ℝ} (hg : Measurable g) (r : ℝ)
    (T : ℝ≥0) :
    (revealed (μ.prod ν) (D := fun ω ↦ X ω.1) (θ := fun ω ↦ g ω.2) (hX.comp measurable_fst)
      (hg.comp measurable_snd) (∫ x, X x ∂μ) r).IsPricingMeasure T (μ.prod ν) := by
  refine isPricingMeasure_revealed .rfl .rfl (hint.comp_fst ν) (fun t ↦ ?_) T
  have hset : {ω : Ω × Ω' | (t : ℝ) < g ω.2} = Set.univ ×ˢ (g ⁻¹' Set.Ioi (t : ℝ)) := by
    ext; simp
  rw [hset, measureReal_prod_prod, probReal_univ, one_mul, ← Measure.prod_restrict,
    Measure.restrict_univ, integral_fun_fst, measureReal_restrict_apply_univ, smul_eq_mul,
    mul_comm]

/-- **The law of the asset once the value is revealed.** On a product space, let a value `X` of
the first coordinate be revealed at a time `g` of the second coordinate, with `g ≤ T` `ν`-almost
surely. Then the asset at `T` has, under `μ ⊗ ν`, the law of `e^{rT} X` under `μ`, whatever the
quote: at `T` the value is revealed, and the first coordinate has the law `μ`. -/
theorem map_asset_revealed_prod {Ω' : Type*} [MeasurableSpace Ω'] (μ : Measure Ω)
    (ν : Measure Ω') [IsProbabilityMeasure ν] {X : Ω → ℝ} (hX : Measurable X) {g : Ω' → ℝ}
    (hg : Measurable g) (s₀ r : ℝ) {T : ℝ≥0} (hgT : ∀ᵐ u ∂ν, g u ≤ T) :
    (μ.prod ν).map ((revealed (μ.prod ν) (D := fun ω ↦ X ω.1) (θ := fun ω ↦ g ω.2)
      (hX.comp measurable_fst) (hg.comp measurable_snd) s₀ r).asset () T)
      = μ.map fun x ↦ Real.exp (r * T) * X x := by
  refine (Measure.map_congr (g := fun ω ↦ Real.exp (r * T) * X ω.1) ?_).trans
    ((Measure.map_map (hX.const_mul _) measurable_fst).symm.trans
      (congrArg (Measure.map _) measurePreserving_fst.map_eq))
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hgT] with ω hω
  exact asset_revealed_of_le (ω := ω) hω

/-- **A call on a value revealed at an independent time is worth something.** On a product space,
let a value `X` of the first coordinate, `μ`-integrable, be revealed at a time `g` of the second
coordinate and quoted at its mean before. If the value is revealed by `t` with positive
probability, `ν {g ≤ t} ≠ 0`, and the asset once revealed exceeds the strike with positive
probability, `μ {K < e^{rt} X} ≠ 0`, then the call of maturity `t` struck at `K` has a positive
price under `μ ⊗ ν`: it pays a positive amount on the rectangle of the two events. -/
theorem price_europeanCall_revealed_prod_pos {Ω' : Type*} [MeasurableSpace Ω'] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ν : Measure Ω') [IsProbabilityMeasure ν] {X : Ω → ℝ}
    (hX : Measurable X) (hint : Integrable X μ) {g : Ω' → ℝ} (hg : Measurable g) (r : ℝ)
    {t : ℝ≥0} {K : ℝ} (hK : μ {x | K < Real.exp (r * t) * X x} ≠ 0)
    (ht : ν {u | g u ≤ t} ≠ 0) :
    0 < (revealed (μ.prod ν) (D := fun ω ↦ X ω.1) (θ := fun ω ↦ g ω.2) (hX.comp measurable_fst)
      (hg.comp measurable_snd) (∫ x, X x ∂μ) r).price (μ.prod ν) (europeanCall K t) := by
  have hpos : μ.prod ν ({x | K < Real.exp (r * t) * X x} ×ˢ {u | g u ≤ t}) ≠ 0 := by
    rw [Measure.prod_prod]
    exact mul_ne_zero hK ht
  rw [price_europeanCall_of_numeraire_exp isMoneyMarket_revealed]
  refine mul_pos (Real.exp_pos _) ((integral_call_pos_iff (integrable_call
    ((isPricingMeasure_revealed_prod μ ν hX hint hg r t).integrable_asset_of_numeraire_exp
      isMoneyMarket_revealed) K)).2
    (measure_pos_of_superset (fun ω hω ↦ ?_) hpos).ne')
  rw [Set.mem_ofPred_eq, asset_revealed_of_le (ω := ω) hω.2]
  exact hω.1

/-- **The market of a law**: on the plane of a value and an independent clock, the revealed market
whose value is the discounted positive part `e^{−rT} x⁺` of the first coordinate, revealed at the
time read on the second coordinate where that lies in `(0, T]` and `T` elsewhere, and quoted at
the discounted mean of `ρ`'s positive part before. For a law with a finite mean and unbounded
support it is a stock-price model at the rate `r` (`isStockPriceModel_ofLaw`), and for a law on
the nonnegative reals the law of its asset at `T` is `ρ` (`map_asset_ofLaw`). If the positive part
of `ρ` is not integrable the quote is the junk value `0`; `isStockPriceModel_ofLaw` asks the
integrability. -/
noncomputable def ofLaw (ρ : Measure ℝ) (r : ℝ) (T : ℝ≥0) : Market Unit (ℝ × ℝ) :=
  revealed (ρ.prod volume[|Set.Ioc 0 (T : ℝ)])
    (D := fun ω : ℝ × ℝ ↦ Real.exp (-(r * T)) * max ω.1 0)
    (θ := fun ω : ℝ × ℝ ↦ if ω.2 ∈ Set.Ioc 0 (T : ℝ) then ω.2 else (T : ℝ))
    (((measurable_id.max measurable_const).const_mul (Real.exp (-(r * T)))).comp measurable_fst)
    ((Measurable.ite measurableSet_Ioc measurable_id measurable_const).comp measurable_snd)
    (∫ x, Real.exp (-(r * T)) * max x 0 ∂ρ) r

/-- The time of revelation in `ofLaw` lies in `(0, T]` in every scenario. -/
private lemma ite_mem_Ioc {T : ℝ≥0} (hT : 0 < T) (u : ℝ) :
    (if u ∈ Set.Ioc 0 (T : ℝ) then u else (T : ℝ)) ∈ Set.Ioc 0 (T : ℝ) :=
  ite_mem.2 ⟨id, fun _ ↦ Set.right_mem_Ioc.2 (NNReal.coe_pos.2 hT)⟩

/-- **The asset of the market of a law starts at the quote in every scenario**: nothing is
revealed at time `0`. -/
theorem asset_ofLaw_zero (ρ : Measure ℝ) (r : ℝ) {T : ℝ≥0} (hT : 0 < T) (ω : ℝ × ℝ) :
    (ofLaw ρ r T).asset () 0 ω = ∫ x, Real.exp (-(r * T)) * max x 0 ∂ρ :=
  asset_revealed_zero_of_pos (ite_mem_Ioc hT ω.2).1

/-- **A law on the nonnegative reals is the law at `T` of the asset of its market**, under
`ρ ⊗ ν` with `ν` the uniform law on `(0, T]`. The value is revealed by `T`, and the asset at `T` is
then the positive part of the first coordinate (`map_asset_revealed_prod`), which is the
coordinate itself almost surely. -/
theorem map_asset_ofLaw (ρ : Measure ℝ) (hnn : ∀ᵐ x ∂ρ, 0 ≤ x) (r : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    (ρ.prod volume[|Set.Ioc 0 (T : ℝ)]).map ((ofLaw ρ r T).asset () T) = ρ :=
  have : IsProbabilityMeasure volume[|Set.Ioc 0 (T : ℝ)] :=
    cond_isProbabilityMeasure_of_finite (by simpa using hT.ne') measure_Ioc_lt_top.ne
  (map_asset_revealed_prod ρ _ ((measurable_id.max measurable_const).const_mul _)
    (.ite measurableSet_Ioc measurable_id measurable_const) _ r
    (.of_forall fun u ↦ (ite_mem_Ioc hT u).2)).trans
      ((Measure.map_congr (g := id) (hnn.mono fun x hx ↦
        show Real.exp (r * T) * (Real.exp (-(r * T)) * max x 0) = x by
          rw [Real.exp_neg, mul_inv_cancel_left₀ (Real.exp_pos _).ne', max_eq_left hx])).trans
        Measure.map_id)

/-- **The market of a law is a stock-price model.** For a probability law `ρ` on the line with
a finite mean and `ρ (K, ∞) ≠ 0` for every `K`, a rate `r` and a date `T > 0`, `Market.ofLaw ρ r
T` is a stock-price model at the rate `r` under `ρ ⊗ ν`, with `ν` the uniform law on `(0, T]`,
and the initial price the discounted mean of the positive part `e^{−rT} x⁺`, which is its
quote. This is the stock-price-model component of `exists_isStockPriceModel_map_asset_eq`. -/
theorem isStockPriceModel_ofLaw (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hint : Integrable (fun x : ℝ ↦ x) ρ) (hsupp : ∀ K, ρ (Set.Ioi K) ≠ 0)
    (r : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    (ofLaw ρ r T).IsStockPriceModel (ρ.prod volume[|Set.Ioc 0 (T : ℝ)]) r
      (∫ x, Real.exp (-(r * T)) * max x 0 ∂ρ) := by
  have : IsProbabilityMeasure volume[|Set.Ioc 0 (T : ℝ)] :=
    cond_isProbabilityMeasure_of_finite (by simpa using hT.ne') measure_Ioc_lt_top.ne
  have hνt (t : ℝ≥0) (ht : 0 < t) : volume[|Set.Ioc 0 (T : ℝ)] (Set.Iic (t : ℝ)) ≠ 0 := by
    rw [cond_apply measurableSet_Ioc, Set.Ioc_inter_Iic]
    simpa using ⟨hT.ne', ht.ne'⟩
  have hgm : Measurable fun u : ℝ ↦ if u ∈ Set.Ioc 0 (T : ℝ) then u else (T : ℝ) :=
    .ite measurableSet_Ioc measurable_id measurable_const
  have hXm : Measurable fun x : ℝ ↦ Real.exp (-(r * T)) * max x 0 :=
    (measurable_id.max measurable_const).const_mul _
  have hXint : Integrable (fun x : ℝ ↦ Real.exp (-(r * T)) * max x 0) ρ :=
    hint.pos_part.const_mul _
  have hx₀ : 0 < ∫ x, Real.exp (-(r * T)) * max x 0 ∂ρ := by
    rw [integral_const_mul]
    exact mul_pos (Real.exp_pos _)
      ((integral_max_zero_pos_iff hint.pos_part).2 (hsupp 0))
  refine ⟨isMoneyMarket_revealed,
    isPricingMeasure_revealed_prod ρ volume[|Set.Ioc 0 (T : ℝ)] hXm hXint hgm r,
    .of_forall (asset_ofLaw_zero ρ r hT),
    fun _ ω ↦ asset_revealed_nonneg
      (mul_nonneg (Real.exp_pos _).le (le_max_right ω.1 0)) hx₀.le,
    -- the value is revealed by `t` with positive probability, and then exceeds any strike
    -- with positive probability
    fun t K ht ↦ price_europeanCall_revealed_prod_pos ρ _ hXm hXint hgm r
      (fun h ↦ hsupp _ (measure_mono_null
        (fun x (hx : K / (Real.exp (r * t) * Real.exp (-(r * T))) < x) ↦
          ((div_lt_iff₀' (mul_pos (Real.exp_pos _) (Real.exp_pos _))).1
            (hx.trans_le (le_max_left x 0))).trans_eq (mul_assoc _ _ _)) h))
      fun h ↦ hνt t ht ((cond_inter_self measurableSet_Ioc _ _).symm.trans
        (measure_mono_null (fun u hu ↦ (ite_eq_left hu.1).trans_le hu.2) h))⟩

/-- **Every law on the nonnegative reals with a finite mean and unbounded support is the law at
`T` of a stock price whose calls are worth something at every positive maturity.** For a
probability law `ρ` on the line with `x ≥ 0` for `ρ`-almost every `x`, a finite mean and
`ρ (K, ∞) ≠ 0` for every `K`, a rate `r` and a date `T > 0`, there are a market on the plane, a
measure `Q` and a number `x₀` such that

* the market is a stock-price model at the rate `r` with the initial price `x₀` under `Q`
  (`Market.IsStockPriceModel`, `isStockPriceModel_ofLaw`): the numéraire is `e^{rt}`, `Q` prices
  the market up to every horizon, `x₀ > 0`, the asset is nonnegative at every date and in every
  scenario, and every call of positive maturity, at every strike, has a positive price;
* the asset at time `0` is `x₀` in every scenario, not only almost surely;
* the `Q`-law of the asset at `T` is `ρ`.

The first is Gulisashvili's standing assumptions on a stock price with his class `PF_∞`, at every
real rate where his is nonnegative. The witness is the market of the law, `Market.ofLaw`, under
`ρ ⊗ ν` with `ν` the uniform law on `(0, T]` (`isStockPriceModel_ofLaw`, `asset_ofLaw_zero`,
`map_asset_ofLaw`); the statement asserts that such a market and measure exist, not their form.
Roper's converse,
`exists_market_of_isNormalizedCallPrice` (`Models/ModelFree/RoperConverse.lean`), also builds a
market from a terminal law, but a one-date one: it has no calls worth something at every maturity,
so it is not a stock-price model, which is why this market exists beside it. -/
theorem exists_isStockPriceModel_map_asset_eq (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hint : Integrable (fun x : ℝ ↦ x) ρ) (hnn : ∀ᵐ x ∂ρ, 0 ≤ x) (hsupp : ∀ K, ρ (Set.Ioi K) ≠ 0)
    (r : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    ∃ (M : Market Unit (ℝ × ℝ)) (Q : Measure (ℝ × ℝ)) (x₀ : ℝ),
      M.IsStockPriceModel Q r x₀ ∧ (∀ ω, M.asset () 0 ω = x₀) ∧ Q.map (M.asset () T) = ρ :=
  ⟨ofLaw ρ r T, ρ.prod volume[|Set.Ioc 0 (T : ℝ)], ∫ x, Real.exp (-(r * T)) * max x 0 ∂ρ,
    isStockPriceModel_ofLaw ρ hint hsupp r hT, asset_ofLaw_zero ρ r hT,
    map_asset_ofLaw ρ hnn r hT⟩

end MathFinLib.Market
