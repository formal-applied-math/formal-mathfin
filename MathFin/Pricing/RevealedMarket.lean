/-
Copyright (c) 2026 Tasqo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tasqo
-/
module

public import MathFin.Pricing.Market
public import MathFin.Probability.Laws.CallTransform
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
`n` tends to `D`, dominated by `|D| + |s₀|`. So for `Q` equivalent to the reference measure with
`D` integrable, pricing up to every horizon is the condition on the quote
(`Market.forall_isPricingMeasure_revealed_iff`).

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
addition for calls with a positive price at every positive maturity and every large strike. Every
law `ρ` on the nonnegative reals with a finite mean and unbounded support is, for every `T > 0`,
the law at `T` of the asset of a market with these properties, at every real rate
(`Market.exists_isPricingMeasure_forall_maturity`). The market of the proof is on the plane under
`ρ ⊗ ν`, with `ν` the uniform law on `(0, T]`: the positive part of the first coordinate is the
value at `T`, the time at which it is revealed is the second coordinate where that lies in
`(0, T]` and `T` elsewhere, and the quote is the discounted mean of `ρ`. So the asset starts at
the quote and is nonnegative in every scenario, not only almost surely. The call of maturity `t`
struck at `K` pays a positive amount where the value is revealed by `t` and exceeds
`K e^{r(T−t)}`, an event of probability at least `ρ (K e^{r(T−t)}, ∞) · ν (0, t] > 0`.

## Main definitions

* `Market.revealedSpace`: the events known at `t`, those that contain `{t < θ}` or miss it.
* `Market.revealedFiltration`: the information of a revelation at the time `θ`.
* `Market.revealed`: the market of a discounted value `D` revealed at `θ` and quoted at `s₀`
  before, with the money-market numéraire at the rate `r`.

## Main results

* `Market.measurableSet_revealedSpace_iff`, `Market.revealedSpace_le`,
  `Market.revealedSpace_mono`: the events known at `t`, a sub-σ-algebra that grows with `t`.
* `Market.measurable_revealedSpace_of_const_on`, `Market.measurable_revealedSpace_ite`: a
  measurable function that is constant on `{t < θ}` is known at `t`; so is the discounted price.
* `Market.ae_eq_condExp_revealedSpace`: the discounted price at `t` is the conditional expectation
  of `D` given the events known at `t`, when `∫_{t<θ} D dQ = s₀ Q{t < θ}`.
* `Market.asset_revealed_of_le`, `Market.asset_revealed_of_lt`, `Market.deflated_revealed`: the
  asset from the revelation on and before it, and the deflated asset.
* `Market.martingale_deflated_revealed`: the deflated asset is a `Q`-martingale.
* `Market.isPricingMeasure_revealed`: a probability measure equivalent to `P`, with `D` integrable
  and `∫_{t<θ} D dQ = s₀ Q{t < θ}` for every `t ≥ 0`, is a pricing measure up to every horizon.
* `Market.integral_eq_of_isPricingMeasure_revealed`,
  `Market.forall_isPricingMeasure_revealed_iff`: the converse when `D` is integrable, and the
  equivalence.
* `Market.isPricingMeasure_revealed_prod`: on a product space, a value of the first coordinate
  revealed at a time that is a measurable function of the second, and quoted at its mean, is
  priced up to every horizon by the product `μ ⊗ ν` of the measure under which the value is drawn
  and the measure of the second coordinate.
* `Market.exists_isPricingMeasure_forall_maturity`: for every `T > 0`, a law on the nonnegative
  reals with a finite mean and unbounded support is the law at `T` of the asset of a market with a
  pricing measure up to every horizon, whose asset starts at a positive constant and is
  nonnegative at every date, in every scenario, and whose calls are worth something at every
  positive maturity.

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

open MeasureTheory ProbabilityTheory MathFin.Contracts
open scoped NNReal

namespace MathFin.Market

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

/-- The asset of the revealed market from the revelation on is `e^{rt} D`. -/
theorem asset_revealed_of_le {ω : Ω} {t : ℝ≥0} (h : θ ω ≤ t) :
    (revealed P hD hθ s₀ r).asset () t ω = Real.exp (r * t) * D ω :=
  congrArg (Real.exp (r * t) * ·) (ite_eq_left h)

/-- The asset of the revealed market before the revelation is the quote `e^{rt} s₀`. -/
theorem asset_revealed_of_lt {ω : Ω} {t : ℝ≥0} (h : t < θ ω) :
    (revealed P hD hθ s₀ r).asset () t ω = Real.exp (r * t) * s₀ :=
  congrArg (Real.exp (r * t) * ·) (ite_eq_right (not_le.2 h))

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
as `n → ∞`, dominated by `|D| + |s₀|`. This is the converse of `isPricingMeasure_revealed`. The
integrability of `D` is needed for a value of either sign: the martingale property alone gives the
identity only on the events `{s < θ ≤ t}`, where `D` is integrable. For a nonnegative value it
would follow by monotone convergence, which is not proved here. -/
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
    rw [← h, setIntegral_congr_fun hU fun ω (hω : (t : ℝ) < θ ω) ↦ ite_eq_right (not_le.2 hω),
      setIntegral_const, smul_eq_mul, mul_comm]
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

/-- **The pricing measures of the revealed market.** For a probability measure `Q` equivalent to
`P` for which `D` is integrable, `Q` prices the revealed market up to every horizon if and only if
the quote is the mean of `D` over each event on which nothing is revealed yet:
`∫_{t<θ} D dQ = s₀ Q{t < θ}` for every `t ≥ 0`. -/
theorem forall_isPricingMeasure_revealed_iff {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) (hPQ : P ≪ Q) (hint : Integrable D Q) :
    (∀ T, (revealed P hD hθ s₀ r).IsPricingMeasure T Q) ↔
      ∀ t : ℝ≥0, ∫ ω in {ω | (t : ℝ) < θ ω}, D ω ∂Q = s₀ * Q.real {ω | (t : ℝ) < θ ω} :=
  ⟨fun hQ ↦ integral_eq_of_isPricingMeasure_revealed hQ hint,
    isPricingMeasure_revealed hQP hPQ hint⟩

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

/-- **Every law on the nonnegative reals with a finite mean and unbounded support is the law at
`T` of a stock price whose calls are worth something at every positive maturity.** For a
probability law `ρ` on the line with `x ≥ 0` for `ρ`-almost every `x`, a finite mean and
`ρ (K, ∞) ≠ 0` for every `K`, a rate `r` and a date `T > 0`, there are a market on the plane with
the money-market numéraire `e^{rt}` and a measure `Q` such that

* `Q` is a pricing measure up to every horizon, so the discounted asset is a `Q`-martingale;
* the asset at time `0` is a constant `x₀ > 0`, in every scenario;
* the asset is nonnegative at every date, in every scenario;
* the `Q`-law of the asset at `T` is `ρ`;
* every call of maturity `t > 0`, at every strike, has a positive price under `Q`.

The first, second, third and fifth are Gulisashvili's standing assumptions on a stock price, with
his class `PF_∞`; his rate is nonnegative, and the statement holds at every real rate. The fourth
realises `ρ`. In the proof the discounted value `e^{−rT} x⁺` of the first coordinate is revealed
at a time read on the second coordinate, independent of the value, uniform on `(0, T]` and with
values in `(0, T]` in every scenario, and quoted at the discounted mean of `ρ` before
(`isPricingMeasure_revealed_prod`). The statement asserts that such a market and measure exist,
not their form. -/
theorem exists_isPricingMeasure_forall_maturity (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hint : Integrable (fun x : ℝ ↦ x) ρ) (hnn : ∀ᵐ x ∂ρ, 0 ≤ x) (hsupp : ∀ K, ρ (Set.Ioi K) ≠ 0)
    (r : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    ∃ (M : Market Unit (ℝ × ℝ)) (Q : Measure (ℝ × ℝ)),
      (∀ t ω, M.numeraire t ω = Real.exp (r * t)) ∧ (∀ T', M.IsPricingMeasure T' Q) ∧
      (∃ x₀, 0 < x₀ ∧ ∀ ω, M.asset () 0 ω = x₀) ∧ (∀ t ω, 0 ≤ M.asset () t ω) ∧
      Q.map (M.asset () T) = ρ ∧
      ∀ (t : ℝ≥0) (K : ℝ), 0 < t → 0 < M.price Q (europeanCall K t) := by
  -- the law of the time of revelation: uniform on `(0, T]`
  have hvol : volume (Set.Ioc 0 (T : ℝ)) ≠ 0 := by simpa using hT.ne'
  have := cond_isProbabilityMeasure_of_finite hvol measure_Ioc_lt_top.ne
  have hνt (t : ℝ≥0) (ht : 0 < t) : volume[|Set.Ioc 0 (T : ℝ)] (Set.Iic (t : ℝ)) ≠ 0 := by
    rw [cond_apply measurableSet_Ioc, Set.Ioc_inter_Iic]
    simpa using ⟨hT.ne', ht.ne'⟩
  -- the time of revelation: the second coordinate where it lies in `(0, T]`, and `T` elsewhere
  obtain ⟨g, hgm, hg0, hgT, hg⟩ : ∃ g : ℝ → ℝ, Measurable g ∧ (∀ u, 0 < g u) ∧ (∀ u, g u ≤ T) ∧
      ∀ u ∈ Set.Ioc 0 (T : ℝ), g u = u :=
    ⟨fun u ↦ if u ∈ Set.Ioc 0 (T : ℝ) then u else T,
      .ite measurableSet_Ioc measurable_id measurable_const,
      fun u ↦ by dsimp only; split_ifs with h; exacts [h.1, NNReal.coe_pos.2 hT],
      fun u ↦ by dsimp only; split_ifs with h; exacts [h.2, le_rfl], fun _ h ↦ ite_eq_left h⟩
  -- the value: the positive part of the coordinate, discounted from `T`; the quote is its mean,
  -- positive because `ρ` charges `(0, ∞)`
  have hx₀ : 0 < ∫ x, Real.exp (-(r * T)) * max x 0 ∂ρ := by
    rw [integral_const_mul]
    exact mul_pos (Real.exp_pos _) ((integral_pos_iff_support_of_nonneg
      (fun x ↦ le_max_right x 0) hint.pos_part).2 (pos_iff_ne_zero.2 fun h ↦ hsupp 0
        (measure_mono_null (fun x hx ↦ (lt_max_of_lt_left (Set.mem_Ioi.1 hx)).ne') h)))
  have hQ (T' : ℝ≥0) := isPricingMeasure_revealed_prod ρ volume[|Set.Ioc 0 (T : ℝ)]
    (X := fun x ↦ Real.exp (-(r * T)) * max x 0)
    ((measurable_id.max measurable_const).const_mul _) (hint.pos_part.const_mul _) hgm r T'
  refine ⟨_, _, fun _ _ ↦ rfl, hQ, ⟨_, hx₀, fun ω ↦ ?_⟩, fun t ω ↦ ?_, ?_, fun t K ht ↦ ?_⟩
  · -- nothing is revealed at time `0`
    rw [asset_revealed_of_lt (ω := ω) (by simpa using hg0 ω.2), NNReal.coe_zero, mul_zero,
      Real.exp_zero, one_mul]
  · -- the value and the quote are nonnegative
    rcases le_or_gt (g ω.2) (t : ℝ) with h | h
    · rw [asset_revealed_of_le (ω := ω) h]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))
    · rw [asset_revealed_of_lt (ω := ω) h]
      exact mul_nonneg (Real.exp_pos _).le hx₀.le
  · -- the value is revealed by `T`, and the asset at `T` is then the positive part of the first
    -- coordinate, which is the coordinate itself almost surely
    refine (Measure.map_congr ?_).trans measurePreserving_fst.map_eq
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hnn] with ω hω
    rw [asset_revealed_of_le (ω := ω) (hgT ω.2), ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul, max_eq_left hω]
  · -- the call pays where the value is revealed by `t` and large, a rectangle of positive mass
    have hc : 0 < Real.exp (r * t) * Real.exp (-(r * T)) :=
      mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have hpos : ρ.prod volume[|Set.Ioc 0 (T : ℝ)]
        (Set.Ioi (K / (Real.exp (r * t) * Real.exp (-(r * T))))
          ×ˢ (Set.Ioc 0 (T : ℝ) ∩ Set.Iic (t : ℝ))) ≠ 0 := by
      rw [Measure.prod_prod, cond_inter_self measurableSet_Ioc]
      exact mul_ne_zero (hsupp _) (hνt t ht)
    rw [price_europeanCall_of_numeraire_exp fun _ _ ↦ rfl]
    refine mul_pos (Real.exp_pos _) ((integral_call_pos_iff
      (((hQ t).integrable_asset_of_numeraire_exp fun _ _ ↦ rfl).sub
        (integrable_const K)).pos_part).2
      (measure_pos_of_superset (fun ω hω ↦ ?_) hpos).ne')
    rw [Set.mem_ofPred_eq, asset_revealed_of_le (ω := ω) ((hg _ hω.2.1).trans_le hω.2.2),
      ← mul_assoc]
    exact (div_lt_iff₀' hc).1 (hω.1.trans_le (le_max_left _ _))

end MathFin.Market
