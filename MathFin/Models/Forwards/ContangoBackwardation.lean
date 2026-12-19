/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.Forwards.FxForwardParity
public import MathFin.Models.Forwards.TheoryOfStorage

/-!
# Contango, backwardation, basis convergence and the cost-of-carry bounds

The cost-of-carry forward of a commodity spot `S` with financing rate `r` and convenience
yield `δ` is `F(T) = S·e^{(r−δ)T}` — the library's `fxForward S r δ`, where the yield sits in
the slot of the foreign rate of covered interest parity. The forward is derived, not posited,
in that FX reading: `covered_interest_parity` gets it from `forward_price_from_no_arbitrage` and
`uncovered_interest_parity` from `expected_terminal_eq_forward`. The commodity reading is the
same formula, not a separate derivation: `δ` is a continuous multiplicative yield, whereas
`TheoryOfStorage.lean`'s convenience yield `Y` is an additive amount paid at delivery.
`continuousYieldAmount` converts one to the other (the delivery-date value
`S e^{rT}(1 − e^{−δT})` of the yield) and `storageForward_continuousYield_iff` proves that the
storage no-arbitrage forward with that additive yield is `fxForward S r δ T`. The forward is the
deterministic-rate curve; futures and forwards agree only under deterministic rates
(`thm:futures-forward-convexity` is the gap).
This module adds the qualitative market structure that formula
induces, for `S > 0`:

* **Contango** (forward above spot, a normal market): `F(T) > S ⟺ δ < r`, at any positive
  maturity; **backwardation** (forward below spot, an inverted market): `F(T) < S ⟺ r < δ`;
  at `r = δ` the forward meets the spot. The carry differential `r − δ` decides all three.
* **Term structure**: `T ↦ F(T)` is strictly increasing exactly when `r > δ` (a full-carry
  curve), strictly decreasing exactly when `r < δ`, and flat exactly when `r = δ`.
* **Basis convergence**: the basis `b(T) = S − F(T)` (the spot-minus-forward sign convention of
  Hull ch. 3 and of the issue; `TheoryOfStorage.lean`'s carry identity `F − S = C − Y` writes
  the same gap with the opposite sign) vanishes at `T = 0` and tends to `0` as `T → 0⁺`.
* **The consumption-asset bound**: without short selling, no-arbitrage enforces only the upper
  bound. In the state-price frame, if the holding claim (the terminal spot shrunk by a
  continuous storage proportion `u`) is worth at most the spot, every zero-value forward
  strike satisfies `F ≤ fxForward S₀ r (−u) T = S₀e^{(r+u)T}` (Hull eqs. 5.11–5.12, the
  proportion and present-value forms).
* **Futures prices and expected future spot prices** (Hull eq. 5.20): an asset whose expected
  return is `k` — expected terminal spot `S₀e^{kT}` — has `fxForward S₀ r (r − k) T = E[S_T]`,
  so the no-income forward sits below, above or at the expected spot exactly as `k` is above,
  below or at `r` (positive, negative or zero systematic risk).
* **The hedge basis**: a named basis `fxForwardBasis S r δ τ = S − F(τ)` at remaining
  maturity `τ`, and the decomposition of a hedger's net receipt or payment into the
  locked-in forward plus the basis at unwind (Hull ch. 3): `S₁ + (F₁ − F(t₁, T)) =
  F₁ + b(T − t₁)`, where `F(t₁, T)` is the second-maturity object `fxForward S₁ r δ (T − t₁)`.

The forward-curve facts need no hypothesis beyond `0 < S` (and `0 < T` for the pointwise
sign facts, since `F(0) = S` regardless of the rates): everything is `Real.exp`
monotonicity. The bound and the expected-spot theorems carry their market hypotheses
explicitly (state prices, the holding inequality, the expected return).

## Main definitions

* `continuousYieldAmount`: the additive delivery-date amount `S e^{rT}(1 − e^{−δT})` that a
  continuous yield `δ` is worth.
* `fxForwardBasis`: the spot-minus-forward basis `S − fxForward S r δ τ` at remaining
  maturity `τ`.
* `ExpectedReturnHyp`: the bundle saying `μ` is a probability measure under which the
  expected terminal spot is `S₀ e^{kT}`, the hypothesis of the expected-spot facts.

The other results state facts about the existing `fxForward`.

## Main results

* `storageForward_continuousYield_iff` : the storage forward with zero cost and the additive yield
  `continuousYieldAmount S r δ T` has zero value exactly at `F = fxForward S r δ T`: the bridge
  from the continuous yield to `TheoryOfStorage`'s additive one.
* `fxForward_eq_spot_iff` : `fxForward S r δ T = S ↔ r = δ` for `0 < S`, `0 < T`.
* `fxForward_contango_iff` : `S < fxForward S r δ T ↔ δ < r` for `0 < S`, `0 < T`.
* `fxForward_backwardation_iff` : `fxForward S r δ T < S ↔ r < δ` for `0 < S`, `0 < T`.
* `fxForward_strictMono_iff` : `StrictMono (fxForward S r δ) ↔ δ < r` for `0 < S`.
* `fxForward_strictAnti_iff` : `StrictAnti (fxForward S r δ) ↔ r < δ` for `0 < S`.
* `fxForward_const_iff` : the curve is flat (`∀ T, fxForward S r δ T = S`) exactly when
  `r = δ`, for `0 < S`.
* `fxForward_basis_zero` : `S − fxForward S r δ 0 = 0`.
* `fxForward_basis_tendsto_zero` : `T ↦ S − fxForward S r δ T` tends to `0` as `T → 0⁺`.
* `consumptionForwardBound` : a zero-value forward strike on a consumption asset satisfies
  `F ≤ fxForward S₀ r (−u) T`, from the one-sided holding hypothesis.
* `consumptionForwardBound_additive` : the same bound with the storage cost carried as its
  present value `U`, giving `F ≤ fxForward (S₀ + U) r 0 T = (S₀ + U)e^{rT}`.
* `expectedSpot_eq_carryForward` : `fxForward S₀ r (r − k) T = E[S_T]` given
  `E[S_T] = S₀e^{kT}`.
* `expectedSpot_lt_fxForward_iff` : `E[S_T] < fxForward S₀ r 0 T ↔ k < r` for `0 < S`, `0 < T`.
* `fxForward_lt_expectedSpot_iff` : `fxForward S₀ r 0 T < E[S_T] ↔ r < k` for `0 < S`, `0 < T`.
* `expectedSpot_eq_fxForward_iff` : `E[S_T] = fxForward S₀ r 0 T ↔ k = r` for `0 < S`, `0 < T`.
* `hedgeNetReceived_eq_lockedIn_add_basis` : the short hedge's net receipt is the locked-in
  forward plus the basis.
* `hedgeNetPaid_eq_lockedIn_add_basis` : the long hedge's net payment satisfies the same
  identity.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 3; ch. 5
  (eqs. 5.11–5.12, 5.19–5.20); ch. 18; ch. 35 §35.7
* [J. C. Hull, *Options, Futures, and Other Derivatives, 11th edition, lecture
  slides*][HullOFOD11eSlides], ch. 3 slides 5–7, ch. 5 slides 22–25: the printed forms above
  are read from these text runs (the slide equations are images; the case table and the hedge
  identities are text)
* [R. Gallati, *Class 23: Commodities*][GallatiOCW15433Commodities], MIT OCW 15.433
  Investments (Spring 2003), slides 4–10
* [N. Kaldor, *Speculation and economic stability*][Kaldor1939]
* [H. Working, *The theory of price of storage*][Working1949]

## Tags

contango, backwardation, basis, basis convergence, term structure, cost of carry, convenience
yield, normal market, inverted market, consumption asset, storage cost, expected spot,
systematic risk, hedge, normal backwardation, MSC 91G20, JEL G13, JEL Q02
-/

@[expose] public section

open scoped Topology
open Filter
open MeasureTheory

namespace MathFin

/-! ### The pointwise sign structure -/

/-- **Forward meets spot exactly at equal rates**: for a positive spot and a positive maturity,
`F(T) = S` holds exactly when the financing rate equals the convenience yield. At `T = 0` the
forward equals the spot for every `r` and `δ`, which is `fxForward_basis_zero`. -/
theorem fxForward_eq_spot_iff (S r δ T : ℝ) (hS : 0 < S) (hT : 0 < T) :
    fxForward S r δ T = S ↔ r = δ := by
  rw [fxForward, mul_eq_left₀ hS.ne', Real.exp_eq_one_iff, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h hT.ne'
  · intro h
    exact Or.inl h

/-- **Contango**: for a positive spot and a positive maturity the forward is above the spot
exactly when the financing rate exceeds the convenience yield — the carry differential
`r − δ` is positive. A normal market. -/
theorem fxForward_contango_iff (S r δ T : ℝ) (hS : 0 < S) (hT : 0 < T) :
    S < fxForward S r δ T ↔ δ < r := by
  rw [fxForward, lt_mul_iff_one_lt_right hS, Real.one_lt_exp_iff]
  constructor
  · intro h
    rcases mul_pos_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact sub_pos.mp h1
    · exact absurd h2 (not_lt.mpr hT.le)
  · intro h
    exact mul_pos (sub_pos.mpr h) hT

/-- **Backwardation**: for a positive spot and a positive maturity the forward is below the spot
exactly when the convenience yield exceeds the financing rate — the carry differential
`r − δ` is negative, the high-convenience-yield case of the theory of storage. An inverted
market. -/
theorem fxForward_backwardation_iff (S r δ T : ℝ) (hS : 0 < S) (hT : 0 < T) :
    fxForward S r δ T < S ↔ r < δ := by
  rw [fxForward, mul_lt_iff_lt_one_right hS, Real.exp_lt_one_iff]
  constructor
  · intro h
    rcases mul_neg_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact absurd h2 (not_lt.mpr hT.le)
    · exact sub_neg.mp h1
  · intro h
    exact mul_neg_of_neg_of_pos (sub_neg.mpr h) hT

/-! ### The term structure -/

/-- **A rising term structure is a full-carry curve**: `T ↦ fxForward S r δ T` is strictly
increasing exactly when the financing rate exceeds the convenience yield. A strictly monotone
curve is in contango at maturity `1`, which forces `δ < r`; conversely a positive carry
differential scales `Real.exp` monotonicity up by the positive spot. -/
theorem fxForward_strictMono_iff (S r δ : ℝ) (hS : 0 < S) :
    StrictMono (fxForward S r δ) ↔ δ < r := by
  constructor
  · intro h
    exact (fxForward_contango_iff S r δ 1 hS one_pos).mp (by
      simpa only [fxForward, mul_zero, Real.exp_zero, mul_one] using h zero_lt_one)
  · intro hδ
    have hc : 0 < r - δ := sub_pos.mpr hδ
    exact fun a b hab ↦
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab hc)) hS

/-- **A falling term structure is an inverted curve**: `T ↦ fxForward S r δ T` is strictly
decreasing exactly when the convenience yield exceeds the financing rate — the mirror image of
`fxForward_strictMono_iff`, with the negative carry differential reversing `Real.exp`
monotonicity. -/
theorem fxForward_strictAnti_iff (S r δ : ℝ) (hS : 0 < S) :
    StrictAnti (fxForward S r δ) ↔ r < δ := by
  constructor
  · intro h
    exact (fxForward_backwardation_iff S r δ 1 hS one_pos).mp (by
      simpa only [fxForward, mul_zero, Real.exp_zero, mul_one] using h zero_lt_one)
  · intro hδ
    have hc : r - δ < 0 := sub_neg.mpr hδ
    exact fun a b hab ↦
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab hc)) hS

/-- **A flat term structure means the rates agree**: the forward curve is constant at the spot
exactly when the financing rate equals the convenience yield — the third case of the
trichotomy, at every maturity at once. -/
theorem fxForward_const_iff (S r δ : ℝ) (hS : 0 < S) :
    (∀ T : ℝ, fxForward S r δ T = S) ↔ r = δ := by
  constructor
  · intro h
    exact (fxForward_eq_spot_iff S r δ 1 hS one_pos).mp (h 1)
  · intro h T
    rw [fxForward, h, sub_self, zero_mul, Real.exp_zero, mul_one]

/-! ### Basis convergence -/

/-- **The basis vanishes at zero maturity**: the spot-minus-forward basis `S − F(T)` is zero
at `T = 0`, where the forward equals the spot whatever the rates. -/
theorem fxForward_basis_zero (S r δ : ℝ) :
    S - fxForward S r δ 0 = 0 := by
  rw [fxForward, mul_zero, Real.exp_zero, mul_one, sub_self]

/-- **The basis converges to zero**: the spot-minus-forward basis `S − F(T)` tends to `0` as
the maturity tends to `0⁺` — continuity of the forward curve at the spot, restricted to the
positive maturities. -/
theorem fxForward_basis_tendsto_zero (S r δ : ℝ) :
    Tendsto (fun T : ℝ ↦ S - fxForward S r δ T) (𝓝[>] 0) (𝓝 0) := by
  have hval : S - fxForward S r δ 0 = 0 := fxForward_basis_zero S r δ
  have hcont : Continuous fun T : ℝ ↦ S - fxForward S r δ T := by
    unfold fxForward
    fun_prop
  simpa only [hval] using
    (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-! ### The bridge to the additive convenience yield -/

/-- **The additive amount a continuous yield is worth at delivery**: a commodity of spot `S`
financed at `r` and yielding `δ` continuously has carry `S e^{rT} − S e^{(r−δ)T}` over `[0, T]`,
that is `S e^{rT}(1 − e^{−δT})`, the amount `Y` of `TheoryOfStorage.lean` paid at delivery. -/
noncomputable def continuousYieldAmount (S r δ T : ℝ) : ℝ :=
  S * Real.exp (r * T) * (1 - Real.exp (-(δ * T)))

/-- **The storage forward with a continuous yield is the cost-of-carry forward.** In a
finite-state market with state prices `q` and bond price `e^{−rT}`, the commodity at spot `S`
priced as the claim on `S_T + Y` with the additive yield `Y = continuousYieldAmount S r δ T` and
no storage cost (`storageForward_from_no_arbitrage` at `C = 0`), the forward struck at `F` has
zero value exactly when `F = fxForward S r δ T = S e^{(r−δ)T}`: the additive convenience yield
of the theory of storage and the continuous yield of the cost-of-carry forward are one carry. -/
theorem storageForward_continuousYield_iff {ι : Type*} (s : Finset ι) (q S_T : ι → ℝ)
    (S r δ T F : ℝ) (h_bond : ∑ i ∈ s, q i = Real.exp (-(r * T)))
    (h_carry : ∑ i ∈ s, q i * (S_T i - 0 + continuousYieldAmount S r δ T) = S) :
    (∑ i ∈ s, q i * (S_T i - F) = 0) ↔ F = fxForward S r δ T := by
  have hexp : Real.exp ((r - δ) * T) = Real.exp (r * T) * Real.exp (-(δ * T)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcarry : S / Real.exp (-(r * T)) + 0 - continuousYieldAmount S r δ T
      = fxForward S r δ T := by
    rw [continuousYieldAmount, fxForward, hexp, Real.exp_neg (r * T), div_inv_eq_mul]
    ring
  rw [storageForward_from_no_arbitrage s q S_T _ S 0 _ F (Real.exp_pos _).ne' h_bond h_carry,
    hcarry]

/-! ### The consumption-asset bound -/

/-- **The consumption-asset bound** (Hull eqs. 5.11–5.12): in a finite-state market with state
prices `q` whose discount factor is `e^{−rT}`, if the forward struck at `F` is worth zero and
holding the stored commodity to delivery is not a money machine — the holding claim, the
terminal spot shrunk by a continuous storage proportion `u`, is worth at most the spot `S₀`,
which is all that no-arbitrage enforces for a consumption asset, since the reverse arbitrage
would have to short it — then `F ≤ S₀ e^{(r+u)T} = fxForward S₀ r (−u) T`. Equality is the
investment-asset case: under the full pricing hypothesis `∑ i ∈ s, q i * (S i − C + Y) = S₀`,
`storageForward_from_no_arbitrage` pins `F = S₀/DF + C − Y` exactly. -/
theorem consumptionForwardBound {ι : Type*} (s : Finset ι) (q S : ι → ℝ)
    (S₀ r u T F : ℝ) (h_bond : ∑ i ∈ s, q i = Real.exp (-(r * T)))
    (h_hold : ∑ i ∈ s, q i * (S i * Real.exp (-(u * T))) ≤ S₀)
    (h_fwd : ∑ i ∈ s, q i * (S i - F) = 0) :
    F ≤ fxForward S₀ r (-u) T := by
  have hDF : 0 < Real.exp (-(r * T)) := Real.exp_pos _
  have hsum : ∑ i ∈ s, q i * S i = F * Real.exp (-(r * T)) := by
    have h1 : ∀ i ∈ s, q i * S i = q i * (S i - F) + q i * F := fun i _ ↦ by ring
    have h3 : ∑ i ∈ s, q i * S i
        = (∑ i ∈ s, q i * (S i - F)) + (∑ i ∈ s, q i) * F := by
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_mul]
    rw [h3, h_fwd, h_bond]
    linarith
  have hhold : (∑ i ∈ s, q i * S i) * Real.exp (-(u * T)) ≤ S₀ := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun i _ ↦ mul_assoc (q i) (S i) (Real.exp (-(u * T)))]
    exact h_hold
  have hprod : Real.exp (-(r * T)) * Real.exp (-(u * T)) = Real.exp (-((r + u) * T)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hkey : F * Real.exp (-((r + u) * T)) ≤ S₀ := by
    rw [← hprod, ← mul_assoc F, ← hsum]
    exact hhold
  have hexp2 : Real.exp ((r + u) * T) = (Real.exp (-((r + u) * T)))⁻¹ := by
    rw [Real.exp_neg, inv_inv]
  have hpos : 0 < Real.exp (-((r + u) * T)) := Real.exp_pos _
  rw [fxForward, show (r - -u) * T = (r + u) * T from by ring, hexp2, ← div_eq_mul_inv]
  exact (le_div_iff₀ hpos).mpr hkey

/-- **The consumption-asset bound, storage cost at present value** (Hull eq. 5.12, the
alternative to eq. 5.11's proportion form): with the storage cost carried as its present
value `U` — the delivery-date
amount is `U e^{rT}` — the same one-sided holding hypothesis gives
`F ≤ (S₀ + U) e^{rT} = fxForward (S₀ + U) r 0 T`. -/
theorem consumptionForwardBound_additive {ι : Type*} (s : Finset ι) (q S : ι → ℝ)
    (S₀ U r T F : ℝ) (h_bond : ∑ i ∈ s, q i = Real.exp (-(r * T)))
    (h_hold : ∑ i ∈ s, q i * (S i - U * Real.exp (r * T)) ≤ S₀)
    (h_fwd : ∑ i ∈ s, q i * (S i - F) = 0) :
    F ≤ fxForward (S₀ + U) r 0 T := by
  have hDF : 0 < Real.exp (-(r * T)) := Real.exp_pos _
  have hEself : Real.exp (-(r * T)) * Real.exp (r * T) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hsum : ∑ i ∈ s, q i * S i = F * Real.exp (-(r * T)) := by
    have h1 : ∀ i ∈ s, q i * S i = q i * (S i - F) + q i * F := fun i _ ↦ by ring
    have h3 : ∑ i ∈ s, q i * S i
        = (∑ i ∈ s, q i * (S i - F)) + (∑ i ∈ s, q i) * F := by
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_mul]
    rw [h3, h_fwd, h_bond]
    linarith
  have hcancel : Real.exp (-(r * T)) * (U * Real.exp (r * T)) = U := by
    rw [mul_comm U (Real.exp (r * T)), ← mul_assoc, hEself, one_mul]
  have hkey : F * Real.exp (-(r * T)) ≤ S₀ + U := by
    have h2 : ∀ i ∈ s, q i * (S i - U * Real.exp (r * T))
        = q i * S i - q i * (U * Real.exp (r * T)) := fun i _ ↦ by ring
    have h4 : ∑ i ∈ s, q i * (S i - U * Real.exp (r * T))
        = (∑ i ∈ s, q i * S i) - (∑ i ∈ s, q i) * (U * Real.exp (r * T)) := by
      rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [h4, hsum, h_bond, hcancel] at h_hold
    linarith
  rw [fxForward, sub_zero]
  have hinv : (Real.exp (-(r * T)))⁻¹ = Real.exp (r * T) :=
    inv_eq_of_mul_eq_one_right hEself
  rw [← hinv, ← div_eq_mul_inv]
  exact (le_div_iff₀ hDF).mpr hkey

/-! ### Futures prices and expected future spot prices -/

/-- The expected-return hypothesis of the futures-versus-expected-spot facts: `μ` is a
probability measure under which the asset's expected terminal spot is `S₀ e^{kT}` — the
continuously compounded expected return `k` of Hull eq. 5.20. -/
structure ExpectedReturnHyp {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (S₀ k T : ℝ) (S_T : Ω → ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  expected : ∫ ω, S_T ω ∂μ = S₀ * Real.exp (k * T)

/-- **The expected spot is the carry-adjusted forward** (Hull eq. 5.20): an asset whose
expected return is `k` — its expected terminal spot is `S₀ e^{kT}` — has
`fxForward S₀ r (r − k) T = E[S_T]`: reading the risk-premium-adjusted carry `r − k` into the
yield slot prices the expected spot. At `k = r` (zero systematic risk) the carry vanishes and
this is the risk-neutral reading of `uncovered_interest_parity`. -/
theorem expectedSpot_eq_carryForward {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {S₀ k r T : ℝ} {S_T : Ω → ℝ}
    (h : ExpectedReturnHyp μ S₀ k T S_T) :
    fxForward S₀ r (r - k) T = ∫ ω, S_T ω ∂μ := by
  rw [h.expected, fxForward, show (r - (r - k)) * T = k * T from by ring]

/-- **Negative systematic risk: the forward is above the expected spot** (Hull eq. 5.20's
`k < r` case): an asset whose expected return `k` is below the financing rate has its
expected terminal spot below the no-income forward. -/
theorem expectedSpot_lt_fxForward_iff {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {S₀ k r T : ℝ} {S_T : Ω → ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T) (h : ExpectedReturnHyp μ S₀ k T S_T) :
    (∫ ω, S_T ω ∂μ < fxForward S₀ r 0 T) ↔ k < r := by
  constructor
  · intro hlt
    rw [h.expected, fxForward, sub_zero] at hlt
    exact lt_of_mul_lt_mul_right (Real.exp_lt_exp.mp (lt_of_mul_lt_mul_left hlt hS₀.le)) hT.le
  · intro hk
    rw [h.expected, fxForward, sub_zero]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hk hT)) hS₀

/-- **Positive systematic risk: the forward is below the expected spot** (Hull eq. 5.20's
`r < k` case): an asset whose expected return `k` exceeds the financing rate — the
stock-index case of Hull's table — has its expected terminal spot above the no-income
forward; this is normal backwardation under the physical measure, the statement
`ContangoBackwardation`'s forward-versus-spot facts do not make. -/
theorem fxForward_lt_expectedSpot_iff {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {S₀ k r T : ℝ} {S_T : Ω → ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T) (h : ExpectedReturnHyp μ S₀ k T S_T) :
    (fxForward S₀ r 0 T < ∫ ω, S_T ω ∂μ) ↔ r < k := by
  constructor
  · intro hlt
    rw [h.expected, fxForward, sub_zero] at hlt
    exact lt_of_mul_lt_mul_right (Real.exp_lt_exp.mp (lt_of_mul_lt_mul_left hlt hS₀.le)) hT.le
  · intro hk
    rw [h.expected, fxForward, sub_zero]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hk hT)) hS₀

/-- **Zero systematic risk: the forward meets the expected spot** (Hull eq. 5.20's `k = r`
case; the reading of Hull ch. 35 §35.7, where an underlying with zero systematic risk is
priced by discounting its real-world expectation at the risk-free rate). -/
theorem expectedSpot_eq_fxForward_iff {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {S₀ k r T : ℝ} {S_T : Ω → ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T) (h : ExpectedReturnHyp μ S₀ k T S_T) :
    (∫ ω, S_T ω ∂μ = fxForward S₀ r 0 T) ↔ k = r := by
  constructor
  · intro heq
    rw [h.expected, fxForward, sub_zero] at heq
    exact mul_right_cancel₀ hT.ne' (Real.exp_injective (mul_left_cancel₀ hS₀.ne' heq))
  · intro hk
    rw [h.expected, fxForward, sub_zero, hk]

/-! ### The hedge basis -/

/-- The **spot-minus-forward basis** of the cost-of-carry forward at remaining maturity `τ`:
`b(τ) = S − F(τ)` (Hull ch. 3's sign convention; `TheoryOfStorage.lean`'s carry identity
writes the same gap with the opposite sign). -/
noncomputable def fxForwardBasis (S r δ τ : ℝ) : ℝ := S - fxForward S r δ τ

/-- **A short hedger's net receipt is the locked-in forward plus the basis** (Hull ch. 3):
short at inception the forward `F₁ = fxForward S₀ r δ T` for maturity `T`; at `t₁`, sell the
asset at the spot `S₁` and buy back the then-forward `F(t₁, T) = fxForward S₁ r δ (T − t₁)`,
the second-maturity object. The net receipt `S₁ + (F₁ − F(t₁, T))` is `F₁` plus the basis
`b(T − t₁) = S₁ − F(t₁, T)`; at `t₁ = T` the remaining maturity is zero and the basis
vanishes (the spot-minus-forward fact `fxForward_basis_zero` states, one unfolding away),
so the receipt is the locked-in forward itself. -/
theorem hedgeNetReceived_eq_lockedIn_add_basis (S₁ S₀ r δ t₁ T : ℝ) :
    S₁ + (fxForward S₀ r δ T - fxForward S₁ r δ (T - t₁))
      = fxForward S₀ r δ T + fxForwardBasis S₁ r δ (T - t₁) := by
  rw [fxForwardBasis]
  ring

/-- **A long hedger's net payment satisfies the same identity** (Hull ch. 3's long hedge):
buy at inception the forward `F₁ = fxForward S₀ r δ T` for maturity `T`; at `t₂`, buy the
asset at the spot `S₂` and sell back the then-forward `F(t₂, T) = fxForward S₂ r δ (T − t₂)`.
The net payment `S₂ − (F(t₂, T) − F₁)` is `F₁` plus the basis `b(T − t₂)`. -/
theorem hedgeNetPaid_eq_lockedIn_add_basis (S₂ S₀ r δ t₂ T : ℝ) :
    S₂ - (fxForward S₂ r δ (T - t₂) - fxForward S₀ r δ T)
      = fxForward S₀ r δ T + fxForwardBasis S₂ r δ (T - t₂) := by
  rw [fxForwardBasis]
  ring

end MathFin
