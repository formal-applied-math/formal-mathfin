/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.Parity
public import MathFinLib.Pricing.FTAP.FTAPDiscrete
public import MathFinLib.Pricing.FTAP.DalangMortonWillinger
public import MathFinLib.Pricing.Market
public import MathFinLib.Probability.Martingales.TimeChange

/-!
# The discrete-time market on the trunk

The indexed constructor `toMarket` uses the floor filtration and holds each deflated price
constant between integer dates and after the horizon. The numéraire is one. The scalar
applications below use the `Unit` asset index and `discreteAssets` for the contract valuation.

A model for the instruments of `Contracts/Instruments/Options.lean`, its fundamental theorems of
asset pricing read on the trunk's `Market`, and the seam between the contracts layer and the
multi-period FTAP. A one-asset discrete-time market on a general filtered probability space, a price
`S : ℕ → Ω → ℝ` with an equivalent martingale measure `IsEMM 𝓕 P S T Q`, is a contract model
map: between integer dates the underlying is constant, `discreteAssets S T () t = S ⌊t⌋₊` frozen
at the horizon `T` (the price is a `Q`-martingale only up to `T`). The price `S` is quoted in
units of the numeraire, so cash is not discounted, `D ≡ 1`.

The filtration of the model is `floorFiltration 𝓕`, `t ↦ 𝓕 ⌊t⌋₊`, the time change of `𝓕` along
the step count `t ↦ ⌊t⌋₊` (`Filtration.indexComap`), and the frozen price is a martingale for it
(`Martingale.indexComap`). The risk-neutral lemmas of `Pricing/Parity.lean` then
apply as they stand: the forward is worth `S₀ − K` and call minus put is `S₀ − K` at every
maturity (`value_forward`, `value_europeanCall_sub_put`); at an integer maturity `n` the
underlying is `S (min n T)` (`discreteAssets_natCast`). Parity is not re-proved here.

The discrete market is a `Market` (`toMarket`): the frozen price, the floor filtration and the
unit numéraire. An equivalent martingale measure is a pricing measure of it
(`isPricingMeasure_toMarket_of_isEMM`), and a pricing measure, which is equivalent to `P` only on
the information at the horizon, agrees there with an equivalent martingale measure
(`isPricingMeasure_toMarket_iff`, the converse direction through `Martingale.of_indexComap` and
`Market.IsPricingMeasure.exists_isEquivProbMeasure`). Its price is the contract value with `D ≡ 1`
(`price_toMarket`).

**The fundamental theorem on the trunk.** A pricing measure rules out arbitrage
(`Market.IsPricingMeasure.noArbitrage_toMarket`). On a finite sample space with full support, no
arbitrage is equivalent to the existence of a pricing measure
(`noArbitrage_iff_exists_isPricingMeasure_of_finite`, Harrison–Pliska through `ftap_discrete`); on
a general space the same holds with no assumption (`noArbitrage_iff_exists_isPricingMeasure`,
Dalang–Morton–Willinger at `F = ℝ`, `noArbitrage_iff_exists_isEMM`). The composite
`exists_isPricingMeasure_parity` adds parity: an arbitrage-free adapted one-asset market has one
pricing measure `Q` under which, for every strike and maturity, the forward's price is `S₀ − K` and
the call's price less the put's is `S₀ − K`.

## Main definitions

* `floorFiltration`: the continuous-time filtration `t ↦ 𝓕 ⌊t⌋₊` of a discrete one, the time
  change `𝓕.indexComap Nat.floor_mono`.
* `discreteAssets`: the discrete market as a contract model map, frozen at the horizon.
* `ofTimeChange`: a discrete price and numéraire read along a time change, as a `Market`.
* `toMarket`: the discrete market as a `Market`, with the unit numéraire: `ofTimeChange` along
  `⌊t⌋₊`.

## Main results

* `value_forward`, `value_europeanCall_sub_put`: forward value and put–call parity under an `IsEMM`.
* `isPricingMeasure_toMarket_iff`: the pricing measures of `toMarket` are the measures that agree
  with an `IsEMM` on the information at the horizon.
* `noArbitrage_iff_exists_isPricingMeasure_of_finite`: the finite-`Ω` FTAP on the trunk.
* `noArbitrage_iff_exists_isPricingMeasure`: the FTAP on the trunk, on a general probability space.
* `exists_isPricingMeasure_parity`: no arbitrage gives a pricing measure under which parity holds.

## References

* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §5.2

## Tags

discrete-time market, equivalent martingale measure, put–call parity, forward price,
contract model, Dalang–Morton–Willinger, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace MathFinLib.Contracts.DiscreteMarket

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The continuous-time filtration `t ↦ 𝓕 ⌊t⌋₊` of a discrete-time one: its time change along the
step count. -/
noncomputable abbrev floorFiltration (𝓕 : Filtration ℕ mΩ) : Filtration ℝ≥0 mΩ :=
  𝓕.indexComap (Nat.floor_mono (R := ℝ≥0))

/-- A discrete-time price as a contract model map: constant between integer dates and frozen at
the horizon `T`. -/
noncomputable def discreteAssets (S : ℕ → Ω → ℝ) (T : ℕ) : Unit → ℝ≥0 → Ω → ℝ :=
  fun _ t ω ↦ S (min ⌊t⌋₊ T) ω

/-- At an integer date `n` the underlying is the price at `min n T`. -/
theorem discreteAssets_natCast (S : ℕ → Ω → ℝ) (T n : ℕ) (ω : Ω) :
    discreteAssets S T () (n : ℝ≥0) ω = S (min n T) ω := by
  simp [discreteAssets]

/-- A price that starts at the constant `S₀` gives the constant model map `S₀` at date `0`. -/
theorem discreteAssets_zero {S : ℕ → Ω → ℝ} {S₀ : ℝ} (T : ℕ) (hS₀ : ∀ ω, S 0 ω = S₀) :
    discreteAssets S T () 0 = fun _ ↦ S₀ :=
  funext fun ω ↦ by simp [discreteAssets, hS₀]

variable {𝓕 : Filtration ℕ mΩ} {P Q : Measure Ω} {S : ℕ → Ω → ℝ} {T : ℕ} {S₀ : ℝ}

/-- Under an equivalent martingale measure the model's (undiscounted) price is a martingale for
the floor filtration. -/
theorem martingale_discreteAssets (hQ : IsEMM 𝓕 P S T Q) :
    Martingale (fun t ω ↦ (fun _ : ℝ≥0 ↦ (1 : ℝ)) t * discreteAssets S T () t ω)
      (floorFiltration 𝓕) Q := by
  simpa only [one_mul, discreteAssets, Function.comp_def] using
    hQ.martingale.indexComap (Nat.floor_mono (R := ℝ≥0))

/-- **The forward's value under an equivalent martingale measure**: the forward struck at `K`, at
any maturity, is worth `S₀ - K` (the price is in numeraire units, `D ≡ 1`), for a price starting
at `S₀`. This is `value_forward_of_martingale`. -/
theorem value_forward (hQ : IsEMM 𝓕 P S T Q) (hS₀ : ∀ ω, S 0 ω = S₀) (K : ℝ) (τ : ℝ≥0) :
    (forward K τ).value Q (fun _ _ ↦ 1) (discreteAssets S T) = S₀ - K := by
  have := hQ.isProb
  have := value_forward_of_martingale (K := K) (T := τ) (𝓕 := floorFiltration 𝓕)
    (martingale_discreteAssets hQ) rfl
    (fun ω ↦ congrFun (discreteAssets_zero T hS₀) ω)
  simpa using this

/-- **Put–call parity under an equivalent martingale measure**: at any maturity, call minus put
is `S₀ - K`. This is `value_europeanCall_sub_put_of_martingale`. -/
theorem value_europeanCall_sub_put (hQ : IsEMM 𝓕 P S T Q) (hS₀ : ∀ ω, S 0 ω = S₀) (K : ℝ)
    (τ : ℝ≥0) :
    (europeanCall K τ).value Q (fun _ _ ↦ 1) (discreteAssets S T)
      - (europeanPut K τ).value Q (fun _ _ ↦ 1) (discreteAssets S T) = S₀ - K := by
  have := hQ.isProb
  have := value_europeanCall_sub_put_of_martingale (K := K) (T := τ) (𝓕 := floorFiltration 𝓕)
    (martingale_discreteAssets hQ) rfl
    (fun ω ↦ congrFun (discreteAssets_zero T hS₀) ω)
  simpa using this

/-! ### The discrete market as a `Market` -/

/-- **A discrete-time market read along a time change `φ`**: a price `S` and a numéraire `B` indexed
by the steps, the information of the steps made by `t` (`𝓕.indexComap hφ`), the price after them as
the asset, and the numéraire after them as the numéraire. It is the one construction of a `Market`
from a discrete one: `toMarket` is the step count `⌊t⌋₊` with the price frozen at the horizon and
the unit numéraire, and the binomial market (`Binomial.market`) is the step count `⌊t / h⌋₊` with
the spot and the money market `e^{ρ n}`. -/
noncomputable def ofTimeChange {ι : Type*} (P : Measure Ω) (𝓕 : Filtration ℕ mΩ) {φ : ℝ≥0 → ℕ}
    (hφ : Monotone φ) (S : ι → ℕ → Ω → ℝ) (B : ℕ → ℝ) (hB : ∀ n, 0 < B n)
    (hS : ∀ i, StronglyAdapted 𝓕 (S i)) : Market ι Ω where
  P := P
  𝓕 := 𝓕.indexComap hφ
  asset i t := S i (φ t)
  numeraire t _ := B (φ t)
  numeraire_pos _ _ := hB _
  asset_adapted i t := hS i (φ t)
  numeraire_adapted _ := stronglyMeasurable_const

variable {ι : Type*}

/-- The discrete prices, in numéraire units, frozen at the horizon and held between dates.
The step filtration is read along `⌊t⌋₊` using `ofTimeChange`. -/
noncomputable def toMarket (P : Measure Ω) (𝓕 : Filtration ℕ mΩ) (X : ι → ℕ → Ω → ℝ)
    (T : ℕ) (hX : ∀ i n, n ≤ T → StronglyMeasurable[𝓕 n] (X i n)) : Market ι Ω :=
  ofTimeChange P 𝓕 (Nat.floor_mono (R := ℝ≥0)) (fun i n ↦ X i (min n T)) (fun _ ↦ 1)
    (fun _ ↦ one_pos) fun i n ↦
      (hX i (min n T) (min_le_right _ _)).mono (𝓕.mono (min_le_left _ _))

variable {X : ι → ℕ → Ω → ℝ} {hX : ∀ i n, n ≤ T → StronglyMeasurable[𝓕 n] (X i n)}

theorem deflator_toMarket : (toMarket P 𝓕 X T hX).deflator = fun _ _ ↦ 1 := by
  funext t ω
  simp [Market.deflator, toMarket, ofTimeChange]

/-- The deflated asset is the floor extension of its discrete price frozen at the horizon. -/
theorem deflated_toMarket_min (i : ι) :
    (fun t ↦ (toMarket P 𝓕 X T hX).deflated i (min t T)) =
      fun t ω ↦ X i (min ⌊t⌋₊ T) ω := by
  funext t ω
  have hfl : ⌊min t (T : ℝ≥0)⌋₊ = min ⌊t⌋₊ T := by
    rw [Nat.floor_mono.map_min, Nat.floor_natCast]
  simp [Market.deflated, toMarket, ofTimeChange, hfl]

/-- Under an equivalent probability, pricing the discrete market is equivalent to each
discrete price being a martingale up to the horizon. -/
theorem isPricingMeasure_toMarket_iff_of_isEquivProbMeasure (hQP : IsEquivProbMeasure P Q) :
    (toMarket P 𝓕 X T hX).IsPricingMeasure T Q ↔
      ∀ i, Martingale (fun n ↦ X i (min n T)) 𝓕 Q := by
  constructor
  · intro hQ i
    have hM := hQ.martingale i
    rw [deflated_toMarket_min] at hM
    exact Martingale.of_indexComap (f := fun n ↦ X i (min n T)) (Nat.floor_mono (R := ℝ≥0))
      Nat.mono_cast Nat.floor_natCast hM
  · intro hQ
    refine .of_isEquivProbMeasure hQP fun i ↦ ?_
    rw [deflated_toMarket_min]
    exact (hQ i).indexComap (Nat.floor_mono (R := ℝ≥0))

variable {hS : ∀ n ≤ T, StronglyMeasurable[𝓕 n] (S n)}

/-- The price in the discrete market is the contract value with the unit discount `D ≡ 1`. -/
theorem price_toMarket (c : Contract Unit) :
    (toMarket P 𝓕 (fun _ ↦ S) T (fun _ ↦ hS)).price Q c =
      c.value Q (fun _ _ ↦ 1) (discreteAssets S T) := by
  change c.value Q (toMarket P 𝓕 (fun _ ↦ S) T (fun _ ↦ hS)).deflator (discreteAssets S T) = _
  rw [deflator_toMarket]

/-- An equivalent martingale measure of the scalar price is a pricing measure of its market. -/
theorem isPricingMeasure_toMarket_of_isEMM (hQ : IsEMM 𝓕 P S T Q) :
    (toMarket P 𝓕 (fun _ : Unit ↦ S) T (fun _ ↦ hS)).IsPricingMeasure T Q :=
  (isPricingMeasure_toMarket_iff_of_isEquivProbMeasure hQ.toIsEquivProbMeasure).2
    fun _ ↦ hQ.martingale

/-- A pricing measure for the scalar discrete market that is equivalent to `P` everywhere
is an equivalent martingale measure of the scalar process. -/
theorem isEMM_of_isPricingMeasure_toMarket
    (hQ : (toMarket P 𝓕 (fun _ : Unit ↦ S) T (fun _ ↦ hS)).IsPricingMeasure T Q)
    (hQP : IsEquivProbMeasure P Q) : IsEMM 𝓕 P S T Q :=
  ⟨hQP, (isPricingMeasure_toMarket_iff_of_isEquivProbMeasure hQP).1 hQ ()⟩

/-- **The pricing measures of the discrete market are the measures that agree with an equivalent
martingale measure on the information at the horizon.** A pricing measure is equivalent to `P` on
`𝓕 T` only; it agrees there with one equivalent to `P` everywhere
(`Market.IsPricingMeasure.exists_isEquivProbMeasure`), which is an `IsEMM`. Conversely an `IsEMM`
is a pricing measure, and so is every measure agreeing with a pricing measure on `𝓕 T`
(`Market.IsPricingMeasure.of_trim_eq`). -/
theorem isPricingMeasure_toMarket_iff [IsFiniteMeasure P] :
    (toMarket P 𝓕 (fun _ : Unit ↦ S) T (fun _ ↦ hS)).IsPricingMeasure T Q ↔
      ∃ Q', IsEMM 𝓕 P S T Q' ∧
        Q'.trim ((toMarket P 𝓕 (fun _ : Unit ↦ S) T (fun _ ↦ hS)).𝓕.le T) =
          Q.trim ((toMarket P 𝓕 (fun _ : Unit ↦ S) T (fun _ ↦ hS)).𝓕.le T) := by
  refine ⟨fun hQ ↦ ?_, fun ⟨Q', hQ', htrim⟩ ↦ (isPricingMeasure_toMarket_of_isEMM hQ').of_trim_eq
    htrim⟩
  have : IsFiniteMeasure (toMarket P 𝓕 (fun _ : Unit ↦ S) T (fun _ ↦ hS)).P :=
    inferInstanceAs (IsFiniteMeasure P)
  obtain ⟨Q', hQP, hQ', htrim⟩ := hQ.exists_isEquivProbMeasure
  exact ⟨Q', isEMM_of_isPricingMeasure_toMarket hQ' hQP, htrim⟩

/-- **A pricing measure rules out arbitrage** in the discrete market: it agrees on the information
at the horizon with an equivalent martingale measure (`isPricingMeasure_toMarket_iff`), which does
(`IsEMM.noArbitrage`). -/
theorem _root_.MathFinLib.Market.IsPricingMeasure.noArbitrage_toMarket [IsFiniteMeasure P]
    (hQ : (toMarket P 𝓕 (fun _ : Unit ↦ S) T (fun _ ↦ hS)).IsPricingMeasure T Q) :
    NoArbitrage 𝓕 P S T :=
  (isPricingMeasure_toMarket_iff.1 hQ).elim fun _ h ↦ h.1.noArbitrage

/-- **The fundamental theorem of asset pricing on the trunk, finite sample space**
(Harrison–Pliska): a one-asset discrete market on a finite space whose reference measure charges
every state has no arbitrage iff it has a pricing measure. This is `ftap_discrete` read through
`isPricingMeasure_toMarket_iff`. -/
theorem noArbitrage_iff_exists_isPricingMeasure_of_finite [Finite Ω] [Nonempty Ω]
    [MeasurableSingletonClass Ω] [IsFiniteMeasure P] (hSa : StronglyAdapted 𝓕 S)
    (hP : ∀ ω, 0 < P {ω}) :
    NoArbitrage 𝓕 P S T ↔
      ∃ Q, (toMarket P 𝓕 (fun _ : Unit ↦ S) T fun _ n _ ↦ hSa n).IsPricingMeasure T Q :=
  ⟨fun hNA ↦ ((ftap_discrete 𝓕 P S T hSa hP).1 hNA).imp fun _ ↦ isPricingMeasure_toMarket_of_isEMM,
    fun ⟨_, hQ⟩ ↦ hQ.noArbitrage_toMarket⟩

variable (hS) in
/-- **The fundamental theorem of asset pricing on the trunk** (Dalang–Morton–Willinger for one
asset): for an adapted one-asset price on a general probability space, no arbitrage is equivalent
to the existence of a pricing measure of the discrete market. Only the forward direction is deep
(`exists_isEMM_le_smul_of_noArbitrage` at `F = ℝ`). -/
theorem noArbitrage_iff_exists_isPricingMeasure [IsProbabilityMeasure P] :
    NoArbitrage 𝓕 P S T ↔
      ∃ Q, (toMarket P 𝓕 (fun _ : Unit ↦ S) T (fun _ ↦ hS)).IsPricingMeasure T Q :=
  ⟨fun hNA ↦ ((MathFinLib.noArbitrage_iff_exists_isEMM hS).1 hNA).imp
    fun _ ↦ isPricingMeasure_toMarket_of_isEMM, fun ⟨_, hQ⟩ ↦ hQ.noArbitrage_toMarket⟩

variable (hS) in
/-- **No arbitrage gives a pricing measure under which the contracts satisfy parity.** For an
adapted one-asset price with no arbitrage there is one pricing measure `Q` of `toMarket` under
which, for every strike and maturity, the forward's price is `S₀ - K` and the call's price less the
put's is `S₀ - K`. -/
theorem exists_isPricingMeasure_parity [IsProbabilityMeasure P] (hNA : NoArbitrage 𝓕 P S T)
    (hS₀ : ∀ ω, S 0 ω = S₀) :
    ∃ Q, (toMarket P 𝓕 (fun _ : Unit ↦ S) T (fun _ ↦ hS)).IsPricingMeasure T Q ∧
      ∀ (K : ℝ) (τ : ℝ≥0),
      (toMarket P 𝓕 (fun _ : Unit ↦ S) T (fun _ ↦ hS)).price Q (forward K τ) = S₀ - K ∧
      (toMarket P 𝓕 (fun _ : Unit ↦ S) T (fun _ ↦ hS)).price Q (europeanCall K τ)
        - (toMarket P 𝓕 (fun _ : Unit ↦ S) T (fun _ ↦ hS)).price Q (europeanPut K τ) = S₀ - K := by
  obtain ⟨Q, hQ⟩ := (MathFinLib.noArbitrage_iff_exists_isEMM hS).1 hNA
  refine ⟨Q, isPricingMeasure_toMarket_of_isEMM hQ, fun K τ ↦ ?_⟩
  simp only [price_toMarket]
  exact ⟨value_forward hQ hS₀ K τ, value_europeanCall_sub_put hQ hS₀ K τ⟩

end MathFinLib.Contracts.DiscreteMarket
