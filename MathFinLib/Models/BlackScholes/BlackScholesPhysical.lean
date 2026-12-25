/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.BlackScholes
public import MathFinLib.Models.BlackScholes.BlackScholesAsian
public import MathFinLib.Models.BlackScholes.BlackScholesChooser
public import MathFinLib.Probability.Brownian.Girsanov.GirsanovFiltered
public import MathFinLib.Probability.Brownian.Girsanov.ConstantDensity
public import MathFinLib.Models.BlackScholes.BSCallHypFromBrownian
public import MathFinLib.Models.BlackScholes.Price

/-!
# Contracts priced from the physical Black–Scholes market

The contract theorems of `BlackScholes.lean`, `BlackScholesChooser.lean` and
`BlackScholesAsian.lean` price under a measure that is *assumed* risk-neutral: the asset is
`pathAssets S₀ r σ B` for a pre-Brownian `B` under the pricing measure. This file starts from the
physical market instead. The asset is `S_u = S₀ exp((m − σ²/2)u + σ W_u)` for a physical Brownian
motion `W` under `μ` and a physical drift `m`, that is `pathAssets S₀ m σ W`. The market price of
risk `θ = (m − r)/σ` is constant, hence bounded and predictable, so the Girsanov theorem for the
filtration (`Btheta_isFilteredPreBrownian_predictable_of_bdd`,
`Probability/Brownian/Girsanov/GirsanovFiltered.lean`)
applies at any horizon `H`: under `Q = Z_H·μ` the drift-corrected process `B^θ` is an
`𝓕`-pre-Brownian motion.

The price of risk is constant, so `B^θ` is explicit: it is the driver `W*_u = W_u + θ min(u, H)`
(`girsanovDriver`). At every date `u ≤ H` and on every path the physical asset is the risk-neutral
asset `pathAssets S₀ r σ W*`. A fixed-dated contract reads finitely many such dates, so its value
in the physical market under `Q` is its value in `pathAssets S₀ r σ W*`, which the existing contract
theorems give in closed form. Past `H` the drift of `W*` has stopped, which is why the contracts
below carry the hypothesis that their dates lie in `[0, H]`.

## Main definitions

* `BlackScholes.constGirsanovMeasure`: the horizon-`H` Girsanov measure `Z_H·μ` of a constant
  market price of risk `θ`.
* `BlackScholes.girsanovDriver`: the driver `W_u + θ min(u, H)`, the drift-corrected process of
  that `θ`.

## Main results

* `BlackScholes.isFilteredPreBrownian_girsanovDriver`,
  `BlackScholes.isPreBrownianReal_girsanovDriver`: the driver is a Brownian motion for the
  filtration of `W` under `Q`.
* `BlackScholes.pathAssets_eq_girsanovDriver`: for `u ≤ H` and `θ = (m − r)/σ`, the physical asset
  at `u` is `pathAssets S₀ r σ W*` at `u`, on every path.
* `BlackScholes.value_physical_eq_riskNeutral`: any fixed-dated contract observed in `[0, H]` has
  the same `Q`-value on the physical asset as on `pathAssets S₀ r σ W*`.
* `BlackScholes.value_europeanCall_physical`, `BlackScholes.value_chooser_physical`,
  `BlackScholes.value_geomAsianCall_physical`: the European call, the chooser and the geometric
  Asian call on the physical asset are worth their Black–Scholes closed forms under `Q`, as
  instances of `value_physical_eq_riskNeutral`.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem 9.1.8
* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 5.2
* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [A. G. Z. Kemna and A. C. F. Vorst, *A pricing method for options based on average asset
  values*][KemnaVorst1990]
* [M. Rubinstein, *Options for the undecided*][Rubinstein1991]
* [Zhang, *Exotic Options*][ZhangExoticOptions]

## Tags

Girsanov theorem, physical measure, market price of risk, risk-neutral valuation, Black–Scholes
model, contract pricing, MSC 91G20, MSC 60H05, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
open MathFinLib ItoIntegralL2

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

variable (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))

/-- The Girsanov measure at horizon `H` of the constant market price of risk `θ`:
`Q = μ.withDensity(Z_H)`, `Z_H = exp(−∫₀ᴴ θ dW − ½∫₀ᴴ θ² ds)`
(`ZTpred` for the constant integrand). -/
noncomputable def constGirsanovMeasure (θ : ℝ) (H : ℝ≥0) : Measure Ω :=
  μ.withDensity fun ω ↦ ENNReal.ofReal
    (ZTpred (hW.isFilteredPreBrownian hWmeas) H
    (isStronglyPredictable_const θ) (fun _ _ ↦ le_rfl) ω)

/-- **The driver of the Girsanov measure**: `W*_u = W_u + θ min(u, H)`, the drift-corrected process
`B^θ` of the constant price of risk `θ` with horizon `H`. Under `constGirsanovMeasure` it is a
Brownian motion; the drift stops at the horizon, where the density `Z_H` stops. -/
def girsanovDriver (W : ℝ≥0 → Ω → ℝ) (θ : ℝ) (H u : ℝ≥0) (ω : Ω) : ℝ :=
  W u ω + θ * (min u H : ℝ≥0)

omit mΩ in
/-- The driver is the process `BthetaPred` of the Girsanov theorems at the constant integrand. -/
lemma BthetaPred_const (W : ℝ≥0 → Ω → ℝ) (θ : ℝ) (H : ℝ≥0) :
    BthetaPred W (fun _ _ ↦ θ) H = girsanovDriver W θ H := by
  ext u ω
  rw [BthetaPred, AdaptedDrift.driftPath_const, girsanovDriver, mul_comm θ]

/-- The driver at each time is measurable. -/
lemma measurable_girsanovDriver (hWmeas : ∀ t, Measurable (W t)) (θ : ℝ) (H u : ℝ≥0) :
    Measurable (girsanovDriver W θ H u) :=
  (hWmeas u).add_const _

/-- The driver is jointly measurable in time and scenario if `W` is. -/
lemma measurable_uncurry_girsanovDriver (hW : Measurable W.uncurry) (θ : ℝ) (H : ℝ≥0) :
    Measurable (girsanovDriver W θ H).uncurry :=
  hW.add ((measurable_fst.min measurable_const).coe_nnreal_real.const_mul θ)

omit mΩ in
/-- A path of the driver is continuous if the path of `W` is. -/
lemma continuous_girsanovDriver {ω : Ω} (hW : Continuous fun u ↦ W u ω) (θ : ℝ) (H : ℝ≥0) :
    Continuous fun u ↦ girsanovDriver W θ H u ω :=
  hW.add (continuous_const.mul
    (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))

include hW in
/-- The constant-price-of-risk Girsanov measure is a probability measure. -/
lemma constGirsanovMeasure_isProbabilityMeasure (θ : ℝ) (H : ℝ≥0) :
    IsProbabilityMeasure (constGirsanovMeasure hW hWmeas θ H) := by
  obtain ⟨V, hV⟩ := exists_approxSeq (μ := μ) H
    (isStronglyPredictable_const θ) (fun _ _ ↦ le_rfl)
  exact isProbabilityMeasure_predGirsanov (hW.isFilteredPreBrownian hWmeas) H
      (isStronglyPredictable_const θ)
    (fun _ _ ↦ le_rfl) V hV

include hW in
/-- **The driver is a Brownian motion for the filtration under `Q`.** Let `W` be a pre-Brownian
motion under `μ` for a filtration `𝓕`. For the constant price of risk `θ`, under `Q = Z_H·μ` the
process `W_u + θ min(u, H)` is an `𝓕`-pre-Brownian motion on all of `ℝ≥0`
(`Btheta_isFilteredPreBrownian_predictable_of_bdd`). The measure `Q` does not depend on `𝓕`: its
density is Wald's exponential (`ZTpred_const_ae_eq`). -/
theorem isFilteredPreBrownian_girsanovDriver {𝓕 : Filtration ℝ≥0 mΩ}
    (h𝓕 : IsFilteredPreBrownian W 𝓕 μ) (θ : ℝ) (H : ℝ≥0) :
    IsFilteredPreBrownian (girsanovDriver W θ H) 𝓕 (constGirsanovMeasure hW hWmeas θ H) := by
  have he : constGirsanovMeasure hW hWmeas θ H
      = μ.withDensity fun ω ↦ ENNReal.ofReal
          (ZTpred h𝓕 H (isStronglyPredictable_const θ) (fun _ _ ↦ le_rfl) ω) :=
    withDensity_congr_ae <| ((ZTpred_const_ae_eq (hW.isFilteredPreBrownian hWmeas) θ H).trans
      (ZTpred_const_ae_eq h𝓕 θ H).symm).mono fun _ e ↦ congrArg ENNReal.ofReal e
  rw [he, ← BthetaPred_const]
  exact Btheta_isFilteredPreBrownian_predictable_of_bdd h𝓕
    (isStronglyPredictable_const θ) (fun _ _ ↦ le_rfl) H

include hW in
/-- The driver is a pre-Brownian motion under `Q`, the hypothesis the contract theorems take. -/
theorem isPreBrownianReal_girsanovDriver (θ : ℝ) (H : ℝ≥0) :
    IsPreBrownianReal (girsanovDriver W θ H) (constGirsanovMeasure hW hWmeas θ H) :=
  (isFilteredPreBrownian_girsanovDriver hW hWmeas (hW.isFilteredPreBrownian hWmeas)
    θ H).toIsPreBrownianReal

omit mΩ in
/-- **The physical asset is the risk-neutral asset of the driver**, on every path. For `σ ≠ 0`,
`θ = (m − r)/σ` and a date `u ≤ H`, the physical price `S₀ exp((m − σ²/2)u + σ W_u)` is
`S₀ exp((r − σ²/2)u + σ W*_u)`: the drift `m` is exactly `r + σθ`. -/
theorem pathAssets_eq_girsanovDriver {S_0 m r σ : ℝ} (hσ : σ ≠ 0) {u H : ℝ≥0} (hu : u ≤ H)
    (ω : Ω) : pathAssets S_0 m σ W () u ω
      = pathAssets S_0 r σ (girsanovDriver W ((m - r) / σ) H) () u ω := by
  simp only [pathAssets, girsanovDriver, min_eq_left hu]
  congr 2
  field_simp
  ring

/-! ### Contracts on the physical asset -/

/-- The European call's observations: its asset at maturity. -/
lemma obsList_europeanCall (K : ℝ) (T : ℝ≥0) : (europeanCall K T).obsList = [((), T)] := by
  simp [europeanCall, europeanCallPayoff, Contract.obsList, Payoff.obsList]

/-- The observations of `Payoff.obsProd` are the observed dates. -/
lemma obsList_obsProd {ι : Type*} (i : ι) (ts : List ℝ≥0) :
    (Payoff.obsProd i ts).obsList = ts.map fun t ↦ (i, t) := by
  induction ts with
  | nil => simp [Payoff.obsProd, Payoff.obsList]
  | cons t ts ih => simp [Payoff.obsProd, Payoff.obsList, ih]

include hW in
/-- **Physical value is risk-neutral value.** For `σ ≠ 0` and any fixed-dated contract `c` whose
observation dates lie in the horizon `[0, H]`, its value on the physical asset
`pathAssets S₀ m σ W` under the Girsanov measure `Q` of `θ = (m − r)/σ` is its value on the
risk-neutral asset `pathAssets S₀ r σ W*` of the driver, for any deflator `D`. The physical drift
`m` enters only through `Q`. -/
theorem value_physical_eq_riskNeutral {S_0 m r σ : ℝ} (hσ : σ ≠ 0) (H : ℝ≥0) {D : ℝ≥0 → Ω → ℝ}
    (c : Contract Unit) (hc : c.FixedDated) (hH : ∀ p ∈ c.obsList, p.2 ≤ H) :
    c.value (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) D (pathAssets S_0 m σ W)
      = c.value (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) D
          (pathAssets S_0 r σ (girsanovDriver W ((m - r) / σ) H)) :=
  Contract.value_congr_ae c hc fun p hp ↦
    ae_of_all _ (pathAssets_eq_girsanovDriver hσ (hH p hp))

include hW in
/-- With nonzero volatility and a positive maturity inside the Girsanov horizon, the physical
market's call has the canonical Black–Scholes value under the Girsanov measure. The terminal
asset and discount are those of the canonical model by Brownian scaling and law invariance. -/
theorem value_europeanCall_physical_eq_bsCallPrice {S_0 K m r σ : ℝ} {T H : ℝ≥0}
    (hTH : T ≤ H) (hσ : σ ≠ 0) (hT : 0 < (T : ℝ)) :
    (europeanCall K T).value (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (fun _ _ ↦ Real.exp (-r * T)) (pathAssets S_0 m σ W)
      = bsCallPrice K r σ S_0 T := by
  let θ := (m - r) / σ
  let Q := constGirsanovMeasure hW hWmeas θ H
  let B := girsanovDriver W θ H
  let Z := fun ω ↦ B T ω / Real.sqrt T
  have hB := isPreBrownianReal_girsanovDriver hW hWmeas θ H
  have hZlaw : HasLaw Z (gaussianReal 0 1) Q := by
    simpa [Z] using scaled_isPreBrownian_eval_law B hB hT
  have hfix : (europeanCall K T).FixedDated := by simp [europeanCall, Contract.FixedDated]
  rw [value_physical_eq_riskNeutral hW hWmeas hσ H _ hfix (by simp [obsList_europeanCall, hTH]),
    Contract.value_congr_ae (Q := Q) (X := pathAssets S_0 r σ B) (Y := assets S_0 r σ T Z)
      (europeanCall K T) hfix (fun p hp ↦ by
        rw [obsList_europeanCall, List.mem_singleton] at hp
        subst hp
        exact .of_forall fun ω ↦ pathAssets_eq_bsTerminal _ hT S_0 r σ ω)]
  exact value_europeanCall_eq_bsCallPrice hZlaw K r σ S_0 T

include hW in
/-- The European call on the physical asset has the Black–Scholes closed form under the
Girsanov measure at any horizon `H ≥ T`, by the canonical price formula. -/
theorem value_europeanCall_physical {S_0 K m r σ : ℝ} {T H : ℝ≥0} (hTH : T ≤ H)
    (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < (T : ℝ)) :
    (europeanCall K T).value (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (fun _ _ ↦ Real.exp (-r * T)) (pathAssets S_0 m σ W)
      = S_0 * Phi (bsd1 S_0 K r σ T) - K * Real.exp (-r * T) * Phi (bsd2 S_0 K r σ T) := by
  rw [value_europeanCall_physical_eq_bsCallPrice hW hWmeas hTH hσ.ne' hT,
    bsCallPrice_eq_formula hS₀ hK hσ hT, bsCallFormula, neg_mul]

include hW in
/-- **The chooser on the physical asset** is worth the chooser price
`bsCallFormula K r σ S₀ T + bsPutFormula (K e^{−r(T−t₁)}) r σ S₀ t₁` under the Girsanov measure `Q`
of the market
price of risk `θ = (m − r)/σ`, for dates `T`, `t₁` in the horizon `[0, H]`. -/
theorem value_chooser_physical {S_0 K m r σ : ℝ} {T t₁ H : ℝ≥0} (hTH : T ≤ H) (ht₁H : t₁ ≤ H)
    (hT : 0 < (T : ℝ)) (ht₁ : 0 < (t₁ : ℝ)) (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) :
    (chooser K r T t₁).value (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (fun u _ ↦ Real.exp (-r * u)) (pathAssets S_0 m σ W)
      = chooserPrice S_0 K r σ T t₁ := by
  have := constGirsanovMeasure_isProbabilityMeasure hW hWmeas ((m - r) / σ) H
  have hB := isPreBrownianReal_girsanovDriver hW hWmeas ((m - r) / σ) H
  have hfix : (chooser K r T t₁).FixedDated := by
    simp [chooser, europeanCall, europeanPut, europeanPutPayoff, Contract.FixedDated]
  rw [value_physical_eq_riskNeutral hW hWmeas hσ.ne' H _ hfix fun p hp ↦ by
    simp only [chooser, europeanCall, europeanPut, europeanPutPayoff, Contract.obsList,
      Payoff.obsList,
      europeanCallPayoff, List.append_nil, List.nil_append, List.mem_append,
      List.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption]
  exact value_chooser hB hT ht₁ hS₀ hK hσ

include hW in
/-- **The geometric Asian call on the physical asset** is worth the call price at the effective
spot `geomAsianEffSpot` and volatility `geomAsianEffVol` under the Girsanov measure `Q` of the
market price of risk `θ = (m − r)/σ`, for averaging dates `τ i ≤ T` in the horizon `[0, H]`. -/
theorem value_geomAsianCall_physical {S_0 K m r σ : ℝ} {T H : ℝ≥0} {n : ℕ} (hn : 0 < n)
    (τ : Fin n → ℝ≥0) (hτT : ∀ i, τ i ≤ T) (hτH : ∀ i, τ i ≤ H) (hS₀ : 0 < S_0) (hK : 0 < K)
    (hσ : 0 < σ) (hT : 0 < (T : ℝ)) (hV : 0 < geomAsianVar τ) :
    (geomAsianCall K T τ).value (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (fun _ _ ↦ Real.exp (-r * T)) (pathAssets S_0 m σ W)
      = geomAsianEffSpot S_0 r σ T τ *
          Phi (bsd1 (geomAsianEffSpot S_0 r σ T τ) K r (geomAsianEffVol σ T τ) T)
        - K * Real.exp (-r * T) *
          Phi (bsd2 (geomAsianEffSpot S_0 r σ T τ) K r (geomAsianEffVol σ T τ) T) := by
  have := constGirsanovMeasure_isProbabilityMeasure hW hWmeas ((m - r) / σ) H
  have hB := isPreBrownianReal_girsanovDriver hW hWmeas ((m - r) / σ) H
  have hfix : (geomAsianCall K T τ).FixedDated := by simp [geomAsianCall, Contract.FixedDated]
  rw [value_physical_eq_riskNeutral hW hWmeas hσ.ne' H _ hfix fun p hp ↦ by
    simp only [geomAsianCall, Contract.obsList, Payoff.obsList, obsList_obsProd,
      List.append_nil, List.map_ofFn, List.mem_ofFn] at hp
    obtain ⟨j, rfl⟩ := hp
    exact hτH j]
  exact value_geomAsianCall hB hn τ hτT hS₀ hK hσ hT hV

end MathFinLib.Contracts.BlackScholes
