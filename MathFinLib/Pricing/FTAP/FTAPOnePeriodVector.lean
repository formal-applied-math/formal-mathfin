/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Martingales.TimeChange
public import MathFinLib.Pricing.FTAP.FTAP
public import MathFinLib.Pricing.FTAP.OnePeriodUtility
public import MathFinLib.Pricing.NoArbitrageCore
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# One-period FTAP on a general probability space (finite-dimensional market)

The Föllmer–Schied / one-period Dalang–Morton–Willinger Fundamental Theorem of Asset
Pricing for a discounted excess return `Y : Ω → F` valued in a **finite-dimensional**
real inner-product space `F` (the `d`-asset market is `F = EuclideanSpace ℝ (Fin d)`) and
**constant** portfolios `θ ∈ F` (trivial initial information) on an **arbitrary**
probability space `(Ω, P)`: no arbitrage ⟺ there is an equivalent martingale measure
`Q ~ P` with `Y` integrable and `E_Q[Y] = 0 ∈ F`.

This is the `d`-asset generalisation of the scalar `Pricing/FTAP/FTAPOnePeriod.lean`, which is
its `F = ℝ` corollary and has no proofs of its own. The forward direction is
`MathFinLib.IsEMM.noArbitrage` (`Pricing/FTAP/FTAP.lean`) at horizon `1`.

The backward direction is the optimal portfolio of one investor. `x ↦ -softplus (-x)`, with
`softplus u = log (1 + eᵘ)`, is a strictly increasing and strictly concave utility bounded above,
and its expected disutility at a portfolio is the **softplus potential** `θ ↦ E[log(1 + exp⟪θ,Y⟫)]`
at the opposite one. So the theorems of `Pricing/FTAP/OnePeriodUtility.lean` say, for an integrable
`Y`, that the potential has a minimiser `θ*` if and only if there is no arbitrage
(`exists_forall_potential_le_iff_noArbitrage`), and that the minimisers are the portfolios whose
logistic weight `σ(⟪θ*,Y⟫) ∈ (0, 1)`, normalised, is the density of an equivalent martingale measure
(`forall_potential_le_iff_isCentringMeasure`). The measure is **explicit**: a bounded logistic tilt,
the softplus analogue of the exponential Esscher measure of
`exists_isCentringMeasure_tilted_iff_noArbitrage` rather than the Esscher measure itself, which
needs exponential moments. A `Y` that is not integrable is first made so by the equivalent change of
measure with density proportional to `(1 + ‖Y‖)⁻¹`. No Hahn–Banach, no L⁰-cone closedness, no
measurable selection.

## Scope

One trading period, a **finite-dimensional** market `F`, **trivial `ℱ₀`** (constant `θ`), and an
arbitrary `(Ω, P)`. **No non-redundancy hypothesis**: redundant assets (a `θ ≠ 0` with `⟪θ,Y⟫ = 0`
a.e.) leave the potential unchanged, and the existence theorem for optimal portfolios allows for
them. The theorem for finitely many periods and predictable strategies is
`Pricing/FTAP/DalangMortonWillinger.lean`; it uses the potential of this file with a quadratic
penalty (`Pricing/FTAP/TikhonovPotential.lean`) and a measurable selection of its minimisers.

## The one-period EMM of the library

`IsCentringMeasure` here is the library's one notion of an equivalent martingale measure for a
single trading period; `MathFinLib.IsEMM` is the one notion for every horizon, and the scalar
`OnePeriod.IsEMM` and the finite-state `HasEMMMultiState` are encodings of this one. The
encodings are proved equivalent to it, and the continuous-time notion restricts to it:

* the scalar `OnePeriod.IsEMM` (`Pricing/FTAP/FTAPOnePeriod.lean`) is defined as this notion
  at `F = ℝ`, and its no-arbitrage condition is this one at `F = ℝ`
  (`OnePeriod.noArbitrage_iff_vector`);
* the finite-state `HasEMMMultiState` (`Pricing/FTAP/FTAPMultiState.lean`) holds iff this
  notion has a witness on `Ω = Fin N` with the asset returns as an `ℝᴹ`-valued `Y`
  (`hasEMMMultiState_iff_exists_isEMM`);
* the discrete-time `MathFinLib.IsEMM` at horizon `1` with trivial `𝓕 0`
  (`Pricing/FTAP/FTAPDiscrete.lean`) is the scalar one for `Y = S 1 − S 0` on a finite space
  (`isEMM_one_iff_onePeriod`), and this one for `Y = S 1 − S 0` on any space
  (`isEMM_one_iff_isCentringMeasure`);
* a continuous-time `IsEMM` gives this notion for every increment
  `S t − S s` (`IsEMM.increment`, in `Pricing/FTAP/FTAPDiscrete.lean`).

## Main definitions

`NoArbitrage`, `IsCentringMeasure` and `gainsKernel` are in `Pricing/FTAP/OnePeriodUtility.lean`.

* `softplus`, `logistic`: `log (1 + eᵘ)` and its derivative `eᵘ / (1 + eᵘ)`.
* `potential`: the softplus potential `θ ↦ ∫ softplus ⟪θ, Y⟫ ∂P`, whose minimisers give the
  equivalent martingale measures with a logistic density.

## Main results

* `ftap_one_period_vector`: no arbitrage iff there is an equivalent martingale measure.
* `exists_forall_potential_le_iff_noArbitrage`: for an integrable `Y`, the potential has a minimiser
  iff there is no arbitrage.
* `forall_potential_le_iff_isCentringMeasure`: for an integrable `Y`, `θ` minimises the potential
  iff the normalised logistic weight at `θ` is the density of an equivalent martingale measure.
* `isEMM_one_iff_isCentringMeasure`: the one-period notion is the discrete-time one at horizon `1`.
* `isOptimalPortfolio_iff_isEMM`: a portfolio is optimal iff marginal utility at its wealth,
  normalised, is the density of an equivalent martingale measure of the one-step market.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §1.2

## Tags

fundamental theorem of asset pricing, softplus potential, d-asset market, no arbitrage,
logistic tilt, Dalang–Morton–Willinger, JEL G13, MSC 91G20, MSC 90C25
-/

@[expose] public section

namespace MathFinLib.OnePeriodVector

open MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] (Y : Ω → F)

omit [MeasurableSpace F] [BorelSpace F] [IsProbabilityMeasure P] in
/-- **At horizon `1` the discrete-time EMM is the vector one-period EMM.** On a general sample
space, with `𝓕 0 = ⊥` and an `F`-valued price `S` adapted, `Q` is an equivalent martingale measure
for the one-step market iff it is one for the one-period excess return `S 1 − S 0`: the price
`S 0` is a constant, so the one-step martingale condition `S 0 = E_Q[S 1 | ⊥]` is
`E_Q[S 1 − S 0] = 0`. The finite-`Ω` scalar form is `isEMM_one_iff_onePeriod`. -/
theorem isEMM_one_iff_isCentringMeasure {𝓕 : Filtration ℕ mΩ} {S : ℕ → Ω → F}
    (hS : StronglyAdapted 𝓕 S) (h0 : 𝓕 0 = ⊥) {Q : Measure Ω} :
    MathFinLib.IsEMM 𝓕 P S 1 Q ↔ IsCentringMeasure P (S 1 - S 0) Q := by
  constructor
  · intro hQ
    have := hQ.isProb
    have h1 := hQ.integrable (t := 1) le_rfl
    have h0' := hQ.integrable (t := 0) (Nat.zero_le 1)
    refine ⟨hQ.toIsEquivProbMeasure, h1.sub h0', ?_⟩
    have hm : ∫ ω, S 0 ω ∂Q = ∫ ω, S 1 ω ∂Q := by
      rw [← integral_congr_ae (hQ.condExp_eq (Nat.zero_le 1) le_rfl), integral_condExp (𝓕.le 0)]
    change ∫ ω, (S 1 ω - S 0 ω) ∂Q = 0
    rw [integral_sub h1 h0', hm, sub_self]
  · intro hQ
    have := hQ.isProb
    have hS0 : StronglyMeasurable[𝓕 0] (S 0) := hS 0
    rw [h0] at hS0
    obtain ⟨c, hc⟩ := stronglyMeasurable_bot_iff.mp hS0
    have hI0 : Integrable (S 0) Q := by rw [hc]; exact integrable_const c
    have hI1 : Integrable (S 1) Q :=
      (hQ.int.add hI0).congr (.of_forall fun ω ↦ by simp)
    refine .of_condExp_succ hQ.toIsEquivProbMeasure (fun t _ ↦ hS t)
      (fun t ht ↦ by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
        exacts [hI0, hI1])
      fun t ht ↦ ?_
    obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    rw [h0, condExp_bot, hc]
    have hfair : ∫ ω, (S 1 ω - S 0 ω) ∂Q = 0 := hQ.fair
    rw [integral_sub hI1 hI0, hc, integral_const, probReal_univ, one_smul] at hfair
    exact Filter.Eventually.of_forall fun _ ↦ (sub_eq_zero.mp hfair).symm

/-- **Marginal utility at an optimal wealth is the density of an equivalent martingale measure of
the one-step market.** Let `S` be an adapted discounted price with `𝓕 0 = ⊥`, `u` a concave,
strictly increasing and differentiable utility, and `θ` a holding near which every holding has
finite expected utility of the wealth `w + ⟪θ, S 1 − S 0⟫`. Then `θ` is optimal if and only if
marginal utility at that wealth, normalised, is the density of an equivalent martingale measure up
to the horizon `1`. This is `isOptimalPortfolio_iff_isCentringMeasure` for the excess return
`S 1 − S 0`. -/
theorem isOptimalPortfolio_iff_isEMM {𝓕 : Filtration ℕ mΩ} {S : ℕ → Ω → F}
    (hS : StronglyAdapted 𝓕 S) (h0 : 𝓕 0 = ⊥) {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u)
    (hmono : StrictMono u) (hd : Differentiable ℝ u) {w : ℝ} {θ : F}
    (hfin : ∀ᶠ θ' in nhds θ, Integrable (fun ω ↦ u (w + inner ℝ θ' ((S 1 - S 0) ω))) P) :
    IsOptimalPortfolio P (S 1 - S 0) u w θ ↔
      MathFinLib.IsEMM 𝓕 P S 1 (P.withDensity fun ω ↦ ENNReal.ofReal
        (deriv u (w + inner ℝ θ ((S 1 - S 0) ω)) /
          ∫ x, deriv u (w + inner ℝ θ ((S 1 - S 0) x)) ∂P)) :=
  (isOptimalPortfolio_iff_isCentringMeasure
    (((hS 1).mono (𝓕.le 1)).sub ((hS 0).mono (𝓕.le 0))).measurable.aemeasurable hu hmono hd
      hfin).trans (isEMM_one_iff_isCentringMeasure P hS h0).symm

omit [IsProbabilityMeasure P] in
/-- **Forward direction**: an equivalent martingale measure precludes arbitrage. The one-period
market is the horizon-`1` market with `𝓕 0 = ⊥`, the `F`-valued price `S 0 = 0`, `S 1 = Y` and the
constant holding `θ`: `E_Q[Y] = 0` makes `S` a `Q`-martingale up to the horizon
(`isEMM_one_iff_isCentringMeasure`), the gain is `⟪θ, S 1 − S 0⟫ = ⟪θ, Y⟫`, and
`MathFinLib.IsEMM.noArbitrage` does the rest. -/
theorem noArbitrage_of_isEMM (hY : Measurable Y) {Q : Measure Ω} (hQ : IsCentringMeasure P Y Q) :
    NoArbitrage P Y := by
  have := hQ.isProb
  intro θ hpos
  let 𝓕 := Filtration.twoStep Ω
  have h0 : 𝓕 0 = ⊥ := Filtration.twoStep_zero Ω
  have h1 (n : ℕ) (hn : n ≠ 0) : 𝓕 n = mΩ := Filtration.twoStep_of_ne_zero hn
  let S : ℕ → Ω → F := fun n ω ↦ if n = 0 then 0 else Y ω
  have hS0 : S 0 = 0 := funext fun ω ↦ ite_eq_left rfl
  have hS1 : S 1 = Y := funext fun ω ↦ ite_eq_right one_ne_zero
  have hgain : martingaleTransform (fun _ _ ↦ θ) S 1 = fun ω ↦ inner ℝ θ (Y ω) := by
    funext ω; simp [martingaleTransform, hS0, hS1]
  have hE : MathFinLib.IsEMM 𝓕 P S 1 Q :=
    (isEMM_one_iff_isCentringMeasure P (fun n ↦ by
      by_cases hn : n = 0
      · subst hn; rw [hS0]; exact stronglyMeasurable_zero
      · have hSn : S n = Y := funext fun ω ↦ ite_eq_right hn
        rw [hSn]; exact hY.stronglyMeasurable.mono (h1 n hn).ge) h0).mpr
      (by rw [hS0, hS1, sub_zero]; exact hQ)
  have hnull := hE.noArbitrage (fun _ _ ↦ θ) (fun _ _ ↦ stronglyMeasurable_const)
    ⟨‖θ‖, fun _ _ _ ↦ le_rfl⟩ (by rw [hgain]; exact hpos)
  rwa [hgain] at hnull

/-! ### The softplus potential and its logistic derivative

`softplus u = log(1+eᵘ)` is the smooth convex penalty whose derivative is the **logistic**
`σ(u) = eᵘ/(1+eᵘ) ∈ (0,1)`. The bound `0 ≤ softplus u ≤ |u| + log 2` gives integrability of the
potential's integrand for an integrable `Y`; `σ ∈ (0,1)` gives the uniform `L¹` domination for
differentiating under the integral, which `Pricing/FTAP/TikhonovPotential.lean` uses. -/

/-- Softplus penalty `log(1 + eᵘ)`. -/
noncomputable def softplus (u : ℝ) : ℝ := Real.log (1 + Real.exp u)

/-- Logistic function `eᵘ/(1 + eᵘ) = σ(u)`, the derivative of `softplus`. -/
noncomputable def logistic (u : ℝ) : ℝ := Real.exp u / (1 + Real.exp u)

lemma logistic_pos (u : ℝ) : 0 < logistic u := by rw [logistic]; positivity

lemma logistic_lt_one (u : ℝ) : logistic u < 1 := by
  rw [logistic, div_lt_one (by positivity)]; linarith [Real.exp_pos u]

lemma softplus_nonneg (u : ℝ) : 0 ≤ softplus u := by
  rw [softplus]; exact Real.log_nonneg (by linarith [Real.exp_pos u])

/-- `softplus u ≤ |u| + log 2`: the linear-growth upper bound giving `L¹`-integrability. -/
lemma softplus_le (u : ℝ) : softplus u ≤ |u| + Real.log 2 := by
  rw [softplus]
  have hb : 1 + Real.exp u ≤ 2 * Real.exp |u| := by
    have h1 : Real.exp u ≤ Real.exp |u| := Real.exp_le_exp.mpr (le_abs_self u)
    have h2 : (1 : ℝ) ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
    linarith
  calc Real.log (1 + Real.exp u) ≤ Real.log (2 * Real.exp |u|) :=
        Real.log_le_log (by positivity) hb
    _ = |u| + Real.log 2 := by
        rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]; ring

/-- `softplus` is differentiable with derivative the logistic `σ`. -/
lemma hasDerivAt_softplus (u : ℝ) : HasDerivAt softplus (logistic u) u := by
  have h2 : (1 : ℝ) + Real.exp u ≠ 0 := by positivity
  have h1 : HasDerivAt (fun v ↦ 1 + Real.exp v) (Real.exp u) u := by
    simpa using (Real.hasDerivAt_exp u).const_add 1
  have h3 := (Real.hasDerivAt_log h2).comp u h1
  rw [show logistic u = (1 + Real.exp u)⁻¹ * Real.exp u from by rw [logistic, div_eq_inv_mul]]
  exact h3

lemma continuous_softplus : Continuous softplus := by
  have hpos : ∀ u : ℝ, (0 : ℝ) < 1 + Real.exp u := fun u ↦ by positivity
  exact (continuous_const.add Real.continuous_exp).log (fun u ↦ (hpos u).ne')

lemma continuous_logistic : Continuous logistic := by
  have hpos : ∀ u : ℝ, (0 : ℝ) < 1 + Real.exp u := fun u ↦ by positivity
  exact Real.continuous_exp.div (continuous_const.add Real.continuous_exp) (fun u ↦ (hpos u).ne')

/-- The **softplus potential** `f(θ) = ∫ softplus⟪θ,Y⟫ ∂P`. It has a minimiser exactly when there is
no arbitrage, and a minimiser gives an equivalent martingale measure, both for an integrable `Y`. -/
noncomputable def potential (θ : F) : ℝ :=
  ∫ ω, softplus (inner ℝ θ (Y ω)) ∂P

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- `softplus⟪θ,Y⟫` is `P`-integrable, dominated by `‖θ‖‖Y‖ + log 2`. -/
lemma integrable_softplus_inner (hYint : Integrable Y P) (θ : F) :
    Integrable (fun ω ↦ softplus (inner ℝ θ (Y ω))) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ softplus (inner ℝ θ (Y ω))) P :=
    continuous_softplus.comp_aestronglyMeasurable
      ((continuous_const.inner continuous_id).comp_aestronglyMeasurable hYint.aestronglyMeasurable)
  refine Integrable.mono' (g := fun ω ↦ ‖θ‖ * ‖Y ω‖ + Real.log 2) ?_ hmeas ?_
  · exact (hYint.norm.const_mul ‖θ‖).add (integrable_const _)
  · filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (softplus_nonneg _)]
    exact (softplus_le _).trans (by gcongr; exact abs_real_inner_le_norm _ _)

/-- **Directional derivative of the potential**. For `Y ∈ L¹`, `t ↦ f(θ + t•u)` is
differentiable at `0` with derivative `∫ σ⟪θ,Y⟫ · ⟪u,Y⟫ ∂P` — differentiation under the
integral, dominated by `‖u‖‖Y‖` since `σ ∈ (0,1)`. -/
lemma hasDerivAt_potential_dir (hY : Measurable Y) (hYint : Integrable Y P) (θ u : F) :
    HasDerivAt (fun t : ℝ ↦ potential P Y (θ + t • u))
      (∫ ω, logistic (inner ℝ θ (Y ω)) * inner ℝ u (Y ω) ∂P) 0 := by
  have hbmeas : Measurable (fun ω ↦ inner ℝ u (Y ω)) := measurable_const.inner hY
  have hexp : ∀ (t : ℝ) (ω : Ω),
      inner ℝ (θ + t • u) (Y ω) = inner ℝ θ (Y ω) + t * inner ℝ u (Y ω) := fun t ω ↦ by
    rw [inner_add_left, real_inner_smul_left]
  set Φ : ℝ → Ω → ℝ :=
    fun t ω ↦ softplus (inner ℝ θ (Y ω) + t * inner ℝ u (Y ω)) with hΦ
  set Φ' : ℝ → Ω → ℝ :=
    fun t ω ↦ logistic (inner ℝ θ (Y ω) + t * inner ℝ u (Y ω)) * inner ℝ u (Y ω) with hΦ'
  have hmeas_arg : ∀ t : ℝ, AEStronglyMeasurable
      (fun ω ↦ inner ℝ θ (Y ω) + t * inner ℝ u (Y ω)) P :=
    fun t ↦ ((measurable_const.inner hY).add (hbmeas.const_mul t)).aestronglyMeasurable
  have hΦ_meas : ∀ᶠ t in nhds (0 : ℝ), AEStronglyMeasurable (Φ t) P :=
    Filter.Eventually.of_forall fun t ↦
      continuous_softplus.comp_aestronglyMeasurable (hmeas_arg t)
  have hΦ_int : Integrable (Φ 0) P := by
    simp only [hΦ, zero_mul, add_zero]; exact integrable_softplus_inner P Y hYint θ
  have hΦ'_meas : AEStronglyMeasurable (Φ' 0) P :=
    (continuous_logistic.comp_aestronglyMeasurable (hmeas_arg 0)).mul hbmeas.aestronglyMeasurable
  have h_bound : ∀ᵐ ω ∂P, ∀ x ∈ (Set.univ : Set ℝ), ‖Φ' x ω‖ ≤ ‖u‖ * ‖Y ω‖ := by
    filter_upwards with ω x _
    rw [hΦ', Real.norm_eq_abs, abs_mul]
    have h1 : |logistic (inner ℝ θ (Y ω) + x * inner ℝ u (Y ω))| ≤ 1 := by
      rw [abs_of_pos (logistic_pos _)]; exact (logistic_lt_one _).le
    have h2 : |inner ℝ u (Y ω)| ≤ ‖u‖ * ‖Y ω‖ := abs_real_inner_le_norm u (Y ω)
    calc |logistic (inner ℝ θ (Y ω) + x * inner ℝ u (Y ω))| * |inner ℝ u (Y ω)|
        ≤ 1 * (‖u‖ * ‖Y ω‖) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = ‖u‖ * ‖Y ω‖ := one_mul _
  have h_diff : ∀ᵐ ω ∂P, ∀ x ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun t ↦ Φ t ω) (Φ' x ω) x := by
    filter_upwards with ω x _
    have haff : HasDerivAt (fun t : ℝ ↦ inner ℝ θ (Y ω) + t * inner ℝ u (Y ω))
        (inner ℝ u (Y ω)) x := by
      simpa using ((hasDerivAt_id x).mul_const (inner ℝ u (Y ω))).const_add (inner ℝ θ (Y ω))
    have hc := (hasDerivAt_softplus _).comp x haff
    simpa only [hΦ, hΦ', Function.comp_def] using hc
  obtain ⟨-, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
    (bound := fun ω ↦ ‖u‖ * ‖Y ω‖) Filter.univ_mem hΦ_meas hΦ_int hΦ'_meas h_bound
    (hYint.norm.const_mul ‖u‖) h_diff
  have hpot : (fun t : ℝ ↦ potential P Y (θ + t • u)) = fun t ↦ ∫ ω, Φ t ω ∂P := by
    funext t; simp only [potential, hΦ]
    exact integral_congr_ae (by filter_upwards with ω; rw [hexp t ω])
  have hval : (∫ ω, Φ' 0 ω ∂P) = ∫ ω, logistic (inner ℝ θ (Y ω)) * inner ℝ u (Y ω) ∂P := by
    refine integral_congr_ae ?_; filter_upwards with ω; simp only [hΦ', zero_mul, add_zero]
  rw [hpot, ← hval]; exact hderiv

/-- `softplus` is `1`-Lipschitz (its derivative `σ` lies in `(0,1)`). -/
lemma lipschitzWith_softplus : LipschitzWith 1 softplus := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x ↦ (hasDerivAt_softplus x).differentiableAt) fun x ↦ ?_
  rw [(hasDerivAt_softplus x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one,
    Real.norm_eq_abs, abs_of_pos (logistic_pos x)]
  exact (logistic_lt_one x).le

omit [IsProbabilityMeasure P] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- For a `1`-Lipschitz `φ`, the averaged map `θ ↦ ∫ φ⟪θ,Y⟫ ∂P` is `(∫‖Y‖)`-Lipschitz
(`φ` is `1`-Lipschitz and `θ ↦ ⟪θ,Y ω⟫` is `‖Y ω‖`-Lipschitz, by Cauchy–Schwarz). -/
lemma lipschitzWith_integral_inner {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ)
    (hint : ∀ θ : F, Integrable (fun ω ↦ φ (inner ℝ θ (Y ω))) P)
    (hYint : Integrable Y P) :
    LipschitzWith (∫ ω, ‖Y ω‖ ∂P).toNNReal (fun θ ↦ ∫ ω, φ (inner ℝ θ (Y ω)) ∂P) := by
  have hnn : 0 ≤ ∫ ω, ‖Y ω‖ ∂P := integral_nonneg fun ω ↦ norm_nonneg _
  refine LipschitzWith.of_dist_le_mul fun θ θ' ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ hnn, ← integral_sub (hint θ) (hint θ'), dist_eq_norm]
  have hbound : ∀ ω, ‖φ (inner ℝ θ (Y ω)) - φ (inner ℝ θ' (Y ω))‖ ≤ ‖Y ω‖ * ‖θ - θ'‖ := by
    intro ω
    have h1 := hφ.dist_le_mul (inner ℝ θ (Y ω)) (inner ℝ θ' (Y ω))
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h1
    calc ‖φ (inner ℝ θ (Y ω)) - φ (inner ℝ θ' (Y ω))‖
        = |φ (inner ℝ θ (Y ω)) - φ (inner ℝ θ' (Y ω))| := Real.norm_eq_abs _
      _ ≤ |inner ℝ θ (Y ω) - inner ℝ θ' (Y ω)| := h1
      _ = |inner ℝ (θ - θ') (Y ω)| := by rw [inner_sub_left]
      _ ≤ ‖Y ω‖ * ‖θ - θ'‖ := by rw [mul_comm]; exact abs_real_inner_le_norm (θ - θ') (Y ω)
  calc |∫ ω, (φ (inner ℝ θ (Y ω)) - φ (inner ℝ θ' (Y ω))) ∂P|
      ≤ ∫ ω, ‖φ (inner ℝ θ (Y ω)) - φ (inner ℝ θ' (Y ω))‖ ∂P := abs_integral_le_integral_abs ..
    _ ≤ ∫ ω, ‖Y ω‖ * ‖θ - θ'‖ ∂P :=
        integral_mono_ae ((hint θ).sub (hint θ')).norm (hYint.norm.mul_const _)
          (Filter.Eventually.of_forall hbound)
    _ = (∫ ω, ‖Y ω‖ ∂P) * ‖θ - θ'‖ := integral_mul_const _ _

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- The potential is continuous. -/
lemma continuous_potential (hYint : Integrable Y P) : Continuous (potential P Y) :=
  (lipschitzWith_integral_inner P Y lipschitzWith_softplus
    (integrable_softplus_inner P Y hYint) hYint).continuous

omit [IsProbabilityMeasure P] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- `max⟪θ,Y⟫ 0` is `P`-integrable (dominated by `‖θ‖‖Y‖`). -/
lemma integrable_posPart_inner (hYint : Integrable Y P) (θ : F) :
    Integrable (fun ω ↦ max (inner ℝ θ (Y ω)) 0) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ max (inner ℝ θ (Y ω)) 0) P :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable
      ((continuous_const.inner continuous_id).comp_aestronglyMeasurable hYint.aestronglyMeasurable)
  refine Integrable.mono' (hYint.norm.const_mul ‖θ‖) hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), max_le_iff]
  exact ⟨(le_abs_self _).trans (abs_real_inner_le_norm θ (Y ω)), by positivity⟩

omit [IsProbabilityMeasure P] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- The positive-gain average `g(θ) = ∫⟪θ,Y⟫⁺ ∂P` is continuous. -/
lemma continuous_gainsPos (hYint : Integrable Y P) :
    Continuous (fun θ ↦ ∫ ω, max (inner ℝ θ (Y ω)) 0 ∂P) :=
  (lipschitzWith_integral_inner P Y Lp.lipschitzWith_pos_part
    (integrable_posPart_inner P Y hYint) hYint).continuous

/-! ### The softplus investor

`x ↦ -softplus (-x)` is a utility function: strictly increasing, strictly concave, bounded above by
`0`, with marginal utility `σ(-x) ∈ (0, 1)`. Its expected disutility at the portfolio `θ` is the
potential at `-θ`, so the theorems on optimal portfolios (`OnePeriodUtility.lean`) are statements
about minimisers of the potential. For an integrable `Y` every portfolio has finite expected
utility, because `softplus` grows linearly. -/

/-- The logistic function is strictly increasing. -/
lemma strictMono_logistic : StrictMono logistic := fun a b h ↦ by
  rw [logistic, logistic, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [Real.exp_lt_exp.2 h]

/-- The marginal utility of `x ↦ -softplus (-x)` is `σ(-x)`. -/
lemma hasDerivAt_neg_softplus_neg (x : ℝ) :
    HasDerivAt (fun x ↦ -softplus (-x)) (logistic (-x)) x := by
  simpa using ((hasDerivAt_softplus (-x)).comp x (hasDerivAt_neg x)).fun_neg

lemma deriv_neg_softplus_neg : deriv (fun x ↦ -softplus (-x)) = fun x ↦ logistic (-x) :=
  funext fun x ↦ (hasDerivAt_neg_softplus_neg x).deriv

/-- The utility `x ↦ -softplus (-x)` is strictly concave: its derivative `σ(-x)` is strictly
decreasing. -/
lemma strictConcaveOn_neg_softplus_neg :
    StrictConcaveOn ℝ Set.univ fun x ↦ -softplus (-x) :=
  StrictAnti.strictConcaveOn_univ_of_deriv (continuous_softplus.comp continuous_neg).neg (by
    rw [deriv_neg_softplus_neg]
    exact fun a b h ↦ strictMono_logistic (neg_lt_neg h))

/-- The utility `x ↦ -softplus (-x)` is strictly increasing: its derivative is positive. -/
lemma strictMono_neg_softplus_neg : StrictMono fun x ↦ -softplus (-x) :=
  strictMono_of_deriv_pos fun x ↦ by rw [deriv_neg_softplus_neg]; exact logistic_pos _

variable {P Y}

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- For an integrable `Y`, a portfolio `θ` is optimal for the utility `x ↦ -softplus (-x)` from zero
capital if and only if `-θ` minimises the softplus potential. -/
lemma isOptimalPortfolio_neg_softplus_neg_iff (hYint : Integrable Y P) {θ : F} :
    IsOptimalPortfolio P Y (fun x ↦ -softplus (-x)) 0 θ ↔
      ∀ θ', potential P Y (-θ) ≤ potential P Y θ' := by
  have hval (θ : F) : ∫ ω, -softplus (-(0 + inner ℝ θ (Y ω))) ∂P = -potential P Y (-θ) := by
    simp only [potential, zero_add, inner_neg_left, integral_neg]
  have hint (θ : F) : Integrable (fun ω ↦ -softplus (-(0 + inner ℝ θ (Y ω)))) P := by
    simpa only [zero_add, inner_neg_left] using (integrable_softplus_inner P Y hYint (-θ)).fun_neg
  refine ⟨fun h θ' ↦ ?_, fun h ↦ ⟨hint θ, fun θ' _ ↦ ?_⟩⟩
  · have := h.isMaxOn (hint (-θ'))
    simp only [Set.mem_ofPred_eq, hval, neg_neg] at this
    exact neg_le_neg_iff.1 this
  · simp only [Set.mem_ofPred_eq, hval]
    exact neg_le_neg (h _)

/-- **The softplus potential of an integrable `Y` has a minimiser if and only if there is no
arbitrage**: `exists_isOptimalPortfolio_iff_noArbitrage` for the utility `x ↦ -softplus (-x)`. -/
theorem exists_forall_potential_le_iff_noArbitrage (hYint : Integrable Y P) :
    (∃ θ₀, ∀ θ, potential P Y θ₀ ≤ potential P Y θ) ↔ NoArbitrage P Y := by
  rw [← exists_isOptimalPortfolio_iff_noArbitrage hYint.aemeasurable
    strictConcaveOn_neg_softplus_neg.concaveOn strictMono_neg_softplus_neg
    ⟨0, by rintro _ ⟨x, rfl⟩; exact neg_nonpos.2 (softplus_nonneg _)⟩ 0]
  simp only [isOptimalPortfolio_neg_softplus_neg_iff hYint]
  exact ⟨fun ⟨θ, h⟩ ↦ ⟨-θ, by rwa [neg_neg]⟩, fun ⟨θ, h⟩ ↦ ⟨-θ, h⟩⟩

/-- **The minimisers of the softplus potential are the logistic pricing measures.** For an
integrable `Y`, `θ₀` minimises the potential if and only if the density `σ⟪θ₀, Y⟫`, normalised, is
that of an equivalent martingale measure: `isOptimalPortfolio_iff_isCentringMeasure` for the utility
`x ↦ -softplus (-x)`. -/
theorem forall_potential_le_iff_isCentringMeasure (hYint : Integrable Y P) {θ₀ : F} :
    (∀ θ, potential P Y θ₀ ≤ potential P Y θ) ↔
      IsCentringMeasure P Y (P.withDensity fun ω ↦ ENNReal.ofReal
        (logistic (inner ℝ θ₀ (Y ω)) / ∫ x, logistic (inner ℝ θ₀ (Y x)) ∂P)) := by
  have h := isOptimalPortfolio_neg_softplus_neg_iff hYint (θ := -θ₀)
  rw [neg_neg] at h
  rw [← h, isOptimalPortfolio_iff_isCentringMeasure hYint.aemeasurable
    strictConcaveOn_neg_softplus_neg.concaveOn strictMono_neg_softplus_neg
    (fun x ↦ (hasDerivAt_neg_softplus_neg x).differentiableAt) (.of_forall fun θ ↦ by
      simpa only [zero_add, inner_neg_left] using
        (integrable_softplus_inner P Y hYint (-θ)).fun_neg)]
  simp only [deriv_neg_softplus_neg, zero_add, inner_neg_left, neg_neg]

variable (P Y)

/-- **Integrable backward direction** (finite-dim market). For an integrable `Y`, no arbitrage gives
an equivalent martingale measure: its density is the logistic weight `σ⟪θ₀, Y⟫`, normalised, at a
minimiser `θ₀` of the softplus potential. -/
theorem exists_isEMM_of_noArbitrage_integrable (hYint : Integrable Y P) (hNA : NoArbitrage P Y) :
    ∃ Q, IsCentringMeasure P Y Q :=
  have ⟨_, hmin⟩ := (exists_forall_potential_le_iff_noArbitrage hYint).2 hNA
  ⟨_, (forall_potential_le_iff_isCentringMeasure hYint).1 hmin⟩

/-- **General backward direction** (finite-dim market, integrability dropped). For an a.e.
measurable `Y`, no arbitrage gives an EMM. Pass to the equivalent probability measure `P̃` whose
density is the weight `(1 + ‖Y‖)⁻¹`, normalised, under which `Y` is integrable; no arbitrage is an
a.e. notion preserved by `P̃ ~ P`, so the integrable backward direction applies, and `Q ~ P̃ ~ P` by
transitivity. -/
theorem exists_isEMM_of_noArbitrage (hY : AEMeasurable Y P) (hNA : NoArbitrage P Y) :
    ∃ Q, IsCentringMeasure P Y Q := by
  have hpos (ω : Ω) : 0 < (1 + ‖Y ω‖)⁻¹ := by positivity
  have hw : Integrable (fun ω ↦ (1 + ‖Y ω‖)⁻¹) P :=
    .of_bound (hY.norm.const_add 1).inv.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hpos ω).le]
      exact inv_le_one_of_one_le₀ (by linarith [norm_nonneg (Y ω)]))
  have hP := (isEquivProbMeasure_withDensity_div_integral_iff hpos).2 hw
  have := hP.isProb
  obtain ⟨Q, hQ⟩ := exists_isEMM_of_noArbitrage_integrable _ Y
    ((integrable_withDensity_div_integral_iff hpos hw).2
      (.of_bound (hw.aestronglyMeasurable.smul hY.aestronglyMeasurable) 1 (ae_of_all _ fun ω ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hpos ω).le, inv_mul_le_one₀ (by positivity)]
        linarith)))
    fun θ h ↦ hP.ac.ae_eq (hNA θ (hP.ac'.ae_le h))
  exact ⟨Q, hQ.toIsEquivProbMeasure.comp hP, hQ.int, hQ.fair⟩

/-- **One-period Fundamental Theorem of Asset Pricing**, finite-dimensional market, general
`Ω`. For a measurable `F`-valued discounted excess return `Y` (`F = EuclideanSpace ℝ (Fin
d)` is the `d`-asset case), no arbitrage holds iff there is an equivalent martingale
measure `Q ~ P` with `Y` integrable and `E_Q[Y] = 0`. The backward direction is
explicit: the density is the marginal utility at an optimal wealth, for the utility
`x ↦ -softplus (-x)` and, when `Y` is not integrable, an equivalent reference measure that makes it
so. It needs no Hahn–Banach, no L⁰-cone closedness, no measurable selection, and
**no non-redundancy hypothesis**. -/
theorem ftap_one_period_vector (hY : Measurable Y) :
    NoArbitrage P Y ↔ ∃ Q, IsCentringMeasure P Y Q :=
  ⟨fun hNA ↦ exists_isEMM_of_noArbitrage P Y hY.aemeasurable hNA,
   fun ⟨_, hQ⟩ ↦ noArbitrage_of_isEMM P Y hY hQ⟩

end MathFinLib.OnePeriodVector
