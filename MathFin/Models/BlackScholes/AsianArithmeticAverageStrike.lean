/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.BlackScholes.ForwardStart
public import MathFin.Models.BlackScholes.Market
public import MathFin.Models.BlackScholes.PDE
public import MathFin.Probability.Gaussian.StandardNormal
public import MathFin.Probability.Martingales.CondExpCallJensen

/-!
# Discrete arithmetic average-strike Asian option: a conditioning lower bound

The payoff `(S_T − A)⁺` with `A = (1/N) ∑ᵢ S_{tᵢ}` has no exact closed form under geometric
Brownian motion. This file proves the pieces of a lower bound obtained by conditioning
in the manner of Rogers and Shi (1995): for a Gaussian variable `Z`, Jensen's inequality gives

  `E[(S_T − A)⁺] ≥ E[(E[S_T − A | Z])⁺]`.

Given `Z = z` every `S_{tₖ}` is lognormal, so `g(z) = E[S_T − A | Z = z]` is a signed sum of
exponentials `∑ₖ aₖ e^{dₖ + cₖ z}`, and `E[g(Z)⁺]` is a sum of normal-cdf terms at the single
sign change of `g`. The conditioning idea is after Rogers and Shi (1995), as presented for the
continuous floating-strike case in G. W. P. Thompson, *Fast narrow bounds on the value of Asian
options* (Judge Institute of Management working paper wp0209, §3); the discrete-fixing form is
derived here. Rogers and Shi's paper itself was not read.

## Main definitions

* `expSum`: the exponential sum `z ↦ ∑ₖ aₖ exp(dₖ + cₖ z)`.
* `condBoundCall`: the closed form `D · ∑ₖ aₖ exp(dₖ + cₖ²/2) · Φ(cₖ − z*)`.
* `condRate`: the rate `cₖ` of the conditional mean of `ln Sₖ` given `Z`, junk `0` at zero variance.
* `condShift`: the log-shift `dₖ = ln Fₖ − cₖ²/2`, junk for `Fₖ ≤ 0`.
* `avgStrikeWeight`: the weights `(−1/N, …, −1/N, 1)` of the fixings and `S_T` in `S_T − A`.

## Main results

* `expSum_pos_iff_of_root`: **single crossing.** If `aₖ(cₖ − p) ≥ 0` for all `k`, strictly for
  one, and `z*` is a root, then `expSum z > 0 ↔ z > z*`. (`expSum` itself need not be monotone;
  `expSum z · e^{−pz}` is.)
* `integral_max_expSum_mul_gaussianPDFReal`, `integral_max_expSum_hasLaw`: for `Z ~ N(0,1)` and a
  single crossing at `z*`, `E[(expSum Z)⁺] = ∑ₖ aₖ exp(dₖ + cₖ²/2) Φ(cₖ − z*)`.
* `integral_max_comp_le_of_condMean`: the Jensen conditioning step for a general conditioning
  variable, from the library's `integral_posPart_sub_condExp_le`.
* `condBoundCall_eq_forward`: the closed form rewritten as `D · ∑ₖ aₖ Fₖ Φ(cₖ − z*)`.
* `condBoundCall_le_integral_max`: the conditioning bound, given the defining property of the
  conditional mean `g(Z)` as a hypothesis (`hcond`; it is not derived from the Brownian model
  here).
* `condBoundCall_sub_mean_le_integral_max_neg`: the put form, via parity.
* `setIntegral_expSum_eq_of_gaussianPairs`, `condBoundCall_le_integral_max_of_gaussianPairs`:
  **the conditional mean, derived.** If `Z ~ N(0,1)` is jointly Gaussian with each `Vₖ`, then
  `expSum a d c (Z)` (`cₖ = cov[Vₖ, Z]`, `dₖ = κₖ + E Vₖ + (Var Vₖ − cₖ²)/2`) has the same
  integral as `∑ₖ aₖ exp(κₖ + Vₖ)` over every `σ(Z)`-set. The proof regresses `Vₖ` on `Z`: the
  residual is Gaussian and independent of `Z` (`HasGaussianLaw.indepFun_of_covariance_eq_zero`),
  and its exponential moment is the Gaussian moment generating function.
* `brownian_regression`, `condBoundCall_le_integral_max_of_preBrownian`: for a pre-Brownian `W`
  the data above are `Z = (σ/√(uᵀCu)) ∑ⱼ uⱼ W_{tⱼ}`, `cₖ = condRate σ t u k`, and the bound holds
  for any weights `u` with `uᵀCu > 0`, given the single crossing.
* `avgStrike_var_pos`, `avgStrike_rate_lt`, `avgStrike_rate_le`, `exists_root_avgStrike`: for the
  weights `avgStrikeWeight N = (−1/N, …, −1/N, 1)` the variance is positive, the fixing rates
  are `≤ c_T` (strictly for a fixing before `T`), and the exponential sum has a root, by the
  intermediate value theorem.
* `condBoundCall_le_avgStrike_call`: **unconditional.** For the Black–Scholes model with `N`
  fixings (one before `T`), `condBoundCall D u d c zs ≤ D · E[(S_T − (1/N) ∑ᵢ S_{tᵢ})⁺]`, with
  the conditional mean, the single crossing and the root all derived.
  `condBoundCall_one_fixing_le` specialises it to `N = 1`, where the bound is
  `S · bsV 1 r σ 1 (T − t)`.
* `condBoundCall_one_fixing`: with one fixing `t < T` the bound is `S₀ · bsV 1 r σ 1 (T − t)`,
  the forward-start call struck at the fixing; `condBoundCall_one_fixing_eq_marketPrice` states
  it as `S` times the Black–Scholes market's price of `forwardStartCall 1 t₁ T`.

## Scope

The exact first and second moments of the fixings `S_{tᵢ}` (hence of `A` and `S_T − A`) follow
from `integral_basket_eq_basketM1` and `integral_basket_sq_eq_basketM2` in
`MathFin.Models.BlackScholes.BasketMomentMatching`; they are not restated here.

The closeness of the bound to the price is *not* a theorem here; the bound is below the price by
Jensen, and how far below is a numerical question this file does not address.
`condBoundCall_le_integral_max` takes the conditional-mean property as a hypothesis;
`condBoundCall_le_avgStrike_call` discharges it for the Black–Scholes model with `N` fixings.
The price of the call as a market price functional is grounded only for `N = 1`
(`condBoundCall_one_fixing_eq_marketPrice`); for `N > 1` the bound is stated against the
expectation of the payoff under the pricing-measure Brownian motion, with the discount a stated
constant.

## References

* [G. W. P. Thompson, *Fast narrow bounds on the value of Asian options*][ThompsonAsianBounds]
* [L. C. G. Rogers and Z. Shi, *The value of an Asian option*][RogersShi1995]

## Tags

Asian option, arithmetic average, average strike, floating strike, conditioning, Jensen,
lower bound, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal

namespace AsianAverageStrike

/-! ### Exponential sums and their single crossing -/

/-- The exponential sum `z ↦ ∑ₖ aₖ exp(dₖ + cₖ z)`. With `aₖ` the signed weights of `S_{tₖ}` in
`S_T − A`, it is the conditional mean of `S_T − A` given the Gaussian variable `Z = z`. -/
noncomputable def expSum {n : ℕ} (a d c : Fin n → ℝ) (z : ℝ) : ℝ :=
  ∑ k, a k * Real.exp (d k + c k * z)

lemma continuous_expSum {n : ℕ} (a d c : Fin n → ℝ) : Continuous (expSum a d c) := by
  unfold expSum; fun_prop

/-- Rescaling by `e^{−pz}` shifts every rate `cₖ` to `cₖ − p`. -/
lemma expSum_mul_exp_neg {n : ℕ} (a d c : Fin n → ℝ) (p z : ℝ) :
    expSum a d c z * Real.exp (-(p * z)) = ∑ k, a k * Real.exp (d k + (c k - p) * z) := by
  unfold expSum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **Single crossing.** Suppose `aₖ(cₖ − p) ≥ 0` for every `k` (negative weights sit at rates
`≤ p`, positive weights at rates `≥ p`), strictly for some `k`. Then `z ↦ expSum z · e^{−pz}`
is strictly increasing, so for any root `z*` the sum is positive exactly to the right of `z*`.
`expSum` itself need not be monotone. -/
theorem expSum_pos_iff_of_root {n : ℕ} {a d c : Fin n → ℝ} {p zs : ℝ}
    (hsign : ∀ k, 0 ≤ a k * (c k - p)) (hstrict : ∃ k, 0 < a k * (c k - p))
    (hroot : expSum a d c zs = 0) (z : ℝ) : 0 < expSum a d c z ↔ zs < z := by
  set h : ℝ → ℝ := fun z ↦ ∑ k, a k * Real.exp (d k + (c k - p) * z) with hh
  have hder : ∀ x, HasDerivAt h (∑ k, a k * (c k - p) * Real.exp (d k + (c k - p) * x)) x := by
    intro x
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have h1 : HasDerivAt (fun y : ℝ ↦ d k + (c k - p) * y) (c k - p) x := by
      simpa using ((hasDerivAt_id x).const_mul (c k - p)).const_add (d k)
    have := (h1.exp).const_mul (a k)
    convert this using 1
    ring
  have hmono : StrictMono h := by
    refine strictMono_of_deriv_pos fun x ↦ ?_
    rw [(hder x).deriv]
    refine Finset.sum_pos' (fun k _ ↦ ?_) ?_
    · exact mul_nonneg (hsign k) (Real.exp_pos _).le
    · obtain ⟨k, hk⟩ := hstrict
      exact ⟨k, Finset.mem_univ k, mul_pos hk (Real.exp_pos _)⟩
  have hexp : ∀ x, expSum a d c x = h x * Real.exp (p * x) := fun x ↦ by
    have : expSum a d c x * Real.exp (-(p * x)) = h x := expSum_mul_exp_neg a d c p x
    rw [← this, mul_assoc, ← Real.exp_add]; simp
  have hzs : h zs = 0 := by
    have := hexp zs
    rw [hroot] at this
    exact (mul_eq_zero.mp this.symm).resolve_right (Real.exp_pos _).ne'
  rw [hexp z, mul_pos_iff_of_pos_right (Real.exp_pos _), ← hzs]
  exact hmono.lt_iff_lt

/-! ### The Gaussian closed form -/

/-- `exp(c z)` is integrable against the standard normal density: Mathlib's
`integrable_exp_mul_gaussianReal`, read through the density. -/
lemma integrable_exp_mul_gaussianPDFReal (c : ℝ) :
    Integrable (fun z ↦ Real.exp (c * z) * gaussianPDFReal 0 1 z) := by
  have h := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) c
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h
  simpa [toReal_gaussianPDF, mul_comm] using h

/-- The closed form: `E[(expSum Z)⁺]` for a standard normal density, when the sum is positive
exactly to the right of `zs`. -/
theorem integral_max_expSum_mul_gaussianPDFReal {n : ℕ} (a d c : Fin n → ℝ) (zs : ℝ)
    (hpos : ∀ z, 0 < expSum a d c z ↔ zs < z) :
    ∫ z, max (expSum a d c z) 0 * gaussianPDFReal 0 1 z
      = ∑ k, a k * Real.exp (d k + c k ^ 2 / 2) * Phi (c k - zs) := by
  have h_eq : (fun z ↦ max (expSum a d c z) 0 * gaussianPDFReal 0 1 z)
      = Set.indicator (Set.Ioi zs)
          (fun z ↦ ∑ k, a k * Real.exp (d k) * (Real.exp (c k * z) * gaussianPDFReal 0 1 z)) := by
    funext z
    by_cases hz : z ∈ Set.Ioi zs
    · rw [Set.indicator_of_mem hz, max_eq_left ((hpos z).2 hz).le]
      unfold expSum
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.exp_add]; ring
    · have : expSum a d c z ≤ 0 := not_lt.1 fun h ↦ hz ((hpos z).1 h)
      rw [Set.indicator_of_notMem hz, max_eq_right this, zero_mul]
  rw [h_eq, integral_indicator measurableSet_Ioi,
    integral_finsetSum _ fun k _ ↦
      (((integrable_exp_mul_gaussianPDFReal (c k)).const_mul _).integrableOn)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_exp_mul_gaussianPDFReal_Ioi, Real.exp_add]
  ring

/-- **`E[(expSum Z)⁺]` for `Z ~ N(0,1)`**, when the sum is positive exactly to the right of `zs`:
`∑ₖ aₖ exp(dₖ + cₖ²/2) Φ(cₖ − zs)`. -/
theorem integral_max_expSum_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) {n : ℕ} (a d c : Fin n → ℝ) (zs : ℝ)
    (hpos : ∀ z, 0 < expSum a d c z ↔ zs < z) :
    ∫ ω, max (expSum a d c (Z ω)) 0 ∂P
      = ∑ k, a k * Real.exp (d k + c k ^ 2 / 2) * Phi (c k - zs) := by
  have hmeas : Measurable fun z ↦ max (expSum a d c z) 0 :=
    ((continuous_expSum a d c).max continuous_const).measurable
  have hc := hZ.integral_comp hmeas.aestronglyMeasurable
  simp only [Function.comp_def] at hc
  rw [hc, integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
  simp_rw [smul_eq_mul, mul_comm (gaussianPDFReal 0 1 _)]
  exact integral_max_expSum_mul_gaussianPDFReal a d c zs hpos

/-- The conditioning-bound closed form `D · ∑ₖ aₖ exp(dₖ + cₖ²/2) Φ(cₖ − z*)`, `D` the
discount factor and `z*` the crossing of `expSum a d c`. -/
noncomputable def condBoundCall {n : ℕ} (D : ℝ) (a d c : Fin n → ℝ) (zs : ℝ) : ℝ :=
  D * ∑ k, a k * Real.exp (d k + c k ^ 2 / 2) * Phi (c k - zs)

/-- **The conditioning bound.** Let `G` be continuous and `G(Z)` have the defining property of the
conditional mean of `X` given `Z` (`hcond`: equal integrals over every `σ(Z)`-measurable set).
Then `E[G(Z)⁺] ≤ E[X⁺]`. -/
theorem integral_max_comp_le_of_condMean {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) {X : Ω → ℝ} (hX : Integrable X P)
    {G : ℝ → ℝ} (hG : Continuous G) (hGint : Integrable (fun ω ↦ G (Z ω)) P)
    (hcond : ∀ s, MeasurableSet[MeasurableSpace.comap Z inferInstance] s →
      ∫ ω in s, G (Z ω) ∂P = ∫ ω in s, X ω ∂P) :
    ∫ ω, max (G (Z ω)) 0 ∂P ≤ ∫ ω, max (X ω) 0 ∂P := by
  have hm : MeasurableSpace.comap Z inferInstance ≤ m0 := hZ.comap_le
  have hae : (fun ω ↦ G (Z ω)) =ᵐ[P] P[X | MeasurableSpace.comap Z inferInstance] :=
    ae_eq_condExp_of_forall_setIntegral_eq hm hX (fun _ _ _ ↦ hGint.integrableOn)
      (fun s hs _ ↦ hcond s hs)
      (hG.measurable.comp (comap_measurable Z)).aestronglyMeasurable
  calc ∫ ω, max (G (Z ω)) 0 ∂P
      = ∫ ω, max ((P[X | MeasurableSpace.comap Z inferInstance]) ω) 0 ∂P :=
        integral_congr_ae (by filter_upwards [hae] with ω h using by rw [h])
    _ ≤ ∫ ω, max (X ω) 0 ∂P := by
        simpa [posPart_def] using integral_posPart_sub_condExp_le hm hX 0

/-- **Lower bound for the call.** For `Z ~ N(0,1)` and `X` integrable, if `expSum a d c (Z)` is
the conditional mean of `X` given `Z` and is positive exactly to the right of `zs`, then for a
discount factor `D ≥ 0`, `condBoundCall D a d c zs ≤ D · E[X⁺]`. -/
theorem condBoundCall_le_integral_max {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZm : Measurable Z)
    (hZ : HasLaw Z (gaussianReal 0 1) P)
    {X : Ω → ℝ} (hX : Integrable X P) {n : ℕ} (a d c : Fin n → ℝ) (zs D : ℝ) (hD : 0 ≤ D)
    (hpos : ∀ z, 0 < expSum a d c z ↔ zs < z)
    (hcond : ∀ s, MeasurableSet[MeasurableSpace.comap Z inferInstance] s →
      ∫ ω in s, expSum a d c (Z ω) ∂P = ∫ ω in s, X ω ∂P) :
    condBoundCall D a d c zs ≤ D * ∫ ω, max (X ω) 0 ∂P := by
  have hGint : Integrable (fun ω ↦ expSum a d c (Z ω)) P := by
    have h : Integrable (expSum a d c) (gaussianReal 0 1) := by
      unfold expSum
      refine integrable_finsetSum _ fun k _ ↦ ?_
      simp_rw [Real.exp_add, ← mul_assoc]
      exact (integrable_exp_mul_gaussianReal (c k)).const_mul _
    rw [← hZ.map_eq] at h
    exact h.comp_aemeasurable hZ.aemeasurable
  unfold condBoundCall
  rw [← integral_max_expSum_hasLaw hZ a d c zs hpos]
  exact mul_le_mul_of_nonneg_left
    (integral_max_comp_le_of_condMean hZm hX
      (continuous_expSum a d c) hGint hcond) hD

/-- **Lower bound for the put, through parity.** Under the hypotheses of
`condBoundCall_le_integral_max`, `condBoundCall D a d c zs − D · E[X] ≤ D · E[(−X)⁺]`; for
`X = S_T − A` the put payoff is `(−X)⁺` and `E[X] = F_T − E[A]` under the pricing measure. -/
theorem condBoundCall_sub_mean_le_integral_max_neg {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZm : Measurable Z)
    (hZ : HasLaw Z (gaussianReal 0 1) P)
    {X : Ω → ℝ} (hX : Integrable X P) {n : ℕ} (a d c : Fin n → ℝ) (zs D : ℝ) (hD : 0 ≤ D)
    (hpos : ∀ z, 0 < expSum a d c z ↔ zs < z)
    (hcond : ∀ s, MeasurableSet[MeasurableSpace.comap Z inferInstance] s →
      ∫ ω in s, expSum a d c (Z ω) ∂P = ∫ ω in s, X ω ∂P) :
    condBoundCall D a d c zs - D * ∫ ω, X ω ∂P ≤ D * ∫ ω, max (-X ω) 0 ∂P := by
  have hparity : ∫ ω, max (-X ω) 0 ∂P = ∫ ω, max (X ω) 0 ∂P - ∫ ω, X ω ∂P := by
    rw [← integral_sub hX.pos_part hX]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    beta_reduce
    rcases le_total (X ω) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
  have := condBoundCall_le_integral_max hZm hZ hX a d c zs D hD hpos hcond
  rw [hparity]
  linarith

/-! ### The model data and the one-fixing case -/

/-- The rate `cₖ = (Cu)ₖ/√(uᵀCu)` of the conditional mean, for log-covariance
`Cⱼₖ = σ² min(tⱼ, tₖ)` and weights `u` (here `u = (−1/N, …, −1/N, 1)` over the fixings and `T`).
It is the covariance of `ln Sₖ` with `Z = ∑ uₖ ln Sₖ`, over the standard deviation of `Z`.
Junk value `0` when the variance `uᵀCu` is not positive (division by `√0`); meaningful only for a
positive variance, which callers must supply. -/
noncomputable def condRate {m : ℕ} (σ : ℝ) (ts u : Fin m → ℝ) (k : Fin m) : ℝ :=
  (∑ j, u j * (σ ^ 2 * min (ts j) (ts k))) /
    Real.sqrt (∑ i, ∑ j, u i * u j * (σ ^ 2 * min (ts i) (ts j)))

/-- The log-shift `dₖ = ln Fₖ − cₖ²/2`, so that `exp(dₖ + cₖ²/2) = Fₖ`.
Meaningful only for `Fₖ > 0`; `Real.log` is junk otherwise. -/
noncomputable def condShift {m : ℕ} (F c : Fin m → ℝ) (k : Fin m) : ℝ :=
  Real.log (F k) - c k ^ 2 / 2

/-- With `dₖ = ln Fₖ − cₖ²/2` the closed form reads `D · ∑ₖ aₖ Fₖ Φ(cₖ − z*)`. -/
theorem condBoundCall_eq_forward {m : ℕ} (D : ℝ) (a F c : Fin m → ℝ) (hF : ∀ k, 0 < F k)
    (zs : ℝ) :
    condBoundCall D a (condShift F c) c zs = D * ∑ k, a k * F k * Phi (c k - zs) := by
  unfold condBoundCall condShift
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show Real.log (F k) - c k ^ 2 / 2 + c k ^ 2 / 2 = Real.log (F k) by ring,
    Real.exp_log (hF k)]

/-- **One fixing at `t < T`.** The data are `u = (−1, 1)` at dates
`(t, T)` and forwards `(S e^{rt}, S e^{rT})`. Then `expSum` is positive exactly to the right of
`z* = s/2 − rτ/s` (`τ = T − t`, `s = σ√τ`), and the conditioning bound with discount `e^{−rT}`
equals `S · bsV 1 r σ 1 (T − t)`: the forward-start call `(S_T − S_t)⁺`, priced by the
Black–Scholes formula at unit spot and strike. The identity itself uses only `τ = T − t > 0`;
it is the forward-start price when also `0 ≤ t`, and no past fixings enter. -/
theorem condBoundCall_one_fixing (S r σ t T : ℝ) (hS : 0 < S) (hσ : 0 < σ)
    (htT : t < T) :
    let ts : Fin 2 → ℝ := ![t, T]
    let u : Fin 2 → ℝ := ![-1, 1]
    let F : Fin 2 → ℝ := ![S * Real.exp (r * t), S * Real.exp (r * T)]
    let c := condRate σ ts u
    let d := condShift F c
    let zs := σ * Real.sqrt (T - t) / 2 - r * (T - t) / (σ * Real.sqrt (T - t))
    (∀ z, 0 < expSum u d c z ↔ zs < z) ∧
      condBoundCall (Real.exp (-(r * T))) u d c zs = S * bsV 1 r σ 1 (T - t) := by
  intro ts u F c d zs
  have hτ : 0 < T - t := sub_pos.2 htT
  have hsq : 0 < Real.sqrt (T - t) := Real.sqrt_pos.2 hτ
  set s : ℝ := σ * Real.sqrt (T - t) with hs
  have hs0 : 0 < s := mul_pos hσ hsq
  have hs2 : s ^ 2 = σ ^ 2 * (T - t) := by rw [hs, mul_pow, Real.sq_sqrt hτ.le]
  have hmin : min t T = t := min_eq_left htT.le
  have hmin' : min T t = t := min_eq_right htT.le
  have hc0 : c 0 = 0 := by
    simp only [c, condRate, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, mul_neg, mul_one,
      neg_mul, min_self, one_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one, hmin', hmin,
      neg_add_cancel, zero_div, ts, u]
  have hc1 : c 1 = s := by
    have hV : ∑ i, ∑ j, u i * u j * (σ ^ 2 * min (ts i) (ts j)) = s ^ 2 := by
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, mul_neg, mul_one, neg_mul,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, min_self, one_mul, neg_neg, hmin,
        add_neg_cancel, hmin', zero_add, u, ts]; rw [hs2]; ring
    have hnum : ∑ j, u j * (σ ^ 2 * min (ts j) (ts 1)) = s ^ 2 := by
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two,
        Matrix.cons_val_zero, hmin, neg_mul, one_mul, min_self, u, ts]; rw [hs2]; ring
    simp only [c, condRate, hV, hnum, Real.sqrt_sq hs0.le]
    field_simp
  have hF : ∀ k, 0 < F k := by
    intro k
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, F]; positivity
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, F]
      positivity
  have hzs : zs = s / 2 - r * (T - t) / s := rfl
  have hsz : s * zs = s ^ 2 / 2 - r * (T - t) := by rw [hzs]; field_simp
  have hF0 : F 0 = S * Real.exp (r * t) := rfl
  have hF1 : F 1 = S * Real.exp (r * T) := rfl
  have hform : ∀ z, expSum u d c z = -F 0 + F 1 * Real.exp (-(s ^ 2 / 2) + s * z) := by
    intro z
    have e0 : Real.exp (d 0 + c 0 * z) = F 0 := by
      simp only [d, condShift, hc0]
      rw [show Real.log (F 0) - 0 ^ 2 / 2 + 0 * z = Real.log (F 0) by ring,
        Real.exp_log (hF 0)]
    have e1 : Real.exp (d 1 + c 1 * z) = F 1 * Real.exp (-(s ^ 2 / 2) + s * z) := by
      simp only [d, condShift, hc1]
      rw [show Real.log (F 1) - s ^ 2 / 2 + s * z
          = Real.log (F 1) + (-(s ^ 2 / 2) + s * z) by ring, Real.exp_add,
        Real.exp_log (hF 1)]
    simp only [expSum, Fin.sum_univ_two, e0, e1]
    simp [u]
  have hroot : expSum u d c zs = 0 := by
    rw [hform, show -(s ^ 2 / 2) + s * zs = -(r * (T - t)) by rw [hsz]; ring, hF1,
      mul_assoc, ← Real.exp_add, hF0]
    rw [show r * T + -(r * (T - t)) = r * t by ring]
    ring
  have hpos : ∀ z, 0 < expSum u d c z ↔ zs < z := by
    refine expSum_pos_iff_of_root (p := 0) (fun k ↦ ?_) ⟨1, ?_⟩ hroot
    · fin_cases k <;> simp [u, hc0, hc1, hs0.le]
    · simp [u, hc1, hs0]
  refine ⟨hpos, ?_⟩
  rw [condBoundCall_eq_forward _ u F c hF zs, Fin.sum_univ_two, hc0, hc1]
  have hd1 : bsd1 1 1 r σ (T - t) = s - zs := by
    unfold bsd1
    rw [div_one, Real.log_one, zero_add]
    change (r + σ ^ 2 / 2) * (T - t) / s = s - zs
    rw [div_eq_iff hs0.ne']
    linear_combination hsz + (-1 / 2 : ℝ) * hs2
  have hd2 : bsd2 1 1 r σ (T - t) = -zs := by
    unfold bsd2
    rw [hd1]; ring
  rw [bsV, hd1, hd2]
  simp only [u, hF0, hF1]
  simp only [Fin.isValue, Matrix.cons_val_zero, neg_mul, one_mul, zero_sub, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have h1 : Real.exp (-(r * T)) * Real.exp (r * t) = Real.exp (-(r * (T - t))) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(r * T)) * Real.exp (r * T) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (-(S * Phi (-zs))) * h1 + S * Phi (s - zs) * h2

/-- **The one-fixing bound is `S` times the market price of the forward-start call.** In the
Black–Scholes market of spot `1`, drift and rate `r`, the pricing measure's price of
`forwardStartCall 1 t₁ T` (reset date `0 < t₁ < T`, horizon `H ≥ T`) is `bsV 1 r σ 1 (T − t₁)`
(`price_forwardStartCall_constGirsanovMeasure`, Rubinstein's factorization), so the one-fixing
conditioning bound of `condBoundCall_one_fixing` is `S` times it: the call struck at the fixing,
grounded in the pricing functional. -/
theorem condBoundCall_one_fixing_eq_marketPrice {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ s, Measurable (W s)) (S r σ : ℝ) {t₁ T H : ℝ≥0} (hS : 0 < S) (hσ : 0 < σ)
    (ht₁ : 0 < (t₁ : ℝ)) (htT : (t₁ : ℝ) < T) (hTH : T ≤ H) :
    let ts : Fin 2 → ℝ := ![t₁, T]
    let u : Fin 2 → ℝ := ![-1, 1]
    let F : Fin 2 → ℝ := ![S * Real.exp (r * t₁), S * Real.exp (r * T)]
    let c := condRate σ ts u
    let d := condShift F c
    let zs := σ * Real.sqrt (T - t₁) / 2 - r * (T - t₁) / (σ * Real.sqrt (T - t₁))
    condBoundCall (Real.exp (-(r * T))) u d c zs
      = S * (Contracts.BlackScholes.market μ hWmeas 1 r r σ).price
          (Contracts.BlackScholes.constGirsanovMeasure hW hWmeas 0 H)
          (Contracts.forwardStartCall 1 t₁ T) := by
  intro ts u F c d zs
  have key := Contracts.BlackScholes.price_forwardStartCall_constGirsanovMeasure
    (S_0 := 1) (m := r) (r := r) (σ := σ) (α := 1) hW hWmeas hTH one_pos one_pos hσ ht₁ htT
  rw [sub_self, zero_div] at key
  rw [key, (condBoundCall_one_fixing S r σ t₁ T hS hσ htT).2, one_mul]

/-! ### The conditional mean from Gaussian regression -/

section Discharge

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

/-- **The residual of a Gaussian regression.** For `(V, Z)` jointly Gaussian with `Z ~ N(0,1)`
and `c = cov[V, Z]`, the residual `R = V − c Z` is Gaussian, independent of `Z`, and
`E[exp R] = exp(E V + (Var V − c²)/2)`. -/
lemma integral_exp_sub_mul_of_gaussianPair [IsProbabilityMeasure P] {V Z : Ω → ℝ}
    (hVZ : HasGaussianLaw (fun ω ↦ (V ω, Z ω)) P) (hZ : HasLaw Z (gaussianReal 0 1) P) :
    HasGaussianLaw (fun ω ↦ V ω - cov[V, Z; P] * Z ω) P ∧
    IndepFun (fun ω ↦ V ω - cov[V, Z; P] * Z ω) Z P ∧
    ∫ ω, Real.exp (V ω - cov[V, Z; P] * Z ω) ∂P
      = Real.exp (P[V] + (Var[V; P] - cov[V, Z; P] ^ 2) / 2) := by
  set c := cov[V, Z; P] with hc
  have hV : MemLp V 2 P := hVZ.fst.memLp_two
  have hZ2 : MemLp Z 2 P := hZ.hasGaussianLaw.memLp_two
  have hZ1 : Var[Z; P] = 1 := by
    rw [hZ.variance_eq, variance_id_gaussianReal, NNReal.coe_one]
  have hZ0 : P[Z] = 0 := by rw [hZ.integral_eq, integral_id_gaussianReal]
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ - c • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hRZ : HasGaussianLaw (fun ω ↦ (V ω - c * Z ω, Z ω)) P := by
    have := hVZ.map_fun L
    simpa [L] using this
  have hcov0 : cov[fun ω ↦ V ω - c * Z ω, Z; P] = 0 := by
    rw [covariance_fun_sub_left hV (hZ2.const_mul c) hZ2, covariance_const_mul_left,
      covariance_self hZ2.aemeasurable, hZ1, ← hc]
    ring
  have hind := hRZ.indepFun_of_covariance_eq_zero hcov0
  have hR : HasGaussianLaw (fun ω ↦ V ω - c * Z ω) P := hRZ.fst
  refine ⟨hR, hind, ?_⟩
  have hmean : P[fun ω ↦ V ω - c * Z ω] = P[V] := by
    rw [integral_sub (hV.integrable one_le_two) ((hZ2.const_mul c).integrable one_le_two),
      integral_const_mul, hZ0]
    simp
  have hvar : Var[fun ω ↦ V ω - c * Z ω; P] = Var[V; P] - c ^ 2 := by
    rw [variance_fun_sub hV (hZ2.const_mul c), covariance_const_mul_right, variance_const_mul,
      hZ1, ← hc]
    ring
  have hlaw : HasLaw (fun ω ↦ V ω - c * Z ω)
      (gaussianReal P[V] (Var[V; P] - c ^ 2).toNNReal) P := by
    refine ⟨hR.aemeasurable, ?_⟩
    rw [hR.map_eq_gaussianReal, hmean, hvar]
  have hnn : 0 ≤ Var[V; P] - c ^ 2 := by rw [← hvar]; exact variance_nonneg _ _
  have := mgf_gaussianReal hlaw 1
  simp only [mgf, one_mul, Real.coe_toNNReal _ hnn, one_pow, mul_one] at this
  rw [this]

/-- **Set integrals of a lognormal factor over `σ(Z)`-sets.** For `(V, Z)` jointly Gaussian with
`Z ~ N(0,1)`, over every `σ(Z)`-measurable set `s`,
`∫_s exp V = ∫_s exp(E V + c Z + (Var V − c²)/2)` with `c = cov[V, Z]`: the conditional mean of
`exp V` given `Z` is `exp(E V + c Z + (Var V − c²)/2)`. -/
lemma setIntegral_exp_eq_of_gaussianPair [IsProbabilityMeasure P] {V Z : Ω → ℝ}
    (hVZ : HasGaussianLaw (fun ω ↦ (V ω, Z ω)) P) (hZ : HasLaw Z (gaussianReal 0 1) P)
    (hZm : Measurable Z)
    {s : Set Ω} (hs : MeasurableSet[MeasurableSpace.comap Z inferInstance] s) :
    ∫ ω in s, Real.exp (V ω) ∂P
      = ∫ ω in s, Real.exp (P[V] + cov[V, Z; P] * Z ω + (Var[V; P] - cov[V, Z; P] ^ 2) / 2) ∂P := by
  obtain ⟨B, hB, rfl⟩ := hs
  obtain ⟨hR, hind, hE⟩ := integral_exp_sub_mul_of_gaussianPair hVZ hZ
  set c := cov[V, Z; P] with hc
  set g : ℝ → ℝ := B.indicator fun z ↦ Real.exp (c * z) with hg
  have hgm : Measurable g :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).indicator hB
  have hRm : AEMeasurable (fun ω ↦ V ω - c * Z ω) P := hR.aemeasurable
  have hpre : MeasurableSet (Z ⁻¹' B) := hZm hB
  rw [← integral_indicator hpre, ← integral_indicator hpre]
  have h1 : (Z ⁻¹' B).indicator (fun ω ↦ Real.exp (V ω))
      = fun ω ↦ Real.exp (V ω - c * Z ω) * g (Z ω) := by
    funext ω
    by_cases h : Z ω ∈ B
    · simp only [Set.indicator_of_mem (show ω ∈ Z ⁻¹' B from h), hg, Set.indicator_of_mem h,
        ← Real.exp_add]
      congr 1; ring
    · simp [Set.indicator_of_notMem (show ω ∉ Z ⁻¹' B from h), hg, Set.indicator_of_notMem h]
  have h2 : (Z ⁻¹' B).indicator
        (fun ω ↦ Real.exp (P[V] + c * Z ω + (Var[V; P] - c ^ 2) / 2))
      = fun ω ↦ Real.exp (P[V] + (Var[V; P] - c ^ 2) / 2) * g (Z ω) := by
    funext ω
    by_cases h : Z ω ∈ B
    · simp only [Set.indicator_of_mem (show ω ∈ Z ⁻¹' B from h), hg, Set.indicator_of_mem h,
        ← Real.exp_add]
      congr 1; ring
    · simp [Set.indicator_of_notMem (show ω ∉ Z ⁻¹' B from h), hg, Set.indicator_of_notMem h]
  rw [h1, h2, integral_const_mul, ← hE]
  exact hind.comp Real.measurable_exp hgm |>.integral_fun_mul_eq_mul_integral
    (Real.measurable_exp.comp_aemeasurable hRm).aestronglyMeasurable
    (hgm.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable

/-- A Gaussian variable has an integrable exponential. -/
lemma integrable_exp_of_hasGaussianLaw {X : Ω → ℝ} (hX : HasGaussianLaw X P) :
    Integrable (fun ω ↦ Real.exp (X ω)) P := by
  have := hX.isProbabilityMeasure
  have h : Integrable (fun x : ℝ ↦ Real.exp x) (gaussianReal P[X] Var[X; P].toNNReal) := by
    simpa using integrable_exp_mul_gaussianReal (μ := P[X]) (v := Var[X; P].toNNReal) 1
  rw [← hX.map_eq_gaussianReal] at h
  exact h.comp_aemeasurable hX.aemeasurable

/-- **The conditional-mean property of `expSum`, for lognormal factors.** Let `Z ~ N(0,1)` be
jointly Gaussian with each `Vₖ`, with `cₖ = cov[Vₖ, Z]`. Then over every `σ(Z)`-measurable set
`s`, `∫_s expSum a d c (Z) = ∫_s ∑ₖ aₖ exp(κₖ + Vₖ)`, where
`dₖ = κₖ + E Vₖ + (Var Vₖ − cₖ²)/2`. That is, `expSum a d c (Z)` is the conditional mean of
`∑ₖ aₖ exp(κₖ + Vₖ)` given `Z`, which is the hypothesis `hcond` of
`condBoundCall_le_integral_max`. -/
theorem setIntegral_expSum_eq_of_gaussianPairs [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) (hZm : Measurable Z) {n : ℕ} (V : Fin n → Ω → ℝ)
    (κ a : Fin n → ℝ) (hVZ : ∀ k, HasGaussianLaw (fun ω ↦ (V k ω, Z ω)) P)
    {s : Set Ω} (hs : MeasurableSet[MeasurableSpace.comap Z inferInstance] s) :
    ∫ ω in s, expSum a (fun k ↦ κ k + P[V k] + (Var[V k; P] - cov[V k, Z; P] ^ 2) / 2)
        (fun k ↦ cov[V k, Z; P]) (Z ω) ∂P
      = ∫ ω in s, ∑ k, a k * Real.exp (κ k + V k ω) ∂P := by
  have hcZ : ∀ k, Integrable (fun ω ↦ Real.exp (P[V k] + cov[V k, Z; P] * Z ω
      + (Var[V k; P] - cov[V k, Z; P] ^ 2) / 2)) P := by
    intro k
    have h := integrable_exp_of_hasGaussianLaw (hZ.hasGaussianLaw.fun_smul (cov[V k, Z; P]))
    have h2 := (h.const_mul (Real.exp (P[V k] + (Var[V k; P] - cov[V k, Z; P] ^ 2) / 2)))
    refine h2.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [smul_eq_mul, ← Real.exp_add]; congr 1; ring
  have e1 : ∀ k ω, a k * Real.exp (κ k + P[V k] + (Var[V k; P] - cov[V k, Z; P] ^ 2) / 2
      + cov[V k, Z; P] * Z ω)
      = (a k * Real.exp (κ k)) * Real.exp (P[V k] + cov[V k, Z; P] * Z ω
        + (Var[V k; P] - cov[V k, Z; P] ^ 2) / 2) := by
    intro k ω; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have e2 : ∀ k ω, a k * Real.exp (κ k + V k ω) = (a k * Real.exp (κ k)) * Real.exp (V k ω) := by
    intro k ω; rw [mul_assoc, ← Real.exp_add]
  have i1 : ∀ k, Integrable (fun ω ↦ a k * Real.exp (κ k + P[V k]
      + (Var[V k; P] - cov[V k, Z; P] ^ 2) / 2 + cov[V k, Z; P] * Z ω)) P := fun k ↦ by
    simp only [e1 k]; exact (hcZ k).const_mul _
  have i2 : ∀ k, Integrable (fun ω ↦ a k * Real.exp (κ k + V k ω)) P := fun k ↦ by
    simp only [e2 k]; exact (integrable_exp_of_hasGaussianLaw (hVZ k).fst).const_mul _
  unfold expSum
  beta_reduce
  rw [integral_finsetSum _ fun k _ ↦ (i1 k).integrableOn,
    integral_finsetSum _ fun k _ ↦ (i2 k).integrableOn]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [e1 k, e2 k, integral_const_mul]
  rw [setIntegral_exp_eq_of_gaussianPair (hVZ k) hZ hZm hs]

/-- **The conditioning bound with the conditional mean derived.** For `Z ~ N(0,1)` jointly
Gaussian with each `Vₖ`, and `expSum a d c` positive exactly to the right of `zs`
(`dₖ = κₖ + E Vₖ + (Var Vₖ − cₖ²)/2`, `cₖ = cov[Vₖ, Z]`), the closed form is at most
`D · E[(∑ₖ aₖ exp(κₖ + Vₖ))⁺]`. -/
theorem condBoundCall_le_integral_max_of_gaussianPairs [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) (hZm : Measurable Z) {n : ℕ} (V : Fin n → Ω → ℝ)
    (κ a : Fin n → ℝ) (hVZ : ∀ k, HasGaussianLaw (fun ω ↦ (V k ω, Z ω)) P) (zs D : ℝ)
    (hD : 0 ≤ D)
    (hpos : ∀ z, 0 < expSum a
        (fun k ↦ κ k + P[V k] + (Var[V k; P] - cov[V k, Z; P] ^ 2) / 2)
        (fun k ↦ cov[V k, Z; P]) z ↔ zs < z) :
    condBoundCall D a (fun k ↦ κ k + P[V k] + (Var[V k; P] - cov[V k, Z; P] ^ 2) / 2)
        (fun k ↦ cov[V k, Z; P]) zs
      ≤ D * ∫ ω, max (∑ k, a k * Real.exp (κ k + V k ω)) 0 ∂P := by
  refine condBoundCall_le_integral_max hZm hZ ?_ _ _ _ zs D hD hpos
    (fun s hs ↦ setIntegral_expSum_eq_of_gaussianPairs hZ hZm V κ a hVZ hs)
  refine integrable_finsetSum _ fun k _ ↦ ?_
  have := (integrable_exp_of_hasGaussianLaw (hVZ k).fst).const_mul (a k * Real.exp (κ k))
  refine this.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [mul_assoc, ← Real.exp_add]

section Brownian

/-- **A pair of Brownian linear functionals is jointly Gaussian.** For a pre-Brownian `W`,
`(α W_{tₖ}, β ∑ⱼ uⱼ W_{tⱼ})` is jointly Gaussian, being a linear image of finitely many
coordinates of a Gaussian process. -/
lemma brownian_pair_gaussian {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {m : ℕ}
    (ts : Fin m → ℝ≥0) (u : Fin m → ℝ) (α β : ℝ) (k : Fin m) :
    HasGaussianLaw (fun ω ↦ (α * W (ts k) ω, β * ∑ j, u j * W (ts j) ω)) P := by
  classical
  let I : Finset ℝ≥0 := Finset.univ.image ts
  have hmem : ∀ j, ts j ∈ I := fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  let L : (I → ℝ) →L[ℝ] ℝ × ℝ :=
    (α • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) ⟨ts k, hmem k⟩).prod
      (β • ∑ j, u j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) ⟨ts j, hmem j⟩)
  have := (hW.isGaussianProcess.hasGaussianLaw I).map_fun L
  convert this using 2 with ω
  simp [L, I]

/-- `cov[W_{tₖ}, ∑ⱼ uⱼ W_{tⱼ}] = ∑ⱼ uⱼ min(tₖ, tⱼ)`, from `cov[W_s, W_t] = min(s, t)`. -/
lemma brownian_cov_sum {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) [IsProbabilityMeasure P]
    {m : ℕ} (ts : Fin m → ℝ≥0) (u : Fin m → ℝ) (k : Fin m) :
    cov[W (ts k), fun ω ↦ ∑ j, u j * W (ts j) ω; P] = ∑ j, u j * min (ts k : ℝ) (ts j) := by
  have hm : ∀ t, MemLp (W t) 2 P := fun t ↦ (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  rw [covariance_fun_sum_right (fun j ↦ (hm (ts j)).const_mul (u j)) (hm (ts k))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_right]
  have := hW.covariance_eval (ts k) (ts j)
  simp only [NNReal.coe_min] at this ⊢
  rw [this]

/-- `Var[∑ⱼ uⱼ W_{tⱼ}] = ∑ᵢ ∑ⱼ uᵢ uⱼ min(tᵢ, tⱼ)`. -/
lemma brownian_var_sum {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) [IsProbabilityMeasure P]
    {m : ℕ} (ts : Fin m → ℝ≥0) (u : Fin m → ℝ) :
    Var[fun ω ↦ ∑ j, u j * W (ts j) ω; P] = ∑ i, ∑ j, u i * u j * min (ts i : ℝ) (ts j) := by
  have hm : ∀ t, MemLp (W t) 2 P := fun t ↦ (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hS : MemLp (fun ω ↦ ∑ j, u j * W (ts j) ω) 2 P :=
    memLp_finsetSum (Finset.univ : Finset (Fin m)) fun j _ ↦ (hm (ts j)).const_mul (u j)
  rw [← covariance_self hS.aemeasurable,
    covariance_fun_sum_fun_sum (fun i ↦ (hm (ts i)).const_mul (u i))
      (fun j ↦ (hm (ts j)).const_mul (u j))]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  have := hW.covariance_eval (ts i) (ts j)
  simp only [NNReal.coe_min] at this
  rw [this]
  ring

/-- **The Brownian regression data.** For a pre-Brownian `W` with measurable coordinates and a
positive variance `uᵀCu` (`Cᵢⱼ = σ² min(tᵢ, tⱼ)`), the variable
`Z = (σ/√(uᵀCu)) ∑ⱼ uⱼ W_{tⱼ}` is `N(0,1)`, each `(σ W_{tₖ}, Z)` is jointly Gaussian, and
`cov[σ W_{tₖ}, Z] = condRate σ t u k`, with `σ W_{tₖ}` centred of variance `σ² tₖ`. -/
theorem brownian_regression {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    [IsProbabilityMeasure P] (hWmeas : ∀ s, Measurable (W s)) {m : ℕ} (ts : Fin m → ℝ≥0)
    (u : Fin m → ℝ) (σ : ℝ)
    (hvar : 0 < ∑ i, ∑ j, u i * u j * (σ ^ 2 * min (ts i : ℝ) (ts j))) :
    let sd := Real.sqrt (∑ i, ∑ j, u i * u j * (σ ^ 2 * min (ts i : ℝ) (ts j)))
    let Z : Ω → ℝ := fun ω ↦ σ / sd * ∑ j, u j * W (ts j) ω
    HasLaw Z (gaussianReal 0 1) P ∧ Measurable Z ∧
      ∀ k, HasGaussianLaw (fun ω ↦ (σ * W (ts k) ω, Z ω)) P ∧
        cov[fun ω ↦ σ * W (ts k) ω, Z; P] = condRate σ (fun j ↦ (ts j : ℝ)) u k ∧
        P[fun ω ↦ σ * W (ts k) ω] = 0 ∧ Var[fun ω ↦ σ * W (ts k) ω; P] = σ ^ 2 * ts k := by
  intro sd Z
  have hm : ∀ t, MemLp (W t) 2 P := fun t ↦ (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hsd : 0 < sd := Real.sqrt_pos.2 hvar
  have hsd2 : sd ^ 2 = ∑ i, ∑ j, u i * u j * (σ ^ 2 * min (ts i : ℝ) (ts j)) :=
    Real.sq_sqrt hvar.le
  have hfac : ∑ i, ∑ j, u i * u j * (σ ^ 2 * min (ts i : ℝ) (ts j))
      = σ ^ 2 * ∑ i, ∑ j, u i * u j * min (ts i : ℝ) (ts j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have : Nonempty (Fin m) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hvar
  obtain ⟨k0⟩ := this
  have hU : MemLp (fun ω ↦ ∑ j, u j * W (ts j) ω) 2 P :=
    memLp_finsetSum (Finset.univ : Finset (Fin m)) fun j _ ↦ (hm (ts j)).const_mul (u j)
  have hZG : HasGaussianLaw Z P := (brownian_pair_gaussian hW ts u 1 (σ / sd) k0).snd
  have hmeasZ : Measurable Z := by
    refine measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_)
    exact (hWmeas _).const_mul _
  have hZ0 : P[Z] = 0 := by
    change ∫ ω, σ / sd * ∑ j, u j * W (ts j) ω ∂P = 0
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦
      ((hm (ts j)).integrable one_le_two).const_mul (u j)]
    simp [integral_const_mul, hW.integral_eval]
  have hZ1 : Var[Z; P] = 1 := by
    change Var[fun ω ↦ σ / sd * ∑ j, u j * W (ts j) ω; P] = 1
    rw [variance_const_mul, brownian_var_sum hW ts u]
    have h3 := hsd2.trans hfac
    field_simp
    linarith
  have hlaw : HasLaw Z (gaussianReal 0 1) P := by
    refine ⟨hZG.aemeasurable, ?_⟩
    rw [hZG.map_eq_gaussianReal, hZ0, hZ1]; simp
  refine ⟨hlaw, hmeasZ, fun k ↦ ⟨brownian_pair_gaussian hW ts u σ (σ / sd) k, ?_, ?_, ?_⟩⟩
  · have hk : cov[W (ts k), fun ω ↦ ∑ j, u j * W (ts j) ω; P]
        = ∑ j, u j * min (ts k : ℝ) (ts j) := brownian_cov_sum hW ts u k
    change cov[fun ω ↦ σ * W (ts k) ω, fun ω ↦ σ / sd * ∑ j, u j * W (ts j) ω; P] = _
    rw [covariance_const_mul_left, covariance_const_mul_right, hk]
    have h4 : ∑ j, u j * (σ ^ 2 * min (ts j : ℝ) (ts k))
        = σ ^ 2 * ∑ j, u j * min (ts k : ℝ) (ts j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [min_comm]; ring
    unfold condRate
    rw [h4]
    change σ * (σ / sd * _) = σ ^ 2 * _ / sd
    ring
  · rw [integral_const_mul, hW.integral_eval, mul_zero]
  · have hk : Var[W (ts k); P] = ts k := by
      rw [← covariance_self (hm (ts k)).aemeasurable, hW.covariance_eval, min_self]
    rw [variance_const_mul, hk]

/-- **The conditioning bound for discrete fixings under Black–Scholes, with the conditional mean
derived.** Let `W` be a pre-Brownian motion with measurable coordinates (the Brownian motion of
the pricing measure), `Sₜ = S exp((r − σ²/2) t + σ Wₜ)`, and fixing dates `tₖ` with weights `uₖ`
such that `uᵀCu > 0` (`Cᵢⱼ = σ² min(tᵢ, tⱼ)`). With `cₖ = condRate σ t u k` and
`dₖ = condShift F c k` for `Fₖ = S e^{r tₖ}`, if `expSum u d c` is positive exactly to the right
of `zs`, then `condBoundCall D u d c zs ≤ D · E[(∑ₖ uₖ S_{tₖ})⁺]`. For `u = (−1/N, …, −1/N, 1)`
at the fixing dates and `T` this is the average-strike call `(S_T − A)⁺`. The identification of
`expSum u d c (Z)` with `E[∑ₖ uₖ S_{tₖ} | Z]` is proved here (`brownian_regression`,
`setIntegral_expSum_eq_of_gaussianPairs`), not assumed. -/
theorem condBoundCall_le_integral_max_of_preBrownian {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hWmeas : ∀ s, Measurable (W s)) {m : ℕ} (S r σ : ℝ) (hS : 0 < S) (ts : Fin m → ℝ≥0)
    (u : Fin m → ℝ) (hvar : 0 < ∑ i, ∑ j, u i * u j * (σ ^ 2 * min (ts i : ℝ) (ts j)))
    (zs D : ℝ) (hD : 0 ≤ D)
    (hpos : ∀ z, 0 < expSum u
        (condShift (fun k ↦ S * Real.exp (r * ts k)) (condRate σ (fun j ↦ (ts j : ℝ)) u))
        (condRate σ (fun j ↦ (ts j : ℝ)) u) z ↔ zs < z) :
    condBoundCall D u
        (condShift (fun k ↦ S * Real.exp (r * ts k)) (condRate σ (fun j ↦ (ts j : ℝ)) u))
        (condRate σ (fun j ↦ (ts j : ℝ)) u) zs
      ≤ D * ∫ ω, max
          (∑ k, u k * (S * Real.exp ((r - σ ^ 2 / 2) * ts k + σ * W (ts k) ω))) 0 ∂P := by
  obtain ⟨hlaw, hZm, hk⟩ := brownian_regression hW hWmeas ts u σ hvar
  set sd := Real.sqrt (∑ i, ∑ j, u i * u j * (σ ^ 2 * min (ts i : ℝ) (ts j))) with hsd
  set Z : Ω → ℝ := fun ω ↦ σ / sd * ∑ j, u j * W (ts j) ω with hZ
  let V : Fin m → Ω → ℝ := fun k ω ↦ σ * W (ts k) ω
  let κ : Fin m → ℝ := fun k ↦ Real.log S + (r - σ ^ 2 / 2) * ts k
  have hc : (fun k ↦ cov[V k, Z; P]) = condRate σ (fun j ↦ (ts j : ℝ)) u :=
    funext fun k ↦ (hk k).2.1
  have hd : (fun k ↦ κ k + P[V k] + (Var[V k; P] - cov[V k, Z; P] ^ 2) / 2)
      = condShift (fun k ↦ S * Real.exp (r * ts k)) (condRate σ (fun j ↦ (ts j : ℝ)) u) := by
    funext k
    have h1 := (hk k).2.2.1
    have h2 := (hk k).2.2.2
    have h3 := (hk k).2.1
    simp only [V, κ, condShift] at h1 h2 h3 ⊢
    rw [h1, h2, h3, Real.log_mul hS.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have key := condBoundCall_le_integral_max_of_gaussianPairs hlaw hZm V κ u
    (fun k ↦ (hk k).1) zs D hD (by rw [hd, hc]; exact hpos)
  rw [hd, hc] at key
  refine key.trans (le_of_eq ?_)
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  beta_reduce
  have : ∑ k, u k * Real.exp (κ k + V k ω)
      = ∑ k, u k * (S * Real.exp ((r - σ ^ 2 / 2) * ts k + σ * W (ts k) ω)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [V, κ]
    rw [add_assoc, Real.exp_add, Real.exp_log hS]
  rw [this]

end Brownian

end Discharge

/-- The weights of `S_T − A`: `−1/N` at each of the `N` fixings and `1` at the last date `T`. -/
noncomputable def avgStrikeWeight (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  if k = Fin.last N then 1 else -(1 / (N : ℝ))

/-- The last weight is `1`. -/
@[simp] lemma avgStrikeWeight_last (N : ℕ) : avgStrikeWeight N (Fin.last N) = 1 := by
  simp [avgStrikeWeight]

/-- Each fixing weight is `−1/N`. -/
@[simp] lemma avgStrikeWeight_castSucc (N : ℕ) (i : Fin N) :
    avgStrikeWeight N i.castSucc = -(1 / (N : ℝ)) := by
  simp [avgStrikeWeight, Fin.castSucc_ne_last]

/-- Splitting off the last date: `∑ⱼ uⱼ f(j) = f(T) − (1/N) ∑ᵢ f(i)`. -/
lemma sum_avgStrikeWeight_mul (N : ℕ) (f : Fin (N + 1) → ℝ) :
    ∑ j, avgStrikeWeight N j * f j
      = f (Fin.last N) - (1 / (N : ℝ)) * ∑ i : Fin N, f i.castSucc := by
  rw [Fin.sum_univ_castSucc]
  simp [Finset.mul_sum, Finset.sum_neg_distrib]
  ring

/-- The gap `φ(T) − φ(tᵢ) ≥ (T − tᵢ)/N` for `φ(t) = ∑ⱼ uⱼ min(t, tⱼ)`. -/
lemma phi_gap (N : ℕ) (ts : Fin (N + 1) → ℝ) (hle : ∀ i : Fin N, ts i.castSucc ≤ ts (Fin.last N))
    (i : Fin N) :
    (ts (Fin.last N) - ts i.castSucc) / N ≤
      ∑ j, avgStrikeWeight N j * min (ts (Fin.last N)) (ts j)
        - ∑ j, avgStrikeWeight N j * min (ts i.castSucc) (ts j) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h ↦ by subst h; exact i.elim0)
  rw [sum_avgStrikeWeight_mul, sum_avgStrikeWeight_mul]
  set T := ts (Fin.last N)
  set s := ts i.castSucc
  have hsT : s ≤ T := hle i
  simp only [min_self, min_eq_left hsT]
  have hg : ∀ l : Fin N, min T (ts l.castSucc) - min s (ts l.castSucc) ≤ T - s := by
    intro l
    have := hle l
    rcases le_total s (ts l.castSucc) with h | h
    · rw [min_eq_left h, min_eq_right this]; linarith
    · rw [min_eq_right h, min_eq_right this]; linarith
  have hgi : min T (ts i.castSucc) - min s (ts i.castSucc) = 0 := by
    simp [s, min_eq_right hsT]
  have hsum : ∑ l : Fin N, (min T (ts l.castSucc) - min s (ts l.castSucc)) ≤ (N - 1) * (T - s) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hgi, zero_add]
    calc _ ≤ ∑ l ∈ Finset.univ.erase i, (T - s) := Finset.sum_le_sum fun l _ ↦ hg l
      _ = (N - 1) * (T - s) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
        simp [Nat.cast_sub (Fin.pos i)]
  rw [Finset.sum_sub_distrib] at hsum
  have h1 := mul_le_mul_of_nonneg_left hsum (one_div_nonneg.2 hN.le)
  have e : (1 / (N : ℝ)) * ((N - 1) * (T - s)) = (T - s) - (T - s) / N := by
    field_simp
  nlinarith [h1, e]

/-- `uᵀ(min(tᵢ,tⱼ))u = (1/N) ∑ᵢ (φ(T) − φ(tᵢ))` for `φ(t) = ∑ⱼ uⱼ min(t, tⱼ)`. -/
lemma sum_phi (N : ℕ) (hN : (N : ℝ) ≠ 0) (ts : Fin (N + 1) → ℝ) :
    ∑ i, ∑ j, avgStrikeWeight N i * avgStrikeWeight N j * min (ts i) (ts j)
      = (1 / (N : ℝ)) * ∑ i : Fin N,
          ((∑ j, avgStrikeWeight N j * min (ts (Fin.last N)) (ts j))
            - ∑ j, avgStrikeWeight N j * min (ts i.castSucc) (ts j)) := by
  have : ∀ i, ∑ j, avgStrikeWeight N i * avgStrikeWeight N j * min (ts i) (ts j)
      = avgStrikeWeight N i * ∑ j, avgStrikeWeight N j * min (ts i) (ts j) := fun i ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [this]
  rw [sum_avgStrikeWeight_mul]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_sub]
  field_simp

/-- The variance `uᵀCu` of the conditioning variable is positive. -/
lemma avgStrike_var_pos (N : ℕ) (ts : Fin (N + 1) → ℝ≥0) (σ : ℝ) (hσ : 0 < σ)
    (hle : ∀ i : Fin N, ts i.castSucc ≤ ts (Fin.last N))
    (hlt : ∃ i : Fin N, ts i.castSucc < ts (Fin.last N)) :
    0 < ∑ i, ∑ j, avgStrikeWeight N i * avgStrikeWeight N j *
      (σ ^ 2 * min (ts i : ℝ) (ts j)) := by
  obtain ⟨i0, hi0⟩ := hlt
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Fin.pos i0)
  have hle' : ∀ i : Fin N, (ts i.castSucc : ℝ) ≤ ts (Fin.last N) := fun i ↦ by exact_mod_cast hle i
  have h1 : ∑ i, ∑ j, avgStrikeWeight N i * avgStrikeWeight N j * (σ ^ 2 * min (ts i : ℝ) (ts j))
      = σ ^ 2 * ∑ i, ∑ j, avgStrikeWeight N i * avgStrikeWeight N j * min (ts i : ℝ) (ts j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, sum_phi N hN.ne']
  have hgap := fun i ↦ phi_gap N (fun j ↦ (ts j : ℝ)) hle' i
  have hpos : 0 < ∑ i : Fin N, ((ts (Fin.last N) : ℝ) - ts i.castSucc) / N := by
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i0, Finset.mem_univ _, ?_⟩
    · exact div_nonneg (sub_nonneg.2 (hle' i)) hN.le
    · exact div_pos (sub_pos.2 (by exact_mod_cast hi0)) hN
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hgap i
  have h2 : 0 < (1 / (N : ℝ)) * ∑ i : Fin N,
      ((∑ j, avgStrikeWeight N j * min ((ts (Fin.last N) : ℝ)) (ts j))
        - ∑ j, avgStrikeWeight N j * min ((ts i.castSucc : ℝ)) (ts j)) :=
    mul_pos (one_div_pos.2 hN) (lt_of_lt_of_le hpos this)
  exact mul_pos (by positivity) h2

/-- The rate difference `cₖ − c_T` as `σ²/√(uᵀCu)` times `φ(tₖ) − φ(T)`. -/
lemma condRate_avgStrike_sub (N : ℕ) (ts : Fin (N + 1) → ℝ≥0) (σ : ℝ) (k : Fin (N + 1)) :
    condRate σ (fun j ↦ (ts j : ℝ)) (avgStrikeWeight N) k
        - condRate σ (fun j ↦ (ts j : ℝ)) (avgStrikeWeight N) (Fin.last N)
      = σ ^ 2 / Real.sqrt (∑ i, ∑ j, avgStrikeWeight N i * avgStrikeWeight N j *
          (σ ^ 2 * min (ts i : ℝ) (ts j)))
        * (∑ j, avgStrikeWeight N j * min (ts k : ℝ) (ts j)
          - ∑ j, avgStrikeWeight N j * min (ts (Fin.last N) : ℝ) (ts j)) := by
  unfold condRate
  rw [← sub_div]
  have : ∀ l : Fin (N + 1), ∑ j, avgStrikeWeight N j * (σ ^ 2 * min (ts j : ℝ) (ts l))
      = σ ^ 2 * ∑ j, avgStrikeWeight N j * min (ts l : ℝ) (ts j) := fun l ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [min_comm]; ring
  simp only [this]
  ring

/-- A fixing strictly before `T` has a rate strictly below `c_T`. -/
lemma avgStrike_rate_lt (N : ℕ) (ts : Fin (N + 1) → ℝ≥0) (σ : ℝ) (hσ : 0 < σ)
    (hle : ∀ i : Fin N, ts i.castSucc ≤ ts (Fin.last N))
    (hlt : ∃ i : Fin N, ts i.castSucc < ts (Fin.last N)) (i : Fin N)
    (hi : ts i.castSucc < ts (Fin.last N)) :
    condRate σ (fun j ↦ (ts j : ℝ)) (avgStrikeWeight N) i.castSucc
      < condRate σ (fun j ↦ (ts j : ℝ)) (avgStrikeWeight N) (Fin.last N) := by
  have hvar := avgStrike_var_pos N ts σ hσ hle hlt
  have hsd : 0 < Real.sqrt (∑ i, ∑ j, avgStrikeWeight N i * avgStrikeWeight N j *
      (σ ^ 2 * min (ts i : ℝ) (ts j))) := Real.sqrt_pos.2 hvar
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Fin.pos i)
  have hgap := phi_gap N (fun j ↦ (ts j : ℝ)) (fun l ↦ by exact_mod_cast hle l) i
  have h0 : 0 < (ts (Fin.last N) : ℝ) - ts i.castSucc := sub_pos.2 (by exact_mod_cast hi)
  have h5 := lt_of_lt_of_le (div_pos h0 hN) hgap
  have hcoef : 0 < σ ^ 2 / Real.sqrt (∑ i, ∑ j, avgStrikeWeight N i * avgStrikeWeight N j *
      (σ ^ 2 * min (ts i : ℝ) (ts j))) := div_pos (by positivity) hsd
  have := condRate_avgStrike_sub N ts σ i.castSucc
  have h6 : 0 < σ ^ 2 / Real.sqrt (∑ i, ∑ j, avgStrikeWeight N i * avgStrikeWeight N j *
      (σ ^ 2 * min (ts i : ℝ) (ts j))) *
        ((∑ j, avgStrikeWeight N j * min (ts (Fin.last N) : ℝ) (ts j))
          - ∑ j, avgStrikeWeight N j * min (ts i.castSucc : ℝ) (ts j)) := mul_pos hcoef h5
  nlinarith [this, h6]

/-- Every fixing has a rate at most `c_T`. -/
lemma avgStrike_rate_le (N : ℕ) (ts : Fin (N + 1) → ℝ≥0) (σ : ℝ) (hσ : 0 < σ)
    (hle : ∀ i : Fin N, ts i.castSucc ≤ ts (Fin.last N))
    (hlt : ∃ i : Fin N, ts i.castSucc < ts (Fin.last N)) (i : Fin N) :
    condRate σ (fun j ↦ (ts j : ℝ)) (avgStrikeWeight N) i.castSucc
      ≤ condRate σ (fun j ↦ (ts j : ℝ)) (avgStrikeWeight N) (Fin.last N) := by
  rcases (hle i).lt_or_eq with h | h
  · exact (avgStrike_rate_lt N ts σ hσ hle hlt i h).le
  · simp only [condRate, h]; exact le_rfl

open Filter Topology in
/-- **A root of `expSum` for the average-strike weights.** If the fixing rates are at most `c_T`,
strictly below it for one fixing, and fixings with rate `c_T` have the shift of `T`, then
`expSum (avgStrikeWeight N) d c` has a root: `expSum z · e^{−c_T z}` is continuous, tends to
`−∞` at `−∞` and to a positive limit at `+∞`. -/
lemma exists_root_avgStrike (N : ℕ) (d c : Fin (N + 1) → ℝ)
    (hc : ∀ i : Fin N, c i.castSucc ≤ c (Fin.last N)) (i0 : Fin N)
    (hi0 : c i0.castSucc < c (Fin.last N))
    (hd : ∀ i : Fin N, c i.castSucc = c (Fin.last N) → d i.castSucc = d (Fin.last N)) :
    ∃ zs, expSum (avgStrikeWeight N) d c zs = 0 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Fin.pos i0)
  set p := c (Fin.last N) with hp
  set E := Real.exp (d (Fin.last N)) with hE
  have hEpos : 0 < E := Real.exp_pos _
  let g : Fin N → ℝ → ℝ := fun i z ↦ Real.exp (d i.castSucc + (c i.castSucc - p) * z)
  let h : ℝ → ℝ := fun z ↦ E - (1 / (N : ℝ)) * ∑ i, g i z
  have hexp : ∀ z, expSum (avgStrikeWeight N) d c z = h z * Real.exp (p * z) := by
    intro z
    unfold expSum
    rw [sum_avgStrikeWeight_mul (N := N) (fun j ↦ Real.exp (d j + c j * z))]
    have e1 : Real.exp (d (Fin.last N) + c (Fin.last N) * z) = E * Real.exp (p * z) := by
      rw [hE, hp, ← Real.exp_add]
    have e2 : ∀ i : Fin N, Real.exp (d i.castSucc + c i.castSucc * z)
        = g i z * Real.exp (p * z) := fun i ↦ by
      simp only [g]; rw [← Real.exp_add]; congr 1; ring
    simp only [e1, e2, ← Finset.sum_mul, h]
    ring
  have hcont : Continuous h := by
    simp only [h, g]; fun_prop
  -- below
  obtain ⟨z1, hz1⟩ : ∃ z1, h z1 < 0 := by
    have hlim : Tendsto (fun z : ℝ ↦ g i0 z) atBot atTop := by
      have h1 : Tendsto (fun z : ℝ ↦ (c i0.castSucc - p) * z) atBot atTop :=
        tendsto_id.const_mul_atBot_of_neg (sub_neg.2 hi0)
      exact Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_left _ _ h1)
    obtain ⟨z, hz⟩ := (hlim.eventually_gt_atTop (N * E)).exists
    refine ⟨z, ?_⟩
    have hle : g i0 z ≤ ∑ i, g i z :=
      Finset.single_le_sum (f := fun i ↦ g i z) (fun i _ ↦ (Real.exp_pos _).le)
        (Finset.mem_univ i0)
    simp only [h]
    have : (N : ℝ) * E < ∑ i, g i z := lt_of_lt_of_le hz hle
    have h2 : E < (1 / (N : ℝ)) * ∑ i, g i z := by
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ hN]; linarith
    linarith
  -- above
  obtain ⟨z2, hz2⟩ : ∃ z2, 0 < h z2 ∧ z1 ≤ z2 := by
    let L : ℝ := E - (1 / (N : ℝ)) *
      ∑ i : Fin N, (if c i.castSucc = p then Real.exp (d i.castSucc) else 0)
    have hg : ∀ i : Fin N, Tendsto (g i) atTop
        (𝓝 (if c i.castSucc = p then Real.exp (d i.castSucc) else 0)) := by
      intro i
      by_cases hi : c i.castSucc = p
      · simp [g, hi]
      · have hlt : c i.castSucc - p < 0 := sub_neg.2 (lt_of_le_of_ne (hc i) hi)
        have h1 : Tendsto (fun z : ℝ ↦ d i.castSucc + (c i.castSucc - p) * z) atTop atBot :=
          tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atTop_of_neg hlt)
        have hite : (if c i.castSucc = p then Real.exp (d i.castSucc) else 0) = 0 := by
          simp [hi]
        rw [hite]
        exact Real.tendsto_exp_atBot.comp h1
    have hT : Tendsto h atTop (𝓝 L) :=
      tendsto_const_nhds.sub ((tendsto_finsetSum _ fun i _ ↦ hg i).const_mul _)
    have hLpos : 0 < L := by
      have hterm : ∀ i : Fin N, (if c i.castSucc = p then Real.exp (d i.castSucc) else 0) ≤ E := by
        intro i
        by_cases hi : c i.castSucc = p
        · simp [hi, hd i hi, hE]
        · simpa [hi] using hEpos.le
      have h0 : (if c i0.castSucc = p then Real.exp (d i0.castSucc) else 0) = 0 := by
        simp [hi0.ne]
      have hsum : ∑ i : Fin N, (if c i.castSucc = p then Real.exp (d i.castSucc) else 0)
          ≤ (N - 1) * E := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), h0, zero_add]
        calc _ ≤ ∑ l ∈ Finset.univ.erase i0, E := Finset.sum_le_sum fun l _ ↦ hterm l
          _ = (N - 1) * E := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0)]
            simp [Nat.cast_sub (Fin.pos i0)]
      have := mul_le_mul_of_nonneg_left hsum (one_div_nonneg.2 hN.le)
      have e : (1 / (N : ℝ)) * ((N - 1) * E) = E - E / N := by field_simp
      have : 0 < E / N := div_pos hEpos hN
      simp only [L]; nlinarith
    obtain ⟨z, hz, hz'⟩ := ((hT.eventually (lt_mem_nhds hLpos)).and
      (eventually_ge_atTop z1)).exists
    exact ⟨z, hz, hz'⟩
  have hsign1 : expSum (avgStrikeWeight N) d c z1 < 0 := by
    rw [hexp]; exact mul_neg_of_neg_of_pos hz1 (Real.exp_pos _)
  have hsign2 : 0 < expSum (avgStrikeWeight N) d c z2 := by
    rw [hexp]; exact mul_pos hz2.1 (Real.exp_pos _)
  obtain ⟨zs, -, hzs⟩ := intermediate_value_Icc hz2.2 (continuous_expSum _ d c).continuousOn
    ⟨hsign1.le, hsign2.le⟩
  exact ⟨zs, hzs⟩

/-- **The discrete average-strike conditioning bound, unconditional.** Let `W` be a pre-Brownian
motion with measurable coordinates (the Brownian motion of the pricing measure),
`Sₜ = S exp((r − σ²/2) t + σ Wₜ)`, and `N` fixing dates `tᵢ ≤ T` of which at least one is before
`T`; `T` is the last date of `ts`. With the rates `cₖ = condRate σ t u k`, the shifts
`dₖ = condShift F c k` (`Fₖ = S e^{r tₖ}`) and `u = avgStrikeWeight N`, the exponential sum
`expSum u d c` is positive exactly to the right of some point `zs`, and for a discount
`D ≥ 0`, `condBoundCall D u d c zs ≤ D · E[(S_T − (1/N) ∑ᵢ S_{tᵢ})⁺]`. The conditional mean,
the single crossing and the root are all derived, none is assumed. -/
theorem condBoundCall_le_avgStrike_call {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hWmeas : ∀ s, Measurable (W s)) (S r σ : ℝ) (hS : 0 < S) (hσ : 0 < σ) (N : ℕ)
    (ts : Fin (N + 1) → ℝ≥0) (hle : ∀ i : Fin N, ts i.castSucc ≤ ts (Fin.last N))
    (hlt : ∃ i : Fin N, ts i.castSucc < ts (Fin.last N)) (D : ℝ) (hD : 0 ≤ D) :
    ∃ zs, (∀ z, 0 < expSum (avgStrikeWeight N)
          (condShift (fun k ↦ S * Real.exp (r * ts k))
            (condRate σ (fun j ↦ (ts j : ℝ)) (avgStrikeWeight N)))
          (condRate σ (fun j ↦ (ts j : ℝ)) (avgStrikeWeight N)) z ↔ zs < z) ∧
      condBoundCall D (avgStrikeWeight N)
          (condShift (fun k ↦ S * Real.exp (r * ts k))
            (condRate σ (fun j ↦ (ts j : ℝ)) (avgStrikeWeight N)))
          (condRate σ (fun j ↦ (ts j : ℝ)) (avgStrikeWeight N)) zs
        ≤ D * ∫ ω, max (S * Real.exp ((r - σ ^ 2 / 2) * ts (Fin.last N)
              + σ * W (ts (Fin.last N)) ω)
            - (1 / (N : ℝ)) * ∑ i : Fin N, S * Real.exp ((r - σ ^ 2 / 2) * ts i.castSucc
              + σ * W (ts i.castSucc) ω)) 0 ∂P := by
  set c := condRate σ (fun j ↦ (ts j : ℝ)) (avgStrikeWeight N) with hc
  set d := condShift (fun k ↦ S * Real.exp (r * ts k)) c with hd
  have hvar := avgStrike_var_pos N ts σ hσ hle hlt
  obtain ⟨i0, hi0⟩ := hlt
  have hlt' : ∃ i : Fin N, ts i.castSucc < ts (Fin.last N) := ⟨i0, hi0⟩
  have hroot : ∃ zs, expSum (avgStrikeWeight N) d c zs = 0 := by
    refine exists_root_avgStrike N d c (avgStrike_rate_le N ts σ hσ hle hlt') i0
      (avgStrike_rate_lt N ts σ hσ hle hlt' i0 hi0) fun i hi ↦ ?_
    have hti : ts i.castSucc = ts (Fin.last N) := by
      by_contra hne
      exact (avgStrike_rate_lt N ts σ hσ hle hlt' i ((hle i).lt_of_ne hne)).ne hi
    simp only [hd, condShift, hi, hti]
  obtain ⟨zs, hzs⟩ := hroot
  have hsign : ∀ k, 0 ≤ avgStrikeWeight N k * (c k - c (Fin.last N)) := by
    intro k
    induction k using Fin.lastCases with
    | last => simp
    | cast i =>
      rw [avgStrikeWeight_castSucc]
      have := avgStrike_rate_le N ts σ hσ hle hlt' i
      have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Fin.pos i)
      nlinarith [one_div_pos.2 hN]
  have hstrict : ∃ k, 0 < avgStrikeWeight N k * (c k - c (Fin.last N)) := by
    refine ⟨i0.castSucc, ?_⟩
    rw [avgStrikeWeight_castSucc]
    have := avgStrike_rate_lt N ts σ hσ hle hlt' i0 hi0
    have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Fin.pos i0)
    nlinarith [one_div_pos.2 hN]
  have hpos := expSum_pos_iff_of_root hsign hstrict hzs
  refine ⟨zs, hpos, ?_⟩
  have key := condBoundCall_le_integral_max_of_preBrownian hW hWmeas S r σ hS ts
    (avgStrikeWeight N) hvar zs D hD hpos
  refine key.trans (le_of_eq ?_)
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  beta_reduce
  rw [sum_avgStrikeWeight_mul (N := N)
    (fun k ↦ S * Real.exp ((r - σ ^ 2 / 2) * ts k + σ * W (ts k) ω))]

/-- With one fixing the weights are `(−1, 1)`. -/
lemma avgStrikeWeight_one : avgStrikeWeight 1 = ![-1, 1] := by
  funext k
  fin_cases k <;> simp [avgStrikeWeight]

/-- **The one-fixing case of `condBoundCall_le_avgStrike_call`.** With `N = 1` and dates
`(t, T)`, `t < T`, the unconditional bound reads
`S · bsV 1 r σ 1 (T − t) ≤ e^{−rT} E[(S_T − S_t)⁺]`: the closed form of
`condBoundCall_one_fixing` is a lower bound for the discounted forward-start payoff under the
Brownian model, with the conditional mean derived. -/
theorem condBoundCall_one_fixing_le {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hWmeas : ∀ s, Measurable (W s)) (S r σ : ℝ) (hS : 0 < S) (hσ : 0 < σ) (t T : ℝ≥0)
    (htT : t < T) :
    S * bsV 1 r σ 1 (T - t) ≤ Real.exp (-(r * T)) * ∫ ω, max
      (S * Real.exp ((r - σ ^ 2 / 2) * T + σ * W T ω)
        - S * Real.exp ((r - σ ^ 2 / 2) * t + σ * W t ω)) 0 ∂P := by
  obtain ⟨zs, hpos, hb⟩ := condBoundCall_le_avgStrike_call hW hWmeas S r σ hS hσ 1
    ![t, T] (fun i ↦ by fin_cases i; exact htT.le) ⟨0, htT⟩ (Real.exp (-(r * T)))
    (Real.exp_pos _).le
  have hF : (fun k : Fin 2 ↦ S * Real.exp (r * (![t, T] k : ℝ≥0))) =
      ![S * Real.exp (r * t), S * Real.exp (r * T)] := by
    funext k; fin_cases k <;> simp
  have hts : (fun j : Fin 2 ↦ ((![t, T] j : ℝ≥0) : ℝ)) = ![(t : ℝ), T] := by
    funext k; fin_cases k <;> simp
  rw [avgStrikeWeight_one, hF, hts] at hpos hb
  obtain ⟨hpos1, hval⟩ := condBoundCall_one_fixing S r σ t T hS hσ (by exact_mod_cast htT)
  have hzs : zs = σ * Real.sqrt (T - t) / 2 - r * (T - t) / (σ * Real.sqrt (T - t)) := by
    set z1 := σ * Real.sqrt (T - t) / 2 - r * (T - t) / (σ * Real.sqrt (T - t))
    refine le_antisymm ?_ ?_
    · by_contra h
      rw [not_le] at h
      have h1 := (hpos1 zs).2 h
      exact lt_irrefl _ ((hpos zs).1 h1)
    · by_contra h
      rw [not_le] at h
      have h1 := (hpos z1).2 h
      exact lt_irrefl _ ((hpos1 z1).1 h1)
  rw [hzs, hval] at hb
  simpa [Fin.sum_univ_one] using hb

end AsianAverageStrike

end MathFin
