/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# The price and its delta in a local volatility model

Under the pricing measure of a local volatility model the asset solves `dS = r S dt + a(t, S) dB`,
where `a(t, S)` is `S` times the local volatility. The price of the claim `g(S_T)` at the time `t`
and the asset price `S` is then the discounted mean `V(t, S) = e^{-r (T - t)} E[g(S_T)]`. In general
there is no closed formula. A desk computes `V` by a simulation, or by a solver for the pricing
equation `V_t + r S V_S + ½ a(t, S)² V_SS = r V`, `V(T, S) = g(S)`. It also needs the derivative in
`S`, the delta. To simulate the mean again from a slightly different start costs a second run, and
the difference quotient is noisy.

For smooth `a` and `g` this file shows:

* `V` at the time zero is the price `Market.price` of the claim in a market with the bank account
  `e^{rt}` whose asset solves the equation under the measure of the price;
* the delta at the time zero is `e^{-r T} E[g'(S_T) Y_T]`, where `Y` is the derivative of the asset
  price in its start and solves the linearised equation `dY = r Y dt + a'(t, S) Y dB`, `Y_0 = 1`. It
  can be simulated along the same path, with the same noise;
* `V` solves the pricing equation. So the simulation and the solver aim at the same number;
* a solution of the equation that has polynomial growth is `V`. Here `g` need not be smooth: a
  classical solution with the payoff of a call as terminal value is the discounted mean of the call.

The inputs `a`, `r` and `g` are taken as given. How `a` is calibrated to option prices is not a
question here.

Limits: `a` is continuous in time and price and has bounded continuous derivatives in the price of
the orders one and two (the delta along the path asks only for a bounded derivative of the order
one); `a(t, 0) = 0` is not asked, and `a(t, S) = S ^ β` with `0 < β < 1`, which is
not Lipschitz at zero, is excluded. The worked coefficient `a(t, S) = 2 + sin S` shows that the
hypotheses can be met; it is not a model of a stock, since its price can be negative. For the delta
along the path the payoff `g` is differentiable with a bounded derivative, and for the pricing
equation it has bounded continuous derivatives of the orders one and two. The payoff of a call has a kink, so neither covers it; that its price solves the
equation is not shown. That a pricing measure exists, that the measure under which the asset solves
the equation is one, that the claim can be hedged and that the hedge holds `V_S` units of the asset
is not shown either.

## Main definitions

* `IsSmoothLocalVol`: the assumption on `a`.
* `localVolPrice`: the discounted mean `V`.

## Main results

* `price_eq_localVolPrice`: `V` at the time zero is the market price of the claim.
* `exists_hasDerivAt_discounted_mean`: the delta along the path.
* `exists_pricing_equation`: `V` solves the pricing equation.
* `eq_localVolPrice`: a solution of polynomial growth is `V`.
* `hasDerivAt_localVolPrice`: the delta of the price at the time zero, along the path.
* `exists_hasDerivAt_discounted_mean_sin`, `exists_pricing_equation_sin`: the case
  `a(t, S) = 2 + sin S` and `g = sin`.

## References

* [B. Dupire, *Pricing with a smile*][Dupire1994]
* [P. Glasserman, *Monte Carlo Methods in Financial Engineering*][Glasserman2003], chapter 7

## Tags

local volatility, delta, pathwise derivative, Monte Carlo, stochastic flow, pricing equation,
Feynman–Kac formula, MSC 91G20, MSC 91G60
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open MathFinLib MathFinLib.Contracts MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal

namespace MathFinLib.Examples.PathwiseDelta

/-- The diffusion coefficient `a (t, S)`, the asset price times the local volatility, is continuous
and has bounded continuous derivatives in `S` of the orders one and two, on bounded intervals of
time. -/
structure IsSmoothLocalVol (a : ℝ≥0 → ℝ → ℝ) : Prop where
  continuous : Continuous (Function.uncurry a)
  contDiff : ∀ t, ContDiff ℝ 2 (a t)
  abs_deriv_le : ∀ T, ∃ K : ℝ, ∀ t ≤ T, ∀ S, |deriv (a t) S| ≤ K ∧ |deriv (deriv (a t)) S| ≤ K

/-- The drift `r S` of the asset under the pricing measure, with a state that has one coordinate. -/
def assetDrift (r : ℝ) : ℝ≥0 → (Unit → ℝ) → Unit → ℝ := fun _ x _ ↦ r * x ()

/-- The diffusion coefficient, with one asset and one Brownian motion. -/
def assetDiffusion (a : ℝ≥0 → ℝ → ℝ) : ℝ≥0 → (Unit → ℝ) → Unit → Unit → ℝ :=
  fun t x _ _ ↦ a t (x ())

variable {a : ℝ≥0 → ℝ → ℝ} {g : ℝ → ℝ}

/-- The equation of the asset has coefficients to which the theorems on the flow of solutions
apply. -/
theorem IsSmoothLocalVol.isTwiceDifferentiableCoeff (ha : IsSmoothLocalVol a) (r : ℝ) :
    IsTwiceDifferentiableCoeff (assetDrift r) (assetDiffusion a) := by
  have h1 : deriv (fun s ↦ r * s) = fun _ ↦ r := by ext; simp
  have h2 (t : ℝ≥0) : (deriv fun s (_ : Unit) ↦ a t s) = fun s _ ↦ deriv (a t) s :=
    deriv_const_unit ((ha.contDiff t).differentiable two_ne_zero)
  have h3 (t : ℝ≥0) : (deriv fun s (_ : Unit) ↦ deriv (a t) s) = fun s _ ↦ deriv (deriv (a t)) s :=
    deriv_const_unit (((contDiff_succ_iff_deriv (n := 1)).1 (ha.contDiff t)).2.2.differentiable
      one_ne_zero)
  refine isTwiceDifferentiableCoeff_scalar (b := fun _ s ↦ r * s) (σ := fun t s _ ↦ a t s)
    (by unfold Function.uncurry; fun_prop) (.of_eval fun _ ↦ ha.continuous.measurable)
    (fun _ ↦ by fun_prop) (fun t ↦ contDiff_pi.2 fun _ ↦ ha.contDiff t) (fun T ↦ ?_) (fun T ↦ ?_)
    fun T ↦ ?_
  · obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T)
      (f := fun t ↦ a t 0) (ha.continuous.comp (by fun_prop :
        Continuous fun t : ℝ≥0 ↦ (t, (0 : ℝ)))).continuousOn
    refine ⟨max 0 K, fun t ht ↦ ⟨by simp, ?_⟩⟩
    rw [pi_norm_const]
    exact (hK t ⟨zero_le, ht⟩).trans (le_max_right _ _)
  · obtain ⟨K, hK⟩ := ha.abs_deriv_le T
    refine ⟨max |r| K, fun t ht x ↦ ⟨?_, ?_⟩⟩
    · rw [h1]
      exact le_max_left _ _
    · rw [h2, pi_norm_const]
      exact (hK t ht x).1.trans (le_max_right _ _)
  · obtain ⟨K, hK⟩ := ha.abs_deriv_le T
    refine ⟨max 0 K, fun t ht x ↦ ⟨by rw [h1]; simp, ?_⟩⟩
    rw [h2, h3, pi_norm_const]
    exact (hK t ht x).2.trans (le_max_right _ _)

/-- With a bounded derivative in `S` of the order one, the equation of the asset has coefficients
to which the theorems on the first derivative in the start apply. -/
theorem isDifferentiableCoeff_localVol (r : ℝ) (hac : Continuous (Function.uncurry a))
    (had : ∀ t, Differentiable ℝ (a t)) (haK : ∀ T, ∃ K : ℝ, ∀ t ≤ T, ∀ S, |deriv (a t) S| ≤ K) :
    IsDifferentiableCoeff (assetDrift r) (assetDiffusion a) := by
  have h1 : deriv (fun s ↦ r * s) = fun _ ↦ r := by ext; simp
  have h2 (t : ℝ≥0) : (deriv fun s (_ : Unit) ↦ a t s) = fun s _ ↦ deriv (a t) s :=
    deriv_const_unit (had t)
  refine isDifferentiableCoeff_scalar (b := fun _ s ↦ r * s) (σ := fun t s _ ↦ a t s)
    (by unfold Function.uncurry; fun_prop) (.of_eval fun _ ↦ hac.measurable)
    (fun _ ↦ by fun_prop) (fun t ↦ differentiable_pi.2 fun _ ↦ had t) (fun T ↦ ?_) fun T ↦ ?_
  · obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T)
      (f := fun t ↦ a t 0) (hac.comp (by fun_prop :
        Continuous fun t : ℝ≥0 ↦ (t, (0 : ℝ)))).continuousOn
    refine ⟨max 0 K, fun t ht ↦ ⟨by simp, ?_⟩⟩
    rw [pi_norm_const]
    exact (hK t ⟨zero_le, ht⟩).trans (le_max_right _ _)
  · obtain ⟨K, hK⟩ := haK T
    refine ⟨max |r| K, fun t ht x ↦ ⟨?_, ?_⟩⟩
    · rw [h1]
      exact le_max_left _ _
    · rw [h2, pi_norm_const]
      exact (hK t ht x).trans (le_max_right _ _)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ}

/-- **The delta along the path.** On every space with a Brownian motion whose filtration contains
the null sets there are a flow `X` of asset prices, `X S` starting at `S`, and its linearised flow
`Y`, such that the derivative of `e^{-r T} E[g (X_T)]` in the start is `E[e^{-r T} g' (X_T) Y_T]`,
at every start `S`. Of `a` only continuity and a bounded derivative in `S` are used. -/
theorem exists_hasDerivAt_discounted_mean (hac : Continuous (Function.uncurry a))
    (had : ∀ t, Differentiable ℝ (a t)) (haK : ∀ T, ∃ K : ℝ, ∀ t ≤ T, ∀ S, |deriv (a t) S| ≤ K)
    (r : ℝ) (T : ℝ≥0) (hg : Differentiable ℝ g) {A : ℝ} (hgA : ∀ s, |deriv g s| ≤ A)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) :
    ∃ X Y, IsSDEFlow hB (assetDrift r) (assetDiffusion a) X ∧
      IsTangentFlow hB (assetDrift r) (assetDiffusion a) X Y ∧ ∀ S,
        HasDerivAt (fun s ↦ Real.exp (-(r * T)) * ∫ ω, g (X (fun _ ↦ s) ω T ()) ∂μ)
          (∫ ω, Real.exp (-(r * T))
            * (deriv g (X (fun _ ↦ S) ω T ()) * Y (fun _ ↦ S) ω T 1 ()) ∂μ) S := by
  have hc := isDifferentiableCoeff_localVol r hac had haK
  obtain ⟨X, hXs, hX0, hXc⟩ := hc.isLipschitzCoeff.exists_continuous_solutions h0 hB hBc
  obtain ⟨Y, hY⟩ := hc.exists_isTangentFlow h0 hBc hXs
  refine ⟨X, Y, ⟨hXs, hX0, hXc⟩, hY, fun S ↦ ?_⟩
  rw [integral_const_mul]
  exact (hY.hasDerivAt_integral_comp hXs (fun x ↦ ae_of_all _ (hX0 x)) hc hBc
    (lipschitzWith_of_nnNorm_deriv_le hg fun s ↦ NNReal.le_toNNReal_of_coe_le (hgA s)) T S
    (ae_of_all _ fun _ ↦ hg _)).const_mul _

/-- The coefficient `2 + sin S` satisfies the assumption. It does not vanish at `S = 0`, so the
price may become negative, as in the model of Bachelier. -/
theorem isSmoothLocalVol_two_add_sin : IsSmoothLocalVol fun _ S ↦ 2 + Real.sin S where
  continuous := by unfold Function.uncurry; fun_prop
  contDiff _ := contDiff_const.add Real.contDiff_sin
  abs_deriv_le _ := ⟨1, fun t _ S ↦ by
    have h1 : deriv (fun S : ℝ ↦ 2 + Real.sin S) = Real.cos := by ext; simp
    rw [h1, Real.deriv_cos']
    exact ⟨Real.abs_cos_le_one S, by simpa using Real.abs_sin_le_one S⟩⟩

/-- The delta along the path for `a (t, S) = 2 + sin S` and the payoff `sin S`. -/
theorem exists_hasDerivAt_discounted_mean_sin (r : ℝ) (T : ℝ≥0) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) :
    ∃ X Y, IsSDEFlow hB (assetDrift r) (assetDiffusion fun _ S ↦ 2 + Real.sin S) X ∧
      IsTangentFlow hB (assetDrift r) (assetDiffusion fun _ S ↦ 2 + Real.sin S) X Y ∧ ∀ S,
        HasDerivAt (fun s ↦ Real.exp (-(r * T)) * ∫ ω, Real.sin (X (fun _ ↦ s) ω T ()) ∂μ)
          (∫ ω, Real.exp (-(r * T))
            * (Real.cos (X (fun _ ↦ S) ω T ()) * Y (fun _ ↦ S) ω T 1 ()) ∂μ) S := by
  have ha := isSmoothLocalVol_two_add_sin
  simpa only [Real.deriv_sin] using exists_hasDerivAt_discounted_mean ha.continuous
    (fun t ↦ (ha.contDiff t).differentiable two_ne_zero)
    (fun T ↦ (ha.abs_deriv_le T).imp fun _ h t ht S ↦ (h t ht S).1) r T Real.differentiable_sin
    (A := 1) (fun s ↦ by simpa using Real.abs_cos_le_one s) h0 hB hBc

/-! ### The price and the pricing equation -/

variable {r A : ℝ} {T : ℝ≥0}

/-- **The discounted mean** `V (t, S) = e^{-r (T - t)} E[g (S_T)]` under the transition law of the
equation, from `S` at the time `t`. It is the price of the claim `g (S_T)` if that law is the one
under a pricing measure; at the time zero it is `Market.price` under the measure for which the asset
solves the equation (`price_eq_localVolPrice`). -/
def localVolPrice (ha : IsSmoothLocalVol a) (r : ℝ) (T : ℝ≥0) (g : ℝ → ℝ) (t S : ℝ) : ℝ :=
  feynmanKacValue (ha.isTwiceDifferentiableCoeff r).isLipschitzCoeff r T (fun x ↦ g (x ()))
    (t, fun _ ↦ S)

/-- **The discounted mean solves the pricing equation** `V_t + r S V_S + ½ a² V_SS = r V` for
`0 < t < T`, and it is `g` at `T`. -/
theorem exists_pricing_equation (ha : IsSmoothLocalVol a) (r : ℝ) (T : ℝ≥0) (hg : ContDiff ℝ 2 g)
    (hg1 : ∀ s, |deriv g s| ≤ A) (hg2 : ∀ s, |deriv (deriv g) s| ≤ A) :
    ∃ V_t V_S V_SS : ℝ → ℝ → ℝ,
      (∀ t : ℝ≥0, 0 < t → t < T → ∀ S,
        HasDerivAt (fun t ↦ localVolPrice ha r T g t S) (V_t t S) t ∧
        HasDerivAt (localVolPrice ha r T g t) (V_S t S) S ∧ HasDerivAt (V_S t) (V_SS t S) S ∧
        V_t t S + r * S * V_S t S + 1 / 2 * a t S ^ 2 * V_SS t S = r * localVolPrice ha r T g t S) ∧
      ∀ S, localVolPrice ha r T g T S = g S := by
  obtain ⟨V_t, V_S, V_SS, ht, hS, hpde, hT, -⟩ :=
    (ha.isTwiceDifferentiableCoeff r).exists_hasDerivAt_feynmanKacValue
      (b := fun _ s ↦ r * s) (σ := fun t s _ ↦ a t s) (fun _ ↦ by fun_prop)
      (fun t ↦ contDiff_pi.2 fun _ ↦ ha.contDiff t) (by unfold Function.uncurry; fun_prop)
      (continuous_pi fun _ ↦ ha.continuous) hg hg1 hg2 r T
  simp only [Finset.univ_unique, Finset.sum_singleton] at hpde
  exact ⟨V_t, V_S, V_SS, fun t h0 h S ↦ ⟨ht t ⟨h0, h⟩ S, (hS t ⟨t.2, h.le⟩ S).1,
    (hS t ⟨t.2, h.le⟩ S).2, hpde t S⟩, hT⟩

/-- **A solution of the pricing equation is the discounted mean.** Let `u` have continuous
derivatives `u_t`, `u_S` and `u_SS` for `0 < t < T`, be continuous and of polynomial growth in the
asset price on `0 ≤ t ≤ T`, and solve the pricing equation with `u (T, S) = g S`. Then `u` is
`localVolPrice`. The payoff `g` need not be smooth. -/
theorem eq_localVolPrice (ha : IsSmoothLocalVol a) {u u_t u_S u_SS : ℝ → ℝ → ℝ} {m : ℕ}
    (ht : ∀ t ∈ Ioo 0 (T : ℝ), ∀ S, HasDerivAt (fun t ↦ u t S) (u_t t S) t)
    (hS : ∀ t ∈ Ioo 0 (T : ℝ), ∀ S, HasDerivAt (u t) (u_S t S) S)
    (hSS : ∀ t ∈ Ioo 0 (T : ℝ), ∀ S, HasDerivAt (u_S t) (u_SS t S) S)
    (hc : ContinuousOn (Function.uncurry u) (Icc 0 (T : ℝ) ×ˢ univ))
    (hct : ContinuousOn (Function.uncurry u_t) (Ioo 0 (T : ℝ) ×ˢ univ))
    (hcS : ContinuousOn (Function.uncurry u_S) (Ioo 0 (T : ℝ) ×ˢ univ))
    (hcSS : ContinuousOn (Function.uncurry u_SS) (Ioo 0 (T : ℝ) ×ˢ univ))
    (hpde : ∀ t : ℝ≥0, 0 < t → t < T → ∀ S,
      u_t t S + r * S * u_S t S + 1 / 2 * a t S ^ 2 * u_SS t S = r * u t S)
    (hA : ∀ t ∈ Icc 0 (T : ℝ), ∀ S, |u t S| ≤ A * (|S| + 1) ^ m) (hT : ∀ S, u T S = g S)
    {t : ℝ} (h : t ∈ Icc 0 (T : ℝ)) (S : ℝ) : u t S = localVolPrice ha r T g t S := by
  obtain rfl : u T = g := funext hT
  exact eq_feynmanKacValue_of_hasDerivAt (b := fun _ s ↦ r * s) (σ := fun t s _ ↦ a t s)
    (ha.isTwiceDifferentiableCoeff r).isLipschitzCoeff ht hS hSS hc hct hcS hcSS
    (fun t h0 h S ↦ by simpa using hpde t h0 h S) hA h S

variable {hB : IsBrownianFamily B ℱ μ} {X : (Unit → ℝ) → Ω → C(ℝ≥0, Unit → ℝ)}
  {Y : (Unit → ℝ) → Ω → C(ℝ≥0, (Unit → ℝ) →L[ℝ] (Unit → ℝ))}

/-- **The discounted mean is the market price.** Let `M` be a market with the bank account `e^{rt}`
whose asset at `T` is `Z T`, where `Z` solves the equation of the asset under `μ` from `S`. Then the
price of the claim `g (S_T)` under `μ` is `V (0, S)`. It is a price in the financial sense if `μ` is
a pricing measure of `M`, which is not assumed and not proved. -/
theorem price_eq_localVolPrice (ha : IsSmoothLocalVol a) (r : ℝ) (T : ℝ≥0) (hg : Continuous g)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {M : Market Unit Ω} (hN : M.IsMoneyMarket r)
    {Z : Ω → C(ℝ≥0, Unit → ℝ)} (hZ : SolvesSDE hB (assetDrift r) (assetDiffusion a) Z) {S : ℝ}
    (hZ0 : ∀ᵐ ω ∂μ, Z ω 0 = fun _ ↦ S) (hS : M.asset () T =ᵐ[μ] fun ω ↦ Z ω T ()) :
    M.price μ (⟨T, fun s ↦ g (s ()), hg.measurable.comp (measurable_pi_apply ())⟩ :
      TerminalClaim Unit) = localVolPrice ha r T g 0 S := by
  have h2 := SolvesSDE.integral_exp_mul_eq_feynmanKacValue (T := T) (s := 0)
    (ha.isTwiceDifferentiableCoeff r).isLipschitzCoeff hBc (Y := Z) (by simpa using hZ) hZ0
    (g := fun x ↦ g (x ())) (hg.comp (continuous_apply ())) r
  rw [Market.price_terminalClaim]
  refine (integral_congr_ae (g := fun ω ↦ Real.exp (-(r * T)) * g (Z ω T ())) ?_).trans ?_
  · filter_upwards [hS] with ω h
    change M.deflator T ω * g (M.asset () T ω) = Real.exp (-(r * T)) * g (Z ω T ())
    rw [Market.deflator_of_numeraire_exp hN, h, neg_mul]
  · rw [integral_const_mul]
    rw [integral_const_mul] at h2
    simpa [localVolPrice] using h2

/-- **The delta of the price at the time zero, along the path.** Let `X S` be the asset price that
starts at `S`, on any space with a Brownian motion, and let `Y S` be its derivative in the start,
the solution of the linearised equation (`exists_hasDerivAt_discounted_mean` gives such fields).
Then the delta `∂V/∂S` at the time zero is `E[e^{-r T} g'(X_T) Y_T]`. -/
theorem hasDerivAt_localVolPrice (ha : IsSmoothLocalVol a) (r : ℝ) (T : ℝ≥0)
    (hg : Differentiable ℝ g) (hgA : ∀ s, |deriv g s| ≤ A) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hX : IsSDEFlow hB (assetDrift r) (assetDiffusion a) X)
    (hY : IsTangentFlow hB (assetDrift r) (assetDiffusion a) X Y) (S : ℝ) :
    HasDerivAt (localVolPrice ha r T g 0) (∫ ω, Real.exp (-(r * T))
      * (deriv g (X (fun _ ↦ S) ω T ()) * Y (fun _ ↦ S) ω T 1 ()) ∂μ) S := by
  have hc := ha.isTwiceDifferentiableCoeff r
  have hX0 (x : Unit → ℝ) : ∀ᵐ ω ∂μ, X x ω 0 = x := ae_of_all _ (hX.start x)
  have h1 : localVolPrice ha r T g 0
      = fun S ↦ Real.exp (-(r * T)) * ∫ ω, g (X (fun _ ↦ S) ω T ()) ∂μ := funext fun S ↦ by
    have h2 := SolvesSDE.integral_exp_mul_eq_feynmanKacValue (T := T) (s := 0)
      hc.isLipschitzCoeff hBc (Y := X fun _ ↦ S) (by simpa using hX.solves _) (hX0 _)
      (g := fun x ↦ g (x ())) (hg.continuous.comp (continuous_apply ())) r
    rw [integral_const_mul] at h2
    simpa [localVolPrice] using h2.symm
  rw [h1, integral_const_mul]
  exact (hY.hasDerivAt_integral_comp hX.solves hX0 hc.toIsDifferentiableCoeff hBc
    (lipschitzWith_of_nnNorm_deriv_le hg fun s ↦ NNReal.le_toNNReal_of_coe_le (hgA s)) T S
    (ae_of_all _ fun _ ↦ hg _)).const_mul _

/-- The pricing equation for `a (t, S) = 2 + sin S` and the payoff `sin S`. -/
theorem exists_pricing_equation_sin (r : ℝ) (T : ℝ≥0) :
    let V := localVolPrice isSmoothLocalVol_two_add_sin r T Real.sin
    ∃ V_t V_S V_SS : ℝ → ℝ → ℝ,
      (∀ t : ℝ≥0, 0 < t → t < T → ∀ S,
        HasDerivAt (fun t ↦ V t S) (V_t t S) t ∧ HasDerivAt (V t) (V_S t S) S ∧
        HasDerivAt (V_S t) (V_SS t S) S ∧
        V_t t S + r * S * V_S t S + 1 / 2 * (2 + Real.sin S) ^ 2 * V_SS t S = r * V t S) ∧
      ∀ S, V T S = Real.sin S :=
  exists_pricing_equation (A := 1) isSmoothLocalVol_two_add_sin r T Real.contDiff_sin
    (fun s ↦ by simpa using Real.abs_cos_le_one s) fun s ↦ by simpa using Real.abs_sin_le_one s

end MathFinLib.Examples.PathwiseDelta
