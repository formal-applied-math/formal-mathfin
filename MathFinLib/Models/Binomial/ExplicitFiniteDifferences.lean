/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.Binomial.TrinomialMomentMatching
public import MathFinLib.Models.BlackScholes.PriceGreeks
public import Mathlib.Analysis.Calculus.LHopital

/-!
# The explicit finite-difference scheme is a trinomial tree

On a grid of log-prices with spacing `dx`, the explicit scheme for the Black–Scholes equation
replaces the derivatives by central differences of the known values and goes back in time by one
step `Δt`. Collecting the three neighbouring values gives a trinomial tree step: the weights are the
moment-matched weights of `TrinomialMomentMatching.lean` with mean offset `ν Δt` and variance
`σ² Δt - (ν Δt)²`. The weights are probabilities exactly when `|ν| dx ≤ σ²` and `σ² Δt ≤ dx²`, and
exactly then the step keeps the order of grid functions.

The variance is smaller than `σ² Δt`, the variance of the log-return, by the square of the mean:
the scheme matches `σ² Δt` to the second moment of the step, not to its variance.

## Main definitions

* `fdExplicitStep`: one time step of the scheme, as an operator on grid functions `ℤ → ℝ`.

## Main results

* `fdExplicitStep_eq_trinomialProb`, `fdExplicitStep_eq_integral_trinomialLaw`: the step is the
  discounted trinomial combination of the three neighbouring values, and their discounted mean
  under `trinomialLaw` where the weights are non-negative.
* `trinomialWeights_fdExplicitStep_nonneg_iff`, `monotone_fdExplicitStep_iff`: the two step
  conditions are necessary and sufficient for non-negative weights and for monotonicity.
* `abs_fdExplicitStep_le`: under these conditions the step is stable in the maximum norm.
* `tendsto_fdExplicitStep_sub_div`: the step is consistent with the operator
  `(σ²/2) ∂² + ν ∂ - r` at every point where the function is twice differentiable.
* `tendsto_fdExplicitStep_bsCallPrice`: started from Black–Scholes call prices, one step makes an
  error of `o(Δt)`.

## Scope

One time step on a grid without boundary. The limits are pointwise and carry no rate, so the
convergence of the scheme over a fixed maturity is not proved. The implicit and Crank–Nicolson
schemes are not treated. The weights of the scheme need not price the stock: the step law is a
pricing measure only under the further equation in `isPricingMeasure_trinomialLaw`.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*, lecture slides][HullOFOD11eSlides],
  ch. 21, slides 33 to 40: the grid, the equivalence of the explicit method with a trinomial tree,
  and the logarithm of the price as the better variable. The slides print the central differences
  and the three-point form of the explicit step on a grid in the stock price, but not its
  coefficients; the weights on the log-price grid are derived here.

## Tags

finite difference, explicit scheme, trinomial tree, stability, monotone scheme, consistency,
MSC 65M06, MSC 91G60, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open Filter MeasureTheory
open scoped Topology

/-- One backward time step `Δt` of the explicit finite-difference scheme on the grid of
log-prices with spacing `dx`, for the operator `(σ²/2) ∂² + ν ∂` and the discount factor `D`:
`D (g + Δt ((σ²/2) δ²g + ν δg))`, with `δ²g` the second central difference of the grid values
`g` and `δg` the first one. At `dx = 0` the value is junk: both difference quotients are
`0`. -/
noncomputable def fdExplicitStep (σ ν D Δt dx : ℝ) (g : ℤ → ℝ) (m : ℤ) : ℝ :=
  D * (g m + Δt * (σ ^ 2 / 2 * ((g (m + 1) - 2 * g m + g (m - 1)) / dx ^ 2)
    + ν * ((g (m + 1) - g (m - 1)) / (2 * dx))))

/-- **The weights of the explicit step are trinomial weights**: those with mean offset `ν Δt`
and variance `σ² Δt - (ν Δt)²`. -/
theorem fdExplicitStep_eq_trinomialProb {σ ν D Δt dx : ℝ} (hdx : dx ≠ 0) (g : ℤ → ℝ) (m : ℤ) :
    fdExplicitStep σ ν D Δt dx g m =
      D * (trinomialProbDown (σ ^ 2 * Δt - (ν * Δt) ^ 2) (ν * Δt) dx * g (m - 1)
        + trinomialProbMid (σ ^ 2 * Δt - (ν * Δt) ^ 2) (ν * Δt) dx * g m
        + trinomialProbUp (σ ^ 2 * Δt - (ν * Δt) ^ 2) (ν * Δt) dx * g (m + 1)) := by
  unfold fdExplicitStep trinomialProbDown trinomialProbMid trinomialProbUp
  field_simp
  ring

/-- **The explicit step is a trinomial tree step.** Where the weights are non-negative, the new
value at a node is the discounted mean of the old values at the node and its two neighbours
under `trinomialLaw`. -/
theorem fdExplicitStep_eq_integral_trinomialLaw {σ ν D Δt dx : ℝ} (hdx : dx ≠ 0)
    (h : ∀ k, 0 ≤ trinomialWeights (σ ^ 2 * Δt - (ν * Δt) ^ 2) (ν * Δt) dx k)
    (g : ℤ → ℝ) (m : ℤ) :
    fdExplicitStep σ ν D Δt dx g m =
      D * ∫ k, g (m + (![-1, 0, 1] : Fin 3 → ℤ) k)
        ∂trinomialLaw (σ ^ 2 * Δt - (ν * Δt) ^ 2) (ν * Δt) dx := by
  rw [fdExplicitStep_eq_trinomialProb hdx, trinomialLaw,
    Measure.integral_ofWeights _ (fun k _ ↦ h k)]
  simp [Fin.sum_univ_three, trinomialWeights, sub_eq_add_neg]

/-- **When the weights are probabilities.** The three weights of the explicit step are
non-negative exactly when `|ν| dx ≤ σ²` and `σ² Δt ≤ dx²`. The first limits the space step when
there is a drift, and the second limits the time step. -/
theorem trinomialWeights_fdExplicitStep_nonneg_iff {σ ν Δt dx : ℝ} (hΔt : 0 < Δt)
    (hdx : 0 < dx) :
    (∀ k, 0 ≤ trinomialWeights (σ ^ 2 * Δt - (ν * Δt) ^ 2) (ν * Δt) dx k) ↔
      |ν| * dx ≤ σ ^ 2 ∧ σ ^ 2 * Δt ≤ dx ^ 2 := by
  have houter : |ν * Δt| * (dx - |ν * Δt|) ≤ σ ^ 2 * Δt - (ν * Δt) ^ 2 ↔ |ν| * dx ≤ σ ^ 2 := by
    rw [abs_mul, abs_of_pos hΔt, ← mul_le_mul_iff_left₀ hΔt (b := |ν| * dx)]
    have : |ν| ^ 2 = ν ^ 2 := sq_abs ν
    exact ⟨fun h ↦ by linear_combination h + Δt ^ 2 * this,
      fun h ↦ by linear_combination h - Δt ^ 2 * this⟩
  have hmid := trinomialProbMid_nonneg_iff (v2 := σ ^ 2 * Δt - (ν * Δt) ^ 2) (e := ν * Δt) hdx.ne'
  rw [sub_add_cancel] at hmid
  rw [← houter, ← hmid, ← trinomialProbDownUp_nonneg_iff hdx]
  simp [Fin.forall_fin_succ, trinomialWeights]
  tauto

/-- **The explicit step keeps the order of grid functions exactly when its weights are
probabilities.** For a positive discount factor the step is monotone if and only if
`|ν| dx ≤ σ²` and `σ² Δt ≤ dx²`. -/
theorem monotone_fdExplicitStep_iff {σ ν D Δt dx : ℝ} (hD : 0 < D) (hΔt : 0 < Δt)
    (hdx : 0 < dx) :
    Monotone (fdExplicitStep σ ν D Δt dx) ↔ |ν| * dx ≤ σ ^ 2 ∧ σ ^ 2 * Δt ≤ dx ^ 2 := by
  rw [← trinomialWeights_fdExplicitStep_nonneg_iff hΔt hdx]
  constructor
  · intro hmono k
    have key (j : ℤ) : 0 ≤ fdExplicitStep σ ν D Δt dx (Pi.single j 1) 0 := by
      have := hmono (Pi.single_nonneg.2 zero_le_one : (0 : ℤ → ℝ) ≤ Pi.single j 1) 0
      simpa [fdExplicitStep] using this
    simp only [fdExplicitStep_eq_trinomialProb hdx.ne'] at key
    fin_cases k
    · simpa [trinomialWeights, hD] using key (-1)
    · simpa [trinomialWeights, hD] using key 0
    · simpa [trinomialWeights, hD] using key 1
  · intro h g₁ g₂ hg m
    rw [fdExplicitStep_eq_trinomialProb hdx.ne', fdExplicitStep_eq_trinomialProb hdx.ne']
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [trinomialWeights, Matrix.cons_val] at h0 h1 h2
    gcongr <;> exact hg _

/-- **Stability in the maximum norm.** Under the two step conditions, one explicit step takes
grid values bounded by `s` to values bounded by `D s`. -/
theorem abs_fdExplicitStep_le {σ ν D Δt dx s : ℝ} (hD : 0 < D) (hΔt : 0 < Δt) (hdx : 0 < dx)
    (hν : |ν| * dx ≤ σ ^ 2) (hσ : σ ^ 2 * Δt ≤ dx ^ 2) {g : ℤ → ℝ} (hg : ∀ k, |g k| ≤ s)
    (m : ℤ) : |fdExplicitStep σ ν D Δt dx g m| ≤ D * s := by
  have hmono := (monotone_fdExplicitStep_iff hD hΔt hdx).2 ⟨hν, hσ⟩
  have hconst (c : ℝ) : fdExplicitStep σ ν D Δt dx (fun _ ↦ c) m = D * c := by
    simp only [fdExplicitStep]
    ring
  rw [abs_le, ← mul_neg, ← hconst, ← hconst]
  exact ⟨hmono (fun k ↦ (abs_le.1 (hg k)).1) m, hmono (fun k ↦ (abs_le.1 (hg k)).2) m⟩

/-- **Consistency.** Let `u` be differentiable near `x` with derivative `u'`, and let `u'` have
derivative `u''` at `x`. Let the discount factor of a step `Δt` be `D Δt`, with `D 0 = 1` and
`D' 0 = -r` (as for `e^{-r Δt}`, `1 / (1 + r Δt)` and `1 - r Δt`). As `Δt` and `dx` tend to zero, in
any relation to each other, the rate of change of `u` at `x` in one explicit step tends to
`(σ²/2) u'' + ν u' - r u`. -/
theorem tendsto_fdExplicitStep_sub_div {σ ν r x u'' : ℝ} {u u' D : ℝ → ℝ}
    (hu : ∀ᶠ y in 𝓝 x, HasDerivAt u (u' y) y) (hu' : HasDerivAt u' u'' x)
    (hD0 : D 0 = 1) (hD : HasDerivAt D (-r) 0) :
    Tendsto (fun p : ℝ × ℝ ↦
        (fdExplicitStep σ ν (D p.1) p.1 p.2 (fun k ↦ u (x + k * p.2)) 0 - u x) / p.1)
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 (σ ^ 2 / 2 * u'' + ν * u' x - r * u x)) := by
  have hplus {w : ℝ → ℝ} {w' h : ℝ} (hw : HasDerivAt w w' (x + h)) :
      HasDerivAt (fun h ↦ w (x + h)) w' h := hw.comp_const_add x h
  have hminus {w : ℝ → ℝ} {w' h : ℝ} (hw : HasDerivAt w w' (x - h)) :
      HasDerivAt (fun h ↦ w (x - h)) (-w') h := hw.comp_const_sub x h
  have central {w : ℝ → ℝ} {w' : ℝ} (hw : HasDerivAt w w' x) :
      Tendsto (fun h ↦ (w (x + h) - w (x - h)) / (2 * h)) (𝓝[≠] 0) (𝓝 w') := by
    have h := ((hplus (h := 0) (by simpa using hw)).sub
      (hminus (h := 0) (by simpa using hw))).tendsto_slope
    refine ((h.div_const 2).congr' ?_).trans_eq (by ring_nf)
    filter_upwards with h
    simp [slope_def_field, div_div, mul_comm]
  have second : Tendsto (fun h ↦ (u (x + h) - 2 * u x + u (x - h)) / h ^ 2) (𝓝[≠] 0)
      (𝓝 u'') := by
    have hp : Tendsto (fun h ↦ x + h) (𝓝 0) (𝓝 x) := by
      simpa using (continuous_const_add x).tendsto 0
    have hm : Tendsto (fun h ↦ x - h) (𝓝 0) (𝓝 x) := by
      simpa using (continuous_sub_left x).tendsto 0
    refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun h ↦ u' (x + h) - u' (x - h))
      (g' := fun h ↦ 2 * h) ?_ ?_ ?_ ?_ ?_ (central hu')
    · refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [hp.eventually hu, hm.eventually hu] with h h₁ h₂
      exact ((hplus h₁).sub_const _).add (hminus h₂)
    · filter_upwards with h
      simpa using hasDerivAt_pow 2 h
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact mul_ne_zero two_ne_zero hh
    · have hc := hu.self_of_nhds.continuousAt.tendsto
      refine (((hc.comp hp).sub_const (2 * u x)).add (hc.comp hm)).mono_left
        nhdsWithin_le_nhds |>.trans_eq ?_
      ring_nf
    · exact ((continuous_pow 2).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hrate : Tendsto (fun t ↦ (D t - 1) / t) (𝓝[≠] 0) (𝓝 (-r)) := by
    simpa [slope_fun_def_field, hD0] using hD.tendsto_slope
  have hone : Tendsto D (𝓝[≠] 0) (𝓝 1) :=
    hD0 ▸ hD.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := ((hrate.comp tendsto_fst).mul_const (u x)).add ((hone.comp tendsto_fst).mul
    (((second.comp tendsto_snd).const_mul (σ ^ 2 / 2)).add
      (((central hu.self_of_nhds).comp tendsto_snd).const_mul ν)))
  refine (hlim.congr' ?_).trans_eq (by ring_nf)
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with p hp
  have hp : p.1 ≠ 0 := hp
  simp only [fdExplicitStep, Function.comp_apply, Int.cast_neg, Int.cast_zero,
    Int.cast_one, zero_add, zero_sub, zero_mul, one_mul, neg_mul, add_zero, ← sub_eq_add_neg]
  field_simp
  ring

/-- **The error of one step on the Black–Scholes call.** Start the explicit step with
`ν = r - σ²/2` from the call prices with maturity `τ > 0` on the log-price grid through `log S`.
Its value at `S` differs from the call price with maturity `τ + Δt` by `o(Δt)` as `Δt` and `dx`
tend to zero, because the price solves the Black–Scholes equation (`bs_pde_holds`). -/
theorem tendsto_fdExplicitStep_bsCallPrice {K r σ S τ : ℝ} {D : ℝ → ℝ} (hK : 0 < K)
    (hσ : 0 < σ) (hS : 0 < S) (hτ : 0 < τ) (hD0 : D 0 = 1) (hD : HasDerivAt D (-r) 0) :
    Tendsto (fun p : ℝ × ℝ ↦
        (fdExplicitStep σ (r - σ ^ 2 / 2) (D p.1) p.1 p.2
            (fun k ↦ bsCallPrice K r σ (S * Real.exp (k * p.2)) τ) 0
          - bsCallPrice K r σ S (τ + p.1)) / p.1)
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 0) := by
  have hexp (y : ℝ) : HasDerivAt (fun y ↦ S * Real.exp y) (S * Real.exp y) y :=
    (Real.hasDerivAt_exp y).const_mul S
  have hpos (y : ℝ) : 0 < S * Real.exp y := by positivity
  have hu (y : ℝ) := (hasDerivAt_bsCallPrice_S (r := r) hK hσ (hpos y) hτ).comp y (hexp y)
  have hu' := ((hasDerivAt_Phi_bsd1_S (r := r) hK hσ (hpos 0) hτ).comp 0 (hexp 0)).mul (hexp 0)
  have hstep := tendsto_fdExplicitStep_sub_div (σ := σ) (ν := r - σ ^ 2 / 2)
    (.of_forall hu) hu' hD0 hD
  have htime := (HasDerivAt.comp_const_add τ 0
    (by simpa using hasDerivAt_bsCallPrice_tau (r := r) hK hσ hS hτ)).tendsto_slope
  have hpde := bs_pde_holds (K := K) (T := τ) (r := r) hσ (t := 0) hS hτ
  rw [sub_zero, ← bsCallPrice_eq_formula hS hK hσ hτ] at hpde
  refine ((hstep.sub (htime.comp tendsto_fst)).congr fun p ↦ ?_).trans_eq ?_
  · simp only [slope_def_field, Function.comp_apply, zero_add, add_zero, sub_zero, Real.exp_zero,
      mul_one]
    ring
  · congr 1
    simp only [Function.comp_apply, Real.exp_zero, mul_one]
    linear_combination hpde

end MathFinLib
