/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.Binomial.TrinomialMomentMatching
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# The explicit finite-difference scheme is the trinomial step

One step of the explicit finite-difference scheme for the Black–Scholes equation on a
log-price grid is a trinomial backward induction. The scheme updates a grid function `g`
on the log-price nodes `m ∈ ℤ` (node `m` carries the price `c e^{m·dx}`) by central
differences of the log-space operator `(σ²/2)∂² + ν∂` with an exact discount `D`:

    g ↦ D · (w₁ g(·−1) + w₂ g(·) + w₃ g(·+1)),
    w₁ = (v2 − e·dx)/(2 dx²),  w₂ = 1 − v2/dx²,  w₃ = (v2 + e·dx)/(2 dx²),

where `v2 = σ²Δt` is the matched second moment and `e = (r − σ²/2)Δt` the matched mean
offset of one Black–Scholes step. The discount is exact rather than the first-order
`1 − rΔt` in which the same stencil appears as the coefficients of the textbook explicit
scheme; with the exact discount one step of the scheme is literally a trinomial tree step
(Hull ch. 21:
the explicit finite difference method is equivalent to the trinomial tree approach; the
moment-matched weight form is the one transcribed from QuantLib's
`ql/methods/lattices/trinomialtree.cpp`, instantiated here at the reduced variance
`v2 - e^2`: the source's tree carries the full process variance `v2`, so the weights differ
by the `e^2/(2 dx^2)` terms, as the scope paragraph below discloses).

## Main definitions

* `fdWeightDown`, `fdWeightMid`, `fdWeightUp`: the stencil weights `w₁, w₂, w₃`.
* `fdExplicitStep`: the one-step operator on grid functions `ℤ → ℝ`.

## Main results

* `fdWeight_sum`, `fdWeight_mean`, `fdWeight_secondMoment`: the weights match the mass,
  mean offset and second moment `v2` of one step exactly.
* `fdWeight_eq_trinomialProb`: the weights are the moment-matched trinomial weights of the
  reduced variance `v2 − e²` (`trinomialProb_unique`); the step's law has variance
  `σ²Δt − e²`, the central-difference defect `e²`, disclosed in the scope.
* `fdExplicitStep_eq_trinomial_integral`: one step of the scheme is the discounted
  expectation under the trinomial law of that variance — the equivalence.
* `fdExplicitStep_mono`, `abs_fdExplicitStep_le`, `abs_fdExplicitStep_le_of_window`:
  where the weights are non-negative the step is monotone and `D`-contractive in the
  sup norm.
* `fdWeight_classical`: at the classical spacing `dx = √3·√v2`, `e = 0` the weights are
  the textbook `(1/6, 2/3, 1/6)`.
* `isPricingMeasure_fdExplicitLaw`: with the weights positive, the step law prices the
  one-date trinomial market of `trinomialNodes` exactly when its exponential moment equals
  the money-market growth (the converse for `τ > 0`, through
  `trinomial_exp_moment_of_isPricingMeasure`).
* `fdWeight_expMoment`: the step's growth factor of the exponential test function
  `e^{a·x}` is exactly `1 + v2(cosh(a dx) − 1)/dx² + e·sinh(a dx)/dx`, and the discounted
  growth rate `(e^{−rΔt}·(1 + v2(cosh(a dx) − 1)/dx² + e·sinh(a dx)/dx) − 1)/Δt` tends, as
  `(Δt, dx) → (0, 0)`, to the Black–Scholes generator of the exponential,
  `σ²a²/2 + νa − r` (`tendsto_fdWeight_expMoment`) — the one-step consistency of the scheme
  with the log-space Black–Scholes operator, whose continuum form `bs_pde_holds` verifies on the
  closed-form call.

## Scope

One explicit step on an unbounded lattice: no grid object, no boundary conditions, no
n-step composition, and no convergence of the computed prices. The implicit and
Crank–Nicolson schemes are not here. The step law's variance is `v2 − e²`, not `v2`: the
central-difference stencil matches the log-return's mean exactly and takes the log-return's
variance `σ²Δt` as its second moment, which leaves its variance at `σ²Δt − e²` (the
moment-matched trinomial weights of variance `σ²Δt` differ by the `e²/(2 dx²)` terms; both
are consistent one-step laws and the scheme uses the stencil's own).

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 21 (the difference
  equations (21.24)/(21.26); the equivalence with the trinomial tree).
* [The QuantLib contributors, *QuantLib*][QuantLib], `ql/methods/lattices/trinomialtree.cpp`
  (the lattice step weights), `ql/methods/finitedifferences/operators/fdmblackscholesop.cpp`
  (the log-grid Black–Scholes operator: drift `r − q − σ²/2`, diffusion `σ²/2`, potential
  `−r`).

## Tags

finite difference, explicit scheme, trinomial tree, stability, consistency, log-price grid,
MSC 91G20, MSC 91G60, JEL G13
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory

open scoped NNReal Topology

/-- Weight of the down neighbour `m − 1` in the explicit stencil: `(v2 − e dx)/(2 dx²)`,
the central-difference coefficient `Δt(σ²/(2 dx²) − ν/(2 dx))` in the matched variables
`v2 = σ²Δt`, `e = νΔt`. -/
noncomputable def fdWeightDown (v2 e dx : ℝ) : ℝ := (v2 - e * dx) / (2 * dx ^ 2)

/-- Weight of the central node `m` in the explicit stencil: `1 − v2/dx²`, the central
difference of `(σ²/2)∂²` at `v2 = σ²Δt` (independent of the mean offset `e`). -/
noncomputable def fdWeightMid (v2 dx : ℝ) : ℝ := 1 - v2 / dx ^ 2

/-- Weight of the up neighbour `m + 1` in the explicit stencil: `(v2 + e dx)/(2 dx²)`,
the central-difference coefficient `Δt(σ²/(2 dx²) + ν/(2 dx))`. -/
noncomputable def fdWeightUp (v2 e dx : ℝ) : ℝ := (v2 + e * dx) / (2 * dx ^ 2)

/-- One step of the explicit finite-difference scheme: central differences of the
log-space operator, discounted at the exact factor `D` (one Black–Scholes step takes
`D = e^{−rΔt}`). -/
noncomputable def fdExplicitStep (v2 e D dx : ℝ) (g : ℤ → ℝ) (m : ℤ) : ℝ :=
  D * (fdWeightDown v2 e dx * g (m - 1) + fdWeightMid v2 dx * g m
    + fdWeightUp v2 e dx * g (m + 1))

/-- Mass equation: the stencil weights sum to one. -/
theorem fdWeight_sum {v2 e dx : ℝ} (hdx : dx ≠ 0) :
    fdWeightDown v2 e dx + fdWeightMid v2 dx + fdWeightUp v2 e dx = 1 := by
  have hdx2 : dx ^ 2 ≠ 0 := pow_ne_zero 2 hdx
  unfold fdWeightDown fdWeightMid fdWeightUp
  field_simp
  ring

/-- Mean equation: the spacing times the up-down weight difference is the mean offset
`e`, matching the mean of one step (`trinomialProb_mean` reads the same equation). -/
theorem fdWeight_mean {v2 e dx : ℝ} (hdx : dx ≠ 0) :
    dx * (fdWeightUp v2 e dx - fdWeightDown v2 e dx) = e := by
  have hdx2 : dx ^ 2 ≠ 0 := pow_ne_zero 2 hdx
  unfold fdWeightDown fdWeightUp
  field_simp
  ring

/-- Second-moment equation: the spacing squared times the sum of the outer weights is
`v2`, the second moment of one step. -/
theorem fdWeight_secondMoment {v2 e dx : ℝ} (hdx : dx ≠ 0) :
    dx ^ 2 * (fdWeightUp v2 e dx + fdWeightDown v2 e dx) = v2 := by
  have hdx2 : dx ^ 2 ≠ 0 := pow_ne_zero 2 hdx
  unfold fdWeightDown fdWeightUp
  field_simp
  ring

/-- The explicit stencil weights are the moment-matched trinomial weights of the reduced
variance `v2 − e²`: they satisfy the mass, mean and second-moment equations of the
trinomial system with second moment `v2 = (v2 − e²) + e²`, so `trinomialProb_unique`
identifies them. -/
theorem fdWeight_eq_trinomialProb {v2 e dx : ℝ} (hdx : dx ≠ 0) :
    fdWeightDown v2 e dx = trinomialProbDown (v2 - e ^ 2) e dx ∧
      fdWeightMid v2 dx = trinomialProbMid (v2 - e ^ 2) e dx ∧
      fdWeightUp v2 e dx = trinomialProbUp (v2 - e ^ 2) e dx := by
  have hsec : dx ^ 2 * (fdWeightUp v2 e dx + fdWeightDown v2 e dx)
      = (v2 - e ^ 2) + e ^ 2 := by
    rw [fdWeight_secondMoment hdx]; ring
  exact trinomialProb_unique hdx (fdWeight_sum hdx) (fdWeight_mean hdx) hsec

/-! ### The equivalence: one scheme step is the discounted trinomial expectation -/

/-- **The equivalence**: one step of the explicit finite-difference scheme is the exact
discount factor times the expectation under the trinomial law of the reduced variance
`v2 − e²`, whose children are the neighbouring grid indices `m − 1, m, m + 1`. Where the
weights are non-negative this is the trinomial backward induction with the central
difference's own weights: the scheme-as-tree reading of Hull ch. 21 and QuantLib's
`trinomialtree.cpp`. -/
theorem fdExplicitStep_eq_trinomial_integral {v2 e D dx : ℝ} (hdx : dx ≠ 0)
    (h : ∀ k, 0 ≤ trinomialWeights (v2 - e ^ 2) e dx k) (g : ℤ → ℝ) (m : ℤ) :
    fdExplicitStep v2 e D dx g m
      = D * ∫ k : Fin 3, g (m + (![-1, 0, 1] : Fin 3 → ℤ) k) ∂ trinomialLaw (v2 - e ^ 2) e dx := by
  obtain ⟨h1, h2, h3⟩ := fdWeight_eq_trinomialProb (v2 := v2) (e := e) (dx := dx) hdx
  unfold fdExplicitStep trinomialLaw
  rw [Measure.integral_ofWeights Finset.univ (fun i _ ↦ h i)]
  simp only [trinomialWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h1, h2, h3, add_zero,
    ← sub_eq_add_neg]

/-! ### Stability: monotonicity and the sup-norm contraction -/

/-- **Monotonicity**: where the weights are non-negative, the step preserves the pointwise
order of grid functions. -/
theorem fdExplicitStep_mono {v2 e D dx : ℝ} (hd : 0 ≤ fdWeightDown v2 e dx)
    (hm : 0 ≤ fdWeightMid v2 dx) (hu : 0 ≤ fdWeightUp v2 e dx) (hD : 0 ≤ D)
    {g₁ g₂ : ℤ → ℝ} (hle : ∀ k, g₁ k ≤ g₂ k) (m : ℤ) :
    fdExplicitStep v2 e D dx g₁ m ≤ fdExplicitStep v2 e D dx g₂ m := by
  unfold fdExplicitStep
  refine mul_le_mul_of_nonneg_left ?_ hD
  refine add_le_add (add_le_add ?_ ?_) ?_ <;>
    exact mul_le_mul_of_nonneg_left (hle _) (by assumption)

/-- **Sup-norm contraction**: with non-negative weights, the step maps any bound `s` on
`|g|` to the discounted bound `D · s`. -/
theorem abs_fdExplicitStep_le {v2 e D dx : ℝ} (hdx : dx ≠ 0)
    (hd : 0 ≤ fdWeightDown v2 e dx) (hm : 0 ≤ fdWeightMid v2 dx)
    (hu : 0 ≤ fdWeightUp v2 e dx) (hD : 0 ≤ D)
    (g : ℤ → ℝ) (s : ℝ) (hs : ∀ k, |g k| ≤ s) (m : ℤ) :
    |fdExplicitStep v2 e D dx g m| ≤ D * s := by
  unfold fdExplicitStep
  rw [abs_mul, abs_of_nonneg hD]
  refine mul_le_mul_of_nonneg_left ?_ hD
  calc |fdWeightDown v2 e dx * g (m - 1) + fdWeightMid v2 dx * g m
      + fdWeightUp v2 e dx * g (m + 1)|
      ≤ |fdWeightDown v2 e dx * g (m - 1)| + |fdWeightMid v2 dx * g m|
        + |fdWeightUp v2 e dx * g (m + 1)| := by
        have hxy : |fdWeightDown v2 e dx * g (m - 1) + fdWeightMid v2 dx * g m|
            ≤ |fdWeightDown v2 e dx * g (m - 1)| + |fdWeightMid v2 dx * g m| :=
          abs_add_le _ _
        calc |fdWeightDown v2 e dx * g (m - 1) + fdWeightMid v2 dx * g m
            + fdWeightUp v2 e dx * g (m + 1)|
              ≤ |fdWeightDown v2 e dx * g (m - 1) + fdWeightMid v2 dx * g m|
                + |fdWeightUp v2 e dx * g (m + 1)| := abs_add_le _ _
            _ ≤ |fdWeightDown v2 e dx * g (m - 1)| + |fdWeightMid v2 dx * g m|
                + |fdWeightUp v2 e dx * g (m + 1)| :=
              add_le_add hxy (le_refl _)
    _ = fdWeightDown v2 e dx * |g (m - 1)| + fdWeightMid v2 dx * |g m|
        + fdWeightUp v2 e dx * |g (m + 1)| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hd, abs_of_nonneg hm, abs_of_nonneg hu]
    _ ≤ fdWeightDown v2 e dx * s + fdWeightMid v2 dx * s
        + fdWeightUp v2 e dx * s := by
        gcongr <;> exact hs _
    _ = s := by
        linear_combination s * fdWeight_sum (v2 := v2) (e := e) (dx := dx) hdx

/-- **The stability window**: on the trinomial non-negativity conditions of the reduced
variance — `|e| (dx − |e|) ≤ v2 − e²` and `v2 ≤ dx²` — all three weights are non-negative,
so the step is `D`-contractive in the sup norm there. -/
theorem abs_fdExplicitStep_le_of_window {v2 e D dx : ℝ} (hdx : 0 < dx)
    (h1 : |e| * (dx - |e|) ≤ v2 - e ^ 2) (h2 : v2 ≤ dx ^ 2) (hD : 0 ≤ D)
    (g : ℤ → ℝ) (s : ℝ) (hs : ∀ k, |g k| ≤ s) (m : ℤ) :
    |fdExplicitStep v2 e D dx g m| ≤ D * s := by
  obtain ⟨h1', h2', h3'⟩ := fdWeight_eq_trinomialProb (v2 := v2) (e := e) (dx := dx) hdx.ne'
  have hd : 0 ≤ fdWeightDown v2 e dx ∧ 0 ≤ fdWeightUp v2 e dx := by
    rw [h1', h3']
    exact (trinomialProbDownUp_nonneg_iff (v2 := v2 - e ^ 2) hdx).2 h1
  have hm : 0 ≤ fdWeightMid v2 dx := by
    rw [h2']
    exact (trinomialProbMid_nonneg_iff (v2 := v2 - e ^ 2) hdx.ne').2 (by linarith)
  exact abs_fdExplicitStep_le hdx.ne' hd.1 hm hd.2 hD g s hs m

/-! ### The classical spacing, the pricing socket, and the exponential family -/

/-- **Classical spacing**: at `dx = √3·√v2` and `e = 0` the explicit stencil weights are
the textbook `(1/6, 2/3, 1/6)` — the scheme is the classical Hull–White/Clewlow trinomial
step (`trinomialProb_classical` reads the same triple at the same spacing). -/
theorem fdWeight_classical {v : ℝ} (hv : v ≠ 0) :
    fdWeightDown (v ^ 2) 0 (√3 * v) = 1 / 6 ∧
      fdWeightMid (v ^ 2) (√3 * v) = 2 / 3 ∧
      fdWeightUp (v ^ 2) 0 (√3 * v) = 1 / 6 := by
  obtain ⟨h1, h2, h3⟩ := fdWeight_eq_trinomialProb (v2 := v ^ 2) (e := 0) (dx := √3 * v)
    (by exact mul_ne_zero (by positivity) hv)
  rw [h1, h2, h3]
  simpa using trinomialProb_classical (v := v) (e := 0) hv

/-- **The pricing socket**: with the weights positive, the explicit scheme's step law
prices the one-date trinomial market of `trinomialNodes` exactly when the lattice
reproduces the money-market growth of the quote — for the stencil's own weights the
exponential-moment equation reads `c (1 + v2(cosh dx − 1)/dx² + e sinh dx/dx) = s₀ e^{rτ}`
(the reduced variance `v2 − e²` cancels against `e²`, leaving the matched second moment
`v2`; the converse for `τ > 0`, through `trinomial_exp_moment_of_isPricingMeasure`). -/
theorem isPricingMeasure_fdExplicitLaw {v2 e dx : ℝ} (hdx : dx ≠ 0)
    (h : ∀ k, 0 < trinomialWeights (v2 - e ^ 2) e dx k) (c s₀ r : ℝ) (τ : ℝ≥0)
    (hmean : c * (1 + v2 * (Real.cosh dx - 1) / dx ^ 2 + e * Real.sinh dx / dx)
      = s₀ * Real.exp (r * τ)) :
    (Market.oneDate (Measure.ofWeights Finset.univ (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹))
        (measurable_of_finite (trinomialNodes c dx)) s₀ r τ).IsPricingMeasure τ
      (trinomialLaw (v2 - e ^ 2) e dx) :=
  isPricingMeasure_trinomialLaw hdx h c s₀ r τ
    (by show c * (1 + ((v2 - e ^ 2) + e ^ 2) * (Real.cosh dx - 1) / dx ^ 2
            + e * Real.sinh dx / dx) = s₀ * Real.exp (r * τ)
        rw [show (v2 - e ^ 2) + e ^ 2 = v2 by ring]
        exact hmean)

/-! ### The exponential family: exact growth factor and the generator limit -/

/-- **The step's growth factor of the exponential test function** `e^{a·x}`: exact, no
remainder — the up/down weights fold into `cosh` and `sinh` of `a·dx`:
`1 + v2(cosh(a dx) − 1)/dx² + e·sinh(a dx)/dx`. This is the one-step residual of the
scheme on exponentials before discounting. -/
theorem fdWeight_expMoment {v2 e dx : ℝ} (hdx : dx ≠ 0) (a : ℝ) :
    fdWeightDown v2 e dx * Real.exp (-(a * dx)) + fdWeightMid v2 dx
      + fdWeightUp v2 e dx * Real.exp (a * dx)
      = 1 + v2 * (Real.cosh (a * dx) - 1) / dx ^ 2 + e * Real.sinh (a * dx) / dx := by
  have hdx2 : dx ^ 2 ≠ 0 := pow_ne_zero 2 hdx
  have hcosh : Real.cosh (a * dx) = (Real.exp (a * dx) + Real.exp (-(a * dx))) / 2 :=
    Real.cosh_eq (a * dx)
  have hsinh : Real.sinh (a * dx) = (Real.exp (a * dx) - Real.exp (-(a * dx))) / 2 :=
    Real.sinh_eq (a * dx)
  unfold fdWeightDown fdWeightMid fdWeightUp
  rw [hcosh, hsinh]
  field_simp
  ring

/-- One-step consistency of the explicit scheme with the log-space Black–Scholes
operator: discounted by the exact factor `e^{−rΔt}`, the step's exponential growth factor
`(e^{−rΔt}·(1 + σ²Δt·(cosh(a·dx) − 1)/dx² + νΔt·sinh(a·dx)/dx) − 1)/Δt` tends, as
`(Δt, dx) → (0, 0)` through positive time steps and non-zero spacings, to the
Black–Scholes generator of the exponential `e^{a·x}`, `σ²a²/2 + νa − r` (with `ν` the
log drift `r − σ²/2`). The continuum operator is the one `bs_pde_holds` verifies on the
closed-form call. -/
theorem tendsto_fdWeight_expMoment {r ν σ : ℝ} (a : ℝ) :
    Filter.Tendsto
      (fun p : ℝ × ℝ => (Real.exp (-r * p.1)
          * (1 + σ ^ 2 * p.1 * (Real.cosh (a * p.2) - 1) / p.2 ^ 2
            + ν * p.1 * Real.sinh (a * p.2) / p.2) - 1) / p.1)
      (nhdsWithin (0, 0) {p : ℝ × ℝ | 0 < p.1 ∧ p.2 ≠ 0})
      (nhds (σ ^ 2 * a ^ 2 / 2 + ν * a - r)) := by
  have hseteq : {p : ℝ × ℝ | 0 < p.1 ∧ p.2 ≠ 0}
      = (Set.Ioi (0 : ℝ)) ×ˢ ({0}ᶜ : Set ℝ) := by
    ext p
    simp [Set.mem_prod]
  rw [hseteq, nhdsWithin_prod_eq]
  have hLne : ∀ᶠ p : ℝ × ℝ in (𝓝[(Set.Ioi (0 : ℝ))] (0 : ℝ)) ×ˢ (𝓝[{0}ᶜ] (0 : ℝ)),
      p.1 ≠ 0 := by
    have hsub : (Set.Ioi (0 : ℝ)) ×ˢ (Set.univ : Set ℝ) ⊆ {p : ℝ × ℝ | p.1 ≠ 0} := by
      rintro ⟨q, d⟩ h
      exact ne_of_gt (Set.mem_prod.mp h).1
    exact Filter.eventually_of_mem
      (Filter.prod_mem_prod (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0))
        Filter.univ_mem) hsub
  have hG : Filter.Tendsto (fun p : ℝ × ℝ => (Real.exp (-r * p.1) - 1) / p.1)
      ((nhdsWithin (0 : ℝ) (Set.Ioi 0)) ×ˢ (𝓝[{0}ᶜ] (0 : ℝ))) (𝓝 (-r)) := by
    have hu : HasDerivAt (fun t : ℝ => -(t * r)) (-r) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const r).neg
      rw [show (-(1 * (r : ℝ))) = (-r : ℝ) by ring] at h
      exact h
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(r * t))) (-r) 0 := by
      rw [show (fun t : ℝ => Real.exp (-(r * t)))
          = (fun t : ℝ => Real.exp (-(t * r))) from by funext t; ring]
      have hc : HasDerivAt (Real.exp ∘ (fun t : ℝ => -(t * r)))
          (Real.exp (-(0 * (r : ℝ))) * (-r)) 0 :=
        (Real.hasDerivAt_exp (-(0 * (r : ℝ)))).comp (0 : ℝ) hu
      rw [show (-(0 * (r : ℝ)) : ℝ) = 0 by ring, Real.exp_zero, one_mul] at hc
      exact hc
    have hslope := hasDerivAt_iff_tendsto_slope.mp h2
    have hfst : Filter.Tendsto (Prod.fst : ℝ × ℝ → ℝ)
        ((𝓝[(Set.Ioi (0 : ℝ))] (0 : ℝ)) ×ˢ (𝓝[{0}ᶜ] (0 : ℝ))) (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Prod.fst ?_ ?_
      · exact (Filter.tendsto_fst).mono_right (nhdsWithin_le_nhds)
      · exact hLne
    refine (hslope.comp hfst).congr' ?_
    filter_upwards [hLne] with p hp using by
      simp only [Function.comp_apply, slope_def_module, smul_eq_mul, sub_zero]
      rw [show (-(r * (0 : ℝ)) : ℝ) = 0 by ring, Real.exp_zero]
      field_simp
  have hH : Filter.Tendsto
      (fun p : ℝ × ℝ => σ ^ 2 * (Real.cosh (a * p.2) - 1) / p.2 ^ 2
        + ν * Real.sinh (a * p.2) / p.2)
      ((𝓝[(Set.Ioi (0 : ℝ))] (0 : ℝ)) ×ˢ (𝓝[{0}ᶜ] (0 : ℝ)))
      (𝓝 (σ ^ 2 * (a ^ 2 / 2) + ν * a)) := by
    have hC : Filter.Tendsto (fun d : ℝ => (Real.cosh (a * d) - 1) / d ^ 2) (𝓝[{0}ᶜ] 0)
        (𝓝 (a ^ 2 / 2)) := by
      rcases eq_or_ne a 0 with ha | ha
      · subst ha
        have hf : (fun d : ℝ => (Real.cosh (0 * d) - 1) / d ^ 2) = fun _ => 0 := by
          funext d
          simp
        rw [hf]
        simp
      · have hkey : ∀ y : ℝ, Real.cosh y - 1 = 2 * Real.sinh (y / 2) ^ 2 := by
          intro y
          have hab : Real.exp (y / 2) * Real.exp (-(y / 2)) = 1 := by
            rw [← Real.exp_add, show ((y : ℝ) / 2 + -(y / 2)) = 0 by ring, Real.exp_zero]
          have hsq : Real.exp (y / 2) ^ 2 = Real.exp y := by
            rw [show Real.exp (y / 2) ^ 2 = Real.exp (y / 2) * Real.exp (y / 2) by ring,
              ← Real.exp_add, show ((y : ℝ) / 2 + y / 2) = y by ring]
          have hsq' : Real.exp (-(y / 2)) ^ 2 = Real.exp (-(y : ℝ)) := by
            rw [show Real.exp (-(y / 2)) ^ 2
                = Real.exp (-(y / 2)) * Real.exp (-(y / 2)) by ring, ← Real.exp_add,
              show (-(y / 2) + -(y / 2) : ℝ) = -(y : ℝ) by ring]
          rw [Real.cosh_eq y, Real.sinh_eq (y / 2), ← hsq, ← hsq', sq]
          linear_combination hab
        have hmul2 : Filter.Tendsto (fun d : ℝ => a * d / 2) (𝓝[{0}ᶜ] 0) (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
            (fun d : ℝ => a * d / 2) ?_ ?_
          · exact (by
              have hc : Continuous fun d : ℝ => a * d / 2 := by continuity
              have h := hc.tendsto (0 : ℝ)
              rw [mul_zero, zero_div] at h
              exact h.mono_left (nhdsWithin_le_nhds))
          · filter_upwards [eventually_mem_nhdsWithin] with d hd using by
              simp only [Set.mem_compl_singleton_iff] at hd
              exact div_ne_zero (mul_ne_zero ha hd) (by norm_num)
        have hrew : (fun d : ℝ => (Real.cosh (a * d) - 1) / d ^ 2)
            = (fun d : ℝ => (a ^ 2 / 2) * (Real.sinh (a * d / 2) / (a * d / 2)) ^ 2) := by
          funext d
          rw [hkey (a * d)]
          field_simp
        rw [hrew]
        have hsinh0 : Filter.Tendsto (fun y : ℝ => Real.sinh y / y) (𝓝[≠] 0) (𝓝 1) := by
          have h' : Filter.Tendsto (fun y : ℝ => Real.sinh y / y) (𝓝[≠] 0)
              (𝓝 (Real.cosh 0)) := by
            have h := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sinh 0)
            refine h.congr' ?_
            filter_upwards with y using by
              rw [slope_def_module]
              simp only [smul_eq_mul, Real.sinh_zero, sub_zero]
              field_simp
          simpa using h'
        exact (by simpa using ((hsinh0.comp hmul2).pow 2).const_mul (a ^ 2 / 2))
    have hS : Filter.Tendsto (fun d : ℝ => Real.sinh (a * d) / d) (𝓝[{0}ᶜ] 0) (𝓝 a) := by
      rcases eq_or_ne a 0 with ha | ha
      · subst ha
        have hf : (fun d : ℝ => Real.sinh (0 * d) / d) = fun _ => 0 := by
          funext d
          simp
        rw [hf]
        simp
      · have hmul : Filter.Tendsto (fun d : ℝ => a * d) (𝓝[{0}ᶜ] 0) (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
            (fun d : ℝ => a * d) ?_ ?_
          · exact (by
              have hc : Continuous fun d : ℝ => a * d := by continuity
              have h := hc.tendsto (0 : ℝ)
              rw [mul_zero] at h
              exact h.mono_left (nhdsWithin_le_nhds))
          · filter_upwards [eventually_mem_nhdsWithin] with d hd using by
              simp only [Set.mem_compl_singleton_iff] at hd
              exact mul_ne_zero ha hd
        have hsinh0 : Filter.Tendsto (fun y : ℝ => Real.sinh y / y) (𝓝[≠] 0) (𝓝 1) := by
          have h' : Filter.Tendsto (fun y : ℝ => Real.sinh y / y) (𝓝[≠] 0)
              (𝓝 (Real.cosh 0)) := by
            have h := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sinh 0)
            refine h.congr' ?_
            filter_upwards with y using by
              rw [slope_def_module]
              simp only [smul_eq_mul, Real.sinh_zero, sub_zero]
              field_simp
          simpa using h'
        have h1 : Filter.Tendsto (fun d : ℝ => a * (Real.sinh (a * d) / (a * d)))
            (𝓝[{0}ᶜ] 0) (𝓝 a) := by
          simpa using (hsinh0.comp hmul).const_mul a
        refine h1.congr' ?_
        filter_upwards [eventually_mem_nhdsWithin] with d hd using by
          simp only [Set.mem_compl_singleton_iff] at hd
          field_simp
    have hsnd : Filter.Tendsto (Prod.snd : ℝ × ℝ → ℝ)
        ((𝓝[(Set.Ioi (0 : ℝ))] (0 : ℝ)) ×ˢ (𝓝[{0}ᶜ] (0 : ℝ))) (𝓝[≠] (0 : ℝ)) := by
      have hsub : (Set.univ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ) ⊆ {p : ℝ × ℝ | p.2 ≠ 0} := by
        rintro ⟨q, d⟩ h
        exact Set.mem_prod.mp h |>.2
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Prod.snd ?_ ?_
      · exact (Filter.tendsto_snd).mono_right (nhdsWithin_le_nhds)
      · exact Filter.eventually_of_mem
          (Filter.prod_mem_prod Filter.univ_mem
            (eventually_mem_nhdsWithin (s := {0}ᶜ) (a := 0))) hsub
    have hHasm : Filter.Tendsto
        (fun p : ℝ × ℝ => σ ^ 2 * ((fun d => (Real.cosh (a * d) - 1) / d ^ 2) ∘ Prod.snd) p
          + ν * ((fun d => Real.sinh (a * d) / d) ∘ Prod.snd) p)
        ((𝓝[(Set.Ioi (0 : ℝ))] (0 : ℝ)) ×ˢ (𝓝[{0}ᶜ] (0 : ℝ)))
        (𝓝 (σ ^ 2 * (a ^ 2 / 2) + ν * a)) :=
      (hC.comp hsnd).const_mul (σ ^ 2) |>.add ((hS.comp hsnd).const_mul ν)
    exact hHasm.congr' (by
      show (fun p : ℝ × ℝ => σ ^ 2 * ((fun d => (Real.cosh (a * d) - 1) / d ^ 2) ∘ Prod.snd) p
            + ν * ((fun d => Real.sinh (a * d) / d) ∘ Prod.snd) p)
          =ᶠ[(𝓝[(Set.Ioi (0 : ℝ))] (0 : ℝ)) ×ˢ (𝓝[{0}ᶜ] (0 : ℝ))]
          (fun p : ℝ × ℝ => σ ^ 2 * (Real.cosh (a * p.2) - 1) / p.2 ^ 2
            + ν * Real.sinh (a * p.2) / p.2)
      filter_upwards with p using by
        simp only [Function.comp_apply]
        ring)
  have hexp : Filter.Tendsto (fun p : ℝ × ℝ => Real.exp (-r * p.1))
      ((𝓝[(Set.Ioi (0 : ℝ))] (0 : ℝ)) ×ˢ (𝓝[{0}ᶜ] (0 : ℝ))) (𝓝 1) := by
    have h := (by
      continuity : Continuous fun p : ℝ × ℝ => Real.exp (-r * p.1)).tendsto (0, 0)
    have h1 : Real.exp (-r * (0, 0).1) = (1 : ℝ) := by
      rw [show ((0 : ℝ), 0).1 = (0 : ℝ) from rfl, mul_zero, Real.exp_zero]
    rw [h1] at h
    exact h.mono_left ((Filter.prod_mono (nhdsWithin_le_nhds (a := (0 : ℝ))
      (s := Set.Ioi (0 : ℝ))) (nhdsWithin_le_nhds (a := (0 : ℝ))
      (s := ({0}ᶜ : Set ℝ)))).trans (le_of_eq nhds_prod_eq.symm))
  have hcongr :
      (fun p : ℝ × ℝ => (Real.exp (-r * p.1)
          * (1 + σ ^ 2 * p.1 * (Real.cosh (a * p.2) - 1) / p.2 ^ 2
            + ν * p.1 * Real.sinh (a * p.2) / p.2) - 1) / p.1)
        =ᶠ[(𝓝[(Set.Ioi (0 : ℝ))] (0 : ℝ)) ×ˢ (𝓝[{0}ᶜ] (0 : ℝ))]
        (fun p : ℝ × ℝ => (Real.exp (-r * p.1) - 1) / p.1
          + Real.exp (-r * p.1) * (σ ^ 2 * (Real.cosh (a * p.2) - 1) / p.2 ^ 2
            + ν * Real.sinh (a * p.2) / p.2)) := by
    filter_upwards [hLne] with p hp using by
      rw [div_eq_iff hp, add_mul, div_mul_cancel₀ _ hp]
      ring
  rw [show (σ ^ 2 * a ^ 2 / 2 + ν * a - r : ℝ)
      = -r + (1 : ℝ) * (σ ^ 2 * (a ^ 2 / 2) + ν * a) from by ring]
  exact (hG.add (hexp.mul hH)).congr' hcongr.symm
end MathFin
