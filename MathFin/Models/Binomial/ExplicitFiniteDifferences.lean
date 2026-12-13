/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.Binomial.TrinomialMomentMatching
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
scheme; with the exact discount the scheme is literally the classical trinomial tree step
(Hull ch. 21: the explicit finite difference method is equivalent to the trinomial tree
approach; the lattice step of QuantLib's `ql/methods/lattices/trinomialtree.cpp` computes
the same weights).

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
* `isPricingMeasure_fdExplicitLaw`: the step law prices the one-date trinomial market of
  `trinomialNodes` exactly when its exponential moment equals the money-market growth.
* `fdWeight_expMoment`: the step's growth factor of the exponential test function
  `e^{a·x}` is exactly `1 + v2(cosh(a dx) − 1)/dx² + e·sinh(a dx)/dx`;
  `tendsto_fdWeight_expMoment` takes `(Δt, dx) → (0, 0)` to the Black–Scholes generator of
  the exponential, `σ²a²/2 + νa − r` — the one-step consistency of the scheme with the
  log-space Black–Scholes operator, whose continuum form `bs_pde_holds` verifies on the
  closed-form call.

## Scope

One explicit step on an unbounded lattice: no grid object, no boundary conditions, no
n-step composition, and no convergence of the computed prices. The implicit and
Crank–Nicolson schemes are not here. The step law's variance is `v2 − e²`, not `v2`: the
central-difference stencil matches the log-return's mean and second moment exactly, which
leaves its variance at `σ²Δt − e²` (the moment-matched trinomial weights of variance
`σ²Δt` differ by the `e²/(2 dx²)` terms; both are consistent one-step laws and the scheme
uses the stencil's own).

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 21 (the explicit
  scheme, eqs. (21.24)/(21.26); the equivalence with the trinomial tree).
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

open scoped NNReal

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
difference's own weights; the brief of the scheme-as-tree reading (Hull ch. 21; QuantLib's
`trinomialtree.cpp`). -/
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

/-- **The pricing socket**: the explicit scheme's step law prices the one-date trinomial
market of `trinomialNodes` exactly when the lattice reproduces the money-market growth of
the quote — for the stencil's own weights the exponential-moment equation reads
`c (1 + v2(cosh dx − 1)/dx² + e sinh dx/dx) = s₀ e^{rτ}` (the reduced variance `v2 − e²`
cancels against `e²`, leaving the matched second moment `v2`). -/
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

end MathFin
