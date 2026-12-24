/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.PathAssets
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralPredictableL2
public import MathFinLib.Probability.Brownian.SDE.LinearEquation

/-!
# The Black–Scholes stock is the strong solution of `dS = mS dt + σS dB`

Every Black–Scholes contract theorem prices on `BlackScholes.pathAssets`, the geometric Brownian
path `S_u = S₀ exp((m − σ²/2)u + σ B_u)` (`Models/BlackScholes/PathAssets.lean`). It is a solution
of the stochastic differential equation

  `dS = m S dt + σ S dB`, `S_0 = S₀`,

on every horizon, for a Brownian motion `B` of any filtration with continuous paths, and it is the
only one (`pathAssets_strong_solution`): it is the solution of the linear equation
(`LinearEquation.lean`). Discounting at a rate `r` lowers the drift by `r`, so the discounted stock
has the drift `m − r` (`hasItoDifferential_discounted_pathAssets`), which vanishes in the
risk-neutral model `m = r`.

The second moment `𝔼 S_s² = S₀² e^{(2m + σ²)s}` puts `S` and `σ S` in the predictable `L²` space of
the natural filtration of `B`, where the `L²` hedges are.

## Main results

* `BlackScholes.isStronglyPredictable_pathAssets`: the stock is predictable, on every filtration to
  which its driver is adapted.
* `BlackScholes.pathAssets_strong_solution`: `S` is a strong solution, and every solution with
  initial value `S₀` is indistinguishable from it on `[0, T]`, on every filtration of the driver.
* `BlackScholes.ae_forall_eq_pathAssets`: a process that solves the equation is `S`.
* `BlackScholes.hasItoDifferential_pathAssets`: the differential of the stock.
* `BlackScholes.hasItoDifferential_log_pathAssets`: that of its logarithm.
* `BlackScholes.hasItoDifferential_discounted_pathAssets`: that of the discounted stock.
* `BlackScholes.memLp_two_pathAssets`, `BlackScholes.memLp_two_diffusion_pathAssets`: `S` and `σ S`
  are square-integrable on `(0, T] × Ω`.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 4.4
* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]
* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]
* [T. Nagy, *From Itô to Black--Scholes: A Machine-Verified Derivation in Lean 4*][Nagy2026],
  Theorem 5.2, an earlier Lean proof of the drift of the log-price

## Tags

geometric Brownian motion, stochastic differential equation, strong solution, pathwise uniqueness,
Black–Scholes model, Itô formula, MSC 60H10, MSC 91G20, JEL G13
-/

@[expose] public section

open MathFinLib.FilteredIto (IsScalarSDESolution)
open MathFinLib.FilteredIto.CommonNoise (IsBrownianFamily)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open MeasureTheory ProbabilityTheory Set MathFinLib MathFinLib.ItoIntegralL2
open scoped NNReal

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

omit mΩ in
/-- The Black–Scholes stock has continuous paths when its Brownian driver does. -/
theorem continuous_pathAssets (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (S_0 m σ : ℝ) (ω : Ω) :
    Continuous fun t ↦ pathAssets S_0 m σ B () t ω := by
  rw [show (fun t ↦ pathAssets S_0 m σ B () t ω)
      = fun t : ℝ≥0 ↦ gbmValue S_0 m σ t (B t ω) from rfl]
  have hg : Continuous fun p : ℝ × ℝ ↦ gbmValue S_0 m σ p.1 p.2 := by
    unfold gbmValue
    fun_prop
  exact hg.comp (NNReal.continuous_coe.prodMk (hBcont ω))

omit [IsProbabilityMeasure μ] in
/-- The Black–Scholes stock is predictable, on every filtration to which its driver is adapted. -/
theorem isStronglyPredictable_pathAssets {ℱ : Filtration ℝ≥0 mΩ} (hB : StronglyAdapted ℱ B)
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (S_0 m σ : ℝ) :
    IsStronglyPredictable ℱ (pathAssets S_0 m σ B ()) :=
  StronglyAdapted.isStronglyPredictable_of_leftContinuous
    (fun t ↦ ((((hB t).measurable.const_mul σ).const_add
      ((m - σ ^ 2 / 2) * (t : ℝ))).exp.const_mul S_0).stronglyMeasurable)
    fun ω _ ↦ (continuous_pathAssets hBcont S_0 m σ ω).continuousWithinAt

/-! ### The strong solution -/

/-- **Geometric Brownian motion is the strong solution of `dX = rX dt + σX dB`, `X₀ = S₀`.** Let `B`
be a Brownian motion of any filtration, with continuous paths. On every `[0, T]` the path
`S_t = S₀ exp((r − σ²/2)t + σB_t)` solves the equation, and every process `X` with
`dX = rX dt + σX dB` and `X₀ = S₀` is indistinguishable from it: almost surely `X_t = S_t` at all
`t ≤ T` at once. No moment of `X` is assumed, and no continuity. The reals `S₀`, `r`, `σ` have any
sign. -/
theorem pathAssets_strong_solution {ℱ : Filtration ℝ≥0 mΩ} (hB : IsFilteredPreBrownian B ℱ μ)
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (T : ℝ≥0) (S_0 r σ : ℝ) :
    IsScalarSDESolution (.singleton hB) (fun _ x ↦ r * x) (fun _ x _ ↦ σ * x) T (fun _ ↦ S_0)
        (pathAssets S_0 r σ B ()) ∧
      ∀ X : ℝ≥0 → Ω → ℝ, HasItoDifferential (.singleton hB) T X (fun s ω ↦ r * X s ω)
          (fun _ s ω ↦ σ * X s ω) → X 0 =ᵐ[μ] (fun _ ↦ S_0) →
        ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = pathAssets S_0 r σ B () t ω := by
  have h (t : ℝ≥0) (ω : Ω) : S_0 * Real.exp ((r - 1 / 2 * ∑ _j : Unit, σ ^ 2) * t
      + ∑ _j : Unit, σ * B t ω) = pathAssets S_0 r σ B () t ω :=
    congrArg (fun x ↦ S_0 * Real.exp x) (by rw [Fintype.sum_unique, Fintype.sum_unique]; ring)
  refine ⟨?_, fun X hX hX0 ↦ ?_⟩
  · have h1 := isScalarSDESolution_geometric (.singleton hB) (fun _ ↦ hBcont)
      (measurable_const (a := S_0)) r (fun _ ↦ σ) T
    simpa only [h] using h1
  · filter_upwards [hX.ae_forall_eq_geometric (v := fun _ ↦ σ) (fun _ ↦ hBcont) hX0] with ω h1 t ht
    rw [h1 t ht, h]

/-- **Every solution of `dX = rX dt + σX dB`, `X₀ = S₀`, is the Black–Scholes path**, almost surely
and at all times of `[0, T]`, however it was constructed. -/
theorem ae_forall_eq_pathAssets {ℱ : Filtration ℝ≥0 mΩ} (hB : IsFilteredPreBrownian B ℱ μ)
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) {T : ℝ≥0} {S_0 r σ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsScalarSDESolution (.singleton hB) (fun _ x ↦ r * x) (fun _ x _ ↦ σ * x) T
      (fun _ ↦ S_0) X) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = pathAssets S_0 r σ B () t ω :=
  (pathAssets_strong_solution hB hBcont T S_0 r σ).2 X
    (hX.hasItoDifferential (fun _ ↦ hBcont) (measurable_snd.const_mul r))
    (hX.zero_ae fun _ ↦ hBcont)

/-- **The differential of the Black–Scholes stock**: `dS = m S dt + σ S dB` on every horizon. -/
theorem hasItoDifferential_pathAssets {ℱ : Filtration ℝ≥0 mΩ} (hB : IsFilteredPreBrownian B ℱ μ)
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (T : ℝ≥0) (S_0 m σ : ℝ) :
    HasItoDifferential (.singleton hB) T (pathAssets S_0 m σ B ())
      (fun s ω ↦ m * pathAssets S_0 m σ B () s ω) fun _ s ω ↦ σ * pathAssets S_0 m σ B () s ω :=
  (pathAssets_strong_solution hB hBcont T S_0 m σ).1.hasItoDifferential (fun _ ↦ hBcont)
    (measurable_snd.const_mul m)

/-- **The differential of the log-price**: `d(log S) = (m − σ²/2) dt + σ dB` on every horizon, for a
nonzero spot. -/
theorem hasItoDifferential_log_pathAssets {ℱ : Filtration ℝ≥0 mΩ} (hB : IsFilteredPreBrownian B ℱ μ)
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (T : ℝ≥0) {S_0 : ℝ} (hS₀ : S_0 ≠ 0) (m σ : ℝ) :
    HasItoDifferential (.singleton hB) T (fun t ω ↦ Real.log (pathAssets S_0 m σ B () t ω))
      (fun _ _ ↦ m - σ ^ 2 / 2) fun _ _ _ ↦ σ := by
  have h := (HasItoDifferential.const (.singleton hB) (fun _ ↦ hBcont) T (Real.log S_0)).add
    (HasItoDifferential.drift_add_brownian (.singleton hB) (fun _ ↦ hBcont) T (m - σ ^ 2 / 2)
      fun _ : Unit ↦ σ) fun _ ↦ hBcont
  refine h.congr (ae_of_all _ fun ω t _ ↦ ?_) (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ zero_add _)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ zero_add _
  simp only [pathAssets, Fintype.sum_unique]
  rw [Real.log_mul hS₀ (Real.exp_pos _).ne', Real.log_exp]

/-- **The differential of the discounted Black–Scholes stock.** With `S̃ = e^{−rt} S`,
`dS̃ = (m − r) S̃ dt + σ S̃ dB`: the drift is the excess of the drift `m` of the stock over the rate
`r`, and it vanishes when `m = r`. -/
theorem hasItoDifferential_discounted_pathAssets {ℱ : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownian B ℱ μ) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (T : ℝ≥0)
    (S_0 m r σ : ℝ) :
    HasItoDifferential (.singleton hB) T
      (fun t ω ↦ Real.exp (-r * t) * pathAssets S_0 m σ B () t ω)
      (fun s ω ↦ (m - r) * (Real.exp (-r * s) * pathAssets S_0 m σ B () s ω))
      fun _ s ω ↦ σ * (Real.exp (-r * s) * pathAssets S_0 m σ B () s ω) := by
  simpa only [exp_neg_mul_pathAssets] using hasItoDifferential_pathAssets hB hBcont T S_0 (m - r) σ

/-! ### `S` and `σ S` are square-integrable -/

omit mΩ in
/-- The square of the Black–Scholes path, as a constant times an exponential of the Brownian
value. -/
theorem sq_pathAssets (S_0 r σ : ℝ) (s : ℝ≥0) (ω : Ω) :
    pathAssets S_0 r σ B () s ω ^ 2
      = S_0 ^ 2 * Real.exp ((2 * r - σ ^ 2) * s) * Real.exp ((2 * σ) * B s ω) := by
  have h : ((r - σ ^ 2 / 2) * s + σ * B s ω) + ((r - σ ^ 2 / 2) * s + σ * B s ω)
      = (2 * r - σ ^ 2) * s + (2 * σ) * B s ω := by ring
  simp only [pathAssets]
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add, h, Real.exp_add]
  ring

omit [IsProbabilityMeasure μ] in
/-- **Second moment of the Black–Scholes path.** At a time `s ≤ T`, `S_s²` is integrable with
expectation at most `S₀² e^{|2r + σ²| T}`: the lognormal moment `𝔼 exp(2σ B_s) = exp(2σ² s)`. -/
theorem integral_sq_pathAssets_le (hB : IsPreBrownianReal B μ) (S_0 r σ : ℝ) {T s : ℝ≥0}
    (hs : s ≤ T) :
    Integrable (fun ω ↦ pathAssets S_0 r σ B () s ω ^ 2) μ ∧
      ∫ ω, pathAssets S_0 r σ B () s ω ^ 2 ∂μ ≤ S_0 ^ 2 * Real.exp (|2 * r + σ ^ 2| * T) := by
  refine ⟨integrable_gbm_pow hB S_0 r σ 2 s, ?_⟩
  have hlaw := hB.hasLaw_eval s
  have hmgf : ∫ ω, Real.exp ((2 * σ) * B s ω) ∂μ
      = Real.exp (0 * (2 * σ) + (s : ℝ) * (2 * σ) ^ 2 / 2) := mgf_gaussianReal hlaw (2 * σ)
  simp only [sq_pathAssets]
  rw [integral_const_mul, hmgf]
  have h1 : Real.exp ((2 * r - σ ^ 2) * s)
      * Real.exp (0 * (2 * σ) + (s : ℝ) * (2 * σ) ^ 2 / 2)
        = Real.exp ((2 * r + σ ^ 2) * s) := by
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have h2 : (2 * r + σ ^ 2) * (s : ℝ) ≤ |2 * r + σ ^ 2| * T :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (NNReal.coe_nonneg s)).trans
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hs) (abs_nonneg _))
  rw [mul_assoc, h1]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) (sq_nonneg _)

/-- **The Black–Scholes path is square-integrable on `(0, T] × Ω`** for the predictable measure:
it is predictable (`isStronglyPredictable_pathAssets`) with second moments bounded on `(0, T]`
(`integral_sq_pathAssets_le`). -/
theorem memLp_two_pathAssets (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0) (S_0 r σ : ℝ) :
    MemLp (Function.uncurry (pathAssets S_0 r σ B ())) 2
      (trimMeasureT (μ := μ) T (natFiltration hBmeas)) :=
  ItoIntegralLocalised.memLp_uncurry_trimMeasure_of_integral_sq_le hBmeas
    (isStronglyPredictable_pathAssets (stronglyAdapted_natFiltration hBmeas) hBcont S_0 r σ) T _
    fun _ hs ↦ integral_sq_pathAssets_le hB S_0 r σ hs.2

/-- **The diffusion coefficient `σ S` is square-integrable on `(0, T] × Ω`** for the predictable
measure, as a constant multiple of the path (`memLp_two_pathAssets`). -/
theorem memLp_two_diffusion_pathAssets (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0)
    (S_0 r σ : ℝ) :
    MemLp (Function.uncurry fun (s : ℝ≥0) ω ↦ σ * pathAssets S_0 r σ B () s ω) 2
      (trimMeasureT (μ := μ) T (natFiltration hBmeas)) :=
  (memLp_two_pathAssets hB hBmeas hBcont T S_0 r σ).const_mul σ

end MathFinLib.Contracts.BlackScholes
