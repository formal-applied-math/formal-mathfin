/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.BlackScholesAsian
public import MathFinLib.Probability.Brownian.Ito.Filtered.SDEGlobal
public import MathFinLib.Probability.Brownian.Ito.ItoFormulaGBM
public import MathFinLib.Probability.Brownian.Ito.ItoFormulaUnrestrictedLocMart
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralPredictableL2
public import MathFinLib.Probability.Brownian.Ito.ItoProductRule

/-!
# The Black–Scholes contract model is the strong solution of `dS = rS dt + σS dB`

Every Black–Scholes contract theorem prices on `BlackScholes.pathAssets`, the geometric Brownian
path `S_u = S₀ exp((r − σ²/2)u + σ B_u)` (`Models/BlackScholes/BlackScholesAsian.lean`). Here it is
shown to be a solution of the stochastic differential equation the name promises:

  `S_t = S₀ + ∫₀ᵗ r S_s ds + ∫₀ᵗ σ S_s dB_s`

almost surely, for all `t ≤ T` at once, for a pre-Brownian motion `B` with continuous paths. The
stochastic integral is the library's `predItoIntegral` of the predictable integrand `σ S`.

The proof is Itô's formula as an identity of processes
(`ItoFormulaAdapted.ito_formula_adapted_unbounded_process`) for the smooth value function
`gbmValue S₀ r σ t x = S₀ exp((r − σ²/2)t + σ x)` evaluated along the Brownian path
(`B` is the Itô integral of `1`, `ae_localItoIntegral_one_eq`): the drift of the formula,
`f_t + ½ f_xx = (r − σ²/2) f + ½ σ² f = r f`, is exactly `r S`, and the `x`-derivative `σ f` is the
integrand. The same decomposition is `ito_formula_gbm` for a single time; this statement is the
process-level, contract-facing form. Multiplying the stock by the deterministic discount applies
the Itô product rule. This gives a discounted drift of `(m − r) e^{−rt} S_t` when the stock drift is
`m`, and zero drift in the risk-neutral case `m = r`.

The equation has Lipschitz coefficients `b x = r x` and `σ x = σ x`, so it also has a solution in
the sense of `FilteredIto.IsLipschitzSDESolution`, unique up to indistinguishability on every
horizon (`FilteredIto.exists_continuous_lipschitz_sde`). The path is that solution: the second
moment `𝔼 S_s² = S₀² e^{(2r + σ²)s}` puts `S` and `σ S` in the predictable `L²` space, where the
localised integral of `σ S` is the continuous modification of its Itô integral
(`ae_predItoIntegral_eq_itoContinuousMod`). The filtration is the natural one of `B`, and the
statements are on one horizon `[0, T]` at a time.

## Main results

* `BlackScholes.isStronglyPredictable_diffusion_pathAssets`: the diffusion coefficient `σ S` is a
  predictable process.
* `BlackScholes.pathAssets_solves_sde`: almost surely, for all `t ∈ [0, T]`,
  `S_t = S₀ + ∫₀ᵗ r S_s ds + (∫ σ S dB)_t`.
* `BlackScholes.memLp_two_pathAssets`, `BlackScholes.memLp_two_diffusion_pathAssets`: `S` and `σ S`
  are square-integrable on `(0, T] × Ω`.
* `BlackScholes.isLipschitzSDESolution_pathAssets`: `S` is a strong solution on `[0, T]`.
* `BlackScholes.pathAssets_strong_solution`: it is a strong solution, and every strong solution
  with initial value `S₀` is indistinguishable from it on `[0, T]`.
* `BlackScholes.discount_pathAssets_solves_sde`: the product rule gives the discounted SDE.
* `BlackScholes.discounted_pathAssets_solves_sde`: at the risk-neutral drift the discounted
  stock is its initial spot plus its Brownian integral.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 4.4
* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]
* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]

## Tags

geometric Brownian motion, stochastic differential equation, strong solution, pathwise uniqueness,
Black–Scholes model, Itô formula, MSC 60H10, MSC 91G20, JEL G13
-/

@[expose] public section

open MathFinLib.FilteredIto (IsLipschitzSDESolution exists_continuous_lipschitz_sde)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open MeasureTheory ProbabilityTheory Set MathFinLib MathFinLib.ItoIntegralL2
    MathFinLib.ItoFormulaAdapted
  MathFinLib.ItoIntegralLocalised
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

/-- The Black–Scholes stock is strongly predictable for the natural filtration of its driver. -/
theorem isStronglyPredictable_pathAssets (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (S_0 m σ : ℝ) :
    IsStronglyPredictable (natFiltration hBmeas) (pathAssets S_0 m σ B ()) := by
  refine isStronglyPredictable_comp_path hBmeas hBcont
    (h := fun s x ↦ gbmValue S_0 m σ s x) ?_
  unfold gbmValue
  fun_prop

/-- **The diffusion coefficient `σ S` of the Black–Scholes path is predictable.** It is a jointly
continuous function of time and of the Brownian path, which is predictable (adapted and
left-continuous). -/
theorem isStronglyPredictable_diffusion_pathAssets (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (S_0 r σ : ℝ) :
    IsStronglyPredictable (natFiltration hBmeas)
      fun (s : ℝ≥0) ω ↦ σ * pathAssets S_0 r σ B () s ω :=
  stronglyMeasurable_const.mul (isStronglyPredictable_pathAssets hBmeas hBcont S_0 r σ)

/-- **The Black–Scholes contract model solves `dS = rS dt + σS dB`.** For a pre-Brownian motion
`B` with continuous paths, almost surely, for every `t ∈ [0, T]` at once,

  `S_t = S₀ + ∫₀ᵗ r S_s ds + (∫ σ S dB)_t`,

where `S = pathAssets S₀ r σ B ()` and the stochastic integral is `predItoIntegral` of the
predictable integrand `σ S` (`isStronglyPredictable_diffusion_pathAssets`). -/
theorem pathAssets_solves_sde (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (T : ℝ≥0) (S_0 r σ : ℝ) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ≥0) T,
      pathAssets S_0 r σ B () t ω
        = S_0 + ∫ s in Ioc 0 t, r * pathAssets S_0 r σ B () s ω ∂timeMeasure
          + predItoIntegral (μ := μ) T hBmeas
            (isStronglyPredictable_diffusion_pathAssets hBmeas hBcont S_0 r σ) t ω := by
  set f : ℝ → ℝ → ℝ := fun t x ↦ gbmValue S_0 r σ t x with hf
  set f_x : ℝ → ℝ → ℝ := fun t x ↦ σ * gbmValue S_0 r σ t x with hfx
  set f_xx : ℝ → ℝ → ℝ := fun t x ↦ σ ^ 2 * gbmValue S_0 r σ t x with hfxx
  set f_t : ℝ → ℝ → ℝ := fun t x ↦ (r - σ ^ 2 / 2) * gbmValue S_0 r σ t x with hft
  have hf_t (t x : ℝ) : HasDerivAt (fun s ↦ f s x) (f_t t x) t :=
    hasDerivAt_gbmValue_time S_0 r σ t x
  have hf_x (t x : ℝ) : HasDerivAt (fun u ↦ f t u) (f_x t x) x :=
    hasDerivAt_gbmValue_space S_0 r σ t x
  have hf_xx (t x : ℝ) : HasDerivAt (fun u ↦ f_x t u) (f_xx t x) x :=
    hasDerivAt_gbmValue_space_space S_0 r σ t x
  have hf_t_cont : Continuous fun p : ℝ × ℝ ↦ f_t p.1 p.2 := by
    simp only [hft]; unfold gbmValue; fun_prop
  have hf_x_cont : Continuous fun p : ℝ × ℝ ↦ f_x p.1 p.2 := by
    simp only [hfx]; unfold gbmValue; fun_prop
  have hf_xx_cont : Continuous fun p : ℝ × ℝ ↦ f_xx p.1 p.2 := by
    simp only [hfxx]; unfold gbmValue; fun_prop
  set Xp : ℝ≥0 → Ω → ℝ := localItoProcess (μ := μ) T hBmeas
    (σ := fun _ _ ↦ (1 : ℝ)) (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const) 0
    (fun _ _ ↦ (0 : ℝ)) with hXp
  -- Itô's formula for `B = ∫ 1 dB`
  have hIto := ito_formula_adapted_unbounded_process hB T hBmeas hBcont
    (σ := fun _ _ ↦ (1 : ℝ)) (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const)
    (b := fun _ _ ↦ (0 : ℝ)) (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const) 0
    hf_t hf_x hf_xx hf_t_cont hf_x_cont hf_xx_cont
  have hX := ae_localItoIntegral_one_eq hB T hBmeas hBcont
  have hXc := ae_continuousOn_localItoProcess hB T hBmeas hBcont
    (σ := fun _ _ ↦ (1 : ℝ)) (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const)
    (b := fun _ _ ↦ (0 : ℝ)) (fun _ ↦ continuous_const) 0
  have hθX := itoIntegrand_isStronglyPredictable hB T hBmeas hBcont
    (σ := fun _ _ ↦ (1 : ℝ)) (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const)
    (b := fun _ _ ↦ (0 : ℝ)) (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const) 0
    hf_x_cont
  have hθXc : ∀ᵐ ω ∂μ, ContinuousOn (fun s : ℝ≥0 ↦ f_x s (Xp s ω) * 1) (Icc 0 T) :=
    hXc.mono fun ω h ↦ (hf_x_cont.comp_continuousOn
      (NNReal.continuous_coe.continuousOn.prodMk h)).mul continuousOn_const
  have hHc : ∀ᵐ ω ∂μ, ContinuousOn (fun s : ℝ≥0 ↦ σ * pathAssets S_0 r σ B () s ω) (Icc 0 T) :=
    ae_of_all _ fun ω ↦
      (hf_x_cont.comp (NNReal.continuous_coe.prodMk (hBcont ω))).continuousOn
  have hXs (ω : Ω) (hω : ∀ t ∈ Icc (0 : ℝ≥0) T, localItoIntegral (μ := μ) T hBmeas
      (σ := fun _ _ ↦ (1 : ℝ)) (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const) t ω
        = B t ω) (s : ℝ≥0) (hs : s ∈ Icc (0 : ℝ≥0) T) : Xp s ω = B s ω := by
    simp [Xp, localItoProcess, AdaptedDrift.driftPath, hω s hs]
  have hcongr := ae_predItoIntegral_congr hB T hBmeas hBcont hθX
    (by simpa only [mul_one] using hθXc)
    (isStronglyPredictable_diffusion_pathAssets hBmeas hBcont S_0 r σ) hHc
    (by
      filter_upwards [hX] with ω hω s hs
      change f_x s (Xp s ω) * 1 = σ * pathAssets S_0 r σ B () s ω
      rw [hXs ω hω s hs, mul_one]
      rfl)
  filter_upwards [hIto, hX, hcongr] with ω h1 hXω hc t ht
  have e2 : f (t : ℝ) (Xp t ω) = pathAssets S_0 r σ B () t ω := by
    rw [hXs ω hXω t ht]
    rfl
  have e3 : f 0 0 = S_0 := by simp [hf, gbmValue]
  have hint : ∫ s in Ioc 0 t, (f_t s (Xp s ω) + f_x s (Xp s ω) * 0
        + 1 / 2 * (f_xx s (Xp s ω) * 1 ^ 2)) ∂timeMeasure
      = ∫ s in Ioc 0 t, r * pathAssets S_0 r σ B () s ω ∂timeMeasure := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsT : s ∈ Icc (0 : ℝ≥0) T := ⟨zero_le, hs.2.trans ht.2⟩
    change (r - σ ^ 2 / 2) * gbmValue S_0 r σ s (Xp s ω) + σ * gbmValue S_0 r σ s (Xp s ω) * 0
        + 1 / 2 * (σ ^ 2 * gbmValue S_0 r σ s (Xp s ω) * 1 ^ 2) = _
    rw [hXs ω hXω s hsT]
    change _ = r * gbmValue S_0 r σ s (B s ω)
    ring
  have key := h1 t ht
  have hc' := hc t ht
  linarith [key, hint, hc', e2, e3]

/-- The discounted diffusion `e^{−rt} σ S_t` is predictable under either stock drift. -/
theorem isStronglyPredictable_discountedDiffusion (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (S_0 m r σ : ℝ) :
    IsStronglyPredictable (natFiltration hBmeas) fun t ω ↦
      Real.exp (-r * t) * (σ * pathAssets S_0 m σ B () t ω) :=
  (isStronglyPredictable_deterministic hBmeas (by fun_prop)).mul
    (isStronglyPredictable_diffusion_pathAssets hBmeas hBcont S_0 m σ)

/-- Discount the stock with a bank account earning `r`. Its drift under the Brownian law is
the excess drift `(m − r)` times its discounted price. The product rule uses the SDE of the
original stock, and the bank factor has zero Brownian diffusion. -/
theorem discount_pathAssets_solves_sde (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (T : ℝ≥0) (S_0 m r σ : ℝ) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ≥0) T,
      Real.exp (-r * t) * pathAssets S_0 m σ B () t ω = S_0
        + (∫ s in Ioc 0 t, (m - r) * (Real.exp (-r * s) * pathAssets S_0 m σ B () s ω)
            ∂timeMeasure)
        + predItoIntegral (μ := μ) T hBmeas
            (isStronglyPredictable_discountedDiffusion hBmeas hBcont S_0 m r σ) t ω := by
  have hS (ω : Ω) := (continuous_pathAssets hBcont S_0 m σ ω).continuousOn (s := Icc 0 T)
  have hs := isStronglyPredictable_pathAssets hBmeas hBcont S_0 m σ
  have h := ae_exp_mul_of_ito_representation hB T hBmeas hBcont
    (b := fun s ω ↦ m * pathAssets S_0 m σ B () s ω) (stronglyMeasurable_const.mul hs)
    (isStronglyPredictable_diffusion_pathAssets hBmeas hBcont S_0 m σ)
    (fun ω ↦ continuousOn_const.mul (hS ω)) (fun ω ↦ continuousOn_const.mul (hS ω))
    (pathAssets_solves_sde hB hBmeas hBcont T S_0 m σ) (-r)
  filter_upwards [h] with ω hω t ht
  rw [hω t ht]
  congr 2
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring

/-- The discounted stock in the risk-neutral model is its initial spot plus the Brownian integral
of its discounted diffusion, almost surely as a process on the horizon. -/
theorem discounted_pathAssets_solves_sde (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (T : ℝ≥0) (S_0 r σ : ℝ) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ≥0) T,
      Real.exp (-r * t) * pathAssets S_0 r σ B () t ω = S_0
        + predItoIntegral (μ := μ) T hBmeas
            (isStronglyPredictable_discountedDiffusion hBmeas hBcont S_0 r r σ) t ω := by
  simpa only [sub_self, zero_mul, integral_zero, add_zero] using
    discount_pathAssets_solves_sde hB hBmeas hBcont T S_0 r r σ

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
  memLp_uncurry_trimMeasure_of_integral_sq_le hBmeas
    (isStronglyPredictable_pathAssets hBmeas hBcont S_0 r σ) T _
    fun _ hs ↦ integral_sq_pathAssets_le hB S_0 r σ hs.2

omit mΩ in
/-- The square of the diffusion coefficient, as a constant times an exponential of the Brownian
value. -/
theorem sq_diffusion_pathAssets (S_0 r σ : ℝ) (s : ℝ≥0) (ω : Ω) :
    (σ * pathAssets S_0 r σ B () s ω) ^ 2
      = σ ^ 2 * S_0 ^ 2 * Real.exp ((2 * r - σ ^ 2) * s) * Real.exp ((2 * σ) * B s ω) := by
  rw [mul_pow, sq_pathAssets]
  ring

omit [IsProbabilityMeasure μ] in
/-- **Second moment of the diffusion coefficient.** At a time `s ≤ T`, `(σ S_s)²` is integrable
with expectation at most `σ² S₀² e^{|2r + σ²| T}` (`integral_sq_pathAssets_le`). -/
theorem integral_sq_diffusion_pathAssets_le (hB : IsPreBrownianReal B μ) (S_0 r σ : ℝ)
    {T s : ℝ≥0} (hs : s ≤ T) :
    Integrable (fun ω ↦ (σ * pathAssets S_0 r σ B () s ω) ^ 2) μ ∧
      ∫ ω, (σ * pathAssets S_0 r σ B () s ω) ^ 2 ∂μ
        ≤ σ ^ 2 * S_0 ^ 2 * Real.exp (|2 * r + σ ^ 2| * T) := by
  have h := integral_sq_pathAssets_le hB S_0 r σ hs
  simp only [mul_pow σ]
  refine ⟨h.1.const_mul _, ?_⟩
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h.2 (sq_nonneg σ)

/-- **The diffusion coefficient `σ S` is square-integrable on `(0, T] × Ω`** for the predictable
measure, as a constant multiple of the path (`memLp_two_pathAssets`). -/
theorem memLp_two_diffusion_pathAssets (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0)
    (S_0 r σ : ℝ) :
    MemLp (Function.uncurry fun (s : ℝ≥0) ω ↦ σ * pathAssets S_0 r σ B () s ω) 2
      (trimMeasureT (μ := μ) T (natFiltration hBmeas)) :=
  (memLp_two_pathAssets hB hBmeas hBcont T S_0 r σ).const_mul σ

omit mΩ in
/-- Every path of the diffusion coefficient is continuous. -/
theorem continuousOn_diffusion_pathAssets (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω)
    (S_0 r σ : ℝ) (T : ℝ≥0) (ω : Ω) :
    ContinuousOn (fun s : ℝ≥0 ↦ σ * pathAssets S_0 r σ B () s ω) (Icc 0 T) :=
  (continuous_const.mul (continuous_pathAssets hBcont S_0 r σ ω)).continuousOn

/-! ### The strong solution -/

/-- **The Black–Scholes path is a strong solution of `dX = rX dt + σX dB`, `X₀ = S₀`,** on every
horizon `[0, T]`: the integrand is the class of `σ S`, and `pathAssets_solves_sde` is the integral
equation once its localised integral is read as the Itô integral of that class. -/
theorem isLipschitzSDESolution_pathAssets (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (T : ℝ≥0)
    (S_0 r σ : ℝ) :
    IsLipschitzSDESolution T hBmeas (fun x ↦ r * x) (fun x ↦ σ * x) S_0 (pathAssets S_0 r σ B ())
      ((memLp_two_diffusion_pathAssets (μ := μ) hB hBmeas hBcont T S_0 r σ).toLp _) where
  predictable := isStronglyPredictable_pathAssets hBmeas hBcont S_0 r σ
  memLp := memLp_two_pathAssets hB hBmeas hBcont T S_0 r σ
  diffusion := MemLp.coeFn_toLp _
  equation := by
    have hv := memLp_two_diffusion_pathAssets (μ := μ) hB hBmeas hBcont T S_0 r σ
    filter_upwards [pathAssets_solves_sde hB hBmeas hBcont T S_0 r σ,
      ae_predItoIntegral_eq_itoContinuousMod hB T hBmeas hBcont
        (isStronglyPredictable_diffusion_pathAssets hBmeas hBcont S_0 r σ)
        (ae_of_all _ (continuousOn_diffusion_pathAssets hBcont S_0 r σ T))
        (hv.toLp _) hv.coeFn_toLp] with ω hS hI t ht
    rw [hS t ⟨zero_le, ht⟩, hI t ht]

/-- **Geometric Brownian motion is the strong solution of `dX = rX dt + σX dB`, `X₀ = S₀`.** On
every horizon `[0, T]`, the path `S_t = S₀ exp((r − σ²/2)t + σB_t)` is a strong solution
(`IsLipschitzSDESolution`), and every strong solution `X` with initial value `S₀` is
indistinguishable from it: almost surely `X_t = S_t` at all `t ≤ T` at once. A competitor is
predictable and square-integrable; no path continuity is assumed of it. The reals `S₀`, `r`, `σ`
have any sign. -/
theorem pathAssets_strong_solution (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (T : ℝ≥0)
    (S_0 r σ : ℝ) :
    (∃ H, IsLipschitzSDESolution (μ := μ) T hBmeas (fun x ↦ r * x) (fun x ↦ σ * x) S_0
        (pathAssets S_0 r σ B ()) H) ∧
      ∀ (X : ℝ≥0 → Ω → ℝ) (H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))),
        IsLipschitzSDESolution T hBmeas (fun x ↦ r * x) (fun x ↦ σ * x) S_0 X H →
          ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = pathAssets S_0 r σ B () t ω := by
  have hS := isLipschitzSDESolution_pathAssets (μ := μ) hB hBmeas hBcont T S_0 r σ
  refine ⟨⟨_, hS⟩, fun X H hX ↦ ?_⟩
  obtain ⟨Y, -, -, -, huniq⟩ := exists_continuous_lipschitz_sde hB T hBmeas hBcont
    (b := fun x ↦ r * x) (σ := fun x ↦ σ * x) (lipschitzWith_smul r) (lipschitzWith_smul σ) S_0
  filter_upwards [huniq _ _ hS, huniq _ _ hX] with ω hSY hXY t ht
  rw [hXY t ht, hSY t ht]

end MathFinLib.Contracts.BlackScholes
