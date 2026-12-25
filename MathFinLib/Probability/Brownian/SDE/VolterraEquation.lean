/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.Gronwall
public import MathFinLib.Probability.Brownian.Ito.AdaptedDrift
public import MathFinLib.Probability.Brownian.SDE.WeakSolution

/-!
# Stochastic Volterra equations

For a finite Brownian family `B` on a filtration, a forcing `g` and coefficients that know two
times, the equation is

`X t = g t + ∫₀ᵗ b(t, s, X s) ds + ∫₀ᵗ σ(t, s, X s) dB s`.

The integrand depends on the time `t` at which the equation is read. So the right side is not the
path of one stochastic integral, and it need not be a semimartingale. A *solution* is a continuous
adapted process that satisfies the equation almost surely **for each `t`**, where the Itô integral
is taken for each `t` of its own integrand, on the horizon `t`.

The convolution equation

`X t = g t + ∫₀ᵗ K(t - s) b(s, X s) ds + ∫₀ᵗ K(t - s) σ(s, X s) dB s`

has the coefficients `convCoeff K b`, `convCoeff K σ`. The usual equation, from a point `x₀` and
with coefficients `b(x)`, `σ(x)` that do not depend on time, is the case of the forcing
`fun _ _ ↦ x₀` and of `convCoeff K fun _ ↦ b`, `convCoeff K fun _ ↦ σ`. The kernel is meant to be
square integrable on bounded intervals and may be singular at `0`, as `t ^ (H - 1/2)` for
`0 < H < 1/2` (`integrableOn_sq_rpow_kernel`). This is a hypothesis of the theorems that use it and
not a part of `convCoeff`. Rough volatility models are stated in this form. With two times in the
coefficients the drift and the noise, and the components of the state, may have different kernels;
`PathIntegrableCoeff.of_kernels` allows one kernel for each component.

If the coefficients do not depend on the first time, and so for the kernel `K = 1`, a solution with
the forcing `g t = y` is a solution of the stochastic differential equation with the start `y`, in
the sense of `IsSDESolution`, and conversely.

Existence and uniqueness for Lipschitz coefficients are in
`MathFinLib.Probability.Brownian.SDE.VolterraExistence`.

## Conventions

* As in `IsSDESolution`, the integrands are admissible for the Lebesgue integral and for
  `localItoMod` on every path, the filtration is arbitrary, and nothing is asked after the horizon
  but continuity and adaptedness.
* The forcing is any family of random variables. Nothing is asked of it; the equation determines it
  up to a null set at each time.
* `t - s` is the difference in `ℝ≥0`. The integrals are over `0 < s ≤ t`, where it is the difference
  of the real numbers. The value `K 0` is read at the time `s = t` only, so it does not matter.

## Main definitions

* `IsVolterraSolution hB b σ T g X`: `X` solves the equation with the forcing `g` on `[0, T]`.
* `convCoeff K f`: the coefficient `(t, s, x) ↦ K (t - s) • f s x`.

## Main results

* `isVolterraSolution_const_iff`: for coefficients that do not depend on the first time and a
  forcing `g t = y`, the solutions are those of the stochastic differential equation from `y` (the
  Brownian paths continuous).
* `isVolterraSolution_convCoeff_one_iff`: the same for the convolution equation with the kernel `1`.
* `isVolterraSolution_iff_of_pathIntegrableCoeff`: for path-integrable coefficients a solution is a
  continuous adapted process that satisfies the equation.
* `PathIntegrableCoeff.of_kernels`: measurable kernels in `L²(0, T]`, one for each component of
  the state, times jointly measurable coefficients that are bounded on bounded sets of states,
  uniformly in time, are path-integrable at every time of `[0, T]`.
* `PathIntegrableCoeff.convCoeff`: the case of one kernel for all components.
* `integrableOn_sq_rpow_kernel`: the fractional kernel `c t ^ (H - 1/2)`, `0 < H`, is in
  `L²(0, T]`.
* `isVolterraSolution_convCoeff_iff`: for such a kernel and such coefficients a solution of the
  convolution equation is a continuous adapted process that satisfies it.
* `IsVolterraSolution.congr`: for path-integrable coefficients a solution may be changed on a null
  set.

## References

* [M. A. Berger and V. J. Mizel, *Volterra equations with Itô integrals. I*][BergerMizel1980]
* [P. Protter, *Volterra equations driven by semimartingales*][Protter1985]
* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  Sections 1 and 3

## Tags

stochastic Volterra equation, convolution kernel, singular kernel, rough volatility, MSC 60H10,
MSC 45D05
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc measurableEmbedding_nnrealCoe
  measurePreserving_sub_left_timeMeasure)
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
open scoped NNReal ENNReal

/-! ### Solutions -/

section Solution

variable {Ω ι J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}

/-- **`X` solves `X t = g t + ∫₀ᵗ b(t, s, X s) ds + ∫₀ᵗ σ(t, s, X s) dB s` on `[0, T]`**, for the
Brownian family `B` on the filtration `ℱ`. The process is adapted and its paths are continuous. For
each `t ≤ T` the drift `s ↦ b(t, s, X s)` is integrable over `(0, t]` on each path, the integrand
`s ↦ σ(t, s, X s)` is predictable and square integrable over `(0, t]` on each path, and the equation
holds at the time `t` almost surely. The exceptional event may depend on `t`. After `T` nothing is
asked but continuity and adaptedness. -/
structure IsVolterraSolution (hB : IsBrownianFamily B ℱ μ)
    (b : ℝ≥0 → ℝ≥0 → (ι → ℝ) → ι → ℝ) (σ : ℝ≥0 → ℝ≥0 → (ι → ℝ) → ι → J → ℝ) (T : ℝ≥0)
    (g : ℝ≥0 → Ω → ι → ℝ) (X : ℝ≥0 → Ω → ι → ℝ) : Prop where
  /-- `X` is adapted to `ℱ`. -/
  adapted : StronglyAdapted ℱ X
  /-- Every path is continuous. -/
  continuous : ∀ ω, Continuous fun t ↦ X t ω
  /-- The drift for the time `t` is integrable over `(0, t]` on every path. -/
  drift : ∀ t ≤ T, ∀ i ω, IntegrableOn (fun s ↦ b t s (X s ω) i) (Ioc 0 t) timeMeasure
  /-- The diffusion coefficient for the time `t` is an integrand of the local Itô integral on
  `[0, t]`. -/
  diffusion : ∀ t ≤ T, ∀ i j, PathwiseSquareIntegrable ℱ t fun s ω ↦ σ t s (X s ω) i j
  /-- The equation, for each time almost surely. -/
  equation : ∀ t, ∀ ht : t ≤ T, ∀ᵐ ω ∂μ, ∀ i,
    X t ω i = g t ω i + ∫ s in Ioc 0 t, b t s (X s ω) i ∂timeMeasure
      + ∑ j, localItoMod (hB.filtered j) (diffusion t ht i j) t ω

variable {hB : IsBrownianFamily B ℱ μ} {b : ℝ≥0 → ℝ≥0 → (ι → ℝ) → ι → ℝ}
  {σ : ℝ≥0 → ℝ≥0 → (ι → ℝ) → ι → J → ℝ} {T : ℝ≥0} {g g' : ℝ≥0 → Ω → ι → ℝ}
  {X Y : ℝ≥0 → Ω → ι → ℝ}

/-- A solution on `[0, T]` is one on each shorter interval. -/
theorem IsVolterraSolution.mono_horizon {t : ℝ≥0} (h : IsVolterraSolution hB b σ T g X)
    (ht : t ≤ T) : IsVolterraSolution hB b σ t g X where
  adapted := h.adapted
  continuous := h.continuous
  drift s hs := h.drift s (hs.trans ht)
  diffusion s hs := h.diffusion s (hs.trans ht)
  equation s hs := h.equation s (hs.trans ht)

/-- The forcing may be changed on a null set at each time. -/
theorem IsVolterraSolution.congr_forcing (h : IsVolterraSolution hB b σ T g X)
    (hg : ∀ t ≤ T, g t =ᵐ[μ] g' t) : IsVolterraSolution hB b σ T g' X where
  adapted := h.adapted
  continuous := h.continuous
  drift := h.drift
  diffusion := h.diffusion
  equation t ht := by
    filter_upwards [h.equation t ht, hg t ht] with ω h1 h2 i
    rw [h1 i, h2]

/-- A solution starts from the value of the forcing at zero, almost surely. -/
theorem IsVolterraSolution.zero_ae [Finite ι] (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsVolterraSolution hB b σ T g X) : X 0 =ᵐ[μ] g 0 :=
  ae_eq_start_of_equation (β := fun s ω ↦ b 0 s (X s ω)) (γ := fun s ω ↦ σ 0 s (X s ω)) hB hBc
    (h.diffusion 0 zero_le) ((h.equation 0 zero_le).mono fun _ h1 t ht ↦ by
      obtain rfl := le_zero_iff.1 ht
      exact h1)

/-- **For path-integrable coefficients a solution is a continuous adapted process that satisfies the
equation** at each time almost surely. The integrands are then admissible for every such process. -/
theorem isVolterraSolution_iff_of_pathIntegrableCoeff [Finite ι]
    (hc : ∀ t ≤ T, PathIntegrableCoeff (b t) (σ t) t) :
    IsVolterraSolution hB b σ T g X ↔ ∃ (hX : StronglyAdapted ℱ X)
      (hXc : ∀ ω, Continuous fun t ↦ X t ω), ∀ t, ∀ ht : t ≤ T, ∀ᵐ ω ∂μ, ∀ i,
        X t ω i = g t ω i + ∫ s in Ioc 0 t, b t s (X s ω) i ∂timeMeasure
          + ∑ j, localItoMod (hB.filtered j) ((hc t ht).pathwiseSquareIntegrable hX hXc i j) t ω :=
  ⟨fun h ↦ ⟨h.adapted, h.continuous, h.equation⟩, fun ⟨hX, hXc, h⟩ ↦
    ⟨hX, hXc, fun t ht i ω ↦ (hc t ht).drift (hXc ω) i,
      fun t ht ↦ (hc t ht).pathwiseSquareIntegrable hX hXc, h⟩⟩

/-- **A solution may be changed on a null set of paths**, and after the horizon: for path-integrable
coefficients a continuous adapted process that agrees with a solution on `[0, T]` almost surely is a
solution. -/
theorem IsVolterraSolution.congr [Finite ι] (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hc : ∀ t ≤ T, PathIntegrableCoeff (b t) (σ t) t) (hX : IsVolterraSolution hB b σ T g X)
    (hY : StronglyAdapted ℱ Y) (hYc : ∀ ω, Continuous fun t ↦ Y t ω)
    (h : ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω = X t ω) : IsVolterraSolution hB b σ T g Y := by
  refine (isVolterraSolution_iff_of_pathIntegrableCoeff hc).2 ⟨hY, hYc, fun t ht ↦ ?_⟩
  have h1 (i : ι) (j : J) := localItoMod_congr (hB.filtered j) (hBc j) (hX.diffusion t ht i j)
    ((hc t ht).pathwiseSquareIntegrable hY hYc i j) (h.mono fun ω hω ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [hω s (hs.2.trans ht)])
  filter_upwards [h, hX.equation t ht, ae_all_iff.2 fun i ↦ ae_all_iff.2 (h1 i)] with ω h2 h3 h4 i
  rw [h2 t ht, h3 i, Finset.sum_congr rfl fun j _ ↦ h4 i j t le_rfl]
  congr 2
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [h2 s (hs.2.trans ht)]

/-! ### The stochastic differential equation -/

/-- **Without the first time the equation is a stochastic differential equation.** If the
coefficients of a Volterra equation do not depend on the time `t` at which it is read, its solutions
on `[0, T]` with the forcing `g t = y` are the solutions of `dX = b(t, X) dt + σ(t, X) dB` from `y`.
Then the two sides of the equation have continuous paths, and the exceptional event does not depend
on the time. -/
theorem isVolterraSolution_const_iff [Finite ι] (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} {y : Ω → ι → ℝ} :
    IsVolterraSolution hB (fun _ ↦ b) (fun _ ↦ σ) T (fun _ ↦ y) X
      ↔ IsSDESolution hB b σ T y X := by
  refine ⟨fun h ↦ ⟨h.adapted, h.continuous, h.drift T le_rfl, h.diffusion T le_rfl, ?_⟩, fun h ↦
    ⟨h.adapted, h.continuous, fun t ht i ω ↦ (h.drift i ω).mono_set (Ioc_subset_Ioc_right ht),
      fun t ht i j ↦ (h.diffusion i j).mono_horizon ht, fun t ht ↦ ?_⟩⟩
  · have h1 (i : ι) : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω i = y ω i
        + ∫ s in Ioc 0 t, b s (X s ω) i ∂timeMeasure
        + ∑ j, localItoMod (hB.filtered j) (h.diffusion T le_rfl i j) t ω := by
      refine ae_forall_eq_of_continuousOn T
        (ae_of_all _ fun ω ↦ ((continuous_apply i).comp (h.continuous ω)).continuousOn) ?_
        fun t ht ↦ ?_
      · filter_upwards [ae_all_iff.2 fun j ↦
          localItoMod_continuousOn (hB.filtered j) (hBc j) (h.diffusion T le_rfl i j)] with ω h2
        exact (continuousOn_const.add (AdaptedDrift.continuousOn_setIntegral_Ioc
          (h.drift T le_rfl i ω))).add (continuousOn_finsetSum _ fun j _ ↦ h2 j)
      · filter_upwards [h.equation t ht, ae_all_iff.2 fun j ↦ localItoMod_eq_of_le_horizon
          (hB.filtered j) (hBc j) (h.diffusion t ht i j) (h.diffusion T le_rfl i j) ht] with ω h2 h3
        rw [h2 i, Finset.sum_congr rfl fun j _ ↦ h3 j t le_rfl]
    exact (ae_all_iff.2 h1).mono fun ω h t ht i ↦ h i t ht
  · filter_upwards [h.equation, ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      localItoMod_eq_of_le_horizon (hB.filtered j) (hBc j) ((h.diffusion i j).mono_horizon ht)
        (h.diffusion i j) ht] with ω h1 h2 i
    rw [h1 t ht i, Finset.sum_congr rfl fun j _ ↦ (h2 i j t le_rfl).symm]

end Solution

/-! ### Convolution kernels -/

section Convolution

/-- The coefficient `K(t - s) f(s, x)` of a convolution equation. The values of `f` may be vectors
or matrices. -/
def convCoeff {S E : Type*} [SMul ℝ E] (K : ℝ≥0 → ℝ) (f : ℝ≥0 → S → E) (t s : ℝ≥0) (x : S) : E :=
  K (t - s) • f s x

@[simp]
theorem convCoeff_one {S E : Type*} [MulAction ℝ E] (f : ℝ≥0 → S → E) :
    convCoeff 1 f = fun _ ↦ f := by
  funext t s x
  exact one_smul ℝ _

variable {Ω ι J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ}
  {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} {T : ℝ≥0}

/-- **With the kernel `K = 1` the convolution equation is the stochastic differential equation.** -/
theorem isVolterraSolution_convCoeff_one_iff [Finite ι]
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {y : Ω → ι → ℝ} {X : ℝ≥0 → Ω → ι → ℝ} :
    IsVolterraSolution hB (convCoeff 1 b) (convCoeff 1 σ) T (fun _ ↦ y) X
      ↔ IsSDESolution hB b σ T y X := by
  rw [convCoeff_one, convCoeff_one, isVolterraSolution_const_iff hBc]

/-- **The fractional kernel is square integrable**: `c t ^ (H - 1/2)` is in `L²(0, T]` for `0 < H`,
also when it is singular at zero. -/
theorem integrableOn_sq_rpow_kernel {H : ℝ} (hH : 0 < H) (c : ℝ) (T : ℝ≥0) :
    IntegrableOn (fun s : ℝ≥0 ↦ (c * (s : ℝ) ^ (H - 1 / 2)) ^ 2) (Ioc 0 T) timeMeasure := by
  have he := measurableEmbedding_nnrealCoe
  have h1 : IntegrableOn (fun x : ℝ ↦ x ^ (2 * H - 1)) (Ioc 0 (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have h2 : IntegrableOn (fun x : ℝ ↦ x ^ (2 * H - 1)) (Ioc 0 (T : ℝ))
      (Measure.map ((↑) : ℝ≥0 → ℝ) timeMeasure) := by
    rw [timeMeasure, he.map_comap]
    exact h1.mono_measure Measure.restrict_le_self
  have h3 := he.integrableOn_map_iff.1 h2
  have hp : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) T = Ioc 0 T := by
    ext x
    simp
  rw [hp] at h3
  refine IntegrableOn.congr_fun (Integrable.const_mul h3 (c ^ 2)) (fun s hs ↦ ?_) measurableSet_Ioc
  have hs0 : (0 : ℝ) < s := NNReal.coe_pos.2 hs.1
  change c ^ 2 * (s : ℝ) ^ (2 * H - 1) = (c * (s : ℝ) ^ (H - 1 / 2)) ^ 2
  rw [mul_pow, ← Real.rpow_natCast ((s : ℝ) ^ (H - 1 / 2)) 2, ← Real.rpow_mul hs0.le]
  congr 2
  push_cast
  ring

/-- **Kernels in `L²_loc` are admissible, one for each component.** Let `K` be measurable with each
component square integrable on `(0, T]`, and let `b` and `σ` be jointly measurable, and bounded on
bounded sets of states, uniformly on `[0, T]`. Then for each `t ≤ T` the coefficients
`Kᵢ(t - s) bᵢ(s, x)` and `Kᵢ(t - s) σᵢⱼ(s, x)` are path-integrable on `[0, t]`. The kernels may be
singular at zero. -/
theorem PathIntegrableCoeff.of_kernels [Fintype ι] {K : ℝ≥0 → ι → ℝ} (hKm : Measurable K)
    (hK : ∀ i, IntegrableOn (fun s ↦ K s i ^ 2) (Ioc 0 T) timeMeasure)
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ))
    (h : ∀ R : ℝ≥0, ∃ C : ℝ, ∀ t ≤ T, ∀ x, ‖x‖ ≤ R → ‖b t x‖ ≤ C ∧ ‖σ t x‖ ≤ C)
    {t : ℝ≥0} (ht : t ≤ T) :
    PathIntegrableCoeff (fun s x i ↦ K (t - s) i * b s x i)
      (fun s x i j ↦ K (t - s) i * σ s x i j) t := by
  have hKi (i : ι) : Measurable fun s ↦ K s i := (measurable_pi_apply i).comp hKm
  have hK' (i : ι) : MemLp (fun s ↦ K (t - s) i) 2 (timeMeasure.restrict (Ioc 0 t)) :=
    (((memLp_two_iff_integrable_sq (hKi i).aestronglyMeasurable).2 (hK i)).mono_measure
      (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht))).comp_measurePreserving
        (measurePreserving_sub_left_timeMeasure t)
  have hC {x : ℝ≥0 → ι → ℝ} (hx : Continuous x) :
      ∃ C : ℝ, ∀ s ∈ Ioc 0 t, ‖b s (x s)‖ ≤ C ∧ ‖σ s (x s)‖ ≤ C := by
    obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      hx.continuousOn
    obtain ⟨C, hC⟩ := h R.toNNReal
    exact ⟨C, fun s hs ↦ hC s (hs.2.trans ht) _
      ((hR s ⟨zero_le, hs.2.trans ht⟩).trans (Real.le_coe_toNNReal R))⟩
  -- an entry of a coefficient, times its kernel, is in `L²`
  have key (i : ι) {f : ℝ≥0 → (ι → ℝ) → ℝ} (hf : Measurable (Function.uncurry f))
      {x : ℝ≥0 → ι → ℝ} (hx : Continuous x) {C : ℝ} (hC : ∀ s ∈ Ioc 0 t, ‖f s (x s)‖ ≤ C) :
      MemLp (fun s ↦ K (t - s) i * f s (x s)) 2 (timeMeasure.restrict (Ioc 0 t)) := by
    refine (hK' i).of_le_mul (c := C) (((hKi i).comp (by fun_prop)).mul
      (hf.comp (measurable_id.prodMk hx.measurable))).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC s hs) (norm_nonneg _)
  have : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hsub : Measurable fun p : ℝ≥0 × (ι → ℝ) ↦ t - p.1 := by fun_prop
  refine ⟨measurable_pi_iff.2 fun i ↦ ((hKi i).comp hsub).mul ((measurable_pi_apply i).comp hb),
    measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ((hKi i).comp hsub).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hσ)),
    fun hx i ↦ ?_, fun hx i j ↦ ?_⟩
  · obtain ⟨C, hC⟩ := hC hx
    exact (key i (f := fun s x ↦ b s x i) ((measurable_pi_apply i).comp hb) hx fun s hs ↦
      (norm_le_pi_norm _ i).trans (hC s hs).1).integrable one_le_two
  · obtain ⟨C, hC⟩ := hC hx
    exact (key i (f := fun s x ↦ σ s x i j)
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hσ)) hx fun s hs ↦
        ((norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)).trans (hC s hs).2).integrable_sq

/-- **Kernels in `L²_loc` are admissible.** Let `K` be measurable and square integrable on
`(0, T]`, and let `b` and `σ` be jointly measurable, and bounded on bounded sets of states,
uniformly on `[0, T]`. Then for each `t ≤ T` the coefficients `K(t - s) b(s, x)` and
`K(t - s) σ(s, x)` are path-integrable on `[0, t]`. The kernel may be singular at zero. -/
theorem PathIntegrableCoeff.convCoeff [Fintype ι] {K : ℝ≥0 → ℝ} (hKm : Measurable K)
    (hK : IntegrableOn (fun s ↦ K s ^ 2) (Ioc 0 T) timeMeasure)
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ))
    (h : ∀ R : ℝ≥0, ∃ C : ℝ, ∀ t ≤ T, ∀ x, ‖x‖ ≤ R → ‖b t x‖ ≤ C ∧ ‖σ t x‖ ≤ C)
    {t : ℝ≥0} (ht : t ≤ T) :
    PathIntegrableCoeff (FilteredIto.convCoeff K b t) (FilteredIto.convCoeff K σ t) t :=
  .of_kernels (K := fun s _ ↦ K s) (measurable_pi_iff.2 fun _ ↦ hKm) (fun _ ↦ hK) hb hσ h ht

/-- **The convolution equation with a square-integrable kernel.** Let `K` be measurable and square
integrable on `(0, T]`, and let `b` and `σ` be jointly measurable, and bounded on bounded sets of
states, uniformly on `[0, T]`. A process solves the equation on `[0, T]` if and only if it is
adapted, has continuous paths and satisfies, for each `t ≤ T` almost surely,
`X t = g t + ∫₀ᵗ K(t - s) b(s, X s) ds + ∫₀ᵗ K(t - s) σ(s, X s) dB s`. -/
theorem isVolterraSolution_convCoeff_iff [Fintype ι] {K : ℝ≥0 → ℝ} (hKm : Measurable K)
    (hK : IntegrableOn (fun s ↦ K s ^ 2) (Ioc 0 T) timeMeasure)
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ))
    (h : ∀ R : ℝ≥0, ∃ C : ℝ, ∀ t ≤ T, ∀ x, ‖x‖ ≤ R → ‖b t x‖ ≤ C ∧ ‖σ t x‖ ≤ C)
    {g X : ℝ≥0 → Ω → ι → ℝ} :
    IsVolterraSolution hB (convCoeff K b) (convCoeff K σ) T g X ↔ ∃ (hX : StronglyAdapted ℱ X)
      (hXc : ∀ ω, Continuous fun t ↦ X t ω), ∀ t, ∀ ht : t ≤ T, ∀ᵐ ω ∂μ, ∀ i,
        X t ω i = g t ω i + ∫ s in Ioc 0 t, K (t - s) * b s (X s ω) i ∂timeMeasure
          + ∑ j, localItoMod (hB.filtered j) ((PathIntegrableCoeff.convCoeff hKm hK hb hσ h
              ht).pathwiseSquareIntegrable hX hXc i j) t ω :=
  isVolterraSolution_iff_of_pathIntegrableCoeff fun _ ht ↦ .convCoeff hKm hK hb hσ h ht

end Convolution

end MathFinLib.FilteredIto
