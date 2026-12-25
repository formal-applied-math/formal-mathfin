/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.BrownianExpMoment
public import MathFinLib.Probability.Brownian.Ito.Filtered.FiniteMeanEnergy
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoHorizon
public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableItoFormula
public import MathFinLib.Probability.Martingales.Semimartingale.ElementaryIntegral

/-!
# Itô's formula with one state and one driver

Itô's formula with one state and one driver: the state `X = x + ∫ a ds + ∫ σ dB` with a random
start and continuous adapted coefficients, on a filtration with the `μ`-null sets at time zero, and
the case where the state is the Brownian motion itself, on any filtration for which `B` is a
Brownian motion.  With the local integral the formula holds at all times of `[0, T]` at once; with
the `L²` integral it holds at each time `t ≤ T`, outside a null set that may depend on `t`.

## Main results

* `ito_formula_localState_scalar`
* `ito_formula_brownian_localItoMod`: Itô's formula for `f(t, B_t)` with `f` of class `C^{1,2}`,
  no growth condition and no condition on the filtration.
* `ito_formula_brownian_contDiff`: the formula for `f` of class `C²`.
* `ito_formula_brownian_itoProcessCLM`: with `f_x` of exponential growth the stochastic term is the
  `L²` Itô integral.
* `ito_formula_localState_itoProcessCLM`: the same for `f_x(s,X_s) σ_s` in `L²`.
* `tendstoInMeasure_pathLeftSum_brownian`, `exists_tendstoInMeasure_pathLeftSum_brownian`: the
  left-point sums against `B` converge to the local integral, for an adapted integrand with
  continuous, or almost surely continuous, paths. The grids are dyadic.
* `tendstoInMeasure_riemannσ_localItoMod`: the same for the partitions of `[0, t]` into `n` equal
  steps.
* `localItoMod_one`: the local integral of the constant `1` is `B_t - B_0`.
* `memLp_trimMeasureT_of_abs_le_exp`: a predictable integrand of exponential growth in `B` is
  square integrable.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.3.6
* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], §IV.2
* [Y. F. Saporito, *Stochastic Processes*][Saporito], Chapter 7

## Tags

Itô formula, time-dependent, Brownian motion, MSC 60H05
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto.CommonIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable
  MathFinLib.FilteredIto.CommonClock MathFinLib.FilteredIto.CommonCovariation
  MathFinLib.FilteredIto.LocalIto MathFinLib.FilteredIto.CommonContinuous
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
variable {x : Ω → ℝ} {B a σ : ℝ≥0 → Ω → ℝ} {f f_t f_x f_xx : ℝ → ℝ → ℝ}

/-- Ordinary partial derivatives that are continuous everywhere give the class `C^{1,2}`. -/
private lemma hasC12On_univ
    (hf_t : ∀ t z, HasDerivAt (fun s ↦ f s z) (f_t t z) t)
    (hf_x : ∀ t z, HasDerivAt (fun u ↦ f t u) (f_x t z) z)
    (hf_xx : ∀ t z, HasDerivAt (fun u ↦ f_x t u) (f_xx t z) z)
    (hfc : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2)
    (hf_tc : Continuous fun p : ℝ × ℝ ↦ f_t p.1 p.2)
    (hf_xc : Continuous fun p : ℝ × ℝ ↦ f_x p.1 p.2)
    (hf_xxc : Continuous fun p : ℝ × ℝ ↦ f_xx p.1 p.2) :
    HasC12On (fun p : ℝ × (Unit → ℝ) ↦ f p.1 (p.2 ())) (fun p ↦ f_t p.1 (p.2 ()))
      (fun _ p ↦ f_x p.1 (p.2 ())) (fun _ _ p ↦ f_xx p.1 (p.2 ())) univ :=
  HasC12On.of_scalar (U := Set.univ) (fun p _ ↦ hf_t p.1 p.2) (fun p _ ↦ hf_x p.1 p.2)
    (fun p _ ↦ hf_xx p.1 p.2) hfc.continuousOn hf_tc.continuousOn hf_xc.continuousOn
    hf_xxc.continuousOn

/-- **The scalar formula.** One state `X = x + ∫ a ds + ∫ σ dB` with a random start and continuous
adapted coefficients, and `f` of class `C^{1,2}` with the derivatives `f_t`, `f_x`, `f_xx`
(`HasC12On`, which `HasC12On.of_scalar` gives from ordinary derivatives):
`f(t,X_t) = f(0,x) + ∫₀ᵗ (f_t + f_x a + ½ f_xx σ²) ds + ∫₀ᵗ f_x σ dB`. -/
theorem ito_formula_localState_scalar (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsFilteredPreBrownian B ℱ μ) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hx : Measurable[ℱ 0] x) (ha : StronglyAdapted ℱ a) (haCont : ∀ ω, Continuous fun t ↦ a t ω)
    (hσ : StronglyAdapted ℱ σ) (hσCont : ∀ ω, Continuous fun t ↦ σ t ω)
    (hf : HasC12On (fun p : ℝ × (Unit → ℝ) ↦ f p.1 (p.2 ())) (fun p ↦ f_t p.1 (p.2 ()))
      (fun _ p ↦ f_x p.1 (p.2 ())) (fun _ _ p ↦ f_xx p.1 (p.2 ())) univ)
    {g : ℝ≥0 → Ω → ℝ} (hg : PathwiseSquareIntegrable ℱ T g) :
    let X := localState (IsBrownianFamily.singleton hB) (fun _ : Unit ↦ x) (fun _ ↦ a)
      (T := T) (b := fun _ _ ↦ σ) (fun _ _ ↦ PathwiseSquareIntegrable.ofContinuous hσ hσCont) ()
    (∀ᵐ ω ∂μ, ∀ s ≤ T, g s ω = f_x s (X s ω) * σ s ω) →
      ∀ᵐ ω ∂μ, ∀ t ≤ T, f t (X t ω) = f 0 (x ω)
        + ∫ s in Set.Ioc 0 t, (f_t s (X s ω) + f_x s (X s ω) * a s ω
            + 1 / 2 * (f_xx s (X s ω) * σ s ω ^ 2)) ∂timeMeasure
        + localItoMod hB hg t ω := by
  intro X hgEq
  filter_upwards [ito_formula_localState_c12 (ι := Unit) (J := Unit) h0
    (IsBrownianFamily.singleton hB) (fun _ ↦ hBc) (y := fun _ ↦ x) (fun _ ↦ hx) (a := fun _ ↦ a)
    (fun _ ↦ ha) (fun _ ↦ haCont) (b := fun _ _ ↦ σ) (fun _ _ ↦ hσ) (fun _ _ ↦ hσCont)
    isOpen_univ (hf.mono (subset_univ _)) (g := fun _ _ ↦ g) (fun _ _ ↦ hg)
    (.of_forall fun _ _ _ ↦ mem_univ _) (hgEq.mono fun ω h _ _ s hs ↦ h s hs)] with ω h t htT
  simpa [pow_two, X] using h t htT

/-- **The local integral of the constant `1`** is the increment `B_t - B_0` of the driver, at
all times of `[0,T]` at once. -/
theorem localItoMod_one (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (h1 : PathwiseSquareIntegrable ℱ T fun _ _ ↦ (1 : ℝ)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod hB h1 t ω = B t ω - B 0 ω := by
  refine ae_forall_eq_of_continuousOn T (localItoMod_continuousOn hB hBc h1)
    (ae_of_all _ fun ω ↦ ((hBc ω).sub continuous_const).continuousOn) fun t ht ↦ ?_
  filter_upwards [localItoMod_eq_continuousMod hB hBc h1 (oneKernel T) (coeFn_oneKernel T),
    itoContinuousMod_modification hB T hBc (oneKernel T) ht,
    itoProcessCLM_oneKernel hB T t ht] with ω h₁ h₂ h₃
  rw [h₁ t ht, h₂, h₃]

/-- **Itô's formula for Brownian motion.** Let `B` be a Brownian motion of a filtration `ℱ` with
continuous paths, and `f` with continuous `f_t`, `f_x`, `f_xx`, with no growth condition. Then,
almost surely, at all `t ≤ T`,
`f(t,B_t) = f(0,B_0) + ∫₀ᵗ (f_t + ½ f_xx)(s,B_s) ds + ∫₀ᵗ f_x(s,B_s) dB_s`,
the last term being the local Itô integral of any predictable version `g` of `f_x(·,B)`. -/
theorem ito_formula_brownian_localItoMod (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hf_t : ∀ t z, HasDerivAt (fun s ↦ f s z) (f_t t z) t)
    (hf_x : ∀ t z, HasDerivAt (fun u ↦ f t u) (f_x t z) z)
    (hf_xx : ∀ t z, HasDerivAt (fun u ↦ f_x t u) (f_xx t z) z)
    (hfc : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2)
    (hf_tc : Continuous fun p : ℝ × ℝ ↦ f_t p.1 p.2)
    (hf_xc : Continuous fun p : ℝ × ℝ ↦ f_x p.1 p.2)
    (hf_xxc : Continuous fun p : ℝ × ℝ ↦ f_xx p.1 p.2) {g : ℝ≥0 → Ω → ℝ}
    (hg : PathwiseSquareIntegrable ℱ T g)
    (hgEq : ∀ᵐ ω ∂μ, ∀ s ≤ T, g s ω = f_x s (B s ω)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, f t (B t ω) = f 0 (B 0 ω)
      + ∫ s in Set.Ioc 0 t, (f_t s (B s ω) + 1 / 2 * f_xx s (B s ω)) ∂timeMeasure
      + localItoMod hB hg t ω := by
  have h1 : PathwiseSquareIntegrable ℱ T fun _ _ ↦ (1 : ℝ) :=
    PathwiseSquareIntegrable.ofContinuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ continuous_const)
  have hX : IsItoProcessUntil (IsBrownianFamily.singleton hB) T (fun _ ↦ T) (fun _ : Unit ↦ B 0)
      (fun _ _ _ ↦ 0) (fun _ _ _ _ ↦ 1) (fun _ ↦ B) := by
    refine ⟨fun _ ↦ hB.stronglyAdapted, fun _ ↦ hBc, fun _ ↦ IsStronglyPredictable.const,
      ae_of_all _ fun _ _ ↦ integrableOn_zero, fun _ _ ↦ h1, ?_⟩
    filter_upwards [localItoMod_one hB hBc h1] with ω h t ht _
    simp only [integral_zero, add_zero, Finset.univ_unique, Finset.sum_singleton]
    rw [show localItoMod ((IsBrownianFamily.singleton hB).filtered default) h1 t ω
      = B t ω - B 0 ω from h t ht]
    ring
  have hgEq' : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, g s ω = f_x s (B s ω) * 1 := by
    filter_upwards [hgEq] with ω h
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [h s hs.2, mul_one]
  filter_upwards [ito_formula_predictable (ι := Unit) (J := Unit) (IsBrownianFamily.singleton hB)
    (fun _ ↦ hBc) isOpen_univ
    (hasC12On_univ hf_t hf_x hf_xx hfc hf_tc hf_xc hf_xxc)
    (fun _ ↦ (hB.stronglyAdapted 0).measurable) (τ := fun _ ↦ T)
    (fun _ ↦ MeasurableSet.const _) (fun _ ↦ le_rfl) hX
    (g := fun _ _ ↦ g) (fun _ _ ↦ hg)
    (hgEq'.mono fun ω h ↦ h.mono fun s hs _ _ _ _ ↦ hs)] with ω h t ht
  simpa [itoDriftND] using h t ht fun _ _ ↦ Set.mem_univ _

/-- **Exponential growth gives square integrability.** A predictable integrand bounded by
`C e^{c|B_s|}` on `(0, T]`, with `B` pre-Brownian, is in `L²` of the predictable measure. -/
theorem memLp_trimMeasureT_of_abs_le_exp (hB : IsPreBrownianReal B μ) {g : ℝ≥0 → Ω → ℝ}
    (hg : IsStronglyPredictable ℱ g) {C c : ℝ}
    (hgC : ∀ s ∈ Set.Ioc 0 T, ∀ ω, |g s ω| ≤ C * Real.exp (c * |B s ω|)) :
    MemLp (Function.uncurry g) 2 (trimMeasureT (μ := μ) T ℱ) := by
  refine memLp_trimMeasureT_of_integral_sq_le hg
    (C := C ^ 2 * (2 * Real.exp ((2 * c) ^ 2 * T / 2))) fun s hs ↦ ?_
  have hle (ω : Ω) : g s ω ^ 2 ≤ C ^ 2 * Real.exp (2 * c * |B s ω|) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hgC s hs ω) 2
    rwa [sq_abs, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, ← mul_assoc] at h
  have hint := (integrable_exp_abs_eval hB s (2 * c)).const_mul (C ^ 2)
  have hg2 : Integrable (fun ω ↦ g s ω ^ 2) μ :=
    hint.mono' (((hg.mono ℱ.predictable_le_prod).comp_measurable
      measurable_prodMk_left).pow 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle ω)
  refine ⟨hg2, (integral_mono hg2 hint hle).trans ?_⟩
  rw [integral_const_mul]
  gcongr
  refine (integral_exp_abs_eval_le hB s (2 * c)).trans ?_
  gcongr
  exact hs.2

/-- A continuous function of time and of an adapted process with continuous paths is square
integrable in time on every path. -/
theorem pathwiseSquareIntegrable_comp (hBa : StronglyAdapted ℱ B)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {g : ℝ → ℝ → ℝ}
    (hg : Continuous fun p : ℝ × ℝ ↦ g p.1 p.2) (T : ℝ≥0) :
    PathwiseSquareIntegrable ℱ T fun s ω ↦ g s (B s ω) :=
  .ofContinuous (fun s ↦ hg.comp_stronglyMeasurable
      (stronglyMeasurable_const.prodMk (hBa s)))
    fun ω ↦ hg.comp (NNReal.continuous_coe.prodMk (hBc ω))

/-- **Itô's formula for a `C²` function of Brownian motion.** Almost surely, at all `t ≤ T`,
`f(B_t) = f(B_0) + ∫₀ᵗ f'(B_s) dB_s + ½ ∫₀ᵗ f''(B_s) ds`, with no bound on `f'` or `f''`. -/
theorem ito_formula_brownian_contDiff (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, f (B t ω) = f (B 0 ω)
      + localItoMod hB (pathwiseSquareIntegrable_comp hB.stronglyAdapted hBc
          (g := fun _ x ↦ deriv f x) ((hf.continuous_deriv one_le_two).comp continuous_snd) T) t ω
      + 1 / 2 * ∫ s in Set.Ioc 0 t, deriv (deriv f) (B s ω) ∂timeMeasure := by
  have hf' : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' (n := 1) (by rwa [one_add_one_eq_two])
  have hg := pathwiseSquareIntegrable_comp hB.stronglyAdapted hBc (g := fun _ x ↦ deriv f x)
    ((hf.continuous_deriv one_le_two).comp continuous_snd) T
  filter_upwards [ito_formula_brownian_localItoMod hB hBc (f := fun _ x ↦ f x)
    (f_t := fun _ _ ↦ 0) (f_x := fun _ x ↦ deriv f x) (f_xx := fun _ x ↦ deriv (deriv f) x)
    (fun _ _ ↦ hasDerivAt_const _ _)
    (fun _ x ↦ (hf.differentiable (by norm_num) x).hasDerivAt)
    (fun _ x ↦ (hf'.differentiable (by norm_num) x).hasDerivAt)
    (hf.continuous.comp continuous_snd) continuous_const (hf'.continuous.comp continuous_snd)
    ((hf'.continuous_deriv le_rfl).comp continuous_snd) hg (ae_of_all _ fun _ _ _ ↦ rfl)]
    with ω h t ht
  rw [h t ht]
  simp only [zero_add, integral_const_mul]
  ring

/-- **Itô's formula with the `L²` integral.** If `|f_x(s,x)| ≤ C e^{c|x|}` for `s ≤ T`, then
`f_x(·,B)` is in `L²` and at each `t ≤ T` the stochastic term is its `L²` Itô integral. -/
theorem ito_formula_brownian_itoProcessCLM (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hf_t : ∀ t z, HasDerivAt (fun s ↦ f s z) (f_t t z) t)
    (hf_x : ∀ t z, HasDerivAt (fun u ↦ f t u) (f_x t z) z)
    (hf_xx : ∀ t z, HasDerivAt (fun u ↦ f_x t u) (f_xx t z) z)
    (hfc : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2)
    (hf_tc : Continuous fun p : ℝ × ℝ ↦ f_t p.1 p.2)
    (hf_xc : Continuous fun p : ℝ × ℝ ↦ f_x p.1 p.2)
    (hf_xxc : Continuous fun p : ℝ × ℝ ↦ f_xx p.1 p.2) {C c : ℝ}
    (hgr : ∀ s ≤ T, ∀ x : ℝ, |f_x s x| ≤ C * Real.exp (c * |x|)) :
    ∃ gfx : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ),
      (⇑gfx =ᵐ[trimMeasureT (μ := μ) T ℱ] fun z ↦ f_x z.1 (B z.1 z.2)) ∧
      ∀ t ≤ T, (fun ω ↦ f t (B t ω) - f 0 (B 0 ω)) =ᵐ[μ] fun ω ↦
        FilteredIto.CommonProcessGeneral.itoProcessCLM hB T t gfx ω
        + ∫ s in Set.Ioc 0 t, (f_t s (B s ω) + 1 / 2 * f_xx s (B s ω)) ∂timeMeasure := by
  have hg := pathwiseSquareIntegrable_comp hB.stronglyAdapted hBc hf_xc T
  have h2 : MemLp (Function.uncurry fun (s : ℝ≥0) ω ↦ f_x s (B s ω)) 2
      (trimMeasureT (μ := μ) T ℱ) :=
    memLp_trimMeasureT_of_abs_le_exp hB.toIsPreBrownianReal hg.predictable
      fun s hs ω ↦ hgr s hs.2 _
  refine ⟨h2.toLp _, h2.coeFn_toLp, fun t ht ↦ ?_⟩
  filter_upwards [ito_formula_brownian_localItoMod hB hBc hf_t hf_x hf_xx hfc hf_tc hf_xc hf_xxc
    hg (ae_of_all _ fun _ _ _ ↦ rfl), localItoMod_ae_eq_itoProcessCLM hB hBc hg h2 ht] with ω h1 h3
  rw [h1 t ht, h3]
  ring

/-- **The scalar formula with the `L²` integral.** If a predictable `g` in `L²((0, T] × Ω)` equals
`f_x(s,X_s) σ_s` on `[0, T]`, then at each `t ≤ T` the stochastic term is its `L²` Itô integral. -/
theorem ito_formula_localState_itoProcessCLM (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsFilteredPreBrownian B ℱ μ) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hx : Measurable[ℱ 0] x) (ha : StronglyAdapted ℱ a) (haCont : ∀ ω, Continuous fun t ↦ a t ω)
    (hσ : StronglyAdapted ℱ σ) (hσCont : ∀ ω, Continuous fun t ↦ σ t ω)
    (hf_t : ∀ t z, HasDerivAt (fun s ↦ f s z) (f_t t z) t)
    (hf_x : ∀ t z, HasDerivAt (fun u ↦ f t u) (f_x t z) z)
    (hf_xx : ∀ t z, HasDerivAt (fun u ↦ f_x t u) (f_xx t z) z)
    (hfc : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2)
    (hf_tc : Continuous fun p : ℝ × ℝ ↦ f_t p.1 p.2)
    (hf_xc : Continuous fun p : ℝ × ℝ ↦ f_x p.1 p.2)
    (hf_xxc : Continuous fun p : ℝ × ℝ ↦ f_xx p.1 p.2) {g : ℝ≥0 → Ω → ℝ}
    (hg : PathwiseSquareIntegrable ℱ T g)
    (h2 : MemLp (Function.uncurry g) 2 (trimMeasureT (μ := μ) T ℱ)) :
    let X := localState (IsBrownianFamily.singleton hB) (fun _ : Unit ↦ x) (fun _ ↦ a)
      (T := T) (b := fun _ _ ↦ σ) (fun _ _ ↦ PathwiseSquareIntegrable.ofContinuous hσ hσCont) ()
    (∀ᵐ ω ∂μ, ∀ s ≤ T, g s ω = f_x s (X s ω) * σ s ω) →
      ∀ t ≤ T, (fun ω ↦ f t (X t ω)) =ᵐ[μ] fun ω ↦ f 0 (x ω)
        + ∫ s in Set.Ioc 0 t, (f_t s (X s ω) + f_x s (X s ω) * a s ω
            + 1 / 2 * (f_xx s (X s ω) * σ s ω ^ 2)) ∂timeMeasure
        + FilteredIto.CommonProcessGeneral.itoProcessCLM hB T t (h2.toLp _) ω := by
  intro X hgX t ht
  filter_upwards [ito_formula_localState_scalar h0 hB hBc hx ha haCont hσ hσCont
    (hasC12On_univ hf_t hf_x hf_xx hfc hf_tc hf_xc hf_xxc) hg hgX,
    localItoMod_ae_eq_itoProcessCLM hB hBc hg h2 ht] with ω h1 h3
  rw [h1 t ht, h3]

/-- **Left-point sums against Brownian motion.** For an adapted `σ` with continuous paths, not
necessarily bounded, the sums over the dyadic grids of `[0,T]`, stopped at `t ≤ T`, converge in
probability to the local Itô integral. -/
theorem tendstoInMeasure_pathLeftSum_brownian (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : StronglyAdapted ℱ σ)
    (hσc : ∀ ω, Continuous fun t ↦ σ t ω) (hσL : PathwiseSquareIntegrable ℱ T σ) (hT : 0 < T)
    {t : ℝ≥0} (ht : t ≤ T) :
    TendstoInMeasure μ (fun (m : ℕ) ω ↦ pathLeftSum (σ · ω) (B · ω)
        (fun i ↦ T * ((i : ℝ≥0) / 2 ^ m)) (m * 2 ^ m) t) atTop (localItoMod hB hσL t) := by
  have h1 : PathwiseSquareIntegrable ℱ T fun _ _ ↦ (1 : ℝ) :=
    .ofContinuous (fun _ ↦ stronglyMeasurable_const) fun _ ↦ continuous_const
  have hσ1 : PathwiseSquareIntegrable ℱ T fun s ω ↦ σ s ω * 1 :=
    .ofContinuous (fun s ↦ (hσ s).mul stronglyMeasurable_const)
      fun ω ↦ (hσc ω).mul continuous_const
  refine (tendstoInMeasure_pathLeftSum_localItoMod hB hBc hσ hσc (b := fun _ _ ↦ 1)
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const) h1 hσ1 hT ht).congr
    (fun m ↦ ?_) ?_
  · filter_upwards [localItoMod_one hB hBc h1] with ω h
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only
    rw [h _ ((min_le_right _ _).trans ht), h _ ((min_le_right _ _).trans ht)]
    ring
  · filter_upwards [localItoMod_congr hB hBc hσL hσ1
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ mul_one _)] with ω h
    exact h t ht

/-- **Riemann sums on equal steps.** For an adapted `σ` with continuous paths, not necessarily
bounded, the sums `∑ σ(tₖ) (B(tₖ₊₁) - B(tₖ))` over the partitions of `[0, t]` into `n` equal steps
converge in probability to the local Itô integral at `t ≤ T`. Clip `σ` to `[-N, N]`: for a bounded
integrand the sums converge in probability to the `L²` integral (`tendstoInMeasure_riemannσ`), and
on the event that `σ` stays in `[-N, N]` up to `t`, whose probability tends to one, neither the sums
nor the integral see the clipping. -/
theorem tendstoInMeasure_riemannσ_localItoMod (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : StronglyAdapted ℱ σ)
    (hσc : ∀ ω, Continuous fun t ↦ σ t ω) (hσL : PathwiseSquareIntegrable ℱ T σ) (hT : 0 < T)
    {t : ℝ≥0} (ht : t ≤ T) :
    TendstoInMeasure μ (fun n ↦ ItoIntegralRiemannBridge.riemannσ (B := B) σ t n) atTop
      (localItoMod hB hσL t) := by
  let θ (N : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := clampM N (σ s ω)
  have hθa (N : ℕ) : StronglyAdapted ℱ (θ N) := fun s ↦
    (continuous_clampM N).comp_stronglyMeasurable (hσ s)
  have hθc (N : ℕ) (ω : Ω) : Continuous fun s ↦ θ N s ω := (continuous_clampM N).comp (hσc ω)
  have hθb (N : ℕ) (s : ℝ≥0) (ω : Ω) : |θ N s ω| ≤ N := clampM_abs_le N.cast_nonneg _
  refine LocalisationInMeasure.tendstoInMeasure_of_eqOn
    (A := fun N : ℕ ↦ {ω | ∀ s ∈ Icc 0 t, |σ s ω| ≤ N})
    (LocalisationInMeasure.tendsto_measure_compl_abs_le_of_stronglyAdapted hσ hσc)
    (fun N ↦ ItoIntegralRiemannBridge.tendstoInMeasure_riemannσ hB (hθa N) (hθc N) (hθb N) t)
    (fun N n ω hω ↦ ItoIntegralRiemannBridge.riemannσ_congr
      (fun s hs ↦ (clampM_eq_self (hω s hs)).symm) n) fun N ↦ ?_
  have hθL : PathwiseSquareIntegrable ℱ T (θ N) := .ofContinuous (hθa N) (hθc N)
  have hm : MemLp (Function.uncurry (θ N)) 2 (trimMeasureT (μ := μ) t ℱ) :=
    memLp_uncurry_of_bdd_adapted_cont t (hθa N) (hθc N) (hθb N)
  -- on the event the two integrals are limits of the same sums on the dyadic grids
  have h1 := LocalisationInMeasure.ae_eq_of_tendstoInMeasure_of_eqOn
    (A := {ω | ∀ s ∈ Icc 0 t, |σ s ω| ≤ N})
    (tendstoInMeasure_pathLeftSum_brownian hB hBc hσ hσc hσL hT ht)
    (tendstoInMeasure_pathLeftSum_brownian hB hBc (hθa N) (hθc N) hθL hT ht)
    fun m ω hω ↦ pathLeftSum_congr (fun i j hij ↦ by gcongr)
      (fun s hs ↦ (clampM_eq_self (hω s ⟨zero_le, hs⟩)).symm) _
  filter_upwards [h1, localItoMod_eq_of_le_horizon hB hBc (hθL.mono_horizon ht) hθL ht,
    localItoMod_ae_eq_itoProcessCLM hB hBc (hθL.mono_horizon ht) hm le_rfl] with ω h2 h3 h4 hω
  rw [h2 hω, ← h3 t le_rfl, h4, FilteredIto.CommonProcessGeneral.itoProcessCLM_terminal_eq]
  rfl

/-- **Left-point sums of an integrand with almost surely continuous paths**, on a complete
filtration: an adapted `σ` is almost surely equal on `[0,T]` to an integrand `g` whose local
integral is predictable, has almost surely continuous paths on `[0,T]`, and is the limit in
probability of the sums of `σ` against `B`; for an adapted `b` with continuous paths the sums of `σ`
against `∫ b dB` converge to `∫ g b dB`. -/
theorem exists_tendstoInMeasure_pathLeftSum_brownian [ℱ.IsComplete μ]
    (hB : IsFilteredPreBrownian B ℱ μ) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hσ : StronglyAdapted ℱ σ)
    (hσc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ σ t ω) (Set.Icc 0 T))
    (hT : 0 < T) {t : ℝ≥0} (ht : t ≤ T) :
    ∃ g : ℝ≥0 → Ω → ℝ, ∃ hg : PathwiseSquareIntegrable ℱ T g,
      (∀ᵐ ω ∂μ, ∀ s ≤ T, σ s ω = g s ω) ∧
      IsStronglyPredictable ℱ (localItoMod hB hg) ∧
      (∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ localItoMod hB hg s ω) (Set.Icc 0 T)) ∧
      TendstoInMeasure μ (fun (m : ℕ) ω ↦ pathLeftSum (σ · ω) (B · ω)
        (fun i ↦ T * ((i : ℝ≥0) / 2 ^ m)) (m * 2 ^ m) t) atTop (localItoMod hB hg t) ∧
      ∀ b : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ b → (∀ ω, Continuous fun s ↦ b s ω) →
        ∀ (hbL : PathwiseSquareIntegrable ℱ T b)
          (h : PathwiseSquareIntegrable ℱ T fun s ω ↦ g s ω * b s ω),
          TendstoInMeasure μ (fun (m : ℕ) ω ↦ pathLeftSum (σ · ω) (localItoMod hB hbL · ω)
            (fun i ↦ T * ((i : ℝ≥0) / 2 ^ m)) (m * 2 ^ m) t) atTop (localItoMod hB h t) := by
  obtain ⟨g, hga, hgc, hge⟩ := exists_stronglyAdapted_forall_of_ae (P := μ) (𝓕 := ℱ)
    (A := fun s ↦ σ (min s T))
    (fun s ↦ (hσ (min s T)).mono (ℱ.mono (min_le_left _ _))) (p := Continuous) (c := fun _ ↦ 0)
    continuous_const (hσc.mono fun ω h ↦ h.comp_continuous
      (continuous_id.min continuous_const) fun s ↦ ⟨zero_le, min_le_right _ _⟩)
  have hg : PathwiseSquareIntegrable ℱ T g := .ofContinuous hga hgc
  have heq : ∀ᵐ ω ∂μ, ∀ s ≤ T, σ s ω = g s ω := hge.mono fun ω h s hs ↦ by
    rw [← h s, min_eq_left hs]
  refine ⟨g, hg, heq, localItoMod_isStronglyPredictable hB hBc hg,
    localItoMod_continuousOn hB hBc hg,
    (tendstoInMeasure_pathLeftSum_brownian hB hBc hga hgc hg hT ht).congr_left fun m ↦ ?_,
    fun b hb hbc hbL h ↦ (tendstoInMeasure_pathLeftSum_localItoMod hB hBc hga hgc hb hbc hbL h
      hT ht).congr_left fun m ↦ ?_⟩
  all_goals
    filter_upwards [heq] with ω h
    exact pathLeftSum_congr (fun i j hij ↦ by gcongr) (fun s hs ↦ (h s (hs.trans ht)).symm) _

end MathFinLib.FilteredIto.CommonIto
