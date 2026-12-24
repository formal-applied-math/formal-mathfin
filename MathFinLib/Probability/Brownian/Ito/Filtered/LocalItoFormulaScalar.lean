/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.BrownianExpMoment
public import MathFinLib.Probability.Brownian.Ito.Filtered.FiniteMeanEnergy
public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableItoFormula

/-!
# Itô's formula with one state and one driver

Itô's formula with one state and one driver: the state `X = x + ∫ a ds + ∫ σ dB` with a random
start and continuous adapted coefficients, on a filtration with the `μ`-null sets at time zero, and
the case where the state is the Brownian motion itself, on any filtration for which `B` is a
Brownian motion.  The formula holds at all times of `[0, T]` at once.

## Main results

* `ito_formula_localState_scalar`
* `ito_formula_brownian_localItoMod`: Itô's formula for `f(t, B_t)` with `f` of class `C^{1,2}`,
  no growth condition and no condition on the filtration.
* `localItoMod_one`: the local integral of the constant `1` is `B_t - B_0`.
* `memLp_trimMeasureT_of_abs_le_exp`: a predictable integrand of exponential growth in `B` is
  square integrable.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.3.6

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

/-- **The scalar formula.** One state `X = x + ∫ a ds + ∫ σ dB` with a random start and continuous
adapted coefficients, and `f` with continuous `f_t`, `f_x`, `f_xx`:
`f(t,X_t) = f(0,x) + ∫₀ᵗ (f_t + f_x a + ½ f_xx σ²) ds + ∫₀ᵗ f_x σ dB`. -/
theorem ito_formula_localState_scalar (h0 : nullsAlg mΩ μ ≤ ℱ 0)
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
    (hg : PathwiseSquareIntegrable ℱ T g) :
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
    (HasC12On.of_scalar (U := Set.univ) (fun p _ ↦ hf_t p.1 p.2) (fun p _ ↦ hf_x p.1 p.2)
      (fun p _ ↦ hf_xx p.1 p.2) hfc.continuousOn hf_tc.continuousOn hf_xc.continuousOn
      hf_xxc.continuousOn) (g := fun _ _ ↦ g) (fun _ _ ↦ hg)
    (hgEq.mono fun ω h _ _ s hs ↦ h s hs)] with ω h t htT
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
    itoContinuousMod_modification hB T hB.measurable_eval hBc (oneKernel T) ht,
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
    (HasC12On.of_scalar (U := Set.univ) (fun p _ ↦ hf_t p.1 p.2) (fun p _ ↦ hf_x p.1 p.2)
      (fun p _ ↦ hf_xx p.1 p.2) hfc.continuousOn hf_tc.continuousOn hf_xc.continuousOn
      hf_xxc.continuousOn)
    (fun _ ↦ (hB.stronglyAdapted 0).measurable) (isStoppingTime_const ℱ T) (fun _ ↦ le_rfl) hX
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

end MathFinLib.FilteredIto.CommonIto
