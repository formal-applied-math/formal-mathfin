/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaTime

/-!
# Itô's formula with one state and one driver

The scalar cases of `ito_formula_localState_c12`: one state `X = x + ∫ a ds + ∫ σ dB` with a
random start and continuous adapted coefficients, and the case where the state is the Brownian
motion itself.  The filtration contains the `μ`-null sets at time zero.

## Main results

* `ito_formula_localState_scalar`
* `ito_formula_brownian_localItoMod`
* `localItoMod_one`: the local integral of the constant `1` is `B_t - B_0`.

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
  have hc {u : ℝ → ℝ → ℝ} (hu : Continuous fun p : ℝ × ℝ ↦ u p.1 p.2) :
      Continuous fun p : ℝ × (Unit → ℝ) ↦ u p.1 (p.2 ()) :=
    hu.comp (continuous_fst.prodMk ((continuous_apply ()).comp continuous_snd))
  have ht (p : ℝ × (Unit → ℝ)) : HasLineDerivAt ℝ (fun p : ℝ × (Unit → ℝ) ↦ f p.1 (p.2 ()))
      (f_t p.1 (p.2 ())) p (1, 0) := by
    have h : HasDerivAt (fun s ↦ f (p.1 + s) (p.2 ())) (f_t p.1 (p.2 ())) 0 :=
      HasDerivAt.comp_const_add p.1 0 (by rw [add_zero]; exact hf_t p.1 (p.2 ()))
    simpa [HasLineDerivAt] using h
  have hline {u u' : ℝ → ℝ → ℝ} (hu : ∀ t z, HasDerivAt (fun v ↦ u t v) (u' t z) z)
      (p : ℝ × (Unit → ℝ)) : HasLineDerivAt ℝ (fun p : ℝ × (Unit → ℝ) ↦ u p.1 (p.2 ()))
        (u' p.1 (p.2 ())) p (0, Pi.single () 1) := by
    have h : HasDerivAt (fun s ↦ u p.1 (p.2 () + s)) (u' p.1 (p.2 ())) 0 :=
      HasDerivAt.comp_const_add (p.2 ()) 0 (by rw [add_zero]; exact hu p.1 (p.2 ()))
    simpa [HasLineDerivAt] using h
  filter_upwards [ito_formula_localState_c12 (ι := Unit) (J := Unit) h0
    (IsBrownianFamily.singleton hB) (fun _ ↦ hBc) (y := fun _ ↦ x) (fun _ ↦ hx) (a := fun _ ↦ a)
    (fun _ ↦ ha) (fun _ ↦ haCont) (b := fun _ _ ↦ σ) (fun _ _ ↦ hσ) (fun _ _ ↦ hσCont)
    (f := fun p ↦ f p.1 (p.2 ())) (f_t := fun p ↦ f_t p.1 (p.2 ()))
    (f_x := fun _ p ↦ f_x p.1 (p.2 ())) (f_xx := fun _ _ p ↦ f_xx p.1 (p.2 ()))
    ht (fun _ ↦ hline hf_x) (fun _ _ ↦ hline hf_xx) (hc hfc) (hc hf_tc) (fun _ ↦ hc hf_xc)
    (fun _ _ ↦ hc hf_xxc) (g := fun _ _ ↦ g) (fun _ _ ↦ hg)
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

/-- **The Brownian case**, with the stochastic term identified: for `f` as in
`ito_formula_unrestricted`, the residual of that theorem is, on `[0,T]`, the local Itô integral
of `f_x(·,B)`. The filtration contains the null sets at time zero. -/
theorem ito_formula_brownian_localItoMod (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsFilteredPreBrownian B ℱ μ) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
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
  have hunit := localItoMod_one hB hBc h1
  have hB0 : Measurable[ℱ 0] (B 0) := (hB.stronglyAdapted 0).measurable
  have hstate : ∀ᵐ ω ∂μ, ∀ t ≤ T, localState (IsBrownianFamily.singleton hB)
      (fun _ : Unit ↦ B 0) (fun _ _ _ ↦ 0) (T := T) (b := fun _ _ _ _ ↦ 1) (fun _ _ ↦ h1) () t ω
        = B t ω := by
    filter_upwards [hunit] with ω h t ht
    simp only [localState, driftPath, integral_zero, add_zero, Finset.univ_unique,
      Finset.sum_singleton]
    rw [show localItoMod ((IsBrownianFamily.singleton hB).filtered default) h1 t ω
      = B t ω - B 0 ω from h t ht]
    ring
  have h := ito_formula_localState_scalar (T := T) (x := B 0) (a := fun _ _ ↦ 0)
    (σ := fun _ _ ↦ 1) h0 hB hBc hB0 (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const)
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const) hf_t hf_x hf_xx hfc hf_tc hf_xc
    hf_xxc hg
  filter_upwards [h (by
    filter_upwards [hgEq, hstate] with ω hg' hs s hsT
    rw [hg' s hsT, hs s hsT, mul_one]), hstate] with ω h hs t ht
  have hfin := h t ht
  rw [hs t ht] at hfin
  rw [hfin]
  refine congrArg (fun z ↦ f 0 (B 0 ω) + z + localItoMod hB hg t ω) ?_
  refine setIntegral_congr_fun measurableSet_Ioc fun s hsm ↦ ?_
  rw [hs s (hsm.2.trans ht)]
  ring

end MathFinLib.FilteredIto.CommonIto
