/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoGradient
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import BrownianMotion.Auxiliary.ConvergenceInMeasure
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Itô's formula in time and space for several Brownian drivers

For the state `Y = localState hB y a hL`, with continuous adapted coefficients and an initial
value known at time zero, and for `f(t,x)` with continuous `∂ₜf`, `∂ᵢf` and `∂ᵢ∂ₖf`, almost
surely at every `t ≤ T`

`f(t,Y_t) = f(0,y) + ∫₀ᵗ (∂ₜf + ∑ᵢ ∂ᵢf aᵢ + ½ ∑ᵢₖ ∂ᵢ∂ₖf ∑ₘ bᵢₘ bₖₘ) ds + ∑ᵢⱼ ∫₀ᵗ ∂ᵢf bᵢⱼ dBʲ`,

with all derivatives at `(s, Y_s)` and the stochastic integrals taken as `localItoMod`.  The
initial σ-algebra of the filtration is assumed to contain the `μ`-null sets.  The `C²` case follows
from the time-homogeneous formula with one more coordinate, of drift one and no noise.  The
`C^{1,2}` case follows by mollification: the drift converges path by path and the stochastic term
converges in probability.

Compared with the Itô formulas on the natural filtration of one Brownian motion (such as
`ito_formula_unrestricted` and `ito_formula_adapted_unbounded_process`), these ask for the null
sets at time zero and for coefficients with continuous paths, and write the stochastic term with
`localItoMod` instead of an `L²` Itô integral.  They allow a random start and several drivers.

## Main results

* `ito_formula_localState_time_contDiff`
* `ito_formula_localState_c12`
* `exists_isLocalMartingale_of_localState_time_drift_eq_zero`
* `ito_formula_localState_scalar`, `ito_formula_brownian_localItoMod`: one state and one driver,
  and the case where the state is the Brownian motion.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.3.6

## Tags

Itô formula, time-dependent, local martingale, mollification, MSC 60H05, MSC 60G44
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto.CommonIto

open MeasureTheory ProbabilityTheory Filter Topology Set ContinuousLinearMap Metric
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable
  MathFinLib.FilteredIto.CommonStopping MathFinLib.FilteredIto.CommonClock
  MathFinLib.FilteredIto.CommonCovariation MathFinLib.FilteredIto.LocalIto
  MathFinLib.FilteredIto.CommonContinuous
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal Topology Convolution

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

private lemma localItoMod_eq_zero {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (h : PathwiseSquareIntegrable ℱ T fun _ _ ↦ (0 : ℝ)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod hB h t ω = 0 := by
  filter_upwards [localItoMod_eq_continuousMod hB hBc h 0 (Lp.coeFn_zero _ _ _),
    itoContinuousMod_zero_kernel hB hBc T] with ω h₁ h₂ t ht
  exact (h₁ t ht).trans (h₂ t ht)

variable {ι J : Type*} [Fintype J] [Fintype ι] [DecidableEq ι] {B : J → ℝ≥0 → Ω → ℝ}
  {y : ι → Ω → ℝ} {a : ι → ℝ≥0 → Ω → ℝ} {b : ι → J → ℝ≥0 → Ω → ℝ}

/-- **Itô's formula in time and space, `C²` test.** The formula holds for every predictable family
of finite pathwise energy agreeing almost surely with `∂ᵢf(s,Y_s) bᵢⱼ`;
`exists_gradient_localState` provides one. -/
theorem ito_formula_localState_time_contDiff (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : ∀ i, Measurable[ℱ 0] (y i))
    (ha : ∀ i, StronglyAdapted ℱ (a i)) (haCont : ∀ i ω, Continuous fun t ↦ a i t ω)
    (hb : ∀ i j, StronglyAdapted ℱ (b i j)) (hbCont : ∀ i j ω, Continuous fun t ↦ b i j t ω)
    {f : ℝ × (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) {g : ι → J → ℝ≥0 → Ω → ℝ}
    (hg : ∀ i j, PathwiseSquareIntegrable ℱ T (g i j)) :
    let hL : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j) :=
      fun i j ↦ PathwiseSquareIntegrable.ofContinuous (hb i j) (hbCont i j)
    let Y := localState hB y a hL
    (∀ᵐ ω ∂μ, ∀ i j, ∀ s ≤ T, g i j s ω =
      fderiv ℝ f ((s : ℝ), fun k ↦ Y k s ω) (0, Pi.single i 1) * b i j s ω) →
      ∀ᵐ ω ∂μ, ∀ t ≤ T, f ((t : ℝ), fun i ↦ Y i t ω) = f (0, fun i ↦ y i ω)
        + ∫ s in Set.Ioc 0 t, (fderiv ℝ f ((s : ℝ), fun k ↦ Y k s ω) (1, 0)
          + ∑ i, fderiv ℝ f ((s : ℝ), fun k ↦ Y k s ω) (0, Pi.single i 1) * a i s ω
          + (1 / 2) * ∑ i, ∑ k, fderiv ℝ (fderiv ℝ f) ((s : ℝ), fun k ↦ Y k s ω)
              (0, Pi.single i 1) (0, Pi.single k 1) * ∑ m, b i m s ω * b k m s ω) ∂timeMeasure
        + ∑ i, ∑ j, localItoMod (hB.filtered j) (hg i j) t ω := by
  intro hL Y hgEq
  -- adjoin the clock as a coordinate with drift one and no noise
  let y' : Option ι → Ω → ℝ := fun o ↦ o.elim (fun _ ↦ 0) y
  let a' : Option ι → ℝ≥0 → Ω → ℝ := fun o ↦ o.elim (fun _ _ ↦ 1) a
  let b' : Option ι → J → ℝ≥0 → Ω → ℝ := fun o ↦ o.elim (fun _ _ _ ↦ 0) b
  let g' : Option ι → J → ℝ≥0 → Ω → ℝ := fun o ↦ o.elim (fun _ _ _ ↦ 0) g
  have hy' : ∀ o, Measurable[ℱ 0] (y' o) := Option.rec measurable_const hy
  have ha' : ∀ o, StronglyAdapted ℱ (a' o) :=
    Option.rec (fun _ ↦ stronglyMeasurable_const) ha
  have haC' : ∀ o ω, Continuous fun t ↦ a' o t ω := Option.rec (fun _ ↦ continuous_const) haCont
  have hb' : ∀ o j, StronglyAdapted ℱ (b' o j) :=
    Option.rec (fun _ _ ↦ stronglyMeasurable_const) hb
  have hbC' : ∀ o j ω, Continuous fun t ↦ b' o j t ω :=
    Option.rec (fun _ _ ↦ continuous_const) hbCont
  have hzero : PathwiseSquareIntegrable ℱ T fun _ _ ↦ (0 : ℝ) :=
    PathwiseSquareIntegrable.ofContinuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ continuous_const)
  have hg' : ∀ o j, PathwiseSquareIntegrable ℱ T (g' o j) := Option.rec (fun _ ↦ hzero) hg
  let P : (Option ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) :=
    (proj none).prod (.pi fun i ↦ proj (some i))
  have hPnone : P (Pi.single none 1) = (1, 0) := by
    refine Prod.ext (by simp [P]) (funext fun i ↦ ?_)
    simp [P]
  have hPsome (i : ι) : P (Pi.single (some i) 1) = (0, Pi.single i 1) := by
    refine Prod.ext (by simp [P]) (funext fun k ↦ ?_)
    simp [P, Pi.single_apply]
  have hF : ContDiff ℝ 2 (f ∘ P) := hf.comp P.contDiff
  have hd1 (x : Option ι → ℝ) : fderiv ℝ (f ∘ P) x = (fderiv ℝ f (P x)).comp P :=
    (((hf.differentiable two_ne_zero) (P x)).hasFDerivAt.comp x P.hasFDerivAt).fderiv
  have hd2 (x : Option ι → ℝ) (u v : Option ι → ℝ) :
      fderiv ℝ (fderiv ℝ (f ∘ P)) x u v = fderiv ℝ (fderiv ℝ f) (P x) (P u) (P v) := by
    have h1 : Differentiable ℝ (fderiv ℝ f) :=
      (hf.fderiv_right one_add_one_eq_two.le).differentiable one_ne_zero
    have h := ((compL ℝ (Option ι → ℝ) (ℝ × (ι → ℝ)) ℝ).flip P).hasFDerivAt.comp x
      ((h1 (P x)).hasFDerivAt.comp x P.hasFDerivAt)
    rw [show fderiv ℝ (f ∘ P) = fun x ↦ (fderiv ℝ f (P x)).comp P from funext hd1]
    exact DFunLike.congr_fun (DFunLike.congr_fun h.fderiv u) v
  let hL' : ∀ o j, PathwiseSquareIntegrable ℱ T (b' o j) :=
    fun o j ↦ PathwiseSquareIntegrable.ofContinuous (hb' o j) (hbC' o j)
  let Y' := localState hB y' a' hL'
  have hsome (i : ι) (t : ℝ≥0) (ω : Ω) : Y' (some i) t ω = Y i t ω := rfl
  have hclock : ∀ᵐ ω ∂μ, ∀ t ≤ T, Y' none t ω = t := by
    filter_upwards [ae_all_iff.mpr fun j ↦
      localItoMod_eq_zero (hB.filtered j) (hBc j) (hL' none j)] with ω h t ht
    change 0 + driftPath (fun _ _ ↦ (1 : ℝ)) t ω + ∑ j, localItoMod _ (hL' none j) t ω = t
    have hz : ∑ j, localItoMod (hB.filtered j) (hL' none j) t ω = 0 :=
      Finset.sum_eq_zero fun j _ ↦ h j t ht
    rw [hz]
    simp [driftPath, Measure.real, timeMeasure_Ioc]
  have hP : ∀ᵐ ω ∂μ, ∀ t ≤ T, P (fun o ↦ Y' o t ω) = ((t : ℝ), fun i ↦ Y i t ω) := by
    filter_upwards [hclock] with ω h t ht
    exact Prod.ext (h t ht) rfl
  have hgEq' : ∀ᵐ ω ∂μ, ∀ o j, ∀ s ≤ T,
      g' o j s ω = pd (f ∘ P) o (fun k ↦ Y' k s ω) * b' o j s ω := by
    filter_upwards [hgEq, hP] with ω h hp o j s hs
    cases o with
    | none => exact (mul_zero _).symm
    | some i =>
      change g i j s ω = fderiv ℝ (f ∘ P) (fun k ↦ Y' k s ω) (Pi.single (some i) 1) * b i j s ω
      rw [hd1, ContinuousLinearMap.comp_apply, hPsome, hp s hs]
      exact h i j s hs
  filter_upwards [ito_formula_localState_gradient h0 hB hBc hy' ha' haC' hb' hbC' hF hg' hgEq',
    hP, ae_all_iff.mpr fun j ↦ localItoMod_eq_zero (hB.filtered j) (hBc j) hzero]
    with ω h hp hz t ht
  have hinit : P (fun o ↦ y' o ω) = (0, fun i ↦ y i ω) := rfl
  have hfinal := h t ht
  change f (P fun o ↦ Y' o t ω) = f (P fun o ↦ y' o ω) + _ + _ at hfinal
  rw [hp t ht, hinit] at hfinal
  refine hfinal.trans (congrArg₂ (· + ·) (congrArg (f (0, fun i ↦ y i ω) + ·) ?_) ?_)
  · refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs' := hp s (hs.2.trans ht)
    simp only [pd, pd2, hd1, hd2, ContinuousLinearMap.comp_apply, Fintype.sum_option, hPnone,
      hPsome]
    rw [hs']
    simp [a', b']
  · rw [Fintype.sum_option, Finset.sum_eq_zero fun j _ ↦
      show localItoMod (hB.filtered j) (hg' none j) t ω = 0 from hz j t ht, zero_add]
    rfl

/-- **Itô's formula in time and space, `C^{1,2}` test.** `f_t`, `f_x i` and `f_xx i k` are the
continuous derivatives of `f` along the time direction, the `i`-th coordinate, and of `f_x i`
along the `k`-th coordinate. The formula holds for every predictable family of finite pathwise
energy agreeing almost surely with `f_x i (s,Y_s) bᵢⱼ`; `exists_gradient_localState` provides
one. -/
theorem ito_formula_localState_c12 (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : ∀ i, Measurable[ℱ 0] (y i))
    (ha : ∀ i, StronglyAdapted ℱ (a i)) (haCont : ∀ i ω, Continuous fun t ↦ a i t ω)
    (hb : ∀ i j, StronglyAdapted ℱ (b i j)) (hbCont : ∀ i j ω, Continuous fun t ↦ b i j t ω)
    {f f_t : ℝ × (ι → ℝ) → ℝ} {f_x : ι → ℝ × (ι → ℝ) → ℝ} {f_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}
    (hf_t : ∀ p, HasLineDerivAt ℝ f (f_t p) p (1, 0))
    (hf_x : ∀ i p, HasLineDerivAt ℝ f (f_x i p) p (0, Pi.single i 1))
    (hf_xx : ∀ i k p, HasLineDerivAt ℝ (f_x i) (f_xx i k p) p (0, Pi.single k 1))
    (hfc : Continuous f) (hf_tc : Continuous f_t) (hf_xc : ∀ i, Continuous (f_x i))
    (hf_xxc : ∀ i k, Continuous (f_xx i k)) {g : ι → J → ℝ≥0 → Ω → ℝ}
    (hg : ∀ i j, PathwiseSquareIntegrable ℱ T (g i j)) :
    let hL : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j) :=
      fun i j ↦ PathwiseSquareIntegrable.ofContinuous (hb i j) (hbCont i j)
    let Y := localState hB y a hL
    (∀ᵐ ω ∂μ, ∀ i j, ∀ s ≤ T, g i j s ω = f_x i ((s : ℝ), fun k ↦ Y k s ω) * b i j s ω) →
      ∀ᵐ ω ∂μ, ∀ t ≤ T, f ((t : ℝ), fun i ↦ Y i t ω) = f (0, fun i ↦ y i ω)
        + ∫ s in Set.Ioc 0 t, (f_t ((s : ℝ), fun k ↦ Y k s ω)
          + ∑ i, f_x i ((s : ℝ), fun k ↦ Y k s ω) * a i s ω
          + (1 / 2) * ∑ i, ∑ k, f_xx i k ((s : ℝ), fun k ↦ Y k s ω)
              * ∑ m, b i m s ω * b k m s ω) ∂timeMeasure
        + ∑ i, ∑ j, localItoMod (hB.filtered j) (hg i j) t ω := by
  intro hL Y hgEq
  -- a version of the state with every path continuous, and its gradient integrands
  have hY (i : ι) : ContProcess ℱ μ T (Y i) := localState_contProcess hB hBc hy ha haCont hL i
  choose Z hZa hZc hZ using fun i ↦ exists_continuous_version (T := T) (μ := μ) h0
    (X := Y i) (fun t ↦ ((hY i).adapted t).stronglyMeasurable) (hY i).cont
  let z (s : ℝ≥0) (ω : Ω) : ℝ × (ι → ℝ) := ((s : ℝ), fun k ↦ Z k s ω)
  have hzc (ω : Ω) : Continuous fun s ↦ z s ω :=
    NNReal.continuous_coe.prodMk (continuous_pi fun k ↦ hZc k ω)
  have hPSI {u : ℝ × (ι → ℝ) → ℝ} (hu : Continuous u) (i : ι) (j : J) :
      PathwiseSquareIntegrable ℱ T (fun s ω ↦ u (z s ω) * b i j s ω) := by
    refine PathwiseSquareIntegrable.ofContinuous (fun s ↦ ?_)
      (fun ω ↦ (hu.comp (hzc ω)).mul (hbCont i j ω))
    let : MeasurableSpace Ω := ℱ s
    exact (hu.measurable.comp (measurable_const.prodMk (Measurable.of_eval fun k ↦
      (hZa k s).measurable))).stronglyMeasurable.mul (hb i j s)
  -- mollification
  let φ (n : ℕ) : ContDiffBump (0 : ℝ × (ι → ℝ)) :=
    ⟨1 / (2 * (n + 1)), 1 / (n + 1), by positivity,
      one_div_lt_one_div_of_lt (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  let ν : Measure (ℝ × (ι → ℝ)) := Measure.addHaar
  let ρ (n : ℕ) : ℝ × (ι → ℝ) → ℝ := (φ n).normed ν
  let mol (n : ℕ) (u : ℝ × (ι → ℝ) → ℝ) : ℝ × (ι → ℝ) → ℝ := ρ n ⋆[lsmul ℝ ℝ, ν] u
  have hrOut : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim {u : ℝ × (ι → ℝ) → ℝ} (hu : Continuous u) (p : ℝ × (ι → ℝ)) :
      Tendsto (fun n ↦ mol n u p) atTop (𝓝 (u p)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous hrOut hu p
  have hsmooth (n : ℕ) {u : ℝ × (ι → ℝ) → ℝ} (hu : Continuous u) : ContDiff ℝ 2 (mol n u) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed
      hu.locallyIntegrable
  -- mollification commutes with the derivative along a direction
  have hderiv (n : ℕ) {u u' : ℝ × (ι → ℝ) → ℝ} (hu : Continuous u) (hu' : Continuous u')
      (e : ℝ × (ι → ℝ)) (hd : ∀ p, HasLineDerivAt ℝ u (u' p) p e) (p : ℝ × (ι → ℝ)) :
      fderiv ℝ (mol n u) p e = mol n u' p := by
    have hρ : Continuous (ρ n) := (φ n).continuous_normed
    have hρs : HasCompactSupport (ρ n) := (φ n).hasCompactSupport_normed
    have hline (q : ℝ × (ι → ℝ)) (h : ℝ) :
        HasDerivAt (fun r : ℝ ↦ u (q + r • e)) (u' (q + h • e)) h := by
      have h1 : HasDerivAt (fun r : ℝ ↦ u (q + h • e + r • e)) (u' (q + h • e)) (h - h) := by
        rw [sub_self]
        exact hd (q + h • e)
      convert h1.comp_sub_const h h using 2 with r
      rw [add_assoc, ← add_smul, add_sub_cancel]
    obtain ⟨M, hM⟩ := ((hρs.isCompact.prod (isCompact_closedBall (0 : ℝ) 1)).image
      (f := fun w : (ℝ × (ι → ℝ)) × ℝ ↦ p - w.1 + w.2 • e)
      (by fun_prop)).exists_bound_of_continuousOn hu'.continuousOn
    have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
      (F := fun h w ↦ ρ n w * u (p - w + h • e))
      (F' := fun h w ↦ ρ n w * u' (p - w + h • e)) (x₀ := 0)
      (bound := fun w ↦ ‖ρ n w‖ * M) (ball_mem_nhds 0 one_pos)
      (Eventually.of_forall fun h ↦ (hρ.mul (hu.comp (by fun_prop))).aestronglyMeasurable)
      ((hρ.mul (hu.comp (by fun_prop))).integrable_of_hasCompactSupport hρs.mul_right)
      (hρ.mul (hu'.comp (by fun_prop))).aestronglyMeasurable
      (ae_of_all _ fun w h hh ↦ by
        by_cases hw : w ∈ tsupport (ρ n)
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hM _ ⟨(w, h), ⟨hw, ball_subset_closedBall hh⟩, rfl⟩)
            (norm_nonneg _)
        · simp [image_eq_zero_of_notMem_tsupport hw])
      ((hρ.norm.integrable_of_hasCompactSupport hρs.norm).mul_const M)
      (ae_of_all _ fun w h _ ↦ (hline (p - w) h).const_mul (ρ n w))).2
    have hmol (h : ℝ) : mol n u (p + h • e) = ∫ w, ρ n w * u (p - w + h • e) ∂ν := by
      simp only [mol, convolution_def, lsmul_apply, smul_eq_mul, sub_add_eq_add_sub]
    have h1 : HasLineDerivAt ℝ (mol n u) (mol n u' p) p e := by
      have h2 : mol n u' p = ∫ w, ρ n w * u' (p - w + (0 : ℝ) • e) ∂ν := by
        simp only [mol, convolution_def, lsmul_apply, smul_eq_mul, zero_smul, add_zero]
      rw [h2]
      change HasDerivAt (fun h : ℝ ↦ mol n u (p + h • e)) _ 0
      exact key.congr_of_eventuallyEq (Eventually.of_forall fun h ↦ hmol h)
    exact ((((hsmooth n hu).differentiable two_ne_zero) p).hasFDerivAt.hasLineDerivAt e).unique h1
  have hx (n : ℕ) (i : ι) (p : ℝ × (ι → ℝ)) :
      fderiv ℝ (mol n f) p (0, Pi.single i 1) = mol n (f_x i) p :=
    hderiv n hfc (hf_xc i) _ (hf_x i) p
  have ht' (n : ℕ) (p : ℝ × (ι → ℝ)) : fderiv ℝ (mol n f) p (1, 0) = mol n f_t p :=
    hderiv n hfc hf_tc _ hf_t p
  have hxx (n : ℕ) (i k : ι) (p : ℝ × (ι → ℝ)) :
      fderiv ℝ (fderiv ℝ (mol n f)) p (0, Pi.single i 1) (0, Pi.single k 1)
        = mol n (f_xx i k) p := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ (mol n f)) p :=
      ((hsmooth n hfc).fderiv_right one_add_one_eq_two.le).differentiable one_ne_zero p
    have h2 := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), Pi.single i (1 : ℝ))).hasFDerivAt.comp p
      h1.hasFDerivAt
    have h3 : fderiv ℝ (mol n (f_x i)) p (0, Pi.single k 1) = mol n (f_xx i k) p :=
      hderiv n (hf_xc i) (hf_xxc i k) _ (hf_xx i k) p
    have hsymm : IsSymmSndFDerivAt ℝ (mol n f) p :=
      (hsmooth n hfc).contDiffAt.isSymmSndFDerivAt (by simp)
    rw [hsymm.eq, ← h3, show mol n (f_x i)
      = ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), Pi.single i (1 : ℝ)) ∘ fderiv ℝ (mol n f)
        from funext fun q ↦ (hx n i q).symm, h2.fderiv]
    rfl
  -- uniform bound on compacts
  have hbdd {u : ℝ × (ι → ℝ) → ℝ} (hu : Continuous u) {K : Set (ℝ × (ι → ℝ))}
      (hK : IsCompact K) : ∃ C, 0 ≤ C ∧ ∀ n, ∀ p ∈ K, |mol n u p| ≤ C := by
    obtain ⟨C, hC⟩ := (hK.cthickening (r := 1)).exists_bound_of_continuousOn hu.continuousOn
    refine ⟨3 * |C|, by positivity, fun n p hp ↦ ?_⟩
    have hmem {q : ℝ × (ι → ℝ)} (hq : dist q p ≤ 1) : |u q| ≤ |C| :=
      (hC q (mem_cthickening_of_dist_le q p 1 K hp hq)).trans (le_abs_self C)
    have h := (φ n).dist_normed_convolution_le (μ := ν) (g := u) (x₀ := p) (ε := 2 * |C|)
      hu.aestronglyMeasurable fun q hq ↦ by
        have hq1 : dist q p ≤ 1 := by
          refine (mem_ball.mp hq).le.trans ?_
          change 1 / ((n : ℝ) + 1) ≤ 1
          rw [div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [Real.dist_eq, two_mul]
        exact (abs_sub _ _).trans (add_le_add (hmem hq1)
          (hmem (by rw [dist_self]; exact zero_le_one)))
    rw [Real.dist_eq] at h
    have h' := hmem (q := p) (by rw [dist_self]; exact zero_le_one)
    have htri := abs_add_le (mol n u p - u p) (u p)
    rw [sub_add_cancel] at htri
    exact htri.trans (by linarith [show |mol n u p - u p| ≤ 2 * |C| from h])
  -- the formula for the mollified functions
  have hIto (n : ℕ) := ito_formula_localState_time_contDiff h0 hB hBc hy ha haCont hb hbCont
    (hsmooth n hfc) (g := fun i j s ω ↦ mol n (f_x i) (z s ω) * b i j s ω)
    (fun i j ↦ hPSI (hsmooth n (hf_xc i)).continuous i j) (by
      filter_upwards [ae_all_iff.mpr hZ] with ω h i j s hs
      rw [hx]
      simp only [z, fun k ↦ h k s hs]
      rfl)
  -- the stochastic terms converge in probability
  obtain ⟨τ, hτ, hτle, hτE, hτT⟩ := exists_isStop_abs_le (ℱ := ℱ)
    (E := fun s ω ↦ ‖fun k ↦ Z k s ω‖ + ∑ i, ∑ j, |b i j s ω|)
    (fun s ↦ by
      let : MeasurableSpace Ω := ℱ s
      exact ((Measurable.of_eval fun k ↦ (hZa k s).measurable).norm.add
        (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
          continuous_abs.measurable.comp (hb i j s).measurable)).stronglyMeasurable)
    (fun ω ↦ (continuous_pi fun k ↦ hZc k ω).norm.add
      (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (hbCont i j ω).abs)) T
  have hstoch (i : ι) (j : J) {t : ℝ≥0} (ht : t ≤ T) :
      TendstoInMeasure μ (fun n ↦ localItoMod (hB.filtered j)
        (hPSI (hsmooth n (hf_xc i)).continuous i j) t) atTop
        (localItoMod (hB.filtered j) (hPSI (hf_xc i) i j) t) := by
    refine tendstoInMeasure_localItoMod (hB.filtered j) (hBc j) _ _ hτ hτle
      (ae_of_all _ hτT) (fun N ↦ ?_) (fun s ω _ _ ↦ (hlim (hf_xc i) (z s ω)).mul_const _) ht
    obtain ⟨C, hC0, hC⟩ := hbdd (hf_xc i)
      ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod (isCompact_closedBall (0 : ι → ℝ) N))
    refine ⟨C * N, fun n s ω hs0 hsτ ↦ ?_⟩
    have hE := (le_abs_self _).trans (hτE N ω s hs0 hsτ)
    have hsum : 0 ≤ ∑ i, ∑ j, |b i j s ω| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hbij : |b i j s ω| ≤ ∑ i, ∑ j, |b i j s ω| :=
      (Finset.single_le_sum (f := fun j ↦ |b i j s ω|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j, |b i j s ω|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
    have hz : z s ω ∈ Set.Icc (0 : ℝ) T ×ˢ closedBall (0 : ι → ℝ) N := by
      refine ⟨⟨s.coe_nonneg, NNReal.coe_le_coe.mpr (hsτ.trans (hτle N ω))⟩, ?_⟩
      rw [mem_closedBall_zero_iff]
      linarith
    rw [abs_mul]
    exact mul_le_mul (hC n _ hz) (by linarith [norm_nonneg fun k ↦ Z k s ω]) (abs_nonneg _) hC0
  have hsumm {t : ℝ≥0} (ht : t ≤ T) :
      TendstoInMeasure μ (fun n ω ↦ ∑ p : ι × J, localItoMod (hB.filtered p.2)
        (hPSI (hsmooth n (hf_xc p.1)).continuous p.1 p.2) t ω) atTop
        (fun ω ↦ ∑ p : ι × J, localItoMod (hB.filtered p.2) (hPSI (hf_xc p.1) p.1 p.2) t ω) := by
    classical
    induction (Finset.univ : Finset (ι × J)) using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
        (ae_of_all _ fun _ ↦ tendsto_const_nhds)
    | insert p s hp ih =>
      simp only [Finset.sum_insert hp]
      exact MeasureTheory.TendstoInMeasure.add (hstoch p.1 p.2 ht) ih
  -- identify the limit at a fixed time
  let D (s : ℝ≥0) (ω : Ω) : ℝ := f_t (z s ω) + ∑ i, f_x i (z s ω) * a i s ω
    + (1 / 2) * ∑ i, ∑ k, f_xx i k (z s ω) * ∑ m, b i m s ω * b k m s ω
  let R (t : ℝ≥0) (ω : Ω) : ℝ := f (z t ω) - f (0, fun i ↦ y i ω)
    - ∫ s in Set.Ioc 0 t, D s ω ∂timeMeasure
  have hDc (ω : Ω) : Continuous fun s ↦ D s ω := by
    refine ((hf_tc.comp (hzc ω)).add (continuous_finsetSum _ fun i _ ↦
      ((hf_xc i).comp (hzc ω)).mul (haCont i ω))).add (continuous_const.mul
      (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦
        ((hf_xxc i k).comp (hzc ω)).mul (continuous_finsetSum _ fun m _ ↦
          (hbCont i m ω).mul (hbCont k m ω))))
  have hfix (t : ℝ≥0) (ht : t ≤ T) :
      R t =ᵐ[μ] fun ω ↦ ∑ p : ι × J,
        localItoMod (hB.filtered p.2) (hPSI (hf_xc p.1) p.1 p.2) t ω := by
    obtain ⟨ns, hns, hae⟩ := (hsumm ht).exists_seq_tendsto_ae
    filter_upwards [hae, ae_all_iff.mpr hIto, ae_all_iff.mpr hZ] with ω hω hF hz
    refine tendsto_nhds_unique ?_ hω
    have hzY (s : ℝ≥0) (hs : s ≤ T) : ((s : ℝ), fun k ↦ Y k s ω) = z s ω := by
      simp only [z, fun k ↦ hz k s hs]
    obtain ⟨K, hK, hzK⟩ : ∃ K, IsCompact K ∧ ∀ s ≤ T, z s ω ∈ K :=
      ⟨(fun s ↦ z s ω) '' Set.Icc 0 T, isCompact_Icc.image (hzc ω),
        fun s hs ↦ ⟨s, ⟨zero_le, hs⟩, rfl⟩⟩
    have hdrift : Tendsto (fun n ↦ ∫ s in Set.Ioc 0 t, (mol n f_t (z s ω)
        + ∑ i, mol n (f_x i) (z s ω) * a i s ω
        + (1 / 2) * ∑ i, ∑ k, mol n (f_xx i k) (z s ω) * ∑ m, b i m s ω * b k m s ω)
          ∂timeMeasure) atTop (𝓝 (∫ s in Set.Ioc 0 t, D s ω ∂timeMeasure)) := by
      obtain ⟨C₀, -, hC₀⟩ := hbdd hf_tc hK
      choose C₁ hC₁0 hC₁ using fun i ↦ hbdd (hf_xc i) hK
      choose C₂ hC₂0 hC₂ using fun i k ↦ hbdd (hf_xxc i k) hK
      have hint {u : ℝ≥0 → ℝ} (hu : Continuous u) :
          IntegrableOn u (Set.Ioc 0 t) timeMeasure :=
        (hu.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      refine tendsto_integral_of_dominated_convergence (fun s ↦ C₀ + ∑ i, C₁ i * |a i s ω|
        + (1 / 2) * ∑ i, ∑ k, C₂ i k * |∑ m, b i m s ω * b k m s ω|) (fun n ↦ ?_)
        (hint ?_) (fun n ↦ ?_) (ae_of_all _ fun s ↦ ?_)
      · have hm {u : ℝ × (ι → ℝ) → ℝ} (hu : Continuous u) :
            Continuous fun s ↦ mol n u (z s ω) := (hsmooth n hu).continuous.comp (hzc ω)
        refine (((hm hf_tc).add (continuous_finsetSum _ fun i _ ↦
          (hm (hf_xc i)).mul (haCont i ω))).add (continuous_const.mul
          (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦
            (hm (hf_xxc i k)).mul (continuous_finsetSum _ fun m _ ↦
              (hbCont i m ω).mul (hbCont k m ω))))).aestronglyMeasurable
      · exact (continuous_const.add (continuous_finsetSum _ fun i _ ↦
          continuous_const.mul (haCont i ω).abs)).add (continuous_const.mul
          (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦
            continuous_const.mul (continuous_finsetSum _ fun m _ ↦
              (hbCont i m ω).mul (hbCont k m ω)).abs))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hsK := hzK s (hs.2.trans ht)
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (hC₀ n _ hsK) ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun i _ ↦ ?_)))) ?_)
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hC₁ i n _ hsK) (abs_nonneg _)
        · rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun k _ ↦ ?_))) (by norm_num)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hC₂ i k n _ hsK) (abs_nonneg _)
      · exact ((hlim hf_tc _).add (tendsto_finsetSum _ fun i _ ↦
          (hlim (hf_xc i) _).mul_const _)).add ((tendsto_finsetSum _ fun i _ ↦
          tendsto_finsetSum _ fun k _ ↦ (hlim (hf_xxc i k) _).mul_const _).const_mul _)
    have hR := ((hlim hfc (z t ω)).sub (hlim hfc (0, fun i ↦ y i ω))).sub hdrift
    refine (hR.comp hns.tendsto_atTop).congr fun k ↦ ?_
    have h := hF (ns k) t ht
    rw [hzY t ht] at h
    rw [Function.comp_apply, h, Fintype.sum_prod_type]
    have hcongr : ∫ s in Set.Ioc 0 t,
        (fderiv ℝ (mol (ns k) f) ((s : ℝ), fun k ↦ Y k s ω) (1, 0)
          + ∑ i, fderiv ℝ (mol (ns k) f) ((s : ℝ), fun k ↦ Y k s ω) (0, Pi.single i 1) * a i s ω
          + (1 / 2) * ∑ i, ∑ l, fderiv ℝ (fderiv ℝ (mol (ns k) f)) ((s : ℝ), fun k ↦ Y k s ω)
              (0, Pi.single i 1) (0, Pi.single l 1) * ∑ m, b i m s ω * b l m s ω) ∂timeMeasure
        = ∫ s in Set.Ioc 0 t, (mol (ns k) f_t (z s ω)
          + ∑ i, mol (ns k) (f_x i) (z s ω) * a i s ω
          + (1 / 2) * ∑ i, ∑ l, mol (ns k) (f_xx i l) (z s ω) * ∑ m, b i m s ω * b l m s ω)
            ∂timeMeasure :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        simp only [hzY s (hs.2.trans ht), ht', hx, hxx]
    rw [hcongr]
    ring
  -- both sides are continuous in time
  have hRc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ R t ω) (Set.Icc 0 T) :=
    ae_of_all _ fun ω ↦ (((hfc.comp (hzc ω)).sub continuous_const).continuousOn).sub
      (continuousOn_primitive (T := T) (g := fun s ↦ D s ω) (hDc ω).continuousOn)
  have hIc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ ∑ p : ι × J,
      localItoMod (hB.filtered p.2) (hPSI (hf_xc p.1) p.1 p.2) t ω) (Set.Icc 0 T) := by
    filter_upwards [ae_all_iff.mpr fun p : ι × J ↦ localItoMod_continuousOn (hB.filtered p.2)
      (hBc p.2) (hPSI (hf_xc p.1) p.1 p.2)] with ω h
    exact continuousOn_finsetSum _ fun p _ ↦ h p
  have hsame (i : ι) (j : J) : ∀ᵐ ω ∂μ, ∀ t ≤ T, t ≤ T →
      localItoMod (hB.filtered j) (hg i j) t ω
        = localItoMod (hB.filtered j) (hPSI (hf_xc i) i j) t ω := by
    refine localItoMod_eq_until (hB.filtered j) (hBc j) (hg i j) _ (τ := fun _ ↦ T)
      (fun r ↦ MeasurableSet.const _) ?_
    filter_upwards [hgEq, ae_all_iff.mpr hZ] with ω h hz s hs _
    rw [h i j s hs.2]
    simp only [z, fun k ↦ hz k s hs.2]
  filter_upwards [ae_forall_eq_of_continuousOn T hRc hIc hfix, ae_all_iff.mpr hZ,
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hsame i)] with ω h hz hs t ht
  have hzY (s : ℝ≥0) (hs : s ≤ T) : ((s : ℝ), fun k ↦ Y k s ω) = z s ω := by
    simp only [z, fun k ↦ hz k s hs]
  have hD : ∫ s in Set.Ioc 0 t, (f_t ((s : ℝ), fun k ↦ Y k s ω)
      + ∑ i, f_x i ((s : ℝ), fun k ↦ Y k s ω) * a i s ω
      + (1 / 2) * ∑ i, ∑ k, f_xx i k ((s : ℝ), fun k ↦ Y k s ω)
          * ∑ m, b i m s ω * b k m s ω) ∂timeMeasure = ∫ s in Set.Ioc 0 t, D s ω ∂timeMeasure :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp only [D, hzY s (hs.2.trans ht)]
  have hfin := h t ht
  rw [Fintype.sum_prod_type] at hfin
  simp only [fun i j ↦ hs i j t ht ht]
  rw [hzY t ht, hD, ← hfin]
  simp only [R]
  ring

/-- If the Itô drift of a `C^{1,2}` function vanishes along the state, then `f(t,Y_t) - f(0,y)`,
frozen at the horizon, has a version that is a continuous local martingale. -/
theorem exists_isLocalMartingale_of_localState_time_drift_eq_zero (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : ∀ i, Measurable[ℱ 0] (y i))
    (ha : ∀ i, StronglyAdapted ℱ (a i)) (haCont : ∀ i ω, Continuous fun t ↦ a i t ω)
    (hb : ∀ i j, StronglyAdapted ℱ (b i j)) (hbCont : ∀ i j ω, Continuous fun t ↦ b i j t ω)
    {f f_t : ℝ × (ι → ℝ) → ℝ} {f_x : ι → ℝ × (ι → ℝ) → ℝ} {f_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}
    (hf_t : ∀ p, HasLineDerivAt ℝ f (f_t p) p (1, 0))
    (hf_x : ∀ i p, HasLineDerivAt ℝ f (f_x i p) p (0, Pi.single i 1))
    (hf_xx : ∀ i k p, HasLineDerivAt ℝ (f_x i) (f_xx i k p) p (0, Pi.single k 1))
    (hfc : Continuous f) (hf_tc : Continuous f_t) (hf_xc : ∀ i, Continuous (f_x i))
    (hf_xxc : ∀ i k, Continuous (f_xx i k)) :
    let hL : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j) :=
      fun i j ↦ PathwiseSquareIntegrable.ofContinuous (hb i j) (hbCont i j)
    let Y := localState hB y a hL
    (∀ᵐ ω ∂μ, ∀ s ∈ Set.Ioc 0 T, f_t ((s : ℝ), fun k ↦ Y k s ω)
      + ∑ i, f_x i ((s : ℝ), fun k ↦ Y k s ω) * a i s ω
      + (1 / 2) * ∑ i, ∑ k, f_xx i k ((s : ℝ), fun k ↦ Y k s ω)
          * ∑ m, b i m s ω * b k m s ω = 0) →
    ∃ M : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun t ↦ M t ω) ∧ StronglyAdapted ℱ M ∧
      IsLocalMartingale M ℱ μ ∧
      ∀ᵐ ω ∂μ, ∀ t, M t ω
        = f (((min t T : ℝ≥0) : ℝ), fun i ↦ Y i (min t T) ω) - f (0, fun i ↦ y i ω) := by
  intro hL Y hdrift
  obtain ⟨g, hg, hgEq⟩ := exists_gradient_localState (T := T) h0 hB hBc hy ha haCont hb hbCont
    hf_xc
  obtain ⟨M, hMc, hMa, hM, hMeq⟩ := exists_isLocalMartingale_sum_localItoMod (μ := μ) h0
    (κ := ι × J) (W := fun k ↦ B k.2) (σ := fun k ↦ g k.1 k.2) (fun k ↦ hB.filtered k.2)
    (fun k ↦ hBc k.2) (fun k ↦ hg k.1 k.2)
  refine ⟨M, hMc, hMa, hM, ?_⟩
  filter_upwards [ito_formula_localState_c12 h0 hB hBc hy ha haCont hb hbCont hf_t hf_x hf_xx hfc
    hf_tc hf_xc hf_xxc hg hgEq, hMeq, hdrift] with ω h hm hd t
  have ht : min t T ≤ T := min_le_right _ _
  have hz : ∫ s in Set.Ioc 0 (min t T), (f_t ((s : ℝ), fun k ↦ Y k s ω)
      + ∑ i, f_x i ((s : ℝ), fun k ↦ Y k s ω) * a i s ω
      + (1 / 2) * ∑ i, ∑ k, f_xx i k ((s : ℝ), fun k ↦ Y k s ω)
          * ∑ m, b i m s ω * b k m s ω) ∂timeMeasure = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ hd s ⟨hs.1, hs.2.trans ht⟩
  rw [hm t, Fintype.sum_prod_type, h _ ht, hz]
  ring

section Scalar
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
  have hunit : ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod hB h1 t ω = B t ω - B 0 ω := by
    refine ae_forall_eq_of_continuousOn T (localItoMod_continuousOn hB hBc h1)
      (ae_of_all _ fun ω ↦ ((hBc ω).sub continuous_const).continuousOn) fun t ht ↦ ?_
    filter_upwards [localItoMod_eq_continuousMod hB hBc h1 (oneKernel T) (coeFn_oneKernel T),
      itoContinuousMod_modification hB T hB.measurable_eval hBc (oneKernel T) ht,
      itoProcessCLM_oneKernel hB T t ht] with ω h₁ h₂ h₃
    rw [h₁ t ht, h₂, h₃]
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

end Scalar

end MathFinLib.FilteredIto.CommonIto
