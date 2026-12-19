/-
Copyright (c) 2026 Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu
-/
module

public import MathFinLib.Models.StochVol.Heston.CommonAffineTransform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import MathFinLib.Models.StochVol.Heston.CharacteristicBranch
public import MathFinLib.Pricing.Market
public import MathFinLib.Models.StochVol.Heston.LaplaceGenerator
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Log Spot Characteristic

## Main results

* `IsHestonState.charFun_logSpot`
* `exists_hestonState_charFun_trap` constructs the state and evaluates the principal-log formula
  at every real frequency.
* `exists_hestonState_charFun`
* `IsHestonState.hasDerivWithinAt_charFun_logAsset`

## References

* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]

## Tags

Heston model, stochastic volatility, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Heston.CommonAffineTransform
open MathFinLib.FilteredIto
open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.Heston.CommonAffineStopped
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonStopping
      MathFinLib.Heston.CommonHestonIto MathFinLib.Heston.CommonAffine
open scoped NNReal

open MathFinLib.FilteredIto.CommonHorizon

/-- Restrict both stochastic integrals of a Heston state to a shorter horizon. -/
theorem IsHestonState.restrict
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {B Z : ℝ≥0 → Ω → ℝ} {hP : IsBrownianFamily ![B, Z] ℱ μ}
    {s T : ℝ≥0} {p : Parameters} {hρ : |p.rho| ≤ 1} {x₀ v₀ : ℝ} {X V : ℝ≥0 → Ω → ℝ}
    (hS : IsHestonState hP T p hρ x₀ v₀ X V)
    (hBc : ∀ ω, Continuous (fun t ↦ B t ω)) (hZc : ∀ ω, Continuous (fun t ↦ Z t ω))
    (hs : s ≤ T) : IsHestonState hP s p hρ x₀ v₀ X V := by
  refine ⟨hS.predX, hS.predV, hS.contX.mono fun ω h ↦ h.mono (Set.Icc_subset_Icc le_rfl hs),
    hS.contV.mono fun ω h ↦ h.mono (Set.Icc_subset_Icc le_rfl hs),
    hS.nonneg.mono fun ω h t ht ↦ h t (ht.trans hs), ?_⟩
  obtain ⟨Hv, Hx, hv, hx, hV, hX⟩ := hS.kernels
  refine ⟨restrictKernel hs Hv, restrictKernel hs Hx,
    (coeFn_restrictKernel hs Hv).trans (ae_mono (trimMeasureT_mono hs) hv),
    (coeFn_restrictKernel hs Hx).trans (ae_mono (trimMeasureT_mono hs) hx), ?_, ?_⟩
  · filter_upwards [hV, itoContinuousMod_restrictKernel hP.left hBc hs Hv] with ω he hi
    intro t ht
    rw [hi t ht, he t (ht.trans hs)]
  · have hc : ∀ ω, Continuous fun t ↦ correlatedNoise p.rho B Z t ω := fun ω ↦
      ((hBc ω).const_mul p.rho).add ((hZc ω).const_mul (orthogonalWeight p.rho))
    filter_upwards [hX, itoContinuousMod_restrictKernel (hP.correlated_brownian hρ) hc hs Hx]
      with ω he hi
    intro t ht
    rw [hi t ht, he t (ht.trans hs)]

/-- The unconditional characteristic function of terminal log-spot for an actual
Heston state driven by a prescribed independent Brownian pair. -/
theorem IsHestonState.charFun_logSpot
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {B Z : ℝ≥0 → Ω → ℝ} {hP : IsBrownianFamily ![B, Z] ℱ μ}
    {T : ℝ≥0} {p : Parameters} {hρ : |p.rho| ≤ 1} {x₀ v₀ : ℝ} {X V : ℝ≥0 → Ω → ℝ}
    (hS : IsHestonState hP T p hρ x₀ v₀ X V)
    (hBc : ∀ ω, Continuous (fun s ↦ B s ω)) (hZc : ∀ ω, Continuous (fun s ↦ Z s ω))
    (hξ : 0 < p.xi) (hκ : 0 ≤ p.kappa) (hθ : 0 ≤ p.theta) (hv : 0 ≤ v₀) (k : ℝ) :
    charFun (μ.map (X T)) k = globalAffineTransform p (Complex.I * k) 0 x₀ v₀ T := by
  have hm : Measurable (X T) :=
    ((MathFinLib.FilteredIto.CommonClock.contProcess_of_predictable hS.predX
        hS.contX).adapted T).mono
          (ℱ.le T) le_rfl
  have hf : Continuous (fun x : ℝ ↦ Complex.exp ((k : ℂ) * x * Complex.I)) := by fun_prop
  rw [charFun_apply_real, integral_map hm.aemeasurable hf.aestronglyMeasurable]
  let u : ℂ := Complex.I * k
  have hu : u.re = 0 := by simp [u, Complex.mul_re]
  have hs : inClosedLaplaceStrip u := ⟨hu.ge, hu.le.trans zero_le_one⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (|x₀| + v₀)
  let F (n : ℕ) (ω : Ω) := affST p u 0 T
    (fun l ↦ hestonY X V l (locTime X V T N n ω) ω)
  have hstop := hS.stopped hBc hZc hξ hs (w := 0) (by simp) hv hN
  have hbd (n : ℕ) : ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ 1 := by
    filter_upwards [hS.nonneg] with ω hnn
    have ht := locTime_le (X := X) (V := V) (T := T) N n ω
    exact globalAffineTransform_norm_le_one p u 0 hξ hρ hu (by simp) hκ hθ _ _ _
      (hnn _ ht) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ F n ω) atTop
      (𝓝 (Complex.exp (u * (X T ω : ℂ)))) := by
    filter_upwards [hS.eventually_locTime N] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [hω] with n hn
    change _ = globalAffineTransform p u 0 _ _ ((T : ℝ) - (locTime X V T N n ω : ℝ))
    simp [hn, hestonY, globalAffineTransform_initial]
  have hconv := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ ↦ (1 : ℝ))
    (fun n ↦ (hstop n).1.aestronglyMeasurable) (integrable_const _) hbd hlim
  have e (n : ℕ) : ∫ ω, F n ω ∂μ = affST p u 0 T (hestonY0 x₀ v₀) := (hstop n).2
  change Tendsto (fun n ↦ ∫ ω, F n ω ∂μ) _ _ at hconv
  simp only [e] at hconv
  have he := (tendsto_nhds_unique hconv tendsto_const_nhds)
  simpa [affST, hestonY0, u, mul_comm, mul_left_comm, mul_assoc] using he

/-- The characteristic function of terminal log-spot equals the little-Heston-trap transform
with its principal square root and the difference of its two principal logarithms. -/
theorem IsHestonState.charFun_logSpot_trap
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {B Z : ℝ≥0 → Ω → ℝ} {hP : IsBrownianFamily ![B, Z] ℱ μ}
    {T : ℝ≥0} {p : Parameters} {hρ : |p.rho| ≤ 1} {x₀ v₀ : ℝ} {X V : ℝ≥0 → Ω → ℝ}
    (hS : IsHestonState hP T p hρ x₀ v₀ X V)
    (hBc : ∀ ω, Continuous (fun s ↦ B s ω)) (hZc : ∀ ω, Continuous (fun s ↦ Z s ω))
    (hξ : 0 < p.xi) (hκ : 0 ≤ p.kappa) (hθ : 0 ≤ p.theta) (hv : 0 ≤ v₀) (k : ℝ) :
    let u := Complex.I * (k : ℂ)
    charFun (μ.map (X T)) k = hestonTrapTransform (p.r - p.q) p.kappa p.theta p.xi p.rho u
      (hestonDisc p.kappa p.xi p.rho u).sqrt T 0 x₀ v₀ := by
  by_cases hk : k = 0
  · subst k
    have hd : (hestonDisc p.kappa p.xi p.rho 0).sqrt = (p.kappa : ℂ) := by
      simp only [hestonDisc, hestonCoeff, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
        sub_self, add_zero]
      rcases hκ.eq_or_lt with h | h
      · rw [← h]
        simp
      · exact Complex.sq_cpow_two_inv h
    simp [hd, hestonTrapTransform, hestonProfileC, hestonTrapC, hestonTrapD, hestonTrapG,
      hestonCoeff, charFun_zero]
  · rw [hS.charFun_logSpot hBc hZc hξ hκ hθ hv]
    exact globalAffineTransform_eq_trap_characteristic p hk T.coe_nonneg hξ hκ hρ x₀ v₀

/-- Construct the state and identify its terminal log-spot law for every real frequency. -/
theorem exists_hestonState_charFun
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {B Z : ℝ≥0 → Ω → ℝ} (hP : IsBrownianFamily ![B, Z] ℱ μ)
    (hBc : ∀ ω, Continuous (fun s ↦ B s ω)) (hZc : ∀ ω, Continuous (fun s ↦ Z s ω))
    (T : ℝ≥0) (p : Parameters) (hκ : 0 ≤ p.kappa) (hθ : 0 ≤ p.theta) (hξ : 0 < p.xi)
    (hρ : |p.rho| ≤ 1) (x₀ v₀ : ℝ) (hv : 0 ≤ v₀) :
    ∃ X V : ℝ≥0 → Ω → ℝ, IsHestonState hP T p hρ x₀ v₀ X V ∧
      ∀ k : ℝ, charFun (μ.map (X T)) k = globalAffineTransform p (Complex.I * k) 0 x₀ v₀ T := by
  obtain ⟨X, V, hS⟩ := exists_isHestonState hP T hBc hZc p hκ hθ hξ hρ x₀ v₀ hv
  exact ⟨X, V, hS, fun k ↦ hS.charFun_logSpot hBc hZc hξ hκ hθ hv k⟩

/-- Construct a Heston state and identify its characteristic function at every frequency
with the explicit principal-log trap formula. -/
theorem exists_hestonState_charFun_trap
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {B Z : ℝ≥0 → Ω → ℝ} (hP : IsBrownianFamily ![B, Z] ℱ μ)
    (hBc : ∀ ω, Continuous (fun s ↦ B s ω)) (hZc : ∀ ω, Continuous (fun s ↦ Z s ω))
    (T : ℝ≥0) (p : Parameters) (hκ : 0 ≤ p.kappa) (hθ : 0 ≤ p.theta) (hξ : 0 < p.xi)
    (hρ : |p.rho| ≤ 1) (x₀ v₀ : ℝ) (hv : 0 ≤ v₀) :
    ∃ X V : ℝ≥0 → Ω → ℝ, IsHestonState hP T p hρ x₀ v₀ X V ∧
      ∀ k : ℝ, let u := Complex.I * (k : ℂ)
        charFun (μ.map (X T)) k = hestonTrapTransform (p.r - p.q) p.kappa p.theta p.xi p.rho u
          (hestonDisc p.kappa p.xi p.rho u).sqrt T 0 x₀ v₀ := by
  obtain ⟨X, V, hS⟩ := exists_isHestonState hP T hBc hZc p hκ hθ hξ hρ x₀ v₀ hv
  exact ⟨X, V, hS, fun k ↦ hS.charFun_logSpot_trap hBc hZc hξ hκ hθ hv k⟩

/-- The maturity derivative of the characteristic function of a traded Heston log-price
within the model horizon is the Heston generator applied to the affine continuation
transform at the initial state. The drift uses the carry $r-q$. -/
theorem IsHestonState.hasDerivWithinAt_charFun_logAsset
    {ι Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Market ι Ω) (i : ι) {B Z : ℝ≥0 → Ω → ℝ}
    {hP : IsBrownianFamily ![B, Z] M.𝓕 μ} {T : ℝ≥0} {p : Parameters} {hρ : |p.rho| ≤ 1}
    {x₀ v₀ : ℝ} {X V : ℝ≥0 → Ω → ℝ}
    (hS : IsHestonState hP T p hρ x₀ v₀ X V)
    (hasset : ∀ s ≤ T, M.asset i s =ᵐ[μ] fun ω ↦ Real.exp (X s ω))
    (hBc : ∀ ω, Continuous (fun t ↦ B t ω)) (hZc : ∀ ω, Continuous (fun t ↦ Z t ω))
    (hξ : 0 < p.xi) (hκ : 0 ≤ p.kappa) (hθ : 0 ≤ p.theta) (hv : 0 ≤ v₀)
    (k : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 (T : ℝ)) :
    HasDerivWithinAt (fun s : ℝ ↦ charFun (μ.map (fun ω ↦ Real.log (M.asset i s.toNNReal ω))) k)
      (hestonGenerator (p.r - p.q) p.kappa p.theta p.xi p.rho
        (fun x v ↦ globalAffineTransform p (Complex.I * k) 0 x v t) x₀ v₀)
      (Set.Icc 0 (T : ℝ)) t := by
  let u : ℂ := Complex.I * k
  have hu : inClosedLaplaceStrip u := by simp [inClosedLaplaceStrip, u, Complex.mul_re]
  have hw : (0 : ℂ).re ≤ 0 := by simp
  have hd := hasDerivAt_globalAffineTransform p u 0 hξ hρ hu hw x₀ v₀ t ht.1
  rw [← globalAffineTransform_generator_pde p u 0 hξ hρ hu hw x₀ v₀ t ht.1, hd.deriv]
  have he (s : ℝ) (hs : s ∈ Set.Icc 0 (T : ℝ)) :
      charFun (μ.map (fun ω ↦ Real.log (M.asset i s.toNNReal ω))) k =
        globalAffineTransform p u 0 x₀ v₀ s := by
    have hsT := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have heq : (fun ω ↦ Real.log (M.asset i s.toNNReal ω)) =ᵐ[μ] X s.toNNReal := by
      filter_upwards [hasset _ hsT] with ω hω
      rw [hω, Real.log_exp]
    rw [Measure.map_congr heq]
    simpa only [Real.coe_toNNReal _ hs.1] using
      (hS.restrict hBc hZc hsT).charFun_logSpot hBc hZc hξ hκ hθ hv k
  exact hd.hasDerivWithinAt.congr he (he t ht)

end MathFinLib.Heston.CommonAffineTransform
