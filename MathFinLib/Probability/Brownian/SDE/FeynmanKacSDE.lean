/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.FeynmanKacFamily
public import MathFinLib.Probability.Brownian.Ito.Filtered.SDEGlobal
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonClock
public import MathFinLib.Probability.Brownian.BrownianMarkov

/-! # Feynman–Kac for the library's Lipschitz SDE solution

The strong solution `X` of `dX = b(X) dt + σ(X) dB` with Lipschitz `b`, `σ`
(`FilteredIto.IsLipschitzSDESolution`, `exists_continuous_lipschitz_sde`) is, with the clock, an
`ItoProc` on `Fin 2` driven by the one-member Brownian family `(B)` on the natural filtration:
the state is `(t, X_t)`, the drift `(1, b(X_t))`, the diffusion `(0, σ(X_t))`
(`sdeItoProc`). The coefficients are the feedback of the state, so the verification theorem
`feynman_kac_family` applies to it: for every `C²` function `u(t, x)`, bounded for `t ∈ [0, T]`,
with

`∂ₜu + b(x) ∂ₓu + ½ σ(x)² ∂ₓₓu − r u = 0`   for `t ∈ [0, T]`,

`𝔼[e^{−rT} u(T, X_T)] = u(0, x₀)` (`feynman_kac_sde`). The state `(t, x)` is a point of `Fin 2 → ℝ`,
the time derivative `∂ₜu` is `pd u 0`, `∂ₓu` is `pd u 1` and `∂ₓₓu` is `pd2 u 1 1`.

The hypotheses of the earlier one-dimensional verification theorem
(`FeynmanKacDiffusion.expectation_discounted_eq_of_pde`) are not met by this solution, which has
only almost surely continuous paths and unbounded coefficients; this theorem needs neither: it
asks for no bound on the derivatives of `u`, only for `u` bounded on `[0, T] × ℝ`.

## Main definitions

* `sdeState`: the space-time state `(t, X_t)` of a process `X`, indexed by `Fin 2`.

## Main results

* `isBrownianFamily_natFiltration`: a Brownian motion is a Brownian family with one member on its
  natural filtration.
* `sdeItoProc`: the space-time state of a strong solution is an `ItoProc`.
* `feynman_kac_sde`: the Feynman–Kac representation for the library's SDE solution.

## Scope

The verification direction (`u` is given), one state variable, coefficients not depending on
time, deterministic start at time `0`, a constant discount rate `r`. `X` is any solution of
`IsLipschitzSDESolution`; its paths are continuous almost surely by uniqueness
(`exists_continuous_lipschitz_sde`).

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 5.7.6
* [B. Oksendal, *Stochastic Differential Equations*][Oksendal2003], Theorem 8.2.1

## Tags

Feynman–Kac formula, backward Kolmogorov equation, stochastic differential equation, strong
solution, verification theorem, MSC 60H10, MSC 60H30, MSC 35K10
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open MathFinLib.FilteredIto.CommonContinuous (itoContinuousMod)

noncomputable section
namespace MathFinLib.FilteredIto
namespace CommonIto

open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonCovariation
  MathFinLib.FilteredIto.CommonClock
open scoped NNReal ENNReal

local notation "leb" => MathFinLib.ItoIntegralL2.timeMeasure

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- **A Brownian motion is a Brownian family with one member** on its natural filtration: the
future increments are independent of the natural σ-algebra (`shift_indep_natural`). -/
theorem isBrownianFamily_natFiltration (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) :
    IsBrownianFamily (fun _ : Unit ↦ B) (natFiltration hBmeas) μ where
  law _ := hB
  adapted _ := MathFinLib.ItoIntegralL2.stronglyAdapted_natFiltration hBmeas
  paths_independent := iIndepFun.of_subsingleton
  future_independent s := by
    refine indep_of_indep_of_le_right (MathFinLib.shift_indep_natural hB hBmeas s).symm ?_
    have hg : Measurable (fun (f : ℝ≥0 → ℝ) (_ : Unit) ↦ f) :=
      measurable_pi_iff.2 fun _ ↦ measurable_id
    exact le_of_eq_of_le (MeasurableSpace.comap_comp (f := fun (f : ℝ≥0 → ℝ) (_ : Unit) ↦ f)
      (g := fun ω (t : ℝ≥0) ↦ B (s + t) ω - B s ω)).symm (MeasurableSpace.comap_mono hg.comap_le)

/-- The space-time state `(t, X_t)` of a process `X`. -/
def sdeState (X : ℝ≥0 → Ω → ℝ) : Fin 2 → ℝ≥0 → Ω → ℝ := ![fun t _ ↦ (t : ℝ), X]

/-- **The space-time state of a strong solution is an Itô process.** For a strong solution `X` of
`dX = b(X) dt + σ(X) dB` with continuous `b`, `σ` and almost surely continuous paths, the state
`(t, X_t)` is an `ItoProc` on `Fin 2` driven by the one-member family `(B)`, with drift
`(1, b(X))` and diffusion `(0, σ(X))`. -/
theorem sdeItoProc (hB : IsPreBrownianReal B μ) (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) {b σ : ℝ → ℝ} (hbc : Continuous b)
    (hσc : Continuous σ) {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    {H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))}
    (hX : IsLipschitzSDESolution T hBmeas b σ x₀ X H)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) :
    ItoProc (isBrownianFamily_natFiltration hB hBmeas) T (sdeState X)
      (fun i _ ↦ ![0, x₀] i)
      ![fun _ _ ↦ 1, fun s ω ↦ b (X s ω)]
      (fun i _ ↦ ![fun _ _ ↦ (0 : ℝ), fun s ω ↦ σ (X s ω)] i)
      (fun i _ ↦ ![0, H] i) where
  proc i := by
    fin_cases i
    · exact contProcess_time T
    · exact contProcess_of_predictable hX.predictable hcont
  drift := by
    filter_upwards [hcont] with ω hω i
    fin_cases i
    · exact continuousOn_const
    · exact hbc.comp_continuousOn hω
  diff i j := by
    fin_cases i
    · exact contProcess_zero T
    · exact contProcess_comp (contProcess_of_predictable hX.predictable hcont) hσc
  ker i j := by
    fin_cases i
    · exact Lp.coeFn_zero (E := ℝ) (p := 2) (μ := trimMeasureT (μ := μ) T (natFiltration hBmeas))
    · exact hX.diffusion
  eq := by
    filter_upwards [hX.equation, itoContinuousMod_zero_kernel
      ((isBrownianFamily_natFiltration hB hBmeas).filtered ()) (fun ω ↦ hBcont ω) T]
      with ω hω h0 i t ht
    have hsum (φ : Unit → Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
        itoFamilyMod (isBrownianFamily_natFiltration hB hBmeas) T φ t ω
          = itoContinuousMod T hBmeas (φ ()) t ω :=
      Fintype.sum_unique _
    fin_cases i
    · change (t : ℝ) = 0 + ∫ s in Set.Ioc 0 t, (1 : ℝ) ∂leb
        + itoFamilyMod (isBrownianFamily_natFiltration hB hBmeas) T (fun _ ↦ 0) t ω
      rw [hsum, h0 t ht, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
        MathFinLib.ItoIntegralL2.timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
        ENNReal.toReal_ofReal (NNReal.coe_nonneg t)]
      ring
    · change X t ω = x₀ + ∫ s in Set.Ioc 0 t, b (X s ω) ∂leb
        + itoFamilyMod (isBrownianFamily_natFiltration hB hBmeas) T (fun _ ↦ H) t ω
      rw [hsum]
      exact hω t ht

/-- **Feynman–Kac for the library's Lipschitz SDE solution (verification form).** Let `X` be a
strong solution on `[0, T]` of `dX = b(X) dt + σ(X) dB`, `X₀ = x₀`, with Lipschitz `b`, `σ`
(`IsLipschitzSDESolution`; one exists and is unique up to indistinguishability,
`exists_continuous_lipschitz_sde`). If `u : (Fin 2 → ℝ) → ℝ`, a function `u(t, x)` of the time
`z 0` and the state `z 1`, is `C²`, bounded for `t ∈ [0, T]`, and for `t ∈ [0, T]`

`∂ₜu + b(x) ∂ₓu + ½ σ(x)² ∂ₓₓu − r u = 0`,

with `∂ₜu = pd u 0`, `∂ₓu = pd u 1`, `∂ₓₓu = pd2 u 1 1`, then `𝔼[e^{−rT} u(T, X_T)] = u(0, x₀)`. -/
theorem feynman_kac_sde (hB : IsPreBrownianReal B μ) (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    {H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))}
    (hX : IsLipschitzSDESolution T hBmeas b σ x₀ X H)
    {r : ℝ} {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) {Cu : ℝ}
    (hbu : ∀ z : Fin 2 → ℝ, 0 ≤ z 0 → z 0 ≤ T → |u z| ≤ Cu)
    (hpde : ∀ z : Fin 2 → ℝ, 0 ≤ z 0 → z 0 ≤ T →
      pd u 0 z + b (z 1) * pd u 1 z + 1 / 2 * (σ (z 1) ^ 2 * pd2 u 1 1 z) - r * u z = 0) :
    ∫ ω, Real.exp (-r * T) * u ![(T : ℝ), X T ω] ∂μ = u ![0, x₀] := by
  obtain ⟨X', H', hX', hc', huniq⟩ := exists_continuous_lipschitz_sde hB T hBmeas hBcont hb hσ x₀
  have hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T) := by
    filter_upwards [hc', huniq X H hX] with ω h1 h2
    exact h1.congr fun t ht ↦ h2 t ht.2
  have hY := sdeItoProc hB T hBmeas hBcont hb.continuous hσ.continuous hX hcont
  have h := feynman_kac_family (isBrownianFamily_natFiltration hB hBmeas)
    (fun _ ω ↦ hBcont ω) hY (0 : Fin 2) (fun _ _ ↦ rfl) rfl
    ![fun _ ↦ 1, fun z ↦ b (z 1)] (fun i _ ↦ ![fun _ ↦ 0, fun z ↦ σ (z 1)] i)
    (fun i s ω ↦ by fin_cases i <;> rfl) (fun i m s ω ↦ by fin_cases i <;> rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) {z | 0 ≤ z 0 ∧ z 0 ≤ T}
    (Eventually.of_forall fun ω s hs ↦ ⟨s.2, by exact_mod_cast hs⟩) hu (fun z hz ↦ hbu z hz.1 hz.2)
    (fun z hz ↦ by
      have := hpde z hz.1 hz.2
      simpa [Fin.sum_univ_two, pow_two, mul_assoc] using this)
  have hst : ∀ ω, (fun i ↦ sdeState X i T ω) = ![(T : ℝ), X T ω] := fun ω ↦ by
    funext i; fin_cases i <;> rfl
  simpa [hst] using h

end CommonIto
end MathFinLib.FilteredIto
