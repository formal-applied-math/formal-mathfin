/-
Copyright (c) 2026 Granville Gu, axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu, axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.CorrelatedIntegral
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonHorizon
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoIntegral

/-!
# The local Itô integral is linear in the integrand and in the driver

`localItoMod` integrates a predictable process whose square is integrable in time on every path. It
is defined by stopping at energy levels, so linearity is not visible from the definition. Up to the
smallest of three energy stops, the kernel of `a σ + b ψ` is the same combination of the kernels of
`σ` and `ψ`, and the `L²` integral is linear. The stops exceed every time of the horizon when the
level grows. No moment of the integrands is assumed.

The integral against the correlated noise `ρ B + √(1 - ρ²) Z` is the same combination of the
integrals against `B` and `Z`. `IsBrownianFamily.itoIntegral_correlated` says this in `L²`, at one
time. Here it holds for the versions with continuous paths, almost surely at all times at once, and
then for the local integral.

## Main results

* `PathwiseSquareIntegrable.add`, `PathwiseSquareIntegrable.sub`,
  `PathwiseSquareIntegrable.const_mul`: sums, differences and multiples of integrands are
  integrands.
* `localItoMod_linearCombination`: if `χ = a σ + b ψ` almost everywhere, then almost surely the
  integral of `χ` is the same combination of the integrals of `σ` and `ψ`, at all times at once.
* `localItoMod_add`, `localItoMod_sub`, `localItoMod_const_mul`, `localItoMod_congr`: the special
  cases of a sum, of a difference, of a constant factor and of equal integrands.
* `localItoMod_finsetSum`: the integral of a finite sum of integrands is the sum of the integrals.
* `itoContinuousMod_linearCombination`, `itoContinuousMod_smul_ae`: linearity in the kernel of the
  `L²` integral with continuous paths.
* `itoContinuousMod_correlated`, `localItoMod_correlated`: the two integrals against the correlated
  noise.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.2.D

## Tags

Itô integral, localisation, linearity, correlated Brownian motion, MSC 60H05
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.FilteredIto.CommonPredictable MathFinLib.FilteredIto.CommonStopping
  MathFinLib.FilteredIto.CommonContinuous
open scoped NNReal ENNReal

namespace MathFinLib.FilteredIto.LocalIto

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B σ ψ χ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-! ### The class of integrands -/

/-- A path of an integrand is square integrable in time. -/
lemma PathwiseSquareIntegrable.memLp (hσ : PathwiseSquareIntegrable ℱ T σ) (ω : Ω) :
    MemLp (fun s ↦ σ s ω) 2 (timeMeasureT T) :=
  (memLp_two_iff_integrable_sq ((hσ.predictable.mono ℱ.predictable_le_prod).comp_measurable
    measurable_prodMk_right).aestronglyMeasurable).mpr (hσ.integrable_sq ω)

/-- The difference of two integrands is an integrand. -/
theorem PathwiseSquareIntegrable.sub (hσ : PathwiseSquareIntegrable ℱ T σ)
    (hψ : PathwiseSquareIntegrable ℱ T ψ) :
    PathwiseSquareIntegrable ℱ T fun s ω ↦ σ s ω - ψ s ω where
  predictable := StronglyMeasurable.sub hσ.predictable hψ.predictable
  integrable_sq ω := ((hσ.memLp ω).sub (hψ.memLp ω)).integrable_sq

/-- The sum of two integrands is an integrand. -/
theorem PathwiseSquareIntegrable.add (hσ : PathwiseSquareIntegrable ℱ T σ)
    (hψ : PathwiseSquareIntegrable ℱ T ψ) :
    PathwiseSquareIntegrable ℱ T fun s ω ↦ σ s ω + ψ s ω where
  predictable := StronglyMeasurable.add hσ.predictable hψ.predictable
  integrable_sq ω := ((hσ.memLp ω).add (hψ.memLp ω)).integrable_sq

/-- A multiple of an integrand is an integrand. -/
theorem PathwiseSquareIntegrable.const_mul (a : ℝ) (hσ : PathwiseSquareIntegrable ℱ T σ) :
    PathwiseSquareIntegrable ℱ T fun s ω ↦ a * σ s ω where
  predictable := StronglyMeasurable.const_mul hσ.predictable a
  integrable_sq ω := ((hσ.memLp ω).const_mul a).integrable_sq

/-! ### Linearity -/

section Linear

variable [IsProbabilityMeasure μ]

/-- The continuous version of the `L²` integral is linear, at all times at once. -/
theorem itoContinuousMod_linearCombination (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (a b : ℝ)
    (φ θ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, itoContinuousMod T hB.measurable_eval (a • φ + b • θ) t ω
      = a * itoContinuousMod T hB.measurable_eval φ t ω
        + b * itoContinuousMod T hB.measurable_eval θ t ω := by
  have hc := itoContinuousMod_continuousOn hB T hB.measurable_eval hBc (μ := μ)
  refine FilteredIto.ae_forall_eq_of_continuousOn T (hc _) ?_ fun t ht ↦ ?_
  · filter_upwards [hc φ, hc θ] with ω h₁ h₂
    exact (continuousOn_const.mul h₁).add (continuousOn_const.mul h₂)
  · have hm := fun κ ↦ itoContinuousMod_modification hB T hB.measurable_eval hBc κ ht
    filter_upwards [hm (a • φ + b • θ), hm φ, hm θ,
      Lp.coeFn_add (a • CommonProcessGeneral.itoProcessCLM hB T t φ)
        (b • CommonProcessGeneral.itoProcessCLM hB T t θ),
      Lp.coeFn_smul a (CommonProcessGeneral.itoProcessCLM hB T t φ),
      Lp.coeFn_smul b (CommonProcessGeneral.itoProcessCLM hB T t θ)] with ω h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁, map_add, map_smul, map_smul, h₄, Pi.add_apply, h₅, h₆, h₂, h₃]
    rfl

/-- **Linearity of the local Itô integral.** If `χ = a σ + b ψ` for almost every path and almost
every time, then almost surely the integral of `χ` is `a` times the integral of `σ` plus `b` times
the integral of `ψ`, at all times of the horizon. No moment is assumed. -/
theorem localItoMod_linearCombination (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : PathwiseSquareIntegrable ℱ T σ)
    (hψ : PathwiseSquareIntegrable ℱ T ψ) (hχ : PathwiseSquareIntegrable ℱ T χ) (a b : ℝ)
    (h : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, χ s ω = a * σ s ω + b * ψ s ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod hB hχ t ω
      = a * localItoMod hB hσ t ω + b * localItoMod hB hψ t ω := by
  have hset : MeasurableSet[ℱ.predictable]
      {p : ℝ≥0 × Ω | χ p.1 p.2 = a * σ p.1 p.2 + b * ψ p.1 p.2} := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact measurableSet_eq_fun hχ.predictable.measurable
      ((hσ.predictable.measurable.const_mul a).add (hψ.predictable.measurable.const_mul b))
  have hset' := ℱ.predictable_le_prod _ hset
  have hae : ∀ᵐ p ∂(trimMeasureT (μ := μ) T ℱ), χ p.1 p.2 = a * σ p.1 p.2 + b * ψ p.1 p.2 :=
    ae_trimMeasureT_of_ae_prod T ℱ hset ((Measure.ae_prod_iff_ae_ae hset').mpr
      ((Measure.ae_ae_comm hset').mpr h))
  have hAgree (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ T, t ≤ energyStop T σ n ω → t ≤ energyStop T ψ n ω →
      t ≤ energyStop T χ n ω →
      itoContinuousMod T hB.measurable_eval (energyKernel (μ := μ) hχ n) t ω
        = a * itoContinuousMod T hB.measurable_eval (energyKernel (μ := μ) hσ n) t ω
          + b * itoContinuousMod T hB.measurable_eval (energyKernel (μ := μ) hψ n) t ω := by
    have hρ := (isStop_energyStop hσ n).min_of_isStop
      ((isStop_energyStop hψ n).min_of_isStop (isStop_energyStop hχ n))
    have hKer : ∀ᵐ p ∂(trimMeasureT (μ := μ) T ℱ),
        p.1 ≤ min (energyStop T σ n p.2) (min (energyStop T ψ n p.2) (energyStop T χ n p.2)) →
        energyKernel (μ := μ) hχ n p
          = (a • energyKernel (μ := μ) hσ n + b • energyKernel (μ := μ) hψ n :
              Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) p := by
      filter_upwards [hae, coe_energyKernel (μ := μ) hσ n, coe_energyKernel (μ := μ) hψ n,
        coe_energyKernel (μ := μ) hχ n,
        Lp.coeFn_add (a • energyKernel (μ := μ) hσ n) (b • energyKernel (μ := μ) hψ n),
        Lp.coeFn_smul a (energyKernel (μ := μ) hσ n),
        Lp.coeFn_smul b (energyKernel (μ := μ) hψ n)] with p h₀ h₁ h₂ h₃ h₄ h₅ h₆ hle
      obtain ⟨hs, hp, hc⟩ : p.1 ≤ energyStop T σ n p.2 ∧ p.1 ≤ energyStop T ψ n p.2 ∧
        p.1 ≤ energyStop T χ n p.2 := by simpa only [le_min_iff] using hle
      rw [h₄, Pi.add_apply, h₅, h₆, Pi.smul_apply, Pi.smul_apply, h₁, h₂, h₃]
      simpa [energyTrunc, mem_stochIcc_zero_coe, hs, hp, hc, Function.uncurry] using h₀
    filter_upwards [continuousMod_eq_until hB hBc hρ hKer,
      itoContinuousMod_linearCombination hB hBc a b (energyKernel (μ := μ) hσ n)
        (energyKernel (μ := μ) hψ n)] with ω h₁ h₂ t ht hs hp hc
    rw [h₁ t ht (le_min hs (le_min hp hc)), h₂ t ht]
  filter_upwards [localItoMod_eq_energyMod hB hBc hσ, localItoMod_eq_energyMod hB hBc hψ,
    localItoMod_eq_energyMod hB hBc hχ, ae_all_iff.mpr hAgree] with ω h₁ h₂ h₃ h₄ t ht
  obtain ⟨n, hn⟩ := exists_nat_ge
    (max (energy T σ t ω) (max (energy T ψ t ω) (energy T χ t ω)))
  rw [max_le_iff, max_le_iff] at hn
  have hs := le_energyStop_of_lt hσ n ht (hn.1.trans_lt (lt_add_one _))
  have hp := le_energyStop_of_lt hψ n ht (hn.2.1.trans_lt (lt_add_one _))
  have hc := le_energyStop_of_lt hχ n ht (hn.2.2.trans_lt (lt_add_one _))
  rw [h₁ n t ht hs, h₂ n t ht hp, h₃ n t ht hc, h₄ n t ht hs hp hc]

/-- The local Itô integral of a difference is the difference of the integrals. -/
theorem localItoMod_sub (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : PathwiseSquareIntegrable ℱ T σ)
    (hψ : PathwiseSquareIntegrable ℱ T ψ)
    (hsub : PathwiseSquareIntegrable ℱ T fun s ω ↦ σ s ω - ψ s ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod hB hsub t ω = localItoMod hB hσ t ω - localItoMod hB hψ t ω := by
  filter_upwards [localItoMod_linearCombination hB hBc hσ hψ hsub 1 (-1)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by ring)] with ω h t ht
  rw [h t ht]
  ring

/-- The local Itô integral of a sum is the sum of the integrals. -/
theorem localItoMod_add (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : PathwiseSquareIntegrable ℱ T σ)
    (hψ : PathwiseSquareIntegrable ℱ T ψ)
    (hadd : PathwiseSquareIntegrable ℱ T fun s ω ↦ σ s ω + ψ s ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod hB hadd t ω = localItoMod hB hσ t ω + localItoMod hB hψ t ω := by
  simpa only [one_mul] using localItoMod_linearCombination hB hBc hσ hψ hadd 1 1
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by ring)

/-- The local Itô integral is homogeneous. -/
theorem localItoMod_const_mul (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (a : ℝ) (hσ : PathwiseSquareIntegrable ℱ T σ)
    (hmul : PathwiseSquareIntegrable ℱ T fun s ω ↦ a * σ s ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod hB hmul t ω = a * localItoMod hB hσ t ω := by
  filter_upwards [localItoMod_linearCombination hB hBc hσ hσ hmul a 0
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by ring)] with ω h t ht
  rw [h t ht]
  ring

/-- Integrands that agree for almost every path and time have the same integral. -/
theorem localItoMod_congr (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : PathwiseSquareIntegrable ℱ T σ)
    (hχ : PathwiseSquareIntegrable ℱ T χ)
    (h : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, χ s ω = σ s ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod hB hχ t ω = localItoMod hB hσ t ω := by
  filter_upwards [localItoMod_linearCombination hB hBc hσ hσ hχ 1 0
    (h.mono fun ω hω ↦ hω.mono fun s hs ↦ by rw [hs]; ring)] with ω h t ht
  rw [h t ht]
  ring

/-- The integral of a finite sum of integrands is the sum of the integrals. -/
theorem localItoMod_finsetSum {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownian W ℱ μ) (hWc : ∀ ω, Continuous fun t ↦ W t ω) {K : Type*}
    (S : Finset K) {ψ : K → ℝ≥0 → Ω → ℝ} (hψ : ∀ k, PathwiseSquareIntegrable ℱ T (ψ k))
    {χ : ℝ≥0 → Ω → ℝ} (hχ : PathwiseSquareIntegrable ℱ T χ)
    (h : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, χ s ω = ∑ k ∈ S, ψ k s ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod hW hχ t ω = ∑ k ∈ S, localItoMod hW (hψ k) t ω := by
  classical
  induction S using Finset.induction_on generalizing χ with
  | empty =>
    filter_upwards [localItoMod_linearCombination hW hWc hχ hχ hχ 0 0
      (h.mono fun ω hω ↦ hω.mono fun s hs ↦ by rw [hs]; simp)] with ω h1 t ht
    rw [h1 t ht]
    simp
  | insert k S hk ih =>
    have hsum : PathwiseSquareIntegrable ℱ T fun s ω ↦ ∑ k ∈ S, ψ k s ω :=
      ⟨Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ (hψ k).predictable,
        fun ω ↦ (memLp_finsetSum _ fun k _ ↦ (hψ k).memLp ω).integrable_sq⟩
    filter_upwards [ih hsum (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ rfl),
      localItoMod_linearCombination hW hWc (hψ k) hsum hχ 1 1
        (h.mono fun ω hω ↦ hω.mono fun s hs ↦ by rw [hs, Finset.sum_insert hk]; ring)]
      with ω h1 h2 t ht
    rw [h2 t ht, h1 t ht, Finset.sum_insert hk]
    ring

end Linear

end MathFinLib.FilteredIto.LocalIto

/-! ### The correlated driver -/

namespace MathFinLib.FilteredIto.CommonNoise

open MathFinLib.FilteredIto.CommonIntegral MathFinLib.FilteredIto.CommonProcessGeneral
  MathFinLib.FilteredIto.CommonHorizon MathFinLib.FilteredIto.LocalIto

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B Z W σ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

omit mΩ in
/-- The correlated noise of two continuous paths is continuous. -/
theorem continuous_correlatedNoise {ρ : ℝ} (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (ω : Ω) : Continuous fun t ↦ correlatedNoise ρ B Z t ω :=
  ((hBc ω).const_mul ρ).add ((hZc ω).const_mul (orthogonalWeight ρ))

/-- A constant factor of the kernel comes out of the `L²` integral with continuous paths. -/
theorem itoContinuousMod_smul_ae (hW : IsFilteredPreBrownian W ℱ μ)
    (hWc : ∀ ω, Continuous fun u : ℝ≥0 ↦ W u ω) {T : ℝ≥0} (c : ℝ)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, itoContinuousMod T hW.measurable_eval (c • φ) t ω
      = c * itoContinuousMod T hW.measurable_eval φ t ω := by
  have h := itoContinuousMod_linearCombination hW hWc c 0 φ φ
  rw [zero_smul, add_zero] at h
  exact h.mono fun ω hω t ht ↦ by rw [hω t ht, zero_mul, add_zero]

/-- **Rotation of the continuous integrals.** Almost surely, for every `t ≤ T`, the continuous
integral against the correlated noise is `ρ` times the `B`-integral plus `√(1 - ρ²)` times the
`Z`-integral. -/
theorem itoContinuousMod_correlated (hP : IsBrownianFamily ![B, Z] ℱ μ)
    (hBc : ∀ ω, Continuous fun u : ℝ≥0 ↦ B u ω) (hZc : ∀ ω, Continuous fun u : ℝ≥0 ↦ Z u ω)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) {T : ℝ≥0} (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, itoContinuousMod T (hP.correlated_brownian hρ).measurable_eval φ t ω
      = ρ * itoContinuousMod T hP.left.measurable_eval φ t ω
        + orthogonalWeight ρ * itoContinuousMod T hP.right.measurable_eval φ t ω := by
  have hWc := continuous_correlatedNoise (ρ := ρ) hBc hZc
  refine ae_forall_eq_of_continuousOn _
    (itoContinuousMod_continuousOn (hP.correlated_brownian hρ) T
      (hP.correlated_brownian hρ).measurable_eval hWc φ) ?_ fun t ht ↦ ?_
  · filter_upwards [itoContinuousMod_continuousOn hP.left T hP.left.measurable_eval hBc φ,
      itoContinuousMod_continuousOn hP.right T hP.right.measurable_eval hZc φ] with ω h1 h2
    exact (continuousOn_const.mul h1).add (continuousOn_const.mul h2)
  · have hrot := hP.itoIntegral_correlated hρ t (restrictKernel ht φ)
    rw [itoIntegralCLMT_restrictKernel (hP.correlated_brownian hρ) ht
        (hP.correlated_brownian hρ).measurable_eval,
      itoIntegralCLMT_restrictKernel hP.left ht hP.left.measurable_eval,
      itoIntegralCLMT_restrictKernel hP.right ht hP.right.measurable_eval] at hrot
    filter_upwards [itoContinuousMod_modification (hP.correlated_brownian hρ) T
        (hP.correlated_brownian hρ).measurable_eval hWc φ ht,
      itoContinuousMod_modification hP.left T hP.left.measurable_eval hBc φ ht,
      itoContinuousMod_modification hP.right T hP.right.measurable_eval hZc φ ht,
      Lp.coeFn_add (ρ • itoProcessCLM hP.left T t φ)
        (orthogonalWeight ρ • itoProcessCLM hP.right T t φ),
      Lp.coeFn_smul ρ (itoProcessCLM hP.left T t φ),
      Lp.coeFn_smul (orthogonalWeight ρ) (itoProcessCLM hP.right T t φ)]
      with ω e1 e2 e3 e4 e5 e6
    rw [e1, hrot, e4, Pi.add_apply, e5, e6, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, ← e2, ← e3]

/-- The local Itô integral is linear in the driver: against `ρ Z + √(1 - ρ²) Z'` it is the
combination of the integrals against `Z` and `Z'`. -/
theorem localItoMod_correlated {Z' : ℝ≥0 → Ω → ℝ} {ρ : ℝ} (h : IsBrownianFamily ![Z, Z'] ℱ μ)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω)
    (hρ : |ρ| ≤ 1) (hσ : PathwiseSquareIntegrable ℱ T σ) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod (h.correlated_brownian hρ) hσ t ω
      = ρ * localItoMod h.left hσ t ω + orthogonalWeight ρ * localItoMod h.right hσ t ω := by
  have hWc := continuous_correlatedNoise (ρ := ρ) hZc hZc'
  filter_upwards [localItoMod_eq_energyMod (h.correlated_brownian hρ) hWc hσ,
    localItoMod_eq_energyMod h.left hZc hσ, localItoMod_eq_energyMod h.right hZc' hσ,
    ae_all_iff.2 fun n ↦ itoContinuousMod_correlated h hZc hZc' hρ
      (energyKernel (μ := μ) hσ n)] with ω a b c d t ht
  obtain ⟨n, hn⟩ := exists_nat_ge (energy T σ t ω)
  have hle := le_energyStop_of_lt hσ n ht (hn.trans_lt (lt_add_one _))
  rw [a n t ht hle, b n t ht hle, c n t ht hle, d n t ht]

end MathFinLib.FilteredIto.CommonNoise
