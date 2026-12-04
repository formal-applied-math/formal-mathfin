/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Probability.Brownian.Ito.IntegralBase
public import MathFin.Probability.Brownian.Ito.ItoIntegralBrownian
public import MathFin.Probability.Brownian.Ito.ItoIntegralProcessIsometry
public import MathFin.Probability.Brownian.Ito.Filtered.CommonL2
public import MathFin.Probability.Brownian.Ito.Filtered.CommonLocality

/-!
# Locality of the Itô integral — in the sample space, and in time

The Itô integral is linear over the reals by construction — it is a CLM. It is
in fact linear over something much larger: over the **`𝓕_a`-measurable random
scalars**, provided the integrand lives on `(a, T]`. Concretely,

  `∫₀ᵀ Z·φ dB = Z·∫₀ᵀ φ dB`   whenever `Z` is `𝓕_a`-measurable and `φ = 0` on `[0,a]`.

This is the *locality* of the stochastic integral: what the integral does after
time `a` may be scaled by anything the past has already decided, and the scaling
commutes with the integration. It is the structural fact behind every "freeze
the past, integrate the future" argument — the multiplicative decomposition of a
Doléans exponential over a partition, the Markov/tower manipulations of
`∫ₐᵀ`, and the induction that builds a step-integrand Doléans exponential out of
the constant-integrand one. Nothing in the tower had it; it is proved here once,
for a general bounded (and then, by localisation, a general `L²`-compatible)
factor `Z`.

## The proof, and the definitional wrinkle it has to survive

`(t, ω) ↦ Z ω` is **not** a predictable process: predictability at times `t < a`
would force `Z` to be `𝓕_t`-measurable. What *is* predictable is `Z` switched on
after `a`,

  `afterFactor a Z (t, ω) = 𝟙_{a < t}·Z ω`,

because `Ioi a ×ˢ F` with `F ∈ 𝓕_a` is one of the generating predictable
rectangles. So the scaling operator `smulAdaptedCLM` multiplies by `afterFactor`,
which makes it a genuine norm-`≤ |C|` CLM on the *whole* of `L²(trim_T)` (a
`Z`-independent bonus: `Z = 1` gives the restriction-to-`(a,T]` projection
`restrictAfterCLM`), and the identity `Z·φ` for the coefficient is recovered
exactly on the integrands supported after `a` (`coeFn_smulAdapted`).

With that in place the proof is the standard two-step:

* **simple processes** — a `T`-bounded simple process `V` restarted at `a` and
  scaled by `Z` (`afterStepSP`) is again a `T`-bounded simple process: the
  rectangle `(p.1, p.2]` becomes `(a ⊔ p.1, p.2]`, and `Z·V(p)` is still
  measurable at the new left endpoint precisely because `a ≤ a ⊔ p.1`. Its
  elementary integral is `Z` times the unscaled one, term by term.
* **density** — both sides are continuous in `φ`, and the simple embeddings are
  dense (`simpleAssemblyHorizon_denseRange`), so `DenseRange.equalizer` closes it.

The unbounded corollary needs no dominated convergence: apply the bounded result
twice on the `𝓕_a`-set `{|Z| ≤ M}` — once with factor `𝟙` against the integrand
`Z·φ`, once with factor `𝟙·Z` against `φ` — the two scaled integrands coincide,
and `⋃_M {|Z| ≤ M} = Ω` finishes by countable union of a.e. statements.

The reusable abstraction extracted along the way is `mulBddCLM`: multiplication
by a bounded measurable function as a continuous operator on `L²`, for an
arbitrary measure. Both the integrand-side scaling (on `trim_T`) and the
sample-side scaling (on `μ`) are instances of it.

## Locality in time

The same word governs the time variable: an integrand that lives on one side of
a time `u` has an integral that lives on that side too. Both halves are read off
the time-indexed Itô isometry `‖(φ●B)_u‖² = ∫_{(0,u]} φ²`
(`ItoIntegralProcessGeneral.itoProcessCLM_norm_sq`):

* switched on only after `u` ⟹ `(φ●B)_u = 0` — its band energy is zero;
* switched off after `u` ⟹ `∫₀ᵀ φ dB = (φ●B)_u`, hence `𝓕_u`-measurable. Here the
  band energy is the *whole* energy, so the `𝓕_u`-projection of `∫₀ᵀ φ dB` has full
  norm; and a norm-preserving orthogonal projection is the identity on that vector
  (`condExpL2` is definitionally `Submodule.orthogonalProjectionOnto`, so the Hilbert
  API applies verbatim).

Subtracting the two gives `∫₀ᵀ 𝟙_{(u,T]}·φ dB = ∫₀ᵀ φ dB − (φ●B)_u`
(`itoIntegralCLM_restrictAfterCLM`): restricting an integrand to `(u,T]` removes
exactly the past of its integral. That is what turns a *terminal* identity, which is
all an Itô formula hands out, into an identity for an inner increment — the shape a
Doléans exponential over a partition needs.

## The sample-side form of the integrand hypothesis

`itoIntegralCLM_smulAdapted_of_memLp` asks for `Z·φ ∈ L²(trim)`, a statement about
the integrand. Callers that obtained `φ` from an Itô formula have no handle on it, but
do know `∫φ dB` explicitly, and so can check `Z·∫φ dB ∈ L²(μ)` instead. The isometry
says these are the same requirement, and `itoIntegralCLM_smul_of_memLp` performs the
transfer: truncating `Z` at level `M` gives genuine integrands whose energies *are* the
sample-side energies, uniformly bounded; they converge pointwise to `Z·φ`, and Fatou
carries the bound to the limit.

## Main results

The objects the statements are about are not declared here: `mulBddCLM`, `afterFactor` and
`abs_afterFactor_le` are in `IntegralBase`, and `smulAdaptedCLM`, `smulAdapted`,
`restrictAfterCLM` and `afterStepSP` (with their `coeFn` and simple-process lemmas) are in
`Filtered/CommonLocality`, for an arbitrary filtration, read here at `natFiltration`. What this
file proves is the locality of the natural-filtration CLM `itoIntegralCLM`:

* `itoIntegralCLM_smulAdapted` — **`𝓕_a`-linearity** for a bounded factor.
* `itoIntegralCLM_smulAdapted_of_memLp` — the same for an unbounded factor, under the
  integrand-side hypothesis `Z·φ ∈ L²(trim)`.
* `itoIntegralCLM_smul_of_memLp` — and under the sample-side hypothesis
  `Z·∫₀ᵀ φ dB ∈ L²(μ)` instead.
* `itoProcessCLM_eq_zero_of_vanishes_before` — an integrand switched on only after `u` has
  `(φ●B)_u = 0`.
* `itoIntegralCLM_eq_itoProcessCLM_of_vanishes_after` — one switched off after `u` has
  `∫₀ᵀ φ dB = (φ●B)_u`, hence a `𝓕_u`-measurable integral.
* `itoIntegralCLM_restrictAfterCLM` — restricting an integrand to `(u,T]` subtracts exactly
  `(φ●B)_u` from its integral.

## Tags

locality of stochastic integral, Itô integral, adapted scalar, predictable process,
simple processes, time locality, MSC 60H05, MSC 60G07
-/

@[expose] public section

namespace MathFin
open MathFin.FilteredIto.CommonLocality (afterStepSP coeFn_restrictAfterCLM coeFn_smulAdaptedCLM
    coeFn_smulAdapted_afterFactor itoSimple_afterStepSP_smul measurable_afterFactor
    restrictAfterCLM restrictAfterCLM_eq simpleAssembly_T_afterStepSP smulAdapted smulAdaptedCLM)

open MeasureTheory ProbabilityTheory Filter ItoIntegralCLM ItoIntegralL2
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)

/-! ### `𝓕_a`-linearity -/

/-- **`𝓕_a`-linearity of the Itô integral.** A bounded `𝓕_a`-measurable factor
passes through the stochastic integral of an integrand supported on `(a, T]`. -/
theorem itoIntegralCLM_smulAdapted (T a : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (Z : Ω → ℝ) (hZm : Measurable[ItoIntegralL2.natFiltration hBmeas a] Z)
    (C : ℝ) (hZb : ∀ ω, |Z ω| ≤ C)
    (φ : Lp ℝ 2 (trimMeasure (μ := μ) T hBmeas))
    (hφ : ∀ᵐ p ∂(trimMeasure (μ := μ) T hBmeas), p.1 ≤ a → φ p = 0) :
    ⇑(itoIntegralCLM hB T hBmeas (smulAdapted T a hBmeas Z hZm C hZb φ))
      =ᵐ[μ] fun ω ↦ Z ω * itoIntegralCLM hB T hBmeas φ ω := by
  -- multiplication by `Z` on the sample side
  have hZmΩ : Measurable Z := hZm.mono ((ItoIntegralL2.natFiltration hBmeas).le a) le_rfl
  -- the two continuous maps agree on the dense simple embeddings, hence everywhere
  have hEq : (itoIntegralCLM hB T hBmeas).comp (smulAdaptedCLM T a hBmeas Z hZm C hZb)
      = (mulBddCLM μ hZmΩ hZb).comp
          ((itoIntegralCLM hB T hBmeas).comp (restrictAfterCLM T a hBmeas)) := by
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    refine congrFun (DenseRange.equalizer (simpleAssemblyHorizon_denseRange (μ := μ) T hBmeas)
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
      (funext fun V ↦ ?_)) ψ
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
    -- `V` restarted at `a` unscaled: the `Z = 1` companion of `afterStepSP … Z … V`.
    set U := afterStepSP T a hBmeas (fun _ ↦ (1 : ℝ)) measurable_const 1 (fun _ ↦ abs_one.le) V
    rw [← simpleAssembly_T_afterStepSP T a hBmeas Z hZm C hZb V,
      show restrictAfterCLM T a hBmeas (simpleAssemblyHorizon (μ := μ) T hBmeas V)
          = simpleAssemblyHorizon (μ := μ) T hBmeas U from
        (simpleAssembly_T_afterStepSP T a hBmeas (fun _ ↦ (1 : ℝ)) measurable_const 1
          (fun _ ↦ abs_one.le) V).symm,
      itoIntegralCLM_simpleAssemblyHorizon, itoIntegralCLM_simpleAssemblyHorizon]
    refine Lp.ext ?_
    filter_upwards [(FilteredIto.CommonL2.memLp_itoSimple (hB.isFilteredPreBrownian hBmeas) hBmeas
        (afterStepSP T a hBmeas Z hZm C hZb V).val).coeFn_toLp,
      coeFn_mulBddCLM μ hZmΩ hZb
          (FilteredIto.CommonL2.itoSimpleLp (hB.isFilteredPreBrownian hBmeas) hBmeas U.val),
      (FilteredIto.CommonL2.memLp_itoSimple (hB.isFilteredPreBrownian hBmeas) hBmeas
          U.val).coeFn_toLp] with ω f1 f2 f3
    rw [show (FilteredIto.CommonL2.itoSimpleLp (hB.isFilteredPreBrownian hBmeas) hBmeas
          (afterStepSP T a hBmeas Z hZm C hZb V).val : Ω → ℝ) ω
        = FilteredIto.CommonL2.itoSimple hBmeas
          (afterStepSP T a hBmeas Z hZm C hZb V).val ω from f1,
      f2, show (FilteredIto.CommonL2.itoSimpleLp (hB.isFilteredPreBrownian hBmeas) hBmeas U.val : Ω
          → ℝ) ω
        = FilteredIto.CommonL2.itoSimple hBmeas U.val ω from f3]
    exact itoSimple_afterStepSP_smul T a hBmeas Z hZm C hZb V ω
  have h1 := DFunLike.congr_fun hEq φ
  simp only [ContinuousLinearMap.comp_apply, restrictAfterCLM_eq T a hBmeas φ hφ] at h1
  rw [show smulAdapted T a hBmeas Z hZm C hZb φ
      = smulAdaptedCLM T a hBmeas Z hZm C hZb φ from rfl, h1]
  exact coeFn_mulBddCLM μ hZmΩ hZb _

/-- **Unbounded `Z`.** The hypothesis is exactly that the *product* `Z·φ` is a
legitimate `L²` integrand; nothing is assumed about the moments of `Z` alone.
Localise on the `𝓕_a`-sets `{|Z| ≤ M}`: on each of them the bounded theorem
applies twice — with factor `𝟙_{|Z|≤M}` against the integrand `Z·φ`, and with
factor `𝟙_{|Z|≤M}·Z` against `φ` — and the two scaled integrands coincide. The
sets exhaust `Ω`, so the a.e. identities glue. -/
theorem itoIntegralCLM_smulAdapted_of_memLp (T a : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (Z : Ω → ℝ) (hZm : Measurable[ItoIntegralL2.natFiltration hBmeas a] Z)
    (φ : Lp ℝ 2 (trimMeasure (μ := μ) T hBmeas))
    (hφ : ∀ᵐ p ∂(trimMeasure (μ := μ) T hBmeas), p.1 ≤ a → φ p = 0)
    (hZφ : MemLp (fun p : ℝ≥0 × Ω ↦ Z p.2 * φ p) 2 (trimMeasure (μ := μ) T hBmeas)) :
    ⇑(itoIntegralCLM hB T hBmeas (hZφ.toLp _))
      =ᵐ[μ] fun ω ↦ Z ω * itoIntegralCLM hB T hBmeas φ ω := by
  set ψ := hZφ.toLp (fun p : ℝ≥0 × Ω ↦ Z p.2 * φ p)
  have hψ : ∀ᵐ p ∂(trimMeasure (μ := μ) T hBmeas), p.1 ≤ a → ψ p = 0 := by
    filter_upwards [hZφ.coeFn_toLp, hφ] with p e1 e2 h
    rw [show (ψ : ℝ≥0 × Ω → ℝ) p = Z p.2 * (φ : ℝ≥0 × Ω → ℝ) p from e1, e2 h, mul_zero]
  have key : ∀ M : ℕ, ∀ᵐ ω ∂μ, |Z ω| ≤ (M : ℝ) →
      (itoIntegralCLM hB T hBmeas ψ) ω = Z ω * (itoIntegralCLM hB T hBmeas φ) ω := by
    intro M
    have hAm : MeasurableSet[ItoIntegralL2.natFiltration hBmeas a] {ω | |Z ω| ≤ (M : ℝ)} := by
      rw [show {ω | |Z ω| ≤ (M : ℝ)} = Z ⁻¹' (Set.Icc (-(M : ℝ)) (M : ℝ)) from by
        ext ω; simp [abs_le]]
      exact hZm measurableSet_Icc
    have hg1m : Measurable[ItoIntegralL2.natFiltration hBmeas a]
        (Set.indicator {ω | |Z ω| ≤ (M : ℝ)} (fun _ ↦ (1 : ℝ))) := measurable_const.indicator hAm
    have hg1b (ω : Ω) : |Set.indicator {ω | |Z ω| ≤ (M : ℝ)} (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
      by_cases hm : ω ∈ {ω | |Z ω| ≤ (M : ℝ)}
      · simp [Set.indicator_of_mem hm]
      · simp [Set.indicator_of_notMem hm]
    have hgZm : Measurable[ItoIntegralL2.natFiltration hBmeas a]
        (Set.indicator {ω | |Z ω| ≤ (M : ℝ)} Z) := hZm.indicator hAm
    have hgZb (ω : Ω) : |Set.indicator {ω | |Z ω| ≤ (M : ℝ)} Z ω| ≤ (M : ℝ) := by
      by_cases hm : ω ∈ {ω | |Z ω| ≤ (M : ℝ)}
      · rw [Set.indicator_of_mem hm]; exact hm
      · simp [Set.indicator_of_notMem hm]
    have E1 := itoIntegralCLM_smulAdapted hB T a hBmeas _ hg1m 1 hg1b ψ hψ
    have E2 := itoIntegralCLM_smulAdapted hB T a hBmeas _ hgZm (M : ℝ) hgZb φ hφ
    have hsame : smulAdapted T a hBmeas _ hg1m 1 hg1b ψ
        = smulAdapted T a hBmeas _ hgZm (M : ℝ) hgZb φ := by
      refine Lp.ext ?_
      filter_upwards [coeFn_smulAdapted_afterFactor T a hBmeas _ hg1m 1 hg1b ψ,
        coeFn_smulAdapted_afterFactor T a hBmeas _ hgZm (M : ℝ) hgZb φ,
        hZφ.coeFn_toLp] with p f1 f2 f3
      rw [f1, f2, show (ψ : ℝ≥0 × Ω → ℝ) p = Z p.2 * (φ : ℝ≥0 × Ω → ℝ) p from f3]
      simp only [afterFactor]
      split_ifs with h
      · by_cases hm : p.2 ∈ {ω | |Z ω| ≤ (M : ℝ)}
        · simp [Set.indicator_of_mem hm]
        · simp [Set.indicator_of_notMem hm]
      · rw [zero_mul, zero_mul]
    rw [hsame] at E1
    filter_upwards [E1, E2] with ω h1 h2 hω
    have hmem : ω ∈ {ω | |Z ω| ≤ (M : ℝ)} := hω
    have h3 := h1.symm.trans h2
    rwa [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, one_mul] at h3
  filter_upwards [ae_all_iff.mpr key] with ω hω
  obtain ⟨M, hM⟩ := exists_nat_ge |Z ω|
  exact hω M hM

/-- **The hypothesis in its sample-side form.** `itoIntegralCLM_smulAdapted_of_memLp`
asks for `Z·φ ∈ L²(trim)`; a caller whose `φ` came out of an Itô formula knows nothing
about it, but does know `∫φ dB`, and so can offer `Z·∫φ dB ∈ L²(μ)` instead. The Itô
isometry makes these the same requirement: truncating `Z` at level `M` gives genuine
integrands `𝟙_{|Z|≤M}·Z·φ` whose energies *are* the sample-side energies
`‖𝟙_{|Z|≤M}·Z·∫φ dB‖ ≤ ‖Z·∫φ dB‖`, uniformly bounded; they converge pointwise to `Z·φ`,
so Fatou bounds its energy too. The extra `⇑ψ =ᵐ Z·φ` conclusion is what lets a caller
inherit the *support* of `φ`. -/
theorem itoIntegralCLM_smul_of_memLp (T a : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (Z : Ω → ℝ) (hZm : Measurable[ItoIntegralL2.natFiltration hBmeas a] Z)
    (φ : Lp ℝ 2 (trimMeasure (μ := μ) T hBmeas))
    (hφ : ∀ᵐ p ∂(trimMeasure (μ := μ) T hBmeas), p.1 ≤ a → φ p = 0)
    (hZI : MemLp (fun ω ↦ Z ω * itoIntegralCLM hB T hBmeas φ ω) 2 μ) :
    ∃ ψ : Lp ℝ 2 (trimMeasure (μ := μ) T hBmeas),
      (⇑ψ =ᵐ[trimMeasure (μ := μ) T hBmeas] fun p ↦ Z p.2 * φ p) ∧
      ⇑(itoIntegralCLM hB T hBmeas ψ)
        =ᵐ[μ] fun ω ↦ Z ω * itoIntegralCLM hB T hBmeas φ ω := by
  -- the truncations `Z_M = 𝟙_{|Z| ≤ M}·Z`, bounded and `𝓕_a`-measurable
  have hAm (M : ℕ) : MeasurableSet[ItoIntegralL2.natFiltration hBmeas a]
      {ω | |Z ω| ≤ (M : ℝ)} := by
    rw [show {ω | |Z ω| ≤ (M : ℝ)} = Z ⁻¹' (Set.Icc (-(M : ℝ)) (M : ℝ)) from by
      ext ω; simp [abs_le]]
    exact hZm measurableSet_Icc
  have hZMm (M : ℕ) : Measurable[ItoIntegralL2.natFiltration hBmeas a]
      (Set.indicator {ω | |Z ω| ≤ (M : ℝ)} Z) := hZm.indicator (hAm M)
  have hZMb (M : ℕ) (ω : Ω) : |Set.indicator {ω | |Z ω| ≤ (M : ℝ)} Z ω| ≤ (M : ℝ) := by
    by_cases hm : ω ∈ {ω | |Z ω| ≤ (M : ℝ)}
    · rw [Set.indicator_of_mem hm]; exact hm
    · simp [Set.indicator_of_notMem hm]
  -- their energies are bounded by the sample-side one, through the Itô isometry
  have hbound (M : ℕ) :
      ‖smulAdapted T a hBmeas _ (hZMm M) (M : ℝ) (hZMb M) φ‖ ≤ ‖hZI.toLp _‖ := by
    rw [← itoIntegralCLM_norm hB T hBmeas (smulAdapted T a hBmeas _ (hZMm M) (M : ℝ) (hZMb M) φ)]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [itoIntegralCLM_smulAdapted hB T a hBmeas _ (hZMm M) (M : ℝ) (hZMb M) φ hφ,
      hZI.coeFn_toLp] with ω h1 h2
    rw [h1, h2, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    by_cases hm : ω ∈ {ω | |Z ω| ≤ (M : ℝ)}
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm, abs_zero]; exact abs_nonneg _
  -- Fatou: the limit integrand `Z·φ` inherits the bound
  have hZφ : MemLp (fun p : ℝ≥0 × Ω ↦ Z p.2 * φ p) 2 (trimMeasure (μ := μ) T hBmeas) := by
    have hmeas : AEStronglyMeasurable[(ItoIntegralL2.natFiltration (mΩ := mΩ) hBmeas).predictable]
        (fun p : ℝ≥0 × Ω ↦ Z p.2 * φ p) (trimMeasure (μ := μ) T hBmeas) := by
      refine AEStronglyMeasurable.congr
        ((measurable_afterFactor hBmeas hZm).stronglyMeasurable.aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable φ)) ?_
      filter_upwards [hφ] with p hp
      simp only [Pi.mul_apply, afterFactor]
      split_ifs with hc
      · rfl
      · rw [hp (not_lt.mp hc), mul_zero, mul_zero]
    have hlim : ∀ᵐ p ∂(trimMeasure (μ := μ) T hBmeas),
        Tendsto (fun M : ℕ ↦
            (smulAdapted T a hBmeas _ (hZMm M) (M : ℝ) (hZMb M) φ : ℝ≥0 × Ω → ℝ) p)
          atTop (𝓝 (Z p.2 * φ p)) := by
      filter_upwards [ae_all_iff.mpr (fun M : ℕ ↦
        coeFn_smulAdapted_afterFactor T a hBmeas _ (hZMm M) (M : ℝ) (hZMb M) φ), hφ] with p hall hp
      rcases le_or_gt p.1 a with hle | hlt
      · have hz (M : ℕ) :
            (smulAdapted T a hBmeas _ (hZMm M) (M : ℝ) (hZMb M) φ : ℝ≥0 × Ω → ℝ) p = 0 := by
          rw [hall M]
          simp only [afterFactor, ite_eq_right (not_lt.mpr hle), zero_mul]
        simp only [hz, hp hle, mul_zero]
        exact tendsto_const_nhds
      · refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [eventually_ge_atTop ⌈|Z p.2|⌉₊] with M hM
        have hmem : p.2 ∈ {ω | |Z ω| ≤ (M : ℝ)} :=
          (Nat.le_ceil |Z p.2|).trans (Nat.cast_le.mpr hM)
        rw [hall M]
        simp only [afterFactor, ite_eq_left hlt, Set.indicator_of_mem hmem]
    have hle : atTop.liminf (fun M : ℕ ↦ eLpNorm
        (⇑(smulAdapted T a hBmeas _ (hZMm M) (M : ℝ) (hZMb M) φ)) 2
          (trimMeasure (μ := μ) T hBmeas))
        ≤ ENNReal.ofReal ‖hZI.toLp (fun ω ↦ Z ω * itoIntegralCLM hB T hBmeas φ ω)‖ := by
      refine liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun M ↦ ?_)
      rw [show eLpNorm (⇑(smulAdapted T a hBmeas _ (hZMm M) (M : ℝ) (hZMb M) φ)) 2
            (trimMeasure (μ := μ) T hBmeas)
          = ENNReal.ofReal ‖smulAdapted T a hBmeas _ (hZMm M) (M : ℝ) (hZMb M) φ‖ from by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]]
      exact ENNReal.ofReal_le_ofReal (hbound M)
    exact memLp_iff.2 (lt_of_le_of_lt ((MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun M : ℕ ↦ Lp.aestronglyMeasurable
        (smulAdapted T a hBmeas _ (hZMm M) (M : ℝ) (hZMb M) φ)) _ hmeas hlim).trans hle)
      ENNReal.ofReal_lt_top)
  exact ⟨hZφ.toLp _, hZφ.coeFn_toLp,
    itoIntegralCLM_smulAdapted_of_memLp hB T a hBmeas Z hZm φ hφ hZφ⟩

/-! ### Locality in time -/

section TimeLocality

open ItoIntegralProcessGeneral

/-- **An integrand switched on only after `u` has not yet moved at `u`.** By the
time-indexed Itô isometry the energy of `(φ●B)_u` is `∫_{(0,u]} φ²`, which vanishes
when `φ` does. -/
theorem itoProcessCLM_eq_zero_of_vanishes_before (T u : ℝ≥0) (huT : u ≤ T)
    (hBmeas : ∀ t, Measurable (B t)) (φ : Lp ℝ 2 (trimMeasure (μ := μ) T hBmeas))
    (hφ : ∀ᵐ p ∂(trimMeasure (μ := μ) T hBmeas), p.1 ≤ u → φ p = 0) :
    itoProcessCLM hB T u hBmeas φ = 0 := by
  have hzero : ∫ z in (Set.Ioc 0 u ×ˢ (Set.univ : Set Ω)), (φ z) ^ 2
      ∂(trimMeasure (μ := μ) T hBmeas) = 0 := by
    have hae : ∀ᵐ z ∂((trimMeasure (μ := μ) T hBmeas).restrict
        (Set.Ioc 0 u ×ˢ (Set.univ : Set Ω))), (φ z) ^ 2 = 0 := by
      rw [ae_restrict_iff' (measurableSet_band u hBmeas)]
      filter_upwards [hφ] with z hz hzmem
      rw [hz hzmem.1.2]
      ring
    rw [integral_congr_ae hae, integral_zero]
  refine norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ?_)
  rw [itoProcessCLM_norm_sq hB huT hBmeas φ, hzero]

/-- **An integrand switched off after `u` has already finished at `u`**: its Itô
integral over `[0,T]` is the Itô-integral *process* at time `u`, hence
`𝓕_u`-measurable. The energy of `(φ●B)_u` is `∫_{(0,u]} φ² = ‖φ‖² = ‖∫₀ᵀ φ dB‖²`, so
the `𝓕_u`-projection of `∫₀ᵀ φ dB` has full norm — and an orthogonal projection that
preserves the norm is the identity on that vector. -/
theorem itoIntegralCLM_eq_itoProcessCLM_of_vanishes_after (T u : ℝ≥0) (huT : u ≤ T)
    (hBmeas : ∀ t, Measurable (B t)) (φ : Lp ℝ 2 (trimMeasure (μ := μ) T hBmeas))
    (hφ : ∀ᵐ p ∂(trimMeasure (μ := μ) T hBmeas), u < p.1 → φ p = 0) :
    itoIntegralCLM hB T hBmeas φ = itoProcessCLM hB T u hBmeas φ := by
  have : Fact ((ItoIntegralL2.natFiltration hBmeas u : MeasurableSpace Ω) ≤ mΩ) :=
    ⟨(ItoIntegralL2.natFiltration hBmeas).le u⟩
  set X := itoIntegralCLM hB T hBmeas φ with hX
  -- the band energy is the whole energy: `φ` is carried by `(0,u]`
  have hband : ∫ z in (Set.Ioc 0 u ×ˢ (Set.univ : Set Ω)), (φ z) ^ 2
      ∂(trimMeasure (μ := μ) T hBmeas)
      = ∫ z, (φ z) ^ 2 ∂(trimMeasure (μ := μ) T hBmeas) := by
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [hφ, ae_fst_mem_Ioc_trimMeasure (μ := μ) T hBmeas] with z hz hzT hznot
    rw [hz (by by_contra hc; exact hznot ⟨⟨hzT.1, not_lt.mp hc⟩, Set.mem_univ _⟩)]
    ring
  have hnorm :
      ‖(condExpL2 ℝ ℝ ((ItoIntegralL2.natFiltration hBmeas).le u) X : Lp ℝ 2 μ)‖ = ‖X‖ := by
    have hsq : ‖itoProcessCLM hB T u hBmeas φ‖ ^ 2 = ‖X‖ ^ 2 := by
      rw [itoProcessCLM_norm_sq hB huT hBmeas φ, hband, hX, itoIntegralCLM_norm hB T hBmeas φ,
        lp_two_norm_sq φ]
    rw [← itoProcessCLM_eq_condExpL2 hB T u hBmeas φ]
    have hs := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hs
  rw [itoProcessCLM_eq_condExpL2 hB T u hBmeas φ]
  have hcoe : ((condExpL2 ℝ ℝ ((ItoIntegralL2.natFiltration hBmeas).le u) X : Lp ℝ 2 μ))
      = (lpMeas ℝ ℝ (ItoIntegralL2.natFiltration hBmeas u) 2 μ).starProjection X := rfl
  rw [hcoe] at hnorm ⊢
  exact (Submodule.starProjection_eq_self_iff.mpr
    ((Submodule.mem_iff_norm_starProjection _ X).mpr hnorm)).symm

/-- **Restricting an integrand to `(u,T]` removes exactly the past of the integral.**
`∫₀ᵀ 𝟙_{(u,T]}·φ dB = ∫₀ᵀ φ dB − (φ●B)_u`: the complementary piece `𝟙_{(0,u]}·φ` is
switched off after `u`, so its integral is the process value at `u`
(`itoIntegralCLM_eq_itoProcessCLM_of_vanishes_after`), and the restriction itself
contributes nothing at `u` (`itoProcessCLM_eq_zero_of_vanishes_before`). This is the
lemma that converts a terminal Itô identity into one for an inner increment. -/
theorem itoIntegralCLM_restrictAfterCLM (T u : ℝ≥0) (huT : u ≤ T)
    (hBmeas : ∀ t, Measurable (B t)) (φ : Lp ℝ 2 (trimMeasure (μ := μ) T hBmeas)) :
    itoIntegralCLM hB T hBmeas (restrictAfterCLM T u hBmeas φ)
      = itoIntegralCLM hB T hBmeas φ - itoProcessCLM hB T u hBmeas φ := by
  set R := restrictAfterCLM T u hBmeas φ
  have hafter : ∀ᵐ p ∂(trimMeasure (μ := μ) T hBmeas), p.1 ≤ u → R p = 0 := by
    filter_upwards [coeFn_restrictAfterCLM T u hBmeas φ] with p hp hpu
    rw [hp, ite_eq_right (not_lt.mpr hpu)]
  have hbefore : ∀ᵐ p ∂(trimMeasure (μ := μ) T hBmeas), u < p.1 → (φ - R) p = 0 := by
    filter_upwards [coeFn_restrictAfterCLM T u hBmeas φ, Lp.coeFn_sub φ R] with p hp hsub hpu
    rw [hsub, Pi.sub_apply, hp, ite_eq_left hpu, sub_self]
  have hkey : itoIntegralCLM hB T hBmeas (φ - R) = itoProcessCLM hB T u hBmeas φ := by
    rw [itoIntegralCLM_eq_itoProcessCLM_of_vanishes_after hB T u huT hBmeas (φ - R) hbefore,
      map_sub, itoProcessCLM_eq_zero_of_vanishes_before hB T u huT hBmeas R hafter, sub_zero]
  rw [← hkey, map_sub]
  abel

end TimeLocality

end MathFin
