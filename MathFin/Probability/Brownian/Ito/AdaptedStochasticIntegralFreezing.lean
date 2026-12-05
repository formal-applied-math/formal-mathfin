/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Probability.Brownian.Ito.ItoIntegralRiemannBridgeAdapted
public import MathFin.Probability.Brownian.Ito.ItoIntegralAgainstMartingale
public import MathFin.Probability.Brownian.Ito.ItoIntegralCovariation
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Order.SuccPred.IntervalSucc
public import MathFin.Probability.Brownian.Ito.Filtered.CommonL2

/-! # Freezing an adapted integrand on a partition

Step B1 of the adapted-coefficient Itô formula
(`docs/specs/2026-07-05-adapted-ito-formula-design.md`, status of 2026-10-03). Take a bounded
adapted `σ` with continuous paths and the Itô integral process `M = σ●B` (`itoProcessCLM` of
`processToLp σ`). On each cell `(tₖ, tₖ₊₁]` of the uniform partition `tₖ = kT/n`, freeze the
integrand at the left end, replacing the increment `ΔMₖ` by `σ(tₖ)·ΔBₖ`. The
defects

  `Dₖ = ΔMₖ − σ(tₖ)·ΔBₖ`

are small in the sense the quadratic variation needs: `∑ₖ ‖Dₖ‖²_{L²} → 0`
(`tendsto_sum_norm_sq_freezingDefect`).

The proof is short because its pieces exist. Each `Dₖ` is the Itô integral of
`𝟙_{(tₖ,tₖ₊₁]}·(σ − σ(tₖ))` (`freezingDefect_eq`: the band identity minus the elementary integral),
so defects on distinct cells are orthogonal (`inner_freezingDefect_eq_zero`: disjoint supports, and
an isometry preserves inner products). Their sum is the error of the frozen Riemann–Itô sum,
`∫σ dB − ∑ σ(tₖ)·ΔBₖ` (`sum_freezingDefect`): the increments of `M` telescope to `M_T = ∫σ dB`, and
the frozen increments assemble into the elementary integral of the step process. By Pythagoras the
squared norms of the defects sum to the squared norm of that error (`sum_norm_sq_freezingDefect`),
which tends to `0` by `itoIntegralCLM_of_bdd_adapted_cont`.

## Main definitions

* `cellStep`: the frozen step `σ(tₖ)·𝟙_{(tₖ, tₖ₊₁]}` on the `k`-th cell of the uniform
  partition.
* `cellIntegrand`: the integrand `𝟙_{(tₖ, tₖ₊₁]}·(σ − σ(tₖ))` of the freezing defect, as a class in
  the Itô-integrand space.
* `freezingDefect`: the Itô integral of `cellIntegrand`; it equals `ΔMₖ − σ(tₖ)·ΔBₖ` for
  `M = σ●B` (`freezingDefect_eq`).

## Main results

* `tendsto_sum_norm_sq_freezingDefect` — `∑ₖ ‖ΔMₖ − σ(tₖ)·ΔBₖ‖² → 0`.
* `coeFn_freezingDefect` — the defect, pointwise.
* `inner_freezingDefect_eq_zero`, `sum_freezingDefect` — orthogonality and telescoping.
* `sum_norm_sq_freezingDefect` — `∑ₖ ‖Dₖ‖² = ‖∫σ dB − ∑ σ(tₖ)·ΔBₖ‖²`.
* `norm_sum_sq_of_pairwise_inner_eq_zero` — Pythagoras for a finite orthogonal family, from
  `OrthogonalFamily.norm_sum`.

## Tags

frozen integrand, Itô integral, quadratic variation, Riemann–Itô sum, Itô isometry, MSC 60H05,
MSC 60G44
-/

@[expose] public section

open MathFin.ItoIntegralL2 (natFiltration)
open MathFin.FilteredIto.CommonLocality (stepSP itoSimple_stepSP)
open MathFin.FilteredIto.CommonPredictable (trimMeasureT TBoundedSP simpleAssemblyT
    memLp_uncurry_trimMeasureT)
namespace MathFin
namespace AdaptedStochasticIntegralFreezing

open MeasureTheory ProbabilityTheory Filter Topology
open ItoIntegralL2 ItoIntegralCLM ItoIntegralProcessGeneral ItoIntegralRiemannBridge
  ItoIntegralAgainstMartingale ItoIntegralBrownian ItoIntegralCovariation QuadraticVariationL2
open MathFin.FilteredIto.CommonL2 (itoSimpleLp memLp_itoSimple)
open scoped NNReal InnerProductSpace

/-! ### Pythagoras for a finite orthogonal family -/

section Pythagoras

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-- **Pythagoras for a finite family**: the squared norm of a sum of pairwise orthogonal vectors is
the sum of their squared norms. `OrthogonalFamily.norm_sum`, for the lines the vectors span. -/
theorem norm_sum_sq_of_pairwise_inner_eq_zero (s : Finset ι) (f : ι → E)
    (h : Pairwise fun i j ↦ ⟪f i, f j⟫_ℝ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have hV : OrthogonalFamily ℝ (fun i ↦ ↥(ℝ ∙ f i)) fun i ↦ (ℝ ∙ f i).subtypeₗᵢ :=
    orthogonalFamily_iff_pairwise.2 fun i j hij ↦ Submodule.isOrtho_span.2 fun u hu v hv ↦ by
      rw [Set.mem_singleton_iff.1 hu, Set.mem_singleton_iff.1 hv]
      exact h hij
  simpa using hV.norm_sum (fun i ↦ ⟨f i, Submodule.mem_span_singleton_self (f i)⟩) s

end Pythagoras

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
  {σ : ℝ≥0 → Ω → ℝ}
  (hadap : ∀ t, StronglyMeasurable[(natFiltration hBmeas t : MeasurableSpace Ω)] (σ t))
  (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ σ t ω)) {C : ℝ} (hbdd : ∀ t ω, |σ t ω| ≤ C)

/-! ### The cells of the uniform partition -/

/-- The frozen step on the `k`-th cell of the uniform partition, `σ(tₖ)·𝟙_{(tₖ, tₖ₊₁]}`: the
summands of `stepσ`. -/
noncomputable def cellStep (n : ℕ) (k : {x // x ∈ Finset.range n}) : TBoundedSP T
    (natFiltration hBmeas) :=
  stepSP hBmeas (a := unifPart T n k.1) (b := unifPart T n (k.1 + 1))
    (unifPart_mono T n (Nat.le_succ k.1)) (unifPart_le_T (Finset.mem_range.mp k.2))
    (φ := σ (unifPart T n k.1)) (hadap (unifPart T n k.1)).measurable
    (M := C) (fun ω ↦ hbdd (unifPart T n k.1) ω)

theorem stepσ_eq_sum_cellStep (n : ℕ) :
    stepσ hBmeas hadap hbdd T n = ∑ k ∈ (Finset.range n).attach, cellStep T hBmeas hadap hbdd n k :=
  rfl

/-- The frozen step is `σ(tₖ)` on its cell and `0` off it. -/
theorem uncurry_cellStep (n : ℕ) (k : {x // x ∈ Finset.range n}) (z : ℝ≥0 × Ω) :
    Function.uncurry ⇑(cellStep T hBmeas hadap hbdd n k).val z
      = (Set.Ioc (unifPart T n k.1) (unifPart T n (k.1 + 1))).indicator
          (fun _ ↦ σ (unifPart T n k.1) z.2) z.1 := by
  change ⇑(cellStep T hBmeas hadap hbdd n k).val z.1 z.2 = _
  rw [SimpleProcess.apply_eq]
  simp only [cellStep, stepSP]
  rw [Finsupp.sum_single_index (by simp)]
  simp

/-! ### The freezing defect -/

/-- The integrand of the freezing defect on the `k`-th cell, `𝟙_{(tₖ, tₖ₊₁]}·(σ − σ(tₖ))`, as a
class in the Itô-integrand space. -/
noncomputable def cellIntegrand (n : ℕ) (k : {x // x ∈ Finset.range n}) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) :=
  bandRestrict T (unifPart T n k.1) (unifPart T n (k.1 + 1)) hBmeas
      (processToLp T hBmeas hadap hcont hbdd)
    - simpleAssemblyT T (natFiltration hBmeas) (cellStep T hBmeas hadap hbdd n k)

/-- **The freezing defect** on the `k`-th cell: the Itô integral of `cellIntegrand`, which is
`ΔMₖ − σ(tₖ)·ΔBₖ` for `M = σ●B` (`coeFn_freezingDefect`). -/
noncomputable def freezingDefect (n : ℕ) (k : {x // x ∈ Finset.range n}) : Lp ℝ 2 μ :=
  itoIntegralCLM hB T hBmeas (cellIntegrand T hBmeas hadap hcont hbdd n k)

/-- The cell integrand is `σ − σ(tₖ)` on its cell and `0` off it. -/
theorem coeFn_cellIntegrand (n : ℕ) (k : {x // x ∈ Finset.range n}) :
    ⇑(cellIntegrand (μ := μ) T hBmeas hadap hcont hbdd n k)
        =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)]
      fun z ↦ (Set.Ioc (unifPart T n k.1) (unifPart T n (k.1 + 1))).indicator (fun _ ↦ (1 : ℝ)) z.1
        * (σ z.1 z.2 - σ (unifPart T n k.1) z.2) := by
  filter_upwards [Lp.coeFn_sub (bandRestrict T (unifPart T n k.1) (unifPart T n (k.1 + 1)) hBmeas
      (processToLp T hBmeas hadap hcont hbdd))
      (simpleAssemblyT T (natFiltration hBmeas) (cellStep T hBmeas hadap hbdd n k)),
    coeFn_bandRestrict T (unifPart T n k.1) (unifPart T n (k.1 + 1))
      (unifPart_mono T n (Nat.le_succ k.1)) hBmeas (processToLp T hBmeas hadap hcont hbdd),
    processToLp_coeFn T hBmeas hadap hcont hbdd,
    (memLp_uncurry_trimMeasureT T (natFiltration hBmeas) (cellStep T hBmeas hadap hbdd n
        k).val).coeFn_toLp]
    with z hsub hband hφ hstep
  rw [cellIntegrand, hsub, Pi.sub_apply, hband, hφ]
  rw [show (simpleAssemblyT T (natFiltration hBmeas) (cellStep T hBmeas hadap hbdd n k) : ℝ≥0 × Ω →
      ℝ) z
      = Function.uncurry ⇑(cellStep T hBmeas hadap hbdd n k).val z from hstep, uncurry_cellStep]
  by_cases hz : z.1 ∈ Set.Ioc (unifPart T n k.1) (unifPart T n (k.1 + 1)) <;>
    simp [hz, Function.uncurry, mul_sub]

/-- **The defect is the increment of `M = σ●B` over the cell, minus its frozen value.** -/
theorem freezingDefect_eq (n : ℕ) (k : {x // x ∈ Finset.range n}) :
    freezingDefect hB T hBmeas hadap hcont hbdd n k
      = (itoProcessCLM hB T (unifPart T n (k.1 + 1)) hBmeas (processToLp T hBmeas hadap hcont hbdd)
          - itoProcessCLM hB T (unifPart T n k.1) hBmeas (processToLp T hBmeas hadap hcont hbdd))
        - itoIntegralCLM hB T hBmeas
            (simpleAssemblyT T (natFiltration hBmeas) (cellStep T hBmeas hadap hbdd n k)) := by
  rw [freezingDefect, cellIntegrand, map_sub,
    itoIntegralCLM_bandRestrict (hB := hB) T hBmeas _ (unifPart_mono T n (Nat.le_succ k.1))
      (unifPart_le_T (Finset.mem_range.mp k.2))]

/-- **The freezing defect, pointwise**: `ΔMₖ − σ(tₖ)·ΔBₖ`, almost surely. -/
theorem coeFn_freezingDefect (n : ℕ) (k : {x // x ∈ Finset.range n}) :
    ⇑(freezingDefect hB T hBmeas hadap hcont hbdd n k) =ᵐ[μ] fun ω ↦
      (itoProcessCLM hB T (unifPart T n (k.1 + 1)) hBmeas (processToLp T hBmeas hadap hcont hbdd) ω
        - itoProcessCLM hB T (unifPart T n k.1) hBmeas (processToLp T hBmeas hadap hcont hbdd) ω)
      - σ (unifPart T n k.1) ω * (B (unifPart T n (k.1 + 1)) ω - B (unifPart T n k.1) ω) := by
  rw [freezingDefect_eq, itoIntegralCLM_simpleAssemblyHorizon]
  filter_upwards [Lp.coeFn_sub (itoProcessCLM hB T (unifPart T n (k.1 + 1)) hBmeas
      (processToLp T hBmeas hadap hcont hbdd) - itoProcessCLM hB T (unifPart T n k.1) hBmeas
      (processToLp T hBmeas hadap hcont hbdd))
      (itoSimpleLp (hB.isFilteredPreBrownian hBmeas) hBmeas (cellStep T hBmeas hadap hbdd n k).val),
    Lp.coeFn_sub (itoProcessCLM hB T (unifPart T n (k.1 + 1)) hBmeas
      (processToLp T hBmeas hadap hcont hbdd)) (itoProcessCLM hB T (unifPart T n k.1) hBmeas
      (processToLp T hBmeas hadap hcont hbdd)),
    (memLp_itoSimple (hB.isFilteredPreBrownian hBmeas) hBmeas (cellStep T hBmeas hadap hbdd n
        k).val).coeFn_toLp]
    with ω h1 h2 h3
  rw [h1, Pi.sub_apply, h2, Pi.sub_apply]
  congr 1
  exact h3.trans (itoSimple_stepSP hBmeas _ _ _ _ ω)

/-- **Defects on distinct cells are orthogonal.** Their integrands live on disjoint cells, and the
Itô integral preserves inner products. -/
theorem inner_freezingDefect_eq_zero {n : ℕ} {j k : {x // x ∈ Finset.range n}} (hjk : j ≠ k) :
    ⟪freezingDefect hB T hBmeas hadap hcont hbdd n j,
      freezingDefect hB T hBmeas hadap hcont hbdd n k⟫_ℝ = 0 := by
  rw [freezingDefect, freezingDefect, inner_itoIntegralCLM, L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_cellIntegrand T hBmeas hadap hcont hbdd n j,
    coeFn_cellIntegrand T hBmeas hadap hcont hbdd n k] with z hj hk
  rw [hj, hk]
  have hd := (unifPart_mono T n).pairwise_disjoint_on_Ioc_succ (Subtype.coe_injective.ne hjk)
  by_cases hz : z.1 ∈ Set.Ioc (unifPart T n j.1) (unifPart T n (j.1 + 1))
  · have hz' : z.1 ∉ Set.Ioc (unifPart T n k.1) (unifPart T n (k.1 + 1)) :=
      Set.disjoint_left.1 hd hz
    simp [Set.indicator_of_notMem hz']
  · simp [Set.indicator_of_notMem hz]

/-- **The defects sum to the Itô integral of the freezing error**: `∫σ dB` minus the frozen
Riemann–Itô sum `∑ σ(tₖ)·ΔBₖ`. The increments of `M` telescope to `M_T − M_0 = ∫σ dB`, and the
frozen increments assemble into the elementary integral of `stepσ`. -/
theorem sum_freezingDefect {n : ℕ} (hn : n ≠ 0) :
    ∑ k ∈ (Finset.range n).attach, freezingDefect hB T hBmeas hadap hcont hbdd n k
      = itoIntegralCLM hB T hBmeas (processToLp T hBmeas hadap hcont hbdd)
        - (memLp_riemannσ hB hBmeas hadap hbdd T n).toLp (riemannσ (B := B) σ T n) := by
  simp only [freezingDefect_eq]
  rw [Finset.sum_sub_distrib, Finset.sum_attach (Finset.range n) fun k ↦
      itoProcessCLM hB T (unifPart T n (k + 1)) hBmeas (processToLp T hBmeas hadap hcont hbdd)
        - itoProcessCLM hB T (unifPart T n k) hBmeas (processToLp T hBmeas hadap hcont hbdd),
    Finset.sum_range_sub (fun k ↦
      itoProcessCLM hB T (unifPart T n k) hBmeas (processToLp T hBmeas hadap hcont hbdd)) n,
    ← map_sum, ← map_sum, ← stepσ_eq_sum_cellStep, itoIntegralCLM_stepσ hB hBmeas hadap hbdd T n]
  have h0 : unifPart T n 0 = 0 := unifPart_zero T n
  have hT : unifPart T n n = T := unifPart_self T hn
  rw [h0, hT, itoProcessCLM_zero_time, sub_zero, itoProcessCLM_terminal_eq]

/-- **The defects carry the whole freezing error**: their squared norms sum to the squared norm of
`∫σ dB − ∑ σ(tₖ)·ΔBₖ`, since they are orthogonal and sum to it. -/
theorem sum_norm_sq_freezingDefect {n : ℕ} (hn : n ≠ 0) :
    ∑ k ∈ (Finset.range n).attach, ‖freezingDefect hB T hBmeas hadap hcont hbdd n k‖ ^ 2
      = ‖itoIntegralCLM hB T hBmeas (processToLp T hBmeas hadap hcont hbdd)
          - (memLp_riemannσ hB hBmeas hadap hbdd T n).toLp (riemannσ (B := B) σ T n)‖ ^ 2 := by
  rw [← sum_freezingDefect hB T hBmeas hadap hcont hbdd hn,
    norm_sum_sq_of_pairwise_inner_eq_zero _ _
      fun j k hjk ↦ inner_freezingDefect_eq_zero hB T hBmeas hadap hcont hbdd hjk]

/-- **Freezing.** For a bounded adapted continuous `σ` and `M = σ●B`, the squared `L²` norms of
the defects `ΔMₖ − σ(tₖ)·ΔBₖ` over the cells of the uniform partition sum to something tending
to `0`. The defects are orthogonal, so the sum is the squared norm of their total, the error of
the frozen Riemann–Itô sum, which tends to `0` (`itoIntegralCLM_of_bdd_adapted_cont`). -/
theorem tendsto_sum_norm_sq_freezingDefect :
    Tendsto (fun n ↦ ∑ k ∈ (Finset.range n).attach,
      ‖freezingDefect hB T hBmeas hadap hcont hbdd n k‖ ^ 2) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun n ↦
      ‖itoIntegralCLM hB T hBmeas (processToLp T hBmeas hadap hcont hbdd)
        - (memLp_riemannσ hB hBmeas hadap hbdd T n).toLp (riemannσ (B := B) σ T n)‖)
      atTop (𝓝 0) := by
    simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.1
      (itoIntegralCLM_of_bdd_adapted_cont hB hBmeas hadap hcont hbdd T)
  refine Tendsto.congr' ?_ (by simpa using hnorm.pow 2)
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (sum_norm_sq_freezingDefect hB T hBmeas hadap hcont hbdd hn).symm

end AdaptedStochasticIntegralFreezing

end MathFin
