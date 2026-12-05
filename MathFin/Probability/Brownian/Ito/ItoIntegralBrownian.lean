/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

-- `import Mathlib` + `BrownianMotion.*` come transitively through `ItoIntegralCLM`.
public import MathFin.Probability.Brownian.Ito.ItoIntegralCLM
public import MathFin.Probability.Brownian.Ito.ItoFormulaSquaredL2
public import MathFin.Probability.Brownian.Ito.ItoRiemannSum
public import Mathlib.Algebra.Ring.IsFormallyReal
public import MathFin.Probability.Brownian.Ito.Filtered.CommonL2

/-!
# The Itô integral of Brownian motion: `∫₀ᵀ B dB = ½(B_T² − B₀² − T)` via the CLM

This is the **keystone consumer** of the continuous Itô integral
`ItoIntegralCLM.itoIntegralCLM`. Until now the library held two unconnected
notions of `∫₀ᵀ B dB`: the abstract CLM (built at 733 LOC) and the concrete
quadratic-variation limit `½(B_T² − B₀² − T)` (`itoSquared_L2_tendsto_div2`),
with no theorem bridging them — and the CLM had **zero consumers**. This file
bridges them: the CLM, evaluated on the Itô-L² realisation of the integrand
`s ↦ B_s`, equals `½(B_T² − B₀² − T)`.

## The boundedness obstruction (and its honest resolution)

Degenne's `SimpleProcess` requires *uniformly bounded* coefficients
(`bounded_value`). The natural left-endpoint integrand coefficient `B_{t_k}` is
an unbounded Gaussian, so `∑ B_{t_k}·ΔB_k` is **not** the elementary integral of
any simple process. We therefore work with the **truncated** left-endpoint
process `∑ clamp_M(B_{t_k})·𝟙_{(t_k,t_{k+1}]}` (a genuine bounded simple
process), and recover the untruncated Riemann sum in the `L²` limit via the
*unbounded*-`L²` discrete isometry (`ItoIsometryAdapted.ito_isometry_discrete`,
which needs only adapted + `L²`, not boundedness). This truncation is not a
device — it is exactly how the Itô integral is defined for unbounded integrands.

## Architecture

1. `clampM` — truncation to `[−M, M]`; bounded, measurable, `𝓕`-preserving.
2. `stepSP` — a single bounded adapted step `φ·𝟙_{(a,b]}` as a `TBoundedSP`.
3. `stepσ` — the left-endpoint step process of an adapted bounded `θ` over `unifPart T n`;
   the truncated one is `stepσ` at `clampPath B M`.
4. `itoSimple (stepσ θ) = ∑ θ(t_k)·ΔB_k` (`itoSimple_stepσ`) — at `clampPath B M` the truncated sum.
5.  CLM evaluates: `itoIntegralCLM (simpleAssemblyT (stepσ θ))` (`itoIntegralCLM_stepσ`) is
   that sum's `L²` class (`extendOfNorm_eq` + the assembly isometry).
6. The truncated sums converge in `L²` to `½(B_T² − B₀² − T)`
   (`itoSquared_L2_tendsto_div2` + the truncation error → 0).
7. By the isometry the embeddings are Cauchy in the predictable `L²`; their limit
   `g_B` is the Itô-L² realisation of `s ↦ B_s`.
8. `itoIntegralCLM g_B = ½·⟦B_T² − B₀² − T⟧` — the keystone.

## Main definitions

* `clampM`: truncation of a real to `[−M, M]`.
* `clampPath`: the Brownian path clamped to `[−m, m]`.
* `stepSP`: the single-step simple process `φ · 𝟙_{(a,b]}` with `φ` bounded and `𝓕_a`-measurable.
* `stepσ`: the bounded left-endpoint step process `∑_{k<n} θ(t_k) · 𝟙_{(t_k, t_{k+1}]}` of an
  adapted `θ`.

## Main results

* `itoIntegralCLM_brownian`: there is an Itô `L²` integrand `gB` with
  `itoIntegralCLM gB = ½(B_T² − B₀² − T)` (the proof takes `gB` as the `trim_T`-limit of the
  truncated left-endpoint approximations of `s ↦ B_s`; the statement does not name it).
* `itoIntegralCLM_stepσ`: the CLM evaluated on the bounded left-endpoint step process `stepσ`
  is the `L²` class of the corresponding Riemann sum.
* `tendsto_clampM_sub_sq_integral`: for `X ∈ L²(μ)`, `∫ (clamp_m(X) − X)² ∂μ → 0` as `m → ∞`.
* `integral_truncRiemann_sub_sq`, `tendsto_integral_truncRiemann_sub_sq`: the truncation error of
  the Riemann sum is a variance sum, and for each `n` it tends to `0` as `m → ∞`.

## Tags

∫ B dB, Itô integral of Brownian motion, stochastic integral, quadratic variation, Riemann sums,
truncation, MSC 60H05, MSC 60J65
-/

@[expose] public section

open MathFin.ItoIntegralL2 (natFiltration)
open MathFin.FilteredIto.CommonPredictable (trimMeasureT TBoundedSP simpleAssemblyT)
open MeasureTheory ProbabilityTheory Filter Topology NNReal ENNReal MathFin.QuadraticVariationL2
open scoped MeasureTheory NNReal ENNReal InnerProductSpace

namespace MathFin
namespace ItoIntegralBrownian

open ItoIntegralL2 ItoIntegralCLM ItoIsometryAdapted ItoIntegralRiemannBridge
open MathFin.FilteredIto.CommonL2 (itoSimple itoSimpleLp itoSimple_add itoSimple_apply)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-! ### Truncation to `[−M, M]` -/

/-- Truncation of a real to `[−M, M]`. -/
noncomputable def clampM (M x : ℝ) : ℝ := max (-M) (min M x)

@[simp] lemma clampM_abs_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clampM M x| ≤ M := by
  rw [clampM, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- The clamp map `clampM M` is measurable (a composition of continuous truncations). -/
lemma measurable_clampM (M : ℝ) : Measurable (clampM M) := by
  unfold clampM; fun_prop

/-- `clamp_M(B_a)` is `𝓕_a`-measurable when `B_a` is. -/
lemma measurable_clampM_comp {a : ℝ≥0} (hBmeas : ∀ t, Measurable (B t)) {M : ℝ}
    {f : Ω → ℝ} (hf : Measurable[natFiltration hBmeas a] f) :
    Measurable[natFiltration hBmeas a] (fun ω ↦ clampM M (f ω)) :=
  (measurable_clampM M).comp hf

/-- The Brownian path clamped to `[−m, m]`: the integrand `(s, ω) ↦ clamp_m(B_s ω)` of the
truncated Riemann–Itô sums. -/
noncomputable def clampPath (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  clampM (m : ℝ) (B s ω)

/-! ### A single bounded adapted step `φ·𝟙_{(a,b]}` -/

/-- The single-step simple process `φ · 𝟙_{(a,b]}` with `φ` bounded by `M` and
`𝓕_a`-measurable. Its terminal Itô integral is `φ·(B_b − B_a)`. -/
noncomputable def stepSP {T : ℝ≥0} (hBmeas : ∀ t, Measurable (B t)) {a b : ℝ≥0}
    (hab : a ≤ b) (hbT : b ≤ T) {φ : Ω → ℝ}
    (hφ : Measurable[natFiltration hBmeas a] φ) {M : ℝ} (hφM : ∀ ω, |φ ω| ≤ M) :
    TBoundedSP T (natFiltration hBmeas) :=
  ⟨{ valueBot := 0
     value := Finsupp.single (a, b) φ
     le_of_mem_support_value := fun p hp ↦ by
       obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
       exact hab
     measurable_valueBot := measurable_const
     measurable_value' := fun p hp ↦ by
       obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
       rw [Finsupp.single_eq_same]; exact hφ
     bounded_valueBot := ⟨0, by simp⟩
     bounded_value := ⟨M, fun p hp ω ↦ by
       obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
       rw [Finsupp.single_eq_same, Real.norm_eq_abs]; exact hφM ω⟩ },
   fun p hp ↦ by
     obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
     exact hbT⟩

/-- The terminal Itô integral of a single step is `φ·(B_b − B_a)`. -/
lemma itoSimple_stepSP {T : ℝ≥0} (hBmeas : ∀ t, Measurable (B t)) {a b : ℝ≥0}
    (hab : a ≤ b) (hbT : b ≤ T) {φ : Ω → ℝ}
    (hφ : Measurable[natFiltration hBmeas a] φ) {M : ℝ} (hφM : ∀ ω, |φ ω| ≤ M) (ω : Ω) :
    itoSimple hBmeas (stepSP hBmeas hab hbT hφ hφM).val ω = φ ω * (B b ω - B a ω) := by
  rw [itoSimple_apply]
  change (Finsupp.single (a, b) φ).sum (fun p v ↦ v ω * (B p.2 ω - B p.1 ω))
      = φ ω * (B b ω - B a ω)
  rw [Finsupp.sum_single_index (by simp)]

/-! ### Adaptedness of `B` to its own filtration -/

/-- `φ(B_t)` is `𝓕_t`-strongly measurable for measurable `φ`. -/
lemma stronglyMeasurable_comp_eval (hBmeas : ∀ t, Measurable (B t)) {φ : ℝ → ℝ}
    (hφ : Measurable φ) (t : ℝ≥0) :
    StronglyMeasurable[natFiltration hBmeas t] (fun ω ↦ φ (B t ω)) :=
  (hφ.comp (stronglyAdapted_natFiltration hBmeas t).measurable).stronglyMeasurable

/-- The clamped path is adapted: `clamp_m(B_t)` is `𝓕_t`-strongly measurable. -/
lemma stronglyMeasurable_clampPath (hBmeas : ∀ t, Measurable (B t)) (m : ℕ) (t : ℝ≥0) :
    StronglyMeasurable[natFiltration hBmeas t] (clampPath B m t) :=
  stronglyMeasurable_comp_eval hBmeas (measurable_clampM m) t

omit mΩ in
/-- The clamped path is bounded by `m`. -/
lemma abs_clampPath_le (m : ℕ) (s : ℝ≥0) (ω : Ω) : |clampPath B m s ω| ≤ m :=
  clampM_abs_le (Nat.cast_nonneg m) _

/-- The elementary Itô integral is additive over a finite sum of simple processes. -/
lemma itoSimple_sum (hBmeas : ∀ t, Measurable (B t)) {ι' : Type*} (s : Finset ι')
    (V : ι' → SimpleProcess ℝ (natFiltration (mΩ := mΩ) hBmeas)) :
    itoSimple hBmeas (∑ i ∈ s, V i) = ∑ i ∈ s, itoSimple hBmeas (V i) := by
  classical
  induction s using Finset.induction with
  | empty => funext ω; simp [itoSimple]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, itoSimple_add, ih]

/-! ### The left-endpoint step process -/

/-- The **bounded left-endpoint step process** for a general adapted `θ`:
`∑_{k<n} θ(tₖ) · 𝟙_{(tₖ, t_{k+1}]}`. A `TBoundedSP` — each coefficient `θ(tₖ)` is
`𝓕_{tₖ}`-measurable (adaptedness) and bounded by `C`. -/
noncomputable def stepσ (hBmeas : ∀ t, Measurable (B t)) {θ : ℝ≥0 → Ω → ℝ}
    (hadap : ∀ t, StronglyMeasurable[(natFiltration hBmeas t : MeasurableSpace Ω)] (θ t))
    {C : ℝ} (hbdd : ∀ t ω, |θ t ω| ≤ C) (T : ℝ≥0) (n : ℕ) : TBoundedSP T (natFiltration hBmeas) :=
  ∑ k ∈ (Finset.range n).attach,
    stepSP hBmeas (a := unifPart T n k.1) (b := unifPart T n (k.1 + 1))
      (unifPart_mono T n (Nat.le_succ k.1))
      (unifPart_le_T (Finset.mem_range.mp k.2))
      (φ := θ (unifPart T n k.1))
      (hadap (unifPart T n k.1)).measurable
      (M := C) (fun ω ↦ hbdd (unifPart T n k.1) ω)

/-- The step process integrates to the `θ`-Riemann sum. -/
lemma itoSimple_stepσ (hBmeas : ∀ t, Measurable (B t)) {θ : ℝ≥0 → Ω → ℝ}
    (hadap : ∀ t, StronglyMeasurable[(natFiltration hBmeas t : MeasurableSpace Ω)] (θ t))
    {C : ℝ} (hbdd : ∀ t ω, |θ t ω| ≤ C) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    itoSimple hBmeas (stepσ hBmeas hadap hbdd T n).val ω = riemannσ (B := B) θ T n ω := by
  rw [stepσ, AddSubmonoidClass.coe_finsetSum, itoSimple_sum, Finset.sum_apply, riemannσ,
    ← Finset.sum_attach (Finset.range n) (fun k ↦
      θ (unifPart T n k) ω * (B (unifPart T n (k + 1)) ω - B (unifPart T n k) ω))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [itoSimple_stepSP]

/-! ### `L²` truncation primitives -/

variable (hB : IsPreBrownianReal B μ)

include hB

omit [IsProbabilityMeasure μ] in
/-- `B s` is in `L²(μ)` (a centered Gaussian). -/
lemma memLp_eval (s : ℝ≥0) : MemLp (B s) 2 μ :=
  (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two

omit mΩ [IsProbabilityMeasure μ] hB in
/-- `clamp_M(x) = x` once `|x| ≤ M`. -/
lemma clampM_eq_self {M x : ℝ} (h : |x| ≤ M) : clampM M x = x := by
  rw [abs_le] at h
  rw [clampM, min_eq_right h.2, max_eq_right h.1]

omit mΩ [IsProbabilityMeasure μ] hB in
/-- `clampM` is nonexpansive toward `0`: `|clamp_M(x) − x| ≤ |x|`. -/
lemma clampM_sub_self_abs_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clampM M x - x| ≤ |x| := by
  rw [clampM]
  rcases le_total x (-M) with h | h
  · rw [min_eq_right (by linarith), max_eq_left h,
        abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rcases le_total x M with h2 | h2
    · rw [min_eq_right h2, max_eq_right h, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left h2, max_eq_right (by linarith),
          abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith

omit [IsProbabilityMeasure μ] hB in
/-- **The truncation error vanishes in `L²`.** For `X ∈ L²(μ)`,
`∫ (clamp_m(X) − X)² ∂μ → 0` as `m → ∞`. Dominated convergence: the integrand is
dominated by `X²` and tends pointwise to `0` (`clamp_m(X) = X` once `m ≥ |X|`). -/
lemma tendsto_clampM_sub_sq_integral {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Tendsto (fun m : ℕ ↦ ∫ ω, (clampM (m : ℝ) (X ω) - X ω) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hXsq : Integrable (fun ω ↦ (X ω) ^ 2) μ := hX.integrable_sq
  have hconv := MeasureTheory.tendsto_integral_of_dominated_convergence
    (bound := fun ω ↦ (X ω) ^ 2)
    (F := fun (m : ℕ) ω ↦ (clampM (m : ℝ) (X ω) - X ω) ^ 2)
    (f := fun _ ↦ (0 : ℝ))
    (fun m ↦ (((measurable_clampM (m : ℝ)).comp_aemeasurable hX.aemeasurable).sub
        hX.aemeasurable).pow_const 2 |>.aestronglyMeasurable)
    hXsq
    (fun m ↦ ae_of_all _ fun ω ↦ by
      change ‖(clampM (m : ℝ) (X ω) - X ω) ^ 2‖ ≤ (X ω) ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (X ω),
          ← sq_abs (clampM (m : ℝ) (X ω) - X ω)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (clampM_sub_self_abs_le (Nat.cast_nonneg m) (X ω)) 2)
    (ae_of_all _ fun ω ↦ ?_)
  · simpa using hconv
  · -- eventually `clamp_m(X ω) = X ω`, so the sequence is eventually 0.
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|X ω|⌉₊] with m hm
    have hle : |X ω| ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
    rw [clampM_eq_self hle, sub_self]; ring

/-! ### Convergence of the truncated Riemann sums to `½(B_T² − B₀² − T)` -/

omit [IsProbabilityMeasure μ] in
/-- `MemLp` of the untruncated Riemann sum. -/
lemma memLp_riemannσ_brownian (hBmeas : ∀ t, Measurable (B t)) (T : ℝ≥0) (n : ℕ) :
    MemLp (riemannσ (B := B) B T n) 2 μ := by
  unfold riemannσ
  refine memLp_finsetSum _ fun k _ ↦ ?_
  exact ItoIsometryAdapted.memLp_adapted_mul_increment (hB.isFilteredPreBrownian hBmeas)
    (unifPart_mono T n (Nat.le_succ k)) (stronglyAdapted_natFiltration hBmeas _).measurable
    (memLp_eval hB (unifPart T n k))

omit [IsProbabilityMeasure μ] in
/-- `MemLp` of the truncated Riemann sum: `memLp_riemannσ` at the bounded integrand
`clampPath B m`. -/
lemma memLp_riemannσ_clampPath (hBmeas : ∀ t, Measurable (B t)) (T : ℝ≥0) (n m : ℕ) :
    MemLp (riemannσ (B := B) (clampPath B m) T n) 2 μ :=
  memLp_riemannσ hB hBmeas (stronglyMeasurable_clampPath hBmeas m) (abs_clampPath_le m) T n

/-- **The CLM evaluated on `stepσ` is the `θ`-Riemann sum's `L²` class.** -/
lemma itoIntegralCLM_stepσ (hBmeas : ∀ t, Measurable (B t)) {θ : ℝ≥0 → Ω → ℝ}
    (hadap : ∀ t, StronglyMeasurable[(natFiltration hBmeas t : MeasurableSpace Ω)] (θ t))
    {C : ℝ} (hbdd : ∀ t ω, |θ t ω| ≤ C) (T : ℝ≥0) (n : ℕ) :
    itoIntegralCLM hB T hBmeas
        (simpleAssemblyT (μ := μ) T (natFiltration hBmeas) (stepσ hBmeas hadap hbdd T n))
      = (memLp_riemannσ hB hBmeas hadap hbdd T n).toLp (riemannσ (B := B) θ T n) := by
  refine (itoIntegralCLM_simpleAssemblyHorizon hB T hBmeas (stepσ hBmeas hadap hbdd T n)).trans ?_
  exact (MemLp.toLp_eq_toLp_iff _ _).mpr
    (Filter.Eventually.of_forall fun ω ↦ itoSimple_stepσ hBmeas hadap hbdd T n ω)

/-- **The truncation error as a variance sum** (Itô isometry). -/
lemma integral_truncRiemann_sub_sq (hBmeas : ∀ t, Measurable (B t)) (T : ℝ≥0) (n m : ℕ) :
    ∫ ω, (riemannσ (B := B) (clampPath B m) T n ω
        - riemannσ (B := B) B T n ω) ^ 2 ∂μ
      = ∑ k ∈ Finset.range n,
          (∫ ω, (clampM (m : ℝ) (B (unifPart T n k) ω) - B (unifPart T n k) ω) ^ 2 ∂μ)
            * ((unifPart T n (k + 1) : ℝ) - unifPart T n k) := by
  rw [show (fun ω ↦ (riemannσ (B := B) (clampPath B m) T n ω
          - riemannσ (B := B) B T n ω) ^ 2)
        = (fun ω ↦ (∑ k ∈ Finset.range n,
            (clampM (m : ℝ) (B (unifPart T n k) ω) - B (unifPart T n k) ω)
              * (B (unifPart T n (k + 1)) ω - B (unifPart T n k) ω)) ^ 2)
      from funext fun ω ↦ congrArg (· ^ 2) (riemannσ_sub (B := B) (clampPath B m) B T n ω)]
  refine ito_isometry_discrete (hB.isFilteredPreBrownian hBmeas) (unifPart_mono T n)
    (fun k ↦ ((measurable_clampM _).comp (stronglyAdapted_natFiltration hBmeas _).measurable).sub
      (stronglyAdapted_natFiltration hBmeas _).measurable)
    (fun k ↦ MemLp.sub ?_ (memLp_eval hB (unifPart T n k)))
  exact MemLp.of_bound ((measurable_clampM (m : ℝ)).comp (hBmeas _)).aestronglyMeasurable (m : ℝ)
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact clampM_abs_le (Nat.cast_nonneg m) _)

/-- **For each `n`, the truncation error → 0 as `m → ∞`** (a finite sum of clamp-error
integrals, each vanishing by `tendsto_clampM_sub_sq_integral`). -/
lemma tendsto_integral_truncRiemann_sub_sq (hBmeas : ∀ t, Measurable (B t)) (T : ℝ≥0) (n : ℕ) :
    Tendsto (fun m ↦ ∫ ω, (riemannσ (B := B) (clampPath B m) T n ω
        - riemannσ (B := B) B T n ω) ^ 2 ∂μ) atTop (𝓝 0) := by
  have heq : ∀ m, ∫ ω, (riemannσ (B := B) (clampPath B m) T n ω
        - riemannσ (B := B) B T n ω) ^ 2 ∂μ
      = ∑ k ∈ Finset.range n,
          (∫ ω, (clampM (m : ℝ) (B (unifPart T n k) ω) - B (unifPart T n k) ω) ^ 2 ∂μ)
            * ((unifPart T n (k + 1) : ℝ) - unifPart T n k) :=
    fun m ↦ integral_truncRiemann_sub_sq hB hBmeas T n m
  simp_rw [heq]
  have h0 : (0 : ℝ) = ∑ k ∈ Finset.range n,
      (0 : ℝ) * ((unifPart T n (k + 1) : ℝ) - unifPart T n k) := by
    simp only [zero_mul, Finset.sum_const_zero]
  rw [h0]
  exact tendsto_finsetSum _ fun k _ ↦
    (tendsto_clampM_sub_sq_integral (memLp_eval hB (unifPart T n k))).mul_const _

/-! ### The limit `½(B_T² − B₀² − T)` as an `L²` element -/

omit [IsProbabilityMeasure μ] in
/-- `B 0 = 0` a.s. (its second moment `∫ (B 0)² = 0`). -/
lemma eval_zero_ae (hBmeas : ∀ t, Measurable (B t)) : B 0 =ᵐ[μ] 0 := by
  have hint : ∫ ω, (B 0 ω) ^ 2 ∂μ = 0 := by rw [integral_eval_sq hB hBmeas 0]; simp
  have hsq : (fun ω ↦ (B 0 ω) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω ↦ sq_nonneg _)
      (memLp_eval hB 0).integrable_sq).mp hint
  filter_upwards [hsq] with ω hω
  exact pow_eq_zero_iff two_ne_zero |>.mp hω

omit [IsProbabilityMeasure μ] in
/-- `MemLp` of the keystone limit `½(B_T² − B₀² − T)` (`= ½(B_T² − T)` a.s. since `B₀ = 0`),
via the centered squared increment `(B_T − B₀)² − T ∈ L²`. -/
lemma memLp_halfD (hBmeas : ∀ t, Measurable (B t)) (T : ℝ≥0) :
    MemLp (fun ω ↦ (1 / 2 : ℝ) * (B T ω ^ 2 - B 0 ω ^ 2 - (T : ℝ))) 2 μ := by
  refine (memLp_congr_ae ?_).mp
    (MemLp.const_mul (memLp_increment_sq_centered_two hB 0 T (T : ℝ)) (1 / 2))
  filter_upwards [eval_zero_ae hB hBmeas] with ω hω
  simp only [Pi.zero_apply] at hω
  rw [hω]; ring

omit mΩ [IsProbabilityMeasure μ] hB in
/-- The squared `L²`-distance of two `toLp` classes is the integral of the squared
difference, for any measure `ν`. -/
lemma lp_dist_sq {α : Type*} {m : MeasurableSpace α} {ν : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ z, (f z - g z) ^ 2 ∂ν := by
  rw [lp_two_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp]
    with z h1 h2 h3
  rw [h1]; simp only [Pi.sub_apply]; rw [h2, h3]

omit [IsProbabilityMeasure μ] hB in
/-- If `∫ (Fₙ − Gₙ)² → 0` then the `L²` classes converge: `‖⟦Fₙ⟧ − ⟦Gₙ⟧‖ → 0`. -/
lemma tendsto_norm_toLp_sub {F G : ℕ → Ω → ℝ} (hF : ∀ n, MemLp (F n) 2 μ)
    (hG : ∀ n, MemLp (G n) 2 μ)
    (h : Tendsto (fun n ↦ ∫ ω, (F n ω - G n ω) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖(hF n).toLp (F n) - (hG n).toLp (G n)‖) atTop (𝓝 0) := by
  have heq : (fun n ↦ ‖(hF n).toLp (F n) - (hG n).toLp (G n)‖)
      = fun n ↦ Real.sqrt (∫ ω, (F n ω - G n ω) ^ 2 ∂μ) := by
    funext n; rw [← lp_dist_sq (hF n) (hG n), Real.sqrt_sq (norm_nonneg _)]
  rw [heq]
  simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h

/-- **Keystone: `∫₀ᵀ B dB = ½(B_T² − B₀² − T)` through the CLM.** There is an Itô-`L²`
integrand `gB` — the `trim_T`-limit of the truncated left-endpoint approximations of `s ↦ Bₛ`
— whose continuous Itô integral `itoIntegralCLM gB` equals `½(B_T² − B₀² − T)`. This gives the
733-LOC `itoIntegralCLM` its **first genuine consumer** and bridges the abstract CLM integral
to the concrete quadratic-variation limit (`itoSquared_L2_tendsto_div2`). The unbounded Gaussian
coefficients `B_{t_k}` are handled by clamp-truncation; the truncation error vanishes by the
unbounded-`L²` discrete isometry. -/
theorem itoIntegralCLM_brownian (hBmeas : ∀ t, Measurable (B t)) (T : ℝ≥0) :
    ∃ gB : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)),
      itoIntegralCLM hB T hBmeas gB
        = (memLp_halfD hB hBmeas T).toLp
            (fun ω ↦ (1 / 2 : ℝ) * (B T ω ^ 2 - B 0 ω ^ 2 - (T : ℝ))) := by
  set c := (memLp_halfD hB hBmeas T).toLp
    (fun ω ↦ (1 / 2 : ℝ) * (B T ω ^ 2 - B 0 ω ^ 2 - (T : ℝ))) with hc
  -- Diagonal truncation level `M n` making the truncation error `< 1/(n+1)`.
  have hMex : ∀ n, ∃ m, ∫ ω, (riemannσ (B := B) (clampPath B m) T n ω
      - riemannσ (B := B) B T n ω) ^ 2 ∂μ < 1 / (n + 1) := fun n ↦
    ((tendsto_integral_truncRiemann_sub_sq hB hBmeas T n).eventually_lt_const
        (by positivity)).exists
  choose M hM using hMex
  -- Truncation error → 0 (squeeze by `1/(n+1)`).
  have herr : Tendsto (fun n ↦ ∫ ω,
      (riemannσ (B := B) (clampPath B (M n)) T n ω
        - riemannσ (B := B) B T n ω) ^ 2 ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ integral_nonneg fun ω ↦ sq_nonneg _) (fun n ↦ (hM n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  -- Untruncated Riemann sums → ½(B_T²−B₀²−T) in L² (the QV keystone).
  have hrito : Tendsto (fun n ↦ ∫ ω,
      (riemannσ (B := B) B T n ω - (1 / 2 : ℝ) * (B T ω ^ 2 - B 0 ω ^ 2 - (T : ℝ))) ^ 2 ∂μ)
      atTop (𝓝 0) := by
    have key := itoSquared_L2_tendsto_div2 hB hBmeas T
    simpa only [riemannσ] using key
  -- The CLM images `a n = ⟦riemannσ (clampPath B (M n)) T n⟧` converge to
  -- `c = ⟦½(B_T²−B₀²−T)⟧`.
  have hA : Tendsto (fun n ↦ (memLp_riemannσ_clampPath hB hBmeas T n (M n)).toLp
      (riemannσ (B := B) (clampPath B (M n)) T n)) atTop (𝓝 c) := by
    have hb1 := tendsto_norm_toLp_sub (fun n ↦ memLp_riemannσ_clampPath hB hBmeas T n (M n))
      (fun n ↦ memLp_riemannσ_brownian hB hBmeas T n) herr
    have hb2 := tendsto_norm_toLp_sub (fun n ↦ memLp_riemannσ_brownian hB hBmeas T n)
      (fun _ ↦ memLp_halfD hB hBmeas T) hrito
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hb1.add hb2)
    calc ‖(memLp_riemannσ_clampPath hB hBmeas T n (M n)).toLp
            (riemannσ (B := B) (clampPath B (M n)) T n) - c‖
        = dist ((memLp_riemannσ_clampPath hB hBmeas T n (M n)).toLp
            (riemannσ (B := B) (clampPath B (M n)) T n)) c :=
          (dist_eq_norm _ _).symm
      _ ≤ dist ((memLp_riemannσ_clampPath hB hBmeas T n (M n)).toLp
              (riemannσ (B := B) (clampPath B (M n)) T n))
            ((memLp_riemannσ_brownian hB hBmeas T n).toLp (riemannσ (B := B) B T n))
          + dist ((memLp_riemannσ_brownian hB hBmeas T n).toLp (riemannσ (B := B) B T n)) c :=
          dist_triangle _ _ _
      _ = _ := by rw [dist_eq_norm, dist_eq_norm, hc]; simp only [one_div]
  -- `itoIntegralCLM` is an isometry; the preimages are Cauchy, hence converge to `gB`.
  have hisom : Isometry (itoIntegralCLM hB T hBmeas) :=
    AddMonoidHomClass.isometry_of_norm _ (itoIntegralCLM_norm hB T hBmeas)
  set x : ℕ → Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) :=
    fun n ↦ simpleAssemblyT (μ := μ) T (natFiltration hBmeas)
      (stepσ hBmeas (stronglyMeasurable_clampPath hBmeas (M n)) (abs_clampPath_le (M n)) T n)
    with hxdef
  have hax : ∀ n, itoIntegralCLM hB T hBmeas (x n)
      = (memLp_riemannσ_clampPath hB hBmeas T n (M n)).toLp
          (riemannσ (B := B) (clampPath B (M n)) T n) :=
    fun n ↦ itoIntegralCLM_stepσ hB hBmeas (stronglyMeasurable_clampPath hBmeas (M n))
      (abs_clampPath_le (M n)) T n
  have hxCauchy : CauchySeq x := by
    have haC : CauchySeq (fun n ↦ itoIntegralCLM hB T hBmeas (x n)) := by
      simp only [hax]; exact hA.cauchySeq
    rw [Metric.cauchySeq_iff] at haC ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := haC ε hε
    exact ⟨N, fun mm hmm nn hnn ↦ by rw [← hisom.dist_eq]; exact hN mm hmm nn hnn⟩
  obtain ⟨gB, hgB⟩ := cauchySeq_tendsto_of_complete hxCauchy
  refine ⟨gB, ?_⟩
  have h1 : Tendsto (fun n ↦ itoIntegralCLM hB T hBmeas (x n)) atTop
      (𝓝 (itoIntegralCLM hB T hBmeas gB)) :=
    ((itoIntegralCLM hB T hBmeas).continuous.tendsto gB).comp hgB
  have h2 : Tendsto (fun n ↦ itoIntegralCLM hB T hBmeas (x n)) atTop (𝓝 c) := by
    simp only [hax]; exact hA
  exact tendsto_nhds_unique h1 h2

end ItoIntegralBrownian
end MathFin
