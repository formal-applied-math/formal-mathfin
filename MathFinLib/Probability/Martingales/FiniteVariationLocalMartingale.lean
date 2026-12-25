/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Brownian.ExitTime
public import MathFinLib.Probability.Martingales.BoundedLocalMartingale
public import MathFinLib.Probability.Martingales.LevyQuadraticSums
public import MathFinLib.Probability.Martingales.LocalisationInMeasure
public import BrownianMotion.StochasticIntegral.VariationProcess
public import Mathlib.Probability.Process.Indistinguishable

/-!
# A continuous local martingale of finite variation vanishes

The uniqueness of the semimartingale decomposition: a continuous local martingale whose paths have
locally bounded variation and start at `0` vanishes. This is the *only if* half of "a continuous
Itô process is a local martingale iff its drift vanishes" (`DriftUniqueness`), and the reason the
drift of a discounted price is pinned down by the martingale condition.

## Route

1. *A bounded continuous martingale `N` with `N₀ = 0` and variation at most `V` on `[0, t]` has
   `N_t = 0` almost surely* (`ae_eq_zero_of_martingale_of_variation_le`). Over the uniform
   partition of `[0, t]` the martingale increments are orthogonal, so
   `E[N_t²] = E[∑ (ΔNₖ)²]` (`integral_sum_sq_increment`), and pathwise
   `∑ (ΔNₖ)² ≤ (largest increment) · ∑ |ΔNₖ| ≤ V · (largest increment)`. The largest increment
   tends to `0` along every path (uniform continuity) and is bounded, so its mean tends to `0`
   (`LevyQuadraticSums.tendsto_integral_maxIncr_pow`, the dominated convergence already used for
   Lévy's characterisation).
2. *Localisation.* The exit time of `|M| + V` from `(−n, n)`, `V` the variation process of the
   path (continuous and adapted, `continuous_variationOnFromTo_of_continuous` and Degenne's
   `measurable_variationProcess_of_continuous`), is a stopping time
   (`isStoppingTime_exitTime_of_measurable`); a local martingale stopped there is bounded by `n`
   with variation at most `n`, hence a martingale (`martingale_stoppedProcess_of_locally_bounded`),
   hence `0` by step 1. The exit times tend to `⊤`, so `M_t = 0` almost surely, for all `t` at once
   by continuity.

The everywhere-pathwise hypotheses of the main theorem (continuity, finite variation, `M₀ = 0`)
are what the stopping times need, since the exit time is a stopping time for `|M| + V` only when
that process has continuous paths *everywhere*. The theorem with *almost sure* finite variation
(`ae_forall_eq_zero_of_isLocalMartingale_of_ae_locallyBoundedVariation`) assumes the filtration
is `P`-complete: the exceptional null set is then `𝓕 0`-measurable and the process can be zeroed
on it without losing adaptedness. Without completeness the null set cannot be touched
adaptedly, and the statement is not claimed.

## Main results

* `locallyBoundedVariationOn_sub`, `locallyBoundedVariationOn_add`,
  `locallyBoundedVariationOn_finset_sum`: differences and finite sums of functions of locally
  bounded variation have locally bounded variation.
* `continuous_variationOnFromTo_of_continuous`: the variation of a continuous path of locally
  bounded variation is continuous in time.
* `isLocalMartingale_sub`, `isLocalMartingale_add`, `isLocalMartingale_sum`: differences and finite
  sums of local martingales are local martingales; `isLocalMartingale_linearCombination`: so are
  finite linear combinations.
* `IsLocalMartingale.smul_add_measure`: a local martingale under two laws with the same null sets is
  one under their mixtures.
* `ae_eq_zero_of_martingale_of_variation_le`: the bounded case, step 1.
* `ae_forall_eq_zero_of_isLocalMartingale_of_locallyBoundedVariation`: **a continuous local
  martingale with everywhere locally bounded variation, `M₀ = 0`, is almost surely `0` at all
  times**.
* `ae_forall_eq_zero_of_isLocalMartingale_of_ae_locallyBoundedVariation`: the same with finite
  variation almost surely, for a `P`-complete filtration.
* `ae_forall_eq_of_decomposition`: **uniqueness of the decomposition**. If
  `A + M = A' + M'` almost surely at all times, with `A, A'` almost surely of locally bounded
  variation and `M, M'` adapted continuous local martingales starting at `0`, then `M = M'`
  and `A = A'` up to indistinguishability.

## References

* [D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], Ch. IV, Prop. 1.2

## Tags

local martingale, finite variation, semimartingale decomposition, uniqueness, stopping time,
quadratic variation, MSC 60G44, MSC 60G48, MSC 60G07
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Variation of continuous paths -/

/-- **A difference of functions of locally bounded variation has locally bounded variation**: the
variation over any set is at most the sum of the two variations. -/
theorem locallyBoundedVariationOn_sub {α : Type*} [LinearOrder α] {s : Set α} {f g : α → ℝ}
    (hf : LocallyBoundedVariationOn f s) (hg : LocallyBoundedVariationOn g s) :
    LocallyBoundedVariationOn (fun x ↦ f x - g x) s := fun a b ha hb ↦ by
  change eVariationOn _ _ ≠ ⊤
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hf a b ha hb, hg a b ha hb⟩)
    (iSup_le fun p ↦ ?_)
  calc ∑ i ∈ Finset.range p.1, edist (f (p.2.1 (i + 1)) - g (p.2.1 (i + 1)))
        (f (p.2.1 i) - g (p.2.1 i))
      ≤ ∑ i ∈ Finset.range p.1, (edist (f (p.2.1 (i + 1))) (f (p.2.1 i))
        + edist (g (p.2.1 (i + 1))) (g (p.2.1 i))) :=
        Finset.sum_le_sum fun i _ ↦ by
          simpa only [sub_eq_add_neg, edist_neg_neg] using
            edist_add_add_le (f (p.2.1 (i + 1))) (-g (p.2.1 (i + 1))) (f (p.2.1 i)) (-g (p.2.1 i))
    _ = ∑ i ∈ Finset.range p.1, edist (f (p.2.1 (i + 1))) (f (p.2.1 i))
        + ∑ i ∈ Finset.range p.1, edist (g (p.2.1 (i + 1))) (g (p.2.1 i)) :=
        Finset.sum_add_distrib
    _ ≤ eVariationOn f (s ∩ Icc a b) + eVariationOn g (s ∩ Icc a b) :=
        add_le_add (eVariationOn.sum_le p.2.2.1 p.2.2.2) (eVariationOn.sum_le p.2.2.1 p.2.2.2)

/-- A sum of two functions of locally bounded variation has locally bounded variation. -/
theorem locallyBoundedVariationOn_add {α : Type*} [LinearOrder α] {s : Set α} {f g : α → ℝ}
    (hf : LocallyBoundedVariationOn f s) (hg : LocallyBoundedVariationOn g s) :
    LocallyBoundedVariationOn (fun x ↦ f x + g x) s := by
  simpa using locallyBoundedVariationOn_sub hf (locallyBoundedVariationOn_sub
    (monotone_const (c := (0 : ℝ)).monotoneOn s).locallyBoundedVariationOn hg)

/-- A finite sum of functions of locally bounded variation has locally bounded variation. -/
theorem locallyBoundedVariationOn_finset_sum {α κ : Type*} [LinearOrder α] {s : Set α}
    (S : Finset κ) {f : κ → α → ℝ} (h : ∀ k ∈ S, LocallyBoundedVariationOn (f k) s) :
    LocallyBoundedVariationOn (fun x ↦ ∑ k ∈ S, f k x) s := by
  induction S using Finset.cons_induction with
  | empty => simpa using (monotone_const.monotoneOn s).locallyBoundedVariationOn
  | cons k S hk ih =>
    simpa only [Finset.sum_cons] using locallyBoundedVariationOn_add
      (h k (Finset.mem_cons_self k S)) (ih fun j hj ↦ h j (Finset.mem_cons_of_mem hj))

/-- **The variation of a continuous path of locally bounded variation is continuous in time.**
On `[0, x + 1]` the path has bounded variation, and there the variation function is continuous
exactly where the path is (`BoundedVariationOn.continuousWithinAt_variationOnFromTo_iff`). -/
theorem continuous_variationOnFromTo_of_continuous {g : ℝ≥0 → ℝ} (hg : Continuous g)
    (hbv : LocallyBoundedVariationOn g univ) : Continuous (variationOnFromTo g univ 0) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  have hBV : BoundedVariationOn g (Icc 0 (x + 1)) := by
    simpa only [univ_inter] using hbv 0 (x + 1) (mem_univ _) (mem_univ _)
  have hx : x ∈ Icc (0 : ℝ≥0) (x + 1) := ⟨zero_le, (lt_add_one x).le⟩
  have heq (y : ℝ≥0) (hy : y ∈ Icc (0 : ℝ≥0) (x + 1)) :
      variationOnFromTo g univ 0 y = variationOnFromTo g (Icc 0 (x + 1)) 0 y := by
    simp only [variationOnFromTo, ite_eq_left (show (0 : ℝ≥0) ≤ y from zero_le), univ_inter,
      inter_eq_right.2 (Icc_subset_Icc_right hy.2)]
  have hcw : ContinuousWithinAt (variationOnFromTo g (Icc 0 (x + 1)) 0) (Icc 0 (x + 1)) x :=
    (hBV.continuousWithinAt_variationOnFromTo_iff (a := 0) ⟨le_rfl, zero_le⟩ hx).2
      hg.continuousWithinAt
  exact (hcw.congr heq (heq x hx)).continuousAt (mem_of_superset
    (Iio_mem_nhds (lt_add_one x)) fun y hy ↦ ⟨zero_le, le_of_lt hy⟩)

/-- On `[0, u]` the variation of a path of locally bounded variation is the (finite) variation
process at `u`. -/
theorem eVariationOn_Icc_eq_ofReal_variationProcess {M : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hbv : LocallyBoundedVariationOn (fun t ↦ M t ω) univ) (u : ℝ≥0) :
    eVariationOn (fun t ↦ M t ω) (Icc 0 u) = ENNReal.ofReal (variationProcess M 0 u ω) := by
  have h := hbv 0 u (mem_univ _) (mem_univ _)
  rw [univ_inter] at h
  rw [variationProcess_eq_toReal_eVariationOn_Icc M (zero_le) ω, ENNReal.ofReal_toReal h]

/-- `t ↦ (t ∧ c)`, read back in `ℝ≥0`, is monotone. -/
theorem monotone_untopA_min (c : WithTop ℝ≥0) :
    Monotone fun t : ℝ≥0 ↦ (min (t : WithTop ℝ≥0) c).untopA := by
  induction c using WithTop.recTopCoe with
  | top => simp only [min_top_right]; exact fun _ _ h ↦ h
  | coe c =>
    simp only [← WithTop.coe_min, coe_untopA]
    exact fun _ _ h ↦ min_le_min h le_rfl

/-! ### The difference of two local martingales -/

section Sub

variable {𝓕 : Filtration ℝ≥0 mΩ}

/-- A stable property of the stopped process at `σ n` passes to the process stopped at
`(σ ⊓ τ) n`, for a second localizing sequence `τ`. This is the step of Mathlib's
`IsStable.locally_and_iff`, for sequences that localize two different processes. -/
theorem stable_stoppedProcess_inf {p : (ℝ≥0 → Ω → ℝ) → Prop} (hp : IsStable 𝓕 p)
    {X : ℝ≥0 → Ω → ℝ} {σ τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsLocalizingSequence 𝓕 τ P) (n : ℕ)
    (h : p (stoppedProcess (fun i ↦ {ω | ⊥ < σ n ω}.indicator (X i)) (σ n))) :
    p (stoppedProcess (fun i ↦ {ω | ⊥ < (σ ⊓ τ) n ω}.indicator (X i)) ((σ ⊓ τ) n)) := by
  convert hp _ h _ (hτ.isStoppingTime n) using 1
  ext i ω
  simp_rw [stoppedProcess_indicator_comm, Pi.inf_apply, lt_inf_iff, inf_comm (σ n)]
  rw [← stoppedProcess_stoppedProcess, ← stoppedProcess_indicator_comm, Set.ofPred_and,
    Set.inter_comm]
  simp_rw [← Set.indicator_indicator]
  rfl

/-- **The difference of two local martingales is a local martingale**: localize along the
minimum of the two localizing sequences; each stopped process is a martingale stopped once more,
and càdlàg martingales are stable (`isStable_martingale`). -/
theorem isLocalMartingale_sub [IsFiniteMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsLocalMartingale X 𝓕 P) (hY : IsLocalMartingale Y 𝓕 P) :
    IsLocalMartingale (fun t ω ↦ X t ω - Y t ω) 𝓕 P := by
  obtain ⟨σ, hσ, hσX⟩ := hX
  obtain ⟨τ, hτ, hτY⟩ := hY
  refine ⟨σ ⊓ τ, hσ.min hτ, fun n ↦ ?_⟩
  have h1 := stable_stoppedProcess_inf (isStable_martingale (𝓕 := 𝓕) (P := P)) hτ n (hσX n)
  have h2 := stable_stoppedProcess_inf (isStable_martingale (𝓕 := 𝓕) (P := P)) hσ n (hτY n)
  rw [inf_comm τ σ] at h2
  have e : stoppedProcess (fun i ↦ {ω | ⊥ < (σ ⊓ τ) n ω}.indicator
        ((fun t ω ↦ X t ω - Y t ω) i)) ((σ ⊓ τ) n)
      = fun t ω ↦ stoppedProcess (fun i ↦ {ω | ⊥ < (σ ⊓ τ) n ω}.indicator (X i)) ((σ ⊓ τ) n) t ω
        - stoppedProcess (fun i ↦ {ω | ⊥ < (σ ⊓ τ) n ω}.indicator (Y i)) ((σ ⊓ τ) n) t ω := by
    funext t ω
    by_cases hω : ω ∈ {ω | ⊥ < (σ ⊓ τ) n ω}
    · simp only [stoppedProcess, Set.indicator_of_mem hω]
    · simp only [stoppedProcess, Set.indicator_of_notMem hω, sub_self]
  rw [e]
  exact ⟨h1.1.sub h2.1, fun ω ↦ (h1.2 ω).sub (h2.2 ω)⟩

/-- **Mixtures of laws keep the local martingales.** Let the finite measures `Q` and `R` have the
same null sets. A process which is a local martingale under `Q` and under `R` is one under
`a Q + b R`: the smaller one of the two localising times works for both laws. -/
theorem _root_.ProbabilityTheory.IsLocalMartingale.smul_add_measure {Q R : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} [IsFiniteMeasure Q] [IsFiniteMeasure R] (hQR : Q ≪ R) (hRQ : R ≪ Q)
    (hX : IsLocalMartingale X 𝓕 Q) (hX' : IsLocalMartingale X 𝓕 R) {a b : ℝ≥0∞} (ha : a ≠ ∞)
    (hb : b ≠ ∞) : IsLocalMartingale X 𝓕 (a • Q + b • R) := by
  obtain ⟨σ, hσ, h1⟩ := hX
  obtain ⟨τ, hτ, h2⟩ := hX'
  have ac {μ ν : Measure Ω} (h : μ ≪ ν) {ρ : ℕ → Ω → WithTop ℝ≥0}
      (hρ : IsLocalizingSequence 𝓕 ρ ν) : IsLocalizingSequence 𝓕 ρ μ :=
    ⟨⟨hρ.isStoppingTime, h.ae_le hρ.tendsto_top⟩, h.ae_le hρ.mono⟩
  have hW : a • Q + b • R ≪ Q :=
    .add_left (Measure.AbsolutelyContinuous.rfl.smul_left a) (hRQ.smul_left b)
  refine ⟨σ ⊓ τ, ac hW (hσ.min (ac hQR hτ)), fun n ↦ ?_⟩
  have h3 := stable_stoppedProcess_inf (isStable_martingale (𝓕 := 𝓕) (P := Q)) (ac hQR hτ) n (h1 n)
  have h4 := stable_stoppedProcess_inf (isStable_martingale (𝓕 := 𝓕) (P := R)) (ac hRQ hσ) n (h2 n)
  rw [inf_comm τ σ] at h4
  exact ⟨h3.1.smul_add_measure ha hb h4.1, h3.2⟩

/-- **The sum of two local martingales is a local martingale.** -/
theorem isLocalMartingale_add [IsFiniteMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsLocalMartingale X 𝓕 P) (hY : IsLocalMartingale Y 𝓕 P) :
    IsLocalMartingale (fun t ω ↦ X t ω + Y t ω) 𝓕 P := by
  simpa using isLocalMartingale_sub hX (hY.mul_of_measurable_bot (g := fun _ ↦ -1)
    measurable_const)

/-- A process which does not move is a local martingale if its value is known at the time `0`. -/
theorem isLocalMartingale_const [IsFiniteMeasure P] {ξ : Ω → ℝ} (hξ : StronglyMeasurable[𝓕 0] ξ) :
    IsLocalMartingale (fun _ : ℝ≥0 ↦ ξ) 𝓕 P := by
  simpa only [mul_one] using (Martingale.IsLocalMartingale (martingale_const 𝓕 P (1 : ℝ))
    fun _ ↦ .const).mul_of_measurable_bot (g := ξ) hξ.measurable

/-- An adapted càdlàg process which is indistinguishable from `0` is a local martingale. -/
theorem isLocalMartingale_of_ae_eq_zero [IsFiniteMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (ha : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsCadlag (X · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, X t ω = 0) : IsLocalMartingale X 𝓕 P :=
  isLocalMartingale_congr_ae (isLocalMartingale_const (ξ := fun _ ↦ 0) stronglyMeasurable_const)
    ha hc (h.mono fun _ h t ↦ (h t).symm)

/-- **A finite sum of local martingales is a local martingale.** -/
theorem isLocalMartingale_sum [IsFiniteMeasure P] {κ : Type*} (s : Finset κ)
    {X : κ → ℝ≥0 → Ω → ℝ} (hX : ∀ i ∈ s, IsLocalMartingale (X i) 𝓕 P) :
    IsLocalMartingale (fun t ω ↦ ∑ i ∈ s, X i t ω) 𝓕 P := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Locally.of_prop ⟨martingale_const _ _ 0, fun _ ↦ continuous_const.isCadlag⟩
  | cons i s hi ih =>
    simpa only [Finset.sum_cons] using isLocalMartingale_add (hX i (Finset.mem_cons_self i s))
      (ih fun j hj ↦ hX j (Finset.mem_cons_of_mem hj))

/-- **A finite linear combination of local martingales is a local martingale.** -/
theorem isLocalMartingale_linearCombination [IsFiniteMeasure P] {κ : Type*} (s : Finset κ)
    {X : κ → ℝ≥0 → Ω → ℝ} (hX : ∀ i ∈ s, IsLocalMartingale (X i) 𝓕 P) (a : κ → ℝ) :
    IsLocalMartingale (fun t ω ↦ ∑ i ∈ s, a i * X i t ω) 𝓕 P :=
  isLocalMartingale_sum s fun i hi ↦
    (hX i hi).mul_of_measurable_bot (g := fun _ ↦ a i) measurable_const

end Sub

/-! ### A bounded martingale of bounded variation vanishes -/

section Bounded

variable {𝓕 : Filtration ℝ≥0 mΩ} {N : ℝ≥0 → Ω → ℝ} {K : ℝ}

/-- **The mean square of a martingale increment** over `[a, b]`, for a bounded martingale, is the
increase of the mean square: `E[(N_b − N_a)²] = E[N_b²] − E[N_a²]`. The cross term
`E[N_a (N_b − N_a)]` vanishes (`LevyQuadraticSums.integral_mul_increment_eq_zero`). -/
theorem integral_sq_increment_eq [IsFiniteMeasure P] (hN : Martingale N 𝓕 P)
    (hK : ∀ t ω, |N t ω| ≤ K) {a b : ℝ≥0} (hab : a ≤ b) :
    ∫ ω, (N b ω - N a ω) ^ 2 ∂P = ∫ ω, N b ω ^ 2 ∂P - ∫ ω, N a ω ^ 2 ∂P := by
  have hb : Integrable (fun ω ↦ N b ω ^ 2) P :=
    (LevyQuadraticSums.memLp_of_abs_le
      ((hN.stronglyAdapted b).mono (𝓕.le b)).aestronglyMeasurable (hK b) 2).integrable_sq
  have ha : Integrable (fun ω ↦ N a ω ^ 2) P :=
    (LevyQuadraticSums.memLp_of_abs_le
      ((hN.stronglyAdapted a).mono (𝓕.le a)).aestronglyMeasurable (hK a) 2).integrable_sq
  have hba : Integrable (fun ω ↦ N b ω ^ 2 - N a ω ^ 2) P := hb.sub ha
  have hc : Integrable (fun ω ↦ 2 * (N a ω * (N b ω - N a ω))) P :=
    (((hN.integrable b).sub (hN.integrable a)).bdd_mul
      ((hN.stronglyAdapted a).mono (𝓕.le a)).aestronglyMeasurable (.of_forall (hK a))).const_mul 2
  have h0 := LevyQuadraticSums.integral_mul_increment_eq_zero hN hab (hN.stronglyAdapted a) (hK a)
  calc ∫ ω, (N b ω - N a ω) ^ 2 ∂P
      = ∫ ω, (N b ω ^ 2 - N a ω ^ 2 - 2 * (N a ω * (N b ω - N a ω))) ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ by ring)
    _ = ∫ ω, N b ω ^ 2 ∂P - ∫ ω, N a ω ^ 2 ∂P := by
        rw [integral_sub hba hc, integral_sub hb ha, integral_const_mul, h0]
        ring

/-- **The mean sum of squared increments telescopes**: over a monotone partition `π`,
`E[∑ₖ (N_{πₖ₊₁} − N_{πₖ})²] = E[N_{πₙ}²] − E[N_{π₀}²]` for a bounded martingale. -/
theorem integral_sum_sq_increment [IsFiniteMeasure P] (hN : Martingale N 𝓕 P)
    (hK : ∀ t ω, |N t ω| ≤ K) {π : ℕ → ℝ≥0} (hπ : Monotone π) (n : ℕ) :
    ∫ ω, ∑ k ∈ Finset.range n, (N (π (k + 1)) ω - N (π k) ω) ^ 2 ∂P
      = ∫ ω, N (π n) ω ^ 2 ∂P - ∫ ω, N (π 0) ω ^ 2 ∂P := by
  have hint (k : ℕ) : Integrable (fun ω ↦ (N (π (k + 1)) ω - N (π k) ω) ^ 2) P :=
    (LevyQuadraticSums.memLp_of_abs_le
      (((hN.stronglyAdapted (π (k + 1))).mono (𝓕.le (π (k + 1)))).sub
        ((hN.stronglyAdapted (π k)).mono (𝓕.le (π k)))).aestronglyMeasurable
      (LevyQuadraticSums.abs_sub_le_two_mul hK (π k) (π (k + 1))) 2).integrable_sq
  rw [integral_finsetSum _ fun k _ ↦ hint k]
  exact (Finset.sum_congr rfl fun k _ ↦ integral_sq_increment_eq hN hK (hπ k.le_succ)).trans
    (Finset.sum_range_sub (fun k ↦ ∫ ω, N (π k) ω ^ 2 ∂P) n)

/-- **A bounded continuous martingale that starts at `0` and has variation at most `V` on `[0, t]`
has mean square at most `0` at `t`.** Over the uniform partition into `n` cells,
`E[N_t²] = E[∑ (ΔNₖ)²] ≤ V · E[largest increment]`, and the largest increment has mean tending
to `0`. -/
theorem integral_sq_le_zero_of_martingale_of_variation_le [IsProbabilityMeasure P]
    (hN : Martingale N 𝓕 P) (hK : ∀ t ω, |N t ω| ≤ K) (hcont : ∀ ω, Continuous fun t ↦ N t ω)
    (h0 : ∀ ω, N 0 ω = 0) {t : ℝ≥0} {V : ℝ} (hV : 0 ≤ V)
    (hvar : ∀ ω, eVariationOn (fun s ↦ N s ω) (Icc 0 t) ≤ ENNReal.ofReal V) :
    ∫ ω, N t ω ^ 2 ∂P ≤ 0 := by
  have hmeas : ∀ s, Measurable (N s) := fun s ↦ ((hN.stronglyAdapted s).mono (𝓕.le s)).measurable
  have hmax (n : ℕ) : Integrable (fun ω ↦ LevyQuadraticSums.maxIncr N 0 t n ω) P := by
    have hm := (LevyQuadraticSums.measurable_maxIncr hmeas 0 t n).aestronglyMeasurable (μ := P)
    exact (LevyQuadraticSums.memLp_of_abs_le hm (C := 2 * K) (fun ω ↦ by
      rw [abs_of_nonneg (LevyQuadraticSums.maxIncr_nonneg (M := N) 0 t n ω)]
      exact LevyQuadraticSums.maxIncr_le hK 0 t n ω) 1).integrable le_rfl
  have hlim := LevyQuadraticSums.tendsto_integral_maxIncr_pow hN hK hcont 0 t one_ne_zero
  have hg : Tendsto (fun n : ℕ ↦ V * ∫ ω, LevyQuadraticSums.maxIncr N 0 t n ω ^ 1 ∂P) atTop
      (𝓝 0) := by simpa using hlim.const_mul V
  refine ge_of_tendsto hg ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  -- the pathwise bound `∑ (ΔNₖ)² ≤ V · maxIncr`
  have hpath (ω : Ω) : ∑ k ∈ Finset.range n, (N (unifPartIcc 0 t n (k + 1)) ω
      - N (unifPartIcc 0 t n k) ω) ^ 2 ≤ V * LevyQuadraticSums.maxIncr N 0 t n ω := by
    have h1 := eVariationOn.sum_le_of_monotoneOn_Iic (f := fun s ↦ N s ω) (s := Icc 0 t)
      (n := n) ((unifPartIcc_mono 0 t n).monotoneOn _) fun i hi ↦
        ⟨zero_le, (unifPartIcc_mono 0 t n hi).trans_eq (unifPartIcc_self (zero_le) hn)⟩
    have h2 := h1.trans (hvar ω)
    simp only [edist_dist, Real.dist_eq] at h2
    have h3 : ENNReal.ofReal (∑ k ∈ Finset.range n,
        |N (unifPartIcc 0 t n (k + 1)) ω - N (unifPartIcc 0 t n k) ω|) ≤ ENNReal.ofReal V := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        abs_nonneg (N (unifPartIcc 0 t n (k + 1)) ω - N (unifPartIcc 0 t n k) ω)]
      exact h2
    replace h2 := (ENNReal.ofReal_le_ofReal_iff hV).1 h3
    calc ∑ k ∈ Finset.range n, (N (unifPartIcc 0 t n (k + 1)) ω - N (unifPartIcc 0 t n k) ω) ^ 2
        ≤ ∑ k ∈ Finset.range n, LevyQuadraticSums.maxIncr N 0 t n ω
          * |N (unifPartIcc 0 t n (k + 1)) ω - N (unifPartIcc 0 t n k) ω| :=
          Finset.sum_le_sum fun k hk ↦ by
            rw [← sq_abs, sq]
            exact mul_le_mul_of_nonneg_right
              (LevyQuadraticSums.abs_le_maxIncr (M := N) 0 t hk ω) (abs_nonneg _)
      _ = LevyQuadraticSums.maxIncr N 0 t n ω
          * ∑ k ∈ Finset.range n, |N (unifPartIcc 0 t n (k + 1)) ω - N (unifPartIcc 0 t n k) ω| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ LevyQuadraticSums.maxIncr N 0 t n ω * V :=
          mul_le_mul_of_nonneg_left h2 (LevyQuadraticSums.maxIncr_nonneg (M := N) 0 t n ω)
      _ = V * LevyQuadraticSums.maxIncr N 0 t n ω := mul_comm _ _
  have hsum := integral_sum_sq_increment hN hK (unifPartIcc_mono 0 t n) n
  rw [unifPartIcc_self (zero_le) hn, unifPartIcc_zero] at hsum
  have hint : Integrable (fun ω ↦ ∑ k ∈ Finset.range n, (N (unifPartIcc 0 t n (k + 1)) ω
      - N (unifPartIcc 0 t n k) ω) ^ 2) P :=
    integrable_finsetSum _ fun k _ ↦ (LevyQuadraticSums.memLp_of_abs_le
      (((hN.stronglyAdapted (unifPartIcc 0 t n (k + 1))).mono
        (𝓕.le (unifPartIcc 0 t n (k + 1)))).sub
        ((hN.stronglyAdapted (unifPartIcc 0 t n k)).mono
          (𝓕.le (unifPartIcc 0 t n k)))).aestronglyMeasurable
      (LevyQuadraticSums.abs_sub_le_two_mul hK (unifPartIcc 0 t n k) (unifPartIcc 0 t n (k + 1)))
      2).integrable_sq
  have := integral_mono hint ((hmax n).const_mul V) hpath
  rw [hsum, integral_const_mul] at this
  simpa [h0] using this

/-- **A bounded continuous martingale with `N₀ = 0` and variation at most `V` on `[0, t]` is
`0` at time `t`, almost surely.** -/
theorem ae_eq_zero_of_martingale_of_variation_le [IsProbabilityMeasure P]
    (hN : Martingale N 𝓕 P) (hK : ∀ t ω, |N t ω| ≤ K) (hcont : ∀ ω, Continuous fun t ↦ N t ω)
    (h0 : ∀ ω, N 0 ω = 0) {t : ℝ≥0} {V : ℝ} (hV : 0 ≤ V)
    (hvar : ∀ ω, eVariationOn (fun s ↦ N s ω) (Icc 0 t) ≤ ENNReal.ofReal V) :
    N t =ᵐ[P] 0 := by
  have hle := integral_sq_le_zero_of_martingale_of_variation_le hN hK hcont h0 hV hvar
  have hint : Integrable (fun ω ↦ N t ω ^ 2) P :=
    (LevyQuadraticSums.memLp_of_abs_le
      ((hN.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable (hK t) 2).integrable_sq
  have hzero : ∫ ω, N t ω ^ 2 ∂P = 0 :=
    le_antisymm hle (integral_nonneg fun ω ↦ sq_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (N t ω)) hint).1 hzero]
    with ω h
  simpa using h

end Bounded

/-! ### Localisation -/

section Localisation

variable {𝓕 : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

/-- **A continuous local martingale with locally bounded variation, starting at `0`, vanishes.**
Almost surely `M_t = 0` for all `t`. The paths are continuous and of locally bounded variation
*everywhere*, `M` is adapted (to an arbitrary filtration: the exit times used are stopping times
for the raw filtration, `isStoppingTime_exitTime_of_measurable`), and `M₀ = 0` everywhere, so the
exit time of `|M| + V` from `(−n, n)` is positive for every `ω`. Stopped there, `M` is bounded by
`n` with variation at most `n`, a martingale, and `0` by
`ae_eq_zero_of_martingale_of_variation_le`. -/
theorem ae_forall_eq_zero_of_isLocalMartingale_of_locallyBoundedVariation
    [IsProbabilityMeasure P] (hM : IsLocalMartingale M 𝓕 P) (hadapt : StronglyAdapted 𝓕 M)
    (hcont : ∀ ω, Continuous fun t ↦ M t ω)
    (hbv : ∀ ω, LocallyBoundedVariationOn (fun t ↦ M t ω) univ) (h0 : ∀ ω, M 0 ω = 0) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = 0 := by
  -- the process `B = |M| + V` whose exit times localize
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0 → Ω → ℝ, ∀ t ω, B t ω = |M t ω| + variationProcess M 0 t ω :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hBc (ω : Ω) : Continuous fun t ↦ B t ω := by
    simp only [hB]
    exact (continuous_abs.comp (hcont ω)).add
      (continuous_variationOnFromTo_of_continuous (hcont ω) (hbv ω))
  have hBm (t : ℝ≥0) : Measurable[𝓕 t] (B t) := by
    rw [show B t = fun ω ↦ |M t ω| + variationProcess M 0 t ω from funext (hB t)]
    exact (continuous_abs.measurable.comp (hadapt t).measurable).add
      (hadapt.measurable_variationProcess_of_continuous (a := 0)
        (fun ω ↦ (hcont ω).continuousOn) (zero_le))
  have hB0 (ω : Ω) : B 0 ω = 0 := by
    rw [hB, h0 ω, abs_zero, zero_add]
    exact variationOnFromTo.self _ _ _
  have hρ (n : ℕ) : IsStoppingTime 𝓕 (exitTime B (n + 1)) :=
    isStoppingTime_exitTime_of_measurable hBm hBc (n + 1)
  have hpos := bot_lt_exitTime_succ hBc hB0
  -- up to the exit time, `|M|` and the variation are at most `n + 1`
  have hbound (n : ℕ) (s : ℝ≥0) (ω : Ω) (hs : (s : WithTop ℝ≥0) ≤ exitTime B (n + 1) ω) :
      |M s ω| ≤ n + 1 ∧ variationProcess M 0 s ω ≤ n + 1 := by
    have h1 := abs_le_of_le_exitTime hBc (hpos n ω) hs
    rw [hB] at h1
    push_cast at h1
    have hV0 := variationProcess_nonneg M (zero_le (a := s)) ω
    have := le_abs_self (|M s ω| + variationProcess M 0 s ω)
    constructor <;> linarith [abs_nonneg (M s ω)]
  have hstop (n : ℕ) (t : ℝ≥0) (ω : Ω) :
      (((min (t : WithTop ℝ≥0) (exitTime B (n + 1) ω)).untopA : ℝ≥0) : WithTop ℝ≥0)
        ≤ exitTime B (n + 1) ω :=
    (coe_untopA_min t _).le.trans (min_le_right _ _)
  have hmart (n : ℕ) : Martingale (stoppedProcess M (exitTime B (n + 1))) 𝓕 P :=
    martingale_stoppedProcess_of_locally_bounded hM hadapt hcont (hρ n) (hpos n) fun _ ↦
      ⟨(n : ℝ) + 1, fun t _ ω ↦ (hbound n _ ω (hstop n t ω)).1⟩
  have hvar (n : ℕ) (t : ℝ≥0) (ω : Ω) :
      eVariationOn (fun s ↦ stoppedProcess M (exitTime B (n + 1)) s ω) (Icc 0 t)
        ≤ ENNReal.ofReal ((n : ℝ) + 1) := by
    have hmono := monotone_untopA_min (exitTime B (n + 1) ω)
    calc eVariationOn (fun s ↦ stoppedProcess M (exitTime B (n + 1)) s ω) (Icc 0 t)
        ≤ eVariationOn (fun s ↦ M s ω)
          (Icc 0 (min (t : WithTop ℝ≥0) (exitTime B (n + 1) ω)).untopA) :=
          eVariationOn.comp_le_of_monotoneOn (fun s ↦ M s ω)
            (fun s : ℝ≥0 ↦ (min (s : WithTop ℝ≥0) (exitTime B (n + 1) ω)).untopA)
            (hmono.monotoneOn _) fun s hs ↦ ⟨zero_le, hmono hs.2⟩
      _ = ENNReal.ofReal (variationProcess M 0
          (min (t : WithTop ℝ≥0) (exitTime B (n + 1) ω)).untopA ω) :=
          eVariationOn_Icc_eq_ofReal_variationProcess (hbv ω) _
      _ ≤ ENNReal.ofReal ((n : ℝ) + 1) :=
          ENNReal.ofReal_le_ofReal (hbound n _ ω (hstop n t ω)).2
  have hzero (n : ℕ) (t : ℝ≥0) : stoppedProcess M (exitTime B (n + 1)) t =ᵐ[P] 0 :=
    ae_eq_zero_of_martingale_of_variation_le (hmart n)
      (fun t ω ↦ (hbound n _ ω (hstop n t ω)).1) (fun ω ↦ (hcont ω).stoppedProcess _)
      (fun ω ↦ by
        change M (min ((0 : ℝ≥0) : WithTop ℝ≥0) (exitTime B (n + 1) ω)).untopA ω = 0
        rw [untopA_min_zero]
        exact h0 ω)
      (Nat.cast_add_one_pos n).le (hvar n t)
  -- the exit times escape to `⊤`
  have htop (ω : Ω) : Tendsto (fun n : ℕ ↦ exitTime B (n + 1) ω) atTop (𝓝 ⊤) :=
    (exitTime_tendsto_top hBc ω).comp (tendsto_add_atTop_nat 1)
  have hat (t : ℝ≥0) : ∀ᵐ ω ∂P, M t ω = 0 := by
    have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, stoppedProcess M (exitTime B (n + 1)) t ω = 0 :=
      ae_all_iff.2 fun n ↦ hzero n t
    filter_upwards [hall] with ω hω
    have hlarge : ∀ᶠ n in atTop, (t : WithTop ℝ≥0) < exitTime B (n + 1) ω :=
      (htop ω).eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))
    obtain ⟨n, hn⟩ := hlarge.exists
    have := hω n
    rw [stoppedProcess_eq_of_le hn.le] at this
    exact this
  have hT (T : ℕ) : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ≥0) T, M t ω = 0 :=
    LocalisationInMeasure.ae_forall_eq_of_continuousOn (Y := M) (Y' := fun _ _ ↦ 0)
      (.of_forall fun ω ↦ (hcont ω).continuousOn) (.of_forall fun ω ↦ continuousOn_const)
      fun t _ ↦ hat t
  filter_upwards [ae_all_iff.2 hT] with ω hω t
  obtain ⟨T, hTt⟩ := exists_nat_ge t
  exact hω T t ⟨zero_le, hTt⟩

/-- **A continuous local martingale of almost surely locally bounded variation, starting at `0`,
vanishes**, for a `P`-complete filtration. The set of paths of locally bounded variation is
co-null, so (completeness) belongs to `𝓕 0`; multiplying `M` by its indicator keeps it adapted,
makes it everywhere of locally bounded variation, and changes it only on a null set, which a local
martingale ignores (`isLocalMartingale_congr_ae`). -/
theorem ae_forall_eq_zero_of_isLocalMartingale_of_ae_locallyBoundedVariation
    [IsProbabilityMeasure P] [𝓕.IsComplete P] (hM : IsLocalMartingale M 𝓕 P)
    (hadapt : StronglyAdapted 𝓕 M) (hcont : ∀ ω, Continuous fun t ↦ M t ω)
    (hbv : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ M t ω) univ) (h0 : ∀ ω, M 0 ω = 0) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = 0 := by
  obtain ⟨G, hG⟩ : ∃ G : Set Ω, G = {ω | LocallyBoundedVariationOn (fun t ↦ M t ω) univ} :=
    ⟨_, rfl⟩
  have hmem (ω : Ω) : ω ∈ G ↔ LocallyBoundedVariationOn (fun t ↦ M t ω) univ := by
    subst hG; exact Iff.rfl
  have hGmeas : MeasurableSet[𝓕 0] G := by
    have hnull : P Gᶜ = 0 := by
      subst hG; exact ae_iff.1 hbv
    exact (Filtration.IsComplete.measurableSet_of_null (𝓕 := 𝓕) hnull 0).of_compl
  have hadapt' : StronglyAdapted 𝓕 fun t ↦ G.indicator (M t) := fun t ↦
    (hadapt t).indicator (𝓕.mono (zero_le) _ hGmeas)
  have hcont' (ω : Ω) : Continuous fun t ↦ G.indicator (M t) ω := by
    by_cases hω : ω ∈ G
    · simp only [Set.indicator_of_mem hω]
      exact hcont ω
    · simp only [Set.indicator_of_notMem hω]
      exact continuous_const
  have hbv' (ω : Ω) : LocallyBoundedVariationOn (fun t ↦ G.indicator (M t) ω) univ := by
    by_cases hω : ω ∈ G
    · simp only [Set.indicator_of_mem hω]
      exact (hmem ω).1 hω
    · simp only [Set.indicator_of_notMem hω]
      exact (monotone_const.monotoneOn _).locallyBoundedVariationOn
  have hMG : ∀ᵐ ω ∂P, ∀ t, M t ω = G.indicator (M t) ω :=
    hbv.mono fun ω h t ↦ (Set.indicator_of_mem ((hmem ω).2 h) (M t)).symm
  have hloc := isLocalMartingale_congr_ae hM hadapt' (fun ω ↦ (hcont' ω).isCadlag) hMG
  have hA := ae_forall_eq_zero_of_isLocalMartingale_of_locallyBoundedVariation hloc hadapt' hcont'
    hbv' fun ω ↦ by by_cases hω : ω ∈ G <;> simp [hω, h0 ω]
  filter_upwards [hMG, hA] with ω h1 h2 t
  rw [h1 t]
  exact h2 t

/-- **Uniqueness of the semimartingale decomposition.** Let `M, M'` be adapted continuous local
martingales starting at `0` and `A, A'` processes of almost surely locally bounded variation. If
`A + M = A' + M'` almost surely at all times (for instance, two decompositions
`X = X₀ + A + M = X₀ + A' + M'` of one process), then `M = M'` and `A = A'` up to
indistinguishability. Nothing is assumed of `A, A'` beyond locally bounded variation: that they
are adapted and continuous follows from the decomposition. The filtration is `P`-complete. -/
theorem ae_forall_eq_of_decomposition [IsProbabilityMeasure P] [𝓕.IsComplete P]
    {A A' M' : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale M 𝓕 P) (hM' : IsLocalMartingale M' 𝓕 P)
    (hMa : StronglyAdapted 𝓕 M) (hMa' : StronglyAdapted 𝓕 M')
    (hMc : ∀ ω, Continuous fun t ↦ M t ω) (hMc' : ∀ ω, Continuous fun t ↦ M' t ω)
    (hM0 : ∀ ω, M 0 ω = 0) (hM0' : ∀ ω, M' 0 ω = 0)
    (hA : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ A t ω) univ)
    (hA' : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ A' t ω) univ)
    (hdec : ∀ᵐ ω ∂P, ∀ t, A t ω + M t ω = A' t ω + M' t ω) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = M' t ω ∧ A t ω = A' t ω := by
  have hD := ae_forall_eq_zero_of_isLocalMartingale_of_ae_locallyBoundedVariation
    (isLocalMartingale_sub hM hM') (fun t ↦ (hMa t).sub (hMa' t))
    (fun ω ↦ (hMc ω).sub (hMc' ω))
    (by
      filter_upwards [hA, hA', hdec] with ω h1 h2 h3
      have : (fun t ↦ M t ω - M' t ω) = fun t ↦ A' t ω - A t ω :=
        funext fun t ↦ by linarith [h3 t]
      rw [this]
      exact locallyBoundedVariationOn_sub h2 h1)
    fun ω ↦ by simp [hM0 ω, hM0' ω]
  filter_upwards [hD, hdec] with ω h1 h2 t
  have hMM : M t ω = M' t ω := sub_eq_zero.1 (h1 t)
  exact ⟨hMM, by linarith [h2 t]⟩

end Localisation

end MathFinLib
