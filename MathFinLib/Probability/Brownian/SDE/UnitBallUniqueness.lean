/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.Osgood
public import MathFinLib.Probability.Brownian.Ito.Filtered.BoundedDynkin
public import MathFinLib.Probability.Brownian.SDE.UnitBallLyapunov
public import MathFinLib.Probability.Brownian.SDE.YamadaWatanabe
public import MathFinLib.Probability.Brownian.Ito.TimeMeasureIntegral
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Pathwise uniqueness for diffusions in the unit ball

Let `ι` be a finite set and `B` a Brownian motion in `ℝ^ι`. The equation

`dX = b(t, X) dt + γ(t) √(1 - |X|²) dB`

has a noise that is the same in every direction and vanishes at the unit sphere like the square root
of the distance to it. Two solutions for one Brownian motion, on one filtered space, that start at
the same point and stay in the closed unit ball almost surely, are the same path almost surely
(`sdePathwiseUniqueOn_unitBall`). The assumptions are

* `b` is jointly measurable, and for each `T` there is a `K` such that for all `t ≤ T` the function
  `b(t, ·)` is `K`-Lipschitz on the closed ball, `‖b(t, 0)‖ ≤ K` and `|γ(t)| ≤ K`.

The factor `γ` may have any sign, and nothing else is asked of it. For the drift `-c X` and the
noise `√(2 (1 - |X|²)) dB` the theorem gives uniqueness in every finite dimension for every real `c`
(`sdePathwiseUniqueOn_unitBall_neg_mul`); its content is the range `c ≥ 0`, see below. In dimension
at least two DeBlassie proved it for `c > 2 (√2 - 1)` and asked about `0 < c ≤ 2 (√2 - 1)`. In
dimension one the theorem of Yamada and Watanabe covers the square root; in higher dimension it does
not.

For this equation the coefficients are continuous, so the Yamada–Watanabe theorem applies. The
solutions in the ball with a given law of the start have one law, and each of them is one measurable
function of its start and the path of the Brownian motion.

## The proof

`UnitBallLyapunov.lean` gives a function `F` of two points `x`, `y` of the ball with `|x - y| ≤ F`,
whose drift is at most `C r (5 - 2 log r)` with `r = |x - y|`, up to errors in two parameters
`ε`, `δ`. Dynkin's formula for the pair of solutions and the limits `ε → 0`, `δ → 0` give, with
`κ r = r (5 - 2 log r)`,

`E |X_t - X'_t| ≤ C ∫₀ᵗ E κ(|X_s - X'_s|) ds`.

The function `κ` is concave, so Jensen's inequality moves the expectation inside, and Osgood's lemma
gives `E |X_t - X'_t| = 0` for each `t`. The paths are continuous.

## What it does not say

* It does not say that a solution stays in the ball, or that there is one that does. For the drift
  `-c X` with `c < 0` there is none in dimension at least one: the mean of `1 - |X|²` would become
  negative. For these `c` the statement is empty. This remark is not proved here.
* The set is the ball. Other domains, and a factor of the noise that depends on the state, are not
  treated.

## Main definitions

* `UnitBall.pairState`: two processes as one process in twice the dimension.

## Main results

* `SolvesSDE.ae_eq_of_unitBall`: two solutions in the ball with the same start agree.
* `sdePathwiseUniqueOn_unitBall`: the same as pathwise uniqueness on the set of paths in the ball.
* `sdePathwiseUniqueOn_unitBall_neg_mul`: the equation `dX = -c X dt + √(2 (1 - |X|²)) dB`.
* `sdeUniqueInLawOn_unitBall_neg_mul`, `exists_solutionMap_unitBall_neg_mul`: for the same equation,
  uniqueness in law and the solution as a function of the start and the Brownian path.

## References

* [D. DeBlassie, *Uniqueness for diffusions degenerating at the boundary of a smooth bounded
  set*][DeBlassie2004], Theorem 1.1 and Section 5, question 1
* [J. M. Swart, *Pathwise uniqueness for a SDE with non-Lipschitz coefficients*][Swart2002]
* [M. Larsson and S. Pulido, *Polynomial diffusions on compact quadric sets*][LarssonPulido2017],
  Theorem 4.6
* [T. Yamada and S. Watanabe, *On the uniqueness of solutions of stochastic differential
  equations*][YamadaWatanabe1971]

## Tags

pathwise uniqueness, stochastic differential equation, unit ball, degenerate diffusion,
non-Lipschitz coefficients, polynomial diffusion, MSC 60H10, MSC 60J60
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
  MathFinLib.FilteredIto.CommonPredictable MathFinLib.FilteredIto.CommonIto
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.FilteredIto.UnitBall
open scoped NNReal ENNReal

namespace UnitBall

/-! ### The drift on the ball -/

section Ball

variable {ι : Type*} [Fintype ι]

/-- The coordinates of a point of the ball are at most `1` in absolute value. -/
lemma abs_le_one_of_sum_sq_le {x : ι → ℝ} (hx : ∑ k, x k ^ 2 ≤ 1) (i : ι) : |x i| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  exact (Finset.single_le_sum (f := fun k ↦ x k ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ i)).trans hx

/-- A drift `β` that is `K`-Lipschitz on the ball for the sup norm, with `‖β 0‖ ≤ K`, is at most
`2 K` on the ball, and satisfies there the three bounds of `exists_generator_lyapunov_le` with
`L = 3 n K`, where `n` is the dimension. -/
lemma drift_bounds {β : (ι → ℝ) → ι → ℝ} {K : ℝ≥0}
    (hβ : LipschitzOnWith K β {x | ∑ k, x k ^ 2 ≤ 1}) (h0 : ‖β 0‖ ≤ K) {x y : ι → ℝ}
    (hx : ∑ k, x k ^ 2 ≤ 1) (hy : ∑ k, y k ^ 2 ≤ 1) {r : ℝ} (hr : 0 ≤ r)
    (hxy : ∑ k, (x k - y k) ^ 2 = r ^ 2) :
    (∀ i, |β x i| ≤ 2 * K) ∧
    |∑ i, x i * β x i - ∑ i, y i * β y i| ≤ 3 * Fintype.card ι * K * r ∧
    |∑ i, y i * β y i| ≤ 3 * Fintype.card ι * K ∧
    |∑ i, (x i - y i) * (β x i - β y i)| ≤ 3 * Fintype.card ι * K * r ^ 2 := by
  have hK : (0 : ℝ) ≤ K := K.coe_nonneg
  have hz (i : ι) : |x i - y i| ≤ r := by
    refine abs_le_of_sq_le_sq ?_ hr
    rw [← hxy]
    exact Finset.single_le_sum (f := fun k ↦ (x k - y k) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  have hd (i : ι) : |β x i - β y i| ≤ K * r := by
    calc |β x i - β y i| ≤ ‖β x - β y‖ := norm_le_pi_norm (β x - β y) i
      _ ≤ K * ‖x - y‖ := hβ.norm_sub_le hx hy
      _ ≤ K * r := by gcongr; exact (pi_norm_le_iff_of_nonneg hr).2 hz
  have hbd {w : ι → ℝ} (hw : ∑ k, w k ^ 2 ≤ 1) (i : ι) : |β w i| ≤ 2 * K := by
    have h1 : ‖β w - β 0‖ ≤ K * ‖w - 0‖ := hβ.norm_sub_le hw (by simp)
    have h2 : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (abs_le_one_of_sum_sq_le hw)
    calc |β w i| ≤ ‖β w‖ := norm_le_pi_norm (β w) i
      _ ≤ ‖β w - β 0‖ + ‖β 0‖ := by simpa using norm_add_le (β w - β 0) (β 0)
      _ ≤ K * 1 + K := by rw [sub_zero] at h1; gcongr; exact h1.trans (by gcongr)
      _ = 2 * K := by ring
  have hsum {f : ι → ℝ} {c : ℝ} (hf : ∀ i, |f i| ≤ c) : |∑ i, f i| ≤ Fintype.card ι * c := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hf i).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine ⟨hbd hx, ?_, ?_, ?_⟩
  · rw [← Finset.sum_sub_distrib]
    refine (hsum (c := 3 * K * r) fun i ↦ ?_).trans_eq (by ring)
    calc |x i * β x i - y i * β y i| = |(x i - y i) * β x i + y i * (β x i - β y i)| := by
          congr 1; ring
      _ ≤ |x i - y i| * |β x i| + |y i| * |β x i - β y i| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ r * (2 * K) + 1 * (K * r) := by
          gcongr
          exacts [hz i, hbd hx i, abs_le_one_of_sum_sq_le hy i, hd i]
      _ = _ := by ring
  · refine (hsum (c := 1 * (2 * K)) fun i ↦ ?_).trans ?_
    · rw [abs_mul]
      gcongr
      exacts [abs_le_one_of_sum_sq_le hy i, hbd hy i]
    · have : 0 ≤ (Fintype.card ι : ℝ) * K := by positivity
      linarith
  · refine (hsum (c := r * (K * r)) fun i ↦ ?_).trans ?_
    · rw [abs_mul]
      gcongr
      exacts [hz i, hd i]
    · have : 0 ≤ (Fintype.card ι : ℝ) * K * r ^ 2 := by positivity
      linarith

end Ball

/-! ### The pair of solutions -/

section Pair

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype ι] [DecidableEq ι] {B : ι → ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianFamily B ℱ μ} {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {γ : ℝ≥0 → ℝ}
  {X X' : Ω → C(ℝ≥0, ι → ℝ)}

/-- The state of the two solutions at the time `t`. -/
def pairState (X X' : Ω → C(ℝ≥0, ι → ℝ)) (t : ℝ≥0) (ω : Ω) : ι ⊕ ι → ℝ :=
  Sum.elim (X ω t) (X' ω t)

/-- Two solutions for one Brownian family are one Itô process in twice the dimension. -/
private lemma isItoProcessUntil_pair (hb : Measurable (Function.uncurry b))
    (hX : SolvesSDE hB b (fun t x i j ↦ if i = j then γ t * √(1 - ∑ k, x k ^ 2) else 0) X)
    (hX' : SolvesSDE hB b (fun t x i j ↦ if i = j then γ t * √(1 - ∑ k, x k ^ 2) else 0) X')
    (T : ℝ≥0) :
    IsItoProcessUntil hB T (fun _ ↦ T) (fun i ω ↦ pairState X X' 0 ω i)
      (fun i s ω ↦ Sum.elim (b s (X ω s)) (b s (X' ω s)) i)
      (fun i j s ω ↦ pairNoise (γ s * √(depthL (pairState X X' s ω)))
        (γ s * √(depthR (pairState X X' s ω))) i j)
      (fun i s ω ↦ pairState X X' s ω i) where
  adapted := by
    have h {Z : Ω → C(ℝ≥0, ι → ℝ)} (hZ : SolvesSDE hB b
        (fun t x i j ↦ if i = j then γ t * √(1 - ∑ k, x k ^ 2) else 0) Z) (i : ι) (t : ℝ≥0) :
        StronglyMeasurable[ℱ t] fun ω ↦ Z ω t i :=
      (continuous_apply i).comp_stronglyMeasurable ((hZ 0).adapted t)
    rintro (i | i) t
    exacts [h hX i t, h hX' i t]
  continuous := by
    rintro (i | i) ω
    exacts [(continuous_apply i).comp (X ω).continuous, (continuous_apply i).comp (X' ω).continuous]
  drift := by
    have hbi (i : ι) : Measurable (Function.uncurry fun (s : ℝ≥0) (x : ι → ℝ) ↦ b s x i) :=
      (measurable_pi_apply i).comp hb
    rintro (i | i)
    exacts [isStronglyPredictable_comp (hbi i) (hX 0).adapted (hX 0).continuous,
      isStronglyPredictable_comp (hbi i) (hX' 0).adapted (hX' 0).continuous]
  integrableOn_drift := ae_of_all _ fun ω ↦ by
    rintro (i | i)
    exacts [(hX T).drift i ω, (hX' T).drift i ω]
  noise := by
    rintro (i | i) j
    exacts [(hX T).diffusion i j, (hX' T).diffusion i j]
  eq_integral := by
    filter_upwards [(hX T).equation, (hX' T).equation] with ω h1 h2 t ht
    rintro (i | i)
    exacts [h1 t ht i, h2 t ht i]

/-- The coordinates of the pair are adapted. -/
private lemma measurable_pairState_coord (hX : SolvesSDE hB b
      (fun t x i j ↦ if i = j then γ t * √(1 - ∑ k, x k ^ 2) else 0) X)
    (hX' : SolvesSDE hB b (fun t x i j ↦ if i = j then γ t * √(1 - ∑ k, x k ^ 2) else 0) X')
    (t : ℝ≥0) (i : ι ⊕ ι) : Measurable[ℱ t] fun ω ↦ pairState X X' t ω i := by
  rcases i with i | i
  exacts [(measurable_pi_apply i).comp (hX.measurable_apply t),
    (measurable_pi_apply i).comp (hX'.measurable_apply t)]

/-- The pair at a fixed time is a random vector. -/
private lemma measurable_pairState_apply (hX : SolvesSDE hB b
      (fun t x i j ↦ if i = j then γ t * √(1 - ∑ k, x k ^ 2) else 0) X)
    (hX' : SolvesSDE hB b (fun t x i j ↦ if i = j then γ t * √(1 - ∑ k, x k ^ 2) else 0) X')
    (t : ℝ≥0) : Measurable (pairState X X' t) :=
  measurable_pi_iff.2 fun i ↦ (measurable_pairState_coord hX hX' t i).mono (ℱ.le t) le_rfl

omit mΩ [DecidableEq ι] [Fintype ι] in
/-- The pair has continuous paths. -/
private lemma continuous_pairState (X X' : Ω → C(ℝ≥0, ι → ℝ)) (ω : Ω) :
    Continuous fun t ↦ pairState X X' t ω := by
  refine continuous_pi ?_
  rintro (i | i)
  exacts [(continuous_apply i).comp (X ω).continuous, (continuous_apply i).comp (X' ω).continuous]

/-- A continuous function of the two solutions is integrable at each time, and over time. -/
private lemma integrable_comp_pairState (hX : SolvesSDE hB b
      (fun t x i j ↦ if i = j then γ t * √(1 - ∑ k, x k ^ 2) else 0) X)
    (hX' : SolvesSDE hB b (fun t x i j ↦ if i = j then γ t * √(1 - ∑ k, x k ^ 2) else 0) X')
    (hball : ∀ᵐ ω ∂μ, ∀ t, pairState X X' t ω ∈ ballPairs ι) {w : (ι ⊕ ι → ℝ) → ℝ}
    (hw : Continuous w) (t : ℝ≥0) :
    Integrable (fun ω ↦ w (pairState X X' t ω)) μ ∧
      Integrable (fun p : ℝ≥0 × Ω ↦ w (pairState X X' p.1 p.2)) ((timeMeasureT t).prod μ) := by
  obtain ⟨D, hD⟩ := (isCompact_ballPairs (ι := ι)).exists_bound_of_continuousOn hw.continuousOn
  have h1 : Measurable (Function.uncurry (pairState X X')) :=
    measurable_uncurry_of_continuous_of_measurable (continuous_pairState X X')
      (measurable_pairState_apply hX hX')
  exact ⟨Integrable.of_bound (hw.measurable.comp
      (measurable_pairState_apply hX hX' t)).aestronglyMeasurable D
      (hball.mono fun ω h ↦ hD _ (h t)),
    Integrable.of_bound (hw.measurable.comp h1).aestronglyMeasurable D
      (ae_prod_of_ae_forall (hball.mono fun ω h s _ ↦ hD _ (h s)))⟩

/-- The modulus `r (5 - 2 log r)`. -/
private def modulus (r : ℝ) : ℝ := r * (5 - 2 * Real.log r)

private lemma modulus_eq (r : ℝ) : modulus r = 5 * r + 2 * Real.negMulLog r := by
  rw [modulus, Real.negMulLog]; ring

private lemma continuous_modulus : Continuous modulus := by
  simp only [funext modulus_eq]
  exact (continuous_const.mul continuous_id).add
    (continuous_const.mul Real.continuous_negMulLog)

private lemma concaveOn_modulus : ConcaveOn ℝ (Ici 0) modulus := by
  have h := ((concaveOn_id (convex_Ici (0 : ℝ))).smul (by norm_num : (0 : ℝ) ≤ 5)).add
    (Real.concaveOn_negMulLog.smul (zero_le_two (α := ℝ)))
  exact h.congr fun r _ ↦ (modulus_eq r).symm

/-- The distance of the two solutions. -/
private def gap (X X' : Ω → C(ℝ≥0, ι → ℝ)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  √(sqDist (pairState X X' t ω))

section Estimate

variable {T K : ℝ≥0}

/-- Itô's formula for `F`, in the mean. -/
private lemma exists_integral_gap_le_of_pos (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hb : Measurable (Function.uncurry b))
    (hc : ∀ t ≤ T, LipschitzOnWith K (b t) {x | ∑ k, x k ^ 2 ≤ 1} ∧ ‖b t 0‖ ≤ K ∧ |γ t| ≤ K)
    (hX : SolvesSDE hB b (fun t x i j ↦ if i = j then γ t * √(1 - ∑ k, x k ^ 2) else 0) X)
    (hX' : SolvesSDE hB b (fun t x i j ↦ if i = j then γ t * √(1 - ∑ k, x k ^ 2) else 0) X')
    (hball : ∀ᵐ ω ∂μ, ∀ t, pairState X X' t ω ∈ ballPairs ι)
    (h0 : ∀ᵐ ω ∂μ, X ω 0 = X' ω 0) :
    ∃ C, 0 < C ∧ ∀ t ≤ T, ∀ ε δ : ℝ, 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
      ∫ ω, gap X X' t ω ∂μ ≤ 64 * Fintype.card ι * (ε * (5 - Real.log δ)) + √δ
        + ∫ p, (C * modulus (gap X X' p.1 p.2)
            + C * (5 - Real.log δ) * defect ε (pairState X X' p.1 p.2) + C * ((δ + ε) / √δ))
          ∂(timeMeasureT t).prod μ := by
  obtain ⟨C, hC, hgen⟩ := exists_generator_lyapunov_le ι (G := (K : ℝ) ^ 2)
    (L := 3 * Fintype.card ι * K) (by positivity) (by positivity)
  refine ⟨C, hC, fun t ht ε δ hε hε1 hδ hδ1 ↦ ?_⟩
  have hF := contDiff_lyapunov (ι := ι) hε hδ
  -- the coefficients are bounded
  have hbd : ∀ᵐ ω ∂μ, ∀ s ∈ Ioc 0 t, ∀ i,
      |(Sum.elim (b s (X ω s)) (b s (X' ω s)) : ι ⊕ ι → ℝ) i| ≤ 2 * K := by
    filter_upwards [hball] with ω h s hs
    have h1 := (hc s (hs.2.trans ht))
    have h2 := h s
    have hx : ∑ k, X ω s k ^ 2 ≤ 1 := sub_nonneg.1 h2.1
    have hx' : ∑ k, X' ω s k ^ 2 ≤ 1 := sub_nonneg.1 h2.2
    rintro (i | i)
    exacts [(drift_bounds h1.1 h1.2.1 hx hx (r := 0) le_rfl (by simp)).1 i,
      (drift_bounds h1.1 h1.2.1 hx' hx' (r := 0) le_rfl (by simp)).1 i]
  have hnoise : ∀ᵐ ω ∂μ, ∀ s ∈ Ioc 0 t, ∀ (i : ι ⊕ ι) (j : ι),
      |pairNoise (γ s * √(depthL (pairState X X' s ω))) (γ s * √(depthR (pairState X X' s ω)))
        i j| ≤ 2 * K := by
    refine ae_of_all _ fun ω s hs (i : ι ⊕ ι) (j : ι) ↦ ?_
    have h1 := (hc s (hs.2.trans ht)).2.2
    have h2 {w : ℝ} (hw : w ≤ 1) : |γ s * √w| ≤ 2 * K := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc |γ s| * √w ≤ K * 1 := by
            gcongr; exact Real.sqrt_le_one.2 hw
        _ ≤ 2 * K := by linarith [K.coe_nonneg]
    rcases i with i | i <;> by_cases hij : i = j
    · simpa [pairNoise, hij] using h2 (depthL_le_one _)
    · simp [pairNoise, hij]
    · simpa [pairNoise, hij] using h2 (depthR_le_one _)
    · simp [pairNoise, hij]
  obtain ⟨hgi, hdyn⟩ := (isItoProcessUntil_pair hb hX hX' t).integral_comp_eq hBc
    (measurable_pairState_coord hX hX' 0) (isCompact_ballPairs (ι := ι))
    (hball.mono fun ω h s _ ↦ h s) hbd hnoise isOpen_univ (subset_univ _) hF.contDiffOn
  have hgap : Continuous fun p : ι ⊕ ι → ℝ ↦ √(sqDist p) := continuous_sqDist.sqrt
  have h1 : ∫ ω, gap X X' t ω ∂μ ≤ ∫ ω, lyapunov ε δ (pairState X X' t ω) ∂μ :=
    integral_mono_ae (integrable_comp_pairState hX hX' hball hgap t).1
      (integrable_comp_pairState hX hX' hball hF.continuous t).1
      (hball.mono fun ω h ↦ sqrt_sqDist_le_lyapunov hε hε1 hδ hδ1 (h t))
  have h2 : ∫ ω, lyapunov ε δ (pairState X X' 0 ω) ∂μ
      ≤ 64 * Fintype.card ι * (ε * (5 - Real.log δ)) + √δ := by
    refine (integral_mono_ae (integrable_comp_pairState hX hX' hball hF.continuous 0).1
      (integrable_const _) (h0.mono fun ω h ↦ lyapunov_le_of_sqDist_eq_zero hε hδ ?_)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
    simp [sqDist, pairState, h]
  have h3 := integral_mono_ae hgi (((integrable_comp_pairState hX hX' hball
      ((continuous_modulus.comp hgap).const_mul C) t).2.add (integrable_comp_pairState hX hX' hball
      ((continuous_defect hε).const_mul (C * (5 - Real.log δ))) t).2).add
      (integrable_const (C * ((δ + ε) / √δ)))) (by
    filter_upwards [ae_prod_of_ae_forall (T := t) (hball.mono fun ω h s _ ↦ h s),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with p hp hs
    have hcs := hc p.1 (hs.2.trans ht)
    have hx : ∑ k, X p.2 p.1 k ^ 2 ≤ 1 := sub_nonneg.1 hp.1
    have hx' : ∑ k, X' p.2 p.1 k ^ 2 ≤ 1 := sub_nonneg.1 hp.2
    have hr := (Real.sq_sqrt (sqDist_nonneg (pairState X X' p.1 p.2))).symm
    obtain ⟨-, d1, d2, d3⟩ := drift_bounds hcs.1 hcs.2.1 hx hx' (Real.sqrt_nonneg _) hr
    rw [← hr] at d3
    refine hgen hp (sq_nonneg (γ p.1)) ?_ hε hε1 hδ hδ1 ?_ ?_ ?_ d1 d2 d3
    · rw [← sq_abs]; gcongr; exact hcs.2.2
    · rw [mul_pow, Real.sq_sqrt hp.1]
    · rw [mul_pow, Real.sq_sqrt hp.2]
    · calc 0 ≤ γ p.1 ^ 2 * (√(depthL (pairState X X' p.1 p.2))
            * √(depthR (pairState X X' p.1 p.2))) := by positivity
        _ = _ := by ring)
  refine h1.trans ?_
  rw [hdyn]
  exact add_le_add h2 h3

omit [IsProbabilityMeasure μ] [DecidableEq ι] in
/-- The rounding error of the Lyapunov function vanishes at each point. -/
private lemma tendsto_defect (p : ι ⊕ ι → ℝ) :
    Tendsto (fun ε : ℝ ↦ defect ε p) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun ε : ℝ ↦ ε ^ 2 / (depthL p - depthR p) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine (Continuous.tendsto' ?_ 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    fun_prop
  exact squeeze_zero' (eventually_mem_nhdsWithin.mono fun ε hε ↦ defect_nonneg hε p)
    (eventually_mem_nhdsWithin.mono fun ε hε ↦ defect_le_div hε p) h

/-- The limits `ε → 0` and then `δ → 0`. -/
private lemma exists_integral_gap_le (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hb : Measurable (Function.uncurry b))
    (hc : ∀ t ≤ T, LipschitzOnWith K (b t) {x | ∑ k, x k ^ 2 ≤ 1} ∧ ‖b t 0‖ ≤ K ∧ |γ t| ≤ K)
    (hX : SolvesSDE hB b (fun t x i j ↦ if i = j then γ t * √(1 - ∑ k, x k ^ 2) else 0) X)
    (hX' : SolvesSDE hB b (fun t x i j ↦ if i = j then γ t * √(1 - ∑ k, x k ^ 2) else 0) X')
    (hball : ∀ᵐ ω ∂μ, ∀ t, pairState X X' t ω ∈ ballPairs ι)
    (h0 : ∀ᵐ ω ∂μ, X ω 0 = X' ω 0) :
    ∃ C, 0 < C ∧ ∀ t ≤ T, ∫ ω, gap X X' t ω ∂μ
      ≤ C * ∫ p, modulus (gap X X' p.1 p.2) ∂(timeMeasureT t).prod μ := by
  obtain ⟨C, hC, h⟩ := exists_integral_gap_le_of_pos hBc hb hc hX hX' hball h0
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  set ν := (timeMeasureT t).prod μ
  set I := ∫ p, modulus (gap X X' p.1 p.2) ∂ν
  have hgap : Continuous fun p : ι ⊕ ι → ℝ ↦ √(sqDist p) := continuous_sqDist.sqrt
  have hI : Integrable (fun p : ℝ≥0 × Ω ↦ modulus (gap X X' p.1 p.2)) ν :=
    (integrable_comp_pairState hX hX' hball (continuous_modulus.comp hgap) t).2
  have hD {ε : ℝ} (hε : 0 < ε) :
      Integrable (fun p : ℝ≥0 × Ω ↦ defect ε (pairState X X' p.1 p.2)) ν :=
    (integrable_comp_pairState hX hX' hball (continuous_defect hε) t).2
  -- the integral on the right in three parts
  have h1 {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
      ∫ ω, gap X X' t ω ∂μ ≤ 64 * Fintype.card ι * (ε * (5 - Real.log δ)) + √δ
        + (C * I + C * (5 - Real.log δ) * ∫ p, defect ε (pairState X X' p.1 p.2) ∂ν
          + ν.real univ * (C * ((δ + ε) / √δ))) := by
    refine (h t ht ε δ hε hε1 hδ hδ1).trans_eq ?_
    congr 1
    have h1 : Integrable (fun p : ℝ≥0 × Ω ↦ C * modulus (gap X X' p.1 p.2)
        + C * (5 - Real.log δ) * defect ε (pairState X X' p.1 p.2)) ν :=
      (hI.const_mul C).add ((hD hε).const_mul _)
    rw [integral_add h1 (integrable_const _), integral_add (hI.const_mul C) ((hD hε).const_mul _),
      integral_const_mul, integral_const_mul, integral_const, smul_eq_mul]
  -- the limit `ε → 0`
  have h2 {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
      ∫ ω, gap X X' t ω ∂μ ≤ √δ + (C * I + ν.real univ * (C * √δ)) := by
    have hlim : Tendsto (fun ε ↦ ∫ p, defect ε (pairState X X' p.1 p.2) ∂ν) (𝓝[>] 0) (𝓝 0) := by
      have := tendsto_integral_filter_of_dominated_convergence (μ := ν) (l := 𝓝[>] (0 : ℝ))
        (F := fun ε p ↦ defect ε (pairState X X' p.1 p.2)) (f := fun _ ↦ 0) (fun _ ↦ 1)
        (eventually_mem_nhdsWithin.mono fun ε hε ↦ (hD hε).aestronglyMeasurable)
        (eventually_mem_nhdsWithin.mono fun ε hε ↦ ae_of_all _ fun p ↦ by
          rw [Real.norm_of_nonneg (defect_nonneg hε _)]; exact defect_le_one hε _)
        (integrable_const _) (ae_of_all _ fun p ↦ tendsto_defect _)
      simpa using this
    have hε : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h3 : Tendsto (fun ε ↦ 64 * Fintype.card ι * (ε * (5 - Real.log δ)) + √δ
        + (C * I + C * (5 - Real.log δ) * ∫ p, defect ε (pairState X X' p.1 p.2) ∂ν
          + ν.real univ * (C * ((δ + ε) / √δ)))) (𝓝[>] 0)
        (𝓝 (64 * Fintype.card ι * (0 * (5 - Real.log δ)) + √δ
          + (C * I + C * (5 - Real.log δ) * 0 + ν.real univ * (C * ((δ + 0) / √δ))))) :=
      (((hε.mul_const _).const_mul _).add_const _).add
        (((hlim.const_mul _).const_add _).add
          ((((hε.const_add δ).div_const _).const_mul C).const_mul _))
    refine (ge_of_tendsto h3 ?_).trans_eq (by rw [add_zero, Real.div_sqrt]; ring)
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    exact h1 hε.1 hε.2 hδ hδ1
  -- the limit `δ → 0`
  have h3 : Tendsto (fun δ ↦ √δ + (C * I + ν.real univ * (C * √δ))) (𝓝[>] 0)
      (𝓝 (√0 + (C * I + ν.real univ * (C * √0)))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  refine (ge_of_tendsto h3 ?_).trans_eq (by simp)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
  exact h2 hδ.1 hδ.2

/-- The distance has the mean zero, by Jensen's inequality and Osgood's lemma. -/
private lemma integral_gap_eq_zero (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hb : Measurable (Function.uncurry b))
    (hc : ∀ t ≤ T, LipschitzOnWith K (b t) {x | ∑ k, x k ^ 2 ≤ 1} ∧ ‖b t 0‖ ≤ K ∧ |γ t| ≤ K)
    (hX : SolvesSDE hB b (fun t x i j ↦ if i = j then γ t * √(1 - ∑ k, x k ^ 2) else 0) X)
    (hX' : SolvesSDE hB b (fun t x i j ↦ if i = j then γ t * √(1 - ∑ k, x k ^ 2) else 0) X')
    (hball : ∀ᵐ ω ∂μ, ∀ t, pairState X X' t ω ∈ ballPairs ι)
    (h0 : ∀ᵐ ω ∂μ, X ω 0 = X' ω 0) : ∫ ω, gap X X' T ω ∂μ = 0 := by
  obtain ⟨C, hC, h⟩ := exists_integral_gap_le hBc hb hc hX hX' hball h0
  have hgap : Continuous fun p : ι ⊕ ι → ℝ ↦ √(sqDist p) := continuous_sqDist.sqrt
  have hint (t : ℝ≥0) : Integrable (gap X X' t) μ :=
    (integrable_comp_pairState hX hX' hball hgap t).1
  have hmod (t : ℝ≥0) : Integrable (fun ω ↦ modulus (gap X X' t ω)) μ ∧
      Integrable (fun p : ℝ≥0 × Ω ↦ modulus (gap X X' p.1 p.2)) ((timeMeasureT t).prod μ) :=
    integrable_comp_pairState hX hX' hball (continuous_modulus.comp hgap) t
  set φ : ℝ≥0 → ℝ := fun t ↦ ∫ ω, gap X X' t ω ∂μ
  have hφ0 (t : ℝ≥0) : 0 ≤ φ t := integral_nonneg fun ω ↦ Real.sqrt_nonneg _
  have hφc : Continuous φ := by
    refine continuous_of_dominated (bound := fun _ ↦ 2) (fun t ↦ (hint t).aestronglyMeasurable)
      (fun t ↦ hball.mono fun ω hω ↦ ?_) (integrable_const _)
      (ae_of_all _ fun ω ↦ hgap.comp (continuous_pairState X X' ω))
    rw [gap, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left zero_le_two]
    exact (sqDist_le_four (hω t)).trans_eq (by norm_num)
  set f : ℝ → ℝ := fun x ↦ φ x.toNNReal
  have hfc : Continuous f := hφc.comp continuous_real_toNNReal
  have hfe (x : ℝ) : f x * (5 * C - 2 * C * Real.log (f x)) = C * modulus (f x) := by
    rw [modulus]; ring
  have hκ : Continuous fun x ↦ C * modulus (f x) := (continuous_modulus.comp hfc).const_mul C
  have key := eq_zero_of_le_integral_mul_sub_log (f := f) (a := 5 * C) (b := 2 * C) (T := T)
    (by positivity) (fun t _ ↦ hφ0 _) (by simpa only [hfe] using hκ.integrableOn_Ioc)
    (fun t ht ↦ ?_) T (right_mem_Icc.2 T.coe_nonneg)
  · simpa [f] using key
  simp only [hfe]
  lift t to ℝ≥0 using ht.1
  rw [intervalIntegral.integral_const_mul,
    ← ItoIntegralProcessGeneral.timeMeasure_Ioc_eq_interval (g := fun s ↦ modulus (φ s))]
  simp only [f, Real.toNNReal_coe]
  refine (h t (NNReal.coe_le_coe.1 ht.2)).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [integral_prod _ (hmod t).2]
  refine integral_mono (hmod t).2.integral_prod_left ?_ fun s ↦ ?_
  · exact ((continuous_modulus.comp hφc).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · exact concaveOn_modulus.le_map_integral continuous_modulus.continuousOn isClosed_Ici
      (ae_of_all _ fun ω ↦ Real.sqrt_nonneg _) (hint s) (hmod s).1

end Estimate

end Pair

end UnitBall

open UnitBall

section Main

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype ι] [DecidableEq ι] {B : ι → ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianFamily B ℱ μ} {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {γ : ℝ≥0 → ℝ}
  {X X' : Ω → C(ℝ≥0, ι → ℝ)}

/-- **Two solutions in the unit ball agree.** Let `X`, `X'` solve
`dX = b(t, X) dt + γ(t) √(1 - |X|²) dB` on one filtered probability space, for one Brownian family
with continuous paths. Suppose that `b` is jointly measurable, and that for each `T` some `K` is a
Lipschitz constant of `b(t, ·)` on the closed unit ball and a bound of `‖b(t, 0)‖` and `|γ(t)|`, for
all `t ≤ T`. If almost surely both paths stay in the ball and start at the same point, they are
equal almost surely. -/
theorem SolvesSDE.ae_eq_of_unitBall (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hb : Measurable (Function.uncurry b))
    (hc : ∀ T, ∃ K : ℝ≥0, ∀ t ≤ T, LipschitzOnWith K (b t) {x | ∑ k, x k ^ 2 ≤ 1} ∧
      ‖b t 0‖ ≤ K ∧ |γ t| ≤ K)
    (hX : SolvesSDE hB b (fun t x i j ↦ if i = j then γ t * √(1 - ∑ k, x k ^ 2) else 0) X)
    (hX' : SolvesSDE hB b (fun t x i j ↦ if i = j then γ t * √(1 - ∑ k, x k ^ 2) else 0) X')
    (hXb : ∀ᵐ ω ∂μ, ∀ t, ∑ k, X ω t k ^ 2 ≤ 1) (hXb' : ∀ᵐ ω ∂μ, ∀ t, ∑ k, X' ω t k ^ 2 ≤ 1)
    (h0 : ∀ᵐ ω ∂μ, X ω 0 = X' ω 0) : ∀ᵐ ω ∂μ, X ω = X' ω := by
  have hball : ∀ᵐ ω ∂μ, ∀ t, pairState X X' t ω ∈ ballPairs ι := by
    filter_upwards [hXb, hXb'] with ω h1 h2 t
    exact ⟨sub_nonneg.2 (h1 t), sub_nonneg.2 (h2 t)⟩
  have h1 (t : ℝ≥0) : ∀ᵐ ω ∂μ, X ω t = X' ω t := by
    obtain ⟨K, hK⟩ := hc t
    have h2 := integral_gap_eq_zero hBc hb hK hX hX' hball h0
    have h3 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ Real.sqrt_nonneg _)
      (integrable_comp_pairState hX hX' hball continuous_sqDist.sqrt t).1).1 h2
    filter_upwards [h3] with ω hω
    have h4 : sqDist (pairState X X' t ω) = 0 := (Real.sqrt_eq_zero (sqDist_nonneg _)).1 hω
    funext i
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1 h4 i (Finset.mem_univ i)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)
  obtain ⟨S, hS, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  filter_upwards [(ae_ball_iff hS).2 fun t _ ↦ h1 t] with ω hω
  exact ContinuousMap.coe_injective ((X ω).continuous.ext_on hSd (X' ω).continuous hω)

universe u

/-- **Pathwise uniqueness in the unit ball** for `dX = b(t, X) dt + γ(t) √(1 - |X|²) dB` in any
finite dimension. The drift `b` is jointly measurable, and for each `T` some `K` is a Lipschitz
constant of `b(t, ·)` on the closed unit ball and a bound of `‖b(t, 0)‖` and `|γ(t)|`, for all
`t ≤ T`. The statement is about the solutions whose paths stay in the ball; it does not say that
there are any. -/
theorem sdePathwiseUniqueOn_unitBall {ι : Type u} [Fintype ι] [DecidableEq ι]
    {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {γ : ℝ≥0 → ℝ}
    (hb : Measurable (Function.uncurry b))
    (hc : ∀ T, ∃ K : ℝ≥0, ∀ t ≤ T, LipschitzOnWith K (b t) {x | ∑ k, x k ^ 2 ≤ 1} ∧
      ‖b t 0‖ ≤ K ∧ |γ t| ≤ K) :
    SDEPathwiseUniqueOn b (fun t x i (j : ι) ↦ if i = j then γ t * √(1 - ∑ k, x k ^ 2) else 0)
      {x | ∀ t, ∑ k, x t k ^ 2 ≤ 1} :=
  fun _ _ _ _ _ _ _ hBc _ _ hX hX' h1 h2 h0 ↦ hX.ae_eq_of_unitBall hBc hb hc hX' h1 h2 h0

/-- **Pathwise uniqueness in the unit ball with a linear drift**:
`dX = -c X dt + √(2 (1 - |X|²)) dB` in any finite dimension, for every real `c`, among the solutions
that stay in the closed unit ball. For `c < 0` there are none in dimension at least one, see the
module docstring. -/
theorem sdePathwiseUniqueOn_unitBall_neg_mul {ι : Type u} [Fintype ι] [DecidableEq ι] (c : ℝ) :
    SDEPathwiseUniqueOn (fun _ (x : ι → ℝ) i ↦ -c * x i)
      (fun _ x i (j : ι) ↦ if i = j then √(2 * (1 - ∑ k, x k ^ 2)) else 0)
      {x | ∀ t, ∑ k, x t k ^ 2 ≤ 1} := by
  simp only [Real.sqrt_mul zero_le_two]
  refine sdePathwiseUniqueOn_unitBall (γ := fun _ ↦ √2) (b := fun _ x i ↦ -c * x i) (by fun_prop)
    fun T ↦ ⟨‖-c‖₊ + ‖√2‖₊, fun t _ ↦ ⟨?_, ?_, ?_⟩⟩
  · exact ((lipschitzWith_smul (-c)).weaken le_self_add).lipschitzOnWith
  · simp only [Pi.zero_apply, mul_zero]
    exact norm_zero.trans_le (NNReal.coe_nonneg _)
  · exact NNReal.coe_le_coe.2 (le_add_self : ‖√2‖₊ ≤ ‖-c‖₊ + ‖√2‖₊)

end Main

section Law

universe u w

variable {ι : Type u} [Fintype ι]

/-- The paths that stay in the closed unit ball form a Borel set. -/
theorem measurableSet_forall_sum_sq_le_one :
    MeasurableSet {x : C(ℝ≥0, ι → ℝ) | ∀ t, ∑ k, x t k ^ 2 ≤ 1} := by
  rw [ofPred_forall]
  exact (isClosed_iInter fun t ↦ isClosed_le (by fun_prop) continuous_const).measurableSet

variable [DecidableEq ι]

/-- The drift `-c x` and the noise `√(2 (1 - |x|²))` are continuous in `x`, so along every
continuous path the drift is integrable and the noise is square integrable. -/
theorem isPathIntegrableCoeff_unitBall_neg_mul (c : ℝ) :
    IsPathIntegrableCoeff (fun _ (x : ι → ℝ) i ↦ -c * x i)
      (fun _ x i (j : ι) ↦ if i = j then √(2 * (1 - ∑ k, x k ^ 2)) else 0) where
  measurable_drift := by fun_prop
  measurable_diffusion := by
    refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
    by_cases h : i = j <;> simp only [Function.uncurry, h, ite_true, ite_false] <;> fun_prop
  drift _ _ _ := Continuous.integrableOn_Ioc (by fun_prop)
  diffusion _ _ i j := by
    by_cases h : i = j <;> simp only [h, ite_true, ite_false] <;>
      exact Continuous.integrableOn_Ioc (by fun_prop)

/-- **Uniqueness in law in the unit ball with a linear drift.** Two solutions of
`dX = -c X dt + √(2 (1 - |X|²)) dB` that stay in the closed unit ball, on two spaces, with the same
law of the start have the same law of the path, in any finite dimension and for every real `c`. For
`c < 0` there are no such solutions in dimension at least one, see the module docstring. -/
theorem sdeUniqueInLawOn_unitBall_neg_mul (c : ℝ) :
    SDEUniqueInLawOn (fun _ (x : ι → ℝ) i ↦ -c * x i)
      (fun _ x i (j : ι) ↦ if i = j then √(2 * (1 - ∑ k, x k ^ 2)) else 0)
      {x | ∀ t, ∑ k, x t k ^ 2 ≤ 1} :=
  (sdePathwiseUniqueOn_unitBall_neg_mul c).sdeUniqueInLawOn
    (isPathIntegrableCoeff_unitBall_neg_mul c) measurableSet_forall_sum_sq_le_one

/-- **A solution in the unit ball is a function of its start and the noise.** For every real `c` and
each law `μ₀` there is one measurable `F` with `X = F (X₀, B)` almost surely for every solution `X`
of `dX = -c X dt + √(2 (1 - |X|²)) dB` that stays in the closed unit ball and whose start has the
law `μ₀`, on every space and for every Brownian family `B` with continuous paths. The map `F` is
adapted to the filtration of the start and the Brownian path, completed with the null sets of the
law of `(X₀, B)`. This does not say that there is a solution; for `c < 0` there is none in
dimension at least one, see the module docstring. -/
theorem exists_solutionMap_unitBall_neg_mul (c : ℝ) (μ₀ : Measure (ι → ℝ)) :
    ∃ F : (ι → ℝ) × C(ℝ≥0, ι → ℝ) → C(ℝ≥0, ι → ℝ), Measurable F ∧
      ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : ι → ℝ≥0 → Ω → ℝ)
        (hB : IsBrownianFamily B ℱ P) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
        (X : Ω → C(ℝ≥0, ι → ℝ)),
        SolvesSDE hB (fun _ x i ↦ -c * x i)
          (fun _ x i j ↦ if i = j then √(2 * (1 - ∑ k, x k ^ 2)) else 0) X →
        (∀ᵐ ω ∂P, ∀ t, ∑ k, X ω t k ^ 2 ≤ 1) → P.map (fun ω ↦ X ω 0) = μ₀ →
          (∀ᵐ ω ∂P, X ω = F (X ω 0, brownianPath hBc ω)) ∧
          ∀ t, Measurable[startFiltration (ι → ℝ) ι t ⊔ nullsAlg inferInstance
            (P.map fun ω ↦ (X ω 0, brownianPath hBc ω)), pathFiltration (ι → ℝ) t] F :=
  (sdePathwiseUniqueOn_unitBall_neg_mul c).exists_solutionMap
    (isPathIntegrableCoeff_unitBall_neg_mul c) measurableSet_forall_sum_sq_le_one μ₀

end Law

end MathFinLib.FilteredIto
