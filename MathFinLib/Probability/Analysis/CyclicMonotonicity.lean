/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Maps with a cyclic monotonicity property are gradients

A map `T` on a set `S` such that the pairs `(T x, x - T x)`, `x ∈ S`, are cyclically monotone is on
`S` the proximal map of a convex lower semicontinuous function. Such a proximal map is nonexpansive
and is the gradient of a convex function on the whole space.

The convex function is given by its epigraph `K`, a closed convex set in `E × ℝ`. The proximal map
sends `x` to the first component of the point of `K` that maximises `⟪x, z⟫ - ‖z‖² / 2 - t`, and the
maximum is the convex function of which it is the gradient. For the set `S`, the set `K` is the
epigraph of Rockafellar's potential, the supremum over chains in `S`.

## Main results

* `exists_convexOn_gradient_of_epigraph`: the proximal map of a closed convex epigraph is
  nonexpansive and is the gradient of a convex function.
* `exists_convexOn_gradient_eq`: a map with the cyclic monotonicity property on `S` agrees on `S`
  with a nonexpansive gradient of a convex function.

## References

* [R. T. Rockafellar, *Convex Analysis*][Rockafellar1970], Theorems 24.8 and 31.5

## Tags

cyclic monotonicity, proximal map, convex potential, Rockafellar, MSC 47H05, MSC 26B25
-/

@[expose] public section

open Set
open scoped NNReal

namespace MathFinLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Proximal map of a convex function**, the function given by its epigraph `K`, a closed convex
set with an affine minorant. There is a nonexpansive map `P` that is the gradient of a convex
function, such that `x - P x` is a subgradient at a point `(P x, t)` of `K`, and `P x = z` whenever
`x - z` is a subgradient at a point `(z, t)` of `K`. The function behind `K` may take the value
      `+∞`.
For a finite convex function see also `proximalMap`, which is built on this theorem. -/
theorem exists_convexOn_gradient_of_epigraph {K : Set (E × ℝ)} (hne : K.Nonempty)
    (hcl : IsClosed K) (hco : Convex ℝ K) {a : E} {b : ℝ}
    (hab : ∀ p ∈ K, inner ℝ a p.1 + b ≤ p.2) :
    ∃ (φ : E → ℝ) (P : E → E), ConvexOn ℝ univ φ ∧ LipschitzWith 1 P ∧
      (∀ x, HasFDerivAt φ (innerSL ℝ (P x)) x) ∧
      (∀ x, ∃ t, (P x, t) ∈ K ∧ ∀ q ∈ K, t + inner ℝ (x - P x) (q.1 - P x) ≤ q.2) ∧
      ∀ x, ∀ p ∈ K, (∀ q ∈ K, p.2 + inner ℝ (x - p.1) (q.1 - p.1) ≤ q.2) → P x = p.1 := by
  set F : E → E × ℝ → ℝ := fun x p ↦ inner ℝ x p.1 - ‖p.1‖ ^ 2 / 2 - p.2 with hF
  have hmax : ∀ x, ∃ p ∈ K, ∀ q ∈ K, F x q ≤ F x p := by
    intro x
    obtain ⟨p₀, hp₀⟩ := hne
    have hFc : Continuous (F x) := by fun_prop
    refine hFc.continuousOn.exists_isMaxOn' hcl hp₀ ?_
    rw [Filter.eventually_inf_principal, Filter.hasBasis_cocompact.eventually_iff]
    set c : ℝ := -b - F x p₀
    set R : ℝ := 2 * ‖x - a‖ + 2 * |c| + 1
    set M : ℝ := ‖x‖ * R - F x p₀
    set N : ℝ := ‖a‖ * R - b
    refine ⟨Metric.closedBall 0 R ×ˢ Icc (-N) M, (isCompact_closedBall _ _).prod isCompact_Icc,
      fun q hq hqK ↦ ?_⟩
    by_contra! hlt
    refine hq ?_
    have h1 := hab q hqK
    simp only [hF] at hlt
    have h2 : inner ℝ x q.1 - inner ℝ a q.1 ≤ ‖x - a‖ * ‖q.1‖ := by
      rw [← inner_sub_left]; exact real_inner_le_norm _ _
    have hR : ‖q.1‖ ≤ R := by
      by_contra! h
      have h3 : 0 ≤ ‖x - a‖ := norm_nonneg _
      have h4 : 1 ≤ ‖q.1‖ := by linarith [abs_nonneg c, show R = _ from rfl]
      have h5 : c ≤ |c| * ‖q.1‖ := (le_abs_self c).trans (le_mul_of_one_le_right (abs_nonneg _) h4)
      have h6 : (‖x - a‖ + |c|) * ‖q.1‖ < ‖q.1‖ / 2 * ‖q.1‖ :=
        mul_lt_mul_of_pos_right (by linarith [show R = _ from rfl]) (by linarith)
      simp only [F, c] at *
      nlinarith
    have h7 : inner ℝ x q.1 ≤ ‖x‖ * R :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hR (norm_nonneg _))
    have h8 : -(‖a‖ * R) ≤ inner ℝ a q.1 :=
      (neg_le_neg (mul_le_mul_of_nonneg_left hR (norm_nonneg _))).trans
        (neg_le_of_abs_le (abs_real_inner_le_norm _ _))
    refine ⟨mem_closedBall_zero_iff.2 hR, ?_, ?_⟩
    · simp only [N]; linarith
    · simp only [M, F]; linarith [sq_nonneg ‖q.1‖]
  choose p hpK hp using hmax
  have hsub : ∀ x, ∀ q ∈ K, (p x).2 + inner ℝ (x - (p x).1) (q.1 - (p x).1) ≤ q.2 := by
    intro x q hq
    set d := q.1 - (p x).1 with hd
    have key : ∀ l : ℝ, 0 < l → l ≤ 1 →
        inner ℝ (x - (p x).1) d - (q.2 - (p x).2) ≤ l * (‖d‖ ^ 2 / 2) := by
      intro l hl hl1
      have h := hp x _ (hco.add_smul_sub_mem (hpK x) hq ⟨hl.le, hl1⟩)
      simp only [hF, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Prod.snd_add, Prod.smul_snd,
        Prod.snd_sub, smul_eq_mul, ← hd, inner_add_right, real_inner_smul_right,
        norm_add_sq_real, norm_smul, Real.norm_of_nonneg hl.le] at h
      rw [inner_sub_left]
      refine le_of_mul_le_mul_left ?_ hl
      nlinarith
    have h0 : inner ℝ (x - (p x).1) d - (q.2 - (p x).2) ≤ 0 := by
      refine ge_of_tendsto (x := nhdsWithin (0 : ℝ) (Ioi 0))
        (f := fun l ↦ l * (‖d‖ ^ 2 / 2)) ?_ ?_
      · exact ((continuous_mul_const _).tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioc_mem_nhdsGT one_pos] with l hl using key l hl.1 hl.2
    linarith
  set P : E → E := fun x ↦ (p x).1 with hP
  set φ : E → ℝ := fun x ↦ F x (p x) with hφ
  have hlip : LipschitzWith 1 P := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have h1 := hsub x _ (hpK y)
    have h2 := hsub y _ (hpK x)
    have h3 : ‖P x - P y‖ ^ 2 ≤ inner ℝ (x - y) (P x - P y) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [hP, inner_sub_left, inner_sub_right] at h1 h2 ⊢
      linarith
    have h4 := h3.trans (real_inner_le_norm _ _)
    nlinarith [norm_nonneg (x - y), norm_nonneg (P x - P y)]
  have hgrad : ∀ x y, inner ℝ (P x) (y - x) ≤ φ y - φ x := by
    intro x y
    have h : F y (p x) ≤ φ y := hp y _ (hpK x)
    simp only [hφ, hF, hP, inner_sub_right, real_inner_comm (p x).1] at h ⊢
    linarith
  refine ⟨φ, P, ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩, hlip, fun x ↦ ?_,
    fun x ↦ ⟨_, hpK x, hsub x⟩, fun x q hq h ↦ ?_⟩
  · set w := s • x + t • y with hw
    have h : φ w = s * F x (p w) + t * F y (p w) := by
      obtain rfl : t = 1 - s := by linarith
      simp only [hφ, hF, hw, inner_add_left, real_inner_smul_left]
      ring
    rw [h, smul_eq_mul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hp x _ (hpK w)) hs)
      (mul_le_mul_of_nonneg_left (hp y _ (hpK w)) ht)
  · rw [hasFDerivAt_iff_isLittleO]
    refine (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun y ↦ ?_)).trans_isLittleO
      (Asymptotics.isLittleO_pow_sub_sub x one_lt_two)
    have h1 := hgrad x y
    have h2 := hgrad y x
    have h3 : inner ℝ (P y - P x) (y - x) ≤ ‖y - x‖ ^ 2 := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [sq]
      gcongr
      simpa [dist_eq_norm] using hlip.dist_le_mul y x
    rw [← neg_sub y x, inner_neg_right] at h2
    rw [inner_sub_left] at h3
    rw [one_mul, innerSL_apply_apply, Real.norm_of_nonneg (by linarith), norm_pow, norm_norm]
    linarith
  · have h1 := h _ (hpK x)
    have h2 : F x q ≤ F x (p x) := hp x q hq
    have h3 : ‖(p x).1 - q.1‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real]
      simp only [hF, inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_comm q.1 (p x).1] at h1 h2 ⊢
      linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm h3 (sq_nonneg _))))

/-- If the pairs `(T x, x - T x)`, `x ∈ S`, are cyclically monotone, then `T` is on `S` the gradient
of a convex function on the whole space, and this gradient is nonexpansive. -/
theorem exists_convexOn_gradient_eq {S : Set E} {T : E → E}
    (hS : ∀ (N : ℕ) (x : Fin N → E) (σ : Equiv.Perm (Fin N)), (∀ i, x i ∈ S) →
      0 ≤ ∑ i, inner ℝ (x i - T (x i)) (T (x i) - T (x (σ i)))) :
    ∃ (φ : E → ℝ) (P : E → E), ConvexOn ℝ univ φ ∧ LipschitzWith 1 P ∧
      (∀ x, HasFDerivAt φ (innerSL ℝ (P x)) x) ∧ ∀ x ∈ S, P x = T x := by
  obtain rfl | ⟨x₀, hx₀⟩ := S.eq_empty_or_nonempty
  · refine ⟨fun _ ↦ 0, fun _ ↦ 0, convexOn_const _ convex_univ, LipschitzWith.const' _,
      fun x ↦ ?_, by simp⟩
    simpa using hasFDerivAt_const (0 : ℝ) x
  -- the affine function of a chain `x 0 = x₀, x 1, …, x n` in `S`
  let f : ℕ × (ℕ → E) → E → ℝ := fun c z ↦
    (∑ i ∈ Finset.range c.1, inner ℝ (c.2 i - T (c.2 i)) (T (c.2 (i + 1)) - T (c.2 i))) +
      inner ℝ (c.2 c.1 - T (c.2 c.1)) (z - T (c.2 c.1))
  let C : Set (ℕ × (ℕ → E)) := {c | c.2 0 = x₀ ∧ ∀ i, c.2 i ∈ S}
  have h0 : (0, fun _ ↦ x₀) ∈ C := ⟨rfl, fun _ ↦ hx₀⟩
  have hbase : ∀ c ∈ C, f c (T x₀) ≤ 0 := by
    intro c hc
    have h := hS (c.1 + 1) (fun i ↦ c.2 i) (finRotate _) fun i ↦ hc.2 i
    simp only [Fin.sum_univ_castSucc, finRotate_apply, Fin.coeSucc_eq_succ, Fin.last_add_one,
      Fin.val_castSucc, Fin.val_succ, Fin.val_last, Fin.val_zero, hc.1] at h
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ inner ℝ (c.2 i - T (c.2 i))
      (T (c.2 i) - T (c.2 (i + 1))))] at h
    simp only [← neg_sub (T (c.2 (_ + 1))), inner_neg_right, Finset.sum_neg_distrib] at h
    simp only [f]
    rw [← neg_sub (T (c.2 c.1)) (T x₀), inner_neg_right]
    linarith
  have hext : ∀ c ∈ C, ∀ y ∈ S, ∃ c' ∈ C, ∀ z,
      f c' z = f c (T y) + inner ℝ (y - T y) (z - T y) := by
    intro c hc y hy
    set u := Function.update c.2 (c.1 + 1) y with hu
    have hlast : u (c.1 + 1) = y := Function.update_self ..
    have hu' : ∀ i ≤ c.1, u i = c.2 i := fun i hi ↦ Function.update_of_ne (by lia) ..
    refine ⟨(c.1 + 1, u), ⟨(hu' 0 (Nat.zero_le _)).trans hc.1, fun i ↦ ?_⟩, fun z ↦ ?_⟩
    · rcases eq_or_ne i (c.1 + 1) with rfl | hi
      · change u (c.1 + 1) ∈ S
        rwa [hlast]
      · change u i ∈ S
        rw [hu, Function.update_of_ne hi]
        exact hc.2 i
    · simp only [f, Finset.sum_range_succ, hlast, hu' _ le_rfl]
      congr 2
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [hu' i hi.le, hu' (i + 1) hi]
  have haff : ∀ c, ∃ (a : E) (b : ℝ), ∀ z, f c z = inner ℝ a z + b := fun c ↦
    ⟨c.2 c.1 - T (c.2 c.1),
      (∑ i ∈ Finset.range c.1, inner ℝ (c.2 i - T (c.2 i)) (T (c.2 (i + 1)) - T (c.2 i))) -
        inner ℝ (c.2 c.1 - T (c.2 c.1)) (T (c.2 c.1)),
      fun z ↦ by simp only [f, inner_sub_right]; ring⟩
  -- the epigraph of the supremum of these functions
  set K : Set (E × ℝ) := ⋂ c ∈ C, {p | f c p.1 ≤ p.2} with hK
  have memK : ∀ p, p ∈ K ↔ ∀ c ∈ C, f c p.1 ≤ p.2 := fun p ↦ by simp [hK]
  have hcl : IsClosed K := by
    refine isClosed_biInter fun c _ ↦ isClosed_le ?_ continuous_snd
    simp only [f]; fun_prop
  have hco : Convex ℝ K := by
    refine convex_iInter₂ fun c _ ↦ ?_
    obtain ⟨a, b, hab⟩ := haff c
    have : {p : E × ℝ | f c p.1 ≤ p.2} =
        {p | ((innerₗ E a).comp (.fst ℝ E ℝ) - .snd ℝ E ℝ) p ≤ -b} := by
      ext p
      simp only [mem_ofPred_eq, hab, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, innerₗ_apply_apply]
      constructor <;> intro h <;> linarith
    rw [this]
    exact convex_halfSpace_le (LinearMap.isLinear _) _
  have hmem : ∀ x ∈ S, ∃ t, (T x, t) ∈ K ∧
      ∀ q ∈ K, t + inner ℝ (x - T x) (q.1 - T x) ≤ q.2 := by
    intro x hx
    have : Nonempty C := ⟨⟨_, h0⟩⟩
    have hbdd : BddAbove (range fun c : C ↦ f c (T x)) := by
      refine ⟨-inner ℝ (x - T x) (T x₀ - T x), forall_mem_range.2 fun c ↦ ?_⟩
      obtain ⟨c', hc', h⟩ := hext c c.2 x hx
      linarith [h (T x₀), hbase c' hc']
    refine ⟨⨆ c : C, f c (T x), (memK _).2 fun c hc ↦ le_ciSup hbdd ⟨c, hc⟩, fun q hq ↦ ?_⟩
    rw [← le_sub_iff_add_le]
    refine ciSup_le fun c ↦ le_sub_iff_add_le.2 ?_
    obtain ⟨c', hc', h⟩ := hext c c.2 x hx
    exact (h q.1).symm.trans_le ((memK q).1 hq c' hc')
  obtain ⟨t₀, ht₀, -⟩ := hmem x₀ hx₀
  obtain ⟨a, b, hab⟩ := haff (0, fun _ ↦ x₀)
  obtain ⟨φ, P, hφ, hP, hd, -, h⟩ := exists_convexOn_gradient_of_epigraph ⟨_, ht₀⟩ hcl hco
    (a := a) (b := b) fun p hp ↦ (hab p.1).symm.trans_le ((memK p).1 hp _ h0)
  refine ⟨φ, P, hφ, hP, hd, fun x hx ↦ ?_⟩
  obtain ⟨t, ht, hsub⟩ := hmem x hx
  exact h x _ ht hsub

end MathFinLib
