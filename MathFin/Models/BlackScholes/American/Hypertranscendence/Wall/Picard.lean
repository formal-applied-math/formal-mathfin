/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Solve
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Holomorphic extension by weighted Picard iteration

The operator contracts differences on the complex domain and independently
contracts the distance to the prescribed trace on a subset. No continuity or
differentiability of the given trace is needed.

## Main results

* `picard`: let `E` be open, `S ⊆ E`, `M > 0`, and `Bounded S M v`. Suppose `P` maps functions
  that are complex differentiable on `E` with `Bounded E M` to functions of the same kind, halves
  weighted bounds of differences on `E`, and halves weighted bounds of the distance to `v` on `S`.
  Then some `U` is complex differentiable on `E`, satisfies `Bounded E M U`, and equals `v` on
  `S`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Picard iteration, contraction, holomorphic extension, weighted bound, MSC 35R35, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Wall
open Set Filter
open scoped Topology

private theorem geometric_vanish (M : ℝ) :
    Tendsto (fun n : ℕ => M * (1/2 : ℝ)^n) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ))
    (by norm_num) (by norm_num)).const_mul M

/-- Extend the prescribed values by the uniform limit of iterates starting at zero. -/
theorem picard {E S : Set ℂ} (ho : IsOpen E) (hs : S ⊆ E)
    {M : ℝ} (hm : 0 < M) {P : (ℂ → ℂ) → ℂ → ℂ} {v : ℂ → ℂ}
    (hb : Bounded S M v)
    (hp : ∀ U, Smooth E U → Bounded E M U → Smooth E (P U) ∧ Bounded E M (P U))
    (hd : ∀ U W, Smooth E U → Smooth E W → Bounded E M U → Bounded E M W →
      ∀ d : ℝ, 0 ≤ d → Bounded E d (U-W) → Bounded E (d/2) (P U - P W))
    (hv : ∀ U, Smooth E U → Bounded E M U → ∀ d : ℝ, 0 ≤ d →
      Bounded S d (U-v) → Bounded S (d/2) (P U - v)) :
    ∃ U, Smooth E U ∧ Bounded E M U ∧ EqOn U v S := by
  let F (n : ℕ) := P^[n] (0 : ℂ → ℂ)
  have hstep (n : ℕ) : F (n+1) = P (F n) := Function.iterate_succ_apply' _ _ _
  have hF (n : ℕ) : Smooth E (F n) ∧ Bounded E M (F n) := by
    induction n with
    | zero =>
      change Smooth E 0 ∧ Bounded E M 0
      refine ⟨fun _ _ => differentiableAt_const _, ?_⟩
      intro w _
      simpa using (mul_pos hm (shape_pos (norm_nonneg w))).le
    | succ n ih =>
      rw [hstep]
      exact hp _ ih.1 ih.2
  -- Remove the common last N applications of P, then use the uniform ball
  -- bound on both earlier iterates.
  have hpair (N m n : ℕ) :
      Bounded E (2*M*(1/2)^N) (F (m+N) - F (n+N)) := by
    induction N with
    | zero =>
      intro w hw
      simp only [Nat.add_zero, pow_zero, mul_one, Pi.sub_apply]
      exact (norm_sub_le _ _).trans (by linarith [(hF m).2 hw, (hF n).2 hw])
    | succ N ih =>
      rw [← Nat.add_assoc, ← Nat.add_assoc, hstep, hstep,
        show 2*M*(1/2:ℝ)^(N+1) = (2*M*(1/2)^N)/2 by rw [pow_succ]; ring]
      exact hd _ _ (hF _).1 (hF _).1 (hF _).2 (hF _).2 _ (by positivity) ih
  have hC : UniformCauchySeqOn F atTop E := by
    refine Metric.uniformCauchySeqOn_iff.mpr ?_
    intro ε hε
    obtain ⟨N,hN⟩ := ((geometric_vanish (2*M)).eventually_lt_const hε).exists
    refine ⟨N, fun m hm' n hn w hw => ?_⟩
    have hb' := hpair N (m-N) (n-N) hw
    rw [Nat.sub_add_cancel hm', Nat.sub_add_cancel hn, Pi.sub_apply] at hb'
    rw [dist_eq_norm]
    exact hb'.trans_lt ((mul_le_of_le_one_right (by positivity)
      (shape_le (norm_nonneg w))).trans_lt hN)
  let U (w : ℂ) := limUnder atTop (fun n => F n w)
  have ht (w : ℂ) (hw : w ∈ E) : Tendsto (fun n => F n w) atTop (𝓝 (U w)) := by
    obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete (hC.cauchySeq hw)
    unfold U
    rw [hu.limUnder_eq]
    exact hu
  have hhol : DifferentiableOn ℂ U E :=
    (hC.tendstoUniformlyOn_of_tendsto ht).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n w hw => ((hF n).1 hw).differentiableWithinAt) ho
  refine ⟨U, fun _ hw => hhol.differentiableAt (ho.mem_nhds hw), ?_, ?_⟩
  · intro w hw
    exact le_of_tendsto (ht w hw).norm (Eventually.of_forall fun n => (hF n).2 hw)
  · have htrace (n : ℕ) : Bounded S (M*(1/2)^n) (F n - v) := by
      induction n with
      | zero =>
        change Bounded S (M*(1/2)^0) (0 - v)
        intro w hw
        simpa using hb hw
      | succ n ih =>
        rw [hstep, show M*(1/2:ℝ)^(n+1) = (M*(1/2)^n)/2 by rw [pow_succ]; ring]
        exact hv _ (hF n).1 (hF n).2 _ (by positivity) ih
    intro w hw
    apply tendsto_nhds_unique (ht w (hs hw))
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (geometric_vanish M) (fun _ => norm_nonneg _) fun n =>
        (htrace n hw).trans (mul_le_of_le_one_right (by positivity) (shape_le (norm_nonneg w)))

end MathFin.BlackScholes.AmericanPut.Hyper.Wall
