/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Init
public import MathFin.Models.ModelFree.CalendarArbitrage
public import MathFin.Models.ModelFree.SVI.Market.MarketRealisation
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The slice-crossing quartic of two raw SVI slices

Two raw SVI slices whose total variances agree at some log-strike `k` cross there, and
Gatheral and Jacquier's reduction turns the crossing equation into a quartic polynomial
equation: with the paper's coefficients `α := a₂ − a₁ + b₁ρ₁m₁ − b₂ρ₂m₂` and
`β := b₂ρ₂ − b₁ρ₁`, slicing off `√((k − m₁)² + σ₁²)` and squaring twice shows that every
crossing `k` is a real root of the quartic `crossingQuartic p q`. A quartic has at most four
real roots, so two slices cross in at most four points whenever their quartic is not the zero
polynomial. When the quartic has no real root the slices do not intersect, so their variance
difference keeps one sign, and one dominance witness fixes which: if the second slice's total
variance is above the first's at one log-strike, it is above at every log-strike. For
butterfly-free slices — the slices the market realisation realises — the order lifts to the
smiled call prices and to the realised markets: there are markets with unit numéraire and
forward one realising the two slices whose call prices at maturity one are ordered at every
strike, so the realised surface carries no calendar spread inversion between the two maturities.

## Main definitions

* `crossingAlpha`, `crossingBeta`: the linear coefficients `α`, `β` of the crossing equation.
* `crossingQuad`: the quadratic left side of the first squaring,
  `b₁²((k − m₁)² + σ₁²) − b₂²((k − m₂)² + σ₂²) − (α + βk)²`.
* `crossingQuartic`: the slice-crossing quartic, the first squaring's left side squared minus
  its right side squared.

## Main results

* `eval_crossingQuartic_of_variance_eq`: every crossing point of two slices is a real root of
  their crossing quartic.
* `natDegree_crossingQuartic_le`: the quartic has degree at most four.
* `crossing_ncard_le_four`: two slices whose quartic is nonzero cross in at most four points.
* `variance_le_of_eval_crossingQuartic_ne`: no real root plus one dominance witness give the
  variance order at every log-strike.
* `bsSmile_le_of_eval_crossingQuartic_ne`: the same order for the SVI-smiled call prices.
* `exists_market_call_le_of_eval_crossingQuartic_ne`: butterfly-free slices under these
  conditions are realised by markets whose call prices are ordered at every strike.

The no-root condition is sufficient, not necessary: a real root of the quartic can be spurious,
introduced by the squarings (Gatheral and Jacquier's Remark 3.1).

## References

* [Gatheral and Jacquier, *Arbitrage-free SVI volatility surfaces*][GatheralJacquier2014],
  §3.3, Lemma 3.3, equations (3.6) and (3.7)

## Tags

SVI, slice crossing, calendar spread arbitrage, crossing quartic, volatility surface,
MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory MathFin.Contracts
open scoped NNReal

namespace MathFin
namespace SVI
open Polynomial

/-- The constant coefficient of Gatheral and Jacquier's crossing equation (slice `p` first,
slice `q` second): `α := a₂ − a₁ + b₁ρ₁m₁ − b₂ρ₂m₂`. -/
def crossingAlpha (p q : Params) : ℝ :=
  q.a - p.a + p.b * p.rho * p.m - q.b * q.rho * q.m

/-- The slope of Gatheral and Jacquier's crossing equation: `β := b₂ρ₂ − b₁ρ₁`. -/
def crossingBeta (p q : Params) : ℝ :=
  q.b * q.rho - p.b * p.rho

/-- The crossing equation's linear part in the expanded form the reduction consumes. -/
theorem crossingAlpha_add_crossingBeta_mul (p q : Params) (k : ℝ) :
    crossingAlpha p q + crossingBeta p q * k =
      (q.a - p.a) + q.b * (q.rho * (k - q.m)) - p.b * (p.rho * (k - p.m)) := by
  simp only [crossingAlpha, crossingBeta]
  ring

/-- The quadratic left side of the first squaring: leaving `√((k − m₁)² + σ₁²)` on one side,
squaring the crossing equation and rearranging gives
`2b₂(α + βk)√((k − m₂)² + σ₂²) = b₁²((k − m₁)² + σ₁²) − b₂²((k − m₂)² + σ₂²) − (α + βk)²`. -/
noncomputable def crossingQuad (p q : Params) : ℝ[X] :=
  C (p.b ^ 2) * ((X - C p.m) ^ 2 + C (p.sigma ^ 2))
    - C (q.b ^ 2) * ((X - C q.m) ^ 2 + C (q.sigma ^ 2))
    - (C (crossingAlpha p q) + C (crossingBeta p q) * X) ^ 2

/-- The slice-crossing quartic of two raw SVI slices (Gatheral–Jacquier 2014, §3.3, equation
(3.7)): the first squaring's two sides, squared once more. -/
noncomputable def crossingQuartic (p q : Params) : ℝ[X] :=
  crossingQuad p q ^ 2
    - C (4 * q.b ^ 2) * (C (crossingAlpha p q) + C (crossingBeta p q) * X) ^ 2
      * ((X - C q.m) ^ 2 + C (q.sigma ^ 2))

theorem eval_crossingQuad (p q : Params) (k : ℝ) :
    (crossingQuad p q).eval k =
      p.b ^ 2 * ((k - p.m) ^ 2 + p.sigma ^ 2)
        - q.b ^ 2 * ((k - q.m) ^ 2 + q.sigma ^ 2)
        - (crossingAlpha p q + crossingBeta p q * k) ^ 2 := by
  simp [crossingQuad, crossingAlpha, crossingBeta]

theorem eval_crossingQuartic (p q : Params) (k : ℝ) :
    (crossingQuartic p q).eval k =
      (crossingQuad p q).eval k ^ 2
        - 4 * q.b ^ 2 * (crossingAlpha p q + crossingBeta p q * k) ^ 2
          * ((k - q.m) ^ 2 + q.sigma ^ 2) := by
  simp [crossingQuartic, crossingQuad, crossingAlpha, crossingBeta]

/-- **Every crossing point is a real root of the crossing quartic.** The two squarings of
Gatheral–Jacquier 2014, §3.3, applied to the slice equality at `k`. -/
theorem eval_crossingQuartic_of_variance_eq (p q : Params) {k : ℝ}
    (h : variance p k = variance q k) :
    (crossingQuartic p q).eval k = 0 := by
  obtain ⟨s1, hs1def⟩ : ∃ t : ℝ, t = Real.sqrt ((k - p.m) ^ 2 + p.sigma ^ 2) := ⟨_, rfl⟩
  obtain ⟨s2, hs2def⟩ : ∃ t : ℝ, t = Real.sqrt ((k - q.m) ^ 2 + q.sigma ^ 2) := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ t : ℝ, t = crossingAlpha p q + crossingBeta p q * k := ⟨_, rfl⟩
  have hs1 : s1 ^ 2 = (k - p.m) ^ 2 + p.sigma ^ 2 := by
    rw [hs1def]; exact Real.sq_sqrt (by positivity)
  have hs2 : s2 ^ 2 = (k - q.m) ^ 2 + q.sigma ^ 2 := by
    rw [hs2def]; exact Real.sq_sqrt (by positivity)
  have hsplit1 : p.b * (p.rho * (k - p.m) + s1) = p.b * (p.rho * (k - p.m)) + p.b * s1 := by
    rw [hs1def]; exact mul_add _ _ _
  have hsplit2 : q.b * (q.rho * (k - q.m) + s2) = q.b * (q.rho * (k - q.m)) + q.b * s2 := by
    rw [hs2def]; exact mul_add _ _ _
  have hlin : p.b * s1 = A + q.b * s2 := by
    rw [hAdef, hs1def, hs2def, crossingAlpha_add_crossingBeta_mul]
    unfold variance at h
    linarith [h, hsplit1, hsplit2]
  have h1 : p.b ^ 2 * s1 ^ 2 = A ^ 2 + 2 * A * q.b * s2 + q.b ^ 2 * s2 ^ 2 := by
    have hsq0 : (p.b * s1) ^ 2 = (A + q.b * s2) ^ 2 := by rw [hlin]
    rw [mul_pow] at hsq0
    rw [show (A + q.b * s2) ^ 2 = A ^ 2 + 2 * A * q.b * s2 + q.b ^ 2 * s2 ^ 2 from by ring] at hsq0
    exact hsq0
  have hW2s : (p.b ^ 2 * s1 ^ 2 - q.b ^ 2 * s2 ^ 2 - A ^ 2) ^ 2
      = 4 * q.b ^ 2 * A ^ 2 * s2 ^ 2 := by
    rw [h1]
    ring
  have hW2 : (p.b ^ 2 * ((k - p.m) ^ 2 + p.sigma ^ 2)
        - q.b ^ 2 * ((k - q.m) ^ 2 + q.sigma ^ 2) - A ^ 2) ^ 2
      = 4 * q.b ^ 2 * A ^ 2 * ((k - q.m) ^ 2 + q.sigma ^ 2) := by
    rw [← hs1, ← hs2]
    exact hW2s
  rw [eval_crossingQuartic, eval_crossingQuad, ← hAdef, hW2]
  ring

/-- The raw SVI variance is continuous in the log-strike. -/
private theorem continuous_variance (p : Params) : Continuous (variance p) := by
  unfold variance
  refine Continuous.add continuous_const ?_
  refine Continuous.mul continuous_const ?_
  refine Continuous.add ?_ (Continuous.sqrt ?_)
  · exact Continuous.mul continuous_const (Continuous.sub continuous_id continuous_const)
  · exact Continuous.add (Continuous.pow (Continuous.sub continuous_id continuous_const) 2)
      continuous_const

/-- **No quartic root and one dominance witness order the slices everywhere.** If the crossing
quartic has no real root the slices never meet, so their continuous variance difference keeps
one sign; a dominance witness at one log-strike fixes the sign (Gatheral–Jacquier 2014,
Lemma 3.3: the slices do not intersect). -/
theorem variance_le_of_eval_crossingQuartic_ne (p q : Params)
    (h : ∀ k, (crossingQuartic p q).eval k ≠ 0) {k₀ : ℝ} (hw : variance p k₀ < variance q k₀)
    (k : ℝ) : variance p k ≤ variance q k := by
  by_contra hcon
  have hlt : variance q k < variance p k := lt_of_not_ge hcon
  have hne : ∀ x, variance q x - variance p x ≠ 0 := fun x hx ↦
    h x (eval_crossingQuartic_of_variance_eq p q
      (show variance p x = variance q x by linarith))
  have hmem : (0 : ℝ) ∈ Set.Icc (variance q k - variance p k)
      (variance q k₀ - variance p k₀) := ⟨by linarith, by linarith⟩
  rcases le_total k k₀ with hle | hle
  · obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle
      (((continuous_variance q).sub (continuous_variance p)).continuousOn) hmem
    exact hne x hx
  · obtain ⟨x, -, hx⟩ := intermediate_value_Icc' hle
      (((continuous_variance q).sub (continuous_variance p)).continuousOn) hmem
    exact hne x hx

/-- **No quartic root plus a dominance witness order the smiles.** For butterfly-free slices
the total variance is positive at every log-strike (`butterflyFreeFormula_iff`), and the
total-variance call is strictly increasing there, so the variance order lifts to the
SVI-smiled call prices at every positive strike. -/
theorem bsSmile_le_of_eval_crossingQuartic_ne (p q : Params)
    (hb : butterflyFreeFormula.eval p = true) (hbq : butterflyFreeFormula.eval q = true)
    (h : ∀ k, (crossingQuartic p q).eval k ≠ 0) {k₀ : ℝ} (hw : variance p k₀ < variance q k₀)
    {K : ℝ} (hK : 0 < K) :
    bsSmile p K ≤ bsSmile q K := by
  have hvp : ∀ k, 0 < variance p k := ((butterflyFreeFormula_iff p).1 hb).2.2.2.1
  have hvq : ∀ k, 0 < variance q k := ((butterflyFreeFormula_iff q).1 hbq).2.2.2.1
  rw [bsSmile, bsSmile]
  exact ((strictMonoOn_totalVarianceCall hK one_pos).le_iff_le (hvp _) (hvq _)).mpr
    (variance_le_of_eval_crossingQuartic_ne p q h hw _)

/-- **Gatheral–Jacquier's slice-crossing quartic in the market form.** Two butterfly-free raw
SVI slices whose crossing quartic has no real root, with the second slice's total variance
above the first's at one log-strike, are realised by markets with unit numéraire and forward
one whose call prices at maturity one are ordered at every strike: the realised surface has no
calendar spread inversion between the two slices (Gatheral–Jacquier 2014, Lemma 3.3, through
the market realisation). -/
theorem exists_market_call_le_of_eval_crossingQuartic_ne (p q : Params)
    (hb : butterflyFreeFormula.eval p = true) (hbq : butterflyFreeFormula.eval q = true)
    (h : ∀ k, (crossingQuartic p q).eval k ≠ 0) {k₀ : ℝ} (hw : variance p k₀ < variance q k₀) :
    ∃ (M M' : Market Unit ℝ) (Q Q' : Measure ℝ),
      (∀ t ω, M.numeraire t ω = 1) ∧ (∀ t ω, M'.numeraire t ω = 1) ∧
        (∀ ω, 0 ≤ M.asset () 1 ω) ∧ (∀ ω, 0 ≤ M'.asset () 1 ω) ∧
        M.IsPricingMeasure 1 Q ∧ M'.IsPricingMeasure 1 Q' ∧
        M.price Q (.pay 1 (.obs () 1)) = 1 ∧ M'.price Q' (.pay 1 (.obs () 1)) = 1 ∧
        ∀ K > 0, M.price Q (europeanCall K 1) ≤ M'.price Q' (europeanCall K 1) := by
  obtain ⟨M, Q, hN, hA, hQ, hP, hC⟩ := exists_market_of_butterflyFreeFormula hb
  obtain ⟨M', Q', hN', hA', hQ', hP', hC'⟩ := exists_market_of_butterflyFreeFormula hbq
  refine ⟨M, M', Q, Q', hN, hN', hA, hA', hQ, hQ', hP, hP', fun K hK ↦ ?_⟩
  rw [hC K hK, hC' K hK]
  exact bsSmile_le_of_eval_crossingQuartic_ne p q hb hbq h hw hK

theorem natDegree_crossingQuad_le (p q : Params) : (crossingQuad p q).natDegree ≤ 2 := by
  unfold crossingQuad crossingAlpha crossingBeta
  compute_degree

/-- The crossing quartic has degree at most four: it is built from quadratics by two
squarings and one multiplication. -/
theorem natDegree_crossingQuartic_le (p q : Params) : (crossingQuartic p q).natDegree ≤ 4 := by
  unfold crossingQuartic crossingQuad crossingAlpha crossingBeta
  compute_degree

/-- **Two slices cross in at most four points.** The crossing quartic has degree at most four
and every crossing is one of its real roots, so a nonzero quartic bounds the crossing set
(Gatheral–Jacquier 2014, §3.3, equation (3.7)). -/
theorem crossing_ncard_le_four (p q : Params) (hq : crossingQuartic p q ≠ 0) :
    Set.ncard {k | variance p k = variance q k} ≤ 4 := by
  have hsub : {k | variance p k = variance q k} ⊆ (crossingQuartic p q).rootSet ℝ := by
    intro k hk
    refine (Polynomial.mem_rootSet_of_ne hq).2 ?_
    have haeval : Polynomial.aeval k (crossingQuartic p q)
        = (crossingQuartic p q).eval k := by
      have hid : (algebraMap ℝ ℝ : ℝ →+* ℝ) = RingHom.id ℝ := rfl
      rw [Polynomial.aeval_def, hid, Polynomial.eval₂_id]
    rw [haeval]
    exact eval_crossingQuartic_of_variance_eq p q hk
  exact (Set.ncard_le_ncard hsub (Polynomial.rootSet_finite _ _)).trans
    (((crossingQuartic p q).ncard_rootSet_le ℝ).trans (natDegree_crossingQuartic_le p q))

end SVI
end MathFin
