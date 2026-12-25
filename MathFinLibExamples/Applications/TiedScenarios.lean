/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Which desk carries the capital when two scenarios tie

A bank sets its capital by expected shortfall at the level `1/2` over four equally likely scenarios,
so the capital is the mean of the two largest losses. Two desks, one unit each, lose in the four
scenarios, in millions,

| | 1 | 2 | 3 | 4 |
|---|---|---|---|---|
| desk `A` | 8 | 4 | 0 | 0 |
| desk `B` | 2 | 2 | 6 | 0 |
| bank | 10 | 6 | 6 | 0 |

The capital is `8`. The second and the third scenario tie for the second place, so the bank has more
than one worst-case scenario, and the charge of a desk, its expected loss under the scenario,
depends on the choice. The possible charges of desk `A` are the numbers from `4` to `6`, and desk
`B` gets the rest (`charges_eq`). The capital has no gradient in the sizes of the desks.

How likely is such a case? If the sizes come from a law with a density, for example because they are
reported with an error that has one, then with probability one the charges are determined and are
the gradient of the capital. This holds for any number of desks and any losses in the four scenarios
(`charges_determined`), by Alexandrov's theorem for coherent risk measures. Next to the tie the
charges are determined too, but they jump. If desk `A` is the larger one, it pays `6` per unit, and
if desk `B` is the larger one, desk `A` pays `4`, however small the difference is
(`charges_of_A_larger`, `charges_of_B_larger`).

A tie in the loss of the bank need not be a tie for the desks. Two other desks with the losses
`(8, 2, 2, 0)` and `(2, 4, 4, 0)` give the same loss of the bank at one unit each. Their losses in
the second and the third scenario are equal, so the bank has more than one worst-case scenario also
at all sizes near one unit, but every worst-case scenario charges them `5` and `3` (`twin_charges`).
This is why the theorem used here speaks of the sizes and not only of the loss: almost every loss in
the space of all losses has only one worst-case scenario, but every loss that these two desks reach
near one unit each has several.

The scenarios, losses and level are invented, for one horizon. The theorem says nothing about a
given vector of sizes, and a bank that keeps its desks at equal round sizes can be at a tie. Under
expected shortfall the charges are constant between the ties, so the derivative of the charges,
which the theorem gives as well, is not of interest here.
-/

@[expose] public section

namespace MathFinLib.Examples.TiedScenarios

open MeasureTheory ProbabilityTheory Set Matrix
open scoped RealInnerProductSpace

/-- Four equally likely scenarios. -/
noncomputable def law : Measure (Fin 4) := uniformOn univ

instance : IsProbabilityMeasure law := instIsProbabilityMeasure_uniformOn_univ

/-- The capital for the losses `L` in the four scenarios: expected shortfall at the level `1/2`. -/
noncomputable def capital (L : Fin 4 → ℝ) : ℝ := expectedShortfall L law (1 / 2)

private theorem half_mem : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num [mem_Ioo]

/-- The capital is a coherent risk measure. -/
theorem capital_isCoherent : IsCoherentRiskMeasure law capital :=
  expectedShortfall_isCoherentRiskMeasure half_mem

/-- The scenario weights that the capital admits: no scenario has more than the weight `1/2`. -/
theorem mem_representingSet_capital {q : Fin 4 → ℝ} : q ∈ representingSet capital ↔
    (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ ∀ i, q i ≤ 1 / 2 := by
  have hlaw (i : Fin 4) : law.real {i} = 1 / 4 := by
    simp [law, measureReal_def, uniformOn_univ]
  change q ∈ representingSet (fun L : Fin 4 → ℝ ↦ expectedShortfall L law (1 / 2)) ↔ _
  rw [representingSet_expectedShortfall law half_mem]
  norm_num [hlaw]

/-- Weights of at most one half give at most the mean of the first two of four numbers, if these are
at least `m` and the last two are at most `m`. If the last two are below `m`, only equal weights on
the first two give this value. -/
private theorem weights_le {a b c d x y z t : ℝ} (m : ℝ) (ha : a ≤ 1 / 2) (hb : b ≤ 1 / 2)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h1 : a + b + c + d = 1) (hx : m ≤ x) (hy : m ≤ y) (hz : z ≤ m)
    (ht : t ≤ m) : a * x + b * y + c * z + d * t ≤ (x + y) / 2 ∧
      (z < m → t < m → (x + y) / 2 ≤ a * x + b * y + c * z + d * t →
        a = 1 / 2 ∧ b = 1 / 2 ∧ c = 0 ∧ d = 0) := by
  have e1 := mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hx)
  have e2 := mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hy)
  have e3 := mul_nonneg hc (sub_nonneg.2 hz)
  have e4 := mul_nonneg hd (sub_nonneg.2 ht)
  have e : (x + y) / 2 - (a * x + b * y + c * z + d * t) =
      (1 / 2 - a) * (x - m) + (1 / 2 - b) * (y - m) + c * (m - z) + d * (m - t) := by
    linear_combination (-m) * h1
  refine ⟨by linarith, fun hz ht h ↦ ?_⟩
  have hc0 : c = 0 := (mul_eq_zero.1 (by linarith : c * (m - z) = 0)).resolve_right (by linarith)
  have hd0 : d = 0 := (mul_eq_zero.1 (by linarith : d * (m - t) = 0)).resolve_right (by linarith)
  exact ⟨by linarith, by linarith, hc0, hd0⟩

/-- The losses of one unit of desk `A` (first row) and of desk `B` in the four scenarios. -/
def desks : Matrix (Fin 2) (Fin 4) ℝ := !![8, 4, 0, 0; 2, 2, 6, 0]

/-- Two other desks with the same total loss at one unit each. -/
def twinDesks : Matrix (Fin 2) (Fin 4) ℝ := !![8, 2, 2, 0; 2, 4, 4, 0]

/-- The loss of the bank with one unit of each desk. -/
def bankLoss : Fin 4 → ℝ := ![10, 6, 6, 0]

/-- The loss of the bank with `a` units of desk `A` and `b` units of desk `B`. -/
theorem vecMul_desks (a b : ℝ) :
    ![a, b] ᵥ* desks = ![8 * a + 2 * b, 4 * a + 2 * b, 6 * b, 0] := by
  ext i
  fin_cases i <;> simp [desks, vecMul, dotProduct, Fin.sum_univ_two] <;> ring

/-- Both pairs of desks add up to the same loss of the bank. -/
theorem bankLoss_eq : ![1, 1] ᵥ* desks = bankLoss ∧ ![1, 1] ᵥ* twinDesks = bankLoss := by
  refine ⟨?_, ?_⟩
  · rw [vecMul_desks]
    norm_num [bankLoss]
  · ext i
    fin_cases i <;> norm_num [twinDesks, bankLoss, vecMul, dotProduct, Fin.sum_univ_two]

/-- Equal weights on the first scenario and on one of the next two are admitted. -/
private theorem pair_mem : ![1 / 2, 1 / 2, 0, 0] ∈ representingSet capital ∧
    ![1 / 2, 0, 1 / 2, 0] ∈ representingSet capital := by
  constructor <;> refine mem_representingSet_capital.2 ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩ <;>
    first | (fin_cases i <;> norm_num) | norm_num [Fin.sum_univ_four]

/-- The capital of the bank is `8`. -/
theorem capital_bankLoss : capital bankLoss = 8 := by
  refine (coherentRisk_isLUB capital_isCoherent bankLoss).unique
    (IsGreatest.isLUB ⟨⟨_, pair_mem.1, ?_⟩, ?_⟩)
  · norm_num [bankLoss, Fin.sum_univ_four]
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h0, h1, hle⟩ := mem_representingSet_capital.1 hq
    simp only [Fin.sum_univ_four] at h1
    simp only [Fin.sum_univ_four, bankLoss, cons_val]
    linarith [hle 0, h0 3]

/-- **The worst-case scenarios of the bank**: the weight `1/2` on the first scenario, and the other
half divided in any way between the second and the third. -/
theorem mem_worstScenarios_bankLoss {q : Fin 4 → ℝ} : q ∈ worstScenarios capital bankLoss ↔
    q 0 = 1 / 2 ∧ 0 ≤ q 1 ∧ 0 ≤ q 2 ∧ q 1 + q 2 = 1 / 2 ∧ q 3 = 0 := by
  change q ∈ representingSet capital ∧ ∑ i, q i * bankLoss i = capital bankLoss ↔ _
  rw [mem_representingSet_capital, capital_bankLoss]
  simp only [Fin.sum_univ_four, bankLoss, cons_val]
  constructor
  · rintro ⟨⟨h0, h, hle⟩, hL⟩
    have := hle 0
    have := h0 3
    exact ⟨by linarith, h0 1, h0 2, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h, h3⟩
    refine ⟨⟨fun i ↦ ?_, by linarith, fun i ↦ ?_⟩, by linarith⟩ <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- **At the tie the charges are not determined**: under the worst-case scenarios of the bank the
charge of desk `A` takes the values from `4` to `6`, and the two charges add up to the capital. -/
theorem charges_eq :
    (desks *ᵥ ·) '' worstScenarios capital bankLoss = {c | c 0 ∈ Icc 4 6 ∧ c 0 + c 1 = 8} := by
  ext c
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨h0, h1, h2, h, h3⟩ := mem_worstScenarios_bankLoss.1 hq
    simp only [mem_ofPred_eq, mem_Icc, desks, mulVec, dotProduct, Fin.sum_univ_four, of_apply,
      cons_val]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
  · rintro ⟨⟨h4, h6⟩, h8⟩
    refine ⟨![1 / 2, (c 0 - 4) / 4, (6 - c 0) / 4, 0], mem_worstScenarios_bankLoss.2 ?_, ?_⟩
    · simp only [cons_val]
      exact ⟨trivial, by linarith, by linarith, by linarith, trivial⟩
    · ext i
      fin_cases i <;> simp [desks, mulVec, dotProduct, Fin.sum_univ_four] <;> linarith

/-- The capital has no gradient in the sizes of the two desks at one unit each. -/
theorem not_hasGradientAt_sizes (c : EuclideanSpace ℝ (Fin 2)) :
    ¬ HasGradientAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ capital (v ᵥ* desks)) c !₂[1, 1] := by
  intro h
  have key (q : Fin 4 → ℝ) (hq : q ∈ worstScenarios capital bankLoss) :
      WithLp.toLp 2 (desks *ᵥ q) = c := by
    rw [← bankLoss_eq.1] at hq
    exact (capital_isCoherent.isSubgradientAt_mulVec (w := !₂[1, 1]) hq).eq_of_hasGradientAt h
  have hA {x : ℝ} (hx : x ∈ Icc 4 6) : c 0 = x := by
    obtain ⟨q, hq, hc⟩ := charges_eq.ge (show ![x, 8 - x] ∈ _ by simpa using hx)
    rw [← key q hq]
    exact congrFun hc 0
  linarith [hA (x := 4) (by norm_num), hA (x := 6) (by norm_num)]

/-- **With a density the charges are determined.** Let the sizes of any number of desks be random
with a law that has a density. With probability one, all worst-case scenarios of the bank give the
same charges, and these are the gradient of the capital in the sizes. -/
theorem charges_determined {κ : Type*} [Fintype κ] (X : Matrix κ (Fin 4) ℝ) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Ω → EuclideanSpace ℝ κ} (hW : AEMeasurable W P)
    (hac : P.map W ≪ volume) : ∀ᵐ ω ∂P, ∃ c : EuclideanSpace ℝ κ,
      HasGradientAt (fun v : EuclideanSpace ℝ κ ↦ capital (v ᵥ* X)) c (W ω) ∧
      ∀ q ∈ worstScenarios capital (W ω ᵥ* X), X *ᵥ q = c := by
  filter_upwards [ae_of_ae_map hW (hac.ae_le (capital_isCoherent.ae_exists_contribution_eq X))]
    with ω ⟨c, A, _, hexp, hq, _⟩
  exact ⟨c, hexp.hasGradientAt, hq⟩

/-- The expected loss under a worst-case scenario is at least the one under every admitted
scenario. -/
private theorem le_of_mem_worstScenarios {L q r : Fin 4 → ℝ} (hq : q ∈ worstScenarios capital L)
    (hr : r ∈ representingSet capital) : ∑ i, r i * L i ≤ ∑ i, q i * L i :=
  ((coherentRisk_isLUB capital_isCoherent L).1 ⟨r, hr, rfl⟩).trans_eq hq.2.symm

/-- **If desk `A` is larger than desk `B`, it pays `6` per unit** and desk `B` pays `2`, however
small the difference is. -/
theorem charges_of_A_larger {δ : ℝ} (hδ : 0 < δ) {q : Fin 4 → ℝ}
    (hq : q ∈ worstScenarios capital (![1 + δ, 1] ᵥ* desks)) : desks *ᵥ q = ![6, 2] := by
  obtain ⟨h0, h1, hle⟩ := mem_representingSet_capital.1 hq.1
  have h := le_of_mem_worstScenarios hq pair_mem.1
  rw [vecMul_desks] at h
  simp only [Fin.sum_univ_four, cons_val] at h h1
  obtain ⟨e0, e1, e2, e3⟩ := (weights_le (4 * (1 + δ) + 2 * 1) (hle 0) (hle 1) (h0 2) (h0 3) h1
    (x := 8 * (1 + δ) + 2 * 1) (y := 4 * (1 + δ) + 2 * 1) (z := 6 * 1) (t := 0) (by linarith)
    le_rfl (by linarith) (by linarith)).2 (by linarith) (by linarith) (by linarith)
  ext i
  fin_cases i <;> norm_num [desks, mulVec, dotProduct, Fin.sum_univ_four, e0, e1, e2, e3]

/-- **If desk `B` is larger than desk `A`, desk `A` pays `4` per unit** and desk `B` pays `4`,
however small the difference is. -/
theorem charges_of_B_larger {δ : ℝ} (hδ : 0 < δ) {q : Fin 4 → ℝ}
    (hq : q ∈ worstScenarios capital (![1, 1 + δ] ᵥ* desks)) : desks *ᵥ q = ![4, 4] := by
  obtain ⟨h0, h1, hle⟩ := mem_representingSet_capital.1 hq.1
  have h := le_of_mem_worstScenarios hq pair_mem.2
  rw [vecMul_desks] at h
  simp only [Fin.sum_univ_four, cons_val] at h h1
  have hm : 4 * 1 + 2 * (1 + δ) < min (8 * 1 + 2 * (1 + δ)) (6 * (1 + δ)) :=
    lt_min (by linarith) (by linarith)
  obtain ⟨e0, e2, e1, e3⟩ := (weights_le _ (hle 0) (hle 2) (h0 1) (h0 3) (by linarith)
    (min_le_left (8 * 1 + 2 * (1 + δ)) (6 * (1 + δ))) (min_le_right _ _) hm.le
    (t := 0) (by linarith)).2 hm (by linarith) (by linarith)
  ext i
  fin_cases i <;> norm_num [desks, mulVec, dotProduct, Fin.sum_univ_four, e0, e1, e2, e3]

/-- **A tie of the bank need not be a tie of the desks.** Let the sizes `a > 0` and `b ≥ 0` of the
other two desks satisfy `b < 3 a`. The bank has more than one worst-case scenario, because the
losses in the scenarios 2 and 3 are equal, but every one of them charges the desks `5` and `3`. -/
theorem twin_charges {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : b < 3 * a) :
    ¬ (worstScenarios capital (![a, b] ᵥ* twinDesks)).Subsingleton ∧
      ∀ q ∈ worstScenarios capital (![a, b] ᵥ* twinDesks), twinDesks *ᵥ q = ![5, 3] := by
  have hL : ![a, b] ᵥ* twinDesks = ![8 * a + 2 * b, 2 * a + 4 * b, 2 * a + 4 * b, 0] := by
    ext i
    fin_cases i <;> simp [twinDesks, vecMul, dotProduct, Fin.sum_univ_two] <;> ring
  rw [hL]
  constructor
  · intro h
    have hcap : capital ![8 * a + 2 * b, 2 * a + 4 * b, 2 * a + 4 * b, 0] = 5 * a + 3 * b := by
      refine (coherentRisk_isLUB capital_isCoherent _).unique
        (IsGreatest.isLUB ⟨⟨_, pair_mem.1, ?_⟩, ?_⟩)
      · simp only [Fin.sum_univ_four, cons_val]
        ring
      · rintro _ ⟨q, hq, rfl⟩
        obtain ⟨h0, h1, hle⟩ := mem_representingSet_capital.1 hq
        simp only [Fin.sum_univ_four, cons_val] at h1 ⊢
        exact (weights_le (2 * a + 4 * b) (hle 0) (hle 1) (h0 2) (h0 3) h1 (by linarith) le_rfl
          le_rfl (by linarith)).1.trans_eq (by ring)
    have h2 := congrFun (h ⟨pair_mem.1, ?_⟩ ⟨pair_mem.2, ?_⟩) 1
    · norm_num at h2
    all_goals
      rw [hcap]
      simp only [Fin.sum_univ_four, cons_val]
      ring
  · intro q hq
    obtain ⟨h0, h1, hle⟩ := mem_representingSet_capital.1 hq.1
    have h := le_of_mem_worstScenarios hq pair_mem.1
    simp only [Fin.sum_univ_four, cons_val] at h h1
    have e1 := mul_nonneg (sub_nonneg.2 (hle 0)) (by linarith : 0 ≤ 6 * a - 2 * b)
    have e2 := mul_nonneg (h0 3) (by linarith : 0 ≤ 2 * a + 4 * b)
    have e : (1 / 2 - q 0) * (6 * a - 2 * b) + q 3 * (2 * a + 4 * b) ≤ 0 := by
      linear_combination h + (2 * a + 4 * b) * h1
    have e3 : q 0 = 1 / 2 := by
      have := (mul_eq_zero.1 (e1.antisymm' (by linarith))).resolve_right (by linarith)
      linarith
    have e4 : q 3 = 0 := (mul_eq_zero.1 (e2.antisymm' (by linarith))).resolve_right (by linarith)
    ext i
    fin_cases i <;> simp [twinDesks, mulVec, dotProduct, Fin.sum_univ_four] <;> linarith

end MathFinLib.Examples.TiedScenarios
