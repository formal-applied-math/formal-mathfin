/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.Credit.Cox

/-!
# The bootstrapped hazard curve: recovery is not identifiable

The credit triangle (`MathFin.Cox.cdsFairSpreadTV_const`: the flat-curve par spread is
`λ · (1 − R)` for any rate curve) pins down the product `λ · (1 − R)` and not its two
factors: two flat curves with `λ₁ · (1 − R₁) = λ₂ · (1 − R₂)` carry the same fair spread
at every tenor, and conversely. This is why recovery is fixed by convention rather than
calibrated (Bagaria ch. 16, remark after Calculation 16.6; Hull eq. 24.2, where the
average hazard `s(T)/(1 − R)` is the same product read from a quote).

The bootstrap side of the dictionary (Bagaria ch. 16, §16.4): with the hazard piecewise
constant between quoted maturities of a grid starting at `t 0 = 0`, the cumulative hazard
at quoted maturity `t n` is the running sum `∑ λ i · (t (i+1) − t i)` — one quote fixes
one segment outward, as in the rates bootstrap. The survival curve factorises over the
segments (restating `survival_product_eq_exp_sum` at the curve), the segment hazard acts
multiplicatively (`S(t (i+1)) = S(t i) · e^(−λ_i δ_i)` — the forward hazard of the
dictionary's last row), and the forward default probability of a segment is the survival
at its start times the flat segment probability. The repricing bootstrap proper (solving
each segment from a quoted spread through the par-spread balance) is numerical: the
balance is transcendental in the new segment's hazard even at a zero rate, and is not
covered here.

## Main results

* `cdsFairSpreadTV_flat_eq_iff`: two flat curves have the same fair spread iff
  `λ₁ · (1 − R₁) = λ₂ · (1 − R₂)` — recovery is not identifiable from the spread.
* `exists_cdsFlatPair_distinct`: the pairing is not vacuous: for any admissible flat pair
  with `λ₁ ≠ λ₂` and `λ₁ · (1 − R₁) ≤ λ₂` there is a distinct admissible mate carrying
  the same spread.
* `cumHazard_piecewise_const`: the cumulative hazard at quoted maturity is the running
  sum over segments (the bootstrap recursion).
* `hazardSurvival_piecewise_const`: the survival curve factorises over the segments,
  through `survival_product_eq_exp_sum`.
* `hazardSurvival_segment_mul`: the segment recursion `S(t (i+1)) = S(t i) · S(λ i, δ i)`
  with `S(λ i, δ i)` the flat-hazard survival over the segment.
* `defaultProb_segment_eq`: the forward default probability of a segment.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 16, §16.3–16.4
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 24, eq. 24.2

## Tags

hazard curve, CDS bootstrap, forward hazard, credit triangle, recovery rate,
identifiability, piecewise-constant hazard, MSC 91G40, JEL G12
-/

@[expose] public section

namespace MathFin

open Real Set Finset intervalIntegral MeasureTheory

/-! ### The piecewise-constant curve: the bootstrap recursion -/

/-- The hazard integral over one quoted segment: `h` constant `λ i` on the segment
through `t i` and `t (i+1)` integrates to `λ i · (t (i+1) − t i)`, in either order of
the endpoints. -/
private theorem segment_hazard_integral {h : ℝ → ℝ} {t : ℕ → ℝ} {lam : ℕ → ℝ}
    (hh : ∀ i s, s ∈ Set.uIcc (t i) (t (i + 1)) → h s = lam i) (i : ℕ) :
    ∫ s in t i..t (i+1), h s = lam i * (t (i+1) - t i) := by
  rw [integral_congr (f := h) (g := fun _ : ℝ ↦ lam i)
      (show EqOn h (fun _ : ℝ ↦ lam i) (uIcc (t i) (t (i + 1))) from fun s hs ↦ hh i s hs),
    intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- The hazard is interval integrable on one quoted segment. -/
private theorem segmentIntegrable {h : ℝ → ℝ} {t : ℕ → ℝ} {lam : ℕ → ℝ}
    (hh : ∀ i s, s ∈ Set.uIcc (t i) (t (i + 1)) → h s = lam i) (i : ℕ) :
    IntervalIntegrable h volume (t i) (t (i + 1)) :=
  IntervalIntegrable.congr_uIoo intervalIntegrable_const
    (f := fun _ : ℝ ↦ lam i) (g := h) fun s hs ↦ (hh i s (Set.uIoo_subset_uIcc_self hs)).symm

/-- The hazard is interval integrable on every prefix of the quoted grid. -/
private theorem intervalIntegrable_prefix {h : ℝ → ℝ} {t : ℕ → ℝ} {lam : ℕ → ℝ}
    (ht0 : t 0 = 0) (hh : ∀ i s, s ∈ Set.uIcc (t i) (t (i + 1)) → h s = lam i) (k : ℕ) :
    IntervalIntegrable h volume 0 (t k) := by
  induction k with
  | zero => rw [ht0]
  | succ k ih => exact ih.trans (segmentIntegrable hh k)

/-- **The bootstrap recursion for the cumulative hazard.** On a quoted grid
`t 0 = 0, t 1, …, t n` with the hazard equal to `λ i` on the segment through `t i` and
`t (i+1)`, the cumulative hazard at quoted maturity `t n` is the running sum
`∑ i < n, λ i · (t (i+1) − t i)`: segment by segment outward, one quote fixes one
segment. Bagaria ch. 16, §16.4. -/
theorem cumHazard_piecewise_const {h : ℝ → ℝ} {n : ℕ} (t : ℕ → ℝ) (ht0 : t 0 = 0)
    (lam : ℕ → ℝ) (hh : ∀ i s, s ∈ Set.uIcc (t i) (t (i + 1)) → h s = lam i) :
    cumHazard h (t n) = ∑ i ∈ Finset.range n, lam i * (t (i+1) - t i) := by
  have key : ∀ k : ℕ, cumHazard h (t k) = ∑ i ∈ Finset.range k, lam i * (t (i+1) - t i) := by
    intro k
    induction k with
    | zero =>
      rw [ht0]
      simp only [cumHazard, cumulativeIntensity, intervalIntegral.integral_same,
        Finset.range_zero, Finset.sum_empty]
    | succ k ih =>
      have hsplit : cumHazard h (t (k+1)) = cumHazard h (t k) + lam k * (t (k+1) - t k) := by
        simp only [cumHazard, cumulativeIntensity]
        rw [← integral_add_adjacent_intervals (intervalIntegrable_prefix ht0 hh k)
          (segmentIntegrable hh k), segment_hazard_integral hh k]
      rw [hsplit, ih, Finset.sum_range_succ]
  exact key n

/-- **The survival curve of a bootstrapped piecewise-constant hazard factorises over
the segments**, restating `survival_product_eq_exp_sum` at the curve:
`S(t n) = ∏ i < n, e^(−λ i · (t (i+1) − t i))`. -/
theorem hazardSurvival_piecewise_const {h : ℝ → ℝ} {n : ℕ} (t : ℕ → ℝ) (ht0 : t 0 = 0)
    (lam : ℕ → ℝ) (hh : ∀ i s, s ∈ Set.uIcc (t i) (t (i + 1)) → h s = lam i) :
    hazardSurvival h (t n)
      = ∏ i ∈ Finset.range n, rexp (-(lam i * (t (i+1) - t i))) := by
  have key := survival_product_eq_exp_sum n
    (fun i : Fin n ↦ lam (i : ℕ)) (fun i : Fin n ↦ t ((i : ℕ) + 1) - t (i : ℕ))
  rw [Fin.prod_univ_eq_prod_range
      (f := fun x : ℕ ↦ rexp (-(lam x * (t (x + 1) - t x)))),
    Fin.sum_univ_eq_sum_range
      (f := fun x : ℕ ↦ lam x * (t (x + 1) - t x))] at key
  rw [hazardSurvival, survivalFromIntensity]
  rw [show cumulativeIntensity h (t n) = ∑ i ∈ Finset.range n, lam i * (t (i+1) - t i) from
    cumHazard_piecewise_const t ht0 lam hh, ← key]

/-- **The segment recursion**: the survival at the next quoted maturity is the
survival at the current one times the flat-hazard survival over the segment, with
the segment hazard `λ i` — the forward hazard acts on the curve multiplicatively
(Bagaria ch. 16, §16.4, the dictionary's last row). -/
theorem hazardSurvival_segment_mul {h : ℝ → ℝ} {t : ℕ → ℝ} {lam : ℕ → ℝ}
    (ht0 : t 0 = 0) (hh : ∀ i s, s ∈ Set.uIcc (t i) (t (i + 1)) → h s = lam i) (i : ℕ) :
    hazardSurvival h (t (i+1))
      = hazardSurvival h (t i) * hazardSurvival (fun _ ↦ lam i) (t (i+1) - t i) := by
  have hflat : hazardSurvival (fun _ ↦ lam i) (t (i+1) - t i)
      = rexp (-(lam i * (t (i+1) - t i))) := by
    simp only [hazardSurvival_eq_const_survival, survivalProbability, sub_zero]
  have hsplit : cumulativeIntensity h (t (i+1))
      = cumulativeIntensity h (t i) + lam i * (t (i+1) - t i) := by
    simp only [cumulativeIntensity]
    rw [← integral_add_adjacent_intervals (intervalIntegrable_prefix ht0 hh i)
      (segmentIntegrable hh i), segment_hazard_integral hh i]
  rw [hflat]
  simp only [hazardSurvival, survivalFromIntensity, hsplit, neg_add, Real.exp_add]

/-- **The forward default probability of a segment**: the drop in survival across
the segment is the survival at its start times the flat segment default probability
`1 − e^(−λ i δ i)` — what a forward-starting protection prices off. -/
theorem defaultProb_segment_eq {h : ℝ → ℝ} {t : ℕ → ℝ} {lam : ℕ → ℝ}
    (ht0 : t 0 = 0) (hh : ∀ i s, s ∈ Set.uIcc (t i) (t (i + 1)) → h s = lam i) (i : ℕ) :
    hazardSurvival h (t i) - hazardSurvival h (t (i+1))
      = hazardSurvival h (t i) * (1 - rexp (-(lam i * (t (i+1) - t i)))) := by
  have hflat : hazardSurvival (fun _ ↦ lam i) (t (i+1) - t i)
      = rexp (-(lam i * (t (i+1) - t i))) := by
    simp only [hazardSurvival_eq_const_survival, survivalProbability, sub_zero]
  rw [hazardSurvival_segment_mul ht0 hh i, hflat]
  ring

/-! ### Recovery is not identifiable -/

/-- **Recovery is not identifiable from the CDS spread** (Bagaria ch. 16, the remark
after Calculation 16.6): at `T > 0` two flat curves carry the same fair spread exactly
when the products `λ₁ · (1 − R₁)` and `λ₂ · (1 − R₂)` agree. A quoted spread pins down
the product `λ · (1 − R)` and neither factor — which is why recovery is fixed by
convention, not calibrated (Hull eq. 24.2 reads the product off a quote as the average
hazard `s(T)/(1 − R)`). -/
theorem cdsFairSpreadTV_flat_eq_iff {r T lam₁ lam₂ R₁ R₂ : ℝ} (hT : 0 < T) :
    Cox.cdsFairSpreadTV r (fun _ ↦ lam₁) R₁ T = Cox.cdsFairSpreadTV r (fun _ ↦ lam₂) R₂ T
      ↔ lam₁ * (1 - R₁) = lam₂ * (1 - R₂) := by
  rw [Cox.cdsFairSpreadTV_const r lam₁ R₁ T hT, Cox.cdsFairSpreadTV_const r lam₂ R₂ T hT]
  rfl

/-- **Distinct admissible flat pairs carry the same spread.** For a flat pair
`(λ₁, R₁)` with `0 < λ₁`, `R₁ < 1` and `λ₁ ≠ λ₂` and `λ₁ · (1 − R₁) ≤ λ₂`, the mate
`R₂ = 1 − λ₁ · (1 − R₁) / λ₂` is again an admissible recovery (`0 ≤ R₂ < 1`,
`R₂ ≠ R₁`), has `λ₂ · (1 − R₂) = λ₁ · (1 − R₁)`, and reprices at the same spread —
no observation of the spread separates the pairs (Bagaria ch. 16, the remark after
Calculation 16.6: a two-percent hazard at forty-percent recovery and a three-percent
hazard at sixty-percent recovery are the same quote). -/
theorem exists_cdsFlatPair_distinct {r T lam₁ lam₂ R₁ : ℝ} (hT : 0 < T) (hlam₁ : 0 < lam₁)
    (hR₁ : R₁ < 1) (hlam : lam₁ ≠ lam₂) (hprod : lam₁ * (1 - R₁) ≤ lam₂) :
    ∃ R₂, 0 ≤ R₂ ∧ R₂ < 1 ∧ R₂ ≠ R₁ ∧ lam₂ * (1 - R₂) = lam₁ * (1 - R₁)
      ∧ Cox.cdsFairSpreadTV r (fun _ ↦ lam₂) R₂ T = Cox.cdsFairSpreadTV r (fun _ ↦ lam₁) R₁ T := by
  have hprodpos : 0 < lam₁ * (1 - R₁) := by positivity
  have hlam₂pos : 0 < lam₂ := lt_of_lt_of_le hprodpos hprod
  have hquo_pos : 0 < lam₁ * (1 - R₁) / lam₂ := by positivity
  have hquo_le : lam₁ * (1 - R₁) / lam₂ ≤ 1 := (div_le_one hlam₂pos).mpr hprod
  refine ⟨1 - lam₁ * (1 - R₁) / lam₂, by linarith, by linarith, ?_, ?_, ?_⟩
  · intro hcon
    apply hlam
    have hquo : lam₁ * (1 - R₁) / lam₂ = 1 - R₁ := by linarith
    have h9 : (1 : ℝ) - R₁ ≠ 0 := by linarith
    have hmul : lam₁ * (1 - R₁) = lam₂ * (1 - R₁) := by
      rw [← div_mul_cancel₀ (lam₁ * (1 - R₁)) (ne_of_gt hlam₂pos), hquo]
      ring
    have key : (lam₁ - lam₂) * (1 - R₁) = 0 := by
      rw [sub_mul, hmul, sub_self]
    rcases mul_eq_zero.mp key with hsub | h0
    · exact sub_eq_zero.mp hsub
    · exact absurd h0 h9
  · field_simp
    ring
  · rw [cdsFairSpreadTV_flat_eq_iff hT]
    field_simp
    ring

end MathFin
