/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.Credit.Cox

/-!
# The bootstrapped hazard curve: recovery is not identifiable

The credit triangle (`MathFinLib.Cox.cdsFairSpreadTV_const`: the flat-curve par spread is
`λ · (1 − R)` at any constant discount rate) pins down the product `λ · (1 − R)` and not its two
factors: two flat curves with `λ₁ · (1 − R₁) = λ₂ · (1 − R₂)` carry the same fair spread
at every tenor, and conversely. This is why recovery is fixed by convention rather than
calibrated (Bagaria ch. 16, remark after Calculation 16.6; Hull eq. 24.2, where the
average hazard `s(T)/(1 − R)` is the same product read from a quote).

The bootstrap side of the dictionary (Bagaria ch. 16, §16.4): with the hazard equal to
`λ i` on the open segment between the quoted maturities `t i` and `t (i+1)` of a grid
starting at `t 0 = 0` — piecewise constant *between* quoted maturities, so the shared
nodes carry no constraint — the cumulative hazard at quoted maturity `t n` is the running
sum `∑ λ i · (t (i+1) − t i)`. The survival curve factorises over the segments (restating
`survival_product_eq_exp_sum` at the curve), the segment hazard acts multiplicatively
(`S(t (i+1)) = S(t i) · e^(−λ_i δ_i)` — the forward hazard of the dictionary's last
row), and the forward default probability of a segment is the survival at its start
times the flat segment probability. A genuine two-rate curve shows the hypotheses apply.
The repricing bootstrap proper (determining each segment from a quoted spread through
the par-spread balance) is numerical: the balance is transcendental in the new segment's
hazard even at a zero rate, and is not covered here.

## Main results

* `cdsFairSpreadTV_flat_eq_iff`: two flat curves have the same fair spread iff
  `λ₁ · (1 − R₁) = λ₂ · (1 − R₂)` — recovery is not identifiable from the spread.
* `cdsFairSpreadTV_twoRecoveryPairs_eq`: the remark's own example applies — a
  two-percent hazard at forty-percent recovery reprices at the same fair spread as a
  three-percent hazard at sixty-percent recovery.
* `exists_cdsFlatPair_distinct`: the pairing is not vacuous: for any admissible flat
  pair (`0 < λ₁`, `R₁ < 1`) with `λ₁ ≠ λ₂` and `λ₁ · (1 − R₁) ≤ λ₂` there is a distinct
  admissible mate carrying the same spread.
* `cumHazard_piecewise_const`: the cumulative hazard at quoted maturity is the running
  sum over segments (the bootstrap recursion).
* `survivalFromIntensity_piecewise_const`: the survival curve factorises over the segments,
  through `survival_product_eq_exp_sum`.
* `survivalFromIntensity_segment_mul`: the segment recursion `S(t (i+1)) = S(t i) · S(λ i, δ i)`
  with `S(λ i, δ i)` the flat-hazard survival over the segment.
* `defaultProb_segment_eq`: the forward default probability of a segment.
* `survivalFromIntensity_twoSegments`: a worked two-rate curve, hazard `0.02` on `(0, 1)` and `0.05`
  on `(1, 3)`, with survival `e^{−0.02} · e^{−0.10}` at `3`.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 16, §16.3–16.4
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 24, eq. 24.2

## Tags

hazard curve, CDS bootstrap, forward hazard, credit triangle, recovery rate,
identifiability, piecewise-constant hazard, MSC 91G40, JEL G12
-/

@[expose] public section

namespace MathFinLib

open Real Set Finset intervalIntegral MeasureTheory

/-! ### The piecewise-constant curve: the bootstrap recursion -/

/-- The bootstrap step: the hazard equals the flat rate `lam i` on the open segment
between `t i` and `t (i+1)`, so the cumulative hazard at the segment's end is the
cumulative hazard at its start plus `lam i * (t (i+1) - t i)`. The proof discharges
everything the split needs: on each segment the hazard agrees with the flat rate off
the endpoints (which are null), hence is integrable there and integrates to the flat
rate times the duration; the prefix integrability chains the segments. -/
private theorem cumHazard_step {h : ℝ → ℝ} {t : ℕ → ℝ} {lam : ℕ → ℝ}
    (ht0 : t 0 = 0) (hh : ∀ i s, s ∈ Set.uIoo (t i) (t (i + 1)) → h s = lam i) (i : ℕ) :
    cumHazard h (t (i + 1)) = cumHazard h (t i) + lam i * (t (i+1) - t i) := by
  have hae : ∀ k : ℕ, h =ᵐ[volume.restrict (Set.uIoc (t k) (t (k + 1)))] (fun _ : ℝ ↦ lam k) := by
    intro k
    have hsub : {x : ℝ | x ∈ Set.uIoc (t k) (t (k + 1)) ∧ h x ≠ lam k}
        ⊆ {max (t k) (t (k + 1))} := by
      intro x hx
      obtain ⟨hmem, hne⟩ := hx
      have hIoc : min (t k) (t (k + 1)) < x ∧ x ≤ max (t k) (t (k + 1)) := Set.mem_Ioc.mp hmem
      by_contra hxc
      exact hne (hh k x ⟨hIoc.1, lt_of_le_of_ne hIoc.2 hxc⟩)
    change ∀ᵐ x ∂volume.restrict (Set.uIoc (t k) (t (k + 1))), h x = lam k
    rw [Filter.eventually_iff, mem_ae_iff,
      Measure.restrict_apply' (measurableSet_uIoc : MeasurableSet (Set.uIoc (t k) (t (k + 1))))]
    rw [show ({x : ℝ | h x = lam k})ᶜ ∩ Set.uIoc (t k) (t (k + 1))
          = {x : ℝ | x ∈ Set.uIoc (t k) (t (k + 1)) ∧ h x ≠ lam k} from by
          ext x
          simp [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, and_comm]]
    exact measure_mono_null hsub volume_singleton
  have hint : ∀ k : ℕ, IntervalIntegrable h volume 0 (t k) := by
    intro k
    induction k with
    | zero => rw [ht0]
    | succ k ih =>
      exact ih.trans (IntervalIntegrable.congr_ae intervalIntegrable_const (hae k).symm)
  simp only [cumHazard, cumulativeIntensity]
  rw [← integral_add_adjacent_intervals (hint i)
      (IntervalIntegrable.congr_ae intervalIntegrable_const (hae i).symm),
    integral_congr_ae (f := h) (g := fun _ : ℝ ↦ lam i)
      ((ae_restrict_iff'
          (measurableSet_uIoc : MeasurableSet (Set.uIoc (t i) (t (i + 1))))).mp (hae i)),
    intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- **The bootstrap recursion for the cumulative hazard.** On a quoted grid
`t 0 = 0, t 1, …, t n` with the hazard equal to `λ i` on the open segment between
`t i` and `t (i+1)` for every `i`, the cumulative hazard at quoted maturity `t n` is
the running sum `∑ i < n, λ i · (t (i+1) − t i)` over the segments. Bagaria ch. 16,
§16.4: the hazard is piecewise constant *between* quoted maturities, so the shared
nodes carry no constraint and the rates of distinct segments may differ. -/
theorem cumHazard_piecewise_const {h : ℝ → ℝ} {n : ℕ} (t : ℕ → ℝ) (ht0 : t 0 = 0)
    (lam : ℕ → ℝ) (hh : ∀ i s, s ∈ Set.uIoo (t i) (t (i + 1)) → h s = lam i) :
    cumHazard h (t n) = ∑ i ∈ Finset.range n, lam i * (t (i+1) - t i) := by
  have key : ∀ k : ℕ, cumHazard h (t k) = ∑ i ∈ Finset.range k, lam i * (t (i+1) - t i) := by
    intro k
    induction k with
    | zero =>
      rw [ht0]
      simp only [cumHazard, cumulativeIntensity, intervalIntegral.integral_same,
        Finset.range_zero, Finset.sum_empty]
    | succ k ih => rw [cumHazard_step ht0 hh k, ih, Finset.sum_range_succ]
  exact key n

/-- **The survival curve of a bootstrapped piecewise-constant hazard factorises over
the segments**, restating `survival_product_eq_exp_sum` at the curve:
`S(t n) = ∏ i < n, e^(−λ i · (t (i+1) − t i))`. -/
theorem survivalFromIntensity_piecewise_const {h : ℝ → ℝ} {n : ℕ} (t : ℕ → ℝ) (ht0 : t 0 = 0)
    (lam : ℕ → ℝ) (hh : ∀ i s, s ∈ Set.uIoo (t i) (t (i + 1)) → h s = lam i) :
    survivalFromIntensity h (t n)
      = ∏ i ∈ Finset.range n, rexp (-(lam i * (t (i+1) - t i))) := by
  have key := survival_product_eq_exp_sum n
    (fun i : Fin n ↦ lam (i : ℕ)) (fun i : Fin n ↦ t ((i : ℕ) + 1) - t (i : ℕ))
  rw [Fin.prod_univ_eq_prod_range
      (f := fun x : ℕ ↦ rexp (-(lam x * (t (x + 1) - t x)))),
    Fin.sum_univ_eq_sum_range
      (f := fun x : ℕ ↦ lam x * (t (x + 1) - t x))] at key
  rw [survivalFromIntensity]
  rw [show cumulativeIntensity h (t n) = ∑ i ∈ Finset.range n, lam i * (t (i+1) - t i) from
    cumHazard_piecewise_const t ht0 lam hh, ← key]

/-- **The segment recursion**: the survival at the next quoted maturity is the
survival at the current one times the flat-hazard survival over the segment, with
the segment hazard `λ i` — the forward hazard acts on the curve multiplicatively
(Bagaria ch. 16, §16.4, the dictionary's last row). -/
theorem survivalFromIntensity_segment_mul {h : ℝ → ℝ} {t : ℕ → ℝ} {lam : ℕ → ℝ}
    (ht0 : t 0 = 0) (hh : ∀ i s, s ∈ Set.uIoo (t i) (t (i + 1)) → h s = lam i) (i : ℕ) :
    survivalFromIntensity h (t (i+1))
      = survivalFromIntensity h (t i) * survivalFromIntensity (fun _ ↦ lam i) (t (i+1) - t i) := by
  have hflat : survivalFromIntensity (fun _ ↦ lam i) (t (i+1) - t i)
      = rexp (-(lam i * (t (i+1) - t i))) := by
    simp only [survivalFromIntensity_const_eq_survivalProbability, survivalProbability,
        constantRateFactor, sub_zero]
  have hsplit : cumulativeIntensity h (t (i+1))
      = cumulativeIntensity h (t i) + lam i * (t (i+1) - t i) :=
    cumHazard_step ht0 hh i
  rw [hflat]
  simp only [survivalFromIntensity, hsplit, neg_add, Real.exp_add]

/-- **The forward default probability of a segment**: the drop in survival across
the segment is the survival at its start times the flat segment default probability
`1 − e^(−λ i δ i)` — what a forward-starting protection prices off. The identity holds
for every sign of `λ i · δ i`; when that product is negative the named quantity is not
a probability of anything (the hypotheses leave the segment rate's sign free, as
`survivalFromIntensity` itself does). -/
theorem defaultProb_segment_eq {h : ℝ → ℝ} {t : ℕ → ℝ} {lam : ℕ → ℝ}
    (ht0 : t 0 = 0) (hh : ∀ i s, s ∈ Set.uIoo (t i) (t (i + 1)) → h s = lam i) (i : ℕ) :
    survivalFromIntensity h (t i) - survivalFromIntensity h (t (i+1))
      = survivalFromIntensity h (t i) * (1 - rexp (-(lam i * (t (i+1) - t i)))) := by
  have hflat : survivalFromIntensity (fun _ ↦ lam i) (t (i+1) - t i)
      = rexp (-(lam i * (t (i+1) - t i))) := by
    simp only [survivalFromIntensity_const_eq_survivalProbability, survivalProbability,
        constantRateFactor, sub_zero]
  rw [survivalFromIntensity_segment_mul ht0 hh i, hflat]
  ring

/-- **The segment hypotheses apply to a genuine two-rate curve.** The hazard equal
to `2%` on the open segment between `0` and `1` and to `5%` on the open segment
between `1` and `3` satisfies the hypotheses of `survivalFromIntensity_piecewise_const` on
the quoted grid `0, 1, 3` with distinct segment rates `λ 0 ≠ λ 1`, and the survival at
the last quoted maturity factorises as `e^(−0.02 · 1) · e^(−0.05 · 2)` — the
hypotheses of the piecewise-constant theorems are satisfiable, with rates a bootstrap
would have to distinguish. -/
theorem survivalFromIntensity_twoSegments :
    ∃ h : ℝ → ℝ, (∀ s : ℝ, s ∈ Set.uIoo 0 1 → h s = 0.02) ∧
      (∀ s : ℝ, s ∈ Set.uIoo 1 3 → h s = 0.05) ∧
      survivalFromIntensity h 3 = rexp (-(0.02 * 1)) * rexp (-(0.05 * 2)) := by
  have h01 : Set.uIoo (0 : ℝ) 1 = Set.Ioo 0 1 := Set.uIoo_of_lt (by norm_num)
  have h13 : Set.uIoo (1 : ℝ) 3 = Set.Ioo 1 3 := Set.uIoo_of_lt (by norm_num)
  refine ⟨fun s ↦ if s < 1 then 0.02 else 0.05, ?_, ?_, ?_⟩
  · intro s hs
    rw [h01, Set.mem_Ioo] at hs
    simp [hs.2]
  · intro s hs
    rw [h13, Set.mem_Ioo] at hs
    simp [le_of_lt hs.1]
  · obtain ⟨t, t0, t1, t2⟩ : ∃ t : ℕ → ℝ, t 0 = 0 ∧ t 1 = 1 ∧ ∀ k, t (k + 2) = 3 :=
      ⟨fun i ↦ if i = 0 then 0 else if i = 1 then 1 else 3, by simp, by simp, fun k ↦ by simp⟩
    obtain ⟨l, l0, l1⟩ : ∃ l : ℕ → ℝ, l 0 = 0.02 ∧ l 1 = 0.05 :=
      ⟨fun i ↦ if i = 0 then 0.02 else 0.05, by simp, by simp⟩
    have hh : ∀ i s, s ∈ Set.uIoo (t i) (t (i + 1)) →
        (fun s : ℝ ↦ if s < 1 then (0.02 : ℝ) else 0.05) s = l i := by
      intro i s hs
      rcases i with _ | _ | k
      · rw [t0, (t1 : t (0 + 1) = 1), h01, Set.mem_Ioo] at hs
        simp [l0, hs.2]
      · rw [t1, (t2 0 : t (1 + 1) = 3), h13, Set.mem_Ioo] at hs
        simp [l1, hs.1.le]
      · rw [(t2 k : t (k + 1 + 1) = 3), (t2 (k + 1) : t (k + 1 + 1 + 1) = 3),
          Set.uIoo_self] at hs
        exact absurd hs (by simp)
    have hstep : cumulativeIntensity (fun s : ℝ ↦ if s < 1 then (0.02 : ℝ) else 0.05) (t 2)
        = ∑ i ∈ Finset.range 2, l i * (t (i + 1) - t i) :=
      cumHazard_piecewise_const (n := 2) t t0 l hh
    rw [(t2 0 : t 2 = 3)] at hstep
    rw [survivalFromIntensity, hstep, ← Real.exp_add]
    norm_num [Finset.sum_range_succ, t0, t1, (t2 0 : t 2 = 3), l0, l1]

/-! ### Recovery is not identifiable -/

/-- **Recovery is not identifiable from the CDS spread** (Bagaria ch. 16, the remark
after Calculation 16.6): at `T > 0` two flat curves carry the same fair spread exactly
when the products `λ₁ · (1 − R₁)` and `λ₂ · (1 − R₂)` agree. A quoted spread pins down
the product `λ · (1 − R)` and neither factor — which is why recovery is fixed by
convention, not calibrated (Hull eq. 24.2 reads the product off a quote as the average
hazard `s(T)/(1 − R)`). A corollary of the credit triangle (`Cox.cdsFairSpreadTV_const`),
which gives both fair spreads as `λ · (1 − R)`. -/
theorem cdsFairSpreadTV_flat_eq_iff {r T lam₁ lam₂ R₁ R₂ : ℝ} (hT : 0 < T) :
    Cox.cdsFairSpreadTV r (fun _ ↦ lam₁) R₁ T = Cox.cdsFairSpreadTV r (fun _ ↦ lam₂) R₂ T
      ↔ lam₁ * (1 - R₁) = lam₂ * (1 - R₂) := by
  rw [Cox.cdsFairSpreadTV_const r lam₁ R₁ T hT, Cox.cdsFairSpreadTV_const r lam₂ R₂ T hT]
  rfl

/-- **Distinct admissible flat pairs carry the same spread.** For an admissible flat
pair `(λ₁, R₁)` — meaning `0 < λ₁` and `R₁ < 1` — with `λ₁ ≠ λ₂` and
`λ₁ · (1 − R₁) ≤ λ₂`, the mate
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

/-- **The remark's own example applies** (Bagaria ch. 16, the remark after
Calculation 16.6): a two-percent hazard at forty-percent recovery reprices at the same
fair spread as a three-percent hazard at sixty-percent recovery. The pairs are distinct
(`0.02 ≠ 0.03`, `0.4 ≠ 0.6`), both admissible, and the products agree:
`0.02 · (1 − 0.4) = 0.03 · (1 − 0.6)`. -/
theorem cdsFairSpreadTV_twoRecoveryPairs_eq {r T : ℝ} (hT : 0 < T) :
    Cox.cdsFairSpreadTV r (fun _ ↦ 0.02) 0.4 T = Cox.cdsFairSpreadTV r (fun _ ↦ 0.03) 0.6 T := by
  rw [cdsFairSpreadTV_flat_eq_iff hT]
  norm_num

end MathFinLib
