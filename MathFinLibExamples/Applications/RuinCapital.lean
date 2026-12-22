/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Capital for a one per cent bound on ruin

The question: an insurer expects 50 claims a year, each exponentially distributed with mean 2
(say thousands of euros), and charges premium at 125 a year, a 25% loading on the expected claims
of 100. How much initial capital keeps the probability of ever being ruined at most 1%?

The figures are illustrative. Claims arrive after independent `Exp(50)` waiting times and their
sizes are independent of the waiting times. The example builds these variables on a product space,
checks the root `R = 0.1` of the Cramér–Lundberg equation, and applies the library's
`cramerLundberg_embedded_ruin_le`, which bounds ruin at claim dates. The library's
`exists_surplus_neg_iff_of_path` extends the bound to all times. A capital of 47 is enough:
the probability that the surplus is ever negative is at most 1%.

This is an upper bound from Lundberg's inequality, not the exact ruin probability, so 47 is
sufficient and not claimed to be the least such capital. There is no investment income, expense or
reinsurance, and the claim law is assumed rather than estimated.

## References

* [S. Asmussen and H. Albrecher, *Ruin Probabilities*][AsmussenAlbrecher2010], Ch. IV

## Tags

ruin probability, solvency capital, Lundberg inequality, premium loading, JEL G22, MSC 91G05
-/

@[expose] public section

namespace MathFinLib.Examples.RuinCapital

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

/-- One claim: its waiting time and its size before truncation at zero. -/
noncomputable def claimLaw : Measure (ℝ × ℝ) := (expMeasure 50).prod (expMeasure (1 / 2))

instance : IsProbabilityMeasure (expMeasure 50) := isProbabilityMeasure_expMeasure (by norm_num)

instance : IsProbabilityMeasure (expMeasure (1 / 2)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

instance : IsProbabilityMeasure claimLaw := by unfold claimLaw; infer_instance

/-- Independent claims, one for each index. -/
noncomputable def law : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi fun _ ↦ claimLaw

instance : IsProbabilityMeasure law := by unfold law; infer_instance

/-- The waiting time before claim `k`. -/
def wait (k : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ := max (ω k).1 0

/-- The size of claim `k`. -/
def size (k : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ := max (ω k).2 0

/-- The number of claims that have arrived by time `t`. -/
noncomputable def count (t : ℝ≥0) (ω : ℕ → ℝ × ℝ) : ℕ := sSup {n | arrivalTime wait n ω ≤ t}

theorem measurable_wait (k : ℕ) : Measurable (wait k) := by unfold wait; fun_prop

theorem measurable_size (k : ℕ) : Measurable (size k) := by unfold size; fun_prop

/-- Truncation at zero does not change an exponential law. -/
theorem hasLaw_max_zero {r : ℝ} (hr : 0 < r) :
    HasLaw (fun x : ℝ ↦ max x 0) (expMeasure r) (expMeasure r) := by
  have := isProbabilityMeasure_expMeasure hr
  have h : (fun x : ℝ ↦ max x 0) =ᵐ[expMeasure r] id := by
    have h0 : ∀ᵐ x ∂expMeasure r, 0 < x := by
      rw [ae_iff]
      simpa only [not_lt, Set.Iic_def, mul_zero, neg_zero, Real.exp_zero, sub_self,
        ENNReal.ofReal_zero] using expMeasure_Iic r hr le_rfl
    filter_upwards [h0] with x hx
    exact max_eq_left hx.le
  exact HasLaw.id.congr h

theorem hasLaw_wait (k : ℕ) : HasLaw (wait k) (expMeasure 50) law :=
  (hasLaw_max_zero (by norm_num)).comp <| (measurePreserving_fst.comp
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ claimLaw) k)).hasLaw

theorem hasLaw_size (k : ℕ) : HasLaw (size k) (expMeasure (1 / 2)) law :=
  (hasLaw_max_zero (by norm_num)).comp <| (measurePreserving_snd.comp
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ claimLaw) k)).hasLaw

/-- Claim by claim, any measurable function of the waiting time and size is i.i.d. -/
private theorem iid_of_claim {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    iIndepFun (fun k ω ↦ f (ω k)) law ∧
      ∀ k, IdentDistrib (fun ω ↦ f (ω k)) (fun ω ↦ f (ω 0)) law law := by
  refine ⟨iIndepFun_infinitePi (P := fun _ ↦ claimLaw) (X := fun _ ↦ f) fun _ ↦ hf,
    fun k ↦ ?_⟩
  have h (j : ℕ) : HasLaw (fun ω : ℕ → ℝ × ℝ ↦ f (ω j)) (claimLaw.map f) law :=
    (show HasLaw f (claimLaw.map f) claimLaw from ⟨hf.aemeasurable, rfl⟩).comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ claimLaw) j).hasLaw
  exact ⟨(h k).aemeasurable, (h 0).aemeasurable, (h k).map_eq.trans (h 0).map_eq.symm⟩

theorem indepFun_wait_size : IndepFun (wait 0) (size 0) law := by
  have h : IndepFun (fun p : ℝ × ℝ ↦ max p.1 0) (fun p ↦ max p.2 0) claimLaw :=
    indepFun_prod (X := fun x : ℝ ↦ max x 0) (Y := fun x : ℝ ↦ max x 0)
      (by fun_prop) (by fun_prop)
  have h0 := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ claimLaw) 0
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_wait 0).aemeasurable
    (measurable_size 0).aemeasurable]
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop), ← h0.map_eq,
    Measure.map_map (by fun_prop) h0.measurable, Measure.map_map (by fun_prop) h0.measurable,
    Measure.map_map (by fun_prop) h0.measurable] at h
  exact h

/-- Almost surely the claims keep arriving without accumulating in finite time, so `count` counts
them: at least `n` claims have arrived by `t` exactly when the `n`-th arrival is at most `t`. -/
theorem ae_count :
    ∀ᵐ ω ∂law, ∀ (t : ℝ≥0) n, n ≤ count t ω ↔ arrivalTime wait n ω ≤ t := by
  have hmean : ∫ ω, wait 0 ω ∂law = 1 / 50 := by
    rw [(hasLaw_wait 0).integral_eq]
    exact integral_id_expMeasure (by norm_num)
  have hint : Integrable (wait 0) law := Integrable.of_integral_ne_zero (by rw [hmean]; norm_num)
  have hiid := iid_of_claim (f := fun p ↦ max p.1 0) (by fun_prop)
  filter_upwards [strong_law_ae_real wait hint (fun _ _ h ↦ hiid.1.indepFun h) hiid.2] with ω hω
  rw [hmean] at hω
  have htop : Tendsto (fun n ↦ arrivalTime wait n ω) atTop atTop := by
    refine Tendsto.congr' ?_ (hω.pos_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn)
  have hmono : Monotone fun n ↦ arrivalTime wait n ω := fun a b h ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ ↦ le_max_right _ _
  intro t n
  have hbdd : BddAbove {n | arrivalTime wait n ω ≤ t} := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (htop.eventually_gt_atTop (t : ℝ))
    exact ⟨N, fun k hk ↦ le_of_not_ge fun h ↦ (hN k h).not_ge hk⟩
  have hne : {n | arrivalTime wait n ω ≤ t}.Nonempty := ⟨0, by simp [arrivalTime]⟩
  exact ⟨fun h ↦ (hmono h).trans (Nat.sSup_mem hne hbdd), fun h ↦ le_csSup hbdd h⟩

/-- `R = 0.1` solves the Cramér–Lundberg equation `50 (M(R) - 1) - 125 R = 0`. -/
theorem adjustment :
    IsLundbergAdjustmentCoefficient 50 125 (1 / 10) fun r ↦ mgf (size 0) law r := by
  change 50 * (mgf (size 0) law (1 / 10) - 1) - 125 * (1 / 10) = 0
  rw [(hasLaw_size 0).mgf_expMeasure (by norm_num) (by norm_num)]
  norm_num

/-- The ruin bound for any initial capital `u`: `exp (-u / 10)`. -/
theorem ruin_le (u : ℝ) :
    law {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u 125 count size t ω < 0}
      ≤ ENNReal.ofReal (Real.exp (-(1 / 10) * u)) := by
  have hgap := iid_of_claim (f := fun p ↦ 125 * max p.1 0 - max p.2 0) (by fun_prop)
  have hemb := cramerLundberg_embedded_ruin_le (P := law) (T := wait) (X := size) u
    (lam := 50) (c := 125) (R := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
    measurable_wait measurable_size hgap.1 hgap.2 indepFun_wait_size (hasLaw_wait 0) adjustment
  refine (measure_congr <| Filter.eventuallyEqSet_iff.2 ?_).trans_le hemb
  filter_upwards [ae_count] with ω hω
  exact exists_surplus_neg_iff_of_path (by norm_num) ω hω (fun _ ↦ le_max_right _ _)
    fun _ ↦ le_max_right _ _

/-- **A capital of 47 bounds the probability of ruin at any time by 1%.** -/
theorem ruin_le_one_percent :
    law {ω | ∃ t : ℝ≥0, cramerLundbergSurplus 47 125 count size t ω < 0}
      ≤ ENNReal.ofReal (1 / 100) := by
  refine (ruin_le 47).trans (ENNReal.ofReal_le_ofReal ?_)
  have h4 : (54 : ℝ) ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (le_of_lt Real.exp_one_gt_d9) 4)
  have h7 : (2 : ℝ) ≤ Real.exp (7 / 10) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h : (100 : ℝ) ≤ Real.exp (47 / 10) := by
    rw [show (47 / 10 : ℝ) = 4 + 7 / 10 by norm_num, Real.exp_add]
    nlinarith
  rw [show -(1 / 10) * (47 : ℝ) = -(47 / 10) by norm_num, Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h

end MathFinLib.Examples.RuinCapital
