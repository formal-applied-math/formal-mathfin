/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Prices that look almost the same, but one model announces the next move

The price starts at `0` and ends at `1` or `-1` with equal chances. In the model `leak ε` the
price at the middle date is `ε` or `-ε` and already tells where it will end; in the model `fair`
it is `0` and tells nothing.

* The ordinary Wasserstein distance of the two models is at most `ε` (`transportCost_leak_fair`).
* The call `(s₂)⁺`, hedged from capital `0` with holdings at most `1`, has mean shortfall at most
  `ε / 2` in `leak ε` (`hedgingError_leak_le`) and at least `1 / 2` in `fair`
  (`le_hedgingError_fair`).
* So their adapted Wasserstein distance is at least `(1 - ε) / 6`, and does not vanish with `ε`
  (`le_adaptedDist_leak_fair`). The bound is not sharp.

The idea is that of J. Backhoff-Veraguas, D. Bartl, M. Beiglböck and M. Eder, *Adapted
Wasserstein distances and stability in mathematical finance*, Finance and Stochastics 24 (2020),
Figure 1 and Remark 5.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathFinLib
open scoped ENNReal NNReal

namespace MathFinLib.Examples.InformationLeak

/-- The path `0`, `a`, `b`. -/
def path (a b : ℝ) : Fin 3 → ℝ := ![0, a, b]

/-- The law of the path that is `0, a, 1` or `0, -a, -1` with equal chances. -/
noncomputable def law (a : ℝ) : Measure (Fin 3 → ℝ) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (path a 1) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (path (-a) (-1))

instance (a : ℝ) : IsProbabilityMeasure (law a) :=
  ⟨by simp [law, ENNReal.inv_two_add_inv_two]⟩

/-- The model whose middle price `±ε` announces the last one. -/
noncomputable def leak (ε : ℝ) : ProbabilityMeasure (Fin 3 → ℝ) := ⟨law ε, inferInstance⟩

/-- The model whose middle price is `0`. -/
noncomputable def fair : ProbabilityMeasure (Fin 3 → ℝ) := ⟨law 0, inferInstance⟩

/-- The call on the last price, struck at `0`. -/
noncomputable def claim (s : Fin 3 → ℝ) : ℝ := max (s 2) 0

/-- Every real function is integrable in these models. -/
theorem integrable_law {F : Type*} [NormedAddCommGroup F] (a : ℝ) (f : (Fin 3 → ℝ) → F) :
    Integrable f (law a) :=
  ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

/-- A mean in these models is the average over the two paths. -/
theorem integral_law (a : ℝ) (f : (Fin 3 → ℝ) → ℝ) :
    ∫ s, f s ∂law a = (f (path a 1) + f (path (-a) (-1))) / 2 := by
  have h (x : Fin 3 → ℝ) : Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [law, integral_add_measure (h _) (h _)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul]
  ring

/-- **The prices look almost the same**: the Wasserstein distance is at most `ε`. -/
theorem transportCost_leak_fair {ε : ℝ} (hε : 0 ≤ ε) :
    transportCost (fun x y ↦ ∑ i, edist (x i) (y i)) (leak ε : Measure (Fin 3 → ℝ))
      (fair : Measure (Fin 3 → ℝ)) ≤ ENNReal.ofReal ε := by
  set π : Measure ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (path ε 1, path 0 1) +
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (path (-ε) (-1), path 0 (-1))
  have h₁ : π.fst = law ε := by
    rw [Measure.fst, Measure.map_add _ _ measurable_fst,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst,
      Measure.map_dirac' measurable_fst, law]
  have h₂ : π.snd = law 0 := by
    rw [Measure.snd, Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_dirac' measurable_snd,
      Measure.map_dirac' measurable_snd, law]
    rw [neg_zero]
  refine (transportCost_le h₁ h₂).trans_eq ?_
  simp [π, path, lintegral_add_measure, Fin.sum_univ_three, edist_dist, abs_of_nonneg hε,
    ← add_mul, ENNReal.inv_two_add_inv_two]

/-- Hold one unit from the middle date if the price is then positive. -/
noncomputable def follow : BoundedStrategy 2 ℝ 1 where
  holding j u :=
    if h : j = 1 then
      if 0 < u ⟨1, by simp [h]⟩ then ContinuousLinearMap.id ℝ ℝ else 0
    else 0
  measurable j := by
    by_cases h : j = 1
    · simp only [dite_eq_left h]
      exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply _))
        measurable_const measurable_const
    · simp only [dite_eq_right h, measurable_const]
  norm_le j u := by
    split_ifs <;> simp

/-- **Following the announcement** almost replicates the call. -/
theorem hedgingError_leak_le {ε : ℝ} (hε : 0 < ε) : hedgingError (leak ε) claim 0 1 ≤ ε / 2 := by
  have hbdd : BddBelow (range fun H : BoundedStrategy 2 ℝ 1 ↦
      ∫ s, max (claim s - 0 - H.gain s) 0 ∂law ε) :=
    ⟨0, forall_mem_range.2 fun H ↦ integral_nonneg fun s ↦ le_max_right _ _⟩
  refine (ciInf_le hbdd follow).trans_eq ?_
  rw [integral_law]
  simp [claim, path, follow, BoundedStrategy.gain, MartingaleTransport.gain, Fin.sum_univ_two,
    hε, hε.le, hε.le.not_gt]

/-- **Without the announcement** every strategy falls short by `1 / 2` on average. -/
theorem le_hedgingError_fair : 1 / 2 ≤ hedgingError fair claim 0 1 := by
  have : Nonempty (BoundedStrategy 2 ℝ 1) := ⟨follow⟩
  refine le_ciInf fun H ↦ ?_
  change _ ≤ ∫ s, max (claim s - 0 - H.gain s) 0 ∂law 0
  have hpast (j : Fin 2) :
      (fun i : Iic j.castSucc ↦ path (-0) (-1) i) = fun i : Iic j.castSucc ↦ path 0 1 i := by
    funext ⟨i, hi⟩
    have : i ≠ 2 := ((mem_Iic.1 hi).trans_lt j.castSucc_lt_last).ne
    fin_cases i <;> simp_all [path]
  have hgain : H.gain (path (-0) (-1)) = -H.gain (path 0 1) := by
    simp only [BoundedStrategy.gain, MartingaleTransport.gain, hpast, ← Finset.sum_neg_distrib,
      ← map_neg]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
    fin_cases j <;> simp [path]
  have hup : claim (path 0 1) = 1 := by simp [claim, path]
  have hdown : claim (path (-0) (-1)) = 0 := by simp [claim, path]
  rw [integral_law, hgain, hup, hdown]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (add_le_add (le_max_left _ _) (le_max_left _ _)) zero_le_two)
  linarith

/-- **The adapted distance does not vanish**, however small the announcement. -/
theorem le_adaptedDist_leak_fair {ε : ℝ} (hε : 0 < ε) :
    (1 - ε) / 6 ≤ (adaptedDist (leak ε) fair).toReal := by
  have hC (x y : Fin 3 → ℝ) : |claim x - claim y| ≤ (1 : ℝ≥0) * ∑ i, ‖x i - y i‖ := by
    rw [NNReal.coe_one, one_mul]
    exact (abs_max_sub_max_le_abs _ _ _).trans
      (Finset.single_le_sum (f := fun i ↦ ‖x i - y i‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ 2))
  have h := abs_hedgingError_sub_le (P := leak ε) (Q := fair) (integrable_law _ _)
    (integrable_law _ _) hC 0 1
  rw [NNReal.coe_one] at h
  linarith [(neg_le_abs _).trans h, hedgingError_leak_le hε, le_hedgingError_fair]

end MathFinLib.Examples.InformationLeak
