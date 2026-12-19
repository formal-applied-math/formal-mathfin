/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Order.SuccPred.IntervalSucc
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian bounds around the lattice peaks of a signed row

The modulus of the characteristic function of a two-point sum has periodic peaks. On
each lattice cell a translated Gaussian bounds the peak. Summing the cell integrals with
the inverse-square weight bounds the entire positive-frequency tail.

## Main definitions

* `cell` is the half-open frequency interval around a positive lattice multiple.

## Main results

* `integral_Ioi_div_sq_le_of_latticeGaussian` sums Gaussian cell bounds for the weighted tail.
* `norm_signedStepCharFun_pow_le_gaussian` bounds each lattice peak by a translated Gaussian.
* `integral_signedStepCharFun_pow_tail_le` sums the weighted lattice peaks beyond the central cell.

## References

* [P. Billingsley, *Probability and Measure*][Billingsley1995], §26, on characteristic functions.

## Tags

lattice distributions, characteristic functions, periodicity, Gaussian tails, MSC 60E10
-/

@[expose] public section

namespace LatticeGaussianTail

open MeasureTheory Set Function Finset

private noncomputable def edge (P : ℝ) (j : ℕ) : ℝ := P / 2 + j * P

/-- Frequency cell with center at the positive lattice multiple `(j + 1) * P`. -/
noncomputable def cell (P : ℝ) (j : ℕ) : Set ℝ :=
  Ioc (P / 2 + j * P) (P / 2 + (j + 1 : ℕ) * P)

private theorem cell_eq (P : ℝ) (j : ℕ) : cell P j = Ioc (edge P j) (edge P (j + 1)) := rfl

private theorem monotone_edge {P : ℝ} (hP : 0 < P) : Monotone (edge P) := by
  intro i j hij
  have hijR : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hijR hP.le)

private theorem iUnion_cell {P : ℝ} (hP : 0 < P) : (⋃ j : ℕ, cell P j) = Ioi (P / 2) := by
  have htop : ¬ BddAbove (Set.range (edge P)) := by
    rintro ⟨B, hB⟩
    obtain ⟨j, hj⟩ := exists_nat_gt ((B - P / 2) / P)
    have hle := hB (mem_range_self j)
    have hlt := (div_lt_iff₀ hP).mp hj
    dsimp [edge] at hle
    linarith
  have hunion := iUnion_Ioc_map_succ_eq_Ioi (f := edge P)
    (fun j ↦ monotone_edge hP (Nat.zero_le j)) htop
  have hs (j : ℕ) : Order.succ j = j + 1 := rfl
  simpa only [cell_eq, hs, Nat.bot_eq_zero, edge, Nat.cast_zero, zero_mul,
    add_zero] using hunion

private theorem pairwiseDisjoint_cell {P : ℝ} (hP : 0 < P) :
    Pairwise (Disjoint on cell P) := by
  intro j k hne
  rcases lt_or_gt_of_ne hne with hjk | hkj
  · exact Ioc_disjoint_Ioc_of_le (monotone_edge hP hjk)
  · exact (Ioc_disjoint_Ioc_of_le (monotone_edge hP hkj)).symm

/-- Integrating the positive-frequency cells of a repeated Gaussian envelope against
the inverse-square weight costs at most `8 / P²` times the full Gaussian integral. -/
theorem integral_Ioi_div_sq_le_of_latticeGaussian {P γ : ℝ} (hP : 0 < P) (hγ : 0 < γ)
    {f : ℝ → ℝ} (hf : IntegrableOn (fun t ↦ f t / t ^ 2) (Ioi (P / 2)))
    (hpos : ∀ t, 0 ≤ f t)
    (hGauss : ∀ j : ℕ, ∀ t ∈ cell P j,
      f t ≤ Real.exp (-γ * (t - ((j : ℝ) + 1) * P) ^ 2)) :
    (∫ t : ℝ in Ioi (P / 2), f t / t ^ 2) ≤
      8 / P ^ 2 * Real.sqrt (Real.pi / γ) := by
  let C := 4 / P ^ 2 * Real.sqrt (Real.pi / γ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcell (j : ℕ) : (∫ t : ℝ in cell P j, f t / t ^ 2) ≤
      C * (((j : ℝ) + 1) ^ 2)⁻¹ := by
    let a := ((j : ℝ) + 1) * P / 2
    let c := ((j : ℝ) + 1) * P
    let G := fun t : ℝ ↦ Real.exp (-γ * (t - c) ^ 2)
    have ha : 0 < a := by dsimp [a]; positivity
    have hG : Integrable G := (integrable_exp_neg_mul_sq hγ).comp_sub_right c
    have hsubset : cell P j ⊆ Ioi (P / 2) := by
      rw [← iUnion_cell hP]
      exact subset_iUnion _ j
    have hmono (t : ℝ) (ht : t ∈ cell P j) : f t / t ^ 2 ≤ a⁻¹ ^ 2 * G t := by
      have hLt : P / 2 + (j : ℝ) * P < t := ht.1
      have hjP : 0 ≤ (j : ℝ) * P := by positivity
      have hat : a ≤ t := by dsimp [a]; linarith
      have hsq : a ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ ha.le hat 2
      calc
        _ ≤ G t / t ^ 2 := div_le_div_of_nonneg_right (hGauss j t ht) (sq_nonneg t)
        _ ≤ G t / a ^ 2 :=
          div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) hsq
        _ = _ := by rw [div_eq_mul_inv, inv_pow, mul_comm]
    calc
      _ ≤ ∫ t : ℝ in cell P j, a⁻¹ ^ 2 * G t :=
        setIntegral_mono_on (hf.mono_set hsubset) (hG.const_mul _).integrableOn
          measurableSet_Ioc hmono
      _ ≤ ∫ t : ℝ, a⁻¹ ^ 2 * G t :=
        setIntegral_le_integral (hG.const_mul _) (ae_of_all _ fun _ ↦ by dsimp [G]; positivity)
      _ = _ := by
        rw [integral_const_mul]
        change a⁻¹ ^ 2 * (∫ t : ℝ, Real.exp (-γ * (t - c) ^ 2)) =
          C * (((j : ℝ) + 1) ^ 2)⁻¹
        rw [integral_sub_right_eq_self (fun t : ℝ ↦ Real.exp (-γ * t ^ 2)) c,
          integral_gaussian]
        dsimp only [a, C]
        have hj : (j : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hP.ne', hj]
        ring
  rw [← iUnion_cell hP] at hf ⊢
  rw [integral_iUnion (s := cell P) (fun _ ↦ measurableSet_Ioc) (pairwiseDisjoint_cell hP) hf]
  refine Real.tsum_le_of_sum_range_le (fun j ↦ integral_nonneg fun t ↦ ?_) (fun n ↦ ?_)
  · exact div_nonneg (hpos t) (sq_nonneg t)
  · have hsum := sum_Ioo_inv_sq_le (α := ℝ) 0 (n + 1)
    rw [show Finset.Ioo 0 (n + 1) = Finset.Ico 1 (n + 1) by
      ext j
      simp only [Finset.mem_Ioo, Finset.mem_Ico]
      omega, sum_Ico_eq_sum_range] at hsum
    have hrecip : ∑ j ∈ range n, (((j : ℝ) + 1) ^ 2)⁻¹ ≤ 2 := by
      simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add,
        add_comm (1 : ℝ), div_one] using hsum
    calc
      _ ≤ ∑ j ∈ range n, C * (((j : ℝ) + 1) ^ 2)⁻¹ :=
        sum_le_sum fun j _ ↦ hcell j
      _ = C * ∑ j ∈ range n, (((j : ℝ) + 1) ^ 2)⁻¹ := by rw [← mul_sum]
      _ ≤ C * 2 := mul_le_mul_of_nonneg_left hrecip hC
      _ = _ := by dsimp [C]; ring

end LatticeGaussianTail

namespace MathFinLib

open MeasureTheory Set

/-- A power of the signed two-point characteristic function has a Gaussian
envelope on the cell centered at any integer multiple of π. -/
theorem norm_signedStepCharFun_pow_le_gaussian (w angle : ℝ) (center : ℤ) (n : ℕ)
    (hw : |w| ≤ 1 / 2) (ha : |angle - (center : ℝ) * Real.pi| ≤ Real.pi / 2) :
    ‖(Real.cos angle : ℂ) + (w * Real.sin angle : ℝ) * Complex.I‖ ^ n ≤
      Real.exp ((n : ℝ) * (-(3 / 2) * ((angle - (center : ℝ) * Real.pi) / Real.pi) ^ 2)) := by
  let u := angle - (center : ℝ) * Real.pi
  let z : ℂ := (Real.cos angle : ℂ) + (w * Real.sin angle : ℝ) * Complex.I
  let d : ℝ := -(3 / 2) * (u / Real.pi) ^ 2
  have hu : |u| ≤ Real.pi / 2 := ha
  have hupi : |u| ≤ Real.pi := hu.trans (half_le_self Real.pi_pos.le)
  have hperiod : |Real.sin u| = |Real.sin angle| := by
    change |Real.sin (angle - (center : ℝ) * Real.pi)| = _
    rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow]
    simp
  have hsin : (2 / Real.pi) * |u| ≤ |Real.sin angle| := by
    rw [← hperiod, Real.abs_sin_eq_sin_abs_of_abs_le_pi hupi]
    exact Real.mul_le_sin (abs_nonneg _) hu
  have hsquare : ((2 / Real.pi) * |u|) ^ 2 ≤ (Real.sin angle) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hsin 2
  have hw2 : w ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg w) hw 2
  have hgap : 3 * (u / Real.pi) ^ 2 ≤ (1 - w ^ 2) * (Real.sin angle) ^ 2 := by
    calc
      _ = (3 / 4) * ((2 / Real.pi) * |u|) ^ 2 := by
        rw [mul_pow, sq_abs]
        ring
      _ ≤ (3 / 4) * (Real.sin angle) ^ 2 := mul_le_mul_of_nonneg_left hsquare (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hnorm : ‖z‖ ^ 2 = 1 - (1 - w ^ 2) * (Real.sin angle) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [z, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]
    nlinarith only [Real.sin_sq_add_cos_sq angle]
  have hbase : ‖z‖ ≤ Real.exp d := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).1
    calc
      ‖z‖ ^ 2 ≤ 2 * d + 1 := by rw [hnorm]; dsimp [d]; linarith only [hgap]
      _ ≤ Real.exp (2 * d) := Real.add_one_le_exp _
      _ = Real.exp d ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  change ‖z‖ ^ n ≤ Real.exp ((n : ℝ) * d)
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) hbase n

/-- The weighted tail of the signed two-point row is bounded by the full Gaussian
integral and an inverse-step prefactor under the scaling `n * a² = V`. -/
theorem integral_signedStepCharFun_pow_tail_le (w a V : ℝ) (n : ℕ)
    (ha : 0 < a) (hn : 0 < n) (hV : (n : ℝ) * a ^ 2 = V) (hw : |w| ≤ 1 / 2)
    (hint : IntegrableOn (fun t : ℝ ↦
      ‖(Real.cos (a * t) : ℂ) + (w * Real.sin (a * t) : ℝ) * Complex.I‖ ^ n / t ^ 2)
      (Ioi (Real.pi / a / 2))) :
    (∫ t in Ioi (Real.pi / a / 2),
      ‖(Real.cos (a * t) : ℂ) + (w * Real.sin (a * t) : ℝ) * Complex.I‖ ^ n / t ^ 2) ≤
      (8 * V / (Real.pi ^ 2 * n)) * Real.sqrt (Real.pi / ((3 / 2) * (V / Real.pi ^ 2))) := by
  let P := Real.pi / a
  let γ := (3 / 2) * (V / Real.pi ^ 2)
  let F := fun t : ℝ ↦
    ‖(Real.cos (a * t) : ℂ) + (w * Real.sin (a * t) : ℝ) * Complex.I‖ ^ n
  have hP : 0 < P := div_pos Real.pi_pos ha
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hVpos : 0 < V := hV ▸ mul_pos hnR (pow_pos ha 2)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hGauss (j : ℕ) (t : ℝ) (ht : t ∈ LatticeGaussianTail.cell P j) :
      F t ≤ Real.exp (-γ * (t - ((j : ℝ) + 1) * P) ^ 2) := by
    let k : ℤ := (j : ℤ) + 1
    have hk : (k : ℝ) = (j : ℝ) + 1 := by dsimp [k]; push_cast; rfl
    have hl : P / 2 + (j : ℝ) * P < t := ht.1
    have hu' : t ≤ P / 2 + ((j + 1 : ℕ) : ℝ) * P := ht.2
    have hu : t ≤ P / 2 + ((j : ℝ) + 1) * P := by exact_mod_cast hu'
    have hcell : |t - ((j : ℝ) + 1) * P| ≤ P / 2 := by
      rw [abs_le]
      constructor <;> linarith
    have hangle : a * t - (k : ℝ) * Real.pi = a * (t - ((j : ℝ) + 1) * P) := by
      rw [hk]
      dsimp only [P]
      field_simp [ha.ne']
    have hcell' : |a * t - (k : ℝ) * Real.pi| ≤ Real.pi / 2 := by
      rw [hangle, abs_mul, abs_of_pos ha]
      refine (mul_le_mul_of_nonneg_left hcell ha.le).trans_eq ?_
      dsimp only [P]
      field_simp [ha.ne']
    have he : (n : ℝ) * (-(3 / 2) * ((a * t - (k : ℝ) * Real.pi) / Real.pi) ^ 2) =
        -γ * (t - ((j : ℝ) + 1) * P) ^ 2 := by
      rw [hangle]
      dsimp only [γ]
      rw [← hV]
      ring
    simpa only [F, he] using norm_signedStepCharFun_pow_le_gaussian w (a * t) k n hw hcell'
  refine (LatticeGaussianTail.integral_Ioi_div_sq_le_of_latticeGaussian hP hγ hint
    (fun _ ↦ pow_nonneg (norm_nonneg _) _) hGauss).trans_eq ?_
  congr 1
  dsimp only [P]
  rw [← hV]
  field_simp [ha.ne', hnR.ne', Real.pi_ne_zero]

end MathFinLib
