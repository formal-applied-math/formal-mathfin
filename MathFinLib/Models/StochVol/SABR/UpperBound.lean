/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.StochVol.SABR.Generator

/-!
# Upper bound for the right tail of absorbed SABR with nonpositive correlation

For `ρ ≤ 0` the drift rate of `N ^ (l / 2)`, with `N` the squared radius, is at most an explicit
number `ν² K(l)`, uniformly in the state (`fibreRate_le`). So `exp (-ν² K(l) t) N_t ^ (l / 2)` is a
nonnegative supersolution up to absorption, and its mean at `T` over the paths that are not absorbed
is at most `N_0 ^ (l / 2)`. Since `N ≥ X²` for the Lamperti coordinate `X`, Markov's inequality
bounds the tail. The choice `l = (1 - β) k / (ν² (1 - ρ²) T)` gives both leading terms.

## Main definitions

* `rateBound`: the number `K(l)`, a bound of the drift rate over `ν²`.

## Main results

* `IsAbsorbedSABR.tail_le_exp`: the bound for every order `l ≥ 2 b / (1 - ρ²)`, with explicit
  constants.
* `IsAbsorbedSABR.tail_upper_bound`:
  `P(F_T ≥ f₀ eᵏ) ≤ exp (-(c₋ k² + c_{3/2} k ^ (3 / 2)) + C k)` for large `k`.

## References

* [Z. Cao and S. Huang, *The Right Wing of the SABR Smile with an Absorbing
  Boundary*][CaoHuang2026], Conjecture 8.1

## Tags

SABR model, tail asymptotics, supersolution, Markov inequality, MSC 60J60, MSC 91G20
-/

@[expose] public section

noncomputable section
namespace MathFinLib.SABR

open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.FilteredIto.CommonIto MathFinLib.FilteredIto.CommonNoise
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {Z Z' F : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {β ν ρ α f₀ l : ℝ}
  {h : IsBrownianFamily ![Z, Z'] ℱ μ} {hZc : ∀ ω, Continuous fun t ↦ Z t ω}
  {hβ : 0 ≤ β} {hρ : |ρ| ≤ 1}

/-- The bound of `fibreRate_le` for the drift rate of the moment of order `l`, over `ν²`. -/
def rateBound (p b l : ℝ) : ℝ :=
  (1 - p ^ 2) * l ^ 2 / 2 - 2 * p * √(1 - p ^ 2) * √b * (l * √l)
    + (4 * p ^ 2 - 1) * b * l + 4 * p * b * √b * √l / √(1 - p ^ 2)

/-- **The tail bound of order `l`**, for `-1 < ρ ≤ 0` and every `l` with `2 b ≤ (1 - ρ²) l`. -/
theorem IsAbsorbedSABR.tail_le_exp (hF : IsAbsorbedSABR h hZc hβ hρ ν α f₀ T F)
    (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω) (hβ0 : 0 < β) (hβ1 : β < 1) (hρ1 : -1 < ρ)
    (hρ0 : ρ ≤ 0) (hν : 0 < ν) (hα : 0 < α) (hf₀ : 0 < f₀)
    (hl : 2 * singularDrift β ≤ (1 - ρ ^ 2) * l) (k : ℝ) :
    μ.real {ω | f₀ * Real.exp k ≤ F T ω}
      ≤ Real.exp (l * Real.log (√(radiusSq β ρ ν α ![f₀, 0, 0]) / lamperti β ![f₀, 0, 0])
        - l * ((1 - β) * k) + ν ^ 2 * T * rateBound (-ρ) (singularDrift β) l) := by
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have hb := singularDrift_pos hβ0 hβ1
  have hl0 : 0 < l := by
    by_contra hle
    nlinarith [mul_nonneg (show 0 ≤ 1 - ρ ^ 2 by linarith) (neg_nonneg.2 (not_lt.1 hle))]
  set c := ν ^ 2 * rateBound (-ρ) (singularDrift β) l with hc
  set y : Fin 3 → ℝ := ![f₀, 0, 0] with hy
  have hy0 : 0 < y 0 := hf₀
  set g : (Fin 3 → ℝ) → ℝ := fun x ↦ Real.exp (-c * x 2) * radiusSq β ρ ν α x ^ (l / 2) with hg
  have hgI {x : Fin 3 → ℝ} (hx : 0 < x 0) := (hasIto_time (β := β) (ρ := ρ) (ν := ν) (α := α)
    (x := x) (ψ := fun t ↦ Real.exp (-c * t)) (ψ' := fun t ↦ Real.exp (-c * t) * -c)
    (ψ'' := Real.exp (-c * x 2) * -c * -c) (by fun_prop)
    (Eventually.of_forall fun t ↦ by simpa using ((hasDerivAt_id t).const_mul (-c)).exp)
    (by simpa using (((hasDerivAt_id (x 2)).const_mul (-c)).exp).mul_const (-c))).mul
    (hasIto_radius hβ1 hρ2 hν hα hx l)
  have hN (x : Fin 3 → ℝ) := radiusSq_pos (β := β) hρ2 hν hα x
  have hU : IsOpen {x : Fin 3 → ℝ | 0 < x 0} := isOpen_lt continuous_const (continuous_apply 0)
  have key := (hF.isSolutionIn hZc').lintegral_le
    (IsBrownianFamily.continuous_pair hZc hZc') hU hy0 (g := g) (fun x hx ↦ (hgI hx).contDiffAt)
    (fun x _ ↦ mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hN x).le _)) fun x hx ↦ by
      rw [(hgI hx).drift]
      have h1 := fibreRate_le (neg_nonneg.2 hρ0) (by linarith) hb (ratio_pos hβ1 hν hα hx)
        (l := l) (by rwa [neg_sq])
      have h2 : ν ^ 2 * fibreRate (-ρ) (singularDrift β) l (ratio β ν α x) ≤ c :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg ν)
      have h3 : 0 ≤ Real.exp (-c * x 2) * radiusSq β ρ ν α x ^ (l / 2) :=
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hN x).le _)
      simp only [zero_mul, Finset.sum_const_zero, add_zero]
      nlinarith [mul_nonneg h3 (sub_nonneg.2 h2)]
  -- on the event the forward is not absorbed, and the radius is large
  set X₀ := lamperti β y with hX₀
  have hX₀p : 0 < X₀ := lamperti_pos hβ1 hy0
  set m := Real.exp (-c * T) * (X₀ * Real.exp ((1 - β) * k)) ^ l with hm
  have hmp : 0 < m := by positivity
  have hsub : {ω | f₀ * Real.exp k ≤ F T ω}
      ⊆ {ω | ∀ s ≤ T, sabrState F Z s ω ∈ {x : Fin 3 → ℝ | 0 < x 0}} := fun ω hω s hs ↦ by
    refine lt_of_le_of_ne (hF.nonneg s ω) fun h0 ↦ ?_
    have h1 : f₀ * Real.exp k ≤ F T ω := hω
    rw [hF.absorbed ω s T hs h0.symm] at h1
    exact absurd h1 (by positivity : 0 < f₀ * Real.exp k).not_ge
  have hbig {ω : Ω} (hω : f₀ * Real.exp k ≤ F T ω) : m ≤ g (sabrState F Z T ω) := by
    have hF0 : 0 < F T ω := (by positivity : 0 < f₀ * Real.exp k).trans_le hω
    have h1 : X₀ * Real.exp ((1 - β) * k) ≤ lamperti β (sabrState F Z T ω) :=
      (stateOfFwd_mul_exp hf₀.le k).symm.trans_le (stateOfFwd_le hβ1 (by positivity) hω)
    have hXp := lamperti_pos (β := β) hβ1 (x := sabrState F Z T ω) hF0
    have h4 := lamperti_sq_le_radiusSq hρ0 hν hα hβ1 (x := sabrState F Z T ω) hF0.le
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    calc (X₀ * Real.exp ((1 - β) * k)) ^ l ≤ lamperti β (sabrState F Z T ω) ^ l :=
          Real.rpow_le_rpow (by positivity) h1 hl0.le
      _ = (lamperti β (sabrState F Z T ω) ^ 2) ^ (l / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXp.le]
          congr 1
          push_cast
          ring
      _ ≤ _ := Real.rpow_le_rpow (sq_nonneg _) h4 (by linarith)
  have hgy : g y = √(radiusSq β ρ ν α y) ^ l := by
    simp only [hg]
    rw [show y 2 = 0 from rfl, mul_zero, Real.exp_zero, one_mul, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (hN y).le]
    congr 1
    ring
  have hmeas : MeasurableSet {ω | f₀ * Real.exp k ≤ F T ω} :=
    measurableSet_le measurable_const ((hF.adapted T).mono (ℱ.le T)).measurable
  have hP : ENNReal.ofReal m * μ {ω | f₀ * Real.exp k ≤ F T ω} ≤ ENNReal.ofReal (g y) := by
    refine le_trans ?_ key
    refine le_trans ?_ (lintegral_mono_set hsub)
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hmeas fun ω hω ↦ ENNReal.ofReal_le_ofReal (hbig hω)
  have hP' : m * μ.real {ω | f₀ * Real.exp k ≤ F T ω} ≤ g y := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hmp.le,
      ENNReal.toReal_ofReal (hgy ▸ by positivity)] at h1
  rw [← le_div_iff₀' hmp] at hP'
  refine hP'.trans_eq ?_
  have hsN : 0 < √(radiusSq β ρ ν α y) := Real.sqrt_pos.2 (hN y)
  rw [hgy, hm, Real.log_div hsN.ne' hX₀p.ne', Real.rpow_def_of_pos hsN,
    Real.rpow_def_of_pos (by positivity), Real.log_mul hX₀p.ne' (Real.exp_pos _).ne', Real.log_exp,
    ← Real.exp_add, ← Real.exp_sub, hc]
  congr 1
  ring

/-- **Upper bound for the right tail.** For `ρ ∈ (-1, 0]` and large `k`,
`P(F_T ≥ f₀ eᵏ) ≤ exp (-(c₋ k² + c_{3/2} k ^ (3 / 2)) + C k)`. -/
theorem IsAbsorbedSABR.tail_upper_bound (hF : IsAbsorbedSABR h hZc hβ hρ ν α f₀ T F)
    (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω) (hβ0 : 0 < β) (hβ1 : β < 1) (hρ1 : -1 < ρ)
    (hρ0 : ρ ≤ 0) (hν : 0 < ν) (hα : 0 < α) (hf₀ : 0 < f₀) (hT : 0 < T) :
    ∃ C K₀ : ℝ, ∀ k ≥ K₀, μ.real {ω | f₀ * Real.exp k ≤ F T ω}
      ≤ Real.exp (-(leadingCoeff β ν ρ T * k ^ 2 + singularCoeff β ν ρ T * k ^ (3 / 2 : ℝ))
        + C * k) := by
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have hr : 0 < 1 - ρ ^ 2 := by linarith
  have hb := singularDrift_pos hβ0 hβ1
  have hb1 : 0 < 1 - β := by linarith
  have hT' : (0 : ℝ) < T := hT
  set b := singularDrift β with hbdef
  set q := (1 - β) / (ν ^ 2 * (1 - ρ ^ 2) * T) with hq
  have hq0 : 0 < q := by positivity
  set L := Real.log (√(radiusSq β ρ ν α ![f₀, 0, 0]) / lamperti β ![f₀, 0, 0])
  set D := 4 * -ρ * b * √b / √(1 - ρ ^ 2) with hD
  have hD0 : 0 ≤ D := by
    have : 0 ≤ -ρ := neg_nonneg.2 hρ0
    positivity
  refine ⟨q * L + ν ^ 2 * T * ((4 * ρ ^ 2 - 1) * b * q + D * (q + 1)),
    max 1 (2 * b / ((1 - ρ ^ 2) * q)), fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have hk0 : 0 < k := by linarith
  have hl : 2 * b ≤ (1 - ρ ^ 2) * (q * k) := by
    have := (le_max_right _ _).trans hk
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  refine (hF.tail_le_exp hZc' hβ0 hβ1 hρ1 hρ0 hν hα hf₀ hl k).trans (Real.exp_le_exp.2 ?_)
  have hex := exponent_eq (T := T) (l := q * k) hρ2 hρ0 hβ0 hβ1 hν hT' hk0
    (by rw [hq]; ring)
  have hk32 := rpow_three_halves hk0.le
  rw [hk32, ← hex, rateBound]
  have hsq : √(q * k) ≤ (q + 1) * k := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [mul_nonneg hq0.le hk0.le, mul_pos hq0 hk0, sq_nonneg (q * k), mul_le_mul hk1 hk1
      zero_le_one hk0.le]
  have h1 : 4 * -ρ * b * √b * √(q * k) / √(1 - (-ρ) ^ 2) ≤ D * ((q + 1) * k) := by
    rw [neg_sq, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left hsq hD0
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ν ^ 2 * (T : ℝ))
  simp only [neg_sq] at h2 ⊢
  rw [← hbdef]
  linarith

end MathFinLib.SABR
