/-
Copyright (c) 2026 Tasqo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tasqo
-/
module

public import MathFin.Init
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# Two exponential-moment indices of a law in a scale `w`

For a law `ρ` on the reals and a scale function `w`, two numbers measure how fast the upper tail
of `ρ` decays relative to `w`:

* `expMomentIndex ρ w`, the supremum of the `p ≥ 0` for which `exp (p · w)` is `ρ`-integrable,
  that is, the right end of Mathlib's `integrableExpSet w ρ`;
* `tailExpMomentIndex ρ w`, the supremum of the `p ≥ 0` with
  `∫ (∫_0^x exp (p · w y) dy) dρ(x) < ∞`.

They are the constants `p̃_w` and `p̂_w` of Gulisashvili's study of Piterbarg's conjecture, where
`ρ` is the law of an asset price at maturity. The second one controls call prices: for a scale
`w` that is nondecreasing on `(0, ∞)`, a finite tail integral at `p` gives
`∫ (x − K)⁺ dρ ≤ M · exp (−p · w K)` (`integral_call_le_mul_exp`).

The first index is at most the second, and the two need not agree. For points `x n` along which
`w` grows at least linearly, the law `expAtomLaw w x`, which puts mass proportional to
`exp (−w (x n))` at `x n`, has `expMomentIndex` equal to `1` whatever `w` does between the atoms,
while its `tailExpMomentIndex` depends on the values of `w` below each atom (`TriplingScale.lean`,
`SharpRises.lean`).

## Main definitions

* `expMomentIndex`, `tailExpMomentIndex`: the two indices, with values in `ℝ≥0∞`.
* `expAtoms`, `expAtomLaw`: the measure with mass `exp (−w (x n))` at `x n`, and its
  normalisation to a probability measure.

## Main results

* `integral_call_le_mul_exp`: a finite tail integral at `p` bounds the call prices by
  `M · exp (−p · w K)`.
* `expMomentIndex_le_tailExpMomentIndex`: `p̃_w ≤ p̂_w` for a scale that is nondecreasing on
  `(0, ∞)` and dominates the logarithm.
* `integrable_exp_expAtomLaw_iff`, `expMomentIndex_expAtomLaw`: if `n + 1 ≤ w (x n)`, then
  `exp (p · w)` is integrable for `expAtomLaw w x` exactly when `p < 1`, so the index is `1`.
* `integrable_expAtomLaw_iff`, `lintegral_expAtomLaw_lt_top_iff`, `ae_expAtomLaw_of_forall`,
  `expAtomLaw_ne_zero_of_mem`: integrals, almost-sure statements and the masses of sets under
  `expAtomLaw` are series and statements about the atoms.
* `mul_exp_le_integral_call_expAtomLaw`: the call price of `expAtomLaw` is at least the
  contribution of one atom.

## References

* [Gulisashvili, *Asymptotic equivalence in Lee's moment formulas for the implied volatility and
  Piterbarg's conjecture*][Gulisashvili2010], Section 4, (50)–(54) and Lemma 4.1

## Tags

exponential moment, tail index, call price decay, atomic law, moment explosion,
all moments finite, MSC 60E05, MSC 60E10
-/

@[expose] public section

namespace MathFin

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### The two indices -/

/-- **The exponential-moment index** `p̃_w` of a law `ρ` in the scale `w`: the supremum of the
`p ≥ 0` for which `exp (p · w)` is `ρ`-integrable, the right end of `integrableExpSet w ρ`. -/
noncomputable def expMomentIndex (ρ : Measure ℝ) (w : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (p : ℝ≥0) (_ : (p : ℝ) ∈ integrableExpSet w ρ), (p : ℝ≥0∞)

/-- **The tail exponential-moment index** `p̂_w` of a law `ρ` in the scale `w`: the supremum of the
`p ≥ 0` for which `∫ (∫_0^x exp (p · w y) dy) dρ(x)` is finite. -/
noncomputable def tailExpMomentIndex (ρ : Measure ℝ) (w : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (p : ℝ≥0) (_ : ∫⁻ x, (∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (p * w y))) ∂ρ < ∞), (p : ℝ≥0∞)

variable {ρ : Measure ℝ} {w : ℝ → ℝ}

/-- If `exp (p · w)` is integrable for every `p < c`, then `c ≤ expMomentIndex`. -/
theorem le_expMomentIndex {c : ℝ≥0∞}
    (h : ∀ p : ℝ≥0, (p : ℝ≥0∞) < c → Integrable (fun x ↦ rexp (p * w x)) ρ) :
    c ≤ expMomentIndex ρ w :=
  ENNReal.le_of_forall_nnreal_lt fun p hp ↦ le_iSup₂_of_le p (h p hp) le_rfl

/-- If `exp (p · w)` is not integrable for any `p > c`, then `expMomentIndex ≤ c`. -/
theorem expMomentIndex_le {c : ℝ≥0∞}
    (h : ∀ p : ℝ≥0, c < p → ¬Integrable (fun x ↦ rexp (p * w x)) ρ) :
    expMomentIndex ρ w ≤ c :=
  iSup₂_le fun p hint ↦ not_lt.1 fun hp ↦ h p hp hint

/-- If the tail integrals of order `p < c` are finite, then `c ≤ tailExpMomentIndex`. -/
theorem le_tailExpMomentIndex {c : ℝ≥0∞}
    (h : ∀ p : ℝ≥0, (p : ℝ≥0∞) < c →
      ∫⁻ x, (∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (p * w y))) ∂ρ < ∞) :
    c ≤ tailExpMomentIndex ρ w :=
  ENNReal.le_of_forall_nnreal_lt fun p hp ↦ le_iSup₂_of_le p (h p hp) le_rfl

/-- If the tail integrals of order `p > c` are infinite, then `tailExpMomentIndex ≤ c`. -/
theorem tailExpMomentIndex_le {c : ℝ≥0∞}
    (h : ∀ p : ℝ≥0, c < p →
      ∫⁻ x, (∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (p * w y))) ∂ρ = ∞) :
    tailExpMomentIndex ρ w ≤ c :=
  iSup₂_le fun p hfin ↦ not_lt.1 fun hp ↦ hfin.ne (h p hp)

/-! ### The tail integral bounds the call price -/

/-- The call payoff is dominated by the tail integrand: for a scale `w` nondecreasing on
`(0, ∞)`, `p ≥ 0` and a strike `K > 0`,
`∫ (x − K)⁺ dρ ≤ exp (−p · w K) · ∫ (∫_0^x exp (p · w y) dy) dρ(x)`, because
`(x − K)⁺ = ∫_K^x dy` and `exp (p · (w y − w K)) ≥ 1` on `(K, x)`. -/
theorem lintegral_call_le_mul_lintegral_tail (ρ : Measure ℝ) (hw : MonotoneOn w (Ioi 0))
    {p K : ℝ} (hp : 0 ≤ p) (hK : 0 < K) :
    ∫⁻ x, ENNReal.ofReal (max (x - K) 0) ∂ρ ≤
      ENNReal.ofReal (rexp (-p * w K)) *
        ∫⁻ x, (∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (p * w y))) ∂ρ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  rcases le_or_gt x K with hx | hx
  · simp [max_eq_right (sub_nonpos.2 hx)]
  · rw [max_eq_left (sub_pos.2 hx).le]
    calc ENNReal.ofReal (x - K) = ∫⁻ _ in Ioo K x, 1 := by simp [Real.volume_Ioo]
      _ ≤ ∫⁻ y in Ioo K x,
            ENNReal.ofReal (rexp (-p * w K)) * ENNReal.ofReal (rexp (p * w y)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ?_
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ENNReal.one_le_ofReal]
          have := hw (mem_Ioi.2 hK) (mem_Ioi.2 (hK.trans hy.1)) hy.1.le
          exact one_le_exp (by nlinarith)
      _ = ENNReal.ofReal (rexp (-p * w K)) *
            ∫⁻ y in Ioo K x, ENNReal.ofReal (rexp (p * w y)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr

/-- **A finite tail integral bounds the call prices.** For a scale `w` nondecreasing on `(0, ∞)`,
if `M = ∫ (∫_0^x exp (p · w y) dy) dρ(x)` is finite for some `p ≥ 0`, then
`∫ (x − K)⁺ dρ ≤ M · exp (−p · w K)` at every strike `K > 0`. -/
theorem integral_call_le_mul_exp (hw : MonotoneOn w (Ioi 0)) {p K : ℝ} (hp : 0 ≤ p) (hK : 0 < K)
    (hfin : ∫⁻ x, (∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (p * w y))) ∂ρ ≠ ∞) :
    ∫ x, max (x - K) 0 ∂ρ ≤
      (∫⁻ x, (∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (p * w y))) ∂ρ).toReal * rexp (-p * w K) := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (lintegral_call_le_mul_lintegral_tail ρ hw hp hK)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le, mul_comm] at h
  rwa [integral_eq_lintegral_of_nonneg_ae (f := fun x : ℝ ↦ max (x - K) 0)
    (ae_of_all _ fun _ ↦ le_max_right _ _)
    ((measurable_id.sub_const K).max measurable_const).aestronglyMeasurable]

/-! ### The first index is at most the second -/

/-- **The exponential-moment index is at most the tail index**, `p̃_w ≤ p̂_w`, for a scale that is
nondecreasing on `(0, ∞)` and dominates the logarithm: `∫_0^x exp (q · w y) dy ≤ x · exp (q · w x)`,
and `x ≤ exp ((p − q) · w x)` for large `x`. -/
theorem expMomentIndex_le_tailExpMomentIndex [IsFiniteMeasure ρ] (hmono : MonotoneOn w (Ioi 0))
    (hw : Tendsto (fun x ↦ w x / Real.log x) atTop atTop) :
    expMomentIndex ρ w ≤ tailExpMomentIndex ρ w := by
  refine iSup₂_le fun p hp ↦ ENNReal.le_of_forall_nnreal_lt fun q hq ↦ le_iSup₂_of_le q ?_ le_rfl
  have hqp : (q : ℝ) < p := by exact_mod_cast hq
  -- beyond `x₁ > 1`, `log x ≤ (p − q) · w x`
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (hw.eventually_ge_atTop (1 / ((p : ℝ) - q)))
  set x₁ := max x₀ 2 with hx₁
  have hx₁2 : (2 : ℝ) ≤ x₁ := le_max_right _ _
  have hlarge {x : ℝ} (hx : x₁ ≤ x) : x ≤ rexp (((p : ℝ) - q) * w x) := by
    have hx1 : 1 < x := by linarith
    have hlog : 0 < Real.log x := Real.log_pos hx1
    have h1 := hx₀ x ((le_max_left _ _).trans hx)
    rw [div_le_div_iff₀ (sub_pos.2 hqp) hlog, one_mul] at h1
    calc x = rexp (Real.log x) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  -- the inner integral is at most a constant plus `exp (p · w x)`
  have hbound (x : ℝ) : ∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (q * w y))
      ≤ ENNReal.ofReal (x₁ * rexp (q * w x₁)) + ENNReal.ofReal (rexp (p * w x)) := by
    have hinner {b : ℝ} (hb : 0 < b) (hxb : x ≤ b) :
        ∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (q * w y)) ≤ ENNReal.ofReal (x * rexp (q * w b)) :=
      calc ∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (q * w y))
          ≤ ∫⁻ _ in Ioo 0 x, ENNReal.ofReal (rexp (q * w b)) :=
            setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ENNReal.ofReal_le_ofReal
              (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
                (hmono (mem_Ioi.2 hy.1) (mem_Ioi.2 hb) (hy.2.le.trans hxb)) q.2))
        _ = ENNReal.ofReal (x * rexp (q * w b)) := by
            rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm,
              ← ENNReal.ofReal_mul' (exp_pos _).le]
    rcases le_or_gt x x₁ with hx | hx
    · refine le_add_right ((hinner (by linarith) hx).trans (ENNReal.ofReal_le_ofReal ?_))
      exact mul_le_mul_of_nonneg_right hx (exp_pos _).le
    · refine le_add_left ((hinner (by linarith) le_rfl).trans (ENNReal.ofReal_le_ofReal ?_))
      calc x * rexp (q * w x) ≤ rexp (((p : ℝ) - q) * w x) * rexp (q * w x) := by
            gcongr
            exact hlarge hx.le
        _ = rexp (p * w x) := by rw [← exp_add]; ring_nf
  calc ∫⁻ x, (∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (q * w y))) ∂ρ
      ≤ ∫⁻ x, (ENNReal.ofReal (x₁ * rexp (q * w x₁)) + ENNReal.ofReal (rexp (p * w x))) ∂ρ :=
        lintegral_mono hbound
    _ = ENNReal.ofReal (x₁ * rexp (q * w x₁)) * ρ univ
          + ∫⁻ x, ENNReal.ofReal (rexp (p * w x)) ∂ρ := by
        rw [lintegral_add_left measurable_const, lintegral_const]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ρ _),
        Integrable.lintegral_lt_top hp⟩

/-! ### Atoms weighted by `exp (−w)` -/

/-- The series `∑ (n + 1)ᵏ · exp (−δ (n + 1))` converges for `δ > 0`. -/
lemma summable_succ_pow_mul_exp_neg (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * rexp (-δ * ((n : ℝ) + 1)) := by
  simpa using (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul k hδ)

section Atoms

variable (w) (x : ℕ → ℝ)

/-- The measure with mass `exp (−w (x n))` at each point `x n`. -/
noncomputable def expAtoms : Measure ℝ :=
  Measure.sum fun n ↦ ENNReal.ofReal (rexp (-w (x n))) • Measure.dirac (x n)

/-- The law with mass proportional to `exp (−w (x n))` at each point `x n`: `expAtoms`
normalised by its total mass. -/
noncomputable def expAtomLaw : Measure ℝ := (expAtoms w x univ)⁻¹ • expAtoms w x

variable {w x}

lemma lintegral_expAtoms (f : ℝ → ℝ≥0∞) :
    ∫⁻ y, f y ∂expAtoms w x = ∑' n, ENNReal.ofReal (rexp (-w (x n))) * f (x n) := by
  simp [expAtoms, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac]

/-- The total mass is finite once `w` grows at least linearly along the atoms. -/
lemma expAtoms_univ_ne_top (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) : expAtoms w x univ ≠ ∞ := by
  rw [← lintegral_one, lintegral_expAtoms]
  simp only [mul_one]
  have hs : Summable fun n ↦ rexp (-w (x n)) :=
    (summable_succ_pow_mul_exp_neg 0 one_pos).of_nonneg_of_le (fun n ↦ (exp_pos _).le) fun n ↦ by
      rw [pow_zero, one_mul]
      exact Real.exp_le_exp.2 (by linarith [hx n])
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (exp_pos _).le) hs]
  exact ENNReal.ofReal_ne_top

lemma expAtoms_univ_ne_zero : expAtoms w x univ ≠ 0 := by
  rw [← lintegral_one, lintegral_expAtoms]
  simp only [mul_one]
  exact ((ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le
    (ENNReal.le_tsum (f := fun n ↦ ENNReal.ofReal (rexp (-w (x n)))) 0)).ne'

lemma isProbabilityMeasure_expAtomLaw (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) :
    IsProbabilityMeasure (expAtomLaw w x) :=
  ⟨by simp [expAtomLaw, ENNReal.inv_mul_cancel expAtoms_univ_ne_zero (expAtoms_univ_ne_top hx)]⟩

/-- The normalising constant of `expAtomLaw` is positive. -/
lemma toReal_inv_expAtoms_univ_pos (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) :
    0 < (expAtoms w x univ)⁻¹.toReal :=
  ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 (expAtoms_univ_ne_top hx))
    (ENNReal.inv_ne_top.2 expAtoms_univ_ne_zero)

lemma lintegral_expAtomLaw (f : ℝ → ℝ≥0∞) :
    ∫⁻ y, f y ∂expAtomLaw w x
      = (expAtoms w x univ)⁻¹ * ∑' n, ENNReal.ofReal (rexp (-w (x n))) * f (x n) := by
  rw [expAtomLaw, lintegral_smul_measure, lintegral_expAtoms, smul_eq_mul]

/-- A lower integral against `expAtomLaw` is finite exactly when the series over the atoms is. -/
lemma lintegral_expAtomLaw_lt_top_iff (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) (f : ℝ → ℝ≥0∞) :
    ∫⁻ y, f y ∂expAtomLaw w x < ∞ ↔
      ∑' n, ENNReal.ofReal (rexp (-w (x n))) * f (x n) < ∞ := by
  rw [lintegral_expAtomLaw]
  refine ⟨fun h ↦ lt_top_iff_ne_top.2 fun hcon ↦ ?_, fun h ↦ ENNReal.mul_lt_top
    (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 expAtoms_univ_ne_zero)) h⟩
  rw [hcon, ENNReal.mul_top (ENNReal.inv_ne_zero.2 (expAtoms_univ_ne_top hx))] at h
  exact lt_irrefl _ h

/-- **Integrability against `expAtomLaw` is summability over the atoms**, with the weights
`exp (−w (x n))`. -/
lemma integrable_expAtomLaw_iff (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) {f : ℝ → ℝ} :
    Integrable f (expAtomLaw w x) ↔ Summable fun n ↦ rexp (-w (x n)) * |f (x n)| := by
  rw [expAtomLaw, integrable_smul_measure (ENNReal.inv_ne_zero.2 (expAtoms_univ_ne_top hx))
    (ENNReal.inv_ne_top.2 expAtoms_univ_ne_zero), expAtoms,
    integrable_sum_dirac_iff fun _ ↦ ENNReal.ofReal_ne_top]
  simp [ENNReal.toReal_ofReal (exp_pos _).le]

/-- A measurable set that contains an atom has positive mass. -/
lemma expAtomLaw_ne_zero_of_mem (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) {s : Set ℝ}
    (hs : MeasurableSet s) {n : ℕ} (hn : x n ∈ s) : expAtomLaw w x s ≠ 0 := by
  rw [← lintegral_indicator_one hs, lintegral_expAtomLaw]
  refine (ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (expAtoms_univ_ne_top hx)) ?_).ne'
  refine (lt_of_lt_of_le ?_ (ENNReal.le_tsum n)).ne'
  simp [hn, Real.exp_pos]

/-- A property of every atom holds almost surely. -/
lemma ae_expAtomLaw_of_forall {P : ℝ → Prop} (h : ∀ n, P (x n)) : ∀ᵐ y ∂expAtomLaw w x, P y := by
  unfold expAtomLaw expAtoms
  refine Measure.ae_smul_measure ?_ _
  rw [Measure.ae_sum_iff]
  intro n
  refine Measure.ae_smul_measure ?_ _
  rw [ae_dirac_eq]
  exact h n

/-- **`exp (p · w)` is integrable for `expAtomLaw` exactly when `p < 1`**: the mass
`exp (−w (x n))` cancels the integrand `exp (w (x n))` at `p = 1`. -/
theorem integrable_exp_expAtomLaw_iff (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) {p : ℝ} :
    Integrable (fun y ↦ rexp (p * w y)) (expAtomLaw w x) ↔ p < 1 := by
  have hterm (n : ℕ) : rexp (-w (x n)) * |rexp (p * w (x n))| = rexp ((p - 1) * w (x n)) := by
    rw [abs_of_pos (exp_pos _), ← exp_add]
    ring_nf
  simp only [integrable_expAtomLaw_iff hx, hterm]
  refine ⟨fun h ↦ not_le.1 fun hp ↦ ?_, fun hp ↦ ?_⟩
  · -- for `p ≥ 1` the terms stay above `1`
    have h1 := h.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos)
    obtain ⟨n, hn⟩ := h1.exists
    exact absurd hn (not_lt.2 (one_le_exp (mul_nonneg (by linarith)
      (le_trans (by positivity) (hx n)))))
  · refine (summable_succ_pow_mul_exp_neg 0 (sub_pos.2 hp)).of_nonneg_of_le
      (fun n ↦ (exp_pos _).le) fun n ↦ ?_
    rw [pow_zero, one_mul]
    exact Real.exp_le_exp.2 (by nlinarith [hx n])

/-- **The exponential-moment index of `expAtomLaw` is `1`.** -/
theorem expMomentIndex_expAtomLaw (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) :
    expMomentIndex (expAtomLaw w x) w = 1 :=
  le_antisymm
    (expMomentIndex_le fun p hp h ↦
      absurd ((integrable_exp_expAtomLaw_iff hx).1 h) (not_lt.2 (by exact_mod_cast hp.le)))
    (le_expMomentIndex fun p hp ↦ (integrable_exp_expAtomLaw_iff hx).2 (by exact_mod_cast hp))

/-- **The call price of `expAtomLaw` is at least the contribution of one atom.** -/
theorem mul_exp_le_integral_call_expAtomLaw {K : ℝ}
    (hint : Integrable (fun y : ℝ ↦ max (y - K) 0) (expAtomLaw w x)) (n : ℕ) :
    (expAtoms w x univ)⁻¹.toReal * (rexp (-w (x n)) * max (x n - K) 0)
      ≤ ∫ y, max (y - K) 0 ∂expAtomLaw w x := by
  have hnn : (0 : ℝ) ≤ max (x n - K) 0 := le_max_right _ _
  have h : (expAtoms w x univ)⁻¹ *
      (ENNReal.ofReal (rexp (-w (x n))) * ENNReal.ofReal (max (x n - K) 0))
        ≤ ENNReal.ofReal (∫ y, max (y - K) 0 ∂expAtomLaw w x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ le_max_right _ _),
      lintegral_expAtomLaw]
    gcongr
    exact ENNReal.le_tsum (f := fun m ↦
      ENNReal.ofReal (rexp (-w (x m))) * ENNReal.ofReal (max (x m - K) 0)) n
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le,
    ENNReal.toReal_ofReal hnn, ENNReal.toReal_ofReal
      (integral_nonneg (f := fun y : ℝ ↦ max (y - K) 0) fun _ ↦ le_max_right _ _)] at h2

end Atoms

end MathFin
