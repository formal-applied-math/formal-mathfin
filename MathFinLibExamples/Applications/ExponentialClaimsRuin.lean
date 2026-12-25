/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Exponential claims: the exact ruin probability

Lundberg's inequality says `ψ(u) ≤ e^{−Ru}`. How far is it from the truth? With claims
`X ∼ Exp(β)`, Poisson arrivals of rate `λ` and premium rate `c > λ/β`, the ruin probability is
exactly `ψ(u) = ρ e^{−(β − λ/c) u}` with `ρ = λ/(cβ)`. The rate `R = β − λ/c` is the adjustment
coefficient, so Lundberg's bound has the right exponent and overstates ruin by the factor `1/ρ`.

The formula is checked against the renewal equation of the ruin probability, whose only bounded
solution is `ψ`. Two further questions then have exact answers.

* **What is the law of the largest loss?** An exponential law is its own equilibrium law, so the
  Pollaczek–Khinchine series is a geometric sum of the claims' own law. It is `0` with
  probability `1 − ρ` and otherwise exponential of rate `R`.
* **How good is Cramér's approximation?** It is exact at every reserve: `ψ(u) = C e^{−Ru}` with
  `C = (c − λ E X)/(λ E[X e^{RX}] − c)`. Cramér's limit and the exact formula give two limits of
  `e^{Ru} ψ(u)`, which must agree.

## Main results

* `MathFinLib.Examples.ruin_eq_of_exponential_claims`: the exact ruin probability.
* `MathFinLib.Examples.hasSum_geometric_exponential_of_exponential_claims`: the geometric sum of
  exponential variables.
* `MathFinLib.Examples.ruin_eq_cramer_of_exponential_claims`: Cramér's approximation is exact.

## References

* [S. Asmussen and H. Albrecher, *Ruin Probabilities*][AsmussenAlbrecher2010], Ch. IV

## Tags

ruin probability, exponential claims, Pollaczek–Khinchine formula, Cramér–Lundberg model,
MSC 91G05, MSC 60G50, JEL G22
-/

@[expose] public section

namespace MathFinLib.Examples

open MeasureTheory ProbabilityTheory MathFinLib Set
open scoped NNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Claims with an exponential law are nonnegative, integrable and of mean `1/β`. -/
private lemma exponential_claim_facts {Y : Ω → ℝ} {β : ℝ} (hβ : 0 < β)
    (h : HasLaw Y (expMeasure β) P) :
    0 ≤ᵐ[P] Y ∧ Integrable Y P ∧ ∫ ω, Y ω ∂P = 1 / β := by
  have : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  have hmean : ∫ ω, Y ω ∂P = 1 / β := by
    rw [h.integral_eq, ← integral_id_expMeasure hβ]
    rfl
  refine ⟨?_, Integrable.of_integral_ne_zero (by rw [hmean]; exact (one_div_pos.2 hβ).ne'), hmean⟩
  refine (h.ae_iff (p := fun x ↦ 0 ≤ x) (measurableSet_setOfPred.1 measurableSet_Ici)).2 ?_
  exact (ae_expMeasure_pos hβ).mono fun _ hx ↦ hx.le

/-- **Ruin with exponential claims.** For i.i.d. `Exp(β)` claims independent of a Poisson process
of rate `λ > 0`, and a premium rate `c` with `λ < cβ`, the ruin probability from `u ≥ 0` is
`(λ/(cβ)) e^{−(β − λ/c) u}`. -/
theorem ruin_eq_of_exponential_claims {N : ℝ≥0 → Ω → ℕ} {rate : ℝ≥0}
    (hN : IsPoissonProcess N rate P) (hr : 0 < rate) {X : ℕ → Ω → ℝ} {c β : ℝ} (hβ : 0 < β)
    (hc : 0 < c) (hnet : rate < c * β) (hm : ∀ k, Measurable (X k))
    (hlaw : ∀ k, HasLaw (X k) (expMeasure β) P) (hi : iIndepFun X P)
    (hind : IndepFun (fun ω t ↦ N t ω) (fun ω k ↦ X k ω) P) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0}
      = rate / (c * β) * Real.exp (-(β - rate / c) * u) := by
  have : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  have hX (k : ℕ) := (exponential_claim_facts hβ (hlaw k)).1
  obtain ⟨-, hXi, hmean⟩ := exponential_claim_facts hβ (hlaw 0)
  have htail (y : ℝ) (hy : 0 ≤ y) : P.real {ω | y < X 0 ω} = Real.exp (-(β * y)) := by
    have h : P.real {ω | y < X 0 ω} = (expMeasure β).real (Iic y)ᶜ := by
      rw [← (hlaw 0).map_eq, map_measureReal_apply (hm 0) measurableSet_Iic.compl, compl_Iic]
      rfl
    rw [h, probReal_compl_eq_one_sub measurableSet_Iic, measureReal_def, expMeasure_Iic β hβ hy,
      ENNReal.toReal_ofReal (by
        have : Real.exp (-(β * y)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hβ.le hy])
        linarith), sub_sub_cancel]
  have hlam : (0 : ℝ) < rate := NNReal.coe_pos.2 hr
  refine (hN.eq_ruin_of_renewal (c := c) hr hX hm hi
    (fun k ↦ (hlaw k).identDistrib (hlaw 0)) hind hXi (hmean ▸ one_div_pos.2 hβ)
    (by rw [hmean, mul_one_div, div_lt_iff₀ hβ]; exact hnet)
    (f := fun v ↦ rate / (c * β) * Real.exp (-(β - rate / c) * v)) (by fun_prop)
    (fun T ↦ ?_) (fun v hv ↦ ?_) hu).symm
  · have hR : 0 ≤ β - rate / c := by
      rw [sub_nonneg, div_le_iff₀ hc, mul_comm]; exact hnet.le
    refine ⟨rate / (c * β), fun v hv ↦ ?_⟩
    rw [abs_of_nonneg (by positivity)]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    nlinarith [mul_nonneg hR hv.1]
  · have h1 : ∫ y in (0)..v, rate / (c * β) * Real.exp (-(β - rate / c) * (v - y))
          * P.real {ω | y < X 0 ω}
        = rate / (c * β) * Real.exp (-(β - rate / c) * v)
          * ∫ y in (0)..v, Real.exp (-(rate / c) * y) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hv] at hy
      have he : Real.exp (-(β - rate / c) * (v - y)) * Real.exp (-(β * y))
          = Real.exp (-(β - rate / c) * v) * Real.exp (-(rate / c) * y) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [htail y hy.1]
      linear_combination (rate / (c * β)) * he
    have h2 : ∫ y in Ioi v, P.real {ω | y < X 0 ω} = Real.exp (-(β * v)) / β := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun y (hy : v < y) ↦
          (htail y (hv.trans hy.le)).trans (by rw [← neg_mul]),
        integral_exp_mul_Ioi (neg_lt_zero.2 hβ), neg_div_neg_eq, neg_mul]
    have h3 : ∫ y in (0)..v, Real.exp (-(rate / c) * y)
        = (1 - Real.exp (-(rate / c) * v)) * (c / rate) := by
      have ha : -(rate / c : ℝ) ≠ 0 := neg_ne_zero.2 (div_pos hlam hc).ne'
      rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.exp x) ha, integral_exp,
        mul_zero, Real.exp_zero, smul_eq_mul]
      field_simp
      ring
    have h4 : Real.exp (-(β - rate / c) * v) * Real.exp (-(rate / c) * v)
        = Real.exp (-(β * v)) := by
      rw [← Real.exp_add]; ring_nf
    rw [h1, h2, h3, ← h4]
    field_simp
    ring

/-- **The largest loss with exponential claims.** The Pollaczek–Khinchine series is the geometric
sum of independent `Exp(β)` variables, and it equals `1 − ρ e^{−(β − λ/c) u}` with
`ρ = λ/(cβ)`. -/
theorem hasSum_geometric_exponential_of_exponential_claims {N : ℝ≥0 → Ω → ℕ} {rate : ℝ≥0}
    (hN : IsPoissonProcess N rate P) (hr : 0 < rate) {X : ℕ → Ω → ℝ} {c β : ℝ} (hβ : 0 < β)
    (hc : 0 < c) (hnet : rate < c * β) (hm : ∀ k, Measurable (X k))
    (hlaw : ∀ k, HasLaw (X k) (expMeasure β) P) (hi : iIndepFun X P)
    (hind : IndepFun (fun ω t ↦ N t ω) (fun ω k ↦ X k ω) P) {u : ℝ} (hu : 0 ≤ u) :
    HasSum (fun n ↦ (1 - rate / (c * β)) * (rate / (c * β)) ^ n
        * (convPow (expMeasure β) n).real (Icc 0 u))
      (1 - rate / (c * β) * Real.exp (-(β - rate / c) * u)) := by
  obtain ⟨-, hXi, hmean⟩ := exponential_claim_facts hβ (hlaw 0)
  have h := hN.survival_hasSum_convPow (c := c) hr
    (fun k ↦ (exponential_claim_facts hβ (hlaw k)).1) hm hi
    (fun k ↦ (hlaw k).identDistrib (hlaw 0)) hind hXi (hmean ▸ one_div_pos.2 hβ)
    (by rw [hmean, mul_one_div, div_lt_iff₀ hβ]; exact hnet) hu
  have hρ : (rate : ℝ) * (1 / β) / c = rate / (c * β) := by field_simp
  rwa [(hlaw 0).map_eq, equilibriumLaw_expMeasure hβ, hmean, hρ,
    ruin_eq_of_exponential_claims hN hr hβ hc hnet hm hlaw hi hind hu] at h

/-- **Cramér's approximation is exact for exponential claims.** With `R = β − λ/c`, the ruin
probability from every `u ≥ 0` is `C e^{−Ru}`, where `C = (c − λ 𝔼X₀)/(λ 𝔼[X₀ e^{R X₀}] − c)` is
Cramér's constant. -/
theorem ruin_eq_cramer_of_exponential_claims {N : ℝ≥0 → Ω → ℕ} {rate : ℝ≥0}
    (hN : IsPoissonProcess N rate P) (hr : 0 < rate) {X : ℕ → Ω → ℝ} {c β : ℝ} (hβ : 0 < β)
    (hc : 0 < c) (hnet : rate < c * β) (hm : ∀ k, Measurable (X k))
    (hlaw : ∀ k, HasLaw (X k) (expMeasure β) P) (hi : iIndepFun X P)
    (hind : IndepFun (fun ω t ↦ N t ω) (fun ω k ↦ X k ω) P) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0}
      = (c - rate * ∫ ω, X 0 ω ∂P)
          / (rate * (∫ ω, X 0 ω * Real.exp ((β - rate / c) * X 0 ω) ∂P) - c)
        * Real.exp (-(β - rate / c) * u) := by
  have : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  have hlam : (0 : ℝ) < rate := NNReal.coe_pos.2 hr
  set R := β - rate / c with hRdef
  have hR : 0 < R := by rw [hRdef, sub_pos, div_lt_iff₀ hc, mul_comm]; exact hnet
  have hRβ : R < β := sub_lt_self _ (div_pos hlam hc)
  -- the claims' moment generating function is finite below `β`
  have hmgf : mgf (X 0) P R = β / (β - R) := (hlaw 0).mgf_expMeasure hβ hRβ
  have hadj : IsLundbergAdjustmentCoefficient rate c R fun r ↦ mgf (X 0) P r := by
    have h : β - R = rate / c := by rw [hRdef]; ring
    change rate * (mgf (X 0) P R - 1) - c * R = 0
    rw [hmgf, h, hRdef]
    field_simp
    ring
  have hset : Iio β ⊆ integrableExpSet (X 0) P := fun t ht ↦
    Integrable.of_integral_ne_zero <| by
      change mgf (X 0) P t ≠ 0
      rw [(hlaw 0).mgf_expMeasure hβ ht]
      exact (div_pos hβ (sub_pos.2 ht)).ne'
  have hXR : Integrable (fun ω ↦ X 0 ω * Real.exp (R * X 0 ω)) P := by
    simpa only [pow_one] using
      integrable_pow_mul_exp_of_mem_interior_integrableExpSet
        (interior_maximal hset isOpen_Iio hRβ) 1
  -- Cramér's limit and the exact formula are limits of the same function
  have h1 := hN.tendsto_exp_mul_ruin hr hc hR
    (fun k ↦ (exponential_claim_facts hβ (hlaw k)).1) hm hi
    (fun k ↦ (hlaw k).identDistrib (hlaw 0)) hind hadj hXR
  have h2 : Filter.Tendsto (fun v ↦ Real.exp (R * v) *
        P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus v c N X t ω < 0}) Filter.atTop
      (𝓝 (rate / (c * β))) := by
    refine tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop 0).mono fun v hv ↦ ?_)
    dsimp only
    rw [ruin_eq_of_exponential_claims hN hr hβ hc hnet hm hlaw hi hind hv, ← hRdef, mul_left_comm,
      ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
  rw [ruin_eq_of_exponential_claims hN hr hβ hc hnet hm hlaw hi hind hu,
    tendsto_nhds_unique h1 h2]

end MathFinLib.Examples
