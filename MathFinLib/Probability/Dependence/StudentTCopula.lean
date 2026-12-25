/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Dependence.Sklar
public import MathFinLib.Probability.Laws.StudentT

/-!
# The Student-t copula and its tail dependence

The **Student-t copula** with correlation `ρ ∈ (−1, 1)` and `ν > 0` degrees of freedom is the
copula of the bivariate Student-t law `studentTPair ρ ν`, the law on `ℝ × ℝ` with density
proportional to the kernel `(1 + (x² − 2ρxy + y²)/(ν(1 − ρ²)))^(-(ν+2)/2)`. Its margins are the
standard Student-t laws `t_ν` (`studentTPair_map_fst`), so it is a copula by Sklar's theorem
(`isCopula_studentTCopula`), and its distribution function on the unit square is the classical
form `C(u, v) = Θ₂(t_ν⁻¹(u), t_ν⁻¹(v))` (`studentTCopula_real_Iic`).

Its **upper tail dependence is positive**: writing `λ_u` for the coefficient of upper tail
dependence (`upperTailDependence`, the `limsup` form of McNeil–Frey–Embrechts Definition 7.6),
every Student-t copula satisfies `λ_u ≥ m(ν, ρ) > 0` (`studentTCopula_upperTailDependence_pos`)
with the explicit constant `m(ν, ρ) = √(ν(1−ρ²)) C_ν ∫_c^∞ (1 + u²)^(-(ν+2)/2) du`, where
`c = √((ν+1)(1−ρ)/(1+ρ))` is the argument of the classical coefficient. The mechanism is the
conditional law: the exceedance of `X` given `Y = y` has the tail of a `t_{ν+1}` law at the
standardized argument `√(ν+1)(x − ρy)/√((1−ρ²)(ν+y²))` (`studentTPair_condExceed`), whose scale
grows with `|y|` and is what no fixed-scale residual can match.

The classical closed form of the coefficient, `λ_u = 2 t̄_{ν+1}(c)`, is the *limit* of the
conditional exceedance probability and is not derived here: the entry proves the coefficient is
bounded below by the strictly positive constant `m(ν, ρ)`, pointwise at every quantile level
beyond the median (`studentTCopula_upperTailBound`).

## Main definitions

* `studentTPair ρ ν`: the bivariate Student-t law with correlation `ρ` and `ν` degrees of freedom.
* `studentTCopula ρ ν`: the Student-t copula, the copula of `studentTPair ρ ν`.
* `upperTailDependence C`: the coefficient of upper tail dependence of a copula on two names.
* `studentTTailBound ρ ν`: the strictly positive lower bound `m(ν, ρ)` for the coefficient.

## Main results

* `studentTPair_map_fst`: the margins of `studentTPair ρ ν` are `t_ν`.
* `isCopula_studentTCopula`, `studentTCopula_real_Iic`: the Student-t copula and its distribution
  function on `(0, 1)²`.
* `studentTPair_condExceed`: the conditional exceedance `∫_x^∞ f(s, y) ds = g_ν(y) t̄_{ν+1}(z)`,
  the tail of a `t_{ν+1}` at `z = √(ν+1)(x − ρy)/√((1−ρ²)(ν+y²))`.
* `studentTCopula_upperTailBound`, `studentTCopula_upperTailDependence_pos`: the joint-exceedance
  probability in the copula is at least `m(ν, ρ)(1 − q)` at every median-or-higher level `q`, so
  `λ_u ≥ m(ν, ρ) > 0`.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 18, Theorem 18.4
* [P. Embrechts, A. J. McNeil and D. Straumann, *Correlation and Dependence in Risk Management:
  Properties and Pitfalls*][EmbrechtsMcNeilStraumann2002], §4.4
* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques and
  Tools*][McNeilFreyEmbrechts], Section 7.2

## Tags

Student-t copula, tail dependence, asymptotic dependence, copula, bivariate t distribution,
MSC 62H05, MSC 91G70, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology

variable {ρ ν : ℝ}

lemma one_sub_sq_pos (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := by
  rcases abs_lt.mp hρ with ⟨h1, h2⟩
  nlinarith [h1, h2]

/-! ### The bivariate Student-t kernel -/

/-- The bivariate Student-t kernel with correlation `ρ` and `ν` degrees of freedom:
`(1 + (x² − 2ρxy + y²)/(ν(1 − ρ²)))^(-(ν+2)/2)`. Junk for `|ρ| ≥ 1` or `ν ≤ 0`. -/
noncomputable def studentTPairKernel (ρ ν : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 + (p.1 ^ 2 - 2 * ρ * p.1 * p.2 + p.2 ^ 2) / (ν * (1 - ρ ^ 2))) ^ (-(ν + 2) / 2)

/-- The kernel is positive wherever its parameters are meaningful. -/
private lemma studentTPairKernel_pos (hρ : |ρ| < 1) (hν : 0 < ν) (p : ℝ × ℝ) :
    0 < studentTPairKernel ρ ν p :=
  rpow_pos_of_pos (by
    have h1 : 0 < ν * (1 - ρ ^ 2) := mul_pos hν (one_sub_sq_pos hρ)
    have h2 : 0 ≤ p.1 ^ 2 - 2 * ρ * p.1 * p.2 + p.2 ^ 2 := by
      have hρ2 := (one_sub_sq_pos hρ).le
      nlinarith [sq_nonneg (p.1 - ρ * p.2),
        mul_nonneg (sq_nonneg p.2) hρ2]
    have h3 : 0 ≤ (p.1 ^ 2 - 2 * ρ * p.1 * p.2 + p.2 ^ 2) / (ν * (1 - ρ ^ 2)) :=
      div_nonneg h2 h1.le
    linarith) _

/-- The bivariate Student-t density: the kernel over its normalizing constant `2π√(1 − ρ²)`.
Junk for `|ρ| ≥ 1` or `ν ≤ 0`. -/
noncomputable def studentTPairPDF (ρ ν : ℝ) (p : ℝ × ℝ) : ℝ :=
  studentTPairKernel ρ ν p / (2 * π * √(1 - ρ ^ 2))

private lemma studentTPairPDF_pos (hρ : |ρ| < 1) (hν : 0 < ν) (p : ℝ × ℝ) :
    0 < studentTPairPDF ρ ν p :=
  div_pos (studentTPairKernel_pos hρ hν p)
    (mul_pos (mul_pos two_pos Real.pi_pos) (Real.sqrt_pos.2 (one_sub_sq_pos hρ)))

private lemma measurable_studentTPairPDF (ρ ν : ℝ) : Measurable (studentTPairPDF ρ ν) := by
  unfold studentTPairPDF studentTPairKernel
  fun_prop

/-! ### The normalizing identity -/

/-- The product identity behind both the total mass and the margins:
`C_ν C_{ν+1} / √(ν+1) = 2π/√ν`, where `C_ν = studentTNormConst ν`. -/
private lemma studentTNormConst_pair (hν : 0 < ν) :
    studentTNormConst ν * studentTNormConst (ν + 1) / √(ν + 1) = 2 * π / √ν := by
  have hgamma : Gamma ((ν + 1 + 1) / 2) = Gamma (ν / 2 + 1) := by
    rw [show (ν + 1 + 1) / 2 = ν / 2 + 1 by ring]
  rw [studentTNormConst_eq hν, studentTNormConst_eq (by linarith : 0 < ν + 1), hgamma,
    Gamma_add_one (by linarith : ν / 2 ≠ 0)]
  field_simp
  have h2 : 0 ≤ π * (ν + 1) := by nlinarith [Real.pi_pos]
  rw [← Real.sqrt_mul (by nlinarith [Real.pi_pos] : 0 ≤ ν * π) (π * (ν + 1))]
  have h3 : ν * π * (π * (ν + 1)) = π ^ 2 * (ν * (ν + 1)) := by ring
  rw [h3, Real.sqrt_mul (sq_nonneg Real.pi) (ν * (ν + 1)), Real.sqrt_sq Real.pi_pos.le]
  have hsq : √(ν * (ν + 1)) * √ν = ν * √(ν + 1) := by
    rw [mul_comm, ← Real.sqrt_mul hν.le (ν * (ν + 1))]
    rw [show ν * (ν * (ν + 1)) = ν ^ 2 * (ν + 1) by ring, Real.sqrt_mul (sq_nonneg ν) (ν + 1),
      Real.sqrt_sq hν.le]
  linear_combination (norm := ring_nf) π * hsq


/-! ### Integral substitutions -/

/-- Scaling substitution: `∫ h(y/√b) dy = √b · ∫ h` for `b > 0`. -/
lemma integral_comp_div_sqrt (h : ℝ → ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ y, h (y / √b) = √b * ∫ z, h z := by
  rw [show (fun y : ℝ ↦ h (y / √b)) = fun y ↦ h ((√b)⁻¹ • y) from by
    funext y; rw [div_eq_inv_mul, smul_eq_mul]]
  rw [Measure.integral_comp_smul, smul_eq_mul, Module.finrank_self, pow_one, inv_inv,
    abs_of_pos (sqrt_pos.2 hb)]

/-- The normalizing constant is the unscaled kernel integral:
`C_k = √k · ∫ (1+u²)^(-(k+1)/2)` for `k > 0`. -/
private lemma studentTNormConst_eq_scale {k : ℝ} (hk : 0 < k) :
    studentTNormConst k = √k * ∫ u, (1 + u ^ 2) ^ (-(k + 1) / 2) := by
  have hker : ∫ x, studentTKernel k x = ∫ x, (fun u ↦ (1 + u ^ 2) ^ (-(k + 1) / 2)) (x / √k) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      rw [studentTKernel, div_pow, sq_sqrt hk.le])
  rw [studentTNormConst, hker]
  dsimp only
  rw [integral_comp_div_sqrt (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(k + 1) / 2)) hk]

/-! ### The bivariate Student-t law -/

/-- The **bivariate Student-t law** with correlation `ρ ∈ (−1, 1)` and `ν > 0` degrees of
freedom: the law on `ℝ × ℝ` with density `studentTPairPDF ρ ν`. For `|ρ| ≥ 1` or `ν ≤ 0` the
value is junk. -/
noncomputable def studentTPair (ρ ν : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity fun p ↦ ENNReal.ofReal (studentTPairPDF ρ ν p)

/-- The **joint density integrates to the marginal density**: for fixed `x`,
`∫ f(x, y) dy = g_ν(x)`. The completed square `(y − ρx)² + (1−ρ²)x²`, a translation and two
scalings, and the normalizing identity `C_ν C_{ν+1} = 2π√(ν+1)/√ν` give it. -/
private lemma setIntegral_snd_studentTPairPDF (hρ : |ρ| < 1) (hν : 0 < ν) (x : ℝ) :
    ∫ y, studentTPairPDF ρ ν (x, y) = studentTPDFReal ν x := by
  set A := 1 + x ^ 2 / ν with hAdef
  have hApos : 0 < A := by
    rw [hAdef]; positivity
  have hBpos : 0 < ν * (1 - ρ ^ 2) := mul_pos hν (one_sub_sq_pos hρ)
  have hBsq : 0 ≤ ν * (1 - ρ ^ 2) := hBpos.le
  have hc : 2 * π * √(1 - ρ ^ 2) ≠ 0 :=
    (mul_pos (mul_pos two_pos Real.pi_pos) (Real.sqrt_pos.2 (one_sub_sq_pos hρ))).ne'
  have hsqrho : √(1 - ρ ^ 2) ≠ 0 := (sqrt_pos.2 (one_sub_sq_pos hρ)).ne'
  have hsqrtquot : √(ν * (1 - ρ ^ 2)) / √(1 - ρ ^ 2) = √ν := by
    rw [← Real.sqrt_div hBsq (1 - ρ ^ 2),
      show ν * (1 - ρ ^ 2) / (1 - ρ ^ 2) = ν from by
        rw [mul_div_assoc, div_self (one_sub_sq_pos hρ).ne', mul_one]]
  have h2b : studentTNormConst ν * (studentTNormConst (ν + 1) / √(ν + 1)) = 2 * π / √ν :=
    (mul_div_assoc (studentTNormConst ν) (studentTNormConst (ν + 1)) (√(ν + 1))).symm.trans
      (studentTNormConst_pair hν)
  have h2c : studentTNormConst (ν + 1) / √(ν + 1) * studentTNormConst ν = 2 * π / √ν := by
    rw [mul_comm, h2b]
  have hmerge : A ^ (-(ν + 2) / 2) * √A = A ^ (-(ν + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hApos]
    congr 1
    ring
  have hexp : -(ν + 2) / 2 = -((ν + 1) + 1) / 2 := by ring
  calc ∫ y, studentTPairPDF ρ ν (x, y)
      = (∫ y, (A + ((y - ρ * x) / √(ν * (1 - ρ ^ 2))) ^ 2) ^ (-(ν + 2) / 2))
          / (2 * π * √(1 - ρ ^ 2)) := by
        refine Eq.trans
          (b := ∫ y, (A + ((y - ρ * x) / √(ν * (1 - ρ ^ 2))) ^ 2) ^ (-(ν + 2) / 2)
            / (2 * π * √(1 - ρ ^ 2)))
          (integral_congr_ae (ae_of_all _ fun y ↦ ?_)) ?_
        · unfold studentTPairPDF studentTPairKernel
          dsimp only
          rw [hAdef,
            show 1 + (x ^ 2 - 2 * ρ * x * y + y ^ 2) / (ν * (1 - ρ ^ 2))
                = (1 + x ^ 2 / ν) + (y - ρ * x) ^ 2 / (ν * (1 - ρ ^ 2)) from by
              have hν' : (ν : ℝ) ≠ 0 := hν.ne'
              have h1 : (1:ℝ) - ρ ^ 2 ≠ 0 := (one_sub_sq_pos hρ).ne'
              field_simp [hν', h1]
              ring,
            div_pow, sq_sqrt hBsq]
        · exact integral_div (μ := volume) (2 * π * √(1 - ρ ^ 2))
              (fun y ↦ (A + ((y - ρ * x) / √(ν * (1 - ρ ^ 2))) ^ 2) ^ (-(ν + 2) / 2))
    _ = √ν * A ^ (-(ν + 1) / 2) * (studentTNormConst (ν + 1) / √(ν + 1)) / (2 * π) := by
        have hshift := integral_add_left_eq_self (μ := volume)
          (f := fun w : ℝ ↦ (A + (w / √(ν * (1 - ρ ^ 2))) ^ 2) ^ (-(ν + 2) / 2))
          (g := -(ρ * x))
        rw [integral_congr_ae (ae_of_all _ fun y ↦ (show
            (A + ((-(ρ * x) + y) / √(ν * (1 - ρ ^ 2))) ^ 2) ^ (-(ν + 2) / 2)
              = (A + ((y - ρ * x) / √(ν * (1 - ρ ^ 2))) ^ 2) ^ (-(ν + 2) / 2) from by
          rw [show (-(ρ * x) + y) = y - ρ * x from by ring]))] at hshift
        rw [hshift,
          integral_comp_div_sqrt (fun z : ℝ ↦ (A + z ^ 2) ^ (-(ν + 2) / 2)) hBpos]
        rw [integral_congr_ae (ae_of_all _ fun z ↦ by
          rw [show A + z ^ 2 = A * (1 + (z / √A) ^ 2) from by
            rw [div_pow, sq_sqrt hApos.le]; field_simp,
            Real.mul_rpow hApos.le (by positivity : 0 ≤ (1:ℝ) + (z / √A) ^ 2)])]
        rw [integral_const_mul (A ^ (-(ν + 2) / 2))
          (fun z : ℝ ↦ (1 + (z / √A) ^ 2) ^ (-(ν + 2) / 2)),
          integral_comp_div_sqrt (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(ν + 2) / 2)) hApos]
        rw [show (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(ν + 2) / 2))
            = fun u ↦ (1 + u ^ 2) ^ (-((ν + 1) + 1) / 2) from by
          funext u; rw [hexp]]
        rw [show ∫ u, (1 + u ^ 2) ^ (-(ν + 1 + 1) / 2)
            = studentTNormConst (ν + 1) / √(ν + 1) from by
          rw [studentTNormConst_eq_scale (by linarith : 0 < ν + 1)]; field_simp]
        rw [← mul_assoc (A ^ (-(ν + 2) / 2)) √A (studentTNormConst (ν + 1) / √(ν + 1)), hmerge]
        rw [show √(ν * (1 - ρ ^ 2)) * (A ^ (-(ν + 1) / 2)
              * (studentTNormConst (ν + 1) / √(ν + 1))) / (2 * π * √(1 - ρ ^ 2))
            = (√(ν * (1 - ρ ^ 2)) / √(1 - ρ ^ 2)) * (A ^ (-(ν + 1) / 2)
              * (studentTNormConst (ν + 1) / √(ν + 1)) / (2 * π)) from by
          field_simp [hc, hsqrho, (sqrt_pos.2 (by linarith : (0:ℝ) < ν + 1)).ne']]
        rw [hsqrtquot]
        ring
    _ = studentTPDFReal ν x := by
        rw [studentTPDFReal, studentTKernel, ← hAdef]
        rw [eq_div_iff (studentTNormConst_pos hν).ne', div_mul_eq_mul_div,
          div_eq_iff (mul_ne_zero two_ne_zero Real.pi_pos.ne'),
          mul_assoc (√ν * A ^ (-(ν + 1) / 2))
            (studentTNormConst (ν + 1) / √(ν + 1)) (studentTNormConst ν), h2c]
        field_simp [sqrt_pos.2 hν]

/-! ### The margins and the copula -/

/-- Every horizontal slice of the joint density is integrable: with `δ = min 1 A` where
`A = 1 + x²/ν`, `(A + w²/B)^(-s) ≤ δ^(-s) (1 + w²)^(-s)`, and the shifted Japanese bracket
is integrable by translation. -/
private lemma integrable_slice_studentTPairPDF (hρ : |ρ| < 1) (hν : 0 < ν) (x : ℝ) :
    Integrable (fun y : ℝ ↦ studentTPairPDF ρ ν (x, y)) := by
  have hBpos : 0 < ν * (1 - ρ ^ 2) := mul_pos hν (one_sub_sq_pos hρ)
  have hApos : 0 < 1 + x ^ 2 / ν := by positivity
  have hδpos : 0 < min (1 + x ^ 2 / ν) ((ν * (1 - ρ ^ 2))⁻¹) :=
    lt_min hApos (inv_pos.2 hBpos)
  have hcpos : 0 < 2 * π * √(1 - ρ ^ 2) :=
    mul_pos (mul_pos two_pos Real.pi_pos) (Real.sqrt_pos.2 (one_sub_sq_pos hρ))
  have hc : 2 * π * √(1 - ρ ^ 2) ≠ 0 := hcpos.ne'
  set δ := min (1 + x ^ 2 / ν) ((ν * (1 - ρ ^ 2))⁻¹) with hδdef
  set s := (ν + 2) / 2 with hsdef
  have hs0 : -s ≤ 0 := by
    rw [hsdef]; linarith
  have hbase : ∀ w : ℝ, δ * (1 + w ^ 2) ≤ 1 + x ^ 2 / ν + w ^ 2 / (ν * (1 - ρ ^ 2)) := by
    intro w
    have h1 : δ ≤ 1 + x ^ 2 / ν := min_le_left _ _
    have h2 : δ ≤ (ν * (1 - ρ ^ 2))⁻¹ := min_le_right _ _
    have h3 : δ * w ^ 2 ≤ w ^ 2 / (ν * (1 - ρ ^ 2)) := by
      calc δ * w ^ 2 ≤ (ν * (1 - ρ ^ 2))⁻¹ * w ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg w)
        _ = w ^ 2 / (ν * (1 - ρ ^ 2)) := inv_mul_eq_div _ _
    linarith
  have hpow : ∀ w : ℝ, (1 + x ^ 2 / ν + w ^ 2 / (ν * (1 - ρ ^ 2))) ^ (-s)
      ≤ δ ^ (-s) * (1 + w ^ 2) ^ (-s) := by
    intro w
    have hδ2 : 0 ≤ δ := hδpos.le
    have hs_pos : 0 ≤ s := by
      rw [hsdef]; linarith
    have hXpos : 0 < 1 + x ^ 2 / ν + w ^ 2 / (ν * (1 - ρ ^ 2)) :=
      lt_of_lt_of_le (mul_pos hδpos (by positivity)) (hbase w)
    have hδ'pos : 0 < δ * (1 + w ^ 2) := mul_pos hδpos (by positivity)
    have hXsp : 0 < (1 + x ^ 2 / ν + w ^ 2 / (ν * (1 - ρ ^ 2))) ^ s :=
      Real.rpow_pos_of_pos hXpos s
    have hδ'sp : 0 < (δ * (1 + w ^ 2)) ^ s := Real.rpow_pos_of_pos hδ'pos s
    have hdsle : (δ * (1 + w ^ 2)) ^ s
        ≤ (1 + x ^ 2 / ν + w ^ 2 / (ν * (1 - ρ ^ 2))) ^ s :=
      Real.rpow_le_rpow (mul_nonneg hδpos.le (by positivity)) (hbase w) hs_pos
    calc (1 + x ^ 2 / ν + w ^ 2 / (ν * (1 - ρ ^ 2))) ^ (-s)
        ≤ (δ * (1 + w ^ 2)) ^ (-s) := by
          rw [Real.rpow_neg hXpos.le, Real.rpow_neg hδ'pos.le]
          exact (inv_le_inv₀ hXsp hδ'sp).2 hdsle
      _ = δ ^ (-s) * (1 + w ^ 2) ^ (-s) := Real.mul_rpow hδ2 (by positivity)
  have hdom : (fun y : ℝ ↦ ‖studentTPairPDF ρ ν (x, y)‖) ≤ᵐ[volume] fun y : ℝ ↦
      δ ^ (-s) / (2 * π * √(1 - ρ ^ 2)) * ((1 + (y - ρ * x) ^ 2) ^ (-s)) := by
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (studentTPairPDF_pos hρ hν (x, y)).le]
    unfold studentTPairPDF studentTPairKernel
    dsimp only
    rw [show (1 + ((x, y).1 ^ 2 - 2 * ρ * (x, y).1 * (x, y).2 + (x, y).2 ^ 2)
          / (ν * (1 - ρ ^ 2)))
        = 1 + x ^ 2 / ν + (y - ρ * x) ^ 2 / (ν * (1 - ρ ^ 2)) from by
      have hν' : (ν : ℝ) ≠ 0 := hν.ne'
      have h1 : (1:ℝ) - ρ ^ 2 ≠ 0 := (one_sub_sq_pos hρ).ne'
      field_simp [hν', h1]
      ring,
      mul_comm (δ ^ (-s) / (2 * π * √(1 - ρ ^ 2))) ((1 + (y - ρ * x) ^ 2) ^ (-s)),
      ← mul_div_assoc ((1 + (y - ρ * x) ^ 2) ^ (-s)) (δ ^ (-s)) (2 * π * √(1 - ρ ^ 2)),
      div_le_div_iff_of_pos_right hcpos,
      show (-(ν + 2) / 2 : ℝ) = -s from by rw [hsdef]; ring]
    exact le_trans (hpow (y - ρ * x)) (le_of_eq (mul_comm _ _))
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ studentTPairPDF ρ ν (x, y)) volume :=
    ((measurable_studentTPairPDF ρ ν).comp
      (by fun_prop : Measurable fun y : ℝ ↦ (x, y))).aestronglyMeasurable
  have hkey := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := ν + 2)
    (by simp; linarith)
  have hshifted := hkey.comp_add_left (-(ρ * x))
  have hcongr := hshifted.congr (ae_of_all _ fun y ↦ (show
      ((fun t : ℝ ↦ (1 + ‖-(ρ * x) + t‖ ^ 2) ^ (-(ν + 2) / 2)) y)
        = ((1 + (y - ρ * x) ^ 2) ^ (-s)) from by
    dsimp only
    rw [show ‖-(ρ * x) + y‖ = |y - ρ * x| from by
      rw [show (-(ρ * x) + y : ℝ) = y - ρ * x from by ring, Real.norm_eq_abs],
      show |y - ρ * x| ^ 2 = (y - ρ * x) ^ 2 from sq_abs (y - ρ * x)]
    rw [show (-(ν + 2) / 2 : ℝ) = -s from by rw [hsdef]; ring]))
  exact (hcongr.const_mul (δ ^ (-s) / (2 * π * √(1 - ρ ^ 2)))).mono' hmeas hdom

/-- The joint density integrates to one: Tonelli, the slice integrability and the marginal
identity give `∫∫ f = ∫ g_ν = 1`. -/
private lemma lintegral_studentTPairPDF (hρ : |ρ| < 1) (hν : 0 < ν) :
    ∫⁻ p, ENNReal.ofReal (studentTPairPDF ρ ν p) = 1 := by
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ,
    lintegral_prod (fun p ↦ ENNReal.ofReal (studentTPairPDF ρ ν p))
    (((measurable_studentTPairPDF ρ ν).ennreal_ofReal).aemeasurable)]
  refine Eq.trans (b := ∫⁻ x, ENNReal.ofReal (studentTPDFReal ν x))
    (lintegral_congr_ae (ae_of_all _ fun x : ℝ ↦ ?_)) ?_
  · dsimp only
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_slice_studentTPairPDF hρ hν x)
      (ae_of_all _ fun y ↦ (studentTPairPDF_pos hρ hν (x, y)).le)]
    exact congrArg ENNReal.ofReal (setIntegral_snd_studentTPairPDF hρ hν x)
  · rw [← ofReal_integral_eq_lintegral_ofReal (integrable_studentTPDFReal hν)
      (ae_of_all _ fun x ↦ (studentTPDFReal_pos hν x).le), integral_studentTPDFReal hν,
      ENNReal.ofReal_one]

/-- `studentTPair ρ ν` is a probability measure for `|ρ| < 1` and `ν > 0`. -/
private lemma isProbabilityMeasure_studentTPair (hρ : |ρ| < 1) (hν : 0 < ν) :
    IsProbabilityMeasure (studentTPair ρ ν) :=
  ⟨by
    rw [studentTPair, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_studentTPairPDF hρ hν⟩

/-- The joint density is integrable, hence so is the law a finite measure. -/
private lemma integrable_studentTPairPDF (hρ : |ρ| < 1) (hν : 0 < ν) :
    Integrable (studentTPairPDF ρ ν) :=
  ⟨(measurable_studentTPairPDF ρ ν).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun p ↦ (studentTPairPDF_pos hρ hν p).le)).2
      (by rw [lintegral_studentTPairPDF hρ hν]; exact ENNReal.one_lt_top)⟩

/-- Every vertical slice of the joint density is integrable, by the symmetry of the kernel. -/
private lemma integrable_slice_fst_studentTPairPDF (hρ : |ρ| < 1) (hν : 0 < ν) (y : ℝ) :
    Integrable (fun x : ℝ ↦ studentTPairPDF ρ ν (x, y)) := by
  have hsym : ∀ x y : ℝ, studentTPairPDF ρ ν (x, y) = studentTPairPDF ρ ν (y, x) := by
    intro x y
    rw [show studentTPairPDF ρ ν (x, y)
          = studentTPairKernel ρ ν (x, y) / (2 * π * √(1 - ρ ^ 2)) from rfl,
      show studentTPairPDF ρ ν (y, x)
          = studentTPairKernel ρ ν (y, x) / (2 * π * √(1 - ρ ^ 2)) from rfl]
    unfold studentTPairKernel
    dsimp only
    congr 2
    ring
  exact (integrable_slice_studentTPairPDF hρ hν y).congr (ae_of_all _ fun x ↦ hsym y x)

/-- The symmetric form of the marginal identity: integrating the joint density over the first
coordinate gives the Student-t density at the second coordinate. -/
private lemma setIntegral_fst_studentTPairPDF (hρ : |ρ| < 1) (hν : 0 < ν) (y : ℝ) :
    ∫ x, studentTPairPDF ρ ν (x, y) = studentTPDFReal ν y := by
  have hsym : ∀ x y : ℝ, studentTPairPDF ρ ν (x, y) = studentTPairPDF ρ ν (y, x) := by
    intro x y
    rw [show studentTPairPDF ρ ν (x, y)
          = studentTPairKernel ρ ν (x, y) / (2 * π * √(1 - ρ ^ 2)) from rfl,
      show studentTPairPDF ρ ν (y, x)
          = studentTPairKernel ρ ν (y, x) / (2 * π * √(1 - ρ ^ 2)) from rfl]
    unfold studentTPairKernel
    dsimp only
    congr 2
    ring
  rw [← integral_congr_ae (ae_of_all _ fun x ↦ (hsym y x))]
  exact setIntegral_snd_studentTPairPDF hρ hν y

/-- **The margins of the bivariate Student-t law are the Student-t laws**: pushing
`studentTPair ρ ν` forward along either coordinate gives `t_ν`. -/
private theorem studentTPair_map_fst (hρ : |ρ| < 1) (hν : 0 < ν) :
    (studentTPair ρ ν).map Prod.fst = studentT ν := by
  refine Measure.ext fun s hs ↦ ?_
  rw [studentTPair,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ,
    Measure.map_apply (f := Prod.fst) measurable_fst hs, ← Set.prod_univ,
    withDensity_apply _ (hs.prod MeasurableSet.univ),
    setLIntegral_prod (fun p ↦ ENNReal.ofReal (studentTPairPDF ρ ν p))
      (((measurable_studentTPairPDF ρ ν).ennreal_ofReal).aemeasurable.restrict),
    Measure.restrict_univ]
  refine Eq.trans
    (b := ∫⁻ x in s, ENNReal.ofReal (studentTPDFReal ν x))
    (setLIntegral_congr_fun hs (fun x _ ↦ ?_)) ?_
  · rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_slice_studentTPairPDF hρ hν x)
      (ae_of_all _ fun y ↦ (studentTPairPDF_pos hρ hν (x, y)).le)]
    exact congrArg ENNReal.ofReal (setIntegral_snd_studentTPairPDF hρ hν x)
  · rw [studentT, withDensity_apply _ hs]
    simp only [studentTPDF]

private theorem studentTPair_map_snd (hρ : |ρ| < 1) (hν : 0 < ν) :
    (studentTPair ρ ν).map Prod.snd = studentT ν := by
  refine Measure.ext fun s hs ↦ ?_
  rw [studentTPair,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ,
    Measure.map_apply (f := Prod.snd) measurable_snd hs, ← Set.univ_prod,
    withDensity_apply _ (MeasurableSet.univ.prod hs),
    setLIntegral_prod_symm (fun p ↦ ENNReal.ofReal (studentTPairPDF ρ ν p))
      (((measurable_studentTPairPDF ρ ν).ennreal_ofReal).aemeasurable.restrict),
    Measure.restrict_univ]
  refine Eq.trans
    (b := ∫⁻ x in s, ENNReal.ofReal (studentTPDFReal ν x))
    (setLIntegral_congr_fun hs (fun x _ ↦ ?_)) ?_
  · rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_slice_fst_studentTPairPDF hρ hν x)
      (ae_of_all _ fun x' ↦ (studentTPairPDF_pos hρ hν (x', x)).le)]
    exact congrArg ENNReal.ofReal (setIntegral_fst_studentTPairPDF hρ hν x)
  · rw [studentT, withDensity_apply _ hs]
    simp only [studentTPDF]

/-! ### The Student-t copula -/

/-- The **Student-t copula** with correlation `ρ ∈ (−1, 1)` and `ν > 0` degrees of freedom:
the copula of the bivariate Student-t law `studentTPair ρ ν`. -/
noncomputable def studentTCopula (ρ ν : ℝ) : Measure (Fin 2 → ℝ) :=
  copulaOf (fun p : ℝ × ℝ ↦ ![p.1, p.2]) (studentTPair ρ ν)

/-- The coordinate laws of the copula's underlying vector are the Student-t laws. -/
private lemma studentTPair_map_pair (hρ : |ρ| < 1) (hν : 0 < ν) (i : Fin 2) :
    (studentTPair ρ ν).map (fun p : ℝ × ℝ ↦ ![p.1, p.2] i) = studentT ν := by
  fin_cases i
  · change Measure.map Prod.fst (studentTPair ρ ν) = studentT ν
    exact studentTPair_map_fst hρ hν
  · change Measure.map Prod.snd (studentTPair ρ ν) = studentT ν
    exact studentTPair_map_snd hρ hν

/-- **The Student-t copula is a copula** for every `ρ ∈ (−1, 1)` and `ν > 0`. -/
theorem isCopula_studentTCopula (hρ : |ρ| < 1) (hν : 0 < ν) :
    IsCopula (studentTCopula ρ ν) := by
  have := isProbabilityMeasure_studentTPair hρ hν
  have := isProbabilityMeasure_studentT hν
  exact isCopula_copulaOf (by fun_prop : AEMeasurable (fun p : ℝ × ℝ ↦ ![p.1, p.2])
    (studentTPair ρ ν)) (fun i ↦ by
    rw [studentTPair_map_pair hρ hν i]
    exact continuous_cdf)

/-- **Distribution function of the Student-t copula**: on `(0, 1)²`,
`C(u, v) = Θ₂(t_ν⁻¹(u), t_ν⁻¹(v))` — the joint Student-t probability at the quantiles. -/
theorem studentTCopula_real_Iic (hρ : |ρ| < 1) (hν : 0 < ν) {u v : ℝ} (hu : u ∈ Ioo 0 1)
    (hv : v ∈ Ioo 0 1) :
    (studentTCopula ρ ν).real (Iic ![u, v])
      = (studentTPair ρ ν).real {p : ℝ × ℝ | p.1 ≤ quantile (studentT ν) u
          ∧ p.2 ≤ quantile (studentT ν) v} := by
  have := isProbabilityMeasure_studentTPair hρ hν
  unfold studentTCopula
  have hmeas : AEMeasurable (fun p : ℝ × ℝ ↦ ![p.1, p.2]) (studentTPair ρ ν) :=
    (by fun_prop : Measurable _).aemeasurable
  have hF : ∀ i, Continuous
      (cdf ((studentTPair ρ ν).map fun p : ℝ × ℝ ↦ ![p.1, p.2] i)) := fun i ↦ by
    have := isProbabilityMeasure_studentT hν
    rw [studentTPair_map_pair hρ hν i]
    exact continuous_cdf
  have hvec : (fun i : Fin 2 ↦ cdf ((studentTPair ρ ν).map
          (fun p : ℝ × ℝ ↦ ![p.1, p.2] i)) (quantile (studentT ν) (![u, v] i))) = ![u, v] := by
    have := isProbabilityMeasure_studentT hν
    funext i
    rw [studentTPair_map_pair hρ hν i]
    fin_cases i
    · exact cdf_quantile continuous_cdf hu
    · exact cdf_quantile continuous_cdf hv
  rw [← hvec, ← measureReal_le_eq_copulaOf hmeas hF
    (fun i ↦ quantile (studentT ν) (![u, v] i))]
  congr 1
  ext p
  simp [Pi.le_def, Fin.forall_fin_two]

/-! ### The conditional exceedance and positive tail dependence -/

/-- Substitution over a tail: `∫ h(x − d) on Ioi a = ∫ h on Ioi (a − d)`. -/
lemma setIntegral_Ioi_comp_sub_vol (h : ℝ → ℝ) (a d : ℝ) :
    ∫ x in Ioi a, h (x - d) = ∫ z in Ioi (a - d), h z := by
  have hs : MeasurableSet (Ioi (a - d)) := measurableSet_Ioi
  calc ∫ x in Ioi a, h (x - d)
      = ∫ x : ℝ, (Ioi (a - d)).indicator h (x - d) := by
        rw [← integral_indicator (f := fun x : ℝ ↦ h (x - d))
          (show MeasurableSet (Ioi a) from measurableSet_Ioi)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        by_cases hx : x ∈ Ioi a
        · have hx' : x - d ∈ Ioi (a - d) := by simpa [mem_Ioi] using hx
          rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
        · have hx' : x - d ∉ Ioi (a - d) := by simpa [mem_Ioi] using hx
          simp [hx, hx']
    _ = ∫ x : ℝ, (Ioi (a - d)).indicator h (x + -d) := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); congr 1
    _ = ∫ z in Ioi (a - d), h z := by
        conv_lhs => rw [show (fun x : ℝ ↦ (Ioi (a - d)).indicator h (x + -d))
            = fun x ↦ (Ioi (a - d)).indicator h ((-d) + x) from by
          funext x; congr 1; ring]
        rw [integral_add_left_eq_self (f := (Ioi (a - d)).indicator h) (-d),
          integral_indicator (f := h) (show MeasurableSet (Ioi (a - d)) from measurableSet_Ioi)]

/-- **The conditional tail of the bivariate Student-t kernel**: integrating the kernel along a
horizontal half-line gives the marginal kernel factor times the tail of the unscaled
`(1 + u²)^(-(ν+2)/2)` kernel at the standardized argument `(x − ρy)/√((1−ρ²)(ν+y²))`
(Embrechts–McNeil–Straumann §4.4; Bagaria ch. 18, Thm 18.4). -/
private lemma setIntegral_Ioi_kernel (hρ : |ρ| < 1) (hν : 0 < ν) (x y : ℝ) :
    ∫ s in Ioi x, studentTPairKernel ρ ν (s, y)
      = √(ν * (1 - ρ ^ 2)) * (1 + y ^ 2 / ν) ^ (-(ν + 1) / 2)
        * (∫ u in Ioi ((x - ρ * y) / √((1 - ρ ^ 2) * (ν + y ^ 2))),
          (1 + u ^ 2) ^ (-(ν + 2) / 2)) := by
  set A := 1 + y ^ 2 / ν with hAdef
  have hApos : 0 < A := by
    rw [hAdef]; positivity
  have hBpos : 0 < ν * (1 - ρ ^ 2) := mul_pos hν (one_sub_sq_pos hρ)
  have hBsq : 0 ≤ ν * (1 - ρ ^ 2) := hBpos.le
  have hBnu : ν * (1 - ρ ^ 2) ≠ 0 := hBpos.ne'
  have hsqrtB : 0 < √(ν * (1 - ρ ^ 2)) := sqrt_pos.2 hBpos
  have hsqrtA : 0 < √A := sqrt_pos.2 hApos
  have hmerge : A ^ (-(ν + 2) / 2) * √A = A ^ (-(ν + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hApos]
    congr 1
    ring
  have hBA : ν * (1 - ρ ^ 2) * A = (1 - ρ ^ 2) * (ν + y ^ 2) := by
    rw [hAdef]
    field_simp
  calc ∫ s in Ioi x, studentTPairKernel ρ ν (s, y)
      = (∫ s in Ioi x, (A + ((s - ρ * y) / √(ν * (1 - ρ ^ 2))) ^ 2) ^ (-(ν + 2) / 2)) := by
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        unfold studentTPairKernel
        dsimp only
        rw [hAdef,
          show 1 + (s ^ 2 - 2 * ρ * s * y + y ^ 2) / (ν * (1 - ρ ^ 2))
              = (1 + y ^ 2 / ν) + (s - ρ * y) ^ 2 / (ν * (1 - ρ ^ 2)) from by
            have hν' : (ν : ℝ) ≠ 0 := hν.ne'
            have h1 : (1:ℝ) - ρ ^ 2 ≠ 0 := (one_sub_sq_pos hρ).ne'
            field_simp [hν', h1]
            ring,
          div_pow, sq_sqrt hBsq]
    _ = √(ν * (1 - ρ ^ 2)) * A ^ (-(ν + 1) / 2)
          * (∫ u in Ioi ((x - ρ * y) / √((1 - ρ ^ 2) * (ν + y ^ 2))),
            (1 + u ^ 2) ^ (-(ν + 2) / 2)) := by
      rw [setIntegral_Ioi_comp_sub_vol
        (fun w : ℝ ↦ (A + (w / √(ν * (1 - ρ ^ 2))) ^ 2) ^ (-(ν + 2) / 2)) x (ρ * y)]
      rw [show (fun s : ℝ ↦ (A + (s / √(ν * (1 - ρ ^ 2))) ^ 2) ^ (-(ν + 2) / 2))
          = fun s ↦ (A + ((1 / √(ν * (1 - ρ ^ 2))) * s) ^ 2) ^ (-(ν + 2) / 2) from by
        funext s
        rw [div_eq_inv_mul, inv_eq_one_div]]
      rw [integral_comp_mul_left_Ioi (fun z : ℝ ↦ (A + z ^ 2) ^ (-(ν + 2) / 2))
        (x - ρ * y) (div_pos one_pos hsqrtB), smul_eq_mul]
      rw [integral_congr_ae (ae_of_all _ fun z ↦ by
        rw [show A + z ^ 2 = A * (1 + (z / √A) ^ 2) from by
          rw [div_pow, sq_sqrt hApos.le]; field_simp,
          Real.mul_rpow hApos.le (by positivity : 0 ≤ (1:ℝ) + (z / √A) ^ 2)])]
      rw [integral_const_mul (A ^ (-(ν + 2) / 2))
        (fun z : ℝ ↦ (1 + (z / √A) ^ 2) ^ (-(ν + 2) / 2)),
        show (fun s : ℝ ↦ (1 + (s / √A) ^ 2) ^ (-(ν + 2) / 2))
            = fun s ↦ (1 + ((1 / √A) * s) ^ 2) ^ (-(ν + 2) / 2) from by
          funext s
          rw [div_eq_inv_mul, inv_eq_one_div],
        integral_comp_mul_left_Ioi (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(ν + 2) / 2))
          ((1 / √(ν * (1 - ρ ^ 2))) * (x - ρ * y)) (div_pos one_pos hsqrtA)]
      rw [smul_eq_mul]
      rw [show ((1 / √A) * ((1 / √(ν * (1 - ρ ^ 2))) * (x - ρ * y)) : ℝ)
          = (x - ρ * y) / √((1 - ρ ^ 2) * (ν + y ^ 2)) from by
        have hsqrt1 : (√(ν + y ^ 2) : ℝ) = √ν * √A := by
          rw [← Real.sqrt_mul hν.le A, show (ν * A : ℝ) = ν + y ^ 2 from by
            rw [hAdef]; field_simp]
        have hsqrt2 : (√((1 - ρ ^ 2) * (ν + y ^ 2)) : ℝ) = √(1 - ρ ^ 2) * (√ν * √A) := by
          rw [Real.sqrt_mul (one_sub_sq_pos hρ).le (ν + y ^ 2), hsqrt1]
        have hsqrt3 : (√(ν * (1 - ρ ^ 2)) : ℝ) = √ν * √(1 - ρ ^ 2) :=
          Real.sqrt_mul hν.le (1 - ρ ^ 2)
        have hν' : (ν : ℝ) ≠ 0 := hν.ne'
        have hA' : A ≠ 0 := hApos.ne'
        rw [hsqrt2, hsqrt3]
        field_simp [hBnu, hν', hA']]
      rw [show ((1 / √(ν * (1 - ρ ^ 2)))⁻¹ : ℝ) = √(ν * (1 - ρ ^ 2)) from by
        field_simp,
        show ((1 / √A)⁻¹ : ℝ) = √A from by field_simp]
      rw [← mul_assoc (A ^ (-(ν + 2) / 2)) √A (∫ u in Ioi
        ((x - ρ * y) / √((1 - ρ ^ 2) * (ν + y ^ 2))), (1 + u ^ 2) ^ (-(ν + 2) / 2)), hmerge]
      exact (mul_assoc (√(ν * (1 - ρ ^ 2))) (A ^ (-(ν + 1) / 2)) _).symm

end MathFinLib

