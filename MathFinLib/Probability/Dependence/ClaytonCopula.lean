/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Dependence.CopulaFamilies

/-!
# The Clayton copula is a copula

For `θ > 0` the Clayton copula function `claytonCopulaFun θ` of
`Probability/Dependence/CopulaFamilies.lean` is the distribution function of a copula
(McNeil–Frey–Embrechts, Chapter 7). The copula is built by the conditional distribution method.
Take two independent uniforms `(x, y)` on `(0, 1)` and set

`t(x, y) = ((y · x^{θ+1})^{−θ/(θ+1)} + 1 − x^{−θ})^{−1/θ}`,

the value at which the conditional distribution function of the second coordinate given the first,

`G(x, w) = x^{−θ−1} (x^{−θ} + w^{−θ} − 1)^{−1−1/θ}`,

equals `y`: `G(x, t(x, y)) = y`. Then `claytonCopula θ`, the law of `![x, t(x, y)]`, has both
margins uniform on `(0, 1)` (`isCopula_claytonCopula`), and its distribution function is
`claytonCopulaFun θ` on the nondegenerate square (`claytonCopula_real_Iic`): the rectangle mass is
the iterated integral `∫₀^u G(x, w) dx`, and `claytonCopulaFun θ · w` is a primitive of `G(·, w)`
with limit `0` at the origin. At `(0, v)` with `0 < v < 1` the bare closed form carries a
positive value instead of the copula value `0` (`claytonCopulaFun_zero_coord` in
`CopulaFamilies.lean`), which is why the agreement is stated on `(0, 1]²` and not on `[0, 1]²`.

## Main definitions

* `claytonCondInv θ x y`: the inverse of the Clayton conditional distribution function.
* `claytonCopula θ`: the Clayton copula as a measure on `Fin 2 → ℝ`, the law of the pair built
  from two independent uniforms by the inverse conditional map above.

## Main results

* `isCopula_claytonCopula`: `claytonCopula θ` is a copula for `θ > 0`.
* `claytonCopula_real_Iic`: its distribution function agrees with `claytonCopulaFun θ` on
  `(0, 1]²`.
* `exists_isCopula_claytonCopulaFun`: some copula has distribution function `claytonCopulaFun θ`
  on `(0, 1]²`.

## References

* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques and
  Tools*][McNeilFreyEmbrechts], Chapter 7 (Archimedean copulas)
* [R. B. Nelsen, *An Introduction to Copulas*][Nelsen2006], Table 4.1, family (4.2.1)

Neither book was opened for this module. The family, its number in Nelsen's table (first edition)
and the conditional distribution method were read in his lecture notes *Dependence Modeling with
Archimedean Copulas*. The proof is the file's own.

## Tags

Clayton copula, Archimedean copula, copula family, dependence modelling, MSC 62H05, MSC 91G70
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

/-! ### The inverse conditional map -/

/-- The inverse of the Clayton conditional distribution function: for `0 < x`, `0 < y ≤ 1` and
`θ > 0`,
`t(x, y) = ((y · x^{θ+1})^{−θ/(θ+1)} + 1 − x^{−θ})^{−1/θ}`
is the unique `s ∈ (0, 1]` with `G(x, s) = y`, where `G(x, w) = x^{−θ−1} (x^{−θ} + w^{−θ} −
1)^{−1−1/θ}` is the conditional distribution function of the second Clayton coordinate given the
first. The law of `![x, t(x, y)]` under two independent uniforms is the Clayton copula
(`claytonCopula`). Values off `(0, 1]²` are junk: the bases of the real powers may be nonpositive
there. -/
noncomputable def claytonCondInv (θ x y : ℝ) : ℝ :=
  ((y * x ^ (θ + 1)) ^ (-θ / (θ + 1)) + 1 - x ^ (-θ)) ^ (-1 / θ)

/-- The Clayton conditional distribution function of the second coordinate given the first:
for `x, w > 0`, `G(x, w) = x^{−θ−1} (x^{−θ} + w^{−θ} − 1)^{−1−1/θ}`. -/
private noncomputable def claytonCondCdf (θ x w : ℝ) : ℝ :=
  x ^ (-θ - 1) * (x ^ (-θ) + w ^ (-θ) - 1) ^ (-1 / θ - 1)

/-- The **Clayton copula** as a measure on `Fin 2 → ℝ`: the law of `![x, t(x, y)]` for two
independent uniforms `(x, y)` on `(0, 1)`, where `t = claytonCondInv θ` is the inverse of the
Clayton conditional distribution function. It is a copula for `θ > 0` (`isCopula_claytonCopula`),
and its distribution function is `claytonCopulaFun θ` on `(0, 1]²` (`claytonCopula_real_Iic`).
The construction covers `θ > 0`; the `θ ≤ 0` regime is outside its scope. -/
noncomputable def claytonCopula (θ : ℝ) : Measure (Fin 2 → ℝ) :=
  ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))).map
    fun p : ℝ × ℝ ↦ ![p.1, claytonCondInv θ p.1 p.2]

variable {θ : ℝ}

/-! ### Pointwise facts about the conditional functions -/

/-- The base of `claytonCondInv θ x y` is at least `1`: `y ≤ 1` makes the `y`-power at least `1`,
which dominates the `−x^{−θ}` term. -/
lemma one_le_claytonCondInv_base (hθ : 0 < θ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hy1 : y ≤ 1) : 1 ≤ (y * x ^ (θ + 1)) ^ (-θ / (θ + 1)) + 1 - x ^ (-θ) := by
  have hθ1 : 0 < θ + 1 := by linarith
  have h1 : 1 ≤ y ^ (-θ / (θ + 1)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy hy1
      (div_nonpos_of_nonpos_of_nonneg (by linarith : -(θ : ℝ) ≤ 0) hθ1.le)
  have h2 : (y * x ^ (θ + 1)) ^ (-θ / (θ + 1)) = y ^ (-θ / (θ + 1)) * x ^ (-θ) := by
    rw [Real.mul_rpow hy.le (by positivity)]
    rw [← Real.rpow_mul hx.le (θ + 1) (-θ / (θ + 1))]
    congr 1
    field_simp
  have h3 : x ^ (-θ) ≤ y ^ (-θ / (θ + 1)) * x ^ (-θ) := by
    calc x ^ (-θ) = 1 * x ^ (-θ) := by ring
      _ ≤ y ^ (-θ / (θ + 1)) * x ^ (-θ) := mul_le_mul_of_nonneg_right h1 (by positivity)
  rw [h2]
  linarith [h3, Real.rpow_pos_of_pos hx (-θ)]

/-- On `(0, 1]²` with `θ > 0` the inverse conditional map lands in `(0, 1]`. -/
private lemma claytonCondInv_mem_Ioc_one (hθ : 0 < θ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hy1 : y ≤ 1) : claytonCondInv θ x y ∈ Ioc (0 : ℝ) 1 := by
  have hq : (-1 / θ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hθ.le
  have hb : 0 < (y * x ^ (θ + 1)) ^ (-θ / (θ + 1)) + 1 - x ^ (-θ) :=
    lt_of_lt_of_le zero_lt_one (one_le_claytonCondInv_base hθ hx hy hy1)
  have hb1 : 1 ≤ (y * x ^ (θ + 1)) ^ (-θ / (θ + 1)) + 1 - x ^ (-θ) :=
    one_le_claytonCondInv_base hθ hx hy hy1
  have hle : claytonCondInv θ x y ≤ (1 : ℝ) ^ (-1 / θ) :=
    Real.rpow_le_rpow_of_nonpos one_pos hb1 hq
  rw [Real.one_rpow] at hle
  exact ⟨Real.rpow_pos_of_pos hb (-1 / θ), hle⟩

/-- `G(x, w) ≤ 1` for `x > 0` and `0 < w ≤ 1`: the conditional distribution function is one at
`w = 1` and below it otherwise. -/
private lemma claytonCondCdf_le_one (hθ : 0 < θ) {x w : ℝ} (hx : 0 < x) (hw : 0 < w)
    (hw1 : w ≤ 1) : claytonCondCdf θ x w ≤ 1 := by
  have hq : (-1 / θ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hθ.le
  have h1 : 1 ≤ w ^ (-θ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw hw1 (by linarith)
  have h2 : 0 < x ^ (-θ) := Real.rpow_pos_of_pos hx (-θ)
  have hmono : (x ^ (-θ) + w ^ (-θ) - 1) ^ (-1 / θ - 1) ≤ (x ^ (-θ)) ^ (-1 / θ - 1) :=
    Real.rpow_le_rpow_of_nonpos h2 (by linarith) (by linarith [hq])
  rw [claytonCondCdf]
  refine le_trans (mul_le_mul_of_nonneg_left hmono (Real.rpow_pos_of_pos hx (-θ - 1)).le) ?_
  rw [← Real.rpow_mul hx.le (-θ) (-1 / θ - 1), show (-θ) * (-1 / θ - 1) = 1 + θ from by
    field_simp; ring]
  rw [← Real.rpow_add hx (-θ - 1) (1 + θ), show -θ - 1 + (1 + θ) = 0 from by ring,
    Real.rpow_zero]

/-- `G(x, ·)` is increasing on `(0, 1]`: `claytonCondCdf θ x a ≤ claytonCondCdf θ x b` for
`0 < a ≤ b ≤ 1`. -/
private lemma claytonCondCdf_le_claytonCondCdf (hθ : 0 < θ) {x a b : ℝ} (hx : 0 < x) (ha : 0 < a)
    (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1) (hab : a ≤ b) :
    claytonCondCdf θ x a ≤ claytonCondCdf θ x b := by
  have hq : (-1 / θ - 1) < 0 :=
    by linarith [div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hθ.le]
  have h1a : 1 ≤ a ^ (-θ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ha ha1 (by linarith : -(θ : ℝ) ≤ 0)
  have h1b : 1 ≤ b ^ (-θ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb1 (by linarith : -(θ : ℝ) ≤ 0)
  have hposA : 0 < x ^ (-θ) + a ^ (-θ) - 1 := by
    linarith [h1a, Real.rpow_pos_of_pos hx (-θ)]
  have hposB : 0 < x ^ (-θ) + b ^ (-θ) - 1 := by
    linarith [h1b, Real.rpow_pos_of_pos hx (-θ)]
  have hba : x ^ (-θ) + b ^ (-θ) - 1 ≤ x ^ (-θ) + a ^ (-θ) - 1 := by
    linarith [(Real.rpow_le_rpow_iff_of_neg hb ha (by linarith : -(θ : ℝ) < 0)).2 hab]
  rw [claytonCondCdf, claytonCondCdf]
  exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_iff_of_neg hposA hposB hq).2 hba)
    (Real.rpow_pos_of_pos hx (-θ - 1)).le

/-- `G(x, ·)` is strictly increasing on `(0, 1]`: `claytonCondCdf θ x a < claytonCondCdf θ x b`
for `0 < a < b ≤ 1`. -/
private lemma claytonCondCdf_lt_claytonCondCdf (hθ : 0 < θ) {x a b : ℝ} (hx : 0 < x) (ha : 0 < a)
    (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1) (hab : a < b) :
    claytonCondCdf θ x a < claytonCondCdf θ x b := by
  have hq : (-1 / θ - 1) < 0 :=
    by linarith [div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hθ.le]
  have h1a : 1 ≤ a ^ (-θ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ha ha1 (by linarith : -(θ : ℝ) ≤ 0)
  have h1b : 1 ≤ b ^ (-θ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb1 (by linarith : -(θ : ℝ) ≤ 0)
  have hposA : 0 < x ^ (-θ) + a ^ (-θ) - 1 := by
    linarith [h1a, Real.rpow_pos_of_pos hx (-θ)]
  have hposB : 0 < x ^ (-θ) + b ^ (-θ) - 1 := by
    linarith [h1b, Real.rpow_pos_of_pos hx (-θ)]
  have hba : x ^ (-θ) + b ^ (-θ) - 1 < x ^ (-θ) + a ^ (-θ) - 1 := by
    linarith [(Real.rpow_lt_rpow_iff_of_neg hb ha (by linarith : -(θ : ℝ) < 0)).2 hab]
  rw [claytonCondCdf, claytonCondCdf]
  exact mul_lt_mul_of_pos_left ((Real.rpow_lt_rpow_iff_of_neg hposA hposB hq).2 hba)
    (Real.rpow_pos_of_pos hx (-θ - 1))

/-- The inverse conditional map inverts the conditional distribution function: for `0 < x`,
`0 < y ≤ 1`, `G(x, t(x, y)) = y`. -/
private lemma claytonCondCdf_claytonCondInv (hθ : 0 < θ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hy1 : y ≤ 1) : claytonCondCdf θ x (claytonCondInv θ x y) = y := by
  have hθ1 : 0 < θ + 1 := by linarith
  set s : ℝ := claytonCondInv θ x y with hs_def
  have hb : 1 ≤ (y * x ^ (θ + 1)) ^ (-θ / (θ + 1)) + 1 - x ^ (-θ) :=
    one_le_claytonCondInv_base hθ hx hy hy1
  have hs0 : 0 ≤ s := (claytonCondInv_mem_Ioc_one hθ hx hy hy1).1.le
  have hsθ : s ^ (-θ) = (y * x ^ (θ + 1)) ^ (-θ / (θ + 1)) + 1 - x ^ (-θ) := by
    rw [hs_def]
    unfold claytonCondInv
    rw [← Real.rpow_mul (le_trans zero_le_one hb) (-1 / θ) (-θ),
      show (-1 / θ) * (-θ) = 1 by field_simp, Real.rpow_one]
  have hxθ : 0 < x ^ (-θ) := Real.rpow_pos_of_pos hx (-θ)
  have hbase : 0 < (y * x ^ (θ + 1)) ^ (-θ / (θ + 1)) := by linarith
  rw [claytonCondCdf, hsθ, show x ^ (-θ) + ((y * x ^ (θ + 1)) ^ (-θ / (θ + 1)) + 1 - x ^ (-θ)) - 1
      = (y * x ^ (θ + 1)) ^ (-θ / (θ + 1)) by linarith]
  rw [← Real.rpow_mul (by positivity : 0 ≤ y * x ^ (θ + 1)) (-θ / (θ + 1)) (-1 / θ - 1),
    show (-θ / (θ + 1)) * (-1 / θ - 1) = 1 by field_simp; ring, Real.rpow_one]
  rw [show x ^ (-θ - 1) * (y * x ^ (θ + 1)) = y * (x ^ (-θ - 1) * x ^ (θ + 1)) from by ring,
    ← Real.rpow_add hx (-θ - 1) (θ + 1), show -θ - 1 + (θ + 1) = 0 from by ring,
    Real.rpow_zero, mul_one]

/-- The inverse conditional map respects the conditional distribution function:
`t(x, y) ≤ w ↔ y ≤ G(x, w)` for `0 < x`, `0 < y ≤ 1`, `0 < w ≤ 1`. -/
private lemma claytonCondInv_le_iff (hθ : 0 < θ) {x y w : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hy1 : y ≤ 1) (hw : 0 < w) (hw1 : w ≤ 1) :
    claytonCondInv θ x y ≤ w ↔ y ≤ claytonCondCdf θ x w := by
  have hcond : claytonCondCdf θ x (claytonCondInv θ x y) = y :=
    claytonCondCdf_claytonCondInv hθ hx hy hy1
  have hmem := claytonCondInv_mem_Ioc_one hθ hx hy hy1
  constructor
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · calc y = claytonCondCdf θ x (claytonCondInv θ x y) := hcond.symm
        _ ≤ claytonCondCdf θ x w :=
            claytonCondCdf_le_claytonCondCdf hθ hx hmem.1 hmem.2 hw hw1 hle
    · linarith [hcond]
  · intro hle
    by_contra hcon
    have hcon' : w < claytonCondInv θ x y := not_le.1 hcon
    have hgt := claytonCondCdf_lt_claytonCondCdf hθ hx hw hw1 hmem.1 hmem.2 hcon'
    linarith [hcond ▸ hgt]

/-! ### The conditional function as a derivative, and its zero limit -/

/-- `G(·, w)` is continuous away from the origin. -/
private lemma continuousOn_claytonCondCdf_fst (hθ : 0 < θ) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    ContinuousOn (fun x ↦ claytonCondCdf θ x w) (Ioi (0 : ℝ)) := by
  have h1w : 1 ≤ w ^ (-θ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw hw1
    (by linarith : -(θ : ℝ) ≤ 0)
  have hpow : ContinuousOn (fun x ↦ x ^ (-θ - 1)) (Ioi (0 : ℝ)) :=
    continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)
  have hs : ContinuousOn (fun x ↦ x ^ (-θ) + w ^ (-θ) - 1) (Ioi (0 : ℝ)) := by
    refine ContinuousOn.add (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx))
      continuousOn_const |>.sub continuousOn_const
  refine hpow.mul (hs.rpow_const fun x hx ↦ Or.inl ?_)
  have hx : 0 < x := hx
  have h2x : 0 < x ^ (-θ) + w ^ (-θ) - 1 := by
    have h3 : 0 < x ^ (-θ) := Real.rpow_pos_of_pos hx (-θ)
    linarith
  exact ne_of_gt h2x

/-- For fixed `w ∈ (0, 1]`, `claytonCopulaFun θ · w` has derivative `G(·, w)`: it is a primitive
of the conditional distribution function. -/
private lemma hasDerivAt_claytonCopulaFun_fst (hθ : 0 < θ) {w x : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hx : 0 < x) : HasDerivAt (fun z ↦ claytonCopulaFun θ z w) (claytonCondCdf θ x w) x := by
  set s : ℝ → ℝ := fun z ↦ z ^ (-θ) + w ^ (-θ) - 1 with hs_def
  have h1w : 1 ≤ w ^ (-θ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw hw1 (by linarith : -(θ : ℝ) ≤ 0)
  have hsx : 0 < s x := by
    have h2 : 0 < x ^ (-θ) := Real.rpow_pos_of_pos hx (-θ)
    simp only [hs_def]
    linarith
  have hS : HasDerivAt s (-θ * x ^ (-θ - 1)) x := by
    have h := Real.hasDerivAt_rpow_const (p := -θ) (Or.inl hx.ne')
    simpa [hs_def] using (h.add (hasDerivAt_const x (w ^ (-θ)))).sub_const 1
  have houter := Real.hasDerivAt_rpow_const (p := -1 / θ) (Or.inl (ne_of_gt hsx))
  have hval : (-1 / θ * (s x) ^ (-1 / θ - 1)) * (-θ * x ^ (-θ - 1))
      = x ^ (-θ - 1) * (s x) ^ (-1 / θ - 1) := by
    field_simp
  rw [show (fun z ↦ claytonCopulaFun θ z w) = fun z ↦ (s z) ^ (-1 / θ) from rfl,
    show claytonCondCdf θ x w = x ^ (-θ - 1) * (s x) ^ (-1 / θ - 1) from rfl, ← hval]
  exact houter.comp x hS

/-- For fixed `w ∈ (0, 1]` the primitive `claytonCopulaFun θ · w` tends to `0` at the origin. -/
private lemma tendsto_claytonCopulaFun_fst_zero (hθ : 0 < θ) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    Tendsto (fun z ↦ claytonCopulaFun θ z w) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun z : ℝ ↦ z ^ (-θ)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith)
  have h1w : 1 ≤ w ^ (-θ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw hw1 (by linarith : -(θ : ℝ) ≤ 0)
  have hmono : Tendsto (fun z ↦ z ^ (-θ) + w ^ (-θ) - 1) (𝓝[>] 0) atTop :=
    tendsto_atTop_mono (fun z ↦ by linarith) hpow
  have hcomp : Tendsto (fun z ↦ (z ^ (-θ) + w ^ (-θ) - 1) ^ (-(1 / θ))) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_neg_atTop (div_pos zero_lt_one hθ)).comp hmono
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z _
  simp only [claytonCopulaFun, neg_div]

/-- The rectangle mass of the conditional function over `(0, u]` is the primitive evaluated at the
endpoint: `∫₀^u G(x, w) dx = C_θ(u, w)`. -/
private lemma intervalIntegral_claytonCondCdf (hθ : 0 < θ) {u w : ℝ} (hu : 0 < u) (hw : 0 < w)
    (hw1 : w ≤ 1) : ∫ x in (0 : ℝ)..u, claytonCondCdf θ x w = claytonCopulaFun θ u w := by
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) u, HasDerivAt (fun z ↦ claytonCopulaFun θ z w)
      (claytonCondCdf θ x w) x := fun x hx ↦ hasDerivAt_claytonCopulaFun_fst hθ hw hw1 hx.1
  have hcont := continuousOn_claytonCondCdf_fst hθ hw hw1
  have hint : IntervalIntegrable (fun x ↦ claytonCondCdf θ x w) volume (0 : ℝ) u := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le]
    have hmeas : AEStronglyMeasurable (fun x ↦ claytonCondCdf θ x w)
        (volume.restrict (Ioc (0 : ℝ) u)) :=
      ((hcont.mono Ioc_subset_Ioi_self).aemeasurable measurableSet_Ioc).aestronglyMeasurable
    refine IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) hmeas 1 ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
    have hx : 0 < x := hx.1
    have hle := claytonCondCdf_le_one hθ hx hw hw1
    have h1w : 1 ≤ w ^ (-θ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw hw1
      (by linarith : -(θ : ℝ) ≤ 0)
    have hpos : 0 ≤ claytonCondCdf θ x w := by
      unfold claytonCondCdf
      exact mul_nonneg (Real.rpow_pos_of_pos hx (-θ - 1)).le
        (Real.rpow_pos_of_pos
          (by linarith [Real.rpow_pos_of_pos hx (-θ), h1w]) (-1 / θ - 1)).le
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    exact hle
  have hb : Tendsto (fun z ↦ claytonCopulaFun θ z w) (𝓝[<] u) (𝓝 (claytonCopulaFun θ u w)) := by
    have h1w : 1 ≤ w ^ (-θ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw hw1
      (by linarith : -(θ : ℝ) ≤ 0)
    have hne : (u ^ (-θ) + w ^ (-θ) - 1) ≠ 0 := by
      have h3 : 0 < u ^ (-θ) + w ^ (-θ) - 1 := by
        linarith [Real.rpow_pos_of_pos hu (-θ), h1w]
      exact ne_of_gt h3
    have h1 : ContinuousAt (fun z ↦ z ^ (-θ)) u :=
      Real.continuousAt_rpow_const u (-θ) (Or.inl hu.ne')
    have h2 : Tendsto (fun z ↦ z ^ (-θ) + w ^ (-θ) - 1) (𝓝[<] u)
        (𝓝 (u ^ (-θ) + w ^ (-θ) - 1)) :=
      (by
        have h2' : Tendsto (fun z ↦ z ^ (-θ) + w ^ (-θ) - 1) (𝓝 u)
            (𝓝 (u ^ (-θ) + w ^ (-θ) - 1)) := by
          simpa using (h1.add continuousAt_const).tendsto.sub_const 1
        exact h2'.mono_left (nhdsWithin_le_nhds (s := Iio u)))
    exact (Real.continuousAt_rpow_const (u ^ (-θ) + w ^ (-θ) - 1) (-1 / θ)
      (Or.inl hne)).tendsto.comp h2
  have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hu hderiv hint
    (tendsto_claytonCopulaFun_fst_zero hθ hw hw1) hb
  rwa [sub_zero] at hres

/-- `G(·, w)` is nonnegative on the positive quadrant with `w ≤ 1`. -/
private lemma claytonCondCdf_nonneg (hθ : 0 < θ) {x w : ℝ} (hx : 0 < x) (hw : 0 < w)
    (hw1 : w ≤ 1) : 0 ≤ claytonCondCdf θ x w := by
  have hbase : 0 < x ^ (-θ) + w ^ (-θ) - 1 := by
    have h1 : 1 ≤ w ^ (-θ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw hw1
      (by linarith : -(θ : ℝ) ≤ 0)
    linarith [Real.rpow_pos_of_pos hx (-θ)]
  exact mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hbase.le _)

/-! ### The copula law: support facts and measurability -/

/-- Almost every pair of independent uniforms lies in the open unit square. -/
lemma ae_mem_Ioo_prod_uniformIoo :
    ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))),
      p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

/-- The inverse conditional map of the Clayton copula is measurable against the product of two
uniform laws on `(0, 1)`. -/
private lemma aemeasurable_claytonMap (hθ : 0 < θ) :
    AEMeasurable (fun p : ℝ × ℝ ↦ ![p.1, claytonCondInv θ p.1 p.2])
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  classical
  have hs : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ ![p.1, claytonCondInv θ p.1 p.2])
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    have hb1 : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        1 ≤ (p.2 * p.1 ^ (θ + 1)) ^ (-θ / (θ + 1)) + 1 - p.1 ^ (-θ) := fun p hp ↦
      one_le_claytonCondInv_base hθ hp.1.1 hp.2.1 hp.2.2.le
    have hprod : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 * p.1 ^ (θ + 1))
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
      continuousOn_snd.mul (continuousOn_fst.rpow_const fun p hp ↦
        Or.inl (ne_of_gt hp.1.1))
    have hbase : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 * p.1 ^ (θ + 1)) ^ (-θ / (θ + 1)) + 1
        - p.1 ^ (-θ)) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
      refine (hprod.rpow_const fun p hp ↦ Or.inl (ne_of_gt ?_)).add continuousOn_const
        |>.sub (ContinuousOn.rpow_const continuousOn_fst fun p hp ↦
          Or.inl (ne_of_gt hp.1.1))
      have hp1 : 0 < p.1 := hp.1.1
      have hp2 : 0 < p.2 := hp.2.1
      have hpos : 0 < p.2 * p.1 ^ (θ + 1) :=
        mul_pos hp2 (Real.rpow_pos_of_pos hp1 (θ + 1))
      linarith
    refine continuousOn_pi' fun i ↦ ?_
    fin_cases i
    · exact continuousOn_fst
    · exact hbase.rpow_const fun p hp ↦
        Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (hb1 p hp)))
  have h : AEMeasurable (fun p : ℝ × ℝ ↦ ![p.1, claytonCondInv θ p.1 p.2])
      ((Measure.prod volume volume).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :=
    ContinuousOn.aemeasurable hcont hs
  rw [← Measure.prod_restrict (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1)] at h
  exact h

/-! ### The rectangle mass -/

/-- `C_θ(1, w) = w` for `w > 0`: the first coordinate is at its upper end. -/
private lemma claytonCopulaFun_one_left (hθ : 0 < θ) {t : ℝ} (ht : 0 < t) :
    claytonCopulaFun θ 1 t = t := by
  rw [claytonCopulaFun, Real.one_rpow,
    show ((1 : ℝ) + t ^ (-θ) - 1) = t ^ (-θ) from by ring,
    ← Real.rpow_mul ht.le (-θ) (-1 / θ), show (-θ) * (-1 / θ) = 1 from by field_simp,
    Real.rpow_one]

/-- The rectangle mass: for `θ > 0`, `0 < u ≤ 1` and `0 < w ≤ 1`, the pair of independent
uniforms gives the orthant `{x ≤ u, t(x, y) ≤ w}` the mass `claytonCopulaFun θ u w`. The proof
restricts the orthant to the square, reads it as the subgraph of the conditional distribution
function `G(·, w)`, integrates the subgraph by Fubini, and applies the primitive lemma. -/
private theorem claytonCopula_mass (hθ : 0 < θ) {u w : ℝ} (hu : 0 < u) (hu1 : u ≤ 1)
    (hw : 0 < w) (hw1 : w ≤ 1) :
    ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))).real
      {p : ℝ × ℝ | p.1 ≤ u ∧ claytonCondInv θ p.1 p.2 ≤ w} = claytonCopulaFun θ u w := by
  classical
  have hGae : AEMeasurable (fun x ↦ claytonCondCdf θ x w)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ContinuousOn.aemeasurable ((continuousOn_claytonCondCdf_fst hθ hw hw1).mono
      fun x hx ↦ hx.1) measurableSet_Ioo
  obtain ⟨G, hGm, hGeq⟩ := id hGae
  have hint₀ : Integrable ((Iic u).indicator (fun x ↦ claytonCondCdf θ x w))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      ((hGae.indicator measurableSet_Iic).aestronglyMeasurable) 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hxmem
    by_cases hxu : x ∈ Iic u
    · rw [Set.indicator_of_mem hxu, Real.norm_eq_abs,
        abs_of_nonneg (claytonCondCdf_nonneg hθ hxmem.1 hw hw1)]
      exact claytonCondCdf_le_one hθ hxmem.1 hw hw1
    · rw [Set.indicator_of_notMem hxu]
      simp
  have hint₁ : ∀ᵐ x : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      0 ≤ (Iic u).indicator (fun x ↦ claytonCondCdf θ x w) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x (hxmem : x ∈ Ioo (0 : ℝ) 1)
    by_cases hxu : x ∈ Iic u
    · have hIxx : (Iic u).indicator (fun x ↦ claytonCondCdf θ x w) x
          = claytonCondCdf θ x w := Set.indicator_of_mem hxu (fun x ↦ claytonCondCdf θ x w)
      rw [hIxx]
      exact claytonCondCdf_nonneg hθ hxmem.1 hw hw1
    · simp only [Set.indicator_of_notMem hxu]
      exact le_refl 0
  have hI : ∫ x in Iic u, claytonCondCdf θ x w ∂(volume.restrict (Ioo (0 : ℝ) 1))
      = claytonCopulaFun θ u w := by
    rw [setIntegral_uniformIoo_Iic (fun x ↦ claytonCondCdf θ x w) (by linarith) hu1,
      intervalIntegral_claytonCondCdf hθ hu hw hw1]
  have hI0 : 0 ≤ ∫ x in Iic u, claytonCondCdf θ x w ∂(volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [hI]
    refine le_of_lt (Real.rpow_pos_of_pos ?_ (-1 / θ))
    have h1u : 1 ≤ u ^ (-θ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu hu1
      (by linarith : -(θ : ℝ) ≤ 0)
    have h1w' : 1 ≤ w ^ (-θ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw hw1
      (by linarith : -(θ : ℝ) ≤ 0)
    linarith [Real.rpow_pos_of_pos hu (-θ)]
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Iic u ∧ p.2 ∈ Iic (G p.1) ∩ Ioo (0 : ℝ) 1} with hSdef
  have hSm : MeasurableSet S := by
    rw [hSdef]
    exact (measurable_fst measurableSet_Iic).inter
      ((measurableSet_le measurable_snd (hGm.comp measurable_fst)).inter
        (measurable_snd measurableSet_Ioo))
  have hcongr : {p : ℝ × ℝ | p.1 ≤ u ∧ claytonCondInv θ p.1 p.2 ≤ w}
      =ᵐ[(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))] S := by
    filter_upwards [ae_mem_Ioo_prod_uniformIoo,
      Measure.quasiMeasurePreserving_fst.ae hGeq] with p hpSq hpG
    have hx : p.1 ∈ Ioo (0 : ℝ) 1 := hpSq.1
    have hy : p.2 ∈ Ioo (0 : ℝ) 1 := hpSq.2
    constructor
    · rintro ⟨hle, hcdf⟩
      refine ⟨hle, ?_, hy⟩
      rw [← hpG]
      exact (claytonCondInv_le_iff hθ hx.1 hy.1 hy.2.le hw hw1).1 hcdf
    · rintro ⟨hle, hsub, -⟩
      rw [← hpG] at hsub
      refine ⟨hle, ?_⟩
      exact (claytonCondInv_le_iff hθ hx.1 hy.1 hy.2.le hw hw1).2 hsub
  have hnuS : ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) S
      = ENNReal.ofReal
        (∫ x in Iic u, claytonCondCdf θ x w ∂(volume.restrict (Ioo (0 : ℝ) 1))) := by
    have hxc : ∀ x : ℝ, (∫⁻ y : ℝ, S.indicator 1 (x, y)
        ∂(volume.restrict (Ioo (0 : ℝ) 1)))
        = (Iic u).indicator (fun x ↦ (volume.restrict (Ioo (0 : ℝ) 1))
          (Iic (G x) ∩ Ioo (0 : ℝ) 1)) x := by
      intro x
      by_cases hxu : x ∈ Iic u
      · have hxeq : ∀ y : ℝ,
            S.indicator (1 : ℝ × ℝ → ENNReal) (x, y)
              = (Iic (G x) ∩ Ioo (0 : ℝ) 1).indicator (1 : ℝ → ENNReal) y := by
          intro y
          by_cases hyG : (x, y) ∈ S
          · rw [Set.indicator_of_mem hyG]
            obtain ⟨-, hxy2⟩ := hyG
            rw [Set.indicator_of_mem hxy2]
            simp
          · have hnot : ¬ (y ∈ Iic (G x) ∩ Ioo (0 : ℝ) 1) := fun hy ↦ hyG ⟨hxu, hy⟩
            rw [Set.indicator_of_notMem hyG, Set.indicator_of_notMem hnot]
        rw [lintegral_congr hxeq, lintegral_indicator_one
          (measurableSet_Iic.inter measurableSet_Ioo), Set.indicator_of_mem hxu]
      · have hyeq : ∀ y : ℝ, S.indicator (1 : ℝ × ℝ → ENNReal) (x, y) = (0 : ENNReal) := by
          intro y
          have hnot : ¬ (x, y) ∈ S := fun hh ↦ hxu hh.1
          rw [Set.indicator_of_notMem hnot]
        rw [lintegral_congr hyeq]
        simp [Set.indicator_of_notMem hxu]
    have hae : ∀ᵐ x : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        (Iic u).indicator (fun x ↦ (volume.restrict (Ioo (0 : ℝ) 1))
            (Iic (G x) ∩ Ioo (0 : ℝ) 1)) x
          = ENNReal.ofReal ((Iic u).indicator (fun x ↦ claytonCondCdf θ x w) x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hGeq] with x hxmem hGx
      by_cases hxu : x ∈ Iic u
      · rw [Set.indicator_of_mem hxu, Set.indicator_of_mem hxu, ← hGx]
        rw [Measure.restrict_apply (measurableSet_Iic.inter measurableSet_Ioo)]
        rw [show ((Iic (claytonCondCdf θ x w) ∩ Ioo (0 : ℝ) 1) ∩ Ioo (0 : ℝ) 1)
            = Iic (claytonCondCdf θ x w) ∩ Ioo (0 : ℝ) 1 from by
          rw [Set.inter_assoc, Set.inter_self]]
        rw [← Measure.restrict_apply measurableSet_Iic]
        exact uniformIoo_Iic (claytonCondCdf_nonneg hθ hxmem.1 hw hw1)
          (claytonCondCdf_le_one hθ hxmem.1 hw hw1)
      · rw [Set.indicator_of_notMem hxu, Set.indicator_of_notMem hxu]
        simp
    rw [← lintegral_indicator_one hSm,
      lintegral_prod (fun p : ℝ × ℝ ↦ S.indicator 1 p)
        ((measurable_const.indicator hSm).aemeasurable), lintegral_congr hxc,
      lintegral_congr_ae hae, ← integral_indicator measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hint₀ hint₁]
  rw [measureReal_congr hcongr, measureReal_def, hnuS, ENNReal.toReal_ofReal hI0, hI]

/-! ### The margins -/

/-- The first margin of the constructed law is the uniform law on `(0, 1)`. -/
private lemma claytonCopula_map_eval_zero (hθ : 0 < θ) :
    (claytonCopula θ).map (fun v ↦ v 0) = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [claytonCopula, AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable
    (aemeasurable_claytonMap hθ)]
  have hcomp : ((fun v : Fin 2 → ℝ ↦ v 0) ∘
      fun p : ℝ × ℝ ↦ ![p.1, claytonCondInv θ p.1 p.2]) = Prod.fst := by
    funext p
    simp
  rw [hcomp]
  simp

/-- The second margin of the constructed law is the uniform law on `(0, 1)`, by the rectangle
mass at `u = 1`. -/
private lemma claytonCopula_map_eval_one (hθ : 0 < θ) :
    (claytonCopula θ).map (fun v ↦ v 1) = volume.restrict (Ioo (0 : ℝ) 1) := by
  have hprob1 : IsProbabilityMeasure ((claytonCopula θ).map (fun v ↦ v 1)) := by
    rw [claytonCopula, AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 1).aemeasurable
      (aemeasurable_claytonMap hθ)]
    infer_instance
  have : IsFiniteMeasure ((claytonCopula θ).map (fun v ↦ v 1)) :=
    ⟨by rw [hprob1.measure_univ]; exact ENNReal.one_lt_top⟩
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [claytonCopula, AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 1).aemeasurable
    (aemeasurable_claytonMap hθ)]
  rw [Measure.map_apply_of_aemeasurable
    ((measurable_pi_apply 1).comp_aemeasurable (aemeasurable_claytonMap hθ)) measurableSet_Iic]
  rw [show ((fun v : Fin 2 → ℝ ↦ v 1) ∘
      fun p : ℝ × ℝ ↦ ![p.1, claytonCondInv θ p.1 p.2]) ⁻¹' Iic t
      = {p : ℝ × ℝ | claytonCondInv θ p.1 p.2 ≤ t} from (by
        ext p
        simp)]
  rcases lt_or_ge t 1 with h1t | h1t
  · rcases le_or_gt t 0 with ht0 | ht0
    · -- `t ≤ 0`: both sides are `0`
      refine (measure_eq_zero_iff_ae_notMem.2 ?_).trans (measure_eq_zero_iff_ae_notMem.2 ?_).symm
      · filter_upwards [ae_mem_Ioo_prod_uniformIoo] with p hp hpt
        exact (ht0.trans_lt (claytonCondInv_mem_Ioc_one hθ hp.1.1 hp.2.1 hp.2.2.le).1).not_ge hpt
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx hxt
        exact (ht0.trans_lt hx.1).not_ge hxt
    · -- `0 < t < 1`: the rectangle mass at `u = 1` reads both sides
      have hcongrT : {p : ℝ × ℝ | p.1 ≤ 1 ∧ claytonCondInv θ p.1 p.2 ≤ t}
          =ᵐ[(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))]
          {p : ℝ × ℝ | claytonCondInv θ p.1 p.2 ≤ t} := by
        filter_upwards [ae_mem_Ioo_prod_uniformIoo] with p hp
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hp.1.2.le, h⟩⟩
      have hne : ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)))
          ({p : ℝ × ℝ | claytonCondInv θ p.1 p.2 ≤ t}) ≠ ∞ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono (subset_univ _))
          (by rw [IsProbabilityMeasure.measure_univ]; exact ENNReal.one_lt_top))
      conv_lhs => rw [← ofReal_measureReal hne]
      conv_rhs => rw [← ofReal_measureReal
        (by rw [uniformIoo_Iic (le_of_lt ht0) (le_of_lt h1t)]; simp)]
      conv_rhs => rw [uniformIoo_real_Iic (le_of_lt ht0) (le_of_lt h1t)]
      rw [measureReal_congr hcongrT.symm,
        claytonCopula_mass hθ one_pos le_rfl ht0 (le_of_lt h1t),
        claytonCopulaFun_one_left hθ ht0]
  · -- `1 ≤ t`: both sides are `1`
    refine ((measure_congr (eventuallyEqSet_univ.2 ?_)).trans measure_univ).trans
      ((measure_congr (eventuallyEqSet_univ.2 ?_)).trans measure_univ).symm
    · filter_upwards [ae_mem_Ioo_prod_uniformIoo] with p hp
      exact (claytonCondInv_mem_Ioc_one hθ hp.1.1 hp.2.1 hp.2.2.le).2.trans h1t
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hx.2.le.trans h1t

/-! ### The Clayton copula is a copula -/

/-- **The Clayton copula is a copula**: for `θ > 0` the law of `![x, t(x, y)]`, where `(x, y)` is
a pair of independent uniforms on `(0, 1)` and `t` is the inverse of the Clayton conditional
distribution function, has both margins uniform on `(0, 1)`. -/
theorem isCopula_claytonCopula (hθ : 0 < θ) : IsCopula (claytonCopula θ) where
  isProbabilityMeasure :=
    inferInstanceAs (IsProbabilityMeasure
      (((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))).map
        fun p : ℝ × ℝ ↦ ![p.1, claytonCondInv θ p.1 p.2]))
  map_eval i := by
    fin_cases i
    · exact claytonCopula_map_eval_zero hθ
    · exact claytonCopula_map_eval_one hθ

/-- **The Clayton copula function is the distribution function of a copula**: for `θ > 0` the
distribution function of `claytonCopula θ` agrees with `claytonCopulaFun θ` on the nondegenerate
square `(0, 1]²`. At `(0, v)` with `0 < v < 1` the bare closed form carries a junk positive value
instead of the copula value `0` (`claytonCopulaFun_zero_coord`), so no agreement is claimed on the
closed square. -/
theorem claytonCopula_real_Iic (hθ : 0 < θ) (u : Fin 2 → ℝ) (hu : ∀ i, u i ∈ Ioc (0 : ℝ) 1) :
    (claytonCopula θ).real (Iic u) = claytonCopulaFun θ (u 0) (u 1) := by
  rw [claytonCopula, map_measureReal_apply_of_aemeasurable (aemeasurable_claytonMap hθ)
    measurableSet_Iic, measureReal_def,
    show (fun p : ℝ × ℝ ↦ ![p.1, claytonCondInv θ p.1 p.2]) ⁻¹' Iic u
      = {p : ℝ × ℝ | p.1 ≤ u 0 ∧ claytonCondInv θ p.1 p.2 ≤ u 1} from by
      ext p
      simp only [mem_preimage, mem_Iic, Pi.le_def]
      constructor
      · intro h
        exact ⟨h 0, h 1⟩
      · intro h i
        fin_cases i
        · exact h.1
        · exact h.2]
  exact claytonCopula_mass hθ (hu 0).1 (hu 0).2 (hu 1).1 (hu 1).2

/-- Some copula has the Clayton distribution function: for `θ > 0` some copula on `Fin 2 → ℝ`
has distribution function `claytonCopulaFun θ` on the nondegenerate square `(0, 1]²`. -/
theorem exists_isCopula_claytonCopulaFun (hθ : 0 < θ) :
    ∃ C : Measure (Fin 2 → ℝ), IsCopula C ∧ ∀ u : Fin 2 → ℝ, (∀ i, u i ∈ Ioc (0 : ℝ) 1) →
      C.real (Iic u) = claytonCopulaFun θ (u 0) (u 1) :=
  ⟨claytonCopula θ, isCopula_claytonCopula hθ, claytonCopula_real_Iic hθ⟩

end MathFinLib
