/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.VonNeumannMorgenstern
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Arrow–Pratt risk aversion: CARA and CRRA utilities

The local risk aversion of a twice-differentiable utility `u` at wealth `x` is measured by the
**Arrow–Pratt coefficients**: the absolute risk aversion `A(x) = −u''(x) / u'(x)` and the relative
risk aversion `R(x) = x · A(x) = −x u''(x) / u'(x)` (Pratt 1964; Arrow 1965). A positive
affine change `c u + b` of the utility leaves the expected-utility preference of
`Choice/Utility/VonNeumannMorgenstern.lean` unchanged (`prefersEU_affine_invariant`), and both
coefficients are unchanged by any such change with `c ≠ 0` (`absoluteRiskAversion_affine`,
`relativeRiskAversion_affine`): they are properties of the preference, not of the units of `u`.

The two classical families are the ones with a constant coefficient:

* **CARA**, constant absolute risk aversion `a`: `u(x) = −exp (−a x)` (`caraUtility`), with
  `A ≡ a` (`absoluteRiskAversion_caraUtility`);
* **CRRA**, constant relative risk aversion `γ`: `u(x) = x^(1−γ) / (1−γ)` for `γ ≠ 1` on positive
  wealth (`crraUtility`), with `R ≡ γ` there (`relativeRiskAversion_crraUtility`), and the
  logarithm for `γ = 1`, with `R ≡ 1` (`relativeRiskAversion_log`).

Only these implications are proved: the converse, that a utility of constant `A` is a positive
affine image of `−exp (−a x)` and one of constant `R` a positive affine image of the CRRA family,
is not. The coefficients are defined by `deriv`, so at a point where `u'` vanishes the division
is Lean's `x / 0 = 0`; the theorems hold at every wealth of the family's domain, where `u' > 0`.

## Main definitions

* `absoluteRiskAversion`: `A(x) = −u''(x) / u'(x)`.
* `relativeRiskAversion`: `R(x) = x · A(x)`.
* `caraUtility`: `−exp (−a x)`.
* `crraUtility`: `x^(1−γ) / (1−γ)`.

## Main results

* `absoluteRiskAversion_affine`, `relativeRiskAversion_affine`: the coefficients are invariant
  under `u ↦ c u + b`, `c ≠ 0`.
* `absoluteRiskAversion_caraUtility`: `A ≡ a` for `a ≠ 0`.
* `absoluteRiskAversion_crraUtility`, `relativeRiskAversion_crraUtility`: `A = γ / x` and
  `R = γ` on positive wealth.
* `strictMono_caraUtility`, `strictConcaveOn_caraUtility`: for `a > 0`, CARA utility is strictly
  increasing and strictly concave.
* `absoluteRiskAversion_log`, `relativeRiskAversion_log`: `A = 1 / x` and `R = 1`.

## References

* [J. W. Pratt, *Risk aversion in the small and in the large*][Pratt1964]
* [K. J. Arrow, *Aspects of the Theory of Risk-Bearing*][Arrow1965]

## Tags

Arrow-Pratt, absolute risk aversion, relative risk aversion, CARA, CRRA, exponential utility,
power utility, log utility, expected utility, MSC 91B16, JEL D81
-/

@[expose] public section

namespace MathFinLib

open Real

/-- The **Arrow–Pratt absolute risk aversion** `A(x) = −u''(x) / u'(x)` of a utility `u`. -/
noncomputable def absoluteRiskAversion (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv u) x / deriv u x

/-- The **Arrow–Pratt relative risk aversion** `R(x) = x · A(x) = −x u''(x) / u'(x)`. -/
noncomputable def relativeRiskAversion (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * absoluteRiskAversion u x

/-- The **constant-absolute-risk-aversion utility** `u(x) = −exp (−a x)`. -/
noncomputable def caraUtility (a x : ℝ) : ℝ :=
  -exp (-a * x)

/-- The **constant-relative-risk-aversion utility** `u(x) = x^(1−γ) / (1−γ)`, for `γ ≠ 1`. -/
noncomputable def crraUtility (γ x : ℝ) : ℝ :=
  x ^ (1 - γ) / (1 - γ)

/-- The coefficient is unchanged by an affine rescaling: `A(c u + b) = A(u)` for `c ≠ 0`. It is the
Arrow–Pratt counterpart of `prefersEU_affine_invariant`. -/
theorem absoluteRiskAversion_affine (u : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (b x : ℝ) :
    absoluteRiskAversion (fun y ↦ c * u y + b) x = absoluteRiskAversion u x := by
  have h1 : deriv (fun y ↦ c * u y + b) = fun y ↦ c * deriv u y := by
    funext y
    rw [deriv_add_const, deriv_const_mul_field]
  have h2 : deriv (fun y ↦ c * deriv u y) x = c * deriv (deriv u) x := deriv_const_mul_field c
  simp only [absoluteRiskAversion, h1, h2]
  rw [← mul_neg, mul_div_mul_left _ _ hc]

/-- The relative coefficient is unchanged by a rescaling `u ↦ c u + b`, `c ≠ 0`. -/
theorem relativeRiskAversion_affine (u : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (b x : ℝ) :
    relativeRiskAversion (fun y ↦ c * u y + b) x = relativeRiskAversion u x := by
  rw [relativeRiskAversion, relativeRiskAversion, absoluteRiskAversion_affine u hc]

lemma hasDerivAt_caraUtility (a x : ℝ) :
    HasDerivAt (caraUtility a) (a * exp (-a * x)) x :=
  ((((hasDerivAt_id' x).const_mul (-a)).exp).neg).congr_deriv (by ring)

/-- **CARA utility has constant absolute risk aversion**: `A ≡ a` for `u(x) = −exp (−a x)`. -/
theorem absoluteRiskAversion_caraUtility {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    absoluteRiskAversion (caraUtility a) x = a := by
  have h1 : deriv (caraUtility a) = fun y ↦ a * exp (-a * y) :=
    funext fun y ↦ (hasDerivAt_caraUtility a y).deriv
  have h2 : deriv (fun y ↦ a * exp (-a * y)) x = -a ^ 2 * exp (-a * x) :=
    (((hasDerivAt_id' x).const_mul (-a)).exp.const_mul a).deriv.trans (by ring)
  simp only [absoluteRiskAversion, h1, h2]
  field_simp

/-- **CARA utility is strictly increasing** for `a > 0`. -/
lemma strictMono_caraUtility {a : ℝ} (ha : 0 < a) : StrictMono (caraUtility a) :=
  fun x y hxy ↦ by
    unfold caraUtility
    exact neg_lt_neg (exp_lt_exp.2 (by nlinarith))

/-- **CARA utility is strictly concave** for `a > 0`. -/
lemma strictConcaveOn_caraUtility {a : ℝ} (ha : 0 < a) :
    StrictConcaveOn ℝ Set.univ (caraUtility a) := by
  refine ⟨convex_univ, fun x _ y _ hxy s t hs ht hst ↦ ?_⟩
  have hne : -a * x ≠ -a * y := (mul_right_injective₀ (neg_ne_zero.mpr ha.ne')).ne hxy
  have h := strictConvexOn_exp.2 (Set.mem_univ (-a * x)) (Set.mem_univ (-a * y)) hne hs ht hst
  have he : -a * (s • x + t • y) = s • (-a * x) + t • (-a * y) := by
    simp only [smul_eq_mul]
    ring
  simpa only [caraUtility, he, smul_neg, ← neg_add] using neg_lt_neg h

/-- The power utility is measurable. -/
theorem measurable_crraUtility (γ : ℝ) : Measurable (crraUtility γ) := by
  unfold crraUtility
  fun_prop

lemma hasDerivAt_crraUtility {γ : ℝ} (hγ : γ ≠ 1) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (crraUtility γ) (x ^ (-γ)) x := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  refine ((Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl hx)).div_const (1 - γ)).congr_deriv ?_
  rw [show 1 - γ - 1 = -γ by ring]
  field_simp

/-- **CRRA utility has absolute risk aversion `γ / x`** on positive wealth, for `γ ≠ 1`. -/
theorem absoluteRiskAversion_crraUtility {γ : ℝ} (hγ : γ ≠ 1) {x : ℝ} (hx : 0 < x) :
    absoluteRiskAversion (crraUtility γ) x = γ / x := by
  have h1 : deriv (crraUtility γ) =ᶠ[nhds x] fun y ↦ y ^ (-γ) := by
    filter_upwards [lt_mem_nhds hx] with y hy using (hasDerivAt_crraUtility hγ hy.ne').deriv
  have h2 : deriv (deriv (crraUtility γ)) x = -γ * x ^ (-γ - 1) := by
    rw [h1.deriv_eq]
    exact (Real.hasDerivAt_rpow_const (p := -γ) (Or.inl hx.ne')).deriv
  have hp : x ^ (-γ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hx0 : x ≠ 0 := hx.ne'
  rw [absoluteRiskAversion, h2, (hasDerivAt_crraUtility hγ hx.ne').deriv,
    Real.rpow_sub_one hx.ne']
  field_simp

/-- **CRRA utility has constant relative risk aversion `γ`** on positive wealth, for `γ ≠ 1`. -/
theorem relativeRiskAversion_crraUtility {γ : ℝ} (hγ : γ ≠ 1) {x : ℝ} (hx : 0 < x) :
    relativeRiskAversion (crraUtility γ) x = γ := by
  have hx0 : x ≠ 0 := hx.ne'
  rw [relativeRiskAversion, absoluteRiskAversion_crraUtility hγ hx]
  field_simp

/-- **Log utility has absolute risk aversion `1 / x`** at every nonzero wealth. -/
theorem absoluteRiskAversion_log {x : ℝ} (hx : x ≠ 0) :
    absoluteRiskAversion Real.log x = x⁻¹ := by
  have h : deriv Real.log = fun y ↦ y⁻¹ := funext Real.deriv_log
  simp only [absoluteRiskAversion, h, deriv_inv]
  field_simp

/-- **Log utility has constant relative risk aversion `1`**, the case `γ = 1` of the CRRA
family. -/
theorem relativeRiskAversion_log {x : ℝ} (hx : x ≠ 0) : relativeRiskAversion Real.log x = 1 := by
  rw [relativeRiskAversion, absoluteRiskAversion_log hx, mul_inv_cancel₀ hx]

end MathFinLib
