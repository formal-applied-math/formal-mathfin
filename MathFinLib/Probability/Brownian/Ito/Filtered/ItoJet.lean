/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormula

/-!
# Drift and noise of a function of an Itô state

At a point `x`, a state with drift vector `A` and noise matrix `S` gives a `C²` function `g` of the
state the drift `∑ ∂ᵢg Aᵢ + ½ ∑ ∂ᵢₖg ∑ₘ Sᵢₘ Sₖₘ` and the noise vector `∑ ∂ᵢg Sᵢₘ`, as in Itô's
formula. `HasIto A S g x d n` says that they are `d` and `n`. The rules for sums, products and
compositions with a function of one variable are those of stochastic calculus, so the generator of
an explicit function is found by algebra, without its matrix of second partial derivatives.

## Main definitions

* `HasIto`: a function is `C²` at a point and has the given drift and noise there.

## Main results

* `generator_eq`: the generator, the integrand of `ds` in Itô's formula, by derivatives along the
  columns of the noise matrix.
* `HasIto.coord`, `HasIto.add`, `HasIto.mul`, `HasIto.comp`: a coordinate of the state, the sum
  rule, the product rule with its bracket and the chain rule with its correction.
* `HasIto.sub`, `HasIto.sum`, `HasIto.sqrt_comp`, `HasIto.log_comp`: differences, finite sums, the
  square root and the logarithm of a positive function of the state.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.3.6

## Tags

Itô formula, infinitesimal generator, product rule, chain rule, MSC 60H05
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto.CommonIto

open Filter Topology

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
  {A : ι → ℝ} {S : ι → J → ℝ} {g h : (ι → ℝ) → ℝ} {x : ι → ℝ} {d e : ℝ} {n q : J → ℝ}

/-- The drift of `g` of the state, in terms of derivatives along vectors. -/
theorem generator_eq (A : ι → ℝ) (S : ι → J → ℝ) (g : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    generator A (fun i k ↦ ∑ m, S i m * S k m) g x = fderiv ℝ g x A
      + (1 / 2) * ∑ m, fderiv ℝ (fderiv ℝ g) x (fun i ↦ S i m) (fun i ↦ S i m) := by
  have h2 (m : J) : fderiv ℝ (fderiv ℝ g) x (fun i ↦ S i m) (fun i ↦ S i m)
      = ∑ i, ∑ k, pd2 g i k x * (S i m * S k m) := by
    rw [fderiv2_apply_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [generator, fderiv_apply_eq_sum]
  simp only [h2]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · rw [Finset.sum_comm (s := (Finset.univ : Finset J))]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset J))]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _

/-- Functions that agree near `x` have the same drift there. -/
theorem generator_congr (A : ι → ℝ) (S : ι → J → ℝ) (heq : g =ᶠ[𝓝 x] h) :
    generator A (fun i k ↦ ∑ m, S i m * S k m) g x
      = generator A (fun i k ↦ ∑ m, S i m * S k m) h x := by
  rw [generator_eq, generator_eq, heq.fderiv.fderiv_eq (𝕜 := ℝ), heq.fderiv_eq]

/-- The function `g` of the state is `C²` at `x`, with drift `d` and noise vector `n` there. -/
structure HasIto (A : ι → ℝ) (S : ι → J → ℝ) (g : (ι → ℝ) → ℝ) (x : ι → ℝ) (d : ℝ) (n : J → ℝ) :
    Prop where
  contDiffAt : ContDiffAt ℝ 2 g x
  drift : generator A (fun i k ↦ ∑ m, S i m * S k m) g x = d
  noise : ∀ m, fderiv ℝ g x (fun i ↦ S i m) = n m

/-- The drift is odd in the function. -/
theorem generator_neg (A : ι → ℝ) (S : ι → J → ℝ) (g : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    generator A (fun i k ↦ ∑ m, S i m * S k m) (fun z ↦ -g z) x
      = -generator A (fun i k ↦ ∑ m, S i m * S k m) g x := by
  have h : fderiv ℝ (fun z ↦ -g z) = fun z ↦ -fderiv ℝ g z := funext fun z ↦ fderiv_fun_neg
  have h2 : fderiv ℝ (fun z ↦ -fderiv ℝ g z) x = -fderiv ℝ (fderiv ℝ g) x := fderiv_fun_neg
  rw [generator_eq, generator_eq, h, h2]
  simp only [_root_.neg_apply, Finset.sum_neg_distrib]
  ring

section Differentiable

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {g : E → F} {x : E}

theorem _root_.ContDiffAt.differentiableAt_fderiv (hg : ContDiffAt ℝ 2 g x) :
    DifferentiableAt ℝ (fderiv ℝ g) x :=
  (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

theorem _root_.ContDiffAt.eventually_differentiableAt (hg : ContDiffAt ℝ 2 g x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
  (hg.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt two_ne_zero

end Differentiable

namespace HasIto

theorem congr (hg : HasIto A S g x d n) (hd : d = e) (hn : ∀ m, n m = q m) :
    HasIto A S g x e q := ⟨hg.1, hg.2.trans hd, fun m ↦ (hg.3 m).trans (hn m)⟩

theorem const (c : ℝ) : HasIto A S (fun _ ↦ c) x 0 (fun _ ↦ 0) := by
  refine ⟨contDiffAt_const, ?_, fun m ↦ by simp⟩
  rw [generator_eq]
  simp

/-- A coordinate of the state has its own drift and noise. -/
theorem coord (i : ι) : HasIto A S (fun y ↦ y i) x (A i) (S i) := by
  have h1 : fderiv ℝ (fun y : ι → ℝ ↦ y i) = fun _ ↦ ContinuousLinearMap.proj i := by
    funext y
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).fderiv
  refine ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.contDiffAt, ?_,
    fun m ↦ by rw [h1]; rfl⟩
  rw [generator_eq, h1]
  simp

theorem add (hg : HasIto A S g x d n) (hh : HasIto A S h x e q) :
    HasIto A S (fun y ↦ g y + h y) x (d + e) (fun m ↦ n m + q m) := by
  have h1 : fderiv ℝ (fun y ↦ g y + h y) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ g y + fderiv ℝ h y := by
    filter_upwards [hg.1.eventually_differentiableAt, hh.1.eventually_differentiableAt] with y a b
    exact fderiv_fun_add a b
  have h2 : fderiv ℝ (fderiv ℝ fun y ↦ g y + h y) x
      = fderiv ℝ (fderiv ℝ g) x + fderiv ℝ (fderiv ℝ h) x := by
    rw [h1.fderiv_eq]
    exact fderiv_fun_add hg.1.differentiableAt_fderiv hh.1.differentiableAt_fderiv
  refine ⟨hg.1.add hh.1, ?_, fun m ↦ ?_⟩
  · rw [← hg.2, ← hh.2, generator_eq, generator_eq, generator_eq, h2, h1.eq_of_nhds]
    simp only [_root_.add_apply, Finset.sum_add_distrib]
    ring
  · rw [h1.eq_of_nhds, _root_.add_apply, hg.3, hh.3]

/-- The product rule: the drift of `g h` contains the bracket `∑ₘ nₘ qₘ`. -/
theorem mul (hg : HasIto A S g x d n) (hh : HasIto A S h x e q) :
    HasIto A S (fun y ↦ g y * h y) x (g x * e + h x * d + ∑ m, n m * q m)
      (fun m ↦ g x * q m + h x * n m) := by
  have h1 : fderiv ℝ (fun y ↦ g y * h y) =ᶠ[𝓝 x]
      fun y ↦ g y • fderiv ℝ h y + h y • fderiv ℝ g y := by
    filter_upwards [hg.1.eventually_differentiableAt, hh.1.eventually_differentiableAt] with y a b
    exact fderiv_fun_mul a b
  have a := (hg.1.differentiableAt two_ne_zero).hasFDerivAt
  have b := (hh.1.differentiableAt two_ne_zero).hasFDerivAt
  have h2 := ((a.smul hh.1.differentiableAt_fderiv.hasFDerivAt).add
    (b.smul hg.1.differentiableAt_fderiv.hasFDerivAt)).fderiv
  refine ⟨hg.1.mul hh.1, ?_, fun m ↦ ?_⟩
  · have h3 : fderiv ℝ (fderiv ℝ fun y ↦ g y * h y) x = _ := h1.fderiv_eq.trans h2
    rw [← hg.2, ← hh.2, generator_eq, generator_eq, generator_eq, h3, h1.eq_of_nhds]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul, hg.3, hh.3, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show ∑ m, q m * n m = ∑ m, n m * q m from Finset.sum_congr rfl fun m _ ↦ mul_comm _ _]
    ring
  · rw [h1.eq_of_nhds]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hg.3, hh.3]

theorem const_mul (hg : HasIto A S g x d n) (c : ℝ) :
    HasIto A S (fun y ↦ c * g y) x (c * d) (fun m ↦ c * n m) :=
  ((const c).mul hg).congr (by simp) fun m ↦ by simp

/-- The difference rule. -/
theorem sub (hg : HasIto A S g x d n) (hh : HasIto A S h x e q) :
    HasIto A S (fun y ↦ g y - h y) x (d - e) (fun m ↦ n m - q m) := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using hg.add (hh.const_mul (-1))

/-- The rule for finite sums. -/
theorem sum {κ : Type*} {s : Finset κ} {g : κ → (ι → ℝ) → ℝ} {d : κ → ℝ} {n : κ → J → ℝ}
    (h : ∀ k ∈ s, HasIto A S (g k) x (d k) (n k)) :
    HasIto A S (fun y ↦ ∑ k ∈ s, g k y) x (∑ k ∈ s, d k) fun m ↦ ∑ k ∈ s, n k m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (A := A) (S := S) (x := x) 0
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The chain rule for a function of one variable: the drift of `ψ ∘ g` contains the correction
`½ ψ'' ∑ₘ nₘ²`. -/
theorem comp (hg : HasIto A S g x d n) {ψ ψ' : ℝ → ℝ} {ψ'' : ℝ} (hψ : ContDiffAt ℝ 2 ψ (g x))
    (h1 : ∀ᶠ y in 𝓝 (g x), HasDerivAt ψ (ψ' y) y) (h2 : HasDerivAt ψ' ψ'' (g x)) :
    HasIto A S (fun y ↦ ψ (g y)) x (ψ' (g x) * d + (1 / 2) * ψ'' * ∑ m, n m ^ 2)
      (fun m ↦ ψ' (g x) * n m) := by
  have a := (hg.1.differentiableAt two_ne_zero).hasFDerivAt
  have e1 : fderiv ℝ (fun y ↦ ψ (g y)) =ᶠ[𝓝 x] fun y ↦ ψ' (g y) • fderiv ℝ g y := by
    filter_upwards [hg.1.eventually_differentiableAt, hg.1.continuousAt.eventually h1] with y b c
    exact (c.comp_hasFDerivAt y b.hasFDerivAt).fderiv
  have e2 := ((h2.comp_hasFDerivAt x a).smul hg.1.differentiableAt_fderiv.hasFDerivAt).fderiv
  have e3 : fderiv ℝ (fderiv ℝ fun y ↦ ψ (g y)) x = _ := e1.fderiv_eq.trans e2
  refine ⟨hψ.comp x hg.1, ?_, fun m ↦ ?_⟩
  · rw [← hg.2, generator_eq, generator_eq, e3, e1.eq_of_nhds]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul, hg.3, Finset.sum_add_distrib, ← Finset.mul_sum, Function.comp_apply]
    rw [show ∑ m, ψ'' * n m * n m = ψ'' * ∑ m, n m ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring]
    ring
  · rw [e1.eq_of_nhds, _root_.smul_apply, smul_eq_mul, hg.3]

/-- The square root of a positive function of the state. The drift is written with the noise
`n / (2 √g)` of the square root: it is the half of `d - ∑ₘ (nₘ / (2 √g))²`, divided by `√g`. -/
theorem sqrt_comp (hg : HasIto A S g x d n) (h0 : 0 < g x) :
    HasIto A S (fun y ↦ √(g y)) x ((d - ∑ m, (n m / (2 * √(g x))) ^ 2) / (2 * √(g x)))
      fun m ↦ n m / (2 * √(g x)) := by
  have hs : 0 < √(g x) := Real.sqrt_pos.2 h0
  have h2 := ((Real.hasDerivAt_sqrt h0.ne').const_mul 2).inv (by positivity)
  refine (hg.comp (ψ := fun y ↦ √y) (ψ' := fun y ↦ (2 * √y)⁻¹) (Real.contDiffAt_sqrt h0.ne')
    ?_ h2).congr ?_ fun m ↦ by ring
  · filter_upwards [lt_mem_nhds h0] with y hy
    simpa only [one_div] using Real.hasDerivAt_sqrt hy.ne'
  · simp only [div_pow, ← Finset.sum_div]
    field_simp
    ring

/-- The logarithm of a positive function of the state. -/
theorem log_comp (hg : HasIto A S g x d n) (h0 : 0 < g x) :
    HasIto A S (fun y ↦ Real.log (g y)) x (d / g x - (1 / 2) * ((∑ m, n m ^ 2) / g x ^ 2))
      fun m ↦ n m / g x := by
  refine (hg.comp (ψ := Real.log) (ψ' := fun y ↦ y⁻¹) (Real.contDiffAt_log.2 h0.ne')
    ?_ (hasDerivAt_inv h0.ne')).congr ?_ fun m ↦ by ring
  · filter_upwards [lt_mem_nhds h0] with y hy
    exact Real.hasDerivAt_log hy.ne'
  · ring

end HasIto
end MathFinLib.FilteredIto.CommonIto
