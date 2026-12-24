/-
Copyright (c) 2026 Alfredo Garcia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alfredo Garcia
-/
module

public import MathFinLib.Markets.Microstructure.Kyle
public import MathFinLib.Markets.Microstructure.KyleBestResponse
public import MathFinLib.Probability.Gaussian.NormalRegression

/-!
# The one-period Gaussian Kyle equilibrium is unique

Kyle (1985) found an affine equilibrium of his one-period model,
`MathFinLib.kyleEquilibrium_exists`.
Monteiro and Tourky (2026) prove that it is the only one among Borel strategies and Borel pricing
rules. This file proves their uniqueness statement: if `φ` maximises the insider's expected profit
at every value and `p(φ(V) + U) = E[V | φ(V) + U]` almost surely, then `φ(v) = (σ/τ)(v − m)` at
every `v` and the price is `m + (τ/(2σ))(φ(V) + U)` almost surely. No linearity, monotonicity,
continuity or integrability of `φ` or `p` is assumed. With existence, this gives their
characterisation of the equilibria, `kyleEquilibrium_iff`.

## The argument

In standard units `V, U ~ N(0, 1)`. Let `Y = φ(V) + U`, let `F(x) = E[p(x + U)]` be the price an
order `x` expects to pay, `W(v) = φ(v)(v − F(φ v))` the insider's optimal profit, and
`Γ = E[U p(Y)] = E[F'(φ(V))]` the covariance of the noise with the price.

1. Efficiency gives `E[(2p(Y) − V − U)²] = 2 − 4Γ`, so `Γ ≤ 1/2`.
2. Efficiency and the monotonicity of `φ` give `E[W(V)] ≤ Γ`.
3. The signed root `h = sign(φ) √(2W)` has derivative `1/√(2F'(φ))` almost everywhere. The one-sided
   Stein inequality and `v h ≤ (v² + h²)/2` give `E[1/√(2F'(φ(V)))] ≤ 1/2 + Γ`, and
   `1/√(2a) + a ≥ 3/2` gives `E[1/√(2F'(φ(V)))] ≥ 3/2 − Γ`. So `Γ ≥ 1/2`.
4. Hence `2p(Y) = V + U` almost surely. This makes `p` affine, and the first-order condition fixes
   its intercept.

An earlier Lean proof of the same characterisation is Ali Shehral's (`kyle_equilibrium_pair_iff`,
November 2026) [Shehral2026].

The theorem and this skeleton are Monteiro and Tourky's, in the working paper cited below. The main
differences from their proof are these.

* The bound `|p y| ≤ |y| + C`, for almost every `y`, comes from splitting a posterior mean.
* Step 2 uses a pointwise inequality at `m = p(Y)` in place of a posterior replica, and proves only
  the inequality it needs.
* The positivity of `F'(φ)` and the derivative of `h` come from the envelope formula at the
  continuity points of `φ`, not from absolute continuity of `W`.
* The one-sided Stein inequality is proved by exchanging integrals, not by Stieltjes integration by
  parts, and two scalar inequalities replace a Cauchy–Schwarz chain.
* Step 4 reads an affine `p` off `2p(Y) = V + U`. They first get an affine `φ` and then regress.

## Main results

* `kyleEquilibrium_unique_standard`: uniqueness in standard units, with efficiency in its projection
  form `IsNormalRegression`.
* `kyleEquilibrium_unique`: uniqueness for `V ~ N(m, τ²)` and `U ~ N(0, σ²)`.
* `kyleEquilibrium_iff`: a Borel pair is an equilibrium exactly when `φ` is Kyle's strategy and the
  price is Kyle's almost surely.

## References

* [P. K. Monteiro and R. Tourky, *The One-Period Gaussian Kyle Model Has Exactly One
  Equilibrium*][MonteiroTourky2026], Theorem 1.1
* [A. Shehral, *KyleUniqueness*][Shehral2026]
* [A. S. Kyle, *Continuous Auctions and Insider Trading*][Kyle1985], §2

## Tags

Kyle model, equilibrium uniqueness, informed trading, price impact, market microstructure,
conditional expectation, Stein inequality, MSC 91B26, JEL D82, JEL G14
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

local notation "γ" => gaussianReal 0 1
local notation "ν" => Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)

/-- The coordinates of a standard normal pair are uncorrelated. -/
lemma integral_snd_mul_fst_prod_gaussianReal : ∫ z : ℝ × ℝ, z.2 * z.1 ∂ν = 0 := by
  simp_rw [mul_comm (Prod.snd _)]
  rw [integral_prod_mul (fun x : ℝ ↦ x) (fun x : ℝ ↦ x), integral_id_gaussianReal, mul_zero]

variable {φ p : ℝ → ℝ}

/-- Step 1: efficiency gives `E[(2p(Y) − V − U)²] = 2 − 4 E[U p(Y)]`. -/
private lemma integral_sq_two_mul_sub (hreg : IsNormalRegression φ p) :
    ∫ z : ℝ × ℝ, (2 * p (φ z.1 + z.2) - z.1 - z.2) ^ 2 ∂ν
      = 2 - 4 * ∫ z, z.2 * p (φ z.1 + z.2) ∂ν := by
  have hL2 := hreg.memLp
  have hV := memLp_fst_prod_gaussianReal
  have hU := memLp_snd_prod_gaussianReal
  have iUP : Integrable (fun z : ℝ × ℝ ↦ z.2 * p (φ z.1 + z.2)) ν := hU.integrable_mul hL2
  have iPD : Integrable (fun z : ℝ × ℝ ↦ p (φ z.1 + z.2) * (z.1 - p (φ z.1 + z.2))) ν :=
    hL2.integrable_mul (hV.sub hL2)
  have iUV : Integrable (fun z : ℝ × ℝ ↦ z.2 * z.1) ν := hU.integrable_mul hV
  have j1 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) ν := hV.integrable_sq
  have j2 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) ν := hU.integrable_sq
  have j12 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2) ν := j1.add j2
  have j3 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2 + 2 * (z.2 * z.1)) ν :=
    j12.add (iUV.const_mul 2)
  have j4 : Integrable (fun z : ℝ × ℝ ↦ 4 * (p (φ z.1 + z.2) * (z.1 - p (φ z.1 + z.2))) +
      4 * (z.2 * p (φ z.1 + z.2))) ν := (iPD.const_mul 4).add (iUP.const_mul 4)
  have e (z : ℝ × ℝ) : (2 * p (φ z.1 + z.2) - z.1 - z.2) ^ 2
      = ((z.1 ^ 2 + z.2 ^ 2) + 2 * (z.2 * z.1)) -
        (4 * (p (φ z.1 + z.2) * (z.1 - p (φ z.1 + z.2))) + 4 * (z.2 * p (φ z.1 + z.2))) := by ring
  have hsq1 : ∫ z : ℝ × ℝ, z.1 ^ 2 ∂ν = 1 := by
    rw [integral_fun_fst (fun x : ℝ ↦ x ^ 2), integral_sq_gaussianReal]; simp
  have hsq2 : ∫ z : ℝ × ℝ, z.2 ^ 2 ∂ν = 1 := by
    rw [integral_fun_snd (fun x : ℝ ↦ x ^ 2), integral_sq_gaussianReal]; simp
  simp_rw [e]
  rw [integral_sub j3 j4, integral_add j12 (iUV.const_mul 2), integral_add j1 j2,
    integral_add (iPD.const_mul 4) (iUP.const_mul 4), integral_const_mul,
    integral_const_mul, integral_const_mul, hreg.integral_mul_eq_zero p hreg.measurable hL2,
    integral_snd_mul_fst_prod_gaussianReal, hsq1, hsq2]
  ring

/-- For a bounded `a` with `t ↦ t − a t` monotone, the profit of the modified order `a(φ(V))` is at
most the covariance of the noise with the price. -/
private lemma integral_trunc_le (hreg : IsNormalRegression φ p) (hmono : Monotone φ)
    {a : ℝ → ℝ} (ha : Measurable a) (ha' : Monotone fun t ↦ t - a t) {M : ℝ}
    (hM : ∀ t, |a t| ≤ M) :
    ∫ z, a (φ z.1) * (z.1 - p (φ z.1 + z.2)) ∂ν ≤ ∫ z, z.2 * p (φ z.1 + z.2) ∂ν := by
  have hL2 := hreg.memLp
  have hV := memLp_fst_prod_gaussianReal
  have hU := memLp_snd_prod_gaussianReal
  have hA : MemLp (fun z : ℝ × ℝ ↦ a (φ z.1)) 2 ν :=
    MemLp.of_bound (ha.comp (hreg.measurable_signal.comp measurable_fst)).aestronglyMeasurable M
      (ae_of_all _ fun z ↦ hM _)
  have iA : Integrable (fun z : ℝ × ℝ ↦ a (φ z.1) * (z.1 - p (φ z.1 + z.2))) ν :=
    hA.integrable_mul (hV.sub hL2)
  have iUV : Integrable (fun z : ℝ × ℝ ↦ z.2 * z.1) ν := hU.integrable_mul hV
  have iUP : Integrable (fun z : ℝ × ℝ ↦ z.2 * p (φ z.1 + z.2)) ν := hU.integrable_mul hL2
  have h := hreg.integral_mul_nonneg (ψ := fun v ↦ φ v - a (φ v)) (ha'.comp hmono)
    ((memLp_congr_ae (ae_of_all _ fun z ↦ by simp only [Pi.neg_apply, Pi.add_apply]; ring)).1
      (hU.add hA).neg)
  have e (z : ℝ × ℝ) : (φ z.1 - a (φ z.1) - (φ z.1 + z.2)) * (z.1 - p (φ z.1 + z.2))
      = z.2 * p (φ z.1 + z.2) - z.2 * z.1 - a (φ z.1) * (z.1 - p (φ z.1 + z.2)) := by ring
  simp_rw [e] at h
  rw [integral_sub (f := fun z : ℝ × ℝ ↦ z.2 * p (φ z.1 + z.2) - z.2 * z.1) (iUP.sub iUV) iA,
    integral_sub iUP iUV, integral_snd_mul_fst_prod_gaussianReal] at h
  linarith

/-- Step 2: the insider's expected profit is at most the covariance of the noise with the price,
`E[W(V)] ≤ E[U p(Y)]`. The order is truncated at `±n` and the bound passes to the limit by Fatou's
lemma. -/
private lemma lintegral_profit_le (hreg : IsNormalRegression φ p) (hmono : Monotone φ)
    {F : ℝ → ℝ} (hFm : Measurable F) (hopt : IsBestResponse F φ)
    (hint : ∀ v x, ∫ u, (v - p (x + u)) ∂γ = v - F x) :
    ∫⁻ v, ENNReal.ofReal (φ v * (v - F (φ v))) ∂γ
      ≤ ENNReal.ofReal (∫ z, z.2 * p (φ z.1 + z.2) ∂ν) := by
  have hφ := hreg.measurable_signal
  let a : ℕ → ℝ → ℝ := fun n t ↦ max (-(n : ℝ)) (min t n)
  have hn (n : ℕ) : (0 : ℝ) ≤ n := n.cast_nonneg
  have ham (n : ℕ) : Measurable (a n) := by fun_prop
  have hab (n : ℕ) (t : ℝ) : |a n t| ≤ n :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith [hn n]) (min_le_right _ _)⟩
  have hamono (n : ℕ) : Monotone fun t ↦ t - a n t := fun s t hst ↦ by
    simp only [a]
    rcases max_cases (-(n : ℝ)) (min s n) with h | h <;>
    rcases max_cases (-(n : ℝ)) (min t n) with h₁ | h₁ <;>
    rcases min_cases s (n : ℝ) with h₂ | h₂ <;>
    rcases min_cases t (n : ℝ) with h₃ | h₃ <;> linarith [hn n]
  have hasgn (n : ℕ) (v : ℝ) : 0 ≤ a n (φ v) * (v - F (φ v)) := by
    have hv := hopt.profit_nonneg v
    rcases lt_trichotomy (φ v) 0 with h | h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (max_le (by linarith [hn n]) ((min_le_left _ _).trans h.le))
        (nonpos_of_mul_nonneg_right hv h)
    · simp [a, h]
    · exact mul_nonneg (le_max_of_le_right (le_min h.le (hn n))) (nonneg_of_mul_nonneg_right hv h)
  have htrunc (n : ℕ) : ∫⁻ v, ENNReal.ofReal (a n (φ v) * (v - F (φ v))) ∂γ
      ≤ ENNReal.ofReal (∫ z, z.2 * p (φ z.1 + z.2) ∂ν) := by
    have hA : MemLp (fun z : ℝ × ℝ ↦ a n (φ z.1)) 2 ν :=
      MemLp.of_bound ((ham n).comp (hφ.comp measurable_fst)).aestronglyMeasurable n
        (ae_of_all _ fun z ↦ hab n _)
    have iA : Integrable (fun z : ℝ × ℝ ↦ a n (φ z.1) * (z.1 - p (φ z.1 + z.2))) ν :=
      hA.integrable_mul (memLp_fst_prod_gaussianReal.sub hreg.memLp)
    have e (v : ℝ) : ∫ u, a n (φ v) * (v - p (φ v + u)) ∂γ = a n (φ v) * (v - F (φ v)) := by
      rw [integral_const_mul, hint]
    have i1 : Integrable (fun v ↦ a n (φ v) * (v - F (φ v))) γ := by
      simpa only [e] using iA.integral_prod_left
    rw [← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ (hasgn n))]
    refine ENNReal.ofReal_le_ofReal ?_
    have := integral_trunc_le hreg hmono (ham n) (hamono n) (hab n)
    rw [integral_prod _ iA] at this
    simpa only [e] using this
  have hl (v : ℝ) : liminf (fun n ↦ ENNReal.ofReal (a n (φ v) * (v - F (φ v)))) atTop
      = ENNReal.ofReal (φ v * (v - F (φ v))) := by
    refine Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge |φ v|
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : |φ v| ≤ n := hN.trans (Nat.cast_le.2 hn)
    simp only [a]
    rw [min_eq_left (abs_le.1 hn').2, max_eq_right (abs_le.1 hn').1]
  simp_rw [← hl]
  calc _ ≤ liminf (fun n ↦ ∫⁻ v, ENNReal.ofReal (a n (φ v) * (v - F (φ v))) ∂γ) atTop :=
        lintegral_liminf_le fun n ↦ by have := ham n; fun_prop
    _ ≤ liminf (fun _ : ℕ ↦ ENNReal.ofReal (∫ z, z.2 * p (φ z.1 + z.2) ∂ν)) atTop :=
        liminf_le_liminf (Eventually.of_forall htrunc)
    _ = _ := liminf_const _

/-- Step 3: the covariance of the noise with the price is at least `1/2`. -/
private lemma half_le_integral_mul (hreg : IsNormalRegression φ p) {F F' : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (F' x) x) (hF' : ∀ x, F' x = ∫ u, u * p (x + u) ∂γ)
    (hopt : IsBestResponse F φ) (hint : ∀ v x, ∫ u, (v - p (x + u)) ∂γ = v - F x) :
    1 / 2 ≤ ∫ z, z.2 * p (φ z.1 + z.2) ∂ν := by
  have hφ := hreg.measurable_signal
  have hFm : Measurable F := (continuous_iff_continuousAt.2 fun x ↦ (hF x).continuousAt).measurable
  have hF'm : Measurable F' := by
    rw [show F' = deriv F from funext fun x ↦ (hF x).deriv.symm]; exact measurable_deriv F
  have hid : MemLp (fun x : ℝ ↦ x) 2 γ := memLp_id_gaussianReal 2
  have iUP : Integrable (fun z : ℝ × ℝ ↦ z.2 * p (φ z.1 + z.2)) ν :=
    memLp_snd_prod_gaussianReal.integrable_mul hreg.memLp
  set Γ := ∫ z, z.2 * p (φ z.1 + z.2) ∂ν with hΓ
  have hΓF : Γ = ∫ v, F' (φ v) ∂γ := by simp_rw [hΓ, hF']; exact integral_prod _ iUP
  have iF' : Integrable (fun v ↦ F' (φ v)) γ := by simp_rw [hF']; exact iUP.integral_prod_left
  have hroot := hopt.ae_hasDerivAt_signedRootProfit hF
  have hpos : ∀ᵐ v ∂γ, 0 < F' (φ v) :=
    (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le (hroot.mono fun v hv ↦ hv.1)
  have hΓ0 : 0 ≤ Γ := hΓF ▸ integral_nonneg_of_ae (hpos.mono fun v hv ↦ hv.le)
  set W : ℝ → ℝ := fun v ↦ φ v * (v - F (φ v)) with hW
  have hWm : Measurable W := by fun_prop
  have hWΓ : ∫⁻ v, ENNReal.ofReal (W v) ∂γ ≤ ENNReal.ofReal Γ :=
    lintegral_profit_le hreg hopt.monotone hFm hopt hint
  have iW : Integrable W γ :=
    (lintegral_ofReal_ne_top_iff_integrable hWm.aestronglyMeasurable
      (ae_of_all _ hopt.profit_nonneg)).1 (hWΓ.trans_lt ENNReal.ofReal_lt_top).ne
  have hWle : ∫ v, W v ∂γ ≤ Γ := by
    rw [← ofReal_integral_eq_lintegral_ofReal iW (ae_of_all _ hopt.profit_nonneg)] at hWΓ
    exact (ENNReal.ofReal_le_ofReal_iff hΓ0).1 hWΓ
  set h := signedRootProfit F φ with hh
  have hmono : Monotone h := hopt.monotone_signedRootProfit
  have hhL : MemLp h 2 γ := by
    rw [memLp_two_iff_integrable_sq hmono.measurable.aestronglyMeasurable]
    simp_rw [hh, hopt.signedRootProfit_sq]
    exact iW.const_mul 2
  have ivh : Integrable (fun v ↦ v * h v) γ := hid.integrable_mul hhL
  set g : ℝ → ℝ := fun v ↦ (√(2 * F' (φ v)))⁻¹ with hg
  have hgm : Measurable g := by fun_prop
  have hg0 (v : ℝ) : 0 ≤ g v := by positivity
  have hst := lintegral_deriv_gaussianReal_le_of_monotone hmono hgm
    (hroot.mono fun v hv ↦ hv.2) ivh
  have ig : Integrable g γ :=
    (lintegral_ofReal_ne_top_iff_integrable hgm.aestronglyMeasurable (ae_of_all _ hg0)).1
      (hst.trans_lt ENNReal.ofReal_lt_top).ne
  have ivsq : Integrable (fun v : ℝ ↦ v ^ 2) γ := hid.integrable_sq
  have hvh : ∫ v, v * h v ∂γ ≤ 1 / 2 + ∫ v, W v ∂γ := by
    calc _ ≤ ∫ v, (v ^ 2 / 2 + W v) ∂γ := by
          refine integral_mono ivh ((ivsq.div_const 2).add iW) fun v ↦ ?_
          have := hopt.signedRootProfit_sq v
          simp only [hW, hh]
          nlinarith [sq_nonneg (v - signedRootProfit F φ v)]
      _ = _ := by
          rw [integral_add (ivsq.div_const 2) iW, integral_div, integral_sq_gaussianReal,
            NNReal.coe_one]
  have hgle : ∫ v, g v ∂γ ≤ 1 / 2 + Γ := by
    rw [← ofReal_integral_eq_lintegral_ofReal ig (ae_of_all _ hg0)] at hst
    rcases ENNReal.ofReal_le_ofReal_iff'.1 hst with h1 | h1 <;> linarith
  have hscalar {a : ℝ} (ha : 0 < a) : 3 / 2 ≤ (√(2 * a))⁻¹ + a := by
    set s := √(2 * a)
    have hs : 0 < s := by positivity
    have hs2 : s ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
    have e : (s⁻¹ + a) - 3 / 2 = (s - 1) ^ 2 * (s + 2) / (2 * s) := by
      rw [show a = s ^ 2 / 2 by linarith]; field_simp; ring
    have : 0 ≤ (s - 1) ^ 2 * (s + 2) / (2 * s) := by positivity
    linarith
  have hlow : 3 / 2 ≤ ∫ v, g v ∂γ + Γ := by
    rw [hΓF, ← integral_add ig iF']
    calc (3 / 2 : ℝ) = ∫ _, (3 / 2 : ℝ) ∂γ := by simp
      _ ≤ _ := integral_mono_ae (integrable_const _) (ig.add iF')
        (hpos.mono fun v hv ↦ hscalar hv)
  linarith

/-- **Uniqueness in standard units.** For independent `V, U ~ N(0, 1)`, if `p(φ(V) + U)` is the
regression of `V` on the order flow and `φ v` maximises `E[(v − p(x + U)) x]` over `x` at every `v`,
then `φ` is the identity and `p y = y / 2` for almost every `y`. -/
theorem kyleEquilibrium_unique_standard (hreg : IsNormalRegression φ p)
    (hprofit : ∀ v x : ℝ, ∫ u, (v - p (x + u)) * x ∂γ ≤ ∫ u, (v - p (φ v + u)) * φ v ∂γ) :
    (∀ v, φ v = v) ∧ ∀ᵐ y, p y = y / 2 := by
  obtain ⟨C, hC⟩ := hreg.exists_growth
  have hg : ∀ᵐ y, |p y| ≤ 1 * |y| + C := by simpa only [one_mul] using hC
  have hp := hreg.measurable
  set F : ℝ → ℝ := fun x ↦ ∫ u, p (x + u) ∂γ with hFdef
  set F' : ℝ → ℝ := fun x ↦ ∫ u, u * p (x + u) ∂γ
  have hF : ∀ x, HasDerivAt F (F' x) x := hasDerivAt_integral_comp_add_gaussianReal hp hg
  have hint (v x : ℝ) : ∫ u, (v - p (x + u)) ∂γ = v - F x := by
    rw [integral_sub (integrable_const _) (integrable_comp_add_gaussianReal hp hg x)]; simp [F]
  have hopt : IsBestResponse F φ := fun v x ↦ by
    have := hprofit v x
    rwa [integral_mul_const, integral_mul_const, hint, hint, mul_comm, mul_comm _ (φ v)] at this
  have hX : MemLp (fun z : ℝ × ℝ ↦ 2 * p (φ z.1 + z.2) - z.1 - z.2) 2 ν :=
    ((hreg.memLp.const_mul 2).sub memLp_fst_prod_gaussianReal).sub memLp_snd_prod_gaussianReal
  have hzero : ∫ z : ℝ × ℝ, (2 * p (φ z.1 + z.2) - z.1 - z.2) ^ 2 ∂ν = 0 :=
    le_antisymm (by
      rw [integral_sq_two_mul_sub hreg]
      linarith [half_le_integral_mul hreg hF (fun _ ↦ rfl) hopt hint])
      (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hX.integrable_sq] at hzero
  obtain ⟨v₀, hv₀⟩ := (Measure.ae_ae_of_ae_prod hzero).exists
  set b := φ v₀ - v₀ with hb
  have hpb : ∀ᵐ y, p y = (y - b) / 2 := by
    refine ae_of_ae_comp_add_gaussianReal one_ne_zero (x := φ v₀) (hv₀.mono fun u hu ↦ ?_)
    have : 2 * p (φ v₀ + u) - v₀ - u = 0 := by simpa using hu
    rw [hb]; linarith
  have hFb : ∀ x, F x = (x - b) / 2 := fun x ↦ by
    have i : Integrable (fun u : ℝ ↦ u) γ := (memLp_id_gaussianReal 1).integrable le_rfl
    calc F x = ∫ u, ((x - b) / 2 + u / 2) ∂γ :=
          integral_congr_ae ((ae_comp_add_gaussianReal one_ne_zero hpb x).mono fun u hu ↦ by
            simp only [hu]; ring)
      _ = _ := by
        rw [integral_add (integrable_const _) (i.div_const 2), integral_div 2 (fun u : ℝ ↦ u),
          integral_id_gaussianReal]
        simp
  have hF'b : ∀ x, F' x = 1 / 2 := fun x ↦ by
    refine (hF x).unique ?_
    rw [show F = fun x ↦ (x - b) / 2 from funext hFb]
    exact ((hasDerivAt_id' x).sub_const b).div_const 2
  have hφb : ∀ v, φ v = v + b / 2 := fun v ↦ by
    have := hopt.sub_eq_mul hF v
    rw [hFb, hF'b] at this; linarith
  have hb0 : b = 0 := by have := hφb v₀; linarith
  exact ⟨fun v ↦ by rw [hφb, hb0]; simp, hpb.mono fun y hy ↦ by rw [hy, hb0, sub_zero]⟩

/-- **The one-period Gaussian Kyle equilibrium is unique** (Monteiro–Tourky). Let `V ~ N(m, τ²)` and
`U ~ N(0, σ²)` be independent with `τ, σ > 0`. If a Borel strategy `φ` and a Borel pricing rule `p`
form an equilibrium (the order `φ v` maximises `E[(v − p(x + U)) x]` over every order `x`, at every
value `v`, and `p(φ(V) + U) = E[V | φ(V) + U]` almost surely), then `φ` is Kyle's strategy
`v ↦ (σ/τ)(v − m)` at every `v`, and the price is `m + (τ/(2σ))(φ(V) + U)` almost surely. The
converse, that Kyle's pair is an equilibrium, is `kyleEquilibrium_exists`. The profits in the
optimality hypothesis are Bochner integrals; efficiency gives `p` linear growth almost everywhere
(`IsNormalRegression.exists_growth`), so `p(x + U)` is integrable and they are expected profits,
not a junk `0`. -/
theorem kyleEquilibrium_unique {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℝ) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    {V U : Ω → ℝ} (hV : Measurable V) (hU : Measurable U)
    (hVlaw : μ.map V = gaussianReal m (τ ^ 2)) (hUlaw : μ.map U = gaussianReal 0 (σ ^ 2))
    (hindep : IndepFun V U μ) {φ p : ℝ → ℝ} (hφ : Measurable φ) (hp : Measurable p)
    (hprofit : ∀ v x : ℝ,
      ∫ ω, (v - p (x + U ω)) * x ∂μ ≤ ∫ ω, (v - p (φ v + U ω)) * φ v ∂μ)
    (hefficient : (fun ω ↦ p (φ (V ω) + U ω)) =ᵐ[μ]
      μ[V | MeasurableSpace.comap (fun ω ↦ φ (V ω) + U ω) inferInstance]) :
    (∀ v, φ v = σ / τ * (v - m)) ∧
      (fun ω ↦ p (φ (V ω) + U ω)) =ᵐ[μ] fun ω ↦ m + τ / (2 * σ) * (φ (V ω) + U ω) := by
  have hτ' : (0 : ℝ) < τ := hτ
  have hσ' : (0 : ℝ) < σ := hσ
  have hY : Measurable fun ω ↦ φ (V ω) + U ω := by fun_prop
  have iV : Integrable V μ := by
    have h : MemLp (id : ℝ → ℝ) 1 (μ.map V) := hVlaw ▸ memLp_id_gaussianReal 1
    exact ((memLp_map_measure_iff (by fun_prop) hV.aemeasurable).1 h).integrable le_rfl
  -- the standardised pair
  let Z : Ω → ℝ × ℝ := fun ω ↦ ((V ω - m) / τ, U ω / σ)
  have hZ : Measurable Z := by fun_prop
  have hV1 : μ.map (fun ω ↦ (V ω - m) / τ) = gaussianReal 0 1 :=
    (hasLaw_sub_div_of_gaussianReal ⟨hV.aemeasurable, hVlaw⟩ hτ' (NNReal.coe_pow τ 2)).map_eq
  have hU1 : μ.map (fun ω ↦ U ω / σ) = gaussianReal 0 1 := by
    simpa using
      (hasLaw_sub_div_of_gaussianReal ⟨hU.aemeasurable, hUlaw⟩ hσ' (NNReal.coe_pow σ 2)).map_eq
  have hZlaw : μ.map Z = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    have hi : IndepFun (fun ω ↦ (V ω - m) / τ) (fun ω ↦ U ω / σ) μ :=
      hindep.comp (φ := fun x ↦ (x - m) / (τ : ℝ)) (ψ := fun x ↦ x / (σ : ℝ)) (by fun_prop)
        (by fun_prop)
    have h := (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).1 hi
    rwa [hV1, hU1] at h
  let φ' : ℝ → ℝ := fun t ↦ φ (m + τ * t) / σ
  let p' : ℝ → ℝ := fun y ↦ (p (σ * y) - m) / τ
  have hφ' : Measurable φ' := by fun_prop
  have hp' : Measurable p' := by fun_prop
  have hfl : Measurable fun z : ℝ × ℝ ↦ φ' z.1 + z.2 := by fun_prop
  have eY : ∀ ω, φ' (Z ω).1 + (Z ω).2 = (φ (V ω) + U ω) / σ := fun ω ↦ by
    simp only [φ', Z]; rw [mul_div_cancel₀ _ hτ'.ne', add_sub_cancel]; ring
  have eP : ∀ ω, p' (φ' (Z ω).1 + (Z ω).2) = (p (φ (V ω) + U ω) - m) / τ := fun ω ↦ by
    rw [eY]; simp only [p']; rw [mul_div_cancel₀ _ hσ'.ne']
  have hreg : IsNormalRegression φ' p' := by
    refine (isNormalRegression_iff_condExp (by fun_prop) (by fun_prop) hZlaw hφ' hp').2 ?_
    have hcomap : MeasurableSpace.comap (fun ω ↦ φ' (Z ω).1 + (Z ω).2) inferInstance
        = MeasurableSpace.comap (fun ω ↦ φ (V ω) + U ω) inferInstance := by
      simp only [eY]
      refine le_antisymm (measurable_iff_comap_le.1 ((comap_measurable _).div_const _))
        (measurable_iff_comap_le.1 ?_)
      convert (comap_measurable fun ω ↦ (φ (V ω) + U ω) / (σ : ℝ)).mul_const (σ : ℝ) using 2 with ω
      exact (div_mul_cancel₀ _ hσ'.ne').symm
    change (fun ω ↦ p' (φ' (Z ω).1 + (Z ω).2)) =ᵐ[μ] μ[fun ω ↦ (V ω - m) / τ |
      MeasurableSpace.comap (fun ω ↦ φ' (Z ω).1 + (Z ω).2) inferInstance]
    rw [hcomap, show (fun ω ↦ (V ω - m) / (τ : ℝ)) = (τ : ℝ)⁻¹ • (V - fun _ ↦ m) from
      funext fun ω ↦ div_eq_inv_mul _ _]
    filter_upwards [hefficient, condExp_smul (τ : ℝ)⁻¹ (V - fun _ ↦ m)
      (MeasurableSpace.comap (fun ω ↦ φ (V ω) + U ω) inferInstance), condExp_sub iV
      (integrable_const m) (MeasurableSpace.comap (fun ω ↦ φ (V ω) + U ω) inferInstance)]
      with ω h1 h2 h3
    rw [h2, Pi.smul_apply, h3, Pi.sub_apply, condExp_const hY.comap_le, eP, h1, smul_eq_mul,
      div_eq_inv_mul]
  have hunit (v w : ℝ) : ∫ u, (v - p' (w + u)) * w ∂(gaussianReal 0 1)
      = (∫ ω, ((m + τ * v) - p (σ * w + U ω)) * (σ * w) ∂μ) / (τ * σ) := by
    rw [← hU1, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)),
      ← integral_div]
    congr 1 with ω
    simp only [p']
    rw [mul_add, mul_div_cancel₀ _ hσ'.ne']
    field_simp
    ring
  obtain ⟨h1, h2⟩ := kyleEquilibrium_unique_standard hreg fun v x ↦ by
    rw [hunit, hunit, show (σ : ℝ) * φ' v = φ (m + τ * v) from mul_div_cancel₀ _ hσ'.ne']
    exact div_le_div_of_nonneg_right (hprofit (m + τ * v) (σ * x)) (by positivity)
  have hφv : ∀ v, φ v = σ / τ * (v - m) := fun v ↦ by
    have := h1 ((v - m) / τ)
    simp only [φ'] at this
    rw [mul_div_cancel₀ _ hτ'.ne', add_sub_cancel, div_eq_iff hσ'.ne'] at this
    rw [this]; ring
  refine ⟨hφv, ?_⟩
  have h3 : ∀ᵐ z ∂((gaussianReal 0 1).prod (gaussianReal 0 1)),
      p' (φ' z.1 + z.2) = (φ' z.1 + z.2) / 2 := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
    exact ae_of_all _ fun v ↦
      ae_comp_add_gaussianReal one_ne_zero (q := fun y ↦ p' y = y / 2) h2 (φ' v)
  rw [← hZlaw] at h3
  filter_upwards [ae_of_ae_map hZ.aemeasurable h3] with ω hω
  rw [eP, eY, div_eq_iff hτ'.ne'] at hω
  have : p (φ (V ω) + U ω) = m + (φ (V ω) + U ω) / σ / 2 * τ := by linarith
  rw [this]; field_simp

/-- **The one-period Gaussian Kyle model has exactly one equilibrium** (Monteiro–Tourky, Theorem
1.1). For independent `V ~ N(m, τ²)` and `U ~ N(0, σ²)` with `τ, σ > 0`, a Borel strategy `φ` and a
Borel pricing rule `p` form an equilibrium if and only if `φ v = (σ/τ)(v − m)` at every `v` and the
price is `m + (τ/(2σ))(φ(V) + U)` almost surely. Existence is `kyleEquilibrium_exists`; it passes to
every `p` with that price because the order flow has the same null sets as Lebesgue measure. -/
theorem kyleEquilibrium_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℝ) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    {V U : Ω → ℝ} (hV : Measurable V) (hU : Measurable U)
    (hVlaw : μ.map V = gaussianReal m (τ ^ 2)) (hUlaw : μ.map U = gaussianReal 0 (σ ^ 2))
    (hindep : IndepFun V U μ) {φ p : ℝ → ℝ} (hφ : Measurable φ) (hp : Measurable p) :
    ((∀ v x : ℝ, ∫ ω, (v - p (x + U ω)) * x ∂μ ≤ ∫ ω, (v - p (φ v + U ω)) * φ v ∂μ) ∧
      (fun ω ↦ p (φ (V ω) + U ω)) =ᵐ[μ]
        μ[V | MeasurableSpace.comap (fun ω ↦ φ (V ω) + U ω) inferInstance]) ↔
    (∀ v, φ v = σ / τ * (v - m)) ∧
      (fun ω ↦ p (φ (V ω) + U ω)) =ᵐ[μ] fun ω ↦ m + τ / (2 * σ) * (φ (V ω) + U ω) := by
  refine ⟨fun h ↦ kyleEquilibrium_unique μ m hτ hσ hV hU hVlaw hUlaw hindep hφ hp h.1 h.2,
    fun ⟨hφv, hprice⟩ ↦ ?_⟩
  obtain ⟨φ₀, p₀, -, hp₀, hφ₀, hp₀y, hprofit, heff, -⟩ :=
    kyleEquilibrium_exists m hτ hσ hV hU hVlaw hUlaw hindep
  obtain rfl : φ = φ₀ := funext fun v ↦ (hφv v).trans (hφ₀ v).symm
  have hσ2 : σ ^ 2 ≠ 0 := (pow_pos hσ 2).ne'
  have hY : (fun ω ↦ p (φ (V ω) + U ω)) =ᵐ[μ] fun ω ↦ p₀ (φ (V ω) + U ω) :=
    hprice.trans (ae_of_all _ fun ω ↦ (hp₀y _).symm)
  have hpp : ∀ᵐ y, p y = p₀ y := by
    have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hU.aemeasurable).1 hindep
    rw [hVlaw, hUlaw] at hlaw
    have h : ∀ᵐ z ∂(μ.map fun ω ↦ (V ω, U ω)), p (φ z.1 + z.2) = p₀ (φ z.1 + z.2) :=
      (ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) (by fun_prop))).2 hY
    rw [hlaw] at h
    obtain ⟨v, hv⟩ := (Measure.ae_ae_of_ae_prod h).exists
    exact ae_of_ae_comp_add_gaussianReal hσ2 (x := φ v) hv
  have hshift (v x : ℝ) : ∫ ω, (v - p (x + U ω)) * x ∂μ = ∫ ω, (v - p₀ (x + U ω)) * x ∂μ := by
    have h := ae_comp_add_gaussianReal (m := 0) hσ2 hpp x
    rw [← hUlaw] at h
    exact integral_congr_ae ((ae_of_ae_map hU.aemeasurable h).mono fun ω hω ↦ by simp only [hω])
  exact ⟨fun v x ↦ by rw [hshift, hshift]; exact hprofit v x, hY.trans heff⟩

end MathFinLib
