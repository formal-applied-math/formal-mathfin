/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Models.Rates.GSRPiecewiseVol
public import MathFinLib.Models.Rates.GSRBondPriceAt
public import MathFinLib.Models.Rates.Jamshidian
public import MathFinLib.Pricing.WienerIntegralForwardMeasure

/-!
# GSR bond price with an `n`-piece piecewise-constant volatility

`Models/Rates/GSRPiecewiseVol.lean` prices the zero-coupon bond when the volatility is two-piece
(`σ₁` on `(0, T*]`, `σ₂` on `(T*, T]`), and `Models/Rates/GSRBondPriceAt.lean` prices it at a time
`t` and under the `t`-forward measure in that case. This file generalizes the chain to a volatility
piecewise constant over a **list** of breakpoints, the finitely-many-pieces GSR, with the n-piece
short rate under the n-piece forward measure as the headline: the law the bond put consumes.

A volatility specification is a pair of lists `σ` (the `n` pieces) and `ts` (the `n − 1`
breakpoints) with the breakpoints strictly increasing (`GsrVolSpec`). The breakpoints may lie beyond
the maturity, so one volatility curve prices the bonds of every maturity:

* `gsrSigmaN` is piecewise constant, with `gsrSigmaN [σ₁, σ₂] [T*] = gsrSigma` the bridge to
  `GSRPiecewiseVol.lean`; the n-piece kernels are the Vasicek kernels weighted by `gsrSigmaN`.
* the integral of `(σN g)²` over a window has the closed form `stepVariance`, for every continuous
  `g` with a known antiderivative of `g²` (`integral_sq_gsrSigmaN_mul`), by one induction over the
  breakpoints. `gsrBondVN` and `gsrShortRateVN` are its two instances, for the kernel of the
  integrated rate and that of the short rate; at one breakpoint `T*` they are `gsrBondVIoc`, for
  `T* ≤ T`, and `gsrShortRateV`, for `0 ≤ T*` and `0 ≤ t`.
* the bond price and the laws of the rates carry over with the closed forms in the variance slot.

## Main definitions

* `GsrVolSpec`: the breakpoint-list hypothesis object (length pairing, strict increase).
* `stepVariance`: the closed form of the integral of `(σN g)²` over a window.
* `gsrSigmaN`, `gsrKernelN`, `gsrShortKernelN`: the n-piece volatility and the two kernels;
  `gsrKernelNLp`, `gsrShortKernelNLp`: the kernels as `L²` elements of their time window.
* `gsrBondVN`, `gsrShortRateVN`: the closed-form variances over a window.
* `gsrIntegratedRateN`, `gsrShortRateN`, `gsrBondAN`: the integrated rate, the short rate and the
  affine coefficient in their n-piece forms.

## Main results

* `integral_sq_gsrSigmaN_mul` — the integral of `(σN g)²` over a window, by induction over the
  breakpoints; `gsrKernelN_integral_sq_Ioc_eq`, `gsrShortKernelN_integral_sq_eq` — its instances for
  the two kernels.
* `gsrBondVN_two`, `gsrShortRateVN_two`, `gsrIntegratedRateN_two` — at one breakpoint `T*` the
  n-piece objects are `gsrBondVIoc` (for `T* ≤ T`), `gsrShortRateV` (for `0 ≤ T*` and `0 ≤ t`) and
  `gsrIntegratedRate` (the bridge).
* `gsrBondPriceN_eq`, `gsrIntegratedRateN_hasLaw_gaussian` — the bond price at `0` and the law of
  the integrated rate.
* `gsrShortRateN_hasLaw_forwardMeasure` — the headline: under the `t`-forward measure of the
  n-piece bank account (`forwardMeasure`, the bond-numéraire change of measure
  `forwardMeasure_price`, through `hasLaw_forwardMeasure_wienerIntegralLp`), the n-piece short
  rate stays Gaussian with the same variance, the mean shifted by minus the covariance with
  `∫₀ᵗ r`.
* `bondPrice_gsrN`, `value_bondPut_gsrN` — the affine bond price at `t` and the bond put (the
  `HasBondPrice` instantiation), for positive breakpoints and a nonzero first piece.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  section 3.3
* [The QuantLib contributors, *QuantLib*][QuantLib], Gsr model

## Tags

Gaussian short rate, GSR model, piecewise-constant volatility, term structure of volatility,
forward measure, bond price, Wiener integral, MSC 91G30, MSC 60H05, JEL E43
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
open scoped InnerProductSpace
open WienerIntegralL2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-! ### The n-piece volatility specification and the volatility itself -/

/-- A **piecewise-constant volatility specification**: `σ.length` volatility pieces separated by
`σ.length − 1` strictly increasing breakpoints. -/
structure GsrVolSpec (σ ts : List ℝ) : Prop where
  /-- the pieces pair with the breakpoints -/
  len : σ.length = ts.length + 1
  /-- the breakpoints strictly increase: the ordering is part of what a breakpoint specification
  means; the proofs do not need it -/
  incr : ts.Pairwise (· < ·)

/-- **The `n`-piece piecewise-constant volatility**: `σᵢ` on `(tsᵢ₋₁, tsᵢ]` with `ts₀ = −∞` and
`tsₙ = ∞`, the pieces consumed one breakpoint at a time. One piece with no breakpoints is the
constant volatility. When the lengths do not pair the value is junk (the theorems assume
`GsrVolSpec`): the first piece whose breakpoint is at or above `u` is still read, so
`gsrSigmaN [1] [5] 0 = 1`, and past every breakpoint that has a piece the value is `0`. -/
noncomputable def gsrSigmaN : List ℝ → List ℝ → ℝ → ℝ
  | σ :: σs, t :: ts, u => if u ≤ t then σ else gsrSigmaN σs ts u
  | [σ], [], _ => σ
  | _, _, _ => 0

@[simp] private lemma gsrSigmaN_nil (ts : List ℝ) (u : ℝ) : gsrSigmaN [] ts u = 0 := by
  cases ts <;> simp [gsrSigmaN]

@[simp] private lemma gsrSigmaN_cons_nil (a b : ℝ) (σs : List ℝ) (u : ℝ) :
    gsrSigmaN (a :: b :: σs) [] u = 0 := by
  simp [gsrSigmaN]

@[simp] private lemma gsrSigmaN_single (σ u : ℝ) : gsrSigmaN [σ] [] u = σ := by
  simp [gsrSigmaN]

@[simp] private lemma gsrSigmaN_cons_cons (σ : ℝ) (σs ts : List ℝ) (t u : ℝ) :
    gsrSigmaN (σ :: σs) (t :: ts) u = if u ≤ t then σ else gsrSigmaN σs ts u := by
  simp [gsrSigmaN]

/-- `gsrSigmaN` is measurable: at each step an `ite` on `{u | u ≤ t}` whose then-branch is
constant and whose else-branch is the measurable tail. -/
lemma gsrSigmaN_measurable (σ ts : List ℝ) : Measurable (gsrSigmaN σ ts) := by
  induction ts generalizing σ with
  | nil =>
    cases σ with
    | nil => exact measurable_const
    | cons a σs =>
      cases σs with
      | nil => exact measurable_const
      | cons b _ => exact measurable_const
  | cons t ts ih =>
    cases σ with
    | nil => exact measurable_const
    | cons a σs =>
      have h : gsrSigmaN (a :: σs) (t :: ts) = fun u => if u ≤ t then (a:ℝ)
          else gsrSigmaN σs ts u := by
        funext u; simp [gsrSigmaN]
      rw [h]
      exact Measurable.ite measurableSet_Iic measurable_const (ih σs)

/-- The `n`-piece volatility is bounded by the largest absolute piece value, whatever the
breakpoints and the point. -/
lemma abs_gsrSigmaN_le (σ ts : List ℝ) (u : ℝ) :
    |gsrSigmaN σ ts u| ≤ (σ.map abs).foldr max 0 := by
  induction ts generalizing σ with
  | nil =>
    cases σ with
    | nil => simp
    | cons a σs =>
      cases σs with
      | nil => simp
      | cons b _ => simp
  | cons t ts ih =>
    cases σ with
    | nil => simp
    | cons a σs =>
      simp only [gsrSigmaN_cons_cons]
      split
      · exact le_max_left _ _
      · exact le_trans (ih σs) (le_max_right _ _)

/-! ### The variance of a kernel weighted by the volatility -/

/-- **The integral of `(σN g)²` over a window `(a, b]` in closed form**, for `G` an antiderivative
of `g²`: the sum over the volatility pieces of `σᵢ²·(G(mᵢ) − G(mᵢ₋₁))`, the left end of the window
sliding over `max a (min t b)` at each breakpoint `t`. A piece left of `a` or beyond `b` contributes
nothing. Read the value only under `a ≤ b`: on an empty window it can be negative. -/
noncomputable def stepVariance (G : ℝ → ℝ) (b : ℝ) : ℝ → List ℝ → List ℝ → ℝ
  | a, [σ], [] => σ ^ 2 * (G b - G a)
  | a, σ :: σs, t :: ts => σ ^ 2 * (G (max a (min t b)) - G a)
      + stepVariance G b (max a (min t b)) σs ts
  | _, _, _ => 0

@[simp] private lemma stepVariance_single (G : ℝ → ℝ) (a b σ : ℝ) :
    stepVariance G b a [σ] [] = σ ^ 2 * (G b - G a) := by
  simp [stepVariance]

@[simp] private lemma stepVariance_cons_cons (G : ℝ → ℝ) (a b σ : ℝ) (σs : List ℝ) (t : ℝ)
    (ts : List ℝ) : stepVariance G b a (σ :: σs) (t :: ts)
      = σ ^ 2 * (G (max a (min t b)) - G a) + stepVariance G b (max a (min t b)) σs ts := by
  simp [stepVariance]

/-- The square of a continuous kernel weighted by the volatility is integrable on a window. -/
private lemma integrableOn_sq_gsrSigmaN_mul {g : ℝ → ℝ} (hg : Continuous g) (σ ts : List ℝ)
    (a b : ℝ) : IntegrableOn (fun u ↦ (gsrSigmaN σ ts u * g u) ^ 2) (Set.Ioc a b) := by
  have h : IntegrableOn (fun u ↦ g u ^ 2) (Set.Ioc a b) := (hg.pow 2).integrableOn_Ioc
  refine Integrable.mono' (Integrable.const_mul h ((σ.map abs).foldr max 0 ^ 2))
    (((gsrSigmaN_measurable σ ts).mul hg.measurable).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
  exact mul_le_mul_of_nonneg_right
    (sq_le_sq.2 ((abs_gsrSigmaN_le σ ts u).trans (le_abs_self _))) (sq_nonneg _)

/-- **The variance integral, by induction over the breakpoints.** Let `g` be continuous and `G` an
antiderivative of `g²`. The integral of `(σN g)²` over `(a, b]` is `stepVariance G b a σ ts`. The
breakpoints may lie anywhere, inside or outside the window. -/
theorem integral_sq_gsrSigmaN_mul {g G : ℝ → ℝ} (hg : Continuous g)
    (hG : ∀ x y, ∫ u in x..y, g u ^ 2 = G y - G x) {σ ts : List ℝ}
    (hlen : σ.length = ts.length + 1) {a b : ℝ} (ha : a ≤ b) :
    ∫ u in Set.Ioc a b, (gsrSigmaN σ ts u * g u) ^ 2 = stepVariance G b a σ ts := by
  induction ts generalizing σ a with
  | nil =>
    cases σ with
    | nil => exact absurd hlen (by simp)
    | cons x xs =>
      cases xs with
      | nil =>
        simp only [gsrSigmaN_single, mul_pow, stepVariance_single]
        rw [integral_const_mul, ← intervalIntegral.integral_of_le ha, hG]
      | cons y ys => exact absurd hlen (by simp)
  | cons t ts ih =>
    cases σ with
    | nil => exact absurd hlen (by simp)
    | cons x xs =>
      have ham : a ≤ max a (min t b) := le_max_left _ _
      have hmb : max a (min t b) ≤ b := max_le ha (min_le_right t b)
      -- before the breakpoint the volatility is the first piece, after it that of the tail
      have h1 : Set.EqOn (fun u ↦ (gsrSigmaN (x :: xs) (t :: ts) u * g u) ^ 2)
          (fun u ↦ x ^ 2 * g u ^ 2) (Set.Ioc a (max a (min t b))) := fun u hu ↦ by
        have hut : u ≤ t :=
          ((le_max_iff.1 hu.2).resolve_left (not_le.2 hu.1)).trans (min_le_left t b)
        simp only [gsrSigmaN_cons_cons, ite_eq_left hut, mul_pow]
      have h2 : Set.EqOn (fun u ↦ (gsrSigmaN (x :: xs) (t :: ts) u * g u) ^ 2)
          (fun u ↦ (gsrSigmaN xs ts u * g u) ^ 2) (Set.Ioc (max a (min t b)) b) := fun u hu ↦ by
        have hut : t < u := (min_lt_iff.1 ((le_max_right a _).trans_lt hu.1)).resolve_right
          (not_lt.2 hu.2)
        simp only [gsrSigmaN_cons_cons, ite_eq_right (not_le.2 hut)]
      rw [← Set.Ioc_union_Ioc_eq_Ioc ham hmb, setIntegral_union
          (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (integrableOn_sq_gsrSigmaN_mul hg _ _ _ _) (integrableOn_sq_gsrSigmaN_mul hg _ _ _ _),
        setIntegral_congr_fun measurableSet_Ioc h1, setIntegral_congr_fun measurableSet_Ioc h2,
        ih (by simpa using hlen) hmb, integral_const_mul, ← intervalIntegral.integral_of_le ham, hG,
        stepVariance_cons_cons]

/-- The closed form is nonnegative on a window, for an increasing `G`. -/
private lemma stepVariance_nonneg {G : ℝ → ℝ} (hG : Monotone G) {σ ts : List ℝ}
    (hlen : σ.length = ts.length + 1) {a b : ℝ} (ha : a ≤ b) : 0 ≤ stepVariance G b a σ ts := by
  induction ts generalizing σ a with
  | nil =>
    cases σ with
    | nil => exact absurd hlen (by simp)
    | cons x xs =>
      cases xs with
      | nil =>
        rw [stepVariance_single]
        exact mul_nonneg (sq_nonneg x) (sub_nonneg.2 (hG ha))
      | cons _ _ => exact absurd hlen (by simp)
  | cons t ts ih =>
    cases σ with
    | nil => exact absurd hlen (by simp)
    | cons x xs =>
      rw [stepVariance_cons_cons]
      exact add_nonneg (mul_nonneg (sq_nonneg x) (sub_nonneg.2 (hG (le_max_left _ _))))
        (ih (by simpa using hlen) (max_le ha (min_le_right t b)))

/-- The closed form is positive on a nonempty window when `G` is strictly increasing, the first
piece is not zero and every breakpoint is past the start of the window. The later pieces may
vanish. -/
private lemma stepVariance_pos {G : ℝ → ℝ} (hG : StrictMono G) {σ ts : List ℝ}
    (hlen : σ.length = ts.length + 1) (hσ : σ.headD 0 ≠ 0) {a b : ℝ} (hab : a < b)
    (hts : ∀ t ∈ ts, a < t) : 0 < stepVariance G b a σ ts := by
  cases σ with
  | nil => exact absurd hlen (by simp)
  | cons x xs =>
    have hx : 0 < x ^ 2 := by
      have : x ≠ 0 := by simpa using hσ
      positivity
    cases ts with
    | nil =>
      cases xs with
      | nil =>
        rw [stepVariance_single]
        exact mul_pos hx (sub_pos.2 (hG hab))
      | cons _ _ => exact absurd hlen (by simp)
    | cons t ts =>
      have ht : a < min t b := lt_min (hts t (by simp)) hab
      rw [stepVariance_cons_cons, max_eq_right ht.le]
      exact add_pos_of_pos_of_nonneg (mul_pos hx (sub_pos.2 (hG ht)))
        (stepVariance_nonneg hG.monotone (by simpa using hlen) (min_le_right t b))

/-! ### The n-piece kernels are `L²` integrands -/

/-- The **n-piece GSR kernel**: the Vasicek integrated kernel weighted by the `n`-piece
volatility — the deterministic integrand of the diffusion part `∫₀ᵀ σN(u) g(u) dB_u`. -/
noncomputable def gsrKernelN (σ ts : List ℝ) (κ T : ℝ) : ℝ → ℝ :=
  fun u ↦ gsrSigmaN σ ts u * vasicekIntegratedKernel κ T u

/-- The pointwise bound tying the n-piece kernel to the largest absolute piece and `1/κ` — the
shared estimate of the `L²` lemmas below. -/
private lemma abs_gsrKernelN_le {κ : ℝ} (hκ : 0 < κ) (σ ts : List ℝ) (T u : ℝ) (huT : u ≤ T) :
    |gsrKernelN σ ts κ T u| ≤ (σ.map abs).foldr max 0 / κ := by
  have hg : |vasicekIntegratedKernel κ T u| ≤ 1 / κ := by
    unfold vasicekIntegratedKernel
    have hexp_pos : 0 < Real.exp (-(κ * (T - u))) := Real.exp_pos _
    have hexp_le : Real.exp (-(κ * (T - u))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hκ.le (sub_nonneg.2 huT)])
    rw [abs_of_nonneg (div_nonneg (by linarith) hκ.le)]
    exact (div_le_div_iff_of_pos_right hκ).mpr (by linarith)
  rw [gsrKernelN, abs_mul]
  calc |gsrSigmaN σ ts u| * |vasicekIntegratedKernel κ T u|
      ≤ (σ.map abs).foldr max 0 * (1 / κ) :=
        mul_le_mul (abs_gsrSigmaN_le σ ts u) hg (abs_nonneg _)
          (le_trans (abs_nonneg _) (abs_gsrSigmaN_le σ ts u))
    _ = (σ.map abs).foldr max 0 / κ := by ring

/-- The n-piece kernel is in `L²` on any window `(x, T]`, empty or not: the estimate
`|σN(u) g(u)| ≤ max |σᵢ| / κ` is global (`u ≤ T` at every window point). -/
private lemma gsrKernelN_memLp_Ioc {κ : ℝ} (hκ : 0 < κ) (σ ts : List ℝ) (T x : ℝ) :
    MemLp (gsrKernelN σ ts κ T) 2 (volume.restrict (Set.Ioc x T)) := by
  refine (memLp_top_of_bound
    (by unfold gsrKernelN
        exact ((gsrSigmaN_measurable σ ts).mul (by
          unfold vasicekIntegratedKernel; fun_prop)).aestronglyMeasurable)
    ((σ.map abs).foldr max 0 / κ) ?_).mono_exponent le_top
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu ↦ ?_)
  exact abs_gsrKernelN_le hκ σ ts T u hu.2

/-- The n-piece kernel is in `L²((0, T])` (`gsrKernelN_memLp_Ioc` at `x = 0`). -/
lemma gsrKernelN_memLp {κ : ℝ} (hκ : 0 < κ) (σ ts : List ℝ) (T : ℝ≥0) :
    MemLp (gsrKernelN σ ts κ (T : ℝ)) 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) :=
  gsrKernelN_memLp_Ioc hκ σ ts (T : ℝ) 0

/-- The n-piece kernel as an element of `L²((0, T])`. -/
noncomputable def gsrKernelNLp {κ : ℝ} (hκ : 0 < κ) (σ ts : List ℝ) (T : ℝ≥0) :
    Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) :=
  (gsrKernelN_memLp hκ σ ts T).toLp _

lemma gsrKernelNLp_coeFn {κ : ℝ} (hκ : 0 < κ) (σ ts : List ℝ) (T : ℝ≥0) :
    gsrKernelNLp hκ σ ts T =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) T)]
      gsrKernelN σ ts κ (T : ℝ) :=
  (gsrKernelN_memLp hκ σ ts T).coeFn_toLp

/-! ### The bond-side variance -/

/-- **The `n`-piece closed-form bond variance over a window `(a, T]`**: `stepVariance` at
`F = vasicekIntegratedKernelSqAntideriv κ T`, the antiderivative of `g²`. The breakpoints may lie
beyond `T`. Read the value only under `a ≤ T`. -/
noncomputable def gsrBondVN (κ T a : ℝ) (σ ts : List ℝ) : ℝ :=
  stepVariance (vasicekIntegratedKernelSqAntideriv κ T) T a σ ts

/-- **The variance integral over a window.** For a `GsrVolSpec` volatility and `a ≤ T`, the squared
`L²` norm of the n-piece kernel over `(a, T]` is the closed form `gsrBondVN`
(`integral_sq_gsrSigmaN_mul`, each piece by `integral_vasicekIntegratedKernel_sq_eq_sub`). -/
theorem gsrKernelN_integral_sq_Ioc_eq {κ : ℝ} (hκ : 0 < κ) {σ ts : List ℝ}
    (hspec : GsrVolSpec σ ts) {a T : ℝ} (haT : a ≤ T) :
    ∫ u in Set.Ioc a T, (gsrKernelN σ ts κ T u) ^ 2 = gsrBondVN κ T a σ ts :=
  integral_sq_gsrSigmaN_mul (by unfold vasicekIntegratedKernel; fun_prop)
    (fun x y ↦ integral_vasicekIntegratedKernel_sq_eq_sub κ T x y hκ.ne') hspec.len haT

/-! ### The bridge to the two-piece module -/

/-- **The two-piece n-piece volatility is `gsrSigma`.** -/
lemma gsrSigmaN_two (σ1 σ2 Tstar u : ℝ) :
    gsrSigmaN [σ1, σ2] [Tstar] u = gsrSigma σ1 σ2 Tstar u := by
  simp only [gsrSigmaN_cons_cons, gsrSigmaN_single, gsrSigma]

/-- **The two-piece n-piece kernel is `gsrKernel`.** -/
lemma gsrKernelN_two (σ1 σ2 Tstar κ T : ℝ) :
    gsrKernelN [σ1, σ2] [Tstar] κ T = gsrKernel σ1 σ2 Tstar κ T := by
  funext u
  simp only [gsrKernelN, gsrKernel, gsrSigmaN_two]

/-- **The two-piece n-piece kernel in `L²` is `gsrKernelLp`.** -/
lemma gsrKernelNLp_two {κ : ℝ} (hκ : 0 < κ) (σ1 σ2 Tstar : ℝ) (T : ℝ≥0) :
    gsrKernelNLp hκ [σ1, σ2] [Tstar] T = gsrKernelLp hκ σ1 σ2 Tstar T :=
  MemLp.toLp_eq_toLp_iff (gsrKernelN_memLp hκ [σ1, σ2] [Tstar] T)
    (gsrKernel_memLp hκ σ1 σ2 Tstar T) |>.mpr
    (by rw [gsrKernelN_two])

/-- **The n-piece closed form at one breakpoint is the window variance `gsrBondVIoc`**, for a
breakpoint at or before the maturity, as in the two-piece module. -/
lemma gsrBondVN_two {Tstar T : ℝ} (hTstar : Tstar ≤ T) (κ σ1 σ2 a : ℝ) :
    gsrBondVN κ T a [σ1, σ2] [Tstar] = gsrBondVIoc κ σ1 σ2 Tstar a T := by
  rw [gsrBondVN, stepVariance_cons_cons, stepVariance_single, min_eq_left hTstar, gsrBondVIoc]

/-- **The n-piece closed form at one breakpoint from `0` is `gsrBondV`.** -/
lemma gsrBondVN_two_zero {Tstar T : ℝ} (hTstar0 : 0 ≤ Tstar) (hTstar : Tstar ≤ T) (κ σ1 σ2 : ℝ) :
    gsrBondVN κ T 0 [σ1, σ2] [Tstar] = gsrBondV κ σ1 σ2 Tstar T := by
  rw [gsrBondVN_two hTstar, gsrBondVIoc_zero hTstar0]

/-- **One volatility piece is Vasicek's variance**: the closed form over `(0, T]` at a single
piece is `σ²·vasicekBondV κ T` — the telescoped `gsrBondV` at `σ₁ = σ₂`
(`gsrBondV_self`). -/
lemma gsrBondVN_one (κ σ T : ℝ) :
    gsrBondVN κ T 0 [σ] [] = σ ^ 2 * vasicekBondV κ T := by
  have h : gsrBondVN κ T 0 [σ] [] = gsrBondV κ σ σ 0 T := by
    simp only [gsrBondVN, stepVariance_single, gsrBondV]
    ring
  rw [h, gsrBondV_self]

/-! ### The n-piece integrated short rate and the bond price at `0` -/

/-- **The n-piece GSR integrated short rate**, defined by its Wiener representation: the Vasicek
mean (unchanged) plus the Wiener integral of the n-piece kernel. That this is `∫₀ᵀ r_s ds` for
the solution of the n-piece GSR SDE is the modelling bridge, cited, not derived, as for
`gsrIntegratedRate`. -/
noncomputable def gsrIntegratedRateN (hB : IsPreBrownianReal B μ) (r₀ θ : ℝ) {κ : ℝ}
    (hκ : 0 < κ) (σ ts : List ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  vasicekIntegratedMean r₀ θ κ (T : ℝ)
    + wienerIntegralLp B hB T (gsrKernelNLp hκ σ ts T) ω

private lemma gsrKernelNLp_integral_sq {κ : ℝ} (hκ : 0 < κ) {σ ts : List ℝ}
    (hspec : GsrVolSpec σ ts) (T : ℝ≥0) :
    (∫ u in Set.Ioc (0 : ℝ) (T : ℝ), (gsrKernelNLp hκ σ ts T u) ^ 2 ∂volume)
      = gsrBondVN κ (T : ℝ) 0 σ ts :=
  (gsrKernelN_memLp hκ σ ts T).integral_sq_toLp.trans
    (gsrKernelN_integral_sq_Ioc_eq hκ hspec T.coe_nonneg)

/-- **The n-piece integrated short rate is Gaussian**:
`N(M(T), gsrBondVN κ T 0 σ ts)`, `M` the (unchanged) Vasicek mean. -/
theorem gsrIntegratedRateN_hasLaw_gaussian (hB : IsPreBrownianReal B μ) (r₀ θ : ℝ) {κ : ℝ}
    (hκ : 0 < κ) {σ ts : List ℝ} (hspec : GsrVolSpec σ ts) (T : ℝ≥0) :
    HasLaw (gsrIntegratedRateN hB r₀ θ hκ σ ts T)
      (gaussianReal (vasicekIntegratedMean r₀ θ κ (T : ℝ))
        (gsrBondVN κ (T : ℝ) 0 σ ts).toNNReal) μ := by
  have hW := wienerIntegralLp_hasLaw_gaussian_of_integral_sq hB T
    (gsrKernelNLp hκ σ ts T) (gsrKernelNLp_integral_sq hκ hspec T)
  have hShift := gaussianReal_const_add hW (vasicekIntegratedMean r₀ θ κ (T : ℝ))
  convert hShift using 2 <;> first | rfl | ring

/-- **The n-piece GSR zero-coupon bond price**: the exponential-Gaussian moment
`𝔼_μ[exp(−∫₀ᵀ r_s ds)] = exp(−M(T) + gsrBondVN/2)`, the Wiener bond-price lemma at the n-piece
kernel, whose squared `L²`-norm is `gsrBondVN κ T 0 σ ts` (`gsrKernelN_integral_sq_Ioc_eq`). -/
theorem gsrBondPriceN_eq (hB : IsPreBrownianReal B μ) (r₀ θ : ℝ) {κ : ℝ} (hκ : 0 < κ)
    {σ ts : List ℝ} (hspec : GsrVolSpec σ ts) (T : ℝ≥0) :
    ∫ ω, Real.exp (-(gsrIntegratedRateN hB r₀ θ hκ σ ts T ω)) ∂μ
      = Real.exp (-(vasicekIntegratedMean r₀ θ κ (T : ℝ))
          + gsrBondVN κ (T : ℝ) 0 σ ts / 2) := by
  have h := integral_exp_neg_add_mul_wienerIntegralLp hB T
    (vasicekIntegratedMean r₀ θ κ (T : ℝ)) 1 (gsrKernelNLp hκ σ ts T)
  simp only [one_mul, one_pow] at h
  rwa [gsrKernelNLp_integral_sq hκ hspec T] at h

omit [IsProbabilityMeasure μ] in
/-- **The n-piece integrated rate at one breakpoint is `gsrIntegratedRate`.** -/
lemma gsrIntegratedRateN_two (hB : IsPreBrownianReal B μ) (r₀ θ : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (σ1 σ2 : ℝ) (Tstar T : ℝ≥0) :
    gsrIntegratedRateN hB r₀ θ hκ [σ1, σ2] [(Tstar : ℝ)] T
      = gsrIntegratedRate hB r₀ θ σ1 σ2 hκ Tstar T := by
  change (fun ω ↦ vasicekIntegratedMean r₀ θ κ (T : ℝ)
      + wienerIntegralLp B hB T (gsrKernelNLp hκ [σ1, σ2] [(Tstar : ℝ)] T) ω)
    = (fun ω ↦ vasicekIntegratedMean r₀ θ κ (T : ℝ)
      + wienerIntegralLp B hB T (gsrKernelLp hκ σ1 σ2 (Tstar : ℝ) T) ω)
  rw [gsrKernelNLp_two]

/-! ### The n-piece short-rate kernel -/

/-- The **n-piece GSR short-rate kernel** `u ↦ σN(u)·e^{−κ(t−u)}`: the Vasicek kernel weighted by
the `n`-piece volatility, the integrand of the diffusion part of the short rate `r_t`. -/
noncomputable def gsrShortKernelN (σ ts : List ℝ) (κ t : ℝ) : ℝ → ℝ :=
  fun u ↦ gsrSigmaN σ ts u * vasicekKernel κ t u

/-- The pointwise bound tying the n-piece short-rate kernel to the largest absolute piece
(`κ ≥ 0`, on a window ending at `t`). -/
private lemma abs_gsrShortKernelN_le {κ : ℝ} (hκ : 0 ≤ κ) (σ ts : List ℝ) (t u : ℝ) (hut : u ≤ t) :
    |gsrShortKernelN σ ts κ t u| ≤ (σ.map abs).foldr max 0 := by
  rw [gsrShortKernelN, abs_mul, vasicekKernel,
    abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-(κ * (t - u))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hκ (sub_nonneg.2 hut)])
  calc |gsrSigmaN σ ts u| * Real.exp (-(κ * (t - u)))
      ≤ (σ.map abs).foldr max 0 * 1 :=
        mul_le_mul (abs_gsrSigmaN_le σ ts u) he (Real.exp_pos _).le
          ((abs_nonneg _).trans (abs_gsrSigmaN_le σ ts u))
    _ = (σ.map abs).foldr max 0 := mul_one _

/-- The n-piece short-rate kernel is in `L²((0, t])`, as `gsrShortKernel` is. -/
lemma gsrShortKernelN_memLp {κ : ℝ} (hκ : 0 ≤ κ) (σ ts : List ℝ) (t : ℝ≥0) :
    MemLp (gsrShortKernelN σ ts κ (t : ℝ)) 2 (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))) := by
  refine (memLp_top_of_bound
    (by unfold gsrShortKernelN
        exact ((gsrSigmaN_measurable σ ts).mul (by
          unfold vasicekKernel; fun_prop)).aestronglyMeasurable)
    ((σ.map abs).foldr max 0) ?_).mono_exponent le_top
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu ↦ ?_)
  exact abs_gsrShortKernelN_le hκ σ ts (t : ℝ) u hu.2

/-- The n-piece short-rate kernel as an element of `L²((0, t])`. -/
noncomputable def gsrShortKernelNLp {κ : ℝ} (hκ : 0 ≤ κ) (σ ts : List ℝ) (t : ℝ≥0) :
    Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))) :=
  (gsrShortKernelN_memLp hκ σ ts t).toLp _

lemma gsrShortKernelNLp_coeFn {κ : ℝ} (hκ : 0 ≤ κ) (σ ts : List ℝ) (t : ℝ≥0) :
    gsrShortKernelNLp hκ σ ts t =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) t)]
      gsrShortKernelN σ ts κ (t : ℝ) :=
  (gsrShortKernelN_memLp hκ σ ts t).coeFn_toLp

/-! ### The short-rate variance -/

/-- **The `n`-piece closed-form short-rate variance over a window `(a, t]`**: `stepVariance` at
`G = vasicekKernelSqAntideriv κ t`, the antiderivative of `e^{−2κ(t−·)}`. Read the value only under
`a ≤ t`. -/
noncomputable def gsrShortRateVN (κ t a : ℝ) (σ ts : List ℝ) : ℝ :=
  stepVariance (vasicekKernelSqAntideriv κ t) t a σ ts

/-- The squared short-rate kernel's antiderivative is strictly increasing. -/
private lemma strictMono_vasicekKernelSqAntideriv {κ : ℝ} (hκ : 0 < κ) (T : ℝ) :
    StrictMono (vasicekKernelSqAntideriv κ T) := fun a b hab ↦ by
  unfold vasicekKernelSqAntideriv
  exact div_lt_div_of_pos_right
    (Real.exp_lt_exp.2 (by nlinarith [hκ, (show T - b < T - a by linarith)])) (by positivity)

/-- **The `n`-piece short-rate variance is positive** at a time `t > 0`, when the breakpoints are
positive and the first piece is not zero: then the first piece acts on a part of `(0, t]` of
positive length. The later pieces may vanish. -/
lemma gsrShortRateVN_pos {κ : ℝ} (hκ : 0 < κ) {σ ts : List ℝ} (hspec : GsrVolSpec σ ts)
    (hpos : ∀ u ∈ ts, 0 < u) (hσ : σ.headD 0 ≠ 0) {t : ℝ} (ht : 0 < t) :
    0 < gsrShortRateVN κ t 0 σ ts :=
  stepVariance_pos (strictMono_vasicekKernelSqAntideriv hκ t) hspec.len hσ ht hpos

/-- **The short-rate variance integral over a window**: for a `GsrVolSpec` volatility and `a ≤ t`,
the squared `L²` norm of the n-piece short-rate kernel over `(a, t]` is the closed form
`gsrShortRateVN` (`integral_sq_gsrSigmaN_mul`, each piece by `integral_vasicekKernel_sq_eq_sub`). -/
theorem gsrShortKernelN_integral_sq_eq {κ : ℝ} (hκ : 0 < κ) {σ ts : List ℝ}
    (hspec : GsrVolSpec σ ts) {a t : ℝ} (ha : a ≤ t) :
    ∫ u in Set.Ioc a t, (gsrShortKernelN σ ts κ t u) ^ 2 = gsrShortRateVN κ t a σ ts :=
  integral_sq_gsrSigmaN_mul (by unfold vasicekKernel; fun_prop)
    (fun x y ↦ integral_vasicekKernel_sq_eq_sub κ t x y hκ.ne') hspec.len ha

/-! ### The bridge to the two-piece short-rate side -/

/-- **The two-piece n-piece short-rate kernel is `gsrShortKernel`.** -/
lemma gsrShortKernelN_two (σ1 σ2 Tstar κ t : ℝ) :
    gsrShortKernelN [σ1, σ2] [Tstar] κ t = gsrShortKernel σ1 σ2 Tstar κ t := by
  funext u
  simp only [gsrShortKernelN, gsrShortKernel, gsrSigmaN_two]

/-- **The two-piece n-piece short-rate kernel in `L²` is `gsrShortKernelLp`.** -/
lemma gsrShortKernelNLp_two {κ : ℝ} (hκ : 0 ≤ κ) (σ1 σ2 Tstar : ℝ) (t : ℝ≥0) :
    gsrShortKernelNLp hκ [σ1, σ2] [Tstar] t = gsrShortKernelLp hκ σ1 σ2 Tstar t :=
  MemLp.toLp_eq_toLp_iff (gsrShortKernelN_memLp hκ [σ1, σ2] [Tstar] t)
    (gsrShortKernel_memLp hκ σ1 σ2 Tstar t) |>.mpr
    (by rw [gsrShortKernelN_two])

/-- **The n-piece short-rate closed form at one breakpoint is `gsrShortRateV`**
for `0 ≤ T*` and `0 ≤ t`; the breakpoint may lie beyond `t`, where the `min` slide reproduces
`min T* t`. -/
lemma gsrShortRateVN_two {Tstar t : ℝ} (hTstar : 0 ≤ Tstar) (ht : 0 ≤ t) (κ σ1 σ2 : ℝ) :
    gsrShortRateVN κ t 0 [σ1, σ2] [Tstar] = gsrShortRateV κ σ1 σ2 Tstar t := by
  simp only [gsrShortRateVN, stepVariance_cons_cons, stepVariance_single, gsrShortRateV,
    max_eq_right (le_min hTstar ht)]

/-! ### The n-piece short rate and its laws -/

/-- **The n-piece GSR short rate** `r_t = m_t + ∫₀ᵗ σN(u) e^{−κ(t−u)} dB_u`, in its Wiener
representation (as for `gsrShortRate`). -/
noncomputable def gsrShortRateN (hB : IsPreBrownianReal B μ) (r₀ θ : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (σ ts : List ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  vasicekSDEMean r₀ θ κ (t : ℝ)
    + wienerIntegralLp B hB t (gsrShortKernelNLp hκ.le σ ts t) ω

private lemma gsrShortKernelNLp_integral_sq {κ : ℝ} (hκ : 0 < κ) {σ ts : List ℝ}
    (hspec : GsrVolSpec σ ts) (t : ℝ≥0) :
    (∫ u in Set.Ioc (0 : ℝ) (t : ℝ), (gsrShortKernelNLp hκ.le σ ts t u) ^ 2 ∂volume)
      = gsrShortRateVN κ (t : ℝ) 0 σ ts :=
  (gsrShortKernelN_memLp hκ.le σ ts t).integral_sq_toLp.trans
    (gsrShortKernelN_integral_sq_eq hκ hspec t.coe_nonneg)

/-- **The n-piece short rate is Gaussian**:
`r_t ~ N(m_t, gsrShortRateVN κ t 0 σ ts)`, `m_t` the Vasicek mean. -/
theorem gsrShortRateN_hasLaw_gaussian (hB : IsPreBrownianReal B μ) (r₀ θ : ℝ) {κ : ℝ}
    (hκ : 0 < κ) {σ ts : List ℝ} (hspec : GsrVolSpec σ ts) (t : ℝ≥0) :
    HasLaw (gsrShortRateN hB r₀ θ hκ σ ts t)
      (gaussianReal (vasicekSDEMean r₀ θ κ (t : ℝ))
        (gsrShortRateVN κ (t : ℝ) 0 σ ts).toNNReal) μ := by
  have h := gaussianReal_const_add (wienerIntegralLp_hasLaw_gaussian_of_integral_sq hB t
    (gsrShortKernelNLp hκ.le σ ts t) (gsrShortKernelNLp_integral_sq hκ hspec t))
    (vasicekSDEMean r₀ θ κ (t : ℝ))
  rwa [zero_add] at h

/-- **The n-piece short rate under the `t`-forward measure.** With the forward measure of the
bank account `exp(∫₀ᵗ r)` (`gsrIntegratedRateN`), the n-piece short rate stays Gaussian with the
same variance and its mean shifted by minus the covariance with `∫₀ᵗ r`
(`hasLaw_forwardMeasure_wienerIntegralLp`, the bond-numéraire change of measure
`forwardMeasure_price`): the input of the n-piece bond put.

  `r_t ~ N(m_t − ⟪σN(·)e^{−κ(t−·)}, σN(·)g_t⟫, gsrShortRateVN)`   under `Q^t`. -/
theorem gsrShortRateN_hasLaw_forwardMeasure (hB : IsPreBrownianReal B μ) (r₀ θ : ℝ) {κ : ℝ}
    (hκ : 0 < κ) {σ ts : List ℝ} (hspec : GsrVolSpec σ ts) (t : ℝ≥0) :
    HasLaw (gsrShortRateN hB r₀ θ hκ σ ts t)
      (gaussianReal (vasicekSDEMean r₀ θ κ (t : ℝ)
          - ⟪gsrShortKernelNLp hκ.le σ ts t, gsrKernelNLp hκ σ ts t⟫_ℝ)
        (gsrShortRateVN κ (t : ℝ) 0 σ ts).toNNReal)
      (forwardMeasure μ fun ω ↦ Real.exp (gsrIntegratedRateN hB r₀ θ hκ σ ts t ω)) := by
  have h := hasLaw_forwardMeasure_wienerIntegralLp hB t (vasicekSDEMean r₀ θ κ (t : ℝ))
    (vasicekIntegratedMean r₀ θ κ (t : ℝ)) 1 1 (vasicekSDEMean r₀ θ κ (t : ℝ))
    (gsrShortKernelNLp hκ.le σ ts t) (gsrKernelNLp hκ σ ts t)
    (by simp only [one_mul]; exact gsrShortRateN_hasLaw_gaussian hB r₀ θ hκ hspec t)
  simp only [one_mul, mul_one] at h
  exact h

omit [IsProbabilityMeasure μ] in
/-- **The n-piece short rate at one breakpoint is `gsrShortRate`.** -/
lemma gsrShortRateN_two (hB : IsPreBrownianReal B μ) (r₀ θ : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (σ1 σ2 : ℝ) (Tstar t : ℝ≥0) :
    gsrShortRateN hB r₀ θ hκ [σ1, σ2] [(Tstar : ℝ)] t
      = gsrShortRate hB r₀ θ σ1 σ2 hκ Tstar t := by
  change (fun ω ↦ vasicekSDEMean r₀ θ κ (t : ℝ)
      + wienerIntegralLp B hB t (gsrShortKernelNLp hκ.le [σ1, σ2] [(Tstar : ℝ)] t) ω)
    = (fun ω ↦ vasicekSDEMean r₀ θ κ (t : ℝ)
      + wienerIntegralLp B hB t (gsrShortKernelLp hκ.le σ1 σ2 (Tstar : ℝ) t) ω)
  rw [gsrShortKernelNLp_two]

/-! ### The n-piece bond price at a time `t > 0` -/

/-- **The horizon-`T` n-piece kernel seen from time `t`.** On `(0, t]`, `σN(u) g_T(u) =
σN(u) g_t(u) + B(T − t)·σN(u) e^{−κ(t−u)}`: the Vasicek splitting
(`kernelRestrict_vasicekIntegratedKernelLp`) weighted by the volatility — the volatility
factors cancel pointwise. -/
lemma kernelRestrict_gsrKernelNLp {κ : ℝ} (hκ : 0 < κ) (σ ts : List ℝ) {t T : ℝ≥0}
    (htT : t ≤ T) :
    kernelRestrict htT (gsrKernelNLp hκ σ ts T)
      = gsrKernelNLp hκ σ ts t
        + vasicekBondB κ ((T - t : ℝ≥0) : ℝ) • gsrShortKernelNLp hκ.le σ ts t := by
  refine Lp.ext ?_
  filter_upwards [kernelRestrict_coeFn htT (gsrKernelNLp hκ σ ts T),
    (gsrKernelNLp_coeFn hκ σ ts T).filter_mono (ae_mono (volume_restrict_Ioc_mono htT)),
    Lp.coeFn_add (gsrKernelNLp hκ σ ts t)
      (vasicekBondB κ ((T - t : ℝ≥0) : ℝ) • gsrShortKernelNLp hκ.le σ ts t),
    Lp.coeFn_smul (vasicekBondB κ ((T - t : ℝ≥0) : ℝ)) (gsrShortKernelNLp hκ.le σ ts t),
    gsrKernelNLp_coeFn hκ σ ts t, gsrShortKernelNLp_coeFn hκ.le σ ts t]
    with u h1 h2 h3 h4 h5 h6
  rw [h3, Pi.add_apply, h1, h4, Pi.smul_apply, h5, h6, h2]
  simp only [gsrKernelN, gsrShortKernelN, vasicekIntegratedKernel, vasicekKernel, vasicekBondB,
    smul_eq_mul, NNReal.coe_sub htT]
  have : Real.exp (-(κ * ((T : ℝ) - u)))
      = Real.exp (-(κ * ((t : ℝ) - u))) * Real.exp (-(κ * ((T : ℝ) - t))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]
  field_simp
  ring

/-- **The variance of the remainder**: `∫_t^T (σN g_T)(u)² du = gsrBondVN κ T t σ ts`. -/
lemma integral_sq_gsrKernelNLp_Ioc {κ : ℝ} (hκ : 0 < κ) {σ ts : List ℝ}
    (hspec : GsrVolSpec σ ts) {t T : ℝ≥0} (htT : t ≤ T) :
    ∫ s in Set.Ioc (t : ℝ) T, (gsrKernelNLp hκ σ ts T s) ^ 2
      = gsrBondVN κ (T : ℝ) (t : ℝ) σ ts := by
  rw [integral_congr_ae (g := fun s ↦ (gsrKernelN σ ts κ (T : ℝ) s) ^ 2)
    (((gsrKernelNLp_coeFn hκ σ ts T).filter_mono (ae_mono
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_left t.coe_nonneg) le_rfl))).mono
        fun u hu ↦ congrArg (· ^ 2) hu)]
  exact gsrKernelN_integral_sq_Ioc_eq hκ hspec (NNReal.coe_le_coe.2 htT)

/-- The n-piece GSR affine coefficient at `t` for maturity `T`:
`A(t, T) = exp(−θ(τ − B(τ)) + Var_{(t,T]}/2)`, `τ = T − t`, the variance the n-piece closed form
`gsrBondVN κ T t σ ts`. -/
noncomputable def gsrBondAN (θ κ : ℝ) (σ ts : List ℝ) (t T : ℝ) : ℝ :=
  Real.exp (-(θ * ((T - t) - vasicekBondB κ (T - t))) + gsrBondVN κ T t σ ts / 2)

/-- **The n-piece GSR bond price at time `t`.** Given the information `𝓕_t` of the driving
Brownian motion and a `GsrVolSpec` volatility, the discount factor `exp(−∫₀ᵀ r)` along the n-piece
integrated rate has conditional mean

  `𝔼[exp(−∫₀ᵀ r) | 𝓕_t] = exp(−∫₀ᵗ r)·A(t, T)·exp(−B(T − t)·r_t)`

almost surely, with `r_t` the n-piece short rate in its Wiener representation (`gsrShortRateN`),
`B` Vasicek's coefficient and `A` as in `gsrBondAN` — the instance of
`condExp_exp_neg_wienerIntegralLp` at the n-piece kernels. The measure is read as the pricing
measure; mean reversion and the level `θ` are constant, only the volatility is piecewise. -/
theorem gsrBondPriceN_condExp (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (r₀ θ : ℝ) {κ : ℝ} (hκ : 0 < κ) {σ ts : List ℝ} (hspec : GsrVolSpec σ ts) {t T : ℝ≥0}
    (htT : t ≤ T) :
    μ[fun ω ↦ Real.exp (-gsrIntegratedRateN hB r₀ θ hκ σ ts T ω)
        | Filtration.natural B (fun s ↦ (hBm s).stronglyMeasurable) t]
      =ᵐ[μ] fun ω ↦ Real.exp (-gsrIntegratedRateN hB r₀ θ hκ σ ts t ω)
        * (gsrBondAN θ κ σ ts (t : ℝ) (T : ℝ)
          * Real.exp (-(vasicekBondB κ ((T : ℝ) - t)
            * gsrShortRateN hB r₀ θ hκ σ ts t ω))) := by
  have key := condExp_exp_neg_wienerIntegralLp hB hBm htT (gsrKernelNLp hκ σ ts T)
    (gsrKernelNLp hκ σ ts t) (gsrShortKernelNLp hκ.le σ ts t)
    (kernelRestrict_gsrKernelNLp hκ σ ts htT)
    (integral_sq_gsrKernelNLp_Ioc hκ hspec htT)
    (vasicekIntegratedMean_sub r₀ θ hκ.ne' htT)
  rw [NNReal.coe_sub htT] at key
  simp only [gsrIntegratedRateN, gsrShortRateN, gsrBondAN]
  exact key

end MathFinLib

namespace MathFinLib.Contracts

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {X : ι → ℝ≥0 → Ω → ℝ} {b : ι} {T₀ T₁ : ℝ≥0}

/-- **The n-piece GSR bond price at time `t`.** With `D t = exp(−∫₀ᵗ r)` along the n-piece
integrated rate (`gsrIntegratedRateN`), `𝓕` the natural filtration of the driving Brownian motion
and a `GsrVolSpec` volatility, the price at `t` of one unit paid at `T ≥ t` is
`P(t, T) = A(t, T)·exp(−B(T − t)·r_t)` almost surely, where `r_t` is the short rate in its Wiener
representation (`gsrShortRateN`), `B` is Vasicek's coefficient and `A = gsrBondAN`. The measure is
read as the pricing measure. -/
theorem bondPrice_gsrN (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (r₀ θ : ℝ) {κ : ℝ} (hκ : 0 < κ) {σ ts : List ℝ} (hspec : GsrVolSpec σ ts) {t T : ℝ≥0}
    (htT : t ≤ T) :
    bondPrice μ (Filtration.natural B fun s ↦ (hBm s).stronglyMeasurable)
        (shortRateDiscount (gsrIntegratedRateN hB r₀ θ hκ σ ts)) t T
      =ᵐ[μ] fun ω ↦ gsrBondAN θ κ σ ts (t : ℝ) (T : ℝ)
        * Real.exp (-(vasicekBondB κ ((T : ℝ) - t)
          * gsrShortRateN hB r₀ θ hκ σ ts t ω)) := by
  filter_upwards [gsrBondPriceN_condExp hB hBm r₀ θ hκ hspec htT] with ω h
  change (μ[fun ω ↦ Real.exp (-gsrIntegratedRateN hB r₀ θ hκ σ ts T ω) | _]) ω
    / Real.exp (-gsrIntegratedRateN hB r₀ θ hκ σ ts t ω) = _
  rw [h, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

/-- **The zero-coupon bond put in the `n`-piece GSR model.** With a `GsrVolSpec` volatility whose
breakpoints are positive and whose first piece is not zero (the later pieces may vanish), for
`0 < T₀ < T₁`, a put struck at `k` expiring at `T₀` on the bond `P(T₀, T₁)` (an underlying `b` that
is a.e. the conditional expectation `bondPrice` of the n-piece discount factor) is worth

  `P(0, T₀)·k·Φ(−d₂) − P(0, T₁)·Φ(−d₁)`,   `d₁ = bsd1 F k 0 s 1`,   `d₂ = bsd2 F k 0 s 1`,

with forward price `F = P(0, T₁)/P(0, T₀)` and `s = B(T₁ − T₀)·sd(r_{T₀})`
(`vasicekBondB κ (T₁ − T₀)·√(gsrShortRateVN κ T₀ 0 σ ts)`); `P(0, T) = zeroCurve` are the bond
prices of the model, in closed form in `gsrBondPriceN_eq`. The bond is
`A(T₀, T₁)·exp(−B(T₁ − T₀) r_{T₀})` (`bondPrice_gsrN`) and `r_{T₀}` is Gaussian under the
`T₀`-forward measure with variance `gsrShortRateVN κ T₀ 0 σ ts`
(`gsrShortRateN_hasLaw_forwardMeasure`), so `value_bondPut_wiener` prices the put as a Black put.
The measure is read as the pricing measure. -/
theorem value_bondPut_gsrN (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (r₀ θ : ℝ) {κ : ℝ} (hκ : 0 < κ) {σ ts : List ℝ} (hspec : GsrVolSpec σ ts)
    (hpos : ∀ u ∈ ts, 0 < u) (hσ : σ.headD 0 ≠ 0) (h0 : 0 < T₀) (hT : T₀ < T₁)
    (hb : X b T₀ =ᵐ[μ] bondPrice μ (Filtration.natural B fun s ↦ (hBm s).stronglyMeasurable)
      (shortRateDiscount (gsrIntegratedRateN hB r₀ θ hκ σ ts)) T₀ T₁) {k : ℝ} (hk : 0 < k) :
    (bondPut b T₀ k).value μ (shortRateDiscount (gsrIntegratedRateN hB r₀ θ hκ σ ts)) X
      = zeroCurve μ (shortRateDiscount (gsrIntegratedRateN hB r₀ θ hκ σ ts)) T₀ * k
          * Phi (-bsd2 (zeroCurve μ
              (shortRateDiscount (gsrIntegratedRateN hB r₀ θ hκ σ ts)) T₁
              / zeroCurve μ (shortRateDiscount (gsrIntegratedRateN hB r₀ θ hκ σ ts)) T₀) k 0
            (vasicekBondB κ ((T₁ : ℝ) - T₀)
              * Real.sqrt (gsrShortRateVN κ (T₀ : ℝ) 0 σ ts)) 1)
        - zeroCurve μ (shortRateDiscount (gsrIntegratedRateN hB r₀ θ hκ σ ts)) T₁
          * Phi (-bsd1 (zeroCurve μ
              (shortRateDiscount (gsrIntegratedRateN hB r₀ θ hκ σ ts)) T₁
              / zeroCurve μ (shortRateDiscount (gsrIntegratedRateN hB r₀ θ hκ σ ts)) T₀) k 0
            (vasicekBondB κ ((T₁ : ℝ) - T₀)
              * Real.sqrt (gsrShortRateVN κ (T₀ : ℝ) 0 σ ts)) 1) :=
  value_bondPut_wiener hB hBm (M := fun T ↦ vasicekIntegratedMean r₀ θ κ T)
    (c := fun _ ↦ 1) (g := fun T ↦ gsrKernelNLp hκ σ ts T)
    (fun _ _ ↦ by simp [gsrIntegratedRateN]) hb
    (gsrShortRateVN_pos hκ hspec hpos hσ (t := (T₀ : ℝ)) (NNReal.coe_pos.2 h0))
    (gsrShortRateN_hasLaw_forwardMeasure hB r₀ θ hκ hspec T₀) (Real.exp_pos _)
    (vasicekBondB_pos hκ (sub_pos.2 (NNReal.coe_lt_coe.2 hT))) hk
    (bondPrice_gsrN hB hBm r₀ θ hκ hspec hT.le)

end MathFinLib.Contracts
