/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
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
piecewise constant over a **list** of breakpoints — the finitely-many-pieces GSR that the two-piece
file's scope note calls for — with the n-piece short rate under the n-piece forward measure as the
headline: the law the bond put consumes.

A volatility specification is a pair of lists `σ` (the `n` pieces) and `ts` (the `n − 1`
breakpoints) with the breakpoints strictly increasing and positive (`GsrVolSpec`). Everything then
generalizes by one induction over the breakpoint list:

* `gsrSigmaN` is piecewise constant, with `gsrSigmaN [σ₁, σ₂] [T*] = gsrSigma` the bridge to the
  landed module; the n-piece kernels are the Vasicek kernels weighted by `gsrSigmaN`.
* the variance integrals `∫ (σN · g)²` and `∫ (σN · e^{−κ(t−·)})²` are the closed forms
  `gsrBondVN` and `gsrShortRateVN`, each an induction whose per-piece step is the landed
  antiderivative computation (`integral_vasicekIntegratedKernel_sq_eq_sub`,
  `integral_vasicekKernel_sq_eq_sub`); at one breakpoint the closed forms are the landed
  `gsrBondVIoc` and `gsrShortRateV`.
* the bond price and the laws of the rates carry over with the closed forms in the variance slot.

## Main definitions

* `GsrVolSpec`: the breakpoint-list hypothesis object (length pairing, strict increase,
  positivity).
* `gsrSigmaN`, `gsrKernelN`, `gsrShortKernelN`: the n-piece volatility and the two kernels;
  `gsrKernelNLp`, `gsrShortKernelNLp`: the kernels as `L²` elements of their time window.
* `gsrBondVN`, `gsrShortRateVN`: the closed-form variances over a window, as recursions over the
  breakpoint list.
* `gsrIntegratedRateN`, `gsrShortRateN`, `gsrBondAN`: the integrated rate, the short rate and the
  affine coefficient in their n-piece forms.

## Main results

* `gsrKernelN_integral_sq_Ioc_eq`, `gsrShortKernelN_integral_sq_eq` — the variance integrals as
  the closed forms, by induction over the breakpoints.
* `gsrBondVN_two`, `gsrShortRateVN_two`, `gsrIntegratedRateN_two` — at one breakpoint the n-piece
  objects are the landed two-piece ones (the bridge).
* `gsrBondPriceN_eq`, `gsrIntegratedRateN_hasLaw_gaussian` — the bond price at `0` and the law of
  the integrated rate.
* `gsrShortRateN_hasLaw_forwardMeasure` — the headline: under the `t`-forward measure of the
  n-piece bank account (`forwardMeasure`, the bond-numéraire change of measure
  `forwardMeasure_price`, through `hasLaw_forwardMeasure_wienerIntegralLp`), the n-piece short
  rate stays Gaussian with the same variance, the mean shifted by minus the covariance with
  `∫₀ᵗ r`.
* `bondPrice_gsrN`, `value_bondPut_gsrN` — the affine bond price at `t` and the bond put (the
  `HasBondPrice` instantiation), extending the landed two-piece put.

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
`σ.length − 1` breakpoints, the breakpoints strictly increasing and positive. -/
structure GsrVolSpec (σ ts : List ℝ) : Prop where
  /-- the pieces pair with the breakpoints -/
  len : σ.length = ts.length + 1
  /-- the breakpoints strictly increase -/
  incr : ts.Pairwise (· < ·)
  /-- the breakpoints are positive -/
  pos : ∀ t ∈ ts, 0 < t

/-- **The `n`-piece piecewise-constant volatility**: `σᵢ` on `(tsᵢ₋₁, tsᵢ]` with `ts₀ = −∞` and
`tsₙ = ∞`, the pieces consumed one breakpoint at a time. One piece with no breakpoints is the
constant volatility; list shapes whose lengths do not pair read `0` (junk: the theorems assume
`GsrVolSpec`). -/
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

/-- The squared n-piece kernel is integrable on any window `(x, T]` — measurable and bounded on a
finite-measure set. -/
private lemma gsrKernelN_integrableSq_Ioc {κ : ℝ} (hκ : 0 < κ) (σ ts : List ℝ) (T x : ℝ) :
    IntegrableOn (fun u ↦ (gsrKernelN σ ts κ T u) ^ 2) (Set.Ioc x T) volume := by
  have hg : Measurable (vasicekIntegratedKernel κ T) := by
    unfold vasicekIntegratedKernel; fun_prop
  have hmeas : Measurable fun u ↦ (gsrKernelN σ ts κ T u) ^ 2 := by
    unfold gsrKernelN
    exact ((gsrSigmaN_measurable σ ts).mul hg).pow
      (measurable_const : Measurable fun _ : ℝ => (2 : ℕ))
  refine ⟨hmeas.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := ((σ.map abs).foldr max 0 / κ) ^ 2) ?_⟩
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have hfold : 0 ≤ (σ.map abs).foldr max 0 := by
    induction σ with
    | nil => exact le_refl 0
    | cons a σs ih => exact le_trans (abs_nonneg a) (le_max_left _ _)
  have hC : 0 ≤ (σ.map abs).foldr max 0 / κ := div_nonneg hfold hκ.le
  exact sq_le_sq' (by linarith [hC, abs_nonneg (gsrKernelN σ ts κ T u)])
    (abs_gsrKernelN_le hκ σ ts T u hu.2)

/-! ### The bond-side variance: induction over the breakpoint list -/

/-- **The `n`-piece closed-form bond variance over a window `(a, T]`**: the sum over the
volatility pieces of `σᵢ²·(F(mᵢ) − F(mᵢ₋₁))`, `F = vasicekIntegratedKernelSqAntideriv κ T` the
antiderivative of `g²`, the window's left end sliding over `max a t` at each breakpoint — a piece
entirely left of `a` contributes nothing. Read the value only under `∀ t ∈ ts, t ≤ T` and
`a ≤ T`: a breakpoint above the horizon, or an empty window, makes the recursion junk (it can
be negative, unlike the true variance); the window theorems carry both hypotheses. The
short-side closed form `gsrShortRateVN` needs no breakpoint-against-window condition — its
`min` slide absorbs a breakpoint beyond the window (only `a ≤ t` is assumed there). -/
noncomputable def gsrBondVN (κ T : ℝ) : ℝ → List ℝ → List ℝ → ℝ
  | a, [σ], [] => σ ^ 2 * (vasicekIntegratedKernelSqAntideriv κ T T
      - vasicekIntegratedKernelSqAntideriv κ T a)
  | a, σ :: σs, t :: ts => σ ^ 2 * (vasicekIntegratedKernelSqAntideriv κ T (max a t)
      - vasicekIntegratedKernelSqAntideriv κ T a)
      + gsrBondVN κ T (max a t) σs ts
  | _, _, _ => 0

@[simp] private lemma gsrBondVN_single (κ T a σ : ℝ) :
    gsrBondVN κ T a [σ] [] = σ ^ 2 * (vasicekIntegratedKernelSqAntideriv κ T T
      - vasicekIntegratedKernelSqAntideriv κ T a) := by
  simp [gsrBondVN]

@[simp] private lemma gsrBondVN_cons_cons (κ T a σ : ℝ) (σs : List ℝ) (t : ℝ) (ts : List ℝ) :
    gsrBondVN κ T a (σ :: σs) (t :: ts)
      = σ ^ 2 * (vasicekIntegratedKernelSqAntideriv κ T (max a t)
          - vasicekIntegratedKernelSqAntideriv κ T a)
        + gsrBondVN κ T (max a t) σs ts := by
  simp [gsrBondVN]

/-- **The variance integral over a window, by induction over the breakpoints.** For a
`GsrVolSpec` volatility with every breakpoint at or below the horizon `T` and `a ≤ T`, the
squared `L²` norm of the n-piece kernel over `(a, T]` is the closed form `gsrBondVN`: each piece
is the landed antiderivative computation (`integral_vasicekIntegratedKernel_sq_eq_sub`), and the
base case is the landed two-piece computation `gsrKernel_integral_sq_Ioc_eq` at `σ₁ = σ₂`. -/
theorem gsrKernelN_integral_sq_Ioc_eq {κ : ℝ} (hκ : 0 < κ) {σ ts : List ℝ}
    (hspec : GsrVolSpec σ ts) {a T : ℝ} (haT : a ≤ T) (hhi : ∀ t ∈ ts, t ≤ T) :
    ∫ u in Set.Ioc a T, (gsrKernelN σ ts κ T u) ^ 2 ∂volume = gsrBondVN κ T a σ ts := by
  induction ts generalizing σ a with
  | nil =>
    cases σ with
    | nil => exact absurd hspec.len (by simp)
    | cons x xs =>
      cases xs with
      | nil =>
        have h2 := gsrKernel_integral_sq_Ioc_eq hκ x x a a T haT haT
        simp only [gsrBondVIoc, max_self] at h2
        have hpt : Set.EqOn (fun u ↦ (gsrKernelN [x] [] κ T u) ^ 2)
            (fun u ↦ (gsrKernel x x a κ T u) ^ 2) (Set.Ioc a T) := by
          intro u _
          simp only [gsrKernelN, gsrSigmaN_single, gsrKernel, gsrSigma, ite_self]
        rw [setIntegral_congr_fun measurableSet_Ioc hpt, h2]
        simp only [gsrBondVN_single]
        ring
      | cons y ys => exact absurd hspec.len (by simp)
  | cons t ts ih =>
    cases σ with
    | nil => exact absurd hspec.len (by simp)
    | cons σ1 σs =>
      have hlen : σs.length = ts.length + 1 := by
        simpa [List.length_cons] using hspec.len
      have hspec' : GsrVolSpec σs ts :=
        ⟨hlen, hspec.incr.tail, fun t' ht' ↦ hspec.pos t' (by simp [ht'])⟩
      have htT : t ≤ T := hhi t (by simp)
      have ham : a ≤ max a t := le_max_left _ _
      have hmT : max a t ≤ T := max_le haT htT
      have heq1 : Set.EqOn (fun u ↦ (gsrKernelN (σ1 :: σs) (t :: ts) κ T u) ^ 2)
          (fun u ↦ σ1 ^ 2 * vasicekIntegratedKernel κ T u ^ 2) (Set.Ioc a (max a t)) := by
        intro u hu
        rcases le_total a t with h | h
        · rw [max_eq_right h] at hu
          simp only [gsrKernelN, gsrSigmaN_cons_cons, ite_eq_left hu.2]
          ring
        · rw [max_eq_left h] at hu
          exact absurd hu.1 (not_lt.2 hu.2)
      have heq2 : Set.EqOn (fun u ↦ (gsrKernelN (σ1 :: σs) (t :: ts) κ T u) ^ 2)
          (fun u ↦ (gsrKernelN σs ts κ T u) ^ 2) (Set.Ioc (max a t) T) := by
        intro u hu
        have hut : t < u := lt_of_le_of_lt (le_max_right _ _) hu.1
        simp only [gsrKernelN, gsrSigmaN_cons_cons, ite_eq_right (not_le.2 hut)]
      have hcont (c : ℝ) {x y : ℝ} (hxy : x ≤ y) : IntegrableOn
          (fun u ↦ c * vasicekIntegratedKernel κ T u ^ 2) (Set.Ioc x y) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mp
          (by apply Continuous.intervalIntegrable; unfold vasicekIntegratedKernel; fun_prop)
      have hmeas2 := (gsrKernelN_integrableSq_Ioc hκ σs ts T (max a t)).congr_fun
        heq2.symm measurableSet_Ioc
      have hdisj : Disjoint (Set.Ioc a (max a t)) (Set.Ioc (max a t) T) :=
        Set.disjoint_left.mpr fun x hx1 hx2 ↦ absurd hx2.1 (not_lt.mpr hx1.2)
      rw [← Set.Ioc_union_Ioc_eq_Ioc ham hmT,
        setIntegral_union hdisj
          measurableSet_Ioc ((hcont (σ1 ^ 2) ham).congr_fun heq1.symm measurableSet_Ioc) hmeas2,
        setIntegral_congr_fun measurableSet_Ioc heq1,
        setIntegral_congr_fun measurableSet_Ioc heq2,
        ih (σ := σs) (a := max a t) hspec' hmT (fun t' ht' ↦ hhi t' (by simp [ht'])),
        integral_const_mul, ← intervalIntegral.integral_of_le ham,
        integral_vasicekIntegratedKernel_sq_eq_sub κ T a (max a t) hκ.ne']
      simp

/-- **The core calculus fact**: the `(0, T]`-window squared `L²` norm of the n-piece kernel is
the closed form `gsrBondVN κ T 0 σ ts` (`gsrKernelN_integral_sq_Ioc_eq` on the window `(0, T]`;
the recursion's `max a t` slide makes a breakpoint below the window's left end contribute an
empty first interval, so no hypothesis on a breakpoint against the window's left end is
needed — the landed lemma's `0 ≤ T*` is subsumed; the right-end hypothesis `hhi` remains). -/
theorem gsrKernelN_integral_sq_eq {κ : ℝ} (hκ : 0 < κ) {σ ts : List ℝ}
    (hspec : GsrVolSpec σ ts) {T : ℝ} (hT : 0 ≤ T) (hhi : ∀ t ∈ ts, t ≤ T) :
    ∫ u in Set.Ioc (0 : ℝ) T, (gsrKernelN σ ts κ T u) ^ 2 ∂volume = gsrBondVN κ T 0 σ ts :=
  gsrKernelN_integral_sq_Ioc_eq hκ hspec hT hhi

/-! ### The bridge to the landed two-piece module -/

/-- **The two-piece n-piece volatility is the landed `gsrSigma`.** -/
lemma gsrSigmaN_two (σ1 σ2 Tstar u : ℝ) :
    gsrSigmaN [σ1, σ2] [Tstar] u = gsrSigma σ1 σ2 Tstar u := by
  simp only [gsrSigmaN_cons_cons, gsrSigmaN_single, gsrSigma]

/-- **The two-piece n-piece kernel is the landed `gsrKernel`.** -/
lemma gsrKernelN_two (σ1 σ2 Tstar κ T : ℝ) :
    gsrKernelN [σ1, σ2] [Tstar] κ T = gsrKernel σ1 σ2 Tstar κ T := by
  funext u
  simp only [gsrKernelN, gsrKernel, gsrSigmaN_two]

/-- **The two-piece n-piece kernel in `L²` is the landed `gsrKernelLp`.** -/
lemma gsrKernelNLp_two {κ : ℝ} (hκ : 0 < κ) (σ1 σ2 Tstar : ℝ) (T : ℝ≥0) :
    gsrKernelNLp hκ [σ1, σ2] [Tstar] T = gsrKernelLp hκ σ1 σ2 Tstar T :=
  MemLp.toLp_eq_toLp_iff (gsrKernelN_memLp hκ [σ1, σ2] [Tstar] T)
    (gsrKernel_memLp hκ σ1 σ2 Tstar T) |>.mpr
    (by rw [gsrKernelN_two])

/-- **The n-piece closed form at one breakpoint is the landed window variance** (`gsrBondVIoc`). -/
lemma gsrBondVN_two (κ σ1 σ2 Tstar a T : ℝ) :
    gsrBondVN κ T a [σ1, σ2] [Tstar] = gsrBondVIoc κ σ1 σ2 Tstar a T := by
  simp only [gsrBondVN_cons_cons, gsrBondVN_single, gsrBondVIoc]

/-- **The n-piece closed form at one breakpoint from `0` is the landed `gsrBondV`.** -/
lemma gsrBondVN_two_zero {Tstar : ℝ} (hTstar0 : 0 ≤ Tstar) (κ σ1 σ2 T : ℝ) :
    gsrBondVN κ T 0 [σ1, σ2] [Tstar] = gsrBondV κ σ1 σ2 Tstar T := by
  rw [gsrBondVN_two, gsrBondVIoc_zero hTstar0]

/-- **One volatility piece is Vasicek's variance**: the closed form over `(0, T]` at a single
piece is `σ²·vasicekBondV κ T` — the telescoped `gsrBondV` at `σ₁ = σ₂`
(`gsrBondV_self`). -/
lemma gsrBondVN_one (κ σ Tstar T : ℝ) :
    gsrBondVN κ T 0 [σ] [] = σ ^ 2 * vasicekBondV κ T := by
  have h : gsrBondVN κ T 0 [σ] [] = gsrBondV κ σ σ Tstar T := by
    simp only [gsrBondVN_single, gsrBondV]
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
    (hspec : GsrVolSpec σ ts) (T : ℝ≥0) (hhi : ∀ t ∈ ts, (t : ℝ) ≤ (T : ℝ)) :
    (∫ u in Set.Ioc (0 : ℝ) (T : ℝ), (gsrKernelNLp hκ σ ts T u) ^ 2 ∂volume)
      = gsrBondVN κ (T : ℝ) 0 σ ts := by
  exact (gsrKernelN_memLp hκ σ ts T).integral_sq_toLp.trans
    (gsrKernelN_integral_sq_eq hκ hspec T.coe_nonneg hhi)

/-- **The n-piece integrated short rate is Gaussian**:
`N(M(T), gsrBondVN κ T 0 σ ts)`, `M` the (unchanged) Vasicek mean. -/
theorem gsrIntegratedRateN_hasLaw_gaussian (hB : IsPreBrownianReal B μ) (r₀ θ : ℝ) {κ : ℝ}
    (hκ : 0 < κ) {σ ts : List ℝ} (hspec : GsrVolSpec σ ts) (T : ℝ≥0)
    (hhi : ∀ t ∈ ts, (t : ℝ) ≤ (T : ℝ)) :
    HasLaw (gsrIntegratedRateN hB r₀ θ hκ σ ts T)
      (gaussianReal (vasicekIntegratedMean r₀ θ κ (T : ℝ))
        (gsrBondVN κ (T : ℝ) 0 σ ts).toNNReal) μ := by
  have hW := wienerIntegralLp_hasLaw_gaussian_of_integral_sq hB T
    (gsrKernelNLp hκ σ ts T) (gsrKernelNLp_integral_sq hκ hspec T hhi)
  have hShift := gaussianReal_const_add hW (vasicekIntegratedMean r₀ θ κ (T : ℝ))
  convert hShift using 2 <;> first | rfl | ring

/-- **The n-piece GSR zero-coupon bond price**: the exponential-Gaussian moment
`𝔼_μ[exp(−∫₀ᵀ r_s ds)] = exp(−M(T) + gsrBondVN/2)`, the Wiener bond-price lemma at the n-piece
kernel, whose squared `L²`-norm is `gsrBondVN κ T 0 σ ts` (`gsrKernelN_integral_sq_eq`). -/
theorem gsrBondPriceN_eq (hB : IsPreBrownianReal B μ) (r₀ θ : ℝ) {κ : ℝ} (hκ : 0 < κ)
    {σ ts : List ℝ} (hspec : GsrVolSpec σ ts) (T : ℝ≥0) (hhi : ∀ t ∈ ts, (t : ℝ) ≤ (T : ℝ)) :
    ∫ ω, Real.exp (-(gsrIntegratedRateN hB r₀ θ hκ σ ts T ω)) ∂μ
      = Real.exp (-(vasicekIntegratedMean r₀ θ κ (T : ℝ))
          + gsrBondVN κ (T : ℝ) 0 σ ts / 2) := by
  have h := integral_exp_neg_add_mul_wienerIntegralLp hB T
    (vasicekIntegratedMean r₀ θ κ (T : ℝ)) 1 (gsrKernelNLp hκ σ ts T)
  simp only [one_mul, one_pow] at h
  rwa [gsrKernelNLp_integral_sq hκ hspec T hhi] at h

omit [IsProbabilityMeasure μ] in
/-- **The n-piece integrated rate at one breakpoint is the landed `gsrIntegratedRate`.** -/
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

/-- The n-piece short-rate kernel is in `L²((0, t])`, as the landed two-piece one is. -/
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

/-- The squared n-piece short-rate kernel is integrable on any window `(x, t]`. -/
private lemma gsrShortKernelN_integrableSq_Ioc {κ : ℝ} (hκ : 0 ≤ κ) (σ ts : List ℝ) (t x : ℝ) :
    IntegrableOn (fun u ↦ (gsrShortKernelN σ ts κ t u) ^ 2) (Set.Ioc x t) volume := by
  have hg : Measurable (vasicekKernel κ t) := by
    unfold vasicekKernel; fun_prop
  have hmeas : Measurable fun u ↦ (gsrShortKernelN σ ts κ t u) ^ 2 := by
    unfold gsrShortKernelN
    exact ((gsrSigmaN_measurable σ ts).mul hg).pow
      (measurable_const : Measurable fun _ : ℝ => (2 : ℕ))
  refine ⟨hmeas.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := (σ.map abs).foldr max 0 ^ 2) ?_⟩
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have hfold : 0 ≤ (σ.map abs).foldr max 0 := by
    induction σ with
    | nil => exact le_refl 0
    | cons a σs ih => exact le_trans (abs_nonneg a) (le_max_left _ _)
  exact sq_le_sq' (by linarith [hfold, abs_nonneg (gsrShortKernelN σ ts κ t u)])
    (abs_gsrShortKernelN_le hκ σ ts t u hu.2)

/-! ### The short-rate variance: induction over the breakpoint list -/

/-- **The `n`-piece closed-form short-rate variance over a window `(a, t]`**: the sum over the
pieces of `σᵢ²·(G(mᵢ) − G(mᵢ₋₁))`, `G = vasicekKernelSqAntideriv κ t` the antiderivative of
`e^{−2κ(t−·)}`, the left end sliding over `max a (min τ t)` at each breakpoint `τ` — a piece left
of `a` or beyond the window contributes nothing. Read the value only under `a ≤ t`: an empty
window makes the recursion junk (negative, unlike the true variance `0`); the window theorems
carry that hypothesis. -/
noncomputable def gsrShortRateVN (κ t : ℝ) : ℝ → List ℝ → List ℝ → ℝ
  | a, [σ], [] => σ ^ 2 * (vasicekKernelSqAntideriv κ t t
      - vasicekKernelSqAntideriv κ t a)
  | a, σ :: σs, τ :: ts => σ ^ 2 * (vasicekKernelSqAntideriv κ t (max a (min τ t))
      - vasicekKernelSqAntideriv κ t a)
      + gsrShortRateVN κ t (max a (min τ t)) σs ts
  | _, _, _ => 0

@[simp] private lemma gsrShortRateVN_single (κ t a σ : ℝ) :
    gsrShortRateVN κ t a [σ] [] = σ ^ 2 * (vasicekKernelSqAntideriv κ t t
      - vasicekKernelSqAntideriv κ t a) := by
  simp [gsrShortRateVN]

@[simp] private lemma gsrShortRateVN_cons_cons (κ t a σ : ℝ) (σs : List ℝ) (τ : ℝ)
    (ts : List ℝ) :
    gsrShortRateVN κ t a (σ :: σs) (τ :: ts)
      = σ ^ 2 * (vasicekKernelSqAntideriv κ t (max a (min τ t))
          - vasicekKernelSqAntideriv κ t a)
        + gsrShortRateVN κ t (max a (min τ t)) σs ts := by
  simp [gsrShortRateVN]

/-- The squared short-rate kernel's antiderivative is strictly increasing. -/
private lemma vasicekKernelSqAntideriv_strictMono {κ : ℝ} (hκ : 0 < κ) {T a b : ℝ} (hab : a < b) :
    vasicekKernelSqAntideriv κ T a < vasicekKernelSqAntideriv κ T b := by
  unfold vasicekKernelSqAntideriv
  exact div_lt_div_of_pos_right
    (Real.exp_lt_exp.2 (by nlinarith [hκ, (show T - b < T - a by linarith)])) (by positivity)

/-- The squared short-rate kernel's antiderivative is increasing. -/
private lemma vasicekKernelSqAntideriv_mono {κ : ℝ} (hκ : 0 < κ) {T a b : ℝ} (hab : a ≤ b) :
    vasicekKernelSqAntideriv κ T a ≤ vasicekKernelSqAntideriv κ T b := by
  rcases hab.eq_or_lt with h | h
  · rw [h]
  · exact (vasicekKernelSqAntideriv_strictMono hκ h).le

/-- The `n`-piece short-rate closed form is nonnegative over any window `(a, t]` (`a ≤ t`): each
piece is a squared weight times a `G`-increment over a non-shrinking slide. -/
private lemma gsrShortRateVN_nonneg {κ : ℝ} (hκ : 0 < κ) {σ ts : List ℝ} (hspec : GsrVolSpec σ ts)
    {a t : ℝ} (ha : a ≤ t) :
    0 ≤ gsrShortRateVN κ t a σ ts := by
  induction ts generalizing σ a with
  | nil =>
    cases σ with
    | nil => exact absurd hspec.len (by simp)
    | cons x xs =>
      cases xs with
      | nil =>
        simp only [gsrShortRateVN_single]
        exact mul_nonneg (sq_nonneg x)
          (sub_nonneg.2 (vasicekKernelSqAntideriv_mono hκ ha))
      | cons _ _ => exact absurd hspec.len (by simp)
  | cons τ ts ih =>
    cases σ with
    | nil => exact absurd hspec.len (by simp)
    | cons σ1 σs =>
      have hlen : σs.length = ts.length + 1 := by
        simpa [List.length_cons] using hspec.len
      have hspec' : GsrVolSpec σs ts :=
        ⟨hlen, hspec.incr.tail, fun t' ht' ↦ hspec.pos t' (by simp [ht'])⟩
      simp only [gsrShortRateVN_cons_cons]
      refine add_nonneg (mul_nonneg (sq_nonneg σ1)
        (sub_nonneg.2 (vasicekKernelSqAntideriv_mono hκ (le_max_left a (min τ t))))) ?_
      exact ih (σ := σs) (a := max a (min τ t)) hspec'
        (max_le ha (min_le_right τ t))

/-- **The `n`-piece short-rate variance is positive**: every breakpoint is positive, so the first
piece of the window `(0, t]` is live whenever `t > 0`, and its weight `σ₁² > 0` when the head
piece is nonzero — the condition the proof uses; the later pieces may vanish without harming
positivity (the same first-piece argument as `gsrShortRateV_pos`, one induction deeper). -/
lemma gsrShortRateVN_pos {κ : ℝ} (hκ : 0 < κ) {σ ts : List ℝ} (hspec : GsrVolSpec σ ts)
    (hσ : σ.headD 0 ≠ 0) {t : ℝ} (ht : 0 < t) : 0 < gsrShortRateVN κ t 0 σ ts := by
  cases ts with
  | nil =>
    cases σ with
    | nil => exact absurd hspec.len (by simp)
    | cons x xs =>
      cases xs with
      | nil =>
        simp only [gsrShortRateVN_single]
        have h1 : (0:ℝ) < x ^ 2 := by
          have := pow_pos (abs_pos.2 (show x ≠ 0 by simpa using hσ)) 2
          rwa [sq_abs] at this
        exact mul_pos h1 (sub_pos.2 (vasicekKernelSqAntideriv_strictMono hκ ht))
      | cons _ _ => exact absurd hspec.len (by simp)
  | cons τ ts' =>
    cases σ with
    | nil => exact absurd hspec.len (by simp)
    | cons σ1 σs =>
      have hlen : σs.length = ts'.length + 1 := by
        simpa [List.length_cons] using hspec.len
      have hspec' : GsrVolSpec σs ts' :=
        ⟨hlen, hspec.incr.tail, fun t' ht' ↦ hspec.pos t' (by simp [ht'])⟩
      have hτ : 0 < τ := hspec.pos τ (by simp)
      have h1 : (0:ℝ) < σ1 ^ 2 := by
        have := pow_pos (abs_pos.2 (show σ1 ≠ 0 by simpa using hσ)) 2
        rwa [sq_abs] at this
      simp only [gsrShortRateVN_cons_cons, max_eq_right (le_min hτ.le ht.le)]
      exact lt_of_lt_of_le
        (mul_pos h1
          (sub_pos.2 (vasicekKernelSqAntideriv_strictMono hκ (lt_min hτ ht))))
        (le_add_of_nonneg_right (gsrShortRateVN_nonneg hκ hspec' (min_le_right τ t)))

/-- **The short-rate variance integral over a window, by induction over the breakpoints**: for a
`GsrVolSpec` volatility and `a ≤ t`, the squared `L²` norm of the n-piece short-rate kernel over
`(a, t]` is the closed form `gsrShortRateVN`. The per-piece step is the landed antiderivative
computation `integral_vasicekKernel_sq_eq_sub`; no hypothesis on the breakpoints against the
window is needed (the `min` slide absorbs a breakpoint beyond it). -/
theorem gsrShortKernelN_integral_sq_eq {κ : ℝ} (hκ : 0 < κ) {σ ts : List ℝ}
    (hspec : GsrVolSpec σ ts) {a t : ℝ} (ha : a ≤ t) :
    ∫ u in Set.Ioc a t, (gsrShortKernelN σ ts κ t u) ^ 2 ∂volume
      = gsrShortRateVN κ t a σ ts := by
  induction ts generalizing σ a with
  | nil =>
    cases σ with
    | nil => exact absurd hspec.len (by simp)
    | cons x xs =>
      cases xs with
      | nil =>
        have hpt : Set.EqOn (fun u ↦ (gsrShortKernelN [x] [] κ t u) ^ 2)
            (fun u ↦ x ^ 2 * vasicekKernel κ t u ^ 2) (Set.Ioc a t) := by
          intro u _
          simp only [gsrShortKernelN, gsrSigmaN_single, mul_pow]
        rw [setIntegral_congr_fun measurableSet_Ioc hpt, integral_const_mul,
          ← intervalIntegral.integral_of_le ha,
          integral_vasicekKernel_sq_eq_sub κ t a t hκ.ne']
        simp
      | cons y ys => exact absurd hspec.len (by simp)
  | cons τ ts ih =>
    cases σ with
    | nil => exact absurd hspec.len (by simp)
    | cons σ1 σs =>
      have hlen : σs.length = ts.length + 1 := by
        simpa [List.length_cons] using hspec.len
      have hspec' : GsrVolSpec σs ts :=
        ⟨hlen, hspec.incr.tail, fun t' ht' ↦ hspec.pos t' (by simp [ht'])⟩
      have ham : a ≤ max a (min τ t) := le_max_left _ _
      have hmt : max a (min τ t) ≤ t := max_le ha (min_le_right τ t)
      have heq1 : Set.EqOn (fun u ↦ (gsrShortKernelN (σ1 :: σs) (τ :: ts) κ t u) ^ 2)
          (fun u ↦ σ1 ^ 2 * vasicekKernel κ t u ^ 2) (Set.Ioc a (max a (min τ t))) := by
        intro u hu
        have huτ : u ≤ τ := by
          rcases le_total a (min τ t) with h | h
          · rw [max_eq_right h] at hu
            exact le_trans hu.2 (min_le_left τ t)
          · rw [max_eq_left h] at hu
            exact absurd hu.1 (not_lt.2 hu.2)
        simp only [gsrShortKernelN, gsrSigmaN_cons_cons, ite_eq_left huτ]
        ring
      have heq2 : Set.EqOn (fun u ↦ (gsrShortKernelN (σ1 :: σs) (τ :: ts) κ t u) ^ 2)
          (fun u ↦ (gsrShortKernelN σs ts κ t u) ^ 2) (Set.Ioc (max a (min τ t)) t) := by
        intro u hu
        have hut : τ < u := by
          rcases le_total τ t with h | h
          · rw [min_eq_left h] at hu
            exact lt_of_le_of_lt (le_max_right a τ) hu.1
          · rw [min_eq_right h, max_eq_right ha] at hu
            exact absurd hu.1 (not_lt.2 hu.2)
        simp only [gsrShortKernelN, gsrSigmaN_cons_cons, ite_eq_right (not_le.2 hut)]
      have hcont (c : ℝ) {x y : ℝ} (hxy : x ≤ y) : IntegrableOn
          (fun u ↦ c * vasicekKernel κ t u ^ 2) (Set.Ioc x y) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mp
          (by apply Continuous.intervalIntegrable; unfold vasicekKernel; fun_prop)
      have hmeas2 := (gsrShortKernelN_integrableSq_Ioc hκ.le σs ts t (max a (min τ t))).congr_fun
        heq2.symm measurableSet_Ioc
      have hdisj : Disjoint (Set.Ioc a (max a (min τ t))) (Set.Ioc (max a (min τ t)) t) :=
        Set.disjoint_left.mpr fun x hx1 hx2 ↦ absurd hx2.1 (not_lt.mpr hx1.2)
      rw [← Set.Ioc_union_Ioc_eq_Ioc ham hmt,
        setIntegral_union hdisj
          measurableSet_Ioc ((hcont (σ1 ^ 2) ham).congr_fun heq1.symm measurableSet_Ioc) hmeas2,
        setIntegral_congr_fun measurableSet_Ioc heq1,
        setIntegral_congr_fun measurableSet_Ioc heq2,
        ih (σ := σs) (a := max a (min τ t)) hspec' hmt,
        integral_const_mul, ← intervalIntegral.integral_of_le ham,
        integral_vasicekKernel_sq_eq_sub κ t a (max a (min τ t)) hκ.ne']
      simp

/-! ### The bridge to the landed two-piece short-rate side -/

/-- **The two-piece n-piece short-rate kernel is the landed `gsrShortKernel`.** -/
lemma gsrShortKernelN_two (σ1 σ2 Tstar κ t : ℝ) :
    gsrShortKernelN [σ1, σ2] [Tstar] κ t = gsrShortKernel σ1 σ2 Tstar κ t := by
  funext u
  simp only [gsrShortKernelN, gsrShortKernel, gsrSigmaN_two]

/-- **The two-piece n-piece short-rate kernel in `L²` is the landed `gsrShortKernelLp`.** -/
lemma gsrShortKernelNLp_two {κ : ℝ} (hκ : 0 ≤ κ) (σ1 σ2 Tstar : ℝ) (t : ℝ≥0) :
    gsrShortKernelNLp hκ [σ1, σ2] [Tstar] t = gsrShortKernelLp hκ σ1 σ2 Tstar t :=
  MemLp.toLp_eq_toLp_iff (gsrShortKernelN_memLp hκ [σ1, σ2] [Tstar] t)
    (gsrShortKernel_memLp hκ σ1 σ2 Tstar t) |>.mpr
    (by rw [gsrShortKernelN_two])

/-- **The n-piece short-rate closed form at one breakpoint is the landed `gsrShortRateV`**
(whatever the breakpoint against the window: the `min` slide reproduces the landed `min T* t`). -/
lemma gsrShortRateVN_two {Tstar t : ℝ} (hTstar : 0 ≤ Tstar) (ht : 0 ≤ t) (κ σ1 σ2 : ℝ) :
    gsrShortRateVN κ t 0 [σ1, σ2] [Tstar] = gsrShortRateV κ σ1 σ2 Tstar t := by
  simp only [gsrShortRateVN_cons_cons, gsrShortRateVN_single, gsrShortRateV,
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
      = gsrShortRateVN κ (t : ℝ) 0 σ ts := by
  exact (gsrShortKernelN_memLp hκ.le σ ts t).integral_sq_toLp.trans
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
/-- **The n-piece short rate at one breakpoint is the landed `gsrShortRate`.** -/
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

/-- **The variance of the remainder**: `∫_t^T (σN g_T)(u)² du = gsrBondVN κ T t σ ts` (`T* ≤ T`
generalized to every breakpoint). -/
lemma integral_sq_gsrKernelNLp_Ioc {κ : ℝ} (hκ : 0 < κ) {σ ts : List ℝ}
    (hspec : GsrVolSpec σ ts) {t T : ℝ≥0} (htT : t ≤ T) (hhi : ∀ u ∈ ts, (u : ℝ) ≤ (T : ℝ)) :
    ∫ s in Set.Ioc (t : ℝ) T, (gsrKernelNLp hκ σ ts T s) ^ 2
      = gsrBondVN κ (T : ℝ) (t : ℝ) σ ts := by
  rw [integral_congr_ae (g := fun s ↦ (gsrKernelN σ ts κ (T : ℝ) s) ^ 2)
    (((gsrKernelNLp_coeFn hκ σ ts T).filter_mono (ae_mono
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_left t.coe_nonneg) le_rfl))).mono
        fun u hu ↦ congrArg (· ^ 2) hu)]
  exact gsrKernelN_integral_sq_Ioc_eq hκ hspec (NNReal.coe_le_coe.2 htT) hhi

/-- The n-piece GSR affine coefficient at `t` for maturity `T`:
`A(t, T) = exp(−θ(τ − B(τ)) + Var_{(t,T]}/2)`, `τ = T − t`, the variance the n-piece closed form
`gsrBondVN κ T t σ ts`. -/
noncomputable def gsrBondAN (θ κ : ℝ) (σ ts : List ℝ) (t T : ℝ) : ℝ :=
  Real.exp (-(θ * ((T - t) - vasicekBondB κ (T - t))) + gsrBondVN κ T t σ ts / 2)

/-- **The n-piece GSR bond price at time `t`.** Given the information `𝓕_t` of the driving
Brownian motion and a `GsrVolSpec` volatility with every breakpoint at or below `T`, the discount
factor `exp(−∫₀ᵀ r)` along the n-piece integrated rate has conditional mean

  `𝔼[exp(−∫₀ᵀ r) | 𝓕_t] = exp(−∫₀ᵗ r)·A(t, T)·exp(−B(T − t)·r_t)`

almost surely, with `r_t` the n-piece short rate in its Wiener representation (`gsrShortRateN`),
`B` Vasicek's coefficient and `A` as in `gsrBondAN` — the instance of
`condExp_exp_neg_wienerIntegralLp` at the n-piece kernels. The measure is read as the pricing
measure; mean reversion and the level `θ` are constant, only the volatility is piecewise. -/
theorem gsrBondPriceN_condExp (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (r₀ θ : ℝ) {κ : ℝ} (hκ : 0 < κ) {σ ts : List ℝ} (hspec : GsrVolSpec σ ts) {t T : ℝ≥0}
    (htT : t ≤ T) (hhi : ∀ u ∈ ts, (u : ℝ) ≤ (T : ℝ)) :
    μ[fun ω ↦ Real.exp (-gsrIntegratedRateN hB r₀ θ hκ σ ts T ω)
        | Filtration.natural B (fun s ↦ (hBm s).stronglyMeasurable) t]
      =ᵐ[μ] fun ω ↦ Real.exp (-gsrIntegratedRateN hB r₀ θ hκ σ ts t ω)
        * (gsrBondAN θ κ σ ts (t : ℝ) (T : ℝ)
          * Real.exp (-(vasicekBondB κ ((T : ℝ) - t)
            * gsrShortRateN hB r₀ θ hκ σ ts t ω))) := by
  have key := condExp_exp_neg_wienerIntegralLp hB hBm htT (gsrKernelNLp hκ σ ts T)
    (gsrKernelNLp hκ σ ts t) (gsrShortKernelNLp hκ.le σ ts t)
    (kernelRestrict_gsrKernelNLp hκ σ ts htT)
    (integral_sq_gsrKernelNLp_Ioc hκ hspec htT hhi)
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
and a `GsrVolSpec` volatility with every breakpoint at or below `T`, the price at `t` of one unit
paid at `T ≥ t` is `P(t, T) = A(t, T)·exp(−B(T − t)·r_t)` almost surely, where `r_t` is the
short rate in its Wiener representation (`gsrShortRateN`), `B` is Vasicek's coefficient and
`A = gsrBondAN`. The measure is read as the pricing measure. -/
theorem bondPrice_gsrN (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (r₀ θ : ℝ) {κ : ℝ} (hκ : 0 < κ) {σ ts : List ℝ} (hspec : GsrVolSpec σ ts) {t T : ℝ≥0}
    (htT : t ≤ T) (hhi : ∀ u ∈ ts, (u : ℝ) ≤ (T : ℝ)) :
    bondPrice μ (Filtration.natural B fun s ↦ (hBm s).stronglyMeasurable)
        (shortRateDiscount (gsrIntegratedRateN hB r₀ θ hκ σ ts)) t T
      =ᵐ[μ] fun ω ↦ gsrBondAN θ κ σ ts (t : ℝ) (T : ℝ)
        * Real.exp (-(vasicekBondB κ ((T : ℝ) - t)
          * gsrShortRateN hB r₀ θ hκ σ ts t ω)) := by
  filter_upwards [gsrBondPriceN_condExp hB hBm r₀ θ hκ hspec htT hhi] with ω h
  change (μ[fun ω ↦ Real.exp (-gsrIntegratedRateN hB r₀ θ hκ σ ts T ω) | _]) ω
    / Real.exp (-gsrIntegratedRateN hB r₀ θ hκ σ ts t ω) = _
  rw [h, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

/-- **The zero-coupon bond put in the `n`-piece GSR model.** With a `GsrVolSpec` volatility, a
nonzero head piece (the later pieces may vanish) and every breakpoint at or below `T₁`, for
`0 < T₀ < T₁`, a put struck at `k`
expiring at `T₀` on the bond `P(T₀, T₁)` (an underlying `b` that is a.e. the conditional
expectation `bondPrice` of the n-piece discount factor) is worth

  `P(0, T₀)·k·Φ(−d₂) − P(0, T₁)·Φ(−d₁)`,   `d₁ = bsd1 F k 0 s 1`,   `d₂ = bsd2 F k 0 s 1`,

with forward price `F = P(0, T₁)/P(0, T₀)` and `s = B(T₁ − T₀)·sd(r_{T₀})`
(`vasicekBondB κ (T₁ − T₀)·√(gsrShortRateVN κ T₀ 0 σ ts)`); `P(0, T) = zeroCurve` are the bond
prices of the model, whose closed form `gsrBondPriceN_eq` needs every breakpoint at or below the
horizon in question — the put's `hhi` gives it at `T₁`, while a breakpoint in `(T₀, T₁]` leaves
the `T₀` price in its conditional-expectation form. Then the bond
`A(T₀, T₁)·exp(−B(T₁ − T₀) r_{T₀})` (`bondPrice_gsrN`) and `r_{T₀}` Gaussian under the
`T₀`-forward measure with variance `gsrShortRateVN κ T₀ 0 σ ts`
(`gsrShortRateN_hasLaw_forwardMeasure`), so `value_bondPut_wiener` prices the put as a Black put.
The measure is read as the pricing measure. -/
theorem value_bondPut_gsrN (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (r₀ θ : ℝ) {κ : ℝ} (hκ : 0 < κ) {σ ts : List ℝ} (hspec : GsrVolSpec σ ts)
    (hσ : σ.headD 0 ≠ 0) (h0 : 0 < T₀) (hT : T₀ < T₁) (hhi : ∀ t ∈ ts, (t : ℝ) ≤ (T₁ : ℝ))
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
              * Real.sqrt (gsrShortRateVN κ (T₀ : ℝ) 0 σ ts)) 1) := by
  exact value_bondPut_wiener hB hBm (M := fun T ↦ vasicekIntegratedMean r₀ θ κ T)
    (c := fun _ ↦ 1) (g := fun T ↦ gsrKernelNLp hκ σ ts T)
    (fun _ _ ↦ by simp [gsrIntegratedRateN]) hb
    (gsrShortRateVN_pos hκ hspec hσ (t := (T₀ : ℝ)) (NNReal.coe_pos.2 h0))
    (gsrShortRateN_hasLaw_forwardMeasure hB r₀ θ hκ hspec T₀) (Real.exp_pos _)
    (vasicekBondB_pos hκ (sub_pos.2 (NNReal.coe_lt_coe.2 hT))) hk
    (bondPrice_gsrN hB hBm r₀ θ hκ hspec hT.le hhi)

end MathFinLib.Contracts
