/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.ModelFree.CallPriceFunction
public import MathFinLib.Models.ModelFree.Knots
public import MathFinLib.Models.ModelFree.RoperConverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Order.Monotone.Union

/-!
# Arbitrage-free interpolation of a quoted call-price smile

Kahalé, "An arbitrage-free interpolation of volatilities" (*Risk*, 17(5), 2004, 102–106),
poses and solves: given finitely many market-quoted call prices at increasing strikes that are
*already* free of static arbitrage, build a continuum of prices between them — an interpolant —
that is itself free of static arbitrage everywhere, not only at the quoted strikes. His published
construction interpolates the prices on each strike interval by a convex piece of Black–Scholes
form plus an affine term, reaching class `C²` through two nested non-linear minimisations; the
original is a paywalled *Risk Magazine* article, and the secondary literature that discusses it
(Fengler, *Arbitrage-Free Smoothing of the Implied Volatility Surface*, SFB 649 Discussion
Paper 2005-019: "piecewise convex polynomials that have the form of the Black Scholes (BS)
valuation formula with an additive linear term" — shortened in the Quantitative Finance 9(4),
2009 published version to "piecewise convex polynomials mimicking the BS pricing formula"; Le
Floc'h, arXiv:2004.08650: "two embedded non-linear minimizations", "not proven ... converges")
names the shape of the pieces but does not reproduce the equations that pin them down. None of
that is enough to transcribe faithfully, so this file does not attempt the `C²` scheme.
The quoted dataset itself is the shared knot structure `MathFinLib.Knots` (`Knots.lean`), which
the cubic spline (`CubicSplineSmile.lean`) consumes as well; the quote predicate and the
knot-consuming theorems below are stated over it.

**What is formalised instead.** The static no-arbitrage conditions Kahalé's interpolant must
preserve — convexity in the strike (no butterfly arbitrage) and monotonicity (no vertical-spread
arbitrage) — are already in this library as `IsNormalizedCallPrice`
(`CallPriceFunction.lean`, Roper's *Arbitrage free implied volatility surfaces* (2010),
Theorem 2.1). What is missing, and the genuine content of an *interpolation-scheme* result rather
than a *parametrisation* result (the SVI family already covers the latter,
`SVI/Durrleman/BlackSmile.lean`), is the existence half: that finitely many arbitrage-free quotes
actually admit an arbitrage-free extension to every strike in between. This file proves that for
the simplest such extension —
the piecewise-**linear** interpolant through the quoted points — which is also the baseline every
smooth scheme, Kahalé's included, is implicitly compared against. A discrete dataset
`(K 0, C 0), …, (K n, C n)` with increasing strikes, non-increasing prices (no vertical-spread
arbitrage among the quotes) and non-decreasing secant slopes (no butterfly arbitrage among the
quotes) extends to a function that is convex and non-increasing on the whole strike range
`[K 0, K n]`, and agrees with the quoted data exactly at every knot and along every linear piece
(`convexOn_piecewiseLinear`, `antitoneOn_piecewiseLinear`, `piecewiseLinear_eq_knot`,
`piecewiseLinear_eq_segment`). **Not formalised**: Kahalé's `C²` construction itself and any
smoothness beyond piecewise-linearity. `IsArbitrageFreeQuotes` is the
convexity-and-monotonicity trace only, with no price bounds, and the first four theorems say
nothing outside `[K 0, K n]`. The last section
joins the interpolant to the library's market: when the quotes also start at the forward `1` at
strike `0`, end at the worthless call `0` and lie above intrinsic value, the interpolant continued
by `0` is `IsNormalizedCallPrice`, so by Roper's converse the quotes are the call prices of a
market (`exists_market_of_isArbitrageFreeQuotes`). Without the end-point hypotheses no
arbitrage-free continuation to all strikes need exist.

## Main definitions

* `piecewiseLinear K C n`: the piecewise-linear function through `(K 0, C 0), …, (K n, C n)`,
  defined by recursion on `n` (the number of segments).
* `IsArbitrageFreeQuotes q`: the discrete no-arbitrage hypotheses on the quotes carried by
  the knots `q` — `prices_anti` (non-increasing prices, the discrete no-vertical-spread
  arbitrage condition) and `no_butterfly` (non-decreasing secant slopes, the discrete
  no-butterfly-arbitrage condition); the strikes' strict monotonicity is the knot
  structure's own `node_mono`.

## Main results

* `convexOn_piecewiseLinear`, `antitoneOn_piecewiseLinear`: the interpolant is convex and
  non-increasing on `Set.Icc (K 0) (K n)`.
* `piecewiseLinear_eq_knot`: it reproduces every quoted price exactly.
* `piecewiseLinear_eq_segment`: on each quoted interval it *is* the straight line through the
  two endpoint quotes (so it is genuinely the piecewise-linear interpolant, not merely some
  convex function agreeing with the data at the knots).
* `isArbitrageFreeQuotes_of_isNormalizedCallPrice`: the trace a genuine arbitrage-free call price
  function (`IsNormalizedCallPrice`) leaves on finitely many positive, increasing strikes
  satisfies `IsArbitrageFreeQuotes` — real market quotes sampled from one automatically do. (One
  direction only: `IsArbitrageFreeQuotes` carries no price bounds, so it is weaker than being
  such a trace.)
* `callPriceExtension`: the interpolant continued by `0` beyond the last strike.
* `isNormalizedCallPrice_callPriceExtension`: quotes that start at the forward `1` at strike `0`,
  end at `0` and lie above intrinsic value extend to a normalised call price function.
* `exists_market_of_isArbitrageFreeQuotes`: such quotes are the call prices, at the quoted
  strikes, of a market with a pricing measure (Roper's converse applied to the extension).

## References

* [N. Kahalé, *An arbitrage-free interpolation of volatilities*][Kahale2004]
* [M. Roper, *Arbitrage free implied volatility surfaces*][Roper2010], Theorem 2.1

## Tags

arbitrage-free interpolation, call price smile, piecewise linear, convexity in strike,
butterfly arbitrage, vertical spread arbitrage, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open Set Filter Topology MeasureTheory MathFinLib.Contracts

/-- The piecewise-linear interpolant through `n + 1` quoted points `(K 0, C 0), …, (K n, C n)`,
for `n ≥ 1` (the `n = 0` case returns the junk value `0`, never used by the theorems below).
Defined by recursion on the number of segments: one affine piece for `n = 1`, and for
`n = m + 2` the previous interpolant extended by one more affine piece on `[K (m+1), K (m+2)]`. -/
noncomputable def piecewiseLinear (K C : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, x => C 0 + (C 1 - C 0) / (K 1 - K 0) * (x - K 0)
  | (m + 2), x =>
      if x ≤ K (m + 1) then piecewiseLinear K C (m + 1) x
      else C (m + 1) + (C (m + 2) - C (m + 1)) / (K (m + 2) - K (m + 1)) * (x - K (m + 1))

/-- The discrete no-static-arbitrage conditions on the quotes carried by the knots `q`:
non-increasing prices (no vertical-spread arbitrage), and non-decreasing secant slopes (no
butterfly arbitrage). The strikes' strict monotonicity is the knot structure's `node_mono`. -/
structure IsArbitrageFreeQuotes {n : ℕ} (q : Knots n) : Prop where
  /-- Prices are non-increasing: no vertical call spread has a negative price. -/
  prices_anti : AntitoneOn q.value (Iic n)
  /-- Secant slopes are non-decreasing: no butterfly spread has a negative price. -/
  no_butterfly : ∀ i, i + 2 ≤ n →
      (q.value (i + 1) - q.value i) / (q.node (i + 1) - q.node i) ≤
        (q.value (i + 2) - q.value (i + 1)) / (q.node (i + 2) - q.node (i + 1))

/-! ### Two generic gluing lemmas

Neither mentions `piecewiseLinear`: they glue an arbitrary convex piece on the left to an
arbitrary *affine* piece on the right, which is the shape the inductive step below always has
(the newest segment is always affine). Monotonicity glues by `AntitoneOn.union_right` over the
 two `Icc` pieces; convexity
needs one quantitative hypothesis, `hjump`, bounding every secant from the left piece into the
junction by the new piece's slope — the discrete no-butterfly condition, carried to the
continuum. -/

/-- If `L` bounds the secant from `y` into the junction `b`, and `f` is affine with slope `s ≥ L`
beyond `b`, then `L` also bounds the secant from `y` into any point beyond `b`. The algebraic core
of gluing a convex piece to an affine one. -/
lemma slope_le_of_affine_beyond {f : ℝ → ℝ} {y b z s L : ℝ} (hyb : y < b) (hbz : b < z)
    (hL : L ≤ (f b - f y) / (b - y)) (hLs : L ≤ s) (haff : f z = f b + s * (z - b)) :
    L ≤ (f z - f y) / (z - y) := by
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < b - y)] at hL
  rw [haff, le_div_iff₀ (by linarith : (0 : ℝ) < z - y)]
  nlinarith [mul_le_mul_of_nonneg_right hLs (by linarith : (0 : ℝ) ≤ z - b)]

/-- Gluing a convex left piece to an affine right piece stays convex, provided every secant from
the left piece into the junction is bounded above by the new piece's slope (the continuum form of
the discrete no-butterfly condition at the junction). -/
lemma convexOn_glue {f : ℝ → ℝ} {a b c s : ℝ} (hab : a < b)
    (hleft : ConvexOn ℝ (Icc a b) f)
    (hjump : ∀ y ∈ Ico a b, (f b - f y) / (b - y) ≤ s)
    (haffine : ∀ z ∈ Icc b c, f z = f b + s * (z - b)) :
    ConvexOn ℝ (Icc a c) f := by
  refine convexOn_of_slope_mono_adjacent (convex_Icc a c) fun {x y z} hx hz hxy hyz ↦ ?_
  by_cases hzb : z ≤ b
  · -- x < y < z ≤ b: all three lie in the left piece
    have hxm : x ∈ Icc a b := ⟨hx.1, (hxy.trans hyz).le.trans hzb⟩
    have hzm : z ∈ Icc a b := ⟨hx.1.trans (hxy.trans hyz).le, hzb⟩
    exact hleft.slope_mono_adjacent hxm hzm hxy hyz
  · replace hzb : b < z := not_le.mp hzb
    by_cases hxb : b ≤ x
    · -- b ≤ x < y < z: all three lie in the (affine) right piece, slopes are literally `s`
      have hxm : x ∈ Icc b c := ⟨hxb, hz.2.trans' (hxy.trans hyz).le⟩
      have hym : y ∈ Icc b c := ⟨hxb.trans hxy.le, hz.2.trans' hyz.le⟩
      have hzm : z ∈ Icc b c := ⟨hxb.trans (hxy.trans hyz).le, hz.2⟩
      have e1 := haffine x hxm
      have e2 := haffine y hym
      have e3 := haffine z hzm
      have hs1 : (f y - f x) / (y - x) = s := by
        rw [e1, e2, div_eq_iff (sub_ne_zero.mpr hxy.ne')]; ring
      have hs2 : (f z - f y) / (z - y) = s := by
        rw [e2, e3, div_eq_iff (sub_ne_zero.mpr hyz.ne')]; ring
      rw [hs1, hs2]
    · -- x < b < z: the junction sits strictly between x and z
      have hxlt : x < b := lt_of_not_ge hxb
      by_cases hyb : y < b
      · -- x < y < b < z
        have h1 := hleft.slope_mono_adjacent ⟨hx.1, hxlt.le⟩ (right_mem_Icc.2 hab.le) hxy hyb
        have h2 : (f b - f y) / (b - y) ≤ (f z - f y) / (z - y) :=
          slope_le_of_affine_beyond hyb hzb le_rfl (hjump y ⟨hx.1.trans hxy.le, hyb⟩)
            (haffine z ⟨hzb.le, hz.2⟩)
        exact h1.trans h2
      · -- x < b ≤ y < z: both `y` and `z` lie in the (affine) right piece
        replace hyb : b ≤ y := not_lt.mp hyb
        have hL := hjump x ⟨hx.1, hxlt⟩
        have hay := haffine y ⟨hyb, hz.2.trans' hyz.le⟩
        have haz := haffine z ⟨hyb.trans hyz.le, hz.2⟩
        have h2 : (f y - f x) / (y - x) ≤ s := by
          rw [div_le_iff₀ (by linarith : (0 : ℝ) < b - x)] at hL
          rw [hay, div_le_iff₀ (by linarith : (0 : ℝ) < y - x)]
          have hring : s * (y - x) = s * (y - b) + s * (b - x) := by ring
          linarith
        have h3 : (f z - f y) / (z - y) = s := by
          rw [hay, haz, div_eq_iff (sub_ne_zero.mpr hyz.ne')]; ring
        rw [h3]; exact h2

private lemma IsArbitrageFreeQuotes.restrict {n m : ℕ} {q : Knots n} (hmn : m ≤ n)
    (h : IsArbitrageFreeQuotes q) : IsArbitrageFreeQuotes (q.restrict hmn) where
  prices_anti := h.prices_anti.mono (Iic_subset_Iic.2 hmn)
  no_butterfly := fun i hi ↦ h.no_butterfly i (hi.trans hmn)

/-! ### The induction -/

/-- The combined specification, proved at once by induction on the number of segments: the
piecewise-linear interpolant through `n + 1` arbitrage-free quotes is convex and non-increasing
on the quoted strike range, reproduces every quote exactly, and on each quoted interval literally
*is* the straight line through its two endpoint quotes. -/
private theorem piecewiseLinear_spec (n : ℕ) : 1 ≤ n → ∀ q : Knots n, IsArbitrageFreeQuotes q →
      ConvexOn ℝ (Icc (q.node 0) (q.node n)) (piecewiseLinear q.node q.value n) ∧
      AntitoneOn (piecewiseLinear q.node q.value n) (Icc (q.node 0) (q.node n)) ∧
      (∀ i ≤ n, piecewiseLinear q.node q.value n (q.node i) = q.value i) ∧
      (∀ i, i + 1 ≤ n → ∀ x ∈ Icc (q.node i) (q.node (i + 1)),
        piecewiseLinear q.node q.value n x =
          q.value i + (q.value (i + 1) - q.value i) / (q.node (i + 1) - q.node i) *
            (x - q.node i)) := by
  induction n with
  | zero => omega
  | succ m ih =>
    match m, ih with
    | 0, _ =>
      intro _ q hq
      have hK01 : q.node 0 < q.node 1 :=
        q.node_mono (mem_Iic.2 (by omega)) (mem_Iic.2 le_rfl) one_pos
      have hC01 : q.value 1 ≤ q.value 0 :=
        hq.prices_anti (mem_Iic.2 (by omega)) (mem_Iic.2 le_rfl) one_pos.le
      set sl : ℝ := (q.value 1 - q.value 0) / (q.node 1 - q.node 0) with hsl
      have hslnp : sl ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have hconv : ConvexOn ℝ (Icc (q.node 0) (q.node 1)) (piecewiseLinear q.node q.value 1) := by
        refine (((sl • LinearMap.id : ℝ →ₗ[ℝ] ℝ).convexOn (convex_Icc _ _)).add_const
          (q.value 0 - sl * q.node 0)).congr fun x _ ↦ ?_
        show sl • LinearMap.id x + (q.value 0 - sl * q.node 0) = q.value 0 + sl * (x - q.node 0)
        simp only [LinearMap.id_apply, smul_eq_mul]
        ring
      have hanti : AntitoneOn (piecewiseLinear q.node q.value 1) (Icc (q.node 0) (q.node 1)) :=
        (((monotone_id.add_const (-(q.node 0))).const_mul_of_nonpos hslnp).const_add
          (q.value 0)).antitoneOn _
      have hd : q.node 1 - q.node 0 ≠ 0 := sub_ne_zero.mpr hK01.ne'
      refine ⟨hconv, hanti, ?_, ?_⟩
      · intro i hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · show q.value 0 + sl * (q.node 0 - q.node 0) = q.value 0; ring
        · show q.value 0 + sl * (q.node 1 - q.node 0) = q.value 1
          rw [hsl, div_mul_cancel₀ _ hd]; ring
      · intro i hi x hx
        obtain rfl : i = 0 := by omega
        show q.value 0 + sl * (x - q.node 0) =
          q.value 0 + (q.value 1 - q.value 0) / (q.node 1 - q.node 0) * (x - q.node 0)
        rw [hsl]
    | (m' + 1), ih =>
      intro _ q hq
      obtain ⟨hconv, hanti, hknot, hseg⟩ := ih (by omega) (q.restrict (by omega))
        (hq.restrict (by omega))
      rw [Knots.node_restrict, Knots.value_restrict] at hconv hanti hknot hseg
      have h0n : q.node 0 < q.node (m' + 1) :=
        q.node_mono (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega)
      have hKn : q.node (m' + 1) < q.node (m' + 2) :=
        q.node_mono (mem_Iic.2 (by omega)) (mem_Iic.2 le_rfl) (by omega)
      have hCn : q.value (m' + 2) ≤ q.value (m' + 1) :=
        hq.prices_anti (mem_Iic.2 (by omega)) (mem_Iic.2 le_rfl) (by omega)
      set sl : ℝ := (q.value (m' + 2) - q.value (m' + 1)) /
        (q.node (m' + 2) - q.node (m' + 1)) with hsl
      have hslnp : sl ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have hdef : ∀ x, piecewiseLinear q.node q.value (m' + 2) x =
          if x ≤ q.node (m' + 1) then piecewiseLinear q.node q.value (m' + 1) x
          else q.value (m' + 1) + sl * (x - q.node (m' + 1)) := fun x ↦ rfl
      have hfb : piecewiseLinear q.node q.value (m' + 2) (q.node (m' + 1)) =
          q.value (m' + 1) := by
        rw [hdef, ite_eq_left le_rfl]; exact hknot (m' + 1) le_rfl
      have haffine (z : ℝ) (hz : z ∈ Icc (q.node (m' + 1)) (q.node (m' + 2))) :
          piecewiseLinear q.node q.value (m' + 2) z =
            q.value (m' + 1) + sl * (z - q.node (m' + 1)) := by
        rcases eq_or_lt_of_le hz.1 with hzn | hzn
        · rw [← hzn, hfb]; ring
        · rw [hdef, ite_eq_right (not_le.2 hzn)]
      have heqOn_old : Set.EqOn (piecewiseLinear q.node q.value (m' + 1))
          (piecewiseLinear q.node q.value (m' + 2))
          (Icc (q.node 0) (q.node (m' + 1))) := fun x hx ↦ by rw [hdef, ite_eq_left hx.2]
      have hconv' : ConvexOn ℝ (Icc (q.node 0) (q.node (m' + 1)))
          (piecewiseLinear q.node q.value (m' + 2)) :=
        hconv.congr heqOn_old
      have hanti' : AntitoneOn (piecewiseLinear q.node q.value (m' + 2))
          (Icc (q.node 0) (q.node (m' + 1))) :=
        hanti.congr heqOn_old
      have hjump_glue (y : ℝ) (hy : y ∈ Ico (q.node 0) (q.node (m' + 1))) :
          (piecewiseLinear q.node q.value (m' + 2) (q.node (m' + 1)) -
            piecewiseLinear q.node q.value (m' + 2) y) /
            (q.node (m' + 1) - y) ≤ sl := by
        rw [hfb, ← heqOn_old ⟨hy.1, hy.2.le⟩]
        have hKmm1 : q.node m' < q.node (m' + 1) :=
          q.node_mono (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega)
        by_cases hcase : q.node m' ≤ y
        · -- y in the IH's own last piece: that piece is affine, so the secant is exactly
          -- the discrete slope between the last two knots, which no_butterfly bounds by `sl`
          have heq := hseg m' (by omega) y ⟨hcase, hy.2.le⟩
          have hbf := hq.no_butterfly m' (by omega)
          have hy' : (0 : ℝ) < q.node (m' + 1) - y := by linarith [hy.2]
          have hkey : (q.value (m' + 1) - piecewiseLinear q.node q.value (m' + 1) y) /
              (q.node (m' + 1) - y) =
              (q.value (m' + 1) - q.value m') / (q.node (m' + 1) - q.node m') := by
            rw [heq]; field_simp [hy'.ne', (sub_pos.2 hKmm1).ne']; ring
          rw [hkey]; exact hbf
        · -- y before the IH's last knot: the IH's convexity gives the secant bound
          replace hcase : y < q.node m' := not_le.mp hcase
          have hmem : y ∈ Icc (q.node 0) (q.node (m' + 1)) := ⟨hy.1, hy.2.le⟩
          have hnmem : q.node (m' + 1) ∈ Icc (q.node 0) (q.node (m' + 1)) :=
            ⟨(q.node_mono.monotoneOn (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega))
              (by omega : (0 : ℕ) ≤ m' + 1)), le_rfl⟩
          have h1 := hconv.secant_mono_aux3 hmem hnmem hcase hKmm1
          have h2 : (piecewiseLinear q.node q.value (m' + 1) (q.node (m' + 1)) -
              piecewiseLinear q.node q.value (m' + 1) (q.node m')) /
              (q.node (m' + 1) - q.node m') ≤ sl := by
            rw [hknot (m' + 1) le_rfl, hknot m' (by omega)]
            exact hq.no_butterfly m' (by omega)
          rw [← hknot (m' + 1) le_rfl]
          exact h1.trans h2
      have haffine_glue : ∀ z ∈ Icc (q.node (m' + 1)) (q.node (m' + 2)),
          piecewiseLinear q.node q.value (m' + 2) z =
            piecewiseLinear q.node q.value (m' + 2) (q.node (m' + 1)) +
              sl * (z - q.node (m' + 1)) :=
        fun z hz ↦ (haffine z hz).trans (by rw [hfb])
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact convexOn_glue h0n hconv' hjump_glue haffine_glue
      · have hright_anti : AntitoneOn (piecewiseLinear q.node q.value (m' + 2))
            (Icc (q.node (m' + 1)) (q.node (m' + 2))) :=
          (((monotone_id.add_const (-(q.node (m' + 1)))).const_mul_of_nonpos hslnp).const_add
            (q.value (m' + 1))).antitoneOn _ |>.congr (fun z hz ↦ (haffine z hz).symm)
        rw [← Icc_union_Icc_eq_Icc h0n.le hKn.le]
        exact hanti'.union_right hright_anti (isGreatest_Icc h0n.le) (isLeast_Icc hKn.le)
      · intro i hi
        rcases Nat.lt_or_ge i (m' + 2) with hi' | hi'
        · have hi'' : i ≤ m' + 1 := by omega
          rw [hdef, ite_eq_left (q.node_mono.monotoneOn (mem_Iic.2 (by omega))
            (mem_Iic.2 (by omega)) (by omega))]
          exact hknot i hi''
        · have hieq : i = m' + 2 := by omega
          subst hieq
          rw [hdef, ite_eq_right (not_le.2 hKn), hsl]
          have hd : q.node (m' + 2) - q.node (m' + 1) ≠ 0 := sub_ne_zero.mpr hKn.ne'
          field_simp
          ring
      · intro i hi x hx
        rcases Nat.lt_or_ge (i + 1) (m' + 2) with hi' | hi'
        · have hxle : x ≤ q.node (m' + 1) := hx.2.trans
            (q.node_mono.monotoneOn (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega))
          rw [hdef, ite_eq_left hxle]
          exact hseg i (by omega) x hx
        · have hieq : i = m' + 1 := by omega
          subst hieq
          exact haffine x hx

/-! ### The public interface -/

/-- **A finite arbitrage-free smile admits a piecewise-linear arbitrage-free interpolant.**
The piecewise-linear function through `n + 1` quoted call prices that are themselves free of
static arbitrage is convex (no butterfly arbitrage) on the whole quoted strike range. -/
theorem convexOn_piecewiseLinear {n : ℕ} (hn : 1 ≤ n) {q : Knots n}
    (hq : IsArbitrageFreeQuotes q) :
    ConvexOn ℝ (Icc (q.node 0) (q.node n)) (piecewiseLinear q.node q.value n) :=
  (piecewiseLinear_spec n hn q hq).1

/-- The interpolant is also non-increasing (no vertical-spread arbitrage) on the whole quoted
strike range. -/
theorem antitoneOn_piecewiseLinear {n : ℕ} (hn : 1 ≤ n) {q : Knots n}
    (hq : IsArbitrageFreeQuotes q) :
    AntitoneOn (piecewiseLinear q.node q.value n) (Icc (q.node 0) (q.node n)) :=
  (piecewiseLinear_spec n hn q hq).2.1

/-- The interpolant reproduces every quoted price exactly. -/
theorem piecewiseLinear_eq_knot {n : ℕ} (hn : 1 ≤ n) {q : Knots n}
    (hq : IsArbitrageFreeQuotes q) {i : ℕ} (hi : i ≤ n) :
    piecewiseLinear q.node q.value n (q.node i) = q.value i :=
  (piecewiseLinear_spec n hn q hq).2.2.1 i hi

/-- On each quoted interval the interpolant *is* the straight line through its two endpoint
quotes — it is genuinely the piecewise-linear interpolant, not merely some convex, antitone
function agreeing with the data at the knots. -/
theorem piecewiseLinear_eq_segment {n : ℕ} (hn : 1 ≤ n) {q : Knots n}
    (hq : IsArbitrageFreeQuotes q) {i : ℕ} (hi : i + 1 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (q.node i) (q.node (i + 1))) :
    piecewiseLinear q.node q.value n x =
      q.value i + (q.value (i + 1) - q.value i) / (q.node (i + 1) - q.node i) * (x - q.node i) :=
  (piecewiseLinear_spec n hn q hq).2.2.2 i hi x hx

/-! ### The bridge to the continuous no-arbitrage conditions

`IsArbitrageFreeQuotes` is not an ad hoc discretisation: the trace a genuine arbitrage-free call
price function (`IsNormalizedCallPrice`, Roper's Theorem 2.1) leaves on any finite set of
positive, increasing strikes satisfies it. Real market quotes sampled from such a surface
automatically satisfy the hypotheses this file's interpolant needs. -/

/-- Sampling a normalised (arbitrage-free) call price function at the nodes of a knot
structure produces arbitrage-free quotes: if the quoted values are the samples of `Cc` at
the nodes on the quoted range and the nodes are positive, the quotes are arbitrage-free. -/
theorem isArbitrageFreeQuotes_of_isNormalizedCallPrice {Cc : ℝ → ℝ} (hCc : IsNormalizedCallPrice Cc)
    {n : ℕ} (q : Knots n) (hKpos : ∀ i ≤ n, 0 < q.node i)
    (hv : ∀ i ≤ n, q.value i = Cc (q.node i)) :
    IsArbitrageFreeQuotes q where
  prices_anti := fun i hi j hj hij ↦ by
    rw [hv i hi, hv j hj]
    exact hCc.antitoneOn (hKpos i hi) (hKpos j hj) (q.node_mono.monotoneOn hi hj hij)
  no_butterfly := fun i hi ↦ by
    rw [hv i (by omega), hv (i + 1) (by omega), hv (i + 2) hi]
    exact hCc.convexOn.slope_mono_adjacent (hKpos i (by omega)) (hKpos (i + 2) hi)
      (q.node_mono (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega))
      (q.node_mono (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega))

/-! ### From arbitrage-free quotes to a market

Finitely many quotes that are free of static arbitrage and that reach the two ends of the call
price function (the forward `1` at strike `0`, the worthless call `0` at the last strike) are the
call prices of a market: the piecewise-linear interpolant, continued by `0` beyond the last strike,
is a normalised call price function, and Roper's converse
(`exists_market_of_isNormalizedCallPrice`) realises it. -/

/-- The piecewise-linear interpolant through the `n + 1` quotes carried by `q`, continued by
`0` beyond the last node `q.node n`: the candidate call price function on `(0, ∞)`. -/
noncomputable def callPriceExtension {n : ℕ} (q : Knots n) (x : ℝ) : ℝ :=
  if x ≤ q.node n then piecewiseLinear q.node q.value n x else 0

/-- **Arbitrage-free quotes that reach both ends of the call price function extend to a
normalised call price function.** The quotes are arbitrage-free (`IsArbitrageFreeQuotes`),
start at the forward `1` at strike `0`, end at the worthless call `0`, and lie above
intrinsic value (`max (1 - q.node i) 0 ≤ q.value i`). Then the piecewise-linear interpolant
continued by `0` is `IsNormalizedCallPrice`. -/
theorem isNormalizedCallPrice_callPriceExtension {n : ℕ} (hn : 1 ≤ n) {q : Knots n}
    (hq : IsArbitrageFreeQuotes q) (h0 : q.node 0 = 0) (hC0 : q.value 0 = 1)
    (hCn : q.value n = 0) (hint : ∀ i ≤ n, max (1 - q.node i) 0 ≤ q.value i) :
    IsNormalizedCallPrice (callPriceExtension q) := by
  set f := piecewiseLinear q.node q.value n with hf
  set E := callPriceExtension q with hE
  have hK0n : q.node 0 < q.node n :=
    q.node_mono (mem_Iic.2 (by omega)) (mem_Iic.2 le_rfl) (by omega)
  have hK01 : q.node 0 < q.node 1 :=
    q.node_mono (mem_Iic.2 (by omega)) (mem_Iic.2 hn) one_pos
  have hK1n : q.node 1 ≤ q.node n :=
    q.node_mono.monotoneOn (mem_Iic.2 hn) (mem_Iic.2 le_rfl) hn
  have hEf : ∀ x ∈ Icc (q.node 0) (q.node n), E x = f x := fun x hx ↦ ite_eq_left hx.2
  have hEgt : ∀ x, q.node n < x → E x = 0 := fun x hx ↦ ite_eq_right (not_le.2 hx)
  have hfK : ∀ {i : ℕ}, i ≤ n → f (q.node i) = q.value i := fun hi ↦
    piecewiseLinear_eq_knot hn hq hi
  have hEn : E (q.node n) = 0 := by rw [hEf _ ⟨hK0n.le, le_rfl⟩, hfK le_rfl, hCn]
  have hE0 : E (q.node 0) = 1 := by rw [hEf _ ⟨le_rfl, hK0n.le⟩, hfK (Nat.zero_le _), hC0]
  have hanti := antitoneOn_piecewiseLinear hn hq
  have hconv : ConvexOn ℝ (Icc (q.node 0) (q.node n)) E :=
    (convexOn_piecewiseLinear hn hq).congr fun x hx ↦ (hEf x hx).symm
  have hEnonneg (x : ℝ) (hx0 : q.node 0 ≤ x) : 0 ≤ E x := by
    by_cases hx : x ≤ q.node n
    · rw [hEf x ⟨hx0, hx⟩, ← hCn, ← hfK le_rfl]
      exact hanti ⟨hx0, hx⟩ ⟨hK0n.le, le_rfl⟩ hx
    · rw [hEgt x (not_le.1 hx)]
  have hglue : ∀ c, ConvexOn ℝ (Icc (q.node 0) c) E := fun c ↦
    convexOn_glue (s := 0) hK0n hconv
      (fun y hy ↦ by
        rw [hEn]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [hEnonneg y hy.1])
          (sub_nonneg.2 hy.2.le))
      (fun z hz ↦ by
        rcases hz.1.eq_or_lt with rfl | hz'
        · simp
        · rw [hEgt z hz', hEn]; simp)
  have hconvI : ConvexOn ℝ (Ioi 0) E := by
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    exact (hglue (max x (max y (q.node n)))).2 ⟨h0 ▸ hx.le, le_max_left _ _⟩
      ⟨h0 ▸ hy.le, (le_max_left _ _).trans (le_max_right _ _)⟩ ha hb hab
  have hup (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : E x ≤ 1 := by
    have hx0 : q.node 0 ≤ x := h0 ▸ hx.le
    by_cases hxn : x ≤ q.node n
    · rw [hEf x ⟨hx0, hxn⟩, ← hC0, ← hfK (Nat.zero_le _)]
      exact hanti ⟨le_rfl, hK0n.le⟩ ⟨hx0, hxn⟩ hx0
    · rw [hEgt x (not_le.1 hxn)]; exact zero_le_one
  -- the first slope is at least `-1`: the first quote lies above intrinsic value
  have hslope : -1 ≤ (q.value 1 - 1) / q.node 1 := by
    rw [le_div_iff₀ (h0 ▸ hK01)]
    have := (le_max_left _ _).trans (hint 1 hn)
    linarith
  have hlow (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : max (1 - x) 0 ≤ E x := by
    have hx0 : q.node 0 ≤ x := h0 ▸ hx.le
    refine max_le ?_ (hEnonneg x hx0)
    by_cases hxn : x ≤ q.node n
    · by_cases hx1 : x ≤ q.node 1
      · rw [hEf x ⟨hx0, hxn⟩, hf,
          piecewiseLinear_eq_segment hn hq (i := 0) hn ⟨hx0, hx1⟩]
        show 1 - x ≤
          q.value 0 + (q.value 1 - q.value 0) / (q.node 1 - q.node 0) * (x - q.node 0)
        rw [hC0, h0, sub_zero, sub_zero]
        linarith [mul_le_mul_of_nonneg_right hslope hx.le]
      · replace hx1 := not_le.1 hx1
        have hsec := hconv.secant_mono (a := q.node 0) ⟨le_rfl, hK0n.le⟩ (x := q.node 1)
          ⟨hK01.le, hK1n⟩ (y := x) ⟨hx0, hxn⟩ hK01.ne' (by rw [h0]; exact hx.ne') hx1.le
        have hE1 : E (q.node 1) = q.value 1 := by rw [hEf _ ⟨hK01.le, hK1n⟩, hfK hn]
        rw [hE1, hE0, h0, sub_zero, sub_zero] at hsec
        have h2 := hslope.trans hsec
        rw [le_div_iff₀ hx] at h2
        linarith
    · rw [hEgt x (not_le.1 hxn)]
      have := (le_max_left _ _).trans (hint n le_rfl)
      rw [hCn] at this
      linarith [not_le.1 hxn]
  exact IsNormalizedCallPrice.of_convexOn hconvI hlow hup
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (q.node n)] with x hx using (hEgt x hx).symm))

/-- **Arbitrage-free quotes are the call prices of a market.** Arbitrage-free quotes that
start at the forward `1` at strike `0`, end at the worthless call `0` and lie above intrinsic
value are the call prices, at the quoted nodes, of a market with unit numéraire, a
nonnegative asset of forward one and a pricing measure. By Roper's converse, applied to the
piecewise-linear interpolant continued by `0` (`isNormalizedCallPrice_callPriceExtension`). -/
theorem exists_market_of_isArbitrageFreeQuotes {n : ℕ} {q : Knots n} (hn : 1 ≤ n)
    (hq : IsArbitrageFreeQuotes q) (h0 : q.node 0 = 0) (hC0 : q.value 0 = 1)
    (hCn : q.value n = 0) (hint : ∀ i ≤ n, max (1 - q.node i) 0 ≤ q.value i) :
    ∃ (M : Market Unit ℝ) (Q : Measure ℝ), (∀ t ω, M.numeraire t ω = 1) ∧
      (∀ ω, 0 ≤ M.asset () 1 ω) ∧ M.IsPricingMeasure 1 Q ∧
      M.price Q (.pay 1 (.obs () 1)) = 1 ∧
      ∀ i, 1 ≤ i → i ≤ n → M.price Q (europeanCall (q.node i) 1) = q.value i := by
  obtain ⟨M, Q, hnum, hasset, hQ, hfwd, hcall⟩ :=
    exists_market_of_isNormalizedCallPrice
      (isNormalizedCallPrice_callPriceExtension hn hq h0 hC0 hCn hint)
  refine ⟨M, Q, hnum, hasset, hQ, hfwd, fun i hi1 hin ↦ ?_⟩
  have hKi : 0 < q.node i := h0 ▸ q.node_mono (mem_Iic.2 (by omega)) (mem_Iic.2 hin) hi1
  rw [hcall _ hKi, callPriceExtension, ite_eq_left (q.node_mono.monotoneOn (mem_Iic.2 hin)
    (mem_Iic.2 le_rfl) hin), piecewiseLinear_eq_knot hn hq hin]

end MathFinLib
