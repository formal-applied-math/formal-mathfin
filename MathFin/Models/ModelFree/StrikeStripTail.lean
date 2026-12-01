/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Init
public import MathFin.Models.ModelFree.CallPriceFunction
public import MathFin.Models.ModelFree.CarrMadanMarket
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tail bounds of the strike strip

The strip `K ↦ C K / K²` of a normalised call price function `C` has a bounded tail: beyond a
cut-off `A > 0` it holds at most `C A / A` (`IsNormalizedCallPrice.stripTail_le`), the
monotonicity bound of White's eq. (15). In a market with unit numéraire the same number bounds a
truncation error (`Market.IsPricingMeasure.expectedLogStripTail_le`): for a terminal that stays
in `[L, U]` almost surely under a pricing measure, with `0 < L ≤ κ ≤ A ≤ U`, the Carr–Madan
decomposition of the expected log payoff in market prices, with its call strip cut at `A`, errs
by at most the market's call price at `A` over `A`.

Near strike zero the put companion `K ↦ C K + K − 1`, the put–call parity companion of `C` at
unit forward, has two limits. With `d₀` the right derivative of `C` at `0`, `(C K + K − 1)/K`
tends to `1 + d₀` as `K → 0⁺` (`IsNormalizedCallPrice.putRatio_tendsto`); when `C` prices a
terminal law, `1 + d₀` is the mass that law holds at strike zero. With `C` differentiable on the
positive strikes with derivative `D` and `(D t + 1)/t → c` as `t → 0⁺`, the ratio
`(C K + K − 1)/K²` tends to `c / 2` as `K → 0⁺` (`IsNormalizedCallPrice.putRatioSq_tendsto`),
the `c / 2` of White's eq. (16); when `C` prices a terminal law with no atom at zero, `c` is that
law's density at zero. When `1 + d₀ > 0` and `A > 0`, the integral of `(C K + K − 1)/K²` over
`(a, A]` tends to infinity as `a → 0⁺` (`IsNormalizedCallPrice.smallStrikeIntegral_diverge`).

## Main results

* `IsNormalizedCallPrice.stripTail_le`: for a normalised call price function `C` and `A > 0`,
  the integral of `C K / K²` over `(A, ∞)` is at most `C A / A`.
* `Market.IsPricingMeasure.expectedLogStripTail_le`: in a market with unit numéraire, for a
  terminal in `[L, U]` almost surely under a pricing measure, with `0 < L ≤ κ ≤ A ≤ U`, the
  Carr–Madan decomposition of the expected log payoff with its call strip cut at `A` errs by at
  most the market's call price at `A` over `A`.
* `IsNormalizedCallPrice.putRatio_tendsto`: for a normalised call price function `C` with right
  derivative `d₀` at `0`, `(C K + K − 1)/K → 1 + d₀` as `K → 0⁺`; when `C` prices a terminal
  law, the limit is the mass that law holds at strike zero.
* `IsNormalizedCallPrice.putRatioSq_tendsto`: for a normalised call price function `C`
  differentiable on the positive strikes with derivative `D`, if `(D t + 1)/t → c` as
  `t → 0⁺`, then `(C K + K − 1)/K² → c / 2` as `K → 0⁺`; when `C` prices a terminal law with
  no atom at zero, the limit is half that law's density at zero.
* `IsNormalizedCallPrice.smallStrikeIntegral_diverge`: for a normalised call price function `C`
  with right derivative `d₀` at `0`, `1 + d₀ > 0` and `A > 0`, the integral of
  `(C K + K − 1)/K²` over `(a, A]` tends to infinity as `a → 0⁺`; when `C` prices a terminal
  law, the hypothesis says the law puts positive mass on strike zero.
* `antitone_tailIntegral_le`: for `A > 0` and an antitone function `f` with `f K / K²`
  integrable on `(A, ∞)`, that integral is at most `f A / A`. The bound behind both strip
  bounds.
* `tendsto_const_sub_log`: `θ · (c − log a)` tends to infinity as `a → 0⁺` for `θ > 0`. The
  comparison behind the divergence.

## References

* [R. White, *Equity Variance Swap with Dividends*][White2012EquityVarianceSwaps],
  §1, eqs. (15)–(17)
* [Carr and Madan][CarrMadan2001]

## Tags

strike strip, variance swap replication, truncation error, small-strike limit,
put-call parity, Carr–Madan, JEL G13, MSC 91G20
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal
open MathFin.Contracts

namespace MathFin

/-- **The tail bound behind the strip bound**: for `A > 0` and an antitone function `f` whose
strip `f K / K²` is integrable on `(A, ∞)`, that integral is at most `f A / A`: the integrand is
at most `f A / K²` there, and the integral of `1/K²` over `(A, ∞)` is `1 / A`. -/
theorem antitone_tailIntegral_le {f : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (hant : AntitoneOn f (Set.Ioi 0))
    (hint : IntegrableOn (fun K ↦ f K / K ^ 2) (Set.Ioi A)) :
    ∫ K in Set.Ioi A, f K / K ^ 2 ≤ f A / A := by
  have hK2 : ∀ K ∈ Set.Ioi A, f K / K ^ 2 ≤ f A * K ^ (-2 : ℝ) := by
    intro K hK
    have hKpos : (0 : ℝ) < K := hA.trans (mem_Ioi.1 hK)
    calc f K / K ^ 2 = f K * (K ^ 2)⁻¹ := div_eq_mul_inv _ _
      _ = f K * K ^ (-2 : ℝ) := by rw [Real.rpow_neg hKpos.le (2 : ℝ), Real.rpow_ofNat]
      _ ≤ f A * K ^ (-2 : ℝ) := by
        refine mul_le_mul_of_nonneg_right
          (hant (mem_Ioi.2 hA) (mem_Ioi.2 (hA.trans (mem_Ioi.1 hK))) (le_of_lt (mem_Ioi.1 hK)))
          (Real.rpow_nonneg hKpos.le (-2 : ℝ))
  have hint' : IntegrableOn (fun K : ℝ ↦ f A * K ^ (-2 : ℝ)) (Set.Ioi A) :=
    Integrable.const_mul
      (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := A)
        (show (-2 : ℝ) < -1 by norm_num) hA).integrable (f A)
  have hval : (∫ K in Set.Ioi A, f A * K ^ (-2 : ℝ) ∂volume) = f A / A := by
    have hA0 : A ≠ 0 := hA.ne'
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (a := (-2 : ℝ))
      (show (-2 : ℝ) < -1 by norm_num) hA]
    norm_num
    rw [Real.rpow_neg_one]
    field_simp
  calc ∫ K in Set.Ioi A, f K / K ^ 2 ≤ ∫ K in Set.Ioi A, f A * K ^ (-2 : ℝ) ∂volume :=
      setIntegral_mono_on hint hint' measurableSet_Ioi hK2
    _ = f A / A := hval

/-- **The tail of the strike strip is bounded by `C A / A`** (White eq. (15)). For a normalised
call price function `C` and `A > 0`, monotonicity in the strike bounds the strip integrand
`C K / K²` by `C A / K²` on `(A, ∞)`, whose integral is `C A / A`. -/
theorem IsNormalizedCallPrice.stripTail_le {C : ℝ → ℝ} (hC : IsNormalizedCallPrice C)
    {A : ℝ} (hA : 0 < A) :
    ∫ K in Set.Ioi A, C K / K ^ 2 ≤ C A / A := by
  have hint : IntegrableOn (fun K : ℝ ↦ C K / K ^ 2) (Set.Ioi A) := by
    have hconv : ConvexOn ℝ (Set.Ioi 0) C := hC.convexOn
    have hcont : ContinuousOn (fun K : ℝ ↦ C K / K ^ 2) (Set.Ioi A) :=
      ContinuousOn.div
        ((ConvexOn.continuousOn (C := Set.Ioi 0) isOpen_Ioi hconv).mono
          fun K hK ↦ mem_Ioi.2 (hA.trans (mem_Ioi.1 hK)))
        (continuousOn_pow 2)
        (fun K hK ↦ pow_ne_zero 2 (hA.trans (mem_Ioi.1 hK)).ne')
    have hmeas : AEStronglyMeasurable (fun K : ℝ ↦ C K / K ^ 2) (volume.restrict (Set.Ioi A)) :=
      ContinuousOn.aestronglyMeasurable hcont measurableSet_Ioi
    have hint' : IntegrableOn (fun K : ℝ ↦ C A * K ^ (-2 : ℝ)) (Set.Ioi A) :=
      Integrable.const_mul
        (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := A)
          (show (-2 : ℝ) < -1 by norm_num) hA).integrable (C A)
    have hbdd : ∀ᵐ K ∂(volume.restrict (Set.Ioi A)), ‖C K / K ^ 2‖ ≤ C A * K ^ (-2 : ℝ) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with K hK
      have hKpos : (0 : ℝ) < K := hA.trans (mem_Ioi.1 hK)
      have h0 : 0 ≤ C K :=
        (le_max_right (1 - K) 0).trans (hC.intrinsic_le K (hA.trans (mem_Ioi.1 hK)))
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 (by positivity))]
      calc C K / K ^ 2 = C K * (K ^ 2)⁻¹ := div_eq_mul_inv _ _
        _ = C K * K ^ (-2 : ℝ) := by rw [Real.rpow_neg hKpos.le (2 : ℝ), Real.rpow_ofNat]
        _ ≤ C A * K ^ (-2 : ℝ) := by
          refine mul_le_mul_of_nonneg_right
            (hC.antitoneOn (mem_Ioi.2 hA) (mem_Ioi.2 (hA.trans (mem_Ioi.1 hK)))
              (le_of_lt (mem_Ioi.1 hK)))
            (Real.rpow_nonneg hKpos.le (-2 : ℝ))
    exact Integrable.mono' hint' hmeas hbdd
  refine antitone_tailIntegral_le hA hC.antitoneOn hint


/-- **The truncated log strip in a market** (White eq. (15) as an error bound). In a market with
unit numéraire, let `Q` price the market up to `T` with the terminal bounded a.s. in `[L, U]` and
`0 < L ≤ κ ≤ A ≤ U`. The Carr–Madan decomposition of the expected log payoff in market prices,
with the call strip cut at `A`, errs by at most the market's call price at `A` over `A`:

`|𝔼_Q[log S_T] − (log κ + κ⁻¹(𝔼_Q[S_T] − κ) + ∫_L^κ −(K²)⁻¹ P(K) dK
    + ∫_κ^A −(K²)⁻¹ C(K) dK)| ≤ C(A)/A`,

where `P(K)` and `C(K)` denote the market's prices of the European put and the European call at
strike `K` and maturity `T` (a market price, not the normalised function `C` of the other
statements). The error is the mass the call strip holds beyond the cut-off, and monotonicity of
the call price in the strike bounds that mass by the price at `A` over `A`. -/
theorem Market.IsPricingMeasure.expectedLogStripTail_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market Unit Ω} {T : ℝ≥0} {Q : Measure Ω}
    (hQ : M.IsPricingMeasure T Q) (hN : ∀ t x, M.numeraire t x = 1)
    {L U κ A : ℝ} (hL : 0 < L) (hLκ : L ≤ κ) (hκU : κ ≤ U) (hκA : κ ≤ A) (hAU : A ≤ U)
    (hS : ∀ᵐ x ∂Q, M.asset () T x ∈ Icc L U) :
    |∫ x, Real.log (M.asset () T x) ∂Q
        - (Real.log κ + κ⁻¹ * (∫ x, M.asset () T x ∂Q - κ)
          + (∫ K in L..κ, -(K ^ 2)⁻¹ * M.price Q (europeanPut K T))
          + (∫ K in κ..A, -(K ^ 2)⁻¹ * M.price Q (europeanCall K T)))|
      ≤ M.price Q (europeanCall A T) / A := by
  have := hQ.isProb
  have hY : Integrable (M.asset () T) Q := hQ.integrable_asset hN
  have hSω : ∀ᵐ x ∂Q, L ≤ M.asset () T x ∧ M.asset () T x ≤ U := by
    filter_upwards [hS] with x hx using ⟨hx.1, hx.2⟩
  have hA0 : (0 : ℝ) < A := lt_of_lt_of_le hL (le_trans hLκ (le_trans hκA le_rfl))
  have hU0 : (0 : ℝ) < U := lt_of_lt_of_le hL (le_trans hLκ hκU)
  have hrep : ∀ K : ℝ, M.price Q (europeanCall K T) = ∫ x, max (M.asset () T x - K) 0 ∂Q :=
    fun K ↦ price_europeanCall_of_numeraire_eq_one hN K
  have hnn : ∀ K : ℝ, 0 ≤ M.price Q (europeanCall K T) := by
    intro K
    rw [hrep K]
    exact integral_nonneg fun x ↦ le_max_right _ _
  have hant : AntitoneOn (fun K : ℝ ↦ M.price Q (europeanCall K T)) (Set.Ioi 0) := by
    intro x hx y hy hxy
    simp only
    rw [hrep y, hrep x]
    exact integral_mono ((hY.sub (integrable_const y)).pos_part)
      ((hY.sub (integrable_const x)).pos_part)
      (fun ω ↦ max_le_max (sub_le_sub_left hxy (M.asset () T ω)) le_rfl)
  have hpriceB : ∀ K ∈ Set.Ioi 0, M.price Q (europeanCall K T) ≤ U := by
    intro K hK
    have hK0 : (0 : ℝ) ≤ K := le_of_lt hK
    have hle : ∀ᵐ x ∂Q, max (M.asset () T x - K) 0 ≤ U := by
      filter_upwards [hSω] with x hx
      exact max_le (by linarith [hx.2, hK0]) (by linarith [hx.2, hU0.le])
    rw [hrep K]
    have hb := integral_mono_ae ((hY.sub (integrable_const K)).pos_part)
      (integrable_const U) hle
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hb
    exact hb
  -- measurability of the price in the strike, through the payoff integral
  have hpriceVol : AEStronglyMeasurable
      (fun K : ℝ ↦ M.price Q (europeanCall K T)) volume := by
    have hjoint : AEStronglyMeasurable
        (fun p : ℝ × Ω ↦ max (M.asset () T p.2 - p.1) 0) (volume.prod Q) :=
      (show Continuous fun q : ℝ × ℝ ↦ max (q.1 - q.2) 0 from by fun_prop).comp_aestronglyMeasurable
        ((hY.aestronglyMeasurable.comp_snd).prodMk measurable_fst.aestronglyMeasurable)
    have hsec2 : AEStronglyMeasurable
        (fun K : ℝ ↦ ∫ x, max (M.asset () T x - K) 0 ∂Q) volume :=
      hjoint.integral_prod_right' (μ := volume) (ν := Q)
    exact hsec2.congr (Eventually.of_forall fun K ↦ (hrep K).symm)
  -- the tail integrability, bounded by the terminal's upper value over K²
  have hint : IntegrableOn (fun K : ℝ ↦ M.price Q (europeanCall K T) / K ^ 2) (Set.Ioi A) := by
    have hint' : IntegrableOn (fun K : ℝ ↦ U * K ^ (-2 : ℝ)) (Set.Ioi A) :=
      Integrable.const_mul
        (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := A)
          (show (-2 : ℝ) < -1 by norm_num) hA0) U
    refine Integrable.mono' hint' ?_ ?_
    · exact (hpriceVol.mono_measure (Measure.restrict_le_self)).mul
        (ContinuousOn.aestronglyMeasurable
          (ContinuousOn.inv₀ (continuousOn_pow 2)
            (fun (K : ℝ) (hK : K ∈ Set.Ioi A) ↦
              pow_ne_zero 2 (hA0.trans (mem_Ioi.1 hK)).ne'))
          measurableSet_Ioi)
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with K hK
      have hK0 : (0 : ℝ) < K := hA0.trans (mem_Ioi.1 hK)
      have hpos : 0 ≤ M.price Q (europeanCall K T) := hnn K
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hpos (by positivity))]
      calc M.price Q (europeanCall K T) / K ^ 2
          = M.price Q (europeanCall K T) * K ^ (-2 : ℝ) := by
            rw [div_eq_mul_inv, Real.rpow_neg hK0.le (2 : ℝ), Real.rpow_ofNat]
        _ ≤ U * K ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right (hpriceB K (hA0.trans (mem_Ioi.1 hK)))
              (Real.rpow_nonneg hK0.le (-2 : ℝ))
  have htail : ∫ K in Set.Ioi A, M.price Q (europeanCall K T) / K ^ 2
      ≤ M.price Q (europeanCall A T) / A :=
    antitone_tailIntegral_le hA0 hant hint
  have hcM := hQ.integral_eq_carrMadan hN (f := Real.log) (f' := fun t ↦ t⁻¹)
      (f'' := fun K ↦ -(K ^ 2)⁻¹) hLκ hκU hS
      (fun t ht ↦ Real.hasDerivAt_log (by linarith [hL, ht.1]))
      (fun t ht ↦ by simpa using hasDerivAt_inv (by linarith [hL, ht.1]))
      (((continuousOn_id.pow 2).inv₀
        (fun (K : ℝ) (hK : K ∈ Set.Icc L U) ↦ pow_ne_zero 2 ((lt_of_lt_of_le hL hK.1).ne'))).neg)
  -- the weight integrand is a.e.-measurable on the whole line and bounded on compact
  -- positive strike ranges
  have hinvAe : AEStronglyMeasurable (fun K : ℝ ↦ ((K : ℝ) ^ 2)⁻¹) volume :=
    (by fun_prop : Measurable fun K : ℝ ↦ ((K : ℝ) ^ 2)⁻¹) |>.aestronglyMeasurable
  have hwAe : AEStronglyMeasurable
      (fun K : ℝ ↦ -(K ^ 2)⁻¹ * M.price Q (europeanCall K T)) volume :=
    hinvAe.neg.mul hpriceVol
  have hgen : ∀ b c : ℝ, 0 < b → b ≤ c → IntervalIntegrable
      (fun K : ℝ ↦ -(K ^ 2)⁻¹ * M.price Q (europeanCall K T)) volume b c := by
    intro b c hb0 hbc
    have hmeasIoc : AEStronglyMeasurable
        (fun K : ℝ ↦ -(K ^ 2)⁻¹ * M.price Q (europeanCall K T))
        (volume.restrict (Set.Ioc b c)) :=
      hwAe.mono_measure (Measure.restrict_le_self (s := Set.Ioc b c))
    have hbdd : ∀ᵐ K ∂(volume.restrict (Set.Ioc b c)),
        ‖-(K ^ 2)⁻¹ * M.price Q (europeanCall K T)‖ ≤ U / b ^ 2 := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with K hK
      have hKb : b ≤ K := le_of_lt hK.1
      have hK0 : (0 : ℝ) < K := hb0.trans_le hKb
      have hinv : (K ^ 2)⁻¹ ≤ (b ^ 2)⁻¹ :=
        inv_anti₀ (show (0 : ℝ) < b ^ 2 from by positivity)
          (pow_le_pow_left₀ (le_of_lt hb0) hKb 2)
      calc ‖-(K ^ 2)⁻¹ * M.price Q (europeanCall K T)‖
          = M.price Q (europeanCall K T) * (K ^ 2)⁻¹ := by
            rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity),
              abs_of_nonneg (hnn K), mul_comm]
        _ ≤ U * (K ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (hpriceB K (hb0.trans_le hKb))
              (show (0 : ℝ) ≤ (K ^ 2)⁻¹ from by positivity)
        _ ≤ U * (b ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv (le_of_lt hU0)
        _ = U / b ^ 2 := rfl
    refine ⟨Integrable.mono' (integrableOn_const (μ := volume) (s := Set.Ioc b c)
      (by simp [Real.volume_Ioc])) hmeasIoc hbdd, ?_⟩
    exact (Set.Ioc_eq_empty_of_le hbc) ▸ integrableOn_empty
  have hintw1 := hgen κ A (lt_of_lt_of_le hL (le_trans hLκ le_rfl)) (le_trans hκA le_rfl)
  have hintw2 := hgen A U hA0 hAU
  have hsplit : (∫ K in κ..U, -(K ^ 2)⁻¹ * M.price Q (europeanCall K T))
      = (∫ K in κ..A, -(K ^ 2)⁻¹ * M.price Q (europeanCall K T))
        + (∫ K in A..U, -(K ^ 2)⁻¹ * M.price Q (europeanCall K T)) :=
    (intervalIntegral.integral_add_adjacent_intervals hintw1 hintw2).symm
  have hdiff : ∫ x, Real.log (M.asset () T x) ∂Q
      - (Real.log κ + κ⁻¹ * (∫ x, M.asset () T x ∂Q - κ)
        + (∫ K in L..κ, -(K ^ 2)⁻¹ * M.price Q (europeanPut K T))
        + (∫ K in κ..A, -(K ^ 2)⁻¹ * M.price Q (europeanCall K T)))
      = -∫ K in A..U, (K ^ 2)⁻¹ * M.price Q (europeanCall K T) := by
    rw [hcM, hsplit]
    ring_nf
    rw [intervalIntegral.integral_neg]
  rw [hdiff]
  have hnnI : 0 ≤ ∫ K in A..U, (K ^ 2)⁻¹ * M.price Q (europeanCall K T) := by
    refine intervalIntegral.integral_nonneg hAU ?_
    intro K hK
    exact mul_nonneg (by positivity) (hnn K)
  rw [abs_neg, abs_of_nonneg hnnI, intervalIntegral.integral_of_le hAU]
  have hpt : ∀ᵐ K : ℝ ∂volume, K ∈ Set.Ioc A U →
      (K ^ 2)⁻¹ * M.price Q (europeanCall K T) = M.price Q (europeanCall K T) / K ^ 2 :=
    Eventually.of_forall fun K hK => by
      have hK0 : (0 : ℝ) < K := hA0.trans hK.1
      rw [div_eq_mul_inv, mul_comm]
  have hmono : 0 ≤ᵐ[volume.restrict (Set.Ioi A)]
      (fun K : ℝ ↦ M.price Q (europeanCall K T) / K ^ 2) :=
    Eventually.of_forall fun K ↦ mul_nonneg (hnn K) (inv_nonneg.2 (sq_nonneg K))
  have hsub : Set.Ioc A U ≤ᵐ[volume] Set.Ioi A :=
    Eventually.of_forall fun K hK ↦ Set.mem_Ioi.2 hK.1
  exact le_trans (le_trans
    (le_of_eq (MeasureTheory.setIntegral_congr_ae measurableSet_Ioc hpt))
    (MeasureTheory.setIntegral_mono_set hint hmono hsub)) htail

/-- **The put companion's first-order small-strike limit.** For a normalised call price
function `C` with right derivative `d₀` at `0`, the function `(C K + K − 1)/K` tends to
`1 + d₀` as `K → 0⁺`. The numerator is the put–call parity companion of `C` at unit forward:
when `C` is a market's normalised call price function, it is the undiscounted put price divided
by the strike. When `C` prices a terminal law, the limit is the mass that law holds at strike
zero: the right derivative of the call price function at zero is `−1` plus that atom. -/
theorem IsNormalizedCallPrice.putRatio_tendsto {C : ℝ → ℝ} (hC : IsNormalizedCallPrice C)
    {d₀ : ℝ} (hd₀ : HasDerivWithinAt C d₀ (Set.Ioi 0) 0) :
    Tendsto (fun k ↦ (C k + k - 1) / k) (𝓝[>] 0) (𝓝 (1 + d₀)) := by
  have hslope : Tendsto (slope C 0) (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 d₀) :=
    (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))
      (by simp)).mp hd₀
  have hC0 : C 0 = 1 := by
    have hto : Tendsto (fun k : ℝ ↦ C k) (𝓝[Set.Ioi 0] 0) (𝓝 (C 0)) := by
      have hid : Tendsto (fun k : ℝ ↦ k) (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        ((continuous_id (X := ℝ)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
      have h1 : Tendsto (fun k : ℝ ↦ slope C 0 k * k) (𝓝[Set.Ioi 0] 0) (𝓝 (0 : ℝ)) := by
        simpa using hslope.mul hid
      have h2 : (fun k : ℝ ↦ C k) = fun k : ℝ ↦ slope C 0 k * k + C 0 := by
        funext k
        by_cases hk : k = 0
        · subst hk
          rw [slope_def_field]
          simp
        · rw [slope_def_field]
          field_simp
          ring
      rw [h2]
      simpa using h1.add (tendsto_const_nhds (f := 𝓝[Set.Ioi 0] (0 : ℝ)) (x := C 0))
    exact tendsto_nhds_unique hto hC.tendsto_one
  have hev : (fun k : ℝ ↦ (C k + k - 1) / k)
      =ᶠ[𝓝[Set.Ioi 0] (0 : ℝ)] (fun k : ℝ ↦ slope C 0 k + 1) := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hs : slope C 0 k = (C k - C 0) / k := by
      rw [slope_def_field, sub_zero]
    have hk0 : k ≠ 0 := (mem_Ioi.1 hk).ne'
    rw [hs, hC0]
    field_simp
    ring
  have hres := Tendsto.congr' hev.symm
    (hslope.add (tendsto_const_nhds (f := 𝓝[Set.Ioi 0] (0 : ℝ)) (x := (1 : ℝ))))
  rwa [add_comm] at hres

/-- **The put companion's second-order small-strike limit** (White eq. (16)). For a normalised
call price function `C`, differentiable on the positive strikes with derivative `D`, whose
scaled right slope `(D t + 1)/t` tends to `c` as `t → 0⁺`, the ratio `(C K + K − 1)/K²` tends
to `c / 2` as `K → 0⁺`. When `C` prices a terminal law with no atom at zero, `c` is that law's
density at zero, so the limit is half the density at zero. -/
theorem IsNormalizedCallPrice.putRatioSq_tendsto {C : ℝ → ℝ} (hC : IsNormalizedCallPrice C)
    {D : ℝ → ℝ} {c : ℝ} (hD : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt C (D t) t)
    (hc : Tendsto (fun t ↦ (D t + 1) / t) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun k ↦ (C k + k - 1) / k ^ 2) (𝓝[>] 0) (𝓝 (c / 2)) := by
  have hP : Tendsto (fun k : ℝ ↦ C k + k - 1) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun k : ℝ ↦ C k - 1) (𝓝[>] 0) (𝓝 0) := by
      have := hC.tendsto_one.sub_const (1 : ℝ)
      simpa using this
    have h2 : Tendsto (fun k : ℝ ↦ k) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_id (X := ℝ)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    have h3 : Tendsto (fun k : ℝ ↦ (C k - 1) + k) (𝓝[>] 0) (𝓝 (0 + 0)) := h1.add h2
    have h3' : Tendsto (fun k : ℝ ↦ (C k - 1) + k) (𝓝[>] 0) (𝓝 0) := by
      simpa using h3
    exact h3'.congr' (Eventually.of_forall fun k ↦
      show (C k - 1) + k = C k + k - 1 from by ring)
  have hdiv : Tendsto (fun x : ℝ ↦ (D x + 1) / (2 * x)) (𝓝[>] 0) (𝓝 (c / 2)) := by
    have h : Tendsto (fun x : ℝ ↦ (D x + 1) / x / 2) (𝓝[>] 0) (𝓝 (c / 2)) :=
      hc.div_const (2 : ℝ)
    refine h.congr' (Eventually.of_forall fun x ↦ ?_)
    field_simp
  have hg : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h := (continuous_pow 2).tendsto (0 : ℝ)
    simpa using h.mono_left nhdsWithin_le_nhds
  exact HasDerivAt.lhopital_zero_right_on_Ioo
    (a := (0 : ℝ)) (b := (1 : ℝ)) (l := 𝓝 (c / 2))
    (f := fun x : ℝ ↦ C x + x - 1) (f' := fun x : ℝ ↦ D x + 1)
    (g := fun x : ℝ ↦ x ^ 2) (g' := fun x : ℝ ↦ 2 * x)
    (by norm_num)
    (fun x hx => ((hD x (mem_Ioi.2 hx.1)).add (hasDerivAt_id x)).sub_const
      (1 : ℝ))
    (fun x _hx => ((hasDerivAt_id x).pow 2).congr_deriv
      (by simp only [Nat.cast_ofNat, id_eq]; ring))
    (fun x hx => mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt (mem_Ioi.2 hx.1)))
    hP hg
    hdiv

/-- `θ · (c − log a)` tends to infinity along `a → 0⁺` for `θ > 0`. -/
theorem tendsto_const_sub_log {c θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun a : ℝ ↦ θ * (c - Real.log a)) (𝓝[>] 0) Filter.atTop := by
  refine tendsto_atTop.2 fun R ↦ ?_
  set B := Real.exp (c - R / θ) with hB
  have hBpos : 0 < B := Real.exp_pos _
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (lt_min (by linarith : (0 : ℝ) < 1) hBpos)), self_mem_nhdsWithin] with a ha ha'
  have ha2 : a < B := lt_of_lt_of_le ha (min_le_right _ _)
  have hlog : Real.log a ≤ c - R / θ := by
    have h := Real.log_le_log ha' (le_of_lt ha2)
    rwa [hB, Real.log_exp] at h
  have h1 : R ≤ θ * (R / θ) := by
    field_simp
    linarith
  refine le_trans h1 ?_
  exact mul_le_mul_of_nonneg_left (by linarith : R / θ ≤ c - Real.log a) hθ.le

/-- **A positive first-order limit makes the small-strike strip diverge.** For a normalised
call price function `C` with right derivative `d₀` at `0`, `1 + d₀ > 0` and `A > 0`, the integral
of the put companion `(C K + K − 1)/K²` over `(a, A]` tends to infinity as the lower cut-off `a`
tends to `0`. When `C` prices a terminal law, the hypothesis says the law puts positive mass on
strike zero. White's eq. (17) approximates the small-strike integral `∫₀^A P(k)/k² dk` by
`P(A)/(2A) + θ`, with `θ` that mass: when `C` prices a law the put companion is that put price,
and by this theorem the integral has no finite value. -/
theorem IsNormalizedCallPrice.smallStrikeIntegral_diverge {C : ℝ → ℝ}
    (hC : IsNormalizedCallPrice C) {d₀ : ℝ} (hd₀ : HasDerivWithinAt C d₀ (Set.Ioi 0) 0)
    (hθ : 0 < 1 + d₀) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun a : ℝ ↦ ∫ K in Set.Ioc a A, (C K + K - 1) / K ^ 2) (𝓝[>] 0) Filter.atTop := by
  have hg := putRatio_tendsto hC hd₀
  have hθ' : (0 : ℝ) < (1 + d₀) / 2 := by linarith
  obtain ⟨δ, hδpos, hδ⟩ : ∃ δ > 0, ∀ k ∈ Set.Ioo (0 : ℝ) δ,
      (1 + d₀) / 2 < (C k + k - 1) / k := by
    have hge := hg.eventually (eventually_gt_nhds (by linarith : (1 + d₀) / 2 < 1 + d₀))
    rw [eventually_nhdsWithin_iff] at hge
    obtain ⟨t, ht, ht'⟩ := Filter.eventually_iff_exists_mem.1 hge
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 ht
    refine ⟨ε, hε, fun k hk ↦ ht' k (hsub ?_) (mem_Ioi.2 (mem_Ioo.1 hk).1)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    have h1 : 0 < k := (mem_Ioo.1 hk).1
    rw [abs_of_pos h1]
    exact hk.2
  set m := min (δ / 2) A with hm
  have hmA : m ≤ A := min_le_right _ _
  have hmδ2 : m ≤ δ / 2 := min_le_left _ _
  have hmpos : 0 < m := lt_min (by linarith) hA
  have hminor : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ((1 + d₀) / 2) * (Real.log m - Real.log a)
        ≤ ∫ K in Set.Ioc a A, (C K + K - 1) / K ^ 2 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hmpos),
      self_mem_nhdsWithin] with a ha ha'
    have haa : a ≤ A := le_of_lt (lt_of_lt_of_le ha hmA)
    have ham : a ≤ m := le_of_lt ha
    have hconv : ConvexOn ℝ (Set.Ioi 0) C := hC.convexOn
    have hCcont : ContinuousOn (fun K : ℝ ↦ C K) (Set.Ioi 0) :=
      ConvexOn.continuousOn (C := Set.Ioi 0) isOpen_Ioi hconv
    have hsum : ContinuousOn (fun K : ℝ ↦ C K + K - 1) (Set.Ioi 0) :=
      ContinuousOn.congr
        (hCcont.add (by fun_prop : ContinuousOn (fun K : ℝ ↦ K - 1) (Set.Ioi 0)))
        (fun K _hK ↦ by simp only [Pi.add_apply]; ring)
    have hcont : ContinuousOn (fun K : ℝ ↦ (C K + K - 1) / K ^ 2) (Set.Ioi 0) :=
      ContinuousOn.div hsum (continuousOn_pow 2)
        (fun (K : ℝ) (hK : K ∈ Set.Ioi (0 : ℝ)) ↦ pow_ne_zero 2 (mem_Ioi.1 hK).ne')
    have hsub : Set.uIcc a A ⊆ Set.Ioi 0 := fun K hK ↦
      mem_Ioi.2 (lt_of_lt_of_le (lt_min ha' hA) hK.1)
    have hinta : IntervalIntegrable (fun K : ℝ ↦ (C K + K - 1) / K ^ 2) volume a A :=
      (hcont.mono hsub).intervalIntegrable
    have hintm : IntervalIntegrable (fun K : ℝ ↦ (C K + K - 1) / K ^ 2) volume a m :=
      (hcont.mono (show Set.uIcc a m ⊆ Set.Ioi 0 from fun K hK ↦ mem_Ioi.2
        (lt_of_lt_of_le (lt_min ha' hmpos) hK.1))).intervalIntegrable
    have hintm2 : IntervalIntegrable (fun K : ℝ ↦ (C K + K - 1) / K ^ 2) volume m A :=
      (hcont.mono (show Set.uIcc m A ⊆ Set.Ioi 0 from fun K hK ↦ mem_Ioi.2
        (lt_of_lt_of_le hmpos
          (le_trans (le_of_eq (min_eq_left hmA).symm) hK.1)))).intervalIntegrable
    have hintw : IntervalIntegrable (fun K : ℝ ↦ ((1 + d₀) / 2) * K⁻¹) volume a m :=
      ((((continuousOn_id (α := ℝ)).inv₀ fun K hK ↦ (mem_Ioi.1 hK).ne').const_mul
        ((1 + d₀) / 2)).mono (show Set.uIcc a m ⊆ Set.Ioi 0 from fun K hK ↦ mem_Ioi.2
          (lt_of_lt_of_le (lt_min ha' hmpos) hK.1))).intervalIntegrable
    have hsplit : (∫ K in a..A, (C K + K - 1) / K ^ 2)
        = (∫ K in a..m, (C K + K - 1) / K ^ 2) + (∫ K in m..A, (C K + K - 1) / K ^ 2) :=
      (intervalIntegral.integral_add_adjacent_intervals hintm hintm2).symm
    have hpos2 : 0 ≤ ∫ K in m..A, (C K + K - 1) / K ^ 2 := by
      refine intervalIntegral.integral_nonneg hmA ?_
      intro K hK
      have hK0 : (0 : ℝ) < K := lt_of_lt_of_le hmpos hK.1
      have hnum : 0 ≤ C K + K - 1 := by
        rcases le_or_gt K 1 with hK1 | hK1
        · have hb := hC.intrinsic_le K (mem_Ioi.2 hK0)
          rw [max_eq_left (by linarith : (0 : ℝ) ≤ 1 - K)] at hb
          linarith
        · have hb := hC.intrinsic_le K (mem_Ioi.2 hK0)
          rw [max_eq_right (by linarith : (1 - K : ℝ) ≤ 0)] at hb
          linarith
      exact div_nonneg hnum (by positivity)
    have hbnd : ∀ K ∈ Set.uIcc a m,
        ((1 + d₀) / 2) * K⁻¹ ≤ (C K + K - 1) / K ^ 2 := by
      intro K hK
      have hK0 : (0 : ℝ) < K := lt_of_lt_of_le (lt_min ha' hmpos) hK.1
      have hKm : K ≤ m := hK.2.trans (le_of_eq (max_eq_right ham))
      have hb := hδ K ⟨hK0, lt_of_le_of_lt (hKm.trans hmδ2)
        (show (δ : ℝ) / 2 < δ from by linarith)⟩
      rw [show (C K + K - 1) / K ^ 2 = (C K + K - 1) / K * K⁻¹ from by
        field_simp]
      exact mul_le_mul_of_nonneg_right (le_of_lt hb)
        (inv_nonneg.2 (le_of_lt hK0))
    have hmono : (∫ K in a..m, ((1 + d₀) / 2) * K⁻¹)
        ≤ ∫ K in a..m, (C K + K - 1) / K ^ 2 :=
      intervalIntegral.integral_mono_on ham hintw hintm
        (fun (K : ℝ) (hK : K ∈ Set.Icc a m) ↦ hbnd K (mem_uIcc_of_le hK.1 hK.2))
    have hintinv : IntervalIntegrable (fun K : ℝ ↦ (K : ℝ)⁻¹) volume a m :=
      (((continuousOn_id (α := ℝ)).inv₀
        fun (K : ℝ) (hK : K ∈ Set.Ioi (0 : ℝ)) ↦ (mem_Ioi.1 hK).ne').mono
        (show Set.uIcc a m ⊆ Set.Ioi 0 from fun K hK ↦ mem_Ioi.2
          (lt_of_lt_of_le (lt_min ha' hmpos) hK.1))).intervalIntegrable
    have hval : (∫ K in a..m, ((1 + d₀) / 2) * K⁻¹)
        = ((1 + d₀) / 2) * (Real.log m - Real.log a) := by
      rw [intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun K : ℝ ↦ Real.log K) (f' := fun K : ℝ ↦ (K : ℝ)⁻¹)
        (fun (K : ℝ) (hK : K ∈ Set.uIcc a m) ↦
          Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le (lt_min ha' hmpos) hK.1)))
        hintinv]
    rw [← intervalIntegral.integral_of_le haa]
    linarith [hmono, hval, hsplit, hpos2]
  exact tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) hminor
    (tendsto_const_sub_log (by linarith) (c := Real.log m))
end MathFin
