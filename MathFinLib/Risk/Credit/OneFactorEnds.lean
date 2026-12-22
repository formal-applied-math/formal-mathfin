/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Probability.Gaussian.NormalTail
public import MathFinLib.Risk.Credit.BernoulliMixture
public import MathFinLib.Risk.Credit.VasicekIRB

/-!
# The ends of the one-factor family

The one-factor Gaussian threshold model of `Risk/Credit/BernoulliMixture.lean` has two
parameters, the default probability `π` and the asset correlation `ρ`, and the conditional
default probability `oneFactorPD π ρ f = Φ((Φ⁻¹(π) − √ρ f)/√(1 − ρ))`. The asymptotic
single-risk-factor quantile `asrfQuantile π ρ α` is the same function at the factor value
`−Φ⁻¹(α)` (`asrfQuantile_eq_oneFactorPD`), so every limit is proved once, for `oneFactorPD`, and
the quantile's limit is its one-line corollary. All limits are pointwise limits of these
functions; no statement here is about the law of the portfolio loss.

* **The independence end `ρ → 0⁺`** (`oneFactorPD_tendsto_rho_zero`,
  `asrfQuantile_tendsto_rho_zero`): the conditional default probability tends to the constant
  `π` and the quantile to `π`. With vanishing asset correlation the limiting loss fraction is the
  constant `π`, which the paper reads as the loss distribution collapsing to a one-point
  distribution at `L = p` (Vasicek 2002, after eq. (5)); only the pointwise limit of the function
  is proved. The limit is one-sided because `√ρ` is junk at `ρ < 0`.
* **The perfect-correlation end `ρ → 1⁻`** (`oneFactorPD_tendsto_rho_one_lt`,
  `oneFactorPD_tendsto_rho_one_gt`, `oneFactorPD_tendsto_rho_one_eq`,
  `asrfQuantile_tendsto_rho_one_lt`, `asrfQuantile_tendsto_rho_one_gt`,
  `asrfQuantile_tendsto_rho_one_eq`): pointwise, `oneFactorPD π ρ f` tends to `1` on
  `f < Φ⁻¹(π)`, to `0` on `Φ⁻¹(π) < f`, and to `1/2` at the threshold `f = Φ⁻¹(π)`; the quantile
  tends to `1` when `1 − α < π`, to `0` when `π + α < 1`, and to `1/2` at `π + α = 1`. The
  limit of the conditional default probability is the indicator of the default scenario
  `{F < Φ⁻¹(π)}`, whose probability is `π`: the paper's zero-one loss distribution with
  probabilities `π` and `1 − π` (Vasicek 2002, after eq. (5)); the law is not proved here.
* **The default-probability ends** (`oneFactorPD_tendsto_pi_zero`,
  `oneFactorPD_tendsto_pi_one`, `asrfQuantile_tendsto_pi_zero`, `asrfQuantile_tendsto_pi_one`):
  as `π → 0` or `π → 1`, both functions tend to `0` or `1`, the paper's loss distribution
  concentrated at `L = 0` and `L = 1` (Vasicek 2002, after eq. (5)), again pointwise.

The Vasicek probability shift of the KMV-Merton default probability (`kmvPD_eq_shift`) lives with
`kmvPD` in `Models/Credit/KMVMerton.lean`.

## Main results

* `oneFactorPD_tendsto_rho_zero`, `asrfQuantile_tendsto_rho_zero`: the `ρ → 0⁺` end.
* `oneFactorPD_tendsto_rho_one_lt`, `oneFactorPD_tendsto_rho_one_gt`,
  `oneFactorPD_tendsto_rho_one_eq`, `asrfQuantile_tendsto_rho_one_lt`,
  `asrfQuantile_tendsto_rho_one_gt`, `asrfQuantile_tendsto_rho_one_eq`: the `ρ → 1⁻` end.
* `oneFactorPD_tendsto_pi_zero`, `oneFactorPD_tendsto_pi_one`,
  `asrfQuantile_tendsto_pi_zero`, `asrfQuantile_tendsto_pi_one`: the `π` ends.

## References

* [O. Vasicek, *Loan portfolio value*][Vasicek2002], equations (3) and (5)
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 24, equation (24.10)

The Hull text locates the worst-case default rate as equation (24.10); the printed forms of the
limits are quoted from Vasicek (2002).

## Tags

one-factor model, Vasicek model, asset correlation, worst-case default rate, regulatory capital,
MSC 91G40, MSC 60F15, JEL G28, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal

/-! ### The vanishing relative displacement of `√ρ` at `ρ → 1` -/

/-- The conditional default probability at the threshold factor value `f = Φ⁻¹(π)` has an
argument of `Φ⁻¹(π)` times the relative displacement `(1 − √ρ)/√(1 − ρ)` of `√ρ` from `1`,
which vanishes at `ρ → 1⁻`: on `0 ≤ ρ < 1` that displacement equals
`√(1 − ρ)/(1 + √ρ)`. -/
private lemma tendsto_oneFactorArg_threshold_eq {π : ℝ} :
    Tendsto (fun ρ : ℝ ↦ (PhiInv π - √ρ * PhiInv π) / √(1 - ρ))
      (𝓝[<] 1) (𝓝 0) := by
  have hsq : Continuous fun ρ : ℝ ↦ √ρ := Real.continuous_sqrt
  have hsq1 : Continuous fun ρ : ℝ ↦ √(1 - ρ) :=
    hsq.comp (continuous_const.sub continuous_id)
  have hρ0mem : {ρ : ℝ | 0 ≤ ρ} ∈ 𝓝[Iio 1] 1 :=
    mem_nhdsWithin.2 ⟨Ioi (0 : ℝ), isOpen_Ioi, mem_Ioi.2 (by norm_num),
      fun p hp ↦ le_of_lt hp.1⟩
  have hsame : (fun ρ : ℝ ↦ (PhiInv π - √ρ * PhiInv π) / √(1 - ρ))
      =ᶠ[𝓝[Iio 1] 1] fun ρ : ℝ ↦ PhiInv π * (√(1 - ρ) / (1 + √ρ)) := by
    filter_upwards [hρ0mem, self_mem_nhdsWithin] with ρ hρ0 hρ1
    have hρlt : ρ < 1 := hρ1
    have hs : 0 < √(1 - ρ) := Real.sqrt_pos.2 (by linarith)
    have hs2 : √ρ * √ρ = ρ := Real.mul_self_sqrt hρ0
    have hfact : PhiInv π - √ρ * PhiInv π = PhiInv π * (1 - √ρ) := by ring
    have hexp : (1 - √ρ) * (1 + √ρ) = 1 - √ρ * √ρ := by
      ring
    rw [mul_div_assoc' (PhiInv π), div_eq_div_iff hs.ne'
      (by have hs0 : (0 : ℝ) ≤ √ρ := Real.sqrt_nonneg ρ
          linarith : (1 : ℝ) + √ρ ≠ 0)]
    rw [hfact, mul_assoc, hexp, hs2, mul_assoc, Real.mul_self_sqrt
      (show (0 : ℝ) ≤ 1 - ρ by linarith)]
  have h3 : Tendsto (fun ρ : ℝ ↦ √(1 - ρ) / (1 + √ρ)) (𝓝[<] 1) (𝓝 0) := by
    have hnum : ContinuousAt (fun ρ : ℝ ↦ √(1 - ρ)) 1 :=
      hsq1.continuousAt
    have hden : ContinuousAt (fun ρ : ℝ ↦ (1 : ℝ) + √ρ) 1 :=
      (continuous_const.add hsq).continuousAt
    have hc : ContinuousAt (fun ρ : ℝ ↦ √(1 - ρ) / (1 + √ρ)) 1 :=
      hnum.div hden (by norm_num)
    simpa [sub_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h4 := h3.const_mul (PhiInv π)
  simpa using h4.congr' hsame.symm

/-! ### The normal tail route at `ρ → 1` -/

/-- If `g` is continuous at `1` with `g 1 > 0`, then `Φ(g(ρ)/√(1 − ρ))` tends to `1` within
`ρ → 1⁻`: for every level `M`, `g ρ` eventually clears `M·√(1 − ρ)` with room to spare, so the
argument of `Φ` leaves every compact set upward. -/
private lemma tendsto_Phi_div_sqrt_one_sub_atTop {g : ℝ → ℝ} (hg : ContinuousAt g 1)
    (hg1 : 0 < g 1) :
    Tendsto (fun ρ : ℝ ↦ Phi (g ρ / √(1 - ρ))) (𝓝[<] 1) (𝓝 1) := by
  refine tendsto_Phi_atTop.comp (tendsto_atTop.2 fun M ↦ ?_)
  have hcont : ContinuousAt (fun ρ : ℝ ↦ g ρ - M * √(1 - ρ)) 1 := by
    exact hg.sub ((continuous_const.mul (Real.continuous_sqrt.comp
              (continuous_const.sub continuous_id))).continuousAt)
  have hpos : 0 < (fun ρ : ℝ ↦ g ρ - M * √(1 - ρ)) 1 := by
    simpa using hg1
  have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 ((fun ρ : ℝ ↦ g ρ - M * √(1 - ρ)) 1) :=
    mem_nhds_iff.2 ⟨Set.Ioi (0 : ℝ), fun x hx ↦ hx, isOpen_Ioi, mem_Ioi.2 hpos⟩
  have hev := hcont.eventually hmem
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ρ hgt hρ1
  have hρlt : ρ < 1 := hρ1
  have hd : 0 < √(1 - ρ) := Real.sqrt_pos.2 (by linarith)
  rw [le_div_iff₀ hd]
  linarith

/-- The mirrored route: if `g` is continuous at `1` with `g 1 < 0`, then `Φ(g(ρ)/√(1 − ρ))`
tends to `0` within `ρ → 1⁻`. -/
private lemma tendsto_Phi_div_sqrt_one_sub_atBot {g : ℝ → ℝ} (hg : ContinuousAt g 1)
    (hg1 : g 1 < 0) :
    Tendsto (fun ρ : ℝ ↦ Phi (g ρ / √(1 - ρ))) (𝓝[<] 1) (𝓝 0) := by
  refine tendsto_Phi_atBot.comp (tendsto_atBot.2 fun M ↦ ?_)
  have hcont : ContinuousAt (fun ρ : ℝ ↦ g ρ - M * √(1 - ρ)) 1 := by
    exact hg.sub ((continuous_const.mul (Real.continuous_sqrt.comp
              (continuous_const.sub continuous_id))).continuousAt)
  have hneg : (fun ρ : ℝ ↦ g ρ - M * √(1 - ρ)) 1 < 0 := by
    simpa using hg1
  have hmem : Set.Iio (0 : ℝ) ∈ 𝓝 ((fun ρ : ℝ ↦ g ρ - M * √(1 - ρ)) 1) :=
    mem_nhds_iff.2 ⟨Set.Iio (0 : ℝ), fun x hx ↦ hx, isOpen_Iio, mem_Iio.2 hneg⟩
  have hev := hcont.eventually hmem
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ρ hgt hρ1
  have hρlt : ρ < 1 := hρ1
  have hd : 0 < √(1 - ρ) := Real.sqrt_pos.2 (by linarith)
  rw [div_le_iff₀ hd]
  linarith

/-! ### The independence end: `ρ → 0` -/

/-- **The independence end for the conditional default probability**: as the asset correlation
`ρ` approaches `0` from above, the conditional default probability `oneFactorPD π ρ f` tends to
the constant `π` at every factor value `f`. With vanishing asset correlation the limiting loss
fraction is the constant `π` (Vasicek 2002: the loss distribution collapses to a one-point
distribution at `L = p`); this is the pointwise limit of the function. The limit is taken within
`ρ ≥ 0`, where `√ρ` is the square root rather than the junk value. -/
theorem oneFactorPD_tendsto_rho_zero {π : ℝ} (hπ : π ∈ Ioo 0 1) (f : ℝ) :
    Tendsto (fun ρ : ℝ ↦ oneFactorPD π ρ f) (𝓝[≥] 0) (𝓝 π) := by
  have hfun : (fun ρ : ℝ ↦ oneFactorPD π ρ f)
      = fun ρ : ℝ ↦ Phi ((PhiInv π - √ρ * f) / √(1 - ρ)) := rfl
  have hnum : ContinuousAt (fun ρ : ℝ ↦ PhiInv π - √ρ * f) 0 := by fun_prop
  have hden : ContinuousAt (fun ρ : ℝ ↦ √(1 - ρ)) 0 :=
    (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousAt
  have hcomp : ContinuousAt (fun ρ : ℝ ↦ Phi ((PhiInv π - √ρ * f) / √(1 - ρ))) 0 :=
    continuous_Phi.continuousAt.comp (hnum.div hden (by simp))
  have hval : Phi ((PhiInv π - √(0 : ℝ) * f) / √(1 - 0)) = π := by
    rw [Real.sqrt_zero, zero_mul, sub_zero, sub_zero, Real.sqrt_one, div_one, Phi_PhiInv hπ]
  rw [hfun]
  have ht := hcomp.tendsto
  rw [hval] at ht
  exact ht.mono_left nhdsWithin_le_nhds

/-! ### The perfect-correlation end: `ρ → 1` -/

/-- **The perfect-correlation end, default scenario**: as the asset correlation `ρ` approaches
`1` from below, the conditional default probability `oneFactorPD π ρ f` tends to `1` at every
factor value below the default threshold `Φ⁻¹(π)`. At `ρ = 1` default is certain in the
scenario `F < Φ⁻¹(π)`: the loss distribution converges to a zero-one distribution with the
mass `π` at `1` (Vasicek 2002). -/
theorem oneFactorPD_tendsto_rho_one_lt {π : ℝ} {f : ℝ} (hf : f < PhiInv π) :
    Tendsto (fun ρ : ℝ ↦ oneFactorPD π ρ f) (𝓝[<] 1) (𝓝 1) := by
  have hfun : (fun ρ : ℝ ↦ oneFactorPD π ρ f)
      = fun ρ : ℝ ↦ Phi ((PhiInv π - √ρ * f) / √(1 - ρ)) := rfl
  rw [hfun]
  refine tendsto_Phi_div_sqrt_one_sub_atTop
    (g := fun ρ : ℝ ↦ PhiInv π - √ρ * f) (by fun_prop)
    (by simp only [Real.sqrt_one]; linarith)

/-- **The perfect-correlation end, survival scenario**: as the asset correlation `ρ` approaches
`1` from below, the conditional default probability `oneFactorPD π ρ f` tends to `0` at every
factor value above the default threshold `Φ⁻¹(π)` — the mirror of
`oneFactorPD_tendsto_rho_one_lt`, the mass `1 − π` at `0`. -/
theorem oneFactorPD_tendsto_rho_one_gt {π : ℝ} {f : ℝ} (hf : PhiInv π < f) :
    Tendsto (fun ρ : ℝ ↦ oneFactorPD π ρ f) (𝓝[<] 1) (𝓝 0) := by
  have hfun : (fun ρ : ℝ ↦ oneFactorPD π ρ f)
      = fun ρ : ℝ ↦ Phi ((PhiInv π - √ρ * f) / √(1 - ρ)) := rfl
  rw [hfun]
  refine tendsto_Phi_div_sqrt_one_sub_atBot
    (g := fun ρ : ℝ ↦ PhiInv π - √ρ * f) (by fun_prop)
    (by simp only [Real.sqrt_one]; linarith)

/-- **The perfect-correlation end, at the threshold**: at the factor value `f = Φ⁻¹(π)` the
conditional default probability tends to `1/2` as `ρ → 1⁻` — the factor sits exactly on the
default boundary of the degenerate limit. -/
theorem oneFactorPD_tendsto_rho_one_eq {π : ℝ} {f : ℝ} (hf : f = PhiInv π) :
    Tendsto (fun ρ : ℝ ↦ oneFactorPD π ρ f) (𝓝[<] 1) (𝓝 (1 / 2)) := by
  have hfun : (fun ρ : ℝ ↦ oneFactorPD π ρ f)
      = fun ρ : ℝ ↦ Phi ((PhiInv π - √ρ * f) / √(1 - ρ)) := rfl
  rw [hfun, hf]
  have hc : Tendsto (fun ρ : ℝ ↦ Phi ((PhiInv π - √ρ * PhiInv π)
      / √(1 - ρ))) (𝓝[<] 1) (𝓝 (Phi (0 : ℝ))) :=
    continuous_Phi.continuousAt.tendsto.comp tendsto_oneFactorArg_threshold_eq
  rw [Phi_zero] at hc
  exact hc

/-- **The independence end for the worst-case default rate**: as the asset correlation `ρ`
approaches `0` from above, the asymptotic single-risk-factor quantile `asrfQuantile π ρ α`
tends to `π` at every confidence `α` — the worst-case default rate of a portfolio without
systematic risk is the average default probability itself. -/
theorem asrfQuantile_tendsto_rho_zero {π : ℝ} (hπ : π ∈ Ioo 0 1) (α : ℝ) :
    Tendsto (fun ρ : ℝ ↦ asrfQuantile π ρ α) (𝓝[≥] 0) (𝓝 π) := by
  simpa only [asrfQuantile_eq_oneFactorPD] using oneFactorPD_tendsto_rho_zero hπ (-PhiInv α)

/-- **The perfect-correlation end for the worst-case default rate, upper side**: as the asset
correlation `ρ` approaches `1` from below, the asymptotic single-risk-factor quantile tends to
`1` when the confidence `α` exceeds the survival rate `1 − π` — the worst case is total loss
(Vasicek 2002: the zero-one loss distribution with mass `π` at `1`). -/
theorem asrfQuantile_tendsto_rho_one_lt {π α : ℝ} (hπ : π ∈ Ioo 0 1) (hα : α ∈ Ioo 0 1)
    (h : 1 - α < π) :
    Tendsto (fun ρ : ℝ ↦ asrfQuantile π ρ α) (𝓝[<] 1) (𝓝 1) := by
  have hf : -PhiInv α < PhiInv π := by
    have hmono := strictMonoOn_PhiInv (⟨by linarith [hα.2], by linarith [hα.1]⟩ : 1 - α ∈ Ioo 0 1)
      hπ h
    rwa [PhiInv_one_sub hα] at hmono
  simpa only [asrfQuantile_eq_oneFactorPD] using oneFactorPD_tendsto_rho_one_lt hf

/-- **The perfect-correlation end for the worst-case default rate, lower side**: as the asset
correlation `ρ` approaches `1` from below, the asymptotic single-risk-factor quantile tends to
`0` when the confidence `α` and the default probability `π` sum to less than `1` — the worst
case is no loss at all (the mass `1 − π` at `0`). -/
theorem asrfQuantile_tendsto_rho_one_gt {π α : ℝ} (hπ : π ∈ Ioo 0 1) (hα : α ∈ Ioo 0 1)
    (h : π + α < 1) :
    Tendsto (fun ρ : ℝ ↦ asrfQuantile π ρ α) (𝓝[<] 1) (𝓝 0) := by
  have hf : PhiInv π < -PhiInv α := by
    have hmono := strictMonoOn_PhiInv hπ
      (⟨by linarith [hα.2], by linarith [hα.1]⟩ : 1 - α ∈ Ioo 0 1) (by linarith [hα.1])
    rwa [PhiInv_one_sub hα] at hmono
  simpa only [asrfQuantile_eq_oneFactorPD] using oneFactorPD_tendsto_rho_one_gt hf

/-- **The perfect-correlation end for the worst-case default rate, at the boundary**: when
`π + α = 1` the quantile sits exactly on the atom of the degenerate limit and tends to `1/2`
as `ρ → 1⁻`. -/
theorem asrfQuantile_tendsto_rho_one_eq {π α : ℝ} (hα : α ∈ Ioo 0 1) (h : π + α = 1) :
    Tendsto (fun ρ : ℝ ↦ asrfQuantile π ρ α) (𝓝[<] 1) (𝓝 (1 / 2)) := by
  have hf : -PhiInv α = PhiInv π := by
    rw [← PhiInv_one_sub hα, show 1 - α = π by linarith]
  simpa only [asrfQuantile_eq_oneFactorPD] using oneFactorPD_tendsto_rho_one_eq hf

/-! ### The default-probability ends: `π → 0` and `π → 1` -/

/-- **The vanishing end for the conditional default probability**: as the portfolio default
probability `π` approaches `0`, the conditional default probability `oneFactorPD π ρ f` tends
to `0` at every factor value `f` and every correlation `ρ < 1` — no loans default anywhere in
the economy (Vasicek 2002: the loss distribution concentrates at `L = 0`). -/
theorem oneFactorPD_tendsto_pi_zero {ρ : ℝ} (hρ1 : ρ < 1) (f : ℝ) :
    Tendsto (fun π : ℝ ↦ oneFactorPD π ρ f) (𝓝[>] 0) (𝓝 0) := by
  have hfun : (fun π : ℝ ↦ oneFactorPD π ρ f)
      = fun π : ℝ ↦ Phi ((PhiInv π - √ρ * f) / √(1 - ρ)) := rfl
  rw [hfun]
  have hd : 0 < √(1 - ρ) := Real.sqrt_pos.2 (sub_pos.2 hρ1)
  refine tendsto_Phi_atBot.comp (tendsto_atBot.2 fun M ↦ ?_)
  have hK := tendsto_atBot.1 tendsto_PhiInv_nhdsGT_zero (M * √(1 - ρ) + √ρ * f)
  filter_upwards [hK] with π hp
  rw [div_le_iff₀ hd]
  linarith

/-- **The saturated end for the conditional default probability**: as the portfolio default
probability `π` approaches `1`, the conditional default probability `oneFactorPD π ρ f` tends
to `1` at every factor value `f` and every correlation `ρ < 1` — every loan defaults
(Vasicek 2002: the loss distribution concentrates at `L = 1`). -/
theorem oneFactorPD_tendsto_pi_one {ρ : ℝ} (hρ1 : ρ < 1) (f : ℝ) :
    Tendsto (fun π : ℝ ↦ oneFactorPD π ρ f) (𝓝[<] 1) (𝓝 1) := by
  have hfun : (fun π : ℝ ↦ oneFactorPD π ρ f)
      = fun π : ℝ ↦ Phi ((PhiInv π - √ρ * f) / √(1 - ρ)) := rfl
  rw [hfun]
  have hd : 0 < √(1 - ρ) := Real.sqrt_pos.2 (sub_pos.2 hρ1)
  refine tendsto_Phi_atTop.comp (tendsto_atTop.2 fun M ↦ ?_)
  have hK := tendsto_atTop.1 tendsto_PhiInv_nhdsLT_one (M * √(1 - ρ) + √ρ * f)
  filter_upwards [hK] with π hp
  rw [le_div_iff₀ hd]
  linarith

/-- **The vanishing end for the worst-case default rate**: as the portfolio default
probability `π` approaches `0`, the asymptotic single-risk-factor quantile tends to `0` at
every confidence `α` and correlation `ρ < 1`. -/
theorem asrfQuantile_tendsto_pi_zero {ρ : ℝ} (hρ1 : ρ < 1) (α : ℝ) :
    Tendsto (fun π : ℝ ↦ asrfQuantile π ρ α) (𝓝[>] 0) (𝓝 0) := by
  simpa only [asrfQuantile_eq_oneFactorPD] using oneFactorPD_tendsto_pi_zero hρ1 (-PhiInv α)

/-- **The saturated end for the worst-case default rate**: as the portfolio default
probability `π` approaches `1`, the asymptotic single-risk-factor quantile tends to `1` at
every confidence `α` and correlation `ρ < 1`. -/
theorem asrfQuantile_tendsto_pi_one {ρ : ℝ} (hρ1 : ρ < 1) (α : ℝ) :
    Tendsto (fun π : ℝ ↦ asrfQuantile π ρ α) (𝓝[<] 1) (𝓝 1) := by
  simpa only [asrfQuantile_eq_oneFactorPD] using oneFactorPD_tendsto_pi_one hρ1 (-PhiInv α)

end MathFinLib
