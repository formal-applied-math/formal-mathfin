/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Models.StochVol.SABR.WellPosedness
public import MathFinLib.Probability.Brownian.ExitTime
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoExpMul
public import MathFinLib.Probability.Martingales.LowerBoundedLimit

/-!
# The CEV model absorbed at zero

The constant elasticity of variance model for a stock with the constant rate `r`, the volatility
coefficient `σ` and the exponent `0 ≤ β < 1` is

`dS = r S dt + σ S ^ β dW`, `S₀ = s₀ > 0`,

until `S` first hits zero, and `S = 0` afterwards (`IsAbsorbedCEV`). It is stated under the pricing
measure: the drift is the rate. For `β = 1` the equation is geometric Brownian motion, which is not
treated here.

The price discounted at the rate `r` solves the equation without drift, with the deterministic
volatility `σ e^{−r(1−β)t}`. So the model exists by the construction for absorbed power diffusions
(`PowerDiffusion.exists_absorbed_of_version`),
and the discounted price, stopped at the exit from `(1/(n+1), ∞)` and while the integral of the
square of its coefficient is at most `n + 1`, is a martingale. In the limit it is a
supermartingale. That it is a martingale needs its mean, which comes from the transition law
(`MathFinLib.Models.LocalVol.CEV.TransitionLaw`).

## Main definitions

* `IsAbsorbedCEV`: the CEV process absorbed at zero, on the time interval `[0, T]`.

## Main results

* `exists_isAbsorbedCEV`: existence when `ℱ 0` contains the null sets.
* `exists_space_isAbsorbedCEV`: some filtered probability space carries the process.
* `IsAbsorbedCEV.supermartingale_discounted`: the discounted price is a supermartingale.
* `IsAbsorbedCEV.equation_all`: for `0 < β` the equation holds at all times, not only up to the
  first zero.
* `isAbsorbedSABR_zero_iff_isAbsorbedCEV`: the SABR forward without volatility of volatility is the
  CEV process at the rate zero.

## References

* [A. E. Lindsay and D. R. Brecher, *Simulation of the CEV process and the local martingale
  property*][LindsayBrecher2012]
* [A. Araneda, *The fractional and mixed-fractional CEV model*][Araneda2020], §2

## Tags

constant elasticity of variance, CEV model, absorption, local volatility, MSC 60H10, MSC 91G20,
JEL G13
-/

@[expose] public section

noncomputable section
namespace MathFinLib.CEV

open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.AbsorbedPath (cutLevel cutLevel_pos cutLevel_anti exists_cutLevel_lt)
open MathFinLib.AdaptedDrift (driftPath stronglyAdapted_driftPath_of_continuous)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonIto MathFinLib.FilteredIto.CommonNoise
  MathFinLib.FilteredIto.LocalIto MathFinLib.FilteredIto.CommonStopping
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {W S : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {β r σ s₀ : ℝ}

omit [IsProbabilityMeasure μ] in
/-- The integrand `σ S ^ β` has a finite integral of its square on each path, because it is adapted
and continuous. -/
theorem pathwiseSquareIntegrable_cev (hβ : 0 ≤ β) (σ : ℝ) (hS : StronglyAdapted ℱ S)
    (hSc : ∀ ω, Continuous fun t ↦ S t ω) :
    PathwiseSquareIntegrable ℱ T (fun t ω ↦ σ * S t ω ^ β) :=
  .ofContinuous
    (fun t ↦ ((Real.continuous_rpow_const hβ).comp_stronglyMeasurable (hS t)).const_mul σ)
    fun ω ↦ continuous_const.mul ((hSc ω).rpow_const fun _ ↦ Or.inr hβ)

/-- `S` is the CEV process absorbed at zero, on the time interval `[0, T]`: a continuous adapted
nonnegative process that starts at `s₀`, stays at zero once it is there, and before that solves
`S_t = s₀ + ∫₀ᵗ r S_s ds + ∫₀ᵗ σ S_s ^ β dW_s`. The equation holds almost surely, at all times
`t ≤ T` up to and including the first zero. The other conditions hold for every `ω` and at all
times. -/
structure IsAbsorbedCEV (hW : IsFilteredPreBrownian W ℱ μ) (hβ : 0 ≤ β) (r σ s₀ : ℝ) (T : ℝ≥0)
    (S : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : StronglyAdapted ℱ S
  continuous : ∀ ω, Continuous fun t ↦ S t ω
  nonneg : ∀ t ω, 0 ≤ S t ω
  initial : ∀ ω, S 0 ω = s₀
  absorbed : ∀ ω s t, s ≤ t → S s ω = 0 → S t ω = 0
  equation : ∀ᵐ ω ∂μ, ∀ t ≤ T, (∀ s < t, 0 < S s ω) →
    S t ω = s₀ + driftPath (fun s ω ↦ r * S s ω) t ω
      + localItoMod hW (pathwiseSquareIntegrable_cev (T := T) hβ σ adapted continuous) t ω

/-! ### Existence -/

/-- **Existence of the absorbed CEV process**, on a filtered probability space with a Brownian
motion with continuous paths whose `σ`-algebra at time zero contains the null sets. -/
theorem exists_isAbsorbedCEV (hW : IsFilteredPreBrownian W ℱ μ)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (r σ : ℝ) (hs₀ : 0 < s₀) (T : ℝ≥0) : ∃ S, IsAbsorbedCEV hW hβ r σ s₀ T S := by
  let v : ℝ≥0 → Ω → ℝ := fun t _ ↦ σ * Real.exp (-(r * (1 - β) * t))
  have hv : StronglyAdapted ℱ v := fun _ ↦ stronglyMeasurable_const
  have hvc (ω : Ω) : Continuous fun t ↦ v t ω := by fun_prop
  have hvS := PathwiseSquareIntegrable.ofContinuous (T := T) hv hvc
  obtain ⟨M, hM, hMc, hMI⟩ := exists_continuous_version h0
    (localItoMod_isStronglyPredictable hW hWc hvS).stronglyAdapted
    (localItoMod_continuousOn hW hWc hvS)
  obtain ⟨F, hF, hFc, hF0, hFi, hFa, hH, hFe⟩ :=
    PowerDiffusion.exists_absorbed_of_version hW hWc hv hvc hβ hβ1 hs₀ T hM hMc hMI
  have hS : StronglyAdapted ℱ fun t ω ↦ Real.exp (r * t) * F t ω := fun t ↦ (hF t).const_mul _
  have hSc (ω : Ω) : Continuous fun t : ℝ≥0 ↦ Real.exp (r * t) * F t ω := by
    have := hFc ω
    fun_prop
  have hcoef (s : ℝ≥0) (ω : Ω) : σ * (Real.exp (r * s) * F s ω) ^ β
      = Real.exp (r * s) * (v s ω * F s ω ^ β) := by
    rw [Real.mul_rpow (Real.exp_pos _).le (hF0 s ω), ← Real.exp_mul]
    have : Real.exp (r * s * β) = Real.exp (r * s) * Real.exp (-(r * (1 - β) * s)) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    ring
  refine ⟨fun t ω ↦ Real.exp (r * t) * F t ω, hS, hSc,
    fun t ω ↦ mul_nonneg (Real.exp_pos _).le (hF0 t ω), fun ω ↦ by simp [hFi],
    fun ω s t hst h ↦ ?_, ?_⟩
  · simp only [mul_eq_zero, (Real.exp_pos _).ne', false_or] at h ⊢
    exact hFa ω s t hst h
  have hG := pathwiseSquareIntegrable_cev (T := T) hβ σ hS hSc
  have hG' : PathwiseSquareIntegrable ℱ T fun s ω ↦ Real.exp (r * s) * (v s ω * F s ω ^ β) := by
    simpa only [hcoef] using hG
  filter_upwards [hFe, ae_exp_mul_eq hW hWc (a := fun _ _ ↦ 0) (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ continuous_const) hH r s₀ hG', localItoMod_congr hW hWc hG' hG
      (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ hcoef s ω)] with ω h1 h2 h3 t ht hpos
  have hpos' (s : ℝ≥0) (hs : s < t) : 0 < F s ω :=
    pos_of_mul_pos_right (hpos s hs) (Real.exp_pos _).le
  have hY (s : ℝ≥0) (hs : s ≤ t) :
      s₀ + driftPath (fun _ _ ↦ (0 : ℝ)) s ω + localItoMod hW hH s ω = F s ω := by
    rw [h1 s (hs.trans ht) fun u hu ↦ hpos' u (hu.trans_le hs)]
    simp [driftPath]
  have h4 := h2 t ht
  rw [hY t le_rfl, ← h3 t ht] at h4
  rw [h4]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  simp only
  rw [hY s hs.2]
  ring

/-- **The model is not empty.** For `0 ≤ β < 1`, every `r` and `σ`, every `s₀ > 0` and every
horizon, some filtered probability space with a Brownian motion with continuous paths carries an
absorbed CEV process. -/
theorem exists_space_isAbsorbedCEV (hβ : 0 ≤ β) (hβ1 : β < 1) (r σ : ℝ) (hs₀ : 0 < s₀)
    (T : ℝ≥0) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℝ≥0 mΩ) (W S : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownian W ℱ μ),
      (∀ ω, Continuous fun t ↦ W t ω) ∧ IsAbsorbedCEV hW hβ r σ s₀ T S := by
  obtain ⟨Ω, mΩ, P, hP, 𝓖, W, hW, hc, -⟩ := exists_isBrownianFamily Unit
  have hW' := hW.nullAugmentation.filtered ()
  obtain ⟨S, hS⟩ := exists_isAbsorbedCEV hW' (hc ()) le_sup_right hβ hβ1 r σ hs₀ T
  exact ⟨Ω, mΩ, P, hP, _, W (), S, hW', hc (), hS⟩

namespace IsAbsorbedCEV

variable {hW : IsFilteredPreBrownian W ℱ μ} {hβ : 0 ≤ β}

/-! ### The discounted price -/

/-- The noise coefficient `e^{−rs} σ S ^ β` of the discounted price. -/
theorem pathwiseSquareIntegrable_discounted (h : IsAbsorbedCEV hW hβ r σ s₀ T S) :
    PathwiseSquareIntegrable ℱ T fun s ω ↦ Real.exp (-r * s) * (σ * S s ω ^ β) :=
  .ofContinuous (fun t ↦ (((Real.continuous_rpow_const hβ).comp_stronglyMeasurable
      (h.adapted t)).const_mul σ).const_mul _) fun ω ↦ by
    have := (h.continuous ω).rpow_const fun _ ↦ Or.inr hβ
    fun_prop

/-- **The discounted price has no drift** up to the first zero. -/
theorem discounted_eq (h : IsAbsorbedCEV hW hβ r σ s₀ T S)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, (∀ s < t, 0 < S s ω) →
      Real.exp (-r * t) * S t ω
        = s₀ + localItoMod hW h.pathwiseSquareIntegrable_discounted t ω := by
  filter_upwards [h.equation, ae_exp_mul_eq hW hWc (a := fun s ω ↦ r * S s ω)
    (fun t ↦ (h.adapted t).const_mul r) (fun ω ↦ continuous_const.mul (h.continuous ω))
    (pathwiseSquareIntegrable_cev hβ σ h.adapted h.continuous) (-r) s₀
    h.pathwiseSquareIntegrable_discounted] with ω h1 h2 t ht hpos
  have hY (s : ℝ≥0) (hs : s ≤ t) := h1 s (hs.trans ht) fun u hu ↦ hpos u (hu.trans_le hs)
  have h3 := h2 t ht
  rw [← hY t le_rfl] at h3
  rw [h3, driftPath, setIntegral_eq_zero_of_forall_eq_zero, add_zero]
  intro s hs
  rw [← hY s hs.2]
  ring

/-- **The discounted price is a supermartingale**, frozen at the horizon. Stopped at the exit from
`(1/(n+1), ∞)`, and while the integral of the square of its coefficient is at most `n + 1`, it is a
martingale. The stopped prices converge, because the price is small when it leaves through a low
level. -/
theorem supermartingale_discounted (h : IsAbsorbedCEV hW hβ r σ s₀ T S)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) :
    Supermartingale (fun t ω ↦ Real.exp (-r * (min t T : ℝ≥0)) * S (min t T) ω) ℱ μ := by
  have hG := h.pathwiseSquareIntegrable_discounted
  let e : ℕ → Ω → ℝ≥0 := fun n ↦ exitCap T S (Set.Ioi (cutLevel n))
  let ρ : ℕ → Ω → ℝ≥0 := fun n ω ↦ min (e n ω)
    (energyStop T (fun s ω ↦ Real.exp (-r * s) * (σ * S s ω ^ β)) n ω)
  have hρ (n : ℕ) : IsStop ℱ (ρ n) := (isStop_exitCap isOpen_Ioi h.adapted
    h.continuous).min_of_isStop (isStop_energyStop hG n)
  let N : ℕ → ℝ≥0 → Ω → ℝ := fun n ↦
    stoppedProcess (localItoMod hW hG) fun ω ↦ (ρ n ω : WithTop ℝ≥0)
  have hN (n : ℕ) : Martingale (N n) ℱ μ :=
    martingale_stoppedLocalItoMod_of_le_energyStop hW hWc hG n (hρ n) fun _ ↦ min_le_right _ _
  have hNe (n : ℕ) (t : ℝ≥0) (ω : Ω) : N n t ω = localItoMod hW hG (min t (ρ n ω)) ω := by
    simp only [N, stoppedProcess, ← WithTop.coe_min, MathFinLib.coe_untopA]
  -- the stopped process is the discounted price at the stopped time
  have hD : ∀ᵐ ω ∂μ, ∀ n t, s₀ + N n t ω
      = Real.exp (-r * (min t (ρ n ω) : ℝ≥0)) * S (min t (ρ n ω)) ω := by
    filter_upwards [h.discounted_eq hWc] with ω hω n t
    rw [hNe]
    exact (hω _ ((min_le_right _ _).trans ((min_le_left _ _).trans (exitCap_le _ _ _)))
      fun s hs ↦ (cutLevel_pos n).trans (mem_of_lt_exitCap
        (hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))))).symm
  refine supermartingale_of_lower_bounded_limits (Y := fun n t ω ↦ s₀ + N n t ω) (c := s₀)
    (fun t ↦ ((h.adapted (min t T)).mono (ℱ.mono (min_le_left _ _))).const_mul _)
    (fun n ↦ ((martingale_const ℱ μ s₀).add (hN n)).supermartingale) (fun n ↦ ?_)
    (fun t ↦ ⟨fun _ ↦ 0, integrable_zero _ _ _, fun n ↦ ?_⟩) fun t ↦ ?_
  · rw [integral_add (integrable_const _) ((hN n).integrable _), integral_eq_zero_of_ae
      (f := N n ⊥)]
    · simp
    · filter_upwards [localItoMod_zero_ae hW hWc hG] with ω hω
      rw [hNe, bot_eq_zero, min_eq_left zero_le, hω, Pi.zero_apply]
  · filter_upwards [hD] with ω hω
    rw [hω]
    exact mul_nonneg (Real.exp_pos _).le (h.nonneg _ _)
  filter_upwards [hD] with ω hω
  simp only [hω]
  have hen {u : ℝ≥0} (hu : u ≤ T) : ∀ᶠ n : ℕ in atTop, u ≤ energyStop T
      (fun s ω ↦ Real.exp (-r * s) * (σ * S s ω ^ β)) n ω := by
    obtain ⟨m, hm⟩ := exists_nat_gt (energy T
      (fun s ω ↦ Real.exp (-r * s) * (σ * S s ω ^ β)) u ω)
    filter_upwards [eventually_ge_atTop m] with n hn
    have : (m : ℝ) ≤ n := Nat.cast_le.2 hn
    exact le_energyStop_of_lt hG n hu (by linarith)
  by_cases hp : ∀ s ≤ min t T, 0 < S s ω
  · -- alive at `t`: the stop is eventually later
    obtain ⟨u, hu, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := min t T)).exists_isMinOn
      ⟨0, le_rfl, zero_le⟩ (h.continuous ω).continuousOn
    obtain ⟨m, hm⟩ := exists_cutLevel_lt (hp u hu.2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hen (min_le_right t T), eventually_ge_atTop m] with n h1 h2
    have h3 : min t T ≤ e n ω := le_exitCap isOpen_Ioi (h.continuous ω) (min_le_right _ _)
      fun s hs ↦ ((cutLevel_anti h2).trans_lt hm).trans_le (hmin ⟨zero_le, hs⟩)
    have h4 : min t (ρ n ω) = min t T := le_antisymm
      (min_le_min_left _ ((min_le_left _ _).trans (exitCap_le _ _ _)))
      (le_min (min_le_left _ _) (le_min h3 h1))
    rw [h4]
  · -- absorbed by `t`: the price at the exit is at most the level
    push Not at hp
    obtain ⟨u, hu, hSu⟩ := hp
    have hz {v : ℝ≥0} (hv : u ≤ v) : S v ω = 0 :=
      h.absorbed ω u v hv (le_antisymm hSu (h.nonneg u ω))
    rw [hz hu, mul_zero]
    have hlim : Tendsto (fun n ↦ Real.exp (|r| * T) * cutLevel n) atTop (𝓝 0) := by
      simpa [cutLevel] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.exp (|r| * T))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun n ↦ mul_nonneg (Real.exp_pos _).le (h.nonneg _ _)) ?_
    filter_upwards [hen (le_refl T)] with n hn
    have hρn : ρ n ω = e n ω := min_eq_left ((exitCap_le _ _ _).trans hn)
    have hout : S (e n ω) ω ≤ cutLevel n := not_lt.1 (notMem_exitCap isOpen_Ioi (h.continuous ω)
      (by rw [hz (hu.trans (min_le_right _ _))]; exact (cutLevel_pos n).le.not_gt))
    have hle : S (min t (ρ n ω)) ω ≤ cutLevel n := by
      rw [hρn]
      rcases le_total (e n ω) t with h1 | h1
      · rwa [min_eq_right h1]
      · rw [min_eq_left h1, hz (hu.trans (min_le_left _ _))]
        exact (cutLevel_pos n).le
    refine mul_le_mul (Real.exp_le_exp.2 ?_) hle (h.nonneg _ _) (Real.exp_pos _).le
    have hT : ((min t (ρ n ω) : ℝ≥0) : ℝ) ≤ T :=
      NNReal.coe_le_coe.2 ((min_le_right _ _).trans (hρn.trans_le (exitCap_le _ _ _)))
    exact mul_le_mul (neg_le_abs r) hT (NNReal.coe_nonneg _) (abs_nonneg r)

/-! ### The equation after the first zero -/

/-- **The equation at all times.** For `0 < β` the absorbed process solves
`S_t = s₀ + ∫₀ᵗ r S_s ds + ∫₀ᵗ σ S_s ^ β dW_s` for all `t ≤ T`: after the first zero the drift and
the noise coefficient vanish. -/
theorem equation_all (h : IsAbsorbedCEV hW hβ r σ s₀ T S) (hβ0 : 0 < β)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, S t ω = s₀ + driftPath (fun s ω ↦ r * S s ω) t ω
      + localItoMod hW
        (pathwiseSquareIntegrable_cev (T := T) hβ σ h.adapted h.continuous) t ω := by
  set τ : Ω → ℝ≥0 := exitCap T S (Set.Ioi 0) with hτdef
  have hτ : IsStop ℱ τ := isStop_exitCap isOpen_Ioi h.adapted h.continuous
  have hz (ω : Ω) (s : ℝ≥0) (hsT : s ≤ T) (hs : τ ω < s) : S s ω = 0 := by
    by_contra hne
    exact hs.not_ge (le_exitCap isOpen_Ioi (h.continuous ω) hsT fun u hu ↦
      (h.nonneg u ω).lt_of_ne fun h0 ↦ hne (h.absorbed ω u s hu h0.symm))
  have hG := pathwiseSquareIntegrable_cev (T := T) hβ σ h.adapted h.continuous
  have h1 := localItoMod_stop hW hWc hG hG hτ (ae_of_all _ fun ω ↦
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      rw [stopFactor_apply]
      split_ifs with hle
      · rw [one_mul]
      · simp [hz ω s hs.2 (not_le.1 hle), Real.zero_rpow hβ0.ne'])
  filter_upwards [h.equation, h1] with ω he hs t ht
  have h2 := he (min t (τ ω)) ((min_le_left _ _).trans ht) fun s hs' ↦
    mem_of_lt_exitCap (hs'.trans_le (min_le_right _ _))
  rcases le_or_gt t (τ ω) with hle | hlt
  · rwa [min_eq_left hle] at h2
  have hτ0 : S (τ ω) ω = 0 := le_antisymm (not_lt.1 (notMem_exitCap isOpen_Ioi (h.continuous ω)
    (by rw [hz ω T le_rfl (hlt.trans_le ht)]; exact lt_irrefl (0 : ℝ)))) (h.nonneg _ _)
  have hd : driftPath (fun s ω ↦ r * S s ω) t ω = driftPath (fun s ω ↦ r * S s ω) (τ ω) ω := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Set.Ioc_subset_Ioc_right hlt.le) fun s hs ↦ ?_
    have hτs : τ ω < s := lt_of_not_ge fun h' ↦ hs.2 ⟨hs.1.1, h'⟩
    simp [hz ω s (hs.1.2.trans ht) hτs]
  rw [min_eq_right hlt.le, hτ0] at h2
  rw [hz ω t ht hlt, hd, hs t ht, min_eq_right hlt.le]
  exact h2

end IsAbsorbedCEV

/-! ### SABR without volatility of volatility -/

/-- **The SABR forward at `ν = 0` is the CEV process at the rate zero**, with the volatility `α`. -/
theorem isAbsorbedSABR_zero_iff_isAbsorbedCEV {Z Z' : ℝ≥0 → Ω → ℝ} {ρ α : ℝ}
    {h : IsBrownianFamily ![Z, Z'] ℱ μ} {hZc : ∀ ω, Continuous fun t ↦ Z t ω} {hβ : 0 ≤ β}
    {hρ : |ρ| ≤ 1} :
    SABR.IsAbsorbedSABR h hZc hβ hρ 0 α s₀ T S
      ↔ IsAbsorbedCEV (h.correlated_brownian hρ) hβ 0 α s₀ T S := by
  have e : (fun t ω ↦ SABR.sabrVol α 0 Z t ω * S t ω ^ β) = fun t ω ↦ α * S t ω ^ β := by
    funext t ω
    simp [SABR.sabrVol_eq]
  have hI {G G' : ℝ≥0 → Ω → ℝ} (hG : PathwiseSquareIntegrable ℱ T G)
      (hG' : PathwiseSquareIntegrable ℱ T G') (hGG : G = G') (t : ℝ≥0) (ω : Ω) :
      localItoMod (h.correlated_brownian hρ) hG t ω
        = localItoMod (h.correlated_brownian hρ) hG' t ω := by
    subst hGG
    rfl
  have hd (t : ℝ≥0) (ω : Ω) : driftPath (fun s ω ↦ 0 * S s ω) t ω = 0 := by simp [driftPath]
  constructor
  · intro hF
    refine ⟨hF.adapted, hF.continuous, hF.nonneg, hF.initial, hF.absorbed, ?_⟩
    filter_upwards [hF.equation] with ω hω t ht hpos
    rw [hω t ht hpos, hd, add_zero,
      hI _ (pathwiseSquareIntegrable_cev (T := T) hβ α hF.adapted hF.continuous) e]
  · intro hS
    refine ⟨hS.adapted, hS.continuous, hS.nonneg, hS.initial, hS.absorbed, ?_⟩
    filter_upwards [hS.equation] with ω hω t ht hpos
    rw [hω t ht hpos, hd, add_zero,
      hI _ (SABR.pathwiseSquareIntegrable_sabr (T := T) (α := α) (ν := 0) hβ h.left_adapted hZc
        hS.adapted hS.continuous) e.symm]

end MathFinLib.CEV
