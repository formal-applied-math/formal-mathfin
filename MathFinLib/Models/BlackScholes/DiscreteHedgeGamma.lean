/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.DiscreteHedgeIsometry
public import MathFinLib.Probability.Brownian.Ito.ItoFormulaAdaptedTD

/-!
# The gamma term of the discrete Black–Scholes hedge error

The leading Taylor term of the discounted seller's error over a cell is the
left-endpoint discounted cash gamma times half the centered squared Brownian
increment. The remainder is exact and uses the exercise value at the final
date. The remainder is bounded only for one path and one cell ending strictly
before expiry: by the oscillation of the second Brownian derivative over the
cell, hence by any `ε > 0` times the squared cell scale once the cell is short
enough. No moment bound or rate for the remainder, and no bound for the final
cell, is proved here; the expected-shortfall estimate of
`MathFinLib.Risk.DiscreteDeltaHedge` does not use this decomposition.

## Main definitions

* `callCellGammaTerm` is the cash gamma contribution to cell loss.
* `callCellRemainder` is the remainder after subtracting the gamma contribution.
* `frozenCallBrownianSecond` gives the second derivative for the local estimate.

## Main results

* `callGridLoss_ae_eq_sum_gamma_add_remainder` gives the exact grid decomposition.
* `abs_callCellRemainder_le_of_oscillation` bounds the remainder of a cell ending before
  expiry by the oscillation of the second Brownian derivative.
* `eventually_abs_callCellRemainder_le` makes that remainder `o(Δt + ΔB²)` as a cell
  starting before expiry shrinks, on every path continuous at the left endpoint.

## References

* [T. Hayashi and P. A. Mykland, *Evaluating hedging errors*][HayashiMykland2005]
* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]

## Tags

delta hedging, gamma, Taylor remainder, time discretisation, Black–Scholes model,
MSC 91G20, MSC 60H05, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {S₀ K r σ : ℝ} {s u T : ℝ≥0}

/-- The gamma term for a single discounted cell loss, evaluated at its left endpoint.
The cell ending at expiry still uses a pre-expiry gamma. -/
noncomputable def callCellGammaTerm (K r σ S₀ : ℝ) (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ)
    (s u : ℝ≥0) (ω : Ω) : ℝ :=
  let S := pathAssets S₀ r σ B () s ω
  1 / 2 * (Real.exp (-r * s) * bsGamma K r S (T - s) σ * S ^ 2 * σ ^ 2) *
    ((B u ω - B s ω) ^ 2 - ((u : ℝ) - s))

/-- The exact difference between the discounted cell loss and the gamma term. -/
noncomputable def callCellRemainder (K r σ S₀ : ℝ) (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ)
    (s u : ℝ≥0) (ω : Ω) : ℝ :=
  callCellLoss K r σ S₀ T B s u ω - callCellGammaTerm K r σ S₀ T B s u ω

/-- The second Brownian derivative of the call mark less a fixed number of discounted shares,
at time `t < T` and Brownian coordinate `x`. -/
noncomputable def frozenCallBrownianSecond (K r σ S₀ T d t x : ℝ) : ℝ :=
  deltaHedgeIntegrandDeriv K r σ S₀ T t x - d * (σ ^ 2 * gbmValue S₀ 0 σ t x)

/-- The exact gamma-plus-remainder decomposition, summed over the grid with settlement at expiry. -/
theorem callGridLoss_ae_eq_sum_gamma_add_remainder {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    [IsProbabilityMeasure Q] (hB : IsPreBrownianReal B Q) (hBm : ∀ t, Measurable (B t))
    (hT : 0 < (T : ℝ)) (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) :
    callGridLoss Q hBm K r σ S₀ T n =ᵐ[Q] fun ω ↦
      ∑ i : Fin n, (callCellGammaTerm K r σ S₀ T B
          (unifPart T n i) (unifPart T n (i + 1 : ℕ)) ω +
        callCellRemainder K r σ S₀ T B (unifPart T n i) (unifPart T n (i + 1 : ℕ)) ω) := by
  simpa only [callCellRemainder, add_sub_cancel] using
    callGridLoss_ae_eq_sum_cells (r := r) hB hBm hT hS hK hσ hn

/-- Before expiry, the oscillation of the frozen call's second Brownian derivative
over the cell bounds the exact gamma remainder. -/
theorem abs_callCellRemainder_le_of_oscillation (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ)
    (hsu : s ≤ u) (hu : u < T) (ω : Ω) {η : ℝ}
    (hη : ∀ t ∈ Icc (s : ℝ) u, ∀ x ∈ uIcc (B s ω) (B u ω),
      |frozenCallBrownianSecond K r σ S₀ T (hedgeDelta K r σ S₀ T B s ω) t x -
        frozenCallBrownianSecond K r σ S₀ T (hedgeDelta K r σ S₀ T B s ω) s (B s ω)| ≤ η) :
    |callCellRemainder K r σ S₀ T B s u ω| ≤
      η * ((u : ℝ) - s) + η * (B u ω - B s ω) ^ 2 := by
  let d := hedgeDelta K r σ S₀ T B s ω
  let x := B s ω
  let y := B u ω
  have hsu' : (s : ℝ) ≤ u := NNReal.coe_le_coe.2 hsu
  have hu' : (u : ℝ) < T := NNReal.coe_lt_coe.2 hu
  let c := ((u : ℝ) + T) / 2
  have huc : (u : ℝ) < c := by dsimp [c]; linarith
  have hcT : c < (T : ℝ) := by dsimp [c]; linarith
  let ψ := timeCap (u : ℝ) c
  have hψ (t : ℝ) : ψ t < (T : ℝ) := (timeCap_lt huc t).trans hcT
  have hψid (t : ℝ) (ht : t ≤ u) : ψ t = t := timeCap_of_le huc ht
  have hdψ (t : ℝ) (ht : t ≤ u) : deriv ψ t = 1 := deriv_timeCap_of_le huc ht
  let f (t z : ℝ) := discountedCallBrownian K r σ S₀ T (ψ t) z -
    d * gbmValue S₀ 0 σ (ψ t) z
  let fx (t z : ℝ) := deltaHedgeIntegrand K r σ S₀ T (ψ t) z -
    d * (σ * gbmValue S₀ 0 σ (ψ t) z)
  let fxx (t z : ℝ) := frozenCallBrownianSecond K r σ S₀ T d (ψ t) z
  let ft (t z : ℝ) := -(1 / 2) * fxx t z * deriv ψ t
  have Hx (t z : ℝ) : HasDerivAt (f t) (fx t z) z :=
    (hasDerivAt_discountedCallBrownian_x hK hσ hS (hψ t) z).sub
      ((hasDerivAt_gbmValue_space S₀ 0 σ (ψ t) z).const_mul d)
  have Hxx (t z : ℝ) : HasDerivAt (fx t) (fxx t z) z := by
    have h := (hasDerivAt_deltaHedgeIntegrand_x (r := r) hK hσ hS (hψ t) z).sub
      (((hasDerivAt_gbmValue_space S₀ 0 σ (ψ t) z).const_mul σ).const_mul d)
    refine h.congr_deriv ?_
    unfold fxx frozenCallBrownianSecond
    ring
  have Ht (t z : ℝ) : HasDerivAt (fun v ↦ f v z) (ft t z) t := by
    have hψd : DifferentiableAt ℝ ψ t := ((contDiff_timeCap 1).differentiable (by norm_num)) t
    have h := ((hasDerivAt_discountedCallBrownian_t (r := r) hK hσ hS (hψ t) z).sub
      ((hasDerivAt_gbmValue_time S₀ 0 σ (ψ t) z).const_mul d)).comp t hψd.hasDerivAt
    refine h.congr_deriv ?_
    unfold ft fxx frozenCallBrownianSecond
    ring
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη s ⟨le_rfl, hsu'⟩ x left_mem_uIcc)
  have hoscT (v : ℝ) (hv : v ∈ uIcc (s : ℝ) u) : |ft v y - ft s x| ≤ η := by
    rw [uIcc_of_le hsu'] at hv
    simp only [ft, fxx, hψid v hv.2, hψid s hsu', hdψ v hv.2, hdψ s hsu', mul_one,
      ← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hη v hv y right_mem_uIcc) (abs_nonneg _)).trans
      (by rw [show |(-(1 / 2) : ℝ)| = 1 / 2 from by norm_num]; linarith)
  have hoscX (z : ℝ) (hz : z ∈ uIcc x y) : |fxx s z - fxx s x| ≤ η := by
    simpa only [fxx, hψid s hsu'] using hη s ⟨le_rfl, hsu'⟩ z hz
  have hrem := ItoFormulaAdapted.abs_discreteTaylorRemainder2D_le_of_osc Ht Hx Hxx hoscT hoscX
  have hcall (t : ℝ≥0) (ht : t ≤ u) : f t (B t ω) =
      Real.exp (-r * t) * settledCallValue K r σ S₀ T B t ω -
        d * pathAssets S₀ 0 σ B () t ω := by
    unfold f
    rw [hψid _ (NNReal.coe_le_coe.2 ht), discountedCallBrownian_eq_formula hK hσ hS
      (NNReal.coe_lt_coe.2 (ht.trans_lt hu)), settledCallValue, ite_eq_left (ht.trans_lt hu),
      hedgeValue, pathAssets_eq_gbmValue, pathAssets_eq_gbmValue, neg_mul]
  have hxzero : fx s x = 0 := by
    unfold fx
    rw [hψid s hsu', deltaHedgeIntegrand_eq_hedgeDelta_mul, pathAssets_eq_gbmValue]
    dsimp [x, d]
    ring
  let S := pathAssets S₀ r σ B () s ω
  have hxx : fxx s x = Real.exp (-r * s) * bsGamma K r S (T - s) σ * S ^ 2 * σ ^ 2 := by
    unfold fxx frozenCallBrownianSecond
    rw [hψid s hsu']
    unfold deltaHedgeIntegrandDeriv
    have hstock : gbmValue S₀ 0 σ s x = Real.exp (-(r * s)) * S :=
      (neg_mul r (s : ℝ) ▸ exp_neg_mul_pathAssets (B := B) S₀ r σ s ω).symm
    rw [hstock]
    simp only [S, d, x, hedgeDelta, pathAssets_eq_gbmValue, bsGamma, neg_mul]
    ring
  have htinit : ft s x = -(1 / 2) * fxx s x := by simp [ft, hdψ s hsu']
  rw [discreteTaylorRemainder2D, hcall u le_rfl, hcall s hsu, hxzero, htinit, hxx,
    abs_of_nonneg (sub_nonneg.2 hsu')] at hrem
  convert hrem using 1
  unfold callCellRemainder callCellGammaTerm callCellLoss
  dsimp [x, y, d, S]
  ring_nf

/-- On a path continuous at `s < T`, the remainder of the cell `[s, u]` is eventually at most
`ε ((u − s) + (B_u − B_s)²)` as `u` decreases to `s`. The neighbourhood depends on the path
and on `s`; this is not a bound uniform over the grid. -/
theorem eventually_abs_callCellRemainder_le (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ)
    (hs : s < T) (ω : Ω) (hBc : ContinuousAt (fun u ↦ B u ω) s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝[≥] s, |callCellRemainder K r σ S₀ T B s u ω| ≤
      ε * ((u : ℝ) - s) + ε * (B u ω - B s ω) ^ 2 := by
  have hs' : (s : ℝ) < T := NNReal.coe_lt_coe.2 hs
  let c := ((s : ℝ) + T) / 2
  let m := ((s : ℝ) + c) / 2
  have hsm : (s : ℝ) < m := by dsimp [m, c]; linarith
  have hmc : m < c := by dsimp [m, c]; linarith
  have hcT : c < (T : ℝ) := by dsimp [c]; linarith
  let ψ := timeCap m c
  have hψ (t : ℝ) : ψ t < (T : ℝ) := (timeCap_lt hmc t).trans hcT
  let g (p : ℝ × ℝ) :=
    frozenCallBrownianSecond K r σ S₀ T (hedgeDelta K r σ S₀ T B s ω) (ψ p.1) p.2
  have hψc : Continuous ψ := (contDiff_timeCap 1).continuous
  have hG : Continuous fun p : ℝ × ℝ ↦ gbmValue S₀ 0 σ (ψ p.1) p.2 := by
    unfold gbmValue
    fun_prop
  have hg : Continuous g :=
    (continuous_deltaHedgeIntegrandDeriv_comp hK hσ hS hψc hψ).sub
      (continuous_const.mul (continuous_const.mul hG))
  obtain ⟨ρ, hρ, hclose⟩ :=
    Metric.continuousAt_iff.1 (hg.continuousAt (x := ((s : ℝ), B s ω))) ε hε
  have htime : ∀ᶠ u : ℝ≥0 in 𝓝 s, (u : ℝ) < min (s + ρ) m :=
    (NNReal.continuous_coe.tendsto s).eventually (gt_mem_nhds (lt_min (by linarith) hsm))
  have hpath : ∀ᶠ u in 𝓝 s, dist (B u ω) (B s ω) < ρ :=
    hBc.eventually (Metric.ball_mem_nhds _ hρ)
  filter_upwards [nhdsWithin_le_nhds htime, nhdsWithin_le_nhds hpath, self_mem_nhdsWithin]
    with u hu hBu hsu
  have hum : (u : ℝ) < m := hu.trans_le (min_le_right _ _)
  have huT : u < T := NNReal.coe_lt_coe.1 ((hum.trans hmc).trans hcT)
  refine abs_callCellRemainder_le_of_oscillation hS hK hσ hsu huT ω fun t ht x hx ↦ ?_
  have ht' : dist t (s : ℝ) < ρ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
    linarith only [ht.2, hu.trans_le (min_le_left _ _)]
  have hx' : dist x (B s ω) < ρ :=
    (Set.abs_sub_left_of_mem_uIcc hx).trans_lt hBu
  have h := hclose (x := (t, x)) (max_lt ht' hx')
  dsimp only [g] at h
  rw [show ψ t = t from timeCap_of_le hmc (ht.2.trans hum.le),
    show ψ s = s from timeCap_of_le hmc hsm.le] at h
  exact h.le

end MathFinLib.Contracts.BlackScholes
