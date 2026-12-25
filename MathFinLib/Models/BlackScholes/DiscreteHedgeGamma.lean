/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.DiscreteHedge
public import MathFinLib.Models.BlackScholes.PDEFromIto
public import MathFinLib.Probability.Discrete.DiscreteIto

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

* `continuousOn_frozenCallBrownianSecond`: that derivative is continuous before the maturity.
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

/-- The delta of the call along the risk-neutral stock. -/
local notation "δ" => hedgeDelta K r σ T (pathAssets S₀ r σ B ())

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

/-- The second Brownian derivative of the discounted call price less `d` discounted shares, at time
`t < T` and Brownian coordinate `x`: `σ² e^{−rt} ((Φ(d₁) − d) S + Γ S²)`. For the delta `d` of the
same date and state only the cash gamma remains. -/
noncomputable def frozenCallBrownianSecond (K r σ S₀ T d t x : ℝ) : ℝ :=
  let S := gbmValue S₀ r σ t x
  σ ^ 2 * Real.exp (-(r * t)) *
    ((Phi (bsd1 S K r σ (T - t)) - d) * S + bsGamma K r S (T - t) σ * S ^ 2)

/-- The second Brownian derivative is continuous before the maturity. -/
theorem continuousOn_frozenCallBrownianSecond (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ)
    (r T d : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ frozenCallBrownianSecond K r σ S₀ T d p.1 p.2)
      {p | p.1 < T} := by
  have hc := hasC12On_bsCallPrice hK hσ r T
  have hG : Continuous fun p : ℝ × ℝ ↦ gbmValue S₀ r σ p.1 p.2 := by
    unfold gbmValue
    fun_prop
  have hg : Continuous fun p : ℝ × ℝ ↦ (p.1, fun _ : Unit ↦ gbmValue S₀ r σ p.1 p.2) := by
    fun_prop
  have hm : MapsTo (fun p : ℝ × ℝ ↦ (p.1, fun _ : Unit ↦ gbmValue S₀ r σ p.1 p.2)) {p | p.1 < T}
      {p : ℝ × (Unit → ℝ) | p.1 < T ∧ 0 < p.2 ()} :=
    fun p hp ↦ ⟨hp, mul_pos hS (Real.exp_pos _)⟩
  have hΔ := (hc.continuousOn_space ()).comp hg.continuousOn hm
  have hΓ := (hc.continuousOn_space_space () ()).comp hg.continuousOn hm
  exact (Continuous.continuousOn (by fun_prop : Continuous fun p : ℝ × ℝ ↦
    σ ^ 2 * Real.exp (-(r * p.1)))).mul (((hΔ.sub continuousOn_const).mul hG.continuousOn).add
      (hΓ.mul (hG.pow 2).continuousOn))

/-- Before expiry, the oscillation of the second Brownian derivative over the cell bounds the exact
gamma remainder: the Taylor remainder in time and space (`abs_discreteTaylorRemainder2D_le_of_osc`)
of the discounted call less the discounted shares held. -/
theorem abs_callCellRemainder_le_of_oscillation (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ)
    (hsu : s ≤ u) (hu : u < T) (ω : Ω) {η : ℝ}
    (hη : ∀ t ∈ Icc (s : ℝ) u, ∀ x ∈ uIcc (B s ω) (B u ω),
      |frozenCallBrownianSecond K r σ S₀ T (δ s ω) t x -
        frozenCallBrownianSecond K r σ S₀ T (δ s ω) s (B s ω)| ≤ η) :
    |callCellRemainder K r σ S₀ T B s u ω| ≤
      η * ((u : ℝ) - s) + η * (B u ω - B s ω) ^ 2 := by
  let d := δ s ω
  let x := B s ω
  let y := B u ω
  have hsu' : (s : ℝ) ≤ u := NNReal.coe_le_coe.2 hsu
  have hu' : (u : ℝ) < T := NNReal.coe_lt_coe.2 hu
  have hlt {t : ℝ} (ht : t ∈ uIcc (s : ℝ) u) : t < T :=
    (uIcc_of_le hsu' ▸ ht).2.trans_lt hu'
  let S (t z : ℝ) := gbmValue S₀ r σ t z
  have hstock (t z : ℝ) : gbmValue S₀ 0 σ t z = Real.exp (-(r * t)) * S t z := by
    rw [← neg_mul, exp_neg_mul_gbmValue, sub_self]
  let f (t z : ℝ) := discountedCallBrownian K r σ S₀ T t z - d * gbmValue S₀ 0 σ t z
  let fx (t z : ℝ) := σ * (Real.exp (-(r * t)) * S t z) * (Phi (bsd1 (S t z) K r σ (T - t)) - d)
  let fxx (t z : ℝ) := frozenCallBrownianSecond K r σ S₀ T d t z
  have Hx (t z : ℝ) (ht : t < T) : HasDerivAt (f t) (fx t z) z :=
    ((hasDerivAt_discountedCallBrownian_x hK hσ hS ht z).sub
      ((hasDerivAt_gbmValue_space S₀ 0 σ t z).const_mul d)).congr_deriv (by
        simp only [fx, hstock]
        ring)
  have Hxx (t z : ℝ) (ht : t < T) : HasDerivAt (fx t) (fxx t z) z := by
    have h := (hasDerivAt_discountedCallBrownian_xx (r := r) hK hσ hS ht z).sub
      (((hasDerivAt_gbmValue_space S₀ 0 σ t z).const_mul σ).const_mul d)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun w ↦ ?_)
    · simp only [fxx, frozenCallBrownianSecond, hstock, S]
      ring
    · simp only [fx, hstock, Pi.sub_apply, S]
      ring
  have Ht (t z : ℝ) (ht : t < T) : HasDerivAt (fun v ↦ f v z) (-(1 / 2) * fxx t z) t := by
    have h := (hasDerivAt_discountedCallBrownian_t (r := r) hK hσ hS ht z).sub
      ((hasDerivAt_gbmValue_time S₀ 0 σ t z).const_mul d)
    refine h.congr_deriv ?_
    simp only [fxx, frozenCallBrownianSecond, hstock, S]
    ring
  have hoscT (v : ℝ) (hv : v ∈ uIcc (s : ℝ) u) :
      |-(1 / 2) * fxx v y - -(1 / 2) * fxx s x| ≤ η := by
    have h := hη v (uIcc_of_le hsu' ▸ hv) y right_mem_uIcc
    have hη0 : 0 ≤ η := (abs_nonneg _).trans h
    rw [← mul_sub, abs_mul, show |(-(1 / 2) : ℝ)| = 1 / 2 by norm_num]
    linarith
  have hrem := abs_discreteTaylorRemainder2D_le_of_osc (f := f)
    (f_t := fun t z ↦ -(1 / 2) * fxx t z) (f_x := fx) (f_xx := fxx) (t₀ := s) (t₁ := u) (x := x)
    (y := y) (fun t ht ↦ Ht t y (hlt ht))
    (fun z _ ↦ Hx s z (hsu'.trans_lt hu')) (fun z _ ↦ Hxx s z (hsu'.trans_lt hu')) hoscT
    fun z hz ↦ hη s ⟨le_rfl, hsu'⟩ z hz
  have hcall (t : ℝ≥0) : f t (B t ω) =
      Real.exp (-r * t) * bsCallPrice K r σ (pathAssets S₀ r σ B () t ω) (T - t) -
        d * pathAssets S₀ 0 σ B () t ω := by
    simp only [f, discountedCallBrownian, pathAssets_eq_gbmValue, neg_mul]
  have hzero : fx s x = 0 := by
    simp only [fx, x, d, S, hedgeDelta, pathAssets_eq_gbmValue, sub_self, mul_zero]
  have hxx : fxx s x = Real.exp (-r * s) * bsGamma K r (pathAssets S₀ r σ B () s ω) (T - s) σ *
      pathAssets S₀ r σ B () s ω ^ 2 * σ ^ 2 := by
    simp only [fxx, frozenCallBrownianSecond, x, d, hedgeDelta, pathAssets_eq_gbmValue, sub_self,
      neg_mul]
    ring
  rw [discreteTaylorRemainder2D, hcall u, hcall s, hzero, hxx,
    abs_of_nonneg (sub_nonneg.2 hsu')] at hrem
  convert hrem using 1
  unfold callCellRemainder callCellGammaTerm callCellLoss
  dsimp only [x, y, d]
  ring_nf

/-- On a path continuous at `s < T`, the remainder of the cell `[s, u]` is eventually at most
`ε ((u − s) + (B_u − B_s)²)` as `u` decreases to `s`. The neighbourhood depends on the path
and on `s`; this is not a bound uniform over the grid. -/
theorem eventually_abs_callCellRemainder_le (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ)
    (hs : s < T) (ω : Ω) (hBc : ContinuousAt (fun u ↦ B u ω) s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝[≥] s, |callCellRemainder K r σ S₀ T B s u ω| ≤
      ε * ((u : ℝ) - s) + ε * (B u ω - B s ω) ^ 2 := by
  have hs' : (s : ℝ) < T := NNReal.coe_lt_coe.2 hs
  have hg := (continuousOn_frozenCallBrownianSecond (r := r) (T := T) (d := δ s ω) hS hK
    hσ).continuousAt (x := ((s : ℝ), B s ω)) ((isOpen_lt continuous_fst continuous_const).mem_nhds
      hs')
  obtain ⟨ρ, hρ, hclose⟩ := Metric.continuousAt_iff.1 hg ε hε
  have htime : ∀ᶠ u : ℝ≥0 in 𝓝 s, (u : ℝ) < min (s + ρ) T :=
    (NNReal.continuous_coe.tendsto s).eventually (gt_mem_nhds (lt_min (by linarith) hs'))
  have hpath : ∀ᶠ u in 𝓝 s, dist (B u ω) (B s ω) < ρ :=
    hBc.eventually (Metric.ball_mem_nhds _ hρ)
  filter_upwards [nhdsWithin_le_nhds htime, nhdsWithin_le_nhds hpath, self_mem_nhdsWithin]
    with u hu hBu hsu
  refine abs_callCellRemainder_le_of_oscillation hS hK hσ hsu
    (NNReal.coe_lt_coe.1 (hu.trans_le (min_le_right _ _))) ω fun t ht x hx ↦ ?_
  have ht' : dist t (s : ℝ) < ρ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
    linarith only [ht.2, hu.trans_le (min_le_left _ _)]
  have hx' : dist x (B s ω) < ρ := (abs_sub_left_of_mem_uIcc hx).trans_lt hBu
  exact (hclose (x := (t, x)) (max_lt ht' hx')).le

end MathFinLib.Contracts.BlackScholes
