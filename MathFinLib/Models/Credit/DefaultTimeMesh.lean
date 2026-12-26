/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye, Huishu Xue
-/
module

public import MathFinLib.Models.Credit.ContinuousPremium

/-!
# The CDS on a payment grid converges to the continuous legs

`Models/Credit/DefaultTime.lean` prices the CDS on a payment grid against a default time: the
legs are the grid annuity `∑ D(tᵢ₊₁)(tᵢ₊₁ − tᵢ) S(tᵢ₊₁)` and the grid losses
`∑ D(tᵢ₊₁)(S tᵢ − S tᵢ₊₁)`. Here the grid is refined. For a continuous positive hazard rate `h`
(survival `S = survivalFromIntensity h`) and a flat rate `r`, `D u = e^{−ru}`, the grid legs
converge to
the continuous legs of `Models/Credit/Cox.lean` as the mesh `max (tᵢ₊₁ − tᵢ)` goes to zero:

  `cdsAnnuityGrid D S t n → Cox.cdsAnnuity r h T`,   `cdsLossesGrid D S t n → Cox.cdsLosses r h T`,

and so the protection buyer's CDS contract converges to `Cox.protectionLeg − Cox.premiumLeg`, and
the grid par spread to `Cox.cdsFairSpreadTV`.

The limit is taken in the numbers the grid contract is worth (`value_cdsBuyer_coxDefaultTime`).
The grid protection leg also converges to the *contract* that pays at the default time: its values
tend to the value of `cdsProtectionAtDefault` (`Contract.payAtHit`), which is `Cox.protectionLeg`
(`tendsto_value_cdsProtectionLeg_coxDefaultTime`). The premium leg converges to the value of
the single maturity payment of the reinvested accrual
(`tendsto_value_cdsPremiumLeg_coxDefaultTime`).

The core is deterministic: a right-endpoint Riemann–Stieltjes sum of a continuous `g` against a
continuous density `f` differs from `∫ g f` by at most `ε ∫ |f|` once `g` oscillates by at most
`ε` on each cell (`abs_sum_mul_integral_sub_integral_le`).

## Main definitions

* `IsGridOfMesh` — a grid of `[0, T]` with steps at most `δ`.

## Main results

* `abs_sum_mul_integral_sub_integral_le` — the Riemann–Stieltjes error bound.
* `abs_cdsLossesGrid_sub_le`, `abs_cdsAnnuityGrid_sub_le` — explicit errors bounded by
  `K * δ` and `K * δ * T`, from bounds on the discount and discounted-survival derivatives.
* `exists_cdsLossesGrid_close`, `exists_cdsAnnuityGrid_close` — the ε–δ form: for every `ε` there is
  a mesh bound `δ` under which every grid is within `ε` of the continuous leg.
* `tendsto_cdsLossesGrid`, `tendsto_cdsAnnuityGrid`, `tendsto_cdsParSpreadGrid`,
  `tendsto_value_cdsBuyer_coxDefaultTime`, `tendsto_value_cdsProtectionLeg_coxDefaultTime`, and
  `tendsto_value_cdsPremiumLeg_coxDefaultTime` give the limits in value as the mesh goes to zero.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 16
* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]
* [D. Lando, *Credit Risk Modeling*][Lando2004], ch. 5
* [S. Peyton Jones, J. M. Eber and J. Seward, *Composing contracts*][PeytonJonesEberSeward2000]

## Tags

CDS discretization, Riemann–Stieltjes sum, hazard rate, par spread limit, continuous-time CDS,
MSC 91G40, JEL G12
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace MathFinLib.Contracts

/-! ### Riemann–Stieltjes sums -/

/-- **The Riemann–Stieltjes error bound.** Let `g` and `f` be continuous and `t` a monotone grid.
If `g` moves by at most `ε` between the right end of each cell `[tᵢ, tᵢ₊₁]` and any point of it,
then `∑ g(tᵢ₊₁) ∫_{tᵢ}^{tᵢ₊₁} f` is within `ε ∫ |f|` of `∫_{t₀}^{tₙ} g f`. -/
lemma abs_sum_mul_integral_sub_integral_le {g f : ℝ → ℝ} (hg : Continuous g) (hf : Continuous f)
    {t : ℕ → ℝ} (ht : Monotone t) (n : ℕ) {ε : ℝ}
    (hε : ∀ i < n, ∀ s ∈ Set.Icc (t i) (t (i + 1)), |g (t (i + 1)) - g s| ≤ ε) :
    |∑ i ∈ Finset.range n, g (t (i + 1)) * (∫ s in t i..t (i + 1), f s)
        - ∫ s in t 0..t n, g s * f s|
      ≤ ε * ∫ s in t 0..t n, |f s| := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals (a := t) (n := n)
      (f := fun s ↦ g s * f s) fun i _ ↦ (hg.mul hf).intervalIntegrable _ _,
    ← intervalIntegral.sum_integral_adjacent_intervals (a := t) (n := n)
      (f := fun s ↦ |f s|) fun i _ ↦ hf.abs.intervalIntegrable _ _,
    Finset.mul_sum]
  simp only [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hle := ht (Nat.le_succ i)
  have h1 : IntervalIntegrable (fun x ↦ g (t (i + 1)) * f x) volume (t i) (t (i + 1)) :=
    (hf.const_mul _).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x ↦ g x * f x) volume (t i) (t (i + 1)) :=
    (hg.mul hf).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 h2,
    ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hle).trans
    (intervalIntegral.integral_mono_on hle (h1.sub h2).abs
      ((hf.abs.const_mul _).intervalIntegrable _ _) fun s hs ↦ ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hε i (Finset.mem_range.1 hi) s hs) (abs_nonneg _)

/-! ### Grids -/

/-- `t` is a **grid of `[0, T]` of mesh at most `δ`** with `n` cells: monotone, from `0` to `T`,
with every step at most `δ`. The grids of `IsGridSequence` have no common last time, and a grid in
the sense of `IsGrid` has to contain given times. -/
def IsGridOfMesh (t : ℕ → ℝ≥0) (n : ℕ) (T δ : ℝ) : Prop :=
  Monotone t ∧ t 0 = 0 ∧ (t n : ℝ) = T ∧ ∀ i < n, (t (i + 1) : ℝ) - t i ≤ δ

lemma IsGridOfMesh.mono {t : ℕ → ℝ≥0} {n : ℕ} {T δ δ' : ℝ} (h : IsGridOfMesh t n T δ)
    (hδ : δ ≤ δ') : IsGridOfMesh t n T δ' :=
  ⟨h.1, h.2.1, h.2.2.1, fun i hi ↦ (h.2.2.2 i hi).trans hδ⟩

/-- Convergence along grids of vanishing mesh from the ε–δ closeness: if every grid of mesh at most
`δ` is within `ε` of `L`, then along grids `t k` of mesh at most `δ k → 0` the values tend to
`L`. -/
private lemma tendsto_of_close (Φ : (ℕ → ℝ≥0) → ℕ → ℝ) (L T : ℝ)
    (hclose : ∀ ε > 0, ∃ δ > 0, ∀ t n, IsGridOfMesh t n T δ → |Φ t n - L| ≤ ε)
    {t : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ} {δ : ℕ → ℝ} (hgrid : ∀ k, IsGridOfMesh (t k) (n k) T (δ k))
    (hδ : Tendsto δ atTop (𝓝 0)) : Tendsto (fun k ↦ Φ (t k) (n k)) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ₀, hδ₀, H⟩ := hclose (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hδ.eventually (gt_mem_nhds hδ₀))
  exact ⟨N, fun k hk ↦ lt_of_le_of_lt (H _ _ ((hgrid k).mono (hN k hk).le))
    (half_lt_self hε)⟩

/-! ### The legs -/

section Legs

open Cox DefaultDensity

variable {h : ℝ → ℝ}

/-- On a cell `[t i, t (i + 1)]` of a grid of mesh at most `δ`, a function differentiable on the
cell with derivative bounded by `K` moves by at most `K · δ` between the right end of the cell and
any point of it. -/
private theorem abs_sub_le_of_osc {g g' : ℝ → ℝ} {K T δ : ℝ} {t : ℕ → ℝ≥0} {n : ℕ}
    (hgrid : IsGridOfMesh t n T δ) {i : ℕ} (hi : i < n)
    (hd : ∀ z ∈ Set.Icc ((t i : ℝ)) ((t (i + 1) : ℝ)), HasDerivAt g (g' z) z)
    (hb : ∀ z ∈ Set.Icc ((t i : ℝ)) ((t (i + 1) : ℝ)), |g' z| ≤ K)
    (s : ℝ) (hs : s ∈ Set.Icc ((t i : ℝ)) ((t (i + 1) : ℝ))) :
    |g ((t (i + 1) : ℝ)) - g s| ≤ K * δ := by
  have hmem (z : ℝ) (hz : z ∈ Set.Icc s (t (i + 1) : ℝ)) :
      z ∈ Set.Icc (t i : ℝ) (t (i + 1)) := ⟨hs.1.trans hz.1, hz.2⟩
  have hstep := norm_image_sub_le_of_norm_deriv_right_le_segment
    (fun z hz ↦ (hd z (hmem z hz)).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hd z (hmem z ⟨hz.1, hz.2.le⟩)).hasDerivWithinAt)
    (fun z hz ↦ hb z (hmem z ⟨hz.1, hz.2.le⟩))
    (t (i + 1) : ℝ) ⟨hs.2, le_rfl⟩
  have hK : 0 ≤ K := (abs_nonneg _).trans (hb s hs)
  refine (show |g (t (i + 1)) - g s| ≤ K * ((t (i + 1) : ℝ) - s) from
    by simpa only [Real.norm_eq_abs] using hstep).trans
      (mul_le_mul_of_nonneg_left ?_ hK)
  exact (sub_le_sub_left hs.1 _).trans (hgrid.2.2.2 i hi)

/-- **The grid losses are within `K · δ` of the continuous losses** on a grid of `[0, T]` of mesh
at most `δ`, for a flat discount derivative bounded by `K` on `[0, T]`: the discretisation error
of the Riemann–Stieltjes sum is first order in the mesh (Bagaria ch. 16, Calc. 16.6). The bound
`K` is on the discount's derivative `|r| · e^{−r z}`; with `K = |r| · e^{|r| T}` this is
`|cdsLossesGrid − Cox.cdsLosses| ≤ |r| e^{|r| T} δ`. -/
theorem abs_cdsLossesGrid_sub_le {h : ℝ → ℝ} (hh : Continuous h) (hnn : ∀ s, 0 ≤ h s)
    (r T δ K : ℝ) (hT : 0 ≤ T) (hδ : 0 ≤ δ) {t : ℕ → ℝ≥0} {n : ℕ} (hgrid : IsGridOfMesh t n T δ)
    (hb : ∀ z ∈ Set.Icc (0 : ℝ) T, |r| * Real.exp (-(r * z)) ≤ K) :
    |cdsLossesGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (survivalFromIntensity h) t n
      - Cox.cdsLosses r h T| ≤ K * δ := by
  have hb' (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) T) : |Real.exp (-(r * z)) * -(r * 1)| ≤ K := by
    rw [abs_mul, abs_neg, mul_one, abs_of_pos (Real.exp_pos _)]
    linarith [hb z hz]
  have hTend : ∀ i < n, (t (i + 1) : ℝ) ≤ T := fun i hi ↦
    hgrid.2.2.1 ▸ NNReal.coe_le_coe.2 (hgrid.1 (Nat.succ_le_of_lt hi))
  have key := abs_sum_mul_integral_sub_integral_le (g := fun s : ℝ ↦ Real.exp (-(r * s)))
    (f := DefaultDensity.defaultDensity h) (by fun_prop)
    (DefaultDensity.continuous_defaultDensity hh)
    (t := fun i ↦ (t i : ℝ)) (fun i j hij ↦ NNReal.coe_le_coe.2 (hgrid.1 hij)) n
    (fun i hi s hs ↦ abs_sub_le_of_osc hgrid hi
      (fun z _ ↦ (((hasDerivAt_id z).const_mul r).neg).exp)
      (fun z hz ↦ hb' z ⟨le_trans (NNReal.coe_nonneg (t i)) hz.1, le_trans hz.2 (hTend i hi)⟩)
      s hs)
  beta_reduce at key
  rw [hgrid.2.1, hgrid.2.2.1, NNReal.coe_zero] at key
  have hsum : ∑ i ∈ Finset.range n, Real.exp (-(r * (t (i + 1) : ℝ)))
      * ∫ s in (t i : ℝ)..(t (i + 1) : ℝ), DefaultDensity.defaultDensity h s
      = cdsLossesGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (survivalFromIntensity h) t n := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [DefaultDensity.integral_defaultDensity hh]
  have hint : ∫ s in (0 : ℝ)..T, Real.exp (-(r * s)) * DefaultDensity.defaultDensity h s
      = Cox.cdsLosses r h T := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [DefaultDensity.defaultDensity]
    ring
  have hbound : ∫ s in (0 : ℝ)..T, |DefaultDensity.defaultDensity h s| ≤ 1 := by
    rw [intervalIntegral.integral_congr (g := DefaultDensity.defaultDensity h) fun s _ ↦
        abs_of_nonneg (DefaultDensity.defaultDensity_nonneg hnn s),
      DefaultDensity.integral_defaultDensity_zero hh]
    linarith [survivalFromIntensity_pos h T]
  have hK0 : 0 ≤ K := le_trans (by positivity) (hb 0 ⟨le_rfl, hT⟩)
  calc |cdsLossesGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (survivalFromIntensity h) t n
      - Cox.cdsLosses r h T|
      = |(∑ i ∈ Finset.range n, Real.exp (-(r * (t (i + 1) : ℝ)))
          * ∫ s in (t i : ℝ)..(t (i + 1) : ℝ), DefaultDensity.defaultDensity h s)
        - (∫ s in (0 : ℝ)..T, Real.exp (-(r * s)) * DefaultDensity.defaultDensity h s)| := by
        rw [hsum, hint]
    _ ≤ K * δ * ∫ s in (0:ℝ)..T, |DefaultDensity.defaultDensity h s| := key
    _ ≤ K * δ := (mul_le_mul_of_nonneg_left hbound (mul_nonneg hK0 hδ)).trans_eq (by ring)

/-- **The grid annuity is within `K · δ · T` of the continuous annuity** on a grid of `[0, T]` of
mesh at most `δ`, for a discount-times-survival derivative bounded by `K` on `[0, T]`: the same
first-order discretisation error, for the premium leg's kernel. Its absolute derivative is
exactly `|r + h(z)| e^{−rz} S(z)`, so the hypothesis preserves cancellation between the rate
and hazard and does not require a nonnegative hazard. With
`K = (|r| + h̄) e^{|r| T}` (the derivative bound of `e^{−rs} S(s)` for `0 ≤ h ≤ h̄` on
`[0, T]`) this
is `|cdsAnnuityGrid − Cox.cdsAnnuity| ≤ (|r| + h̄) e^{|r| T} δ T`. -/
theorem abs_cdsAnnuityGrid_sub_le {h : ℝ → ℝ} (hh : Continuous h)
    (r T δ K : ℝ) (hT : 0 ≤ T) {t : ℕ → ℝ≥0} {n : ℕ} (hgrid : IsGridOfMesh t n T δ)
    (hb : ∀ z ∈ Set.Icc (0 : ℝ) T,
      |r + h z| * Real.exp (-(r * z)) * survivalFromIntensity h z ≤ K) :
    |cdsAnnuityGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (survivalFromIntensity h) t n
      - Cox.cdsAnnuity r h T| ≤ K * δ * T := by
  have hTend : ∀ i < n, (t (i + 1) : ℝ) ≤ T := fun i hi ↦
    hgrid.2.2.1 ▸ NNReal.coe_le_coe.2 (hgrid.1 (Nat.succ_le_of_lt hi))
  have key := abs_sum_mul_integral_sub_integral_le
    (g := fun s : ℝ ↦ Real.exp (-(r * s)) * survivalFromIntensity h s) (f := fun _ : ℝ ↦ (1 : ℝ))
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(r * s))).mul
      (continuous_iff_continuousAt.2 fun _ ↦
        (hasDerivAt_survivalFromIntensity hh.locallyIntegrable hh.continuousAt).continuousAt))
    continuous_const
    (t := fun i ↦ (t i : ℝ)) (fun i j hij ↦ NNReal.coe_le_coe.2 (hgrid.1 hij)) n
    (fun i hi s hs ↦
      abs_sub_le_of_osc hgrid hi
        (g' := fun z ↦ -(r + h z) * Real.exp (-(r * z)) * survivalFromIntensity h z)
        (fun z _ ↦ (HasDerivAt.mul (((hasDerivAt_id z).const_mul r).neg).exp
          (hasDerivAt_survivalFromIntensity hh.locallyIntegrable hh.continuousAt)).congr_deriv
            (by dsimp [defaultDensity]; ring))
        (fun z hz ↦ by
          simpa only [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
            abs_of_pos (survivalFromIntensity_pos h z)] using
            hb z ⟨(NNReal.coe_nonneg (t i)).trans hz.1, hz.2.trans (hTend i hi)⟩)
        s hs)
  beta_reduce at key
  rw [hgrid.2.1, hgrid.2.2.1, NNReal.coe_zero] at key
  have hsum : ∑ i ∈ Finset.range n, Real.exp (-(r * (t (i + 1) : ℝ)))
      * survivalFromIntensity h (t (i + 1) : ℝ) * ∫ s in (t i : ℝ)..(t (i + 1) : ℝ), (1 : ℝ)
      = cdsAnnuityGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (survivalFromIntensity h) t n := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have hint : ∫ s in (0 : ℝ)..T, Real.exp (-(r * s)) * survivalFromIntensity h s * (1 : ℝ)
      = Cox.cdsAnnuity r h T := by
    simp only [mul_one, Cox.cdsAnnuity]
  have hone : ∫ s in (0 : ℝ)..T, |(1 : ℝ)| = T := by
    rw [intervalIntegral.integral_of_le hT]
    simp [hT]
  calc |cdsAnnuityGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (survivalFromIntensity h) t n
      - Cox.cdsAnnuity r h T|
      = |(∑ i ∈ Finset.range n, Real.exp (-(r * (t (i + 1) : ℝ)))
          * survivalFromIntensity h (t (i + 1) : ℝ) * ∫ s in (t i : ℝ)..(t (i + 1) : ℝ), (1 : ℝ))
        - (∫ s in (0 : ℝ)..T, Real.exp (-(r * s)) * survivalFromIntensity h s * (1 : ℝ))| := by
        rw [hsum, hint]
    _ ≤ K * δ * ∫ s in (0:ℝ)..T, |(1 : ℝ)| := key
    _ = K * δ * T := by rw [hone]

/-- **The grid losses are close to the continuous losses.** For a continuous positive hazard `h`, a
rate `r` and a horizon `T`, every `ε > 0` has a mesh bound `δ > 0` such that every grid of `[0, T]`
of mesh at most `δ` has `|cdsLossesGrid D S t n − Cox.cdsLosses r h T| ≤ ε`, with `D u = e^{−ru}`
and `S = survivalFromIntensity h`. A compact derivative bound `C > 0` and mesh `ε/C` give the
result through `abs_cdsLossesGrid_sub_le`. Negative horizons admit no grid with nonnegative
payment dates, so the statement retains arbitrary real `T`. -/
theorem exists_cdsLossesGrid_close (hh : Continuous h) (hpos : ∀ s, 0 < h s) (r T : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (t : ℕ → ℝ≥0) (n : ℕ), IsGridOfMesh t n T δ →
      |cdsLossesGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (survivalFromIntensity h) t n
        - Cox.cdsLosses r h T| ≤ ε := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (show ContinuousOn (fun z : ℝ ↦ |r| * Real.exp (-(r * z))) (Set.Icc 0 T) from
      (by fun_prop : Continuous fun z : ℝ ↦ |r| * Real.exp (-(r * z))).continuousOn)
  have hC : 0 < |K| + 1 := by positivity
  refine ⟨ε / (|K| + 1), div_pos hε hC, fun t n hgrid ↦ ?_⟩
  have hT : 0 ≤ T := hgrid.2.2.1 ▸ (t n).coe_nonneg
  refine (abs_cdsLossesGrid_sub_le hh (fun s ↦ (hpos s).le) r T _ _ hT
    (div_pos hε hC).le hgrid (fun z hz ↦ ?_)).trans_eq (mul_div_cancel₀ ε hC.ne')
  exact (le_abs_self _).trans ((hK z hz).trans
    ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one)))

/-- **The grid annuity is close to the continuous annuity**, as `exists_cdsLossesGrid_close`:
every grid of `[0, T]` of mesh at most `δ` has
`|cdsAnnuityGrid D S t n − Cox.cdsAnnuity r h T| ≤ ε`. A compact bound `C > 0` on the
kernel's absolute derivative and mesh `ε/(C*(T + 1))` give the result through
`abs_cdsAnnuityGrid_sub_le`, including `T = 0`. -/
theorem exists_cdsAnnuityGrid_close (hh : Continuous h) (r : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (t : ℕ → ℝ≥0) (n : ℕ), IsGridOfMesh t n T δ →
      |cdsAnnuityGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (survivalFromIntensity h) t n
        - Cox.cdsAnnuity r h T| ≤ ε := by
  have hS : Continuous (survivalFromIntensity h) := continuous_iff_continuousAt.2 fun _ ↦
    (hasDerivAt_survivalFromIntensity hh.locallyIntegrable hh.continuousAt).continuousAt
  have hc : Continuous fun z : ℝ ↦ |r + h z| * Real.exp (-(r * z)) * survivalFromIntensity h z :=
    ((continuous_const.add hh).abs.mul (by fun_prop)).mul hS
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hc.continuousOn
  have hC : 0 < |K| + 1 := by positivity
  have hT1 : 0 < T + 1 := by positivity
  refine ⟨ε / ((|K| + 1) * (T + 1)), div_pos hε (mul_pos hC hT1), fun t n hgrid ↦ ?_⟩
  refine (abs_cdsAnnuityGrid_sub_le hh r T _ (|K| + 1) hT hgrid (fun z hz ↦ ?_)).trans ?_
  · exact (le_abs_self _).trans ((hK z hz).trans
      ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one)))
  · calc
      (|K| + 1) * (ε / ((|K| + 1) * (T + 1))) * T = ε * T / (T + 1) := by
        field_simp
      _ ≤ ε := by rw [div_le_iff₀ hT1]; nlinarith

/-- **The grid losses converge to the continuous losses** along grids of `[0, T]` whose mesh
tends to zero: `cdsLossesGrid D S (t k) (n k) → Cox.cdsLosses r h T`, `D u = e^{−ru}`. -/
theorem tendsto_cdsLossesGrid (hh : Continuous h) (hpos : ∀ s, 0 < h s) (r T : ℝ)
    {t : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ} {δ : ℕ → ℝ} (hgrid : ∀ k, IsGridOfMesh (t k) (n k) T (δ k))
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k ↦ cdsLossesGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (survivalFromIntensity h)
      (t k) (n k)) atTop (𝓝 (Cox.cdsLosses r h T)) :=
  tendsto_of_close
      (fun t n ↦ cdsLossesGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (survivalFromIntensity h) t n)
    _ T (fun _ hε ↦ exists_cdsLossesGrid_close hh hpos r T hε) hgrid hδ

/-- **The grid annuity converges to the continuous annuity** along grids of `[0, T]` whose mesh
tends to zero: `cdsAnnuityGrid D S (t k) (n k) → Cox.cdsAnnuity r h T`. -/
theorem tendsto_cdsAnnuityGrid (hh : Continuous h) (r : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {t : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ} {δ : ℕ → ℝ} (hgrid : ∀ k, IsGridOfMesh (t k) (n k) T (δ k))
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k ↦ cdsAnnuityGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (survivalFromIntensity h)
      (t k) (n k)) atTop (𝓝 (Cox.cdsAnnuity r h T)) :=
  tendsto_of_close
      (fun t n ↦ cdsAnnuityGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (survivalFromIntensity h) t n)
    _ T (fun _ hε ↦ exists_cdsAnnuityGrid_close hh r hT hε) hgrid hδ

/-- **The grid par spread converges to the continuous fair spread** `Cox.cdsFairSpreadTV` along
grids of `(0, T]` whose mesh tends to zero: the ratio of the two limits, whose denominator
`Cox.cdsAnnuity` is positive. -/
theorem tendsto_cdsParSpreadGrid (hh : Continuous h) (hpos : ∀ s, 0 < h s) (r R : ℝ) {T : ℝ}
    (hT : 0 < T) {t : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ} {δ : ℕ → ℝ}
    (hgrid : ∀ k, IsGridOfMesh (t k) (n k) T (δ k)) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k ↦ cdsParSpreadGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (survivalFromIntensity h)
      (t k) R (n k)) atTop (𝓝 (Cox.cdsFairSpreadTV r h R T)) :=
  (((tendsto_cdsLossesGrid hh hpos r T hgrid hδ).const_mul (1 - R)).div
    (tendsto_cdsAnnuityGrid hh r hT.le hgrid hδ) (Cox.cdsAnnuity_pos hh hT).ne')

end Legs

/-! ### The contract -/

section Contract

open Cox

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {h : ℝ → ℝ}

/-- **The CDS contract converges to the continuous legs.** Under the Cox default time of a
continuous positive intensity `h` (`hdiv`: the cumulative hazard diverges), the protection buyer's
CDS on the grids `t k` of `[0, T]`, discounted at the flat rate `r` (`D u = e^{−ru}`), is worth
`(1 − R)·cdsLossesGrid − s·cdsAnnuityGrid` (`value_cdsBuyer_coxDefaultTime`), which tends to
`Cox.protectionLeg R r h T − Cox.premiumLeg s r h T` as the mesh tends to zero. The limit is a
statement about the values of `cdsProtectionAtDefault` and the matured `cdsPremiumAccount`. -/
theorem tendsto_value_cdsBuyer_coxDefaultTime (hh : Continuous h) (hpos : ∀ s, 0 < h s)
    (hdiv : Filter.Tendsto (cumHazard h) Filter.atTop Filter.atTop) {ξ : Ω → ℝ}
    (hξmeas : Measurable ξ) (hξlaw : Measure.map ξ μ = expMeasure 1) (r s R : ℝ) {T : ℝ}
    (hT : 0 ≤ T) {t : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ} {δ : ℕ → ℝ}
    (hgrid : ∀ k, IsGridOfMesh (t k) (n k) T (δ k)) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k ↦ (cdsBuyer (t k) s R (n k)).value μ (fun (u : ℝ≥0) _ ↦ Real.exp (-(r * u)))
      (defaultIndicator (coxDefaultTime h ξ))) atTop
      (𝓝 (protectionLeg R r h T - premiumLeg s r h T)) := by
  simp only [value_cdsBuyer_coxDefaultTime hh hpos hdiv hξmeas hξlaw, protectionLeg, premiumLeg]
  exact ((tendsto_cdsLossesGrid hh hpos r T hgrid hδ).const_mul (1 - R)).sub
    ((tendsto_cdsAnnuityGrid hh r hT hgrid hδ).const_mul s)

/-- The grid premium leg tends to the contract value of the continuously accrued premium
account. With flat discounting, paying the reinvested balance at maturity has the same
present value as the continuous premium stream. -/
theorem tendsto_value_cdsPremiumLeg_coxDefaultTime (hh : Continuous h) (hpos : ∀ s, 0 < h s)
    (hdiv : Filter.Tendsto (cumHazard h) Filter.atTop Filter.atTop) {ξ : Ω → ℝ}
    (hξmeas : Measurable ξ) (hξlaw : Measure.map ξ μ = expMeasure 1) (r s : ℝ) {T : ℝ≥0}
    {t : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ} {δ : ℕ → ℝ}
    (hgrid : ∀ k, IsGridOfMesh (t k) (n k) T (δ k)) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k ↦ (cdsPremiumLeg (t k) s (n k)).value μ
      (fun u _ ↦ Real.exp (-(r * u))) (defaultIndicator (coxDefaultTime h ξ))) atTop
      (𝓝 ((Contract.pay T (.obs () T)).value μ (fun u _ ↦ Real.exp (-(r * u)))
        (cdsPremiumAccount (coxDefaultTime h ξ) s r))) := by
  rw [value_cdsPremiumAccount_coxDefaultTime hh hpos hdiv hξmeas hξlaw, premiumLeg]
  simp only [value_cdsPremiumLeg (measurable_coxDefaultTime hh hpos hξmeas)
    (measureReal_coxDefaultTime_le hh hpos hdiv hξmeas hξlaw)]
  exact (tendsto_cdsAnnuityGrid hh r T.coe_nonneg hgrid hδ).const_mul s

/-- **The grid protection leg converges to the protection leg paid at the default time.** Under the
Cox default time, the values of the grid contracts `cdsProtectionLeg (t k) R (n k)`, each paying
`(1 − R)` at the end of the period in which default happens, tend to the value of the contract
`cdsProtectionAtDefault T R`, which pays `(1 − R)` at the default time itself, as the mesh of the
grids of `[0, T]` goes to zero. -/
theorem tendsto_value_cdsProtectionLeg_coxDefaultTime (hh : Continuous h) (hpos : ∀ s, 0 < h s)
    (hdiv : Filter.Tendsto (cumHazard h) Filter.atTop Filter.atTop) {ξ : Ω → ℝ}
    (hξmeas : Measurable ξ) (hξlaw : Measure.map ξ μ = expMeasure 1) (r R : ℝ) {T : ℝ≥0}
    {t : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ} {δ : ℕ → ℝ}
    (hgrid : ∀ k, IsGridOfMesh (t k) (n k) T (δ k)) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k ↦ (cdsProtectionLeg (t k) R (n k)).value μ
      (fun (u : ℝ≥0) _ ↦ Real.exp (-(r * u)))
      (defaultIndicator (coxDefaultTime h ξ))) atTop
      (𝓝 ((cdsProtectionAtDefault T R).value μ (fun (u : ℝ≥0) _ ↦ Real.exp (-(r * u)))
        (defaultIndicator (coxDefaultTime h ξ)))) := by
  rw [value_cdsProtectionAtDefault_coxDefaultTime hh hpos hdiv hξmeas hξlaw, protectionLeg]
  simp only [value_cdsProtectionLeg (measurable_coxDefaultTime hh hpos hξmeas)
    (measureReal_coxDefaultTime_le hh hpos hdiv hξmeas hξlaw)]
  exact (tendsto_cdsLossesGrid hh hpos r T hgrid hδ).const_mul (1 - R)

end Contract

end MathFinLib.Contracts
