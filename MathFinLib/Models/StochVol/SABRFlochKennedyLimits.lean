/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Models.StochVol.SABRImpliedVol

/-!
# The β → 1 and ν → 0 limits of the Le Floc'h–Kennedy SABR building blocks

Transcribed from QuantLib's `ql/termstructures/volatility/sabr.cpp`
(`SabrFlochKennedyVolatility`), the implementation of Le Floc'h & Kennedy, "Explicit SABR
Calibration through Simple Expansions" (SSRN 2467231, 2014). The SABR implied volatility
(model `dF = α̂ F^β dW₁`, `dα̂ = ν α̂ dW₂`, `dW₁ dW₂ = ρ dt`) is written in terms of two
building blocks of the strike `k`, given the forward `F`:

* the normalizing transform, in closed form `y(k) = -(F^(1-β) - k^(1-β)) / (1-β)`
  (as printed; it is the integral `∫_F^k x^(-β) dx`, an identity not proved here);
* the distance, in closed form `Dint = (1/ν) · log((√(1 + 2ρνy/α + (νy/α)²) - ρ - νy/α) / (1-ρ))`
  (as printed; it is the integral `∫_k^F dx / D(x)` with
  `D(x) = √(α² + 2αρν y(x) + ν² y(x)²) · x^β`, an identity not proved here);

with leading-order vol `ω₀(k) = log(F/k) / Dint(k)`. Both closed forms are removable
singularities on admissible SABR parameters: `y` is `0/0` at `β = 1` (the lognormal SABR) and
`Dint` is `(1/ν)·log 1 = ∞ · 0` at `ν = 0` (no vol-of-vol). This file proves the limits that
fill them:

* `tendsto_sabrFKY_beta_one` — `y(k) → -log(F/k)` as `β → 1` (`F, k > 0`);
* `tendsto_sabrFKDint_nu_zero` — `Dint → -y/α` as `ν → 0` (`ρ ≠ 1`, every `α`, `y`; at
  `α = 0` this holds only through Lean's `x/0 = 0` junk value, not as a fact about the
  closed form, which is undefined there);
* `tendsto_sabrFKOmega0_nu_zero` — hence `ω₀(k) → -α log(F/k) / y` as `ν → 0` (`y ≠ 0`), for
  any real `y`, in particular for `y = sabrFKY F k β`.

The `ν → 0` limit reuses Hagan's `x(z)` (`sabrX`, `Models/StochVol/SABRImpliedVol.lean`):
`Dint = ν⁻¹ · x(-νy/α)` (`sabrFKDint_eq_sabrX`), so the limit is the slope `x'(0) = 1`
(`hasDerivAt_sabrX_zero`) times the inner derivative `-y/α`. The transform `y` itself has no
Hagan counterpart (Hagan's `z` uses the geometric-mean approximation `(Fk)^((1-β)/2) log(F/k)`
in place of the exact integral `y`).

Two joins with Hagan's formula follow. As `β → 1`, `ω₀` tends to Hagan's lognormal-SABR
volatility with its time correction dropped (`sabrImpliedVol` at `β = 1`, `t_ex = 0`); and the
`ν → 0` limit of `ω₀`, as the strike tends to the forward, is Hagan's backbone `α/F^(1−β)`.

What is *not* formalized: the full Le Floc'h–Kennedy vol (the `ω₀` correction terms in
`log ω₀`, `D(F)`, `D(k)` and the `(k^β - F^β)/(k - F)` factor) and its limit; the derivation of
the expansion from the SABR dynamics; and how well it approximates the true SABR implied vol.
The definitions below are the closed forms as printed, so at `β = 1` / `ν = 0` they take Lean's
junk values (`x / 0 = 0`); the theorems are about the limits, not those values.

## Main definitions

* `sabrFKY`: the normalizing transform `y(k) = −(F^{1−β} − k^{1−β})/(1−β)`, as printed.
* `sabrFKDint`: the distance `Dint` as a function of `y`, as printed.
* `sabrFKOmega0`: the leading-order volatility `ω₀ = log(F/k)/Dint`.

## Main results

* `tendsto_sabrFKY_beta_one`: for `F, k > 0`, `y(k) → −log(F/k)` as `β → 1` with `β ≠ 1`.
* `sabrFKDint_eq_sabrX`: `Dint = ν⁻¹ · x(−νy/α)`, with `x` Hagan's function `sabrX`.
* `tendsto_sabrFKDint_nu_zero`: for `ρ ≠ 1`, `Dint → −y/α` as `ν → 0` with `ν ≠ 0`.
* `tendsto_sabrFKOmega0_nu_zero`: for `α ≠ 0`, `ρ ≠ 1` and `y ≠ 0`, `ω₀ → −α·log(F/k)/y` as
  `ν → 0` with `ν ≠ 0`.
* `tendsto_sabrFKOmega0_beta_one`: for `F ≠ k`, `ω₀` at `y(k)` tends to Hagan's lognormal-SABR
  volatility as `β → 1`.
* `tendsto_sabrFKOmega0_nu_zero_atm`: the limit `−α·log(F/k)/y(k)` tends to `sabrBackbone` as
  `k → F`.

## References

* [Hagan et al., *Managing smile risk*][HaganKumarLesniewskiWoodward2002]
* [F. Le Floc'h and G. Kennedy, *Explicit SABR calibration through simple
  expansions*][LeFlochKennedy2014]
* [The QuantLib contributors, *QuantLib*][QuantLib], ql/termstructures/volatility/sabr.cpp
  (SabrFlochKennedyVolatility)

## Tags

SABR model, Le Floc'h–Kennedy, implied volatility expansion, lognormal SABR, vol-of-vol limit,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open Filter Topology

/-- **Le Floc'h–Kennedy's normalizing transform**, the closed form as printed,
`y(k) = -(F^(1-β) - k^(1-β)) / (1-β)`; the identification with `∫_F^k x^(-β) dx` (`β ≠ 1`) is
not proved here. At `β = 1` the closed form is `0/0`; `tendsto_sabrFKY_beta_one` gives its limit
`-log(F/k)`. -/
noncomputable def sabrFKY (F k β : ℝ) : ℝ := -(F ^ (1 - β) - k ^ (1 - β)) / (1 - β)

/-- **Le Floc'h–Kennedy's distance** `Dint` as a function of `y = y(k)`, the closed form as
printed: `(1/ν) · log((√(1 + 2ρνy/α + (νy/α)²) - ρ - νy/α) / (1-ρ))`; the identification with
`∫_k^F dx / D(x)` is not proved here. At `ν = 0` the closed form is `(1/0) · log 1`;
`tendsto_sabrFKDint_nu_zero` gives its limit `-y/α`. -/
noncomputable def sabrFKDint (α ρ ν y : ℝ) : ℝ :=
  1 / ν * Real.log ((Real.sqrt (1 + 2 * ρ * ν / α * y + (ν / α * y) ^ 2) - ρ - ν / α * y)
    / (1 - ρ))

/-- **The leading-order Le Floc'h–Kennedy vol** `ω₀ = log(F/k) / Dint`, with `Dint` evaluated
at `y`. -/
noncomputable def sabrFKOmega0 (F k α ρ ν y : ℝ) : ℝ := Real.log (F / k) / sabrFKDint α ρ ν y

/-- **`y(k) → -log(F/k)` as `β → 1`, `β ≠ 1`** (`F, k > 0`): the `0/0` in the transform at the
lognormal SABR `β = 1` is removable. With `ε = 1 - β`, `y = (k^ε - F^ε)/ε`, the difference
quotient at `ε = 0` of `ε ↦ k^ε - F^ε`, whose derivative there is `log k - log F`. -/
theorem tendsto_sabrFKY_beta_one {F k : ℝ} (hF : 0 < F) (hk : 0 < k) :
    Tendsto (fun β ↦ sabrFKY F k β) (𝓝[≠] 1) (𝓝 (-Real.log (F / k))) := by
  have hg : HasDerivAt (fun ε : ℝ ↦ k ^ ε - F ^ ε) (Real.log k - Real.log F) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ k ^ ε) (k ^ (0 : ℝ) * Real.log k) 0 :=
      (Real.hasStrictDerivAt_const_rpow hk 0).hasDerivAt
    have h2 : HasDerivAt (fun ε : ℝ ↦ F ^ ε) (F ^ (0 : ℝ) * Real.log F) 0 :=
      (Real.hasStrictDerivAt_const_rpow hF 0).hasDerivAt
    have h := h1.sub h2
    simp only [Real.rpow_zero, one_mul] at h
    exact h
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hg
  have hmap : Tendsto (fun β : ℝ ↦ 1 - β) (𝓝[≠] 1) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have : Tendsto (fun β : ℝ ↦ 1 - β) (𝓝 1) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      exact sub_ne_zero.mpr (Ne.symm hβ)
  rw [Real.log_div hF.ne' hk.ne', neg_sub]
  refine (hslope.comp hmap).congr fun β ↦ ?_
  simp only [Function.comp_apply, zero_add, Real.rpow_zero, sub_self, sub_zero, smul_eq_mul,
    sabrFKY]
  ring

/-- **`Dint` is `ν⁻¹ · x(-νy/α)`** for Hagan's `x(z)` (`sabrX`): the two closed forms share the
same `log((√· ± z - ρ)/(1-ρ))` function, at the argument `z = -νy/α`. -/
theorem sabrFKDint_eq_sabrX (α ρ ν y : ℝ) :
    sabrFKDint α ρ ν y = ν⁻¹ * sabrX ρ (-(y / α) * ν) := by
  have hA : 1 + 2 * ρ * ν / α * y + (ν / α * y) ^ 2
      = 1 - 2 * ρ * (-(y / α) * ν) + (-(y / α) * ν) ^ 2 := by ring
  unfold sabrFKDint sabrX
  rw [one_div, hA]
  congr 3
  ring

/-- **`Dint → -y/α` as `ν → 0`, `ν ≠ 0`** (`ρ ≠ 1`, every `α`, `y`; at `α = 0` this holds
only through Lean's `x/0 = 0` junk value, not as a fact about the closed form, which is
undefined there): the `∞ · 0` in the closed form at zero vol-of-vol is removable. Via
`sabrFKDint_eq_sabrX`, `Dint` is the difference quotient at `ν = 0` of `ν ↦ x(-(y/α)ν)`,
whose derivative there is `x'(0) · (-y/α) = -y/α` (`hasDerivAt_sabrX_zero`). This is the limit
of the closed form as printed; that the closed form is `∫_k^F dx / D(x)` (so that the limit is
the integral with the `ν = 0` coefficient `D(x) = α x^β`) is not proved here. -/
theorem tendsto_sabrFKDint_nu_zero {α ρ : ℝ} (hρ : ρ ≠ 1) (y : ℝ) :
    Tendsto (fun ν ↦ sabrFKDint α ρ ν y) (𝓝[≠] 0) (𝓝 (-y / α)) := by
  have hinner : HasDerivAt (fun ν : ℝ ↦ -(y / α) * ν) (-(y / α)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-(y / α))
  have hg := HasDerivAt.comp_of_eq (h₂ := sabrX ρ) (0 : ℝ) (hasDerivAt_sabrX_zero hρ) hinner
    (by simp)
  have h0 : sabrX ρ 0 = 0 := by
    have h1ρ : (1 : ℝ) - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ)
    simp [sabrX, h1ρ]
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hg
  rw [one_mul] at hslope
  rw [neg_div]
  refine hslope.congr fun ν ↦ ?_
  simp [sabrFKDint_eq_sabrX, h0]

/-- **The leading-order vol at zero vol-of-vol**: `ω₀ → -α log(F/k) / y` as `ν → 0`, `ν ≠ 0`
(`α ≠ 0`, `ρ ≠ 1`, and any real `y ≠ 0`; `y` is a free argument of `sabrFKOmega0`, not tied to
`F`, `k` or `β`). Taking `y = sabrFKY F k β` gives the limit for the printed transform. -/
theorem tendsto_sabrFKOmega0_nu_zero {F k α ρ y : ℝ} (hα : α ≠ 0) (hρ : ρ ≠ 1) (hy : y ≠ 0) :
    Tendsto (fun ν ↦ sabrFKOmega0 F k α ρ ν y) (𝓝[≠] 0) (𝓝 (-α * Real.log (F / k) / y)) := by
  have h := tendsto_const_nhds (x := Real.log (F / k)).div (tendsto_sabrFKDint_nu_zero hρ y)
    (div_ne_zero (neg_ne_zero.mpr hy) hα)
  have e : -α * Real.log (F / k) / y = Real.log (F / k) / (-y / α) := by
    field_simp
  rw [e]
  exact h.congr fun ν ↦ rfl

/-- **At `β → 1` the leading-order vol is Hagan's lognormal-SABR volatility**: for `F, k > 0`,
`F ≠ k`, `α ≠ 0`, `ν ≠ 0` and `|ρ| < 1`, `ω₀` at `y = y(k)` tends, as `β → 1` with `β ≠ 1`, to
`sabrImpliedVol k F α 1 ρ ν 0 = α · z/x(z)` with `z = (ν/α) log(F/k)`: Hagan's formula at `β = 1`
with the time correction dropped. -/
theorem tendsto_sabrFKOmega0_beta_one {F k α ρ ν : ℝ} (hF : 0 < F) (hk : 0 < k) (hFk : F ≠ k)
    (hα : α ≠ 0) (hρ : |ρ| < 1) (hν : ν ≠ 0) :
    Tendsto (fun β ↦ sabrFKOmega0 F k α ρ ν (sabrFKY F k β)) (𝓝[≠] 1)
      (𝓝 (sabrImpliedVol k F α 1 ρ ν 0)) := by
  have hL : Real.log (F / k) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (div_pos hF hk) (by rwa [Ne, div_eq_one_iff_eq hk.ne'])
  have harg : -(-Real.log (F / k) / α) * ν = ν / α * Real.log (F / k) := by ring
  have hX : sabrX ρ (ν / α * Real.log (F / k)) ≠ 0 :=
    sabrX_ne_zero hρ (mul_ne_zero (div_ne_zero hν hα) hL)
  have hD : ContinuousAt (sabrFKDint α ρ ν) (-Real.log (F / k)) := by
    have h : sabrFKDint α ρ ν = fun y ↦ ν⁻¹ * sabrX ρ (-(y / α) * ν) :=
      funext (sabrFKDint_eq_sabrX α ρ ν)
    rw [h]
    exact continuousAt_const.mul ((differentiableAt_sabrX hρ _).continuousAt.comp
      (f := fun y ↦ -(y / α) * ν) (by fun_prop))
  have hD0 : sabrFKDint α ρ ν (-Real.log (F / k)) ≠ 0 := by
    rw [sabrFKDint_eq_sabrX, harg]
    exact mul_ne_zero (inv_ne_zero hν) hX
  have hω : ContinuousAt (fun y ↦ sabrFKOmega0 F k α ρ ν y) (-Real.log (F / k)) :=
    continuousAt_const.div hD hD0
  have hz : sabrZ k F α 1 ν = ν / α * Real.log (F / k) := by simp [sabrZ]
  have halg (X : ℝ) (hX : X ≠ 0) :
      Real.log (F / k) / (ν⁻¹ * X) = α * (ν / α * Real.log (F / k) / X) := by
    field_simp
  have hval : sabrFKOmega0 F k α ρ ν (-Real.log (F / k)) = sabrImpliedVol k F α 1 ρ ν 0 := by
    rw [sabrFKOmega0, sabrFKDint_eq_sabrX, harg, halg _ hX]
    simp [sabrImpliedVol, hz]
  rw [← hval]
  exact hω.tendsto.comp (tendsto_sabrFKY_beta_one hF hk)

/-- **At the money the zero-vol-of-vol limit is Hagan's backbone**: for `F > 0` and `β ≠ 1`, the
limit `−α · log(F/k) / y(k)` of `ω₀` as `ν → 0` (`tendsto_sabrFKOmega0_nu_zero`) tends to
`sabrBackbone F α β = α/F^(1−β)` as `k → F` with `k ≠ F`. -/
theorem tendsto_sabrFKOmega0_nu_zero_atm {F β : ℝ} (hF : 0 < F) (hβ : β ≠ 1) (α : ℝ) :
    Tendsto (fun k ↦ -α * Real.log (F / k) / sabrFKY F k β) (𝓝[≠] F)
      (𝓝 (sabrBackbone F α β)) := by
  have hg : HasDerivAt (fun k ↦ Real.log (F / k)) (-F⁻¹) F := by
    have h : HasDerivAt (fun k ↦ Real.log F - Real.log k) (-F⁻¹) F :=
      (Real.hasDerivAt_log hF.ne').const_sub _
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hF.ne'] with k hk
    exact Real.log_div hF.ne' hk
  have hy : HasDerivAt (fun k ↦ sabrFKY F k β) (F ^ (-β)) F := by
    have h := (((Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl hF.ne')).const_sub
      (F ^ (1 - β))).neg).div_const (1 - β)
    refine h.congr_deriv ?_
    rw [neg_neg, mul_div_cancel_left₀ _ (sub_ne_zero.2 hβ.symm)]
    congr 1
    ring
  have h := (hg.tendsto_slope.div hy.tendsto_slope (Real.rpow_pos_of_pos hF _).ne').const_mul (-α)
  have hlim : -α * (-F⁻¹ / F ^ (-β)) = sabrBackbone F α β := by
    rw [sabrBackbone, Real.rpow_sub hF, Real.rpow_one, Real.rpow_neg hF.le]
    field_simp
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hg0 : Real.log (F / F) = 0 := by rw [div_self hF.ne', Real.log_one]
  have hy0 : sabrFKY F F β = 0 := by rw [sabrFKY, sub_self, neg_zero, zero_div]
  rw [Pi.div_apply, slope_def_field, slope_def_field, hg0, hy0, sub_zero, sub_zero,
    div_div_div_cancel_right₀ (sub_ne_zero.2 hk), mul_div_assoc]

end MathFinLib
