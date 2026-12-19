/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Init
public import MathFin.Models.ModelFree.SVI.Parametrisation.Reduction
public import MathFin.Models.ModelFree.SVI.Parametrisation.Admissibility
public import MathFin.Models.ModelFree.SVI.Parametrisation.Derivatives
public import MathFin.Models.ModelFree.SVI.Durrleman.BlackScholesBridge
public import MathFin.Models.ModelFree.SVI.Market.SliceShape
public import MathFin.Models.ModelFree.SVI.Market.SSVI
public import MathFin.Models.ModelFree.SVI.Market.TailCondition
public import MathFin.Models.ModelFree.SVI.Market.MarketRealisation

/-!
# Natural SVI and SVI-JW: raw SVI under explicit parameter maps

The natural SVI and the SVI Jump-Wings (SVI-JW) parametrisations of Gatheral and Jacquier
(Section 3.2 and Section 3.3) are raw SVI under explicit parameter maps, and the maps carry the
admissibility and market-realisation results across.

The natural slice `naturalVariance` is the raw slice `variance (rawOfNatural χ)` at the map of
Lemma 3.1; the map is invertible (`naturalOfRaw_rawOfNatural`, `rawOfNatural_naturalOfRaw`) and
carries the polynomial positive-variance gate (`varianceGate_rawOfNatural`) and the
butterfly-free sign formula (`butterflyFreeFormula_rawOfNatural`) into natural variables, so a
natural slice satisfying its admissibility conditions is realized as a market
(`exists_market_of_naturalVarianceGate`), through `exists_market_of_butterflyFreeFormula`.

The SVI-JW parameters of a raw slice at expiry `t` (`jwOfRaw`) are the at-the-money variance and
skew and the two wing slopes and the minimum variance of (3.5): `jw_v_eq_variance_zero` and
`jw_psi_eq_slope` name the at-the-money content, and `jw_psi_eq_deriv` reads the skew off the
slice derivative. The butterfly fix of Section 5.1 (`jwFix`, the call wing `p + 2ψ` and the
minimum variance `v·4pc/(p + c)²`) maps to raw SVI at `rawOfJWFix`; the mapped slice is exactly
the SSVI slice with at-the-money total variance `vt·t` (`variance_rawOfJWFix`), it satisfies the
positive-variance gate outright (`varianceGate_rawOfJWFix`), and reading its SVI-JW parameters
back returns the fixed set (`jwOfRaw_rawOfJWFix`). With smile convexity and the right-wing slope
bound `√(vt·t)·(pt + 2ψt) < 2`, which is `b(1 + ρ) < 2` translated, the fixed slice is
realized as a market too (`exists_market_of_jwFix`).

The general inverse of (3.5) is not proved: Lemma 3.2 of the source needs `m ≠ 0` and sign
branches that are not field identities; what is proved in that direction is the round trip at
the fixed set, which is the case the fix needs.

## Main definitions

* `NatParams`: the natural parameters `(∆, µ, ρ, ω, ζ)`.
* `naturalVariance`: the natural total variance (3.2).
* `rawOfNatural`, `naturalOfRaw`: the maps of Lemma 3.1, (3.3) and (3.4).
* `naturalVarianceGate`: the polynomial positive-variance gate in natural variables.
* `JWParams`: the SVI-JW parameters `(vt, ψt, pt, ct, ṽt)`.
* `jwOfRaw`: the SVI-JW parameters of a raw slice at expiry `t` (3.5).
* `jwFix`: the butterfly fix of Section 5.1.
* `rawOfJWFix`: the raw slice the fixed SVI-JW set parametrises.

## Main results

* `variance_rawOfNatural`: the natural slice is the raw slice at the mapped parameters.
* `naturalOfRaw_rawOfNatural`, `rawOfNatural_naturalOfRaw`: the maps invert each other.
* `varianceGate_rawOfNatural`, `butterflyFreeFormula_rawOfNatural`: the gate and the
  butterfly-free conditions translate to natural variables.
* `exists_market_of_naturalVarianceGate`: an admissible natural slice is realized as a market.
* `jw_v_eq_variance_zero`, `jw_psi_eq_slope`, `jw_psi_eq_deriv`: the SVI-JW at-the-money
  variance and skew.
* `naturalVarianceGate_iff`: the natural gate, in its equivalent strict-polynomial form.
* `ssviVariance_min`: the total variance of an SSVI slice is at least `θ(1 − ρ²)`.
* `variance_rawOfJWFix`, `varianceGate_rawOfJWFix`, `jwOfRaw_rawOfJWFix`,
  `jwFix_min_variance`: the fix is the SSVI slice at `vt·t`, admissible, and round-trips
  through `jwOfRaw`.
* `exists_market_of_jwFix`: a butterfly-fixed SVI-JW set satisfying the remaining smile
  conditions is realized as a market.

## References

* [Gatheral and Jacquier, *Arbitrage-free SVI volatility surfaces*][GatheralJacquier2014],
  §3.2, §3.3, §5.1

## Tags

natural SVI, SVI-JW, jump wings, reparametrisation, SSVI, raw SVI, butterfly fix,
MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory MathFin.Contracts Set

namespace MathFin
namespace SVI

/-! ### The natural parametrisation -/

/-- The five natural SVI parameters `(∆, µ, ρ, ω, ζ)` of (3.2), with no sign conditions built
in: `ω ≥ 0`, `ρ² < 1` and `ζ > 0` are hypotheses of the theorems, not fields. -/
structure NatParams where
  /-- The vertical shift `∆`. -/
  delta : ℝ
  /-- The horizontal shift `µ`. -/
  mu : ℝ
  /-- The correlation `ρ`. -/
  rho : ℝ
  /-- The variance scale `ω` (the at-the-money total variance when `∆ = µ = 0`). -/
  omega : ℝ
  /-- The skew scale `ζ`. -/
  zeta : ℝ

/-- The natural SVI total variance of (3.2) at log-moneyness `k`:
`∆ + (ω/2)(1 + ζρ(k − µ) + √((ζ(k − µ) + ρ)² + (1 − ρ²)))`. -/
noncomputable def naturalVariance (χ : NatParams) (k : ℝ) : ℝ :=
  χ.delta + χ.omega / 2 *
    (1 + χ.zeta * χ.rho * (k - χ.mu) +
      Real.sqrt ((χ.zeta * (k - χ.mu) + χ.rho) ^ 2 + (1 - χ.rho ^ 2)))

/-- The raw parameters of a natural slice, Lemma 3.1 (3.3):
`(∆ + (ω/2)(1 − ρ²), ωζ/2, ρ, µ − ρ/ζ, √(1 − ρ²)/ζ)`. Junk at `ζ = 0`. -/
noncomputable def rawOfNatural (χ : NatParams) : Params :=
  { a := χ.delta + χ.omega / 2 * (1 - χ.rho ^ 2)
    b := χ.omega * χ.zeta / 2
    rho := χ.rho
    m := χ.mu - χ.rho / χ.zeta
    sigma := Real.sqrt (1 - χ.rho ^ 2) / χ.zeta }

/-- The natural parameters of a raw slice, Lemma 3.1 (3.4) with `ω = 2bσ/√(1 − ρ²)` and
`ζ = √(1 − ρ²)/σ` substituted: `(a − bσ√(1 − ρ²), m + ρσ/√(1 − ρ²), ρ, 2bσ/√(1 − ρ²),
√(1 − ρ²)/σ)`. Junk at `σ = 0` and at `ρ² = 1`. -/
noncomputable def naturalOfRaw (q : Params) : NatParams :=
  { delta := q.a - q.b * q.sigma * Real.sqrt (1 - q.rho ^ 2)
    mu := q.m + q.rho * q.sigma / Real.sqrt (1 - q.rho ^ 2)
    rho := q.rho
    omega := 2 * q.b * q.sigma / Real.sqrt (1 - q.rho ^ 2)
    zeta := Real.sqrt (1 - q.rho ^ 2) / q.sigma }

/-- **The natural slice is the raw slice at the mapped parameters.** For `ζ > 0` and `ρ² ≤ 1`,
the raw SVI variance at `rawOfNatural χ` is the natural total variance (3.2) at every
log-moneyness: the square root factorises as
`√((ζ(k − µ) + ρ)² + (1 − ρ²)) = ζ·√((k − m)² + σ²)`, since
`(k − µ + ρ/ζ)² + (1 − ρ²)/ζ² = ((ζ(k − µ) + ρ)² + (1 − ρ²))/ζ²`. -/
theorem variance_rawOfNatural {χ : NatParams} (hζ : 0 < χ.zeta) (hρ : χ.rho ^ 2 ≤ 1) (k : ℝ) :
    variance (rawOfNatural χ) k = naturalVariance χ k := by
  have hζ0 : χ.zeta ≠ 0 := ne_of_gt hζ
  have hsq : (Real.sqrt (1 - χ.rho ^ 2)) ^ 2 = 1 - χ.rho ^ 2 := Real.sq_sqrt (sub_nonneg.2 hρ)
  have hden : 0 ≤ χ.zeta ^ 2 := sq_nonneg _
  have heq : (k - (χ.mu - χ.rho / χ.zeta)) ^ 2 +
      (Real.sqrt (1 - χ.rho ^ 2) / χ.zeta) ^ 2 =
      ((χ.zeta * (k - χ.mu) + χ.rho) ^ 2 + (1 - χ.rho ^ 2)) / χ.zeta ^ 2 := by
    rw [div_pow, hsq]
    field_simp [hζ0]
    ring
  have hrad : Real.sqrt ((k - (χ.mu - χ.rho / χ.zeta)) ^ 2 +
      (Real.sqrt (1 - χ.rho ^ 2) / χ.zeta) ^ 2) =
      Real.sqrt ((χ.zeta * (k - χ.mu) + χ.rho) ^ 2 + (1 - χ.rho ^ 2)) / χ.zeta := by
    rw [heq, Real.sqrt_div' _ hden, Real.sqrt_sq hζ.le]
  have hrad2 : Real.sqrt ((χ.zeta * (k - χ.mu) + χ.rho) ^ 2 + (1 - χ.rho ^ 2)) =
      χ.zeta * Real.sqrt ((k - (χ.mu - χ.rho / χ.zeta)) ^ 2 +
        (Real.sqrt (1 - χ.rho ^ 2) / χ.zeta) ^ 2) := by
    rw [hrad]
    field_simp [hζ0]
  simp only [variance, rawOfNatural, naturalVariance]
  rw [hrad2]
  have hkey : χ.omega * χ.zeta / 2 *
      (χ.rho * (k - (χ.mu - χ.rho / χ.zeta)) +
        Real.sqrt ((k - (χ.mu - χ.rho / χ.zeta)) ^ 2 +
          (Real.sqrt (1 - χ.rho ^ 2) / χ.zeta) ^ 2)) =
      χ.omega * χ.rho * χ.zeta * (k - χ.mu) / 2 + χ.omega * χ.rho ^ 2 / 2 +
        χ.omega * χ.zeta / 2 * Real.sqrt ((k - (χ.mu - χ.rho / χ.zeta)) ^ 2 +
          (Real.sqrt (1 - χ.rho ^ 2) / χ.zeta) ^ 2) := by
    field_simp [hζ0]
    ring
  rw [hkey]
  ring

/-- The maps of Lemma 3.1 invert each other, natural to raw: for `ρ² < 1` and `ζ ≠ 0`,
(3.4) at (3.3) returns the natural parameters. -/
theorem naturalOfRaw_rawOfNatural {χ : NatParams} (hρ : χ.rho ^ 2 < 1) (hζ : χ.zeta ≠ 0) :
    naturalOfRaw (rawOfNatural χ) = χ := by
  rcases χ with ⟨d, mu0, rho0, omega0, zeta0⟩
  have hr1 : rho0 ^ 2 < 1 := hρ
  have hz1 : zeta0 ≠ 0 := hζ
  have hs : Real.sqrt (1 - rho0 ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (sub_pos.2 hr1))
  have hsq : (Real.sqrt (1 - rho0 ^ 2)) ^ 2 = 1 - rho0 ^ 2 :=
    Real.sq_sqrt (sub_nonneg.2 (le_of_lt hr1))
  have hsqin : Real.sqrt ((1 - rho0 ^ 2) ^ 2) = 1 - rho0 ^ 2 :=
    Real.sqrt_sq (sub_nonneg.2 (le_of_lt hr1))
  have hmul : Real.sqrt (1 - rho0 ^ 2) * Real.sqrt (1 - rho0 ^ 2) = 1 - rho0 ^ 2 :=
    Real.mul_self_sqrt (sub_nonneg.2 (le_of_lt hr1))
  simp only [naturalOfRaw, rawOfNatural]
  rw [NatParams.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hsq, hsqin, hmul, hz1]; simp only [hsq]; ring
  · field_simp [hsq, hsqin, hmul, hs, hz1]; ring
  · rfl
  · field_simp [hsq, hsqin, hmul, hs, hz1]
  · field_simp [hsq, hsqin, hmul, hs, hz1]

/-- The maps of Lemma 3.1 invert each other, raw to natural: for `σ > 0` and `ρ² < 1`,
(3.3) at (3.4) returns the raw parameters. -/
theorem rawOfNatural_naturalOfRaw {q : Params} (hσ : 0 < q.sigma) (hρ : q.rho ^ 2 < 1) :
    rawOfNatural (naturalOfRaw q) = q := by
  rcases q with ⟨a0, b0, rho0, m0, s0⟩
  have hs1 : 0 < s0 := hσ
  have hr1 : rho0 ^ 2 < 1 := hρ
  have hs : Real.sqrt (1 - rho0 ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (sub_pos.2 hr1))
  have hsq : (Real.sqrt (1 - rho0 ^ 2)) ^ 2 = 1 - rho0 ^ 2 :=
    Real.sq_sqrt (sub_nonneg.2 (le_of_lt hr1))
  have hsqin : Real.sqrt ((1 - rho0 ^ 2) ^ 2) = 1 - rho0 ^ 2 :=
    Real.sqrt_sq (sub_nonneg.2 (le_of_lt hr1))
  have hmul : Real.sqrt (1 - rho0 ^ 2) * Real.sqrt (1 - rho0 ^ 2) = 1 - rho0 ^ 2 :=
    Real.mul_self_sqrt (sub_nonneg.2 (le_of_lt hr1))
  simp only [naturalOfRaw, rawOfNatural]
  rw [Params.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hsq, hsqin, hmul, hs, hs1.ne']
    linear_combination -(b0 * s0) * hmul
  · field_simp [hsq, hsqin, hmul, hs, hs1.ne']
  · rfl
  · field_simp [hsq, hsqin, hmul, hs, hs1.ne']; ring
  · field_simp [hsq, hsqin, hmul, hs, hs1.ne']

/-- The natural-variable positive-variance gate: the polynomial gate `varianceGate` of the
mapped slice, in the natural parameters. With `a = ∆ + (ω/2)(1 − ρ²)` and `b = ωζ/2`, the
condition `a² < b²σ²(1 − ρ²)` of `varianceGate` reads `a² < ((ω/2)(1 − ρ²))²`, and `b = 0`
reads `ω = 0`. Junk at `ζ = 0`. -/
def naturalVarianceGate (χ : NatParams) : Prop :=
  (χ.omega = 0 ∧ 0 < χ.delta + χ.omega / 2 * (1 - χ.rho ^ 2)) ∨
    (0 < χ.omega ∧ (0 ≤ χ.delta + χ.omega / 2 * (1 - χ.rho ^ 2) ∨
      (χ.delta + χ.omega / 2 * (1 - χ.rho ^ 2)) ^ 2 <
        (χ.omega / 2 * (1 - χ.rho ^ 2)) ^ 2))

/-- Each disjunct of the gate pins the sign of `ω`, so the public translation lemmas need no
separate `0 ≤ ω` hypothesis. -/
private theorem omega_nonneg_of_naturalVarianceGate {χ : NatParams}
    (hg : naturalVarianceGate χ) : 0 ≤ χ.omega := by
  rcases hg with ⟨hω, -⟩ | ⟨hω, -⟩
  · exact le_of_eq hω.symm
  · exact le_of_lt hω

private theorem naturalVarianceGate_iff_varianceGate {χ : NatParams} (hρ : χ.rho ^ 2 < 1)
    (hζ : 0 < χ.zeta) :
    naturalVarianceGate χ ↔ varianceGate (rawOfNatural χ) := by
  have hsq : (Real.sqrt (1 - χ.rho ^ 2)) ^ 2 = 1 - χ.rho ^ 2 :=
    Real.sq_sqrt (sub_nonneg.2 (le_of_lt hρ))
  have hpow : (χ.omega * χ.zeta / 2) ^ 2 * (Real.sqrt (1 - χ.rho ^ 2) / χ.zeta) ^ 2 *
      (1 - χ.rho ^ 2) = (χ.omega / 2 * (1 - χ.rho ^ 2)) ^ 2 := by
    simp only [div_pow, hsq]
    field_simp [ne_of_gt hζ]
  have hω0f : χ.omega * χ.zeta / 2 = 0 → χ.omega = 0 := by
    intro h
    have h2 : χ.omega * χ.zeta = 2 * (χ.omega * χ.zeta / 2) := by ring
    rw [h] at h2
    rcases mul_eq_zero.mp (by linarith : χ.omega * χ.zeta = 0) with h0 | h0
    · exact h0
    · exact absurd h0 (ne_of_gt hζ)
  have hω0b : χ.omega = 0 → χ.omega * χ.zeta / 2 = 0 := by
    intro h
    rw [h]
    norm_num
  simp only [naturalVarianceGate, varianceGate, rawOfNatural]
  constructor
  · rintro (⟨hω, ha⟩ | ⟨hω, ha⟩)
    · exact Or.inl ⟨hω0b hω, ha⟩
    · refine Or.inr ⟨div_pos (mul_pos hω hζ) (by norm_num), ?_⟩
      rcases ha with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [hpow]; exact h)
  · rintro (⟨hb, ha⟩ | ⟨hb, ha⟩)
    · exact Or.inl ⟨hω0f hb, ha⟩
    · refine Or.inr ⟨?_, ?_⟩
      · have hprod : χ.omega * χ.zeta = 2 * (χ.omega * χ.zeta / 2) := by ring
        have h4 : 0 < 2 * (χ.omega * χ.zeta / 2) := by linarith
        have h3 : 0 < χ.omega * χ.zeta := by rw [hprod]; linarith
        by_contra hle
        have h5 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hle) (le_of_lt hζ)
        rw [hprod] at h5
        linarith
      · rcases ha with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [← hpow]; exact h)

/-- The natural-variable gate is positive variance everywhere: for `ζ > 0`, `ρ² < 1` and
`ω ≥ 0`, `naturalVarianceGate χ` holds iff the natural total variance is positive at every
log-moneyness, by `varianceGate_iff` at the mapped parameters. -/
theorem naturalVarianceGate_iff {χ : NatParams} (hζ : 0 < χ.zeta) (hρ : χ.rho ^ 2 < 1)
    (hω : 0 ≤ χ.omega) :
    naturalVarianceGate χ ↔ ∀ k : ℝ, 0 < naturalVariance χ k := by
  have hconv : (∀ k : ℝ, 0 < variance (rawOfNatural χ) k) ↔
      (∀ k : ℝ, 0 < naturalVariance χ k) := by
    constructor
    · intro hh k
      rw [← variance_rawOfNatural hζ (le_of_lt hρ)]
      exact hh k
    · intro hh k
      rw [variance_rawOfNatural hζ (le_of_lt hρ)]
      exact hh k
  rw [naturalVarianceGate_iff_varianceGate hρ hζ, varianceGate_iff _
    (div_pos (Real.sqrt_pos.mpr (sub_pos.2 hρ)) hζ)
    (div_nonneg (mul_nonneg hω hζ.le) (by norm_num))
    (sub_nonneg.2 (le_of_lt hρ))]
  exact hconv

/-- The polynomial gate translates to natural variables: for `ζ > 0` and `ρ² < 1`,
`varianceGate` at `rawOfNatural χ` is `naturalVarianceGate χ` (whose disjuncts pin `ω ≥ 0`
themselves). -/
theorem varianceGate_rawOfNatural {χ : NatParams} (hζ : 0 < χ.zeta) (hρ : χ.rho ^ 2 < 1) :
    varianceGate (rawOfNatural χ) ↔ naturalVarianceGate χ := by
  constructor
  · intro h
    exact (naturalVarianceGate_iff_varianceGate hρ hζ).2 h
  · intro h
    have hω := omega_nonneg_of_naturalVarianceGate h
    refine (varianceGate_iff (rawOfNatural χ)
      (div_pos (Real.sqrt_pos.mpr (sub_pos.2 hρ)) hζ)
      (div_nonneg (mul_nonneg hω hζ.le) (by norm_num))
      (sub_nonneg.2 (le_of_lt hρ))).2 (fun k ↦ ?_)
    rw [variance_rawOfNatural hζ (le_of_lt hρ)]
    exact (naturalVarianceGate_iff hζ hρ hω).1 h k

/-- The right-wing slope of the mapped slice, in natural parameters:
`b(1 + ρ) = ωζ(1 + ρ)/2`. -/
private theorem tail_rawOfNatural (χ : NatParams) :
    (rawOfNatural χ).b * (1 + (rawOfNatural χ).rho) =
      χ.omega * χ.zeta * (1 + χ.rho) / 2 := by
  simp only [rawOfNatural]
  ring

/-- **The butterfly-free conditions translate to natural variables.** For `ζ > 0` and `ρ² < 1`,
`butterflyFreeFormula` holds at `rawOfNatural χ` iff the natural slice satisfies its own
admissibility conditions: the natural-variable gate, smile convexity in the strike, and the
right-wing slope bound `ωζ(1 + ρ)/2 < 2`, which is `b(1 + ρ) < 2` at `b = ωζ/2`. -/
theorem butterflyFreeFormula_rawOfNatural {χ : NatParams} (hζ : 0 < χ.zeta)
    (hρ : χ.rho ^ 2 < 1) :
    butterflyFreeFormula.eval (rawOfNatural χ) = true ↔
      naturalVarianceGate χ ∧ ConvexOn ℝ (Ioi 0) (bsSmile (rawOfNatural χ)) ∧
        χ.omega * χ.zeta * (1 + χ.rho) / 2 < 2 := by
  rw [butterflyFreeFormula_eval, tail_rawOfNatural]
  constructor
  · rintro ⟨⟨-, hb, hr, hw, hc⟩, htail⟩
    exact ⟨(naturalVarianceGate_iff_varianceGate hρ hζ).2
      ((varianceGate_iff _
        (div_pos (Real.sqrt_pos.mpr (sub_pos.2 hρ)) hζ) hb hr).2 hw), hc, htail⟩
  · rintro ⟨hg, hc, htail⟩
    have hω := omega_nonneg_of_naturalVarianceGate hg
    refine ⟨⟨div_nonneg (Real.sqrt_nonneg _) hζ.le,
      div_nonneg (mul_nonneg hω hζ.le) (by norm_num),
      sub_nonneg.2 (le_of_lt hρ), fun k ↦ ?_, hc⟩, htail⟩
    rw [variance_rawOfNatural hζ (le_of_lt hρ)]
    exact (naturalVarianceGate_iff hζ hρ hω).1 hg k

/-- **A natural SVI slice satisfying its admissibility conditions is realized as a market.**
If the natural parameters satisfy `ζ > 0` and `ρ² < 1`, the natural-variable gate, the smile
is convex in the strike, and the right-wing slope bound `ωζ(1 + ρ)/2 < 2` holds, then there is
a market with unit numéraire, a nonnegative asset of forward one at maturity one and
a pricing measure, whose call at every strike `k > 0` is worth the mapped slice's smile
`bsSmile (rawOfNatural χ) k`: the translated conditions make `butterflyFreeFormula` hold, and
`exists_market_of_butterflyFreeFormula` realizes the slice. -/
theorem exists_market_of_naturalVarianceGate {χ : NatParams} (hζ : 0 < χ.zeta)
    (hρ : χ.rho ^ 2 < 1) (hg : naturalVarianceGate χ)
    (hc : ConvexOn ℝ (Ioi 0) (bsSmile (rawOfNatural χ)))
    (htail : χ.omega * χ.zeta * (1 + χ.rho) / 2 < 2) :
    ∃ (M : Market Unit ℝ) (Q : Measure ℝ), (∀ t ω, M.numeraire t ω = 1) ∧
      (∀ ω, 0 ≤ M.asset () 1 ω) ∧ M.IsPricingMeasure 1 Q ∧
      M.price Q (.pay 1 (.obs () 1)) = 1 ∧
      ∀ k > 0, M.price Q (europeanCall k 1) = bsSmile (rawOfNatural χ) k := by
    refine exists_market_of_butterflyFreeFormula ?_
    exact (butterflyFreeFormula_rawOfNatural hζ hρ).2 ⟨hg, hc, htail⟩

/-! ### The SVI Jump-Wings parametrisation -/

/-- The five SVI-JW parameters `(vt, ψt, pt, ct, ṽt)` of a slice at expiry `t > 0`
(Section 3.3): the at-the-money implied variance, the at-the-money skew, the two wing slopes
and the minimum implied variance. -/
structure JWParams where
  /-- The at-the-money implied variance `vt`. -/
  v : ℝ
  /-- The at-the-money skew `ψt`. -/
  psi : ℝ
  /-- The put-wing slope `pt`. -/
  p : ℝ
  /-- The call-wing slope `ct`. -/
  c : ℝ
  /-- The minimum implied variance `ṽt`. -/
  vMin : ℝ

/-- The SVI-JW parameters of a raw slice at expiry `t`, (3.5): `vt = w(0)/t`,
`ψt = w′(0)/(2√w(0))`, `pt = b(1 − ρ)/√w(0)`, `ct = b(1 + ρ)/√w(0)` and
`ṽt = (a + bσ√(1 − ρ²))/t`, with `w(0) = variance q 0` and `w′(0) = slope q 0`. The divisions
are junk where `variance q 0 = 0` or `t = 0`; the theorems carry the positivity they need. -/
noncomputable def jwOfRaw (q : Params) (t : ℝ) : JWParams :=
  { v := variance q 0 / t
    psi := slope q 0 / (2 * Real.sqrt (variance q 0))
    p := q.b * (1 - q.rho) / Real.sqrt (variance q 0)
    c := q.b * (1 + q.rho) / Real.sqrt (variance q 0)
    vMin := (q.a + q.b * q.sigma * Real.sqrt (1 - q.rho ^ 2)) / t }

/-- **The SVI-JW variance is the at-the-money total variance over the expiry**: `vt · t` is the
total variance of the slice at the money, the first line of (3.5). -/
theorem jw_v_eq_variance_zero (q : Params) (t : ℝ) (ht : 0 < t) :
    (jwOfRaw q t).v * t = variance q 0 :=
  div_mul_cancel₀ _ (ne_of_gt ht)

/-- **The SVI-JW skew is the at-the-money total-variance slope over twice the square root of
the at-the-money total variance**, the second line of (3.5). -/
theorem jw_psi_eq_slope (q : Params) (t : ℝ) (hw : 0 < variance q 0) :
    (jwOfRaw q t).psi * 2 * Real.sqrt (variance q 0) = slope q 0 := by
  simp only [jwOfRaw]
  rw [mul_assoc]
  exact div_mul_cancel₀ _
    (ne_of_gt (mul_pos (by norm_num : (0:ℝ) < 2) (Real.sqrt_pos.mpr hw)))

/-- The SVI-JW skew read off the slice derivative: for `σ > 0`, `ψt` is the derivative of the
total variance at the money over `2√w(0)`, by `deriv_variance`. -/
theorem jw_psi_eq_deriv (q : Params) (hs : 0 < q.sigma) (t : ℝ) :
    (jwOfRaw q t).psi = deriv (variance q) 0 / (2 * Real.sqrt (variance q 0)) := by
  simp only [jwOfRaw]
  rw [← deriv_variance q hs]

/-- **The butterfly fix of Section 5.1**: keep the at-the-money variance, skew and put wing,
and set the call wing to `pt + 2ψt` and the minimum variance to
`vt·4pt·c′t/(pt + c′t)²`. Junk at `pt + ψt = 0`. -/
noncomputable def jwFix (χ : JWParams) : JWParams :=
  JWParams.mk χ.v χ.psi χ.p (χ.p + 2 * χ.psi)
    (χ.v * (4 * χ.p * (χ.p + 2 * χ.psi)) / (χ.p + (χ.p + 2 * χ.psi)) ^ 2)

/-- The minimum variance of the fix, in terms of the mapped correlation `ψt/(pt + ψt)`:
`ṽ′t = vt(1 − ρ²)`. Junk at `pt + ψt = 0`. -/
theorem jwFix_min_variance {χ : JWParams} (hb : χ.p + χ.psi ≠ 0) :
    (jwFix χ).vMin = χ.v * (1 - (χ.psi / (χ.p + χ.psi)) ^ 2) := by
  have hfix : (jwFix χ).vMin =
      χ.v * (4 * χ.p * (χ.p + 2 * χ.psi)) / (χ.p + (χ.p + 2 * χ.psi)) ^ 2 := rfl
  have hD0 : χ.p + (χ.p + 2 * χ.psi) ≠ 0 := by
    have h2 : χ.p + (χ.p + 2 * χ.psi) = 2 * (χ.p + χ.psi) := by ring
    rw [h2]
    exact mul_ne_zero (by norm_num) hb
  rw [hfix]
  field_simp [hD0]
  ring

/-- The natural slice at `(∆, µ) = (0, 0)` is the SSVI slice: with `ω = θ` and `ζ = φ`, the
raw parameters (3.3) are `a = θ(1 − ρ²)/2`, `b = θφ/2`, `m = −ρ/φ`, `σ = √(1 − ρ²)/φ`, exactly
`ssviParams θ φ ρ`. -/
private theorem rawOfNatural_ssviParams (θ φ ρ : ℝ) :
    rawOfNatural { delta := 0, mu := 0, rho := ρ, omega := θ, zeta := φ } =
      ssviParams θ φ ρ := by
  simp only [rawOfNatural, ssviParams]
  rw [Params.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ring
  · rfl
  · rfl
  · ring
  · rfl

/-- The raw slice the fixed SVI-JW set parametrises: the SSVI slice with at-the-money total
variance `vt·t`, skew scale `2(pt + ψt)/√(vt·t)` and correlation `ψt/(pt + ψt)`, in natural form
(`rawOfNatural` at `(∆, µ) = (0, 0)`, which is `ssviParams`). Junk at `vt ≤ 0` and
`pt + ψt = 0`. -/
noncomputable def rawOfJWFix (χ : JWParams) (t : ℝ) : Params :=
  rawOfNatural
    { delta := 0, mu := 0, rho := χ.psi / (χ.p + χ.psi), omega := χ.v * t,
      zeta := 2 * (χ.p + χ.psi) / Real.sqrt (χ.v * t) }

/-- The fixed SVI-JW set and the raw slice of `rawOfJWFix`, as SSVI parameters. -/
private theorem rawOfJWFix_eq_ssviParams {χ : JWParams} (t : ℝ) :
    rawOfJWFix χ t =
      ssviParams (χ.v * t) (2 * (χ.p + χ.psi) / Real.sqrt (χ.v * t))
        (χ.psi / (χ.p + χ.psi)) := by
  simp only [rawOfJWFix, rawOfNatural_ssviParams]

/-- **The fixed SVI-JW set parametrises exactly the SSVI slice** at at-the-money total
variance `vt·t`: for `vt > 0`, `pt + ψt > 0` and `ψt² < (pt + ψt)²`, the raw slice
`rawOfJWFix χ t` has the total variance
`ssviVariance (vt·t) (2(pt + ψt)/√(vt·t)) (ψt/(pt + ψt))` at every log-moneyness, by the map
identity at `(∆, µ) = (0, 0)`. -/
theorem variance_rawOfJWFix {χ : JWParams} (t : ℝ) (ht : 0 < t) (hv : 0 < χ.v)
    (hb : 0 < χ.p + χ.psi) (hρ : χ.psi ^ 2 < (χ.p + χ.psi) ^ 2) (k : ℝ) :
    variance (rawOfJWFix χ t) k =
      ssviVariance (χ.v * t) (2 * (χ.p + χ.psi) / Real.sqrt (χ.v * t))
        (χ.psi / (χ.p + χ.psi)) k := by
  have hθ : 0 < χ.v * t := mul_pos hv ht
  have hpsq : 0 < (χ.p + χ.psi) ^ 2 := pow_pos hb 2
  have hrle : (χ.psi / (χ.p + χ.psi)) ^ 2 ≤ 1 := by
    rw [div_pow]
    exact (div_le_one hpsq).2 (le_of_lt hρ)
  have hζ : 0 < 2 * (χ.p + χ.psi) / Real.sqrt (χ.v * t) :=
    div_pos (by linarith) (Real.sqrt_pos.mpr hθ)
  rw [rawOfJWFix_eq_ssviParams, ← ssviVariance_eq_variance hζ hrle]

/-- The at-the-money variance of an SSVI slice is `θ`. -/
private theorem variance_zero_ssviParams {θ φ ρ : ℝ} (hφ : 0 < φ) (hρ : ρ ^ 2 ≤ 1) :
    variance (ssviParams θ φ ρ) 0 = θ := by
  have hsq : (Real.sqrt (1 - ρ ^ 2)) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (sub_nonneg.2 hρ)
  have hsum : (0 - -ρ / φ) ^ 2 + (Real.sqrt (1 - ρ ^ 2) / φ) ^ 2 = 1 / φ ^ 2 := by
    rw [div_pow, hsq]
    field_simp [ne_of_gt hφ]
    ring
  simp only [variance, ssviParams]
  rw [hsum, Real.sqrt_div' 1 (sq_nonneg φ), Real.sqrt_sq hφ.le]
  simp only [Real.sqrt_one]
  field_simp [ne_of_gt hφ]
  ring

/-- The at-the-money slope of an SSVI slice is `θφρ`. -/
private theorem slope_zero_ssviParams {θ φ ρ : ℝ} (hφ : 0 < φ) (hρ : ρ ^ 2 ≤ 1) :
    slope (ssviParams θ φ ρ) 0 = θ * φ * ρ := by
  have hsq : (Real.sqrt (1 - ρ ^ 2)) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (sub_nonneg.2 hρ)
  have hsum : (0 - -ρ / φ) ^ 2 + (Real.sqrt (1 - ρ ^ 2) / φ) ^ 2 = 1 / φ ^ 2 := by
    rw [div_pow, hsq]
    field_simp [ne_of_gt hφ]
    ring
  simp only [slope, ssviParams]
  rw [hsum, Real.sqrt_div' 1 (sq_nonneg φ), Real.sqrt_sq hφ.le]
  simp only [Real.sqrt_one]
  field_simp [ne_of_gt hφ]
  ring

/-- **The minimum total variance of an SSVI slice is at least `θ(1 − ρ²)`**: the wing terms of
`variance_ge` sum to half of it, so the slice never dips below `θ(1 − ρ²)`. -/
theorem ssviVariance_min {θ φ ρ : ℝ} (hθ : 0 ≤ θ) (hφ : 0 < φ) (hρ : ρ ^ 2 ≤ 1) (k : ℝ) :
    θ * (1 - ρ ^ 2) ≤ ssviVariance θ φ ρ k := by
  have hmul : Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - ρ ^ 2) = 1 - ρ ^ 2 :=
    Real.mul_self_sqrt (sub_nonneg.2 hρ)
  have hnumL : θ * (1 - ρ ^ 2) / 2 + θ * φ / 2 * (Real.sqrt (1 - ρ ^ 2) / φ) *
      Real.sqrt (1 - ρ ^ 2) = θ * (1 - ρ ^ 2) := by
    rw [mul_assoc (θ * φ / 2) (Real.sqrt (1 - ρ ^ 2) / φ) (Real.sqrt (1 - ρ ^ 2)),
      div_mul_eq_mul_div (a := Real.sqrt (1 - ρ ^ 2)) (b := φ) (c := Real.sqrt (1 - ρ ^ 2)),
      hmul]
    field_simp [ne_of_gt hφ]
    ring
  have hmin := variance_ge (ssviParams θ φ ρ)
    (div_nonneg (mul_nonneg hθ hφ.le) (by norm_num))
    (div_nonneg (Real.sqrt_nonneg _) hφ.le) hρ k
  rw [ssviVariance_eq_variance hφ hρ] at hmin
  simp only [ssviParams] at hmin
  rw [← mul_assoc (θ * φ / 2) (Real.sqrt (1 - ρ ^ 2) / φ) (Real.sqrt (1 - ρ ^ 2)), hnumL] at hmin
  exact hmin

/-- **The butterfly fix produces an admissible slice**: for `vt > 0`, `pt + ψt > 0` and
`ψt² < (pt + ψt)²`, the mapped raw parameters satisfy the polynomial positive-variance gate
`varianceGate` outright, so the fixed slice has positive total variance at every log-strike
(`varianceGate_iff`). -/
theorem varianceGate_rawOfJWFix {χ : JWParams} (t : ℝ) (ht : 0 < t) (hv : 0 < χ.v)
    (hb : 0 < χ.p + χ.psi) (hρ : χ.psi ^ 2 < (χ.p + χ.psi) ^ 2) :
    varianceGate (rawOfJWFix χ t) := by
  have hθ : 0 < χ.v * t := mul_pos hv ht
  have hφ : 0 < 2 * (χ.p + χ.psi) / Real.sqrt (χ.v * t) :=
    div_pos (by linarith) (Real.sqrt_pos.mpr hθ)
  have hpsq : 0 < (χ.p + χ.psi) ^ 2 := pow_pos hb 2
  have hr1 : (χ.psi / (χ.p + χ.psi)) ^ 2 < 1 := by
    rw [div_pow]
    exact (div_lt_one hpsq).2 hρ
  have hrle := le_of_lt hr1
  refine (varianceGate_iff _
    (div_pos (Real.sqrt_pos.mpr (sub_pos.2 hr1)) hφ)
    (div_nonneg (mul_nonneg (le_of_lt hθ) (le_of_lt hφ)) (by norm_num))
    (sub_nonneg.2 hrle)).2 ?_
  intro k
  rw [variance_rawOfJWFix t ht hv hb hρ]
  exact lt_of_lt_of_le (mul_pos hθ (sub_pos.2 hr1))
    (ssviVariance_min (le_of_lt hθ) hφ hrle k)

/-- **Reading the SVI-JW parameters of the fixed slice back returns the fixed set**: for
`t > 0`, `vt > 0`, `pt + ψt > 0` and `ψt² < (pt + ψt)²`, `jwOfRaw (rawOfJWFix χ t) t = jwFix χ`.
With `variance_rawOfJWFix` this makes the Section 5.1 fix a reparametrisation round trip: the
call wing `pt + 2ψt` and the minimum variance `vt(1 − ρ²)` are exactly the call wing and
minimum variance of the SSVI slice the fix lands on. -/
theorem jwOfRaw_rawOfJWFix {χ : JWParams} (t : ℝ) (ht : 0 < t) (hv : 0 < χ.v)
    (hb : 0 < χ.p + χ.psi) (hρ : χ.psi ^ 2 < (χ.p + χ.psi) ^ 2) :
    jwOfRaw (rawOfJWFix χ t) t = jwFix χ := by
  have hθ : 0 < χ.v * t := mul_pos hv ht
  have hφ : 0 < 2 * (χ.p + χ.psi) / Real.sqrt (χ.v * t) :=
    div_pos (by linarith) (Real.sqrt_pos.mpr hθ)
  have hpsq : 0 < (χ.p + χ.psi) ^ 2 := pow_pos hb 2
  have hrle : (χ.psi / (χ.p + χ.psi)) ^ 2 ≤ 1 := by
    rw [div_pow]
    exact (div_le_one hpsq).2 (le_of_lt hρ)
  have hbne := ne_of_gt hb
  have htne := ne_of_gt ht
  have hsqt : Real.sqrt (χ.v * t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hθ)
  have hθm : χ.v * t = Real.sqrt (χ.v * t) * Real.sqrt (χ.v * t) :=
    (Real.mul_self_sqrt (le_of_lt hθ)).symm
  have hD0 : χ.p + (χ.p + 2 * χ.psi) ≠ 0 := by
    have h2 : χ.p + (χ.p + 2 * χ.psi) = 2 * (χ.p + χ.psi) := by ring
    rw [h2]
    exact mul_ne_zero (by norm_num) hbne
  have hnum : ∀ θ φ : ℝ, 0 < φ → θ * (1 - (χ.psi / (χ.p + χ.psi)) ^ 2) / 2 +
      θ * φ / 2 * (Real.sqrt (1 - (χ.psi / (χ.p + χ.psi)) ^ 2) / φ) *
        Real.sqrt (1 - (χ.psi / (χ.p + χ.psi)) ^ 2) =
      θ * (1 - (χ.psi / (χ.p + χ.psi)) ^ 2) := by
    intro θ φ hφ0
    rw [mul_assoc (θ * φ / 2) (Real.sqrt (1 - (χ.psi / (χ.p + χ.psi)) ^ 2) / φ)
        (Real.sqrt (1 - (χ.psi / (χ.p + χ.psi)) ^ 2)),
      div_mul_eq_mul_div (a := Real.sqrt (1 - (χ.psi / (χ.p + χ.psi)) ^ 2)) (b := φ)
        (c := Real.sqrt (1 - (χ.psi / (χ.p + χ.psi)) ^ 2)),
      Real.mul_self_sqrt (sub_nonneg.2 hrle)]
    field_simp [ne_of_gt hφ0]
    ring
  rw [rawOfJWFix_eq_ssviParams, jwOfRaw, variance_zero_ssviParams hφ hrle,
    slope_zero_ssviParams hφ hrle]
  simp only [ssviParams]
  rw [hnum (χ.v * t) (2 * (χ.p + χ.psi) / Real.sqrt (χ.v * t)) hφ]
  simp only [jwFix, JWParams.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp [htne]
  · field_simp [hbne, hsqt, hθm]
    rw [Real.sq_sqrt (le_of_lt hθ)]
    ring
  · field_simp [hbne, hsqt, hθm]
    rw [Real.sq_sqrt (le_of_lt hθ)]
    ring
  · field_simp [hbne, hsqt, hθm]
    rw [Real.sq_sqrt (le_of_lt hθ)]
    ring
  · rw [show χ.v * (4 * χ.p * (χ.p + 2 * χ.psi)) / (χ.p + (χ.p + 2 * χ.psi)) ^ 2
        = χ.v * (1 - (χ.psi / (χ.p + χ.psi)) ^ 2) from jwFix_min_variance hbne]
    field_simp [htne]

/-- **A butterfly-fixed SVI-JW set satisfying the remaining smile conditions is realized as a
market.** For `t > 0`, `vt > 0`, `pt + ψt > 0`, `ψt² < (pt + ψt)²`, smile convexity in the
strike, and the right-wing slope bound `√(vt·t)·(pt + 2ψt) < 2` — which is `b(1 + ρ) < 2` at
`b = √(vt·t)(pt + ψt)` and `ρ = ψt/(pt + ψt)` — there is a market with unit numéraire, a
nonnegative asset of forward one at maturity one and a pricing measure, whose call at every
strike `k > 0` is worth the fixed slice's smile `bsSmile (rawOfJWFix χ t) k`. The slice's
positive variance is free (`varianceGate_rawOfJWFix`); convexity and the wing bound are the
two conditions the fix does not remove. -/
theorem exists_market_of_jwFix {χ : JWParams} (t : ℝ) (ht : 0 < t) (hv : 0 < χ.v)
    (hb : 0 < χ.p + χ.psi) (hρ : χ.psi ^ 2 < (χ.p + χ.psi) ^ 2)
    (hc : ConvexOn ℝ (Ioi 0) (bsSmile (rawOfJWFix χ t)))
    (htail : Real.sqrt (χ.v * t) * (χ.p + 2 * χ.psi) < 2) :
    ∃ (M : Market Unit ℝ) (Q : Measure ℝ), (∀ u ω, M.numeraire u ω = 1) ∧
      (∀ ω, 0 ≤ M.asset () 1 ω) ∧ M.IsPricingMeasure 1 Q ∧
      M.price Q (.pay 1 (.obs () 1)) = 1 ∧
      ∀ k > 0, M.price Q (europeanCall k 1) = bsSmile (rawOfJWFix χ t) k := by
  have hθ : 0 < χ.v * t := mul_pos hv ht
  have hφ : 0 < 2 * (χ.p + χ.psi) / Real.sqrt (χ.v * t) :=
    div_pos (by linarith) (Real.sqrt_pos.mpr hθ)
  have hpsq : 0 < (χ.p + χ.psi) ^ 2 := pow_pos hb 2
  have hr1 : (χ.psi / (χ.p + χ.psi)) ^ 2 < 1 := by
    rw [div_pow]
    exact (div_lt_one hpsq).2 hρ
  have hrle := le_of_lt hr1
  have hsqθ : 0 < Real.sqrt (χ.v * t) := Real.sqrt_pos.mpr hθ
  have hsqt0 : Real.sqrt (χ.v * t) ≠ 0 := ne_of_gt hsqθ
  rw [rawOfJWFix_eq_ssviParams] at hc
  refine exists_market_of_butterflyFreeFormula ?_
  rw [rawOfJWFix_eq_ssviParams, butterflyFreeFormula_eval]
  refine ⟨⟨div_nonneg (Real.sqrt_nonneg _) (le_of_lt hφ),
    div_nonneg (mul_nonneg (le_of_lt hθ) (le_of_lt hφ)) (by norm_num),
    sub_nonneg.2 hrle, ?_, hc⟩, ?_⟩
  · intro k
    have hvg := varianceGate_rawOfJWFix t ht hv hb hρ
    rw [rawOfJWFix_eq_ssviParams] at hvg
    exact (varianceGate_iff _
      (div_pos (Real.sqrt_pos.mpr (sub_pos.2 hr1)) hφ)
      (div_nonneg (mul_nonneg (le_of_lt hθ) (le_of_lt hφ)) (by norm_num))
      (sub_nonneg.2 hrle)).1 hvg k
  · have htail' : (ssviParams (χ.v * t) (2 * (χ.p + χ.psi) / Real.sqrt (χ.v * t))
        (χ.psi / (χ.p + χ.psi))).b *
        (1 + (ssviParams (χ.v * t) (2 * (χ.p + χ.psi) / Real.sqrt (χ.v * t))
          (χ.psi / (χ.p + χ.psi))).rho) =
        Real.sqrt (χ.v * t) * (χ.p + 2 * χ.psi) := by
      simp only [ssviParams]
      field_simp [hsqt0, ne_of_gt hb, Real.sq_sqrt (le_of_lt hθ)]
      rw [Real.sq_sqrt (le_of_lt hθ)]
      ring
    rw [htail']
    exact htail

end SVI
end MathFin
