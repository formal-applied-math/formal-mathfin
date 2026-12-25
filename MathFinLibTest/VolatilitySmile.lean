/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# The assumptions on an SVI slice hold together

The theorems that realize a natural SVI slice, and a butterfly-fixed SVI-JW slice, as a market
assume parameter bounds, a convex call smile and a bound on the right wing. Here all of them are
proved for one slice, the raw parameters `(a, b, ρ, m, σ) = (1/2, 1/2, 0, 0, 1)`: in natural
form `(∆, µ, ρ, ω, ζ) = (0, 0, 0, 1, 1)`, and at expiry `1` the SVI-JW set with `v = 1`, `ψ = 0`
and `p = 1/2`.
-/

@[expose] public section

open MathFinLib MathFinLib.SVI Set

namespace MathFinLibTest.VolatilitySmile

/-- The slice in raw parameters. -/
noncomputable def slice : Params := ⟨1 / 2, 1 / 2, 0, 0, 1⟩

/-- The slice in natural parameters. -/
noncomputable def natural : NatParams := ⟨0, 0, 0, 1, 1⟩

/-- The slice as an SVI-JW set at expiry `1`. -/
noncomputable def jumpWings : JWParams := ⟨1, 0, 1 / 2, 1 / 2, 1⟩

theorem convexOn_bsSmile_slice : ConvexOn ℝ (Ioi 0) (bsSmile slice) := by
  have hs : 0 < slice.sigma := one_pos
  have hw (k : ℝ) : 0 < variance slice k := by
    have := Real.sqrt_nonneg ((k - 0) ^ 2 + 1 ^ 2)
    simp only [variance, slice]
    linarith
  refine (bsSmile_convex_iff slice hs hw).2 ((durrleman_nonneg_iff slice hs hw).2 fun t ht ↦ ?_)
  have h : numerator slice t = 15 / 16 + 27 / 4 * t + 427 / 16 * t ^ 2 + 72 * t ^ 3
      + 1059 / 8 * t ^ 4 + 325 / 2 * t ^ 5 + 1059 / 8 * t ^ 6 + 72 * t ^ 7 + 427 / 16 * t ^ 8
      + 27 / 4 * t ^ 9 + 15 / 16 * t ^ 10 := by
    simp only [numerator, A, B, K, D, slice]
    ring
  rw [h]
  positivity

example : 0 < natural.zeta ∧ natural.rho ^ 2 < 1 ∧ naturalVarianceGate natural ∧
    ConvexOn ℝ (Ioi 0) (bsSmile (rawOfNatural natural)) ∧
    natural.omega * natural.zeta * (1 + natural.rho) / 2 < 2 := by
  have h : rawOfNatural natural = slice := by norm_num [rawOfNatural, natural, slice]
  refine ⟨by norm_num [natural], by norm_num [natural],
    Or.inr ⟨by norm_num [natural], Or.inl (by norm_num [natural])⟩, ?_, by norm_num [natural]⟩
  rw [h]
  exact convexOn_bsSmile_slice

example : 0 < jumpWings.v ∧ 0 < jumpWings.p + jumpWings.psi ∧
    jumpWings.psi ^ 2 < (jumpWings.p + jumpWings.psi) ^ 2 ∧
    ConvexOn ℝ (Ioi 0) (bsSmile (rawOfJWFix jumpWings 1)) ∧
    Real.sqrt (jumpWings.v * 1) * (jumpWings.p + 2 * jumpWings.psi) < 2 := by
  have h : rawOfJWFix jumpWings 1 = slice := by
    norm_num [rawOfJWFix, rawOfNatural, jumpWings, slice]
  refine ⟨by norm_num [jumpWings], by norm_num [jumpWings], by norm_num [jumpWings], ?_,
    by norm_num [jumpWings]⟩
  rw [h]
  exact convexOn_bsSmile_slice

end MathFinLibTest.VolatilitySmile
