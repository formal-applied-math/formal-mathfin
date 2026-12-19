/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.LocalVol.Dupire

/-!
# Dupire's formula on the discounted call surface

`dupire_pointwise_linearDrift` gives Dupire's formula with a drift proportional to the state on
the undiscounted call surface `C(s, K) = 𝔼[(X_s − K)⁺]`. With `m = r` and the discounted surface
`C̃(s, K) = e^{-rs} C(s, K)` it takes the textbook rates form
`σloc(K)² = (∂_T C̃ + r K ∂_K C̃) / (½ K² ∂²_K C̃)`: the strike derivatives of `C̃` are `e^{-rt}`
times those of `C`, and its time derivative is `e^{-rt}(C_T − r C)`.

The class is that of `Dupire.lean`: bounded drift rate and bounded diffusion. With `r ≠ 0` the
linear drift can hold only if `X_t` is bounded above, so the lognormal model is outside it.

## Main results

* `MathFinLib.Dupire.dupire_pointwise_discounted`: the rates form on the discounted surface.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 9
* [B. Dupire, *Pricing with a smile*][Dupire1994]

## Tags

Dupire formula, local volatility, discounting, interest rates, MSC 91G20, MSC 60J60, JEL G13
-/

@[expose] public section

namespace MathFinLib.Dupire

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib ItoIntegralL2 ItoIntegralProcessGeneral MathFinLib.GyongyMimicry
open scoped NNReal

/-- **Dupire's formula on the discounted call surface.** In the setting of
`dupire_pointwise_linearDrift` with `m = r`, let `C̃(s, K) = e^{-rs} C(s, K)` be the discounted
call surface. At every strike of the window with `C_KK > 0`

  `σloc(K)² = (∂_T C̃(t, K) + r K ∂_K C̃(t, K)) / (½ K² ∂²_K C̃(t, K))`,

the textbook rates form, the derivatives being the actual `deriv`s of `C̃` at `(t, K)`. Proof: the
strike derivatives of `C̃` are `e^{-rt}` times those of `C`, its time derivative is
`e^{-rt}(C_T − r C)`, and `dupire_pointwise_linearDrift` gives the rest.

**Scope.** That of `dupire_pointwise_linearDrift`: bounded drift rate and bounded diffusion, so for
`r ≠ 0` the linear drift can hold only if `X_t` is bounded above, and the lognormal model is
outside the class. -/
theorem dupire_pointwise_discounted
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    {T : ℝ≥0} {β : ℝ≥0 → Ω → ℝ}
    (hβadap : ∀ t, StronglyMeasurable[natFiltration hBmeas t] (β t))
    (hβcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ β s ω)
    {Db : ℝ} (hβbdd : ∀ t ω, |β t ω| ≤ Db)
    {δ : ℝ≥0 → Ω → ℝ}
    {Dd : ℝ} {M : ℝ≥0 → Ω → ℝ} (hD : ItoDriftConditional.IsAdaptedItoDrift hB hBmeas T δ Dd M)
    {X : ℝ≥0 → Ω → ℝ} (c : ℝ)
    (hXcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ X s ω)
    (hXrel : ∀ t : ℝ≥0, X t = fun ω : Ω ↦ c + AdaptedDrift.driftPath β t ω + M t ω)
    {afn : ℝ → ℝ → ℝ}
    (hafn : ∀ s, Measurable (afn s) ∧ ∀ ω, driftCoeff μ (reindexed X) (reindexed β) s ω
      = afn s (X (Real.toNNReal s) ω))
    (t : ℝ) (ht : 0 < t) (htT : Real.toNNReal t < T)
    {a b ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) {CK CKK : ℝ → ℝ} {Ct : ℝ → ℝ → ℝ}
    (hCK : ∀ K ∈ Ioo a b, HasDerivAt (callSurface μ X t) (CK K) K)
    (hCKK : ∀ K ∈ Ioo a b, HasDerivAt CK (CKK K) K)
    (hCKKc : ContinuousOn CKK (Ioo a b))
    (hCt : ∀ s ∈ Ioo (t - ε) (t + ε), ∀ K ∈ Ioo a b,
      HasDerivAt (fun s' => callSurface μ X s' K) (Ct s K) s)
    (hCtc : ContinuousOn (Function.uncurry Ct) (Ioo (t - ε) (t + ε) ×ˢ Ioo a b))
    {r : ℝ} (hlin : ∀ x, a < x → afn t x = r * x)
    {σloc : ℝ → ℝ} (hσc : ContinuousOn σloc (Ioo a b))
    (hσrep : ∀ᵐ ω ∂μ, X (Real.toNNReal t) ω ∈ Ioo a b →
      diffCoeffSq μ (reindexed X) (reindexed δ) t ω
        = σloc (X (Real.toNNReal t) ω) ^ 2 * X (Real.toNNReal t) ω ^ 2) :
    ∀ K ∈ Ioo a b, 0 < CKK K →
      σloc K ^ 2 =
        (deriv (fun s ↦ Real.exp (-(r * s)) * callSurface μ X s K) t
          + r * K * deriv (fun K' ↦ Real.exp (-(r * t)) * callSurface μ X t K') K)
        / (1 / 2 * K ^ 2 * deriv (fun K' ↦
            deriv (fun K'' ↦ Real.exp (-(r * t)) * callSurface μ X t K'') K') K) := by
  intro K hK hpos
  have h := dupire_pointwise_linearDrift hB hBmeas hβadap hβcont hβbdd hD c hXcont hXrel hafn t ht
    htT ha hε hCK hCKK hCKKc hCt hCtc hlin hσc hσrep K hK hpos
  set e := Real.exp (-(r * t)) with he
  have hT : HasDerivAt (fun s ↦ Real.exp (-(r * s)) * callSurface μ X s K)
      (e * (-r) * callSurface μ X t K + e * Ct t K) t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(r * s))) (e * (-r)) t := by
      simpa [he, mul_comm] using (((hasDerivAt_id t).const_mul r).neg).exp
    exact hexp.mul (hCt t ⟨by linarith, by linarith⟩ K hK)
  have hK1 (K' : ℝ) (hK' : K' ∈ Ioo a b) :
      deriv (fun K'' ↦ e * callSurface μ X t K'') K' = e * CK K' :=
    ((hCK K' hK').const_mul e).deriv
  have hK2 : deriv (fun K' ↦ deriv (fun K'' ↦ e * callSurface μ X t K'') K') K = e * CKK K := by
    rw [(Filter.eventuallyEq_of_mem (Ioo_mem_nhds hK.1 hK.2) hK1).deriv_eq]
    exact ((hCKK K hK).const_mul e).deriv
  rw [hT.deriv, hK1 K hK, hK2, h]
  have hepos : 0 < e := Real.exp_pos _
  have hK0 : K ≠ 0 := by linarith [hK.1]
  have : CKK K ≠ 0 := hpos.ne'
  field_simp
  ring

end MathFinLib.Dupire
