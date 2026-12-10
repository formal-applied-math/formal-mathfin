/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin

/-!
# Dupire's local-volatility formula on the discounted call surface

Frontier node `thm:dupire-local-vol` (issue #101). Library issue, no catalogue record: the
statement is a known result, so the Prover proves it, and there is no open question behind it.

The node reads: if call prices `C(T,K)` are smooth in the maturity and the strike, the local
volatility consistent with them is `σ²(T,K) = (∂_T C + rK ∂_K C)/(½K² ∂²_K C)`.

## What the library already proves

`MathFin.Dupire.dupire_pointwise_linearDrift` gives, for the *undiscounted* surface
`C = 𝔼[(X_t − K)⁺]` (`MathFin.Dupire.callSurface`) and a Gyöngy drift `â(t,x) = m·x`,
`σloc² = 2(C_T − m(C − K C_K))/(K² C_KK)`. Its docstring says the last algebraic step to the
discounted surface is not formalised.

## What this statement adds

For `m = r` and the discounted surface `C̃(s,K) = e^{-rs} C(s,K)` it states the textbook form,
with `∂_T`, `∂_K`, `∂²_K` the actual `deriv`s of `C̃`:
`σloc(K)² = (∂_T C̃ + rK ∂_K C̃)/(½K² ∂²_K C̃)`.
It takes exactly the hypotheses of `dupire_pointwise_linearDrift` (with `m = r`). The numerator
is `e^{-rt}(C_T − r(C − K C_K))`, the second strike derivative is `e^{-rt} C_KK`.

## Faithfulness

* Narrowing 1: the class of `dupire_weak_drift` (bounded drift rate and diffusion, an Itô process
  over a Brownian filtration). A drift `â(t,x) = r·x` with `r ≠ 0` on an unbounded range is
  impossible there (see the scope note of `dupire_pointwise_linearDrift`), so with `r ≠ 0` the
  hypotheses hold only when `X_t` is bounded above; the lognormal model is outside the class.
  The statement is therefore *not* the general Dupire theorem, and is not claimed to be.
* Narrowing 2: the regularity is carried as `HasDerivAt` hypotheses on the undiscounted surface,
  on a window `Ioo a b` in strikes and `Ioo (t-ε) (t+ε)` in time, with `0 < ∂²_K C` at the strike.
* The conclusion is about the continuous version `σloc` of the local volatility
  (`σloc(K)²K²` a version of `𝔼[δ_t² | X_t = K]`), pointwise in the strike.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter MathFin MathFin.Dupire MathFin.GyongyMimicry
  ItoIntegralL2 ItoIntegralProcessGeneral
open scoped NNReal Topology

/-- **Dupire's formula on the discounted call surface** (rates form of
`dupire_pointwise_linearDrift`). With `C̃(s,K) = e^{-rs}·𝔼[(X_s − K)⁺]`, at every strike of the
window with `∂²_K C > 0`,
`σloc(K)² = (∂_T C̃ + rK ∂_K C̃)/(½K² ∂²_K C̃)`,
the derivatives being those of `C̃` at `(t, K)`. -/
theorem MathFinFrontier.dupire_discounted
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
        (deriv (fun s => Real.exp (-(r * s)) * callSurface μ X s K) t
          + r * K * deriv (fun K' => Real.exp (-(r * t)) * callSurface μ X t K') K)
        / (1 / 2 * K ^ 2 * deriv (fun K' =>
            deriv (fun K'' => Real.exp (-(r * t)) * callSurface μ X t K'') K') K) := by
  intro K hK hpos
  have h := dupire_pointwise_linearDrift hB hBmeas hβadap hβcont hβbdd hD c hXcont hXrel hafn t ht
    htT ha hε hCK hCKK hCKKc hCt hCtc hlin hσc hσrep K hK hpos
  set e := Real.exp (-(r * t)) with he
  have hT : HasDerivAt (fun s => Real.exp (-(r * s)) * callSurface μ X s K)
      (e * (-r) * callSurface μ X t K + e * Ct t K) t := by
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(r * s))) (e * (-r)) t := by
      simpa [he, mul_comm] using (((hasDerivAt_id t).const_mul r).neg).exp
    exact hexp.mul (hCt t ⟨by linarith, by linarith⟩ K hK)
  have hK1 (K' : ℝ) (hK' : K' ∈ Ioo a b) :
      deriv (fun K'' => e * callSurface μ X t K'') K' = e * CK K' :=
    ((hCK K' hK').const_mul e).deriv
  have hU : Ioo a b ∈ 𝓝 K := Ioo_mem_nhds hK.1 hK.2
  have hK2 : deriv (fun K' => deriv (fun K'' => e * callSurface μ X t K'') K') K = e * CKK K := by
    have : (fun K' => deriv (fun K'' => e * callSurface μ X t K'') K') =ᶠ[𝓝 K]
        fun K' => e * CK K' := Filter.eventuallyEq_of_mem hU hK1
    rw [this.deriv_eq]
    exact ((hCKK K hK).const_mul e).deriv
  rw [hT.deriv, hK1 K hK, hK2, h]
  have hepos : 0 < e := Real.exp_pos _
  have hK0 : K ≠ 0 := by linarith [hK.1]
  have : CKK K ≠ 0 := hpos.ne'
  field_simp
  ring
