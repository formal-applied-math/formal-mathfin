/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.ImpliedVolExistence
public import MathFinLib.Probability.Analysis.SafeguardedBisection

/-!
# Bracketed iteration with a Newton proposal for the implied volatility

`NewtonConvergence.lean` is local: it assumes a start inside a basin around the root. For the
implied volatility the other tool is a bracket: `0 < σ_lo < σ_hi` with
`bsCallFormula σ_lo < C ≤ bsCallFormula σ_hi`. Every iteration that splits the bracket at a proposed
point and keeps
the half that still straddles `C` (`splitStep`), with a proposal outside the open bracket replaced
by the midpoint and one bisection step per iteration (`safeguardedStep`), keeps the enclosure.
`bsCallFormula_safeguarded_tendsto_root` states this for the Black–Scholes price and an arbitrary
proposal
`g : ℝ × ℝ → ℝ`: every bracket contains the unique positive root `σ`, every step at least halves
the bracket, the width after `n` steps is at most `(σ_hi − σ_lo)/2ⁿ`, the estimate `safeguardedMid`
is within half the current width of `σ` (an a posteriori bound), and the iterates converge to `σ`.

The Newton case takes as proposal the Newton step of `bsCallFormula − C` from the bracket midpoint,
with the
derivative the Black–Scholes vega `bsVega` (`PDE.lean`). `hasDerivAt_bsCallFormula_sub_bsVega`
(from `hasDerivAt_bsCallFormula_sigma`) justifies that the proposal is the Newton step with the
actual
vega; the convergence guarantee does not use it. The Newton case is a corollary of the general
statement: `impliedVol_safeguardedNewton_converges` identifies the limit as `impliedVol`.
Nothing is stated about the speed of Newton's method itself: the local quadratic rate of
`NewtonConvergence.lean` is not carried over, and the guarantee is that of bisection.

The guaranteed rate is one halving per step. A step uses up to three evaluations of `f` (the
midpoint for the Newton step, the proposal, the new midpoint), so per evaluation the guarantee is
weaker than bisection's.

## Main definitions

* `newtonProposal`: the Newton step of `f − C` from the midpoint of a bracket.
* `impliedVolNewtonBracket`, `impliedVolNewtonPoint`: the `n`-th bracket and iterate of the
  safeguarded iteration with the vega Newton proposal on the Black–Scholes price. The generic
  statement also uses `safeguardedMid`, the midpoint estimate.

## Main results

* `bsCallFormula_safeguarded_tendsto_root`: for any proposal, enclosure of the unique positive
implied
  volatility, per-step halving, a posteriori and a priori bounds, convergence.
* `hasDerivAt_bsCallFormula_sub_bsVega`: `bsVega` is the derivative of `bsCallFormula − C`, so
`newtonProposal` is the
  Newton step with the actual vega (not used by the convergence proofs).
* `impliedVol_safeguardedNewton_converges`: the Newton case, with limit `impliedVol`, on the
  bracket alone (no hypothesis on `C` beyond the bracket).

## References

* [W. H. Press and others, *Numerical Recipes*][PressEtAlNumericalRecipes],
  3rd ed. (Cambridge University Press, 2007), §9.4 (`rtsafe`): the safeguard idea follows
  `rtsafe`; the implemented scheme differs (its Newton step is always taken from the bracket
  midpoint), so the local quadratic rate is not available for it
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], §15.11 (11th ed.)

## Tags

implied volatility, Newton method, safeguarded Newton, bisection, bracketing, MSC 65H05, JEL G13
-/

@[expose] public section

namespace MathFinLib

open Filter Set Topology ProbabilityTheory

/-- The **Newton proposal** of a bracket for `f x = C`: the Newton step of `f − C` with
derivative `f'`, taken from the midpoint of the bracket. -/
noncomputable def newtonProposal (f f' : ℝ → ℝ) (C : ℝ) (I : ℝ × ℝ) : ℝ :=
  newtonStep (fun x ↦ f x - C) f' ((I.1 + I.2) / 2)

/-- The Black–Scholes price minus the level `C` has derivative `bsVega` in the volatility, so
the Newton step of `bsCallFormula − C` uses the actual derivative. The convergence statements below
hold for
every proposal and do not use this lemma. -/
lemma hasDerivAt_bsCallFormula_sub_bsVega {K r T S σ : ℝ} (hK : 0 < K) (hT : 0 < T) (hS : 0 < S)
    (hσ : 0 < σ) (C : ℝ) :
    HasDerivAt (fun v ↦ bsCallFormula K r v S T - C) (bsVega K r S T σ) σ :=
  (hasDerivAt_bsCallFormula_sigma hK hS hσ hT).sub_const C

/-- The `n`-th bracket of the safeguarded iteration with the vega Newton proposal for
`bsCallFormula K r σ S T = C` on `[a, b]`. -/
noncomputable def impliedVolNewtonBracket (K r S T C a b : ℝ) (n : ℕ) : ℝ × ℝ :=
  safeguardedBracket (fun v ↦ bsCallFormula K r v S T) C
    (newtonProposal (fun v ↦ bsCallFormula K r v S T) (bsVega K r S T) C) a b n

/-- The `n`-th iterate of the safeguarded iteration with the vega Newton proposal for
`bsCallFormula K r σ S T = C` on `[a, b]`: the Newton step from the midpoint of the `n`-th bracket
when it
lies strictly inside, the midpoint otherwise. -/
noncomputable def impliedVolNewtonPoint (K r S T C a b : ℝ) (n : ℕ) : ℝ :=
  safeguardedPoint (fun v ↦ bsCallFormula K r v S T) C
    (newtonProposal (fun v ↦ bsCallFormula K r v S T) (bsVega K r S T) C) a b n

/-- **The bracketed iteration converges to the implied volatility, for any proposal.** For
`K, S, T > 0`, a bracket `0 < σ_lo < σ_hi` with `bsCallFormula σ_lo < C ≤ bsCallFormula σ_hi` and
any proposal
`g : ℝ × ℝ → ℝ`, there is a positive volatility `σ ∈ [σ_lo, σ_hi]` pricing to `C`, the only
positive one. Every bracket of the safeguarded iteration lies in `[σ_lo, σ_hi]` and contains `σ`,
every iterate lies in its bracket, every step at least halves the bracket, the width after `n`
steps is at most `(σ_hi − σ_lo)/2ⁿ`, the estimate `safeguardedMid` is within half the current
width of `σ`, and the iterates converge to `σ`, within `(σ_hi − σ_lo)/2ⁿ` after `n` steps. -/
theorem bsCallFormula_safeguarded_tendsto_root {K r T S σ_lo σ_hi C : ℝ} (hK : 0 < K) (hT : 0 < T)
    (hS : 0 < S) (h_lo : 0 < σ_lo) (h_lo_hi : σ_lo < σ_hi)
    (h_brkt : bsCallFormula K r σ_lo S T < C ∧ C ≤ bsCallFormula K r σ_hi S T) (g : ℝ × ℝ → ℝ) :
    ∃ σ ∈ Icc σ_lo σ_hi, bsCallFormula K r σ S T = C ∧ (∀ σ' > 0, bsCallFormula K r σ' S T = C → σ'
      = σ) ∧
      (∀ n, (safeguardedBracket (fun v ↦ bsCallFormula K r v S T) C g σ_lo σ_hi n).1 ∈ Icc σ_lo σ_hi
        ∧
        (safeguardedBracket (fun v ↦ bsCallFormula K r v S T) C g σ_lo σ_hi n).2 ∈ Icc σ_lo σ_hi ∧
        (safeguardedBracket (fun v ↦ bsCallFormula K r v S T) C g σ_lo σ_hi n).1 ≤ σ ∧
        σ ≤ (safeguardedBracket (fun v ↦ bsCallFormula K r v S T) C g σ_lo σ_hi n).2 ∧
        safeguardedPoint (fun v ↦ bsCallFormula K r v S T) C g σ_lo σ_hi n ∈
          Icc (safeguardedBracket (fun v ↦ bsCallFormula K r v S T) C g σ_lo σ_hi n).1
            (safeguardedBracket (fun v ↦ bsCallFormula K r v S T) C g σ_lo σ_hi n).2) ∧
      (∀ n, (safeguardedBracket (fun v ↦ bsCallFormula K r v S T) C g σ_lo σ_hi (n + 1)).2 -
          (safeguardedBracket (fun v ↦ bsCallFormula K r v S T) C g σ_lo σ_hi (n + 1)).1 ≤
        ((safeguardedBracket (fun v ↦ bsCallFormula K r v S T) C g σ_lo σ_hi n).2 -
          (safeguardedBracket (fun v ↦ bsCallFormula K r v S T) C g σ_lo σ_hi n).1) / 2) ∧
      (∀ n, (safeguardedBracket (fun v ↦ bsCallFormula K r v S T) C g σ_lo σ_hi n).2 -
          (safeguardedBracket (fun v ↦ bsCallFormula K r v S T) C g σ_lo σ_hi n).1 ≤
        (σ_hi - σ_lo) / 2 ^ n) ∧
      (∀ n, |safeguardedMid (fun v ↦ bsCallFormula K r v S T) C g σ_lo σ_hi n - σ| ≤
        ((safeguardedBracket (fun v ↦ bsCallFormula K r v S T) C g σ_lo σ_hi n).2 -
          (safeguardedBracket (fun v ↦ bsCallFormula K r v S T) C g σ_lo σ_hi n).1) / 2) ∧
      Tendsto (safeguardedPoint (fun v ↦ bsCallFormula K r v S T) C g σ_lo σ_hi) atTop (𝓝 σ) ∧
      ∀ n, |safeguardedPoint (fun v ↦ bsCallFormula K r v S T) C g σ_lo σ_hi n - σ| ≤
        (σ_hi - σ_lo) / 2 ^ n := by
  have hpos : Icc σ_lo σ_hi ⊆ Ioi 0 := fun v hv ↦ h_lo.trans_le hv.1
  have hab := h_lo_hi.le
  obtain ⟨σ, hσ, hfσ, -, -, hpt, -, hLR, hrate, -⟩ := safeguarded_tendsto_root
    (g := g) hab h_brkt.1 h_brkt.2 ((bsCallFormula_continuousOn_sigma hK hT hS).mono hpos)
  have hσpos : 0 < σ := h_lo.trans_le hσ.1
  refine ⟨σ, hσ, hfσ,
    fun σ' hσ' h ↦ implied_volatility_unique hK hT hS hσ' hσpos (h.trans hfσ.symm),
    fun n ↦ ⟨(safeguardedBracket_mem hab h_brkt n).1, (safeguardedBracket_mem hab h_brkt n).2,
      (hLR n).1, (hLR n).2, safeguardedPoint_mem hab h_brkt n⟩,
    safeguardedBracket_succ_snd_sub_fst_le hab h_brkt,
    safeguardedBracket_snd_sub_fst_le hab h_brkt,
    fun n ↦ abs_safeguardedMid_sub_le (hLR n), hpt, hrate⟩

/-- **The Newton case: convergence to `impliedVol`.** For `K, S, T > 0` and a bracket
`0 < σ_lo < σ_hi` with `bsCallFormula σ_lo < C ≤ bsCallFormula σ_hi`, the safeguarded iteration with
the vega Newton
proposal has every bracket in `[σ_lo, σ_hi]` containing `impliedVol K r S T C`, width at most
`(σ_hi − σ_lo)/2ⁿ` after `n` steps, and iterates converging to `impliedVol`, within
`(σ_hi − σ_lo)/2ⁿ` after `n` steps. -/
theorem impliedVol_safeguardedNewton_converges {K r T S σ_lo σ_hi C : ℝ} (hK : 0 < K)
    (hT : 0 < T) (hS : 0 < S) (h_lo : 0 < σ_lo) (h_lo_hi : σ_lo < σ_hi)
    (h_brkt : bsCallFormula K r σ_lo S T < C ∧ C ≤ bsCallFormula K r σ_hi S T) :
    (∀ n, (impliedVolNewtonBracket K r S T C σ_lo σ_hi n).1 ≤ impliedVol K r S T C ∧
        impliedVol K r S T C ≤ (impliedVolNewtonBracket K r S T C σ_lo σ_hi n).2) ∧
      (∀ n, (impliedVolNewtonBracket K r S T C σ_lo σ_hi n).2 -
          (impliedVolNewtonBracket K r S T C σ_lo σ_hi n).1 ≤ (σ_hi - σ_lo) / 2 ^ n) ∧
      Tendsto (impliedVolNewtonPoint K r S T C σ_lo σ_hi) atTop (𝓝 (impliedVol K r S T C)) ∧
      ∀ n, |impliedVolNewtonPoint K r S T C σ_lo σ_hi n - impliedVol K r S T C| ≤
        (σ_hi - σ_lo) / 2 ^ n := by
  obtain ⟨σ, hσ, hfσ, huniq, hmem, -, hwid, -, ht, hrate⟩ := bsCallFormula_safeguarded_tendsto_root
    hK hT hS
    h_lo h_lo_hi h_brkt (newtonProposal (fun v ↦ bsCallFormula K r v S T) (bsVega K r S T) C)
  rw [impliedVol_eq_of_existsUnique (h_lo.trans_le hσ.1) hfσ huniq]
  exact ⟨fun n ↦ ⟨(hmem n).2.2.1, (hmem n).2.2.2.1⟩, hwid, ht, hrate⟩

open MeasureTheory
open scoped NNReal

/-- For a call priced by the Black–Scholes market, the safeguarded iterates recover the model
volatility, with error bounded by the initial bracket width divided by two to the step count. -/
theorem impliedVol_safeguardedNewton_market {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (S₀ m r σ K : ℝ) {T H : ℝ≥0} (hTH : T ≤ H)
    (hS₀ : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < (T : ℝ)) {C σ_lo σ_hi : ℝ}
    (hCprice : (MathFinLib.Contracts.BlackScholes.market μ hWmeas S₀ m r σ).price
        (MathFinLib.Contracts.BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (MathFinLib.Contracts.europeanCall K T) = C)
    (h_lo : 0 < σ_lo) (h_lo_hi : σ_lo < σ_hi)
    (h_brkt : bsCallFormula K r σ_lo S₀ (T : ℝ) < C ∧ C ≤ bsCallFormula K r σ_hi S₀ (T : ℝ)) :
    Tendsto (impliedVolNewtonPoint K r S₀ (T : ℝ) C σ_lo σ_hi) atTop (𝓝 σ) ∧
      ∀ n, |impliedVolNewtonPoint K r S₀ (T : ℝ) C σ_lo σ_hi n - σ| ≤ (σ_hi - σ_lo) / 2 ^ n := by
  have hσC := impliedVol_eq_model_vol hW hWmeas S₀ m r σ K hTH hS₀ hK hσ hT hCprice
  have key := impliedVol_safeguardedNewton_converges hK hT hS₀ h_lo h_lo_hi h_brkt
  rw [hσC] at key
  exact ⟨key.2.2.1, key.2.2.2⟩

end MathFinLib
