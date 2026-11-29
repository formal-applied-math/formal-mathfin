/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.BlackScholes.ImpliedVolExistence
public import MathFin.Probability.Analysis.SafeguardedBisection

/-!
# Safeguarded Newton iteration for the implied volatility

`NewtonConvergence.lean` proves that Newton's method converges quadratically from a starting
point inside a basin around the root, and nothing about a start outside it. For the implied
volatility the other tool is a bracket: `0 < σ_lo < σ_hi` with `bsV σ_lo < C ≤ bsV σ_hi`.
This file runs Newton's method inside such a bracket with the safeguard of
`Probability/Analysis/SafeguardedBisection.lean`: the Newton step of `bsV − C` from the bracket
midpoint, replaced by the midpoint when it leaves the open bracket (`newtonProposal`), then
one bisection step.

The guarantees do not depend on the proposal. For any derivative function `f'` at all, even a
wrong one, every iterate stays in its bracket and in `[σ_lo, σ_hi]`, every step at least halves
the bracket, so the width after `n` steps is at most `(σ_hi − σ_lo)/2ⁿ`, and the brackets,
iterates and midpoints converge to the unique positive implied volatility
(`impliedVol_safeguardedNewton_converges`), which on the no-arbitrage range is `impliedVol`
(`impliedVol_safeguardedNewton_tendsto_impliedVol`). What is not stated is the speed of
Newton's method itself: the local quadratic rate of `NewtonConvergence.lean` is not carried
over to the safeguarded iteration, and no claim is made that the iteration beats bisection by
more than its extra splitting step.

## Main definitions

* `newtonProposal`: the Newton step of `f − C` from the midpoint of a bracket.
* `impliedVolNewtonBracket`, `impliedVolNewtonPoint`: the `n`-th bracket and iterate of the
  safeguarded Newton iteration on the Black–Scholes price.

## Main results

* `safeguarded_newtonProposal_of_mem`: a Newton step strictly inside the bracket is the iterate.
* `impliedVol_safeguardedNewton_converges`: enclosure, halving and convergence to the unique
  positive implied volatility.
* `impliedVol_safeguardedNewton_tendsto_impliedVol`: on the no-arbitrage range the limit is
  `impliedVol`.

## References

* [W. H. Press and others, *Numerical Recipes*][PressEtAlNumericalRecipes],
  §9.4 (`rtsafe`): the safeguard idea follows `rtsafe`; the implemented scheme differs (its
  Newton step is always taken from the bracket midpoint), so the local quadratic rate is not
  available for it
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], §15.11 (11th ed.)

## Tags

implied volatility, Newton method, safeguarded Newton, bisection, bracketing, MSC 65H05, JEL G13
-/

@[expose] public section

namespace MathFin

open Filter Set Topology

/-- The **Newton proposal** of a bracket for `f x = C`: the Newton step of `f − C` with
derivative `f'`, taken from the midpoint of the bracket. -/
noncomputable def newtonProposal (f f' : ℝ → ℝ) (C : ℝ) (I : ℝ × ℝ) : ℝ :=
  newtonStep (fun x ↦ f x - C) f' ((I.1 + I.2) / 2)

/-- The `n`-th bracket of the safeguarded Newton iteration for `bsV K r σ S T = C` on
`[a, b]`. -/
noncomputable def impliedVolNewtonBracket (K r S T C : ℝ) (f' : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    ℝ × ℝ :=
  safeguardedBracket (fun v ↦ bsV K r v S T) C (newtonProposal (fun v ↦ bsV K r v S T) f' C)
    a b n

/-- The `n`-th iterate of the safeguarded Newton iteration for `bsV K r σ S T = C` on
`[a, b]`: the Newton step from the midpoint of the `n`-th bracket when it lies strictly inside,
the midpoint otherwise. -/
noncomputable def impliedVolNewtonPoint (K r S T C : ℝ) (f' : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  safeguardedPoint (fun v ↦ bsV K r v S T) C (newtonProposal (fun v ↦ bsV K r v S T) f' C)
    a b n

/-- A Newton step that lands strictly inside the bracket is the iterate. -/
lemma safeguarded_newtonProposal_of_mem {f f' : ℝ → ℝ} {C : ℝ} {I : ℝ × ℝ}
    (h : I.1 < newtonProposal f f' C I ∧ newtonProposal f f' C I < I.2) :
    safeguarded I (newtonProposal f f' C I) =
      newtonStep (fun x ↦ f x - C) f' ((I.1 + I.2) / 2) :=
  safeguarded_of_mem h

/-- **The safeguarded Newton iteration converges to the implied volatility.** For `K, S, T > 0`,
a bracket `0 < σ_lo < σ_hi` with `bsV σ_lo < C ≤ bsV σ_hi` and any derivative function `f'`: there
is a positive volatility `σ ∈ [σ_lo, σ_hi]` pricing to `C`, the only positive one; every bracket
of the iteration lies in `[σ_lo, σ_hi]`, every iterate lies in its bracket, every step at least
halves the bracket, the width after `n` steps is at most `(σ_hi − σ_lo)/2ⁿ`, and the iterates
converge to `σ`, within `(σ_hi − σ_lo)/2ⁿ` after `n` steps. -/
theorem impliedVol_safeguardedNewton_converges {K r T S σ_lo σ_hi C : ℝ} (hK : 0 < K)
    (hT : 0 < T) (hS : 0 < S) (h_lo : 0 < σ_lo) (h_lo_hi : σ_lo < σ_hi)
    (h_brkt : bsV K r σ_lo S T < C ∧ C ≤ bsV K r σ_hi S T) (f' : ℝ → ℝ) :
    ∃ σ ∈ Icc σ_lo σ_hi, bsV K r σ S T = C ∧ (∀ σ' > 0, bsV K r σ' S T = C → σ' = σ) ∧
      (∀ n, (impliedVolNewtonBracket K r S T C f' σ_lo σ_hi n).1 ∈ Icc σ_lo σ_hi ∧
        (impliedVolNewtonBracket K r S T C f' σ_lo σ_hi n).2 ∈ Icc σ_lo σ_hi ∧
        impliedVolNewtonPoint K r S T C f' σ_lo σ_hi n ∈
          Icc (impliedVolNewtonBracket K r S T C f' σ_lo σ_hi n).1
            (impliedVolNewtonBracket K r S T C f' σ_lo σ_hi n).2) ∧
      (∀ n, (impliedVolNewtonBracket K r S T C f' σ_lo σ_hi (n + 1)).2 -
          (impliedVolNewtonBracket K r S T C f' σ_lo σ_hi (n + 1)).1 ≤
        ((impliedVolNewtonBracket K r S T C f' σ_lo σ_hi n).2 -
          (impliedVolNewtonBracket K r S T C f' σ_lo σ_hi n).1) / 2) ∧
      (∀ n, (impliedVolNewtonBracket K r S T C f' σ_lo σ_hi n).2 -
          (impliedVolNewtonBracket K r S T C f' σ_lo σ_hi n).1 ≤ (σ_hi - σ_lo) / 2 ^ n) ∧
      Tendsto (impliedVolNewtonPoint K r S T C f' σ_lo σ_hi) atTop (𝓝 σ) ∧
      ∀ n, |impliedVolNewtonPoint K r S T C f' σ_lo σ_hi n - σ| ≤ (σ_hi - σ_lo) / 2 ^ n := by
  have hpos : Icc σ_lo σ_hi ⊆ Ioi 0 := fun v hv ↦ h_lo.trans_le hv.1
  have hab := h_lo_hi.le
  obtain ⟨σ, hσ, hfσ, -, -, hpt, -, hrate, -⟩ := safeguarded_tendsto_root
    (g := newtonProposal (fun v ↦ bsV K r v S T) f' C) hab h_brkt.1 h_brkt.2
    ((bsV_continuousOn_sigma hK hT hS).mono hpos)
  have hσpos : 0 < σ := h_lo.trans_le hσ.1
  refine ⟨σ, hσ, hfσ,
    fun σ' hσ' h ↦ implied_volatility_unique hK hT hS hσ' hσpos (h.trans hfσ.symm),
    fun n ↦ ⟨(safeguardedBracket_mem hab h_brkt n).1, (safeguardedBracket_mem hab h_brkt n).2,
      safeguardedPoint_mem hab h_brkt n⟩,
    safeguardedBracket_succ_snd_sub_fst_le hab h_brkt,
    safeguardedBracket_snd_sub_fst_le hab h_brkt, hpt, hrate⟩

/-- **On the no-arbitrage range the limit is `impliedVol`.** If moreover `C` lies in the
no-arbitrage range `((S − K·e^{−rT})⁺, S)`, the iterates of the safeguarded Newton iteration
converge to `impliedVol K r S T C`. -/
theorem impliedVol_safeguardedNewton_tendsto_impliedVol {K r T S σ_lo σ_hi C : ℝ} (hK : 0 < K)
    (hT : 0 < T) (hS : 0 < S) (h_lo : 0 < σ_lo) (h_lo_hi : σ_lo < σ_hi)
    (h_brkt : bsV K r σ_lo S T < C ∧ C ≤ bsV K r σ_hi S T)
    (hC : C ∈ Ioo (max (S - K * Real.exp (-(r * T))) 0) S) (f' : ℝ → ℝ) :
    Tendsto (impliedVolNewtonPoint K r S T C f' σ_lo σ_hi) atTop (𝓝 (impliedVol K r S T C)) := by
  obtain ⟨σ, -, -, huniq, -, -, -, ht, -⟩ :=
    impliedVol_safeguardedNewton_converges hK hT hS h_lo h_lo_hi h_brkt f'
  obtain ⟨hpos, heq, -⟩ := impliedVol_defining_eq hK hT hS hC
  rwa [huniq _ hpos heq]

end MathFin
