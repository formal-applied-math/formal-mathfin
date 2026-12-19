/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.ImpliedVolatility
public import MathFinLib.Probability.Analysis.Bisection
public import MathFinLib.Probability.Analysis.BisectionStraddle

/-!
# Implied volatility by bisection

For `K, S, T > 0` the Black–Scholes call price is continuous and strictly
increasing in `σ > 0` (`bsCallFormula_continuousOn_sigma`, `strictMonoOn_bsCallFormula_sigma`). Take
a volatility bracket `0 < σ_lo < σ_hi` whose prices straddle a market price
`C_obs`. The intermediate value theorem puts an implied volatility `σ` strictly
inside the bracket, and strict monotonicity makes it the only positive one. It
also makes `σ` the threshold of the price against `C_obs`, which is all the
bisection method (`Probability/Analysis/Bisection.lean`) needs to converge to it.

## Main results

* `impliedVol_bisection_converges`: bisection on the BS call price converges to
  the implied volatility, within `(σ_hi − σ_lo) / 2ⁿ⁺¹` after `n` steps.

## References

* [R. L. Burden and J. D. Faires, *Numerical Analysis*][BurdenFaires2011], §2.1
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], §15.11 (11th ed.)
* [W. H. Press and others, *Numerical Recipes*][PressEtAlNumericalRecipes], 3rd ed., §9.1

## Tags

implied volatility, bisection method, intermediate value, volatility bracket, root finding,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open Filter Topology

/-- **Bisection converges to the implied volatility.** For `K, S, T > 0`, any
rate `r`, and a bracket `0 < σ_lo < σ_hi` whose Black–Scholes call prices
straddle the market price `C_obs`, there is an implied volatility
`σ ∈ (σ_lo, σ_hi)`, it is the only positive one, and the bisection estimates
converge to it, within `(σ_hi − σ_lo) / 2ⁿ⁺¹` after `n` steps. -/
theorem impliedVol_bisection_converges {K r T S σ_lo σ_hi C_obs : ℝ}
    (hK : 0 < K) (hT : 0 < T) (hS : 0 < S) (h_lo : 0 < σ_lo) (h_lo_hi : σ_lo < σ_hi)
    (h_brkt : bsCallFormula K r σ_lo S T < C_obs ∧ C_obs < bsCallFormula K r σ_hi S T) :
    ∃ σ ∈ Set.Ioo σ_lo σ_hi, bsCallFormula K r σ S T = C_obs ∧
      (∀ σ' > 0, bsCallFormula K r σ' S T = C_obs → σ' = σ) ∧
      (∀ n, |bisectMid (fun v ↦ bsCallFormula K r v S T) C_obs σ_lo σ_hi n - σ| ≤
        (σ_hi - σ_lo) / 2 ^ (n + 1)) ∧
      Tendsto (bisectMid (fun v ↦ bsCallFormula K r v S T) C_obs σ_lo σ_hi) atTop (𝓝 σ) := by
  have hpos : Set.Icc σ_lo σ_hi ⊆ Set.Ioi 0 := fun v hv ↦ h_lo.trans_le hv.1
  have hmono := (strictMonoOn_bsCallFormula_sigma (r := r) hK hT hS).mono hpos
  obtain ⟨σ, ⟨hσ, rfl⟩, -⟩ := existsUnique_root_Ioo_of_strictMonoOn h_lo_hi
    ((bsCallFormula_continuousOn_sigma hK hT hS).mono hpos) hmono h_brkt
  have hσ' := Set.Ioo_subset_Icc_self hσ
  have hC (x : ℝ) (hx : x ∈ Set.Icc σ_lo σ_hi) := hmono.lt_iff_lt hx hσ'
  exact ⟨σ, hσ, rfl, fun σ' hσ'0 h ↦ implied_volatility_unique hK hT hS hσ'0
    (h_lo.trans hσ.1) h, abs_bisectMid_sub_le hC hσ', tendsto_bisectMid hC hσ'⟩

end MathFinLib
