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

* `impliedVol_bisection_price_converges`: bisection on the canonical call price converges to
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

private theorem bisection_converges {f : ℝ → ℝ} {lo hi C : ℝ}
    (hlo : 0 < lo) (hlohi : lo < hi) (hcont : ContinuousOn f (Set.Ioi 0))
    (hmono : StrictMonoOn f (Set.Ioi 0)) (hbrkt : f lo < C ∧ C < f hi) :
    ∃ σ ∈ Set.Ioo lo hi, f σ = C ∧ (∀ σ' > 0, f σ' = C → σ' = σ) ∧
      (∀ n, |bisectMid f C lo hi n - σ| ≤ (hi - lo) / 2 ^ (n + 1)) ∧
      Tendsto (bisectMid f C lo hi) atTop (𝓝 σ) := by
  have hpos : Set.Icc lo hi ⊆ Set.Ioi 0 := fun _ hv ↦ hlo.trans_le hv.1
  have hmono' := hmono.mono hpos
  obtain ⟨σ, ⟨hσ, rfl⟩, -⟩ :=
    existsUnique_root_Ioo_of_strictMonoOn hlohi (hcont.mono hpos) hmono' hbrkt
  have hσ' := Set.Ioo_subset_Icc_self hσ
  have hC (x : ℝ) (hx : x ∈ Set.Icc lo hi) := hmono'.lt_iff_lt hx hσ'
  exact ⟨σ, hσ, rfl, fun _ hv h ↦ hmono.injOn hv (hlo.trans hσ.1) h,
    abs_bisectMid_sub_le hC hσ', tendsto_bisectMid hC hσ'⟩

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
      Tendsto (bisectMid (fun v ↦ bsCallFormula K r v S T) C_obs σ_lo σ_hi) atTop (𝓝 σ) :=
  bisection_converges h_lo h_lo_hi (bsCallFormula_continuousOn_sigma hK hT hS)
    (strictMonoOn_bsCallFormula_sigma hK hT hS) h_brkt

/-- Bisection with the canonical European call value has the same unique positive root and
bracket error bound. -/
theorem impliedVol_bisection_price_converges {K r T S σ_lo σ_hi C_obs : ℝ}
    (hK : 0 < K) (hT : 0 < T) (hS : 0 < S) (h_lo : 0 < σ_lo) (h_lo_hi : σ_lo < σ_hi)
    (h_brkt : bsCallPrice K r σ_lo S T < C_obs ∧ C_obs < bsCallPrice K r σ_hi S T) :
    ∃ σ ∈ Set.Ioo σ_lo σ_hi, bsCallPrice K r σ S T = C_obs ∧
      (∀ σ' > 0, bsCallPrice K r σ' S T = C_obs → σ' = σ) ∧
      (∀ n, |bisectMid (fun v ↦ bsCallPrice K r v S T) C_obs σ_lo σ_hi n - σ| ≤
        (σ_hi - σ_lo) / 2 ^ (n + 1)) ∧
      Tendsto (bisectMid (fun v ↦ bsCallPrice K r v S T) C_obs σ_lo σ_hi) atTop (𝓝 σ) := by
  refine bisection_converges h_lo h_lo_hi
    ((bsCallFormula_continuousOn_sigma hK hT hS).congr
      (fun _ hσ ↦ bsCallPrice_eq_formula hS hK hσ hT)) ?_ h_brkt
  intro a ha b hb hab
  change bsCallPrice K r a S T < bsCallPrice K r b S T
  rw [bsCallPrice_eq_formula hS hK ha hT, bsCallPrice_eq_formula hS hK hb hT]
  exact strictMonoOn_bsCallFormula_sigma hK hT hS ha hb hab

end MathFinLib
