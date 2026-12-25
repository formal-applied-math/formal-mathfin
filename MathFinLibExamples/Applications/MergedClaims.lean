/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Merging two claim streams and splitting off the large claims

An insurer sees motor claims at a rate of `3` a month and home claims at `2` a month, as independent
Poisson processes. The claims department sees one stream: it is a Poisson process of rate `5`.

The reinsurer pays the large claims. Each claim of the merged stream is large with probability
`1/5`, independently of everything else. The large claims are a Poisson process of rate `1`, the
others one of rate `4`, and the two processes are independent: a month with many small claims says
nothing about the large ones.

## Main results

* `merged_claims`: the merged claims are a Poisson process of rate `5`.
* `split_claims`: large and other claims are independent Poisson processes of rates `1` and `4`.

## References

* [G. Last and M. Penrose, *Lectures on the Poisson Process*][LastPenrose2017], Theorem 3.3
* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorems 3.3.9 and 3.3.10

## Tags

Poisson process, superposition, thinning, claim arrivals, reinsurance, MSC 60G55, JEL G22
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib MathFinLib.PoissonThinning
open scoped NNReal ENNReal

namespace MathFinLib.Examples.MergedClaims

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Independent claim streams of rates `3` and `2` a month together are a Poisson process of rate
`5`. -/
theorem merged_claims {motor home : ℝ≥0 → Ω → ℕ} (hm : IsPoissonProcess motor 3 μ)
    (hh : IsPoissonProcess home 2 μ)
    (hind : IndepFun (fun ω t ↦ motor t ω) (fun ω t ↦ home t ω) μ) :
    IsPoissonProcess (fun t ω ↦ motor t ω + home t ω) 5 μ := by
  have h := hm.add hh hind
  rwa [show (3 : ℝ≥0) + 2 = 5 by norm_num] at h

/-- Claims arrive at rate `5` and each is large (`true`) with probability `1/5`, independently. The
large claims and the others are independent Poisson processes of rates `1` and `4`. -/
theorem split_claims {N : ℝ≥0 → Ω → ℕ} {large : ℕ → Ω → Bool} (hN : IsPoissonProcess N 5 μ)
    (hY : ∀ i, Measurable (large i)) (hind : iIndepFun large μ)
    (hid : ∀ i, IdentDistrib (large i) (large 0) μ μ)
    (hNY : IndepFun (fun ω t ↦ N t ω) (fun ω i ↦ large i ω) μ)
    (hp : μ (large 0 ⁻¹' {true}) = ((1 / 5 : ℝ≥0) : ℝ≥0∞)) :
    IsPoissonProcess (fun t ω ↦ marksIn large {true} (N t ω) ω) 1 μ ∧
      IsPoissonProcess (fun t ω ↦ marksIn large {true}ᶜ (N t ω) ω) 4 μ ∧
      IndepFun (fun ω t ↦ marksIn large {true} (N t ω) ω)
        (fun ω t ↦ marksIn large {true}ᶜ (N t ω) ω) μ := by
  have h := hN.thinned_streams hY hind hid hNY (measurableSet_singleton true)
  have h1 : (1 / 5 : ℝ≥0) * 5 = 1 := by norm_num
  have h4 : (1 - 1 / 5 : ℝ≥0) * 5 = 4 := by
    rw [show (1 - 1 / 5 : ℝ≥0) = 4 / 5 from tsub_eq_of_eq_add (by norm_num)]
    norm_num
  rw [hp, ENNReal.toNNReal_coe, h1, h4] at h
  exact h

end MathFinLib.Examples.MergedClaims
