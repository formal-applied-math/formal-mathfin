/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# Using the library: two safe names under a Student-t and a Gaussian copula

Two names each default within the horizon with the same small probability `p`. A bank joins them
with a Gaussian copula of correlation `r ∈ [0, 1)`. A second bank uses a Student-t copula with the
same default probabilities, and a correlation and `ν` degrees of freedom of its own. The question is
by how much the two disagree on the probability that both names default, as the names get safer.

They disagree without bound. Under the Student-t copula the second name defaults, given that the
first does, with a probability that tends to the tail dependence coefficient `λ > 0`. Under the
Gaussian copula that probability tends to `0`. So for every factor `M`, the Student-t joint default
probability is more than `M` times the Gaussian one once `p` is small enough. This holds for every
Student-t correlation in `(−1, 1)` and every Gaussian correlation in `[0, 1)`, for instance at 30%
in both models with four degrees of freedom. At `r = 0` the Gaussian copula is independence, so two
names with a Student-t copula are not independent, at `ρ = 0` as well.

## Main results

* `tendsto_secondDefault`: the second default given the first, as `p → 0⁺`.
* `eventually_mul_jointDefault_lt`: the Student-t joint default probability exceeds every multiple
  of the Gaussian one.
* `eventually_mul_sq_lt`: the same against independent names.
* `sample_checked`: both correlations 30%, four degrees of freedom, a factor of 10.

## What the library supplies

* `tendsto_studentTCopula_lowerTail`, `studentTTailDependence_pos`: the tail dependence of the
  Student-t copula and its sign.
* `tendsto_gaussianFactorCopula_lowerTail`: the Gaussian copula has none.
* `gaussianFactorCopula_zero`, `independenceCopula_real_Iic`: the Gaussian copula at loading `0`.

## What it does not

The default probability below which the factor `M` is reached is shown to exist and is not computed.
There are two names with one common default probability; portfolios, recoveries and prices are not
modelled.

## References

The parameters are illustrative.

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 18, Theorem 18.4;
  Example 18.3 compares the two copulas at 30% correlation and four degrees of freedom on the
  tranches of a large portfolio, which this file does not price

## Tags

Student-t copula, Gaussian copula, joint default, tail dependence, model risk, MSC 91G40, MSC 62H05
-/

@[expose] public section

namespace MathFinLib.Examples.JointDefaultStudentT

open MeasureTheory Set Filter Topology

variable {r ρ ν : ℝ}

/-- The probability that both names default under the copula `C`, when each does with probability
`p`: name `i` defaults when its uniform `Uᵢ` is at most `p`. -/
noncomputable def jointDefault (C : Measure (Fin 2 → ℝ)) (p : ℝ) : ℝ :=
  C.real {u | u 0 ≤ p ∧ u 1 ≤ p}

/-- **The second default given the first**, as the names get safer: it tends to `λ` under the
Student-t copula and to `0` under the Gaussian copula with correlation `r ∈ [0, 1)`, whose loading
is `√r`. -/
theorem tendsto_secondDefault (hρ : ρ ^ 2 < 1) (hν : 0 < ν) (hr : r ∈ Ico 0 1) :
    Tendsto (fun p ↦ jointDefault (studentTCopula ρ ν) p / p) (𝓝[>] 0)
      (𝓝 (studentTTailDependence ρ ν)) ∧
    Tendsto (fun p ↦ jointDefault (gaussianFactorCopula 2 √r) p / p) (𝓝[>] 0) (𝓝 0) :=
  ⟨tendsto_studentTCopula_lowerTail hρ hν,
    tendsto_gaussianFactorCopula_lowerTail (by rw [Real.sq_sqrt hr.1]; exact hr.2) zero_ne_one⟩

/-- **The Gaussian copula understates the joint default of two safe names by any factor**: for every
`M`, once `p` is small enough the Student-t joint default probability is more than `M` times the
Gaussian one. -/
theorem eventually_mul_jointDefault_lt (hρ : ρ ^ 2 < 1) (hν : 0 < ν) (hr : r ∈ Ico 0 1) (M : ℝ) :
    ∀ᶠ p in 𝓝[>] 0,
      M * jointDefault (gaussianFactorCopula 2 √r) p < jointDefault (studentTCopula ρ ν) p := by
  obtain ⟨ht, hg⟩ := tendsto_secondDefault hρ hν hr
  have hlim := ht.sub (hg.const_mul M)
  rw [mul_zero, sub_zero] at hlim
  filter_upwards [hlim.eventually_const_lt (studentTTailDependence_pos ρ hν),
    self_mem_nhdsWithin] with p hp hp0
  rw [← mul_div_assoc, ← sub_div] at hp
  exact sub_pos.1 ((div_pos_iff_of_pos_right hp0).1 hp)

/-- **A Student-t pair is never close to independent in the tail**, at `ρ = 0` as well: its joint
default probability exceeds every multiple of `p²` once `p` is small enough. -/
theorem eventually_mul_sq_lt (hρ : ρ ^ 2 < 1) (hν : 0 < ν) (M : ℝ) :
    ∀ᶠ p in 𝓝[>] 0, M * p ^ 2 < jointDefault (studentTCopula ρ ν) p := by
  filter_upwards [eventually_mul_jointDefault_lt hρ hν (r := 0) (by norm_num) M,
    Ioo_mem_nhdsGT one_pos] with p hp hp1
  convert hp using 2
  rw [Real.sqrt_zero, gaussianFactorCopula_zero, jointDefault,
    show {u : Fin 2 → ℝ | u 0 ≤ p ∧ u 1 ≤ p} = Iic fun _ ↦ p by ext u; simp [Pi.le_def],
    independenceCopula_real_Iic _ fun _ ↦ ⟨hp1.1.le, hp1.2.le⟩, Fin.prod_univ_two, sq]

/-- With 30% correlation in both models and four degrees of freedom, there is a default probability
below which the Student-t model gives the joint default more than ten times the Gaussian
probability. -/
theorem sample_checked :
    ∃ p₀ > 0, ∀ p ∈ Ioo 0 p₀,
      10 * jointDefault (gaussianFactorCopula 2 √(3 / 10)) p <
        jointDefault (studentTCopula (3 / 10) 4) p := by
  obtain ⟨p₀, hp₀, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_mul_jointDefault_lt (ρ := 3 / 10) (ν := 4) (r := 3 / 10) (by norm_num) (by norm_num)
      (by norm_num) 10)
  exact ⟨p₀, hp₀, fun _ hp ↦ h hp⟩

end MathFinLib.Examples.JointDefaultStudentT
