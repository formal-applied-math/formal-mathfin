/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.Continuation
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.QSplit
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Continuation from the original integral identity

The master identity is one equation between the rate transform of a kernel of the log gap and
`source (r) / z` on the half-plane `re z < 0`, with `source` entire and `r` the principal rate.
A rate sheet is a preconnected region carrying analytic continuations of the rate parameter and
of the first `n` power transforms of the log gap, which agree with the defining integrals only
near a base point in `re z < 0`. On each sheet the weighted trace equation of degree `n` follows
from the master identity by analytic uniqueness: the bound on the real part lets the nonlinear
remainder be integrated on the whole sheet, and the individual terms may continue to different
values on different sheets.

## Main definitions

* `principalRate k h z`: `-speed k h + √(speed k h ^ 2 - z)`, principal branch.
* `MasterIdentity k h source`: `source` is entire and the master identity holds on `re z < 0`.
* `RateSheet k h n`: a sheet of continued power transforms and rate parameter.

## Main results

* `RateSheet.trace_eq`: under `MasterIdentity`, the weighted trace equation of degree `n ≥ 1`
  holds at every point of a sheet.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, Laplace transform, analytic continuation, identity theorem,
MSC 35R35, MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper

open Filter Set
open scoped Topology
noncomputable section

/-- The principal rate parameter `-speed k h + √(speed k h ^ 2 - z)`, with the principal branch
of the complex square root. -/
def principalRate (k h : ℝ) (z : ℂ) : ℂ :=
  -(speed k h : ℂ) + Complex.sqrt ((speed k h : ℂ)^2 - z)

/-- The master identity: `source` is entire, and on the left half-plane `re z < 0` the rate
transform of the `qKernel` of the log gap equals `source (principalRate k h z) / z`. -/
structure MasterIdentity (k h : ℝ) (source : ℂ → ℂ) : Prop where
  entire : AnalyticOnNhd ℂ source univ
  identity : ∀ z : ℂ, z.re < 0 →
    rateTransform 0 (fun t => qKernel (negativeRootMagnitude k h) (principalRate k h z) (logGap k
      h t)) z =
      source (principalRate k h z) / z

/-- A connected region carrying one choice of the continued power transforms
and rate parameter. Different sheets may start at different base points. -/
structure RateSheet (k h : ℝ) (n : ℕ) where
  /-- The region of the sheet. -/
  U : Set ℂ
  connected : IsPreconnected U
  /-- The base point, in `re z < 0`, near which the continuations agree with the integrals. -/
  z : ℂ
  mem : z ∈ U
  neg : z.re < 0
  bound : ∀ x ∈ U, x.re < ((n+1 : ℕ) : ℝ) * speed k h ^ 2
  ne : ∀ x ∈ U, x ≠ 0
  /-- The continued rate parameter. -/
  r : ℂ → ℂ
  r_analytic : AnalyticOnNhd ℂ r U
  r_germ : r =ᶠ[𝓝 z] principalRate k h
  /-- The continued transform of the `m`-th power of the log gap, for `1 ≤ m ≤ n`. -/
  P : ℕ → ℂ → ℂ
  P_analytic : ∀ m, 1 ≤ m → m ≤ n → AnalyticOnNhd ℂ (P m) U
  P_germ : ∀ m, 1 ≤ m → m ≤ n →
    P m =ᶠ[𝓝 z] rateTransform 0 (logGap k h ^ m)

variable {k h : ℝ} {n : ℕ} {source : ℂ → ℂ}

namespace RateSheet

variable (d : RateSheet k h n)

private theorem initial_eq (hk : 0 < k) (hh : 0 ≤ h) (hn : 1 ≤ n)
    (hm : MasterIdentity k h source) :
    (fun x => d.P 1 x + ∑ m ∈ Finset.Icc 2 n, recurrenceCoeff (negativeRootMagnitude k h) (d.r x)
      m * d.P m x)
      =ᶠ[𝓝 d.z] fun x => source (d.r x) / x -
        remainderTransform k h (negativeRootMagnitude k h) n (d.r x) x := by
  have hP : ∀ᶠ x in 𝓝 d.z, ∀ m ∈ Finset.Icc 1 n,
      d.P m x = rateTransform 0 (logGap k h ^ m) x :=
    (eventually_all_finset _).mpr fun m hm =>
      d.P_germ m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
  filter_upwards [d.r_germ, hP,
    Complex.continuous_re.continuousAt.eventually (gt_mem_nhds d.neg)] with x hr hp hx
  have hx' : x.re < 0 := hx
  rw [hr, ← hm.identity x hx', qKernel_rate_split hk hh (hx'.trans_le (sq_nonneg _)) _ _ hn,
    hp 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩), pow_one]
  unfold remainderTransform
  rw [add_sub_cancel_right]
  congr 1
  apply Finset.sum_congr rfl
  intro m hmem
  obtain ⟨h₂,hn'⟩ := Finset.mem_Icc.mp hmem
  rw [hp m (Finset.mem_Icc.mpr ⟨by omega,hn'⟩)]

theorem trace_eq (hk : 0 < k) (hh : 0 ≤ h) (hn : 1 ≤ n) (hm : MasterIdentity k h source)
    {x : ℂ} (hx : x ∈ d.U) :
    d.P 1 x + ∑ m ∈ Finset.Icc 2 n, recurrenceCoeff (negativeRootMagnitude k h) (d.r x) m * d.P m
      x =
      source (d.r x) / x - remainderTransform k h (negativeRootMagnitude k h) n (d.r x) x := by
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) ?_ ?_ d.connected d.mem
    (d.initial_eq hk hh hn hm) hx
  · intro w hw
    apply (d.P_analytic 1 le_rfl hn w hw).add
    apply Finset.analyticAt_fun_sum
    intro m hmem
    obtain ⟨h₂,hn'⟩ := Finset.mem_Icc.mp hmem
    have hq : AnalyticAt ℂ (fun y => recurrenceCoeff (negativeRootMagnitude k h) (d.r y) m) w := by
      have hr := d.r_analytic w hw
      unfold recurrenceCoeff weight
      fun_prop
    exact hq.mul (d.P_analytic m (by omega) hn' w hw)
  · intro w hw
    have hr := d.r_analytic w hw
    exact (((hm.entire _ (mem_univ _)).comp hr).div analyticAt_id (d.ne w hw)).sub
      (logGapRemainder_analyticOnNhd (x := id) hk hh _ n analyticAt_id hr (d.bound w hw))

end RateSheet

end
end MathFinLib.BlackScholes.AmericanPut.Hyper
