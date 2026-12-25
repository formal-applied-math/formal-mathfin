/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla, Yang Ye
-/
module

public import MathFinLib.Probability.Laws.ErlangSum
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.StrongLaw

/-!
# The Poisson marginal law from the arrival-time construction

Saporito, Theorem 3.3.5: the counting process built from iid `Exp(r)`
interarrival times has `Poisson(r·t)` one-time marginals. This is the
construction route the textbook itself uses to *build* the Poisson process —
and none of it is in Mathlib: there is no counting process, no link between
arrival times and counts, and no Gamma-CDF difference identity.

The count is tied to the interarrival times by `IsArrivalCount ξ N μ`: almost surely, at every
time `t ≥ 0`, `n ≤ N t` exactly when the `n`-th arrival time is at most `t`. A Poisson process
counts the arrivals of its own interarrival times (`IsPoissonProcess.isArrivalCount`,
`Probability/Jumps/PoissonInterarrivalIID.lean`), so the hypotheses below can be met at every rate.
Conversely the waiting times have a count as soon as their arrivals do not accumulate, for example
if they are nonnegative and i.i.d. with a finite positive mean, whatever their law.

This file derives the marginal from the construction:

* the `k`-th arrival time `T k = ξ₀ + ⋯ + ξ_{k−1}` has the `Erlang(k, r) =
  gammaMeasure k r` law (`map_arrivalTime_eq_gammaMeasure`, from the Gamma
  convolution identity);
* the counting event `{N t = k}` is, almost surely, the difference
  `{T k ≤ t} \ {T (k+1) ≤ t}`;
* the analytic heart: the **Gamma-CDF difference identity**

  `∫₀ᵗ γ_a − ∫₀ᵗ γ_{a+1} = e^{−rt} (rt)ᵃ / Γ(a + 1)`

  where `γ_a` is the `Gamma(a, r)` density, for every real shape `a > 0` — proved by
  the fundamental theorem of calculus applied to `Φ_a(u) = (ru)ᵃ e^{−ru}/Γ(a + 1)`,
  whose derivative telescopes to exactly `γ_a − γ_{a+1}`. The Poisson law is the case
  of natural shapes.

## Main definitions

* `arrivalTime ξ n`: the `n`-th arrival time `∑_{k<n} ξₖ` of the waiting times `ξ`.
* `IsArrivalCount ξ N μ`: `N` counts the arrivals of the waiting times `ξ`.
* `arrivalCount ξ t`: the number of arrivals by time `t`, as a function of the waiting times.

## Main results

* `map_arrivalTime_eq_gammaMeasure`: for i.i.d. `Exp(r)` waiting times the `n`-th arrival time,
  `n ≥ 1`, has the Erlang law `gammaMeasure n r`.
* `IsArrivalCount.measure_le_count`: `P(n ≤ N t) = P(Sₙ ≤ t)` for the `n`-th arrival time `Sₙ`.
* `isArrivalCount_arrivalCount_of_tendsto`, `isArrivalCount_arrivalCount_of_iid`: nonnegative
  waiting times whose arrival times tend to infinity are counted by `arrivalCount ξ`; this holds for
  identically distributed, pairwise independent waiting times with a finite positive mean.
* `PoissonCounting.map_count_eq_poissonMeasure` — for iid `Exp(r)`
  interarrivals and the counting process they generate,
  `N t ∼ Poisson(r·t)` (Theorem 3.3.5, fully derived). That the count is a Poisson process, with
  independent increments, is `IsArrivalCount.exists_isPoissonProcess`
  (`Probability/Jumps/PoissonWaitingTimes`).

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem 3.3.5

## Tags

Poisson process, counting process, Erlang distribution, Gamma distribution, interarrival times,
Poisson marginal law, MSC 60G55, MSC 60E05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal Nat

/-! ### Counting arrivals -/

section ArrivalCount

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ξ : ℕ → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ}

/-- The `n`-th **arrival time** `∑_{k<n} ξₖ` of the waiting times `ξ`. -/
def arrivalTime (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, ξ k ω

/-- `N` **counts the arrivals** of the waiting times `ξ`: almost surely, at every time `t`, at least
`n` arrivals have happened exactly when the `n`-th arrival time is at most `t`. -/
def IsArrivalCount (ξ : ℕ → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (μ : Measure Ω) : Prop :=
  ∀ᵐ ω ∂μ, ∀ (t : ℝ≥0) n, n ≤ N t ω ↔ arrivalTime ξ n ω ≤ t

lemma measurable_arrivalTime_of_measurable (hξ : ∀ i, Measurable (ξ i)) (n : ℕ) :
    Measurable (arrivalTime ξ n) :=
  Finset.measurable_fun_sum _ fun i _ ↦ hξ i

/-- **The number of arrivals by time `t`** of the waiting times `ξ`: the largest `n` whose arrival
time `∑_{k<n} ξₖ` is at most `t`. It is `0` if there are infinitely many arrivals by time `t`. -/
noncomputable def arrivalCount (ξ : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℕ :=
  sSup {n | arrivalTime ξ n ω ≤ t}

/-- The number of arrivals by time `t` of measurable waiting times is measurable. -/
theorem measurable_arrivalCount (hξ : ∀ i, Measurable (ξ i)) (t : ℝ≥0) :
    Measurable (arrivalCount ξ t) := by
  classical
  have h : arrivalCount ξ t = fun ω ↦ ⨆ n, if arrivalTime ξ n ω ≤ t then n else 0 := by
    refine funext fun ω ↦ congrArg sSup (Set.ext fun n ↦ ⟨fun hn ↦ ⟨n, ite_eq_left hn⟩, ?_⟩)
    rintro ⟨m, rfl⟩
    by_cases hm : arrivalTime ξ m ω ≤ t
    · simp [hm]
    · simp only [hm, ite_false]
      simp [arrivalTime]
  rw [h]
  exact Measurable.iSup fun n ↦ Measurable.ite
    (measurableSet_le (measurable_arrivalTime_of_measurable hξ n) measurable_const)
    measurable_const measurable_const

/-- **Arrivals which do not accumulate have a count**: if the waiting times are almost surely
nonnegative and the arrival times almost surely tend to infinity, then `arrivalCount ξ` counts the
arrivals of `ξ`. -/
theorem isArrivalCount_arrivalCount_of_tendsto (h0 : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ ξ i ω)
    (htop : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ arrivalTime ξ n ω) atTop atTop) :
    IsArrivalCount ξ (arrivalCount ξ) μ := by
  filter_upwards [h0, htop] with ω h1 h2 t n
  have hmono : Monotone fun n ↦ arrivalTime ξ n ω := fun a b h ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun i _ _ ↦ h1 i
  have hbdd : BddAbove {n | arrivalTime ξ n ω ≤ t} := by
    obtain ⟨m, hm⟩ := eventually_atTop.1 (h2.eventually_gt_atTop (t : ℝ))
    exact ⟨m, fun k hk ↦ le_of_not_ge fun h ↦ (hm k h).not_ge hk⟩
  have hne : {n | arrivalTime ξ n ω ≤ t}.Nonempty := ⟨0, by simp [arrivalTime]⟩
  exact ⟨fun h ↦ (hmono h).trans (Nat.sSup_mem hne hbdd), fun h ↦ le_csSup hbdd h⟩

/-- **The count of a renewal process**: pairwise independent, identically distributed waiting times
which are almost surely nonnegative and integrable with a positive mean are counted by
`arrivalCount ξ`. By the strong law of large numbers the `n`-th arrival time grows like `n` times
the mean. -/
theorem isArrivalCount_arrivalCount_of_iid (hint : Integrable (ξ 0) μ)
    (hpos : 0 < ∫ ω, ξ 0 ω ∂μ) (hind : Pairwise fun i j ↦ IndepFun (ξ i) (ξ j) μ)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ) (h0 : ∀ᵐ ω ∂μ, 0 ≤ ξ 0 ω) :
    IsArrivalCount ξ (arrivalCount ξ) μ := by
  refine isArrivalCount_arrivalCount_of_tendsto
    (ae_all_iff.2 fun i ↦ (hid i).symm.ae_mem_snd measurableSet_Ici h0) ?_
  filter_upwards [strong_law_ae_real ξ hint hind hid] with ω hω
  refine Tendsto.congr' ?_ (hω.pos_mul_atTop hpos tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn)

namespace IsArrivalCount

/-- Almost surely the count at time `t` is `k` exactly when `t` lies between the `k`-th arrival
and the next. -/
theorem ae_eq_iff (hN : IsArrivalCount ξ N μ) (t : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ k, N t ω = k ↔ arrivalTime ξ k ω ≤ t ∧ (t : ℝ) < arrivalTime ξ (k + 1) ω := by
  filter_upwards [hN] with ω h k
  rw [← h t k, ← not_le, ← h t (k + 1)]
  lia

/-- A process that counts the arrivals of `ξ` is almost surely `arrivalCount ξ`, for all times at
once. -/
theorem ae_eq_arrivalCount (hN : IsArrivalCount ξ N μ) :
    ∀ᵐ ω ∂μ, ∀ t, N t ω = arrivalCount ξ t ω := by
  filter_upwards [hN] with ω h t
  have : {n | arrivalTime ξ n ω ≤ t} = Set.Iic (N t ω) := Set.ext fun n ↦ (h t n).symm
  rw [arrivalCount, this, csSup_Iic]

/-- The count at a time is a random variable up to a null set. -/
theorem aemeasurable_count (hN : IsArrivalCount ξ N μ) (hξ : ∀ i, Measurable (ξ i)) (t : ℝ≥0) :
    AEMeasurable (N t) μ :=
  ⟨_, measurable_arrivalCount hξ t, hN.ae_eq_arrivalCount.mono fun _ h ↦ h t⟩

/-- What is independent of the waiting times is independent of the whole path of the count. -/
theorem indepFun_path (hN : IsArrivalCount ξ N μ) {E : Type*} [MeasurableSpace E] {X : Ω → E}
    (hind : IndepFun (fun ω i ↦ ξ i ω) X μ) : IndepFun (fun ω t ↦ N t ω) X μ := by
  have h : Measurable fun (x : ℕ → ℝ) t ↦ arrivalCount (fun i (y : ℕ → ℝ) ↦ y i) t x :=
    measurable_pi_iff.2 fun t ↦ measurable_arrivalCount (fun i ↦ measurable_pi_apply i) t
  refine (hind.comp h measurable_id).congr ?_ .rfl
  filter_upwards [hN.ae_eq_arrivalCount] with ω h1
  exact funext fun t ↦ (h1 t).symm

/-- What is independent of the waiting times is independent of the count at each time. -/
theorem indepFun (hN : IsArrivalCount ξ N μ) (t : ℝ≥0) {E : Type*} [MeasurableSpace E] {X : Ω → E}
    (hind : IndepFun (fun ω i ↦ ξ i ω) X μ) : IndepFun (N t) X μ :=
  (hN.indepFun_path hind).comp (measurable_pi_apply t) measurable_id

end IsArrivalCount

end ArrivalCount

section ArrivalLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ξ : ℕ → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ}

namespace IsArrivalCount

/-- At least `n` arrivals by time `t` has the probability that the `n`-th arrival time is at most
`t`: `P(n ≤ N t) = P(Sₙ ≤ t)`. -/
theorem measure_le_count (hN : IsArrivalCount ξ N μ) (t : ℝ≥0) (n : ℕ) :
    μ {ω | n ≤ N t ω} = μ {ω | arrivalTime ξ n ω ≤ t} :=
  measure_congr (Filter.eventuallyEqSet_iff.2 (hN.mono fun _ h ↦ h t n))

end IsArrivalCount

/-- **The `n`-th arrival time of independent exponential waiting times is Erlang**: for i.i.d.
`Exp(r)` waiting times and `n ≥ 1` it has the law `gammaMeasure n r`. -/
theorem map_arrivalTime_eq_gammaMeasure [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    (hξ : ∀ i, Measurable (ξ i)) (hlaw : ∀ i, μ.map (ξ i) = expMeasure r) (hind : iIndepFun ξ μ)
    {n : ℕ} (hn : n ≠ 0) : μ.map (arrivalTime ξ n) = gammaMeasure n r := by
  have h := ErlangSum.map_sum_iidExp hr hξ hlaw hind (Finset.range n)
    (Finset.nonempty_range_iff.mpr hn)
  rwa [show (∑ i ∈ Finset.range n, ξ i) = arrivalTime ξ n from
      funext fun ω ↦ Finset.sum_apply ω (Finset.range n) ξ, Finset.card_range] at h

end ArrivalLaw

namespace PoissonCounting

variable {r t : ℝ}

/-! ### Integrability of the Gamma density -/

/-- The Gamma density is integrable. -/
lemma integrable_gammaPDFReal {a : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (gammaPDFReal a r) := by
  refine ⟨(stronglyMeasurable_gammaPDFReal a r).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (gammaPDFReal_nonneg ha hr))]
  exact (lintegral_gammaPDF_eq_one ha hr).trans_lt ENNReal.one_lt_top

/-! ### The Gamma CDF as an interval integral -/

/-- The `Gamma(a, r)` measure of `Iic t` is the interval integral of its density over `[0, t]` (the
density vanishes on negatives). -/
lemma gammaMeasure_Iic {a : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : 0 ≤ t) :
    gammaMeasure a r (Set.Iic t)
      = ENNReal.ofReal (∫ s in (0:ℝ)..t, gammaPDFReal a r s) := by
  rw [show gammaMeasure a r = volume.withDensity (gammaPDF a r) from rfl,
    withDensity_apply _ measurableSet_Iic,
    lintegral_Iic_eq_lintegral_Iio_add_Icc _ ht,
    lintegral_gammaPDF_of_nonpos le_rfl, zero_add,
    show gammaPDF a r = fun s ↦ ENNReal.ofReal (gammaPDFReal a r s) from rfl,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gammaPDFReal ha hr).integrableOn
      (Filter.Eventually.of_forall (gammaPDFReal_nonneg ha hr)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]

/-! ### The Gamma-CDF difference identity (the analytic heart) -/

/-- The telescoping antiderivative: on `s > 0`, `Φ_a(u) = (ru)ᵃ e^{−ru}/Γ(a + 1)`
has derivative `γ_a(s) − γ_{a+1}(s)` (Gamma densities), for every shape `a > 0`. -/
lemma hasDerivAt_gamma_antideriv {a : ℝ} (ha : 0 < a) (hr : 0 < r) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u : ℝ ↦ (r * u) ^ a * rexp (-(r * u)) / Real.Gamma (a + 1))
      (gammaPDFReal a r s - gammaPDFReal (a + 1) r s) s := by
  have h1 := ((hasDerivAt_id s).const_mul r).rpow_const (p := a) (Or.inl (mul_pos hr hs).ne')
  have h2 := ((hasDerivAt_id s).const_mul r).neg.exp
  refine ((h1.mul h2).div_const (Real.Gamma (a + 1))).congr_deriv ?_
  have hG := (Real.Gamma_pos_of_pos ha).ne'
  simp only [gammaPDFReal, ite_eq_left hs.le, id, mul_one, Real.Gamma_add_one ha.ne',
    add_sub_cancel_right, Real.rpow_add_one hr.ne', Real.mul_rpow hr.le hs.le,
    Real.rpow_sub_one hr.ne', Real.rpow_sub_one hs.ne', Pi.neg_apply]
  field_simp
  ring

/-- **Gamma-CDF difference identity.** For `a > 0`, `r > 0`, `t ≥ 0`:
`∫₀ᵗ γ_a − ∫₀ᵗ γ_{a+1} = e^{−rt} (rt)ᵃ / Γ(a + 1)`. For a natural shape `a = k` the Poisson pmf
appears as the telescoping gap between consecutive Erlang CDFs. -/
lemma integral_gammaPDFReal_sub_succ {a : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, gammaPDFReal a r s) - ∫ s in (0:ℝ)..t, gammaPDFReal (a + 1) r s
      = rexp (-(r * t)) * (r * t) ^ a / Real.Gamma (a + 1) := by
  have h1 := (integrable_gammaPDFReal ha hr).intervalIntegrable (a := 0) (b := t)
  have h2 := (integrable_gammaPDFReal (add_pos ha one_pos) hr).intervalIntegrable (a := 0) (b := t)
  rw [← intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ?_ (fun s hs ↦ hasDerivAt_gamma_antideriv ha hr hs.1) (h1.sub h2)]
  · rw [mul_zero, Real.zero_rpow ha.ne', zero_mul, zero_div, sub_zero]
    ring
  · exact Continuous.continuousOn (((continuous_const.mul continuous_id).rpow_const
      fun _ ↦ Or.inr ha.le).mul (by fun_prop) |>.div_const _)

/-- The base case against zero: `∫₀ᵗ γ_1 = 1 − e^{−rt}` (the exponential
CDF). -/
lemma integral_gammaPDFReal_one (hr : 0 < r) (ht : 0 ≤ t) :
    ∫ s in (0:ℝ)..t, gammaPDFReal 1 r s = 1 - rexp (-(r * t)) := by
  have hderiv : ∀ s ∈ Set.uIcc (0:ℝ) t,
      HasDerivAt (fun u : ℝ ↦ -rexp (-(r * u))) (gammaPDFReal 1 r s) s := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    have h := hasDerivAt_neg_exp_mul_exp (r := r) (x := s)
    convert h using 1
    simp only [gammaPDFReal, ite_eq_left hs.1]
    rw [Real.Gamma_one, Real.rpow_one, sub_self, Real.rpow_zero]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (integrable_gammaPDFReal one_pos hr).intervalIntegrable]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  ring

/-! ### The marginal law of the counting process -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Theorem 3.3.5 (Poisson marginal law), fully derived from the arrival
construction.** Let `ξ i` be iid `Exp(rate)` interarrival times and `N` the
count of their arrivals (`IsArrivalCount`: `n ≤ N t` iff the `n`-th arrival has
happened by `t`). Then `N t ∼ Poisson(rate · t)`.

The proof composes the Erlang law of the arrival times (the Gamma convolution
identity) with the Gamma-CDF difference identity. -/
theorem map_count_eq_poissonMeasure [IsProbabilityMeasure μ]
    {rate : ℝ≥0} (hrate : 0 < rate)
    {ξ : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (ξ i))
    (hlaw : ∀ i, μ.map (ξ i) = expMeasure rate)
    (hindep : iIndepFun ξ μ)
    {N : ℝ≥0 → Ω → ℕ} (hcount : IsArrivalCount ξ N μ) (t : ℝ≥0) :
    μ.map (N t) = poissonMeasure (rate * t) := by
  have hr : (0 : ℝ) < rate := NNReal.coe_pos.mpr hrate
  have ht : (0 : ℝ) ≤ t := t.2
  have hTmeas : ∀ k, Measurable (arrivalTime ξ k) := measurable_arrivalTime_of_measurable hmeas
  -- arrival events and their measures
  have hF : ∀ k : ℕ, k ≠ 0 → μ {ω | arrivalTime ξ k ω ≤ t}
      = ENNReal.ofReal (∫ s in (0:ℝ)..t, gammaPDFReal k rate s) := by
    intro k hk
    have hmap : μ {ω | arrivalTime ξ k ω ≤ t} = μ.map (arrivalTime ξ k) (Set.Iic (t : ℝ)) := by
      rw [Measure.map_apply (hTmeas k) measurableSet_Iic]
      rfl
    rw [hmap, map_arrivalTime_eq_gammaMeasure hr hmeas hlaw hindep hk,
      gammaMeasure_Iic (by positivity) hr ht]
  -- at least `k` arrivals by time `t` is the `k`-th arrival event, up to a null set
  have hge : ∀ k : ℕ, {ω | k ≤ N t ω} =ᵐ[μ] {ω | arrivalTime ξ k ω ≤ t} := fun k ↦
    Filter.eventuallyEqSet_iff.2 (hcount.mono fun ω h ↦ h t k)
  have hdiff : ∀ k : ℕ, μ ((N t) ⁻¹' {k})
      = μ {ω | arrivalTime ξ k ω ≤ t} - μ {ω | arrivalTime ξ (k + 1) ω ≤ t} := by
    intro k
    have hpre : (N t) ⁻¹' {k} = {ω | k ≤ N t ω} \ {ω | k + 1 ≤ N t ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      lia
    have hnull : NullMeasurableSet {ω | k + 1 ≤ N t ω} μ :=
      (measurableSet_le (hTmeas (k + 1)) measurable_const).nullMeasurableSet.congr
        (hge (k + 1)).symm
    rw [hpre, measure_sdiff
        (Set.ofPred_subset_ofPred.2 fun ω (h : k + 1 ≤ N t ω) ↦ (Nat.le_succ k).trans h) hnull
        (measure_ne_top μ _), measure_congr (hge k), measure_congr (hge (k + 1))]
  -- assemble per singleton
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply_of_aemeasurable (hcount.aemeasurable_count hmeas t)
      (measurableSet_singleton k),
    poissonMeasure_singleton, hdiff k]
  have hco : ((rate * t : ℝ≥0) : ℝ) = (rate : ℝ) * t := rfl
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · -- k = 0 : survival of the first arrival
    have hT0 : {ω | arrivalTime ξ 0 ω ≤ t} = Set.univ := by
      ext ω
      simp [arrivalTime]
    have hexp_le : rexp (-((rate : ℝ) * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg rate.coe_nonneg ht))
    rw [hT0, measure_univ, hF 1 one_ne_zero,
      show ((1 : ℕ) : ℝ) = (1 : ℝ) from Nat.cast_one,
      integral_gammaPDFReal_one hr ht,
      show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from ENNReal.ofReal_one.symm,
      ← ENNReal.ofReal_sub 1 (by linarith)]
    norm_num [hco]
  · -- k ≥ 1 : the Gamma-CDF difference identity
    have hk : k ≠ 0 := Nat.pos_iff_ne_zero.mp hkpos
    have hnn : 0 ≤ ∫ s in (0:ℝ)..t, gammaPDFReal (k + 1 : ℕ) rate s :=
      intervalIntegral.integral_nonneg ht fun s _ ↦
        gammaPDFReal_nonneg (by positivity) hr s
    rw [hF k hk, hF (k + 1) (Nat.succ_ne_zero k),
      ← ENNReal.ofReal_sub _ hnn,
      Nat.cast_succ, integral_gammaPDFReal_sub_succ (by positivity) hr ht, hco,
      Real.rpow_natCast, Real.Gamma_nat_eq_factorial]

end PoissonCounting

end MathFinLib
