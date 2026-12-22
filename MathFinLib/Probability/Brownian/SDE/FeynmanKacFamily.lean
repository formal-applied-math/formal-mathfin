/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonItoLocal

/-! # Feynman–Kac for a finite state driven by a Brownian family

Let `Y` be an `ι`-indexed continuous Itô process driven by a finite Brownian family `B` on one
filtration (`ItoProc`), `Yⁱ_t = yⁱ + ∫ aⁱ ds + ∑ⱼ ∫ bⁱʲ dBⱼ`. If `u` is `C²` on `ℝ^ι` and the
generator

`L u = ∑ᵢ aⁱ ∂ᵢu + ½ ∑ᵢₖ (∑ⱼ bⁱʲ bᵏʲ) ∂ᵢₖu`

vanishes along the state, `u` bounded along the state, then `𝔼[u(Y_T)] = u(y)`
(`integral_eq_of_generator_eq_zero`). There is no bound on the derivatives of `u`: the localised
Itô formula `ito_formula_localised` stops the state at its exit time from a ball, where the
stochastic integral has mean zero, and the exit times are eventually `T` on a path continuous on
`[0, T]`, so dominated convergence passes to the limit.

Time and discounting are carried by a **clock coordinate** `c : ι`, a state with `Y_c(t) = t`,
drift `1` and no diffusion (the clock of the Heston state is one). With coefficients that are the
feedback of the state, `aⁱ = bⁱ(Y)` and `bⁱʲ = σⁱʲ(Y)`, and `u` solving, on a set `S` that the
state does not leave,

`∑ᵢ bⁱ ∂ᵢu + ½ ∑ᵢₖ (∑ⱼ σⁱʲ σᵏʲ) ∂ᵢₖu − r u = 0`

(the term of the clock being `∂ₜu`), the discounted value is constant in expectation:
`𝔼[e^{−rT} u(Y_T)] = u(y)` (`feynman_kac_family`). The discount `e^{−r Y_c}` is `discount`, and
the generator of `discount · u` is `discount · (L u − r u)` (`generator_discount_mul`).

## Main definitions

* `generator`: the generator `L f(z)` for the coefficients `a`, `A = (∑ⱼ bⁱʲ bᵏʲ)`.
* `discount`: `z ↦ e^{−r z_c}`.

## Main results

* `integral_eq_of_generator_eq_zero`: `𝔼[f(Y_T)] = f(y)` when `L f = 0` along the state.
* `generator_discount_mul`: `L (discount · u) = discount · (L u − r u)`.
* `feynman_kac_family`: `𝔼[e^{−rT} u(Y_T)] = u(y)` for `u` solving the equation.

## Scope

This is the verification direction: `u` is given. The state is a finite family of real
coordinates; the statement covers every model whose state is an `ItoProc`. The equation is
required on a set `S` the state stays in, and `u` bounded on `S`, so that the growth condition is
boundedness along the state, not a polynomial bound.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 5.7.6
* [B. Oksendal, *Stochastic Differential Equations*][Oksendal2003], Theorem 8.2.1

## Tags

Feynman–Kac formula, backward Kolmogorov equation, parabolic PDE, Itô process, localisation,
verification theorem, MSC 60H30, MSC 35K10
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto
namespace CommonIto

open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable
  MathFinLib.FilteredIto.CommonCovariation MathFinLib.FilteredIto.CommonOptional
open scoped NNReal ENNReal

local notation "leb" => MathFinLib.ItoIntegralL2.timeMeasure

section Generator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The generator `∑ᵢ aⁱ ∂ᵢf + ½ ∑ᵢₖ Aⁱᵏ ∂ᵢₖf` of a diffusion with drift `a` and diffusion
matrix `A = (∑ⱼ bⁱʲ bᵏʲ)`, at the point `z`. -/
def generator (a : ι → ℝ) (A : ι → ι → ℝ) (f : (ι → ℝ) → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ i, pd f i z * a i + (1 / 2) * ∑ i, ∑ k, pd2 f i k z * A i k

/-- The discount `z ↦ e^{−r z_c}` along the clock coordinate `c`. -/
def discount (r : ℝ) (c : ι) (z : ι → ℝ) : ℝ := Real.exp (-r * z c)

omit [DecidableEq ι] in
theorem hasFDerivAt_discount (r : ℝ) (c : ι) (z : ι → ℝ) :
    HasFDerivAt (discount r c)
      (discount r c z • ((-r) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) c)) z :=
  ((hasFDerivAt_apply c z).const_mul (-r)).exp

omit [DecidableEq ι] in
theorem contDiff_discount (r : ℝ) (c : ι) {n : WithTop ℕ∞} : ContDiff ℝ n (discount r c) :=
  Real.contDiff_exp.comp (contDiff_const.mul
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) c).contDiff)

theorem pd_mul {g h : (ι → ℝ) → ℝ} {z : ι → ℝ} (hg : DifferentiableAt ℝ g z)
    (hh : DifferentiableAt ℝ h z) (i : ι) :
    pd (fun w ↦ g w * h w) i z = g z * pd h i z + h z * pd g i z := by
  simp only [pd]
  change (fderiv ℝ (g * h) z) _ = _
  rw [(hg.hasFDerivAt.mul hh.hasFDerivAt).fderiv]
  simp

theorem pd_discount (r : ℝ) (c i : ι) (z : ι → ℝ) :
    pd (discount r c) i z = if i = c then -r * discount r c z else 0 := by
  by_cases h : i = c
  · subst h
    simp [pd, (hasFDerivAt_discount r i z).fderiv, mul_comm]
  · simp [pd, (hasFDerivAt_discount r c z).fderiv, h, Ne.symm h]

/-- The first partials of `discount · u`. -/
theorem pd_discount_mul {u : (ι → ℝ) → ℝ} {z : ι → ℝ} (hu : DifferentiableAt ℝ u z)
    (r : ℝ) (c i : ι) :
    pd (fun w ↦ discount r c w * u w) i z
      = discount r c z * (pd u i z - if i = c then r * u z else 0) := by
  rw [pd_mul (contDiff_discount r c (n := 1)).differentiable_one.differentiableAt hu, pd_discount]
  by_cases h : i = c <;> simp [h] <;> ring

/-- The second partials of a function are the partials of its partials. -/
theorem pd2_eq_pd_pd {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (i k : ι) (z : ι → ℝ) :
    pd2 f i k z = pd (fun w ↦ pd f k w) i z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable_one).differentiableAt
  simp only [pd, pd2]
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-- The second partials, off the clock, of `discount · u` are `discount` times those of `u`. -/
theorem pd2_discount_mul {u : (ι → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (r : ℝ) {c i k : ι}
    (hi : i ≠ c) (hk : k ≠ c) (z : ι → ℝ) :
    pd2 (fun w ↦ discount r c w * u w) i k z = discount r c z * pd2 u i k z := by
  have hdu (w : ι → ℝ) : DifferentiableAt ℝ u w :=
    (hu.differentiable (by norm_num)).differentiableAt
  have hk' : (fun w ↦ pd (fun v ↦ discount r c v * u v) k w)
      = fun w ↦ discount r c w * pd u k w := by
    funext w
    rw [pd_discount_mul (hdu w)]
    simp [hk]
  have hpk : DifferentiableAt ℝ (fun w ↦ pd u k w) z := by
    have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiable_one).differentiableAt
    exact hd.clm_apply (differentiableAt_const _)
  rw [pd2_eq_pd_pd (((contDiff_discount r c).mul hu)) i k z, hk',
    pd_mul (contDiff_discount r c (n := 1)).differentiable_one.differentiableAt hpk,
    pd_discount, pd2_eq_pd_pd hu]
  simp [hi]

/-- **The generator of the discounted function.** If the clock coordinate has drift `1` and no
diffusion, then `L (discount · u) = discount · (L u − r u)`. -/
theorem generator_discount_mul {u : (ι → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (r : ℝ) (c : ι)
    (a : ι → ℝ) (A : ι → ι → ℝ) (hac : a c = 1) (hAc : ∀ k, A c k = 0 ∧ A k c = 0)
    (z : ι → ℝ) :
    generator a A (fun w ↦ discount r c w * u w) z
      = discount r c z * (generator a A u z - r * u z) := by
  have hdu (w : ι → ℝ) : DifferentiableAt ℝ u w :=
    (hu.differentiable (by norm_num)).differentiableAt
  have h1 : ∑ i, pd (fun w ↦ discount r c w * u w) i z * a i
      = discount r c z * ∑ i, pd u i z * a i - discount r c z * (r * u z) := by
    have : ∀ i, pd (fun w ↦ discount r c w * u w) i z * a i
        = discount r c z * (pd u i z * a i)
          - if i = c then discount r c z * (r * u z) else 0 := by
      intro i
      rw [pd_discount_mul (hdu z)]
      by_cases h : i = c
      · subst h; simp [hac]; ring
      · simp [h]; ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have h2 : ∑ i, ∑ k, pd2 (fun w ↦ discount r c w * u w) i k z * A i k
      = discount r c z * ∑ i, ∑ k, pd2 u i k z * A i k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hi : i = c
    · subst hi; simp [(hAc k).1]
    by_cases hk : k = c
    · subst hk; simp [(hAc i).2]
    · rw [pd2_discount_mul hu r hi hk]; ring
  simp only [generator, h1, h2]
  ring

end Generator

section Dynkin

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] [DecidableEq J] {B : J → ℝ≥0 → Ω → ℝ}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Dynkin's formula with vanishing generator.** Let `Y` be an `ι`-indexed Itô process driven
by a Brownian family, `f` a `C²` function bounded along the state, with generator
`∑ᵢ aⁱ ∂ᵢf + ½ ∑ᵢₖ (∑ⱼ bⁱʲ bᵏʲ) ∂ᵢₖf` vanishing along the state on `[0, T]`. Then
`𝔼[f(Y_T)] = f(y)`. The state is stopped at its exit time from the `ℓ¹`-ball of radius `n`
(`ito_formula_localised`), which is `T` for large `n` on a path continuous on `[0, T]`. -/
theorem integral_eq_of_generator_eq_zero
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω)
    {T : ℝ≥0} {Y : ι → ℝ≥0 → Ω → ℝ} {y : ι → ℝ} {a : ι → ℝ≥0 → Ω → ℝ}
    {b : ι → J → ℝ≥0 → Ω → ℝ} {φ : ι → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hY : ItoProc hB T Y y a b φ) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) {C : ℝ}
    (hbdd : ∀ᵐ ω ∂μ, ∀ s ≤ T, |f (fun l ↦ Y l s ω)| ≤ C)
    (hgen : ∀ᵐ ω ∂μ, ∀ s ≤ T, generator (fun i ↦ a i s ω)
      (fun i k ↦ ∑ m, b i m s ω * b k m s ω) f (fun l ↦ Y l s ω) = 0) :
    ∫ ω, f (fun i ↦ Y i T ω) ∂μ = f y := by
  set N₀ : ℕ := ⌈∑ i, |y i|⌉₊ + 1 with hN₀
  have hN : ∀ k : ℕ, ∑ i, |y i| < ((k + N₀ : ℕ) : ℝ) := fun k ↦ by
    push_cast
    have := Nat.le_ceil (∑ i, |y i|)
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [hN₀]; push_cast; linarith
  set G : ℕ → Ω → ℝ := fun k ω ↦ f (fun i ↦ Y i (exitTime T (fun t ω ↦ ∑ i, |Y i t ω|)
    ((k + N₀ : ℕ) : ℝ) ω) ω) with hG
  -- the stopped identity: `G k` is `f y` plus a centred integrable variable
  have hstop : ∀ k, Integrable (G k) μ ∧ ∫ ω, G k ω ∂μ = f y := by
    intro k
    obtain ⟨M, hM, hM0, hid⟩ := ito_formula_localised hB hBc hY hf (hN k)
    have hae : G k =ᵐ[μ] fun ω ↦ f y + M ω := by
      filter_upwards [hid, hgen] with ω h1 h2
      rw [hG]
      simp only
      rw [h1]
      have hz : ∫ s in Set.Ioc 0 (exitTime T (fun t ω ↦ ∑ i, |Y i t ω|) ((k + N₀ : ℕ) : ℝ) ω),
          (∑ i, pd f i (fun l ↦ Y l s ω) * a i s ω
            + (1 / 2) * ∑ i, ∑ k, pd2 f i k (fun l ↦ Y l s ω)
              * ∑ m, b i m s ω * b k m s ω) ∂leb = 0 := by
        refine (setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (0 : ℝ)) fun s hs ↦
          h2 s (hs.2.trans (exitTime_le _ _ _ _))).trans (by simp)
      rw [hz, add_zero]
    refine ⟨((integrable_const (f y)).add hM).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_add (integrable_const _) hM, hM0]
    simp
  -- the limit of the stopped values
  have hlim : Tendsto (fun k ↦ ∫ ω, G k ω ∂μ) atTop
      (𝓝 (∫ ω, f (fun i ↦ Y i T ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun k ↦ (hstop k).1.aestronglyMeasurable) (integrable_const C) (fun k ↦ ?_) ?_
    · filter_upwards [hbdd] with ω h
      exact (Real.norm_eq_abs _).trans_le (h _ (exitTime_le _ _ _ _))
    · filter_upwards [ae_all_iff.mpr fun i ↦ (hY.proc i).cont] with ω hc
      have hgc : ContinuousOn (fun t ↦ ∑ i, |Y i t ω|) (Set.Icc 0 T) :=
        continuousOn_finsetSum _ fun i _ ↦ continuous_abs.comp_continuousOn (hc i)
      have h := (tendsto_add_atTop_nat N₀).eventually
        (eventually_exitTime_eq (g := fun t ω ↦ ∑ i, |Y i t ω|) (ω := ω) hgc)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h] with k hk
      simp only [hG]
      rw [hk]
  exact (tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr fun k ↦ (hstop k).2.symm))

end Dynkin

section FeynmanKac

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] [DecidableEq J] {B : J → ℝ≥0 → Ω → ℝ}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Feynman–Kac for a finite state driven by a Brownian family (verification form).** Let
`Y` be an `ι`-indexed Itô process driven by the Brownian family `B` whose coefficients are the
feedback of the state, `aⁱ = bⁱ(Y)` and `bⁱʲ = σⁱʲ(Y)`, with a clock coordinate `c` (`Y_c(t) = t`,
drift `1`, no diffusion) and a set `S` which the state does not leave on `[0, T]`. If `u` is `C²`,
bounded on `S`, and for `z ∈ S`

`∑ᵢ bⁱ(z) ∂ᵢu(z) + ½ ∑ᵢₖ (∑ⱼ σⁱʲσᵏʲ)(z) ∂ᵢₖu(z) − r u(z) = 0`,

then `𝔼[e^{−rT} u(Y_T)] = u(y)`. The term of the clock coordinate in the first sum is `∂ₜu`. -/
theorem feynman_kac_family
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω)
    {T : ℝ≥0} {Y : ι → ℝ≥0 → Ω → ℝ} {y : ι → ℝ} {a : ι → ℝ≥0 → Ω → ℝ}
    {b : ι → J → ℝ≥0 → Ω → ℝ} {φ : ι → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hY : ItoProc hB T Y y a b φ) (c : ι) (hclock : ∀ s ω, Y c s ω = s) (hy : y c = 0)
    (bf : ι → (ι → ℝ) → ℝ) (σf : ι → J → (ι → ℝ) → ℝ)
    (ha : ∀ i s ω, a i s ω = bf i (fun l ↦ Y l s ω))
    (hb : ∀ i m s ω, b i m s ω = σf i m (fun l ↦ Y l s ω))
    (hbc : ∀ z, bf c z = 1) (hσc : ∀ m z, σf c m z = 0)
    (S : Set (ι → ℝ)) (hS : ∀ᵐ ω ∂μ, ∀ s ≤ T, (fun l ↦ Y l s ω) ∈ S)
    {r : ℝ} {u : (ι → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) {Cu : ℝ} (hbu : ∀ z ∈ S, |u z| ≤ Cu)
    (hpde : ∀ z ∈ S, ∑ i, bf i z * pd u i z
      + (1 / 2) * ∑ i, ∑ k, (∑ m, σf i m z * σf k m z) * pd2 u i k z - r * u z = 0) :
    ∫ ω, Real.exp (-r * T) * u (fun i ↦ Y i T ω) ∂μ = u y := by
  have hf : ContDiff ℝ 2 (fun w ↦ discount r c w * u w) := (contDiff_discount r c).mul hu
  have hfb : ∀ᵐ ω ∂μ, ∀ s ≤ T, |discount r c (fun l ↦ Y l s ω) * u (fun l ↦ Y l s ω)|
      ≤ Real.exp (|r| * T) * Cu := by
    filter_upwards [hS] with ω hω s hs
    have hsT : (s : ℝ) ≤ T := by exact_mod_cast hs
    have hs0 : (0 : ℝ) ≤ s := s.2
    rw [abs_mul, discount, abs_of_pos (Real.exp_pos _)]
    simp only [hclock]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (hbu _ (hω s hs)) (abs_nonneg _) (Real.exp_pos _).le
    calc -r * s ≤ |r| * s := mul_le_mul_of_nonneg_right (neg_le_abs r) hs0
      _ ≤ |r| * T := mul_le_mul_of_nonneg_left hsT (abs_nonneg r)
  have hgen : ∀ᵐ ω ∂μ, ∀ s ≤ T, generator (fun i ↦ a i s ω)
      (fun i k ↦ ∑ m, b i m s ω * b k m s ω) (fun w ↦ discount r c w * u w)
      (fun l ↦ Y l s ω) = 0 := by
    filter_upwards [hS] with ω hω s hs
    have hpd := hpde _ (hω s hs)
    have e1 : ∑ i, pd u i (fun l ↦ Y l s ω) * bf i (fun l ↦ Y l s ω)
        = ∑ i, bf i (fun l ↦ Y l s ω) * pd u i (fun l ↦ Y l s ω) :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have e2 : ∑ i, ∑ k, pd2 u i k (fun l ↦ Y l s ω)
          * ∑ m, σf i m (fun l ↦ Y l s ω) * σf k m (fun l ↦ Y l s ω)
        = ∑ i, ∑ k, (∑ m, σf i m (fun l ↦ Y l s ω) * σf k m (fun l ↦ Y l s ω))
          * pd2 u i k (fun l ↦ Y l s ω) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [generator_discount_mul hu r c _ _ (by simp only [ha, hbc]) (fun k ↦ by simp [hb, hσc])]
    simp only [generator, ha, hb]
    rw [e1, e2, hpd, mul_zero]
  have := integral_eq_of_generator_eq_zero hB hBc hY hf hfb hgen
  simpa [discount, hclock, hy] using this

end FeynmanKac

end CommonIto
end MathFinLib.FilteredIto
