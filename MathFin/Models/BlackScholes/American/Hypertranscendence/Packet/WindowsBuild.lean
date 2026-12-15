/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.WindowsData
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Test
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Normalizing tests at the positive frequency centers

At each positive center `n ρ` this module chooses a bump test equal to `1` near `n ρ` and
supported in `spectralBand ρ n`, takes the packet tests of `packet_tests` at the frequencies `k +
  1`, and
rescales them so that their limits pick out the coefficient `coeff n a` of a represented pair
`(f, a)`. If `Represents T ρ A` is closed under products and under derivatives (with the Euler
jets of the power series), the result is a `FourierWindows (-ρ)` structure for that relation.

## Main results

* `windows_of_closure`: for `0 < ρ`, `A ≠ 0`, and `Represents T ρ A` closed under products and
  derivatives, some `W : FourierWindows (-ρ)` has `W.R = Represents T ρ A`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Fourier window, bump function, normalization, Laplace representation, MSC 44A10, MSC 12H05
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet
open Filter Set MeasureTheory PowerSeries CauchyWindow AlgebraicSeries
open scoped Topology ContDiff FourierTransform
noncomputable section

variable {T ρ : ℝ} {A : ℂ}

private theorem center_test (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n) :
    ∃ χ, Test (Ioi 0) χ ∧ Test (spectralBand ρ n) χ ∧
      χ =ᶠ[𝓝 (n*ρ)] (fun _ => 1) := by
  let φ : ContDiffBump (n*ρ) := ⟨ρ/4, ρ/2, by linarith, by linarith⟩
  let χ := fun t => (φ t : ℂ)
  have hc : HasCompactSupport χ :=
    φ.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hd : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp φ.contDiff
  have hs : tsupport χ ⊆ tsupport φ := by
    apply closure_mono
    intro x hx
    exact fun hz => hx (by simp [χ, hz])
  rw [φ.tsupport_eq] at hs
  have hs' : tsupport χ ⊆ spectralBand ρ n := by
    intro x hx
    have hu : |x - n*ρ| ≤ ρ/2 := by
      simpa only [Metric.mem_closedBall, Real.dist_eq] using hs hx
    exact ⟨by linarith [(abs_le.mp hu).1], by linarith [(abs_le.mp hu).2]⟩
  refine ⟨χ, ⟨hd, hc, ?_⟩, ⟨hd, hc, hs'⟩, ?_⟩
  · intro x hx
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact show 0 < x from by nlinarith [(hs' hx).1]
  · filter_upwards [φ.eventuallyEq_one] with x hx
    simp [χ, hx]

private theorem test_iter {s : Set ℝ} {χ : ℝ → ℂ} (hχ : Test s χ) (j : ℕ) :
    Test s (iteratedDeriv j χ) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hχ
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ⟨(contDiff_infty_iff_deriv.mp ih.smooth).2, ih.compact.deriv,
      tsupport_deriv_subset.trans ih.sub⟩

private def sample (k : ℕ) : ℝ := (k:ℝ) + 1

private theorem sample_top : Tendsto sample atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
    (tendsto_natCast_atTop_atTop (R := ℝ))

private def reciprocal (k : ℕ) : ℂ := (-(K * sample k))⁻¹

private theorem multiplier_ne (k : ℕ) : -(K * sample k) ≠ (0:ℂ) := by
  have hs : 0 < sample k := by unfold sample; positivity
  exact neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hs.ne'))

private theorem reciprocal_small : Tendsto reciprocal atTop (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp sample_top.inv_tendsto_atTop
  unfold reciprocal
  simpa [Function.comp_def, mul_inv_rev, mul_comm] using h.mul_const (-K)⁻¹

private def factor (ρ : ℝ) (A : ℂ) (n k : ℕ) : ℂ :=
  (rayWeight (order n) (sample k) : ℂ) * phase (-sample k) (n*ρ) / A^n

private theorem test_limit {χ : ℝ → ℂ} {n : ℕ} (hn : 0 < n) (hA : A ≠ 0)
    (hχ : Test (spectralBand ρ n) χ) (he : χ =ᶠ[𝓝 (n*ρ)] (fun _ => 1))
    {J : ℕ → ℕ → ((ℝ → ℂ) →ₗ[ℂ] ℂ)}
    (hJ : ∀ k, PacketTests T ρ χ (sample k) (J k))
    {f : ℝ → ℂ} {a : PowerSeries ℂ} (hf : Represents T ρ A f a) (j : ℕ) :
    Tendsto (fun k => factor ρ A n k * J k j f) atTop
      (𝓝 (if j = 0 then coeff n a else 0)) := by
  rcases hf with ⟨rfl,rfl⟩ | ⟨w,hw,_,hm⟩
  · simp only [fun k => (hJ k).one, mul_zero, coeff_one, ite_eq_right hn.ne', ite_self]
    exact tendsto_const_nhds
  have ht := (hm n).peak n hn le_rfl _ (test_iter hχ j)
  unfold limit at ht
  rw [he.iteratedDeriv_eq j, iteratedDeriv_const] at ht
  have ht' := (ht.comp sample_top).div_const (A^n)
  have heq : (A^n * coeff n a * (if j = 0 then 1 else 0)) / A^n =
      (if j = 0 then coeff n a else 0) := by
    split
    · rw [mul_one, mul_div_cancel_left₀ _ (pow_ne_zero n hA)]
    · simp
  rw [heq] at ht'
  apply ht'.congr'
  filter_upwards with k
  rw [Function.comp_apply, (hJ k).rep hw, factor]
  ring

private theorem test_parts {χ : ℝ → ℂ} {J : ℕ → ((ℝ → ℂ) →ₗ[ℂ] ℂ)}
    {k : ℕ} (hJ : PacketTests T ρ χ (sample k) J)
    {f : ℝ → ℂ} {a : PowerSeries ℂ} (hf : Represents T ρ A f a) (j l : ℕ) (c : ℂ) :
    reciprocal k * (c * J j (fun t => (t : ℂ)^(l+1) * f t)) =
      (c * J j (fun t => (t : ℂ)^l * f t)) -
      reciprocal k * (c * J (j+1) (fun t => (t : ℂ)^l * f t)) := by
  have hf' : f = 1 ∨ ∃ w, Rep T ρ f w := by
    rcases hf with ⟨hf,_⟩ | ⟨w,hw,_⟩
    · exact Or.inl hf
    · exact Or.inr ⟨w,hw⟩
  have ht : (fun t : ℝ => (t : ℂ)^(l+1) * f t) =
      (fun t : ℝ => (t : ℂ) * ((t : ℂ)^l * f t)) := by
    funext t
    rw [pow_succ', mul_assoc]
  rw [ht, hJ.parts hf' l j, reciprocal]
  generalize hm : -(K * (sample k : ℂ)) = m
  have hm' : m ≠ 0 := hm ▸ multiplier_ne k
  field_simp

/-- Assemble normalized Fourier windows from vertical tests, assuming `Represents T ρ A` is
closed under products and derivatives. -/
theorem windows_of_closure (T : ℝ) (hρ : 0 < ρ) (hA : A ≠ 0)
    (hp : ∀ {f g a b}, Represents T ρ A f a → Represents T ρ A g b →
      Represents T ρ A (f*g) (a*b))
    (hd : ∀ {f a}, Represents T ρ A f a → ∀ {m : ℕ} (i : Fin m),
      Represents T ρ A (iteratedDeriv i.val f) ((-(ρ:ℂ)) ^ i.val • eulerJet a i)) :
    ∃ W : FourierWindows (-(ρ:ℂ)), W.R = Represents T ρ A := by
  have hall : ∀ n : ℕ,
      ∃ (χ : ℝ → ℂ) (J : ℕ → ℕ → ((ℝ → ℂ) →ₗ[ℂ] ℂ)),
        0 < n → Test (spectralBand ρ n) χ ∧ χ =ᶠ[𝓝 (n*ρ)] (fun _ => 1) ∧
          ∀ k : ℕ, PacketTests T ρ χ (sample k) (J k) := by
    intro n
    by_cases hn : 0 < n
    · obtain ⟨χ,hpos,hχ,he⟩ := center_test hρ hn
      choose J hJ using fun k => packet_tests T ρ hpos (sample k)
      exact ⟨χ,J,fun _ => ⟨hχ,he,hJ⟩⟩
    · exact ⟨0,0,fun h => (hn h).elim⟩
  choose χ J hJ using hall
  refine ⟨{
    R := Represents T ρ A
    unit := Or.inl ⟨rfl,rfl⟩
    product := hp
    jets := hd
    J := fun n j k => factor ρ A n k • J n k j
    z := reciprocal
    nz := fun k => inv_ne_zero (multiplier_ne k)
    small := reciprocal_small
    tail := ?_
    base := ?_
    parts := ?_
  }, rfl⟩
  · intro n hn g hg k
    rw [LinearMap.smul_apply, ((hJ n hn).2.2 k).zero g hg, smul_zero]
  · intro f a hf n hn j
    obtain ⟨hχ,he,htest⟩ := hJ n hn
    exact test_limit hn hA hχ he htest hf j
  · intro f a hf n hn j k l
    exact test_parts ((hJ n hn).2.2 k) hf j l (factor ρ A n k)

end
end MathFin.BlackScholes.AmericanPut.Hyper.Packet
