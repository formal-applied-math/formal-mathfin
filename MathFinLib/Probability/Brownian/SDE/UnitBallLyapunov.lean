/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoJet

/-!
# A Lyapunov function for two diffusions in the unit ball

Two points `x`, `y` of the closed unit ball of `ℝⁿ` move with one Brownian motion,

`dx = a dt + u dB`, `dy = a' dt + v dB`, `u² = g (1 - |x|²)`, `v² = g (1 - |y|²)`, `u v ≥ 0`.

The size of the noise vanishes at the sphere like the square root of the distance to it, so the
noise of `x - y` is not bounded by a multiple of `|x - y|`, and the estimate for Lipschitz
coefficients does not apply. This module gives a function of the pair that replaces it. Write

`U = 1 - |x|²`, `V = 1 - |y|²`, `ρ = |x - y|²`, `N = √(ε² + (U - V)² + V² ρ)`,

`F = 64 n N (5 - log (δ + ρ + N)) + √(δ + ρ)`.

If the drifts are bounded and Lipschitz in the sense of the three hypotheses of
`exists_generator_lyapunov_le`, with constant `L`, and `g ≤ G`, then the drift of `F` is at most

`C r (5 - 2 log r) + C (5 - log δ) η + C (δ + ε) / √δ`, `r = |x - y|`,

with `C` depending only on `n`, `G` and `L`, and with an error `η ≤ 1` that tends to zero as `ε → 0`
at each pair of points. Since `F ≥ r`, and `F` tends to zero with `ε` and then `δ` where `x = y`,
Osgood's lemma for the modulus `r (5 - 2 log r)` finishes a uniqueness proof
(`UnitBallUniqueness.lean`).

## The four estimates

* The drift of `N` is at most of the order of `r`, up to `η` (`drift_rounded_le`): the second-order
  terms of `√(ε² + (U - V)² + V² ρ)` cancel up to that order.
* The logarithm gives a negative term, `-Γ / (4 q)` with `q = δ + ρ + N` and with the squared noise
  `Γ` of `N` (`drift_log_le`).
* The drift of `√(δ + ρ)` contains the bad term `n (u - v)² / (2 √(δ + ρ))` (`drift_sqrt_le`).
* That term is at most `16 n Γ / q` up to the order of `r` (`sq_div_le`), so the negative term pays
  for it.

They are inequalities between real numbers. The rules `HasIto` of `ItoJet.lean` give the drift of
`F` in terms of these numbers.

## Main definitions

* `UnitBall.sqDist`, `UnitBall.depthL`, `UnitBall.depthR`, `UnitBall.rounded`: `ρ`, `U`, `V`, `N`.
* `UnitBall.lyapunov`: the function `F`. `UnitBall.defect`: the error `η`.
* `UnitBall.ballPairs`: the pairs of points of the closed unit ball.
* `UnitBall.pairNoise`: the noise matrix of the pair.

## Main results

* `UnitBall.contDiff_lyapunov`: `F` is `C²` on the whole space.
* `UnitBall.sqrt_sqDist_le_lyapunov`, `UnitBall.lyapunov_le_of_sqDist_eq_zero`: `|x - y| ≤ F` on the
  ball, and the size of `F` where `x = y`.
* `UnitBall.generator_lyapunov_le`, `UnitBall.exists_generator_lyapunov_le`: the drift of `F`, with
  explicit constants and with one constant for all `g ≤ G`.

## References

* [D. DeBlassie, *Uniqueness for diffusions degenerating at the boundary of a smooth bounded
  set*][DeBlassie2004]
* [J. M. Swart, *Pathwise uniqueness for a SDE with non-Lipschitz coefficients*][Swart2002]

## Tags

Lyapunov function, degenerate diffusion, unit ball, pathwise uniqueness, generator, MSC 60H10,
MSC 60J60
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto.UnitBall

open MathFinLib.FilteredIto.CommonIto

/-! ### Inequalities between real numbers

`d` stands for `u - v`, `W` for `U - V`, `r` for `|x - y|` and `ρ` for `r²`. -/

section Scalar

variable {g U V u v d W r ρ N ε : ℝ}

/-- `(u - v) (u + v) = g (U - V)`. -/
lemma sub_mul_add_eq (hu : u ^ 2 = g * U) (hv : v ^ 2 = g * V) :
    (u - v) * (u + v) = g * (U - V) := by linear_combination hu - hv

/-- `d² ≤ g |W|`. -/
lemma sq_sub_le (hg : 0 ≤ g) (hu : u ^ 2 = g * U) (hv : v ^ 2 = g * V) (huv : 0 ≤ u * v) :
    (u - v) ^ 2 ≤ g * |U - V| := by
  have h := sub_mul_add_eq hu hv
  have h1 : |u - v| ≤ |u + v| := by
    rw [← sq_le_sq]; nlinarith
  calc (u - v) ^ 2 = |u - v| * |u - v| := by rw [← abs_mul, ← sq, abs_sq]
    _ ≤ |u - v| * |u + v| := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = g * |U - V| := by rw [← abs_mul, h, abs_mul, abs_of_nonneg hg]

/-- `|v d| ≤ g |W|`. -/
lemma abs_mul_sub_le (hg : 0 ≤ g) (hu : u ^ 2 = g * U) (hv : v ^ 2 = g * V) (huv : 0 ≤ u * v) :
    |v * (u - v)| ≤ g * |U - V| := by
  have h := sub_mul_add_eq hu hv
  have h1 : |v| ≤ |u + v| := by
    rw [← sq_le_sq]; nlinarith [sq_nonneg u]
  calc |v * (u - v)| = |u - v| * |v| := by rw [abs_mul, mul_comm]
    _ ≤ |u - v| * |u + v| := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = g * |U - V| := by rw [← abs_mul, h, abs_mul, abs_of_nonneg hg]

/-- `V d² ≤ g W²`. -/
lemma mul_sq_sub_le (hg : 0 ≤ g) (hu : u ^ 2 = g * U) (hv : v ^ 2 = g * V) (huv : 0 ≤ u * v) :
    V * (u - v) ^ 2 ≤ g * (U - V) ^ 2 := by
  rcases hg.eq_or_lt with h0 | h0
  · have hu0 : u = 0 := by rw [← h0, zero_mul] at hu; exact pow_eq_zero_iff two_ne_zero |>.1 hu
    have hv0 : v = 0 := by rw [← h0, zero_mul] at hv; exact pow_eq_zero_iff two_ne_zero |>.1 hv
    simp [hu0, hv0, ← h0]
  · have h := abs_mul_sub_le hg hu hv huv
    have h2 : (v * (u - v)) ^ 2 ≤ (g * |U - V|) ^ 2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
    rw [mul_pow, mul_pow, sq_abs, hv] at h2
    nlinarith

/-- One column of the noise. The vector `(ε, W, S)` with `S = V (x - y)` has the length `N`. Its
noise has the component `w` along `W`, the squared length `s` along the coordinates of `S` and the
product `B` with `S`, and `Nm` is the noise of `N`. The part of `w² + s` that is orthogonal to
`(ε, W, S)` is at most `2 w² (ε² + V² ρ) / N² + 2 s`. -/
lemma column_upper {w s B Nm : ℝ} (hN : 0 < N) (hN2 : N ^ 2 = ε ^ 2 + W ^ 2 + V ^ 2 * ρ)
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hB : B ^ 2 ≤ V ^ 2 * ρ * s) (hNm : N * Nm = W * w + B) :
    w ^ 2 + s - Nm ^ 2 ≤ 2 * (w ^ 2 * ((ε ^ 2 + V ^ 2 * ρ) / N ^ 2)) + 2 * s := by
  have h1 : |2 * (W * w * B)| ≤ w ^ 2 * (V ^ 2 * ρ) + s * W ^ 2 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 4 * (W * w) ^ 2)
    nlinarith [sq_nonneg (w ^ 2 * (V ^ 2 * ρ) - s * W ^ 2)]
  have h2 := (abs_le.1 h1).1
  have hN' : 0 < N ^ 2 := by positivity
  have h3 : N ^ 2 * Nm ^ 2 = (W * w + B) ^ 2 := by rw [← hNm]; ring
  refine le_of_mul_le_mul_left ?_ hN'
  have h4 : N ^ 2 * (2 * (w ^ 2 * ((ε ^ 2 + V ^ 2 * ρ) / N ^ 2)) + 2 * s)
      = 2 * w ^ 2 * (ε ^ 2 + V ^ 2 * ρ) + 2 * s * N ^ 2 := by field_simp
  rw [h4]
  have h5 : N ^ 2 * (w ^ 2 + s - Nm ^ 2) = N ^ 2 * (w ^ 2 + s) - (W * w + B) ^ 2 := by
    rw [← h3]; ring
  rw [h5, hN2]
  nlinarith [mul_nonneg (sq_nonneg w) (sq_nonneg ε), mul_nonneg hs (sq_nonneg ε),
    mul_nonneg hs (mul_nonneg (sq_nonneg V) hρ), sq_nonneg B]

/-- In the setting of `column_upper`, the noise of `N` is at least a multiple of the noise of `W`,
up to the noise of `S`. -/
lemma column_lower {w s B Nm : ℝ} (hN : 0 < N) (hN2 : N ^ 2 = ε ^ 2 + W ^ 2 + V ^ 2 * ρ)
    (hs : 0 ≤ s) (hB : B ^ 2 ≤ V ^ 2 * ρ * s) (hNm : N * Nm = W * w + B) :
    W ^ 2 / (2 * N ^ 2) * w ^ 2 - s ≤ Nm ^ 2 := by
  have hN' : 0 < N ^ 2 := by positivity
  have h3 : N ^ 2 * Nm ^ 2 = (W * w + B) ^ 2 := by rw [← hNm]; ring
  refine le_of_mul_le_mul_left ?_ hN'
  rw [h3]
  have h4 : N ^ 2 * (W ^ 2 / (2 * N ^ 2) * w ^ 2 - s) = W ^ 2 * w ^ 2 / 2 - N ^ 2 * s := by
    field_simp
  rw [h4, hN2]
  nlinarith [sq_nonneg (W * w + 2 * B), mul_nonneg hs (sq_nonneg ε), mul_nonneg hs (sq_nonneg W)]

/-- **The drift of `N`** is at most of the order of `r`, up to the error `8 g |W| ε² / N³`. Here
`LW`, `LV` are the drifts of `W` and `V`, `ζ = (x - y) · (a - a')`, `Γw`, `S2`, `Γ` are the squared
noises of `W`, `V (x - y)` and `N`, and `cr` is the bracket of `V` with `x - y`. -/
lemma drift_rounded_le {L n LW LV ζ cr Γw S2 Γ LN : ℝ} (hg : 0 ≤ g) (hL : 0 ≤ L) (hn : 0 ≤ n)
    (hN : 0 < N) (hN2 : N ^ 2 = ε ^ 2 + W ^ 2 + V ^ 2 * r ^ 2) (hV0 : 0 ≤ V) (hV1 : V ≤ 1)
    (hr : 0 ≤ r) (hWr : |W| ≤ 2 * r) (hd : d ^ 2 ≤ g * |W|) (hVd : V * d ^ 2 ≤ g * W ^ 2)
    (hvd : |v * d| ≤ g * |W|) (hv : v ^ 2 = g * V)
    (hLW : |LW| ≤ (2 * L + 2 * n * g) * r) (hLV : |LV| ≤ 2 * L + n * g) (hζ : |ζ| ≤ L * r ^ 2)
    (hcr : |cr| ≤ 2 * (|v| * r))
    (hΓw : Γw ≤ 8 * (d ^ 2 + v ^ 2 * r ^ 2))
    (hS2 : S2 ≤ 2 * n * (V ^ 2 * d ^ 2) + 8 * (v ^ 2 * r ^ 2))
    (hQ : Γw + S2 - Γ ≤ 2 * (Γw * ((ε ^ 2 + V ^ 2 * r ^ 2) / N ^ 2)) + 2 * S2)
    (hLN : 2 * N * LN = 2 * W * LW + 2 * V ^ 2 * ζ + 2 * V * r ^ 2 * LV + 2 * V * d * cr
      + (Γw + S2 - Γ)) :
    LN ≤ (5 * L + 7 * n * g + 28 * g) * r + 8 * g * (|W| * ε ^ 2 / N ^ 3) := by
  have hWN : |W| ≤ N := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (V * r)]) hN.le
  have hVr : V * r ≤ N := le_of_sq_le_sq (by nlinarith [sq_nonneg W, sq_nonneg ε]) hN.le
  have hVr0 : 0 ≤ V * r := mul_nonneg hV0 hr
  have hW0 := abs_nonneg W
  have hWsq : W ^ 2 = |W| * |W| := by rw [← sq, sq_abs]
  have hNr : 0 ≤ N * r := mul_nonneg hN.le hr
  -- the drift terms
  have t1 : W * LW ≤ (2 * L + 2 * n * g) * (N * r) := by
    calc W * LW ≤ |W| * |LW| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ N * ((2 * L + 2 * n * g) * r) := mul_le_mul hWN hLW (abs_nonneg _) hN.le
      _ = _ := by ring
  have t2 : V ^ 2 * ζ ≤ L * (N * r) := by
    calc V ^ 2 * ζ ≤ V ^ 2 * (L * r ^ 2) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans hζ) (sq_nonneg _)
      _ = L * (V * ((V * r) * r)) := by ring
      _ ≤ L * (1 * (N * r)) := by gcongr
      _ = _ := by ring
  have t3 : V * r ^ 2 * LV ≤ (2 * L + n * g) * (N * r) := by
    calc V * r ^ 2 * LV ≤ V * r ^ 2 * (2 * L + n * g) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans hLV) (by positivity)
      _ = (2 * L + n * g) * ((V * r) * r) := by ring
      _ ≤ (2 * L + n * g) * (N * r) := by gcongr
  have t4 : V * d * cr ≤ 4 * g * (N * r) := by
    calc V * d * cr ≤ |V * d * cr| := le_abs_self _
      _ = V * |d| * |cr| := by rw [abs_mul, abs_mul, abs_of_nonneg hV0]
      _ ≤ V * |d| * (2 * (|v| * r)) := by gcongr
      _ = 2 * ((V * r) * |v * d|) := by rw [abs_mul]; ring
      _ ≤ 2 * (N * (g * (2 * r))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hVr (hvd.trans ?_) (abs_nonneg _) hN.le)
          zero_le_two
        gcongr
      _ = _ := by ring
  -- the second order terms
  have hvr : v ^ 2 * r ^ 2 ≤ g * (N * r) := by
    rw [hv]
    calc g * V * r ^ 2 = g * ((V * r) * r) := by ring
      _ ≤ g * (N * r) := by gcongr
  have hVVd : V ^ 2 * d ^ 2 ≤ 2 * g * (N * r) := by
    calc V ^ 2 * d ^ 2 = V * (V * d ^ 2) := by ring
      _ ≤ 1 * (g * W ^ 2) := mul_le_mul hV1 hVd (by positivity) zero_le_one
      _ = g * (|W| * |W|) := by rw [hWsq]; ring
      _ ≤ g * (N * (2 * r)) := by gcongr
      _ = _ := by ring
  have hN' : 0 < N ^ 2 := by positivity
  have hE0 : 0 ≤ ε ^ 2 / N ^ 2 := by positivity
  have hF0 : 0 ≤ V ^ 2 * r ^ 2 / N ^ 2 := by positivity
  have hEF : ε ^ 2 / N ^ 2 + V ^ 2 * r ^ 2 / N ^ 2 ≤ 1 := by
    rw [← add_div, div_le_one hN']; nlinarith [sq_nonneg W]
  have hdE : d ^ 2 * (ε ^ 2 / N ^ 2) ≤ g * (|W| * ε ^ 2 / N ^ 3) * N := by
    calc d ^ 2 * (ε ^ 2 / N ^ 2) ≤ g * |W| * (ε ^ 2 / N ^ 2) := by gcongr
      _ = _ := by field_simp
  have hdF : d ^ 2 * (V ^ 2 * r ^ 2 / N ^ 2) ≤ g * (N * r) := by
    calc d ^ 2 * (V ^ 2 * r ^ 2 / N ^ 2) = (V * d ^ 2) * (V * r ^ 2) / N ^ 2 := by ring
      _ ≤ (g * W ^ 2) * (V * r ^ 2) / N ^ 2 := by gcongr
      _ ≤ (g * N ^ 2) * (V * r ^ 2) / N ^ 2 := by
        have : W ^ 2 ≤ N ^ 2 := by rw [hWsq, sq]; gcongr
        gcongr
      _ = g * ((V * r) * r) := by field_simp
      _ ≤ g * (N * r) := by gcongr
  have t5 : Γw * ((ε ^ 2 + V ^ 2 * r ^ 2) / N ^ 2)
      ≤ 8 * g * (|W| * ε ^ 2 / N ^ 3) * N + 16 * g * (N * r) := by
    calc Γw * ((ε ^ 2 + V ^ 2 * r ^ 2) / N ^ 2)
        ≤ 8 * (d ^ 2 + v ^ 2 * r ^ 2) * ((ε ^ 2 + V ^ 2 * r ^ 2) / N ^ 2) := by gcongr
      _ = 8 * (d ^ 2 * (ε ^ 2 / N ^ 2) + d ^ 2 * (V ^ 2 * r ^ 2 / N ^ 2)
          + v ^ 2 * r ^ 2 * (ε ^ 2 / N ^ 2 + V ^ 2 * r ^ 2 / N ^ 2)) := by ring
      _ ≤ 8 * (g * (|W| * ε ^ 2 / N ^ 3) * N + g * (N * r) + g * (N * r) * 1) := by gcongr
      _ = _ := by ring
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * N)
  rw [hLN]
  have hS2' : S2 ≤ (4 * n * g + 8 * g) * (N * r) := by
    have := mul_le_mul_of_nonneg_left hVVd (by positivity : 0 ≤ 2 * n)
    linarith
  linarith

/-- **The drift of `N (5 - log q)`**, `q = δ + ρ + N`, contains the negative term `-Γ / (4 q)`,
where `Γ` is the squared noise of `N`. Here `Γρ` is the squared noise of `ρ`, `Γx` the bracket of
`N` and `ρ`, and `LN`, `Lρ` are the drifts of `N` and `ρ`. -/
lemma drift_log_le {L C₁ η δ q l Γ Γρ Γx LN Lρ LG : ℝ} (hg : 0 ≤ g) (hL : 0 ≤ L)
    (hC₁ : 0 ≤ C₁) (hη : 0 ≤ η) (hN : 0 < N) (hδ : 0 < δ) (hr : 0 ≤ r)
    (hr2 : r ≤ 2) (hq : q = δ + r ^ 2 + N) (hl : l = 5 - Real.log q) (hl2 : 2 ≤ l)
    (hd : d ^ 2 ≤ 2 * g * r) (hΓ : 0 ≤ Γ) (hΓρ : Γρ = 4 * (d ^ 2 * r ^ 2))
    (hΓx : |Γx| ≤ Γ / 4 + Γρ) (hLN : LN ≤ C₁ * r + η) (hLρ : -(2 * L * r ^ 2) ≤ Lρ)
    (hLG : LG = N * (-((Lρ + LN) / q) + (1 / 2) * ((Γρ + 2 * Γx + Γ) / q ^ 2)) + l * LN
      - (Γ + Γx) / q) :
    LG ≤ -(Γ / (4 * q)) + C₁ * (r * (5 - 2 * Real.log r)) + (5 - Real.log δ) * η
      + (4 * L + 12 * g) * r := by
  have hq0 : 0 < q := by rw [hq]; positivity
  have hNq : N / q ≤ 1 := by rw [div_le_one hq0, hq]; nlinarith [sq_nonneg r]
  have hNq0 : 0 ≤ N / q := by positivity
  have hrq : r ^ 2 / q ≤ 1 := by rw [div_le_one hq0, hq]; linarith
  have hΓρ0 : 0 ≤ Γρ := by rw [hΓρ]; positivity
  have hlr : l * r ≤ r * (5 - 2 * Real.log r) := by
    rcases hr.eq_or_lt with h | h
    · simp [← h]
    · rw [mul_comm]
      have : Real.log (r ^ 2) ≤ Real.log q := Real.log_le_log (by positivity) (by rw [hq]; linarith)
      rw [Real.log_pow] at this
      push_cast at this
      gcongr
      linarith
  have hlδ : l ≤ 5 - Real.log δ := by
    have : Real.log δ ≤ Real.log q := Real.log_le_log hδ (by rw [hq]; nlinarith [sq_nonneg r])
    linarith
  -- the coefficient form
  have e1 : LG = (l - N / q) * LN - N / q * Lρ + (N / q / 2 - 1) * (Γ / q)
      + (N / q - 1) * (Γx / q) + N / q / 2 * (Γρ / q) := by
    rw [hLG]; field_simp; ring
  have a1 : (l - N / q) * LN ≤ C₁ * (r * (5 - 2 * Real.log r)) + (5 - Real.log δ) * η := by
    calc (l - N / q) * LN ≤ (l - N / q) * (C₁ * r + η) :=
          mul_le_mul_of_nonneg_left hLN (by linarith)
      _ ≤ l * (C₁ * r + η) := by
          have : 0 ≤ C₁ * r + η := by positivity
          gcongr; linarith
      _ = C₁ * (l * r) + l * η := by ring
      _ ≤ _ := by gcongr
  have a2 : -(N / q * Lρ) ≤ 4 * L * r := by
    calc -(N / q * Lρ) = N / q * (-Lρ) := by ring
      _ ≤ N / q * (2 * L * r ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hNq0
      _ ≤ 1 * (2 * L * r ^ 2) := by gcongr
      _ = 2 * L * r * r := by ring
      _ ≤ 2 * L * r * 2 := by gcongr
      _ = _ := by ring
  have hΓq : 0 ≤ Γ / q := by positivity
  have a3 : (N / q / 2 - 1) * (Γ / q) ≤ -(1 / 2) * (Γ / q) :=
    mul_le_mul_of_nonneg_right (by linarith) hΓq
  have hρq : Γρ / q ≤ 8 * g * r := by
    calc Γρ / q = 4 * d ^ 2 * (r ^ 2 / q) := by rw [hΓρ]; ring
      _ ≤ 4 * (2 * g * r) * 1 := by gcongr
      _ = _ := by ring
  have a4 : (N / q - 1) * (Γx / q) ≤ (1 / 4) * (Γ / q) + Γρ / q := by
    calc (N / q - 1) * (Γx / q) ≤ |(N / q - 1) * (Γx / q)| := le_abs_self _
      _ = |N / q - 1| * (|Γx| / q) := by rw [abs_mul, abs_div, abs_of_pos hq0]
      _ ≤ 1 * ((Γ / 4 + Γρ) / q) := by
          gcongr
          rw [abs_le]; constructor <;> linarith
      _ = _ := by ring
  have hρq0 : 0 ≤ Γρ / q := by positivity
  have a5 : N / q / 2 * (Γρ / q) ≤ 1 / 2 * (Γρ / q) := by gcongr
  have e2 : Γ / (4 * q) = (1 / 4) * (Γ / q) := by ring
  rw [e1, e2]
  linarith

/-- **The drift of `R = √(δ + ρ)`** is at most `L r + n d² / (2 R)`. Here `ζ = (x - y) · (a - a')`
and `Γ'` is the squared noise of `R`. -/
lemma drift_sqrt_le {L n R ζ Γ' LR : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) (hR : 0 < R)
    (hrR : r ≤ R) (hζ : |ζ| ≤ L * r ^ 2) (hΓ' : 0 ≤ Γ')
    (hLR : LR = (2 * ζ + n * d ^ 2 - Γ') / (2 * R)) : LR ≤ L * r + n / 2 * (d ^ 2 / R) := by
  have h1 : r * (r / R) ≤ r * 1 := by
    gcongr; exact (div_le_one hR).2 hrR
  calc LR ≤ (2 * (L * r ^ 2) + n * d ^ 2) / (2 * R) := by
        rw [hLR]; gcongr; linarith [(le_abs_self ζ).trans hζ]
    _ = L * (r * (r / R)) + n / 2 * (d ^ 2 / R) := by field_simp
    _ ≤ L * (r * 1) + n / 2 * (d ^ 2 / R) := by gcongr
    _ = _ := by ring

/-- The main case of `sq_div_le`: `|x|²`, here `x2`, is at least `3 / 4`, and `|W|` dominates `ρ`,
`V r` and `δ + ε`. -/
lemma sq_div_le_of_le {n δ q R x2 Γw S2 Γ : ℝ} (hg : 0 ≤ g) (hn : 0 ≤ n) (hε : 0 < ε) (hδ : 0 < δ)
    (hV0 : 0 ≤ V) (hV1 : V ≤ 1) (hr : 0 ≤ r)
    (hN : 0 < N) (hN2 : N ^ 2 = ε ^ 2 + W ^ 2 + V ^ 2 * r ^ 2) (hq : q = δ + r ^ 2 + N)
    (hR0 : 0 < R) (hrR : r ≤ R) (hWr : |W| ≤ 2 * r) (hv : v ^ 2 = g * V)
    (hVd : V * d ^ 2 ≤ g * W ^ 2) (hx2 : 3 / 4 ≤ x2)
    (hΓw : 2 * d ^ 2 * x2 - 4 * (v ^ 2 * r ^ 2) ≤ Γw)
    (hS2 : S2 ≤ 2 * n * (V ^ 2 * d ^ 2) + 8 * (v ^ 2 * r ^ 2)) (hΓw0 : 0 ≤ Γw)
    (hΓ : W ^ 2 / (2 * N ^ 2) * Γw - S2 ≤ Γ)
    (h2 : r ^ 2 ≤ |W|) (h3 : V * r ≤ |W|) (h4 : δ + ε ≤ |W|) :
    d ^ 2 / R ≤ 32 * (Γ / q) + 32 * (9 + 4 * n) * g * r := by
  have hW0 := abs_nonneg W
  have hWsq : W ^ 2 = |W| * |W| := by rw [← sq, sq_abs]
  have hq0 : 0 < q := by rw [hq]; positivity
  have hVr0 : 0 ≤ V * r := mul_nonneg hV0 hr
  have a1 : ε * ε ≤ |W| * |W| := mul_self_le_mul_self hε.le (by linarith)
  have a2 : (V * r) * (V * r) ≤ |W| * |W| := mul_self_le_mul_self hVr0 h3
  have hN3 : N ^ 2 ≤ 3 * W ^ 2 := by rw [hN2, hWsq]; linarith
  have hNW : N ≤ 2 * |W| := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_abs]
    linarith [sq_nonneg W]
  have hq4 : q ≤ 4 * |W| := by rw [hq]; linarith
  have hWN : |W| ≤ N := abs_le_of_sq_le_sq (by
    rw [hN2]; linarith [sq_nonneg ε, mul_nonneg hVr0 hVr0]) hN.le
  have hNq : N ≤ q := by rw [hq]; linarith [sq_nonneg r]
  have b1 : v ^ 2 * r ^ 2 ≤ g * r * q := by
    rw [hv]
    calc g * V * r ^ 2 = g * r * (V * r) := by ring
      _ ≤ g * r * q := by gcongr; exact (h3.trans hWN).trans hNq
  have b2 : V ^ 2 * d ^ 2 ≤ 2 * (g * r) * q := by
    calc V ^ 2 * d ^ 2 = V * (V * d ^ 2) := by ring
      _ ≤ 1 * (g * W ^ 2) := mul_le_mul hV1 hVd (by positivity) zero_le_one
      _ = g * (|W| * |W|) := by rw [hWsq]; ring
      _ ≤ g * (2 * r * q) := by gcongr; exact hWN.trans hNq
      _ = _ := by ring
  have b3 : 1 / 6 ≤ W ^ 2 / (2 * N ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have b4 : d ^ 2 / 4 ≤ Γ + (9 + 4 * n) * (g * r) * q := by
    have c1 : 1 / 6 * Γw ≤ W ^ 2 / (2 * N ^ 2) * Γw := by gcongr
    have c3 : 2 * d ^ 2 * (3 / 4) ≤ 2 * d ^ 2 * x2 := by gcongr
    have c4 : 2 * n * (V ^ 2 * d ^ 2) ≤ 2 * n * (2 * (g * r) * q) := by gcongr
    have c5 : 0 ≤ g * r * q := by positivity
    linarith
  have b5 : d ^ 2 / R ≤ 8 * (d ^ 2 / q) := by
    have hWR : q ≤ 8 * R := by linarith
    rw [div_le_iff₀ hR0]
    calc d ^ 2 = d ^ 2 / q * q := by field_simp
      _ ≤ d ^ 2 / q * (8 * R) := by gcongr
      _ = _ := by ring
  have b6 : d ^ 2 / q ≤ 4 * (Γ / q) + 4 * ((9 + 4 * n) * (g * r)) := by
    rw [div_le_iff₀ hq0]
    calc d ^ 2 ≤ 4 * (Γ + (9 + 4 * n) * (g * r) * q) := by linarith
      _ = _ := by field_simp
  linarith

/-- `d² ≤ 16 g ρ` when `U + V` is not small. -/
lemma sq_sub_le_of_le_add (hg : 0 ≤ g) (hu : u ^ 2 = g * U) (hv : v ^ 2 = g * V)
    (huv : 0 ≤ u * v) (hWr : |U - V| ≤ 2 * r) (h : 1 / 4 ≤ U + V) :
    (u - v) ^ 2 ≤ 16 * g * (r * r) := by
  rcases hg.eq_or_lt with h0 | h0
  · have := sq_sub_le hg hu hv huv
    rw [← h0] at this ⊢; linarith
  have e : (u - v) ^ 2 * (u + v) ^ 2 = g * (g * (U - V) ^ 2) := by
    rw [← mul_pow, sub_mul_add_eq hu hv]; ring
  have e2 : g * (1 / 4) ≤ (u + v) ^ 2 := by
    have : g * (1 / 4) ≤ g * (U + V) := by gcongr
    have : (u + v) ^ 2 = g * (U + V) + 2 * (u * v) := by linear_combination hu + hv
    linarith
  have e3 : (U - V) ^ 2 ≤ 4 * (r * r) := by
    have := mul_self_le_mul_self (abs_nonneg _) hWr
    rw [abs_mul_abs_self] at this
    linarith
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < g * (1 / 4))
  calc g * (1 / 4) * (u - v) ^ 2 ≤ (u + v) ^ 2 * (u - v) ^ 2 := by gcongr
    _ = g * (g * (U - V) ^ 2) := by rw [← e]; ring
    _ ≤ g * (g * (4 * (r * r))) := by gcongr
    _ = _ := by ring

/-- **The term `d² / R`**, `R = √(δ + ρ)`, is at most `32 Γ / q` up to the order of `r` and an error
that vanishes with `ε` and then `δ`. Here `Γ` is the squared noise of `N` and `q = δ + ρ + N`. -/
lemma sq_div_le {n δ q R x2 Γw S2 Γ : ℝ} (hg : 0 ≤ g) (hn : 0 ≤ n) (hε : 0 < ε) (hδ : 0 < δ)
    (hV0 : 0 ≤ V) (hV1 : V ≤ 1) (hr : 0 ≤ r)
    (hN : 0 < N) (hN2 : N ^ 2 = ε ^ 2 + (U - V) ^ 2 + V ^ 2 * r ^ 2) (hq : q = δ + r ^ 2 + N)
    (hR : R = √(δ + r ^ 2))
    (hWr : |U - V| ≤ 2 * r) (hu : u ^ 2 = g * U) (hv : v ^ 2 = g * V) (huv : 0 ≤ u * v)
    (hx2 : x2 = 1 - U)
    (hΓw : 2 * (u - v) ^ 2 * x2 - 4 * (v ^ 2 * r ^ 2) ≤ Γw)
    (hS2 : S2 ≤ 2 * n * (V ^ 2 * (u - v) ^ 2) + 8 * (v ^ 2 * r ^ 2)) (hΓ0 : 0 ≤ Γ)
    (hΓw0 : 0 ≤ Γw)
    (hΓ : (U - V) ^ 2 / (2 * N ^ 2) * Γw - S2 ≤ Γ) :
    (u - v) ^ 2 / R ≤ 32 * (Γ / q) + (16 + 32 * (9 + 4 * n)) * g * r + g * ((δ + ε) / √δ) := by
  have hd := sq_sub_le hg hu hv huv
  have hVd := mul_sq_sub_le hg hu hv huv
  have hq0 : 0 < q := by rw [hq]; positivity
  have hR0 : 0 < R := by rw [hR]; positivity
  have hrR : r ≤ R := by rw [hR]; exact Real.le_sqrt_of_sq_le (by linarith)
  have hδR : √δ ≤ R := by rw [hR]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg r])
  have hsδ : 0 < √δ := Real.sqrt_pos.2 hδ
  have p1 : 0 ≤ 32 * (Γ / q) := by positivity
  have p2 : 0 ≤ g * r := by positivity
  have p3 : 0 ≤ g * ((δ + ε) / √δ) := by positivity
  have p4 : 0 ≤ n * (g * r) := by positivity
  -- it is enough to bound `d²` by a multiple of `ρ`
  have key {c : ℝ} (hc : 0 ≤ c) (h : (u - v) ^ 2 ≤ c * (r * r)) : (u - v) ^ 2 / R ≤ c * r := by
    rw [div_le_iff₀ hR0]
    calc (u - v) ^ 2 ≤ c * (r * r) := h
      _ ≤ c * (r * R) := by gcongr
      _ = _ := by ring
  by_cases h1 : 1 / 4 ≤ U + V
  · have := key (by positivity) (sq_sub_le_of_le_add hg hu hv huv hWr h1)
    linarith
  by_cases h2 : |U - V| < r ^ 2
  · have := key hg (hd.trans (by rw [← sq]; gcongr))
    linarith
  by_cases h3 : |U - V| < V * r
  · have hVpos : 0 < V := by
      by_contra h
      rw [le_antisymm (not_lt.1 h) hV0, zero_mul] at h3
      linarith [abs_nonneg (U - 0)]
    have h4 : (u - v) ^ 2 ≤ g * (r * r) := by
      refine le_of_mul_le_mul_left ?_ hVpos
      calc V * (u - v) ^ 2 ≤ g * (U - V) ^ 2 := hVd
        _ = g * (|U - V| * |U - V|) := by rw [abs_mul_abs_self, sq]
        _ ≤ g * ((V * r) * (1 * r)) := by
            have : |U - V| ≤ 1 * r := h3.le.trans (by gcongr)
            gcongr
        _ = _ := by ring
    have := key hg h4
    linarith
  by_cases h4 : |U - V| < δ + ε
  · have : (u - v) ^ 2 / R ≤ g * ((δ + ε) / √δ) := by
      calc (u - v) ^ 2 / R ≤ g * (δ + ε) / √δ :=
            div_le_div₀ (by positivity) (hd.trans (by gcongr)) hsδ hδR
        _ = _ := by ring
    linarith
  have := sq_div_le_of_le hg hn hε hδ hV0 hV1 hr hN hN2 hq hR0 hrR hWr hv hVd
    (by rw [hx2]; linarith [not_le.1 h1]) hΓw hS2 hΓw0 hΓ (not_lt.1 h2) (not_lt.1 h3) (not_lt.1 h4)
  linarith

end Scalar

/-! ### The function -/

variable {ι : Type*} [Fintype ι]

/-- `ρ = |x - y|²`, the squared distance of the two halves `x`, `y` of the state. -/
def sqDist (p : ι ⊕ ι → ℝ) : ℝ := ∑ i, (p (.inl i) - p (.inr i)) ^ 2

/-- `U = 1 - |x|²`, for the first half `x` of the state. -/
def depthL (p : ι ⊕ ι → ℝ) : ℝ := 1 - ∑ i, p (.inl i) ^ 2

/-- `V = 1 - |y|²`, for the second half `y` of the state. -/
def depthR (p : ι ⊕ ι → ℝ) : ℝ := 1 - ∑ i, p (.inr i) ^ 2

/-- `N = √(ε² + (U - V)² + V² ρ)`, the difference `|U - V|` rounded at the scale `ε + V |x - y|`. -/
def rounded (ε : ℝ) (p : ι ⊕ ι → ℝ) : ℝ :=
  √(ε ^ 2 + (depthL p - depthR p) ^ 2 + depthR p ^ 2 * sqDist p)

/-- `F = 64 n N (5 - log (δ + ρ + N)) + √(δ + ρ)`, where `n` is the dimension. -/
def lyapunov (ε δ : ℝ) (p : ι ⊕ ι → ℝ) : ℝ :=
  64 * Fintype.card ι * (rounded ε p * (5 - Real.log (δ + sqDist p + rounded ε p)))
    + √(δ + sqDist p)

/-- `|U - V| ε² / N³`, which is at most `1` and tends to `0` with `ε`. -/
def defect (ε : ℝ) (p : ι ⊕ ι → ℝ) : ℝ := |depthL p - depthR p| * ε ^ 2 / rounded ε p ^ 3

/-- The pairs of points of the closed unit ball. -/
def ballPairs (ι : Type*) [Fintype ι] : Set (ι ⊕ ι → ℝ) := {p | 0 ≤ depthL p ∧ 0 ≤ depthR p}

/-- `ρ ≥ 0`. -/
lemma sqDist_nonneg (p : ι ⊕ ι → ℝ) : 0 ≤ sqDist p := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `V ≤ 1`. -/
lemma depthR_le_one (p : ι ⊕ ι → ℝ) : depthR p ≤ 1 :=
  sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `U ≤ 1`. -/
lemma depthL_le_one (p : ι ⊕ ι → ℝ) : depthL p ≤ 1 :=
  sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma radicand_pos {ε : ℝ} (hε : 0 < ε) (p : ι ⊕ ι → ℝ) :
    0 < ε ^ 2 + (depthL p - depthR p) ^ 2 + depthR p ^ 2 * sqDist p := by
  have := sqDist_nonneg p
  positivity

/-- `N > 0`. -/
lemma rounded_pos {ε : ℝ} (hε : 0 < ε) (p : ι ⊕ ι → ℝ) : 0 < rounded ε p :=
  Real.sqrt_pos.2 (radicand_pos hε p)

/-- `N² = ε² + (U - V)² + V² ρ`. -/
lemma sq_rounded {ε : ℝ} (hε : 0 < ε) (p : ι ⊕ ι → ℝ) :
    rounded ε p ^ 2 = ε ^ 2 + (depthL p - depthR p) ^ 2 + depthR p ^ 2 * sqDist p :=
  Real.sq_sqrt (radicand_pos hε p).le

/-- `ρ ≤ 4` in the ball. -/
lemma sqDist_le_four {p : ι ⊕ ι → ℝ} (hp : p ∈ ballPairs ι) : sqDist p ≤ 4 := by
  have h : sqDist p ≤ 2 * ∑ i, p (.inl i) ^ 2 + 2 * ∑ i, p (.inr i) ^ 2 := by
    rw [sqDist, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (p (.inl i) + p (.inr i))]
  have h1 : 0 ≤ 1 - ∑ i, p (.inl i) ^ 2 := hp.1
  have h2 : 0 ≤ 1 - ∑ i, p (.inr i) ^ 2 := hp.2
  linarith

/-- `|U - V| ≤ 2 |x - y|` in the ball. -/
lemma abs_depth_sub_le {p : ι ⊕ ι → ℝ} (hp : p ∈ ballPairs ι) :
    |depthL p - depthR p| ≤ 2 * √(sqDist p) := by
  have h1 : 0 ≤ 1 - ∑ i, p (.inl i) ^ 2 := hp.1
  have h2 : 0 ≤ 1 - ∑ i, p (.inr i) ^ 2 := hp.2
  have e : depthL p - depthR p
      = -∑ i, (p (.inl i) - p (.inr i)) * (p (.inl i) + p (.inr i)) := by
    rw [depthL, depthR, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h3 : ∑ i, (p (.inl i) + p (.inr i)) ^ 2 ≤ 4 := by
    have : ∑ i, (p (.inl i) + p (.inr i)) ^ 2
        ≤ 2 * ∑ i, p (.inl i) ^ 2 + 2 * ∑ i, p (.inr i) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (p (.inl i) - p (.inr i))]
    linarith
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [e, neg_sq, mul_pow, Real.sq_sqrt (sqDist_nonneg p)]
  calc (∑ i, (p (.inl i) - p (.inr i)) * (p (.inl i) + p (.inr i))) ^ 2
      ≤ sqDist p * ∑ i, (p (.inl i) + p (.inr i)) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ sqDist p * 4 := by gcongr; exact sqDist_nonneg p
    _ = _ := by ring

/-- `|U - V| ≤ N`. -/
lemma abs_depth_sub_le_rounded (ε : ℝ) (p : ι ⊕ ι → ℝ) :
    |depthL p - depthR p| ≤ rounded ε p := by
  have := sqDist_nonneg p
  exact Real.abs_le_sqrt (by nlinarith [mul_nonneg (sq_nonneg (depthR p)) this, sq_nonneg ε])

/-- `ε ≤ N`. -/
lemma le_rounded (ε : ℝ) (p : ι ⊕ ι → ℝ) : ε ≤ rounded ε p :=
  Real.le_sqrt_of_sq_le <| by
    nlinarith [mul_nonneg (sq_nonneg (depthR p)) (sqDist_nonneg p),
      sq_nonneg (depthL p - depthR p)]

/-- The rounding error is nonnegative. -/
lemma defect_nonneg {ε : ℝ} (hε : 0 < ε) (p : ι ⊕ ι → ℝ) : 0 ≤ defect ε p := by
  have := rounded_pos hε p
  rw [defect]; positivity

/-- The rounding error is at most `1`. -/
lemma defect_le_one {ε : ℝ} (hε : 0 < ε) (p : ι ⊕ ι → ℝ) : defect ε p ≤ 1 := by
  have h := rounded_pos hε p
  rw [defect, div_le_one (by positivity)]
  calc |depthL p - depthR p| * ε ^ 2 ≤ rounded ε p * rounded ε p ^ 2 := by
        gcongr
        exacts [abs_depth_sub_le_rounded ε p, le_rounded ε p]
    _ = _ := by ring

/-- The rounding error disappears at each point: it is `0` where `U = V`, and elsewhere it is at
most `ε² / (U - V)²`. -/
lemma defect_le_div {ε : ℝ} (hε : 0 < ε) (p : ι ⊕ ι → ℝ) :
    defect ε p ≤ ε ^ 2 / (depthL p - depthR p) ^ 2 := by
  have h := rounded_pos hε p
  have hW := abs_depth_sub_le_rounded ε p
  rcases eq_or_ne (depthL p - depthR p) 0 with h0 | h0
  · simp [defect, h0]
  · rw [defect, div_le_div_iff₀ (by positivity) (by positivity), ← sq_abs (depthL p - depthR p)]
    calc |depthL p - depthR p| * ε ^ 2 * |depthL p - depthR p| ^ 2
        = ε ^ 2 * |depthL p - depthR p| ^ 3 := by ring
      _ ≤ ε ^ 2 * rounded ε p ^ 3 := by gcongr

private lemma continuous_depthL : Continuous (depthL (ι := ι)) := by unfold depthL; fun_prop
private lemma continuous_depthR : Continuous (depthR (ι := ι)) := by unfold depthR; fun_prop

/-- `ρ` is continuous. -/
lemma continuous_sqDist : Continuous (sqDist (ι := ι)) := by unfold sqDist; fun_prop

/-- The pairs of points of the closed ball form a closed set. -/
lemma isClosed_ballPairs : IsClosed (ballPairs ι) :=
  (isClosed_le continuous_const continuous_depthL).inter
    (isClosed_le continuous_const continuous_depthR)

/-- The pairs of points of the closed ball form a compact set. -/
lemma isCompact_ballPairs : IsCompact (ballPairs ι) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_ballPairs
    ((Metric.isBounded_closedBall (x := (0 : ι ⊕ ι → ℝ)) (r := 1)).subset fun p hp ↦ ?_)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  have h1 : 0 ≤ 1 - ∑ i, p (.inl i) ^ 2 := hp.1
  have h2 : 0 ≤ 1 - ∑ i, p (.inr i) ^ 2 := hp.2
  rintro (i | i)
  · rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    have := Finset.single_le_sum (f := fun i ↦ p (.inl i) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
    linarith
  · rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    have := Finset.single_le_sum (f := fun i ↦ p (.inr i) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
    linarith

/-- The rounding error is a continuous function of the pair. -/
lemma continuous_defect {ε : ℝ} (hε : 0 < ε) : Continuous (defect (ι := ι) ε) := by
  have h : Continuous (rounded (ι := ι) ε) := by
    unfold rounded
    exact (((continuous_const.add ((continuous_depthL.sub continuous_depthR).pow 2))).add
      ((continuous_depthR.pow 2).mul continuous_sqDist)).sqrt
  exact (((continuous_depthL.sub continuous_depthR).abs).mul continuous_const).div (h.pow 3)
    fun p ↦ (pow_pos (rounded_pos hε p) 3).ne'

/-- `F` is `C²` on the whole space, for `ε, δ > 0`. -/
theorem contDiff_lyapunov {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ContDiff ℝ 2 (lyapunov (ι := ι) ε δ) := by
  have h1 : ContDiff ℝ 2 (sqDist (ι := ι)) := by unfold sqDist; fun_prop
  have h2 : ContDiff ℝ 2 (depthL (ι := ι)) := by unfold depthL; fun_prop
  have h3 : ContDiff ℝ 2 (depthR (ι := ι)) := by unfold depthR; fun_prop
  have h4 : ContDiff ℝ 2 (rounded (ι := ι) ε) :=
    ((contDiff_const.add ((h2.sub h3).pow 2)).add ((h3.pow 2).mul h1)).sqrt
      fun p ↦ (radicand_pos hε p).ne'
  have h5 (p : ι ⊕ ι → ℝ) : δ + sqDist p + rounded ε p ≠ 0 := by
    have := sqDist_nonneg p; have := rounded_pos hε p; positivity
  have h6 (p : ι ⊕ ι → ℝ) : δ + sqDist p ≠ 0 := by have := sqDist_nonneg p; positivity
  exact (contDiff_const.mul (h4.mul (contDiff_const.sub
    (((contDiff_const.add h1).add h4).log h5)))).add ((contDiff_const.add h1).sqrt h6)

/-- The logarithmic factor of `F` is at least `2` on the ball. -/
private lemma two_le_factor {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {p : ι ⊕ ι → ℝ} (hp : p ∈ ballPairs ι) :
    2 ≤ 5 - Real.log (δ + sqDist p + rounded ε p) := by
  have h1 := sqDist_nonneg p
  have h2 := sqDist_le_four hp
  have h3 : rounded ε p ≤ 3 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have hU := depthL_le_one p
    have hV := depthR_le_one p
    have hU0 := hp.1
    have hV0 := hp.2
    have a1 : (depthL p - depthR p) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith
    have a2 : depthR p ^ 2 * sqDist p ≤ 1 * 4 := by
      gcongr; exact pow_le_one₀ hV0 hV
    have a3 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
    linarith
  have h4 := rounded_pos hε p
  have h5 : Real.log (δ + sqDist p + rounded ε p) ≤ Real.log (2 ^ 3) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_pow] at h5
  push_cast at h5
  linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]

/-- `|x - y| ≤ F` for two points of the ball, for `ε, δ` in `(0, 1]`. -/
theorem sqrt_sqDist_le_lyapunov {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {p : ι ⊕ ι → ℝ} (hp : p ∈ ballPairs ι) : √(sqDist p) ≤ lyapunov ε δ p := by
  have h1 := two_le_factor hε hε1 hδ hδ1 hp
  have h2 := rounded_pos hε p
  have h3 : √(sqDist p) ≤ √(δ + sqDist p) := Real.sqrt_le_sqrt (by linarith)
  have h4 : 0 ≤ 64 * Fintype.card ι
      * (rounded ε p * (5 - Real.log (δ + sqDist p + rounded ε p))) := by
    refine mul_nonneg (by positivity) (mul_nonneg h2.le (by linarith))
  rw [lyapunov]
  linarith

/-- Where `x = y`, `F` is at most `64 n ε (5 - log δ) + √δ`. -/
theorem lyapunov_le_of_sqDist_eq_zero {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {p : ι ⊕ ι → ℝ}
    (h : sqDist p = 0) :
    lyapunov ε δ p ≤ 64 * Fintype.card ι * (ε * (5 - Real.log δ)) + √δ := by
  have h1 : ∀ i, p (.inl i) = p (.inr i) := fun i ↦ by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h i (Finset.mem_univ i)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have h2 : rounded ε p = ε := by
    simp only [rounded, h, depthL, depthR, h1, sub_self, mul_zero, add_zero, zero_pow two_ne_zero]
    exact Real.sqrt_sq hε.le
  rw [lyapunov, h2, h, add_zero]
  have : Real.log δ ≤ Real.log (δ + ε) := Real.log_le_log hδ (by linarith)
  gcongr

/-! ### Its drift -/

variable [DecidableEq ι]

/-- The noise matrix of the pair: `u dB` in the first half of the state and `v dB` in the second,
with the same Brownian motion. -/
def pairNoise (u v : ℝ) : ι ⊕ ι → ι → ℝ :=
  Sum.elim (fun i m ↦ if i = m then u else 0) (fun i m ↦ if i = m then v else 0)

/-- The sum of the squares of coordinates that are driven by the coordinates of the noise. -/
private lemma hasIto_sum_sq {κ : Type*} [Fintype κ] [DecidableEq κ] {A : κ → ℝ} {S : κ → ι → ℝ}
    {f : ι → (κ → ℝ) → ℝ} {p : κ → ℝ} {d : ι → ℝ} {w : ℝ}
    (h : ∀ i, HasIto A S (f i) p (d i) fun m ↦ if i = m then w else 0) :
    HasIto A S (fun q ↦ ∑ i, f i q ^ 2) p (2 * ∑ i, f i p * d i + Fintype.card ι * w ^ 2)
      fun m ↦ 2 * (w * f m p) := by
  have := HasIto.sum (s := Finset.univ) fun i _ ↦ (h i).mul (h i)
  simp only [← sq] at this
  refine this.congr ?_ fun m ↦ ?_
  · simp only [ite_pow, zero_pow two_ne_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  · simp only [mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    ring

section Drift

variable (p : ι ⊕ ι → ℝ) (a a' : ι → ℝ) (u v : ℝ)

private lemma hasIto_depthL : HasIto (Sum.elim a a') (pairNoise u v) depthL p
    (-(2 * ∑ i, p (.inl i) * a i + Fintype.card ι * u ^ 2)) fun m ↦ -(2 * (u * p (.inl m))) :=
  ((HasIto.const 1).sub (hasIto_sum_sq (f := fun i q ↦ q (Sum.inl i)) (d := a) (w := u)
    fun i ↦ HasIto.coord (Sum.inl i))).congr (zero_sub _) fun _ ↦ zero_sub _

private lemma hasIto_depthR : HasIto (Sum.elim a a') (pairNoise u v) depthR p
    (-(2 * ∑ i, p (.inr i) * a' i + Fintype.card ι * v ^ 2)) fun m ↦ -(2 * (v * p (.inr m))) :=
  ((HasIto.const 1).sub (hasIto_sum_sq (f := fun i q ↦ q (Sum.inr i)) (d := a') (w := v)
    fun i ↦ HasIto.coord (Sum.inr i))).congr (zero_sub _) fun _ ↦ zero_sub _

private lemma hasIto_sqDist : HasIto (Sum.elim a a') (pairNoise u v) sqDist p
    (2 * ∑ i, (p (.inl i) - p (.inr i)) * (a i - a' i) + Fintype.card ι * (u - v) ^ 2)
    fun m ↦ 2 * ((u - v) * (p (.inl m) - p (.inr m))) :=
  hasIto_sum_sq (f := fun i q ↦ q (Sum.inl i) - q (Sum.inr i)) (d := fun i ↦ a i - a' i)
    (w := u - v) fun i ↦ ((HasIto.coord (Sum.inl i)).sub (HasIto.coord (Sum.inr i))).congr rfl
      fun m ↦ by by_cases h : i = m <;> simp [pairNoise, h]

end Drift

/-! #### The noise of `N`, summed over its columns -/

section Columns

variable {x y : ι → ℝ} {u v U V N ε ρ : ℝ} {n : ι → ℝ}

/-- One column of the noise of `S = V (x - y)`, where `ν` is the noise of `V` and `d` that of the
coordinate `z` of `x - y`: its squared length `s` is nonnegative, its product with `S` is at most
`|S| √s`, and `s ≤ 2 V² d² + 2 ν² ρ`. -/
lemma column_facts {V d ν z ρ : ℝ} (hz : z ^ 2 ≤ ρ) :
    0 ≤ (V * d) ^ 2 + 2 * (V * d) * (ν * z) + ν ^ 2 * ρ ∧
    (V * (ρ * ν) + V ^ 2 * (d * z)) ^ 2
      ≤ V ^ 2 * ρ * ((V * d) ^ 2 + 2 * (V * d) * (ν * z) + ν ^ 2 * ρ) ∧
    (V * d) ^ 2 + 2 * (V * d) * (ν * z) + ν ^ 2 * ρ ≤ 2 * (V ^ 2 * d ^ 2) + 2 * (ν ^ 2 * ρ) := by
  have h1 : ν ^ 2 * z ^ 2 ≤ ν ^ 2 * ρ := by gcongr
  have h2 : (V ^ 2 * d) ^ 2 * z ^ 2 ≤ (V ^ 2 * d) ^ 2 * ρ := by gcongr
  exact ⟨by linarith [sq_nonneg (V * d + ν * z)], by linarith,
    by linarith [sq_nonneg (V * d - ν * z)]⟩

omit [DecidableEq ι] in
/-- The squared noises `Γw`, `S2` and `∑ₘ nₘ²` of `W = U - V`, `V (x - y)` and `N`, and the bracket
`cr` of `V` with `x - y`: the hypotheses of `drift_rounded_le` and `sq_div_le` on them. -/
lemma sum_noise_facts (hN : 0 < N) (hN2 : N ^ 2 = ε ^ 2 + (U - V) ^ 2 + V ^ 2 * ρ)
    (hρ : ∑ i, (x i - y i) ^ 2 = ρ) (hy : ∑ i, y i ^ 2 = 1 - V) (hx : ∑ i, x i ^ 2 = 1 - U)
    (hU0 : 0 ≤ U) (hV0 : 0 ≤ V)
    (hn : ∀ m, N * n m = (U - V) * (2 * (v * y m) - 2 * (u * x m))
      + (V * (ρ * -(2 * (v * y m))) + V ^ 2 * ((u - v) * (x m - y m)))) :
    ∃ Γw S2 cr : ℝ, Γw = ∑ m, (2 * (v * y m) - 2 * (u * x m)) ^ 2 ∧
      cr = ∑ m, -(2 * (v * y m)) * (x m - y m) ∧
      S2 = Fintype.card ι * (V ^ 2 * (u - v) ^ 2) + 2 * (V * (u - v)) * cr
        + (∑ m, (-(2 * (v * y m))) ^ 2) * ρ ∧
      Γw + S2 - ∑ m, n m ^ 2 ≤ 2 * (Γw * ((ε ^ 2 + V ^ 2 * ρ) / N ^ 2)) + 2 * S2 ∧
      (U - V) ^ 2 / (2 * N ^ 2) * Γw - S2 ≤ ∑ m, n m ^ 2 ∧
      S2 ≤ 2 * Fintype.card ι * (V ^ 2 * (u - v) ^ 2) + 8 * (v ^ 2 * ρ) ∧
      Γw ≤ 8 * ((u - v) ^ 2 + v ^ 2 * ρ) ∧
      2 * (u - v) ^ 2 * (1 - U) - 4 * (v ^ 2 * ρ) ≤ Γw ∧ |cr| ≤ 2 * (|v| * √ρ) := by
  have hρ0 : 0 ≤ ρ := hρ ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hz (m : ι) : (x m - y m) ^ 2 ≤ ρ := hρ ▸
    Finset.single_le_sum (f := fun i ↦ (x i - y i) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ m)
  have hν : ∑ m, (-(2 * (v * y m))) ^ 2 = 4 * v ^ 2 * (1 - V) := by
    rw [← hy, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hν' : (∑ m, (-(2 * (v * y m))) ^ 2) * ρ ≤ 4 * (v ^ 2 * ρ) := by
    rw [hν]
    have : 0 ≤ v ^ 2 * ρ * V := by positivity
    linarith
  let s (m : ι) : ℝ := (V * (u - v)) ^ 2 + 2 * (V * (u - v)) * (-(2 * (v * y m)) * (x m - y m))
    + (-(2 * (v * y m))) ^ 2 * ρ
  have hs : ∑ m, s m = Fintype.card ι * (V ^ 2 * (u - v) ^ 2)
      + 2 * (V * (u - v)) * ∑ m, -(2 * (v * y m)) * (x m - y m)
      + (∑ m, (-(2 * (v * y m))) ^ 2) * ρ := by
    simp only [s, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_pow]
    ring
  have hc (m : ι) := column_facts (V := V) (d := u - v) (ν := -(2 * (v * y m))) (hz m)
  refine ⟨_, _, _, rfl, rfl, rfl, ?_⟩
  rw [← hs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun m _ ↦ column_upper hN hN2 hρ0 (hc m).1 (hc m).2.1 (hn m)
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun m _ ↦ column_lower hN hN2 (hc m).1 (hc m).2.1 (hn m)
  · calc ∑ m, s m ≤ ∑ m, (2 * (V ^ 2 * (u - v) ^ 2) + 2 * ((-(2 * (v * y m))) ^ 2 * ρ)) :=
          Finset.sum_le_sum fun m _ ↦ (hc m).2.2
      _ = 2 * Fintype.card ι * (V ^ 2 * (u - v) ^ 2)
          + 2 * ((∑ m, (-(2 * (v * y m))) ^ 2) * ρ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Finset.sum_mul, Finset.mul_sum]
        ring
      _ ≤ _ := by linarith
  · calc ∑ m, (2 * (v * y m) - 2 * (u * x m)) ^ 2
        ≤ ∑ m, (8 * (u - v) ^ 2 * x m ^ 2 + 8 * v ^ 2 * (x m - y m) ^ 2) :=
          Finset.sum_le_sum fun m _ ↦ by
            linarith [sq_nonneg ((u - v) * x m - v * (x m - y m))]
      _ = 8 * (u - v) ^ 2 * (1 - U) + 8 * v ^ 2 * ρ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, hρ]
      _ ≤ _ := by
        have : 0 ≤ (u - v) ^ 2 * U := by positivity
        linarith
  · calc 2 * (u - v) ^ 2 * (1 - U) - 4 * (v ^ 2 * ρ)
        = ∑ m, (2 * (u - v) ^ 2 * x m ^ 2 - 4 * v ^ 2 * (x m - y m) ^ 2) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, hρ]; ring
      _ ≤ _ := Finset.sum_le_sum fun m _ ↦ by
            linarith [sq_nonneg ((u - v) * x m + 2 * (v * (x m - y m)))]
  · refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc (∑ m, -(2 * (v * y m)) * (x m - y m)) ^ 2
        ≤ (∑ m, (-(2 * (v * y m))) ^ 2) * ∑ m, (x m - y m) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ 4 * (v ^ 2 * ρ) := by rw [hρ]; exact hν'
      _ = _ := by rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hρ0]; ring

end Columns

/-! #### The four estimates put together -/

/-- The rule for the square root, without a division. -/
private lemma exists_hasIto_sqrt {κ J : Type*} [Fintype κ] [DecidableEq κ] [Fintype J] {A : κ → ℝ}
    {S : κ → J → ℝ} {f : (κ → ℝ) → ℝ} {p : κ → ℝ} {d : ℝ} {n : J → ℝ} (h : HasIto A S f p d n)
    (h0 : 0 < f p) : ∃ (e : ℝ) (q : J → ℝ), HasIto A S (fun y ↦ √(f y)) p e q ∧
      2 * √(f p) * e = d - ∑ m, q m ^ 2 ∧ ∀ m, 2 * √(f p) * q m = n m := by
  have hs : 2 * √(f p) ≠ 0 := by positivity
  exact ⟨_, _, h.sqrt_comp h0, mul_div_cancel₀ _ hs, fun m ↦ mul_div_cancel₀ _ hs⟩

/-- The drift of `N` is at most of the order of `|x - y|`, up to the rounding error, and its bracket
`∑ₘ nₘ²` pays for `(u - v)² / √(δ + ρ)`. -/
private lemma exists_hasIto_rounded {g L ε : ℝ} {p : ι ⊕ ι → ℝ} {a a' : ι → ℝ} {u v : ℝ}
    (hp : p ∈ ballPairs ι) (hg : 0 ≤ g) (hL : 0 ≤ L) (hε : 0 < ε) (hu : u ^ 2 = g * depthL p)
    (hv : v ^ 2 = g * depthR p) (huv : 0 ≤ u * v)
    (h1 : |∑ i, p (.inl i) * a i - ∑ i, p (.inr i) * a' i| ≤ L * √(sqDist p))
    (h2 : |∑ i, p (.inr i) * a' i| ≤ L)
    (h3 : |∑ i, (p (.inl i) - p (.inr i)) * (a i - a' i)| ≤ L * sqDist p) :
    ∃ (D : ℝ) (n : ι → ℝ), HasIto (Sum.elim a a') (pairNoise u v) (rounded ε) p D n ∧
      D ≤ (5 * L + 7 * Fintype.card ι * g + 28 * g) * √(sqDist p) + 8 * g * defect ε p ∧
      ∀ δ, 0 < δ → (u - v) ^ 2 / √(δ + sqDist p)
        ≤ 32 * ((∑ m, n m ^ 2) / (δ + sqDist p + rounded ε p))
          + (16 + 32 * (9 + 4 * Fintype.card ι)) * g * √(sqDist p) + g * ((δ + ε) / √δ) := by
  have hV := hasIto_depthR p a a' u v
  have hW := (hasIto_depthL p a a' u v).sub hV
  have hM := ((HasIto.const (ε ^ 2)).add (hW.mul hW)).add
    ((hV.mul hV).mul (hasIto_sqDist p a a' u v))
  simp only [← sq] at hM
  obtain ⟨D, n, hN, hD, hn⟩ := exists_hasIto_sqrt hM (radicand_pos hε p)
  have hN0 := rounded_pos hε p
  have hN2 := sq_rounded hε p
  have hr2 : √(sqDist p) ^ 2 = sqDist p := Real.sq_sqrt (sqDist_nonneg p)
  have hr0 := Real.sqrt_nonneg (sqDist p)
  have hWr := abs_depth_sub_le hp
  have hV1 := depthR_le_one p
  obtain ⟨hU0, hV0⟩ := hp
  have hx2 : ∑ i, p (.inl i) ^ 2 = 1 - depthL p := (sub_sub_cancel _ _).symm
  have hy2 : ∑ i, p (.inr i) ^ 2 = 1 - depthR p := (sub_sub_cancel _ _).symm
  have hz2 : ∑ i, (p (.inl i) - p (.inr i)) ^ 2 = sqDist p := rfl
  change 2 * rounded ε p * D = _ at hD
  change ∀ m, 2 * rounded ε p * n m = _ at hn
  change HasIto _ _ (rounded ε) p D n at hN
  obtain ⟨Γw, S2, cr, eΓw, ecr, eS2, f1, f2, f3, f4, f5, f6⟩ := sum_noise_facts
    (x := fun i ↦ p (.inl i)) (y := fun i ↦ p (.inr i)) (u := u) (v := v) (n := n) hN0 hN2 hz2
    hy2 hx2 hU0 hV0 fun m ↦ by linear_combination (1 / 2) * hn m
  have hζ := h3
  have hLW : |-(2 * ∑ i, p (.inl i) * a i + Fintype.card ι * u ^ 2)
      - -(2 * ∑ i, p (.inr i) * a' i + Fintype.card ι * v ^ 2)|
      ≤ (2 * L + 2 * Fintype.card ι * g) * √(sqDist p) := by
    rw [hu, hv]
    calc _ = |-(2 * (∑ i, p (.inl i) * a i - ∑ i, p (.inr i) * a' i))
          - Fintype.card ι * g * (depthL p - depthR p)| := by congr 1; ring
      _ ≤ 2 * |∑ i, p (.inl i) * a i - ∑ i, p (.inr i) * a' i|
          + Fintype.card ι * g * |depthL p - depthR p| := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_neg, abs_mul, abs_two, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ (Fintype.card ι : ℝ) * g)]
      _ ≤ 2 * (L * √(sqDist p)) + Fintype.card ι * g * (2 * √(sqDist p)) := by gcongr
      _ = _ := by ring
  have hLV : |-(2 * ∑ i, p (.inr i) * a' i + Fintype.card ι * v ^ 2)|
      ≤ 2 * L + Fintype.card ι * g := by
    rw [hv, abs_neg]
    calc _ ≤ |2 * ∑ i, p (.inr i) * a' i| + |Fintype.card ι * (g * depthR p)| := abs_add_le _ _
      _ ≤ 2 * L + Fintype.card ι * (g * 1) := by
        rw [abs_mul, abs_two,
          abs_of_nonneg (by positivity : 0 ≤ (Fintype.card ι : ℝ) * (g * depthR p))]
        gcongr
      _ = _ := by ring
  refine ⟨D, n, hN, ?_, fun δ hδ ↦ ?_⟩
  · have := drift_rounded_le (ε := ε) (W := depthL p - depthR p) (V := depthR p) (d := u - v)
      (v := v) (r := √(sqDist p)) (n := Fintype.card ι) (Γ := ∑ m, n m ^ 2) (LN := D)
      (Γw := Γw) (S2 := S2) (cr := cr) hg hL
      (Nat.cast_nonneg _) hN0 (by rw [hr2]; exact hN2) hV0 hV1 hr0 hWr (sq_sub_le hg hu hv huv)
      (mul_sq_sub_le hg hu hv huv) (abs_mul_sub_le hg hu hv huv) hv hLW hLV (by rw [hr2]; exact hζ)
      f6 (by rw [hr2]; exact f4) (by rw [hr2]; exact f3) (by rw [hr2]; exact f1) (by
        rw [hD, eS2, hr2, eΓw, ecr]
        have e1 : ∑ m, (depthR p * -(2 * (v * p (.inr m))) + depthR p * -(2 * (v * p (.inr m))))
            * (2 * ((u - v) * (p (.inl m) - p (.inr m))))
            = 4 * (depthR p * (u - v))
              * ∑ m, -(2 * (v * p (.inr m))) * (p (.inl m) - p (.inr m)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have e2 : ∑ m, (-(2 * (u * p (.inl m))) - -(2 * (v * p (.inr m)))) ^ 2
            = ∑ m, (2 * (v * p (.inr m)) - 2 * (u * p (.inl m))) ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [e1, e2]
        ring)
    exact this
  · have := sq_div_le (U := depthL p) (V := depthR p) (u := u) (v := v) (ε := ε) (δ := δ)
      (r := √(sqDist p)) (n := Fintype.card ι) (Γ := ∑ m, n m ^ 2) (Γw := Γw) (S2 := S2) hg
      (Nat.cast_nonneg _) hε hδ hV0 hV1 hr0 hN0 (by rw [hr2]; exact hN2) rfl rfl hWr hu hv huv rfl
      (by rw [hr2]; exact f5) (by rw [hr2]; exact f3) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (eΓw ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) f2
    rwa [hr2] at this

/-- **The drift of `F`.** Two points `x`, `y` of the closed unit ball move with drifts `a` and `a'`,
and with the noise `u dB` and `v dB`, where `u² = g U`, `v² = g V` and `u v ≥ 0`. Suppose
`|x · a - y · a'| ≤ L |x - y|`, `|y · a'| ≤ L` and `|(x - y) · (a - a')| ≤ L |x - y|²`. Then for
`ε, δ` in `(0, 1]` the drift of `F` is at most `C r (5 - 2 log r)` with `r = |x - y|`, up to two
errors that vanish as `ε → 0` and then `δ → 0`. The constant `C` depends on the dimension, on `g`
and on `L`, and not on `ε`, `δ` or the points. -/
theorem generator_lyapunov_le {g L ε δ : ℝ} {p : ι ⊕ ι → ℝ} {a a' : ι → ℝ} {u v : ℝ}
    (hp : p ∈ ballPairs ι) (hg : 0 ≤ g) (hL : 0 ≤ L) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hu : u ^ 2 = g * depthL p) (hv : v ^ 2 = g * depthR p) (huv : 0 ≤ u * v)
    (h1 : |∑ i, p (.inl i) * a i - ∑ i, p (.inr i) * a' i| ≤ L * √(sqDist p))
    (h2 : |∑ i, p (.inr i) * a' i| ≤ L)
    (h3 : |∑ i, (p (.inl i) - p (.inr i)) * (a i - a' i)| ≤ L * sqDist p) :
    generator (Sum.elim a a') (fun i k ↦ ∑ m, pairNoise u v i m * pairNoise u v k m)
        (lyapunov ε δ) p
      ≤ (64 * Fintype.card ι * (9 * L + 7 * Fintype.card ι * g + 40 * g) + L
          + Fintype.card ι * (8 + 16 * (9 + 4 * Fintype.card ι)) * g)
            * (√(sqDist p) * (5 - 2 * Real.log √(sqDist p)))
        + 512 * Fintype.card ι * g * (5 - Real.log δ) * defect ε p
        + Fintype.card ι / 2 * g * ((δ + ε) / √δ) := by
  obtain ⟨D, n, hN, hD, hd⟩ := exists_hasIto_rounded hp hg hL hε hu hv huv h1 h2 h3
  have hd := hd δ hδ
  have hN0 := rounded_pos hε p
  have hρ0 := sqDist_nonneg p
  have hρ := hasIto_sqDist p a a' u v
  have hl2 := two_le_factor hε hε1 hδ hδ1 hp
  have hr2 : √(sqDist p) ^ 2 = sqDist p := Real.sq_sqrt hρ0
  have hr0 := Real.sqrt_nonneg (sqDist p)
  have hr4 : √(sqDist p) ≤ 2 := Real.sqrt_le_iff.2 ⟨zero_le_two, by linarith [sqDist_le_four hp]⟩
  have hη := defect_nonneg hε p
  -- the calculus
  have hq := ((HasIto.const δ).add hρ).add hN
  have hG := hN.mul ((HasIto.const 5).sub (hq.log_comp (show 0 < δ + sqDist p + rounded ε p by
    positivity)))
  obtain ⟨E, e, hR, hE, he⟩ := exists_hasIto_sqrt ((HasIto.const δ).add hρ)
    (show 0 < δ + sqDist p by positivity)
  have hF := (hG.const_mul (64 * Fintype.card ι)).add hR
  have hgen := hF.drift
  change generator _ _ (lyapunov ε δ) p = _ at hgen
  rw [hgen]
  -- the square root
  have hR0 : 0 < √(δ + sqDist p) := Real.sqrt_pos.2 (by positivity)
  have hE' := drift_sqrt_le (d := u - v) (n := Fintype.card ι) (r := √(sqDist p))
    (R := √(δ + sqDist p)) (Γ' := ∑ m, e m ^ 2) (LR := E) hL hr0 hR0
    (Real.sqrt_le_sqrt (by linarith)) (by rw [hr2]; exact h3)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by
      rw [eq_div_iff (by positivity), mul_comm, hE]; ring)
  -- the logarithm
  set nρ : ι → ℝ := fun m ↦ 2 * ((u - v) * (p (.inl m) - p (.inr m))) with hnρ
  have hΓρ : ∑ m, nρ m ^ 2 = 4 * ((u - v) ^ 2 * √(sqDist p) ^ 2) := by
    rw [hr2, sqDist, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [hnρ]; ring
  have hΓx : |∑ m, n m * nρ m| ≤ (∑ m, n m ^ 2) / 4 + ∑ m, nρ m ^ 2 := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ abs_le.2 ⟨?_, ?_⟩)
    · linarith [sq_nonneg (n m / 2 + nρ m)]
    · linarith [sq_nonneg (n m / 2 - nρ m)]
  have hd2 : (u - v) ^ 2 ≤ 2 * g * √(sqDist p) := by
    calc (u - v) ^ 2 ≤ g * |depthL p - depthR p| := sq_sub_le hg hu hv huv
      _ ≤ g * (2 * √(sqDist p)) := by gcongr; exact abs_depth_sub_le hp
      _ = _ := by ring
  have hG' := drift_log_le (L := L) (d := u - v) (r := √(sqDist p)) (N := rounded ε p)
    (Γ := ∑ m, n m ^ 2) (Γx := ∑ m, n m * nρ m) (Γρ := ∑ m, nρ m ^ 2) (LN := D)
    (C₁ := 5 * L + 7 * Fintype.card ι * g + 28 * g) (η := 8 * g * defect ε p) (δ := δ)
    (Lρ := 2 * ∑ i, (p (.inl i) - p (.inr i)) * (a i - a' i) + Fintype.card ι * (u - v) ^ 2)
    (LG := rounded ε p * (0 - ((0 + (2 * ∑ i, (p (.inl i) - p (.inr i)) * (a i - a' i)
        + Fintype.card ι * (u - v) ^ 2) + D) / (δ + sqDist p + rounded ε p)
        - 1 / 2 * ((∑ m, (0 + nρ m + n m) ^ 2) / (δ + sqDist p + rounded ε p) ^ 2)))
        + (5 - Real.log (δ + sqDist p + rounded ε p)) * D
        + ∑ m, n m * (0 - (0 + nρ m + n m) / (δ + sqDist p + rounded ε p)))
    hg hL (by positivity) (by positivity) hN0 hδ hr0 hr4 (by rw [hr2]) rfl hl2 hd2
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hΓρ hΓx hD
    (by
      have := (abs_le.1 h3).1
      have h4 : 0 ≤ (Fintype.card ι : ℝ) * (u - v) ^ 2 := by positivity
      rw [hr2]; linarith)
    (by
      have e1 : ∑ m, (0 + nρ m + n m) ^ 2
          = ∑ m, nρ m ^ 2 + 2 * ∑ m, n m * nρ m + ∑ m, n m ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have e2 : ∑ m, n m * (0 - (0 + nρ m + n m) / (δ + sqDist p + rounded ε p))
          = -((∑ m, n m ^ 2 + ∑ m, n m * nρ m) / (δ + sqDist p + rounded ε p)) := by
        rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [e1, e2]; ring)
  -- the sum
  have hκ : √(sqDist p) ≤ √(sqDist p) * (5 - 2 * Real.log √(sqDist p)) := by
    rcases hr0.eq_or_lt with h | h
    · simp [← h]
    · refine le_mul_of_one_le_right hr0 ?_
      have : Real.log √(sqDist p) ≤ Real.log 2 := Real.log_le_log h hr4
      linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]
  have h5 := mul_le_mul_of_nonneg_left hG' (by positivity : (0 : ℝ) ≤ 64 * Fintype.card ι)
  have h6 := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ Fintype.card ι / 2)
  have h7 := mul_le_mul_of_nonneg_left hκ (by positivity : (0 : ℝ) ≤ 64 * Fintype.card ι
    * (4 * L + 12 * g) + L + Fintype.card ι * (8 + 16 * (9 + 4 * Fintype.card ι)) * g)
  refine (add_le_add h5 (hE'.trans (add_le_add_right h6 _))).trans ?_
  have h8 : (∑ m, n m ^ 2) / (4 * (δ + sqDist p + rounded ε p))
      = 1 / 4 * ((∑ m, n m ^ 2) / (δ + sqDist p + rounded ε p)) := by
    rw [mul_comm 4, ← div_div]; ring
  rw [h8]
  linarith

/-- The bound of `generator_lyapunov_le` with one positive constant for all `g` in `[0, G]`. -/
theorem exists_generator_lyapunov_le (ι : Type*) [Fintype ι] [DecidableEq ι] {G L : ℝ}
    (hG : 0 ≤ G) (hL : 0 ≤ L) :
    ∃ C, 0 < C ∧ ∀ {g ε δ : ℝ} {p : ι ⊕ ι → ℝ} {a a' : ι → ℝ} {u v : ℝ}, p ∈ ballPairs ι →
      0 ≤ g → g ≤ G → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 → u ^ 2 = g * depthL p →
      v ^ 2 = g * depthR p → 0 ≤ u * v →
      |∑ i, p (.inl i) * a i - ∑ i, p (.inr i) * a' i| ≤ L * √(sqDist p) →
      |∑ i, p (.inr i) * a' i| ≤ L →
      |∑ i, (p (.inl i) - p (.inr i)) * (a i - a' i)| ≤ L * sqDist p →
      generator (Sum.elim a a') (fun i k ↦ ∑ m, pairNoise u v i m * pairNoise u v k m)
          (lyapunov ε δ) p
        ≤ C * (√(sqDist p) * (5 - 2 * Real.log √(sqDist p)))
          + C * (5 - Real.log δ) * defect ε p + C * ((δ + ε) / √δ) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨(64 * n * (9 * L + 7 * n * G + 40 * G) + L + n * (8 + 16 * (9 + 4 * n)) * G)
    + 512 * n * G + n / 2 * G + 1, by positivity,
    fun {g ε δ p a a' u v} hp hg hgG hε hε1 hδ hδ1 hu hv huv h1 h2 h3 ↦
      (generator_lyapunov_le hp hg hL hε hε1 hδ hδ1 hu hv huv h1 h2 h3).trans ?_⟩
  have hr0 := Real.sqrt_nonneg (sqDist p)
  have hr2 : √(sqDist p) ≤ 2 := Real.sqrt_le_iff.2 ⟨zero_le_two, by linarith [sqDist_le_four hp]⟩
  have hκ : 0 ≤ √(sqDist p) * (5 - 2 * Real.log √(sqDist p)) := by
    refine mul_nonneg hr0 ?_
    rcases hr0.eq_or_lt with h | h
    · simp [← h]
    · linarith [Real.log_le_sub_one_of_pos h]
  have hη := defect_nonneg hε p
  have hlδ : 0 ≤ 5 - Real.log δ := by linarith [Real.log_le_sub_one_of_pos hδ]
  rw [← hn]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right ?_ hκ) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ hlδ) hη)) (mul_le_mul_of_nonneg_right ?_ (by positivity))
  · have : 0 ≤ 512 * n * G + n / 2 * G + 1 := by positivity
    have : 64 * n * (9 * L + 7 * n * g + 40 * g) + L + n * (8 + 16 * (9 + 4 * n)) * g
      ≤ 64 * n * (9 * L + 7 * n * G + 40 * G) + L + n * (8 + 16 * (9 + 4 * n)) * G := by gcongr
    linarith
  · have : 0 ≤ (64 * n * (9 * L + 7 * n * G + 40 * G) + L + n * (8 + 16 * (9 + 4 * n)) * G)
      + n / 2 * G + 1 := by positivity
    have : 512 * n * g ≤ 512 * n * G := by gcongr
    linarith
  · have : 0 ≤ (64 * n * (9 * L + 7 * n * G + 40 * G) + L + n * (8 + 16 * (9 + 4 * n)) * G)
      + 512 * n * G + 1 := by positivity
    have : n / 2 * g ≤ n / 2 * G := by gcongr
    linarith

end MathFinLib.FilteredIto.UnitBall
