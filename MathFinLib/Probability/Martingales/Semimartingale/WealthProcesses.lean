/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.MaximalInProbability
public import MathFinLib.Probability.Analysis.SubsequenceInMeasure
public import MathFinLib.Probability.Martingales.Semimartingale.EmeryTopology

/-!
# Wealth processes: tightness and convergence in the semimartingale topology

A set `𝒳` of nonnegative processes which start from `1` is a set of **wealth processes** if it is
convex, contains the constant `1`, and allows an investor to divide the wealth at any time, in
proportions known at that time, between two strictly positive members (fork convexity). The wealth
processes `1 + ∫ H dS ≥ 0` of a market with general predictable strategies `H` are the example.
Let the final values `X T`, for `X ∈ 𝒳`, be bounded in probability: there is no unbounded profit
with bounded risk.

Then `𝒳` is predictably uniformly tight: the elementary integrals `∫ V dX` with `|V| ≤ 1` and
`X ∈ 𝒳` are bounded in probability. If moreover the final values of some `X n ∈ 𝒳` tend in
probability to a random variable `ξ` which is asymptotically maximal for `𝒳`, then the processes
themselves converge in the semimartingale topology. In the theorem of Delbaen and Schachermayer this
is the step from the convergence of final gains to the convergence of the strategies.

Both conclusions are in Theorem 3.3 of Cuchiero and Teichmann, for sets of semimartingales which are
closed in the semimartingale topology and under predictable concatenation, and for sequences which
converge uniformly in probability; their Remark 4.11 notes that fork convexity is enough for the
tightness. That final values with a maximal limit give uniform convergence is Lemma 4.5 of Delbaen
and Schachermayer. The statement here asks for fork convexity in the form of Kardaras, with a
proportion, for convexity and for the constant `1`, and not for closedness. The two sets of
hypotheses are not compared.

**The proof** uses finite deterministic grids and no decomposition of semimartingales and no change
of measure. The sequence itself converges: one does not pass to convex combinations of its tail.
* Let `w` be the final wealth of an investor who holds the proportions `θ i` in `X n` and `1 - θ i`
  in `X m` between the grid points, and `w'` the one with the two proportions exchanged. For returns
  `a, b > 0` one has `(θ a + (1 - θ) b) ((1 - θ) a + θ b) = a b + θ (1 - θ) (a - b)²`, so
  `w w' ≥ X n T * X m T`, and `(w + w') / 2` is at least about `ξ`. As `ξ` is maximal, it is about
  `ξ`, and then so are `w` and `w'`, uniformly in the grid and the proportions.
* Two wealth processes with final values near `ξ` are close at all times: where one is above the
  other by `δ`, the investor could move into the lower one and keep `δ` in cash. Cuchiero and
  Teichmann quote this step as Lemma 4.5 of Delbaen and Schachermayer and Lemma 3.2 of Kabanov.
* So the switched wealth stays close to `X n` and to `X m`, and the gains `∑ θ i (Δ X n - Δ X m)`
  are the difference of two such wealths up to gains with small holdings, which the tightness
  controls. After a time at which one of the wealths is small, all gains are small by scaling.
* For the tightness itself one switches between `X` and `1`.

## Main definitions

* `IsWealthProcessSet`: a convex and fork convex set of nonnegative processes from `1`.

## Main results

* `IsWealthProcessSet.exists_emerySup_le`: predictable uniform tightness.
* `IsWealthProcessSet.eventually_emerySup_sub_le`: wealth processes whose final values tend to an
  asymptotically maximal limit form a Cauchy family for the semimartingale topology.
* `IsWealthProcessSet.exists_tendstoEmery`: the limit process.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994], Section 4; Lemma 4.5 for final values and all times
* [Yu. M. Kabanov, *On the FTAP of Kreps–Delbaen–Schachermayer*][Kabanov1997], Lemma 3.2
* [C. Kardaras, *On the closure in the Emery topology of semimartingale wealth-process
  sets*][Kardaras2013Emery], Definition 1.1
* [C. Cuchiero and J. Teichmann, *A convergence result for the Emery topology and a variant of the
  proof of the fundamental theorem of asset pricing*][CuchieroTeichmann2015], Theorem 3.3

## Tags

wealth process, fork convexity, semimartingale topology, predictable uniform tightness, maximal
element, no unbounded profit with bounded risk, JEL G11, MSC 60G44, MSC 60H05, MSC 91G10
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {𝒳 : Set (ℝ≥0 → Ω → ℝ)} {X : κ → ℝ≥0 → Ω → ℝ} {l : Filter κ} {T : ℝ≥0} {ξ : Ω → ℝ}
  {ε : ℝ≥0∞}

/-- A set of **wealth processes** on `[0, T]`: adapted càdlàg processes which start from `1` and are
nonnegative on `[0, T]` almost surely, among them the constant `1`, which is convex and
**fork convex**: from a time `s ≤ T` on the wealth `X s` can be divided, in proportions known at
`s`, between two strictly positive processes of the set.

This differs from Definition 1.1 of Kardaras, who takes the name fork convex from Žitković (2002)
and asks for semimartingales, for some strictly positive one among them, and for fork convexity.
Here the processes are not assumed to be semimartingales, the constant `1` belongs to the set, and
convexity is a condition of its own. -/
structure IsWealthProcessSet (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (𝒳 : Set (ℝ≥0 → Ω → ℝ)) : Prop where
  adapted : ∀ X ∈ 𝒳, StronglyAdapted 𝓕 X
  cadlag : ∀ X ∈ 𝒳, ∀ ω, IsCadlag (X · ω)
  nonneg : ∀ X ∈ 𝒳, ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ X t ω
  zero : ∀ X ∈ 𝒳, ∀ᵐ ω ∂P, X 0 ω = 1
  one_mem : (fun _ _ ↦ 1) ∈ 𝒳
  convex : Convex ℝ 𝒳
  fork : ∀ X ∈ 𝒳, ∀ Y ∈ 𝒳, ∀ Z ∈ 𝒳, (∀ᵐ ω ∂P, ∀ t ≤ T, 0 < Y t ω) →
    (∀ᵐ ω ∂P, ∀ t ≤ T, 0 < Z t ω) → ∀ s ≤ T, ∀ θ : Ω → ℝ, StronglyMeasurable[𝓕 s] θ →
      (∀ ω, θ ω ∈ Icc (0 : ℝ) 1) → ∃ W ∈ 𝒳, ∀ᵐ ω ∂P, ∀ t ≤ T, W t ω = if t ≤ s then X t ω else
        X s ω * (θ ω * (Y t ω / Y s ω) + (1 - θ ω) * (Z t ω / Z s ω))

/-! ### Switching between two paths -/

/-- The wealth on a grid of an investor who starts with `1` and holds between the grid points `i`
and `i + 1` the proportion `θ i` of the wealth in `y` and the rest in `z`. -/
private noncomputable def switched (θ y z : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (θ i * (y (i + 1) / y i) + (1 - θ i) * (z (i + 1) / z i))

section Switched

variable {θ y z : ℕ → ℝ}

private lemma switched_zero : switched θ y z 0 = 1 := Finset.prod_range_zero _

private lemma switched_succ (n : ℕ) : switched θ y z (n + 1) =
    switched θ y z n * (θ n * (y (n + 1) / y n) + (1 - θ n) * (z (n + 1) / z n)) :=
  Finset.prod_range_succ _ _

private lemma switched_comm (n : ℕ) : switched θ y z n = switched (fun i ↦ 1 - θ i) z y n :=
  Finset.prod_congr rfl fun i _ ↦ by ring

private lemma switched_pos (hθ : ∀ i, θ i ∈ Icc (0 : ℝ) 1) (hy : ∀ i, 0 < y i) (hz : ∀ i, 0 < z i)
    (n : ℕ) : 0 < switched θ y z n :=
  Finset.prod_pos fun i _ ↦ convex_Ioi (0 : ℝ) (div_pos (hy _) (hy _)) (div_pos (hz _) (hz _))
    (hθ i).1 (sub_nonneg.2 (hθ i).2) (add_sub_cancel _ _)

/-- **Two complementary switching strategies** multiply to at least the product of the two assets:
`(θ a + (1 - θ) b) ((1 - θ) a + θ b) = a b + θ (1 - θ) (a - b)²`. -/
private lemma mul_le_switched_mul_switched (hθ : ∀ i, θ i ∈ Icc (0 : ℝ) 1) (hy : ∀ i, 0 < y i)
    (hz : ∀ i, 0 < z i) (hy0 : y 0 = 1) (hz0 : z 0 = 1) (n : ℕ) :
    y n * z n ≤ switched θ y z n * switched (fun i ↦ 1 - θ i) y z n := by
  induction n with
  | zero => simp [switched_zero, hy0, hz0]
  | succ n ih =>
    have hy' := (hy n).ne'
    have hz' := (hz n).ne'
    rw [switched_succ, switched_succ, mul_mul_mul_comm]
    have e : y (n + 1) * z (n + 1) = y n * z n * (y (n + 1) / y n * (z (n + 1) / z n)) := by
      field_simp
    rw [e]
    refine mul_le_mul ih ?_ (mul_nonneg (div_pos (hy _) (hy _)).le (div_pos (hz _) (hz _)).le)
      (mul_nonneg (switched_pos hθ hy hz n).le (switched_pos (fun i ↦
        ⟨sub_nonneg.2 (hθ i).2, sub_le_self _ (hθ i).1⟩) hy hz n).le)
    nlinarith [mul_nonneg (mul_nonneg (hθ n).1 (sub_nonneg.2 (hθ n).2))
      (sq_nonneg (y (n + 1) / y n - z (n + 1) / z n))]

/-- The gains of the exposure `θ` to the difference of the two assets, expressed by the switched
wealth and by gains of small exposures to the assets themselves. -/
private lemma sum_mul_sub_eq_switched (hy : ∀ i, 0 < y i) (hz : ∀ i, 0 < z i) (hz0 : z 0 = 1)
    (n : ℕ) :
    ∑ i ∈ Finset.range n, θ i * ((y (i + 1) - z (i + 1)) - (y i - z i)) =
      switched θ y z n - z n
        - ∑ i ∈ Finset.range n,
          (1 - θ i) * (switched θ y z i / z i - 1) * (z (i + 1) - z i)
        - ∑ i ∈ Finset.range n, θ i * (switched θ y z i / y i - 1) * (y (i + 1) - y i) := by
  induction n with
  | zero => simp [switched_zero, hz0]
  | succ n ih =>
    have := (hy n).ne'
    have := (hz n).ne'
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, switched_succ]
    field_simp
    ring

/-- A lower bound for the gains per unit of wealth: `-∑ ψ i (y (i + 1) / y i - 1)` is at most the
quotient of the wealth with the proportions `1 - ψ i` in `y` and `y n`. -/
private lemma neg_sum_le_switched_div {ψ : ℕ → ℝ} (hψ : ∀ i, ψ i ∈ Icc (0 : ℝ) 1)
    (hy : ∀ i, 0 < y i) (hy0 : y 0 = 1) (n : ℕ) :
    -∑ i ∈ Finset.range n, ψ i * (y (i + 1) / y i - 1) ≤
      switched (fun i ↦ 1 - ψ i) y (fun _ ↦ 1) n / y n := by
  have hψ' (i : ℕ) : 1 - ψ i ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 (hψ i).2, sub_le_self _ (hψ i).1⟩
  have key : y n ≤ Real.exp (∑ i ∈ Finset.range n, ψ i * (y (i + 1) / y i - 1)) *
      switched (fun i ↦ 1 - ψ i) y (fun _ ↦ 1) n := by
    induction n with
    | zero => simp [switched_zero, hy0]
    | succ n ih =>
      set r := y (n + 1) / y n with hr
      have hr0 : 0 < r := div_pos (hy _) (hy _)
      have hf : 0 < (1 - ψ n) * r + (1 - (1 - ψ n)) * (1 / 1) := by
        rw [div_one]
        exact convex_Ioi (0 : ℝ) hr0 (one_pos (α := ℝ)) (hψ' n).1 (sub_nonneg.2 (hψ' n).2)
          (add_sub_cancel _ _)
      have e : y (n + 1) = y n * r := by
        rw [hr, mul_div_cancel₀ _ (hy n).ne']
      rw [e, Finset.sum_range_succ, Real.exp_add, switched_succ, mul_mul_mul_comm]
      refine mul_le_mul ih ?_ hr0.le (mul_nonneg (Real.exp_pos _).le
        (switched_pos hψ' hy (fun _ ↦ one_pos) n).le)
      have h1 : 1 + ψ n * (r - 1) ≤ Real.exp (ψ n * (r - 1)) := by
        linarith [Real.add_one_le_exp (ψ n * (r - 1))]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 hf.le)
      nlinarith [mul_nonneg (mul_nonneg (hψ n).1 (sub_nonneg.2 (hψ n).2)) (sq_nonneg (r - 1))]
  refine ((lt_add_one _).le.trans (Real.add_one_le_exp _)).trans ?_
  rw [Real.exp_neg, le_div_iff₀ (hy n), inv_mul_le_iff₀ (Real.exp_pos _)]
  exact key

/-- The gains of a holding between `0` and `1` in an asset between `1 / 2` and `c` are bounded
below, as soon as a switched wealth is bounded above. -/
private lemma neg_le_sum_mul_sub {φ : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hφ : ∀ i, φ i ∈ Icc (0 : ℝ) 1)
    (hy : ∀ i, 1 / 2 ≤ y i) (hyc : ∀ i, y i ≤ c) (hy0 : y 0 = 1) {n : ℕ}
    (hw : switched (fun i ↦ 1 - φ i * y i / c) y (fun _ ↦ 1) n ≤ c) :
    -(2 * c ^ 2) ≤ ∑ i ∈ Finset.range n, φ i * (y (i + 1) - y i) := by
  have hy' (i : ℕ) : 0 < y i := one_half_pos.trans_le (hy i)
  have hψ (i : ℕ) : φ i * y i / c ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (mul_nonneg (hφ i).1 (hy' i).le) hc.le, (div_le_one hc).2 ?_⟩
    exact (mul_le_of_le_one_left (hy' i).le (hφ i).2).trans (hyc i)
  have h1 := neg_sum_le_switched_div hψ hy' hy0 n
  have h2 : switched (fun i ↦ 1 - φ i * y i / c) y (fun _ ↦ 1) n / y n ≤ 2 * c := by
    rw [div_le_iff₀ (hy' n)]
    nlinarith [hy n]
  have e : ∑ i ∈ Finset.range n, φ i * (y (i + 1) - y i) =
      c * ∑ i ∈ Finset.range n, φ i * y i / c * (y (i + 1) / y i - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := (hy' i).ne'
    field_simp
  rw [e]
  nlinarith

end Switched

/-! ### Grids with proportions -/

/-- One of the events `B 0, …, B i` has occurred. -/
private def occ (B : ℕ → Set Ω) (i : ℕ) : Set Ω := {ω | ∃ k ≤ i, ω ∈ B k}

/-- If one of the events `B 0, …, B n` occurs, then there is a first one. -/
private lemma exists_first {B : ℕ → Set Ω} {ω : Ω} {n : ℕ} (h : ω ∈ occ B n) :
    ∃ m ≤ n, ω ∈ B m ∧ (∀ i < m, ω ∉ B i) ∧ ∀ i, ω ∈ occ B i ↔ m ≤ i := by
  classical
  obtain ⟨k, hk, hkB⟩ := h
  have hex : ∃ k, ω ∈ B k := ⟨k, hkB⟩
  exact ⟨Nat.find hex, (Nat.find_min' hex hkB).trans hk, Nat.find_spec hex,
    fun i hi ↦ Nat.find_min hex hi, fun i ↦ (Nat.find_le_iff hex i).symm⟩

/-- A grid of times from `0` to `T` with a proportion in `[0, 1]` for each of its intervals, known
at the start of the interval. -/
private structure GridWeight (𝓕 : Filtration ℝ≥0 mΩ) (T : ℝ≥0) where
  time : ℕ → ℝ≥0
  last : ℕ
  weight : ℕ → Ω → ℝ
  mono : Monotone time
  time_zero : time 0 = 0
  time_le : ∀ i, time i ≤ T
  time_last : time last = T
  measurable : ∀ i, StronglyMeasurable[𝓕 (time i)] (weight i)
  mem : ∀ i ω, weight i ω ∈ Icc (0 : ℝ) 1

namespace GridWeight

/-- The complementary proportions. -/
private def compl (w : GridWeight 𝓕 T) : GridWeight 𝓕 T where
  __ := w
  weight i ω := 1 - w.weight i ω
  measurable i := stronglyMeasurable_const.sub (w.measurable i)
  mem i ω := ⟨sub_nonneg.2 (w.mem i ω).2, sub_le_self _ (w.mem i ω).1⟩

/-- Other proportions on the same grid. -/
private def withWeight (w : GridWeight 𝓕 T) (φ : ℕ → Ω → ℝ)
    (hφ : ∀ i, StronglyMeasurable[𝓕 (w.time i)] (φ i)) (hφ1 : ∀ i ω, φ i ω ∈ Icc (0 : ℝ) 1) :
    GridWeight 𝓕 T where
  __ := w
  weight := φ
  measurable := hφ
  mem := hφ1

private lemma measurableSet_occ (w : GridWeight 𝓕 T) {B : ℕ → Set Ω}
    (hB : ∀ i, MeasurableSet[𝓕 (w.time i)] (B i)) (i : ℕ) :
    MeasurableSet[𝓕 (w.time i)] (occ B i) := by
  have e : occ B i = ⋃ k ∈ Finset.range (i + 1), B k := by
    ext ω
    simp [occ]
  rw [e]
  exact Finset.measurableSet_biUnion _ fun k hk ↦
    𝓕.mono (w.mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) _ (hB k)

/-- The proportion is `0` from the first grid time on at which `B` occurs. -/
private noncomputable def stop (w : GridWeight 𝓕 T) (B : ℕ → Set Ω)
    (hB : ∀ i, MeasurableSet[𝓕 (w.time i)] (B i)) : GridWeight 𝓕 T where
  __ := w
  weight i := (occ B i)ᶜ.indicator (w.weight i)
  measurable i := (w.measurable i).indicator (w.measurableSet_occ hB i).compl
  mem i ω := ⟨indicator_nonneg (fun _ _ ↦ (w.mem i _).1) ω,
    indicator_le' (fun _ _ ↦ (w.mem i _).2) (fun _ _ ↦ zero_le_one) ω⟩

/-- The switched wealth on the grid. -/
private noncomputable def wealth (w : GridWeight 𝓕 T) (Y Z : ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  switched (w.weight · ω) (fun i ↦ Y (w.time i) ω) (fun i ↦ Z (w.time i) ω) k

/-- The gains of the exposure `w` to `Y`, up to the grid point `k`. -/
private noncomputable def gain (w : GridWeight 𝓕 T) (Y : ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range k, w.weight i ω * (Y (w.time (i + 1)) ω - Y (w.time i) ω)

variable {Y Z : ℝ≥0 → Ω → ℝ}

private lemma wealth_compl (w : GridWeight 𝓕 T) (k : ℕ) (ω : Ω) :
    w.compl.wealth Y Z k ω = w.wealth Z Y k ω := (switched_comm k).symm

private lemma stronglyMeasurable_wealth (w : GridWeight 𝓕 T) (hY : StronglyAdapted 𝓕 Y)
    (hZ : StronglyAdapted 𝓕 Z) (k : ℕ) : StronglyMeasurable[𝓕 (w.time k)] (w.wealth Y Z k) := by
  have h (W : ℝ≥0 → Ω → ℝ) (hW : StronglyAdapted 𝓕 W) {i : ℕ} (hi : i ≤ k) :
      Measurable[𝓕 (w.time k)] (W (w.time i)) :=
    ((hW _).mono (𝓕.mono (w.mono hi))).measurable
  refine Measurable.stronglyMeasurable ?_
  change Measurable[𝓕 (w.time k)] fun ω ↦ ∏ i ∈ Finset.range k,
    (w.weight i ω * (Y (w.time (i + 1)) ω / Y (w.time i) ω)
      + (1 - w.weight i ω) * (Z (w.time (i + 1)) ω / Z (w.time i) ω))
  refine Finset.measurable_fun_prod _ fun i hi ↦ ?_
  have hi' := Finset.mem_range.1 hi
  have hθ : Measurable[𝓕 (w.time k)] (w.weight i) :=
    ((w.measurable i).mono (𝓕.mono (w.mono hi'.le))).measurable
  exact (hθ.mul ((h Y hY hi').div (h Y hY hi'.le))).add
    ((measurable_const.sub hθ).mul ((h Z hZ hi').div (h Z hZ hi'.le)))

private lemma stronglyMeasurable_gain (w : GridWeight 𝓕 T) (hY : StronglyAdapted 𝓕 Y) (k : ℕ) :
    StronglyMeasurable[𝓕 (w.time k)] (w.gain Y k) := by
  refine Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ ?_
  have hi' := Finset.mem_range.1 hi
  exact ((w.measurable i).mono (𝓕.mono (w.mono hi'.le))).mul
    (((hY _).mono (𝓕.mono (w.mono hi'))).sub ((hY _).mono (𝓕.mono (w.mono hi'.le))))

private lemma time_eq (w : GridWeight 𝓕 T) {i : ℕ} (hi : w.last ≤ i) : w.time i = T :=
  le_antisymm (w.time_le i) (w.time_last.symm.trans_le (w.mono hi))

/-- With stopped proportions the final gain is the gain at the first occurrence of `B`. -/
private lemma exists_gain_stop_eq (w : GridWeight 𝓕 T) {B : ℕ → Set Ω}
    (hB : ∀ i, MeasurableSet[𝓕 (w.time i)] (B i)) {ω : Ω} (h : ∃ k ≤ w.last, ω ∈ B k) :
    ∃ k ≤ w.last, ω ∈ B k ∧ (w.stop B hB).gain Y w.last ω = w.gain Y k ω := by
  obtain ⟨k, hk, hkB, -, hocc⟩ := exists_first h
  refine ⟨k, hk, hkB, ?_⟩
  have h1 (i : ℕ) : (w.stop B hB).weight i ω = if i < k then w.weight i ω else 0 := by
    change (occ B i)ᶜ.indicator (w.weight i) ω = _
    by_cases hi : i < k
    · rw [ite_eq_left hi, indicator_of_mem (mt (hocc i).1 hi.not_ge)]
    · rw [ite_eq_right hi, indicator_of_notMem (not_not.2 ((hocc i).2 (not_lt.1 hi)))]
  simp only [gain, h1, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun i ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans_le hk, h⟩⟩

/-- **The switched wealth is a wealth process**, seen on the grid. -/
private lemma exists_mem_wealth_ae_eq (h : IsWealthProcessSet 𝓕 P T 𝒳) (hY : Y ∈ 𝒳) (hZ : Z ∈ 𝒳)
    (hYp : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < Y t ω) (hZp : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < Z t ω)
    (w : GridWeight 𝓕 T) (n : ℕ) : ∃ X ∈ 𝒳, (∀ᵐ ω ∂P, ∀ t ≤ T, 0 < X t ω) ∧
      ∀ᵐ ω ∂P, ∀ k ≤ n, X (w.time k) ω = w.wealth Y Z k ω := by
  induction n with
  | zero =>
    refine ⟨_, h.one_mem, .of_forall fun _ _ _ ↦ one_pos, .of_forall fun ω k hk ↦ ?_⟩
    rw [Nat.le_zero.1 hk]
    exact switched_zero.symm
  | succ n ih =>
    obtain ⟨X, hX, hXp, he⟩ := ih
    obtain ⟨W, hW, hWe⟩ := h.fork X hX Y hY Z hZ hYp hZp (w.time n) (w.time_le n) (w.weight n)
      (w.measurable n) (w.mem n)
    refine ⟨W, hW, ?_, ?_⟩
    · filter_upwards [hXp, hYp, hZp, hWe] with ω h1 h2 h3 h4 t ht
      rw [h4 t ht]
      split_ifs
      · exact h1 t ht
      · exact mul_pos (h1 _ (w.time_le n)) (convex_Ioi (0 : ℝ)
          (div_pos (h2 t ht) (h2 _ (w.time_le n))) (div_pos (h3 t ht) (h3 _ (w.time_le n)))
            (w.mem n ω).1 (sub_nonneg.2 (w.mem n ω).2) (add_sub_cancel _ _))
    · filter_upwards [he, hYp, hZp, hWe] with ω hω hYω hZω hWω k hk
      rw [hWω _ (w.time_le _)]
      rcases Nat.le_succ_iff.1 hk with hk | rfl
      · rw [ite_eq_left (w.mono hk), hω k hk]
      rw [wealth, switched_succ]
      change _ = w.wealth Y Z n ω * _
      rw [← hω n le_rfl]
      split_ifs with ht
      · have e : w.time (n + 1) = w.time n := le_antisymm ht (w.mono n.le_succ)
        rw [e, div_self (hYω _ (w.time_le n)).ne', div_self (hZω _ (w.time_le n)).ne']
        ring
      · rfl

end GridWeight

/-! ### Tightness on grids -/

section Tightness

variable {Y Z : ℝ≥0 → Ω → ℝ}

/-- **Switching at the first occurrence**: hold `A` until one of the events `B 0, …, B (n - 1)`
occurs, and then the process `U j` with the number `j` of the first event. -/
private lemma exists_switch_first (h : IsWealthProcessSet 𝓕 P T 𝒳) (w : GridWeight 𝓕 T)
    {B : ℕ → Set Ω} (hB : ∀ i, MeasurableSet[𝓕 (w.time i)] (B i)) {A : ℝ≥0 → Ω → ℝ}
    {U : ℕ → ℝ≥0 → Ω → ℝ}
    (hA : A ∈ 𝒳) (hAp : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < A t ω) (hU : ∀ i, U i ∈ 𝒳)
    (hUp : ∀ i, ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < U i t ω) (n : ℕ) :
    ∃ V ∈ 𝒳, (∀ᵐ ω ∂P, ∀ t ≤ T, 0 < V t ω) ∧ ∀ᵐ ω ∂P, ∀ t ≤ T,
      ((∀ j < n, ω ∉ B j) → V t ω = A t ω) ∧
      ∀ j < n, ω ∈ B j → (∀ i < j, ω ∉ B i) → V t ω = if t ≤ w.time j then A t ω else
        A (w.time j) ω * (U j t ω / U j (w.time j) ω) := by
  induction n with
  | zero => exact ⟨A, hA, hAp, .of_forall fun ω t _ ↦ ⟨fun _ ↦ rfl, fun j hj ↦
      absurd hj j.not_lt_zero⟩⟩
  | succ n ih =>
    obtain ⟨V, hV, hVp, hVe⟩ := ih
    set F : Set Ω := B n ∩ ⋂ i ∈ Finset.range n, (B i)ᶜ with hF
    have hFm : MeasurableSet[𝓕 (w.time n)] F := (hB n).inter
      (Finset.measurableSet_biInter _ fun i hi ↦
        𝓕.mono (w.mono (Finset.mem_range.1 hi).le) _ (hB i).compl)
    have hFmem (ω : Ω) : ω ∈ F ↔ ω ∈ B n ∧ ∀ i < n, ω ∉ B i := by simp [hF]
    have hθ (ω : Ω) : F.indicator (fun _ ↦ (1 : ℝ)) ω ∈ Icc (0 : ℝ) 1 :=
      ⟨indicator_nonneg (fun _ _ ↦ zero_le_one) ω,
        indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) ω⟩
    obtain ⟨W, hW, hWe⟩ := h.fork V hV (U n) (hU n) V hV (hUp n) hVp (w.time n) (w.time_le n)
      (F.indicator fun _ ↦ 1) (stronglyMeasurable_const.indicator hFm) hθ
    refine ⟨W, hW, ?_, ?_⟩
    · filter_upwards [hVp, hUp n, hWe] with ω h1 h2 h3 t ht
      rw [h3 t ht]
      split_ifs
      · exact h1 t ht
      · exact mul_pos (h1 _ (w.time_le n)) (convex_Ioi (0 : ℝ)
          (div_pos (h2 t ht) (h2 _ (w.time_le n))) (div_pos (h1 t ht) (h1 _ (w.time_le n)))
            (hθ ω).1 (sub_nonneg.2 (hθ ω).2) (add_sub_cancel _ _))
    · filter_upwards [hVp, hVe, hWe] with ω h1 h2 h3 t ht
      have hout (hω : ω ∉ F) : W t ω = V t ω := by
        rw [h3 t ht, indicator_of_notMem hω, zero_mul, zero_add, sub_zero, one_mul,
          mul_div_cancel₀ _ (h1 _ (w.time_le n)).ne', ite_self]
      refine ⟨fun hn ↦ ?_, fun j hj hjB hji ↦ ?_⟩
      · rw [hout fun hω ↦ hn n n.lt_succ_self ((hFmem ω).1 hω).1]
        exact (h2 t ht).1 fun j hj ↦ hn j (hj.trans n.lt_succ_self)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
        · rw [hout fun hω ↦ ((hFmem ω).1 hω).2 j hj' hjB]
          exact (h2 t ht).2 j hj' hjB hji
        · rw [h3 t ht, indicator_of_mem ((hFmem ω).2 ⟨hjB, hji⟩), (h2 t ht).1 hji,
            (h2 _ (w.time_le j)).1 hji, one_mul, sub_self, zero_mul, add_zero]

/-- On a grid the largest wealth is as tight as the final wealth. -/
private lemma measure_exists_le_wealth_le (h : IsWealthProcessSet 𝓕 P T 𝒳) {R : ℝ}
    (hR : ∀ X ∈ 𝒳, P {ω | R ≤ X T ω} ≤ ε) (hY : Y ∈ 𝒳) (hYp : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < Y t ω)
    (w : GridWeight 𝓕 T) : P {ω | ∃ k ≤ w.last, R ≤ Y (w.time k) ω} ≤ ε := by
  have hB (k : ℕ) : MeasurableSet[𝓕 (w.time k)] {ω | R ≤ Y (w.time k) ω} :=
    measurableSet_le measurable_const (h.adapted Y hY _).measurable
  obtain ⟨V, hV, -, hVe⟩ := exists_switch_first h w hB hY hYp (U := fun _ _ _ ↦ 1)
    (fun _ ↦ h.one_mem) (fun _ ↦ .of_forall fun _ _ _ ↦ one_pos) (w.last + 1)
  refine (measure_mono_ae ?_).trans (hR V hV)
  filter_upwards [hVe] with ω hω hk
  obtain ⟨m, hm, hmB, hmi, -⟩ := exists_first (B := fun k ↦ {ω | R ≤ Y (w.time k) ω}) hk
  have e := (hω T le_rfl).2 m (Nat.lt_succ_of_le hm) hmB hmi
  refine le_of_le_of_eq (show R ≤ Y (w.time m) ω from hmB) (Eq.trans ?_ e.symm)
  split_ifs with ht
  · exact congrArg (Y · ω) (le_antisymm (w.time_le m) ht)
  · rw [div_one, mul_one]

/-- **Tightness on grids.** -/
private lemma exists_measure_le_gain_le (h : IsWealthProcessSet 𝓕 P T 𝒳)
    (hb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ X ∈ 𝒳, P {ω | R ≤ X T ω} ≤ ε) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X ∈ 𝒳, ∀ w : GridWeight 𝓕 T,
      P {ω | C ≤ |w.gain X w.last ω|} ≤ ε := by
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by finiteness)
  obtain ⟨R, hR⟩ := hb _ hε3
  set c := max R 1 with hcdef
  have hc1 : 1 ≤ c := le_max_right _ _
  have hc0 : 0 < c := one_pos.trans_le hc1
  have hc (X) (hX : X ∈ 𝒳) : P {ω | c ≤ X T ω} ≤ ε / 3 :=
    (measure_mono fun ω hω ↦ (le_max_left R 1).trans hω).trans (hR X hX)
  refine ⟨2 * (c + 2 * c ^ 2), by positivity, fun X hX w ↦ ?_⟩
  -- the mean of the wealth and `1` is at least `1 / 2`
  set Y : ℝ≥0 → Ω → ℝ := (1 / 2 : ℝ) • (fun _ _ ↦ 1) + (1 / 2 : ℝ) • X with hYdef
  have hY : Y ∈ 𝒳 := h.convex h.one_mem hX (by norm_num) (by norm_num) (by norm_num)
  have hYe (t : ℝ≥0) (ω : Ω) : Y t ω = 1 / 2 + 1 / 2 * X t ω := by simp [hYdef]
  have hY2 : ∀ᵐ ω ∂P, ∀ t ≤ T, 1 / 2 ≤ Y t ω := by
    filter_upwards [h.nonneg X hX] with ω hω t ht
    rw [hYe]
    linarith [hω t ht]
  have hYp : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < Y t ω :=
    hY2.mono fun ω hω t ht ↦ one_half_pos.trans_le (hω t ht)
  have hgain (v : GridWeight 𝓕 T) (ω : Ω) : v.gain X v.last ω = 2 * v.gain Y v.last ω := by
    simp only [GridWeight.gain, Finset.mul_sum, hYe]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  set E : Set Ω := {ω | ∃ k ≤ w.last, c ≤ Y (w.time k) ω} with hE
  -- the lower bound for the gains, for each choice of proportions on the grid
  have key (v : GridWeight 𝓕 T) (hvt : v.time = w.time) (hvl : v.last = w.last) :
      ∃ A : Set Ω, P A ≤ ε / 3 ∧
        ∀ᵐ ω ∂P, ω ∉ E → ω ∉ A → -(2 * c ^ 2) ≤ v.gain Y v.last ω := by
    have hm (i : ℕ) : StronglyMeasurable[𝓕 (v.time i)]
        (fun ω ↦ max 0 (min 1 (v.weight i ω * Y (v.time i) ω / c))) := by
      have h1 := (v.measurable i).measurable
      have h2 := (h.adapted Y hY (v.time i)).measurable
      exact (measurable_const.max (measurable_const.min
        ((h1.mul h2).div_const c))).stronglyMeasurable
    set u := (v.withWeight _ hm fun i ω ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩).compl with hu
    obtain ⟨X', hX', -, he⟩ := GridWeight.exists_mem_wealth_ae_eq h hY h.one_mem hYp
      (.of_forall fun _ _ _ ↦ one_pos) u u.last
    refine ⟨_, hc X' hX', ?_⟩
    filter_upwards [he, hY2, h.zero Y hY] with ω hω' hYω hY0 hωE hωA
    have hω := hω' u.last le_rfl
    rw [u.time_last] at hω
    have hle (i : ℕ) : Y (v.time i) ω ≤ c := by
      rw [hvt]
      by_contra hn
      refine hωE ?_
      rcases le_total i w.last with hi | hi
      · exact ⟨i, hi, (not_le.1 hn).le⟩
      · refine ⟨w.last, le_rfl, ?_⟩
        rw [w.time_last, ← w.time_eq hi]
        exact (not_le.1 hn).le
    have hψ (i : ℕ) : max 0 (min 1 (v.weight i ω * Y (v.time i) ω / c))
        = v.weight i ω * Y (v.time i) ω / c := by
      have h0 : 0 ≤ Y (v.time i) ω := one_half_pos.le.trans (hYω _ (v.time_le i))
      rw [min_eq_right ((div_le_one hc0).2
        ((mul_le_of_le_one_left h0 (v.mem i ω).2).trans (hle i))),
        max_eq_right (div_nonneg (mul_nonneg (v.mem i ω).1 h0) hc0.le)]
    refine neg_le_sum_mul_sub (y := fun i ↦ Y (v.time i) ω) hc0 (fun i ↦ v.mem i ω)
      (fun i ↦ hYω _ (v.time_le i)) hle (by rw [v.time_zero, hY0]) ?_
    have hle' := (not_le.1 hωA).le
    rw [hω] at hle'
    refine le_trans (le_of_eq ?_) hle'
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change _ = (1 - max 0 (min 1 (v.weight i ω * Y (v.time i) ω / c))) * _
      + (1 - (1 - max 0 (min 1 (v.weight i ω * Y (v.time i) ω / c)))) * _
    rw [hψ]
    rfl
  obtain ⟨A, hA, hA'⟩ := key w rfl rfl
  obtain ⟨A', hA₁, hA₂⟩ := key w.compl rfl rfl
  have hEP : P E ≤ ε / 3 := measure_exists_le_wealth_le h hc hY hYp w
  calc P {ω | 2 * (c + 2 * c ^ 2) ≤ |w.gain X w.last ω|} ≤ P (E ∪ A ∪ A') := by
        refine measure_mono_ae ?_
        filter_upwards [hA', hA₂, h.zero Y hY] with ω h1 h2 h0 hω
        by_contra hn
        have hn' : ω ∉ E ∪ A ∪ A' := hn
        simp only [mem_union, not_or] at hn'
        obtain ⟨⟨hωE, hωA⟩, hωA'⟩ := hn'
        have l1 := h1 hωE hωA
        have l2 := h2 hωE hωA'
        have hs : w.gain Y w.last ω + w.compl.gain Y w.last ω = Y T ω - 1 := by
          simp only [GridWeight.gain, ← Finset.sum_add_distrib]
          rw [Finset.sum_congr rfl fun i _ ↦ (by
            change _ + (1 - w.weight i ω) * (Y (w.time (i + 1)) ω - Y (w.time i) ω) =
              Y (w.time (i + 1)) ω - Y (w.time i) ω
            ring), Finset.sum_range_sub (fun i ↦ Y (w.time i) ω), w.time_last, w.time_zero, h0]
        have hYT : Y T ω < c := by
          by_contra hYT
          exact hωE ⟨w.last, le_rfl, by rw [w.time_last]; exact not_lt.1 hYT⟩
        change 2 * (c + 2 * c ^ 2) ≤ |w.gain X w.last ω| at hω
        rw [hgain, abs_mul, abs_two] at hω
        have hω' : c + 2 * c ^ 2 ≤ |w.gain Y w.last ω| := by linarith
        change -(2 * c ^ 2) ≤ w.compl.gain Y w.last ω at l2
        refine absurd hω' (not_le.2 (abs_lt.2 ⟨by linarith, by linarith⟩))
    _ ≤ ε / 3 + ε / 3 + ε / 3 := (measure_union_le _ _).trans
        (add_le_add ((measure_union_le _ _).trans (add_le_add hEP hA)) hA₁)
    _ = ε := ENNReal.add_thirds ε

end Tightness

/-! ### Convergence on grids -/

section Convergence

variable {Y Z : ℝ≥0 → Ω → ℝ}

/-- Tightness on grids for exposures between `-1` and `1`. -/
private lemma exists_measure_le_sum_le (h : IsWealthProcessSet 𝓕 P T 𝒳)
    (hb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ X ∈ 𝒳, P {ω | R ≤ X T ω} ≤ ε) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X ∈ 𝒳, ∀ (w : GridWeight 𝓕 T) (φ : ℕ → Ω → ℝ),
      (∀ i, Measurable[𝓕 (w.time i)] (φ i)) → (∀ i ω, |φ i ω| ≤ 1) →
        P {ω | C ≤ |∑ i ∈ Finset.range w.last,
          φ i ω * (X (w.time (i + 1)) ω - X (w.time i) ω)|} ≤ ε := by
  obtain ⟨C, hC, hw⟩ := exists_measure_le_gain_le h hb (ENNReal.half_pos hε.ne')
  refine ⟨2 * C, by positivity, fun X hX w φ hφ hφ1 ↦ ?_⟩
  set u := w.withWeight (fun i ω ↦ max (φ i ω) 0)
    (fun i ↦ ((hφ i).max measurable_const).stronglyMeasurable)
    fun i ω ↦ ⟨le_max_right _ _, max_le (abs_le.1 (hφ1 i ω)).2 zero_le_one⟩
  set v := w.withWeight (fun i ω ↦ max (-φ i ω) 0)
    (fun i ↦ ((hφ i).neg.max measurable_const).stronglyMeasurable)
    fun i ω ↦ ⟨le_max_right _ _, max_le (neg_le.1 (abs_le.1 (hφ1 i ω)).1) zero_le_one⟩
  have hsum (ω : Ω) : ∑ i ∈ Finset.range w.last, φ i ω * (X (w.time (i + 1)) ω - X (w.time i) ω)
      = u.gain X u.last ω - v.gain X v.last ω := by
    simp only [GridWeight.gain]
    change _ = ∑ i ∈ Finset.range w.last, max (φ i ω) 0 * _
      - ∑ i ∈ Finset.range w.last, max (-φ i ω) 0 * _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change _ = max (φ i ω) 0 * (X (w.time (i + 1)) ω - X (w.time i) ω)
      - max (-φ i ω) 0 * (X (w.time (i + 1)) ω - X (w.time i) ω)
    rw [← sub_mul]
    congr 1
    rcases le_total 0 (φ i ω) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (neg_nonpos.2 h0), sub_zero]
    · rw [max_eq_right h0, max_eq_left (neg_nonneg.2 h0), zero_sub, neg_neg]
  calc P {ω | 2 * C ≤ |∑ i ∈ Finset.range w.last,
        φ i ω * (X (w.time (i + 1)) ω - X (w.time i) ω)|}
      ≤ P ({ω | C ≤ |u.gain X u.last ω|} ∪ {ω | C ≤ |v.gain X v.last ω|}) := by
        refine measure_mono fun ω hω ↦ ?_
        by_contra hn
        simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hn
        have h1 : 2 * C ≤ |u.gain X u.last ω - v.gain X v.last ω| := (hsum ω) ▸ hω
        linarith [abs_sub (u.gain X u.last ω) (v.gain X v.last ω)]
    _ ≤ ε / 2 + ε / 2 := (measure_union_le _ _).trans (add_le_add (hw X hX u) (hw X hX v))
    _ = ε := ENNReal.add_halves ε

/-- After the first of the events `B` the gains are at most `C` times the wealth at that time: one
can wait in cash and invest the unit `1` then. -/
private lemma measure_le_sum_after_le (h : IsWealthProcessSet 𝓕 P T 𝒳) {C : ℝ}
    (hC : ∀ X ∈ 𝒳, ∀ (w : GridWeight 𝓕 T) (φ : ℕ → Ω → ℝ),
      (∀ i, Measurable[𝓕 (w.time i)] (φ i)) → (∀ i ω, |φ i ω| ≤ 1) →
        P {ω | C ≤ |∑ i ∈ Finset.range w.last,
          φ i ω * (X (w.time (i + 1)) ω - X (w.time i) ω)|} ≤ ε)
    (hY : Y ∈ 𝒳) (hYp : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < Y t ω) (w : GridWeight 𝓕 T) {B : ℕ → Set Ω}
    (hB : ∀ i, MeasurableSet[𝓕 (w.time i)] (B i)) :
    P {ω | ∃ n < w.last, (∀ i < n, ω ∉ B i) ∧ ω ∈ B n ∧ C * Y (w.time n) ω ≤
      |∑ i ∈ Finset.range w.last, (occ B i).indicator (w.weight i) ω *
        (Y (w.time (i + 1)) ω - Y (w.time i) ω)|} ≤ ε := by
  obtain ⟨V, hV, -, hVe⟩ := exists_switch_first h w hB h.one_mem
    (.of_forall fun _ _ _ ↦ one_pos) (U := fun _ ↦ Y) (fun _ ↦ hY) (fun _ ↦ hYp) w.last
  refine (measure_mono_ae ?_).trans (hC V hV w (fun i ↦ (occ B i).indicator (w.weight i))
    (fun i ↦ (w.measurable i).measurable.indicator (w.measurableSet_occ hB i)) fun i ω ↦ ?_)
  · filter_upwards [hVe, hYp] with ω h1 h2 ⟨n, hn, hni, hnB, hle⟩
    have hy := h2 _ (w.time_le n)
    have hV' (i : ℕ) (hi : n ≤ i) : V (w.time i) ω = Y (w.time i) ω / Y (w.time n) ω := by
      rw [(h1 _ (w.time_le i)).2 n hn hnB hni]
      split_ifs with ht
      · rw [le_antisymm ht (w.mono hi), div_self hy.ne']
      · exact one_mul _
    have e : ∑ i ∈ Finset.range w.last, (occ B i).indicator (w.weight i) ω *
        (Y (w.time (i + 1)) ω - Y (w.time i) ω) = Y (w.time n) ω *
          ∑ i ∈ Finset.range w.last, (occ B i).indicator (w.weight i) ω *
            (V (w.time (i + 1)) ω - V (w.time i) ω) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : ω ∈ occ B i
      · have hni' : n ≤ i := by
          obtain ⟨k, hk, hkB⟩ := hi
          exact (not_lt.1 fun hkn ↦ hni k hkn hkB).trans hk
        rw [hV' i hni', hV' (i + 1) (hni'.trans i.le_succ)]
        field_simp
      · rw [indicator_of_notMem hi, zero_mul, zero_mul, mul_zero]
    rw [e, abs_mul, abs_of_pos hy, mul_comm C] at hle
    exact le_of_mul_le_mul_left hle hy
  · by_cases hi : ω ∈ occ B i
    · rw [indicator_of_mem hi, abs_of_nonneg (w.mem i ω).1]
      exact (w.mem i ω).2
    · rw [indicator_of_notMem hi, abs_zero]
      exact zero_le_one

variable [IsFiniteMeasure P] [l.IsCountablyGenerated]

/-- Wealth processes whose final values are at least those of two families with the limit `ξ` have
the limit `ξ` themselves. -/
private lemma tendstoInMeasure_of_min_le {α : Type*} {L : Filter α} [L.IsCountablyGenerated]
    (h : IsWealthProcessSet 𝓕 P T 𝒳) (hξ : IsAsymptoticallyMaximal P ((· T) '' 𝒳) ξ)
    {A B V : α → ℝ≥0 → Ω → ℝ} (hA : ∀ i, A i ∈ 𝒳) (hB : ∀ i, B i ∈ 𝒳) (hV : ∀ i, V i ∈ 𝒳)
    (hAl : TendstoInMeasure P (fun i ↦ A i T) L ξ) (hBl : TendstoInMeasure P (fun i ↦ B i T) L ξ)
    (hle : ∀ i, ∀ᵐ ω ∂P, min (A i T ω) (B i T ω) ≤ V i T ω) :
    TendstoInMeasure P (fun i ↦ V i T) L ξ := by
  have hm (Y) (hY : Y ∈ 𝒳) : AEStronglyMeasurable (Y T) P :=
    ((h.adapted Y hY T).mono (𝓕.le T)).aestronglyMeasurable
  have hq : TendstoInMeasure P (fun i ω ↦ min (A i T ω) (B i T ω)) L ξ :=
    tendstoInMeasure_of_forall_seq hAl hBl (fun i ↦ (hm _ (hA i)).inf (hm _ (hB i)))
      fun u _ ↦ .of_forall fun ω h1 h2 ↦ by simpa using h1.min h2
  exact fun δ hδ ↦ tendsto_of_seq_tendsto fun u hu ↦ hξ (fun n ↦ V (u n) T) _
    (fun n ↦ ⟨_, hV _, rfl⟩) (fun n ↦ hle (u n)) (hq.comp hu) δ hδ

/-- **Switching between two wealth processes of the family does not change the limit of the final
wealth**, uniformly in the grid and the proportions. -/
private lemma tendstoInMeasure_wealth (h : IsWealthProcessSet 𝓕 P T 𝒳)
    (hξ : IsAsymptoticallyMaximal P ((· T) '' 𝒳) ξ) (hX : ∀ i, X i ∈ 𝒳)
    (hXp : ∀ i, ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < X i t ω) (hlim : TendstoInMeasure P (fun i ↦ X i T) l ξ)
    {W : (κ × κ) × GridWeight 𝓕 T → ℝ≥0 → Ω → ℝ} (hW : ∀ i, W i ∈ 𝒳)
    (hWe : ∀ i, W i T =ᵐ[P] i.2.wealth (X i.1.1) (X i.1.2) i.2.last) :
    TendstoInMeasure P (fun i ↦ W i T) ((l ×ˢ l) ×ˢ ⊤) ξ := by
  set L : Filter ((κ × κ) × GridWeight 𝓕 T) := (l ×ˢ l) ×ˢ ⊤
  have hA : TendstoInMeasure P (fun i : (κ × κ) × GridWeight 𝓕 T ↦ X i.1.1 T) L ξ :=
    hlim.comp (tendsto_fst.comp tendsto_fst)
  have hB : TendstoInMeasure P (fun i : (κ × κ) × GridWeight 𝓕 T ↦ X i.1.2 T) L ξ :=
    hlim.comp (tendsto_snd.comp tendsto_fst)
  choose W' hW' _ hWe' using fun i : (κ × κ) × GridWeight 𝓕 T ↦
    GridWeight.exists_mem_wealth_ae_eq h (hX i.1.1) (hX i.1.2) (hXp i.1.1) (hXp i.1.2) i.2.compl
      i.2.last
  set V : (κ × κ) × GridWeight 𝓕 T → ℝ≥0 → Ω → ℝ :=
    fun i ↦ (1 / 2 : ℝ) • W i + (1 / 2 : ℝ) • W' i with hV
  have hVe (i ω) : V i T ω = (W i T ω + W' i T ω) / 2 := by
    simp only [hV, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hVmem (i) : V i ∈ 𝒳 :=
    h.convex (hW i) (hW' i) (by norm_num) (by norm_num) (by norm_num)
  -- the product of the two switched wealths
  have hprod (i) : ∀ᵐ ω ∂P, 0 < min (X i.1.1 T ω) (X i.1.2 T ω) ∧
      min (X i.1.1 T ω) (X i.1.2 T ω) ^ 2 ≤ W i T ω * W' i T ω ∧
      0 < W i T ω ∧ 0 < W' i T ω := by
    filter_upwards [hWe i, hWe' i, hXp i.1.1, hXp i.1.2, h.zero _ (hX i.1.1),
      h.zero _ (hX i.1.2)] with ω h1 h2' h3 h4 h5 h6
    have h2 := h2' i.2.last le_rfl
    rw [show i.2.compl.time i.2.last = T from i.2.time_last] at h2
    have hy (k : ℕ) : 0 < X i.1.1 (i.2.time k) ω := h3 _ (i.2.time_le k)
    have hz (k : ℕ) : 0 < X i.1.2 (i.2.time k) ω := h4 _ (i.2.time_le k)
    have hm := mul_le_switched_mul_switched (θ := (i.2.weight · ω))
      (y := fun k ↦ X i.1.1 (i.2.time k) ω) (z := fun k ↦ X i.1.2 (i.2.time k) ω)
      (fun k ↦ i.2.mem k ω) hy hz (by rw [i.2.time_zero, h5]) (by rw [i.2.time_zero, h6]) i.2.last
    have hq0 : 0 < min (X i.1.1 T ω) (X i.1.2 T ω) := lt_min (h3 T le_rfl) (h4 T le_rfl)
    rw [h1, h2]
    refine ⟨hq0, le_trans ?_ hm, switched_pos (fun k ↦ i.2.mem k ω) hy hz _,
      switched_pos (fun k ↦ i.2.compl.mem k ω) hy hz _⟩
    simp only [i.2.time_last]
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hq0.le (h3 T le_rfl).le
  have hVl : TendstoInMeasure P (fun i ↦ V i T) L ξ :=
    tendstoInMeasure_of_min_le h hξ (fun i ↦ hX i.1.1) (fun i ↦ hX i.1.2) hVmem hA hB fun i ↦ by
      filter_upwards [hprod i] with ω ⟨h1, h2, h3, h4⟩
      rw [hVe]
      exact le_of_sq_le_sq (by nlinarith [sq_nonneg (W i T ω - W' i T ω)]) (by positivity)
  have hAB : TendstoInMeasure P (fun i ω ↦ min (X i.1.1 T ω) (X i.1.2 T ω)) L ξ :=
    tendstoInMeasure_of_forall_seq hA hB (fun i ↦
      ((h.adapted _ (hX i.1.1) T).mono (𝓕.le T)).aestronglyMeasurable.inf
        ((h.adapted _ (hX i.1.2) T).mono (𝓕.le T)).aestronglyMeasurable)
      fun u _ ↦ .of_forall fun ω h1 h2 ↦ by simpa using h1.min h2
  refine tendstoInMeasure_of_forall_seq hVl hAB (fun i ↦
    ((h.adapted _ (hW i) T).mono (𝓕.le T)).aestronglyMeasurable) fun u _ ↦ ?_
  filter_upwards [ae_all_iff.2 fun n ↦ hprod (u n)] with ω hω h1 h2
  have h3 := (h1.pow 2).sub (h2.pow 2)
  rw [sub_self] at h3
  have h4 : Tendsto (fun n ↦ (W (u n) T ω - V (u n) T ω) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ ?_) h3
    have := (hω n).2.1
    rw [hVe]
    nlinarith
  have h5 : Tendsto (fun n ↦ W (u n) T ω - V (u n) T ω) atTop (𝓝 0) := by
    have := h4.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at this
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 this
  simpa using h5.add h1

/-- **Two families of wealth processes with the same maximal limit of the final values are close on
grids**, uniformly in the grid: where `A` is above `B` by `δ`, one can move into `B` and keep `δ` in
cash. This corresponds to Lemma 4.5 of Delbaen and Schachermayer, as Cuchiero and Teichmann quote
it. -/
private lemma tendsto_measure_exists_le_sub {α : Type*} {L : Filter α} [L.IsCountablyGenerated]
    (h : IsWealthProcessSet 𝓕 P T 𝒳) (hξ : IsAsymptoticallyMaximal P ((· T) '' 𝒳) ξ)
    {A B : α → ℝ≥0 → Ω → ℝ} (hA : ∀ i, A i ∈ 𝒳) (hB : ∀ i, B i ∈ 𝒳)
    (hAp : ∀ i, ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < A i t ω) (hBp : ∀ i, ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < B i t ω)
    (hAl : TendstoInMeasure P (fun i ↦ A i T) L ξ) (hBl : TendstoInMeasure P (fun i ↦ B i T) L ξ)
    (w : α → GridWeight 𝓕 T) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i ↦ P {ω | ∃ k ≤ (w i).last,
      δ ≤ A i ((w i).time k) ω - B i ((w i).time k) ω}) L (𝓝 0) := by
  have hone : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < (fun _ _ ↦ 1 : ℝ≥0 → Ω → ℝ) t ω :=
    .of_forall fun _ _ _ ↦ one_pos
  have key (i : α) : ∃ V ∈ 𝒳, ∀ᵐ ω ∂P, min (A i T ω) (B i T ω) ≤ V T ω ∧
      ((∃ k ≤ (w i).last, δ ≤ A i ((w i).time k) ω - B i ((w i).time k) ω) →
        δ ≤ V T ω - B i T ω) := by
    have hAm (k : ℕ) := (h.adapted _ (hA i) ((w i).time k)).measurable
    have hBm (k : ℕ) := (h.adapted _ (hB i) ((w i).time k)).measurable
    -- from the grid point `k` on, `B / A` in `B` and the rest in cash
    have hθ (k : ℕ) (ω : Ω) : max 0 (min 1 (B i ((w i).time k) ω / A i ((w i).time k) ω))
        ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    choose U hU hUe using fun k : ℕ ↦ h.fork _ h.one_mem _ (hB i) _ h.one_mem (hBp i) hone
      ((w i).time k) ((w i).time_le k)
      (fun ω ↦ max 0 (min 1 (B i ((w i).time k) ω / A i ((w i).time k) ω)))
      (measurable_const.max (measurable_const.min ((hBm k).div (hAm k)))).stronglyMeasurable (hθ k)
    have hUp (k : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < U k t ω := by
      filter_upwards [hUe k, hBp i] with ω h1 h2 t ht
      rw [h1 t ht]
      split_ifs
      · exact one_pos
      · exact mul_pos one_pos (convex_Ioi (0 : ℝ)
          (div_pos (h2 t ht) (h2 _ ((w i).time_le k))) (div_pos one_pos one_pos)
            (hθ k ω).1 (sub_nonneg.2 (hθ k ω).2) (add_sub_cancel _ _))
    obtain ⟨V, hV, -, hVe⟩ := exists_switch_first h (w i) (fun k ↦ measurableSet_le
      (measurable_const (a := δ)) ((hAm k).sub (hBm k))) (hA i) (hAp i) hU hUp ((w i).last + 1)
    refine ⟨V, hV, ?_⟩
    filter_upwards [hVe, ae_all_iff.2 hUe, hAp i, hBp i] with ω h1 h2 h3 h4
    by_cases hocc : ∃ k ≤ (w i).last, δ ≤ A i ((w i).time k) ω - B i ((w i).time k) ω
    · obtain ⟨m, hm, hmB, hmi, -⟩ := exists_first
        (B := fun k ↦ {ω | δ ≤ A i ((w i).time k) ω - B i ((w i).time k) ω}) hocc
      have hmB' : δ ≤ A i ((w i).time m) ω - B i ((w i).time m) ω := hmB
      have e := (h1 T le_rfl).2 m (Nat.lt_succ_of_le hm) hmB hmi
      suffices hs : B i T ω + δ ≤ V T ω from
        ⟨(min_le_right _ _).trans (by linarith), fun _ ↦ by linarith⟩
      have hA0 := h3 _ ((w i).time_le m)
      have hB0 := h4 _ ((w i).time_le m)
      rw [e]
      split_ifs with ht
      · have e1 : A i T ω = A i ((w i).time m) ω :=
          congrArg (A i · ω) (le_antisymm ht ((w i).time_le m))
        have e2 : B i T ω = B i ((w i).time m) ω :=
          congrArg (B i · ω) (le_antisymm ht ((w i).time_le m))
        rw [e1, e2]
        linarith
      · have hc : max 0 (min 1 (B i ((w i).time m) ω / A i ((w i).time m) ω)) =
            B i ((w i).time m) ω / A i ((w i).time m) ω := by
          rw [min_eq_right ((div_le_one hA0).2 (by linarith)),
            max_eq_right (div_pos hB0 hA0).le]
        rw [h2 m T le_rfl, h2 m _ ((w i).time_le m), ite_eq_right ht, ite_eq_left le_rfl, hc]
        have e3 : A i ((w i).time m) ω * (1 * (B i ((w i).time m) ω / A i ((w i).time m) ω *
            (B i T ω / B i ((w i).time m) ω) + (1 - B i ((w i).time m) ω / A i ((w i).time m) ω) *
              (1 / 1)) / 1) = B i T ω + (A i ((w i).time m) ω - B i ((w i).time m) ω) := by
          field_simp
        rw [e3]
        linarith
    · refine ⟨?_, fun h ↦ absurd h hocc⟩
      rw [(h1 T le_rfl).1 fun j hj hjB ↦ hocc ⟨j, Nat.lt_succ_iff.1 hj, hjB⟩]
      exact min_le_left _ _
  choose V hV hVe using key
  have hVl := tendstoInMeasure_of_min_le h hξ hA hB hV hAl hBl
    fun i ↦ (hVe i).mono fun ω hω ↦ hω.1
  have hd : TendstoInMeasure P (fun i ω ↦ V i T ω - B i T ω) L fun _ ↦ 0 :=
    tendstoInMeasure_of_forall_seq hVl hBl (fun i ↦
      ((h.adapted _ (hV i) T).mono (𝓕.le T)).aestronglyMeasurable.sub
        ((h.adapted _ (hB i) T).mono (𝓕.le T)).aestronglyMeasurable)
      fun u _ ↦ .of_forall fun ω h1 h2 ↦ by simpa using h1.sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendstoInMeasure_iff_dist.1 hd δ hδ) (fun _ ↦ zero_le) fun i ↦ measure_mono_ae ?_
  filter_upwards [hVe i] with ω hω hk
  refine (hω.2 hk).trans ?_
  rw [Real.dist_eq, sub_zero]
  exact le_abs_self _

/-- A real number cut off at `-1` and `1`. -/
private def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

private lemma abs_clip_le (x : ℝ) : |clip x| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clip_eq {θ x y δ e : ℝ} (hδ : 0 < δ) (h0 : θ ∈ Icc (0 : ℝ) 1) (he : 0 < e)
    (hy : e < y) (hx : |x - y| < δ * e) : δ * clip (θ * (x / y - 1) / δ) = θ * (x / y - 1) := by
  have hy0 : 0 < y := he.trans hy
  have h1 : |x / y - 1| ≤ δ := by
    rw [div_sub_one hy0.ne', abs_div, abs_of_pos hy0, div_le_iff₀ hy0]
    exact hx.le.trans (mul_le_mul_of_nonneg_left hy.le hδ.le)
  have h2 : |θ * (x / y - 1) / δ| ≤ 1 := by
    rw [abs_div, abs_of_pos hδ, div_le_one hδ, abs_mul, abs_of_nonneg h0.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h0.2).trans h1
  rw [clip, min_eq_right (abs_le.1 h2).2, max_eq_right (abs_le.1 h2).1, mul_div_cancel₀ _ hδ.ne']

/-- Among the events `B 0, B 1, …`: the number `n < N` of the first one, or `n = N` if none of them
occurs before `N`. -/
private lemma exists_le_first (B : ℕ → Set Ω) (N : ℕ) (ω : Ω) : ∃ n ≤ N, (∀ i < n, ω ∉ B i) ∧
    (∀ i < N, ω ∈ occ B i ↔ n ≤ i) ∧ (n < N → ω ∈ B n) := by
  by_cases h : ω ∈ occ B N
  · obtain ⟨m, hm, hmB, hmi, hocc⟩ := exists_first h
    exact ⟨m, hm, hmi, fun i _ ↦ hocc i, fun _ ↦ hmB⟩
  · have h' (i) (hi : i ≤ N) : ω ∉ B i := fun hB ↦ h ⟨i, hi, hB⟩
    refine ⟨N, le_rfl, fun i hi ↦ h' i hi.le, fun i hi ↦ ⟨fun ⟨k, hk, hkB⟩ ↦ ?_, fun hn ↦ ?_⟩,
      fun hn ↦ absurd hn (lt_irrefl N)⟩
    · exact absurd hkB (h' k (hk.trans hi.le))
    · exact absurd hi hn.not_gt

private lemma sum_compl_occ {B : ℕ → Set Ω} {n N : ℕ} {ω : Ω} (hn : n ≤ N)
    (hocc : ∀ i < N, ω ∈ occ B i ↔ n ≤ i) (f : ℕ → Ω → ℝ) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.range N, (occ B i)ᶜ.indicator (f i) ω * g i =
      ∑ i ∈ Finset.range n, f i ω * g i := by
  symm
  refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans
    (Finset.sum_subset (Finset.range_mono hn) fun i hi hi' ↦ ?_)
  · have hi := Finset.mem_range.1 hi
    rw [indicator_of_mem (mt (hocc i (hi.trans_le hn)).1 hi.not_ge)]
  · rw [indicator_of_notMem (not_not.2 ((hocc i (Finset.mem_range.1 hi)).2
      (not_lt.1 (mt Finset.mem_range.2 hi')))), zero_mul]

/-- **The gains of the differences vanish on grids**, uniformly in the grid and the proportions. -/
private lemma tendsto_measure_le_gain_sub (h : IsWealthProcessSet 𝓕 P T 𝒳)
    (hb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ X ∈ 𝒳, P {ω | R ≤ X T ω} ≤ ε)
    (hξ : IsAsymptoticallyMaximal P ((· T) '' 𝒳) ξ)
    (hX : ∀ i, X i ∈ 𝒳) (hXp : ∀ i, ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < X i t ω)
    (hlim : TendstoInMeasure P (fun i ↦ X i T) l ξ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i : (κ × κ) × GridWeight 𝓕 T ↦
      P {ω | r ≤ |i.2.gain (X i.1.1 - X i.1.2) i.2.last ω|}) ((l ×ˢ l) ×ˢ ⊤) (𝓝 0) := by
  set L : Filter ((κ × κ) × GridWeight 𝓕 T) := (l ×ˢ l) ×ˢ ⊤
  refine ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  have hη8 : 0 < η / 8 := ENNReal.div_pos hη.ne' (by finiteness)
  obtain ⟨C, hC, hw⟩ := exists_measure_le_sum_le h hb hη8
  set δ : ℝ := min (1 / 2) (r / (8 * C)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
  have hδC : δ * C ≤ r / 8 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le).trans_eq ?_
    field_simp
  set e : ℝ := min (r / 2) (r / (16 * C)) with hedef
  have he : 0 < e := by positivity
  have he2 : e ≤ r / 2 := min_le_left _ _
  have heC : C * e ≤ r / 16 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq ?_
    field_simp
  have hδe : δ * e ≤ r / 4 := by nlinarith
  have hδe' : δ * e ≤ e / 2 := by nlinarith
  -- the switched wealth is close to both processes
  choose W hW hWp hWe using fun i : (κ × κ) × GridWeight 𝓕 T ↦
    GridWeight.exists_mem_wealth_ae_eq h (hX i.1.1) (hX i.1.2) (hXp i.1.1) (hXp i.1.2) i.2 i.2.last
  have hWl : TendstoInMeasure P (fun i ↦ W i T) L ξ :=
    tendstoInMeasure_wealth h hξ hX hXp hlim hW fun i ↦ (hWe i).mono fun ω hω ↦ by
      simpa only [i.2.time_last] using hω i.2.last le_rfl
  have hYl : TendstoInMeasure P (fun i : (κ × κ) × GridWeight 𝓕 T ↦ X i.1.1 T) L ξ :=
    hlim.comp (tendsto_fst.comp tendsto_fst)
  have hZl : TendstoInMeasure P (fun i : (κ × κ) × GridWeight 𝓕 T ↦ X i.1.2 T) L ξ :=
    hlim.comp (tendsto_snd.comp tendsto_fst)
  have hc {A B : (κ × κ) × GridWeight 𝓕 T → ℝ≥0 → Ω → ℝ} (hA : ∀ i, A i ∈ 𝒳) (hB : ∀ i, B i ∈ 𝒳)
      (hAp : ∀ i, ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < A i t ω) (hBp : ∀ i, ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < B i t ω)
      (hAl : TendstoInMeasure P (fun i ↦ A i T) L ξ)
      (hBl : TendstoInMeasure P (fun i ↦ B i T) L ξ) :=
    ENNReal.tendsto_nhds_zero.1 (tendsto_measure_exists_le_sub h hξ hA hB hAp hBp hAl hBl
      (fun i ↦ i.2) (mul_pos hδ he)) _ hη8
  filter_upwards [hc hW (fun i ↦ hX i.1.1) hWp (fun i ↦ hXp i.1.1) hWl hYl,
    hc (fun i ↦ hX i.1.1) hW (fun i ↦ hXp i.1.1) hWp hYl hWl,
    hc hW (fun i ↦ hX i.1.2) hWp (fun i ↦ hXp i.1.2) hWl hZl,
    hc (fun i ↦ hX i.1.2) hW (fun i ↦ hXp i.1.2) hWp hZl hWl] with i h1 h2 h3 h4
  set w := i.2
  set Y := X i.1.1
  set Z := X i.1.2
  have hYm (k : ℕ) := (h.adapted Y (hX i.1.1) (w.time k)).measurable
  have hZm (k : ℕ) := (h.adapted Z (hX i.1.2) (w.time k)).measurable
  have hWm (k : ℕ) := (w.stronglyMeasurable_wealth (h.adapted Y (hX i.1.1))
    (h.adapted Z (hX i.1.2)) k).measurable
  have hθm (k : ℕ) := (w.measurable k).measurable
  have hclip {m : MeasurableSpace Ω} {f : Ω → ℝ} (hf : Measurable[m] f) :
      Measurable[m] fun ω ↦ clip (f ω) := measurable_const.max (measurable_const.min hf)
  have hind (A : Set Ω) (f : Ω → ℝ) (ω : Ω) : |A.indicator (fun ω ↦ clip (f ω)) ω| ≤ 1 := by
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      exact abs_clip_le _
    · rw [indicator_of_notMem hω, abs_zero]
      exact zero_le_one
  -- the events that one of the two processes is small
  set B : ℕ → Set Ω := fun k ↦ {ω | Y (w.time k) ω ≤ e} ∪ {ω | Z (w.time k) ω ≤ e} with hBdef
  have hB (k : ℕ) : MeasurableSet[𝓕 (w.time k)] (B k) :=
    (measurableSet_le (hYm k) measurable_const).union (measurableSet_le (hZm k) measurable_const)
  have hBc (k : ℕ) := (w.measurableSet_occ hB k).compl
  have h5 := hw Z (hX i.1.2) w (fun k ↦ (occ B k)ᶜ.indicator fun ω ↦
      clip ((1 - w.weight k ω) * (w.wealth Y Z k ω / Z (w.time k) ω - 1) / δ))
    (fun k ↦ (hclip (((measurable_const.sub (hθm k)).mul
      (((hWm k).div (hZm k)).sub_const 1)).div_const δ)).indicator (hBc k)) fun k ↦ hind _ _
  have h6 := hw Y (hX i.1.1) w (fun k ↦ (occ B k)ᶜ.indicator fun ω ↦
      clip (w.weight k ω * (w.wealth Y Z k ω / Y (w.time k) ω - 1) / δ))
    (fun k ↦ (hclip (((hθm k).mul
      (((hWm k).div (hYm k)).sub_const 1)).div_const δ)).indicator (hBc k)) fun k ↦ hind _ _
  have h7 := measure_le_sum_after_le h hw (hX i.1.1) (hXp i.1.1) w hB
  have h8 := measure_le_sum_after_le h hw (hX i.1.2) (hXp i.1.2) w hB
  have hu {A A' : Set Ω} {a a' : ℝ≥0∞} (hA : P A ≤ a) (hA' : P A' ≤ a') : P (A ∪ A') ≤ a + a' :=
    (measure_union_le _ _).trans (add_le_add hA hA')
  refine (measure_mono_ae ?_).trans ((hu (hu (hu (hu (hu (hu (hu h1 h2) h3) h4) h5) h6) h7)
    h8).trans_eq ?_)
  · filter_upwards [hXp i.1.1, hXp i.1.2, h.zero Z (hX i.1.2), hWe i] with ω hY hZ hZ0 hWω hω
    by_contra hn
    have hn' := (mem_union _ _ _).not.1 hn
    simp only [mem_union, not_or, mem_ofPred_eq, not_le, not_exists, not_and] at hn'
    obtain ⟨⟨⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, n8⟩ := hn'
    have hWY (k : ℕ) (hk : k ≤ w.last) : |w.wealth Y Z k ω - Y (w.time k) ω| < δ * e := by
      rw [← hWω k hk, abs_lt]
      exact ⟨by linarith [n2 k hk], n1 k hk⟩
    have hWZ (k : ℕ) (hk : k ≤ w.last) : |w.wealth Y Z k ω - Z (w.time k) ω| < δ * e := by
      rw [← hWω k hk, abs_lt]
      exact ⟨by linarith [n4 k hk], n3 k hk⟩
    obtain ⟨n, hnl, hnB, hocc, hBn⟩ := exists_le_first B w.last ω
    have hlarge (k : ℕ) (hk : k < n) : e < Y (w.time k) ω ∧ e < Z (w.time k) ω := by
      have := hnB k hk
      simpa only [hBdef, mem_union, mem_ofPred_eq, not_or, not_le] using this
    -- the gains before the time `n`
    have key := sum_mul_sub_eq_switched (θ := (w.weight · ω)) (y := fun k ↦ Y (w.time k) ω)
      (z := fun k ↦ Z (w.time k) ω) (fun k ↦ hY _ (w.time_le k)) (fun k ↦ hZ _ (w.time_le k))
      (by rw [w.time_zero, hZ0]) n
    rw [sum_compl_occ hnl hocc] at n5 n6
    have e1 : ∑ k ∈ Finset.range n, (1 - w.weight k ω) *
        (w.wealth Y Z k ω / Z (w.time k) ω - 1) * (Z (w.time (k + 1)) ω - Z (w.time k) ω) =
        δ * ∑ k ∈ Finset.range n, clip ((1 - w.weight k ω) *
          (w.wealth Y Z k ω / Z (w.time k) ω - 1) / δ) *
            (Z (w.time (k + 1)) ω - Z (w.time k) ω) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk := Finset.mem_range.1 hk
      rw [← mul_assoc, clip_eq (θ := 1 - w.weight k ω) hδ (w.compl.mem k ω) he (hlarge k hk).2
        (hWZ k (hk.le.trans hnl))]
    have e2 : ∑ k ∈ Finset.range n, w.weight k ω *
        (w.wealth Y Z k ω / Y (w.time k) ω - 1) * (Y (w.time (k + 1)) ω - Y (w.time k) ω) =
        δ * ∑ k ∈ Finset.range n, clip (w.weight k ω *
          (w.wealth Y Z k ω / Y (w.time k) ω - 1) / δ) *
            (Y (w.time (k + 1)) ω - Y (w.time k) ω) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk := Finset.mem_range.1 hk
      rw [← mul_assoc, clip_eq hδ (w.mem k ω) he (hlarge k hk).1 (hWY k (hk.le.trans hnl))]
    change _ = w.wealth Y Z n ω - Z (w.time n) ω - ∑ k ∈ Finset.range n, (1 - w.weight k ω) *
        (w.wealth Y Z k ω / Z (w.time k) ω - 1) * (Z (w.time (k + 1)) ω - Z (w.time k) ω) -
      ∑ k ∈ Finset.range n, w.weight k ω *
        (w.wealth Y Z k ω / Y (w.time k) ω - 1) * (Y (w.time (k + 1)) ω - Y (w.time k) ω) at key
    rw [e1, e2] at key
    have b0 := hWZ n hnl
    have b1 := mul_lt_mul_of_pos_left n5 hδ
    have b2 := mul_lt_mul_of_pos_left n6 hδ
    -- the gains after the time `n`
    have hsmall : |∑ k ∈ Finset.range w.last, (occ B k).indicator (w.weight k) ω *
          (Y (w.time (k + 1)) ω - Y (w.time k) ω)| ≤ r / 8 ∧
        |∑ k ∈ Finset.range w.last, (occ B k).indicator (w.weight k) ω *
          (Z (w.time (k + 1)) ω - Z (w.time k) ω)| ≤ r / 8 := by
      rcases hnl.eq_or_lt with hl | hl
      · have h0 (g : ℕ → ℝ) : ∑ k ∈ Finset.range w.last,
            (occ B k).indicator (w.weight k) ω * g k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hk := Finset.mem_range.1 hk
            rw [indicator_of_notMem (mt (hocc k hk).1 (hl ▸ hk).not_ge), zero_mul]
        rw [h0, h0, abs_zero]
        exact ⟨by positivity, by positivity⟩
      · have hB' := hBn hl
        have m1 := n7 n hl hnB hB'
        have m2 := n8 n hl hnB hB'
        have hYZ : Y (w.time n) ω ≤ 2 * e ∧ Z (w.time n) ω ≤ 2 * e := by
          have a1 := abs_lt.1 (hWY n hnl)
          have a2 := abs_lt.1 (hWZ n hnl)
          rcases hB' with h0 | h0
          · have h0 : Y (w.time n) ω ≤ e := h0
            exact ⟨by linarith, by linarith⟩
          · have h0 : Z (w.time n) ω ≤ e := h0
            exact ⟨by linarith, by linarith⟩
        exact ⟨m1.le.trans (by nlinarith [mul_le_mul_of_nonneg_left hYZ.1 hC.le]),
          m2.le.trans (by nlinarith [mul_le_mul_of_nonneg_left hYZ.2 hC.le])⟩
    have hsplit : w.gain (Y - Z) w.last ω = ∑ k ∈ Finset.range n, w.weight k ω *
        ((Y (w.time (k + 1)) ω - Z (w.time (k + 1)) ω) - (Y (w.time k) ω - Z (w.time k) ω)) +
        ∑ k ∈ Finset.range w.last, (occ B k).indicator (w.weight k) ω *
          (Y (w.time (k + 1)) ω - Y (w.time k) ω) -
        ∑ k ∈ Finset.range w.last, (occ B k).indicator (w.weight k) ω *
          (Z (w.time (k + 1)) ω - Z (w.time k) ω) := by
      rw [← sum_compl_occ hnl hocc w.weight, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hs := congrFun (indicator_compl_add_self (occ B k) (w.weight k)) ω
      simp only [Pi.add_apply] at hs
      rw [← hs, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
      ring
    change r ≤ |w.gain (Y - Z) w.last ω| at hω
    rw [hsplit, key] at hω
    refine absurd hω (not_le.2 (abs_lt.2 ?_))
    rw [← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ] at b1 b2
    have c1 := abs_lt.1 (b1.trans_le hδC)
    have c2 := abs_lt.1 (b2.trans_le hδC)
    have c0 := abs_lt.1 (b0.trans_le hδe)
    have c3 := abs_le.1 hsmall.1
    have c4 := abs_le.1 hsmall.2
    exact ⟨by linarith, by linarith⟩
  · have e : η / 8 + η / 8 + η / 8 + η / 8 + η / 8 + η / 8 + η / 8 + η / 8 = 8 * (η / 8) := by ring
    rw [e, ENNReal.mul_div_cancel (by norm_num) (by finiteness)]

end Convergence

/-! ### From grids to the semimartingale topology -/

/-- **The supremum over the elementary integrals is controlled on grids**: it suffices to bound the
final gains of all exposures between `0` and `1` on grids. -/
private lemma emerySup_le_of_forall_gain {Y : ℝ≥0 → Ω → ℝ} (ha : StronglyAdapted 𝓕 Y)
    (hc : ∀ ω, IsRightContinuous (Y · ω)) {r : ℝ} (hr : 0 < r) {δ : ℝ≥0∞}
    (h : ∀ w : GridWeight 𝓕 T, P {ω | r ≤ |w.gain Y w.last ω|} ≤ δ)
    (hε : ENNReal.ofReal (2 * r) < ε) : emerySup 𝓕 P T ε Y ≤ 2 * δ := by
  classical
  refine emerySup_le_iff.2 fun V hV ↦ (measure_mono fun ω hω ↦ hε.trans_le hω).trans
    (measure_lt_supUpTo_le (fun ω ↦ isRightContinuous_simpleInt V (hc ω)) fun D ↦ ?_)
  obtain ⟨t, N, hg⟩ := exists_isGrid (endpoints V ∪ D) T
  have hVm (i : ℕ) : Measurable[𝓕 (t i)] (V (t (i + 1))) :=
    (hg.stronglyMeasurable Finset.subset_union_left i).measurable
  let w (g : ℝ → ℝ) (hgm : Measurable g) (hg1 : ∀ x, |x| ≤ 1 → g x ∈ Icc (0 : ℝ) 1) :
      GridWeight 𝓕 T :=
    { time := t
      last := N
      weight := fun i ω ↦ g (V (t (i + 1)) ω)
      mono := hg.mono
      time_zero := hg.zero
      time_le := hg.le
      time_last := hg.eq_of_le N le_rfl
      measurable := fun i ↦ (hgm.comp (hVm i)).stronglyMeasurable
      mem := fun i ω ↦ hg1 _ (hV _ ω) }
  -- the exposure is stopped where its gain reaches `r`
  have key (u : GridWeight 𝓕 T) : P {ω | ∃ k ≤ u.last, r ≤ |u.gain Y k ω|} ≤ δ := by
    have hB (k : ℕ) : MeasurableSet[𝓕 (u.time k)] {ω | r ≤ |u.gain Y k ω|} :=
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp (u.stronglyMeasurable_gain ha k).measurable)
    refine (measure_mono fun ω hω ↦ ?_).trans (h (u.stop _ hB))
    obtain ⟨k, -, hkB, e⟩ := u.exists_gain_stop_eq (Y := Y) hB hω
    change r ≤ |(u.stop _ hB).gain Y u.last ω|
    rw [e]
    exact hkB
  set p := w (fun x ↦ max x 0) (measurable_id.max measurable_const) fun x hx ↦
    ⟨le_max_right _ _, max_le (abs_le.1 hx).2 zero_le_one⟩ with hp
  set m := w (fun x ↦ max (-x) 0) (measurable_id.neg.max measurable_const) fun x hx ↦
    ⟨le_max_right _ _, max_le (neg_le.1 (abs_le.1 hx).1) zero_le_one⟩ with hm
  refine (measure_mono (t := {ω | ∃ k ≤ p.last, r ≤ |p.gain Y k ω|}
    ∪ {ω | ∃ k ≤ m.last, r ≤ |m.gain Y k ω|}) ?_).trans ((measure_union_le _ _).trans
      ((add_le_add (key p) (key m)).trans_eq (two_mul δ).symm))
  rintro ω ⟨s, hs, hsT, hrs⟩
  obtain ⟨n, hn, rfl⟩ := hg.exists_eq (Finset.mem_union_right _ hs) hsT
  have e : simpleInt V Y (t n) ω = p.gain Y n ω - m.gain Y n ω := by
    rw [hg.simpleInt_eq Finset.subset_union_left, GridWeight.gain, GridWeight.gain,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change _ = max (V (t (i + 1)) ω) 0 * (Y (t (i + 1)) ω - Y (t i) ω)
      - max (-V (t (i + 1)) ω) 0 * (Y (t (i + 1)) ω - Y (t i) ω)
    rw [← sub_mul]
    congr 1
    rcases le_total 0 (V (t (i + 1)) ω) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (neg_nonpos.2 h0), sub_zero]
    · rw [max_eq_right h0, max_eq_left (neg_nonneg.2 h0), zero_sub, neg_neg]
  rw [Real.eNorm_eq_ofReal_abs, e] at hrs
  have h1 : 2 * r < |p.gain Y n ω - m.gain Y n ω| := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (by positivity)).1 hrs
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hcon
  linarith [hcon.1 n hn, hcon.2 n hn, abs_sub (p.gain Y n ω) (m.gain Y n ω)]

/-- **Predictable uniform tightness.** If the final values at `T` of a set of wealth processes are
bounded in probability, then so are the suprema up to `T` of all elementary integrals of integrands
bounded by `1`, uniformly in the integrand and in the wealth process. -/
theorem IsWealthProcessSet.exists_emerySup_le (h : IsWealthProcessSet 𝓕 P T 𝒳)
    (hb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ X ∈ 𝒳, P {ω | R ≤ X T ω} ≤ ε) (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ X ∈ 𝒳, emerySup 𝓕 P T C X ≤ ε := by
  obtain ⟨C, hC, hw⟩ := exists_measure_le_gain_le h hb (ENNReal.half_pos hε.ne')
  refine ⟨(2 * C + 1).toNNReal, fun X hX ↦ ?_⟩
  refine (emerySup_le_of_forall_gain (h.adapted X hX) (fun ω ↦ (h.cadlag X hX ω).isRightContinuous)
    hC (hw X hX) ?_).trans_eq (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top)
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one _)

section Limit

variable [IsFiniteMeasure P] [l.IsCountablyGenerated]

private lemma eventually_emerySup_sub_le_of_pos (h : IsWealthProcessSet 𝓕 P T 𝒳)
    (hb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ X ∈ 𝒳, P {ω | R ≤ X T ω} ≤ ε)
    (hξ : IsAsymptoticallyMaximal P ((· T) '' 𝒳) ξ)
    (hX : ∀ i, X i ∈ 𝒳) (hXp : ∀ i, ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < X i t ω)
    (hlim : TendstoInMeasure P (fun i ↦ X i T) l ξ) (hε : 0 < ε) :
    ∀ᶠ p in l ×ˢ l, emerySup 𝓕 P T ε (X p.1 - X p.2) ≤ ε := by
  obtain ⟨r, hr0, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have h1 := ENNReal.tendsto_nhds_zero.1
    (tendsto_measure_le_gain_sub h hb hξ hX hXp hlim (half_pos hr0')) _
      (ENNReal.half_pos hε.ne')
  rw [← principal_univ, eventually_prod_principal_iff] at h1
  filter_upwards [h1] with p hp
  refine (emerySup_le_of_forall_gain ((h.adapted _ (hX p.1)).sub (h.adapted _ (hX p.2)))
    (fun ω ↦ (h.cadlag _ (hX p.1) ω).isRightContinuous.sub
      (h.cadlag _ (hX p.2) ω).isRightContinuous) (half_pos hr0') (fun w ↦ hp w (mem_univ w))
        ?_).trans_eq (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top)
  rwa [mul_div_cancel₀ _ (two_ne_zero' ℝ), ENNReal.ofReal_coe_nnreal]

/-- **Convergence of the final values to a maximal one is convergence in the semimartingale
topology.** Let the final values at `T` of a set of wealth processes be bounded in probability under
a finite measure, and let `ξ` be asymptotically maximal for them. If the final values of the wealth
processes `X i` tend to `ξ` in probability along a countably generated filter, then the `X i` form a
Cauchy family for the semimartingale topology on `[0, T]`. The sequence itself converges: one does
not pass to convex combinations of its tail. -/
theorem IsWealthProcessSet.eventually_emerySup_sub_le (h : IsWealthProcessSet 𝓕 P T 𝒳)
    (hb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ X ∈ 𝒳, P {ω | R ≤ X T ω} ≤ ε)
    (hξ : IsAsymptoticallyMaximal P ((· T) '' 𝒳) ξ)
    (hX : ∀ i, X i ∈ 𝒳) (hlim : TendstoInMeasure P (fun i ↦ X i T) l ξ) (hε : 0 < ε) :
    ∀ᶠ p in l ×ˢ l, emerySup 𝓕 P T ε (X p.1 - X p.2) ≤ ε := by
  -- mix the wealth processes with a vanishing part of the constant `1`
  set a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2) with ha
  have ha0 (n : ℕ) : 0 < a n := by positivity
  have ha2 (n : ℕ) : a n ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (le_add_of_nonneg_left n.cast_nonneg)
  have halim : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  set X' : κ × ℕ → ℝ≥0 → Ω → ℝ := fun i ↦ (1 - a i.2) • X i.1 + a i.2 • fun _ _ ↦ 1 with hX'
  have hXe (i t ω) : X' i t ω = (1 - a i.2) * X i.1 t ω + a i.2 := by simp [hX']
  have hmem (i) : X' i ∈ 𝒳 := h.convex (hX i.1) h.one_mem (by linarith [ha2 i.2]) (ha0 i.2).le
    (sub_add_cancel _ _)
  have hp (i) : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < X' i t ω := by
    filter_upwards [h.nonneg _ (hX i.1)] with ω hω t ht
    rw [hXe]
    have := mul_nonneg (by linarith [ha2 i.2] : 0 ≤ 1 - a i.2) (hω t ht)
    linarith [ha0 i.2]
  have hlim' : TendstoInMeasure P (fun i ↦ X' i T) (l ×ˢ atTop) ξ := by
    have h1 : TendstoInMeasure P (fun i : κ × ℕ ↦ X i.1 T) (l ×ˢ atTop) ξ :=
      hlim.comp tendsto_fst
    refine tendstoInMeasure_of_forall_seq h1 h1 (fun i ↦
      ((h.adapted _ (hmem i) T).mono (𝓕.le T)).aestronglyMeasurable) fun u hu ↦
        .of_forall fun ω h2 _ ↦ ?_
    have h3 : Tendsto (fun n ↦ a (u n).2) atTop (𝓝 0) := halim.comp (tendsto_snd.comp hu)
    simp only [hXe]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h3).mul h2 |>.add h3
  have h1 := eventually_emerySup_sub_le_of_pos h hb hξ hmem hp hlim' (ENNReal.half_pos hε.ne')
  have hmap : Tendsto (fun q : (κ × κ) × ℕ ↦ ((q.1.1, q.2), (q.1.2, q.2)))
      ((l ×ˢ l) ×ˢ atTop) ((l ×ˢ atTop) ×ˢ (l ×ˢ atTop)) :=
    ((tendsto_fst.comp tendsto_fst).prodMk tendsto_snd).prodMk
      ((tendsto_snd.comp tendsto_fst).prodMk tendsto_snd)
  filter_upwards [(hmap.eventually h1).curry] with p hp'
  obtain ⟨n, hn⟩ := hp'.exists
  have hc : 0 < 1 - a n := by linarith [ha2 n]
  have e : X' (p.1, n) - X' (p.2, n) = (1 - a n) • (X p.1 - X p.2) := by
    funext t ω
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hXe]
    ring
  change emerySup 𝓕 P T (ε / 2) (X' (p.1, n) - X' (p.2, n)) ≤ ε / 2 at hn
  rw [e, emerySup_smul _ _ hc.ne'] at hn
  refine (emerySup_anti T ?_ _).trans (hn.trans ENNReal.half_le_self)
  refine ENNReal.div_le_of_le_mul ?_
  have h2 : 1 / 2 ≤ ‖1 - a n‖ₑ := by
    rw [Real.eNorm_of_nonneg hc.le, one_div, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_inv_of_pos two_pos]
    exact ENNReal.ofReal_le_ofReal (by linarith [ha2 n])
  calc ε / 2 = ε * (1 / 2) := by rw [mul_one_div]
    _ ≤ ε * ‖1 - a n‖ₑ := by gcongr

end Limit

/-- **The limit process.** Let the filtration be complete for a finite measure, let the final values
at `T` of a set of wealth processes be bounded in probability, and let `ξ` be asymptotically maximal
for them. If the final values of the wealth processes `X n` tend to `ξ` in probability, then the
processes `X n` stopped at `T` converge in the semimartingale topology to an adapted càdlàg process,
whose value at `T` is `ξ`. -/
theorem IsWealthProcessSet.exists_tendstoEmery [IsFiniteMeasure P] [𝓕.IsComplete P]
    (h : IsWealthProcessSet 𝓕 P T 𝒳)
    (hb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ X ∈ 𝒳, P {ω | R ≤ X T ω} ≤ ε)
    (hξ : IsAsymptoticallyMaximal P ((· T) '' 𝒳) ξ)
    {X : ℕ → ℝ≥0 → Ω → ℝ} (hX : ∀ n, X n ∈ 𝒳)
    (hlim : TendstoInMeasure P (fun n ↦ X n T) atTop ξ) :
    ∃ Y : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      TendstoEmery 𝓕 P (fun n ↦ stoppedProcess (X n) fun _ ↦ T) atTop Y ∧ Y T =ᵐ[P] ξ := by
  have hs (n : ℕ) (t : ℝ≥0) (ω : Ω) : stoppedProcess (X n) (fun _ ↦ T) t ω = X n (min t T) ω := by
    simp only [stoppedProcess, ← WithTop.coe_min, coe_untopA]
  -- the stopped processes form a Cauchy sequence for all horizons at once
  obtain ⟨Y, hYa, hYc, hY⟩ : ∃ Y : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      TendstoEmery 𝓕 P (fun n ↦ stoppedProcess (X n) fun _ ↦ T) atTop Y := by
    refine exists_tendstoEmery_of_cauchy (fun n t ↦ ?_) (fun n ω ↦ ?_) fun S ε hε ↦ ?_
    · have e : stoppedProcess (X n) (fun _ ↦ T) t = X n (min t T) := funext (hs n t)
      rw [e]
      exact (h.adapted _ (hX n) _).mono (𝓕.mono (min_le_left _ _))
    · have e : (stoppedProcess (X n) (fun _ ↦ T) · ω) = fun t ↦ X n (min t T) ω :=
        funext fun t ↦ hs n t ω
      rw [e]
      exact (h.cadlag _ (hX n) ω).comp_of_monotone_of_continuous
        (fun _ _ h ↦ min_le_min h le_rfl) (continuous_id.min continuous_const)
    · have h1 := h.eventually_emerySup_sub_le hb hξ hX hlim hε
      rw [prod_atTop_atTop_eq] at h1
      obtain ⟨⟨N, M⟩, hN⟩ := eventually_atTop.1 h1
      refine ⟨max N M, fun m hm n hn ↦ ⟨?_, ?_⟩⟩
      · exact (emerySup_stoppedProcess_const_le (X m - X n) S T ε).trans
          (hN (m, n) ⟨(le_max_left N M).trans hm, (le_max_right N M).trans hn⟩)
      · refine (measure_mono_null (t := {ω | ¬(X m 0 ω = 1 ∧ X n 0 ω = 1)}) (fun ω hω hc ↦ ?_)
          ((h.zero _ (hX m)).and (h.zero _ (hX n)))).trans_le zero_le
        refine hε.not_ge (le_trans hω (le_of_eq ?_))
        rw [Pi.sub_apply, Pi.sub_apply, hs, hs, min_eq_left zero_le, hc.1, hc.2, sub_self,
          eNorm_zero]
  refine ⟨Y, hYa, hYc, hY, ?_⟩
  have h1 : TendstoInMeasure P (fun n ↦ X n T) atTop (Y T) := by
    refine tendstoInMeasure_iff_eNorm.2 fun ε hε _ ↦ ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hY.tendstoUcp T ε hε) (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    refine le_trans (show ε ≤ _ from hω) (le_trans (le_of_eq ?_)
      (enorm_le_supUpTo _ (le_refl T) ω))
    rw [Pi.sub_apply, Pi.sub_apply, hs, min_self]
  exact tendstoInMeasure_ae_unique h1 hlim

end MathFinLib
