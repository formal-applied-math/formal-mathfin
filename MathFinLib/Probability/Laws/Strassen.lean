/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import MathFinLib.Probability.Laws.ConvexOrder
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Strassen's theorem: convex order is the existence of a martingale coupling

Two laws `μ` and `ν` with a first moment on a finite-dimensional real normed space are in convex
order if and only if `ν` arises from `μ` by moving the mass at each point `x` to a law with
barycentre `x`. So a law that is larger in convex order is the law of a later martingale value, and
one step of a martingale can be built from the marginals alone.

That such a move raises the law in convex order is Jensen's inequality at each point
(`ConvexOrder.of_martingaleKernel`). The rest of the file proves the other direction.

The proof needs no topology on the space of laws. Call `(x, y) ↦ f x + g y + h x (y - x)` a test
function, for `f` and `g` continuous of linear growth and `h` bounded and continuous with values
in the dual.

* If a test function is nonnegative, then `∫ f dμ + ∫ g dν ≥ 0`. The function
  `φ y = sup_x (-f x - h x (y - x))` is convex and lies between `-f` and `g`, and convex order
  gives `∫ φ dμ ≤ ∫ φ dν`.
* M. Riesz's extension theorem therefore yields a positive functional on the continuous functions
  of linear growth on `E × E` with value `∫ f dμ + ∫ g dν` at each test function.
* The Riesz-Markov-Kakutani theorem represents it by a measure. Its marginals are `μ` and `ν`, so
  no mass escapes and no first moment is lost. Its disintegration along `x` is the kernel.

## Main results

* `convexOrder_iff_exists_martingaleKernel`: `μ ≤cx ν` if and only if a Markov kernel moves `μ` to
  `ν` and keeps the barycentre of `μ`-almost every point.
* `ConvexOrder.exists_martingaleKernel`, `ConvexOrder.of_martingaleKernel`: the two directions.
* `exists_positive_extension`: M. Riesz's extension theorem along a linear map that need not be
  injective.

## References

* [V. Strassen, *The existence of probability measures with given marginals*][Strassen1965],
  Theorem 8
* [Z. Liu, *A multidimensional Kellerer theorem for the raw natural
  filtration*][Liu2026Kellerer]

## Tags

Strassen's theorem, convex order, martingale coupling, martingale transport, Riesz extension,
MSC 60E15, MSC 60G42
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction CompactlySupported

namespace MathFinLib

section LinearGrowth

variable {X : Type*} [NormedAddCommGroup X]

/-- Continuous real functions of at most linear growth. -/
private def linGrowth (X : Type*) [NormedAddCommGroup X] : Submodule ℝ C(X, ℝ) where
  carrier := {f | ∃ C : ℝ, ∀ x, |f x| ≤ C * (1 + ‖x‖)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun x ↦ (abs_add_le _ _).trans (by linarith [hC x, hD x])⟩
  smul_mem' := by
    rintro c f ⟨C, hC⟩
    refine ⟨|c| * C, fun x ↦ ?_⟩
    simpa [abs_mul, mul_assoc] using mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)

private lemma integrable_linGrowth [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (hμ : Integrable (fun x ↦ ‖x‖) μ) (f : linGrowth X) :
    Integrable (fun x ↦ f.1 x) μ := by
  obtain ⟨C, hC⟩ := f.2
  exact (((integrable_const 1).add hμ).const_mul C).mono'
    f.1.continuous.measurable.aestronglyMeasurable (ae_of_all _ hC)

/-- The weight `1 + ‖x‖`. -/
private def weight (X : Type*) [NormedAddCommGroup X] : linGrowth X :=
  ⟨⟨fun x ↦ 1 + ‖x‖, by fun_prop⟩, 1, fun x ↦
    (abs_of_nonneg (show 0 ≤ 1 + ‖x‖ by positivity)).le.trans_eq (one_mul _).symm⟩

/-- A cut-off: one on the ball of radius `n`, zero outside the ball of radius `n + 1`. -/
private noncomputable def cut (n : ℕ) (x : X) : ℝ := max 0 (min 1 (n + 1 - ‖x‖))

@[fun_prop] private lemma continuous_cut (n : ℕ) : Continuous (cut n : X → ℝ) := by
  unfold cut; fun_prop

private lemma cut_nonneg (n : ℕ) (x : X) : 0 ≤ cut n x := le_max_left _ _

private lemma cut_le_one (n : ℕ) (x : X) : cut n x ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma hasCompactSupport_cut [ProperSpace X] (n : ℕ) :
    HasCompactSupport (cut n : X → ℝ) :=
  HasCompactSupport.intro (isCompact_closedBall 0 (n + 1)) fun x hx ↦ by
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact max_eq_left ((min_le_right _ _).trans (by linarith))

private lemma tendsto_cut (x : X) : Tendsto (fun n ↦ cut n x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
  have : ‖x‖ ≤ n := Nat.ceil_le.1 hn
  rw [cut, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The part of the weight that the cut-off removes. -/
private noncomputable def tail (X : Type*) [NormedAddCommGroup X] (n : ℕ) : linGrowth X :=
  ⟨⟨fun x ↦ (1 + ‖x‖) * (1 - cut n x), by fun_prop⟩, 1, fun x ↦ by
    have h0 := cut_nonneg n x
    have h1 := cut_le_one n x
    rw [ContinuousMap.coe_mk, one_mul,
      abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
    exact mul_le_of_le_one_right (by positivity) (by linarith)⟩

private lemma tail_nonneg (n : ℕ) (x : X) : 0 ≤ (tail X n).1 x :=
  mul_nonneg (by positivity) (by linarith [cut_le_one n x])

private lemma tendsto_integral_tail [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (hμ : Integrable (fun x ↦ ‖x‖) μ) :
    Tendsto (fun n ↦ ∫ x, (tail X n).1 x ∂μ) atTop (𝓝 0) := by
  have h : Tendsto (fun n ↦ ∫ x, (tail X n).1 x ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 1 + ‖x‖)
      (fun n ↦ (integrable_linGrowth hμ _).aestronglyMeasurable)
      ((integrable_const 1).add hμ) (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (tail_nonneg n x)]
      exact mul_le_of_le_one_right (by positivity) (by linarith [cut_nonneg n x])
    · simpa [tail] using ((tendsto_cut x).const_sub 1).const_mul (1 + ‖x‖)
  simpa using h

/-- On a product the tail is at most the sum of the tails of the two coordinates. -/
private lemma tail_prod_le {Y : Type*} [NormedAddCommGroup Y] (n : ℕ) (z : X × Y) :
    (tail (X × Y) n).1 z ≤ (tail X n).1 z.1 + (tail Y n).1 z.2 := by
  rcases le_total ‖z.1‖ ‖z.2‖ with h | h
  · refine le_add_of_nonneg_of_le (tail_nonneg n z.1) (le_of_eq ?_)
    simp [tail, cut, Prod.norm_def, max_eq_right h]
  · refine le_add_of_le_of_nonneg (le_of_eq ?_) (tail_nonneg n z.2)
    simp [tail, cut, Prod.norm_def, max_eq_left h]

private lemma apply_mono_of_nonneg {L : linGrowth X →ₗ[ℝ] ℝ}
    (hL : ∀ F : linGrowth X, (∀ x, 0 ≤ F.1 x) → 0 ≤ L F) {F G : linGrowth X}
    (h : ∀ x, F.1 x ≤ G.1 x) : L F ≤ L G := by
  have := hL (G - F) fun x ↦ sub_nonneg.2 (h x)
  rwa [map_sub, sub_nonneg] at this

/-- **Riesz representation for functions of linear growth.** A positive functional that does not
charge the tails is integration against a measure. -/
private lemma exists_measure_of_positive [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    (L : linGrowth X →ₗ[ℝ] ℝ) (hL : ∀ F : linGrowth X, (∀ x, 0 ≤ F.1 x) → 0 ≤ L F)
    (htail : Tendsto (fun n ↦ L (tail X n)) atTop (𝓝 0)) :
    ∃ π : Measure X, ∀ F : linGrowth X,
      Integrable (fun x ↦ F.1 x) π ∧ ∫ x, F.1 x ∂π = L F := by
  have hmono (F G : linGrowth X) (h : ∀ x, F.1 x ≤ G.1 x) : L F ≤ L G := apply_mono_of_nonneg hL h
  let ι : C_c(X, ℝ) →ₗ[ℝ] linGrowth X :=
    { toFun f := ⟨f.toContinuousMap, by
        obtain ⟨C, hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
        refine ⟨C, fun x ↦ (hC x).trans (le_mul_of_one_le_right ?_ (by simp))⟩
        exact (norm_nonneg _).trans (hC x)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ := .mk₀ (L ∘ₗ ι) fun f hf ↦ hL _ hf
  have hΛ : ∀ f, ∫ x, f x ∂(RealRMK.rieszMeasure Λ) = L (ι f) := RealRMK.integral_rieszMeasure Λ
  -- multiplication by the cut-off
  let c (n : ℕ) (F : linGrowth X) : C_c(X, ℝ) :=
    ⟨⟨fun x ↦ F.1 x * cut n x, by fun_prop⟩, (hasCompactSupport_cut n).mul_left⟩
  have hc (n : ℕ) (F : linGrowth X) (x : X) : c n F x = F.1 x * cut n x := rfl
  have hw : Integrable (fun x ↦ 1 + ‖x‖) (RealRMK.rieszMeasure Λ) := by
    refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ by positivity)).2 ?_⟩
    calc ∫⁻ x, .ofReal (1 + ‖x‖) ∂(RealRMK.rieszMeasure Λ)
      _ = ∫⁻ x, liminf (fun n ↦ .ofReal (c n (weight X) x)) atTop ∂(RealRMK.rieszMeasure Λ) := by
        refine lintegral_congr fun x ↦ (Tendsto.liminf_eq (ENNReal.tendsto_ofReal ?_)).symm
        simpa [hc, weight] using (tendsto_cut x).const_mul (1 + ‖x‖)
      _ ≤ liminf (fun n ↦ ∫⁻ x, .ofReal (c n (weight X) x) ∂(RealRMK.rieszMeasure Λ)) atTop :=
        lintegral_liminf_le fun n ↦ (c n (weight X)).continuous.measurable.ennreal_ofReal
      _ ≤ .ofReal (L (weight X)) := by
        refine liminf_le_of_frequently_le' (.of_forall fun n ↦ ?_)
        have h1 (x : X) : 0 ≤ (weight X).1 x := show 0 ≤ 1 + ‖x‖ by positivity
        have h0 (x : X) : 0 ≤ c n (weight X) x := mul_nonneg (h1 x) (cut_nonneg n x)
        have hi : Integrable (fun x ↦ c n (weight X) x) (RealRMK.rieszMeasure Λ) :=
          (c n (weight X)).continuous.integrable_of_hasCompactSupport
            (c n (weight X)).hasCompactSupport
        rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0), hΛ]
        exact ENNReal.ofReal_le_ofReal (hmono _ _ fun x ↦
          mul_le_of_le_one_right (h1 x) (cut_le_one n x))
      _ < ⊤ := ENNReal.ofReal_lt_top
  refine ⟨RealRMK.rieszMeasure Λ, fun F ↦ ?_⟩
  obtain ⟨C, hC⟩ := F.2
  have hF : Integrable (fun x ↦ F.1 x) (RealRMK.rieszMeasure Λ) :=
    (hw.const_mul C).mono' (by fun_prop) (ae_of_all _ hC)
  refine ⟨hF, tendsto_nhds_unique (f := fun n ↦ ∫ x, c n F x ∂(RealRMK.rieszMeasure Λ))
    (l := atTop) ?_ ?_⟩
  · refine tendsto_integral_of_dominated_convergence _
      (fun n ↦ (c n F).continuous.measurable.aestronglyMeasurable) hF.norm
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [hc, norm_mul, Real.norm_of_nonneg (cut_nonneg n x)]
      exact mul_le_of_le_one_right (norm_nonneg _) (cut_le_one n x)
    · simpa [hc] using (tendsto_cut x).const_mul (F.1 x)
  · simp_rw [hΛ]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using htail.const_mul C)
    have key (x : X) : |F.1 x * cut n x - F.1 x| ≤ C * ((1 + ‖x‖) * (1 - cut n x)) := by
      have h1 := cut_le_one n x
      rw [show F.1 x * cut n x - F.1 x = -(F.1 x * (1 - cut n x)) by ring, abs_neg, abs_mul,
        abs_of_nonneg (sub_nonneg.2 h1), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hC x) (sub_nonneg.2 h1)
    rw [Real.norm_eq_abs, ← map_sub, ← smul_eq_mul, ← map_smul, abs_le, ← map_neg]
    exact ⟨hmono _ _ fun x ↦ (abs_le.1 (key x)).1, hmono _ _ fun x ↦ (abs_le.1 (key x)).2⟩

end LinearGrowth

/-- **Riesz extension along a linear map** `T`, which need not be injective. If every vector can be
moved into the cone by adding a value of `T`, a functional that is nonnegative wherever `T` lands in
the cone factors through `T` by a positive functional. -/
lemma exists_positive_extension {A V : Type*} [AddCommMonoid A] [Module ℝ A]
    [AddCommGroup V] [Module ℝ V] (s : PointedCone ℝ V) (T : A →ₗ[ℝ] V) (l : A →ₗ[ℝ] ℝ)
    (hpos : ∀ a, T a ∈ s → 0 ≤ l a) (hdense : ∀ v, ∃ a, T a + v ∈ s) :
    ∃ L : V →ₗ[ℝ] ℝ, (∀ a, L (T a) = l a) ∧ ∀ v ∈ s, 0 ≤ L v := by
  let : AddCommGroup A := Module.addCommMonoidToAddCommGroup ℝ
  obtain ⟨G, hG, hG'⟩ := riesz_extension (s.comap (T.coprod .id))
    { domain := LinearMap.ker (LinearMap.snd ℝ A V)
      toFun := (l ∘ₗ LinearMap.fst ℝ A V) ∘ₗ Submodule.subtype _ }
    (fun p hp ↦ hpos p.1.1 (by simpa [show p.1.2 = 0 from p.2] using hp))
    (fun p ↦ by
      obtain ⟨a, ha⟩ := hdense (T p.1 + p.2)
      exact ⟨⟨(a, 0), rfl⟩, by simpa [add_assoc] using ha⟩)
  refine ⟨G ∘ₗ LinearMap.inr ℝ A V, fun a ↦ ?_, fun v hv ↦ hG' _ (by simpa using hv)⟩
  have h1 : G (a, 0) = l a := hG ⟨(a, 0), rfl⟩
  have h2 : 0 ≤ G ((a, 0) - (0, T a)) := hG' _ (by simp)
  have h3 : 0 ≤ G ((0, T a) - (a, 0)) := hG' _ (by simp)
  rw [map_sub] at h2 h3
  exact (le_antisymm (by linarith) (by linarith) : G (0, T a) = G (a, 0)).trans h1

section Coupling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Triples `(f, g, h)` that parametrise the test functions `f x + g y + h x (y - x)`. -/
private abbrev Test (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  linGrowth E × linGrowth E × (E →ᵇ StrongDual ℝ E)

/-- The test functions `(x, y) ↦ f x + g y + h x (y - x)`. -/
private def testMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Test E →ₗ[ℝ] linGrowth (E × E) where
  toFun a := ⟨⟨fun z ↦ a.1.1 z.1 + a.2.1.1 z.2 + a.2.2 z.1 (z.2 - z.1), by fun_prop⟩, by
    obtain ⟨⟨f, C, hC⟩, ⟨g, D, hD⟩, h⟩ := a
    refine ⟨|C| + |D| + 2 * ‖h‖, fun z ↦ ?_⟩
    have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
    have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
    have hf : |f z.1| ≤ |C| * (1 + ‖z‖) := (hC z.1).trans
      (mul_le_mul (le_abs_self C) (by linarith) (by positivity) (abs_nonneg C))
    have hg : |g z.2| ≤ |D| * (1 + ‖z‖) := (hD z.2).trans
      (mul_le_mul (le_abs_self D) (by linarith) (by positivity) (abs_nonneg D))
    have hh : |h z.1 (z.2 - z.1)| ≤ ‖h‖ * (2 * (1 + ‖z‖)) :=
      ((h z.1).le_opNorm _).trans (mul_le_mul (h.norm_coe_le_norm _)
        ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) (norm_nonneg h))
    exact (abs_add_three _ _ _).trans (by linarith)⟩
  map_add' a b := by
    ext z
    simp
    ring
  map_smul' c a := by
    ext z
    simp
    ring

variable [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}

/-- **Weak duality.** This is the only place where convex order is used: the supremum over `x` of
the affine functions `y ↦ -f x - h x (y - x)` is convex and lies between `-f` and `g`. -/
private lemma ConvexOrder.test_nonneg [FiniteDimensional ℝ E] [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : Integrable (fun x ↦ ‖x‖) μ) (hν : Integrable (fun x ↦ ‖x‖) ν)
    (hcx : ConvexOrder μ ν) (a : Test E) (ha : ∀ z, 0 ≤ (testMap E a).1 z) :
    0 ≤ ∫ x, a.1.1 x ∂μ + ∫ y, a.2.1.1 y ∂ν := by
  obtain ⟨f, g, h⟩ := a
  have ha' (x y : E) : -f.1 x - h x (y - x) ≤ g.1 y := by
    have : 0 ≤ f.1 x + g.1 y + h x (y - x) := ha (x, y)
    linarith
  let φ (y : E) : ℝ := ⨆ x, (-f.1 x - h x (y - x))
  have hbdd (y : E) : BddAbove (Set.range fun x ↦ -f.1 x - h x (y - x)) :=
    ⟨g.1 y, Set.forall_mem_range.2 fun x ↦ ha' x y⟩
  have hφg (y : E) : φ y ≤ g.1 y := ciSup_le fun x ↦ ha' x y
  have hle (x y : E) : -f.1 x - h x (y - x) ≤ φ y := le_ciSup (hbdd y) x
  have hφf (x : E) : -f.1 x ≤ φ x := by simpa using hle x x
  have hφ : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun y _ z _ s t hs ht hst ↦ ciSup_le fun x ↦ ?_⟩
    calc -f.1 x - h x (s • y + t • z - x)
      _ = s * (-f.1 x - h x (y - x)) + t * (-f.1 x - h x (z - x)) := by
        simp only [map_sub, map_add, map_smul, smul_eq_mul]
        linear_combination (f.1 x - h x x) * hst
      _ ≤ s • φ y + t • φ z := add_le_add (mul_le_mul_of_nonneg_left (hle x y) hs)
        (mul_le_mul_of_nonneg_left (hle x z) ht)
  have hφc : Continuous φ := continuousOn_univ.1 (hφ.continuousOn isOpen_univ)
  have hint {ρ : Measure E} [IsFiniteMeasure ρ] (hρ : Integrable (fun x ↦ ‖x‖) ρ) :
      Integrable φ ρ := by
    refine integrable_of_le_of_le hφc.measurable.aestronglyMeasurable
      (ae_of_all _ (hle 0)) (ae_of_all _ hφg) ?_ (integrable_linGrowth hρ g)
    simp only [sub_zero]
    exact (integrable_const _).sub ((h 0).integrable_comp
      ((integrable_norm_iff continuous_id.measurable.aestronglyMeasurable).1 hρ))
  have h1 := integral_mono (integrable_linGrowth hμ f).neg (hint hμ) hφf
  have h2 := hcx hφ (hint hμ) (hint hν)
  have h3 := integral_mono (hint hν) (integrable_linGrowth hν g) hφg
  simp only [Pi.neg_apply, integral_neg] at h1
  linarith

/-- **Extension.** A positive functional on functions of linear growth that integrates functions
of `x` by `μ`, functions of `y` by `ν`, and kills the martingale test functions. -/
private lemma ConvexOrder.exists_functional [FiniteDimensional ℝ E] [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : Integrable (fun x ↦ ‖x‖) μ) (hν : Integrable (fun x ↦ ‖x‖) ν)
    (hcx : ConvexOrder μ ν) :
    ∃ L : linGrowth (E × E) →ₗ[ℝ] ℝ, (∀ F : linGrowth (E × E), (∀ z, 0 ≤ F.1 z) → 0 ≤ L F) ∧
      ∀ a, L (testMap E a) = ∫ x, a.1.1 x ∂μ + ∫ y, a.2.1.1 y ∂ν := by
  let lam : Test E →ₗ[ℝ] ℝ :=
    { toFun a := ∫ x, a.1.1 x ∂μ + ∫ y, a.2.1.1 y ∂ν
      map_add' a b := by
        have h1 := integral_add (integrable_linGrowth hμ a.1) (integrable_linGrowth hμ b.1)
        have h2 := integral_add (integrable_linGrowth hν a.2.1) (integrable_linGrowth hν b.2.1)
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, ContinuousMap.add_apply, h1, h2]
        ring
      map_smul' c a := by simp [integral_const_mul, mul_add] }
  let s : PointedCone ℝ (linGrowth (E × E)) :=
    { carrier := {F | ∀ z, 0 ≤ F.1 z}
      zero_mem' := fun _ ↦ le_rfl
      add_mem' := fun hF hG z ↦ add_nonneg (hF z) (hG z)
      smul_mem' := fun c F hF z ↦ mul_nonneg c.2 (hF z) }
  obtain ⟨L, hLa, hL⟩ := exists_positive_extension s (testMap E) lam (hcx.test_nonneg hμ hν)
    fun F ↦ by
      obtain ⟨C, hC⟩ := F.2
      refine ⟨(|C| • weight E, |C| • weight E, 0), fun z ↦ ?_⟩
      have h1 : -(C * (1 + ‖z‖)) ≤ F.1 z := (abs_le.1 (hC z)).1
      have h2 : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
      have h3 : C * (1 + ‖z‖) ≤ |C| * (1 + ‖z.1‖ + (1 + ‖z.2‖)) :=
        mul_le_mul (le_abs_self C) (by linarith) (by positivity) (abs_nonneg C)
      have h4 : (testMap E (|C| • weight E, |C| • weight E, 0) + F).1 z
          = |C| * (1 + ‖z.1‖ + (1 + ‖z.2‖)) + F.1 z := by simp [testMap, weight, mul_add]
      rw [h4]
      linarith
  exact ⟨L, hL, hLa⟩

/-- **A martingale coupling exists**, as a law on the product. -/
private lemma ConvexOrder.exists_coupling [FiniteDimensional ℝ E] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable (fun x ↦ ‖x‖) μ)
    (hν : Integrable (fun x ↦ ‖x‖) ν) (hcx : ConvexOrder μ ν) :
    ∃ π : Measure (E × E), IsProbabilityMeasure π ∧ π.fst = μ ∧ π.snd = ν ∧
      ∀ h : E →ᵇ StrongDual ℝ E, ∫ z, h z.1 (z.2 - z.1) ∂π = 0 := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨L, hL, hLa⟩ := hcx.exists_functional hμ hν
  obtain ⟨π, hπ⟩ := exists_measure_of_positive L hL <|
    squeeze_zero (fun n ↦ hL _ (tail_nonneg n))
      (fun n ↦ (apply_mono_of_nonneg hL (G := testMap E (tail E n, tail E n, 0)) fun z ↦ by
        simpa [testMap] using tail_prod_le n z).trans_eq (hLa _))
      (by simpa using (tendsto_integral_tail hμ).add (tendsto_integral_tail hν))
  have key (a : Test E) : ∫ z, (a.1.1 z.1 + a.2.1.1 z.2 + a.2.2 z.1 (z.2 - z.1)) ∂π
      = ∫ x, a.1.1 x ∂μ + ∫ y, a.2.1.1 y ∂ν := (hπ (testMap E a)).2.trans (hLa a)
  let b (f : E →ᵇ ℝ) : linGrowth E := ⟨f.toContinuousMap, ‖f‖, fun x ↦
    (f.norm_coe_le_norm x).trans (le_mul_of_one_le_right (norm_nonneg f) (by simp))⟩
  have hfin : IsFiniteMeasure π := by
    have h := (hπ (testMap E (b (.const E 1), 0, 0))).1
    simpa [testMap, b, integrable_const_iff] using h
  have hfst : π.fst = μ := ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ by
    rw [Measure.fst, integral_map (by fun_prop) (by fun_prop)]
    simpa [b] using key (b f, 0, 0)
  have hsnd : π.snd = ν := ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ by
    rw [Measure.snd, integral_map (by fun_prop) (by fun_prop)]
    simpa [b] using key (0, b f, 0)
  refine ⟨π, ⟨?_⟩, hfst, hsnd, fun h ↦ by simpa using key (0, 0, h)⟩
  rw [← Measure.fst_univ, hfst, measure_univ]

end Coupling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The hard direction of Strassen's theorem.** If `μ ≤cx ν` on a finite-dimensional space and
both laws have a first moment, then some Markov kernel moves `μ` to `ν` and keeps the barycentre of
`μ`-almost every point. -/
theorem ConvexOrder.exists_martingaleKernel {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν)
    (h : ConvexOrder μ ν) :
    ∃ κ : Kernel E E, IsMarkovKernel κ ∧ κ ∘ₘ μ = ν ∧
      ∀ᵐ x ∂μ, Integrable id (κ x) ∧ ∫ y, y ∂(κ x) = x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨π, hπ, rfl, rfl, hmart⟩ := h.exists_coupling hμ.norm hν.norm
  have hdis : π.fst ⊗ₘ π.condKernel = π := π.disintegrate π.condKernel
  have hsnd : Integrable (fun z : E × E ↦ z.2) π := hν.comp_measurable measurable_snd
  have hsnd' : Integrable (fun z : E × E ↦ z.2) (π.fst ⊗ₘ π.condKernel) := by rwa [hdis]
  have hκ := (Measure.integrable_compProd_iff hsnd'.aestronglyMeasurable).1 hsnd'
  have hbar : Integrable (fun x ↦ ∫ y, y ∂(π.condKernel x)) π.fst :=
    Integrable.integral_compProd hsnd'
  refine ⟨π.condKernel, inferInstance, ?_, ?_⟩
  · rw [← Measure.snd_compProd, hdis]
  have hzero : ∀ᵐ x ∂π.fst, ∫ y, y ∂(π.condKernel x) - x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hbar.sub hμ).locallyIntegrable
      fun c hc hcs ↦ ?_
    obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous hc.continuous
    have hcm : AEStronglyMeasurable c π.fst := hc.continuous.measurable.aestronglyMeasurable
    have hfst : Integrable (fun z : E × E ↦ z.1) π := hμ.comp_measurable measurable_fst
    have hdiff : Integrable (fun z : E × E ↦ c z.1 • (z.2 - z.1)) π :=
      (hsnd.sub hfst).bdd_smul C (hcm.comp_measurable measurable_fst) (ae_of_all _ fun z ↦ hC z.1)
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun l ↦ ?_
    let b : E →ᵇ StrongDual ℝ E := .ofNormedAddCommGroup (fun x ↦ c x • l)
      (hc.continuous.smul continuous_const) (C * ‖l‖) fun x ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg l)
    have h0 : ∫ z, c z.1 • (z.2 - z.1) ∂π
        = ∫ x, c x • (∫ y, y ∂(π.condKernel x) - x) ∂π.fst := by
      conv_lhs => rw [← hdis]
      rw [Measure.integral_compProd (by rwa [hdis])]
      refine integral_congr_ae (hκ.1.mono fun x hx ↦ ?_)
      simp [integral_smul, integral_sub hx (integrable_const x)]
    rw [← h0, ← l.integral_comp_comm hdiff, ← hmart b]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [b])
  filter_upwards [hκ.1, hzero] with x hx hx'
  exact ⟨hx, sub_eq_zero.1 hx'⟩

/-- **Moving each point to a law with that barycentre raises the law in convex order**: Jensen's
inequality for `κ x`, integrated over `μ`. -/
theorem ConvexOrder.of_martingaleKernel {μ : Measure E} [IsProbabilityMeasure μ]
    {κ : Kernel E E} [IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂μ, Integrable id (κ x) ∧ ∫ y, y ∂(κ x) = x) : ConvexOrder μ (κ ∘ₘ μ) := by
  intro φ hφ hφμ hφν
  rw [← Measure.snd_compProd] at hφν ⊢
  have hF : Integrable (fun z : E × E ↦ φ z.2) (μ ⊗ₘ κ) := hφν.comp_measurable measurable_snd
  rw [Measure.snd, integral_map measurable_snd.aemeasurable hφν.1, Measure.integral_compProd hF]
  refine integral_mono_ae hφμ hF.integral_compProd ?_
  filter_upwards [hκ, ((Measure.integrable_compProd_iff hF.1).1 hF).1] with x ⟨hx, hbar⟩ hφx
  have := ConvexOrder.dirac_integral_le (κ x) hx hφ (integrable_dirac (by simp)) hφx
  rwa [integral_dirac, hbar] at this

/-- **Strassen's theorem.** Two laws with a first moment on a finite-dimensional space are in convex
order if and only if some Markov kernel moves the first to the second and keeps the barycentre of
almost every point. -/
theorem convexOrder_iff_exists_martingaleKernel {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν) :
    ConvexOrder μ ν ↔ ∃ κ : Kernel E E, IsMarkovKernel κ ∧ κ ∘ₘ μ = ν ∧
      ∀ᵐ x ∂μ, Integrable id (κ x) ∧ ∫ y, y ∂(κ x) = x :=
  ⟨ConvexOrder.exists_martingaleKernel hμ hν, fun ⟨_, _, h, hκ⟩ ↦ h ▸ .of_martingaleKernel hκ⟩

end MathFinLib
