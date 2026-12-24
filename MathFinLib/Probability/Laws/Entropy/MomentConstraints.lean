/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Laws.Entropy.Projection
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Laws of least entropy under moment constraints

Let `u i`, `i ∈ ι`, be real functions on a probability space with law `R`. For a set `s` of indices
the *moment laws* are the probabilities that integrate each `u i`, `i ∈ s`, to zero. They form a
convex set. If the `u i` have all exponential moments under `R`, the set is closed under `L¹(R)`
convergence of densities with bounded entropies, although the `u i` may be unbounded, so it contains
exactly one law of least entropy with respect to `R` when it contains a law of finite entropy.

**Finitely many constraints.** The law of least entropy is an exponential law if, and only if, some
moment law of finite entropy has the null sets of `R`. Its density is then `exp φ`, where `φ` is a
constant `d` plus a linear combination of the `u i`, at every point and not only up to null sets,
and `d` is its entropy. The coefficients minimise the exponential moment `∫ exp (∑ c i u i) ∂R`. The
minimum is attained also if the `u i` are linearly dependent, and the first-order condition says
that the law satisfies the constraints. Since `φ` has the same expectation `d` under every moment
law, the entropies add up: `H(Q | R) = H(Q | R.tilted φ) + d` for every moment law `Q`, in `[0, ∞]`.

**Attainment.** The bound on the coefficients comes from the entropy. A function `g` in the span of
the `u i` has mean zero under the moment law `Q`, so its `L¹(Q)` norm is twice the mean of its
negative part, and that is at most `H(Q | R)` plus the logarithm of an exponential moment under `R`.
A combination of the `u i` may vanish almost surely, and then the coefficients are not bounded. One
minimises on a complement of the kernel of the map to `L¹(Q)`, which is the kernel of the map to
the classes modulo `R` because `Q` has the null sets of `R`. If `Q` is only absolutely continuous
with respect to `R` the minimum need not be attained: a combination may vanish `Q`-almost surely and
be positive elsewhere. The hedging problem with an exponential utility is this statement with
prices and a liability, see `exists_isMinOn_entropicHedge`.

**Infinitely many constraints.** Let the finite sets `s 0 ⊆ s 1 ⊆ …` exhaust `ι`, and let some
moment law for all the constraints have finite entropy and the null sets of `R`. Then the law `Q` of
least entropy is the limit of the exponential laws with densities `exp (φ n)` fitted to `s n`:

* the entropies `d n` of the fitted laws increase to `H(Q | R)`;
* `∫ |exp (φ n) - dQ/dR| ∂R ≤ 2 √(H(Q | R) - d n)`, so the densities converge in `L¹(R)`;
* along a subsequence `φ n → log (dQ/dR)` almost surely, with a finite limit.

So `log (dQ/dR)` is an almost sure limit of finite linear combinations of the constraint functions.
This says nothing on the convergence of the coefficients. The first statement is the one with
content. The entropies `d n` are bounded and increase, and the entropy of the `n`-th fitted law with
respect to the `m`-th is `d n - d m`, so the densities are Cauchy. Their limit satisfies all
constraints, since bounded entropy controls the tails of the `u i`, and its entropy is at most
`lim d n`; so `H(Q | R) ≤ lim d n`.

## Main definitions

* `momentLaws u s`: the probabilities that integrate `u i` to zero for each `i ∈ s`.
* `IsEntropyFit R u s φ d`: `exp φ` is the density of a law in `momentLaws u s`, and `φ` is `d`
  plus a linear combination of the `u i` with `i ∈ s`.

## Main results

* `exists_forall_integral_exp_sub_le`: the exponential moment of `L - g` attains its minimum over
  `g` in a finite-dimensional space.
* `integrable_and_integral_tilted_eq_zero`: the first-order condition at such a minimum.
* `convex_momentLaws`, `isEntropyClosed_momentLaws`: the two properties of the set of moment laws.
* `existsUnique_isMinEntropy_momentLaws`: the moment law of least entropy.
* `exists_isEntropyFit_iff`: existence of the fitted exponential law.
* `IsEntropyFit.klDiv_tilted`: the entropy of the fitted law is `d`.
* `IsEntropyFit.klDiv_add_klDiv`: the Pythagorean identity.
* `IsEntropyFit.isMinEntropy`: the fitted law has the least entropy.
* `tendsto_toReal_klDiv_of_isEntropyFit`, `tendsto_integral_abs_exp_sub_rnDeriv`,
  `exists_strictMono_tendsto_llr`: the three limits above.
* `exists_isEntropyFit_tendsto`: all of this together, from one equivalent law of finite entropy.
* `IsMinEntropy.exists_tendsto_llr`: the last limit for a sequence of constraint functions that are
  dominated by one weight, in the form used for calibration.

## References

* [I. Csiszár, *I-divergence geometry of probability distributions and minimization
  problems*][Csiszar1975]

## Tags

maximum entropy, exponential family, moment constraint, relative entropy, entropy projection,
Pythagorean identity, Schrödinger problem, MSC 94A17, MSC 60E15
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory InformationTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {R Q : Measure Ω} {u : ι → Ω → ℝ}

/-! ### Exponential moments over a finite-dimensional space -/

/-- Let `F` be continuous on a finite-dimensional space, let `F x` depend on `T x` only, and let
`T` be bounded on the sublevel set of `F` through the origin. Then `F` attains its minimum. The map
`T` need not be injective: one minimises on a complement of its kernel. -/
theorem exists_forall_le_of_bounded_map {E V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : E →ₗ[ℝ] V) {F : E → ℝ} (hF : Continuous F) (hT : ∀ x y, T x = T y → F x = F y) {K : ℝ}
    (hK : ∀ x, F x ≤ F 0 → ‖T x‖ ≤ K) : ∃ x, ∀ y, F x ≤ F y := by
  obtain ⟨S, hS⟩ := (LinearMap.ker T).exists_isCompl
  have hker : LinearMap.ker (T.domRestrict S) = ⊥ :=
    LinearMap.ker_eq_bot.2 (LinearMap.injective_domRestrict_iff.2 hS.disjoint.symm)
  obtain ⟨C, -, hC⟩ := (T.domRestrict S).exists_antilipschitzWith hker
  have hbig : ∀ᶠ x : S in cocompact S, F ((0 : S) : E) ≤ F x := by
    rw [← Metric.cobounded_eq_cocompact]
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (C * K)] with x hx
    by_contra! hlt
    have h1 := hK x (by simpa using hlt.le)
    have h2 := hC.le_mul_dist x 0
    rw [map_zero, dist_zero_right, dist_zero_right] at h2
    exact absurd (h2.trans (mul_le_mul_of_nonneg_left h1 C.2)) hx.not_ge
  obtain ⟨x, hx⟩ := (hF.comp continuous_subtype_val).exists_forall_le' (0 : S) hbig
  refine ⟨x, fun y ↦ ?_⟩
  obtain ⟨k, hk, s, hs, rfl⟩ := Submodule.mem_sup.1 (hS.sup_eq_top ▸ Submodule.mem_top (x := y))
  rw [hT (k + s) s (by rw [map_add, LinearMap.mem_ker.1 hk, zero_add])]
  exact hx ⟨s, hs⟩

section Attainment

variable {G : Submodule ℝ (Ω → ℝ)} {L : Ω → ℝ}

/-- **The exponential moment of `L - g` bounds `g` in `L¹(Q)`**, for a function `g` with mean zero
under a law `Q` of finite entropy. -/
theorem integral_abs_le_of_integrable_exp_sub [IsProbabilityMeasure R]
    [IsProbabilityMeasure Q] {g : Ω → ℝ} (hg : Integrable (fun ω ↦ exp (L ω - g ω)) R)
    (hQ : klDiv Q R ≠ ∞) (hgQ : Integrable g Q) (hg0 : ∫ ω, g ω ∂Q = 0) (hL : Integrable L Q) :
    ∫ ω, |g ω| ∂Q ≤ 2 * ((klDiv Q R).toReal + log (1 + ∫ ω, exp (L ω - g ω) ∂R) +
      ∫ ω, |L ω| ∂Q) := by
  have hi := integrable_max_zero_of_klDiv_ne_top hQ hg
  have hpt (ω : Ω) : |g ω| ≤ g ω + 2 * (max (L ω - g ω) 0 + |L ω|) := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self (L ω), neg_abs_le (L ω), le_max_left (L ω - g ω) 0,
      le_max_right (L ω - g ω) 0]
  have hi' := (hi.add hL.abs).const_mul 2
  refine (integral_mono hgQ.abs (hgQ.add hi') hpt).trans ?_
  rw [integral_add' hgQ hi', hg0, zero_add, integral_const_mul, integral_add' hi hL.abs]
  gcongr
  exact integral_max_zero_le_toReal_klDiv_add_log hQ hg

/-- **The exponential moment of `L - g` attains its minimum over a finite-dimensional space of
functions `g`.** All these moments are finite, and some law `Q` of finite entropy with the null sets
of `R` integrates `L` and integrates each `g` to zero. Different functions `g` may agree almost
surely, so the minimiser need not be unique. -/
theorem exists_forall_integral_exp_sub_le [IsProbabilityMeasure R] [IsProbabilityMeasure Q]
    [FiniteDimensional ℝ G] (hexp : ∀ g ∈ G, Integrable (fun ω ↦ exp (L ω - g ω)) R)
    (hQ : klDiv Q R ≠ ∞) (hRQ : R ≪ Q) (hL : Integrable L Q)
    (hG : ∀ g ∈ G, Integrable g Q ∧ ∫ ω, g ω ∂Q = 0) :
    ∃ g ∈ G, ∀ k ∈ G, ∫ ω, exp (L ω - g ω) ∂R ≤ ∫ ω, exp (L ω - k ω) ∂R := by
  -- coordinates on `G`, and the functions as elements of `L¹(Q)`
  let e := (Module.finBasis ℝ G).equivFun.symm
  let A (x : Fin (Module.finrank ℝ G) → ℝ) : Ω → ℝ := e x
  have hA (x) : A x ∈ G := (e x).2
  have hAi (x) : Integrable (A x) Q := (hG _ (hA x)).1
  let T : (Fin (Module.finrank ℝ G) → ℝ) →ₗ[ℝ] Ω →₁[Q] ℝ :=
    { toFun x := (hAi x).toL1
      map_add' x y := by
        rw [← Integrable.toL1_add]; congr 1; simp [A]
      map_smul' c x := by
        rw [RingHom.id_apply, ← Integrable.toL1_smul']; congr 1; simp [A] }
  let F (x : Fin (Module.finrank ℝ G) → ℝ) : ℝ := ∫ ω, exp (L ω - A x ω) ∂R
  have hconv : ConvexOn ℝ univ F := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [F, smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hexp _ (hA x)).const_mul a) ((hexp _ (hA y)).const_mul b)]
    refine integral_mono (hexp _ (hA _))
      (((hexp _ (hA x)).const_mul a).add ((hexp _ (hA y)).const_mul b)) fun ω ↦ ?_
    have h := convexOn_exp.2 (mem_univ (L ω - A x ω)) (mem_univ (L ω - A y ω)) ha hb hab
    refine le_trans (le_of_eq ?_) h
    have h1 : A (a • x + b • y) ω = a * A x ω + b * A y ω := by simp [A]
    simp only [h1, smul_eq_mul]
    congr 1
    linear_combination -(L ω) * hab
  obtain ⟨x, hx⟩ := exists_forall_le_of_bounded_map T hconv.locallyLipschitz.continuous
    (fun x y hxy ↦ integral_congr_ae <| by
      filter_upwards [hRQ.ae_le ((Integrable.toL1_eq_toL1_iff _ _ (hAi x) (hAi y)).1 hxy)] with ω hω
      rw [hω])
    (K := 2 * ((klDiv Q R).toReal + log (1 + F 0) + ∫ ω, |L ω| ∂Q)) fun x hx ↦ by
      have h := integral_abs_le_of_integrable_exp_sub (hexp _ (hA x)) hQ (hAi x)
        (hG _ (hA x)).2 hL
      have h0 : 0 < F x := integral_exp_pos (hexp _ (hA x))
      calc ‖T x‖ = ∫ ω, |A x ω| ∂Q := L1.norm_of_fun_eq_integral_norm (hAi x)
        _ ≤ _ := h
        _ ≤ _ := by gcongr
  exact ⟨A x, hA x, fun k hk ↦ by simpa [F, A] using hx (e.symm ⟨k, hk⟩)⟩

/-- **The first-order condition.** If the exponential moment of `f + t k` is smallest at `t = 0`,
the tilted law `R.tilted f` integrates `k` to zero. The moments need to be finite only for small
`t`, on both sides of `0`. -/
theorem integrable_and_integral_tilted_eq_zero [NeZero R] {f k : Ω → ℝ}
    (hf : Integrable (fun ω ↦ exp (f ω)) R) (hi : 0 ∈ interior (integrableExpSet k (R.tilted f)))
    (hmin : ∀ t : ℝ, Integrable (fun ω ↦ exp (f ω + t * k ω)) R →
      ∫ ω, exp (f ω) ∂R ≤ ∫ ω, exp (f ω + t * k ω) ∂R) :
    Integrable k (R.tilted f) ∧ ∫ ω, k ω ∂(R.tilted f) = 0 := by
  have := isProbabilityMeasure_tilted hf
  refine ⟨integrable_of_mem_interior_integrableExpSet hi, ?_⟩
  have hloc : IsLocalMin (mgf k (R.tilted f)) 0 := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hi] with t ht
    have h := (integrable_tilted_iff hf fun ω ↦ exp (t * k ω)).1 ht
    simp only [smul_eq_mul, ← exp_add] at h
    rw [mgf_zero, mgf, integral_exp_tilted]
    exact (one_le_div (integral_exp_pos hf)).2 (hmin t h)
  rw [← deriv_mgf_zero hi]
  exact hloc.deriv_eq_zero

end Attainment

/-- Linear combinations of functions with all exponential moments have all exponential moments. -/
theorem integrable_exp_mul_of_mem_span [IsFiniteMeasure R] {S : Set (Ω → ℝ)}
    (h : ∀ f ∈ S, ∀ t : ℝ, Integrable (fun ω ↦ exp (t * f ω)) R) {g : Ω → ℝ}
    (hg : g ∈ Submodule.span ℝ S) (t : ℝ) : Integrable (fun ω ↦ exp (t * g ω)) R := by
  induction hg using Submodule.span_induction generalizing t with
  | mem f hf => exact h f hf t
  | zero => simp
  | smul a f _ hf => simpa [mul_assoc] using hf (t * a)
  | add f g _ _ hf hg =>
    have hm (f : Ω → ℝ) (hf : ∀ t : ℝ, Integrable (fun ω ↦ exp (t * f ω)) R) : AEMeasurable f R :=
      aemeasurable_of_aemeasurable_exp (by simpa using (hf 1).aemeasurable)
    have := hm f hf
    have := hm g hg
    refine ((hf (2 * t)).add (hg (2 * t))).mono'
      (by fun_prop : AEMeasurable _ R).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [norm_of_nonneg (exp_pos _).le, Pi.add_apply, Pi.add_apply, mul_add, exp_add,
      mul_assoc 2, mul_assoc 2, two_mul, two_mul, exp_add, exp_add]
    nlinarith [sq_nonneg (exp (t * f ω) - exp (t * g ω)), exp_pos (t * f ω), exp_pos (t * g ω)]

/-- A function that grows at most linearly in a weight with all exponential moments has all
exponential moments. -/
theorem integrable_exp_mul_of_abs_le_weight {W f : Ω → ℝ} {C : ℝ}
    (hW : ∀ t : ℝ, Integrable (fun ω ↦ exp (t * W ω)) R) (hf : AEMeasurable f R)
    (hC : ∀ᵐ ω ∂R, |f ω| ≤ C * (1 + |W ω|)) (t : ℝ) : Integrable (fun ω ↦ exp (t * f ω)) R := by
  have habs : Integrable (fun ω ↦ exp (|t| * C) * exp (|t| * C * |W ω|)) R :=
    (integrable_exp_mul_abs (hW _) (hW _)).const_mul _
  refine habs.mono' (by fun_prop : AEMeasurable _ R).aestronglyMeasurable (hC.mono fun ω hω ↦ ?_)
  rw [norm_of_nonneg (exp_pos _).le, ← exp_add]
  gcongr
  calc t * f ω ≤ |t| * |f ω| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ |t| * (C * (1 + |W ω|)) := by gcongr
    _ = |t| * C + |t| * C * |W ω| := by ring

/-! ### Laws with prescribed moments -/

/-- The probability laws that integrate each constraint function `u i`, `i ∈ s`, to zero. -/
def momentLaws (u : ι → Ω → ℝ) (s : Set ι) : Set (Measure Ω) :=
  {Q | IsProbabilityMeasure Q ∧ ∀ i ∈ s, Integrable (u i) Q ∧ ∫ ω, u i ω ∂Q = 0}

/-- More constraints leave fewer laws. -/
theorem momentLaws_anti {s t : Set ι} (h : s ⊆ t) : momentLaws u t ⊆ momentLaws u s :=
  fun _ hQ ↦ ⟨hQ.1, fun i hi ↦ hQ.2 i (h hi)⟩

/-- If the constraint functions grow at most linearly in a weight `W`, a law that integrates `W`
integrates them all, and it is a moment law as soon as their integrals vanish. -/
theorem mem_momentLaws_of_abs_le_weight [IsProbabilityMeasure Q] {W : Ω → ℝ} {C : ι → ℝ} {s : Set ι}
    (hu : ∀ i ∈ s, AEStronglyMeasurable (u i) Q)
    (hC : ∀ i ∈ s, ∀ᵐ ω ∂Q, |u i ω| ≤ C i * (1 + |W ω|))
    (hW : Integrable W Q) (h0 : ∀ i ∈ s, ∫ ω, u i ω ∂Q = 0) : Q ∈ momentLaws u s :=
  ⟨inferInstance, fun i hi ↦
    ⟨(((integrable_const 1).add hW.abs).const_mul (C i)).mono' (hu i hi) (hC i hi), h0 i hi⟩⟩

/-- The set of moment laws is convex. -/
theorem convex_momentLaws (u : ι → Ω → ℝ) (s : Set ι) : Convex ℝ≥0∞ (momentLaws u s) := by
  intro Q₁ h₁ Q₂ h₂ a b _ _ hab
  have ha : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  have hb : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  have := h₁.1
  have := h₂.1
  refine ⟨⟨by simpa using hab⟩, fun i hi ↦ ?_⟩
  have hi₁ := (h₁.2 i hi).1.smul_measure ha
  have hi₂ := (h₂.2 i hi).1.smul_measure hb
  refine ⟨hi₁.add_measure hi₂, ?_⟩
  rw [integral_add_measure hi₁ hi₂, integral_smul_measure, integral_smul_measure, (h₁.2 i hi).2,
    (h₂.2 i hi).2, smul_zero, smul_zero, add_zero]

/-- **Moment constraints pass to the limit.** Let the densities of laws of bounded entropy converge
in `L¹(R)`, and let each constraint hold from some index on. If the constraint functions have all
exponential moments under `R`, the limit satisfies the constraints. -/
theorem mem_momentLaws_of_tendsto [IsProbabilityMeasure R] [IsProbabilityMeasure Q] {s : Set ι}
    (hexp : ∀ i ∈ s, ∀ t : ℝ, Integrable (fun ω ↦ exp (t * u i ω)) R)
    {Qs : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (Qs n)] {K : ℝ≥0∞} (hQ : Q ≪ R) (hK : K ≠ ∞)
    (hQs : ∀ n, klDiv (Qs n) R ≤ K)
    (hlim : Tendsto (fun n ↦ ∫ ω, |((Qs n).rnDeriv R ω).toReal - (Q.rnDeriv R ω).toReal| ∂R)
      atTop (𝓝 0)) (h0 : ∀ i ∈ s, ∀ᶠ n in atTop, ∫ ω, u i ω ∂(Qs n) = 0) : Q ∈ momentLaws u s := by
  have hQR : klDiv Q R ≠ ∞ := ne_top_of_le_ne_top hK <| (klDiv_le_liminf_left hQ hlim).trans
    ((liminf_le_liminf (Eventually.of_forall hQs)).trans_eq (liminf_const K))
  refine ⟨inferInstance, fun i hi ↦ ⟨integrable_of_klDiv_ne_top_of_exp hQR
    (by simpa using hexp i hi 1) (by simpa using hexp i hi (-1)), ?_⟩⟩
  exact tendsto_nhds_unique (tendsto_integral_of_klDiv_le hQ hK hQs hlim (hexp i hi))
    (tendsto_const_nhds.congr' ((h0 i hi).mono fun _ hn ↦ hn.symm))

/-- The set of moment laws is entropy closed if the constraint functions have all exponential
moments. -/
theorem isEntropyClosed_momentLaws [IsProbabilityMeasure R] {s : Set ι}
    (hexp : ∀ i ∈ s, ∀ t : ℝ, Integrable (fun ω ↦ exp (t * u i ω)) R) :
    IsEntropyClosed R (momentLaws u s) := by
  intro Qs Q K hK hQs hQsK _ hQ hlim
  have (n : ℕ) : IsProbabilityMeasure (Qs n) := (hQs n).1
  exact mem_momentLaws_of_tendsto hexp hQ hK hQsK hlim
    fun i hi ↦ Eventually.of_forall fun n ↦ ((hQs n).2 i hi).2

/-- **The moment law of least entropy** exists and is unique, for any set of constraint functions
with all exponential moments, as soon as some moment law has finite entropy. -/
theorem existsUnique_isMinEntropy_momentLaws [IsProbabilityMeasure R] {s : Set ι}
    (hexp : ∀ i ∈ s, ∀ t : ℝ, Integrable (fun ω ↦ exp (t * u i ω)) R)
    (hfin : ∃ Q ∈ momentLaws u s, klDiv Q R ≠ ∞) : ∃! Q, IsMinEntropy (momentLaws u s) R Q :=
  existsUnique_isMinEntropy_of_isEntropyClosed (fun _ hQ ↦ hQ.1) (convex_momentLaws u s)
    (isEntropyClosed_momentLaws hexp) hfin

/-- A moment law integrates every linear combination of the constraint functions to zero. -/
theorem integrable_and_integral_eq_zero_of_mem_span {s : Set ι} (hQ : Q ∈ momentLaws u s)
    {g : Ω → ℝ} (hg : g ∈ Submodule.span ℝ (u '' s)) : Integrable g Q ∧ ∫ ω, g ω ∂Q = 0 := by
  induction hg using Submodule.span_induction with
  | mem f hf => obtain ⟨i, hi, rfl⟩ := hf; exact hQ.2 i hi
  | zero => exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  | add f g _ _ hf hg =>
    exact ⟨hf.1.add hg.1, by rw [integral_add' hf.1 hg.1, hf.2, hg.2, add_zero]⟩
  | smul a f _ hf =>
    exact ⟨hf.1.smul a, by simp only [Pi.smul_apply]; rw [integral_smul, hf.2, smul_zero]⟩

/-! ### The fitted exponential law -/

variable {s t : Finset ι} {φ ψ : Ω → ℝ} {d e : ℝ}

/-- `φ` is the logarithm of the density with respect to `R` of a law that satisfies the constraints
`u i`, `i ∈ s`, and it is the constant `d` plus a linear combination of these `u i`, at every
point. The law is `R.tilted φ`. -/
structure IsEntropyFit (R : Measure Ω) (u : ι → Ω → ℝ) (s : Finset ι) (φ : Ω → ℝ) (d : ℝ) :
    Prop where
  exists_eq_sum : ∃ c : ι → ℝ, ∀ ω, φ ω = d + ∑ i ∈ s, c i * u i ω
  integral_exp : ∫ ω, exp (φ ω) ∂R = 1
  tilted_mem : R.tilted φ ∈ momentLaws u s

/-- **Existence of the fitted exponential law.** Let the constraint functions have all exponential
moments under `R`, and let some law that satisfies the constraints have finite entropy with respect
to `R` and the null sets of `R`. No linear independence is assumed. -/
theorem exists_isEntropyFit [IsProbabilityMeasure R]
    (hexp : ∀ i ∈ s, ∀ t : ℝ, Integrable (fun ω ↦ exp (t * u i ω)) R)
    (hQ : Q ∈ momentLaws u s) (hQR : klDiv Q R ≠ ∞) (hRQ : R ≪ Q) :
    ∃ φ d, IsEntropyFit R u s φ d := by
  have := hQ.1
  set G := Submodule.span ℝ (u '' s)
  have : FiniteDimensional ℝ G := FiniteDimensional.span_of_finite ℝ (s.finite_toSet.image u)
  have hG (g) (hg : g ∈ G) (t : ℝ) : Integrable (fun ω ↦ exp (t * g ω)) R :=
    integrable_exp_mul_of_mem_span (by rintro _ ⟨i, hi, rfl⟩; exact hexp i hi) hg t
  obtain ⟨g, hg, hmin⟩ := exists_forall_integral_exp_sub_le (L := 0) (G := G)
    (fun g hg ↦ by simpa using hG g hg (-1)) hQR hRQ (integrable_zero _ _ _)
    fun g hg ↦ integrable_and_integral_eq_zero_of_mem_span hQ hg
  simp only [Pi.zero_apply, zero_sub] at hmin
  have hint : Integrable (fun ω ↦ exp (-g ω)) R := by simpa using hG g hg (-1)
  have hpos := integral_exp_pos hint
  have hfoc (k) (hk : k ∈ G) :
      Integrable k (R.tilted fun ω ↦ -g ω) ∧ ∫ ω, k ω ∂(R.tilted fun ω ↦ -g ω) = 0 := by
    have hadd (t : ℝ) : (fun ω ↦ exp (-g ω + t * k ω)) = fun ω ↦ exp (-(g - t • k) ω) := by
      ext ω; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; congr 1; ring
    have hmem (t : ℝ) : g - t • k ∈ G := G.sub_mem hg (G.smul_mem t hk)
    refine integrable_and_integral_tilted_eq_zero hint ?_ fun t _ ↦ ?_
    · rw [eq_univ_of_forall (s := integrableExpSet k _) fun t ↦
        (integrable_tilted_iff hint _).2 ?_, interior_univ]
      · exact mem_univ 0
      · simp only [smul_eq_mul, ← exp_add, hadd]
        simpa using hG _ (hmem t) (-1)
    · rw [hadd]
      exact hmin _ (hmem t)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).1 hg
  set d := -log (∫ ω, exp (-g ω) ∂R) with hd
  have hexpd (ω : Ω) : exp (d + -g ω) = (∫ ω, exp (-g ω) ∂R)⁻¹ * exp (-g ω) := by
    rw [exp_add, hd, exp_neg, exp_log hpos]
  have htilt : R.tilted (fun ω ↦ d + -g ω) = R.tilted fun ω ↦ -g ω := by
    rw [Measure.tilted, Measure.tilted]
    simp_rw [hexpd, integral_const_mul, inv_mul_cancel₀ hpos.ne', div_one, inv_mul_eq_div]
  refine ⟨fun ω ↦ d + -g ω, d, ⟨fun i ↦ -c i, fun ω ↦ ?_⟩, ?_, ?_⟩
  · simp [← hc, Finset.sum_apply]
  · simp_rw [hexpd, integral_const_mul, inv_mul_cancel₀ hpos.ne']
  · rw [htilt]
    exact ⟨isProbabilityMeasure_tilted hint, fun i hi ↦
      hfoc _ (Submodule.subset_span (mem_image_of_mem u hi))⟩

namespace IsEntropyFit

/-- The function `exp φ` is integrable: its integral is one. -/
lemma integrable_exp (h : IsEntropyFit R u s φ d) : Integrable (fun ω ↦ exp (φ ω)) R :=
  integrable_of_integral_eq_one h.integral_exp

/-- The fitted law has density `exp φ`. -/
lemma tilted_eq_withDensity (h : IsEntropyFit R u s φ d) :
    R.tilted φ = R.withDensity fun ω ↦ ENNReal.ofReal (exp (φ ω)) := by
  simp [Measure.tilted, h.integral_exp]

/-- The density of the fitted law with respect to `R`, as a derivative, is `exp φ` almost surely. -/
lemma toReal_rnDeriv [IsProbabilityMeasure R] (h : IsEntropyFit R u s φ d) :
    (fun ω ↦ ((R.tilted φ).rnDeriv R ω).toReal) =ᵐ[R] fun ω ↦ exp (φ ω) := by
  filter_upwards [rnDeriv_tilted_left_self (μ := R)
    (aemeasurable_of_aemeasurable_exp h.integrable_exp.aemeasurable)] with ω hω
  rw [hω, h.integral_exp, div_one, ENNReal.toReal_ofReal (exp_pos _).le]

/-- **The log-density has the same mean under every law that satisfies the constraints.** -/
theorem integrable_and_integral_eq (h : IsEntropyFit R u s φ d) (hQ : Q ∈ momentLaws u s) :
    Integrable φ Q ∧ ∫ ω, φ ω ∂Q = d := by
  have := hQ.1
  obtain ⟨c, hc⟩ := h.exists_eq_sum
  have hi : ∀ i ∈ s, Integrable (fun ω ↦ c i * u i ω) Q := fun i hi ↦ (hQ.2 i hi).1.const_mul _
  rw [funext hc]
  refine ⟨(integrable_const d).add (integrable_finsetSum s hi), ?_⟩
  rw [integral_add (integrable_const d) (integrable_finsetSum s hi), integral_const, probReal_univ,
    one_smul, integral_finsetSum s hi, Finset.sum_eq_zero fun i hi ↦ ?_, add_zero]
  rw [integral_const_mul, (hQ.2 i hi).2, mul_zero]

private lemma llr_tilted_ae_eq [IsProbabilityMeasure R] [IsProbabilityMeasure Q]
    (h : IsEntropyFit R u s φ d) (hQR : Q ≪ R) :
    llr Q (R.tilted φ) =ᵐ[Q] fun ω ↦ llr Q R ω - φ ω := by
  filter_upwards [llr_tilted_right hQR h.integrable_exp] with ω hω
  rw [hω, h.integral_exp, log_one]
  ring

private lemma klDiv_tilted_self [IsProbabilityMeasure R] (h : IsEntropyFit R u s φ d) :
    klDiv (R.tilted φ) R = ENNReal.ofReal d ∧ 0 ≤ d := by
  have := h.tilted_mem.1
  have hac := tilted_absolutelyContinuous R φ
  have hllr : llr (R.tilted φ) R =ᵐ[R.tilted φ] φ := by
    filter_upwards [hac.ae_le h.toReal_rnDeriv] with ω hω
    rw [llr, hω, log_exp]
  obtain ⟨hi, hd⟩ := h.integrable_and_integral_eq h.tilted_mem
  have hi' := (integrable_congr hllr).2 hi
  have h0 := integral_llr_add_sub_measure_univ_nonneg hac hi'
  rw [integral_congr_ae hllr, hd, probReal_univ, probReal_univ, add_sub_cancel_right] at h0
  refine ⟨?_, h0⟩
  rw [klDiv_of_ac_of_integrable hac hi', integral_congr_ae hllr, hd, probReal_univ, probReal_univ,
    add_sub_cancel_right]

/-- **The constant of the log-density is the entropy of the fitted law.** -/
theorem klDiv_tilted [IsProbabilityMeasure R] (h : IsEntropyFit R u s φ d) :
    klDiv (R.tilted φ) R = ENNReal.ofReal d :=
  h.klDiv_tilted_self.1

/-- The constant of the log-density is nonnegative. -/
theorem nonneg [IsProbabilityMeasure R] (h : IsEntropyFit R u s φ d) : 0 ≤ d :=
  h.klDiv_tilted_self.2

/-- **The Pythagorean identity**: `H(Q | R.tilted φ) + H(R.tilted φ | R) = H(Q | R)` for every law
`Q` that satisfies the constraints. Both sides may be infinite. -/
theorem klDiv_add_klDiv [IsProbabilityMeasure R] (h : IsEntropyFit R u s φ d)
    (hQ : Q ∈ momentLaws u s) :
    klDiv Q (R.tilted φ) + klDiv (R.tilted φ) R = klDiv Q R := by
  have := hQ.1
  have := h.tilted_mem.1
  obtain ⟨hi, hd⟩ := h.integrable_and_integral_eq hQ
  have hR := absolutelyContinuous_tilted h.integrable_exp
  by_cases hQR : Q ≪ R
  swap
  · rw [klDiv_of_not_ac hQR, klDiv_of_not_ac fun h1 ↦ hQR (h1.trans
      (tilted_absolutelyContinuous R φ)), top_add]
  have hllr := h.llr_tilted_ae_eq hQR
  by_cases hint : Integrable (llr Q R) Q
  swap
  · rw [klDiv_of_not_integrable hint, klDiv_of_not_integrable fun h1 ↦ hint ?_, top_add]
    exact (((integrable_congr hllr).1 h1).add hi).congr (ae_of_all _ fun ω ↦ sub_add_cancel _ _)
  have hint' := (integrable_congr hllr).2 (hint.sub hi)
  have h0 := integral_llr_add_sub_measure_univ_nonneg (hQR.trans hR) hint'
  rw [klDiv_of_ac_of_integrable hQR hint, klDiv_of_ac_of_integrable (hQR.trans hR) hint',
    h.klDiv_tilted]
  simp only [integral_congr_ae hllr, integral_sub hint hi, hd, probReal_univ,
    add_sub_cancel_right] at h0 ⊢
  rw [← ENNReal.ofReal_add h0 h.nonneg, sub_add_cancel]

/-- The entropy of a law that satisfies the constraints is at least `d`. -/
theorem le_klDiv [IsProbabilityMeasure R] (h : IsEntropyFit R u s φ d)
    (hQ : Q ∈ momentLaws u s) : ENNReal.ofReal d ≤ klDiv Q R := by
  rw [← h.klDiv_add_klDiv hQ, h.klDiv_tilted]
  exact le_add_self

/-- The fitted law is the moment law of least entropy. -/
theorem isMinEntropy [IsProbabilityMeasure R] (h : IsEntropyFit R u s φ d) :
    IsMinEntropy (momentLaws u s) R (R.tilted φ) :=
  ⟨h.tilted_mem, h.klDiv_tilted.trans_ne ENNReal.ofReal_ne_top,
    fun _ hQ ↦ h.klDiv_tilted.trans_le (h.le_klDiv hQ)⟩

/-- The Pythagorean identity in real numbers. -/
theorem toReal_klDiv_tilted_right [IsProbabilityMeasure R] (h : IsEntropyFit R u s φ d)
    (hQ : Q ∈ momentLaws u s) (hQR : klDiv Q R ≠ ∞) :
    (klDiv Q (R.tilted φ)).toReal = (klDiv Q R).toReal - d := by
  have h1 := h.klDiv_add_klDiv hQ
  have h2 : klDiv Q (R.tilted φ) ≠ ∞ := ne_top_of_le_ne_top hQR (h1 ▸ le_self_add)
  rw [← h1, h.klDiv_tilted, ENNReal.toReal_add h2 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal h.nonneg, add_sub_cancel_right]

/-- The distance in `L¹(R)` between the density of a moment law and the fitted density is bounded by
the difference of the entropies. -/
theorem integral_abs_exp_sub_rnDeriv_le [IsProbabilityMeasure R] (h : IsEntropyFit R u s φ d)
    (hQ : Q ∈ momentLaws u s) (hQR : klDiv Q R ≠ ∞) :
    ∫ ω, |exp (φ ω) - (Q.rnDeriv R ω).toReal| ∂R ≤ 2 * √((klDiv Q R).toReal - d) := by
  have := hQ.1
  have := h.tilted_mem.1
  rw [← h.toReal_klDiv_tilted_right hQ hQR]
  refine le_of_eq_of_le (integral_congr_ae ?_) (integral_abs_rnDeriv_sub_le (M := R)
    (ne_top_of_le_ne_top hQR (h.klDiv_add_klDiv hQ ▸ le_self_add)))
  filter_upwards [h.toReal_rnDeriv] with ω hω
  rw [hω, abs_sub_comm]

/-- **The entropy of one fitted law with respect to another**, fitted to fewer constraints, is the
difference of their entropies. -/
theorem klDiv_tilted_tilted_add [IsProbabilityMeasure R] (h : IsEntropyFit R u s φ d)
    (h' : IsEntropyFit R u t ψ e) (hst : s ⊆ t) :
    klDiv (R.tilted ψ) (R.tilted φ) + ENNReal.ofReal d = ENNReal.ofReal e := by
  rw [← h.klDiv_tilted, ← h'.klDiv_tilted]
  exact h.klDiv_add_klDiv (momentLaws_anti (Finset.coe_subset.2 hst) h'.tilted_mem)

/-- More constraints give more entropy. -/
theorem le_of_subset [IsProbabilityMeasure R] (h : IsEntropyFit R u s φ d)
    (h' : IsEntropyFit R u t ψ e) (hst : s ⊆ t) : d ≤ e :=
  (ENNReal.ofReal_le_ofReal_iff h'.nonneg).1
    (le_add_self.trans_eq (h.klDiv_tilted_tilted_add h' hst))

end IsEntropyFit

/-- **There is a fitted exponential law if and only if some moment law has finite entropy with
respect to `R` and the null sets of `R`.** -/
theorem exists_isEntropyFit_iff [IsProbabilityMeasure R]
    (hexp : ∀ i ∈ s, ∀ t : ℝ, Integrable (fun ω ↦ exp (t * u i ω)) R) :
    (∃ φ d, IsEntropyFit R u s φ d) ↔ ∃ Q ∈ momentLaws u s, klDiv Q R ≠ ∞ ∧ R ≪ Q := by
  refine ⟨fun ⟨φ, d, h⟩ ↦ ⟨R.tilted φ, h.tilted_mem, ?_, absolutelyContinuous_tilted
    h.integrable_exp⟩, fun ⟨Q, hQ, hfin, hRQ⟩ ↦ exists_isEntropyFit hexp hQ hfin hRQ⟩
  rw [h.klDiv_tilted]
  exact ENNReal.ofReal_ne_top

/-! ### Infinitely many constraints -/

section Exhaustion

variable [IsProbabilityMeasure R] {s : ℕ → Finset ι} {φ : ℕ → Ω → ℝ} {d : ℕ → ℝ}

/-- The entropies of the exponential laws fitted to more and more constraints increase. -/
theorem monotone_of_isEntropyFit (h : ∀ n, IsEntropyFit R u (s n) (φ n) (d n)) (hs : Monotone s) :
    Monotone d :=
  fun m n hmn ↦ (h m).le_of_subset (h n) (hs hmn)

/-- The densities of the fitted laws converge in `L¹(R)` to a law that satisfies all constraints and
has at most the limit entropy. -/
private lemma exists_mem_momentLaws_klDiv_le (h : ∀ n, IsEntropyFit R u (s n) (φ n) (d n))
    (hs : Monotone s) (hcov : ∀ i, ∃ n, i ∈ s n)
    (hexp : ∀ i, ∀ t : ℝ, Integrable (fun ω ↦ exp (t * u i ω)) R) {D : ℝ}
    (hD : Tendsto d atTop (𝓝 D)) :
    ∃ Q ∈ momentLaws u univ, klDiv Q R ≤ ENNReal.ofReal D := by
  have hprob (n : ℕ) : IsProbabilityMeasure (R.tilted (φ n)) := (h n).tilted_mem.1
  have hdD (n : ℕ) : d n ≤ D := (monotone_of_isEntropyFit h hs).ge_of_tendsto hD n
  have hdist {m n : ℕ} (hmn : m ≤ n) :
      ∫ ω, |((R.tilted (φ m)).rnDeriv R ω).toReal - ((R.tilted (φ n)).rnDeriv R ω).toReal| ∂R ≤
        2 * √(D - d m) := by
    have h1 := (h m).integral_abs_exp_sub_rnDeriv_le
      (momentLaws_anti (Finset.coe_subset.2 (hs hmn)) (h n).tilted_mem)
      (by rw [(h n).klDiv_tilted]; exact ENNReal.ofReal_ne_top)
    rw [(h n).klDiv_tilted, ENNReal.toReal_ofReal (h n).nonneg] at h1
    refine (le_of_eq (integral_congr_ae ?_)).trans (h1.trans (by gcongr; exact hdD n))
    filter_upwards [(h m).toReal_rnDeriv] with ω hω
    rw [hω]
  obtain ⟨Q, hQ, hQR, hlim⟩ := exists_tendsto_integral_abs_rnDeriv_sub
    (Q := fun n ↦ R.tilted (φ n)) (M := R) (fun n ↦ tilted_absolutelyContinuous R (φ n)) <| by
      have h1 : Tendsto (fun n ↦ 2 * √(D - d n)) atTop (𝓝 0) := by
        simpa using ((hD.const_sub D).sqrt).const_mul 2
      have h2 : Tendsto (fun p : ℕ × ℕ ↦ 2 * √(D - d p.1) + 2 * √(D - d p.2)) atTop (𝓝 0) := by
        rw [← prod_atTop_atTop_eq]
        simpa using (h1.comp tendsto_fst).add (h1.comp tendsto_snd)
      refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun p ↦ ?_) h2
      rcases le_total p.1 p.2 with hp | hp
      · exact (hdist hp).trans (le_add_of_nonneg_right (by positivity))
      · simp only [abs_sub_comm ((R.tilted (φ p.1)).rnDeriv R _).toReal]
        exact (hdist hp).trans (le_add_of_nonneg_left (by positivity))
  have hK (n : ℕ) : klDiv (R.tilted (φ n)) R ≤ ENNReal.ofReal D :=
    (h n).klDiv_tilted.trans_le (ENNReal.ofReal_le_ofReal (hdD n))
  refine ⟨Q, mem_momentLaws_of_tendsto (fun i _ ↦ hexp i) hQR ENNReal.ofReal_ne_top hK hlim
    fun i _ ↦ ?_, (klDiv_le_liminf_left hQR hlim).trans
      ((liminf_le_liminf (Eventually.of_forall hK)).trans_eq (liminf_const _))⟩
  obtain ⟨n₀, hn₀⟩ := hcov i
  filter_upwards [eventually_ge_atTop n₀] with n hn
  exact ((h n).tilted_mem.2 i (hs hn hn₀)).2

section Limit

variable (h : ∀ n, IsEntropyFit R u (s n) (φ n) (d n)) (hs : Monotone s) (hcov : ∀ i, ∃ n, i ∈ s n)
  (hexp : ∀ i, ∀ t : ℝ, Integrable (fun ω ↦ exp (t * u i ω)) R)
  (hQ : IsMinEntropy (momentLaws u univ) R Q)

include h hs hcov hexp hQ

/-- **The entropies of the fitted laws converge to the least entropy** under all constraints. -/
theorem tendsto_toReal_klDiv_of_isEntropyFit : Tendsto d atTop (𝓝 (klDiv Q R).toReal) := by
  have hle (n : ℕ) : d n ≤ (klDiv Q R).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hQ.klDiv_ne_top).1
      ((h n).le_klDiv (momentLaws_anti (subset_univ _) hQ.mem))
  have hlim := tendsto_atTop_ciSup (monotone_of_isEntropyFit h hs) ⟨_, forall_mem_range.2 hle⟩
  obtain ⟨Q', hQ', hle'⟩ := exists_mem_momentLaws_klDiv_le h hs hcov hexp hlim
  have h1 : (klDiv Q R).toReal ≤ ⨆ n, d n := ENNReal.toReal_le_of_le_ofReal
    ((h 0).nonneg.trans ((monotone_of_isEntropyFit h hs).ge_of_tendsto hlim 0))
    ((hQ.klDiv_le _ hQ').trans hle')
  rwa [le_antisymm h1 (ciSup_le hle)]

/-- **The densities of the fitted laws converge in `L¹(R)`** to the density of the law of least
entropy. -/
theorem tendsto_integral_abs_exp_sub_rnDeriv :
    Tendsto (fun n ↦ ∫ ω, |exp (φ n ω) - (Q.rnDeriv R ω).toReal| ∂R) atTop (𝓝 0) := by
  have hlim := tendsto_toReal_klDiv_of_isEntropyFit h hs hcov hexp hQ
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦
    (h n).integral_abs_exp_sub_rnDeriv_le (momentLaws_anti (subset_univ _) hQ.mem)
      hQ.klDiv_ne_top) ?_
  simpa using ((hlim.const_sub (klDiv Q R).toReal).sqrt).const_mul 2

/-- **The logarithms of the fitted densities converge almost surely along a subsequence** to the
logarithm of the density of the law of least entropy, if that law is equivalent to `R`. -/
theorem exists_strictMono_tendsto_llr (hRQ : R ≪ Q) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ ω ∂R, Tendsto (fun k ↦ φ (σ k) ω) atTop (𝓝 (llr Q R ω)) := by
  have := hQ.mem.1
  have hprob (n : ℕ) : IsProbabilityMeasure (R.tilted (φ n)) := (h n).tilted_mem.1
  have hlim := tendsto_integral_abs_exp_sub_rnDeriv h hs hcov hexp hQ
  obtain ⟨σ, hσ, hae⟩ := (tendstoInMeasure_of_tendsto_integral_abs_rnDeriv_sub
    (Q := fun n ↦ R.tilted (φ n)) (Q₀ := Q) (M := R) <| hlim.congr fun n ↦ integral_congr_ae <| by
      filter_upwards [(h n).toReal_rnDeriv] with ω hω
      rw [hω]).exists_seq_tendsto_ae
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hae, ae_all_iff.2 fun n ↦ (h n).toReal_rnDeriv, Measure.rnDeriv_pos' hRQ,
    Q.rnDeriv_ne_top R] with ω h1 h2 h3 h4
  refine (h1.log (ENNReal.toReal_pos h3.ne' h4).ne').congr fun k ↦ ?_
  rw [h2, log_exp]

end Limit

/-- **The law of least entropy under infinitely many moment constraints is a limit of exponential
laws.** Let the constraint functions have all exponential moments under `R`, let the finite sets
`s n` increase to the set of all indices, and let some law `Q₀` that satisfies all constraints have
finite entropy with respect to `R` and the null sets of `R`. Then there are exponential laws with
log-densities `φ n` and entropies `d n`, fitted to the constraints in `s n`, and a law `Q` of least
entropy under all constraints, equivalent to `R`, such that `d n → H(Q | R)`, `exp (φ n) → dQ/dR` in
`L¹(R)`, and `φ n → log (dQ/dR)` almost surely along a subsequence. -/
theorem exists_isEntropyFit_tendsto {Q₀ : Measure Ω} (hs : Monotone s) (hcov : ∀ i, ∃ n, i ∈ s n)
    (hexp : ∀ i, ∀ t : ℝ, Integrable (fun ω ↦ exp (t * u i ω)) R)
    (hQ₀ : Q₀ ∈ momentLaws u univ) (hfin : klDiv Q₀ R ≠ ∞) (hRQ₀ : R ≪ Q₀) :
    ∃ (φ : ℕ → Ω → ℝ) (d : ℕ → ℝ) (Q : Measure Ω),
      (∀ n, IsEntropyFit R u (s n) (φ n) (d n)) ∧
      IsMinEntropy (momentLaws u univ) R Q ∧ R ≪ Q ∧
      Tendsto d atTop (𝓝 (klDiv Q R).toReal) ∧
      Tendsto (fun n ↦ ∫ ω, |exp (φ n ω) - (Q.rnDeriv R ω).toReal| ∂R) atTop (𝓝 0) ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ᵐ ω ∂R, Tendsto (fun k ↦ φ (σ k) ω) atTop (𝓝 (llr Q R ω)) := by
  have := hQ₀.1
  choose φ d h using fun n ↦ exists_isEntropyFit (s := s n) (fun i _ ↦ hexp i)
    (momentLaws_anti (subset_univ _) hQ₀) hfin hRQ₀
  obtain ⟨Q, hQ, -⟩ :=
    existsUnique_isMinEntropy_momentLaws (s := univ) (fun i _ ↦ hexp i) ⟨Q₀, hQ₀, hfin⟩
  have := hQ.mem.1
  have hRQ : R ≪ Q := hRQ₀.trans (hQ.absolutelyContinuous (convex_momentLaws u univ) hQ₀ hfin)
  exact ⟨φ, d, Q, h, hQ, hRQ, tendsto_toReal_klDiv_of_isEntropyFit h hs hcov hexp hQ,
    tendsto_integral_abs_exp_sub_rnDeriv h hs hcov hexp hQ,
    exists_strictMono_tendsto_llr h hs hcov hexp hQ hRQ⟩

/-- **A sequence of moment constraints under one weight.** Let the functions `u i` grow at most
linearly in a weight `W ≥ 0` with all exponential moments. Let `Q` have the least entropy with
respect to `R` among the probabilities that integrate `W` and integrate every `u i` to zero, and let
`Q` have the null sets of `R`. Then `log (dQ/dR)` is an almost sure limit of logarithms of
exponential densities `d + ∑ c i * u i` with `d ≥ 0`. -/
theorem IsMinEntropy.exists_tendsto_llr {W : Ω → ℝ} (hW : ∀ ω, 0 ≤ W ω)
    (hexp : ∀ t : ℝ, Integrable (fun ω ↦ exp (t * W ω)) R) {u : ℕ → Ω → ℝ}
    (hu : ∀ i, Measurable (u i)) (hC : ∀ i, ∃ K, ∀ ω, |u i ω| ≤ K * (1 + W ω))
    (hQ : IsMinEntropy {Q' | IsProbabilityMeasure Q' ∧ Integrable W Q' ∧
      ∀ i, ∫ ω, u i ω ∂Q' = 0} R Q) (hRQ : R ≪ Q) :
    ∃ (φ : ℕ → Ω → ℝ) (d : ℕ → ℝ), (∀ n, 0 ≤ d n) ∧
      (∀ n, ∃ (N : ℕ) (c : ℕ → ℝ), ∀ ω, φ n ω = d n + ∑ i ∈ Finset.range N, c i * u i ω) ∧
      (∀ n, Integrable (fun ω ↦ exp (φ n ω)) R ∧ ∫ ω, exp (φ n ω) ∂R = 1) ∧
      ∀ᵐ ω ∂R, Tendsto (fun n ↦ φ n ω) atTop (𝓝 (llr Q R ω)) := by
  choose C hC using hC
  have hC' (i : ℕ) (ω : Ω) : |u i ω| ≤ C i * (1 + |W ω|) := by
    rw [abs_of_nonneg (hW ω)]; exact hC i ω
  have hexp' (i : ℕ) (t : ℝ) : Integrable (fun ω ↦ exp (t * u i ω)) R :=
    integrable_exp_mul_of_abs_le_weight hexp (hu i).aemeasurable (ae_of_all _ (hC' i)) t
  have := hQ.mem.1
  have hQm : Q ∈ momentLaws u univ :=
    mem_momentLaws_of_abs_le_weight (fun i _ ↦ (hu i).aestronglyMeasurable)
      (fun i _ ↦ ae_of_all _ (hC' i)) hQ.mem.2.1 fun i _ ↦ hQ.mem.2.2 i
  have hmin : IsMinEntropy (momentLaws u univ) R Q := by
    refine ⟨hQm, hQ.klDiv_ne_top, fun Q' hQ' ↦ ?_⟩
    by_cases hfin : klDiv Q' R = ∞
    · exact hfin ▸ le_top
    have := hQ'.1
    exact hQ.klDiv_le Q' ⟨hQ'.1, integrable_of_klDiv_ne_top_of_exp hfin (by simpa using hexp 1)
      (by simpa using hexp (-1)), fun i ↦ (hQ'.2 i (mem_univ i)).2⟩
  choose φ d h using fun n ↦ exists_isEntropyFit (s := Finset.range n) (fun i _ ↦ hexp' i)
    (momentLaws_anti (subset_univ _) hQm) hQ.klDiv_ne_top hRQ
  obtain ⟨σ, -, hσ⟩ := exists_strictMono_tendsto_llr h Finset.range_mono
    (fun i ↦ ⟨i + 1, Finset.self_mem_range_succ i⟩) hexp' hmin hRQ
  refine ⟨fun n ↦ φ (σ n), fun n ↦ d (σ n), fun n ↦ (h _).nonneg, fun n ↦ ?_,
    fun n ↦ ⟨(h _).integrable_exp, (h _).integral_exp⟩, hσ⟩
  obtain ⟨c, hc⟩ := (h (σ n)).exists_eq_sum
  exact ⟨σ n, c, hc⟩

end Exhaustion

end MathFinLib
