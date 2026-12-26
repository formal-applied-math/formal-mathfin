/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Laws.ClampedKernel
public import MathFinLib.Probability.Laws.Strassen
public import MathFinLib.Probability.Laws.WeakTransport.Monotonicity
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Approximation of martingale couplings on the line

A martingale coupling of two laws on the line stays close to a martingale coupling when the two
laws are perturbed: if `μs k → μ` and `νs k → ν` weakly with first absolute moments and
`μs k ≤cx νs k`, every martingale coupling of `μ` and `ν` is a weak limit of martingale couplings
of `μs k` and `νs k`. This fails in dimension two and higher.

The proof works with the potentials `z ↦ ∫ |x - z| μ(dx)`. A convex function between the
potentials of `μs k` and `νs k` is the potential of an intermediate law. The kernel of a slightly
shrunk coupling is clamped to finitely many intervals on which the two limit potentials differ,
and two martingale steps given by Strassen's theorem join the intermediate laws to the marginals.

## Main definitions

None; `IsMartingaleCoupling` is in `MathFinLib.Probability.Laws.Strassen`.

## Main results

* `IsMartingaleCoupling.exists_tendsto`: the approximation theorem.
* `IsMartingaleCoupling.of_tendsto`: martingale couplings are closed under weak limits with first
  moments.
* `isMartingaleCoupling_iff_condExp`: the conditional expectation form of the definition.
* `IsMartingaleCoupling.exists_tendsto_subseq`: compactness of martingale couplings.
* `ConvexOrder.of_tendsto_probabilityMeasure`: convex order passes to weak limits with first
  moments.

## References

* [M. Beiglböck, B. Jourdain, W. Margheriti and G. Pammer, *Approximation of martingale
  couplings on the line in the adapted weak topology*][BeiglbockJourdainMargheritiPammer2022],
  Theorem 2.6, there in the adapted Wasserstein topology and for every exponent; here weak limits
  and first moments. The proof here is different.
* [J. Backhoff-Veraguas and G. Pammer, *Stability of martingale optimal transport and weak optimal
  transport*][BackhoffPammer2022]
* [M. Brückerhoff and N. Juillet, *Instability of martingale optimal transport in dimension
  d ≥ 2*][BruckerhoffJuillet2022]
* [V. Strassen, *The existence of probability measures with given marginals*][Strassen1965]

## Tags

martingale coupling, martingale optimal transport, stability, convex order, potential,
MSC 60G42, MSC 49Q22, MSC 60E15
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MathFinLib

/-- The integral of the weight `1 + |x| + |y|` under a coupling of laws with first moments. -/
theorem _root_.MeasureTheory.Measure.integrable_one_add_abs_add_abs {μ ν : Measure ℝ}
    {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    (h₁ : π.fst = μ) (h₂ : π.snd = ν) (hμ : Integrable id μ) (hν : Integrable id ν) :
    Integrable (fun z : ℝ × ℝ ↦ 1 + |z.1| + |z.2|) π ∧
      ∫ z, 1 + |z.1| + |z.2| ∂π = 1 + ∫ x, |x| ∂μ + ∫ y, |y| ∂ν := by
  subst h₁ h₂
  have h1 : Integrable (fun z : ℝ × ℝ ↦ |z.1|) π :=
    (hμ.comp_measurable measurable_fst).abs
  have h2 : Integrable (fun z : ℝ × ℝ ↦ |z.2|) π :=
    (hν.comp_measurable measurable_snd).abs
  have h0 : Integrable (fun z : ℝ × ℝ ↦ 1 + |z.1|) π := (integrable_const 1).add h1
  refine ⟨h0.add h2, ?_⟩
  rw [integral_add h0 h2, integral_add (integrable_const 1) h1, Measure.fst, Measure.snd,
    integral_map measurable_fst.aemeasurable (by fun_prop),
    integral_map measurable_snd.aemeasurable (by fun_prop)]
  simp

/-! ### Martingale couplings -/

/-- On the line a martingale coupling is tested against bounded continuous real positions. -/
theorem IsMartingaleCoupling.integral_mul_sub {μ ν : Measure ℝ} {π : Measure (ℝ × ℝ)}
    (h : IsMartingaleCoupling μ ν π) (b : ℝ →ᵇ ℝ) : ∫ z, b z.1 * (z.2 - z.1) ∂π = 0 := by
  let H : ℝ →ᵇ StrongDual ℝ ℝ := .ofNormedAddCommGroup
    (fun x ↦ b x • ContinuousLinearMap.id ℝ ℝ) (b.continuous.smul continuous_const)
    (‖b‖ * ‖ContinuousLinearMap.id ℝ ℝ‖) fun x ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (b.norm_coe_le_norm x) (norm_nonneg _)
  exact h.integral_apply_sub H

/-- A coupling of laws on the line is a martingale coupling if every bounded continuous real
position has mean zero gain. -/
theorem IsMartingaleCoupling.of_integral_mul_sub {μ ν : Measure ℝ} {π : Measure (ℝ × ℝ)}
    (h₁ : π.fst = μ) (h₂ : π.snd = ν)
    (h : ∀ b : ℝ →ᵇ ℝ, ∫ z, b z.1 * (z.2 - z.1) ∂π = 0) : IsMartingaleCoupling μ ν π := by
  refine ⟨h₁, h₂, fun H ↦ ?_⟩
  let b : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun x ↦ H x 1) (by fun_prop) (‖H‖ * ‖(1 : ℝ)‖)
    fun x ↦ (H x).le_of_opNorm_le (H.norm_coe_le_norm x) 1
  refine (integral_congr_ae (ae_of_all _ fun z ↦ ?_)).trans (h b)
  change H z.1 (z.2 - z.1) = H z.1 1 * (z.2 - z.1)
  conv_lhs => rw [← mul_one (z.2 - z.1), ← smul_eq_mul, map_smul, smul_eq_mul, mul_comm]

/-- A Markov kernel may be changed on a null set so that it keeps the barycentre everywhere. -/
lemma _root_.ProbabilityTheory.Kernel.exists_ae_eq_forall_barycentre
    {μ : Measure ℝ} {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂μ, Integrable id (κ x) ∧ ∫ y, y ∂(κ x) = x) :
    ∃ η : Kernel ℝ ℝ, IsMarkovKernel η ∧ η =ᵐ[μ] κ ∧
      ∀ x, Integrable id (η x) ∧ ∫ y, y ∂(η x) = x := by
  classical
  set G : Set ℝ := {x | Integrable id (κ x) ∧ ∫ y, y ∂(κ x) = x} with hG
  have hGm : MeasurableSet G := by
    have h1 : MeasurableSet {x | Integrable (fun y ↦ y) (κ x)} :=
      measurableSet_kernel_integrable (κ := κ) (f := fun _ y ↦ y) measurable_snd.stronglyMeasurable
    have h2 : StronglyMeasurable fun x ↦ ∫ y, y ∂(κ x) :=
      stronglyMeasurable_id.integral_kernel (κ := κ)
    exact h1.inter (measurableSet_eq_fun h2.measurable measurable_id)
  refine ⟨Kernel.piecewise hGm κ Kernel.id, inferInstance, hκ.mono fun x hx ↦ ?_, fun x ↦ ?_⟩
  · rw [Kernel.piecewise_apply, ite_eq_left (show x ∈ G from hx)]
  · rw [Kernel.piecewise_apply]
    split_ifs with h
    · exact h
    · rw [Kernel.id_apply]
      exact ⟨integrable_dirac (by simp), integral_dirac _ _⟩

/-- A kernel that keeps barycentres can be dropped from the barycentre of a composition. -/
lemma _root_.ProbabilityTheory.Kernel.integral_id_comp {κ η : Kernel ℝ ℝ}
    (hη : ∀ x, ∫ y, y ∂(η x) = x) {x : ℝ} (h : Integrable id ((η ∘ₖ κ) x)) :
    Integrable id (κ x) ∧ ∫ y, y ∂((η ∘ₖ κ) x) = ∫ y, y ∂(κ x) := by
  have h1 := h.integral_comp
  have h2 := ProbabilityTheory.Kernel.integral_comp (κ := κ) (η := η) (a := x) (f := fun y ↦ y) h
  simp only [id, hη] at h1 h2
  exact ⟨h1, h2⟩

/-- Weak convergence with first absolute moments makes the Wasserstein distance vanish. -/
lemma tendsto_transportCost_edist_of_abs {ps : ℕ → ProbabilityMeasure ℝ} {p : ProbabilityMeasure ℝ}
    (hps : ∀ k, Integrable id (ps k : Measure ℝ)) (hp : Integrable id (p : Measure ℝ))
    (ht : Tendsto ps atTop (𝓝 p))
    (ha : Tendsto (fun k ↦ ∫ x, |x| ∂(ps k : Measure ℝ)) atTop (𝓝 (∫ x, |x| ∂(p : Measure ℝ)))) :
    Tendsto (fun k ↦ transportCost edist (ps k : Measure ℝ) p) atTop (𝓝 0) := by
  set w : C(ℝ, ℝ) := ⟨fun y ↦ 1 + dist 0 y, by fun_prop⟩ with hw
  have hw' (y : ℝ) : w y = 1 + |y| := by
    change 1 + dist 0 y = _
    rw [dist_zero_left, Real.norm_eq_abs]
  have hi (q : ProbabilityMeasure ℝ) (hq : Integrable id (q : Measure ℝ)) :
      Integrable w (q : Measure ℝ) ∧
        ∫ y, w y ∂(q : Measure ℝ) = 1 + ∫ y, |y| ∂(q : Measure ℝ) := by
    have h1 := (integrable_const (μ := (q : Measure ℝ)) (1 : ℝ)).add hq.abs
    refine ⟨h1.congr (ae_of_all _ fun y ↦ (hw' y).symm), ?_⟩
    simp_rw [hw']
    rw [integral_add (integrable_const _) (g := fun y ↦ |y|) hq.abs]
    simp
  set u : ℕ → WeightedLaw w := fun k ↦ ⟨ps k, (hi _ (hps k)).1⟩ with hudef
  set v : WeightedLaw w := ⟨p, (hi _ hp).1⟩ with hvdef
  have hum (k) : (u k).toMeasure = ps k := rfl
  have hvm : v.toMeasure = p := rfl
  have hu : Tendsto u atTop (𝓝 v) := by
    refine WeightedLaw.tendsto_iff.2 ⟨ht, ?_⟩
    simp_rw [hum, hvm, fun k ↦ (hi _ (hps k)).2, (hi _ hp).2]
    exact ha.const_add 1
  have h := tendsto_transportCost_edist (w := w) (y₀ := 0) (fun _ ↦ rfl) hu
    (tendsto_const_nhds (x := v))
  simpa only [hum, hvm] using h

/-- A weak limit whose first absolute moments are bounded by a sequence tending to its own has
convergent first absolute moments. -/
lemma _root_.MeasureTheory.ProbabilityMeasure.tendsto_integral_abs_of_le
    {ι : Type*} {l : Filter ι} {ps : ι → ProbabilityMeasure ℝ}
    {p : ProbabilityMeasure ℝ} {b : ι → ℝ} (hps : ∀ k, Integrable id (ps k : Measure ℝ))
    (hp : Integrable id (p : Measure ℝ)) (ht : Tendsto ps l (𝓝 p))
    (hb : Tendsto b l (𝓝 (∫ x, |x| ∂(p : Measure ℝ))))
    (hle : ∀ᶠ k in l, ∫ x, |x| ∂(ps k : Measure ℝ) ≤ b k) :
    Tendsto (fun k ↦ ∫ x, |x| ∂(ps k : Measure ℝ)) l (𝓝 (∫ x, |x| ∂(p : Measure ℝ))) := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  swap
  · filter_upwards [hb.eventually_lt_const hc, hle] with k h1 h2 using h2.trans_lt h1
  let f (M : ℕ) : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun x ↦ min |x| M) (by fun_prop) M fun x ↦ by
    rw [Real.norm_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg _))]
    exact min_le_right _ _
  have hM : Tendsto (fun M ↦ ∫ x, f M x ∂(p : Measure ℝ)) atTop
      (𝓝 (∫ x, |x| ∂(p : Measure ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |x|)
      (fun M ↦ (f M).continuous.aestronglyMeasurable) hp.abs
      (fun M ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (show 0 ≤ f M x from le_min (abs_nonneg _) (Nat.cast_nonneg _))]
      exact min_le_left _ _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |x|] with M hM
      exact (min_eq_left hM).symm
  obtain ⟨M, hcM⟩ := (hM.eventually_const_lt hc).exists
  filter_upwards [(ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 ht (f M)
    ).eventually_const_lt hcM] with k hk
  refine hk.trans_le (integral_mono ((f M).integrable _) (hps k).abs fun x ↦ ?_)
  exact min_le_left _ _

/-- Along weakly convergent laws on the plane whose marginals converge with first moments, the
integral of a continuous function of linear growth converges. -/
theorem _root_.MeasureTheory.ProbabilityMeasure.tendsto_integral_of_tendsto_marginals {ι : Type*}
    {l : Filter ι} {μs νs : ι → ProbabilityMeasure ℝ} {μ ν : ProbabilityMeasure ℝ}
    {πs : ι → ProbabilityMeasure (ℝ × ℝ)} {π : ProbabilityMeasure (ℝ × ℝ)}
    (hμs : ∀ i, Integrable id (μs i : Measure ℝ)) (hνs : ∀ i, Integrable id (νs i : Measure ℝ))
    (hμ : Integrable id (μ : Measure ℝ)) (hν : Integrable id (ν : Measure ℝ))
    (hμa : Tendsto (fun i ↦ ∫ x, |x| ∂(μs i : Measure ℝ)) l (𝓝 (∫ x, |x| ∂(μ : Measure ℝ))))
    (hνa : Tendsto (fun i ↦ ∫ x, |x| ∂(νs i : Measure ℝ)) l (𝓝 (∫ x, |x| ∂(ν : Measure ℝ))))
    (h₁ : ∀ i, (πs i : Measure (ℝ × ℝ)).fst = μs i)
    (h₂ : ∀ i, (πs i : Measure (ℝ × ℝ)).snd = νs i) (l₁ : (π : Measure (ℝ × ℝ)).fst = μ)
    (l₂ : (π : Measure (ℝ × ℝ)).snd = ν) (hπ : Tendsto πs l (𝓝 π)) {c : ℝ × ℝ → ℝ}
    (hc : Continuous c) {K : ℝ} (hK : ∀ z, |c z| ≤ K * (1 + |z.1| + |z.2|)) :
    Tendsto (fun i ↦ ∫ z, c z ∂(πs i : Measure (ℝ × ℝ))) l
      (𝓝 (∫ z, c z ∂(π : Measure (ℝ × ℝ)))) := by
  let w : C(ℝ × ℝ, ℝ) := ⟨fun z ↦ 1 + |z.1| + |z.2|, by fun_prop⟩
  have hi i := Measure.integrable_one_add_abs_add_abs (h₁ i) (h₂ i) (hμs i) (hνs i)
  have hj := Measure.integrable_one_add_abs_add_abs l₁ l₂ hμ hν
  have hu : Tendsto (β := WeightedLaw w) (fun i ↦ ⟨πs i, (hi i).1⟩) l (𝓝 ⟨π, hj.1⟩) := by
    refine WeightedLaw.tendsto_iff.2 ⟨hπ, ?_⟩
    change Tendsto (fun i ↦ ∫ z, 1 + |z.1| + |z.2| ∂(πs i : Measure (ℝ × ℝ))) l
      (𝓝 (∫ z, 1 + |z.1| + |z.2| ∂(π : Measure (ℝ × ℝ))))
    simp only [fun i ↦ (hi i).2, hj.2]
    exact (hμa.const_add 1).add hνa
  exact ((WeightedLaw.continuous_integral (φ := ⟨c, hc⟩) (a := K) hK).tendsto _).comp hu

namespace IsMartingaleCoupling

variable {μ ν : Measure ℝ} {π : Measure (ℝ × ℝ)}

/-- Martingale couplings are closed under weak convergence with first moments. -/
theorem of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {μs νs : ι → ProbabilityMeasure ℝ}
    {μ ν : ProbabilityMeasure ℝ} {πs : ι → ProbabilityMeasure (ℝ × ℝ)}
    {π : ProbabilityMeasure (ℝ × ℝ)}
    (hμs : ∀ i, Integrable id (μs i : Measure ℝ)) (hνs : ∀ i, Integrable id (νs i : Measure ℝ))
    (hμ : Integrable id (μ : Measure ℝ)) (hν : Integrable id (ν : Measure ℝ))
    (hμt : Tendsto μs l (𝓝 μ)) (hνt : Tendsto νs l (𝓝 ν))
    (hμa : Tendsto (fun i ↦ ∫ x, |x| ∂(μs i : Measure ℝ)) l (𝓝 (∫ x, |x| ∂(μ : Measure ℝ))))
    (hνa : Tendsto (fun i ↦ ∫ x, |x| ∂(νs i : Measure ℝ)) l (𝓝 (∫ x, |x| ∂(ν : Measure ℝ))))
    (h : ∀ i, IsMartingaleCoupling (μs i : Measure ℝ) (νs i) (πs i)) (hπ : Tendsto πs l (𝓝 π)) :
    IsMartingaleCoupling (μ : Measure ℝ) ν π := by
  have marg {f : ℝ × ℝ → ℝ} (hf : Continuous f) (ρs : ι → ProbabilityMeasure ℝ)
      (ρ : ProbabilityMeasure ℝ) (hρ : Tendsto ρs l (𝓝 ρ))
      (e : ∀ i, (πs i : Measure (ℝ × ℝ)).map f = ρs i) : (π : Measure (ℝ × ℝ)).map f = ρ := by
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous πs π hπ hf
    have h2 : (fun i ↦ (πs i).map f) = ρs :=
      funext fun i ↦ Subtype.ext (e i)
    rw [h2] at h1
    have h3 : π.map f = ρ := tendsto_nhds_unique h1 hρ
    exact congrArg ProbabilityMeasure.toMeasure h3
  have hfst : (π : Measure (ℝ × ℝ)).fst = μ := marg continuous_fst μs μ hμt fun i ↦ (h i).fst
  have hsnd : (π : Measure (ℝ × ℝ)).snd = ν := marg continuous_snd νs ν hνt fun i ↦ (h i).snd
  refine .of_integral_mul_sub hfst hsnd fun b ↦ ?_
  have hb (z : ℝ × ℝ) : |b z.1 * (z.2 - z.1)| ≤ ‖b‖ * (1 + |z.1| + |z.2|) := by
    rw [abs_mul]
    refine mul_le_mul (b.norm_coe_le_norm z.1) ?_ (abs_nonneg _) (norm_nonneg _)
    linarith [abs_sub z.2 z.1]
  have h1 := ProbabilityMeasure.tendsto_integral_of_tendsto_marginals hμs hνs hμ hν hμa hνa
    (fun i ↦ (h i).fst) (fun i ↦ (h i).snd) hfst hsnd hπ
    (c := fun z ↦ b z.1 * (z.2 - z.1)) (by fun_prop) hb
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun i ↦ ((h i).integral_mul_sub b).symm)

end IsMartingaleCoupling

/-- With first moments, a martingale coupling is a coupling with `E[Y | X] = X`. -/
theorem isMartingaleCoupling_iff_condExp {μ ν : Measure ℝ} {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) (hν : Integrable id ν) :
    IsMartingaleCoupling μ ν π ↔ π.fst = μ ∧ π.snd = ν ∧
      π[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[π] Prod.fst := by
  have hm : MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance ≤
      (inferInstance : MeasurableSpace (ℝ × ℝ)) := measurable_fst.comap_le
  have hfm : StronglyMeasurable[MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance]
      (Prod.fst : ℝ × ℝ → ℝ) := (comap_measurable _).stronglyMeasurable
  have hint (h1 : π.fst = μ) (h2 : π.snd = ν) :
      IsProbabilityMeasure π ∧ Integrable (fun z : ℝ × ℝ ↦ z.1) π ∧
        Integrable (fun z : ℝ × ℝ ↦ z.2) π := by
    rw [← h1] at hμ
    rw [← h2] at hν
    exact ⟨⟨by rw [← Measure.fst_univ, h1, measure_univ]⟩, hμ.comp_measurable measurable_fst,
      hν.comp_measurable measurable_snd⟩
  constructor
  · intro h
    obtain ⟨_, hfst, hsnd⟩ := hint h.fst h.snd
    obtain ⟨κ, _, hπ, -, hκ⟩ := h.exists_kernel hμ hν
    refine ⟨h.fst, h.snd, (ae_eq_condExp_of_forall_setIntegral_eq hm hsnd
      (fun _ _ _ ↦ hfst.integrableOn) ?_ hfm.aestronglyMeasurable).symm⟩
    rintro _ ⟨A, hA, rfl⟩ -
    have e : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' A = A ×ˢ univ := by ext; simp
    rw [e, ← hπ, Measure.setIntegral_compProd hA .univ (hπ ▸ hfst.integrableOn),
      Measure.setIntegral_compProd hA .univ (hπ ▸ hsnd.integrableOn)]
    refine setIntegral_congr_ae hA (hκ.mono fun x hx _ ↦ ?_)
    simp [hx.2]
  · rintro ⟨h1, h2, h⟩
    obtain ⟨_, hfst, hsnd⟩ := hint h1 h2
    refine .of_integral_mul_sub h1 h2 fun b ↦ ?_
    have hbm : StronglyMeasurable[MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance]
        fun z : ℝ × ℝ ↦ b z.1 :=
      (b.continuous.measurable.comp (comap_measurable _)).stronglyMeasurable
    have hb : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ b z.1) π :=
      (hbm.mono hm).aestronglyMeasurable
    have hbd : ∀ᵐ z : ℝ × ℝ ∂π, ‖b z.1‖ ≤ ‖b‖ := ae_of_all _ fun z ↦ b.norm_coe_le_norm z.1
    have i1 : Integrable (fun z : ℝ × ℝ ↦ b z.1 * z.1) π := hfst.bdd_mul hb hbd
    have i2 : Integrable (fun z : ℝ × ℝ ↦ b z.1 * z.2) π := hsnd.bdd_mul hb hbd
    have key : ∫ z, b z.1 * z.2 ∂π = ∫ z, b z.1 * z.1 ∂π := by
      rw [← integral_condExp hm (f := fun z : ℝ × ℝ ↦ b z.1 * z.2)]
      refine integral_congr_ae ?_
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hbm i2 hsnd, h] with z e1 e2
      exact e1.trans (by rw [Pi.mul_apply]; exact congrArg _ e2)
    simp_rw [mul_sub]
    rw [integral_sub i2 i1, key, sub_self]

/-- The only martingale coupling of a law with itself is the diagonal one. -/
lemma IsMartingaleCoupling.eq_map_diag {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {π : Measure (ℝ × ℝ)} (h : IsMartingaleCoupling μ μ π) (hμ : Integrable id μ) :
    π = μ.map fun x ↦ (x, x) := by
  have := h.isProbabilityMeasure
  set f : ℝ → ℝ := fun t ↦ √(1 + t ^ 2) with hf
  have hf0 (t : ℝ) : 0 < f t := Real.sqrt_pos.2 (by positivity)
  have hf2 (t : ℝ) : f t ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hfc : Continuous f := by fun_prop
  have hfle (t : ℝ) : f t ≤ 1 + |t| := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [sq_abs t, abs_nonneg t]
  have hd (t : ℝ) : ‖t / f t‖ ≤ 1 := by
    rw [norm_div, Real.norm_of_nonneg (hf0 t).le, div_le_one (hf0 t), Real.norm_eq_abs]
    exact Real.abs_le_sqrt (by linarith)
  let b : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun t ↦ t / f t)
    (continuous_id.div hfc fun t ↦ (hf0 t).ne') 1 hd
  have hfi : Integrable f μ :=
    ((integrable_const (1 : ℝ)).add hμ.abs).mono' hfc.aestronglyMeasurable
      (ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (hf0 t).le]; exact hfle t)
  have i1 : Integrable (fun z : ℝ × ℝ ↦ f z.1) π := by
    rw [← h.fst] at hfi
    exact hfi.comp_measurable measurable_fst
  have i2 : Integrable (fun z : ℝ × ℝ ↦ f z.2) π := by
    rw [← h.snd] at hfi
    exact hfi.comp_measurable measurable_snd
  have i3 : Integrable (fun z : ℝ × ℝ ↦ b z.1 * (z.2 - z.1)) π :=
    ((h.integrable_snd hμ).sub (h.integrable_fst hμ)).bdd_mul (by fun_prop)
      (ae_of_all _ fun z ↦ b.norm_coe_le_norm z.1)
  set D : ℝ × ℝ → ℝ := fun z ↦ f z.2 - f z.1 - b z.1 * (z.2 - z.1) with hD
  have hDf (z : ℝ × ℝ) : D z * f z.1 = f z.1 * f z.2 - (1 + z.1 * z.2) := by
    have h1 : b z.1 * f z.1 = z.1 := div_mul_cancel₀ _ (hf0 _).ne'
    simp only [hD]
    linear_combination -(z.2 - z.1) * h1 - hf2 z.1
  have hsq (z : ℝ × ℝ) : (f z.1 * f z.2) ^ 2 = (1 + z.1 * z.2) ^ 2 + (z.2 - z.1) ^ 2 := by
    rw [mul_pow, hf2, hf2]; ring
  have hD0 (z : ℝ × ℝ) : 0 ≤ D z := by
    refine nonneg_of_mul_nonneg_left ?_ (hf0 z.1)
    rw [hDf, sub_nonneg]
    refine le_of_sq_le_sq ?_ (mul_pos (hf0 _) (hf0 _)).le
    rw [hsq]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hDi : Integrable D π := (i2.sub i1).sub i3
  have hzero : ∫ z, D z ∂π = 0 := by
    have e1 : ∫ z, f z.1 ∂π = ∫ x, f x ∂μ := by
      rw [← h.fst, Measure.fst, integral_map (by fun_prop) hfc.aestronglyMeasurable]
    have e2 : ∫ z, f z.2 ∂π = ∫ x, f x ∂μ := by
      rw [← h.snd, Measure.snd, integral_map (by fun_prop) hfc.aestronglyMeasurable]
    simp only [hD]
    rw [integral_sub (f := fun z : ℝ × ℝ ↦ f z.2 - f z.1) (i2.sub i1) i3, integral_sub i2 i1,
      e1, e2, h.integral_mul_sub b, sub_self, sub_zero]
  have hae : ∀ᵐ z ∂π, z = (z.1, z.1) := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg hD0 hDi).1 hzero] with z hz
    have h1 := hDf z
    rw [show D z = 0 from hz, zero_mul, eq_comm, sub_eq_zero] at h1
    have h2 := hsq z
    rw [h1, left_eq_add, sq_eq_zero_iff, sub_eq_zero] at h2
    exact Prod.ext rfl h2
  calc π = π.map (fun z ↦ (z.1, z.1)) := by
        conv_lhs => rw [← Measure.map_id (μ := π)]
        exact Measure.map_congr hae
    _ = μ.map fun x ↦ (x, x) := by
        rw [← h.fst, Measure.fst, Measure.map_map (by fun_prop) measurable_fst]
        rfl

/-- Laws on a product whose marginals converge weakly have a weakly convergent subsequence. -/
theorem _root_.MeasureTheory.ProbabilityMeasure.exists_tendsto_subseq_of_marginals {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {πs : ℕ → ProbabilityMeasure (X × Y)} {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (hμ : Tendsto (fun k ↦ (πs k).map Prod.fst) atTop (𝓝 μ))
    (hν : Tendsto (fun k ↦ (πs k).map Prod.snd) atTop (𝓝 ν)) :
    ∃ (π : ProbabilityMeasure (X × Y)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ πs (φ k)) atTop (𝓝 π) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  let := TopologicalSpace.upgradeIsCompletelyMetrizable Y
  have h1 := isTightMeasureSet_of_isCompact_closure hμ.isCompact_insert_range.closure
  have h2 := isTightMeasureSet_of_isCompact_closure hν.isCompact_insert_range.closure
  have htight : IsTightMeasureSet
      {((p : ProbabilityMeasure (X × Y)) : Measure (X × Y)) | p ∈ range πs} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at h1 h2 ⊢
    intro ε hε
    obtain ⟨K, hK, hK'⟩ := h1 (ε / 2) (ENNReal.half_pos hε.ne')
    obtain ⟨L, hL, hL'⟩ := h2 (ε / 2) (ENNReal.half_pos hε.ne')
    refine ⟨K ×ˢ L, hK.prod hL, ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [compl_prod_eq_union, ← ENNReal.add_halves ε]
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · rw [prod_univ, ← Measure.map_apply measurable_fst hK.measurableSet.compl]
      exact hK' _ ⟨_, mem_insert_of_mem _ ⟨k, rfl⟩, rfl⟩
    · rw [univ_prod, ← Measure.map_apply measurable_snd hL.measurableSet.compl]
      exact hL' _ ⟨_, mem_insert_of_mem _ ⟨k, rfl⟩, rfl⟩
  obtain ⟨π, -, φ, hφ, h⟩ := (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
    (x := πs) fun n ↦ subset_closure (mem_range_self n)
  exact ⟨π, φ, hφ, h⟩

/-- **Martingale couplings are compact.** If the marginals converge weakly with first absolute
moments, a subsequence of the couplings converges to a martingale coupling of the limits. -/
theorem IsMartingaleCoupling.exists_tendsto_subseq {μs νs : ℕ → ProbabilityMeasure ℝ}
    {μ ν : ProbabilityMeasure ℝ} {πs : ℕ → ProbabilityMeasure (ℝ × ℝ)}
    (hμs : ∀ k, Integrable id (μs k : Measure ℝ)) (hνs : ∀ k, Integrable id (νs k : Measure ℝ))
    (hμ : Integrable id (μ : Measure ℝ)) (hν : Integrable id (ν : Measure ℝ))
    (hμt : Tendsto μs atTop (𝓝 μ)) (hνt : Tendsto νs atTop (𝓝 ν))
    (hμa : Tendsto (fun k ↦ ∫ x, |x| ∂(μs k : Measure ℝ)) atTop (𝓝 (∫ x, |x| ∂(μ : Measure ℝ))))
    (hνa : Tendsto (fun k ↦ ∫ x, |x| ∂(νs k : Measure ℝ)) atTop (𝓝 (∫ x, |x| ∂(ν : Measure ℝ))))
    (h : ∀ k, IsMartingaleCoupling (μs k : Measure ℝ) (νs k) (πs k)) :
    ∃ (π : ProbabilityMeasure (ℝ × ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ πs (φ k)) atTop (𝓝 π) ∧ IsMartingaleCoupling (μ : Measure ℝ) ν π := by
  have h1 : (fun k ↦ (πs k).map Prod.fst) = μs := funext fun k ↦ Subtype.ext (h k).fst
  have h2 : (fun k ↦ (πs k).map Prod.snd) = νs := funext fun k ↦ Subtype.ext (h k).snd
  obtain ⟨π, φ, hφ, hπ⟩ := ProbabilityMeasure.exists_tendsto_subseq_of_marginals
    (h1.symm ▸ hμt) (h2.symm ▸ hνt)
  have hφ' := hφ.tendsto_atTop
  exact ⟨π, φ, hφ, hπ, .of_tendsto (fun k ↦ hμs (φ k)) (fun k ↦ hνs (φ k)) hμ hν
    (hμt.comp hφ') (hνt.comp hφ') (hμa.comp hφ') (hνa.comp hφ') (fun k ↦ h (φ k)) hπ⟩

/-- Convex order passes to weak limits with first absolute moments, on the line. -/
theorem ConvexOrder.of_tendsto_probabilityMeasure {μs νs : ℕ → ProbabilityMeasure ℝ}
    {μ ν : ProbabilityMeasure ℝ}
    (hμs : ∀ k, Integrable id (μs k : Measure ℝ)) (hνs : ∀ k, Integrable id (νs k : Measure ℝ))
    (hμ : Integrable id (μ : Measure ℝ)) (hν : Integrable id (ν : Measure ℝ))
    (hμt : Tendsto μs atTop (𝓝 μ)) (hνt : Tendsto νs atTop (𝓝 ν))
    (hμa : Tendsto (fun k ↦ ∫ x, |x| ∂(μs k : Measure ℝ)) atTop (𝓝 (∫ x, |x| ∂(μ : Measure ℝ))))
    (hνa : Tendsto (fun k ↦ ∫ x, |x| ∂(νs k : Measure ℝ)) atTop (𝓝 (∫ x, |x| ∂(ν : Measure ℝ))))
    (hcx : ∀ k, ConvexOrder (μs k : Measure ℝ) (νs k)) : ConvexOrder (μ : Measure ℝ) ν := by
  have h (k : ℕ) :
      ∃ π : ProbabilityMeasure (ℝ × ℝ), IsMartingaleCoupling (μs k : Measure ℝ) (νs k) π := by
    obtain ⟨π, hπ⟩ := (hcx k).exists_isMartingaleCoupling (hμs k) (hνs k)
    exact ⟨⟨π, hπ.isProbabilityMeasure⟩, hπ⟩
  choose π hπ using h
  obtain ⟨q, -, -, -, hq⟩ := IsMartingaleCoupling.exists_tendsto_subseq hμs hνs hμ hν hμt hνt
    hμa hνa hπ
  exact hq.convexOrder hμ hν

/-- Martingale couplings whose two marginals converge to the same law converge to its diagonal
coupling. -/
lemma tendsto_integral_of_isMartingaleCoupling_self {αs βs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} {πs : ℕ → ProbabilityMeasure (ℝ × ℝ)}
    (hα : ∀ k, Integrable id (αs k : Measure ℝ)) (hβ : ∀ k, Integrable id (βs k : Measure ℝ))
    (hμ : Integrable id (μ : Measure ℝ))
    (hαt : Tendsto αs atTop (𝓝 μ)) (hβt : Tendsto βs atTop (𝓝 μ))
    (hαa : Tendsto (fun k ↦ ∫ x, |x| ∂(αs k : Measure ℝ)) atTop (𝓝 (∫ x, |x| ∂(μ : Measure ℝ))))
    (hβa : Tendsto (fun k ↦ ∫ x, |x| ∂(βs k : Measure ℝ)) atTop (𝓝 (∫ x, |x| ∂(μ : Measure ℝ))))
    (h : ∀ k, IsMartingaleCoupling (αs k : Measure ℝ) (βs k) (πs k)) (f : ℝ × ℝ →ᵇ ℝ) :
    Tendsto (fun k ↦ ∫ z, f z ∂(πs k : Measure (ℝ × ℝ))) atTop
      (𝓝 (∫ x, f (x, x) ∂(μ : Measure ℝ))) := by
  have hdm : Measurable fun x : ℝ ↦ (x, x) := by fun_prop
  set δ : ProbabilityMeasure (ℝ × ℝ) := μ.map fun x ↦ (x, x) with hδ
  have hlim : Tendsto πs atTop (𝓝 δ) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨ρ, φ, -, hρ, hc⟩ := IsMartingaleCoupling.exists_tendsto_subseq
      (fun k ↦ hα (ns k)) (fun k ↦ hβ (ns k)) hμ hμ (hαt.comp hns) (hβt.comp hns)
      (hαa.comp hns) (hβa.comp hns) (fun k ↦ h (ns k))
    have h2 : ρ = δ := Subtype.ext (hc.eq_map_diag hμ)
    exact ⟨φ, h2 ▸ hρ⟩
  have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim f
  have e : ∫ z, f z ∂(δ : Measure (ℝ × ℝ)) = ∫ x, f (x, x) ∂(μ : Measure ℝ) :=
    integral_map hdm.aemeasurable f.continuous.aestronglyMeasurable
  rwa [e] at this

/-- One step of the approximation: a law `σ` between `μ'` and `ν'` that agrees with `ρ` on the
intervals of the family, moved by the clamped kernel, stays below `ν'`. -/
lemma exists_clamped_step {μ' ν' ρ ν : Measure ℝ} [IsProbabilityMeasure μ']
    [IsProbabilityMeasure ν'] [IsProbabilityMeasure ρ]
    (hμ' : Integrable id μ') (hν' : Integrable id ν') (hρ : Integrable id ρ)
    (hν : Integrable id ν) (hcx : ConvexOrder μ' ν') {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]
    (hκ : ∀ x, Integrable id (κ x) ∧ ∫ y, y ∂(κ x) = x) (hκρ : κ ∘ₘ ρ = ν) {e : ℝ}
    (hνe : ∀ z, absPotential ν z ≤ absPotential ν' z + e)
    (hρν : ∀ z, absPotential ρ z ≤ absPotential ν z) {J : Finset (ℝ × ℝ)}
    (hJ : (J : Set (ℝ × ℝ)).PairwiseDisjoint fun p ↦ Ioo p.1 p.2)
    (hgap : ∀ p ∈ J, ∀ z ∈ Icc p.1 p.2, absPotential μ' z + e ≤ absPotential ρ z) :
    ∃ σ τ : Measure ℝ, IsProbabilityMeasure σ ∧ IsProbabilityMeasure τ ∧ Integrable id σ ∧
      Integrable id τ ∧ clampKernel J κ ∘ₘ σ = τ ∧ ConvexOrder μ' σ ∧ ConvexOrder τ ν' ∧
      (∀ z, absPotential σ z = absPotential μ' z ⊔ (absPotential ρ z - e)) ∧
      ∀ p ∈ J, σ.restrict (Ioo p.1 p.2) = ρ.restrict (Ioo p.1 p.2) := by
  have hm : ∫ x, x ∂μ' = ∫ x, x ∂ν' := hcx.integral_id_eq hμ' hν'
  set S : ℝ → ℝ := fun z ↦ absPotential μ' z ⊔ (absPotential ρ z - e) with hS
  have hSc : ConvexOn ℝ univ S :=
    (convexOn_absPotential hμ').sup ((convexOn_absPotential hρ).sub (concaveOn_const e convex_univ))
  have hSν : S ≤ absPotential ν' := fun z ↦ sup_le (hcx.absPotential_le hμ' hν' z)
    (by linarith [hρν z, hνe z])
  obtain ⟨σ, _, hσ, hσm, hσS, hσd, -⟩ := exists_absPotential_eq hSc hμ' hν' hm
    (fun z ↦ le_sup_left) hSν
  have := isMarkovKernel_clampKernel (κ := κ) hJ
  obtain ⟨hτi, hτm⟩ := integrable_id_clampKernel_comp (κ := κ) hJ hσ
  have hres : ∀ p ∈ J, σ.restrict (Ioo p.1 p.2) = ρ.restrict (Ioo p.1 p.2) := by
    intro p hp
    refine Measure.restrict_Ioo_eq_of_Iic fun t ht ↦ ?_
    have h1 : HasDerivWithinAt S (2 * ρ.real (Iic t) - 1) (Ioi t) t := by
      have h2 := (hasDerivWithinAt_absPotential hρ t).sub_const e
      have h3 : ∀ y ∈ Ico p.1 p.2, S y = absPotential ρ y - e := fun y hy ↦
        sup_eq_right.2 (by linarith [hgap p hp y ⟨hy.1, hy.2.le⟩])
      refine h2.congr_of_eventuallyEq ?_ (h3 t ht)
      filter_upwards [Ioo_mem_nhdsGT ht.2] with y hy
      exact h3 y ⟨ht.1.trans hy.1.le, hy.2⟩
    have h4 := h1.derivWithin (uniqueDiffWithinAt_Ioi t)
    rw [hσd] at h4
    linarith
  -- the potential of `τ`
  set τ := clampKernel J κ ∘ₘ σ with hτ
  have hτu : absPotential τ ≤ absPotential ν' := fun z ↦ by
    by_cases hz : ∃ p ∈ J, z ∈ Ioo p.1 p.2
    swap
    · push Not at hz
      rw [hτ, absPotential_clampKernel_comp_of_notMem hJ hσ hz, hσS]
      exact hSν z
    obtain ⟨p, hp, hzp⟩ := hz
    have h1 := absPotential_clampKernel_comp_le (κ := κ) hJ hκ hσ hρ (hκρ.symm ▸ hν) hp hzp
      (hres p hp)
    have h2 : absPotential σ z = absPotential ρ z - e := by
      rw [hσS]
      exact sup_eq_right.2 (by linarith [hgap p hp z (Ioo_subset_Icc_self hzp)])
    rw [hκρ, ← hτ, h2] at h1
    linarith [hνe z]
  have : IsProbabilityMeasure τ := by rw [hτ]; infer_instance
  refine ⟨σ, τ, inferInstance, this, hσ, hτi, hτ.symm, ?_, ?_, fun z ↦ by rw [hσS], hres⟩
  · refine .of_absPotential_le hμ' hσ hσm.symm (hσS ▸ fun z ↦ le_sup_left)
  · exact .of_absPotential_le hτi hν' (by rw [hτm, hσm, hm]) hτu

/-- Choosing parameters along a sequence so that a nonnegative quantity tends to zero. -/
lemma _root_.Filter.exists_seq_tendsto_zero_of_forall_eventually {α : Type*} {P : ℕ → α → Prop}
    {d : ℕ → α → ℝ} (hd : ∀ k a, P k a → 0 ≤ d k a) (hne : ∀ k, ∃ a, P k a)
    (h : ∀ δ > 0, ∀ᶠ k in atTop, ∃ a, P k a ∧ d k a < δ) :
    ∃ a : ℕ → α, (∀ k, P k (a k)) ∧ Tendsto (fun k ↦ d k (a k)) atTop (𝓝 0) := by
  set r : ℕ → ℝ := fun k ↦ sInf (d k '' {a | P k a}) with hr
  have hbdd (k) : BddBelow (d k '' {a | P k a}) :=
    ⟨0, forall_mem_image.2 fun a ha ↦ hd k a ha⟩
  have hex (k : ℕ) : ∃ a, P k a ∧ d k a < r k + 1 / ((k : ℝ) + 1) := by
    obtain ⟨_, ⟨a, ha, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
      (Set.Nonempty.image (d k) (s := {a | P k a}) (hne k))
      (lt_add_of_pos_right (r k) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    exact ⟨a, ha, hlt⟩
  choose a ha hlt using hex
  have hr0 : Tendsto r atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun c hc ↦ .of_forall fun k ↦ hc.trans_le ?_, fun c hc ↦ ?_⟩
    · exact le_csInf (Set.Nonempty.image _ (hne k)) (forall_mem_image.2 fun a ha ↦ hd k a ha)
    · filter_upwards [h c hc] with k ⟨b, hb, hbc⟩
      exact (csInf_le (hbdd k) (mem_image_of_mem _ hb)).trans_lt hbc
  refine ⟨a, ha, squeeze_zero (fun k ↦ hd k _ (ha k)) (fun k ↦ (hlt k).le) ?_⟩
  simpa using hr0.add tendsto_one_div_add_atTop_nhds_zero_nat

/-- The chain `μ' → σ → τ → ν'` of martingale kernels gives a martingale coupling of `μ'` and
`ν'` that is close to the coupling of its two middle dates. -/
lemma exists_chain_coupling {μ' ν' σ τ : Measure ℝ} [IsProbabilityMeasure μ']
    [IsProbabilityMeasure ν'] [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
    (hμ' : Integrable id μ') (hν' : Integrable id ν') (hσ : Integrable id σ)
    (hτ : Integrable id τ) (h1 : ConvexOrder μ' σ) (h3 : ConvexOrder τ ν') {η : Kernel ℝ ℝ}
    [IsMarkovKernel η] (hη : ∀ x, ∫ y, y ∂(η x) = x) (hητ : η ∘ₘ σ = τ) :
    ∃ π l1 l3 : Measure (ℝ × ℝ), IsMartingaleCoupling μ' ν' π ∧ IsMartingaleCoupling μ' σ l1 ∧
      IsMartingaleCoupling τ ν' l3 ∧ ∀ (g φ : ℝ × ℝ →ᵇ ℝ),
        (∀ x y y', |g (x, y) - g (x, y')| ≤ φ (y', y)) →
        (∀ x x' y, |g (x, y) - g (x', y)| ≤ φ (x, x')) →
        |∫ z, g z ∂π - ∫ z, g z ∂(σ ⊗ₘ η)| ≤ ∫ z, φ z ∂l1 + ∫ z, φ z ∂l3 := by
  obtain ⟨κ1, _, hκ1, hb1⟩ := h1.exists_martingaleKernel hμ' hσ
  obtain ⟨κ3, _, hκ3, hb3⟩ := h3.exists_martingaleKernel hτ hν'
  obtain ⟨η1, _, hae1, hη1⟩ := ProbabilityTheory.Kernel.exists_ae_eq_forall_barycentre hb1
  obtain ⟨η3, _, hae3, hη3⟩ := ProbabilityTheory.Kernel.exists_ae_eq_forall_barycentre hb3
  have e1 : η1 ∘ₘ μ' = σ := by rw [Measure.comp_congr hae1, hκ1]
  have e3 : η3 ∘ₘ τ = ν' := by rw [Measure.comp_congr hae3, hκ3]
  set ζ := η ∘ₖ η1 with hζ
  have eζ : ζ ∘ₘ μ' = τ := by rw [hζ, ← Measure.comp_assoc, e1, hητ]
  have eν : (η3 ∘ₖ ζ) ∘ₘ μ' = ν' := by rw [← Measure.comp_assoc, eζ, e3]
  refine ⟨μ' ⊗ₘ (η3 ∘ₖ ζ), μ' ⊗ₘ η1, τ ⊗ₘ η3, ?_,
    isMartingaleCoupling_compProd hμ' hσ e1 (ae_of_all _ hη1),
    isMartingaleCoupling_compProd hτ hν' e3 (ae_of_all _ hη3), fun g φ hg3 hg1 ↦ ?_⟩
  · refine isMartingaleCoupling_compProd hμ' hν' eν ?_
    have hi : Integrable id ((η3 ∘ₖ ζ) ∘ₘ μ') := eν ▸ hν'
    filter_upwards [((Measure.integrable_comp_iff hi.aestronglyMeasurable).1 hi).1] with x hx
    have a := ProbabilityTheory.Kernel.integral_id_comp (fun y ↦ (hη3 y).2) hx
    have b := ProbabilityTheory.Kernel.integral_id_comp hη a.1
    exact ⟨hx, a.2.trans (b.2.trans (hη1 x).2)⟩
  -- the last step
  set F : ℝ × ℝ → ℝ := fun z ↦ ∫ y, g (z.1, y) ∂(η3 z.2) with hF
  have hgm : StronglyMeasurable fun w : (ℝ × ℝ) × ℝ ↦ g (w.1.1, w.2) :=
    (g.continuous.comp (by fun_prop)).stronglyMeasurable
  have hFm : StronglyMeasurable F :=
    hgm.integral_kernel_prod_right' (κ := η3.comap Prod.snd measurable_snd)
  have hFb (z : ℝ × ℝ) : ‖F z‖ ≤ ‖g‖ := by
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ g.norm_coe_le_norm _)).trans ?_
    simp
  have hFi : Integrable F (μ' ⊗ₘ ζ) := .of_bound hFm.aestronglyMeasurable _ (ae_of_all _ hFb)
  have s1 : ∫ z, g z ∂(μ' ⊗ₘ (η3 ∘ₖ ζ)) = ∫ z, F z ∂(μ' ⊗ₘ ζ) := by
    rw [Measure.integral_compProd (g.integrable _), Measure.integral_compProd hFi]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact ProbabilityTheory.Kernel.integral_comp (κ := ζ) (η := η3) (a := x)
      (f := fun y ↦ g (x, y)) ((g.compContinuous ⟨fun y ↦ (x, y), by fun_prop⟩).integrable _)
  have d3 : |∫ z, F z ∂(μ' ⊗ₘ ζ) - ∫ z, g z ∂(μ' ⊗ₘ ζ)| ≤ ∫ z, φ z ∂(τ ⊗ₘ η3) := by
    set H : ℝ → ℝ := fun y' ↦ ∫ y, φ (y', y) ∂(η3 y') with hH
    have hHm : StronglyMeasurable H :=
      φ.continuous.stronglyMeasurable.integral_kernel_prod_right' (κ := η3)
    have hHb (y' : ℝ) : ‖H y'‖ ≤ ‖φ‖ := by
      refine (norm_integral_le_of_norm_le_const
        (ae_of_all _ fun y ↦ φ.norm_coe_le_norm _)).trans ?_
      simp
    have hHi : Integrable (fun z : ℝ × ℝ ↦ H z.2) (μ' ⊗ₘ ζ) :=
      .of_bound (hHm.comp_measurable measurable_snd).aestronglyMeasurable _
        (ae_of_all _ fun z ↦ hHb z.2)
    have e : ∫ z, H z.2 ∂(μ' ⊗ₘ ζ) = ∫ z, φ z ∂(τ ⊗ₘ η3) := by
      rw [Measure.integral_compProd (φ.integrable _), ← eζ, ← Measure.snd_compProd, Measure.snd,
        integral_map measurable_snd.aemeasurable hHm.aestronglyMeasurable]
    rw [← e, ← integral_sub hFi (g.integrable _), ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hHi (ae_of_all _ fun z ↦ ?_)
    have hgi : Integrable (fun y ↦ g (z.1, y)) (η3 z.2) :=
      (g.compContinuous ⟨fun y ↦ (z.1, y), by fun_prop⟩).integrable _
    have hφi : Integrable (fun y ↦ φ (z.2, y)) (η3 z.2) :=
      (φ.compContinuous ⟨fun y ↦ (z.2, y), by fun_prop⟩).integrable _
    have e' : F z - g z = ∫ y, (g (z.1, y) - g z) ∂(η3 z.2) := by
      rw [integral_sub hgi (integrable_const _)]; simp [hF]
    rw [e']
    exact norm_integral_le_of_norm_le hφi (ae_of_all _ fun y ↦ hg3 _ _ _)
  -- the first step
  set G : ℝ × ℝ → ℝ := fun z ↦ ∫ y, g (z.1, y) ∂(η z.2) with hG
  have hGm : StronglyMeasurable G :=
    hgm.integral_kernel_prod_right' (κ := η.comap Prod.snd measurable_snd)
  have hGb (z : ℝ × ℝ) : ‖G z‖ ≤ ‖g‖ := by
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ g.norm_coe_le_norm _)).trans ?_
    simp
  have hGi : Integrable G (μ' ⊗ₘ η1) := .of_bound hGm.aestronglyMeasurable _ (ae_of_all _ hGb)
  have hG'm : StronglyMeasurable fun x' ↦ G (x', x') :=
    hGm.comp_measurable (measurable_id.prodMk measurable_id)
  have hG'i : Integrable (fun z : ℝ × ℝ ↦ G (z.2, z.2)) (μ' ⊗ₘ η1) :=
    .of_bound (hG'm.comp_measurable measurable_snd).aestronglyMeasurable _
      (ae_of_all _ fun z ↦ hGb _)
  have s2 : ∫ z, g z ∂(μ' ⊗ₘ ζ) = ∫ z, G z ∂(μ' ⊗ₘ η1) := by
    rw [Measure.integral_compProd (g.integrable _), Measure.integral_compProd hGi]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact ProbabilityTheory.Kernel.integral_comp (κ := η1) (η := η) (a := x)
      (f := fun y ↦ g (x, y)) ((g.compContinuous ⟨fun y ↦ (x, y), by fun_prop⟩).integrable _)
  have s3 : ∫ z, g z ∂(σ ⊗ₘ η) = ∫ z, G (z.2, z.2) ∂(μ' ⊗ₘ η1) := by
    rw [Measure.integral_compProd (g.integrable _), ← e1, ← Measure.snd_compProd, Measure.snd,
      integral_map measurable_snd.aemeasurable hG'm.aestronglyMeasurable]
  have d1 : |∫ z, g z ∂(μ' ⊗ₘ ζ) - ∫ z, g z ∂(σ ⊗ₘ η)| ≤ ∫ z, φ z ∂(μ' ⊗ₘ η1) := by
    rw [s2, s3, ← integral_sub hGi hG'i, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (φ.integrable _) (ae_of_all _ fun z ↦ ?_)
    have hgi (x : ℝ) : Integrable (fun y ↦ g (x, y)) (η z.2) :=
      (g.compContinuous ⟨fun y ↦ (x, y), by fun_prop⟩).integrable _
    simp only [hG]
    rw [← integral_sub (hgi _) (hgi _)]
    refine (norm_integral_le_of_norm_le_const (C := φ z)
      (ae_of_all _ fun y ↦ hg1 _ _ _)).trans ?_
    simp
  rw [s1]
  refine (abs_sub_le _ (∫ z, g z ∂(μ' ⊗ₘ ζ)) _).trans ?_
  linarith

/-- The martingale kernels of the mixtures `(1 - ε) π + ε (diagonal of ν)`. -/
lemma exists_mixture_kernel {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : Measure (ℝ × ℝ)} (h : IsMartingaleCoupling μ ν π) (hμ : Integrable id μ)
    (hν : Integrable id ν) {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ (∀ x, Integrable id (κ x) ∧ ∫ y, y ∂(κ x) = x) ∧
      (ENNReal.ofReal (1 - ε) • μ + ENNReal.ofReal ε • ν) ⊗ₘ κ =
        ENNReal.ofReal (1 - ε) • π + ENNReal.ofReal ε • ν.map (fun y ↦ (y, y)) ∧
      κ ∘ₘ (ENNReal.ofReal (1 - ε) • μ + ENNReal.ofReal ε • ν) = ν := by
  have hsum : ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.2 hε.2.le) hε.1.le, sub_add_cancel, ENNReal.ofReal_one]
  obtain ⟨_, hρi, -⟩ := absPotential_mixture hμ hν hε
  set ρ := ENNReal.ofReal (1 - ε) • μ + ENNReal.ofReal ε • ν with hρ
  have hdm : Measurable fun y : ℝ ↦ (y, y) := by fun_prop
  have := h.isProbabilityMeasure
  have hc : IsMartingaleCoupling ρ ν
      (ENNReal.ofReal (1 - ε) • π + ENNReal.ofReal ε • ν.map fun y ↦ (y, y)) := by
    refine .of_integral_mul_sub ?_ ?_ fun b ↦ ?_
    · have e : (ν.map fun y ↦ (y, y)).map Prod.fst = ν := by
        rw [Measure.map_map measurable_fst hdm]; exact Measure.map_id
      rw [hρ, ← h.fst, Measure.fst, Measure.fst, Measure.map_add _ _ measurable_fst,
        Measure.map_smul, Measure.map_smul, e]
      all_goals fun_prop
    · have e : (ν.map fun y ↦ (y, y)).map Prod.snd = ν := by
        rw [Measure.map_map measurable_snd hdm]; exact Measure.map_id
      rw [Measure.snd, Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul, e,
        ← Measure.snd, h.snd, ← add_smul, hsum, one_smul]
      all_goals fun_prop
    · have hi : Integrable (fun z : ℝ × ℝ ↦ b z.1 * (z.2 - z.1)) π :=
        ((h.integrable_snd hν).sub (h.integrable_fst hμ)).bdd_mul (by fun_prop)
          (ae_of_all _ fun z ↦ b.norm_coe_le_norm z.1)
      have hm : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ b z.1 * (z.2 - z.1))
          (ν.map fun y ↦ (y, y)) := Continuous.aestronglyMeasurable (by fun_prop)
      have hd : Integrable (fun z : ℝ × ℝ ↦ b z.1 * (z.2 - z.1)) (ν.map fun y ↦ (y, y)) := by
        refine (integrable_map_measure hm hdm.aemeasurable).2 ?_
        simp [Function.comp_def]
      rw [integral_add_measure (hi.smul_measure ENNReal.ofReal_ne_top)
        (hd.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
        h.integral_mul_sub b, integral_map hdm.aemeasurable hm]
      simp
  obtain ⟨κ, _, hκ, -, hb⟩ := hc.exists_kernel hρi hν
  obtain ⟨η, hη, hae, hηb⟩ := ProbabilityTheory.Kernel.exists_ae_eq_forall_barycentre hb
  have he := (Measure.compProd_congr hae).trans hκ
  refine ⟨η, hη, hηb, he, ?_⟩
  rw [← Measure.snd_compProd, he, hc.snd]

/-- The complement of an open set `W` has a countable subset `D`, dense in it, such that a point
on the same side as `x ∈ W` of every point of `D` lies in the closure of the component of `x`. -/
theorem _root_.IsOpen.exists_countable_separating {W : Set ℝ} (hW : IsOpen W) :
    ∃ D : Set ℝ, D.Countable ∧ D ⊆ Wᶜ ∧ Wᶜ ⊆ closure D ∧ ∀ x ∈ W, ∀ y,
      (∀ z ∈ D, (z ≤ x → z ≤ y) ∧ (x ≤ z → y ≤ z)) →
        y ∈ closure (connectedComponentIn W x) := by
  obtain ⟨D0, hD0W, hD0, hD0d⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace Wᶜ).exists_countable_dense_subset
  set D1 : Set ℝ := range (fun q : ℚ ↦ sInf (Wᶜ ∩ Ici (q : ℝ))) ∪
    range (fun q : ℚ ↦ sSup (Wᶜ ∩ Iic (q : ℝ))) with hD1
  set D : Set ℝ := D0 ∪ D1 ∩ Wᶜ with hD
  have hDc : D.Countable :=
    hD0.union (((countable_range _).union (countable_range _)).mono inter_subset_left)
  have hDW : D ⊆ Wᶜ := union_subset hD0W inter_subset_right
  refine ⟨D, hDc, hDW, hD0d.trans (closure_mono subset_union_left), fun x hxW y hy ↦ ?_⟩
  have hC := (isPreconnected_connectedComponentIn (F := W) (x := x)).ordConnected
  have hxC := mem_connectedComponentIn hxW
  have hin (t : ℝ) (h : uIcc x t ⊆ W) : t ∈ connectedComponentIn W x :=
    isPreconnected_uIcc.subset_connectedComponentIn left_mem_uIcc h right_mem_uIcc
  by_cases hxy : uIcc x y ⊆ W
  · exact subset_closure (hin y hxy)
  obtain ⟨t, ht, htW⟩ := not_subset.1 hxy
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 hW x hxW
  obtain ⟨q1, hq1, hq2⟩ := exists_rat_btwn (show x - d < x by linarith)
  obtain ⟨q3, hq3, hq4⟩ := exists_rat_btwn (show x < x + d by linarith)
  have hnear (u : ℝ) (h1 : x - d < u) (h2 : u < x + d) : u ∈ W := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  rcases le_total x y with hle | hle
  · rw [uIcc_of_le hle] at ht
    set T := Wᶜ ∩ Ici x with hT
    have hTne : T.Nonempty := ⟨t, htW, ht.1⟩
    have hTb : BddBelow T := ⟨x, fun _ h ↦ h.2⟩
    have hβ : sInf T ∈ T := (hW.isClosed_compl.inter isClosed_Ici).csInf_mem hTne hTb
    have hxβ : x < sInf T := lt_of_le_of_ne hβ.2 fun h ↦ hβ.1 (h ▸ hxW)
    have hTq : Wᶜ ∩ Ici (q3 : ℝ) = T := by
      refine Subset.antisymm (fun u hu ↦ ⟨hu.1, hq3.le.trans hu.2⟩)
        fun u hu ↦ ⟨hu.1, le_of_not_gt fun h ↦ hu.1 (hnear u ?_ (h.trans hq4))⟩
      have : x ≤ u := hu.2
      linarith
    have hβD : sInf T ∈ D := .inr ⟨.inl ⟨q3, by rw [← hTq]⟩, hβ.1⟩
    have hyβ : y ≤ sInf T := (hy _ hβD).2 hxβ.le
    have htβ : sInf T ≤ t := csInf_le hTb ⟨htW, ht.1⟩
    have : y = sInf T := le_antisymm hyβ (htβ.trans ht.2)
    rw [this]
    have hsub : Ico x (sInf T) ⊆ connectedComponentIn W x := fun u hu ↦ by
      refine hin u fun v hv ↦ by_contra fun h ↦ ?_
      rw [uIcc_of_le hu.1] at hv
      exact (csInf_le hTb ⟨h, hv.1⟩).not_gt (hv.2.trans_lt hu.2)
    refine closure_mono hsub ?_
    rw [closure_Ico hxβ.ne]
    exact right_mem_Icc.2 hxβ.le
  · rw [uIcc_of_ge hle] at ht
    set T := Wᶜ ∩ Iic x with hT
    have hTne : T.Nonempty := ⟨t, htW, ht.2⟩
    have hTb : BddAbove T := ⟨x, fun _ h ↦ h.2⟩
    have hβ : sSup T ∈ T := (hW.isClosed_compl.inter isClosed_Iic).csSup_mem hTne hTb
    have hxβ : sSup T < x := lt_of_le_of_ne hβ.2 fun h ↦ hβ.1 (h ▸ hxW)
    have hTq : Wᶜ ∩ Iic (q1 : ℝ) = T := by
      refine Subset.antisymm (fun u hu ↦ ⟨hu.1, le_trans hu.2 hq2.le⟩)
        fun u hu ↦ ⟨hu.1, le_of_not_gt fun h ↦ hu.1 (hnear u (hq1.trans h) ?_)⟩
      have : u ≤ x := hu.2
      linarith
    have hβD : sSup T ∈ D := .inr ⟨.inr ⟨q1, by rw [← hTq]⟩, hβ.1⟩
    have hyβ : sSup T ≤ y := (hy _ hβD).1 hxβ.le
    have htβ : t ≤ sSup T := le_csSup hTb ⟨htW, ht.2⟩
    have : y = sSup T := le_antisymm (ht.1.trans htβ) hyβ
    rw [this]
    have hsub : Ioc (sSup T) x ⊆ connectedComponentIn W x := fun u hu ↦ by
      refine hin u fun v hv ↦ by_contra fun h ↦ ?_
      rw [uIcc_of_ge hu.2] at hv
      exact (le_csSup hTb ⟨h, hv.2⟩).not_gt (hu.1.trans_le hv.1)
    refine closure_mono hsub ?_
    rw [closure_Ioc hxβ.ne]
    exact left_mem_Icc.2 hxβ.le

/-- A mixture of martingale couplings at which every mass off `W` stays put lives, at each point of
`W`, on the closure of the component of `W`. -/
lemma ae_mem_closure_of_potential {W : Set ℝ} (hW : IsOpen W) {κ : Kernel ℝ ℝ}
    [IsMarkovKernel κ] (hκ : ∀ x, Integrable id (κ x) ∧ ∫ y, y ∂(κ x) = x) {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] (hρ : Integrable id ρ) (hρκ : Integrable id (κ ∘ₘ ρ))
    (heq : ∀ z ∉ W, absPotential (κ ∘ₘ ρ) z = absPotential ρ z) :
    ∀ᵐ x ∂ρ, (x ∉ W → κ x = Measure.dirac x) ∧
      (x ∈ W → ∀ᵐ y ∂(κ x), y ∈ closure (connectedComponentIn W x)) := by
  obtain ⟨D, hDc, hDW, hDd, hD⟩ := hW.exists_countable_separating
  have hae : ∀ᵐ x ∂ρ, ∀ z ∈ D, ∫ y, |y - z| ∂(κ x) = |x - z| := by
    refine (ae_ball_iff hDc).2 fun z hz ↦ ?_
    have h := Integrable.integral_measureComp (integrable_abs_sub_const hρκ z)
    have hi := h.1.sub (integrable_abs_sub_const hρ z)
    have h0 : ∫ x, (∫ y, |y - z| ∂(κ x) - |x - z|) ∂ρ = 0 := by
      rw [integral_sub h.1 (integrable_abs_sub_const hρ z), ← h.2, sub_eq_zero]
      exact heq z (hDW hz)
    have hE0 (x : ℝ) : 0 ≤ ∫ y, |y - z| ∂(κ x) - |x - z| := by
      have h1 := abs_sub_le_absPotential (hκ x).1 z
      rw [(hκ x).2, abs_sub_comm] at h1
      exact sub_nonneg.2 h1
    exact ((integral_eq_zero_iff_of_nonneg hE0 hi).1 h0).mono fun x hx ↦ sub_eq_zero.1 hx
  filter_upwards [hae] with x hEz
  have hyi (z : ℝ) : Integrable (fun y ↦ |y - z|) (κ x) := integrable_abs_sub_const (hκ x).1 z
  constructor
  · intro hxW
    have h0 : ∫ y, |y - x| ∂(κ x) ≤ 0 := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.1 (hDd hxW) (δ / 2) (by positivity)
      rw [Real.dist_eq] at hxz
      have h1 : ∫ y, |y - x| ∂(κ x) ≤ ∫ y, (|y - z| + |x - z|) ∂(κ x) := by
        refine integral_mono (hyi x) ((hyi z).add (integrable_const _)) fun y ↦ ?_
        rw [abs_sub_comm x z]; exact abs_sub_le y z x
      rw [integral_add (hyi z) (integrable_const _), hEz z hz] at h1
      simp only [integral_const, probReal_univ, one_smul] at h1
      linarith
    have h1 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) (hyi x)).1
      (le_antisymm h0 (integral_nonneg fun _ ↦ abs_nonneg _))
    have h2 : (id : ℝ → ℝ) =ᵐ[κ x] fun _ ↦ x :=
      h1.mono fun y hy ↦ sub_eq_zero.1 (abs_eq_zero.1 hy)
    calc κ x = (κ x).map id := Measure.map_id.symm
      _ = Measure.dirac x := by rw [Measure.map_congr h2, Measure.map_const, measure_univ, one_smul]
  · intro hxW
    have hside : ∀ᵐ y ∂(κ x), ∀ z ∈ D, (z ≤ x → z ≤ y) ∧ (x ≤ z → y ≤ z) := by
      refine (ae_ball_iff hDc).2 fun z hz ↦ ?_
      have h1 : Integrable (fun y ↦ y - z) (κ x) := (hκ x).1.sub (integrable_const z)
      have h2 : ∫ y, (y - z) ∂(κ x) = x - z := by
        rw [integral_sub (f := fun y ↦ y) (hκ x).1 (integrable_const z), (hκ x).2]; simp
      rcases lt_trichotomy z x with hzx | rfl | hzx
      · have h3 : ∫ y, (|y - z| - (y - z)) ∂(κ x) = 0 := by
          rw [integral_sub (hyi z) h1, hEz z hz, h2, abs_of_pos (sub_pos.2 hzx), sub_self]
        filter_upwards [(integral_eq_zero_iff_of_nonneg
          (fun y ↦ sub_nonneg.2 (le_abs_self _)) ((hyi z).sub h1)).1 h3] with y hy
        have h4 : |y - z| = y - z := sub_eq_zero.1 hy
        exact ⟨fun _ ↦ sub_nonneg.1 (h4 ▸ abs_nonneg _), fun h ↦ absurd h hzx.not_ge⟩
      · exact absurd hxW (hDW hz)
      · have h3 : ∫ y, (|y - z| + (y - z)) ∂(κ x) = 0 := by
          rw [integral_add (hyi z) h1, hEz z hz, h2, abs_of_neg (sub_neg.2 hzx), neg_add_cancel]
        filter_upwards [(integral_eq_zero_iff_of_nonneg
          (fun y ↦ show (0 : ℝ) ≤ |y - z| + (y - z) by linarith [neg_le_abs (y - z)])
          ((hyi z).add h1)).1 h3] with y hy
        have h4 : |y - z| + (y - z) = 0 := hy
        exact ⟨fun h ↦ absurd h hzx.not_ge, fun _ ↦ by linarith [abs_nonneg (y - z)]⟩
    exact hside.mono fun y hy ↦ hD x hxW y hy

/-- Weak convergence with first absolute moments makes the potentials converge uniformly. -/
lemma exists_abs_absPotential_sub_le {ps : ℕ → ProbabilityMeasure ℝ} {p : ProbabilityMeasure ℝ}
    (hps : ∀ k, Integrable id (ps k : Measure ℝ)) (hp : Integrable id (p : Measure ℝ))
    (ht : Tendsto ps atTop (𝓝 p))
    (ha : Tendsto (fun k ↦ ∫ x, |x| ∂(ps k : Measure ℝ)) atTop (𝓝 (∫ x, |x| ∂(p : Measure ℝ)))) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ (∀ k, 0 ≤ e k) ∧
      ∀ k z, |absPotential (ps k) z - absPotential p z| ≤ e k := by
  have hfm (q : ProbabilityMeasure ℝ) (hq : Integrable id (q : Measure ℝ)) :
      ∫⁻ y, edist 0 y ∂(q : Measure ℝ) ≠ ∞ := by
    refine (lt_of_eq_of_lt (lintegral_congr fun y ↦ ?_) hq.2).ne
    rw [edist_comm, edist_zero_right]
    rfl
  have hfin (k) : transportCost edist (ps k : Measure ℝ) p ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfm _ (hps k), hfm _ hp⟩)
      (transportCost_edist_le_add _ _ 0)
  refine ⟨fun k ↦ (transportCost edist (ps k : Measure ℝ) p).toReal, ?_,
    fun _ ↦ ENNReal.toReal_nonneg, fun k z ↦ abs_absPotential_sub_le (hps k) hp (hfin k) z⟩
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_transportCost_edist_of_abs hps hp ht ha)

/-- The data of one step of the approximation of the marginals `μ'`, `ν'`: laws `σ`, `τ` of the
middle dates, the coupling `Λ` of the clamped kernel `η`, a martingale coupling `π` of `μ'` and
`ν'`, and the two outer steps `l₁`, `l₃` that compare `π` with `Λ`. -/
structure IsApproxStep (μ' ν' ρ : Measure ℝ) (η : Kernel ℝ ℝ) (e : ℝ) (J : Finset (ℝ × ℝ))
    (σ τ : ProbabilityMeasure ℝ) (Λ π l₁ l₃ : ProbabilityMeasure (ℝ × ℝ)) : Prop where
  /-- The first middle law has a first moment. -/
  integrable_left : Integrable id (σ : Measure ℝ)
  /-- The second middle law has a first moment. -/
  integrable_right : Integrable id (τ : Measure ℝ)
  /-- `Λ` is the coupling of the clamped kernel. -/
  eq_compProd : (Λ : Measure (ℝ × ℝ)) = (σ : Measure ℝ) ⊗ₘ η
  /-- The first marginal of `Λ`. -/
  fst : (Λ : Measure (ℝ × ℝ)).fst = σ
  /-- The second marginal of `Λ`. -/
  snd : (Λ : Measure (ℝ × ℝ)).snd = τ
  /-- The second middle law stays below `ν'`. -/
  convexOrder : ConvexOrder (τ : Measure ℝ) ν'
  /-- The potential of the first middle law. -/
  absPotential_eq : ∀ z, absPotential σ z = absPotential μ' z ⊔ (absPotential ρ z - e)
  /-- On the intervals the first middle law is `ρ`. -/
  restrict_eq : ∀ p ∈ J, (σ : Measure ℝ).restrict (Ioo p.1 p.2) = ρ.restrict (Ioo p.1 p.2)
  /-- `π` couples the two marginals. -/
  coupling : IsMartingaleCoupling μ' ν' π
  /-- The first outer step. -/
  coupling_left : IsMartingaleCoupling μ' σ l₁
  /-- The last outer step. -/
  coupling_right : IsMartingaleCoupling τ ν' l₃
  /-- `π` is close to `Λ` if the outer steps are small. -/
  abs_sub_le : ∀ (g φ : ℝ × ℝ →ᵇ ℝ), (∀ x y y', |g (x, y) - g (x, y')| ≤ φ (y', y)) →
    (∀ x x' y, |g (x, y) - g (x', y)| ≤ φ (x, x')) →
    |∫ z, g z ∂(π : Measure (ℝ × ℝ)) - ∫ z, g z ∂(Λ : Measure (ℝ × ℝ))|
      ≤ ∫ z, φ z ∂(l₁ : Measure (ℝ × ℝ)) + ∫ z, φ z ∂(l₃ : Measure (ℝ × ℝ))

/-- One step of the approximation exists for marginals `μ' ≤cx ν'` near `μ`, `ν`. -/
lemma exists_isApproxStep {μ ν ρ μ' ν' : Measure ℝ} [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
    (hμ' : Integrable id μ') (hν' : Integrable id ν') (hρ : Integrable id ρ)
    (hν : Integrable id ν) (hcx : ConvexOrder μ' ν') {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]
    (hκ : ∀ x, Integrable id (κ x) ∧ ∫ y, y ∂(κ x) = x) (hκρ : κ ∘ₘ ρ = ν) {e : ℝ}
    (hμe : ∀ z, absPotential μ' z ≤ absPotential μ z + e)
    (hνe : ∀ z, absPotential ν z ≤ absPotential ν' z + e)
    (hρν : ∀ z, absPotential ρ z ≤ absPotential ν z) {J : Finset (ℝ × ℝ)}
    (hJ : (J : Set (ℝ × ℝ)).PairwiseDisjoint fun p ↦ Ioo p.1 p.2)
    (hgap : ∀ p ∈ J, ∀ z ∈ Icc p.1 p.2, 2 * e + absPotential μ z ≤ absPotential ρ z) :
    ∃ (σ τ : ProbabilityMeasure ℝ) (Λ π l₁ l₃ : ProbabilityMeasure (ℝ × ℝ)),
      IsApproxStep μ' ν' ρ (clampKernel J κ) e J σ τ Λ π l₁ l₃ := by
  obtain ⟨σ, τ, _, _, hσ, hτ, hστ, hμσ, hτν, hσu, hres⟩ :=
    exists_clamped_step (e := e) hμ' hν' hρ hν hcx hκ hκρ hνe hρν hJ
      (fun p hp z hz ↦ by linarith [hμe z, hgap p hp z hz])
  have := isMarkovKernel_clampKernel (κ := κ) hJ
  obtain ⟨π, l1, l3, hπ, hl1, hl3, hest⟩ := exists_chain_coupling (μ' := μ') (ν' := ν')
    (σ := σ) (τ := τ) hμ' hν' hσ hτ hμσ hτν (η := clampKernel J κ)
    (fun x ↦ (clampKernel_barycentre hJ x).2) hστ
  have := hπ.isProbabilityMeasure
  have := hl1.isProbabilityMeasure
  have := hl3.isProbabilityMeasure
  exact ⟨⟨σ, ‹_›⟩, ⟨τ, ‹_›⟩, ⟨σ ⊗ₘ clampKernel J κ, inferInstance⟩, ⟨π, ‹_›⟩, ⟨l1, ‹_›⟩,
    ⟨l3, ‹_›⟩, hσ, hτ, rfl, Measure.fst_compProd _ _, (Measure.snd_compProd _ _).trans hστ,
    hτν, hσu, hres, hπ, hl1, hl3, hest⟩

/-- Every neighbourhood of a martingale coupling `π` contains the coupling of a slightly shrunk
mixture with its kernel clamped on intervals where the potentials of `μ` and `ν` differ. -/
lemma exists_clamped_mixture_mem {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {π : ProbabilityMeasure (ℝ × ℝ)} (hμ : Integrable id μ)
    (hν : Integrable id ν) (hle : absPotential μ ≤ absPotential ν) {κ : ℝ → Kernel ℝ ℝ}
    [∀ ε, IsMarkovKernel (κ ε)]
    (hκ : ∀ ε ∈ Ioo (0 : ℝ) 1, (∀ x, Integrable id (κ ε x) ∧ ∫ y, y ∂(κ ε x) = x) ∧
      (ENNReal.ofReal (1 - ε) • μ + ENNReal.ofReal ε • ν) ⊗ₘ κ ε
        = ENNReal.ofReal (1 - ε) • (π : Measure (ℝ × ℝ))
          + ENNReal.ofReal ε • ν.map (fun y ↦ (y, y)) ∧
      κ ε ∘ₘ (ENNReal.ofReal (1 - ε) • μ + ENNReal.ofReal ε • ν) = ν)
    {U : Set (ProbabilityMeasure (ℝ × ℝ))} (hU : IsOpen U) (hπU : π ∈ U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ε < δ ∧ ∃ J : Finset (ℝ × ℝ),
      (∀ p ∈ J, Icc p.1 p.2 ⊆ {z | absPotential μ z < absPotential ν z}) ∧
      (J : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Ioo p.1 p.2) ∧
      ∃ Q ∈ U, (Q : Measure (ℝ × ℝ))
        = (ENNReal.ofReal (1 - ε) • μ + ENNReal.ofReal ε • ν) ⊗ₘ clampKernel J (κ ε) := by
  set ρ : ℝ → Measure ℝ := fun ε ↦ ENNReal.ofReal (1 - ε) • μ + ENNReal.ofReal ε • ν with hρ
  set W : Set ℝ := {z | absPotential μ z < absPotential ν z} with hW
  have hWo : IsOpen W := isOpen_lt (continuous_absPotential hμ) (continuous_absPotential hν)
  obtain ⟨I, hIW, hIJ, hIx⟩ := IsOpen.exists_finset_Icc_subset hWo
  have hdm : Measurable fun y : ℝ ↦ (y, y) := by fun_prop
  have : IsProbabilityMeasure (ν.map fun y ↦ (y, y)) :=
    (Measure.isProbabilityMeasure_map_iff hdm.aemeasurable).2 inferInstance
  set εs : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2) with hεs
  have hεm (m : ℕ) : εs m ∈ Ioo (0 : ℝ) 1 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  have hε0 : Tendsto εs atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hmix (m : ℕ) := absPotential_mixture hμ hν (hεm m)
  have hlp (m : ℕ) : IsProbabilityMeasure (ρ (εs m) ⊗ₘ κ (εs m)) := by
    have := (hmix m).1
    infer_instance
  set lam : ℕ → ProbabilityMeasure (ℝ × ℝ) := fun m ↦ ⟨_, hlp m⟩ with hlam
  have hlamt : Tendsto lam atTop (𝓝 π) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g ↦ ?_
    have e (m : ℕ) : ∫ z, g z ∂(lam m : Measure (ℝ × ℝ))
        = (1 - εs m) * ∫ z, g z ∂(π : Measure (ℝ × ℝ))
          + εs m * ∫ z, g z ∂(ν.map fun y ↦ (y, y)) := by
      change ∫ z, g z ∂(ρ (εs m) ⊗ₘ κ (εs m)) = _
      rw [(hκ _ (hεm m)).2.1, integral_add_measure
        ((g.integrable _).smul_measure ENNReal.ofReal_ne_top)
        ((g.integrable _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
        integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.2 (hεm m).2.le),
        ENNReal.toReal_ofReal (hεm m).1.le]
      simp only [smul_eq_mul]
    simp_rw [e]
    simpa using ((hε0.const_sub 1).mul_const (∫ z, g z ∂(π : Measure (ℝ × ℝ)))).add
      (hε0.mul_const (∫ z, g z ∂(ν.map fun y ↦ (y, y))))
  obtain ⟨m, hmδ, hmU⟩ := ((hε0.eventually_lt_const hδ).and
    (hlamt.eventually_mem (hU.mem_nhds hπU))).exists
  set ε := εs m with hε'
  have hε : ε ∈ Ioo (0 : ℝ) 1 := hεm m
  obtain ⟨_, hρi, hρu⟩ := absPotential_mixture hμ hν hε
  obtain ⟨hbar, -, hκν⟩ := hκ ε hε
  have hQp (n : ℕ) : IsProbabilityMeasure (ρ ε ⊗ₘ clampKernel (I n) (κ ε)) := by
    have := isMarkovKernel_clampKernel (κ := κ ε) (hIJ n)
    infer_instance
  set Q : ℕ → ProbabilityMeasure (ℝ × ℝ) := fun n ↦ ⟨_, hQp n⟩ with hQ
  have hQt : Tendsto Q atTop (𝓝 (lam m)) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g ↦ ?_
    have hae := ae_mem_closure_of_potential hWo hbar hρi (by rw [hκν]; exact hν) (fun z hz ↦ by
      rw [hκν, hρu]
      have : absPotential ν z = absPotential μ z := le_antisymm (not_lt.1 hz) (hle z)
      rw [this]; ring)
    change Tendsto (fun n ↦ ∫ z, g z ∂(ρ ε ⊗ₘ clampKernel (I n) (κ ε))) atTop
      (𝓝 (∫ z, g z ∂(ρ ε ⊗ₘ κ ε)))
    have hQi (n : ℕ) : ∫ z, g z ∂(ρ ε ⊗ₘ clampKernel (I n) (κ ε))
        = ∫ x, ∫ y, g (x, y) ∂(clampKernel (I n) (κ ε) x) ∂(ρ ε) := by
      have := isMarkovKernel_clampKernel (κ := κ ε) (hIJ n)
      exact Measure.integral_compProd (g.integrable _)
    simp_rw [hQi]
    rw [Measure.integral_compProd (g.integrable _)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖) (fun n ↦ ?_)
      (integrable_const _) (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
    · have := isMarkovKernel_clampKernel (κ := κ ε) (hIJ n)
      exact g.continuous.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable
    · have := isMarkovKernel_clampKernel (κ := κ ε) (hIJ n)
      refine (norm_integral_le_of_norm_le_const
        (ae_of_all _ fun y ↦ g.norm_coe_le_norm _)).trans ?_
      simp
    · filter_upwards [hae] with x hx
      exact tendsto_integral_clampKernel hWo hIW hIJ hIx (hbar x).1 (hbar x).2 hx.1 hx.2
        (g.compContinuous ⟨fun y ↦ (x, y), by fun_prop⟩)
  obtain ⟨n, hn⟩ := (hQt.eventually_mem (hU.mem_nhds hmU)).exists
  exact ⟨ε, hε, hmδ, I n, hIW n, hIJ n, Q n, hn, rfl⟩

/-- On intervals where the potentials differ, the potential of a mixture eventually stays a
vanishing margin above that of `μ`. -/
lemma eventually_add_absPotential_le {μ ν ρ : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ρ] (hμ : Integrable id μ) (hρ : Integrable id ρ) {ε : ℝ} (hε : 0 < ε)
    (hρu : ∀ z, absPotential ρ z = (1 - ε) * absPotential μ z + ε * absPotential ν z)
    {J : Finset (ℝ × ℝ)}
    (hJ : ∀ p ∈ J, Icc p.1 p.2 ⊆ {z | absPotential μ z < absPotential ν z})
    {ι : Type*} {l : Filter ι} {e : ι → ℝ} (he : Tendsto e l (𝓝 0)) :
    ∀ᶠ k in l, ∀ p ∈ J, ∀ z ∈ Icc p.1 p.2, 2 * e k + absPotential μ z ≤ absPotential ρ z := by
  refine J.eventually_all.2 fun p hp ↦ ?_
  rcases (Icc p.1 p.2).eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  have hc : Continuous fun z ↦ absPotential ρ z - absPotential μ z :=
    (continuous_absPotential hρ).sub (continuous_absPotential hμ)
  obtain ⟨z0, hz0, hmin⟩ := isCompact_Icc.exists_isMinOn h0 hc.continuousOn
  have hpos : 0 < absPotential ρ z0 - absPotential μ z0 := by
    have h2 : absPotential μ z0 < absPotential ν z0 := hJ p hp hz0
    rw [hρu]
    nlinarith
  have h3 : ∀ᶠ k in l, 2 * e k < absPotential ρ z0 - absPotential μ z0 :=
    (he.const_mul 2).eventually_lt_const (by simpa using hpos)
  filter_upwards [h3] with k hk z hz
  have h4 := isMinOn_iff.1 hmin z hz
  linarith

/-- Couplings compared with convergent couplings through two further couplings that tend to
diagonal couplings converge to the same limit. -/
lemma _root_.MeasureTheory.ProbabilityMeasure.tendsto_of_abs_integral_sub_le
    {πs Λs l1 l3 : ℕ → ProbabilityMeasure (ℝ × ℝ)} {π : ProbabilityMeasure (ℝ × ℝ)}
    {μ ν : Measure ℝ} (hΛ : Tendsto Λs atTop (𝓝 π))
    (h1 : ∀ f : ℝ × ℝ →ᵇ ℝ, Tendsto (fun k ↦ ∫ z, f z ∂(l1 k : Measure (ℝ × ℝ))) atTop
      (𝓝 (∫ x, f (x, x) ∂μ)))
    (h3 : ∀ f : ℝ × ℝ →ᵇ ℝ, Tendsto (fun k ↦ ∫ z, f z ∂(l3 k : Measure (ℝ × ℝ))) atTop
      (𝓝 (∫ x, f (x, x) ∂ν)))
    (hest : ∀ k, ∀ (g φ : ℝ × ℝ →ᵇ ℝ), (∀ x y y', |g (x, y) - g (x, y')| ≤ φ (y', y)) →
      (∀ x x' y, |g (x, y) - g (x', y)| ≤ φ (x, x')) →
      |∫ z, g z ∂(πs k : Measure (ℝ × ℝ)) - ∫ z, g z ∂(Λs k : Measure (ℝ × ℝ))|
        ≤ ∫ z, φ z ∂(l1 k : Measure (ℝ × ℝ)) + ∫ z, φ z ∂(l3 k : Measure (ℝ × ℝ))) :
    Tendsto πs atTop (𝓝 π) := by
  refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun g ⟨C, hC⟩ ⟨L, hL⟩ ↦ ?_
  have hC0 : 0 ≤ C := dist_nonneg.trans (hC 0 0)
  set gb : ℝ × ℝ →ᵇ ℝ := ⟨⟨g, hL.continuous⟩, C, hC⟩ with hgb
  set φ : ℝ × ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun z ↦ min (L * dist z.1 z.2) C) (by fun_prop)
    C (fun z ↦ by
      rw [Real.norm_of_nonneg (le_min (by positivity) hC0)]
      exact min_le_right _ _) with hφ
  have hφ1 (x y y' : ℝ) : |gb (x, y) - gb (x, y')| ≤ φ (y', y) := by
    refine le_min ((hL.dist_le_mul (x, y) (x, y')).trans_eq ?_) (hC _ _)
    simp [Prod.dist_eq, dist_comm y]
  have hφ2 (x x' y : ℝ) : |gb (x, y) - gb (x', y)| ≤ φ (x, x') := by
    refine le_min ((hL.dist_le_mul (x, y) (x', y)).trans_eq ?_) (hC _ _)
    simp [Prod.dist_eq]
  have hφ0 (x : ℝ) : φ (x, x) = 0 := by
    change min (L * dist x x) C = 0
    rw [dist_self, mul_zero, min_eq_left hC0]
  have h1' := h1 φ
  have h3' := h3 φ
  simp only [hφ0, integral_zero] at h1' h3'
  have h13 := h1'.add h3'
  rw [add_zero] at h13
  have hd : Tendsto (fun k ↦ ∫ z, gb z ∂(πs k : Measure (ℝ × ℝ))
      - ∫ z, gb z ∂(Λs k : Measure (ℝ × ℝ))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ hest k gb φ hφ1 hφ2) h13
  have := hd.add (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hΛ gb)
  rw [zero_add] at this
  exact this.congr fun k ↦ sub_add_cancel _ _

/-- The martingale kernels of all the mixtures of `π` with the diagonal coupling of `ν`. -/
lemma exists_mixture_kernels {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : Measure (ℝ × ℝ)} (h : IsMartingaleCoupling μ ν π) (hμ : Integrable id μ)
    (hν : Integrable id ν) :
    ∃ κ : ℝ → Kernel ℝ ℝ, (∀ ε, IsMarkovKernel (κ ε)) ∧ ∀ ε ∈ Ioo (0 : ℝ) 1,
      (∀ x, Integrable id (κ ε x) ∧ ∫ y, y ∂(κ ε x) = x) ∧
      (ENNReal.ofReal (1 - ε) • μ + ENNReal.ofReal ε • ν) ⊗ₘ κ ε
        = ENNReal.ofReal (1 - ε) • π + ENNReal.ofReal ε • ν.map (fun y ↦ (y, y)) ∧
      κ ε ∘ₘ (ENNReal.ofReal (1 - ε) • μ + ENNReal.ofReal ε • ν) = ν := by
  have hex (ε : ℝ) : ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ (ε ∈ Ioo (0 : ℝ) 1 →
      (∀ x, Integrable id (κ x) ∧ ∫ y, y ∂(κ x) = x) ∧
      (ENNReal.ofReal (1 - ε) • μ + ENNReal.ofReal ε • ν) ⊗ₘ κ
        = ENNReal.ofReal (1 - ε) • π + ENNReal.ofReal ε • ν.map (fun y ↦ (y, y)) ∧
      κ ∘ₘ (ENNReal.ofReal (1 - ε) • μ + ENNReal.ofReal ε • ν) = ν) := by
    by_cases hε : ε ∈ Ioo (0 : ℝ) 1
    · obtain ⟨κ, h1, h2⟩ := exists_mixture_kernel h hμ hν hε
      exact ⟨κ, h1, fun _ ↦ h2⟩
    · exact ⟨Kernel.id, inferInstance, fun h ↦ absurd h hε⟩
  choose κ hκm hκ using hex
  exact ⟨κ, hκm, hκ⟩

/-- The couplings of the clamped kernel converge when the laws `σs k` have potential
`absPotential (μs k) ⊔ (absPotential ρ - e k)`. -/
lemma tendsto_integral_clampKernel_compProd_of_absPotential {J : Finset (ℝ × ℝ)}
    (hJ : (J : Set (ℝ × ℝ)).PairwiseDisjoint fun p ↦ Ioo p.1 p.2) {κ : Kernel ℝ ℝ}
    [IsMarkovKernel κ] {μs σs : ℕ → ProbabilityMeasure ℝ} {μ : Measure ℝ}
    {ρ : ProbabilityMeasure ℝ} (hρ : Integrable id (ρ : Measure ℝ))
    (hμρ : absPotential μ ≤ absPotential ρ) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hμs : ∀ z, Tendsto (fun k ↦ absPotential (μs k) z) atTop (𝓝 (absPotential μ z)))
    (hσ : ∀ᶠ k in atTop, Integrable id (σs k : Measure ℝ) ∧
      (∀ z, absPotential (σs k) z = absPotential (μs k) z ⊔ (absPotential ρ z - e k)) ∧
      ∀ p ∈ J, (σs k : Measure ℝ).restrict (Ioo p.1 p.2) = (ρ : Measure ℝ).restrict (Ioo p.1 p.2))
    (g : ℝ × ℝ →ᵇ ℝ) :
    Tendsto (fun k ↦ ∫ z, g z ∂((σs k : Measure ℝ) ⊗ₘ clampKernel J κ)) atTop
      (𝓝 (∫ z, g z ∂((ρ : Measure ℝ) ⊗ₘ clampKernel J κ))) := by
  refine tendsto_integral_clampKernel_compProd hJ (κ := κ) ?_ (hσ.mono fun k hk ↦ hk.2.2) g
  refine tendsto_of_tendsto_absPotential (hσ.mono fun k hk ↦ hk.1) hρ fun z ↦ ?_
  have h := (hμs z).max (tendsto_const_nhds (x := absPotential ρ z) |>.sub he)
  rw [sub_zero, max_eq_right (hμρ z)] at h
  exact h.congr' (hσ.mono fun k hk ↦ (hk.2.1 z).symm)

/-- The first absolute moments of the middle laws converge. -/
lemma tendsto_integral_abs_of_absPotential_eq_sup {μs σs : ℕ → Measure ℝ} {μ ν : Measure ℝ}
    {ε e : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (hμ : Tendsto (fun k ↦ ∫ x, |x| ∂(μs k)) atTop (𝓝 (∫ x, |x| ∂μ)))
    (hσ : ∀ k, absPotential (σs k) 0 = absPotential (μs k) 0 ⊔
      ((1 - ε k) * absPotential μ 0 + ε k * absPotential ν 0 - e k)) :
    Tendsto (fun k ↦ ∫ x, |x| ∂(σs k)) atTop (𝓝 (∫ x, |x| ∂μ)) := by
  simp_rw [← absPotential_zero] at hμ ⊢
  have h1 : Tendsto (fun k ↦ (1 - ε k) * absPotential μ 0 + ε k * absPotential ν 0)
      atTop (𝓝 (absPotential μ 0)) := by
    simpa using ((hε.const_sub 1).mul_const (absPotential μ 0)).add
      (hε.mul_const (absPotential ν 0))
  have h2 := hμ.max (h1.sub he)
  rw [sub_zero, max_self] at h2
  exact h2.congr fun k ↦ (hσ k).symm

/-- Steps of the approximation whose middle couplings converge to `π` give martingale couplings
that converge to `π`. -/
lemma tendsto_of_isApproxStep {μs νs σ τ : ℕ → ProbabilityMeasure ℝ}
    {μ ν : ProbabilityMeasure ℝ} {π : ProbabilityMeasure (ℝ × ℝ)}
    {Λ πk l₁ l₃ : ℕ → ProbabilityMeasure (ℝ × ℝ)} {ρ : ℕ → Measure ℝ} {η : ℕ → Kernel ℝ ℝ}
    {J : ℕ → Finset (ℝ × ℝ)} {ε e : ℕ → ℝ}
    (hμs : ∀ k, Integrable id (μs k : Measure ℝ)) (hνs : ∀ k, Integrable id (νs k : Measure ℝ))
    (hμ : Integrable id (μ : Measure ℝ)) (hν : Integrable id (ν : Measure ℝ))
    (hμt : Tendsto μs atTop (𝓝 μ)) (hνt : Tendsto νs atTop (𝓝 ν))
    (hμa : Tendsto (fun k ↦ ∫ x, |x| ∂(μs k : Measure ℝ)) atTop (𝓝 (∫ x, |x| ∂(μ : Measure ℝ))))
    (hνa : Tendsto (fun k ↦ ∫ x, |x| ∂(νs k : Measure ℝ)) atTop (𝓝 (∫ x, |x| ∂(ν : Measure ℝ))))
    (hε0 : Tendsto ε atTop (𝓝 0)) (he0 : Tendsto e atTop (𝓝 0))
    (hρ0 : ∀ k, absPotential (ρ k) 0
      = (1 - ε k) * absPotential μ 0 + ε k * absPotential ν 0)
    (hS : ∀ k, IsApproxStep (μs k) (νs k) (ρ k) (η k) (e k) (J k) (σ k) (τ k) (Λ k) (πk k)
      (l₁ k) (l₃ k))
    (hΛ : Tendsto Λ atTop (𝓝 π)) (hfst : (π : Measure (ℝ × ℝ)).fst = μ)
    (hsnd : (π : Measure (ℝ × ℝ)).snd = ν) : Tendsto πk atTop (𝓝 π) := by
  have marg {f : ℝ × ℝ → ℝ} (hf : Continuous f) (ρs : ℕ → ProbabilityMeasure ℝ)
      (ρ : ProbabilityMeasure ℝ) (e : ∀ k, (Λ k : Measure (ℝ × ℝ)).map f = ρs k)
      (e' : (π : Measure (ℝ × ℝ)).map f = ρ) : Tendsto ρs atTop (𝓝 ρ) := by
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ π hΛ hf
    have h2 : (fun k ↦ (Λ k).map f) = ρs :=
      funext fun k ↦ ProbabilityMeasure.toMeasure_injective (e k)
    have h3 : π.map f = ρ := ProbabilityMeasure.toMeasure_injective e'
    rwa [h2, h3] at h1
  have hσt : Tendsto (fun k ↦ σ k) atTop (𝓝 μ) :=
    marg continuous_fst _ μ (fun k ↦ (hS k).fst) hfst
  have hτt : Tendsto (fun k ↦ τ k) atTop (𝓝 ν) :=
    marg continuous_snd _ ν (fun k ↦ (hS k).snd) hsnd
  have hσa : Tendsto (fun k ↦ ∫ x, |x| ∂(σ k : Measure ℝ)) atTop
      (𝓝 (∫ x, |x| ∂(μ : Measure ℝ))) :=
    tendsto_integral_abs_of_absPotential_eq_sup (ν := ν) hε0 he0 hμa fun k ↦ by
      rw [(hS k).absPotential_eq 0, hρ0 k]
  have hτa : Tendsto (fun k ↦ ∫ x, |x| ∂(τ k : Measure ℝ)) atTop
      (𝓝 (∫ x, |x| ∂(ν : Measure ℝ))) := by
    refine MeasureTheory.ProbabilityMeasure.tendsto_integral_abs_of_le
      (fun k ↦ (hS k).integrable_right) hν hτt hνa
      (.of_forall fun k ↦ ?_)
    rw [← absPotential_zero, ← absPotential_zero]
    exact (hS k).convexOrder.absPotential_le (hS k).integrable_right (hνs k) 0
  exact MeasureTheory.ProbabilityMeasure.tendsto_of_abs_integral_sub_le hΛ
    (tendsto_integral_of_isMartingaleCoupling_self hμs (fun k ↦ (hS k).integrable_left) hμ hμt
      hσt hμa hσa (fun k ↦ (hS k).coupling_left))
    (tendsto_integral_of_isMartingaleCoupling_self (fun k ↦ (hS k).integrable_right) hνs hν hτt
      hνt hτa hνa (fun k ↦ (hS k).coupling_right))
    (fun k ↦ (hS k).abs_sub_le)

/-- **Martingale couplings on the line can be approximated.** If `μs → μ` and `νs → ν` weakly with
first absolute moments, and `μs k ≤cx νs k`, then every martingale coupling of `μ` and `ν` is a
weak limit of martingale couplings of `μs k` and `νs k`. -/
theorem IsMartingaleCoupling.exists_tendsto {μs νs : ℕ → ProbabilityMeasure ℝ}
    {μ ν : ProbabilityMeasure ℝ} {π : ProbabilityMeasure (ℝ × ℝ)}
    (hμs : ∀ k, Integrable id (μs k : Measure ℝ)) (hνs : ∀ k, Integrable id (νs k : Measure ℝ))
    (hμ : Integrable id (μ : Measure ℝ)) (hν : Integrable id (ν : Measure ℝ))
    (hμt : Tendsto μs atTop (𝓝 μ)) (hνt : Tendsto νs atTop (𝓝 ν))
    (hμa : Tendsto (fun k ↦ ∫ x, |x| ∂(μs k : Measure ℝ)) atTop (𝓝 (∫ x, |x| ∂(μ : Measure ℝ))))
    (hνa : Tendsto (fun k ↦ ∫ x, |x| ∂(νs k : Measure ℝ)) atTop (𝓝 (∫ x, |x| ∂(ν : Measure ℝ))))
    (hcx : ∀ k, ConvexOrder (μs k : Measure ℝ) (νs k))
    (h : IsMartingaleCoupling (μ : Measure ℝ) ν π) :
    ∃ πs : ℕ → ProbabilityMeasure (ℝ × ℝ),
      (∀ k, IsMartingaleCoupling (μs k : Measure ℝ) (νs k) (πs k)) ∧ Tendsto πs atTop (𝓝 π) := by
  obtain ⟨e1, he1, he10, he1'⟩ := exists_abs_absPotential_sub_le hμs hμ hμt hμa
  obtain ⟨e2, he2, he20, he2'⟩ := exists_abs_absPotential_sub_le hνs hν hνt hνa
  set e : ℕ → ℝ := fun k ↦ e1 k + e2 k with he
  have he0 : Tendsto e atTop (𝓝 0) := by simpa using he1.add he2
  set ρm : ℝ → Measure ℝ := fun ε ↦ ENNReal.ofReal (1 - ε) • (μ : Measure ℝ)
    + ENNReal.ofReal ε • (ν : Measure ℝ) with hρm
  have hmix {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) := absPotential_mixture hμ hν hε
  obtain ⟨κ, hκm, hκ⟩ := exists_mixture_kernels h hμ hν
  have hle := (h.convexOrder hμ hν).absPotential_le hμ hν
  set W : Set ℝ := {z | absPotential μ z < absPotential ν z} with hWdef
  set Good : ℕ → ℝ × Finset (ℝ × ℝ) → Prop := fun k t ↦ t.1 ∈ Ioo 0 1 ∧
    (∀ p ∈ t.2, Icc p.1 p.2 ⊆ W) ∧
    ((t.2 : Set (ℝ × ℝ)).PairwiseDisjoint fun p ↦ Ioo p.1 p.2) ∧
    ∀ p ∈ t.2, ∀ z ∈ Icc p.1 p.2, 2 * e k + absPotential μ z ≤ absPotential (ρm t.1) z with hGood
  have step (k : ℕ) (t : ℝ × Finset (ℝ × ℝ)) : ∃ (σ τ : ProbabilityMeasure ℝ)
      (Λ πk l₁ l₃ : ProbabilityMeasure (ℝ × ℝ)), Good k t →
      IsApproxStep (μs k) (νs k) (ρm t.1) (clampKernel t.2 (κ t.1)) (e k) t.2 σ τ Λ πk l₁ l₃ := by
    by_cases ht : Good k t
    swap
    · exact ⟨μ, μ, π, π, π, π, fun h ↦ absurd h ht⟩
    obtain ⟨hε, -, hJ, hgap⟩ := ht
    obtain ⟨_, hρi, hρu⟩ := hmix hε
    have := hκm t.1
    obtain ⟨σ, τ, Λ, πk, l1, l3, hs⟩ := exists_isApproxStep (μ := μ) (e := e k) (hμs k) (hνs k)
      hρi hν (hcx k) (hκ t.1 hε).1 (hκ t.1 hε).2.2
      (fun z ↦ by
        simp only [he]
        linarith [(abs_le.1 (he1' k z)).2, he20 k])
      (fun z ↦ by
        simp only [he]
        linarith [(abs_le.1 (he2' k z)).1, he10 k])
      (fun z ↦ by
        rw [hρu]
        nlinarith [hle z, hε.2]) hJ hgap
    exact ⟨σ, τ, Λ, πk, l1, l3, fun _ ↦ hs⟩
  choose σ τ Λ πk l1 l3 hstep using step
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ProbabilityMeasure (ℝ × ℝ))
  have hsel : ∀ δ > 0, ∀ᶠ k in atTop, ∃ t, Good k t ∧ t.1 + dist (Λ k t) π < δ := by
    intro δ hδ
    obtain ⟨ε, hε, hεδ, J, hJW, hJ, Q, hQ, hQe⟩ := exists_clamped_mixture_mem hμ hν hle
      (π := π) (κ := κ) (fun ε hε ↦ hκ ε hε) (U := Metric.ball π (δ / 2)) Metric.isOpen_ball
      (Metric.mem_ball_self (by positivity)) (show 0 < δ / 2 by positivity)
    obtain ⟨_, hρi, hρu⟩ := hmix hε
    have := hκm ε
    have hρ : IsProbabilityMeasure (ρm ε) := ‹_›
    have hgood : ∀ᶠ k in atTop, Good k (ε, J) :=
      (eventually_add_absPotential_le hμ hρi hε.1 hρu hJW he0).mono
        fun k hk ↦ ⟨hε, hJW, hJ, hk⟩
    have hμst (z : ℝ) : Tendsto (fun k ↦ absPotential (μs k) z) atTop (𝓝 (absPotential μ z)) :=
      tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ he1' k z) he1)
    have hμρ : absPotential μ ≤ absPotential (ρm ε) := fun z ↦ by
      rw [hρu]
      nlinarith [hle z, hε.1]
    have hΛt : Tendsto (fun k ↦ Λ k (ε, J)) atTop (𝓝 Q) := by
      refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g ↦ ?_
      have h1 := tendsto_integral_clampKernel_compProd_of_absPotential hJ (κ := κ ε)
        (σs := fun k ↦ σ k (ε, J)) (ρ := ⟨ρm ε, hρ⟩) hρi hμρ he0 hμst
        (hgood.mono fun k hk ↦ ⟨(hstep k _ hk).integrable_left, (hstep k _ hk).absPotential_eq,
          (hstep k _ hk).restrict_eq⟩) g
      rw [hQe]
      refine h1.congr' (hgood.mono fun k hk ↦ ?_)
      dsimp only
      rw [(hstep k _ hk).eq_compProd]
    filter_upwards [hgood, hΛt.eventually_mem (Metric.isOpen_ball.mem_nhds hQ)] with k hk hk'
    refine ⟨(ε, J), hk, ?_⟩
    rw [Metric.mem_ball] at hk'
    change ε + dist (Λ k (ε, J)) π < δ
    linarith
  obtain ⟨t, ht, htd⟩ := Filter.exists_seq_tendsto_zero_of_forall_eventually (P := Good)
    (d := fun k t ↦ t.1 + dist (Λ k t) π)
    (fun k t ht ↦ add_nonneg ht.1.1.le dist_nonneg)
    (fun k ↦ ⟨(1 / 2, ∅), by norm_num, by simp, by simp, by simp⟩) hsel
  have hS (k : ℕ) := hstep k (t k) (ht k)
  have hε0 : Tendsto (fun k ↦ (t k).1) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (ht k).1.1.le) (fun k ↦ le_add_of_nonneg_right dist_nonneg) htd
  have hΛ : Tendsto (fun k ↦ Λ k (t k)) atTop (𝓝 π) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ le_add_of_nonneg_left (ht k).1.1.le) htd)
  refine ⟨fun k ↦ πk k (t k), fun k ↦ (hS k).coupling,
    tendsto_of_isApproxStep hμs hνs hμ hν hμt hνt hμa hνa hε0 he0
      (fun k ↦ (hmix (ht k).1).2.2 0) hS hΛ h.fst h.snd⟩

end MathFinLib
