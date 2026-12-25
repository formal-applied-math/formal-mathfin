/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.FiniteCone
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Cone.Dual

/-!
# Strictly positive supporting prices for a concave consumption problem

Consumption is a vector `z = zs + d` indexed by a finite set `J`. A change of consumption `d` is
available together with a residual `ρ` indexed by `R` (cash and stock left over) when `(d, ρ)` lies
in a finitely generated cone, and it is feasible when `ρ = 0`. The objective `∑ j, u j (z j)` is
separable and concave, with `u j` real on a domain `D j` closed upwards, and `zs` is optimal.

Then there are a strictly positive price `π` of consumption and a price `τ` of the residuals that
are nonpositive on the whole cone, not only on its feasible part, and such that `zs` is optimal
among all `z` costing at most `π · zs`. This is proved under either of two constraint
qualifications: some feasible change takes every coordinate into the interior of its domain, or `zs`
sits at the bottom of every domain. With neither the conclusion can fail
(`Choice/Utility/ShadowPriceCounterexample.lean`).

## Main results

* `MathFinLib.exists_pos_supporting_price`: the two prices and the optimality of `zs` in the budget
  set.

## References

* [R. T. Rockafellar, *Convex Analysis*][Rockafellar1970], §28 (Lagrange multipliers for concave
  programmes).

## Tags

Lagrange multiplier, Kuhn–Tucker, supporting hyperplane, state prices, concave maximisation,
linear constraints, MSC 90C25, JEL C61, JEL D81
-/

@[expose] public section

namespace MathFinLib

open Set
open scoped Pointwise

variable {J R κ : Type*} [Fintype J] [DecidableEq J] [Fintype R] [Fintype κ]

/-- **Supporting prices of a separable concave consumption problem with a finitely generated cone
of trades.** The generators `g k` are pairs of a change of consumption and a residual; every
residual can be produced (`hsurj`). Utilities are concave and nondecreasing on upper sets, strictly
increasing on the coordinates `S`, and every unit of consumption can be exchanged for consumption
on `S` (`hex`). If `zs` is optimal among the changes leaving no residual, and either some such
change reaches the interior of every domain or `zs` is at the bottom of every domain, there are
prices `π > 0` and `τ` with `π · d + τ · ρ ≤ 0` on the cone, at which `zs` is optimal in the budget
set `π · z ≤ π · zs`. -/
theorem exists_pos_supporting_price (g : κ → (J → ℝ) × (R → ℝ))
    (hsurj : ∀ r : R → ℝ, ∃ x : κ → ℝ, 0 ≤ x ∧ (∑ k, x k • g k).2 = r)
    {D : J → Set ℝ} {u : J → ℝ → ℝ} (hup : ∀ j, IsUpperSet (D j))
    (hconc : ∀ j, ConcaveOn ℝ (D j) (u j)) (hmono : ∀ j, MonotoneOn (u j) (D j))
    {S : Set J} (hstrict : ∀ j ∈ S, StrictMonoOn (u j) (D j))
    (hex : ∀ j, ∃ w : J → ℝ, 0 ≤ w ∧ w ≠ 0 ∧ (∀ i ∉ S, w i = 0) ∧
      ∃ x : κ → ℝ, 0 ≤ x ∧ ∑ k, x k • g k = (w - Pi.single (M := fun _ ↦ ℝ) j 1, 0))
    {zs : J → ℝ} (hzs : ∀ j, zs j ∈ D j)
    (hopt : ∀ x : κ → ℝ, 0 ≤ x → (∑ k, x k • g k).2 = 0 →
      (∀ j, zs j + (∑ k, x k • g k).1 j ∈ D j) →
      ∑ j, u j (zs j + (∑ k, x k • g k).1 j) ≤ ∑ j, u j (zs j))
    (hqual : (∃ x : κ → ℝ, 0 ≤ x ∧ (∑ k, x k • g k).2 = 0 ∧
        ∀ j, ∃ s ∈ D j, s < zs j + (∑ k, x k • g k).1 j) ∨
      ∀ j, ∀ s ∈ D j, zs j ≤ s) :
    ∃ π : J → ℝ, ∃ τ : R → ℝ, (∀ j, 0 < π j) ∧
      (∀ k, ∑ j, π j * (g k).1 j + ∑ r, τ r * (g k).2 r ≤ 0) ∧
      ∀ z : J → ℝ, (∀ j, z j ∈ D j) → ∑ j, π j * z j ≤ ∑ j, π j * zs j →
        ∑ j, u j (z j) ≤ ∑ j, u j (zs j) := by
  classical
  -- The cone of trades, and the prices read off a linear functional.
  let L : (κ → ℝ) →ₗ[ℝ] (J → ℝ) × (R → ℝ) := Fintype.linearCombination ℝ g
  have hL (x : κ → ℝ) : L x = ∑ k, x k • g k := Fintype.linearCombination_apply ℝ g x
  let K : Set ((J → ℝ) × (R → ℝ)) := L '' Ici 0
  have hKmem (x : κ → ℝ) (hx : 0 ≤ x) : ∑ k, x k • g k ∈ K := ⟨x, hx, hL x⟩
  have hgen (k : κ) : g k ∈ K :=
    ⟨Pi.single k 1, by simp, by simp [hL, Pi.single_apply, ite_smul]⟩
  have hKsmul {y} (hy : y ∈ K) {c : ℝ} (hc : 0 ≤ c) : c • y ∈ K := by
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨c • x, mem_Ici.2 (smul_nonneg hc hx), map_smul L c x⟩
  have hKconv : Convex ℝ K := (convex_Ici 0).linear_image L
  let price (f : StrongDual ℝ ((J → ℝ) × (R → ℝ))) (j : J) : ℝ := f (Pi.single j 1, 0)
  let residual (f : StrongDual ℝ ((J → ℝ) × (R → ℝ))) (r : R) : ℝ := f (0, Pi.single r 1)
  have hsplit (f : StrongDual ℝ ((J → ℝ) × (R → ℝ))) (y : (J → ℝ) × (R → ℝ)) :
      f y = ∑ j, price f j * y.1 j + ∑ r, residual f r * y.2 r := by
    have h₁ := LinearMap.pi_apply_eq_sum_univ
      (f.toLinearMap ∘ₗ LinearMap.inl ℝ (J → ℝ) (R → ℝ)) y.1
    have h₂ := LinearMap.pi_apply_eq_sum_univ
      (f.toLinearMap ∘ₗ LinearMap.inr ℝ (J → ℝ) (R → ℝ)) y.2
    have hJ (i : J) : (fun k ↦ if i = k then (1 : ℝ) else 0) = Pi.single i 1 := by
      funext k
      simp [Pi.single_apply, eq_comm]
    have hR (i : R) : (fun k ↦ if i = k then (1 : ℝ) else 0) = Pi.single i 1 := by
      funext k
      simp [Pi.single_apply, eq_comm]
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
      ContinuousLinearMap.coe_coe, hJ, hR, smul_eq_mul] at h₁ h₂
    have : f y = f (y.1, 0) + f (0, y.2) := by rw [← map_add]; simp
    rw [this, h₁, h₂]
    simp only [price, residual, mul_comm]
  -- It is enough to find prices positive on `S` that support the strictly better consumptions.
  have hlink {f : StrongDual ℝ ((J → ℝ) × (R → ℝ))} (hfK : ∀ y ∈ K, f y ≤ 0)
      (hS : ∀ i ∈ S, 0 < price f i) (j : J) : 0 < price f j := by
    obtain ⟨w, hw, hw0, hwS, x, hx, hxw⟩ := hex j
    have h := hfK _ (hKmem x hx)
    rw [hxw, hsplit] at h
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero] at h
    rw [Finset.sum_eq_single j (f := fun i ↦ price f i * Pi.single (M := fun _ ↦ ℝ) j 1 i)
      (fun i _ hi ↦ by simp [hi]) (by simp), Pi.single_eq_same, mul_one, sub_nonpos] at h
    refine lt_of_lt_of_le (Finset.sum_pos' (fun i _ ↦ ?_) ?_) h
    · by_cases hi : i ∈ S
      · exact mul_nonneg (hS i hi).le (hw i)
      · simp [hwS i hi]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
      have hiS : i ∈ S := by_contra fun h ↦ hi (hwS i h)
      exact ⟨i, Finset.mem_univ i, mul_pos (hS i hiS) ((hw i).lt_of_ne' hi)⟩
  rcases hqual with ⟨xm, hxm, hxm0, hroom⟩ | hbot
  swap
  · -- `zs` is at the bottom: Farkas separates the cone from the positive consumption directions.
    let Δ : Set (J → ℝ) := {w | 0 ≤ w ∧ ∑ i, w i = 1}
    have hΔconv : Convex ℝ Δ := fun a ha b hb s t hs ht hst ↦
      ⟨add_nonneg (smul_nonneg hs ha.1) (smul_nonneg ht hb.1), by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, ha.2, hb.2, hst]⟩
    have hΔ : IsCompact Δ := by
      refine (isCompact_Icc (a := (0 : J → ℝ)) (b := 1)).of_isClosed_subset
        (isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)) fun w hw ↦
        ⟨hw.1, fun i ↦ ?_⟩
      exact (Finset.single_le_sum (fun k _ ↦ hw.1 k) (Finset.mem_univ i)).trans_eq hw.2
    have hsingleΔ (j : J) : Pi.single j 1 ∈ Δ :=
      ⟨Pi.single_nonneg.2 zero_le_one, by simp⟩
    have hdisj : Disjoint (LinearMap.inl ℝ (J → ℝ) (R → ℝ) '' Δ) K := by
      rw [Set.disjoint_left]
      rintro _ ⟨w, hw, rfl⟩ ⟨x, hx, hxw⟩
      rw [LinearMap.inl_apply] at hxw
      obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, w j ≠ 0 :=
        Finset.exists_ne_zero_of_sum_ne_zero (hw.2.trans_ne one_ne_zero)
      obtain ⟨v, hv, hv0, hvS, x', hx', hxv⟩ := hex j
      have hsum : ∑ k, (x + w j • x') k • g k = (w + w j • (v - Pi.single j 1), 0) := by
        simp only [← hL, map_add, map_smul, hxw]
        rw [hL, hxv]
        simp
      have hd (i : J) : 0 ≤ (w + w j • (v - Pi.single (M := fun _ ↦ ℝ) j 1)) i := by
        have hwv : 0 ≤ w j * v i := mul_nonneg (hw.1 j) (hv i)
        have hwi : 0 ≤ w i := hw.1 i
        by_cases hij : i = j
        · subst hij
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul,
            mul_sub, mul_one]
          linarith
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_of_ne hij,
            sub_zero, smul_eq_mul]
          linarith
      have hmem (i : J) : zs i + (w + w j • (v - Pi.single (M := fun _ ↦ ℝ) j 1)) i ∈ D i :=
        hup i (le_add_of_nonneg_right (hd i)) (hzs i)
      have h := hopt (x + w j • x') (add_nonneg hx (smul_nonneg (hw.1 j) hx'))
        (by rw [hsum]) (by rwa [hsum])
      rw [hsum] at h
      -- some coordinate of `S` strictly increases
      obtain ⟨i, hiv⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.1 hv0
      have hiS : i ∈ S := by_contra fun h ↦ hiv (hvS i h)
      have hi : 0 < (w + w j • (v - Pi.single (M := fun _ ↦ ℝ) j 1)) i := by
        have hwv : 0 < w j * v i :=
          mul_pos ((hw.1 j).lt_of_ne' hj) ((hv i).lt_of_ne' hiv)
        have hwi : 0 ≤ w i := hw.1 i
        by_cases hij : i = j
        · subst hij
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul,
            mul_sub, mul_one]
          linarith
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_of_ne hij,
            sub_zero, smul_eq_mul]
          linarith
      exact h.not_gt (Finset.sum_lt_sum
        (fun i _ ↦ hmono i (hzs i) (hmem i) (le_add_of_nonneg_right (hd i)))
        ⟨i, Finset.mem_univ i, hstrict i hiS (hzs i) (hmem i) (lt_add_of_pos_right _ hi)⟩)
    let C : ProperCone ℝ ((J → ℝ) × (R → ℝ)) :=
      { carrier := K
        add_mem' := fun {a b} ha hb ↦ by
          obtain ⟨x, hx, rfl⟩ := ha
          obtain ⟨y, hy, rfl⟩ := hb
          exact ⟨x + y, mem_Ici.2 (add_nonneg hx hy), map_add L x y⟩
        zero_mem' := ⟨0, le_refl (0 : κ → ℝ), map_zero L⟩
        smul_mem' := fun c _ hy ↦ hKsmul hy c.2
        isClosed' := isClosed_image_Ici_zero L }
    obtain ⟨f, hfC, hfs⟩ := C.hyperplane_separation
      (hΔconv.linear_image _) (hΔ.image (continuous_id.prodMk continuous_const)) hdisj
    have hfK (y) (hy : y ∈ K) : (-f) y ≤ 0 := neg_nonpos.2 (hfC y hy)
    have hpos (j : J) : 0 < price (-f) j :=
      neg_pos.2 (hfs _ ⟨Pi.single j 1, hsingleΔ j, rfl⟩)
    refine ⟨price (-f), residual (-f), hpos, fun k ↦ hsplit (-f) (g k) ▸ hfK _ (hgen k),
      fun z hz hcost ↦ ?_⟩
    have hle : zs ≤ z := fun j ↦ hbot j (z j) (hz j)
    have hzero : ∀ j ∈ Finset.univ, price (-f) j * (z j - zs j) = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hpos j).le (sub_nonneg.2 (hle j))).1 (le_antisymm ?_ ?_)
      · simpa only [mul_sub, Finset.sum_sub_distrib, sub_nonpos] using hcost
      · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hpos j).le (sub_nonneg.2 (hle j))
    have : z = zs := funext fun j ↦
      sub_eq_zero.1 ((mul_eq_zero.1 (hzero j (Finset.mem_univ j))).resolve_left (hpos j).ne')
    rw [this]
  -- Some feasible change is interior: separate the strictly better consumptions from the cone.
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact ⟨0, 0, fun j ↦ isEmptyElim j, by simp, fun z _ _ ↦ by simp⟩
  let U (d : J → ℝ) : ℝ := ∑ j, u j (zs j + d j)
  let B : Set (J → ℝ) := {d | ∀ j, zs j + d j ∈ D j}
  have hB : Convex ℝ B := fun a ha b hb s t hs ht hst j ↦ by
    have h := (hconc j).1 (ha j) (hb j) hs ht hst
    rwa [show s • (zs j + a j) + t • (zs j + b j) = zs j + (s • a + t • b) j by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination zs j * hst] at h
  have hU : ConcaveOn ℝ B U := by
    refine ⟨hB, fun a ha b hb s t hs ht hst ↦ ?_⟩
    simp only [U, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h := (hconc j).2 (ha j) (hb j) hs ht hst
    rwa [show s • (zs j + a j) + t • (zs j + b j) = zs j + (s • a + t • b) j by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination zs j * hst] at h
  let better : Set (J → ℝ) := {d ∈ B | U 0 < U d}
  have hbetter : Convex ℝ better := hU.convex_gt (U 0)
  have h0B : (0 : J → ℝ) ∈ B := fun j ↦ by simpa using hzs j
  have hadd {d : J → ℝ} (hd : d ∈ B) {e : J → ℝ} (he : 0 ≤ e) : d + e ∈ B ∧ U d ≤ U (d + e) := by
    have hle (j : J) : zs j + d j ≤ zs j + (d + e) j := by
      have hej : 0 ≤ e j := he j
      simp only [Pi.add_apply]
      linarith
    exact ⟨fun j ↦ hup j (hle j) (hd j),
      Finset.sum_le_sum fun j _ ↦ hmono j (hd j) (hup j (hle j) (hd j)) (hle j)⟩
  have hsingle {j : J} (hj : j ∈ S) : (Pi.single j 1 : J → ℝ) ∈ better := by
    have he : (0 : J → ℝ) ≤ Pi.single j 1 := Pi.single_nonneg.2 zero_le_one
    have hmem := (hadd h0B he).1
    rw [zero_add] at hmem
    have hle (i : J) : zs i ≤ zs i + Pi.single (M := fun _ ↦ ℝ) j 1 i :=
      le_add_of_nonneg_right (he i)
    refine ⟨hmem, ?_⟩
    simp only [U, Pi.zero_apply, add_zero]
    exact Finset.sum_lt_sum (fun i _ ↦ hmono i (hzs i) (hmem i) (hle i))
      ⟨j, Finset.mem_univ j, hstrict j hj (hzs j) (hmem j) (by simp)⟩
  -- A strictly better consumption has no residual, so it lies outside the cone.
  let T : Set ((J → ℝ) × (R → ℝ)) := LinearMap.inl ℝ (J → ℝ) (R → ℝ) '' better
  have hdis : (0 : (J → ℝ) × (R → ℝ)) ∉ T - K := by
    rintro ⟨_, ⟨d, hd, rfl⟩, _, ⟨x, hx, rfl⟩, h⟩
    have hxd : ∑ k, x k • g k = (d, 0) := (hL x) ▸ (sub_eq_zero.1 h).symm
    have h := hopt x hx (by rw [hxd]) (by rw [hxd]; exact hd.1)
    rw [hxd] at h
    exact hd.2.not_ge (by simpa [U] using h)
  have hSne : S.Nonempty := by
    obtain ⟨w, -, hw0, hwS, -⟩ := hex (Classical.arbitrary J)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
    exact ⟨i, by_contra fun h ↦ hi (hwS i h)⟩
  obtain ⟨i₀, hi₀⟩ := hSne
  obtain ⟨f, hf0, hf⟩ := exists_ne_zero_nonneg_of_zero_notMem
    ((hbetter.linear_image _).sub hKconv)
    ⟨_, Set.sub_mem_sub (mem_image_of_mem _ (hsingle hi₀))
      ⟨0, le_refl (0 : κ → ℝ), map_zero L⟩⟩ hdis
  have hsep {d} (hd : d ∈ better) {y} (hy : y ∈ K) : f y ≤ f (d, 0) := by
    have := hf _ (Set.sub_mem_sub (mem_image_of_mem _ hd) hy)
    rwa [map_sub, sub_nonneg] at this
  -- `f` is nonnegative on the better set and nonpositive on the cone.
  have hfB (d) (hd : d ∈ better) : 0 ≤ f (d, 0) := by
    simpa using hsep hd (y := 0) ⟨0, le_refl (0 : κ → ℝ), map_zero L⟩
  have hfK (y) (hy : y ∈ K) : f y ≤ 0 := by
    by_contra! h
    have hd := hsingle hi₀
    have := hsep hd (hKsmul hy (c := (f (Pi.single i₀ 1, 0) + 1) / f y)
      (div_nonneg (add_nonneg (hfB _ hd) zero_le_one) h.le))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h.ne'] at this
    linarith
  have hf_d (d : J → ℝ) : f (d, 0) = ∑ j, price f j * d j := by simp [hsplit f]
  have hprice (j : J) : 0 ≤ price f j := by
    have hd := hsingle hi₀
    have h := hadd hd.1 (e := Pi.single j 1) (Pi.single_nonneg.2 zero_le_one)
    have h₁ := hfB _ ⟨h.1, hd.2.trans_le h.2⟩
    -- scale the strictly better direction down to isolate coordinate `j`
    by_contra! hneg
    have hfi : 0 ≤ f (Pi.single i₀ 1, 0) := hfB _ hd
    set t := (f (Pi.single i₀ 1, 0) + 1) / -price f j with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (neg_pos.2 hneg).le
    have h' := hadd hd.1 (e := t • Pi.single j 1)
      (smul_nonneg ht0 (Pi.single_nonneg.2 zero_le_one))
    have h₂ := hfB _ ⟨h'.1, hd.2.trans_le h'.2⟩
    have : f (Pi.single i₀ 1 + t • Pi.single j 1, 0)
        = f (Pi.single i₀ 1, 0) + t * price f j := by
      rw [show ((Pi.single i₀ 1 + t • Pi.single j 1, 0) : (J → ℝ) × (R → ℝ))
        = (Pi.single i₀ 1, 0) + t • (Pi.single j 1, 0) by simp, map_add, map_smul, smul_eq_mul]
    have htp : t * price f j = -(f (Pi.single i₀ 1, 0) + 1) := by
      rw [ht, div_neg, neg_mul, div_mul_cancel₀ _ hneg.ne]
    rw [this, htp] at h₂
    linarith
  -- Mixing with the interior change keeps a better consumption, now strictly inside every domain.
  set dm : J → ℝ := (∑ k, xm k • g k).1 with hdm
  have hxm' : ∑ k, xm k • g k = (dm, 0) := Prod.ext rfl hxm0
  have hdmB : dm ∈ B := fun j ↦ by
    obtain ⟨s, hs, hlt⟩ := hroom j
    exact hup j hlt.le hs
  have hfm : f (dm, 0) ≤ 0 := hxm' ▸ hfK _ (hKmem xm hxm)
  -- a small move from `d ∈ better` towards a point of `B` stays in `better`
  have hmix {d e : J → ℝ} (hd : d ∈ better) (he : e ∈ B) :
      ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ (1 - θ) • d + θ • e ∈ better := by
    have hev : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Ioi 0), U 0 < (1 - θ) * U d + θ * U e := by
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      have : Filter.Tendsto (fun θ : ℝ ↦ (1 - θ) * U d + θ * U e) (nhds 0) (nhds (U d)) := by
        have h : Continuous fun θ : ℝ ↦ (1 - θ) * U d + θ * U e := by fun_prop
        simpa using h.tendsto 0
      exact this.eventually_const_lt hd.2
    obtain ⟨θ, ⟨hθU, hθ1⟩, hθ0⟩ := ((hev.and (eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds one_pos))).and self_mem_nhdsWithin).exists
    have h1 : 0 ≤ 1 - θ := sub_nonneg.2 hθ1
    have h0 : 0 ≤ θ := (mem_Ioi.1 hθ0).le
    have hsum : 1 - θ + θ = 1 := sub_add_cancel 1 θ
    exact ⟨θ, hθ0, hθ1, hB hd.1 he h1 h0 hsum, hθU.trans_le (hU.2 hd.1 he h1 h0 hsum)⟩
  have hpos (j : J) : 0 < price f j := by
    refine hlink hfK (fun i hi ↦ (hprice i).lt_of_ne' fun hzero ↦ hf0 ?_) j
    have hd := hsingle hi
    obtain ⟨θ, hθ0, hθ1, hmem⟩ := hmix hd hdmB
    set d := (1 - θ) • Pi.single i 1 + θ • dm with hddef
    have hfd : f (d, 0) = 0 := by
      refine le_antisymm ?_ (hfB _ hmem)
      have : f (d, 0) = (1 - θ) * price f i + θ * f (dm, 0) := by
        rw [show ((d, 0) : (J → ℝ) × (R → ℝ))
          = (1 - θ) • (Pi.single i 1, 0) + θ • (dm, 0) by simp [hddef], map_add, map_smul,
          map_smul, smul_eq_mul, smul_eq_mul]
      rw [this, hzero, mul_zero, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos hθ0.le hfm
    have hall (k : J) : price f k = 0 := by
      refine le_antisymm ?_ (hprice k)
      obtain ⟨s, hs, hlt⟩ := hroom k
      -- `d` is strictly inside the domain of `k`
      set s' := (1 - θ) * (zs k + Pi.single (M := fun _ ↦ ℝ) i 1 k) + θ * s with hs'
      have hs'D : s' ∈ D k := (hconc k).1 (hd.1 k) hs (sub_nonneg.2 hθ1) hθ0.le
        (sub_add_cancel 1 θ)
      have hs'lt : s' < zs k + d k := by
        have := mul_lt_mul_of_pos_left hlt hθ0
        simp only [hs', hddef, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      set e := d - Pi.single k (zs k + d k - s') with he
      have heB : e ∈ B := fun l ↦ by
        by_cases hlk : l = k
        · subst hlk
          rwa [show zs l + e l = s' by simp [he]; ring]
        · simpa [he, hlk] using hmem.1 l
      obtain ⟨η, hη0, -, hmem'⟩ := hmix hmem heB
      have h := hfB _ hmem'
      rw [show (((1 - η) • d + η • e, 0) : (J → ℝ) × (R → ℝ))
        = (d, 0) - (η * (zs k + d k - s')) • (Pi.single k 1, 0) by
          refine Prod.ext (funext fun l ↦ ?_) (by simp)
          by_cases hlk : l = k
          · subst hlk
            simp [he]
            ring
          · simp [he, hlk]
            ring,
        map_sub, map_smul, hfd, zero_sub, smul_eq_mul, Left.nonneg_neg_iff] at h
      exact nonpos_of_mul_nonpos_right h (mul_pos hη0 (sub_pos.2 hs'lt))
    -- all prices vanish, so the residual prices vanish too
    have hres (r : R → ℝ) : f (0, r) ≤ 0 := by
      obtain ⟨x, hx, hxr⟩ := hsurj r
      have h := hfK _ (hKmem x hx)
      rw [hsplit] at h ⊢
      simpa [hall, hxr] using h
    refine ContinuousLinearMap.ext fun y ↦ ?_
    have h₁ := hres y.2
    have h₂ := hres (-y.2)
    rw [show ((0, -y.2) : (J → ℝ) × (R → ℝ)) = -(0, y.2) by simp, map_neg] at h₂
    have : f (0, y.2) = 0 := by linarith
    rw [hsplit f (0, y.2)] at this
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at this
    rw [hsplit f y, this]
    simp [hall]
  refine ⟨price f, residual f, hpos, fun k ↦ hsplit f (g k) ▸ hfK _ (hgen k), fun z hz hcost ↦ ?_⟩
  by_contra! hbetterz
  set d := z - zs with hddef
  have hdz (j : J) : zs j + d j = z j := by simp [hddef]
  have hd : d ∈ better := ⟨fun j ↦ by rw [hdz]; exact hz j, by simpa [U, hdz] using hbetterz⟩
  have hfd : f (d, 0) = 0 := by
    refine le_antisymm ?_ (hfB _ hd)
    simpa only [hf_d, hddef, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_nonpos] using hcost
  by_cases hfloor : ∀ j, ∀ s ∈ D j, z j ≤ s
  · -- at the bottom of every domain, `z ≤ zs`, and equal cost forces `z = zs`
    have hle (j : J) : z j ≤ zs j := hfloor j _ (hzs j)
    have hzero : ∀ j ∈ Finset.univ, price f j * (zs j - z j) = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hpos j).le (sub_nonneg.2 (hle j))).1 ?_
      have h0 : ∑ j, price f j * d j = 0 := hf_d d ▸ hfd
      rw [← neg_eq_zero.2 h0, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [hddef]; ring
    have : z = zs := funext fun j ↦
      (sub_eq_zero.1 ((mul_eq_zero.1 (hzero j (Finset.mem_univ j))).resolve_left (hpos j).ne')).symm
    exact hbetterz.ne' (by rw [this])
  · push Not at hfloor
    obtain ⟨k, s, hs, hlt⟩ := hfloor
    set e := d - Pi.single k (z k - s) with he
    have heB : e ∈ B := fun l ↦ by
      by_cases hlk : l = k
      · subst hlk
        rwa [show zs l + e l = s by simp [he, hddef]]
      · simpa [he, hlk] using hd.1 l
    obtain ⟨η, hη0, -, hmem'⟩ := hmix hd heB
    have h := hfB _ hmem'
    rw [show (((1 - η) • d + η • e, 0) : (J → ℝ) × (R → ℝ))
      = (d, 0) - (η * (z k - s)) • (Pi.single k 1, 0) by
        refine Prod.ext (funext fun l ↦ ?_) (by simp)
        by_cases hlk : l = k
        · subst hlk
          simp [he]
          ring
        · simp [he, hlk]
          ring,
      map_sub, map_smul, hfd, zero_sub, smul_eq_mul, Left.nonneg_neg_iff] at h
    exact (mul_pos (mul_pos hη0 (sub_pos.2 hlt)) (hpos k)).not_ge h

end MathFinLib
