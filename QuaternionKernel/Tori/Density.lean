/-
Copyright 2026 Brandon Barker.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import QuaternionKernel.Tori.Idele
public import QuaternionKernel.Detect.Select
public import QuaternionKernel.Squares.Rank

/-!
# A lower bound for the density of the primes of a quadratic extension above a Frobenius class
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open NumberField IsDedekindDomain Filter Topology

namespace Inputs.Tor

open QuaternionKernel.Detect

noncomputable section

open Classical

variable {K : Type} [Field K] [NumberField K]

/-- `f` has mean at least `a`. -/
def Mean (a : ℝ) (f : Prime' K → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), ∃ F₀ : Finset (Prime' K), ∀ F, F₀ ⊆ F →
    a * ∑ v ∈ F, wt s v.asIdeal - C ≤ ∑ v ∈ F, f v * wt s v.asIdeal

theorem Mean.of_bounded {f : Prime' K → ℝ} (h : Bounded f) : Mean 0 f := by
  obtain ⟨C, h⟩ := h
  exact ⟨C, h.mono fun s ⟨F, hF⟩ => ⟨F, fun G hG => by
    have := (abs_le.1 (hF G hG)).1; linarith⟩⟩

theorem Mean.add {a b : ℝ} {f g : Prime' K → ℝ} (hf : Mean a f) (hg : Mean b g) :
    Mean (a + b) fun v => f v + g v := by
  obtain ⟨C, hf⟩ := hf
  obtain ⟨D, hg⟩ := hg
  refine ⟨C + D, ?_⟩
  filter_upwards [hf, hg] with s ⟨F, h1⟩ ⟨G, h2⟩
  refine ⟨F ∪ G, fun H hH => ?_⟩
  rw [Finset.union_subset_iff] at hH
  simp only [add_mul, Finset.sum_add_distrib]
  linarith [h1 H hH.1, h2 H hH.2]

theorem Mean.sum {ι : Type} (T : Finset ι) (a : ι → ℝ) (f : ι → Prime' K → ℝ)
    (h : ∀ i ∈ T, Mean (a i) (f i)) : Mean (∑ i ∈ T, a i) fun v => ∑ i ∈ T, f i v := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, Eventually.of_forall fun _ => ⟨∅, fun _ _ => by simp⟩⟩
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i T)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Mean.congr {a : ℝ} {f g : Prime' K → ℝ} (hf : Mean a f) (h : ∀ v, f v = g v) :
    Mean a g := funext h ▸ hf

theorem Mean.mono {a b : ℝ} {f : Prime' K → ℝ} (hf : Mean a f) (h : b ≤ a) : Mean b f := by
  obtain ⟨C, hf⟩ := hf
  refine ⟨C, hf.mono fun s ⟨F, hF⟩ => ⟨F, fun G hG => ?_⟩⟩
  have : 0 ≤ ∑ v ∈ G, wt s v.asIdeal := Finset.sum_nonneg fun _ _ => wt_nonneg _ _
  nlinarith [hF G hG]

section Frob

variable {ι : Type} [Fintype ι] {b : ι → 𝓞 K} {ε : ι → Bool}

/-- The expansion of the indicator of a Frobenius class. -/
def ind' (b : ι → 𝓞 K) (ε : ι → Bool) (v : Prime' K) : ℝ :=
  ∑ T : Finset ι, (∏ i ∈ T, sgn (ε i)) * chi v (∏ i ∈ T, b i)

theorem ind'_eq {v : Prime' K} (hv : ∀ i, b i ∉ v.asIdeal) :
    ind' b ε v = if ∀ i, (ResSq v (b i) ↔ ε i = true) then 2 ^ Fintype.card ι else 0 := by
  rw [← prod_one_add_chi, Finset.prod_one_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_mul_distrib, ← (chi_prod T b fun i _ => hv i).2]

theorem mean_ind' (hc : Consistent b ε) : Mean 1 (ind' b ε) := by
  let a : Finset ι → ℝ := fun T => if IsSquare ((∏ i ∈ T, b i : 𝓞 K) : K) then 1 else 0
  have ha : (1 : ℝ) ≤ ∑ T, a T := by
    have := Finset.single_le_sum (f := a) (s := Finset.univ)
      (fun T _ => by simp only [a]; split_ifs <;> norm_num) (Finset.mem_univ ∅)
    simpa [a] using this
  refine (Mean.sum Finset.univ a (fun T v => (∏ i ∈ T, sgn (ε i)) * chi v (∏ i ∈ T, b i))
    fun T _ => ?_).mono ha
  by_cases h : IsSquare ((∏ i ∈ T, b i : 𝓞 K) : K)
  · refine ⟨0, Eventually.of_forall fun s => ⟨∅, fun F _ => ?_⟩⟩
    simp only [a, ite_eq_left h, prod_sgn, ite_eq_left (hc.2 T h), chi,
      ite_eq_left (resSq_of_isSquare h)]
    simp
  · simp only [a, ite_eq_right h]
    exact Mean.of_bounded ((bounded_chi h).smul _)

theorem mean_ind'_mul {c : 𝓞 K}
    (hind : ∀ T : Finset ι, ¬ IsSquare ((c * ∏ i ∈ T, b i : 𝓞 K) : K)) :
    Mean 0 fun v => ind' b ε v * chi v c := by
  have := Bounded.sum (Finset.univ : Finset (Finset ι))
    (fun T v => (∏ i ∈ T, sgn (ε i)) * (chi v (∏ i ∈ T, b i) * chi v c)) fun T _ => by
    have h0 : c * ∏ i ∈ T, b i ≠ 0 := fun h => hind T (by rw [h]; exact ⟨0, by simp⟩)
    refine (((bounded_chi (hind T)).add (bounded_of_finite
      (f := fun v => chi v (∏ i ∈ T, b i) * chi v c - chi v (c * ∏ i ∈ T, b i))
      (finite_mem h0) fun v hv => ?_)).smul (∏ i ∈ T, sgn (ε i))).mono fun v => by ring
    rw [chi_mul (fun h => hv (v.asIdeal.mul_mem_right _ h))
      (fun h => hv (v.asIdeal.mul_mem_left _ h))]
    ring
  refine (Mean.of_bounded this).congr fun v => ?_
  simp only [ind', Finset.sum_mul, mul_assoc]

theorem abs_ind'_le (v : Prime' K) : |ind' b ε v| ≤ 2 ^ Fintype.card ι := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ T : Finset ι, |(∏ i ∈ T, sgn (ε i)) * chi v (∏ i ∈ T, b i)|
      ≤ ∑ _T : Finset ι, (1 : ℝ) := Finset.sum_le_sum fun T _ => by
        rw [prod_sgn]; unfold chi; split_ifs <;> simp
    _ = _ := by simp

end Frob

section Ext

variable {d : K} [Fact (¬ IsSquare d)]

open QuaternionKernel.Squares (QE toQ scE cjE rtE rtE_mul cjE_rtE)

theorem finrank_QE : Module.finrank K (QE d) = 2 :=
  (toQ (F := d)).toLinearEquiv.finrank_eq.trans (QuadraticAlgebra.finrank_eq_two _ _)

/-- An integral square root of `c` in `K(√d)`. -/
theorem exists_theta {c : 𝓞 K} (hc : IsSquare (d * c)) :
    ∃ θ : 𝓞 (QE d), θ * θ = algebraMap (𝓞 K) (𝓞 (QE d)) c ∧ cjE (θ : QE d) = -θ := by
  obtain ⟨u, hu⟩ := hc
  have hd : d ≠ 0 := QuaternionKernel.Squares.F_ne_zero
  set θ : QE d := scE (u / d) * rtE d
  have hθ : θ * θ = scE (c : K) := by
    have : (c : K) = u / d * (u / d) * d := by field_simp; linear_combination hu
    have e : (scE (u / d * (u / d) * d) : QE d) = scE (u / d) * scE (u / d) * scE d := by
      simp only [scE, map_mul]
    rw [this, e, ← rtE_mul]; ring
  have hi : IsIntegral ℤ θ := IsIntegral.of_pow two_pos (by
    rw [sq, hθ]; exact (algebraMap (𝓞 K) (𝓞 (QE d)) c).2)
  refine ⟨⟨θ, hi⟩, RingOfIntegers.ext hθ, ?_⟩
  change cjE θ = -θ
  rw [map_mul, cjE_rtE, AlgEquiv.commutes, mul_neg]

theorem sum_above_QE {c : 𝓞 K} (hc : IsSquare (d * c)) (s : ℝ) {v : Prime' K}
    (hv : QuaternionKernel.Detect.Good v c) :
    (1 + chi v c) * wt s v.asIdeal ≤ ∑ w ∈ above (QE d) v, wt s w.asIdeal := by
  obtain ⟨θ, hθ, hσθ⟩ := exists_theta hc
  let σ : 𝓞 (QE d) →+* 𝓞 (QE d) := RingOfIntegers.mapRingHom (cjE (F := d)).toAlgHom.toRingHom
  have := (sum_above (finrank_QE (d := d)) hθ σ
    (fun x => ⟨σ x, RingOfIntegers.ext (QuaternionKernel.Squares.cjE_cjE (x : QE d))⟩)
    (RingOfIntegers.ext hσθ) (fun x => RingOfIntegers.ext (QuaternionKernel.Squares.cjE_sc (x : K))) s hv).1
  linarith

theorem sum_biUnion_above (s : ℝ) (F : Finset (Prime' K)) :
    ∑ w ∈ F.biUnion (above (QE d)), wt s w.asIdeal =
      ∑ v ∈ F, ∑ w ∈ above (QE d) v, wt s w.asIdeal :=
  Finset.sum_biUnion fun _ _ _ _ hne => Finset.disjoint_left.2 fun _ h h' =>
    hne ((mem_above_iff.1 h).symm.trans (mem_above_iff.1 h'))

/-- The primes of `K(√d)` above a Frobenius class have density at least `2^{-|ι|}`. -/
theorem dense_above {ι : Type} [Fintype ι] {b : ι → 𝓞 K} {ε : ι → Bool}
    (hb : Consistent b ε) {c : 𝓞 K} (hc0 : c ≠ 0) (hc : IsSquare (d * c))
    (hind : ∀ T : Finset ι, ¬ IsSquare ((c * ∏ i ∈ T, b i : 𝓞 K) : K))
    (A : Finset (Prime' K)) :
    Dense' (2 ^ Fintype.card ι) {w : Prime' (QE d) |
      w.under (𝓞 K) ∈ FrobClass b ε ∧ w.under (𝓞 K) ∉ A} := by
  obtain ⟨C, hC⟩ := (mean_ind' hb).add (mean_ind'_mul (ε := ε) hind)
  obtain ⟨M, hM, hK⟩ := prime_sum_bounds K
  have hbad : {v : Prime' K | ¬ (QuaternionKernel.Detect.Good v c ∧ ∀ i, b i ∉ v.asIdeal)}.Finite := by
    refine ((finite_not_good hc0).union
      (Set.finite_iUnion fun i => finite_mem (hb.1 i))).subset fun v hv => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists,
      not_not] at h
    exact hv h
  set B := A ∪ hbad.toFinset
  set r : ℝ := 2 ^ Fintype.card ι
  have hr : 0 < r := by positivity
  refine ⟨(C + M + 2 * r * B.card) / r, ?_⟩
  filter_upwards [hC, hK, self_mem_nhdsWithin] with s ⟨F₀, h0⟩ ⟨_, _, F₁, h1⟩ (hs : 1 < s)
  set F := F₀ ∪ F₁
  refine ⟨(F.filter fun v => v ∈ FrobClass b ε ∧ v ∉ A).biUnion (above (QE d)),
    fun w hw => ?_, ?_⟩
  · obtain ⟨v, hv, hw⟩ := Finset.mem_biUnion.1 hw
    show w.under (𝓞 K) ∈ FrobClass b ε ∧ w.under (𝓞 K) ∉ A
    rw [mem_above_iff.1 hw]
    exact (Finset.mem_filter.1 hv).2
  rw [sum_biUnion_above]
  have h2 := h0 F Finset.subset_union_left
  have h3 : lam s - M ≤ ∑ v ∈ F, wt s v.asIdeal :=
    h1.trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
      fun _ _ _ => wt_nonneg _ _)
  have key : ∀ v : Prime' K, (ind' b ε v + ind' b ε v * chi v c) * wt s v.asIdeal ≤
      r * (if v ∈ FrobClass b ε ∧ v ∉ A then ∑ w ∈ above (QE d) v, wt s w.asIdeal else 0) +
        if v ∈ B then 2 * r else 0 := by
    intro v
    have w0 := wt_nonneg s v.asIdeal
    have w1 : wt s v.asIdeal ≤ 1 := by linarith [wt_le_half hs.le v]
    by_cases hv : v ∈ B
    · rw [ite_eq_left hv]
      have hle : ind' b ε v + ind' b ε v * chi v c ≤ 2 * r := by
        have := abs_le.1 (abs_ind'_le (b := b) (ε := ε) v)
        unfold chi; split_ifs <;> linarith
      have hnn : 0 ≤ r * (if v ∈ FrobClass b ε ∧ v ∉ A then
          ∑ w ∈ above (QE d) v, wt s w.asIdeal else 0) :=
        mul_nonneg hr.le (by split_ifs; exacts [Finset.sum_nonneg fun _ _ => wt_nonneg _ _, le_rfl])
      nlinarith
    · rw [ite_eq_right hv, add_zero]
      rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hv
      obtain ⟨hA, hg, hbv⟩ := hv
      rw [ind'_eq hbv]
      by_cases hcl : ∀ i, (ResSq v (b i) ↔ ε i = true)
      · rw [ite_eq_left hcl, ite_eq_left ⟨⟨hg.1, fun i => ⟨hbv i, hcl i⟩⟩, hA⟩]
        have := mul_le_mul_of_nonneg_left (sum_above_QE hc s hg) hr.le
        simp only [r] at this ⊢
        linarith
      · rw [ite_eq_right hcl, ite_eq_right fun h => hcl fun i => (h.1.2 i).2]; simp
  have h4 := Finset.sum_le_sum (s := F) fun v _ => key v
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter] at h4
  have h6 : ∑ v ∈ F, (if v ∈ B then 2 * r else 0) ≤ B.card * (2 * r) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact fun v hv => (Finset.mem_filter.1 hv).2
  push_cast
  rw [← sub_div, div_le_iff₀' hr]
  simp only [r] at h4 h6 ⊢
  linarith

end Ext

end

end Inputs.Tor
