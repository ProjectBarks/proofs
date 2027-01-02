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

public import SuperApproximation.Definitions

/-!
# Counting distinct eigenvalues

`gram m M` is the determinant of the Hankel matrix of power sums of `M`. It vanishes exactly
when `M` has fewer than `m` distinct eigenvalues.
-/

@[expose] public section

set_option linter.all false

open Module Finset

namespace ProductTheory

noncomputable section

/-- The Hankel determinant of a sequence. -/
def hank {R : Type} [CommRing R] (m : ℕ) (s : ℕ → R) : R :=
  (Matrix.of fun i j : Fin m => s (i + j)).det

/-- The Hankel determinant of the power sums of a matrix. -/
def gram {ι R : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (m : ℕ) (M : Matrix ι ι R) : R :=
  hank m fun k => (M ^ k).trace

theorem map_gram {ι R S : Type} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι]
    (f : R →+* S) (m : ℕ) (M : Matrix ι ι R) : f (gram m M) = gram m (M.map f) := by
  unfold gram hank
  rw [RingHom.map_det]
  congr 1
  ext i j
  change f (M ^ _).trace = ((M.map f) ^ _).trace
  rw [AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_pow]

theorem gram_smul {ι R : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (m : ℕ) (c : R)
    (M : Matrix ι ι R) : gram m (c • M) = c ^ (2 * ∑ i : Fin m, (i : ℕ)) * gram m M := by
  unfold gram hank
  rw [Matrix.det_apply', Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply, smul_pow, Matrix.trace_smul, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
  rw [Equiv.sum_comp σ fun i : Fin m => (i : ℕ), two_mul]
  ring

section Field
variable {K : Type} [Field K]

/-- `∑ j, c j * x ^ j`. -/
def psum {m : ℕ} (c : Fin m → K) (x : K) : K := ∑ j : Fin m, c j * x ^ (j : ℕ)

theorem hank_eq_zero_iff (m : ℕ) (s : ℕ → K) :
    hank m s = 0 ↔ ∃ c : Fin m → K, c ≠ 0 ∧ ∀ i : Fin m, ∑ j : Fin m, c j * s (i + j) = 0 := by
  unfold hank
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rw [funext_iff]
  simp [Matrix.mulVec, dotProduct, mul_comm]

theorem exists_psum_eq_zero {m : ℕ} (S : Finset K) (h : S.card < m) :
    ∃ c : Fin m → K, c ≠ 0 ∧ ∀ x ∈ S, psum c x = 0 := by
  let F : (Fin m → K) →ₗ[K] (S → K) :=
    { toFun := fun c x => psum c x
      map_add' := fun c d => by ext x; simp [psum, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by ext x; simp [psum, Finset.mul_sum, mul_assoc] }
  have : LinearMap.ker F ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using h)
  obtain ⟨c, hc, h0⟩ := (Submodule.ne_bot_iff _).1 this
  exact ⟨c, h0, fun x hx => congrFun (LinearMap.mem_ker.1 hc) ⟨x, hx⟩⟩

theorem hank_of_sums {m : ℕ} (S : Finset K) (w : K → K) (s : ℕ → K)
    (hs : ∀ k, s k = ∑ x ∈ S, w x * x ^ k) (i : ℕ) (c : Fin m → K) :
    ∑ j : Fin m, c j * s (i + j) = ∑ x ∈ S, w x * psum c x * x ^ i := by
  simp only [hs, psum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by ring

/-- With exactly `m` distinct nodes of nonzero weight the Hankel determinant is nonzero. -/
theorem hank_ne_zero {m : ℕ} (S : Finset K) (w : K → K) (hw : ∀ x ∈ S, w x ≠ 0) (s : ℕ → K)
    (hs : ∀ k, s k = ∑ x ∈ S, w x * x ^ k) (hm : S.card = m) : hank m s ≠ 0 := by
  rw [Ne, hank_eq_zero_iff]
  rintro ⟨c, hc, H⟩
  let e : Fin m ≃ S := (S.equivFinOfCardEq hm).symm
  let f : Fin m → K := fun k => e k
  have hf : Function.Injective f := fun a b h => e.injective (Subtype.ext h)
  have h1 : (fun k => w (f k) * psum c (f k)) = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf fun i => ?_
    rw [← H i, hank_of_sums S w s hs, ← Finset.sum_coe_sort S]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  refine hc (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hf fun k => ?_)
  exact (mul_eq_zero.1 (congrFun h1 k)).resolve_left (hw _ (e k).2)

theorem hank_eq_zero {m : ℕ} (S : Finset K) (w : K → K) (s : ℕ → K)
    (hs : ∀ k, s k = ∑ x ∈ S, w x * x ^ k) (hm : S.card < m) : hank m s = 0 := by
  obtain ⟨c, hc, H⟩ := exists_psum_eq_zero S hm
  refine (hank_eq_zero_iff m s).2 ⟨c, hc, fun i => ?_⟩
  rw [hank_of_sums S w s hs]
  exact Finset.sum_eq_zero fun x hx => by simp [H x hx]

variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The Hankel determinant of the power sums of an endomorphism. -/
def egram (m : ℕ) (f : End K V) : K := hank m fun k => LinearMap.trace K V (f ^ k)

theorem gram_eq_egram {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (M : Matrix ι ι K) :
    gram m M = egram m (Matrix.toLin' M) := by
  unfold gram egram
  congr 1
  funext k
  rw [← Matrix.toLin'_pow, Matrix.trace_toLin'_eq]

/-- The distinct eigenvalues. -/
def spec (f : End K V) : Finset K := by
  classical exact f.charpoly.roots.toFinset

theorem mem_spec {f : End K V} {x : K} : x ∈ spec f ↔ 0 < finrank K (f.maxGenEigenspace x) := by
  classical
  rw [spec, Multiset.mem_toFinset, f.finrank_maxGenEigenspace_eq,
    Polynomial.rootMultiplicity_pos (f.charpoly_monic.ne_zero),
    Polynomial.mem_roots f.charpoly_monic.ne_zero]

theorem sum_spec [IsAlgClosed K] (f : End K V) :
    ∑ x ∈ spec f, finrank K (f.maxGenEigenspace x) = finrank K V := by
  classical
  simp only [f.finrank_maxGenEigenspace_eq, ← Polynomial.count_roots]
  rw [spec, Multiset.toFinset_sum_count_eq, ← f.charpoly_natDegree]
  exact Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _)

open Polynomial in
theorem egram_eq_zero [IsAlgClosed K] {m : ℕ} (f : End K V) (hm : (spec f).card < m) :
    egram m f = 0 := by
  classical
  let q : K[X] := ∏ x ∈ spec f, (X - C x)
  have hq : q.Monic := monic_prod_of_monic _ _ fun x _ => monic_X_sub_C x
  have hd : q.natDegree = (spec f).card := by
    rw [natDegree_prod_of_monic _ _ fun x _ => monic_X_sub_C x]
    simp
  have hnil : IsNilpotent (aeval f q) := by
    refine ⟨finrank K V, ?_⟩
    have hsp : f.charpoly.Splits := IsAlgClosed.splits _
    have hcard : f.charpoly.roots.card = finrank K V := by
      rw [← f.charpoly_natDegree]; exact splits_iff_card_roots.1 hsp
    have hle : f.charpoly.roots ≤ finrank K V • (spec f).val := by
      rw [Multiset.le_iff_count]
      intro x
      rw [Multiset.count_nsmul]
      by_cases hx : x ∈ f.charpoly.roots
      · rw [Multiset.count_eq_one_of_mem (spec f).nodup (Multiset.mem_toFinset.2 hx), mul_one,
          ← hcard]
        exact Multiset.count_le_card _ _
      · simp [Multiset.count_eq_zero_of_notMem hx]
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.1 hle
    have : q ^ finrank K V = f.charpoly * (t.map fun x => X - C x).prod := by
      rw [hsp.eq_prod_roots_of_monic f.charpoly_monic, ← Multiset.prod_add, ← Multiset.map_add,
        ← ht, Multiset.map_nsmul, Multiset.prod_nsmul]
      rfl
    rw [← map_pow, this, map_mul, f.aeval_self_charpoly, zero_mul]
  refine (hank_eq_zero_iff m _).2 ⟨fun j => q.coeff j, fun h => ?_, fun i => ?_⟩
  · have := congrFun h ⟨q.natDegree, hd ▸ hm⟩
    simp [hq.coeff_natDegree] at this
  · have h0 : LinearMap.trace K V (f ^ (i : ℕ) * aeval f q) = 0 := by
      refine (LinearMap.isNilpotent_trace_of_isNilpotent
        (Commute.isNilpotent_mul_left ?_ hnil)).eq_zero
      have := (Commute.all (X ^ (i : ℕ)) q).map (aeval f)
      simpa using this
    rw [← h0, aeval_eq_sum_range' (hd ▸ hm), Finset.mul_sum, map_sum,
      ← Fin.sum_univ_eq_sum_range]
    simp [pow_add]

/-- If the Hankel determinant of size `m` is nonzero, the generalized kernel has dimension at
most `finrank - m + 1`. -/
theorem finrank_add_le [IsAlgClosed K] {m : ℕ} (f : End K V) (h : egram m f ≠ 0) :
    finrank K (f.maxGenEigenspace 0) + m ≤ finrank K V + 1 := by
  classical
  have hm : m ≤ (spec f).card := not_lt.1 fun h' => h (egram_eq_zero f h')
  have hs := sum_spec f
  have hle : ∀ S : Finset K, S ⊆ spec f → S.card ≤ ∑ x ∈ S, finrank K (f.maxGenEigenspace x) :=
    fun S hS => by
      exact (Finset.card_eq_sum_ones S).trans_le (Finset.sum_le_sum fun x hx => mem_spec.1 (hS hx))
  by_cases h0 : (0 : K) ∈ spec f
  · rw [← Finset.add_sum_erase _ _ h0] at hs
    have := hle _ (Finset.erase_subset 0 (spec f))
    rw [Finset.card_erase_of_mem h0] at this
    omega
  · have := hle _ subset_rfl
    rw [mem_spec] at h0
    omega

end Field

end

end ProductTheory
