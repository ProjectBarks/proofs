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

public import OddDegreeKernel.Prelude

/-! Principal submatrices embedded in full-size matrices, and their Schur complements. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Cusp

open Finset Matrix

abbrev Mx (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

variable {n : ℕ}

/-- The principal submatrix on `I`, completed by the identity. -/
def msk {R : Type} [Zero R] [One R] (I : Finset (Fin n)) (B : Mx n R) : Mx n R :=
  of fun i j => if i ∈ I ∧ j ∈ I then B i j else if i = j then 1 else 0

/-- Column `k` restricted to `I`. -/
def col {R : Type} [Zero R] (I : Finset (Fin n)) (B : Mx n R) (k : Fin n) : Fin n → R :=
  fun i => if i ∈ I then B i k else 0

/-- The pairing `∑ i, v i * B i j`. -/
def pr' (B : Mx n ℚ) (v : Fin n → ℚ) (j : Fin n) : ℚ := ∑ i, v i * B i j

lemma pr'_add (B : Mx n ℚ) (v w : Fin n → ℚ) (j : Fin n) : pr' B (v + w) j = pr' B v j + pr' B w j := by
  simp [pr', add_mul, sum_add_distrib]

lemma pr'_sub (B : Mx n ℚ) (v w : Fin n → ℚ) (j : Fin n) : pr' B (v - w) j = pr' B v j - pr' B w j := by
  simp [pr', sub_mul, sum_sub_distrib]

lemma pr'_smul (B : Mx n ℚ) (a : ℚ) (v : Fin n → ℚ) (j : Fin n) : pr' B (a • v) j = a * pr' B v j := by
  simp [pr', mul_sum, mul_assoc]

lemma pr'_single (B : Mx n ℚ) (i j : Fin n) : pr' B (Pi.single i 1) j = B i j := by
  simp [pr', Pi.single_apply]

noncomputable section

/-- Coefficients of column `k` in the basis `I`. -/
def cf (I : Finset (Fin n)) (B : Mx n ℚ) (k : Fin n) : Fin n → ℚ := (msk I B)⁻¹ *ᵥ col I B k

/-- The residual pairing. -/
def res (I : Finset (Fin n)) (B : Mx n ℚ) (a b : Fin n) : ℚ := B a b - pr' B (cf I B a) b

variable {I J : Finset (Fin n)} {B : Mx n ℚ}

lemma msk_mulVec (I : Finset (Fin n)) (B : Mx n ℚ) (v : Fin n → ℚ) (i : Fin n) :
    (msk I B *ᵥ v) i = if i ∈ I then ∑ l ∈ I, B i l * v l else v i := by
  split_ifs with hi
  · rw [mulVec, dotProduct, ← sum_subset (subset_univ I)]
    · exact sum_congr rfl fun l hl => by simp [msk, hi, hl]
    · intro l _ hl
      simp [msk, hl, show i ≠ l from fun h => hl (h ▸ hi)]
  · simp [mulVec, dotProduct, msk, hi]

lemma msk_symm {R : Type} [Zero R] [One R] {B : Mx n R} (hs : B.IsSymm) (I : Finset (Fin n)) :
    (msk I B).IsSymm := by
  ext i j
  simp only [transpose_apply, msk, of_apply, hs.apply i j, and_comm, eq_comm (a := j)]

lemma msk_mulVec_cf (hI : (msk I B).det ≠ 0) (k : Fin n) : msk I B *ᵥ cf I B k = col I B k := by
  rw [cf, mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit hI), one_mulVec]

lemma cf_out (hI : (msk I B).det ≠ 0) (k : Fin n) {i : Fin n} (hi : i ∉ I) : cf I B k i = 0 := by
  have := congrFun (msk_mulVec_cf hI k) i
  rwa [msk_mulVec, ite_eq_right hi, col, ite_eq_right hi] at this

lemma pr'_eq_sum {v : Fin n → ℚ} (hv : ∀ i ∉ I, v i = 0) (j : Fin n) :
    pr' B v j = ∑ l ∈ I, v l * B l j :=
  (sum_subset (subset_univ I) fun l _ hl => by rw [hv l hl, zero_mul]).symm

lemma cf_eq (hs : B.IsSymm) (hI : (msk I B).det ≠ 0) {k : Fin n} {v : Fin n → ℚ}
    (hv : ∀ i ∉ I, v i = 0) (h : ∀ i ∈ I, pr' B v i = B k i) : cf I B k = v := by
  have : msk I B *ᵥ v = col I B k := by
    ext i
    rw [msk_mulVec, col]
    split_ifs with hi
    · rw [hs.apply k i, ← h i hi, pr'_eq_sum hv]
      exact sum_congr rfl fun l _ => by rw [hs.apply l i, mul_comm]
    · exact hv i hi
  rw [cf, ← this, mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit hI), one_mulVec]

lemma pr'_cf (hs : B.IsSymm) (hI : (msk I B).det ≠ 0) (k : Fin n) {i : Fin n} (hi : i ∈ I) :
    pr' B (cf I B k) i = B k i := by
  have := congrFun (msk_mulVec_cf hI k) i
  rw [msk_mulVec, ite_eq_left hi, col, ite_eq_left hi] at this
  rw [hs.apply i k, ← this, pr'_eq_sum fun l hl => cf_out hI k hl]
  exact sum_congr rfl fun l _ => by rw [hs.apply l i, mul_comm]

lemma res_comm (hs : B.IsSymm) (hI : (msk I B).det ≠ 0) (a b : Fin n) :
    res I B a b = res I B b a := by
  have key : ∀ a b, pr' B (cf I B a) b = ∑ l ∈ I, ∑ m ∈ I, cf I B a l * cf I B b m * B m l := by
    intro a b
    rw [pr'_eq_sum fun l hl => cf_out hI a hl]
    refine sum_congr rfl fun l hl => ?_
    rw [hs.apply b l, ← pr'_cf hs hI b hl, pr'_eq_sum fun l hl => cf_out hI b hl, mul_sum]
    exact sum_congr rfl fun m _ => by ring
  rw [res, res, key, key b a, hs.apply b a, sum_comm]
  congr 1
  exact sum_congr rfl fun l _ => sum_congr rfl fun m _ => by rw [hs.apply l m]; ring

lemma cf_congr {B' : Mx n ℚ} {k k' : Fin n} (h : ∀ i ∈ I, ∀ j ∈ I, B i j = B' i j)
    (hk : ∀ i ∈ I, B i k = B' i k') : cf I B k = cf I B' k' := by
  have h1 : msk I B = msk I B' := by
    ext i j; simp only [msk, of_apply]; split_ifs with h2
    exacts [h i h2.1 j h2.2, rfl, rfl]
  have h2 : col I B k = col I B' k' := by
    ext i; simp only [col]; split_ifs with h3
    exacts [hk i h3, rfl]
  rw [cf, cf, h1, h2]

/-! ### Determinants -/

/-- The matrix of coefficients of the columns in `J`. -/
def cm (I J : Finset (Fin n)) (B : Mx n ℚ) : Mx n ℚ := of fun i j => if j ∈ J then cf I B j i else 0

lemma det_one_add_cm (hI : (msk I B).det ≠ 0) (hIJ : Disjoint I J) (a : ℚ) :
    (1 + a • cm I J B).det = 1 := by
  let D : Mx n ℚ := diagonal fun i => if i ∈ J then 1 else 0
  have h1 : cm I J B * D = cm I J B := by
    ext i j; simp only [D, mul_diagonal, cm, of_apply]; split_ifs <;> simp
  have h2 : D * cm I J B = 0 := by
    ext i j; simp only [D, diagonal_mul, cm, of_apply, Matrix.zero_apply]
    by_cases hi : i ∈ J
    · simp [hi, cf_out hI j (disjoint_right.1 hIJ hi)]
    · simp [hi]
  rw [← h1, ← Matrix.smul_mul, det_one_add_mul_comm, Matrix.mul_smul, h2]
  simp

lemma msk_mul_out {A : Mx n ℚ} (hA : ∀ i ∈ I, ∀ j, A i j = 0) : msk I B * A = A := by
  ext i j
  have := msk_mulVec I B (fun l => A l j) i
  change (msk I B *ᵥ fun l => A l j) i = _
  rw [this]; split_ifs with hi
  · rw [hA i hi]; exact sum_eq_zero fun l hl => by rw [hA l hl, mul_zero]
  · rfl

lemma msk_out {R : Type} [Zero R] [One R] (I : Finset (Fin n)) (B : Mx n R) {i j : Fin n}
    (h : ¬ (i ∈ I ∧ j ∈ I)) : msk I B i j = if i = j then 1 else 0 := ite_eq_right h

lemma msk_in {R : Type} [Zero R] [One R] (I : Finset (Fin n)) (B : Mx n R) {i j : Fin n}
    (hi : i ∈ I) (hj : j ∈ I) : msk I B i j = B i j := ite_eq_left ⟨hi, hj⟩

/-- Schur complement formula. -/
lemma det_msk_union (hs : B.IsSymm) (hI : (msk I B).det ≠ 0) (hIJ : Disjoint I J) :
    (msk (I ∪ J) B).det = (msk I B).det * (msk J (of (res I B))).det := by
  have nI : ∀ i ∈ J, i ∉ I := fun i hi => disjoint_right.1 hIJ hi
  have nJ : ∀ i ∈ I, i ∉ J := fun i hi => disjoint_left.1 hIJ hi
  set C := cm I J B
  set S := msk J (of (res I B))
  have hC : ∀ i j, (i ∉ I ∨ j ∉ J) → C i j = 0 := by
    intro i j h
    simp only [C, cm, of_apply]
    split_ifs with hj
    · exact cf_out hI j (h.resolve_right (not_not.2 hj))
    · rfl
  have hsum : ∀ i j, j ∈ J → (i ∈ I ∪ J) → (msk (I ∪ J) B * C) i j = pr' B (cf I B j) i := by
    intro i j hj hi
    rw [Matrix.mul_apply, pr'_eq_sum fun l hl => cf_out hI j hl]
    rw [← sum_subset (subset_univ I) fun l _ hl => by rw [hC l j (Or.inl hl), mul_zero]]
    refine sum_congr rfl fun l hl => ?_
    simp only [C, cm, of_apply, hj, ite_true]
    rw [msk_in _ _ hi (mem_union_left _ hl), hs.apply l i, mul_comm]
  have hAS : msk I B * S = msk I B + (S - 1) := by
    have : msk I B * (S - 1) = S - 1 := by
      refine msk_mul_out fun i hi j => ?_
      have : S i j = (1 : Mx n ℚ) i j := by
        rw [Matrix.one_apply]; exact msk_out _ _ fun h => nJ i hi h.1
      simp [this]
    rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_iff_eq_add, add_comm] at this
  obtain ⟨F, hFdef⟩ : ∃ F, F = msk (I ∪ J) B * (1 + (-1 : ℚ) • C) := ⟨_, rfl⟩
  have hF : ∀ i j, F i j = if j ∈ J then (if i ∈ J then res I B i j else 0) else
      msk (I ∪ J) B i j := by
    intro i j
    rw [hFdef]; simp only [Matrix.mul_add, Matrix.mul_one, neg_one_smul, Matrix.mul_neg, Matrix.add_apply,
      Matrix.neg_apply]
    split_ifs with hj hi'
    · rw [hsum i j hj (mem_union_right _ hi'), msk_in _ _ (mem_union_right _ hi')
        (mem_union_right _ hj), res_comm hs hI, res, hs.apply j i]; ring
    · by_cases hi : i ∈ I
      · rw [hsum i j hj (mem_union_left _ hi), pr'_cf hs hI j hi, hs.apply i j,
          msk_in _ _ (mem_union_left _ hi) (mem_union_right _ hj)]; ring
      · have : (msk (I ∪ J) B * C) i j = 0 := by
          rw [Matrix.mul_apply]; refine sum_eq_zero fun l _ => ?_
          by_cases hl : l ∈ I
          · simp [msk, hi, hi', show i ≠ l from fun h => hi (h ▸ hl)]
          · rw [hC l j (Or.inl hl), mul_zero]
        rw [this, msk_out _ _ (by simp [hi, hi']), ite_eq_right (show i ≠ j from fun h => hi' (h ▸ hj))]
        ring
    · have : (msk (I ∪ J) B * C) i j = 0 := by
        rw [Matrix.mul_apply]; exact sum_eq_zero fun l _ => by rw [hC l j (Or.inr hj), mul_zero]
      rw [this]; ring
  have key : (1 + (-1 : ℚ) • C)ᵀ * F = msk I B * S := by
    rw [hAS, transpose_add, transpose_one, Matrix.add_mul, Matrix.one_mul, transpose_smul,
      neg_one_smul, Matrix.neg_mul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply, hF]
    have hT : ∀ i ∈ J, ∀ j ∈ I, (Cᵀ * F) i j = B i j := by
      intro i hi j hj
      rw [← pr'_cf hs hI i hj, Matrix.mul_apply, pr'_eq_sum fun l hl => cf_out hI i hl,
        ← sum_subset (subset_univ I) fun l _ hl => by
          rw [transpose_apply, hC l i (Or.inl hl), zero_mul]]
      refine sum_congr rfl fun l hl => ?_
      rw [hF, ite_eq_right (nJ j hj), msk_in _ _ (mem_union_left _ hl) (mem_union_left _ hj)]
      simp [C, cm, hi]
    by_cases hi : i ∈ J
    · have hiI := nI i hi
      by_cases hj : j ∈ J
      · have : (Cᵀ * F) i j = 0 := by
          rw [Matrix.mul_apply]; refine sum_eq_zero fun l _ => ?_
          by_cases hl : l ∈ I
          · simp [hF, hj, nJ l hl]
          · rw [transpose_apply, hC l i (Or.inl hl), zero_mul]
        rw [this]; simp [msk, S, hi, hj, hiI, nI j hj]
      · by_cases hj' : j ∈ I
        · rw [hT i hi j hj']
          simp [msk, S, hi, hj, hiI, hj', show i ≠ j from fun h => hiI (h ▸ hj')]
        · have hij : i ≠ j := fun h => hj (h ▸ hi)
          have : (Cᵀ * F) i j = 0 := by
            rw [Matrix.mul_apply]; refine sum_eq_zero fun l _ => ?_
            by_cases hl : l ∈ I
            · simp [hF, hj, msk, hj', show l ≠ j from fun h => hj' (h ▸ hl)]
            · rw [transpose_apply, hC l i (Or.inl hl), zero_mul]
          rw [this]; simp [msk, S, hi, hj, hiI, hj', hij]
    · have : (Cᵀ * F) i j = 0 := by
        rw [Matrix.mul_apply]
        exact sum_eq_zero fun l _ => by rw [transpose_apply, hC l i (Or.inr hi), zero_mul]
      rw [this]
      by_cases hj : j ∈ J
      · simp [msk, S, hi, hj, nI j hj, show i ≠ j from fun h => hi (h ▸ hj)]
      · simp [msk, S, hi, hj]
  have := congrArg det key
  rw [hFdef] at this
  rwa [det_mul, det_mul, det_mul, det_transpose, det_one_add_cm hI hIJ, mul_one, one_mul] at this

lemma res_mem (hs : B.IsSymm) (hI : (msk I B).det ≠ 0) (a : Fin n) {b : Fin n} (hb : b ∈ I) :
    res I B a b = 0 := by rw [res, pr'_cf hs hI a hb, sub_self]

lemma msk_empty {R : Type} [Zero R] [One R] (B : Mx n R) : msk ∅ B = 1 := by
  ext i j; simp [msk, Matrix.one_apply]

lemma msk_univ {R : Type} [Zero R] [One R] (B : Mx n R) : msk univ B = B := by
  ext i j; simp [msk]

lemma det_msk_single (hs : B.IsSymm) (hI : (msk I B).det ≠ 0) {k : Fin n} (hk : k ∉ I) :
    (msk (I ∪ {k}) B).det = (msk I B).det * res I B k k := by
  rw [det_msk_union hs hI (disjoint_singleton_right.2 hk)]
  have : msk {k} (of (res I B)) = diagonal fun i => if i = k then res I B k k else 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : i = k <;> simp [msk, hi]
    · have : ¬ (i = k ∧ j = k) := fun h => hij (h.1.trans h.2.symm)
      simp [msk, hij, this]
  rw [this, det_diagonal]; simp

lemma det_msk_pair (hs : B.IsSymm) (hI : (msk I B).det ≠ 0) {a b : Fin n} (hab : a < b)
    (ha : a ∉ I) (hb : b ∉ I) (h0 : res I B a a = 0) :
    (msk (I ∪ {a, b}) B).det = -((msk I B).det * res I B a b ^ 2) := by
  rw [det_msk_union hs hI (by simp [ha, hb])]
  set S := msk {a, b} (of (res I B)) with hS
  set σ := Equiv.swap a b
  have hne := hab.ne
  have hT : (S.submatrix σ id).IsUpperTriangular := by
    intro i j (hij : j < i)
    simp only [submatrix_apply, id, hS, msk, of_apply, mem_insert, mem_singleton, σ]
    by_cases hia : i = a
    · subst hia; rw [Equiv.swap_apply_left]
      simp [hij.ne, (hij.trans hab).ne, (hij.trans hab).ne']
    by_cases hib : i = b
    · subst hib; rw [Equiv.swap_apply_right]
      by_cases hja : j = a
      · subst hja; simp [h0]
      · simp [hij.ne, hja, Ne.symm hja]
    · rw [Equiv.swap_apply_of_ne_of_ne hia hib]; simp [hia, hib, hij.ne']
  have := det_permute σ S
  rw [det_of_isUpperTriangular hT, Equiv.Perm.sign_swap hne] at this
  have h2 : ∏ i, S.submatrix σ id i i = res I B a b ^ 2 := by
    rw [← prod_subset (subset_univ {a, b})]
    · rw [prod_pair hne]; simp [σ, hS, msk, res_comm hs hI b a, sq]
    · intro i _ hi
      simp only [mem_insert, mem_singleton, not_or] at hi
      simp [σ, hS, msk, hi, Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]
  rw [h2] at this
  have : S.det = -res I B a b ^ 2 := by simp at this; linarith
  rw [this]; ring

end
end CountPart.Cusp
