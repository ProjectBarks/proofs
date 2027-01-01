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

public import OddDegreeKernel.Cusp.Pat
public import OddDegreeKernel.Cusp.Coset

/-! Integral identities attached to the steps of a pattern. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Cusp

open Finset Matrix

variable {n : ℕ}

/-- An integral matrix over `ℚ`. -/
def cq (M : Mx n ℤ) : Mx n ℚ := M.map (Int.castRingHom ℚ)

@[simp] lemma cq_apply (M : Mx n ℤ) (i j : Fin n) : cq M i j = M i j := rfl

lemma cq_symm {M : Mx n ℤ} (h : M.IsSymm) : (cq M).IsSymm := h.map _

lemma det_cq (M : Mx n ℤ) : (cq M).det = M.det := (Int.cast_det M).symm

lemma cq_msk (I : Finset (Fin n)) (M : Mx n ℤ) : cq (msk I M) = msk I (cq M) := by
  ext i j; simp only [cq_apply, msk, of_apply]; split_ifs <;> simp

lemma det_msk_cq (I : Finset (Fin n)) (M : Mx n ℤ) : (msk I (cq M)).det = (msk I M).det := by
  rw [← cq_msk, det_cq]

lemma msk_congr {R : Type} [Zero R] [One R] {I : Finset (Fin n)} {M M' : Mx n R}
    (h : ∀ i ∈ I, ∀ j ∈ I, M i j = M' i j) : msk I M = msk I M' := by
  ext i j
  by_cases h' : i ∈ I ∧ j ∈ I
  · rw [msk_in _ _ h'.1 h'.2, msk_in _ _ h'.1 h'.2, h i h'.1 j h'.2]
  · rw [msk_out _ _ h', msk_out _ _ h']

lemma eq_of_msk_eq {R : Type} [Zero R] [One R] {I : Finset (Fin n)} {M M' : Mx n R}
    (h : msk I M = msk I M') {i j : Fin n} (hi : i ∈ I) (hj : j ∈ I) : M i j = M' i j := by
  rw [← msk_in I M hi hj, h, msk_in I M' hi hj]

lemma col_in {R : Type} [Zero R] {I : Finset (Fin n)} (M : Mx n R) (k : Fin n) {i : Fin n}
    (hi : i ∈ I) : col I M k i = M i k := ite_eq_left hi

lemma col_out {R : Type} [Zero R] {I : Finset (Fin n)} (M : Mx n R) (k : Fin n) {i : Fin n}
    (hi : i ∉ I) : col I M k i = 0 := ite_eq_right hi

lemma col_congr {R : Type} [Zero R] {I : Finset (Fin n)} {M M' : Mx n R} {k : Fin n}
    (h : ∀ i ∈ I, M i k = M' i k) : col I M k = col I M' k := by
  ext i
  by_cases hi : i ∈ I
  · rw [col_in _ _ hi, col_in _ _ hi, h i hi]
  · rw [col_out _ _ hi, col_out _ _ hi]

/-! ### Index sets of consecutive stages -/

variable {p : ℕ → ℕ}

lemma Invol.eq_iff (hp : Invol n p) {i j : ℕ} (hi : i < n) (hj : j < n) : p i = j ↔ p j = i :=
  ⟨fun h => h ▸ hp.inv i hi, fun h => h ▸ hp.inv j hj⟩

lemma not_mem_Ix_self (k : Fin n) : k ∉ Ix n p k := fun h => lt_irrefl _ (mem_Ix.1 h).1

lemma Ix_succ (hp : Invol n p) (k : Fin n) :
    Ix n p (k + 1) = Ix n p k ∪ univ.filter fun i : Fin n =>
      p k ≤ k ∧ (i = k ∨ i.1 = p k) := by
  ext i
  have hik := hp.eq_iff i.2 k.2
  have hki := hp.eq_iff k.2 i.2
  simp only [mem_union, mem_filter, mem_univ, true_and, mem_Ix, Fin.ext_iff]
  by_cases hi : i.1 = k.1
  · rw [hi]; omega
  · omega

lemma Ix_succ_open (hp : Invol n p) {k : Fin n} (h : k.1 < p k) : Ix n p (k + 1) = Ix n p k := by
  rw [Ix_succ hp k, union_eq_left]; intro i; simp; omega

lemma Ix_succ_single (hp : Invol n p) {k : Fin n} (h : p k = k) :
    Ix n p (k + 1) = Ix n p k ∪ {k} := by
  rw [Ix_succ hp k]; congr 1; ext i; simp [h, Fin.ext_iff]

lemma Ix_succ_close (hp : Invol n p) {k mu : Fin n} (h : p k = mu) (hlt : mu < k) :
    Ix n p (k + 1) = Ix n p k ∪ {mu, k} := by
  rw [Ix_succ hp k]; congr 1; ext i
  have : mu.1 < k.1 := hlt
  simp [h, Fin.ext_iff]; omega

/-- The free entries of column `mu` at the closing step `k`. -/
def free (n : ℕ) (p : ℕ → ℕ) (k mu : ℕ) : Finset (Fin n) := (Ix n p k).filter fun i => p i < mu

noncomputable section

variable {M : Mx n ℤ}

/-- An integral multiple of the coefficients computes the pairing. -/
lemma smul_pr' {I : Finset (Fin n)} (hs : M.IsSymm) (hI : (msk I M).det ≠ 0) {a : Fin n}
    {w : Fin n → ℤ} {m : ℤ} (hw : msk I M *ᵥ w = m • col I M a) (b : Fin n) :
    (m : ℚ) * pr' (cq M) (cf I (cq M) a) b = ((w ⬝ᵥ col I M b : ℤ) : ℚ) := by
  have hI' : (msk I (cq M)).det ≠ 0 := by rw [det_msk_cq]; exact_mod_cast hI
  have e : (fun i => (w i : ℚ)) = (m : ℚ) • cf I (cq M) a := by
    have h1 : msk I (cq M) *ᵥ (fun i => (w i : ℚ)) = (m : ℚ) • col I (cq M) a := by
      ext i
      have := congrArg (Int.cast : ℤ → ℚ) (congrFun hw i)
      rw [← cq_msk]
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, col, cq_apply] at this ⊢
      push_cast at this
      rw [this]
    rw [cf, ← mulVec_smul, ← h1, mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit hI'), one_mulVec]
  rw [← pr'_smul, ← e, pr'_eq_sum (I := I) fun l hl => by
    rw [congrFun e l, Pi.smul_apply, cf_out hI' a hl, smul_zero]]
  rw [dotProduct, Int.cast_sum, ← sum_subset (subset_univ I) fun l _ hl => by
    rw [col_out _ _ hl]; simp]
  exact sum_congr rfl fun l hl => by rw [col_in _ _ hl]; simp

lemma Pat.det_ne (hp : Pat (cq M) p) {k : ℕ} (hk : k ≤ n) : (msk (Ix n p k) M).det ≠ 0 := by
  have := hp.stage.det k hk
  rw [det_msk_cq] at this; exact_mod_cast this

/-- The identity at a single step. -/
lemma single_id (hs : M.IsSymm) (hp : Pat (cq M) p) {k : Fin n} (h : p k = k) :
    (msk (Ix n p k) M).det.sign * (msk (Ix n p (k + 1)) M).det =
      dd (msk (Ix n p k) M) * M k k -
        qf (msk (Ix n p k) M) (col (Ix n p k) M k) (col (Ix n p k) M k) := by
  have hG := hp.det_ne k.2.le
  set I := Ix n p k
  have hI : (msk I (cq M)).det ≠ 0 := hp.stage.det k k.2.le
  have h1 := det_msk_single (cq_symm hs) hI (not_mem_Ix_self k)
  rw [← Ix_succ_single hp.invol h, det_msk_cq, det_msk_cq, res] at h1
  have h2 := smul_pr' hs hG (mulVec_adj (msk I M) (col I M k)) k
  have h3 : (msk I M).det.sign * (msk I M).det = dd (msk I M) :=
    Int.sign_mul_self_eq_natAbs (msk I M).det
  rw [qf, dotProduct_comm]
  rw [cq_apply] at h1
  generalize (msk (Ix n p (k + 1)) M).det = d' at h1 ⊢
  generalize (msk I M).det.sign = σ at h3 ⊢
  generalize (msk I M).det = d at h1 h3 ⊢
  generalize dd (msk I M) = D at h2 h3 ⊢
  generalize adj (msk I M) *ᵥ col I M k ⬝ᵥ col I M k = Q at h2 ⊢
  have h3' : (σ : ℚ) * d = D := by exact_mod_cast h3
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] at h2 ⊢
  rw [h1, ← h2, ← h3']; ring

/-- The integral pivot `β` at a closing step. -/
def beta (p : ℕ → ℕ) (k mu : Fin n) (M : Mx n ℤ) : ℤ :=
  den (msk (Ix n p k) M) (col (Ix n p k) M mu) * M mu k -
    num (msk (Ix n p k) M) (col (Ix n p k) M mu) ⬝ᵥ col (Ix n p k) M k

/-- The order `q` at a closing step. -/
def ord (p : ℕ → ℕ) (k mu : Fin n) (M : Mx n ℤ) : ℕ :=
  den (msk (Ix n p k) M) (col (Ix n p k) M mu)

lemma op_of_close (hp : Invol n p) {k mu : Fin n} (h : p k = mu) (hlt : mu < k) : Op p k mu :=
  ⟨hlt, by rw [← h, hp.inv k k.2]⟩

/-- The identity at a closing step. -/
lemma close_id (hs : M.IsSymm) (hp : Pat (cq M) p) {k mu : Fin n} (h : p k = mu) (hlt : mu < k) :
    (msk (Ix n p (k + 1)) M).det * (ord p k mu M : ℤ) ^ 2 =
      -((msk (Ix n p k) M).det * beta p k mu M ^ 2) := by
  have hG := hp.det_ne k.2.le
  have ho := op_of_close hp.invol h hlt
  unfold beta ord
  set I := Ix n p k
  have hI : (msk I (cq M)).det ≠ 0 := hp.stage.det k k.2.le
  have h1 := det_msk_pair (cq_symm hs) hI hlt ho.not_mem (not_mem_Ix_self k)
    (hp.stage.rad k k.2.le mu mu ho hlt)
  rw [← Ix_succ_close hp.invol h hlt, det_msk_cq, det_msk_cq, res] at h1
  have h2 := smul_pr' hs hG (mulVec_num hG (col I M mu)) k
  rw [cq_apply] at h1
  generalize (msk (Ix n p (k + 1)) M).det = d' at h1 ⊢
  generalize (msk I M).det = d at h1 ⊢
  generalize den (msk I M) (col I M mu) = q at h2 ⊢
  generalize num (msk I M) (col I M mu) ⬝ᵥ col I M k = Q at h2 ⊢
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_neg] at h2 ⊢
  rw [h1, ← h2]; ring

/-! ### Determination of the column `mu` -/

lemma eq_of_res {I : Finset (Fin n)} {B B' : Mx n ℚ} (hs : B.IsSymm) (hs' : B'.IsSymm)
    (hI : (msk I B).det ≠ 0) {a b : Fin n} (hII : ∀ i ∈ I, ∀ j ∈ I, B i j = B' i j)
    (ha : ∀ i ∈ I, B i a = B' i a) (hb : ∀ i ∈ I, B i b = B' i b)
    (h0 : res I B a b = 0) (h0' : res I B' a b = 0) : B a b = B' a b := by
  rw [res, sub_eq_zero] at h0 h0'
  rw [h0, h0', ← cf_congr hII ha, pr'_eq_sum fun l hl => cf_out hI a hl,
    pr'_eq_sum fun l hl => cf_out hI a hl]
  exact sum_congr rfl fun l hl => by rw [hb l hl]

lemma col_determined {B B' : Mx n ℚ} (hs : B.IsSymm) (hs' : B'.IsSymm) (hp : Pat B p)
    (hp' : Pat B' p) {k mu : Fin n} (h : p k = mu) (hlt : mu < k)
    (hG : ∀ i ∈ Ix n p k, ∀ j ∈ Ix n p k, B i j = B' i j)
    (hf : ∀ i ∈ free n p k mu, B i mu = B' i mu) : ∀ i ∈ Ix n p k, B i mu = B' i mu := by
  have hpm : p mu = k := by rw [← h, hp.invol.inv k k.2]
  have hlt' : mu.1 < k.1 := hlt
  have hsub : ∀ j ≤ k.1, ∀ i ∈ Ix n p j, ∀ i' ∈ Ix n p j, B i i' = B' i i' :=
    fun j hj i hi i' hi' => hG i (Ix_mono hj hi) i' (Ix_mono hj hi')
  have key : ∀ m : ℕ, ∀ i ∈ Ix n p k, i.1 < m → B i mu = B' i mu := by
    intro m
    induction m with
    | zero => intro i _ hi; omega
    | succ m ih =>
      intro i hi him
      by_cases hfi : p i < mu
      · exact hf i (mem_filter.2 ⟨hi, hfi⟩)
      obtain ⟨hik, hpik⟩ := mem_Ix.1 hi
      have hne : p i ≠ mu := fun e => by rw [(hp.invol.eq_iff i.2 mu.2).1 e] at hpm; omega
      have hne' : i.1 ≠ mu.1 := fun e => by rw [e] at hpik; omega
      by_cases hlt2 : i.1 < mu
      · have ho : Op p mu i := ⟨hlt2, by omega⟩
        have hz : i.1 < p mu := by omega
        refine eq_of_res hs hs' (hp.stage.det mu mu.2.le) (hsub mu hlt'.le)
          (fun l hl => hG l (Ix_mono hlt'.le hl) i hi) (fun l hl => ?_)
          (hp.stage.zero mu i mu.2 ho hz) (hp'.stage.zero mu i mu.2 ho hz)
        obtain ⟨h1, h2⟩ := mem_Ix.1 hl
        exact hf l (mem_filter.2 ⟨Ix_mono hlt'.le hl, h2⟩)
      · have ho : Op p i mu := ⟨by omega, by omega⟩
        have hz : mu.1 < p i := by omega
        rw [hs.apply mu i, hs'.apply mu i]
        refine eq_of_res hs hs' (hp.stage.det i i.2.le) (hsub i hik.le)
          (fun l hl => ih l (Ix_mono hik.le hl) (by have := (mem_Ix.1 hl).1; omega))
          (fun l hl => hG l (Ix_mono hik.le hl) i hi)
          (hp.stage.zero i mu i.2 ho hz) (hp'.stage.zero i mu i.2 ho hz)
  exact fun i hi => key n i hi i.2

end
end CountPart.Cusp
