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
public import OddDegreeKernel.Inputs
public import OddDegreeKernel.Reduction.Basic

/-! The pattern of an admissible matrix is admissible. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Cusp

open Finset Matrix Inputs

variable {n nu : ℕ}

noncomputable section

/-- The standard form over `ℚ`. -/
abbrev AA (n nu : ℕ) : Mx n ℚ := castM ℚ (Anu n nu)

/-- The column of the nonzero entry of row `i` of `A_ν`. -/
def pt (nu : ℕ) (i : Fin n) : Fin n := if i.1 < nu ∨ n ≤ i.1 + nu then i.rev else i

/-- The nonzero entry of row `i` of `A_ν`. -/
def sg (nu : ℕ) (i : Fin n) : ℚ := if i.1 < nu ∨ n ≤ i.1 + nu then 1 else (-1) ^ nu

lemma AA_apply (i j : Fin n) : AA n nu i j = if j = pt nu i then sg nu i else 0 := by
  have hi := i.2; have hj := j.2
  simp only [AA, castM, Anu, map_apply, of_apply, pt, sg]
  by_cases h : i.1 < nu ∨ n ≤ i.1 + nu
  · have : j = i.rev ↔ i.1 + j.1 + 1 = n := by rw [Fin.ext_iff, Fin.val_rev]; omega
    simp only [h, this, ite_true]; split_ifs <;> simp
  · simp only [h, ite_false, eq_comm (a := j)]; split_ifs <;> simp

lemma AA_mulVec (v : Fin n → ℚ) (i : Fin n) : (AA n nu *ᵥ v) i = sg nu i * v (pt nu i) := by
  simp [-Inputs.BB.castM_apply, mulVec, dotProduct, AA_apply]

lemma pt_pt (hnu : 2 * nu < n) (i : Fin n) : pt nu (pt nu i) = i := by
  have hi := i.2
  unfold pt
  by_cases h : i.1 < nu ∨ n ≤ i.1 + nu
  · have : i.rev.1 < nu ∨ n ≤ i.rev.1 + nu := by rw [Fin.val_rev]; omega
    rw [ite_eq_left h, ite_eq_left this, Fin.rev_rev]
  · rw [ite_eq_right h, ite_eq_right h]

lemma sg_pt (hnu : 2 * nu < n) (i : Fin n) : sg nu (pt nu i) * sg nu i = 1 := by
  have hi := i.2
  unfold pt sg
  by_cases h : i.1 < nu ∨ n ≤ i.1 + nu
  · have : i.rev.1 < nu ∨ n ≤ i.rev.1 + nu := by rw [Fin.val_rev]; omega
    rw [ite_eq_left h, ite_eq_left h, ite_eq_left this, mul_one]
  · simp only [h, ite_false]; rw [← mul_pow]; simp

lemma AA_mul_AA (hnu : 2 * nu < n) : AA n nu * AA n nu = 1 := by
  ext i j
  change (AA n nu *ᵥ fun l => AA n nu l j) i = _
  rw [AA_mulVec, AA_apply, pt_pt hnu, Matrix.one_apply]
  by_cases h : j = i
  · subst h; simp [mul_comm (sg nu j), sg_pt hnu]
  · simp [h, Ne.symm h]

lemma AA_inv (hnu : 2 * nu < n) : (AA n nu)⁻¹ = AA n nu := inv_eq_right_inv (AA_mul_AA hnu)

lemma AA_symm (hnu : 2 * nu < n) : (AA n nu).IsSymm := by
  refine IsSymm.map ?_ _
  ext i j
  have hi := i.2; have hj := j.2
  simp only [transpose_apply, Anu, of_apply, eq_comm (a := j), add_comm j.1 i.1]
  split_ifs <;> first | rfl | omega

lemma AA_mul_apply (B : Mx n ℚ) (i j : Fin n) : (AA n nu * B) i j = sg nu i * B (pt nu i) j :=
  AA_mulVec (fun l => B l j) i

/-! ### Irreducibility -/

lemma block_charpoly (T : Mx n ℚ) (P : Fin n → Prop) [DecidablePred P] :
    (T.charmatrix.toSquareBlockProp P).det = (T.toSquareBlockProp P).charpoly := by
  rw [charpoly]; congr 1
  ext i j : 1
  simp only [toSquareBlockProp, toBlock_apply, charmatrix_apply, diagonal_apply, Subtype.ext_iff]

lemma not_isUnit_charpoly {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (T : Matrix ι ι ℚ) : ¬ IsUnit T.charpoly :=
  Polynomial.not_isUnit_of_natDegree_pos _ (by rw [charpoly_natDegree_eq_dim]; exact Fintype.card_pos)

lemma not_irreducible {T : Mx n ℚ} {l : ℕ} (h0 : 0 < l) (hl : l < n)
    (h : ∀ i j : Fin n, l ≤ i.1 → j.1 < l → T i j = 0) : ¬ Irreducible T.charpoly := by
  intro hirr
  have e := twoBlockTriangular_det T.charmatrix (fun i : Fin n => i.1 < l) fun i hi j hj => by
    have hne : i ≠ j := by rintro rfl; exact hi hj
    rw [charmatrix_apply_ne T i j hne, h i j (not_lt.1 hi) hj]; simp
  rw [block_charpoly, block_charpoly] at e
  have : Nonempty {i : Fin n // i.1 < l} := ⟨⟨⟨0, by omega⟩, h0⟩⟩
  have : Nonempty {i : Fin n // ¬ i.1 < l} := ⟨⟨⟨l, hl⟩, lt_irrefl l⟩⟩
  rcases hirr.isUnit_or_isUnit e with h' | h'
  exacts [not_isUnit_charpoly _ h', not_isUnit_charpoly _ h']

/-! ### Common isotropic spaces -/

/-- The vector of the radical indexed by `o`. -/
def rv (B : Mx n ℚ) (p : ℕ → ℕ) (k : ℕ) (o : Fin n) : Fin n → ℚ :=
  Pi.single o 1 - cf (Ix n p k) B o

variable {B : Mx n ℚ} {p : ℕ → ℕ}

lemma mulVec_eq_pr' (hs : B.IsSymm) (v : Fin n → ℚ) (i : Fin n) : (B *ᵥ v) i = pr' B v i :=
 by
  unfold mulVec dotProduct pr'
  exact sum_congr rfl fun j _ => by rw [hs.apply i j, mul_comm]

lemma mulVec_rv (hs : B.IsSymm) (k : ℕ) (o i : Fin n) :
    (B *ᵥ rv B p k o) i = res (Ix n p k) B o i := by
  rw [mulVec_eq_pr' hs, rv, pr'_sub, pr'_single, res]

/-- The matrix with columns `rv B p k o`, `o ∈ J`. -/
def rM (B : Mx n ℚ) (p : ℕ → ℕ) (k : ℕ) (J : Finset (Fin n)) : Matrix (Fin n) J ℚ :=
  of fun i o => rv B p k o i

lemma rM_inj {k : ℕ} {J : Finset (Fin n)} (hI : (msk (Ix n p k) B).det ≠ 0)
    (hJ : ∀ o ∈ J, Op p k o) : Function.Injective (rM B p k J).mulVecLin := by
  have : ∀ (c : J → ℚ) (o : J), (rM B p k J *ᵥ c) o = c o := by
    intro c o
    have e : ∀ o' : J, rM B p k J o o' = if o' = o then 1 else 0 := by
      intro o'
      simp [rM, rv, cf_out hI _ (hJ o o.2).not_mem, Pi.single_apply, eq_comm]
    simp [mulVec, dotProduct, e]
  intro c c' h
  ext o
  rw [← this c o, ← this c' o]
  exact congrFun h o

lemma dot_eq_zero {x y : Fin n → ℚ} (h : ∀ i, x i = 0 ∨ y i = 0) : x ⬝ᵥ y = 0 :=
  sum_eq_zero fun i _ => (h i).elim (fun h => by rw [h, zero_mul]) fun h => by rw [h, mul_zero]

lemma commonIso_of {ι : Type} [Fintype ι] (hι : Fintype.card ι = rk n)
    (L : (ι → ℚ) →ₗ[ℚ] (Fin n → ℚ)) (hL : Function.Injective L) {A C : Mx n ℚ}
    (h : ∀ c c', L c ⬝ᵥ A *ᵥ L c' = 0 ∧ L c ⬝ᵥ C *ᵥ L c' = 0) : CommonIso A C := by
  refine ⟨LinearMap.range L, by rw [LinearMap.finrank_range_of_inj hL]; simpa using hι, ?_⟩
  rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩
  exact h c c'

/-- A combination of columns vanishes where every column does. -/
lemma comb_eq_zero {ι : Type} [Fintype ι] {E : Matrix (Fin n) ι ℚ} (c : ι → ℚ) {i : Fin n}
    (h : ∀ o, E i o = 0) : (E *ᵥ c) i = 0 := sum_eq_zero fun o _ => by simp [h o]

lemma card_op (k : ℕ) (hk : k ≤ n) :
    (univ.filter fun o : Fin n => Op p k o).card = ((range k).filter fun i => k ≤ p i).card := by
  refine card_nbij Fin.val (fun o ho => ?_) (fun _ _ _ _ h => Fin.ext h) fun i hi => ?_
  · have := (mem_filter.1 (mem_coe.1 ho)).2
    exact mem_coe.2 (mem_filter.2 ⟨mem_range.2 this.1, this.2⟩)
  · simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hi
    exact ⟨⟨i, by omega⟩, mem_coe.2 (mem_filter.2 ⟨mem_univ _, hi⟩), rfl⟩

theorem adm_of_pat (hnu : 2 * nu < n) (hs : B.IsSymm) (hd : B.det ≠ 0)
    (hA : Admissible (AA n nu) B) (hp : Pat B p) : Adm n nu p where
  invol := hp.invol
  le := hnu
  cut l hl1 hl2 := by
    by_contra hc
    push Not at hc
    have hk : n - l ≤ n := by omega
    have hz : ∀ i j : Fin n, i.1 < l → j.1 < n - l → B i j = 0 := by
      intro i j hi hj
      have ho : Op p (n - l) i := ⟨by omega, hc i hi⟩
      have := hp.stage.rad _ hk i j ho hj
      rw [res, pr'_eq_sum fun m hm => cf_out (hp.stage.det _ hk) i hm, sum_eq_zero, sub_zero] at this
      · exact this
      intro m hm
      have h1 := (mem_Ix.1 hm).2
      have h2 : l ≤ m.1 := by by_contra h2; have := hc m (by omega); omega
      rw [hp.stage.supp _ hk i m ho (show i.1 ≤ m.1 by omega), zero_mul]
    have hirr := hA.1
    rw [AA_inv hnu] at hirr
    refine not_irreducible hl1 (by omega) (fun i j hi hj => ?_) hirr
    rw [AA_mul_apply, hs.apply, hz j _ hj, mul_zero]
    have := i.2
    unfold pt; split_ifs
    · rw [Fin.val_rev]; omega
    · omega
  rank hr k hk := by
    by_contra hc
    rw [not_lt, ← card_op k hk] at hc
    obtain ⟨J, hJ, hcard⟩ := exists_subset_card_eq hc
    have hJ' : ∀ o ∈ J, Op p k o := fun o ho => (mem_filter.1 (hJ ho)).2
    have hcard' : Fintype.card J = rk n := by rw [Fintype.card_coe, hcard, rk]; omega
    have hI := hp.stage.det k hk
    have hinj := rM_inj hI hJ'
    -- support of the combinations and of their images
    have hx : ∀ c (i : Fin n), k ≤ i.1 → (rM B p k J *ᵥ c) i = 0 := fun c i hi =>
      comb_eq_zero c fun o => by
        have := (hJ' o o.2).1
        have h1 : i ≠ o := fun e => by rw [e] at hi; omega
        simp [rM, rv, h1, cf_out hI _ (show i ∉ Ix n p k from fun h => by
          have := (mem_Ix.1 h).1; omega)]
    have hy : ∀ c (i : Fin n), i.1 < k → (B *ᵥ rM B p k J *ᵥ c) i = 0 := fun c i hi => by
      rw [mulVec_mulVec]
      refine comb_eq_zero c fun o => ?_
      change (B *ᵥ rv B p k o) i = 0
      rw [mulVec_rv hs]; exact hp.stage.rad k hk o i (hJ' o o.2) hi
    -- `A` vanishes on the first `m ≤ nu` coordinates
    have hAiso : ∀ m ≤ nu, ∀ x y : Fin n → ℚ, (∀ i : Fin n, m ≤ i.1 → x i = 0) →
        (∀ i : Fin n, m ≤ i.1 → y i = 0) → x ⬝ᵥ AA n nu *ᵥ y = 0 := by
      intro m hm x y hx hy
      refine dot_eq_zero fun i => ?_
      by_cases hi : m ≤ i.1
      · exact Or.inl (hx i hi)
      · right
        rw [AA_mulVec, hy, mul_zero]
        unfold pt; rw [ite_eq_left (Or.inl (by omega)), Fin.val_rev]; omega
    have hBiso : ∀ c c', (rM B p k J *ᵥ c) ⬝ᵥ B *ᵥ rM B p k J *ᵥ c' = 0 := fun c c' =>
      dot_eq_zero fun i => if h : k ≤ i.1 then Or.inl (hx c i h) else Or.inr (hy c' i (by omega))
    by_cases hkr : k ≤ nu
    · exact hA.2.1 (commonIso_of hcard' _ hinj fun c c' => ⟨hAiso k hkr _ _ (hx c) (hx c'), hBiso c c'⟩)
    · have hAA : ∀ v, AA n nu *ᵥ AA n nu *ᵥ v = v := fun v => by
        rw [mulVec_mulVec, AA_mul_AA hnu, one_mulVec]
      have hBB : ∀ v, B⁻¹ *ᵥ B *ᵥ v = v := fun v => by
        rw [mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit hd), one_mulVec]
      have hT : ∀ c (i : Fin n), n - k ≤ i.1 → (AA n nu *ᵥ B *ᵥ rM B p k J *ᵥ c) i = 0 := by
        intro c i hi
        rw [AA_mulVec, hy c, mul_zero]
        have := i.2
        unfold pt; split_ifs
        · rw [Fin.val_rev]; omega
        · omega
      have hinj' : Function.Injective ((AA n nu * B).mulVecLin ∘ₗ (rM B p k J).mulVecLin) := by
        intro x y h
        refine hinj ?_
        have := congrArg (fun v => B⁻¹ *ᵥ AA n nu *ᵥ v) h
        simpa [← mulVec_mulVec, hAA, hBB] using this
      refine hA.2.2 (commonIso_of hcard' _ hinj' fun c c' => ?_)
      simp only [LinearMap.comp_apply, mulVecLin_apply, ← mulVec_mulVec]
      refine ⟨hAiso (n - k) (by omega) _ _ (hT c) (hT c'), ?_⟩
      rw [hAA, hBB]
      rw [dotProduct_mulVec, ← mulVec_transpose, (AA_symm hnu).eq, hAA, dotProduct_comm]
      exact hBiso c' c

end
end CountPart.Cusp
