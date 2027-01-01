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

public import OddDegreeKernel.Forms.Classify
import all OddDegreeKernel.Forms.Classify

/-!
# Reduction to standard form and finiteness of classes of unimodular forms
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Reps

open Matrix Finset Inputs Inputs.BB

noncomputable section

variable {n : ℕ}

/-! ### Counting signs -/

/-- The number of negative signs. -/
def cnt (ε : Fin n → Bool) : ℕ := Fintype.card {i // ε i = false}

/-- The first `k` signs negative. -/
def pat (k : ℕ) (i : Fin n) : Bool := decide (k ≤ i.1)

lemma cnt_pat {k : ℕ} (hk : k ≤ n) : cnt (pat (n := n) k) = k := by
  rw [cnt, Fintype.card_subtype]
  have : (univ.filter fun i : Fin n => pat k i = false) = univ.filter fun i : Fin n => i.1 < k := by
    ext i; simp [pat]
  rw [this, Fin.card_filter_val_lt, min_eq_right hk]

lemma cnt_le (ε : Fin n → Bool) : cnt ε ≤ n := by
  simpa [cnt] using Fintype.card_subtype_le fun i => ε i = false

lemma card_true (ε : Fin n → Bool) : Fintype.card {i // ε i = true} = n - cnt ε := by
  have := Fintype.card_subtype_compl fun i => ε i = false
  rw [Fintype.card_fin] at this
  rw [cnt, ← this]; simp

lemma cg_perm {ε δ : Fin n → Bool} (h : cnt ε = cnt δ) : Cg (dg ℚ ε) (dg ℚ δ) := by
  let σ : Equiv.Perm (Fin n) := Equiv.ofFiberEquiv (f := δ) (g := ε) fun b =>
    Fintype.equivOfCardEq (by
      cases b
      · exact h.symm
      · rw [card_true, card_true, h])
  have hσ : ∀ i, ε (σ i) = δ i := fun i => Equiv.ofFiberEquiv_map _ i
  refine cg_of_gram (fun i => eb (σ i)) ?_
  ext i j
  change bf _ (eb _) (eb _) = _
  rw [bf_eb]
  simp [dg, diagonal_apply, hσ]

lemma det_dg (ε : Fin n → Bool) : (dg ℚ ε).det = (-1) ^ cnt ε := by
  rw [dg, det_diagonal, cnt, Fintype.card_subtype]
  simp only [sgn1]
  rw [prod_ite]
  simp

lemma eq_one_of_sq {x y : ℚ} (h : x ^ 2 = y) (hy : y = 1 ∨ y = -1) : y = 1 := by
  rcases hy with hy | hy
  · exact hy
  · rw [hy] at h; nlinarith [sq_nonneg x]

lemma even_cnt {A : Mat n ℚ} (hA : A.det = 1) {ε : Fin n → Bool} (h : Cg A (dg ℚ ε)) :
    Even (cnt ε) := by
  obtain ⟨P, hP⟩ := h
  have := congrArg det hP
  rw [det_pb, hA, mul_one, det_dg] at this
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 (eq_one_of_sq this (neg_one_pow_eq_or _ _))

/-! ### From signs to `A_ν` -/

/-- The smaller entry of the signature. -/
def nu (n k : ℕ) : ℕ := min k (n - k)

lemma nu_le (k : ℕ) : 2 * nu n k ≤ n := by unfold nu; omega

/-- Coefficient of `e_i`. -/
def ca (ν : ℕ) (i : Fin n) : ℚ := if i.1 < ν ∨ ¬ Outer ν i then 1 else 1 / 2

/-- Coefficient of `e_{pr i}`. -/
def cbb (ν : ℕ) (i : Fin n) : ℚ := if i.1 < ν then 1 else if Outer ν i then -1 / 2 else 0

/-- The basis of the sign form in which it becomes `A_ν`. -/
def zz (ν : ℕ) (i : Fin n) : Fin n → ℚ := ca ν i • eb i + cbb ν i • eb (pr ν i)

lemma zz_apply (ν : ℕ) (i l : Fin n) :
    zz ν i l = (if l = i then ca ν i else 0) + (if l = pr ν i then cbb ν i else 0) := by
  simp [zz, eb, Pi.single_apply]

lemma bf_zz (d : Fin n → ℚ) (ν : ℕ) (i : Fin n) (x : Fin n → ℚ) :
    bf (diagonal d) (zz ν i) x = ca ν i * (d i * x i) + cbb ν i * (d (pr ν i) * x (pr ν i)) := by
  rw [zz, bf_add_left, bf_smul_left, bf_smul_left, bf_eb_left, bf_eb_left]
  simp [diagonal_apply]

lemma anu_apply' (ν : ℕ) (i j : Fin n) :
    anu n ν ℚ i j = if pr ν i = j then (sg ν i : ℚ) else 0 := by
  rw [anu, castM_apply, Anu_apply]; split_ifs <;> simp

lemma pat_lo {k : ℕ} {i : Fin n} (h : i.1 < nu n k) : pat k i = false := by
  unfold nu at h; simp [pat]; omega

lemma pat_hi {k : ℕ} {i : Fin n} (h : n ≤ i.1 + nu n k) : pat k i = true := by
  unfold nu at h; simp [pat]; omega

lemma pat_mid (hn : Odd n) {k : ℕ} (hk : Even k) (hkn : k ≤ n) {i : Fin n}
    (h : ¬ Outer (nu n k) i) : sgn1 ℚ (pat k i) = (-1) ^ nu n k := by
  unfold Outer at h
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, hb⟩ := hk
  by_cases h2 : 2 * k ≤ n
  · have e : nu n k = k := by unfold nu; omega
    rw [e] at h ⊢
    rw [Even.neg_one_pow ⟨b, hb⟩]
    simp [pat, sgn1, show k ≤ i.1 by omega]
  · have e : nu n k = n - k := by unfold nu; omega
    rw [e] at h ⊢
    rw [Odd.neg_one_pow ⟨a - b, by omega⟩]
    simp [pat, sgn1, show ¬ k ≤ i.1 by omega]

lemma gram_zz (hn : Odd n) {k : ℕ} (hk : Even k) (hkn : k ≤ n) :
    gram (dg ℚ (pat k)) (zz (nu n k)) = anu n (nu n k) ℚ := by
  have hν := nu_le (n := n) k
  ext i j
  change bf (diagonal _) _ _ = _
  rw [bf_zz, anu_apply', zz_apply, zz_apply]
  set ν := nu n k with hνdef
  have hlo : ∀ l : Fin n, l.1 < ν → Outer ν l ∧ pr ν l = l.rev ∧ ca ν l = 1 ∧ cbb ν l = 1 ∧
      sgn1 ℚ (pat k l) = -1 ∧ sg ν l = 1 := fun l hl => by
    have o : Outer ν l := Or.inl hl
    exact ⟨o, by simp [pr, o], by simp [ca, hl], by simp [cbb, hl],
      by simp [pat_lo hl, sgn1], by simp [sg, o]⟩
  have hhi : ∀ l : Fin n, n ≤ l.1 + ν → Outer ν l ∧ pr ν l = l.rev ∧ ca ν l = 1 / 2 ∧
      cbb ν l = -1 / 2 ∧ sgn1 ℚ (pat k l) = 1 ∧ sg ν l = 1 := fun l hl => by
    have o : Outer ν l := Or.inr hl
    have hl' : ¬ l.1 < ν := by omega
    exact ⟨o, by simp [pr, o], by simp [ca, hl', o], by simp [cbb, hl', o],
      by simp [pat_hi hl, sgn1], by simp [sg, o]⟩
  have hmid : ∀ l : Fin n, ¬ Outer ν l → pr ν l = l ∧ ca ν l = 1 ∧ cbb ν l = 0 ∧
      sgn1 ℚ (pat k l) = sg ν l := fun l hl =>
    ⟨by simp [pr, hl], by simp [ca, hl], by simp [cbb, hl, show ¬ l.1 < ν from fun e => hl (.inl e)],
      by rw [pat_mid hn hk hkn hl]; simp [sg, hl]; rfl⟩
  have rev_lo : ∀ l : Fin n, l.1 < ν → n ≤ l.rev.1 + ν := fun l hl => by
    rw [Fin.val_rev]; omega
  have rev_hi : ∀ l : Fin n, n ≤ l.1 + ν → l.rev.1 < ν := fun l hl => by
    rw [Fin.val_rev]; have := l.2; omega
  by_cases hrel : j = i ∨ j = pr ν i
  swap
  · push Not at hrel
    obtain ⟨h1, h2⟩ := hrel
    have h3 : i ≠ pr ν j := fun e => h2 (by rw [e, pr_pr])
    have h4 : pr ν i ≠ pr ν j := fun e => h1 (by rw [← pr_pr ν j, ← e, pr_pr])
    simp [h1.symm, h2.symm, h3, h4]
  by_cases hi1 : i.1 < ν
  · obtain ⟨o, p1, a1, b1, s1, g1⟩ := hlo i hi1
    obtain ⟨-, p2, a2, b2, s2, -⟩ := hhi _ (rev_lo i hi1)
    have hne := outer_ne_rev hν o
    rw [p1] at hrel ⊢
    rcases hrel with rfl | rfl
    · simp [p1, a1, b1, s1, s2, hne, hne.symm]
    · simp [p2, a1, b1, s1, s2, a2, b2, g1, hne, hne.symm]; norm_num
  by_cases hi2 : n ≤ i.1 + ν
  · obtain ⟨o, p1, a1, b1, s1, g1⟩ := hhi i hi2
    obtain ⟨-, p2, a2, b2, s2, -⟩ := hlo _ (rev_hi i hi2)
    have hne := outer_ne_rev hν o
    rw [p1] at hrel ⊢
    rcases hrel with rfl | rfl
    · simp [p1, a1, b1, s1, s2, hne, hne.symm]; norm_num
    · simp [p2, a1, b1, s1, s2, a2, b2, g1, hne, hne.symm]; norm_num
  obtain ⟨p1, a1, b1, s1⟩ := hmid i (by unfold Outer; omega)
  rw [p1, or_self] at hrel
  subst hrel
  simp [p1, a1, b1, s1]

lemma det_anu_of_pb {A P : Mat n ℚ} {ν : ℕ} (hA : A.det = 1) (h : pb P A = anu n ν ℚ) :
    (anu n ν ℚ).det = 1 := by
  have h1 := congrArg det h
  rw [det_pb, hA, mul_one] at h1
  have h2 := congrArg det (anu_mul_self (n := n) (K := ℚ) ν)
  rw [det_mul, det_one, ← sq] at h2
  exact eq_one_of_sq h1 (sq_eq_one_iff.1 h2)

lemma un_of_unimod {A : Mat n ℤ} (hA : Unimod A) : Un A := ⟨hA.1, by rw [hA.2]; exact isUnit_one⟩

lemma has_of_unimod (hn : Odd n) {A : Mat n ℤ} (hA : Unimod A) : Has (castM ℚ A) := by
  obtain ⟨r, rfl⟩ := hn
  exact has_of_un r A (un_of_unimod hA)

/-- Every unimodular form of odd size is congruent over `ℚ` to some standard form `A_ν`. -/
theorem exists_anu (hn : Odd n) {A : Mat n ℤ} (hA : Unimod A) :
    ∃ ν ≤ rk n, ∃ h : Mat n ℚ, h.det = 1 ∧ act h (castM ℚ A) = castM ℚ (Anu n ν) := by
  obtain ⟨ε, hε⟩ := has_of_unimod hn hA
  have hA1 : (castM ℚ A).det = 1 := by rw [castM_det, hA.2]; simp
  have hk := even_cnt hA1 hε
  have hkn := cnt_le ε
  obtain ⟨P, hP⟩ := (hε.trans (cg_perm (cnt_pat hkn).symm)).trans
    (cg_of_gram _ (gram_zz hn hk hkn))
  obtain ⟨d, -, hd⟩ := exists_den P
  obtain ⟨t, -, h1, h2, -⟩ := exists_basis' hn hA.2 (det_anu_of_pb hA1 hP) hP hd
  refine ⟨nu n (cnt ε), ?_, (t • P)ᵀ, by rw [det_transpose, h2], ?_⟩
  · have := nu_le (n := n) (cnt ε); obtain ⟨r, rfl⟩ := hn; unfold rk; omega
  · rw [act_eq_pb, transpose_transpose]; exact h1

/-! ### Finiteness -/

lemma exists_dom (hn : Odd n) {A : Mat n ℤ} (hA : Unimod A) : ∃ Ψ, Dom A Ψ := by
  obtain ⟨ε, P, hP⟩ := has_of_unimod hn hA
  have : pb (qr P) (castM ℝ A) = diagonal (sgn ε) := by
    rw [← qr_castM, ← qr_pb, hP]
    ext i j
    simp only [qr_apply, dg, diagonal_apply, sgn1, sgn]
    split_ifs <;> simp
  exact ⟨_, Frame.dom (B := castM ℝ A) (r := fun _ => 1) ⟨this, by simpa using this⟩ hA.2⟩

/-- `A` has the sublattice form `G` in the basis `P` of determinant `d`. -/
def Cls (G : Mat n ℤ) (d : ℤ) (c : Mat n (ZMod d.natAbs)) (A : Mat n ℤ) : Prop :=
  Unimod A ∧ ∃ P : Mat n ℤ, P.det = d ∧ pb P A = G ∧ castM (ZMod d.natAbs) P.adjugate = c

lemma eq_of_smul_eq {d : ℤ} (hd : d ≠ 0) {M N : Mat n ℤ} (h : d • M = d • N) : M = N := by
  ext i j; exact mul_left_cancel₀ hd (congrFun (congrFun h i) j)

lemma cls_rel {G : Mat n ℤ} {d : ℤ} (hd : d ≠ 0) {c : Mat n (ZMod d.natAbs)} {A A' : Mat n ℤ}
    (h : Cls G d c A) (h' : Cls G d c A') : ∃ γ : Mat n ℤ, γ.det = 1 ∧ pb γ A' = A := by
  obtain ⟨-, P, rfl, rfl, hc⟩ := h
  obtain ⟨-, P', hP', hG, hc'⟩ := h'
  have hdiv : ∀ i j, P.det ∣ P.adjugate i j - P'.adjugate i j := fun i j => by
    rw [← Int.natAbs_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact congrFun (congrFun (hc.trans hc'.symm) i) j
  choose W hW using hdiv
  have hdiff : P.adjugate = P'.adjugate + P.det • Matrix.of W := by
    ext i j; have := hW i j; simp; linarith
  set γ := 1 + P' * Matrix.of W with hγ
  have key : P.det • γ = P' * P.adjugate := by
    rw [hdiff, Matrix.mul_add, mul_adjugate, hP', mul_smul_comm, hγ, smul_add]
  refine ⟨γ, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact det_isEmpty
    have := congrArg det key
    rw [det_smul, det_mul, hP', det_adjugate, Fintype.card_fin, ← pow_succ',
      Nat.sub_add_cancel hn] at this
    exact mul_left_cancel₀ (pow_ne_zero n hd) (this.trans (mul_one _).symm)
  · apply eq_of_smul_eq (mul_ne_zero hd hd)
    have e1 : (P.det * P.det) • pb γ A' = pb (P.det • γ) A' := by
      simp only [pb, transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [e1, key, ← pb_pb, hG, pb_pb, mul_adjugate]
    simp only [pb, transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm, smul_smul,
      Matrix.one_mul, Matrix.mul_one]

lemma exists_cls_reps (G : Mat n ℤ) {d : ℤ} (hd : d ≠ 0) :
    ∃ S : Finset (Mat n ℤ), (∀ A ∈ S, Unimod A) ∧ ∀ A P : Mat n ℤ, Unimod A → P.det = d →
      pb P A = G → ∃ A' ∈ S, ∃ γ : Mat n ℤ, γ.det = 1 ∧ pb γ A' = A := by
  classical
  have : NeZero d.natAbs := ⟨Int.natAbs_ne_zero.2 hd⟩
  refine ⟨(univ.filter fun c => ∃ A, Cls G d c A).image fun c => Classical.epsilon (Cls G d c),
    fun A hA => ?_, fun A P hA h1 h2 => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 hA
    exact (Classical.epsilon_spec (mem_filter.1 hc).2).1
  · have hc : Cls G d _ A := ⟨hA, P, h1, h2, rfl⟩
    exact ⟨_, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, ⟨A, hc⟩⟩),
      cls_rel hd hc (Classical.epsilon_spec ⟨A, hc⟩)⟩

/-- Finitely many classes of unimodular forms. -/
theorem exists_reps (hn : Odd n) :
    ∃ Rep : Finset (Mat n ℤ), (∀ A ∈ Rep, Unimod A) ∧
      ∀ A : Mat n ℤ, Unimod A → ∃ A' ∈ Rep, ∃ γ : Mat n ℤ, γ.det = 1 ∧ pb γ A' = A := by
  classical
  obtain ⟨D, hD⟩ := exists_peeled n n (by exact_mod_cast hn.pos)
  have hrep : ∀ (G : Mat n ℤ) (d : ℤ), ∃ S : Finset (Mat n ℤ), (∀ A ∈ S, Unimod A) ∧
      (d ≠ 0 → ∀ A P : Mat n ℤ, Unimod A → P.det = d →
        pb P A = G → ∃ A' ∈ S, ∃ γ : Mat n ℤ, γ.det = 1 ∧ pb γ A' = A) := fun G d => by
    by_cases hd : d = 0
    · exact ⟨∅, by simp, fun h => absurd hd h⟩
    · obtain ⟨S, h1, h2⟩ := exists_cls_reps G hd
      exact ⟨S, h1, fun _ => h2⟩
  choose S hS hS' using hrep
  refine ⟨(finite_intMat n D).toFinset.biUnion fun G => (Icc (-G.det) G.det).biUnion (S G),
    fun A hA => ?_, fun A hA => ?_⟩
  · obtain ⟨G, -, hA⟩ := mem_biUnion.1 hA
    obtain ⟨d, -, hA⟩ := mem_biUnion.1 hA
    exact hS G d A hA
  obtain ⟨Ψ, hΨ⟩ := exists_dom hn hA
  obtain ⟨a, ha, hprod⟩ := exists_short hΨ.1
  have hG : (gram A a).det ≠ 0 := by
    rw [gram_eq, det_pb, hA.2, mul_one]; exact pow_ne_zero _ ha
  obtain ⟨s, y, μ, p⟩ := hD A _ a (hΨ.maj hA.1 hn.pos) hG hprod
  have hdet : (gram A y).det = (cols y).det ^ 2 := by rw [gram_eq, det_pb, hA.2, mul_one]
  have hd0 : (cols y).det ≠ 0 := fun e => p.det (by rw [hdet, e]; simp)
  obtain ⟨A', hA', hγ⟩ := hS' (gram A y) _ hd0 A (cols y) hA rfl (gram_eq A y).symm
  have hmem : (cols y).det ∈ Icc (-(gram A y).det) (gram A y).det := by
    rw [hdet, mem_Icc]
    rcases lt_or_gt_of_ne hd0 with h | h <;> constructor <;> nlinarith
  exact ⟨A', mem_biUnion.2 ⟨gram A y, (Set.Finite.mem_toFinset _).2 p.gram_le,
    mem_biUnion.2 ⟨_, hmem, hA'⟩⟩, hγ⟩

end
end LayerPart.Reps
