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

public import ThinPart.WeightModel.Coef
public import ThinPart.LieArith.Kummer

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace WeightModel.HW

open Module Finset Matrix ThinPart LieArith
open Shared.Tor (cst ev_cst pr)
open LieArith.Cv (fw ac hgt hgt_eq hgt_s hgt_neg)

noncomputable section

/-! # Determinant one on blocks and the fixed integral data of the model -/

/-! ### Determinant one on each block -/

section Det
variable {S : RSys} {F : Type} [Field F]

/-- The `i`-th block completed by the identity. -/
def cmp (i : Fin S.r) (A : Mat (nn S) F) : Mat (nn S) F :=
  Matrix.of fun p q => if bk S p = i ∧ bk S q = i then A p q else (1 : Mat (nn S) F) p q

/-- The projection to the `i`-th block. -/
def pb (F : Type) [Field F] (i : Fin S.r) : Mat (nn S) F :=
  diagonal fun a => if bk S a = i then 1 else 0

theorem pb_comm (i : Fin S.r) {A : Mat (nn S) F} (hA : A ∈ bd S F) : Commute (pb F i) A := by
  ext p q
  simp only [pb, mul_diagonal, diagonal_mul]
  by_cases e : bk S p = bk S q
  · rw [e, mul_comm]
  · simp [hA p q e]

theorem pb_mul (i : Fin S.r) : pb F i * pb F i = pb F i := by
  rw [pb, diagonal_mul_diagonal]; congr 1; ext a; split_ifs <;> simp

theorem cmp_eq (i : Fin S.r) {A : Mat (nn S) F} (hA : A ∈ bd S F) :
    cmp i A = 1 - pb F i + pb F i * A := by
  ext p q
  simp only [cmp, pb, of_apply, Matrix.add_apply, diagonal_mul, Matrix.sub_apply, diagonal_apply]
  by_cases h1 : bk S p = i
  · by_cases h2 : bk S q = i
    · by_cases h3 : p = q <;> simp [h1, h2, h3, Matrix.one_apply]
    · have h3 : p ≠ q := by rintro rfl; exact h2 h1
      simp [h1, h2, h3, hA p q (h1 ▸ Ne.symm h2)]
  · by_cases h3 : p = q
    · subst h3; simp [h1]
    · simp [h3, h1]

theorem cmp_mul (i : Fin S.r) {A B : Mat (nn S) F} (hA : A ∈ bd S F) (hB : B ∈ bd S F) :
    cmp i (A * B) = cmp i A * cmp i B := by
  rw [cmp_eq i (mul_mem hA hB), cmp_eq i hA, cmp_eq i hB]
  have h2 : ∀ C, A * (pb F i * C) = pb F i * (A * C) := fun C => by
    rw [← mul_assoc, ← (pb_comm i hA).eq, mul_assoc]
  have h1 : ∀ C, pb F i * (pb F i * C) = pb F i * C := fun C => by rw [← mul_assoc, pb_mul]
  have h3 : A * pb F i = pb F i * A := (pb_comm i hA).eq.symm
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, pb_mul, h1, h2, h3]
  abel

theorem cmp_one (i : Fin S.r) : cmp i (1 : Mat (nn S) F) = 1 := by
  rw [cmp_eq i (one_mem _)]; simp

theorem cmp_nilExp (i : Fin S.r) {A : Mat (nn S) F} (hA : A ∈ bd S F) :
    cmp i (nilExp A) = nilExp (pb F i * A) := by
  have e : pb F i * (nilExp A - 1) = nilExp (pb F i * A) - 1 := by
    rw [Cv.nilExp_sub_one, Cv.nilExp_sub_one, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, (pb_comm i hA).mul_pow, IsIdempotentElem.pow_succ_eq (a := pb F i) j (pb_mul i)]
  rw [cmp_eq i (nilExp_mem hA), ← sub_add_cancel (nilExp (pb F i * A)) 1, ← e, mul_sub, mul_one]
  abel

/-- The pairs whose first component lies in `B` and has determinant one under each `c i`. -/
def slG {X : Cv.Dat} {ι : Type} (B : Subalgebra F (Mat X.n F)) (c : ι → Mat X.n F → Mat X.n F)
    (h1 : ∀ i, c i 1 = 1) (hm : ∀ i {A A'}, A ∈ B → A' ∈ B → c i (A * A') = c i A * c i A') :
    Subgroup (Cv.Pr X F) where
  carrier := {u | u ∈ bdG B ∧ ∀ i, (c i (u.1 : Mat X.n F)).det = 1}
  one_mem' := ⟨one_mem (bdG B), fun i => by
    rw [Prod.fst_one, Units.val_one, h1, det_one]⟩
  mul_mem' {u v} hu hv := ⟨mul_mem hu.1 hv.1, fun i => by
    rw [Prod.fst_mul, Units.val_mul, hm i hu.1.1 hv.1.1, det_mul, hu.2, hv.2, one_mul]⟩
  inv_mem' {u} hu := ⟨inv_mem hu.1, fun i => by
    have := congrArg (fun A => (c i A).det) u.1.mul_inv
    simpa only [hm i hu.1.1 hu.1.2, det_mul, hu.2, one_mul, h1, det_one, Prod.fst_inv] using this⟩

theorem det_cmp_nilExp [CharZero F] {A : Mat (nn S) F} (hA : A ∈ bd S F) (hn : IsNilpotent A)
    (i : Fin S.r) : (cmp i (nilExp A)).det = 1 := by
  rw [cmp_nilExp i hA]; exact det_nilExp ((pb_comm i hA).isNilpotent_mul_left hn)

variable {D : ℕ} {h : S.r + S.m = D} [CharZero F] {P : Cv.Rep (dat S h) F}

/-- Elements of `G0` have determinant one on each block. -/
theorem IsM.det_cmp (hP : IsM P) {u : Cv.Pr (dat S h) F} (hu : u ∈ P.G0) (i : Fin S.r) :
    (cmp i (u.1 : Mat (nn S) F)).det = 1 := by
  have key : ∀ i t, (P.xr i t).1.val ∈ bd S F ∧ ∀ j, (cmp j (P.xr i t).1.val).det = 1 :=
    fun i t => by
      have hn := (P.nil_e i).smul t
      rw [Cv.Rep.xr, Cv.Rep.coe_E_fst hn]
      exact ⟨nilExp_mem (hP.bd' _), det_cmp_nilExp (hP.bd' _) hn⟩
  exact (Cv.Rep.G0_le (K := slG (bd S F) cmp cmp_one fun i => cmp_mul i) (fun i t =>
    ⟨⟨(key i t).1, by rw [← Prod.fst_inv, ← Cv.Rep.xr_neg]; exact (key i _).1⟩, (key i t).2⟩) hu).2 i

end Det


/-! ### Levels -/

/-- An additive subgroup stable under the algebraic integers. -/
structure IL (F V : Type) [Field F] [AddCommGroup V] [Module F V] where
  grp : AddSubgroup V
  stb : ∀ {s : F}, IsIntegral ℤ s → ∀ {x : V}, x ∈ grp → s • x ∈ grp

instance {F V : Type} [Field F] [AddCommGroup V] [Module F V] : SetLike (IL F V) V :=
  ⟨fun Λ => Λ.grp, fun _ _ h => by
    cases ‹IL F V›; cases ‹IL F V›; congr; exact SetLike.coe_injective h⟩

instance {F V : Type} [Field F] [AddCommGroup V] [Module F V] : AddSubgroupClass (IL F V) V where
  add_mem {Λ} := add_mem (s := Λ.grp)
  zero_mem Λ := zero_mem Λ.grp
  neg_mem {Λ} := neg_mem (s := Λ.grp)

/-- A modulus: an algebraic integer. -/
structure Md (F : Type) [Field F] where
  val : F
  int : IsIntegral ℤ val

/-- `s` divides `t` in the algebraic integers. -/
def Dv {F : Type} [Field F] (s t : F) : Prop := ∃ d, IsIntegral ℤ d ∧ t = s * d

theorem Dv.trans {F : Type} [Field F] {s t u : F} (h : Dv s t) (h' : Dv t u) : Dv s u := by
  obtain ⟨d, hd, rfl⟩ := h; obtain ⟨d', hd', rfl⟩ := h'
  exact ⟨d * d', hd.mul hd', mul_assoc _ _ _⟩

section Lv
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
  {M : Md F} {Λ : IL F V} {e f : ℕ} {x y : V}

/-- `M ^ e • x` lies in `Λ`. -/
def Lv (M : Md F) (Λ : IL F V) (e : ℕ) (x : V) : Prop := M.val ^ e • x ∈ Λ

theorem Lv.of_mem (h : x ∈ Λ) : Lv M Λ e x := Λ.stb (M.int.pow e) h

theorem Lv.mono (h : Lv M Λ e x) (hef : e ≤ f) : Lv M Λ f x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hef
  rw [Lv, pow_add, mul_comm, mul_smul]; exact Λ.stb (M.int.pow d) h

theorem Lv.add (hx : Lv M Λ e x) (hy : Lv M Λ e y) : Lv M Λ e (x + y) := by
  rw [Lv, smul_add]; exact add_mem hx hy

theorem Lv.sub (hx : Lv M Λ e x) (hy : Lv M Λ e y) : Lv M Λ e (x - y) := by
  rw [Lv, smul_sub]; exact sub_mem hx hy

theorem Lv.zero : Lv M Λ e (0 : V) := Lv.of_mem (zero_mem _)

theorem Lv.sum {ι : Type} (s : Finset ι) {x : ι → V} (h : ∀ i ∈ s, Lv M Λ e (x i)) :
    Lv M Λ e (∑ i ∈ s, x i) := by
  rw [Lv, smul_sum]; exact sum_mem h

theorem Lv.zsmul (h : Lv M Λ e x) (z : ℤ) : Lv M Λ e (z • x) := by
  rw [Lv, smul_comm]; exact zsmul_mem h _

theorem Lv.of_span {s : Set V} (hs : ∀ x ∈ s, Lv M Λ e x) (h : x ∈ Submodule.span ℤ s) :
    Lv M Λ e x := by
  induction h using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => exact Lv.zero
  | add _ _ _ _ h h' => exact h.add h'
  | smul z _ _ h => exact h.zsmul z

theorem Lv.ism {s : F} (hs : IsIntegral ℤ s) (h : Lv M Λ e x) : Lv M Λ e (s • x) := by
  rw [Lv, smul_comm]; exact Λ.stb hs h

theorem Lv.of_dv {s : F} (hs : Dv s M.val) (h : Lv M Λ e (s • x)) : Lv M Λ (e + 1) x := by
  obtain ⟨d, hd, e'⟩ := hs
  have := h.ism hd
  rwa [Lv, smul_smul, smul_smul, mul_right_comm, mul_assoc, ← e', ← pow_succ] at this

theorem Lv.of_nsmul {N : ℕ} (hN : Dv (N : F) M.val) (h : Lv M Λ e (N • x)) :
    Lv M Λ (e + 1) x := Lv.of_dv hN (by rwa [Nat.cast_smul_eq_nsmul])

end Lv

/-! ### Fixed integral data -/

/-- `N q` is an integer. -/
def Dq (N : ℕ) (q : ℚ) : Prop := ∃ z : ℤ, (N : ℚ) * q = z

theorem Dq.of_dvd {N N' : ℕ} {q : ℚ} (h : Dq N q) (hd : N ∣ N') : Dq N' q := by
  obtain ⟨z, hz⟩ := h; obtain ⟨d, rfl⟩ := hd
  exact ⟨z * d, by push_cast; rw [← hz]; ring⟩

theorem exists_dq {ι : Type} [Fintype ι] (f : ι → ℚ) : ∃ N, 0 < N ∧ ∀ i, Dq N (f i) :=
  ⟨∏ i, (f i).den, prod_pos fun i _ => (f i).den_pos, fun i =>
    Dq.of_dvd ⟨(f i).num, Rat.den_mul_eq_num _⟩ (dvd_prod_of_mem (fun i => (f i).den) (mem_univ i))⟩

theorem Dq.cast {F : Type} [Field F] [CharZero F] {N : ℕ} {q : ℚ} (h : Dq N q) :
    ∃ z : ℤ, (N : F) * q = z := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, by simpa using congrArg (Rat.cast : ℚ → F) hz⟩

theorem Dq.lv {F V : Type} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    {M : Md F} {N e : ℕ} {Λ : IL F V} {x : V} {q : ℚ} (h : Dq N q)
    (hN : Dv (N : F) M.val) (hx : Lv M Λ e x) : Lv M Λ (e + 1) ((q : F) • x) := by
  obtain ⟨z, hz⟩ := h.cast (F := F)
  refine Lv.of_nsmul hN ?_
  rw [← Nat.cast_smul_eq_nsmul F, smul_smul, hz, Int.cast_smul_eq_zsmul]; exact hx.zsmul z

/-- The product of the matrices of a word. -/
def wdm {S : RSys} {n : ℕ} {F : Type} [Field F] (A : S.Ix → Mat n F) (w : List S.Ix) : Mat n F :=
  (w.map A).prod

theorem wdm_cons {S : RSys} {n : ℕ} {F : Type} [Field F] (A : S.Ix → Mat n F) (a : S.Ix)
    (w : List S.Ix) : wdm A (a :: w) = A a * wdm A w := List.prod_cons

theorem wdm_nil {S : RSys} {n : ℕ} {F : Type} [Field F] (A : S.Ix → Mat n F) : wdm A [] = 1 := rfl

theorem mq_wdm {S : RSys} {n : ℕ} (F : Type) [Field F] [CharZero F] (A : S.Ix → Mat n ℚ)
    (w : List S.Ix) : mq F (wdm A w) = wdm (fun a => mq F (A a)) w := by
  induction w with
  | nil => exact mq_one
  | cons a w ih => rw [wdm_cons, wdm_cons, mq_mul, ih]

/-- The products of at most `K` matrices of the model. -/
def wds (S : RSys) (F : Type) [Field F] (K : ℕ) : Set (Mat (nn S) F) :=
  {A | ∃ w : List S.Ix, w.length ≤ K ∧ A = wdm (fun a => mq F (mdl S a)) w}

section Fx
variable {S : RSys} {D : ℕ} (h : S.r + S.m = D)

/-- The inverse of the Killing matrix of the model. -/
def ki : Mat D ℚ := (killingMat (cq h))⁻¹

/-- The Killing pairing of the `j`-th simple pair. -/
def ks (j : Fin S.r) : ℚ := killing (cq h) (sv' h ℚ (.inr (S.s j))) (sv' h ℚ (.inr (S.neg (S.s j))))

/-- The rational numbers of the model whose denominators matter. -/
def fxq : (S.Ix × Fin (nn S) × Fin (nn S)) ⊕ (S.Ix × Fin (nn S) × Fin (nn S)) ⊕ (Fin D × Fin D) ⊕
    S.Ix ⊕ Fin S.r → ℚ
  | .inl (a, p, q) => mdl S a p q
  | .inr (.inl (a, p, q)) => du S a p q
  | .inr (.inr (.inl (i, j))) => ki h i j
  | .inr (.inr (.inr (.inl (.inl _)))) => (S.C.det : ℚ)⁻¹
  | .inr (.inr (.inr (.inl (.inr i)))) => sc S i
  | .inr (.inr (.inr (.inr j))) => ks h j

/-- `N` clears the denominators of the model and `K` bounds the lengths of its words. -/
structure Fx (N K : ℕ) : Prop where
  pos : 0 < N
  den : ∀ i, Dq N (fxq h i)
  len : ∀ i, (ch S i).2.length ≤ K
  gen : ∀ p q, bk S p = bk S q → (N : ℚ) • Matrix.single p q (1 : ℚ) ∈ Submodule.span ℤ (wds S ℚ K)

end Fx


section Fx2
variable {S : RSys} {D : ℕ} {h : S.r + S.m = D}

/-- The products of matrices of the model. -/
def wdm' (S : RSys) : Submonoid (Mat (nn S) ℚ) where
  carrier := Set.range (wdm (mdl S))
  one_mem' := ⟨[], rfl⟩
  mul_mem' := by
    rintro _ _ ⟨w, rfl⟩ ⟨w', rfl⟩; exact ⟨w ++ w', by simp [wdm]⟩

theorem exists_span_wds (hv : Vld h) {p q : Fin (nn S)} (hpq : bk S p = bk S q) :
    ∃ K, Matrix.single p q (1 : ℚ) ∈ Submodule.span ℚ (wds S ℚ K) := by
  have h1 : Matrix.single p q (1 : ℚ) ∈ (lr (hv.RM ℚ)).alg := by
    rw [(hv.isM ℚ).alg_eq hv]; exact single_bd hpq _
  have h2 : (lr (hv.RM ℚ)).alg ≤ Algebra.adjoin ℚ (Set.range (mdl S)) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, rfl⟩
    change tm h ℚ x ∈ Algebra.adjoin ℚ _
    rw [tm_apply]
    exact sum_mem fun a _ => Subalgebra.smul_mem _ (by rw [mq_self]; exact Algebra.subset_adjoin ⟨a, rfl⟩) _
  have h3 := h2 h1
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at h3
  have h4 : Submonoid.closure (Set.range (mdl S)) ≤ wdm' S :=
    Submonoid.closure_le.2 (by rintro _ ⟨a, rfl⟩; exact ⟨[a], mul_one _⟩)
  have h5 := Submodule.span_mono h4 h3
  have mono : ∀ {K K'}, K ≤ K' → Submodule.span ℚ (wds S ℚ K) ≤ Submodule.span ℚ (wds S ℚ K') :=
    fun hK => Submodule.span_mono (by rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hw.trans hK, rfl⟩)
  generalize Matrix.single p q (1 : ℚ) = A at h5
  induction h5 using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨w, rfl⟩ := hA
    exact ⟨w.length, Submodule.subset_span ⟨w, le_rfl, by simp only [mq_self]⟩⟩
  | zero => exact ⟨0, zero_mem _⟩
  | add _ _ _ _ ih ih' =>
    obtain ⟨K, hK⟩ := ih; obtain ⟨K', hK'⟩ := ih'
    exact ⟨max K K', add_mem (mono (le_max_left _ _) hK) (mono (le_max_right _ _) hK')⟩
  | smul t _ _ ih => exact ih.imp fun _ => Submodule.smul_mem _ t

theorem exists_int_span {n : ℕ} {s : Set (Mat n ℚ)} {A : Mat n ℚ} (hA : A ∈ Submodule.span ℚ s) :
    ∃ N : ℕ, 0 < N ∧ (N : ℚ) • A ∈ Submodule.span ℤ s := by
  induction hA using Submodule.span_induction with
  | mem A hA => exact ⟨1, one_pos, by simpa using Submodule.subset_span hA⟩
  | zero => exact ⟨1, one_pos, by simp⟩
  | add A B _ _ ih ih' =>
    obtain ⟨N, hN, h1⟩ := ih; obtain ⟨N', hN', h2⟩ := ih'
    refine ⟨N * N', mul_pos hN hN', ?_⟩
    rw [smul_add, Nat.cast_mul]
    refine add_mem ?_ ?_
    · rw [mul_comm, mul_smul, Nat.cast_smul_eq_nsmul]; exact nsmul_mem h1 _
    · rw [mul_smul, Nat.cast_smul_eq_nsmul]; exact nsmul_mem h2 _
  | smul t A _ ih =>
    obtain ⟨N, hN, h1⟩ := ih
    refine ⟨t.den * N, mul_pos t.den_pos hN, ?_⟩
    rw [Nat.cast_mul, smul_smul, mul_right_comm, Rat.den_mul_eq_num, mul_smul,
      Int.cast_smul_eq_zsmul]
    exact zsmul_mem h1 _

theorem exists_fx (hv : Vld h) : ∃ N K, Fx h N K := by
  have key : ∀ pq : Fin (nn S) × Fin (nn S), ∃ N K : ℕ, 0 < N ∧ (bk S pq.1 = bk S pq.2 →
      (N : ℚ) • Matrix.single pq.1 pq.2 (1 : ℚ) ∈ Submodule.span ℤ (wds S ℚ K)) := fun pq => by
    by_cases e : bk S pq.1 = bk S pq.2
    · obtain ⟨K, hK⟩ := exists_span_wds hv e
      obtain ⟨N, hN, h1⟩ := exists_int_span hK
      exact ⟨N, K, hN, fun _ => h1⟩
    · exact ⟨1, 0, one_pos, fun e' => absurd e' e⟩
  choose N K hN hK using key
  obtain ⟨N₀, hN₀, h₀⟩ := exists_dq (fxq h)
  refine ⟨N₀ * ∏ pq, N pq, max (univ.sup fun i => (ch S i).2.length) (univ.sup K),
    mul_pos hN₀ (prod_pos fun i _ => hN i), fun i => (h₀ i).of_dvd (dvd_mul_right _ _),
    fun i => le_max_of_le_left (le_sup (f := fun i => (ch S i).2.length) (mem_univ i)),
    fun p q e => ?_⟩
  obtain ⟨d, hd⟩ : N (p, q) ∣ N₀ * ∏ pq, N pq :=
    (dvd_prod_of_mem N (mem_univ (p, q))).mul_left _
  rw [hd, Nat.cast_mul, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul]
  refine nsmul_mem (Submodule.span_mono ?_ (hK (p, q) e)) _
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, le_max_of_le_right (hw.trans (le_sup (f := K) (mem_univ _))), rfl⟩

end Fx2

/-- The fixed denominator and word length of the model of `S`. -/
def fx (S : RSys) : ℕ × ℕ := Classical.epsilon fun t : ℕ × ℕ => Fx (S := S) rfl t.1 t.2

theorem Vld.fx {S : RSys} {D : ℕ} {h : S.r + S.m = D} (hv : Vld h) : Fx h (fx S).1 (fx S).2 := by
  subst h
  obtain ⟨N, K, hNK⟩ := exists_fx hv
  exact Classical.epsilon_spec (p := fun t : ℕ × ℕ => Fx (S := S) rfl t.1 t.2) ⟨(N, K), hNK⟩

namespace Fx
variable {S : RSys} {D N K : ℕ} {h : S.r + S.m = D} (hf : Fx h N K)
include hf

theorem mdl (a : S.Ix) (p q : Fin (nn S)) : Dq N (HW.mdl S a p q) := hf.den (.inl (a, p, q))
theorem du (a : S.Ix) (p q : Fin (nn S)) : Dq N (HW.du S a p q) := hf.den (.inr (.inl (a, p, q)))
theorem ki (i j : Fin D) : Dq N (HW.ki h i j) := hf.den (.inr (.inr (.inl (i, j))))
theorem det (j : Fin S.r) : Dq N (S.C.det : ℚ)⁻¹ := hf.den (.inr (.inr (.inr (.inl (.inl j)))))
theorem sc (i : Fin S.m) : Dq N (HW.sc S i) := hf.den (.inr (.inr (.inr (.inl (.inr i)))))
theorem ks (j : Fin S.r) : Dq N (HW.ks h j) := hf.den (.inr (.inr (.inr (.inr j))))

/-- Each matrix unit inside a block, times `N`, is an integer combination of short words. -/
theorem gen' {F : Type} [Field F] [CharZero F] {p q : Fin (nn S)} (e : bk S p = bk S q) :
    N • Matrix.single p q (1 : F) ∈ Submodule.span ℤ (wds S F K) := by
  have h1 := hf.gen p q e
  rw [Nat.cast_smul_eq_nsmul] at h1
  have h2 : mq F (N • Matrix.single p q (1 : ℚ)) = N • Matrix.single p q (1 : F) := by
    rw [mq_eq, map_nsmul, ← mq_eq]; congr 1; ext a b; simp only [map_apply, Matrix.single_apply]
    split_ifs <;> simp
  rw [← h2]
  generalize N • Matrix.single p q (1 : ℚ) = A at h1
  induction h1 using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨w, hw, rfl⟩ := hA
    refine Submodule.subset_span ⟨w, hw, ?_⟩
    rw [mq_wdm]; simp only [mq_self]
  | zero => rw [mq_zero]; exact zero_mem _
  | add _ _ _ _ ih ih' => rw [mq_add]; exact add_mem ih ih'
  | smul z _ _ ih => rw [mq_eq, map_zsmul]; exact zsmul_mem ih _

end Fx

end

end WeightModel.HW
