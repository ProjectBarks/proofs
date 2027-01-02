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

public import ThinPart.WeightModel.Fix

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace WeightModel.HW

open Module Finset Matrix ThinPart LieArith
open Shared.Tor (cst ev_cst pr)
open LieArith.Cv (fw ac hgt hgt_eq hgt_s hgt_neg)

noncomputable section

/-! # Blocks, highest vectors and generation in the fixed model -/

/-! ### Block diagonal matrices -/

section BD
variable (S : RSys) (F : Type) [Field F]

/-- The algebra of block diagonal matrices. -/
def bd : Subalgebra F (Mat (nn S) F) where
  carrier := {A | ∀ p q, bk S p ≠ bk S q → A p q = 0}
  mul_mem' {A B} hA hB p q h := by
    rw [Matrix.mul_apply]; refine sum_eq_zero fun l _ => ?_
    by_cases e : bk S p = bk S l
    · rw [hB l q (e ▸ h), mul_zero]
    · rw [hA p l e, zero_mul]
  add_mem' hA hB p q h := by rw [Matrix.add_apply, hA p q h, hB p q h, add_zero]
  algebraMap_mem' t p q h := by
    rw [Matrix.algebraMap_matrix_apply, if_neg]; rintro rfl; exact h rfl

variable {S F}

theorem mem_bd {A : Mat (nn S) F} : A ∈ bd S F ↔ ∀ p q, bk S p ≠ bk S q → A p q = 0 := Iff.rfl

theorem diag_bd (d : Fin (nn S) → F) : diagonal d ∈ bd S F := fun p q h =>
  diagonal_apply_ne _ (by rintro rfl; exact h rfl)

theorem asm_bd (A : ∀ i, Mat (sz S i) F) : asm (sz S) A ∈ bd S F := fun p q h => by
  obtain ⟨⟨i, a⟩, rfl⟩ := (bix (sz S)).surjective p
  obtain ⟨⟨l, b⟩, rfl⟩ := (bix (sz S)).surjective q
  rw [bk_bix, bk_bix] at h
  rw [asm_apply, blockDiagonal'_apply_ne _ _ _ h]

theorem mdl_bd (a : S.Ix) : mdl S a ∈ bd S ℚ := by
  rcases a with j | i
  · exact Subalgebra.smul_mem _ (diag_bd _) _
  · exact Subalgebra.smul_mem _ (chv_ind (p := (· ∈ bd S ℚ)) (fun g => asm_bd _)
      (fun x y hx hy => sub_mem (mul_mem hx hy) (mul_mem hy hx)) _ _) _

theorem tm_bd {D : ℕ} (h : S.r + S.m = D) (x : Vec D F) : tm h F x ∈ bd S F := by
  rw [tm_apply]
  exact sum_mem fun a _ => Subalgebra.smul_mem _ (fun p q e => by simp [mdl_bd a p q e]) _

theorem single_bd {p q : Fin (nn S)} (h : bk S p = bk S q) (t : F) :
    Matrix.single p q t ∈ bd S F := fun p' q' e => by
  rw [single_apply_of_ne]; rintro ⟨rfl, rfl⟩; exact e h

/-- The vectors supported in the `i`-th block. -/
def sp (i : Fin S.r) : Submodule F (Vec (nn S) F) where
  carrier := {x | ∀ a, bk S a ≠ i → x a = 0}
  add_mem' hx hy a h := by rw [Pi.add_apply, hx a h, hy a h, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' t x hx a h := by rw [Pi.smul_apply, hx a h, smul_zero]

theorem bd_sp {A : Mat (nn S) F} (hA : A ∈ bd S F) {i : Fin S.r} {x : Vec (nn S) F}
    (hx : x ∈ sp i) : A *ᵥ x ∈ sp i := fun a h => by
  change ∑ b, A a b * x b = 0; refine sum_eq_zero fun b _ => ?_
  by_cases e : bk S b = i
  · rw [hA a b (e ▸ h), zero_mul]
  · rw [hx b e, mul_zero]

theorem single_sp (a : Fin (nn S)) : (Pi.single a 1 : Vec (nn S) F) ∈ sp (bk S a) :=
  fun b h => Pi.single_eq_of_ne (by rintro rfl; exact h rfl) _

theorem finrank_sp (i : Fin S.r) : finrank F (sp (F := F) i) ≤ sz S i := by
  let p : sp (F := F) i →ₗ[F] Vec (sz S i) F :=
    LinearMap.pi fun a => LinearMap.proj (bix (sz S) ⟨i, a⟩) ∘ₗ (sp i).subtype
  have : Function.Injective p := (injective_iff_map_eq_zero p).2 fun x hx => Subtype.ext <|
    funext fun b => by
      obtain ⟨⟨l, a⟩, rfl⟩ := (bix (sz S)).surjective b
      by_cases e : l = i
      · subst e; exact congrFun hx a
      · exact x.2 _ (by rwa [bk_bix])
  simpa using LinearMap.finrank_le_finrank_of_injective this

end BD

/-! ### Transfer between highest weight modules -/

section Tr
variable {n : ℕ} {F : Type} [Field F]

/-- The rank one matrix `x ↦ π x • v`. -/
def r1 (v : Vec n F) (π : Vec n F →ₗ[F] F) : Mat n F := LinearMap.toMatrix' (π.smulRight v)

theorem r1_apply (v : Vec n F) (π : Vec n F →ₗ[F] F) (x : Vec n F) : r1 v π *ᵥ x = π x • v :=
  LinearMap.toMatrix'_mulVec _ _

theorem r1_single (p q : Fin n) : r1 (F := F) (Pi.single p 1) (LinearMap.proj q) =
    Matrix.single p q 1 := Cv.mat_ext' fun x => by
  rw [r1_apply, single_mulVec]; ext a; by_cases h : a = p <;> simp [h]

variable {S : RSys} {D D' : ℕ} [CharZero F] {c : Bracket D F} {c' : Bracket D' F}
  {R : RFr S c} {R' : RFr S c'} {M : LRep c n} {N' : LRep c' n} {i : Fin S.r}

/-- The operator carrying the canonical coordinates of `T'` to those of `T`. -/
def trf (T : Top R M (om S i)) (T' : Top R' N' (om S i)) (A : Mat (sz S i) F) : Mat n F :=
  ∑ b, ∑ a, (A * mq F (Gi S i)) b a • (low R M (wd S i b) * r1 T.v T'.π * up R' N' (wu S i a))

theorem trf_apply (T : Top R M (om S i)) (T' : Top R' N' (om S i)) (A : Mat (sz S i) F)
    (x : Vec n F) : trf T T' A *ᵥ x = T.emb (A *ᵥ T'.crd x) := by
  rw [Top.emb_apply, trf, sum_mulVec, Top.crd, LinearMap.comp_apply, toLin'_apply,
    mulVec_mulVec _ A, Gi, mq_inv, mq_mz]
  refine sum_congr rfl fun b _ => ?_
  have e : ∀ a, (low R M (wd S i b) * r1 T.v T'.π * up R' N' (wu S i a)) *ᵥ x =
      T'.obs x a • T.f (wd S i b) := fun a => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, r1_apply, mulVec_smul]; rfl
  simp only [sum_mulVec, smul_mulVec, e, smul_smul, ← sum_smul]
  rfl

/-- Two coordinates of the canonical minor with empty words coincide. -/
theorem Top.wd_eq (T : Top R M (om S i)) {a b : Fin (sz S i)} (ha : wd S i a = [])
    (hb : wd S i b = []) : a = b := by
  by_contra hne
  exact T.good.1 (det_zero_of_column_eq hne fun l => by
    change shap _ _ _ (wd S i a) = shap _ _ _ (wd S i b); rw [ha, hb])

end Tr

/-! ### The top coordinates -/

namespace Vld
variable {S : RSys} {D : ℕ} {h : S.r + S.m = D} (hv : Vld h)

/-- The top coordinate of the `i`-th block. -/
def tp' (i : Fin S.r) : Fin (nn S) := bix (sz S) ⟨i, tp S i (hv.top i).choose.pos⟩

theorem wd_tp (i : Fin S.r) : wd S i (tp S i (hv.top i).choose.pos) = [] := tp_spec S _ (hv.top i)

theorem bk_tp (i : Fin S.r) : bk S (hv.tp' i) = i := bk_bix S _ _

theorem wt_tp (i : Fin S.r) : wt S (hv.tp' i) = Pi.single i 1 := by rw [tp', wt_bix, bw, hv.wd_tp]; rfl

end Vld


/-- The representation of `P`, bundled. -/
abbrev lr {X : Cv.Dat} {F : Type} [Field F] (P : Cv.Rep X F) : LRep P.c X.n := ⟨P.τ, P.hom⟩

section Wt
variable {S : RSys} {D : ℕ} {h : S.r + S.m = D} {F : Type} [Field F] [CharZero F]
  {P : Cv.Rep (dat S h) F}

theorem gμ_fw (l : Fin S.m) : fw S (S.A l) ⬝ᵥ gμ S.C = gst S.C * hgt S l :=
  (Cv.fw_dot S _ _).trans (Cv.dg_lift S _ l)

theorem gμ_le (a : Fin (nn S)) : wt S a ⬝ᵥ gμ S.C ≤ ht S (bk S a) := by
  rw [wt, bk, bw, wwt_gμ, ht]
  have : 0 ≤ gst S.C * ((wd S ((bix (sz S)).symm a).1 ((bix (sz S)).symm a).2).length : ℤ) :=
    mul_nonneg (gst_pos S).le (by positivity)
  omega

theorem gμ_pos {l : Fin S.m} (hl : 0 < hgt S l) : 0 < fw S (S.A l) ⬝ᵥ gμ S.C := by
  rw [gμ_fw]; exact mul_pos (gst_pos S) hl

theorem diag_single {n : ℕ} (d : Fin n → F) (a : Fin n) :
    diagonal d *ᵥ Pi.single a 1 = d a • Pi.single a 1 := by
  rw [diagonal_mulVec_single, mul_one]; ext b; by_cases e : b = a <;> simp [e]

theorem τ_hS (j : Fin S.r) : P.τ (hS P.R j) = diagonal fun a => (wt S a j : F) := P.diag j

/-- A coordinate functional kills eigenvectors of another degree. -/
theorem coord_zero {μ : Fin S.r → ℤ} {z : ℤ} {x : Vec (nn S) F} {a : Fin (nn S)}
    (hx : (lr P).τ (hμ P.R μ) *ᵥ x = (z : F) • x) (hz : wt S a ⬝ᵥ μ ≠ z) : x a = 0 := by
  have := congrFun hx a
  rw [hμ_eq] at this
  change (P.τ (P.H μ) *ᵥ x) a = _ at this
  rw [P.τ_H, Cv.dgZ, mulVec_diagonal] at this
  by_contra h0
  exact hz (Int.cast_injective (α := F) (mul_right_cancel₀ h0 this))

/-- The highest weight module on the `a`-th coordinate. -/
def topAt (hs : Sgn S) {lam : Fin S.r → ℤ} (a : Fin (nn S)) (hw : wt S a = lam)
    (hk : ∀ j, P.τ (eS P.R j) *ᵥ Pi.single a 1 = 0) : Top P.R (lr P) lam where
  hc := P.hc
  hs := hs
  v := Pi.single a 1
  hv := ⟨fun e => by simpa using congrFun e a, fun j => by
    change P.τ (hS P.R j) *ᵥ _ = _; rw [τ_hS, diag_single, hw], hk⟩
  π := LinearMap.proj a
  π_v := by simp
  π_low j w := by
    have hv : IsTop P.R (lr P) lam (Pi.single a 1) := ⟨fun e => by simpa using congrFun e a,
      fun j => by change P.τ (hS P.R j) *ᵥ _ = _; rw [τ_hS, diag_single, hw], hk⟩
    refine coord_zero (hv.g_low (j :: w)) ?_
    have : 0 < gst S.C * ((j :: w).length : ℤ) := mul_pos (gst_pos S) (by simp)
    rw [hw]; linarith

namespace IsM
variable (hP : IsM P) (hv : Vld h)
include hP

theorem bd' (x : Vec D F) : P.τ x ∈ bd S F := by rw [hP]; exact tm_bd h x

theorem alg_le : (lr P).alg ≤ bd S F := Algebra.adjoin_le (by rintro _ ⟨x, rfl⟩; exact hP.bd' x)

theorem no_up {l : Fin S.m} (hl : 0 < hgt S l) (i : Fin S.r) (a : Fin (nn S)) :
    P.τ (P.R.e l) a (hv.tp' i) = 0 := by
  by_contra h0
  have h1 := congrArg (· ⬝ᵥ gμ S.C) (P.shift h0)
  have h2 : bk S a = i := by by_contra e; exact h0 (hP.bd' _ _ _ (by rwa [hv.bk_tp]))
  have h3 := gμ_le a
  have h4 := gμ_pos hl
  simp only [add_dotProduct, hv.wt_tp] at h1
  rw [h2, ht] at h3
  change _ = om S i ⬝ᵥ _ + _ at h1
  omega

theorem no_dn {l : Fin S.m} (hl : 0 < hgt S (S.neg l)) (i : Fin S.r) (a : Fin (nn S)) :
    P.τ (P.R.e l) (hv.tp' i) a = 0 := by
  by_contra h0
  have h1 := congrArg (· ⬝ᵥ gμ S.C) (P.shift h0)
  have h2 : bk S a = i := by by_contra e; exact h0 (hP.bd' _ _ _ (by rw [hv.bk_tp]; exact Ne.symm e))
  have h3 := gμ_le a
  have h4 := gμ_pos hl
  rw [S.A_neg, Cv.fw_neg, neg_dotProduct] at h4
  simp only [add_dotProduct, hv.wt_tp] at h1
  rw [h2, ht] at h3
  change om S i ⬝ᵥ _ = _ at h1
  omega

theorem up_zero {l : Fin S.m} (hl : 0 < hgt S l) (i : Fin S.r) :
    P.τ (P.R.e l) *ᵥ Pi.single (hv.tp' i) 1 = 0 := funext fun a => by
  rw [mulVec_single_one]; exact hP.no_up hv hl i a

/-- The highest weight module of the `i`-th block. -/
def T (i : Fin S.r) : Top P.R (lr P) (om S i) :=
  topAt hv.hs (hv.tp' i) (hv.wt_tp i) fun j => hP.up_zero hv (by simp) i

include hv in
theorem fund : Shared.Tr.Fund P := fun j =>
  ⟨_, (hP.T hv j).hv.ne, (hP.T hv j).hv.wt, (hP.T hv j).hv.kill⟩

theorem below {a : Fin (nn S)} (ha : a ≠ hv.tp' (bk S a)) :
    ∃ c : Fin S.r → ℤ, (∀ j, 0 ≤ c j) ∧ c ≠ 0 ∧ wt S a = wt S (hv.tp' (bk S a)) - fw S c := by
  obtain ⟨⟨i, a⟩, rfl⟩ := (bix (sz S)).surjective a
  rw [bk_bix] at ha ⊢
  rw [wt_bix, hv.wt_tp]
  exact wt_below S fun e => ha (by rw [Vld.tp', (hP.T hv i).wd_eq e (hv.wd_tp i)])

theorem cyc_eq (i : Fin S.r) : cyc P.R (lr P) (hP.T hv i).v = sp i := by
  refine Submodule.eq_of_le_of_finrank_le (cyc_le fun w => bd_sp (hP.alg_le (low_mem_alg w)) ?_)
    ((finrank_sp i).trans_eq (hP.T hv i).rk_eq)
  have := single_sp (F := F) (hv.tp' i); rwa [hv.bk_tp] at this

theorem r1_eq (i : Fin S.r) : r1 (hP.T hv i).v (hP.T hv i).π = Matrix.single (hv.tp' i) (hv.tp' i) 1 :=
  r1_single _ _

end IsM
end Wt

/-! ### Generation -/

/-- Canonical coordinates read off a coordinate functional depend only on its block. -/
theorem crd_congr {S : RSys} {D : ℕ} {F : Type} [Field F] [CharZero F] {c : Bracket D F}
    {R : RFr S c} {M : LRep c (nn S)} {i : Fin S.r} (T : Top R M (om S i)) {a : Fin (nn S)}
    (ha : T.π = LinearMap.proj a) (hu : ∀ u, up R M u ∈ bd S F) {x y : Vec (nn S) F}
    (h : ∀ b, bk S b = bk S a → x b = y b) : T.crd x = T.crd y := by
  have : T.obs x = T.obs y := funext fun l => by
    change T.π (up R M _ *ᵥ x) = T.π (up R M _ *ᵥ y)
    rw [ha]
    change ∑ b, up R M (wu S i l) a b * x b = ∑ b, up R M (wu S i l) a b * y b
    refine sum_congr rfl fun b _ => ?_
    by_cases e : bk S b = bk S a
    · rw [h b e]
    · rw [hu _ a b (Ne.symm e), zero_mul, zero_mul]
  rw [Top.crd, LinearMap.comp_apply, LinearMap.comp_apply, this]

/-- The indicator matrix of a set of coordinates. -/
def ind' {n : ℕ} (F : Type) [Field F] (p : Fin n → Prop) : Mat n F :=
  open Classical in diagonal fun a => if p a then 1 else 0

section Ind
variable {n : ℕ} {F : Type} [Field F] {p q : Fin n → Prop}
set_option linter.style.openClassical false
open Classical

theorem ind_congr (h : ∀ a, p a ↔ q a) : ind' F p = ind' F q := by
  simp only [ind', h]

theorem ind_mul : ind' F p * ind' F q = ind' F fun a => p a ∧ q a := by
  rw [ind', ind', ind', diagonal_mul_diagonal]; congr 1; ext a
  by_cases h1 : p a <;> by_cases h2 : q a <;> simp [h1, h2]

theorem ind_single (a : Fin n) : ind' F (· = a) = Matrix.single a a 1 := by
  ext b c; by_cases h : b = c
  · subst h; by_cases h' : a = b
    · subst h'; simp [ind']
    · simp [ind', h', Ne.symm h']
  · rw [ind', diagonal_apply_ne _ h, single_apply_of_ne]; rintro ⟨rfl, rfl⟩; exact h rfl

theorem ind_mem (B : Subalgebra F (Mat n F)) {d : Fin n → F} (hd : diagonal d ∈ B)
    (h : ∀ a b, d a = d b → (p a ↔ p b)) : ind' F p ∈ B := by
  have := Submodule.mem_map_of_mem (f := diagonalLinearMap (Fin n) F F)
    (Shared.Tor.mem_span_pow d (fun a => if p a then 1 else 0) fun a b e => by simp [h a b e])
  rw [Submodule.map_span] at this
  refine (Submodule.span_le (p := B.toSubmodule)).2 ?_ this
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  change diagonal (d ^ (j : ℕ)) ∈ B
  rw [← diagonal_pow]; exact pow_mem hd _

theorem ind_all_mem {κ : Type} (B : Subalgebra F (Mat n F)) (P : κ → Fin n → Prop)
    (h : ∀ k, ind' F (P k) ∈ B) (s : Finset κ) :
    ind' F (fun a => ∀ k ∈ s, P k a) ∈ B := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [ind_congr (q := fun _ => True) (by simp)]; simpa [ind'] using one_mem B
  | insert k s _ ih =>
    rw [ind_congr (q := fun a => P k a ∧ ∀ k ∈ s, P k a) (by simp), ← ind_mul]
    exact mul_mem (h k) ih

end Ind

/-- Induction from the highest fundamental weights down. -/
theorem ind_ht {S : RSys} {p : Fin S.r → Prop}
    (h : ∀ i, (∀ l, ht S i < ht S l → p l) → p i) (i : Fin S.r) : p i := by
  refine (InvImage.wf (fun i => (univ.filter fun l => ht S i < ht S l).card)
    wellFounded_lt).induction (C := p) i fun i ih => h i fun l hl => ih l ?_
  refine card_lt_card ((ssubset_iff_of_subset fun k hk => ?_).2 ⟨l, by simp [hl], by simp⟩)
  simp only [mem_filter, mem_univ, true_and] at hk ⊢; exact hl.trans hk

section Gen
variable {S : RSys} {D : ℕ} {h : S.r + S.m = D} {F : Type} [Field F] [CharZero F]
  {P : Cv.Rep (dat S h) F}

namespace IsM
variable (hP : IsM P) (hv : Vld h)
include hP

theorem trf_mem (i : Fin S.r) (hU : Matrix.single (hv.tp' i) (hv.tp' i) (1 : F) ∈ (lr P).alg)
    (A : Mat (sz S i) F) : trf (hP.T hv i) (hP.T hv i) A ∈ (lr P).alg :=
  sum_mem fun b _ => sum_mem fun a _ => Subalgebra.smul_mem _ (mul_mem (mul_mem (low_mem_alg _)
    (by rwa [r1_eq])) (up_mem_alg _)) _

theorem trf_one (i : Fin S.r) :
    trf (hP.T hv i) (hP.T hv i) 1 = ind' F fun a => bk S a = i := Cv.mat_ext' fun x => by
  set T := hP.T hv i
  have h2 : T.crd (ind' F (fun a => bk S a = i) *ᵥ x) = T.crd x :=
    crd_congr T (a := hv.tp' i) rfl (fun u => hP.alg_le (up_mem_alg u)) fun b e => by
      rw [hv.bk_tp] at e; simp [ind', mulVec_diagonal, e]
  have h3 : ind' F (fun a => bk S a = i) *ᵥ x ∈ cyc P.R (lr P) T.v := by
    rw [hP.cyc_eq hv]; intro a e; simp [ind', mulVec_diagonal, e]
  rw [trf_apply, one_mulVec, ← h2, T.emb_crd h3]

theorem trf_gen (i : Fin S.r) (hU : Matrix.single (hv.tp' i) (hv.tp' i) (1 : F) ∈ (lr P).alg)
    {Z : Mat (nn S) F} (hZ : ∀ x, Z *ᵥ x ∈ sp i) (hZ' : Z * (ind' F fun a => bk S a = i) = Z) :
    Z ∈ (lr P).alg := by
  set T := hP.T hv i
  have : trf T T (cmpL T.emb T.crd Z) = Z := Cv.mat_ext' fun x => by
    rw [trf_apply, cmpL_apply, T.emb_crd (by rw [hP.cyc_eq hv]; exact hZ _), ← one_mulVec (T.crd x),
      ← trf_apply T T, trf_one, mulVec_mulVec, hZ']
  exact this ▸ hP.trf_mem hv i hU _

theorem top_mem (i : Fin S.r) : Matrix.single (hv.tp' i) (hv.tp' i) (1 : F) ∈ (lr P).alg := by
  refine ind_ht (p := fun i => Matrix.single (hv.tp' i) (hv.tp' i) (1 : F) ∈ (lr P).alg)
    (fun i ih => ?_) i
  have h1 := ind_all_mem (lr P).alg (fun j a => wt S a j = om S i j) (fun j =>
    ind_mem _ (τ_hS (P := P) j ▸ (lr P).mem_alg (hS P.R j)) fun a b e => by
      rw [Int.cast_injective (α := F) e]) univ
  have h2 := ind_all_mem (lr P).alg (fun l a => ht S i < ht S l → bk S a ≠ l) (fun l => by
    by_cases hl : ht S i < ht S l
    · have := hP.trf_mem hv l (ih l hl) 1
      rw [trf_one] at this
      convert sub_mem (one_mem _) this using 1
      rw [ind', ind', ← diagonal_one, diagonal_sub]; congr 1; ext a
      by_cases e : bk S a = l <;> simp [e, hl]
    · rw [ind_congr (q := fun _ => True) (by simp [hl])]; simpa [ind'] using one_mem _) univ
  rw [← ind_single, ← ind_congr (p := fun a => (∀ j ∈ univ, wt S a j = om S i j) ∧
    ∀ l ∈ univ, ht S i < ht S l → bk S a ≠ l), ← ind_mul]
  · exact mul_mem h1 h2
  intro a
  simp only [mem_univ, true_implies]
  refine ⟨fun ⟨e1, e2⟩ => ?_, ?_⟩
  · have e : wt S a = om S i := funext e1
    obtain ⟨⟨l, a⟩, rfl⟩ := (bix (sz S)).surjective a
    rw [wt_bix] at e; rw [bk_bix] at e2
    by_cases hl : l = i
    · subst hl
      rw [Vld.tp', (hP.T hv l).wd_eq (a := a) ?_ (hv.wd_tp l)]
      by_contra h0
      have := congrArg (· ⬝ᵥ gμ S.C) e
      simp only [bw, wwt_gμ] at this
      have : 0 < gst S.C * ((wd S l a).length : ℤ) :=
        mul_pos (gst_pos S) (by exact_mod_cast List.length_pos_iff.2 h0)
      linarith
    · exact absurd rfl (e2 l (ht_lt S e hl))
  · rintro rfl
    exact ⟨congrFun (hv.wt_tp i), fun l hl e => hl.ne (by rw [hv.bk_tp] at e; rw [e])⟩

include hv in
/-- **Generation.** The model generates all block diagonal matrices. -/
theorem alg_eq : (lr P).alg = bd S F := by
  refine le_antisymm hP.alg_le fun Z hZ => ?_
  have e : Z = ∑ i, Z * ind' F fun a => bk S a = i := by
    rw [← mul_sum]; conv_lhs => rw [← mul_one Z]
    congr 1; ext a b
    simp only [ind', Matrix.sum_apply, diagonal_apply, Matrix.one_apply]
    split_ifs
    · exact (Fintype.sum_eq_single (bk S a) fun i hi => if_neg (Ne.symm hi)).trans (if_pos rfl) |>.symm
    · simp
  rw [e]
  refine sum_mem fun i _ => hP.trf_gen hv i (hP.top_mem hv i) (fun x => ?_)
    (by rw [mul_assoc, ind_mul, ind_congr (q := fun a => bk S a = i) (fun _ => and_self_iff)])
  rw [← mulVec_mulVec]
  exact bd_sp hZ fun a e => by simp [ind', mulVec_diagonal, e]

include hv in
theorem comm {Z : Mat (nn S) F} (hZ : ∀ x, Z * P.τ x = P.τ x * Z) {W : Mat (nn S) F}
    (hW : W ∈ bd S F) : Z * W = W * Z := by
  rw [← hP.alg_eq hv] at hW
  exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hW
    (by rintro _ ⟨x, rfl⟩; exact hZ x)).eq

end IsM
end Gen

end

end WeightModel.HW
