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

public import ThinPart.WeightModel.Comb

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace WeightModel.HW

open Module Finset Matrix ThinPart LieArith
open Shared.Tor (cst ev_cst pr)
open LieArith.Cv (fw ac hgt hgt_eq hgt_s hgt_neg)

noncomputable section

/-! # The fixed rational model of the sum of fundamental modules -/

/-- The commutator. -/
def cm {n : ℕ} {F : Type} [Field F] (A B : Mat n F) : Mat n F := A * B - B * A

/-- A rational matrix over a field. -/
abbrev mq {n : ℕ} (F : Type) [Field F] (A : Mat n ℚ) : Mat n F := A.map (Rat.cast : ℚ → F)

section Map
variable {n : ℕ} (F : Type) [Field F] [CharZero F]

theorem mq_eq (A : Mat n ℚ) : mq F A = (Rat.castHom F).mapMatrix A := rfl
theorem mq_mul (A B : Mat n ℚ) : mq F (A * B) = mq F A * mq F B := map_mul (Rat.castHom F).mapMatrix A B
theorem mq_sub (A B : Mat n ℚ) : mq F (A - B) = mq F A - mq F B := map_sub (Rat.castHom F).mapMatrix A B
theorem mq_add (A B : Mat n ℚ) : mq F (A + B) = mq F A + mq F B := map_add (Rat.castHom F).mapMatrix A B
theorem mq_cm (A B : Mat n ℚ) : mq F (cm A B) = cm (mq F A) (mq F B) := by
  rw [cm, cm, mq_sub, mq_mul, mq_mul]
theorem mq_smul (t : ℚ) (A : Mat n ℚ) : mq F (t • A) = (t : F) • mq F A := by ext; simp
theorem mq_mz (A : Matrix (Fin n) (Fin n) ℤ) : mq F (mz ℚ A) = mz F A := by ext; simp
theorem mq_tr (A : Mat n ℚ) : (mq F A).trace = A.trace :=
  (AddMonoidHom.map_trace (Rat.castHom F) A).symm
theorem mq_inj : Function.Injective (mq (n := n) F) := map_mat_inj (Rat.castHom F)
theorem mq_diag (d : Fin n → ℤ) : mq F (diagonal fun a => (d a : ℚ)) = diagonal fun a => (d a : F) := by
  ext a b; by_cases h : a = b <;> simp [diagonal_apply, h]
theorem mq_inv (A : Mat n ℚ) : mq F A⁻¹ = (mq F A)⁻¹ := by
  by_cases h : IsUnit A.det
  · refine (inv_eq_left_inv ?_).symm
    rw [← mq_mul, nonsing_inv_mul _ h, mq_eq, map_one]
  · have h' : ¬IsUnit (mq F A).det := by
      rw [mq_eq, ← RingHom.map_det]; simpa using h
    rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h', mq_eq, map_zero]
end Map

section Model
variable (S : RSys)

/-- The inverse Gram matrix of a block. -/
def Gi (i : Fin S.r) : Mat (sz S i) ℚ := (mz ℚ (G0 S.C (om S i)))⁻¹

/-- The raising word of a coordinate. -/
abbrev wu (i : Fin S.r) (a : Fin (sz S i)) : Wd S.r := (sel S.C (om S i)).1 a

/-- The lowering generator in a block. -/
def fm (i j : Fin S.r) : Mat (sz S i) ℚ :=
  Gi S i * mz ℚ (grm S.C (om S i) (wu S i) fun b => j :: wd S i b)

/-- The raising generator in a block. -/
def em (i j : Fin S.r) : Mat (sz S i) ℚ :=
  Gi S i * mz ℚ (grm S.C (om S i) (fun a => j :: wu S i a) (wd S i))

/-- The generators of the model. -/
def gm0 (g : Gn S.r) : Mat (nn S) ℚ := asm (sz S) fun i => if g.2 then em S i g.1 else fm S i g.1

/-- The Cartan point `μ` in the model. -/
def hm (μ : Fin S.r → ℤ) : Mat (nn S) ℚ := diagonal fun a => ((wt S a ⬝ᵥ μ : ℤ) : ℚ)

/-- The raw value of a chain. -/
def raw (i : Fin S.m) : Mat (nn S) ℚ := chv (gm0 S) cm (ch S i).1 (ch S i).2

/-- The normalization factor of a positive root. -/
def qf (i : Fin S.m) : ℚ :=
  2 * (raw S i * raw S (S.neg i)).trace / (hm S (S.co i) * hm S (S.co i)).trace

/-- The scaling of a root. -/
def sc (i : Fin S.m) : ℚ := if 0 < hgt S i then 1 else (qf S (S.neg i))⁻¹

/-- The coweight `det • h_j` in coroot coordinates. -/
def aj (j : Fin S.r) : Fin S.r → ℤ := S.C.adjugate *ᵥ Pi.single j 1

/-- The model. -/
def mdl : S.Ix → Mat (nn S) ℚ
  | .inl j => (S.C.det : ℚ)⁻¹ • hm S (aj S j)
  | .inr i => sc S i • raw S i

end Model

/-! ### Canonical blocks -/

section Can
variable {S : RSys} {D : ℕ} {F : Type} [Field F] [CharZero F] {c : Bracket D F} (R : RFr S c)

/-- Canonical coordinates on highest weight modules of all fundamental weights. -/
structure Can where
  hc : IsSemisimple c
  hs : Sgn S
  n : Fin S.r → ℕ
  M : ∀ i, LRep c (n i)
  T : ∀ i, Top R (M i) (om S i)

namespace Can
variable {R} (X : Can R)

/-- The representation of a block. -/
abbrev b (i : Fin S.r) : LRep c (sz S i) := (X.T i).rep

/-- The assembled representation. -/
def τ : Vec D F →ₗ[F] Mat (nn S) F :=
  (asm (sz S)).toLinearMap ∘ₗ LinearMap.pi fun i => (X.b i).τ

theorem τ_apply (x : Vec D F) : X.τ x = asm (sz S) fun i => (X.b i).τ x := rfl

theorem hom (x y : Vec D F) : X.τ (br c x y) = X.τ x * X.τ y - X.τ y * X.τ x := by
  rw [τ_apply, τ_apply, τ_apply, ← map_mul, ← map_mul, ← map_sub]
  congr 1; ext1 i; exact (X.b i).hom x y

theorem diag (j : Fin S.r) : X.τ (hS R j) = diagonal fun a => (wt S a j : F) := by
  rw [τ_apply]; simp only [Top.diag_rep]; exact asm_diag _

theorem τ_hμ (μ : Fin S.r → ℤ) : X.τ (hμ R μ) = diagonal fun a => ((wt S a ⬝ᵥ μ : ℤ) : F) := by
  simp only [hμ, map_sum, map_smul, X.diag]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  split_ifs
  · simp [dotProduct, mul_comm]
  · simp

theorem τ_hm (μ : Fin S.r → ℤ) : X.τ (hμ R μ) = mq F (hm S μ) := by rw [τ_hμ, hm, mq_diag]

theorem mat_eq {i : Fin S.r} {x : Vec D F} {u w : Fin (sz S i) → Wd S.r}
    (h : ∀ a b, (X.T i).g (wu S i a) ((X.M i).τ x *ᵥ (X.T i).f (wd S i b)) =
      (X.T i).g (u a) ((X.T i).f (w b))) :
    (X.b i).τ x = mq F (Gi S i * mz ℚ (grm S.C (om S i) u w)) := by
  rw [mq_mul, Gi, mq_inv, mq_mz, mq_mz, ← (X.T i).grm_eq]
  refine toLin'.injective <| (Pi.basisFun F _).ext fun b => ?_
  simp only [Pi.basisFun_apply, toLin'_apply]
  rw [Top.rep_apply, Top.emb_single, Top.crd, LinearMap.comp_apply, toLin'_apply,
    ← mulVec_mulVec]
  refine congrArg _ (funext fun a => ?_)
  rw [mulVec_single_one]; exact h a b

theorem b_f (i j : Fin S.r) : (X.b i).τ (fS R j) = mq F (fm S i j) :=
  X.mat_eq fun a b => by rw [← low_cons_apply]

theorem b_e (i j : Fin S.r) : (X.b i).τ (eS R j) = mq F (em S i j) :=
  X.mat_eq fun a b => (Top.g_cons _ _ _ _).symm

theorem τ_gm0 (g : Gn S.r) : X.τ (R.e (gr S g)) = mq F (gm0 S g) := by
  rw [gm0, show ∀ A, mq F A = A.map (Rat.castHom F) from fun _ => rfl, asm_map, τ_apply]
  congr 1; ext1 i
  obtain ⟨j, _ | _⟩ := g
  · exact X.b_f i j
  · exact X.b_e i j

include X in
theorem exists_rch_eq {g : Gn S.r} {l : List (Gn S.r)} {i : Fin S.m} (h : Rch S g l i) :
    ∃ t : F, t ≠ 0 ∧ chv (fun g => R.e (gr S g)) (br c) g l = t • R.e i := by
  induction l generalizing i with
  | nil => exact ⟨1, one_ne_zero, by rw [one_smul, show i = gr S g from h]; rfl⟩
  | cons g' l ih =>
    obtain ⟨i', h1, h2⟩ := h
    obtain ⟨t, ht, e⟩ := ih h1
    obtain ⟨u, hu, e'⟩ := R.br_e_e X.hc h2
    exact ⟨t * u, mul_ne_zero ht hu, by rw [chv, e, br_smul_right, e', smul_smul]⟩

/-- The raw root vector. -/
def rv (R : RFr S c) (i : Fin S.m) : Vec D F := chv (fun g => R.e (gr S g)) (br c) (ch S i).1 (ch S i).2

include X in
theorem exists_rv (i : Fin S.m) : ∃ t : F, t ≠ 0 ∧ rv R i = t • R.e i := X.exists_rch_eq (rch_ch S i)

theorem τ_rv (i : Fin S.m) : X.τ (rv R i) = mq F (raw S i) :=
  (chv_map X.τ (b' := cm) X.τ_gm0 X.hom _ _).trans
    (chv_map (mq F) (fun _ => rfl) (mq_cm F) _ _).symm

include X in
theorem exists_tp (i : Fin S.r) : ∃ a, wd S i a = [] := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 (X.T i).isTop_rep.ne
  refine ⟨a, ?_⟩
  have := (X.T i).blk'.wt_top ha
  by_contra h
  have h1 := congrArg (· ⬝ᵥ gμ S.C) this
  simp only [Top.blk', wwt_gμ] at h1
  have : 0 < gst S.C * ((wd S i a).length : ℤ) :=
    mul_pos (gst_pos S) (by exact_mod_cast List.length_pos_iff.2 h)
  change _ - _ = _ at h1
  linarith

include X in
theorem tr_pos (i : Fin S.m) : 0 < ∑ a, (wt S a ⬝ᵥ S.co i) * (wt S a ⬝ᵥ S.co i) := by
  obtain ⟨j, hj⟩ : ∃ j, S.co i j ≠ 0 := by
    by_contra! h
    have := S.two i; rw [show S.co i = 0 from funext h] at this; simp at this
  obtain ⟨a, ha⟩ := X.exists_tp j
  refine (mul_self_pos.2 ?_).trans_le (single_le_sum
    (f := fun a => (wt S a ⬝ᵥ S.co i) * (wt S a ⬝ᵥ S.co i)) (fun _ _ => mul_self_nonneg _)
    (mem_univ (bix (sz S) ⟨j, a⟩)))
  simp only [wt_bix, bw, ha, wwt, om, single_dotProduct, one_mul]; exact hj

theorem tr_hm (μ : Fin S.r → ℤ) :
    (hm S μ * hm S μ).trace = ((∑ a, (wt S a ⬝ᵥ μ) * (wt S a ⬝ᵥ μ) : ℤ) : ℚ) := by
  simp [hm, diagonal_mul_diagonal]

/-- The trace pairing of opposite root vectors. -/
theorem tr_opp (i : Fin S.m) :
    2 * (X.τ (R.e i) * X.τ (R.e (S.neg i))).trace = (X.τ (hμ R (S.co i)) * X.τ (hμ R (S.co i))).trace := by
  have h1 := X.hom (R.e i) (R.e (S.neg i))
  have h2 := X.hom (hμ R (S.co i)) (R.e i)
  rw [R.br_opp, show (R.cart fun j => (S.cor i j : F)) = hμ R (S.co i) from (hμ_co R i).symm] at h1
  rw [hμ_co, R.br_cart_e, ev_cst, S.ev_cor, ← hμ_co, map_smul] at h2
  set E := X.τ (R.e i); set Fm := X.τ (R.e (S.neg i)); set H := X.τ (hμ R (S.co i))
  have h3 : (H * H).trace = ((H * E - E * H) * Fm).trace := by
    conv_lhs => rw [show H * H = H * (E * Fm - Fm * E) by rw [← h1]]
    rw [mul_sub, trace_sub, sub_mul, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle H Fm E]
  rw [h3, ← h2, smul_mul_assoc, trace_smul]; simp

include X in
theorem qf_eq {i : Fin S.m} {t t' : F} (e : rv R i = t • R.e i) (e' : rv R (S.neg i) = t' • R.e (S.neg i)) :
    (qf S i : F) = t * t' := by
  have h0 : (hm S (S.co i) * hm S (S.co i)).trace ≠ 0 := by
    rw [tr_hm]; exact_mod_cast (X.tr_pos i).ne'
  rw [qf, Rat.cast_div, Rat.cast_mul, ← mq_tr F, ← mq_tr F, mq_mul, mq_mul, ← X.τ_rv, ← X.τ_rv,
    ← X.τ_hm, e, e', map_smul, map_smul, smul_mul_smul_comm, trace_smul, smul_eq_mul,
    div_eq_iff (by rw [X.τ_hm, ← mq_mul, mq_tr]; exact_mod_cast h0), ← X.tr_opp]
  push_cast; ring

/-- The normalized root vector. -/
def nv (R : RFr S c) (i : Fin S.m) : Vec D F := (sc S i : F) • rv R i

/-- The scaling of a root vector. -/
def lm (R : RFr S c) (i : Fin S.m) : F := R.co (.inr i) (nv R i)

include X in
theorem nv_eq (i : Fin S.m) : nv R i = lm R i • R.e i := by
  obtain ⟨t, -, e⟩ := X.exists_rv i
  rw [lm, nv, e, smul_smul]; simp

include X in
theorem lm_pair {i : Fin S.m} (hi : 0 < hgt S i) : lm R i ≠ 0 ∧ lm R i * lm R (S.neg i) = 1 := by
  obtain ⟨t, ht, e⟩ := X.exists_rv i
  obtain ⟨t', ht', e'⟩ := X.exists_rv (S.neg i)
  have h1 : lm R i = t := by simp [lm, nv, sc, hi, e]
  have h2 : lm R (S.neg i) = (t * t')⁻¹ * t' := by
    rw [lm, nv, sc, if_neg (by rw [hgt_neg]; omega), S.neg_neg, Rat.cast_inv, X.qf_eq e e', e',
      smul_smul]; simp
  rw [h1, h2]; exact ⟨ht, by field_simp⟩

include X in
theorem lm_mul (i : Fin S.m) : lm R i ≠ 0 ∧ lm R i * lm R (S.neg i) = 1 := by
  rcases lt_or_gt_of_ne (Cv.Sgn.ne X.hs i) with h | h
  · have := (X.lm_pair (i := S.neg i) (by rw [hgt_neg]; omega)).2
    rw [S.neg_neg, mul_comm] at this
    exact ⟨left_ne_zero_of_mul_eq_one this, this⟩
  · exact X.lm_pair h

include X in
theorem lm_gr (g : Gn S.r) : lm R (gr S g) = 1 := by
  have e : rv R (gr S g) = R.e (gr S g) := by rw [rv, ch_gr]; rfl
  obtain ⟨j, _ | _⟩ := g
  · have h1 : lm R (gr S (j, true)) = 1 := by
      have e1 : rv R (gr S (j, true)) = R.e (gr S (j, true)) := by rw [rv, ch_gr]; rfl
      simp [lm, nv, sc, gr] at e1 ⊢; simp [e1]
    have := (X.lm_mul (gr S (j, true))).2
    rw [h1, one_mul] at this; exact this
  · simp [lm, nv, sc, gr] at e ⊢; simp [e]

theorem τ_nv (i : Fin S.m) : X.τ (nv R i) = mq F (mdl S (.inr i)) := by
  rw [nv, map_smul, τ_rv, mdl, mq_smul]

theorem τ_h (j : Fin S.r) : X.τ (R.h j) = mq F (mdl S (.inl j)) := by
  have hd : (S.C.det : F) ≠ 0 := Int.cast_ne_zero.2 S.det
  rw [mdl, mq_smul, ← X.τ_hm, aj, hμ_adj, map_smul, smul_smul]; simp [hd]

end Can
end Can

/-- The canonical representation of a split Cartan subalgebra. -/
def can {D : ℕ} {F : Type} [Field F] [CharZero F] {B : SBr D F} (C : SplitC B) : Can C.R where
  hc := B.hc
  hs := sgn_rsysOf C.b
  n i := ((brep C).B i).n
  M i := ((brep C).B i).rep
  T i := (((brep C).B i).isTop.exists_top B.hc (sgn_rsysOf C.b)).choose

end

end WeightModel.HW
