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

public import ThinPart.WeightModel.Std
public import ThinPart.LieArith.CvGal

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace WeightModel.HW

open Module Finset Matrix ThinPart LieArith
open Shared.Tor (cst ev_cst pr)
open LieArith.Cv (fw ac hgt hgt_eq hgt_s hgt_neg)

noncomputable section

/-! # The fixed rational model as a graded representation over every field -/

section Down
variable {n : ℕ} {F : Type} [Field F] [CharZero F]

theorem mq_mq {F' : Type} [Field F'] [CharZero F'] (f : F →+* F') (A : Mat n ℚ) :
    (mq F A).map f = mq F' A := by ext; simp

theorem mq_one : mq F (1 : Mat n ℚ) = 1 := map_one (Rat.castHom F).mapMatrix
theorem mq_zero : mq F (0 : Mat n ℚ) = 0 := map_zero (Rat.castHom F).mapMatrix
theorem mq_neg (A : Mat n ℚ) : mq F (-A) = -mq F A := map_neg (Rat.castHom F).mapMatrix _
theorem mq_sum {ι : Type} (s : Finset ι) (A : ι → Mat n ℚ) :
    mq F (∑ i ∈ s, A i) = ∑ i ∈ s, mq F (A i) := map_sum (Rat.castHom F).mapMatrix A s
theorem mq_self (A : Mat n ℚ) : mq ℚ A = A := by ext; simp

variable (F) in
/-- A rational vector over a field. -/
abbrev vq (x : Vec n ℚ) : Vec n F := Rat.castHom F ∘ x

theorem vq_inj : Function.Injective (vq (n := n) F) := Cv.comp_inj (Rat.castHom F)
theorem vq_single (i : Fin n) : vq F (Pi.single i 1) = Pi.single i 1 := comp_single (Rat.castHom F) i
theorem vq_zero : vq F (0 : Vec n ℚ) = 0 := Cv.comp_zero' (Rat.castHom F)
theorem vq_add (x y : Vec n ℚ) : vq F (x + y) = vq F x + vq F y := Cv.comp_add' (Rat.castHom F) x y
theorem vq_smul (t : ℚ) (x : Vec n ℚ) : vq F (t • x) = (t : F) • vq F x :=
  Cv.comp_smul' (Rat.castHom F) t x
theorem vq_sum {ι : Type} (s : Finset ι) (x : ι → Vec n ℚ) :
    vq F (∑ i ∈ s, x i) = ∑ i ∈ s, vq F (x i) := by ext; simp [Finset.sum_apply]
theorem vq_br (c : Bracket n ℚ) (x y : Vec n ℚ) :
    vq F (br c x y) = br (c.map (Rat.castHom F)) (vq F x) (vq F y) := (br_map _ _ _).symm

theorem ss_down {c : Bracket n ℚ} (hc : IsSemisimple (c.map (Rat.castHom F))) : IsSemisimple c where
  alt x := vq_inj (F := F) (by rw [vq_br, vq_zero]; exact hc.alt _)
  jacobi x y z := vq_inj (F := F) (by simp only [vq_add, vq_br]; exact hc.jacobi _ _ _)
  nondeg := by
    have := hc.nondeg
    rw [killingMat_map] at this
    change IsUnit (mq F _).det at this
    rw [mq_eq, ← RingHom.map_det] at this
    simpa using this

end Down

section Fix
variable {S : RSys} {D : ℕ} (h : S.r + S.m = D)

/-- The structure constants of the model. -/
def cq : Bracket D ℚ := fun i j l =>
  (du S ((ixOf S h).symm l) * cm (mdl S ((ixOf S h).symm i)) (mdl S ((ixOf S h).symm j))).trace

/-- The standard vector of an index. -/
abbrev sv' (F : Type) [Field F] (a : S.Ix) : Vec D F := Pi.single (ixOf S h a) 1

/-- The frame axioms for the standard basis. -/
structure Fr (F : Type) [Field F] (c : Bracket D F) : Prop where
  comm : ∀ i j, br c (sv' h F (.inl i)) (sv' h F (.inl j)) = 0
  act : ∀ j i, br c (sv' h F (.inl j)) (sv' h F (.inr i)) = (S.A i j : F) • sv' h F (.inr i)
  opp : ∀ i, br c (sv' h F (.inr i)) (sv' h F (.inr (S.neg i))) =
    ∑ j, (S.cor i j : F) • sv' h F (.inl j)
  sum_ne : ∀ i j l, S.A l = S.A i + S.A j → br c (sv' h F (.inr i)) (sv' h F (.inr j)) ≠ 0

/-- The model of `S` is realized. -/
structure Vld : Prop where
  hs : Sgn S
  tg : IsUnit (tg S).det
  top : ∀ i, ∃ a, wd S i a = []
  hc : IsSemisimple (cq h)
  fr : Fr h ℚ (cq h)
  hom : ∀ x y, tm h ℚ (br (cq h) x y) = tm h ℚ x * tm h ℚ y - tm h ℚ y * tm h ℚ x
  diag : ∀ j, tm h ℚ (∑ l, ((S.C *ᵥ Pi.single j 1) l : ℚ) • sv' h ℚ (.inl l)) =
    diagonal fun a => (wt S a j : ℚ)

variable {h}

theorem tm_vq {F : Type} [Field F] [CharZero F] (x : Vec D ℚ) :
    tm h F (vq F x) = mq F (tm h ℚ x) := by
  rw [tm_apply, tm_apply, mq_sum]; simp [mq_smul, mq_self]

theorem tm_single' {F : Type} [Field F] (l : Fin D) :
    tm h F (Pi.single l 1) = mq F (mdl S ((ixOf S h).symm l)) := by simp [tm]

section Fr
variable {F : Type} [Field F] [CharZero F] {c : Bracket D ℚ}

theorem vq_br' (a b : S.Ix) : vq F (br c (sv' h ℚ a) (sv' h ℚ b)) =
    br (c.map (Rat.castHom F)) (sv' h F a) (sv' h F b) := by rw [vq_br, vq_single, vq_single]

theorem vq_cart (t : Fin S.r → ℤ) : vq F (∑ j, (t j : ℚ) • sv' h ℚ (.inl j)) =
    ∑ j, (t j : F) • sv' h F (.inl j) := by simp [vq_sum, vq_smul, vq_single]

theorem Fr.up (hf : Fr h ℚ c) : Fr h F (c.map (Rat.castHom F)) where
  comm i j := by rw [← vq_br', hf.comm, vq_zero]
  act j i := by rw [← vq_br', hf.act, vq_smul, vq_single]; simp
  opp i := by rw [← vq_br', hf.opp, vq_cart]
  sum_ne i j l e h0 := hf.sum_ne i j l e (vq_inj (F := F) (by rw [vq_br', h0, vq_zero]))

theorem Fr.down (hf : Fr h F (c.map (Rat.castHom F))) : Fr h ℚ c where
  comm i j := vq_inj (F := F) (by rw [vq_br', hf.comm, vq_zero])
  act j i := vq_inj (F := F) (by rw [vq_br', hf.act, vq_smul, vq_single]; simp)
  opp i := vq_inj (F := F) (by rw [vq_br', hf.opp, vq_cart])
  sum_ne i j l e h0 := hf.sum_ne i j l e (by rw [← vq_br', h0, vq_zero])

end Fr

/-- The representation `P` is the model. -/
def IsM {F : Type} [Field F] (P : Cv.Rep (dat S h) F) : Prop := P.τ = tm h F

theorem IsM.τ_v {F : Type} [Field F] {P : Cv.Rep (dat S h) F} (hP : IsM P) (a : S.Ix) :
    P.τ (P.R.v a) = mq F (mdl S a) := by rw [P.v_eq, hP]; exact tm_single h a

theorem IsM.τ_e {F : Type} [Field F] {P : Cv.Rep (dat S h) F} (hP : IsM P) (i : Fin S.m) :
    P.τ (P.R.e i) = mq F (mdl S (.inr i)) := hP.τ_v _

theorem IsM.c_eq {F : Type} [Field F] [CharZero F] {P : Cv.Rep (dat S h) F} (hP : IsM P)
    (hd : IsUnit (tg S).det) : P.c = (cq h).map (Rat.castHom F) := by
  funext i j l
  obtain ⟨a, rfl⟩ := (ixOf S h).surjective l
  rw [← br_single (c := P.c), ← tr_du_tm (F := F) h hd (br P.c (Pi.single i 1) (Pi.single j 1)) a, ← hP, P.hom, hP, tm_single', tm_single']
  simp only [Bracket.map, cq, Equiv.symm_apply_apply]
  rw [← mq_mul, ← mq_mul, ← mq_sub, ← mq_mul, mq_tr]; rfl

theorem IsM.vld {F : Type} [Field F] [CharZero F] {P : Cv.Rep (dat S h) F} (hP : IsM P)
    (hs : Sgn S) (hd : IsUnit (tg S).det) (ht : ∀ i, ∃ a, wd S i a = []) : Vld h := by
  have hc := hP.c_eq hd
  refine ⟨hs, hd, ht, ss_down (hc ▸ P.hc), Fr.down (F := F) ?_,
    fun x y => mq_inj F ?_, fun j => mq_inj F ?_⟩
  · rw [← hc]
    have hv : ∀ a, sv' h F a = P.R.v a := fun a => (P.v_eq a).symm
    exact ⟨by simp only [hv]; exact P.R.comm, by simp only [hv]; exact P.R.act,
      by simp only [hv]; exact P.R.opp, by simp only [hv]; exact P.R.sum_ne⟩
  · rw [← tm_vq, vq_br, ← hc, ← hP, P.hom, hP, tm_vq, tm_vq, mq_sub, mq_mul, mq_mul]
  · rw [← tm_vq, ← hP, mq_diag, ← P.diag, vq_cart]
    simp only [RFr.cart, RFr.h, P.v_eq]

namespace Vld
variable (hv : Vld h) (F : Type) [Field F] [CharZero F]

/-- The model over any field of characteristic zero. -/
def RM : Cv.Rep (dat S h) F where
  c := (cq h).map (Rat.castHom F)
  hc := isSemisimple_map _ hv.hc
  R := ⟨Cv.stdB F (ixOf S h), hv.fr.up.comm, hv.fr.up.act, hv.fr.up.opp, hv.fr.up.sum_ne⟩
  std := rfl
  τ := tm h F
  inj := tm_inj h hv.tg
  hom x y := by
    let L := tm h F
    let c := (cq h).map (Rat.castHom F)
    have : (brL c).compr₂ L = ((LinearMap.mul F _).compl₁₂ L L -
        (LinearMap.mul F _).flip.compl₁₂ L L) := bilin_ext fun i j => by
      change tm h F (br c (Pi.single i 1) (Pi.single j 1)) =
        tm h F (Pi.single i 1) * tm h F (Pi.single j 1) - tm h F (Pi.single j 1) * tm h F (Pi.single i 1)
      rw [← vq_single (F := F), ← vq_single (F := F), ← vq_br, tm_vq, tm_vq, tm_vq, hv.hom, mq_sub, mq_mul, mq_mul]
    exact LinearMap.congr_fun₂ this x y
  diag j := by
    change tm h F (∑ l, ((S.C *ᵥ Pi.single j 1) l : F) • sv' h F (.inl l)) = _
    rw [← vq_cart, tm_vq, hv.diag, mq_diag]

theorem isM : IsM (hv.RM F) := rfl

end Vld
end Fix

theorem Can.isM {S : RSys} {D : ℕ} {F : Type} [Field F] [CharZero F] {c : Bracket D F}
    {R : RFr S c} (X : Can R) : IsM X.Q := rfl

theorem Can.vld {S : RSys} {D : ℕ} {F : Type} [Field F] [CharZero F] {c : Bracket D F}
    {R : RFr S c} (X : Can R) : Vld R.card_eq := X.isM.vld X.hs X.tg_unit X.exists_tp

end

end WeightModel.HW
