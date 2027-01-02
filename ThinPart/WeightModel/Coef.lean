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

public import ThinPart.WeightModel.Gen

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace WeightModel.HW

open Module Finset Matrix ThinPart LieArith
open Shared.Tor (cst ev_cst pr)
open LieArith.Cv (fw ac hgt hgt_eq hgt_s hgt_neg)

noncomputable section

/-! # Highest coefficients, the commutant and bounds for the fixed model -/

section Coef
variable {S : RSys} {D : ℕ} {h : S.r + S.m = D}

/-- The highest coefficients of the model: the standard vectors at the top coordinates. -/
def Vld.coef (hv : Vld h) (R : Type) [Zero R] [One R] : Cv.Coef (dat S h) R :=
  ⟨fun i => Pi.single (hv.tp' i) 1, fun i => Pi.single (hv.tp' i) 1⟩

theorem Vld.coef_f (hv : Vld h) {R : Type} [CommRing R] (A : Mat (nn S) R) (i : Fin S.r) :
    (hv.coef R).f A i = A (hv.tp' i) (hv.tp' i) := by
  change (Pi.single (hv.tp' i) 1 : Vec (nn S) R) ⬝ᵥ (A *ᵥ Pi.single (hv.tp' i) 1) = _
  simp

theorem Vld.coef_map (hv : Vld h) {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') :
    (hv.coef R).map φ = hv.coef R' := by
  have : (fun i => φ ∘ (Pi.single (hv.tp' i) 1 : Vec (nn S) R)) = fun i => Pi.single (hv.tp' i) 1 :=
    funext fun i => funext fun a => by by_cases e : a = hv.tp' i <;> simp [e]
  exact congrArg₂ Cv.Coef.mk this this

variable {F : Type} [Field F]

/-- The invertible matrices that are block diagonal with block diagonal inverse. -/
def bdG {X : Cv.Dat} (B : Subalgebra F (Mat X.n F)) : Subgroup (Cv.Pr X F) where
  carrier := {u | (u.1 : Mat X.n F) ∈ B ∧ ((u.1⁻¹ : (Mat X.n F)ˣ) : Mat X.n F) ∈ B}
  one_mem' := ⟨one_mem B, one_mem B⟩
  mul_mem' {u v} hu hv := ⟨mul_mem hu.1 hv.1, by
    rw [Prod.fst_mul, _root_.mul_inv_rev, Units.val_mul]; exact mul_mem hv.2 hu.2⟩
  inv_mem' {u} hu := ⟨hu.2, by rw [Prod.fst_inv, inv_inv]; exact hu.1⟩

theorem nilExp_mem {n : ℕ} {B : Subalgebra F (Mat n F)} {A : Mat n F} (hA : A ∈ B) :
    nilExp A ∈ B := sum_mem fun _ _ => B.smul_mem (pow_mem hA _) _

theorem comm_aux (hv : Vld h) {Z : Mat (nn S) F}
    (hc : ∀ p q, bk S p = bk S q → Z * Matrix.single p q 1 = Matrix.single p q 1 * Z) :
    Z = diagonal fun a => Z (hv.tp' (bk S a)) (hv.tp' (bk S a)) := by
  ext p q
  have h1 := congrFun (congrFun (hc q q rfl) p) q
  rw [mul_single_apply_same, mul_one] at h1
  by_cases e : p = q
  · subst e
    have h3 := congrFun (congrFun (hc p _ (hv.bk_tp (bk S p)).symm) p) (hv.tp' (bk S p))
    rw [mul_single_apply_same, single_mul_apply_same, mul_one, one_mul] at h3
    rw [diagonal_apply_eq, h3]
  · rw [diagonal_apply_ne _ e, h1]; simp [Matrix.mul_apply, Matrix.single_apply, Ne.symm e]

variable [CharZero F] {P : Cv.Rep (dat S h) F}

namespace IsM
variable (hP : IsM P) (hv : Vld h)
include hP

theorem mem_bdG {u : Cv.Pr (dat S h) F} (hu : u ∈ P.G0) :
    (u.1 : Mat (nn S) F) ∈ bd S F ∧ ((u.1⁻¹ : (Mat (nn S) F)ˣ) : Mat (nn S) F) ∈ bd S F := by
  have key : ∀ i t, ((P.xr i t).1 : Mat (nn S) F) ∈ bd S F := fun i t => by
    rw [Cv.Rep.xr, Cv.Rep.coe_E_fst ((P.nil_e i).smul t)]
    exact nilExp_mem (hP.bd' _)
  exact Cv.Rep.G0_le (K := bdG (bd S F)) (fun i t => ⟨key i t, by
    rw [← Prod.fst_inv, ← Cv.Rep.xr_neg]; exact key i _⟩) hu

include hv

/-- The commutant consists of the matrices that are scalar on each block. -/
theorem commutant {Z : Mat (nn S) F} (hZ : ∀ x, Z * P.τ x = P.τ x * Z) :
    Z = diagonal fun a => Z (hv.tp' (bk S a)) (hv.tp' (bk S a)) :=
  comm_aux hv fun _ _ e => hP.comm hv hZ (single_bd e 1)

theorem ok : Cv.Rep.Coef.Ok P (hv.coef F) (bd S F).toSubmonoid := by
  have hw : ∀ i, Cv.Rep.OnW (X := dat S h) i (Pi.single (hv.tp' i) (1 : F)) := fun i a ha => by
    by_cases e : a = hv.tp' i
    · rw [e]; exact hv.wt_tp i
    · exact absurd (Pi.single_eq_of_ne e _) ha
  refine ⟨fun i => by change (Pi.single (hv.tp' i) 1 : Vec (nn S) F) ⬝ᵥ Pi.single (hv.tp' i) 1 = 1; simp,
    hw, hw, fun i l hl => hP.up_zero hv hl i, fun i l hl => funext fun a => ?_,
    fun u hu => (hP.mem_bdG hu).1, fun u hu _ h2 h1 => ?_⟩
  · change ((Pi.single (hv.tp' i) 1 : Vec (nn S) F) ᵥ* P.τ (P.R.e l)) a = 0
    rw [single_one_vecMul]; exact hP.no_dn hv hl i a
  · refine Cv.Rep.eq_of_fst hu (one_mem _) (Units.ext ?_)
    rw [hP.commutant hv fun x => (cju_eq_self _).1 (by
      rw [← Cv.Rep.τ_ac hu, ac, h2]; simp)]
    simp only [← hv.coef_f, h1, diagonal_one]; rfl

end IsM
end Coef

/-- A bound for the dimension and the weights of the model. -/
def bnd (S : RSys) : ℕ := nn S + univ.sup fun a => univ.sup fun l => (wt S a l).natAbs

theorem nn_le_bnd (S : RSys) : nn S ≤ bnd S := Nat.le_add_right _ _

theorem wt_le_bnd (S : RSys) (a : Fin (nn S)) (l : Fin S.r) : |wt S a l| ≤ bnd S := by
  rw [Int.abs_eq_natAbs]; exact_mod_cast
    ((le_sup (f := fun l => (wt S a l).natAbs) (mem_univ l)).trans
      (le_sup (f := fun a => univ.sup fun l => (wt S a l).natAbs) (mem_univ a))).trans
      (Nat.le_add_left _ _)

/-- Dimension and weights of the model are bounded in terms of `D`. -/
theorem exists_bnd (D : ℕ) : ∃ N : ℕ, ∀ S : RSys, S.r + S.m ≤ D → Sm S →
    nn S ≤ N ∧ ∀ a l, |wt S a l| ≤ N :=
  (exists_boundS D bnd).imp fun _ hN S hS hsm =>
    ⟨(nn_le_bnd S).trans (hN S hS hsm), fun a l => (wt_le_bnd S a l).trans (by exact_mod_cast hN S hS hsm)⟩

end

end WeightModel.HW
