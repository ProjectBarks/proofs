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

public import HomologyGrowth.Defs
public import HomologyGrowth.FormTheory.Sig

@[expose] public section

/-!
# Bridge between the statement and the abstract forms

The right `D`-vector space `Fin m → D` is a left module over `Dᵐᵒᵖ`.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace FormTheory

open MulOpposite Module
open scoped Matrix

/-- Column vectors. -/
abbrev Vec (D : Type) (m : ℕ) := Fin m → D
/-- Right subspaces of `D^m`. -/
abbrev Sub (D : Type) [DivisionRing D] (m : ℕ) := Submodule Dᵐᵒᵖ (Vec D m)
/-- Right-linear endomorphisms of `D^m`. -/
abbrev EndV (D : Type) [DivisionRing D] (m : ℕ) := Module.End Dᵐᵒᵖ (Vec D m)
/-- Right-linear automorphisms of `D^m`. -/
abbrev AutV (D : Type) [DivisionRing D] (m : ℕ) := Vec D m ≃ₗ[Dᵐᵒᵖ] Vec D m
abbrev Mat (D : Type) (m : ℕ) := Matrix (Fin m) (Fin m) D

section Mat

variable {D : Type} [DivisionRing D] {m : ℕ}

instance : Module.Finite Dᵐᵒᵖ D := Module.Finite.equiv (MulOpposite.opLinearEquiv Dᵐᵒᵖ (M := D)).symm

instance {E : Type} [CommRing E] [Algebra E D] : IsScalarTower E Dᵐᵒᵖ D :=
  ⟨fun e c x ↦ by
    change x * (e • c.unop) = e • (x * c.unop)
    rw [mul_smul_comm]⟩

theorem finrank_vec : finrank Dᵐᵒᵖ (Vec D m) = m := by
  rw [Module.finrank_pi_fintype]
  have : finrank Dᵐᵒᵖ D = 1 := by
    rw [(MulOpposite.opLinearEquiv Dᵐᵒᵖ (M := D)).finrank_eq, finrank_self]
  simp [this]

/-- The endomorphism `x ↦ A x`. -/
def toEnd (A : Mat D m) : EndV D m where
  toFun x := A *ᵥ x
  map_add' x y := Matrix.mulVec_add A x y
  map_smul' c x := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

@[simp] theorem toEnd_apply (A : Mat D m) (x : Vec D m) : toEnd A x = A *ᵥ x := rfl

/-- The matrix of an endomorphism. -/
def ofEnd (f : EndV D m) : Mat D m := Matrix.of fun i j ↦ f (Pi.single j 1) i

theorem vec_eq_sum (x : Vec D m) : x = ∑ j, op (x j) • (Pi.single j 1 : Vec D m) := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

@[simp] theorem toEnd_ofEnd (f : EndV D m) : toEnd (ofEnd f) = f := by
  refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
  rw [toEnd_apply]
  conv_rhs => rw [vec_eq_sum x, map_sum]
  simp [ofEnd, Matrix.mulVec, dotProduct, Finset.sum_apply]

@[simp] theorem ofEnd_toEnd (A : Mat D m) : ofEnd (toEnd A) = A := by
  ext i j
  simp [ofEnd]

theorem ofEnd_mulVec (f : EndV D m) (x : Vec D m) : ofEnd f *ᵥ x = f x := by
  rw [← toEnd_apply, toEnd_ofEnd]

theorem ofEnd_mul (f g : EndV D m) : ofEnd (f * g) = ofEnd f * ofEnd g := by
  apply Function.LeftInverse.injective ofEnd_toEnd
  refine LinearMap.ext fun x ↦ ?_
  rw [toEnd_ofEnd, toEnd_apply, ← Matrix.mulVec_mulVec, ofEnd_mulVec, ofEnd_mulVec]; rfl

theorem ofEnd_one : ofEnd (1 : EndV D m) = 1 := by
  apply Function.LeftInverse.injective ofEnd_toEnd
  refine LinearMap.ext fun x ↦ ?_
  simp

/-- `GL_m(D)` as automorphisms of `D^m`. -/
def toAut : GL (Fin m) D →* AutV D m where
  toFun g :=
    { toEnd (g : Mat D m) with
      invFun := toEnd ((g⁻¹ : GL (Fin m) D) : Mat D m)
      left_inv := fun x ↦ by simp [Matrix.mulVec_mulVec]
      right_inv := fun x ↦ by simp [Matrix.mulVec_mulVec] }
  map_one' := by ext x : 1; simp
  map_mul' g k := by ext x : 1; simp [Matrix.mulVec_mulVec]

@[simp] theorem toAut_apply (g : GL (Fin m) D) (x : Vec D m) : toAut g x = (g : Mat D m) *ᵥ x :=
  rfl

theorem coe_toAut (g : GL (Fin m) D) : (toAut g : EndV D m) = toEnd (g : Mat D m) := rfl

/-- The invertible matrix of an automorphism. -/
def ofAut (f : AutV D m) : GL (Fin m) D where
  val := ofEnd (f : EndV D m)
  inv := ofEnd ((f⁻¹ : AutV D m) : EndV D m)
  val_inv := by
    rw [← ofEnd_mul, ← LinearEquiv.coe_toLinearMap_mul, mul_inv_cancel]; exact ofEnd_one
  inv_val := by
    rw [← ofEnd_mul, ← LinearEquiv.coe_toLinearMap_mul, inv_mul_cancel]; exact ofEnd_one

@[simp] theorem coe_ofAut (f : AutV D m) : (ofAut f : Mat D m) = ofEnd (f : EndV D m) := rfl

@[simp] theorem toAut_ofAut (f : AutV D m) : toAut (ofAut f) = f := by
  ext x : 1; rw [toAut_apply, coe_ofAut, ofEnd_mulVec]; rfl

@[simp] theorem ofAut_toAut (g : GL (Fin m) D) : ofAut (toAut g) = g :=
  Units.ext (ofEnd_toEnd _)

theorem toAut_injective : Function.Injective (toAut : GL (Fin m) D → AutV D m) :=
  Function.LeftInverse.injective ofAut_toAut

end Mat

open HomologyGrowth

variable {F : Type} [Field F] {D : Type} [DivisionRing D] [Algebra F D]
  {ι : Involution F D} {ε : ℤ} {m : ℕ}

theorem inv_zero (ι : Involution F D) : ι.toFun 0 = 0 := by
  simpa using ι.map_algebraMap 0

theorem inv_one (ι : Involution F D) : ι.toFun 1 = 1 := by
  simpa using ι.map_algebraMap 1

theorem inv_neg (ι : Involution F D) (a : D) : ι.toFun (-a) = -ι.toFun a := by
  have := ι.map_add a (-a)
  rw [add_neg_cancel, inv_zero] at this
  exact eq_neg_of_add_eq_zero_right this.symm

theorem inv_zsmul (ι : Involution F D) (k : ℤ) (a : D) : ι.toFun (k • a) = k • ι.toFun a :=
  map_zsmul (AddMonoidHom.mk' ι.toFun ι.map_add) k a

theorem form_smul_left (h : HomologyGrowth.Form ι ε m) (x y : Vec D m) (c : D) :
    h.h (rmul x c) y = ι.toFun c * h.h x y := by
  rw [h.symm y, h.smul_right, ι.map_mul, h.symm y x, zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, ← mul_assoc,
    (Int.cast_commute ε _).eq]

/-- The abstract form attached to a form of the statement. -/
def toForm (h : HomologyGrowth.Form ι ε m) (hε : ε = 1 ∨ ε = -1) : Form Dᵐᵒᵖ (Vec D m) where
  σ c := op (ι.toFun c.unop)
  ε := (ε : Dᵐᵒᵖ)
  h x y := op (h.h y x)
  σ_mul a b := by simp [ι.map_mul]
  σ_add a b := by simp [ι.map_add]
  σ_σ a := by simp [ι.involutive]
  ε_cases := by rcases hε with rfl | rfl <;> simp
  add_left x x' y := by rw [h.add_right, op_add]
  smul_left c x y := by
    change op (h.h y (rmul x c.unop)) = _
    rw [h.smul_right]; rfl
  symm x y := by
    rw [h.symm y x, zsmul_eq_mul, op_mul, op_intCast, (Int.cast_commute _ _).eq]
    rfl

variable (h : HomologyGrowth.Form ι ε m) (hε : ε = 1 ∨ ε = -1)

@[simp] theorem toForm_h (x y : Vec D m) : (toForm h hε).h x y = op (h.h y x) := rfl
@[simp] theorem toForm_σ (c : Dᵐᵒᵖ) : (toForm h hε).σ c = op (ι.toFun c.unop) := rfl

theorem toForm_aniso (ha : h.Aniso) : (toForm h hε).Aniso :=
  fun x hx ↦ ha x (op_injective hx)

theorem toForm_nondeg (hn : h.Nondeg) : (toForm h hε).Nondeg ⊤ := by
  rw [Form.nondeg_iff]
  intro x _ hx
  exact hn x fun y ↦ op_injective ((toForm h hε).comm_zero.mp (hx y trivial))

theorem toAut_mem_isom {g : GL (Fin m) D} : toAut g ∈ (toForm h hε).isom ↔ g ∈ h.isom :=
  ⟨fun hg x y ↦ op_injective (hg y x), fun hg x y ↦ congrArg op (hg y x)⟩

theorem mem_G {E : Type} [Field E] [Algebra E D] {d : ℕ} {g : GL (Fin m) D} :
    g ∈ G E d h ↔ g ∈ h.isom ∧ ∀ φ : Splitting E D d m, (φ (g : Mat D m)).det = 1 := by
  simp [G, Subgroup.mem_iInf, nrd]

theorem G_le_isom {E : Type} [Field E] [Algebra E D] {d : ℕ} : G E d h ≤ h.isom := inf_le_left

/-- The action of `G(F)` on `V`. -/
noncomputable def actG (E : Type) [Field E] [Algebra E D] (d : ℕ) : G E d h →* AutV D m :=
  toAut.comp (G E d h).subtype

theorem actG_mem {E : Type} [Field E] [Algebra E D] {d : ℕ} (g : G E d h) :
    actG h E d g ∈ (toForm h hε).isom := (toAut_mem_isom h hε).mpr (G_le_isom h g.2)

theorem actG_injective {E : Type} [Field E] [Algebra E D] {d : ℕ} :
    Function.Injective (actG h E d) := toAut_injective.comp Subtype.val_injective

end FormTheory
