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

public import ThinPart.LieArith.CvRec

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith.Cv

open Module Finset Matrix ThinPart

noncomputable section

open Shared.Tor (cst ev_cst pr)

/-! # Semilinear actions on a representation and on its group -/

section Map
variable {F F' : Type} [Field F] [Field F'] {m : ℕ} (f : F →+* F')

/-- Change of coefficients of an invertible matrix. -/
def mu : (Mat m F)ˣ →* (Mat m F')ˣ := Units.map (f.mapMatrix (m := Fin m)).toMonoidHom

@[simp] theorem coe_mu (u : (Mat m F)ˣ) : (mu f u : Mat m F') = (u : Mat m F).map f := rfl

theorem map_mv (A : Mat m F) (x : Vec m F) : A.map f *ᵥ (f ∘ x) = f ∘ (A *ᵥ x) :=
  funext fun i => (f.map_mulVec _ _ i).symm

theorem map_cju (u : (Mat m F)ˣ) (A : Mat m F) : (cju u A).map f = cju (mu f u) (A.map f) := by
  simp only [cju, Matrix.map_mul]; rfl

theorem map_cju' (σ : F ≃+* F) (u : (Mat m F)ˣ) (A : Mat m F) :
    (cju u A).map σ = cju (mu σ.toRingHom u) (A.map σ) := map_cju σ.toRingHom u A

theorem comp_add' (x y : Vec m F) : f ∘ (x + y) = f ∘ x + f ∘ y := funext fun _ => map_add f _ _
theorem comp_sub' (x y : Vec m F) : f ∘ (x - y) = f ∘ x - f ∘ y := funext fun _ => map_sub f _ _
theorem comp_smul' (r : F) (x : Vec m F) : f ∘ (r • x) = f r • (f ∘ x) :=
  funext fun _ => map_mul f _ _
theorem comp_zero' : f ∘ (0 : Vec m F) = 0 := funext fun _ => map_zero f
theorem comp_inj : Function.Injective fun x : Vec m F => f ∘ x :=
  fun _ _ h => funext fun i => f.injective (congrFun h i)

/-- Change of coefficients of a pair. -/
def mp' {X : Dat} : Pr X F →* Pr X F' := (mu f).prodMap (mu f)

end Map

namespace Rep
variable {X : Dat} {F : Type} [Field F] [CharZero F] (P : Rep X F)

/-- A semilinear automorphism of the representation. -/
structure Gal where
  σ : F ≃+* F
  u : Pr X F
  compat : ∀ x, P.τ (ac u (σ ∘ x)) = cju u.1 ((P.τ x).map σ)

namespace Gal
variable {P} (Γ : Gal P)

/-- The action on the Lie algebra. -/
def θ : Vec X.D F →+ Vec X.D F where
  toFun x := ac Γ.u (Γ.σ ∘ x)
  map_zero' := by rw [show (Γ.σ ∘ (0 : Vec X.D F)) = 0 from comp_zero' Γ.σ.toRingHom, ac_zero]
  map_add' x y := by
    rw [show (Γ.σ ∘ (x + y)) = Γ.σ ∘ x + Γ.σ ∘ y from comp_add' Γ.σ.toRingHom x y, ac_add]

theorem θ_apply (x : Vec X.D F) : Γ.θ x = ac Γ.u (Γ.σ ∘ x) := rfl

theorem θ_smul (r : F) (x : Vec X.D F) : Γ.θ (r • x) = Γ.σ r • Γ.θ x := by
  rw [θ_apply, θ_apply, show (Γ.σ ∘ (r • x)) = Γ.σ r • (Γ.σ ∘ x) from
    comp_smul' Γ.σ.toRingHom r x, ac_smul]

theorem τ_θ (x : Vec X.D F) : P.τ (Γ.θ x) = cju Γ.u.1 ((P.τ x).map Γ.σ) := Γ.compat x

theorem θ_br (x y : Vec X.D F) : Γ.θ (br P.c x y) = br P.c (Γ.θ x) (Γ.θ y) := P.inj (by
  rw [τ_θ, P.hom, P.hom, τ_θ, τ_θ, ← cju_comm, Matrix.map_sub _ (map_sub _), Matrix.map_mul,
    Matrix.map_mul])

theorem θ_inj : Function.Injective Γ.θ := fun x y h =>
  comp_inj Γ.σ.toRingHom (ac_inj _ h)

/-- The inverse action. -/
def θi (x : Vec X.D F) : Vec X.D F := Γ.σ.symm ∘ ac Γ.u⁻¹ x

@[simp] theorem θ_θi (x : Vec X.D F) : Γ.θ (Γ.θi x) = x := by
  rw [θ_apply, θi, show (Γ.σ ∘ (Γ.σ.symm ∘ ac Γ.u⁻¹ x)) = ac Γ.u⁻¹ x from
    funext fun _ => Γ.σ.apply_symm_apply _, ac_ac_inv]

@[simp] theorem θi_θ (x : Vec X.D F) : Γ.θi (Γ.θ x) = x := Γ.θ_inj (Γ.θ_θi _)

theorem ad_θ (x : Vec X.D F) : ad P.c (Γ.θ x) = cju Γ.u.2 ((ad P.c x).map Γ.σ) := by
  refine ((cju_eq_iff Γ.u.2).2 (mat_ext' fun y => ?_)).symm
  obtain ⟨y, rfl⟩ : ∃ z : Vec X.D F, (Γ.σ ∘ z) = y :=
    ⟨Γ.σ.symm ∘ y, funext fun _ => Γ.σ.apply_symm_apply _⟩
  have := map_mv Γ.σ.toRingHom (ad P.c x) y
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, this, ad_mulVec, ad_mulVec]
  exact Γ.θ_br x y

theorem nil_θ {x : Vec X.D F} (h : P.Nil x) : P.Nil (Γ.θ x) := by
  rw [Nil, τ_θ]; exact nilp_cju _ (h.map Γ.σ.toRingHom.mapMatrix)

/-- The action on pairs. -/
def Θ : Pr X F →* Pr X F := (MulAut.conj Γ.u).toMonoidHom.comp (mp' Γ.σ.toRingHom)

theorem Θ_apply (g : Pr X F) : Γ.Θ g = Γ.u * mp' Γ.σ.toRingHom g * Γ.u⁻¹ := rfl

theorem ac_Θ (g : Pr X F) (x : Vec X.D F) : ac (Γ.Θ g) (Γ.θ x) = Γ.θ (ac g x) := by
  rw [Θ_apply, θ_apply, θ_apply, ac_mul, ac_mul, ac_inv_ac]
  exact congrArg _ (map_mv Γ.σ.toRingHom (g.2 : Mat X.D F) x)

theorem Θ_mem_Nrm {g : Pr X F} (hg : g ∈ P.Nrm) : Γ.Θ g ∈ P.Nrm := fun x => by
  rw [← Γ.θ_θi x, ac_Θ, τ_θ, τ_θ, τ_ac hg, map_cju' Γ.σ, ← cju_mul_left, ← cju_mul_left]
  congr 1
  rw [Θ_apply]; simp [mp']

theorem Θ_E {x : Vec X.D F} (h : P.Nil x) : Γ.Θ (P.E x) = P.E (Γ.θ x) :=
  eq_of_fst (Γ.Θ_mem_Nrm (E_mem_Nrm h)) (E_mem_Nrm (Γ.nil_θ h)) (by
    rw [Θ_apply, Prod.fst_mul, Prod.fst_mul, Prod.fst_inv, E, E, τ_θ, ← conj_ex]
    · exact congrArg (fun a => Γ.u.1 * a * Γ.u.1⁻¹) (map_ex _ h)
    · exact h.map Γ.σ.toRingHom.mapMatrix)

theorem Θ_mem {g : Pr X F} (hg : g ∈ P.G) : Γ.Θ g ∈ P.G :=
  (G_le (K := P.G.comap Γ.Θ) fun x hx => by
    change Γ.Θ (P.E x) ∈ P.G
    rw [Γ.Θ_E hx]; exact E_mem (Γ.nil_θ hx)) hg

theorem Θ_mem0 [IsAlgClosed F] {g : Pr X F} (hg : g ∈ P.G0) : Γ.Θ g ∈ P.G0 :=
  G_eq_G0 (P := P) ▸ Γ.Θ_mem (G0_le_G hg)

/-- The fixed points. -/
def fix : Subgroup (Pr X F) where
  carrier := {g | Γ.Θ g = g}
  one_mem' := map_one _
  mul_mem' {a b} ha hb := by
    change Γ.Θ (a * b) = a * b; rw [map_mul, show Γ.Θ a = a from ha, show Γ.Θ b = b from hb]
  inv_mem' {a} ha := by
    change Γ.Θ a⁻¹ = a⁻¹; rw [map_inv, show Γ.Θ a = a from ha]

theorem mem_fix {g : Pr X F} : g ∈ Γ.fix ↔ Γ.Θ g = g := Iff.rfl

/-- The conjugate action `v ∘ θ ∘ v⁻¹`. -/
def tw (v : Pr X F) (hv : v ∈ P.Nrm) : Gal P where
  σ := Γ.σ
  u := v * Γ.u * (mp' Γ.σ.toRingHom v)⁻¹
  compat x := by
    obtain ⟨y, rfl⟩ : ∃ y, ac v y = x := ⟨_, ac_ac_inv v x⟩
    have e : (Γ.σ ∘ ac v y) = ac (mp' Γ.σ.toRingHom v) (Γ.σ ∘ y) :=
      (map_mv Γ.σ.toRingHom (v.2 : Mat X.D F) y).symm
    rw [e, ac_mul, ac_mul, ac_inv_ac, τ_ac hv, Γ.compat, τ_ac hv, map_cju' Γ.σ, ← cju_mul_left,
      ← cju_mul_left]
    congr 1
    simp [mp']

variable {v : Pr X F} (hv : v ∈ P.Nrm)

theorem tw_θ (x : Vec X.D F) : (Γ.tw v hv).θ (ac v x) = ac v (Γ.θ x) := by
  have e : (Γ.σ ∘ ac v x) = ac (mp' Γ.σ.toRingHom v) (Γ.σ ∘ x) :=
    (map_mv Γ.σ.toRingHom (v.2 : Mat X.D F) x).symm
  change ac (v * Γ.u * (mp' Γ.σ.toRingHom v)⁻¹) (Γ.σ ∘ ac v x) = _
  rw [e, ac_mul, ac_mul, ac_inv_ac]; rfl

theorem tw_Θ (g : Pr X F) : (Γ.tw v hv).Θ (v * g * v⁻¹) = v * Γ.Θ g * v⁻¹ := by
  change v * Γ.u * (mp' Γ.σ.toRingHom v)⁻¹ * mp' Γ.σ.toRingHom (v * g * v⁻¹) *
    (v * Γ.u * (mp' Γ.σ.toRingHom v)⁻¹)⁻¹ = _
  rw [Θ_apply, map_mul, map_mul, map_inv]; group

theorem tw_fix (g : Pr X F) : v * g * v⁻¹ ∈ (Γ.tw v hv).fix ↔ g ∈ Γ.fix := by
  rw [mem_fix, mem_fix, tw_Θ]; simp

/-! ### Actions preserving the Cartan subalgebra -/

/-- The transport of frames induced by an action fixing a regular Cartan point. -/
def tr {t t' : Fin X.S.r → F} (ht : ∀ i, X.S.ev t i ≠ 0) (ht' : ∀ i, X.S.ev t' i ≠ 0)
    (h : Γ.θ (P.R.cart t) = P.R.cart t') : RFr.Tr P.R P.R where
  σ := Γ.σ.toRingHom
  f := Γ.θ
  smul := Γ.θ_smul
  br := Γ.θ_br
  inj := Γ.θ_inj
  cart j := ⟨_, P.eq_cart' fun i => by
    rw [P.R.eq_cart_of_br ht' (x := Γ.θ (P.R.h j)) (by
      rw [← h, ← θ_br, ← P.R.cart_single, P.R.br_cart_cart, map_zero])]
    exact P.cart_apply _ _⟩
  cart' j := ⟨cc (Γ.θi (P.R.h j)), by
    rw [← P.eq_cart' (x := Γ.θi (P.R.h j)) fun i => by
      rw [P.R.eq_cart_of_br ht (x := Γ.θi (P.R.h j)) (Γ.θ_inj (by
        rw [θ_br, θ_θi, h, ← P.R.cart_single, P.R.br_cart_cart, map_zero]))]
      exact P.cart_apply _ _, θ_θi]⟩

end Gal
end Rep

end

end LieArith.Cv
