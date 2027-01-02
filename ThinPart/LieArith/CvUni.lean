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

public import ThinPart.LieArith.CvGrp

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith.Cv

open Module Finset Matrix ThinPart

noncomputable section

/-! # Unipotent groups attached to a grading -/

open Shared.Tor (cst ev_cst pr)

section
variable {F : Type} [Field F] {m : ℕ} {d : Fin m → ℤ} {k k' : ℤ} {x y : Vec m F}

theorem UpV.add (h : UpV d k x) (h' : UpV d k y) : UpV d k (x + y) := fun i e => by
  simp [h i e, h' i e]
theorem UpV.sub (h : UpV d k x) (h' : UpV d k y) : UpV d k (x - y) := fun i e => by
  simp [h i e, h' i e]
theorem UpV.neg (h : UpV d k x) : UpV d k (-x) := fun i e => by simp [h i e]
theorem UpV.smul (h : UpV d k x) (r : F) : UpV d k (r • x) := fun i e => by simp [h i e]
theorem UpV.zero : UpV d k (0 : Vec m F) := fun _ _ => rfl
theorem UpV.eq_zero (h : UpV d k x) (hk : bnd d ≤ k) : x = 0 := funext fun i => h i (by
  have : (d i).natAbs ≤ ∑ i, (d i).natAbs :=
    single_le_sum (f := fun i => (d i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  unfold bnd at hk; omega)
theorem UpV.single {i : Fin m} (h : k ≤ d i) : UpV d k (Pi.single i 1 : Vec m F) := fun j e =>
  Pi.single_eq_of_ne (by rintro rfl; omega) _
/-- The space of vectors supported in degrees at least `k`. -/
def upS (d : Fin m → ℤ) (k : ℤ) : Submodule F (Vec m F) where
  carrier := {x | UpV d k x}
  add_mem' := UpV.add
  zero_mem' := UpV.zero
  smul_mem' r _ h := UpV.smul h r

theorem mem_upS : x ∈ upS d k ↔ UpV d k x := Iff.rfl

end

namespace Rep
variable {X : Dat} {F : Type} [Field F] [CharZero F] (P : Rep X F) {μ : Fin X.S.r → ℤ}

theorem upV_br {k k' : ℤ} {x y : Vec X.D F} (hx : UpV (X.dl μ) k x) (hy : UpV (X.dl μ) k' y) :
    UpV (X.dl μ) (k + k') (br P.c x y) := by
  rw [← ad_mulVec]; exact (P.up_ad hx).mv hy

theorem nil_of_upV {x : Vec X.D F} (hx : UpV (X.dl μ) 1 x) : P.Nil x := (P.up_τ hx).nilp

variable {P}

theorem exists_E_mul {k : ℤ} (hk : 1 ≤ k) {x y : Vec X.D F} (hx : UpV (X.dl μ) k x)
    (hy : UpV (X.dl μ) k y) : ∃ z, UpV (X.dl μ) k z ∧ P.E x * P.E y = P.E z := by
  have nx := P.nil_of_upV (hx.mono hk)
  have ny := P.nil_of_upV (hy.mono hk)
  obtain ⟨z, hz, e⟩ := bch ((upS (X.dl μ) k).map P.τ)
    (by rintro _ ⟨u, hu, rfl⟩; exact (P.up_τ hu).mono hk)
    (by rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
        exact ⟨_, (P.upV_br hu hv).mono (by omega), P.hom u v⟩) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  have nz := P.nil_of_upV (UpV.mono hz hk)
  refine ⟨z, hz, eq_of_fst (mul_mem (E_mem_Nrm nx) (E_mem_Nrm ny)) (E_mem_Nrm nz) (Units.ext ?_)⟩
  rw [Prod.fst_mul, Units.val_mul, coe_E_fst nx, coe_E_fst ny, coe_E_fst nz, e,
    exp_nlog ((((P.up_τ hx).mono hk).exp_sub zero_le_one).mul_sub_one
      (((P.up_τ hy).mono hk).exp_sub zero_le_one)).nilp]

variable (P μ)

/-- The unipotent group of elements of degree at least `k ≥ 1`. -/
def Uk (k : ℤ) (hk : 1 ≤ k) : Subgroup (Pr X F) where
  carrier := {u | ∃ x, UpV (X.dl μ) k x ∧ u = P.E x}
  one_mem' := ⟨0, UpV.zero, E_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact exists_E_mul hk hx hy
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hx.neg, (E_neg (P.nil_of_upV (hx.mono hk))).symm⟩

/-- The unipotent radical of the parabolic attached to `μ`. -/
abbrev U : Subgroup (Pr X F) := P.Uk μ 1 le_rfl

variable {P μ}

theorem mem_U {u : Pr X F} : u ∈ P.U μ ↔ ∃ x, UpV (X.dl μ) 1 x ∧ u = P.E x := Iff.rfl
theorem E_mem_U {x : Vec X.D F} (hx : UpV (X.dl μ) 1 x) : P.E x ∈ P.U μ := ⟨x, hx, rfl⟩
theorem U_le_G : P.U μ ≤ P.G := fun _ ⟨_, hx, e⟩ => e ▸ E_mem (P.nil_of_upV hx)
theorem U_le_Nrm : P.U μ ≤ P.Nrm := U_le_G.trans G_le_Nrm

theorem up_U_fst {u : Pr X F} (hu : u ∈ P.U μ) : Up (X.dv μ) 1 ((u.1 : Mat X.n F) - 1) := by
  obtain ⟨x, hx, rfl⟩ := hu
  rw [coe_E_fst (P.nil_of_upV hx)]; exact (P.up_τ hx).exp_sub zero_le_one

theorem up_U_snd {u : Pr X F} (hu : u ∈ P.U μ) : Up (X.dl μ) 1 ((u.2 : Mat X.D F) - 1) := by
  obtain ⟨x, hx, rfl⟩ := hu
  rw [coe_E_snd (P.nil_of_upV hx)]; exact (P.up_ad hx).exp_sub zero_le_one

theorem upV_ac_sub {u : Pr X F} (hu : u ∈ P.U μ) {k : ℤ} {x : Vec X.D F}
    (hx : UpV (X.dl μ) k x) : UpV (X.dl μ) (1 + k) (ac u x - x) := by
  simpa [ac, sub_mulVec] using (up_U_snd hu).mv hx

theorem upV_ac {u : Pr X F} (hu : u ∈ P.U μ) {k : ℤ} {x : Vec X.D F}
    (hx : UpV (X.dl μ) k x) : UpV (X.dl μ) k (ac u x) := by
  simpa using ((upV_ac_sub hu hx).mono (by omega)).add hx

theorem conj_mem_U {μ' : Fin X.S.r → ℤ} {g u : Pr X F} (hg : g ∈ P.Nrm)
    (h : ∀ x, UpV (X.dl μ) 1 x → UpV (X.dl μ') 1 (ac g x)) (hu : u ∈ P.U μ) :
    g * u * g⁻¹ ∈ P.U μ' := by
  obtain ⟨x, hx, rfl⟩ := hu
  rw [conj_E (P.nil_of_upV hx) hg]; exact E_mem_U (h x hx)

theorem T_conj_U (z : Fin X.S.r → Fˣ) {u : Pr X F} (hu : u ∈ P.U μ) :
    P.T z * u * (P.T z)⁻¹ ∈ P.U μ :=
  conj_mem_U (P.T_mem_Nrm z) (fun x hx i e => by rw [ac_T_apply, hx i e, mul_zero]) hu

end Rep

end

end LieArith.Cv
