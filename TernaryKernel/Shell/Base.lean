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

public import TernaryKernel.Witness.Level
public import TernaryKernel.Witness.Inv

/-! # The form of a setup and the subgroup `Γ_H` -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib

open CoreLib OrbitLib TernaryKernel
open scoped Matrix

noncomputable section

/-- The form `⟨1, b₁, b₂⟩` over `R[√-δ]`. -/
def form (R : Type) [CommRing R] (δ b₁ b₂ : ℕ) : Form (QA R δ) :=
  ⟨cjQ, cjQ_cjQ, b₁, b₂, map_natCast _ _, map_natCast _ _⟩

variable {R : Type} [CommRing R] {δ b₁ b₂ : ℕ}

theorem form_J : (form R δ b₁ b₂).J = gram b₁ b₂ := Form.J_eq _

theorem inSU_mat (g : SUq R δ b₁ b₂) : (form R δ b₁ b₂).InSU (mat g) :=
  ⟨det_mat g, by rw [Form.Iso, form_J]; exact iso_mat g⟩

/-- The element of `SU` with matrix `A`. -/
def ofInSU {A : M3 (QA R δ)} (h : (form R δ b₁ b₂).InSU A) : SUq R δ b₁ b₂ :=
  mkSU A h.1 (by have := h.2; rwa [Form.Iso, form_J] at this)

@[simp] theorem mat_ofInSU {A : M3 (QA R δ)} (h : (form R δ b₁ b₂).InSU A) :
    mat (ofInSU h) = A := rfl

theorem isH_mat {g : SUq R δ b₁ b₂} (h : InH (mat g)) : (form R δ b₁ b₂).IsH (mat g) :=
  ⟨inSU_mat g, h⟩

theorem halfTurn_eq : (halfTurn : M3 R) = half := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [halfTurn, half]

variable {Z : Setup}

theorem elt_inj {g h : Z.Gamma} (e : Z.elt g = Z.elt h) : g = h := Subtype.ext (mat_inj e)

@[simp] theorem elt_mul (g h : Z.Gamma) : Z.elt (g * h) = Z.elt g * Z.elt h := rfl
@[simp] theorem elt_one : Z.elt (1 : Z.Gamma) = 1 := rfl
theorem elt_mul_inv (g : Z.Gamma) : Z.elt g * Z.elt g⁻¹ = 1 := mat_mul_inv _
theorem elt_inv_mul (g : Z.Gamma) : Z.elt g⁻¹ * Z.elt g = 1 := mat_inv_mul _

theorem col_one : col (1 : M3 R) = ![1, 0, 0] := by
  ext i; fin_cases i <;> rfl

theorem inH_iff_col {A : M3 R} : InH A ↔ col A = ![1, 0, 0] :=
  ⟨fun ⟨a, b, c⟩ ↦ by ext i; fin_cases i; exacts [a, b, c],
    fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩⟩

theorem col_mul_of_inH (A : M3 R) {B : M3 R} (h : InH B) : col (A * B) = col A := by
  ext i; obtain ⟨a, b, c⟩ := h
  simp [col, Matrix.mul_apply, Fin.sum_univ_three, a, b, c]

theorem inH_mul {A B : M3 R} (hA : InH A) (hB : InH B) : InH (A * B) :=
  inH_iff_col.2 ((col_mul_of_inH A hB).trans (inH_iff_col.1 hA))

theorem inH_inv {g : Z.Gamma} (h : InH (Z.elt g)) : InH (Z.elt g⁻¹) := by
  rw [inH_iff_col, ← col_mul_of_inH _ h, elt_inv_mul, col_one]

variable (Z) in
/-- `Γ_H`. -/
def GamH : Subgroup Z.Gamma where
  carrier := {g | InH (Z.elt g)}
  one_mem' := inH_iff_col.2 col_one
  mul_mem' := inH_mul
  inv_mem' := inH_inv

theorem mem_GamH {g : Z.Gamma} : g ∈ GamH Z ↔ InH (Z.elt g) := Iff.rfl

theorem c_inv : Z.c⁻¹ = Z.c := by
  refine inv_eq_of_mul_eq_one_right (elt_inj ?_)
  rw [elt_mul, elt_one, Setup.elt, Z.c_eq, halfTurn_eq, half_mul_half]

theorem commute_c {g : Z.Gamma} (h : InH (Z.elt g)) : Commute g Z.c := by
  refine elt_inj ?_
  rw [elt_mul, elt_mul, Setup.elt, Setup.elt, Z.c_eq, halfTurn_eq]
  exact (isH_mat h).comm_half.symm

theorem commElt_orbit {x y : Z.Gamma} (g : Z.Gamma) (hx : InH (Z.elt x)) (hy : InH (Z.elt y)) :
    commElt (x * g * y) Z.c = x * commElt g Z.c * x⁻¹ := by
  have h1 : y * Z.c = Z.c * y := commute_c hy
  have h2 : x⁻¹ * Z.c⁻¹ = Z.c⁻¹ * x⁻¹ := (commute_c hx).inv_inv
  calc commElt (x * g * y) Z.c = x * g * (y * Z.c) * y⁻¹ * g⁻¹ * (x⁻¹ * Z.c⁻¹) := by
        unfold commElt; group
    _ = _ := by rw [h1, h2]; unfold commElt; group

theorem self_mem_orbit (g : Z.Gamma) : g ∈ Z.orbit g :=
  ⟨1, 1, one_mem (GamH Z), one_mem (GamH Z), by simp⟩

theorem mem_orbit_trans {g g' h : Z.Gamma} (h1 : h ∈ Z.orbit g) (h2 : h ∈ Z.orbit g') :
    g' ∈ Z.orbit g := by
  obtain ⟨x, y, hx, hy, rfl⟩ := h1
  obtain ⟨x', y', hx', hy', e⟩ := h2
  refine ⟨x'⁻¹ * x, y * y'⁻¹, mul_mem (inv_mem (show x' ∈ GamH Z from hx')) hx,
    mul_mem (show y ∈ GamH Z from hy) (inv_mem hy'), ?_⟩
  rw [show x'⁻¹ * x * g * (y * y'⁻¹) = x'⁻¹ * (x * g * y) * y'⁻¹ by group, e]; group

end

end ShellLib
