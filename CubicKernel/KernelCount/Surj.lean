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

public import CubicKernel.Base
public import CubicKernel.KernelCount.Elim

@[expose] public section

/-! # Surjectivity of reduction SL3(Z) to SL3(Z/q) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.BB

noncomputable section

open Matrix CubicKernel.Layers

section
variable {R : Type} [CommRing R] {H : Subgroup (SL3 R)}

/-- Stable range one. -/
def Stable (R : Type) [CommRing R] : Prop :=
  ∀ a b c x y z : R, x * a + y * b + z * c = 1 → ∃ s t i : R, (a + s * b + t * c) * i = 1

/-- A column of a matrix. -/
def colv (A : M3 R) (j : Fin 3) : Fin 3 → R := ![A 0 j, A 1 j, A 2 j]

theorem colv_mul (A B : M3 R) (j : Fin 3) : colv (A * B) j = A *ᵥ colv B j := by
  ext i; fin_cases i <;> simp [colv, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_three]

theorem colv_eq {A : M3 R} {j : Fin 3} {a b c : R} (h : colv A j = ![a, b, c]) :
    A 0 j = a ∧ A 1 j = b ∧ A 2 j = c :=
  ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩

theorem inv_col (x : SL3 R) (j : Fin 3) :
    mat x⁻¹ j 0 * mat x 0 j + mat x⁻¹ j 1 * mat x 1 j + mat x⁻¹ j 2 * mat x 2 j = 1 := by
  have := congrFun (congrFun (mat_inv_mul x) j) j
  rwa [Matrix.mul_apply, Fin.sum_univ_three, one_apply_eq] at this

theorem mem_of_mul_left {g x : SL3 R} (hg : g ∈ H) (h : g * x ∈ H) : x ∈ H :=
  (H.mul_mem_cancel_left hg).1 h

theorem Elem.mem2 (hH : Elem H) (x : SL3 R) (h00 : mat x 0 0 = 1) (h10 : mat x 1 0 = 0)
    (h20 : mat x 2 0 = 0) (h11 : mat x 1 1 = 1) (h21 : mat x 2 1 = 0) : x ∈ H := by
  have hd := det_mat x
  rw [det_fin_three] at hd
  simp only [h00, h10, h20, h11, h21] at hd
  have h22 : mat x 2 2 = 1 := by linear_combination hd
  have : x = up3 (mat x 0 1) (mat x 0 2) (mat x 1 2) := sl_ext (by
    rw [mat_up3]; conv_lhs => rw [eta_fin_three (mat x)]
    rw [h00, h10, h20, h11, h21, h22])
  rw [this]; exact hH.up _ _ _

theorem Elem.mem1 (hH : Elem H) (hS : Stable R) (x : SL3 R) (h00 : mat x 0 0 = 1)
    (h10 : mat x 1 0 = 0) (h20 : mat x 2 0 = 0) : x ∈ H := by
  have hd := det_mat x
  rw [det_fin_three] at hd
  simp only [h00, h10, h20] at hd
  obtain ⟨s, t, i, hi⟩ := hS (mat x 1 1) (mat x 2 1) 0 (mat x 2 2) (-mat x 1 2) 0
    (by linear_combination hd)
  have hm : Mv (stab0 H) (colv (mat x) 1) ![mat x 0 1, 1, 0] :=
    Mv.step (hH.up' s) (v' := ![mat x 0 1, mat x 1 1 + s * mat x 2 1 + t * 0, mat x 2 1])
      (by rw [colv, up3_vec]; exact vec3_eq (by ring) (by ring) rfl) (hH.mv1 hi)
  obtain ⟨g, hg, e⟩ := hm
  obtain ⟨a0, a1, a2⟩ := colv_eq (A := mat (g * x)) (j := 0)
    (by rw [mat_mul, colv_mul, colv, h00, h10, h20]; exact hg.2)
  obtain ⟨-, b1, b2⟩ := colv_eq (A := mat (g * x)) (j := 1) (by rw [mat_mul, colv_mul]; exact e)
  exact mem_of_mul_left hg.1 (hH.mem2 _ a0 a1 a2 b1 b2)

theorem Elem.mem (hH : Elem H) (hS : Stable R) (x : SL3 R) : x ∈ H := by
  obtain ⟨s, t, i, hi⟩ := hS _ _ _ _ _ _ (inv_col x 0)
  have hm : Mv H (colv (mat x) 0) ![1, 0, 0] := Mv.step (hH.up s t 0) (v' :=
    ![mat x 0 0 + s * mat x 1 0 + t * mat x 2 0, mat x 1 0, mat x 2 0])
    (by rw [colv, up3_vec]; exact vec3_eq rfl (by ring) rfl) (hH.mv0 hi)
  obtain ⟨g, hg, e⟩ := hm
  obtain ⟨a0, a1, a2⟩ := colv_eq (A := mat (g * x)) (j := 0) (by rw [mat_mul, colv_mul]; exact e)
  exact mem_of_mul_left hg (hH.mem1 hS _ a0 a1 a2)

end

theorem elem_range (q : ℕ) : Elem (red q).range where
  lo u v w := by
    obtain ⟨u, rfl⟩ := ZMod.intCast_surjective u
    obtain ⟨v, rfl⟩ := ZMod.intCast_surjective v
    obtain ⟨w, rfl⟩ := ZMod.intCast_surjective w
    refine ⟨lo3 u v w, sl_ext ?_⟩
    change (mat (lo3 u v w)).map _ = _
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat_lo3]
  up u v w := by
    obtain ⟨u, rfl⟩ := ZMod.intCast_surjective u
    obtain ⟨v, rfl⟩ := ZMod.intCast_surjective v
    obtain ⟨w, rfl⟩ := ZMod.intCast_surjective w
    refine ⟨up3 u v w, sl_ext ?_⟩
    change (mat (up3 u v w)).map _ = _
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat_up3]

/-- Reduction modulo `q` is surjective. -/
theorem red_surj {q : ℕ} (hq : q ≠ 0) : Function.Surjective (red q) := fun x ↦
  (elem_range q).mem (fun _ _ _ _ _ _ h ↦ exists_unit3 hq h) x

end

end CubicKernel.Core.BB
