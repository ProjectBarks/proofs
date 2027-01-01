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

public import TernaryKernel.Witness.Orders
public import Mathlib

/-! # The adjoint and explicit cubic invariants -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace TorusLib.Mv

noncomputable section

open TernaryKernel CoreLib OrbitLib Polynomial
open scoped Matrix

/-! ### Cubic invariants over any field of characteristic zero -/

section Gen
variable {F : Type} [Field F] [CharZero F]

def tr3 (A : M3 F) : F := A 0 0 + A 1 1 + A 2 2

def md3 (A : M3 F) : F := (1 / 2 : F) * (tr3 A ^ 2 - tr3 (A ^ 2))

def dt3 (A : M3 F) : F := (1 / 6 : F) * (tr3 A ^ 3 - 3 * (tr3 A * tr3 (A ^ 2)) + 2 * tr3 (A ^ 3))

def cof (A : M3 F) : M3 F := A ^ 2 - tr3 A • A + md3 A • (1 : M3 F)

theorem dt3_eq (A : M3 F) : dt3 A = A.det := by
  simp only [dt3, tr3, pow_succ, pow_zero, one_mul, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.det_fin_three]
  ring

theorem cof_eq (A : M3 F) : cof A = A.adjugate := by
  rw [Matrix.adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cof, md3, tr3, sq, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The inverse matrix. -/
def mi (A : M3 F) : M3 F := (dt3 A)⁻¹ • cof A

theorem mul_mi {A : M3 F} (h : A.det ≠ 0) : A * mi A = 1 := by
  rw [mi, mul_smul_comm, cof_eq, Matrix.mul_adjugate, smul_smul, dt3_eq, inv_mul_cancel₀ h,
    one_smul]

theorem mi_eq {A B : M3 F} (h : A * B = 1) : mi A = B := by
  have hd : A.det ≠ 0 := fun h0 ↦ by
    have := congrArg Matrix.det h; rw [Matrix.det_mul, h0] at this; simp at this
  calc mi A = mi A * (A * B) := by rw [h, mul_one]
    _ = B := by rw [← mul_assoc, mul_eq_one_comm.1 (mul_mi hd), one_mul]

/-- `a + b x + c x²`. -/
def q3 {R : Type} [Ring R] [Algebra F R] (a b c : F) (x : R) : R := a • (1 : R) + b • x + c • x ^ 2

theorem map_q3 {R S : Type} [Ring R] [Algebra F R] [Ring S] [Algebra F S] (f : R →ₐ[F] S)
    (a b c : F) (x : R) : f (q3 a b c x) = q3 a b c (f x) := by simp [q3]

theorem exists_q3 {R : Type} [Ring R] [Algebra F R] [Nontrivial R] (pb : PowerBasis F R)
    (hd : pb.dim = 3) (y : R) : ∃ a b c : F, y = q3 a b c pb.gen := by
  obtain ⟨f, hf, rfl⟩ := pb.exists_eq_aeval y
  refine ⟨f.coeff 0, f.coeff 1, f.coeff 2, ?_⟩
  rw [aeval_eq_sum_range' (n := 3) (hd ▸ hf)]
  simp [q3, Finset.sum_range_succ]

end Gen

/-! ### The field `K` -/

scoped instance factK (Z : Setup) : Fact (∀ r : ℚ, r ^ 2 ≠ -(Z.δ : ℚ) + 0 * r) := ⟨fun r h ↦ by
  have : (0 : ℚ) < Z.δ := Nat.cast_pos.2 Z.pos.1
  nlinarith [sq_nonneg r]⟩

variable {Z : Setup}

theorem b₁_ne : (Z.b₁ : Z.K) ≠ 0 := Nat.cast_ne_zero.2 Z.pos.2.1.ne'
theorem b₂_ne : (Z.b₂ : Z.K) ≠ 0 := Nat.cast_ne_zero.2 Z.pos.2.2.ne'

/-- The adjoint for the Hermitian form. -/
def adj (A : M3 Z.K) : M3 Z.K := gramInv Z.b₁ Z.b₂ * (A.map cjQ)ᵀ * gram Z.b₁ Z.b₂

theorem gram_cj : (gram Z.b₁ Z.b₂ : M3 Z.K).map cjQ = gram Z.b₁ Z.b₂ := map_gram _ _ _

theorem gramInv_cj : (gramInv Z.b₁ Z.b₂ : M3 Z.K).map cjQ = gramInv Z.b₁ Z.b₂ := by
  refine left_inv_eq_right_inv ?_ (gram_mul_inv b₁_ne b₂_ne)
  rw [← gram_cj, ← Matrix.map_mul, gramInv_mul b₁_ne b₂_ne]; simp

theorem adj_mul (A B : M3 Z.K) : adj (A * B) = adj B * adj A := by
  simp only [adj, Matrix.map_mul, Matrix.transpose_mul, mul_assoc]
  rw [← mul_assoc (gram Z.b₁ Z.b₂), gram_mul_inv b₁_ne b₂_ne, one_mul]

theorem adj_one : adj (1 : M3 Z.K) = 1 := by simp [adj, gramInv_mul b₁_ne b₂_ne]

theorem adj_add (A B : M3 Z.K) : adj (A + B) = adj A + adj B := by
  simp [adj, Matrix.map_add, mul_add, add_mul]

theorem adj_zero : adj (0 : M3 Z.K) = 0 := by simp [adj]

theorem adj_sub (A B : M3 Z.K) : adj (A - B) = adj A - adj B := by
  simp [adj, Matrix.map_sub _ (map_sub cjQ), mul_sub, sub_mul]

theorem adj_smul (c : Z.K) (A : M3 Z.K) : adj (c • A) = cjQ c • adj A := by
  simp [adj, Matrix.map_smul' _ _ _ (map_mul cjQ)]

theorem adj_alg (c : Z.K) : adj (algebraMap Z.K (M3 Z.K) c) = algebraMap Z.K _ (cjQ c) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, adj_smul, adj_one]

theorem det_adj (A : M3 Z.K) : (adj A).det = cjQ A.det := by
  have := congrArg Matrix.det (gram_mul_inv (b₁_ne (Z := Z)) b₂_ne)
  rw [Matrix.det_mul, Matrix.det_one] at this
  rw [adj, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_map',
    mul_right_comm, mul_comm _ (gram Z.b₁ Z.b₂).det, this, one_mul]

theorem adj_mul_eq_iff (A : M3 Z.K) :
    adj A * A = 1 ↔ Aᵀ * gram Z.b₁ Z.b₂ * A.map cjQ = gram Z.b₁ Z.b₂ := by
  have e : (Aᵀ * gram Z.b₁ Z.b₂ * A.map cjQ)ᵀ = (A.map cjQ)ᵀ * gram Z.b₁ Z.b₂ * A := by
    simp [Matrix.transpose_mul, gram_transpose, mul_assoc]
  rw [adj, mul_assoc, mul_assoc, ← mul_assoc (A.map cjQ)ᵀ, ← e]
  constructor
  · intro h
    have := congrArg (gram Z.b₁ Z.b₂ * ·) h
    simp only [← mul_assoc, gram_mul_inv b₁_ne b₂_ne, one_mul, mul_one] at this
    rw [← Matrix.transpose_transpose (_ * A.map cjQ), this, gram_transpose]
  · intro h
    rw [h, gram_transpose, gramInv_mul b₁_ne b₂_ne]

theorem adj_mat (g : Z.G) : adj (mat g) = mat g⁻¹ :=
  left_inv_eq_right_inv ((adj_mul_eq_iff _).2 (iso_mat g)) (mat_mul_inv g)

/-- `u³ / det u`, `u = A (A*)⁻¹`. -/
def phiM (A : M3 Z.K) : M3 Z.K := (dt3 (A * mi (adj A)))⁻¹ • (A * mi (adj A)) ^ 3

end

end TorusLib.Mv
