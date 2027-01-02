/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/SignedPermutationMatrices.lean, Apache License 2.0.
Copyright 2026 Brandon Barker (modifications).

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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/SignedPermutationMatrices.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.OrthogonalOperatorMatrices
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Signed Permutation Matrices -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.SignedPermutationMatrices.Construction

noncomputable section

/-! Signed permutation matrices are orthogonal normalizers of the
diagonal matrices. -/

open scoped Classical

def nonzeroDiagonalMatrixUnit {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    (Matrix (Fin n) (Fin n) ℝ)ˣ where
  val := Matrix.diagonal d
  inv := Matrix.diagonal (fun i => (d i)⁻¹)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [hd]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [hd]

theorem signed_permutation_orthogonal {n : ℕ} (σ : Equiv.Perm (Fin n))
    (s : Fin n → ℝ) (hs : ∀ i, s i * s i = 1) :
    Matrix.diagonal s * σ.permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  apply (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr
  have hp : σ.permMatrix ℝ * (σ.permMatrix ℝ).transpose = 1 := by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
  calc
    Matrix.diagonal s * σ.permMatrix ℝ * ((σ.permMatrix ℝ).transpose * Matrix.diagonal s) =
        Matrix.diagonal s * (σ.permMatrix ℝ * (σ.permMatrix ℝ).transpose) * Matrix.diagonal s := by
      simp only [mul_assoc]
    _ = 1 := by rw [hp, mul_one, Matrix.diagonal_mul_diagonal]; simp [hs]

theorem permutation_support_diagonal_intertwining {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n))
    (hM : ∀ i j, j ≠ σ i → M i j = 0) (d : Fin n → ℝ) :
    M * Matrix.diagonal d = Matrix.diagonal (fun i => d (σ i)) * M := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : j = σ i
  · rw [h, mul_comm]
  · rw [hM i j h, zero_mul, mul_zero]

theorem signed_permutation_support {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ)
    (i j : Fin n) (hij : j ≠ σ i) :
    (Matrix.diagonal s * σ.permMatrix ℝ) i j = 0 := by
  simp [Matrix.diagonal_mul, Ne.symm hij]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.SignedPermutationMatrices.Construction
