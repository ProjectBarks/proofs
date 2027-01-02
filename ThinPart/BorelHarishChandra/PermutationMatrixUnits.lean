/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/PermutationMatrixUnits.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/PermutationMatrixUnits.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.SignedPermutationMatrices

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Permutation Matrix Units -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.PermutationMatrixUnits.Construction

noncomputable section

/-! Permutation matrices as units, including their action on diagonals. -/

open scoped Classical

def permutationMatrixUnit {n : ℕ} (σ : Equiv.Perm (Fin n)) : (Matrix (Fin n) (Fin n) ℝ)ˣ where
  val := σ.permMatrix ℝ
  inv := (σ⁻¹).permMatrix ℝ
  val_inv := by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  inv_val := by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

theorem permutationMatrixUnit_orthogonal {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permutationMatrixUnit σ).val ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  simpa only [Matrix.diagonal_one, one_mul] using! SignedPermutationMatrices.Construction.signed_permutation_orthogonal σ
    (fun _ => 1) (fun _ => one_mul 1)

theorem permutationMatrixUnit_conjugate_diagonal {n : ℕ} (σ : Equiv.Perm (Fin n))
    (d : Fin n → ℝ) :
    (permutationMatrixUnit σ)⁻¹.val * Matrix.diagonal d * (permutationMatrixUnit σ).val =
      Matrix.diagonal (fun i => d (σ.symm i)) := by
  change (σ⁻¹).permMatrix ℝ * Matrix.diagonal d * σ.permMatrix ℝ = _
  ext i j
  simp only [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_apply]
  by_cases hij : i = j
  · subst j
    simp
  · have hne : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
    simp [Matrix.diagonal_apply_ne _ hne, Matrix.diagonal_apply_ne _ hij]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.PermutationMatrixUnits.Construction
