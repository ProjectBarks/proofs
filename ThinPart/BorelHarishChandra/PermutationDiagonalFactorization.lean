/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/PermutationDiagonalFactorization.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/PermutationDiagonalFactorization.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Compact.ExponentialDiagonals
public import ThinPart.BorelHarishChandra.PermutationIntertwining

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Permutation Diagonal Factorization -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.PermutationDiagonalFactorization.Construction

noncomputable section

/-! Separating a bounded logarithmic diagonal from a common chamber
diagonal yields the bounded core used in permutation reduction. -/

theorem exponentialDiagonalMatrixUnit_add {n : ℕ} (x y : Fin n → ℝ) :
    Compact.ExponentialDiagonals.Construction.exponentialDiagonalMatrixUnit (x + y) = Compact.ExponentialDiagonals.Construction.exponentialDiagonalMatrixUnit x * Compact.ExponentialDiagonals.Construction.exponentialDiagonalMatrixUnit y := by
  apply Units.ext
  change Matrix.diagonal (fun i => Real.exp ((x + y) i)) =
    Matrix.diagonal (fun i => Real.exp (x i)) * Matrix.diagonal (fun i => Real.exp (y i))
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact Real.exp_add _ _

theorem exponentialDiagonalMatrixUnit_permutation {n : ℕ} (σ : Equiv.Perm (Fin n))
    (y : Fin n → ℝ) :
    (PermutationMatrixUnits.Construction.permutationMatrixUnit σ)⁻¹ * Compact.ExponentialDiagonals.Construction.exponentialDiagonalMatrixUnit y * PermutationMatrixUnits.Construction.permutationMatrixUnit σ =
      Compact.ExponentialDiagonals.Construction.exponentialDiagonalMatrixUnit (y ∘ σ.symm) := by
  apply Units.ext
  exact PermutationMatrixUnits.Construction.permutationMatrixUnit_conjugate_diagonal σ (fun i => Real.exp (y i))

theorem permutation_diagonal_factorization {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u v : (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hu : ∀ i j, ¬(i < j ∧ σ j < σ i) → (u.val - 1) i j = 0)
    (x y : Fin n → ℝ) (hy : Monotone y) (hyσ : Monotone (y ∘ σ.symm)) :
    Compact.ExponentialDiagonals.Construction.exponentialDiagonalMatrixUnit x * (u * v) * PermutationMatrixUnits.Construction.permutationMatrixUnit σ =
      (Compact.ExponentialDiagonals.Construction.exponentialDiagonalMatrixUnit (x - y) * u * PermutationMatrixUnits.Construction.permutationMatrixUnit σ) *
        Compact.ExponentialDiagonals.Construction.exponentialDiagonalMatrixUnit (y ∘ σ.symm) *
        ((PermutationMatrixUnits.Construction.permutationMatrixUnit σ)⁻¹ * v * PermutationMatrixUnits.Construction.permutationMatrixUnit σ) := by
  have hua : u * Compact.ExponentialDiagonals.Construction.exponentialDiagonalMatrixUnit y = Compact.ExponentialDiagonals.Construction.exponentialDiagonalMatrixUnit y * u := by
    apply Units.ext
    exact (QRGramIntertwining.Construction.commute_diagonal_function u.val y
      (PermutationFactorCentralizer.Construction.inversion_supported_matrix_commutes_diagonal σ u.val hu y hy hyσ) Real.exp).eq
  have hx : Compact.ExponentialDiagonals.Construction.exponentialDiagonalMatrixUnit x =
      Compact.ExponentialDiagonals.Construction.exponentialDiagonalMatrixUnit (x - y) * Compact.ExponentialDiagonals.Construction.exponentialDiagonalMatrixUnit y := by
    rw [← exponentialDiagonalMatrixUnit_add, sub_add_cancel]
  rw [← exponentialDiagonalMatrixUnit_permutation, hx]
  calc
    Compact.ExponentialDiagonals.Construction.exponentialDiagonalMatrixUnit (x - y) * Compact.ExponentialDiagonals.Construction.exponentialDiagonalMatrixUnit y * (u * v) *
        PermutationMatrixUnits.Construction.permutationMatrixUnit σ =
      Compact.ExponentialDiagonals.Construction.exponentialDiagonalMatrixUnit (x - y) * (Compact.ExponentialDiagonals.Construction.exponentialDiagonalMatrixUnit y * u) * v *
        PermutationMatrixUnits.Construction.permutationMatrixUnit σ := by simp only [mul_assoc]
    _ = _ := by rw [← hua]; group

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.PermutationDiagonalFactorization.Construction
